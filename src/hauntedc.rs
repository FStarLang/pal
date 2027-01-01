use std::{cell::RefCell, collections::HashMap, fmt::Display, rc::Rc};

use chumsky::{
    Parser,
    input::{IterInput, ValueInput},
    prelude::*,
};
use num_bigint::BigInt;

use crate::{
    diag::{Diagnostic, DiagnosticLevel, Diagnostics},
    ir::*,
};

#[derive(Debug, PartialEq, Eq, Hash, Clone, Copy)]
enum IntegerSuffix {
    None,
    U,
    UL,
    ULL,
    UZ,
    L,
    LL,
    Z,
}
impl IntegerSuffix {
    fn make_unsigned(self) -> IntegerSuffix {
        match self {
            IntegerSuffix::None => IntegerSuffix::U,
            IntegerSuffix::L => IntegerSuffix::UL,
            IntegerSuffix::LL => IntegerSuffix::ULL,
            IntegerSuffix::Z => IntegerSuffix::UZ,
            _ => self,
        }
    }
    fn to_str(self) -> &'static str {
        match self {
            IntegerSuffix::None => "",
            IntegerSuffix::U => "u",
            IntegerSuffix::UL => "ul",
            IntegerSuffix::ULL => "ull",
            IntegerSuffix::UZ => "uz",
            IntegerSuffix::L => "l",
            IntegerSuffix::LL => "ll",
            IntegerSuffix::Z => "z",
        }
    }
}
impl Display for IntegerSuffix {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.to_str())
    }
}

macro_rules! mk_punct_table {
    { $($n:ident => $s:expr,)* } => {
        #[derive(Debug, PartialEq, Eq, Hash, Clone, Copy)]
        enum Punct {
            $($n,)*
        }

        impl Punct {
            fn to_str(self) -> &'static str {
                match self {
                    $(Punct::$n => $s,)*
                }
            }

            fn lexer<'src>() -> impl Parser<'src, &'src str, Punct> {
                choice([
                    $(just($s).to(Punct::$n),)*
                ])
            }
        }
    }
}

mk_punct_table! {
    StarEq => "*=",
    SlashEq => "/=",
    PercEq => "%=",
    PlusEq => "+=",
    DashEq => "-=",
    LtLtEq => "<<=",
    GtGtEq => ">>=",
    AmpEq => "&=",
    HatEq => "^=",
    PipeEq => "|=",

    LBracket => "[",
    RBracket => "]",
    LParen => "(",
    RParen => ")",
    LBrace => "{",
    RBrace => "}",
    DotDotDot => "...",
    Dot => ".",
    DashGt => "->",

    PlusPlus => "++",
    DashDash => "--",
    AmpAmp => "&&",
    Amp => "&",
    Star => "*",
    Plus => "+",
    Dash => "-",
    Tilde => "~",
    BangEq => "!=",
    Bang => "!",

    Slash => "/",
    Perc => "%",
    LtLt => "<<",
    GtGt => ">>",
    LtEq => "<=",
    GtEq => ">=",
    Lt => "<",
    Gt => ">",
    EqEq => "==",
    Hat => "^",
    PipePipe => "||",
    Pipe => "|",

    Question => "?",
    ColonColon => "::",
    Colon => ":",
    Semi => ";",

    Eq => "=",

    Comma => ",",
    HashHash => "##",
    Hash => "#",

    Dollar => "$",
    Backtick => "`",
}

#[derive(Debug, PartialEq, Eq, Hash, Clone, Copy)]
enum Token<'src> {
    Whitespace,

    String(&'src str),
    Integer(&'src str, u32, IntegerSuffix),
    Char(i64),
    Ident(&'src str),

    Punct(Punct),

    Error,
}

impl<'src> Display for Token<'src> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Token::Whitespace => write!(f, " "),
            Token::String(tok) => write!(f, "\"{}\"", tok),
            Token::Integer(i, radix, suffix) => {
                let prefix = match radix {
                    16 => "0x",
                    8 => "0",
                    _ => "",
                };
                write!(f, "{}{}{}", prefix, i, suffix)
            }
            Token::Char(n) => write!(f, "'\\x{:x}'", n),
            Token::Ident(id) => write!(f, "{}", id),
            Token::Punct(punct) => write!(f, "{}", punct.to_str()),
            Token::Error => write!(f, "(LEXING ERROR)"),
        }
    }
}

fn lex_core_token<'src>() -> impl Parser<'src, &'src str, Token<'src>> {
    let integer_suffix_l = Parser::or(
        one_of("lL").ignore_then(
            one_of("lL")
                .to(IntegerSuffix::LL)
                .or(empty().to(IntegerSuffix::L)),
        ),
        one_of("zZ").to(IntegerSuffix::Z),
    );
    let integer_suffix = choice((
        one_of("uU").ignore_then(
            integer_suffix_l
                .or_not()
                .map(|s| s.unwrap_or(IntegerSuffix::None))
                .map(IntegerSuffix::make_unsigned),
        ),
        integer_suffix_l
            .then(one_of("uU").or_not())
            .map(|(s, u)| if u.is_some() { s.make_unsigned() } else { s }),
        empty().to(IntegerSuffix::None),
    ));

    // C's three radices.  Hexadecimal is what a contract about an on-media
    // structure is almost always written in -- a field mask, a signature, a
    // version -- so a spec that could only be written in decimal would have
    // to be written in a base the structure it describes is not documented
    // in.  The prefix is dropped here and the radix carried alongside the
    // digits, so the constant is parsed once, at the point where its value is
    // needed.
    let hex_literal = Parser::or(just("0x"), just("0X"))
        .ignore_then(text::digits(16).at_least(1).to_slice())
        .map(|i| (i, 16u32));
    let octal_literal = just('0')
        .ignore_then(text::digits(8).at_least(1).to_slice())
        .map(|i| (i, 8u32));
    let decimal_literal = text::int(10).map(|i| (i, 10u32)); // also happens to accept 0, which C reads as an octal literal, to the same value

    let integer_literal = choice((hex_literal, octal_literal, decimal_literal))
        .then(integer_suffix)
        .map(|((i, radix), s)| Token::Integer(i, radix, s));

    let op = Punct::lexer().map(Token::Punct);

    let ident = text::ident().map(Token::Ident); // as C demands: XID_Start XID_Continue*

    // A string literal, kept verbatim between its quotes (escapes included),
    // so that it is re-emitted exactly as written. Inside `_include_pulse` it
    // is F* text: `[@@"opaque_to_smt"]`, `reveal_opaque "M.f"`.
    //
    // This used to be `just('"').not().repeated()`, but `not()` is a
    // zero-width lookahead, so the repetition never consumed input and
    // chumsky aborted the process ("Repeated combinator making no progress")
    // on any string literal at all.
    let string = choice((just('\\').then(any()).ignored(), none_of("\"\\").ignored()))
        .repeated()
        .to_slice()
        .delimited_by(just('"'), just('"'))
        .map(Token::String);

    // C-style character literal: 'X' or '\E' for a small set of common
    // escapes. The value is the codepoint of the character (for plain
    // chars) or the escape-mapped byte value.
    //
    // A multi-character constant such as 'hdIR' is also accepted: C leaves
    // its value implementation-defined, and every implementation this
    // targets -- clang and MSVC alike -- packs the characters into an `int`
    // most significant first, which is what makes the constant readable as
    // the four bytes it will occupy on media. That is the whole reason the
    // form is used: an on-media signature is written so that a hex dump
    // spells it. The result has type `int`, so it is sign-extended, not
    // zero-extended, once four characters are present and the first has its
    // high bit set.
    //
    // Wide-char prefixes (L'…', u'…', U'…'), octal escapes, and
    // \xHH+ / \uHHHH numeric escapes are unsupported
    let char_escape = just('\\').ignore_then(choice((
        just('n').to(b'\n' as u32),
        just('t').to(b'\t' as u32),
        just('r').to(b'\r' as u32),
        just('0').to(0u32),
        just('\\').to(b'\\' as u32),
        just('\'').to(b'\'' as u32),
        just('"').to(b'"' as u32),
        just('a').to(0x07u32),
        just('b').to(0x08u32),
        just('f').to(0x0Cu32),
        just('v').to(0x0Bu32),
        just('?').to(b'?' as u32),
    )));
    let plain_char = none_of("'\\\n").map(|c: char| c as u32);
    let char_literal = char_escape
        .or(plain_char)
        .repeated()
        .at_least(1)
        .collect::<Vec<u32>>()
        .delimited_by(just('\''), just('\''))
        .map(|cs: Vec<u32>| {
            if cs.len() == 1 {
                Token::Char(cs[0] as i64)
            } else {
                let packed = cs.iter().fold(0u32, |acc, c| (acc << 8) | (c & 0xFF));
                Token::Char(packed as i32 as i64)
            }
        });

    let fallback = text::whitespace()
        .not()
        .repeated()
        .at_least(1)
        .to(Token::Error);

    integer_literal
        .or(op)
        .or(ident)
        .or(string)
        .or(char_literal)
        .or(fallback)
}

fn ws<'tokens, 'src: 'tokens, I: ValueInput<'tokens, Token = Token<'src>, Span = Span>, Span>()
-> impl Parser<'tokens, I, (), extra::Err<Rich<'tokens, Token<'src>, Span>>> + Clone {
    select! { Token::Whitespace => () }.repeated()
}

fn punct<'tokens, 'src: 'tokens, I: ValueInput<'tokens, Token = Token<'src>, Span = Span>, Span>(
    op: Punct,
) -> impl Parser<'tokens, I, Token<'src>, extra::Err<Rich<'tokens, Token<'src>, Span>>> + Clone {
    just(Token::Punct(op)).padded_by(ws())
}

fn punct2<
    'tokens,
    'src: 'tokens,
    I: ValueInput<'tokens, Token = Token<'src>, Span = Span>,
    Span,
>(
    op1: Punct,
    op2: Punct,
) -> impl Parser<'tokens, I, (Token<'src>, Token<'src>), extra::Err<Rich<'tokens, Token<'src>, Span>>>
+ Clone {
    just(Token::Punct(op1))
        .then(just(Token::Punct(op2)))
        .padded_by(ws())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TargetIntWidths {
    pub char_width: u32,
    pub short_width: u32,
    pub int_width: u32,
    pub long_width: u32,
    pub long_long_width: u32,
}

impl Default for TargetIntWidths {
    fn default() -> Self {
        // LP64 defaults (Linux/macOS amd64)
        TargetIntWidths {
            char_width: 8,
            short_width: 16,
            int_width: 32,
            long_width: 64,
            long_long_width: 64,
        }
    }
}

/// What an ordinary identifier declared in a function names, where a
/// specification is written.
#[derive(Debug, Clone)]
pub enum BlockName {
    Typedef(Rc<Type>),
    /// A variable or function, which hides a file-scope typedef.
    Object,
    /// An enumerator, whose value specifications do not know.
    Enumerator,
}

/// What a specification needs of the C program around it.
#[derive(Debug, Default, Clone)]
pub struct SpecContext {
    pub widths: TargetIntWidths,
    /// The struct, union and enum tags declared in the enclosing function and
    /// visible at the specification. File-scope names are not listed: they
    /// are resolved by name.
    pub block_tags: HashMap<Rc<str>, Rc<Type>>,
    /// Likewise, for ordinary identifiers.
    pub block_names: HashMap<Rc<str>, BlockName>,
}

impl SpecContext {
    /// The type `struct name` or `union name` denotes; an error if a block
    /// declares that tag as another kind of type.
    fn tag_type(&self, name: Rc<Ident>, mk: fn(Rc<Ident>) -> TypeRefKind) -> Result<TypeT, String> {
        let plain = mk(name.clone());
        match self.block_tags.get(&name.val).map(|t| &t.val) {
            None => Ok(TypeT::TypeRef(plain)),
            Some(TypeT::TypeRef(r))
                if std::mem::discriminant(r) == std::mem::discriminant(&plain) =>
            {
                Ok(TypeT::TypeRef(r.clone()))
            }
            Some(_) => Err(format!(
                "`{}` is the tag of a different kind of type here",
                name.val
            )),
        }
    }

    /// Whether `name` is an ordinary identifier of the enclosing function that
    /// is not a type.
    fn hides_type(&self, name: &str) -> bool {
        matches!(
            self.block_names.get(name),
            Some(BlockName::Object | BlockName::Enumerator)
        )
    }

    fn typedef(&self, name: &str) -> Option<TypeT> {
        match self.block_names.get(name) {
            Some(BlockName::Typedef(ty)) => Some(ty.val.clone()),
            _ => None,
        }
    }
}

#[derive(Debug, Default, Clone)]
pub struct SnippetMap {
    pub snippets: HashMap<u32, InlineCode>,
}

impl SnippetMap {
    /// Whether a specification may name `name`: only then does what it means
    /// there matter. An `_inline_pulse` is a snippet of its own, so it counts
    /// as naming everything.
    pub fn may_mention(&self, idx: u32, name: &str) -> bool {
        self.snippets.get(&idx).is_some_and(|code| {
            code.tokens
                .iter()
                .any(|t| t.text.val.contains(name) || &*t.text.val == "_inline_pulse")
        })
    }
}

trait SourceInfoForTokens {
    fn resolve_source_info(&self, span: &SimpleSpan) -> Rc<SourceInfo>;
    fn resolve_error_location(&self, span: &SimpleSpan) -> Location;
}

// With unified ExprT, the parser Expr is just Rc<crate::ir::Expr>.
// We use a newtype for convenience methods.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Expr(Rc<crate::ir::Expr>);

impl Expr {
    fn to_rvalue(self) -> Rc<crate::ir::Expr> {
        self.0
    }
}
impl From<Rc<crate::ir::Expr>> for Expr {
    fn from(value: Rc<crate::ir::Expr>) -> Self {
        Expr(value)
    }
}

macro_rules! left_recursion {
    ($base:expr, { $($n:ident($acc:ident, $x:ident: $t:ty: $p:expr) $(= $extra:ident)? => $cb:expr,)* }) => {{
        enum Rhs {
            $($n($t),)*
        }
        let rhs = choice((
            $(($p).map(Rhs::$n),)*
        ));
        ($base).try_foldl(rhs.repeated(), |acc, rhs, _extra| match rhs {
            $(Rhs::$n($x) => {
                let $acc = acc;
                $(let $extra = _extra;)?
                $cb
            },)*
        })
    }}
}

macro_rules! left_rec_binop {
    ($base:expr, { $($n:ident($acc:ident, $p:expr, $x:ident) $(= $extra:ident)? => $cb:expr,)* }) => {{
        let base = $base;
        left_recursion!(base, {$($n($acc, $x: Expr: $p.ignore_then(base.clone())) $(= $extra)? => Ok($cb),)*})
    }}
}

macro_rules! and_then {
    ($left:expr, { $($n:ident($x:ident, $y:ident: $t:ty: $p:expr) $(= $extra:ident)? => $cb:expr,)* }) => {{
        enum Rhs {
            $($n($t),)*
        }
        let rhs = choice((
            $(($p).map(Rhs::$n),)*
        ));
        $left.then(rhs).map_with(|(x, y), e| {
            match y {
                $(Rhs::$n($y) => {
                    let $x = x;
                    $(let $extra = e;)?
                    $cb
                },)*
            }
        })
    }}
}

fn mk_binop(binop: BinOp, lhs: Expr, rhs: Expr, loc: Rc<SourceInfo>) -> Expr {
    ExprT::BinOp(binop, lhs.to_rvalue(), rhs.to_rvalue())
        .with_loc(loc)
        .into()
}

type Extra<'tokens, 'src> = extra::Err<Rich<'tokens, Token<'src>, SimpleSpan>>;

/// The integer type a list of C type specifiers names, whatever their order.
fn int_specifiers(words: &[&str], tw: &TargetIntWidths) -> Result<TypeT, &'static str> {
    let count = |w: &str| words.iter().filter(|x| **x == w).count();
    let (signed, unsigned, short, long, int, char) = (
        count("signed"),
        count("unsigned"),
        count("short"),
        count("long"),
        count("int"),
        count("char"),
    );
    if signed + unsigned > 1
        || short > 1
        || long > 2
        || int > 1
        || char > 1
        || (short > 0 && long > 0)
        || (char > 0 && (short + long + int) > 0)
    {
        return Err("invalid combination of type specifiers");
    }
    let width = if char > 0 {
        tw.char_width
    } else if short > 0 {
        tw.short_width
    } else if long == 2 {
        tw.long_long_width
    } else if long == 1 {
        tw.long_width
    } else {
        tw.int_width
    };
    Ok(TypeT::Int {
        signed: unsigned == 0,
        width,
    })
}

fn type_parser<
    'tokens,
    'src: 'tokens,
    I: ValueInput<'tokens, Token = Token<'src>, Span = SimpleSpan>,
    SIFT: SourceInfoForTokens,
>(
    sift: &'src SIFT,
    spec_ctx: &'src SpecContext,
) -> impl Parser<'tokens, I, Rc<crate::ir::Type>, Extra<'tokens, 'src>> + Clone {
    // C integer type specifiers, in any order: `long unsigned int` and
    // `char unsigned` are as good as `unsigned long` and `unsigned char`.
    let int_word = select! {
        Token::Ident("signed") => "signed",
        Token::Ident("unsigned") => "unsigned",
        Token::Ident("short") => "short",
        Token::Ident("long") => "long",
        Token::Ident("int") => "int",
        Token::Ident("char") => "char",
    }
    .padded_by(ws());

    let tw = spec_ctx.widths;
    let integer_type = int_word
        .repeated()
        .at_least(1)
        .collect::<Vec<&str>>()
        .try_map(move |words, span| int_specifiers(&words, &tw).map_err(|m| Rich::custom(span, m)));

    let ident = select! { Token::Ident(ident) => ident }
        .map_with(|ident, e| Rc::<str>::from(ident).with_loc(sift.resolve_source_info(&e.span())))
        .padded_by(ws());

    let struct_type = select! { Token::Ident("struct") => () }
        .padded_by(ws())
        .ignore_then(ident.clone())
        .try_map(|name, span| {
            spec_ctx
                .tag_type(name, TypeRefKind::Struct)
                .map_err(|m| Rich::custom(span, m))
        });

    let union_type = select! { Token::Ident("union") => () }
        .padded_by(ws())
        .ignore_then(ident.clone())
        .try_map(|name, span| {
            spec_ctx
                .tag_type(name, TypeRefKind::Union)
                .map_err(|m| Rich::custom(span, m))
        });

    // A typedef of the enclosing function. It may be named like a type known
    // here by name, such as `size_t`, so it comes first.
    let block_typedef = select! { Token::Ident(name) => name }
        .try_map(|name, span| {
            spec_ctx
                .typedef(name)
                .ok_or_else(|| Rich::custom(span, "expected a type"))
        })
        .padded_by(ws());
    let hidden = select! { Token::Ident(name) if spec_ctx.hides_type(name) => name };
    let not_a_type = hidden.try_map(|name, span| {
        Err(Rich::custom(
            span,
            format!("`{name}` is a variable, function or enumerator here, not a type"),
        ))
    });

    let file_type = choice((
        select! {
            Token::Ident("_slprop") => TypeT::SLProp,
            Token::Ident("_specint") => TypeT::SpecInt,
            Token::Ident("_specnat") => TypeT::SpecNat,
            Token::Ident("void") => TypeT::Void,
            Token::Ident("size_t") => TypeT::SizeT,
            Token::Ident("float") => TypeT::Float { width: 32 },
            Token::Ident("double") => TypeT::Float { width: 64 },
        }
        .padded_by(ws()),
        select! {
            Token::Ident("bool") => TypeT::Bool,
            Token::Ident("_Bool") => TypeT::Bool,
        }
        .padded_by(ws()),
        struct_type,
        union_type,
        integer_type,
        ident
            .clone()
            .map(|name| TypeT::TypeRef(TypeRefKind::Typedef(name))),
    ));

    let base_type = choice((
        block_typedef,
        not_a_type,
        hidden.not().ignore_then(file_type),
    ));

    // A qualifier says nothing about a value, which is all a specification
    // has: `(const unsigned char *)w` is the same cast without it.
    let qualifier = select! {
        Token::Ident("const") => (),
        Token::Ident("volatile") => (),
    }
    .padded_by(ws());

    qualifier
        .clone()
        .repeated()
        .ignore_then(base_type)
        .then_ignore(qualifier.clone().repeated())
        .map_with(|ty, e| ty.with_loc(sift.resolve_source_info(&e.span())))
        .then(
            punct(Punct::Star)
                .then_ignore(qualifier.repeated())
                .repeated()
                .collect::<Vec<_>>(),
        )
        .map_with(|(base_ty, stars), e| {
            let loc = sift.resolve_source_info(&e.span());
            stars.into_iter().fold(base_ty, |inner, _| {
                TypeT::Pointer(inner, PointerKind::Unknown).with_loc(loc.clone())
            })
        })
}

fn expr_parser<
    'tokens,
    'src: 'tokens,
    I: ValueInput<'tokens, Token = Token<'src>, Span = SimpleSpan>,
    SIFT: SourceInfoForTokens,
>(
    snip_map: &'src SnippetMap,
    sift: &'src SIFT,
    spec_ctx: &'src SpecContext,
    diags: &'src RefCell<Diagnostics>,
) -> impl Parser<'tokens, I, Expr, Extra<'tokens, 'src>> + Clone {
    recursive(|expr| {
        let assignment_expression = expr.clone();

        // let expression = assignment_expression;

        let tw = spec_ctx.widths;
        let ident = select! { Token::Ident(ident) => ident }
            .map_with(|ident, e| {
                Rc::<str>::from(ident).with_loc(sift.resolve_source_info(&e.span()))
            })
            .padded_by(ws());

        let type_name = type_parser(sift, spec_ctx);

        let inline_pulse = select! { Token::Ident("_inline_pulse") => () }
            .ignore_then(
                select! { Token::Integer(i, _, _) => i }
                    .delimited_by(punct(Punct::LParen), punct(Punct::RParen)),
            )
            .try_map(|i, span| {
                let snip = str::parse::<u32>(i)
                    .ok()
                    .and_then(|i| snip_map.snippets.get(&i));
                match snip {
                    Some(snip) => {
                        let fallback_loc = sift.resolve_source_info(&span);
                        let code = process_inline_pulse(
                            &mut diags.borrow_mut(),
                            &fallback_loc,
                            snip,
                            snip_map,
                            spec_ctx,
                        );
                        Ok(Rc::new(code))
                    }
                    None => Err(Rich::custom(span, format!("snippet {} not found", i))),
                }
            })
            .boxed();

        let identifier = ident.clone().map(|i| {
            let loc = i.loc.clone();
            if let Some(BlockName::Enumerator) = spec_ctx.block_names.get(&i.val) {
                let msg = format!(
                    "a specification cannot name `{}`, an enumerator declared in a function; \
                     declare it at file scope",
                    i.val
                );
                // The parser may try the same tokens more than once.
                let mut diags = diags.borrow_mut();
                if !diags
                    .diags
                    .iter()
                    .any(|d| d.msg == msg && d.loc == *loc.location())
                {
                    diags.report(Diagnostic {
                        loc: loc.location().clone(),
                        level: DiagnosticLevel::Error,
                        msg,
                    });
                }
                return ExprT::Error(TypeT::Error.with_loc(loc.clone()))
                    .with_loc(loc)
                    .into();
            }
            ExprT::Var(i).with_loc(loc).into()
        });

        let integer_constant = select! { Token::Integer(i, radix, suf) => (i,radix,suf) }.try_map(
            move |(i, radix, suf), span| match BigInt::parse_bytes(i.as_bytes(), radix)
                .ok_or_else(|| format!("invalid base-{} integer constant '{}'", radix, i))
            {
                Ok(i) => {
                    let loc = sift.resolve_source_info(&span);
                    let ty_val = match suf {
                        IntegerSuffix::None => TypeT::SpecInt,
                        IntegerSuffix::U => TypeT::Int {
                            signed: false,
                            width: tw.int_width,
                        },
                        IntegerSuffix::L => TypeT::Int {
                            signed: true,
                            width: tw.long_width,
                        },
                        IntegerSuffix::UL => TypeT::Int {
                            signed: false,
                            width: tw.long_width,
                        },
                        IntegerSuffix::LL => TypeT::Int {
                            signed: true,
                            width: tw.long_long_width,
                        },
                        IntegerSuffix::ULL => TypeT::Int {
                            signed: false,
                            width: tw.long_long_width,
                        },
                        IntegerSuffix::Z | IntegerSuffix::UZ => TypeT::SizeT,
                    };
                    let ty = ty_val.with_loc(loc.clone());
                    Ok(ExprT::IntLit(Rc::new(i), ty).with_loc(loc).into())
                }
                Err(err) => Err(Rich::custom(span, err)),
            },
        );

        // Character constants are emitted as SpecInt-typed integer
        // literals — matches how an unsuffixed `65` is treated in a
        // spec, which is what `'A'` is.
        let char_constant = select! { Token::Char(n) => n }.map_with(|n, extra| -> Expr {
            let loc = sift.resolve_source_info(&extra.span());
            let ty = TypeT::SpecInt.with_loc(loc.clone());
            ExprT::IntLit(Rc::new(BigInt::from(n)), ty)
                .with_loc(loc)
                .into()
        });

        let constant = integer_constant.or(char_constant);

        let parenthesized = expr
            .clone()
            .delimited_by(punct(Punct::LParen), punct(Punct::RParen));

        let primary_expression = identifier.or(constant).or(parenthesized);

        let quantifier = select! {
            Token::Ident("_forall") => true,
            Token::Ident("_exists") => false,
        }
        .padded_by(ws())
        .then(
            type_name
                .clone()
                .then(ident.clone())
                .then(
                    punct(Punct::Eq)
                        .ignore_then(assignment_expression.clone())
                        .or_not(),
                )
                .then_ignore(punct(Punct::Comma))
                // `_trigger(e1, ..., en),` groups before the body: each one is
                // a multi-pattern, several are alternatives.
                .then(
                    select! { Token::Ident("_trigger") => () }
                        .padded_by(ws())
                        .ignore_then(
                            assignment_expression
                                .clone()
                                .separated_by(punct(Punct::Comma))
                                .at_least(1)
                                .collect::<Vec<Expr>>()
                                .delimited_by(punct(Punct::LParen), punct(Punct::RParen)),
                        )
                        .then_ignore(punct(Punct::Comma))
                        .repeated()
                        .collect::<Vec<_>>(),
                )
                .then(assignment_expression.clone())
                .delimited_by(punct(Punct::LParen), punct(Punct::RParen)),
        )
        .try_map(
            |(is_forall, ((((ty, var), witness), triggers), body)): (bool, _), span| {
                let loc = sift.resolve_source_info(&span);
                let body: Expr = body;
                let triggers: Triggers = triggers
                    .into_iter()
                    .map(|g: Vec<Expr>| g.into_iter().map(|t| t.to_rvalue()).collect())
                    .collect();
                // `_exists(T i = w, p)` names its witness: it is
                // `_exists(T i, i == w && p)`, a form the emitter proves by
                // instantiating `i` with `w` instead of leaving the search to
                // the solver.
                let body = match witness {
                    Some(_) if is_forall => {
                        return Err(Rich::custom(span, "a witness on a `_forall`"));
                    }
                    Some(w) => {
                        let w: Expr = w;
                        let bound: Expr = ExprT::Var(var.clone()).with_loc(var.loc.clone()).into();
                        let eq = mk_binop(BinOp::Eq, bound, w, loc.clone());
                        mk_binop(BinOp::LogAnd, eq, body, loc.clone())
                    }
                    None => body,
                };
                let body_rv = body.to_rvalue();
                Ok(if is_forall {
                    ExprT::Forall(var, ty, triggers, body_rv)
                        .with_loc(loc)
                        .into()
                } else {
                    ExprT::Exists(var, ty, triggers, body_rv)
                        .with_loc(loc)
                        .into()
                })
            },
        )
        .boxed();

        let postfix_expression_nonrec = choice((
            quantifier,
            inline_pulse
                .clone()
                .map_with(|code: Rc<InlinePulseCode>, extra| -> Expr {
                    let loc = sift.resolve_source_info(&extra.span());
                    ExprT::InlinePulse(code, TypeT::Unknown.with_loc(loc.clone()))
                        .with_loc(loc)
                        .into()
                }),
            // sizeof(<type>) / sizeof(<type>[N]) and _Alignof(<type>)
            select! {
                Token::Ident("sizeof") => true,
                Token::Ident("_Alignof") => false,
                Token::Ident("__alignof__") => false,
            }
            .padded_by(ws())
            .then(
                type_name
                    .clone()
                    .then(
                        select! { Token::Integer(i, _, _) => i }
                            .delimited_by(punct(Punct::LBracket), punct(Punct::RBracket))
                            .or_not(),
                    )
                    .delimited_by(punct(Punct::LParen), punct(Punct::RParen)),
            )
            .try_map(|(is_sizeof, (ty, arr_opt)), span| {
                let loc = sift.resolve_source_info(&span);
                let inner_ty = match arr_opt {
                    None => ty,
                    // `sizeof(T[N])` denotes the array type itself (no decay
                    // under `sizeof`), so keep the length as a `FixedArray`.
                    Some(i) => {
                        let n = str::parse::<u64>(i).map_err(|_| {
                            Rich::custom(span, format!("invalid array length: {i}"))
                        })?;
                        TypeT::FixedArray(ty, n).with_loc(loc.clone())
                    }
                };
                let expr_t = if is_sizeof {
                    ExprT::SizeOf(inner_ty)
                } else {
                    ExprT::AlignOf(inner_ty)
                };
                Ok(expr_t.with_loc(loc).into())
            })
            .boxed(),
            ident
                .clone() // TODO: function should be postfix_expression
                .then(
                    assignment_expression
                        .clone()
                        .separated_by(punct(Punct::Comma))
                        .collect::<Vec<_>>()
                        .delimited_by(punct(Punct::LParen), punct(Punct::RParen)),
                )
                .try_map(|(f, args): (_, Vec<Expr>), s| match &*f.val {
                    "_old" => {
                        let &[arg] = &args.as_slice() else {
                            return Err(Rich::custom(s, "_old takes exactly one argument"));
                        };
                        let arg: &Expr = arg;
                        Ok(ExprT::Old(arg.clone().to_rvalue())
                            .with_loc(sift.resolve_source_info(&s))
                            .into())
                    }
                    "_unchanged" => {
                        let &[arg] = &args.as_slice() else {
                            return Err(Rich::custom(s, "_unchanged takes exactly one argument"));
                        };
                        Ok(ExprT::Unchanged(arg.clone().to_rvalue())
                            .with_loc(sift.resolve_source_info(&s))
                            .into())
                    }
                    "_live" => {
                        let &[arg] = &args.as_slice() else {
                            return Err(Rich::custom(s, "_live takes exactly one argument"));
                        };
                        Ok(ExprT::Live(arg.clone().to_rvalue())
                            .with_loc(sift.resolve_source_info(&s))
                            .into())
                    }
                    _ => Ok(ExprT::FnCall(
                        match crate::prims::of_builtin(&f.val) {
                            Some(p) => Rc::<str>::from(p).with_loc(f.loc.clone()),
                            None => f,
                        },
                        args.into_iter().map(|e: Expr| e.to_rvalue()).collect(),
                    )
                    .with_loc(sift.resolve_source_info(&s))
                    .into()),
                })
                .boxed(),
            primary_expression.boxed(),
        ))
        .boxed();
        let postfix_expression = left_recursion!(postfix_expression_nonrec, {
            Index(lhs, idx: Expr: assignment_expression.clone().delimited_by(punct(Punct::LBracket), punct(Punct::RBracket))) = e => {
                let loc = sift.resolve_source_info(&e.span());
                let lhs = lhs.to_rvalue();
                // `_base(d)[k]`: the current element `k` of the array a walked
                // `d` started at, `d[(_specint) k - (d - _old(d))]`.
                if let ExprT::FnCall(f, args) = &lhs.val
                    && &*f.val == "_base"
                {
                    let [d] = args.as_slice() else {
                        return Err(Rich::custom(e.span(), "_base takes exactly one argument"));
                    };
                    let k = ExprT::Cast(idx.to_rvalue(), TypeT::SpecInt.with_loc(loc.clone())).with_loc(loc.clone());
                    let old = ExprT::Old(d.clone()).with_loc(loc.clone());
                    let pos = ExprT::BinOp(BinOp::Sub, d.clone(), old).with_loc(loc.clone());
                    let i = ExprT::BinOp(BinOp::Sub, k, pos).with_loc(loc.clone());
                    return Ok(ExprT::Index(d.clone(), i).with_loc(loc).into());
                }
                Ok(ExprT::Index(lhs, idx.to_rvalue()).with_loc(loc).into())
            },
            Dot(lhs, id: Rc<Ident>: punct(Punct::Dot).ignore_then(ident.clone())) = e =>
                Ok(ExprT::Member(lhs.to_rvalue(), id).with_loc(sift.resolve_source_info(&e.span())).into()),
            Arrow(lhs, id: Rc<Ident>: punct(Punct::DashGt).ignore_then(ident.clone())) = e => {
                let loc = sift.resolve_source_info(&e.span());
                Ok(ExprT::Member(ExprT::Deref(lhs.to_rvalue()).with_loc(loc.clone()), id).with_loc(loc).into())
            },
        }).boxed();

        let cast_expression = recursive(|cast_expression| {
            let unary_expression = choice((
                postfix_expression,
                punct(Punct::Star)
                    .ignore_then(cast_expression.clone())
                    .map_with(|e: Expr, extra| {
                        ExprT::Deref(e.to_rvalue())
                            .with_loc(sift.resolve_source_info(&extra.span()))
                            .into()
                    }),
                punct(Punct::Amp)
                    .ignore_then(cast_expression.clone())
                    .map_with(|e: Expr, extra| {
                        ExprT::Ref(e.to_rvalue())
                            .with_loc(sift.resolve_source_info(&extra.span()))
                            .into()
                    }),
                punct(Punct::Bang)
                    .ignore_then(cast_expression.clone())
                    .map_with(|e: Expr, extra| {
                        ExprT::UnOp(UnOp::Not, e.to_rvalue())
                            .with_loc(sift.resolve_source_info(&extra.span()))
                            .into()
                    }),
                punct(Punct::Tilde)
                    .ignore_then(cast_expression.clone())
                    .map_with(|e: Expr, extra| {
                        ExprT::UnOp(UnOp::BitNot, e.to_rvalue())
                            .with_loc(sift.resolve_source_info(&extra.span()))
                            .into()
                    }),
                punct(Punct::Dash)
                    .ignore_then(cast_expression.clone())
                    .map_with(|e: Expr, extra| {
                        ExprT::UnOp(UnOp::Neg, e.to_rvalue())
                            .with_loc(sift.resolve_source_info(&extra.span()))
                            .into()
                    }),
            ));

            // The C `_container_of(ptr, T, field)` macro is expanded by the
            // preprocessor before it reaches this parser, to
            //   (T *)((char *)(ptr) - __builtin_offsetof(T, field))
            // Recognize that expanded shape and lower it to the same
            // `ContainerOf` node the C-body intrinsic produces, so specs and
            // inline Pulse can recover a `ref` to an enclosing struct from a
            // field pointer without spelling the generated
            // `struct_T__field_container` symbol by hand.
            let container_of_idiom = type_name
                .clone()
                .delimited_by(punct(Punct::LParen), punct(Punct::RParen)) // outer (T *) cast, ignored
                .ignore_then(
                    type_name
                        .clone()
                        .delimited_by(punct(Punct::LParen), punct(Punct::RParen)) // inner (char *) cast, ignored
                        .ignore_then(
                            assignment_expression
                                .clone()
                                .delimited_by(punct(Punct::LParen), punct(Punct::RParen)), // (ptr)
                        )
                        .then_ignore(punct(Punct::Dash))
                        .then_ignore(
                            select! { Token::Ident("__builtin_offsetof") => () }.padded_by(ws()),
                        )
                        .then(
                            type_name
                                .clone()
                                .then_ignore(punct(Punct::Comma))
                                .then(ident.clone())
                                .delimited_by(punct(Punct::LParen), punct(Punct::RParen)),
                        )
                        .delimited_by(punct(Punct::LParen), punct(Punct::RParen)), // ( ... ) around the subtraction
                )
                .map_with(
                    |(ptr, (struct_ty, field)): (Expr, (Rc<Type>, Rc<Ident>)), extra| -> Expr {
                        ExprT::ContainerOf(ptr.to_rvalue(), struct_ty, field)
                            .with_loc(sift.resolve_source_info(&extra.span()))
                            .into()
                    },
                )
                .boxed();

            container_of_idiom.or(and_then!(type_name.delimited_by(punct(Punct::LParen), punct(Punct::RParen)), {
                InlinePulse(ty, code: Rc<InlinePulseCode>: inline_pulse) = e =>
                    ExprT::InlinePulse(code, ty).with_loc(sift.resolve_source_info(&e.span())).into(),
                CompoundLit(ty, fields: Vec<(Rc<Ident>, Expr)>:
                    punct(Punct::Dot)
                        .ignore_then(ident.clone())
                        .then_ignore(punct(Punct::Eq))
                        .then(assignment_expression.clone())
                        .separated_by(punct(Punct::Comma))
                        .allow_trailing()
                        .collect::<Vec<_>>()
                        .delimited_by(punct(Punct::LBrace), punct(Punct::RBrace))
                ) = e => {
                    let loc = sift.resolve_source_info(&e.span());
                    match &ty.val {
                        TypeT::TypeRef(TypeRefKind::Struct(n))
                        | TypeT::TypeRef(TypeRefKind::Typedef(n)) => {
                            let fields = fields
                                .into_iter()
                                .map(|(f, v)| (f, v.to_rvalue()))
                                .collect();
                            ExprT::StructInit(n.clone(), fields).with_loc(loc).into()
                        }
                        _ => {
                            diags.borrow_mut().report(Diagnostic {
                                loc: loc.location().clone(),
                                level: DiagnosticLevel::Error,
                                msg: "compound literals are only supported for struct types"
                                    .to_string(),
                            });
                            ExprT::Error(TypeT::Error.with_loc(loc.clone())).with_loc(loc).into()
                        }
                    }
                },
                Plain(ty, x: Expr: cast_expression) = e =>
                    ExprT::Cast(x.to_rvalue(), ty).with_loc(sift.resolve_source_info(&e.span())).into(),
            }).or(unary_expression))
        });

        let multiplicative_expression = left_rec_binop!(cast_expression, {
            Mul(lhs, punct(Punct::Star), rhs) = e =>
                mk_binop(BinOp::Mul, lhs, rhs, sift.resolve_source_info(&e.span())),
            Div(lhs, punct(Punct::Slash), rhs) = e =>
                mk_binop(BinOp::Div, lhs, rhs, sift.resolve_source_info(&e.span())),
            Mod(lhs, punct(Punct::Perc), rhs) = e =>
                mk_binop(BinOp::Mod, lhs, rhs, sift.resolve_source_info(&e.span())),
        })
        .boxed();

        let additive_expression = left_rec_binop!(multiplicative_expression, {
            Add(lhs, punct(Punct::Plus), rhs) = e =>
                mk_binop(BinOp::Add, lhs, rhs, sift.resolve_source_info(&e.span())),
            Sub(lhs, punct(Punct::Dash), rhs) = e =>
                mk_binop(BinOp::Sub, lhs, rhs, sift.resolve_source_info(&e.span())),
        })
        .boxed();

        let shift_expression = left_rec_binop!(additive_expression, {
            Shl(lhs, punct(Punct::LtLt), rhs) = e =>
                mk_binop(BinOp::Shl, lhs, rhs, sift.resolve_source_info(&e.span())),
            Shr(lhs, punct(Punct::GtGt), rhs) = e =>
                mk_binop(BinOp::Shr, lhs, rhs, sift.resolve_source_info(&e.span())),
        })
        .boxed();

        let relational_expression = left_rec_binop!(shift_expression, {
            LEq(lhs, punct(Punct::LtEq), rhs) = e =>
                mk_binop(BinOp::LEq, lhs, rhs, sift.resolve_source_info(&e.span())),
            Lt(lhs, punct(Punct::Lt), rhs) = e =>
                mk_binop(BinOp::Lt, lhs, rhs, sift.resolve_source_info(&e.span())),
            GtEq(lhs, punct(Punct::GtEq), rhs) = e =>
                mk_binop(BinOp::LEq, rhs, lhs, sift.resolve_source_info(&e.span())),
            Gt(lhs, punct(Punct::Gt), rhs) = e =>
                mk_binop(BinOp::Lt, rhs, lhs, sift.resolve_source_info(&e.span())),
        })
        .boxed();

        let equality_expression = left_rec_binop!(relational_expression, {
            Eq(lhs, punct(Punct::EqEq), rhs) = e =>
                mk_binop(BinOp::Eq, lhs, rhs, sift.resolve_source_info(&e.span())),
            NEq(lhs, punct(Punct::BangEq), rhs) = e => {
                let loc = sift.resolve_source_info(&e.span());
                let eq = mk_binop(BinOp::Eq, lhs, rhs, loc.clone());
                ExprT::UnOp(UnOp::Not, eq.to_rvalue()).with_loc(loc).into()
            },
        })
        .boxed();

        let and_expression = left_rec_binop!(equality_expression, {
            BitAnd(lhs, punct(Punct::Amp), rhs) = e =>
                mk_binop(BinOp::BitAnd, lhs, rhs, sift.resolve_source_info(&e.span())),
        })
        .boxed();

        let exclusive_or_expression = left_rec_binop!(and_expression, {
            BitXor(lhs, punct(Punct::Hat), rhs) = e =>
                mk_binop(BinOp::BitXor, lhs, rhs, sift.resolve_source_info(&e.span())),
        })
        .boxed();
        let inclusive_or_expression = left_rec_binop!(exclusive_or_expression, {
            BitOr(lhs, punct(Punct::Pipe), rhs) = e =>
                mk_binop(BinOp::BitOr, lhs, rhs, sift.resolve_source_info(&e.span())),
        })
        .boxed();
        let logical_and_expression = left_rec_binop!(inclusive_or_expression, {
            LogAnd(lhs, punct(Punct::AmpAmp), rhs) = e =>
                mk_binop(BinOp::LogAnd, lhs, rhs, sift.resolve_source_info(&e.span())),
        })
        .boxed();
        let logical_or_expression = left_rec_binop!(logical_and_expression, {
            LogOr(lhs, punct(Punct::PipePipe), rhs) = e =>
                mk_binop(BinOp::LogOr, lhs, rhs, sift.resolve_source_info(&e.span())),
        })
        .boxed();

        let conditional_expression = recursive(|conditional_expression| {
            enum ConditionalRhs {
                Ternary(Expr, Expr),
                Implies(Expr),
            }

            let ternary_rhs = punct(Punct::Question)
                .ignore_then(conditional_expression.clone())
                .then_ignore(punct(Punct::Colon))
                .then(conditional_expression.clone())
                .map(|(then_expr, else_expr)| ConditionalRhs::Ternary(then_expr, else_expr));
            let implies_rhs = punct2(Punct::EqEq, Punct::Gt)
                .ignore_then(conditional_expression.clone())
                .map(ConditionalRhs::Implies);

            logical_or_expression
                .clone()
                .then(choice((ternary_rhs, implies_rhs)).or_not())
                .map_with(|(lhs, rhs), extra| -> Expr {
                    let loc = sift.resolve_source_info(&extra.span());
                    match rhs {
                        Some(ConditionalRhs::Ternary(then_expr, else_expr)) => ExprT::Cond(
                            lhs.to_rvalue(),
                            then_expr.to_rvalue(),
                            else_expr.to_rvalue(),
                        )
                        .with_loc(loc)
                        .into(),
                        Some(ConditionalRhs::Implies(rhs)) => {
                            mk_binop(BinOp::Implies, lhs, rhs, loc)
                        }
                        None => lhs,
                    }
                })
        })
        .boxed();

        let constant_expression = conditional_expression;

        let expr = constant_expression;

        expr.padded_by(ws())
    })
}

fn location_of_source_infos(infos: &[Rc<SourceInfo>]) -> Option<Location> {
    let mut span_loc = None;
    for info in infos {
        if let SourceInfo::Original(tok_loc) = &**info {
            match &mut span_loc {
                None => span_loc = Some(tok_loc.clone()),
                Some(span_loc) => {
                    if tok_loc.file_name == span_loc.file_name {
                        span_loc.range = span_loc.range.union(&tok_loc.range)
                    }
                }
            }
        }
    }
    span_loc
}

struct TokenSI {
    source_infos: Vec<Rc<SourceInfo>>,
    fallback: Rc<SourceInfo>,
}

impl SourceInfoForTokens for TokenSI {
    fn resolve_source_info(&self, span: &SimpleSpan) -> Rc<SourceInfo> {
        if span.end >= self.source_infos.len() {
            return self.fallback.clone();
        }
        if span.start == span.end {
            return self.source_infos[span.start].clone();
        }
        let infos = &self.source_infos[span.start..span.end];
        if let [info] = infos {
            return info.clone();
        }
        match location_of_source_infos(infos) {
            Some(span_loc) => Rc::new(SourceInfo::Original(span_loc)),
            None => self.fallback.clone(),
        }
    }

    fn resolve_error_location(&self, span: &SimpleSpan) -> Location {
        if span.end >= self.source_infos.len() {
            return self.fallback.location().clone();
        }
        if span.start == span.end {
            if let SourceInfo::Original(loc) = &*self.source_infos[span.start] {
                return loc.clone();
            }
        }
        let infos = &self.source_infos[span.start..span.end];
        if let [info] = infos {
            if let SourceInfo::Original(loc) = &**info {
                return loc.clone();
            }
        }
        location_of_source_infos(infos).unwrap_or_else(|| self.fallback.location().clone())
    }
}

struct RelexedTokens<'a> {
    tokens: Vec<(Token<'a>, SimpleSpan)>,
    source_infos: Vec<Rc<SourceInfo>>,
}

fn relex_inline_code<'a>(diagnostics: &mut Diagnostics, code: &'a InlineCode) -> RelexedTokens<'a> {
    let mut tokens: Vec<(Token, SimpleSpan)> = vec![];
    let mut source_infos: Vec<Rc<SourceInfo>> = vec![];
    for (
        i,
        CodeToken {
            before,
            text: Ast { loc, val: token },
            ..
        },
    ) in code.tokens.iter().enumerate()
    {
        if !before.is_empty() {
            tokens.push((Token::Whitespace, (i..i).into()))
        }
        // Split tokens starting with '$' (clang merges $ident into one token)
        if token.starts_with('$') && token.len() > 1 {
            tokens.push((Token::Punct(Punct::Dollar), (i..i).into()));
            let rest = &token[1..];
            // Handle $`ident (tick antiquotation): split into $ + ` + ident
            if rest.starts_with('`') && rest.len() > 1 {
                tokens.push((Token::Punct(Punct::Backtick), (i..i).into()));
                let ident_part = &rest[1..];
                let result = lex_core_token().parse(ident_part);
                diagnostics
                    .diags
                    .extend(result.errors().map(|err| Diagnostic {
                        loc: loc.location().clone(),
                        level: DiagnosticLevel::Error,
                        msg: format!("{}", err),
                    }));
                tokens.push((
                    *result.output().unwrap_or(&Token::Error),
                    (i..(i + 1)).into(),
                ));
            } else {
                let result = lex_core_token().parse(rest);
                diagnostics
                    .diags
                    .extend(result.errors().map(|err| Diagnostic {
                        loc: loc.location().clone(),
                        level: DiagnosticLevel::Error,
                        msg: format!("{}", err),
                    }));
                tokens.push((
                    *result.output().unwrap_or(&Token::Error),
                    (i..(i + 1)).into(),
                ));
            }
        } else if token.ends_with('$') && token.len() > 1 {
            // Handle ident$ (e.g., "foo$" from "foo$`bar"): split into ident + $
            let ident_part = &token[..token.len() - 1];
            let result = lex_core_token().parse(ident_part);
            diagnostics
                .diags
                .extend(result.errors().map(|err| Diagnostic {
                    loc: loc.location().clone(),
                    level: DiagnosticLevel::Error,
                    msg: format!("{}", err),
                }));
            tokens.push((
                *result.output().unwrap_or(&Token::Error),
                (i..(i + 1)).into(),
            ));
            tokens.push((Token::Punct(Punct::Dollar), (i..i).into()));
        } else {
            let result = lex_core_token().parse(token);
            diagnostics
                .diags
                .extend(result.errors().map(|err| Diagnostic {
                    loc: loc.location().clone(),
                    level: DiagnosticLevel::Error,
                    msg: format!("{}", err),
                }));
            tokens.push((
                *result.output().unwrap_or(&Token::Error),
                (i..(i + 1)).into(),
            ));
        }
        source_infos.push(loc.clone());
    }
    RelexedTokens {
        tokens,
        source_infos,
    }
}

pub fn parse_expr(
    diagnostics: &mut Diagnostics,
    fallback_loc: &Rc<SourceInfo>,
    code: &InlineCode,
    snippets: &SnippetMap,
    spec_ctx: &SpecContext,
) -> Rc<crate::ir::Expr> {
    let RelexedTokens {
        tokens,
        source_infos,
    } = relex_inline_code(diagnostics, code);
    let source_infos = TokenSI {
        source_infos,
        fallback: fallback_loc.clone(),
    };
    let diags_cell = RefCell::new(Diagnostics::empty());
    let result = expr_parser(snippets, &source_infos, spec_ctx, &diags_cell).parse(IterInput::new(
        tokens.iter().map(Clone::clone),
        (tokens.len()..tokens.len()).into(),
    ));
    let output = match result.output() {
        Some(output) => output.clone().to_rvalue(),
        None => {
            ExprT::Error(TypeT::Error.with_loc(fallback_loc.clone())).with_loc(fallback_loc.clone())
        }
    };
    let errors: Vec<Diagnostic> = result
        .errors()
        .map(|err| Diagnostic {
            loc: source_infos.resolve_error_location(err.span()),
            level: DiagnosticLevel::Error,
            msg: format!("{}", err),
        })
        .collect();
    drop(result);
    diagnostics.merge(diags_cell.into_inner());
    diagnostics.diags.extend(errors);
    output
}

fn parse_type_inner(
    diagnostics: &mut Diagnostics,
    fallback_loc: &Rc<SourceInfo>,
    code: &InlineCode,
    spec_ctx: &SpecContext,
) -> Rc<crate::ir::Type> {
    let RelexedTokens {
        tokens,
        source_infos,
    } = relex_inline_code(diagnostics, code);
    let source_infos = TokenSI {
        source_infos,
        fallback: fallback_loc.clone(),
    };
    let result = type_parser(&source_infos, spec_ctx).parse(IterInput::new(
        tokens.iter().map(Clone::clone),
        (tokens.len()..tokens.len()).into(),
    ));
    match result.output() {
        Some(output) => output.clone(),
        None => {
            diagnostics
                .diags
                .extend(result.errors().map(|err| Diagnostic {
                    loc: source_infos.resolve_error_location(err.span()),
                    level: DiagnosticLevel::Error,
                    msg: format!("{}", err),
                }));
            TypeT::Error.with_loc(fallback_loc.clone())
        }
    }
}

/// Parse a `_type` name: expects a single identifier.
pub fn parse_type_name(
    diagnostics: &mut Diagnostics,
    fallback_loc: &Rc<SourceInfo>,
    code: &InlineCode,
) -> Option<Rc<Ident>> {
    if code.tokens.len() == 1 {
        let text = &code.tokens[0].text;
        // Validate it looks like an identifier (non-empty, starts with letter/underscore)
        let s: &str = &text.val;
        if !s.is_empty()
            && s.chars()
                .next()
                .map_or(false, |c| c.is_alphabetic() || c == '_')
        {
            return Some(text.val.clone().with_loc(text.loc.clone()));
        }
    }
    diagnostics.diags.push(Diagnostic {
        loc: fallback_loc.location().clone(),
        level: DiagnosticLevel::Error,
        msg: "in _type: expected a single identifier as type name".into(),
    });
    None
}

/// Parse a `_ghost_arg` snippet of the form: `type_name var_name`
/// Returns (var_name, var_type) or None on parse error.
pub fn parse_ghost_arg_binding(
    diagnostics: &mut Diagnostics,
    fallback_loc: &Rc<SourceInfo>,
    code: &InlineCode,
    spec_ctx: &SpecContext,
) -> Option<(Rc<Ident>, Rc<Type>)> {
    let RelexedTokens {
        tokens,
        source_infos,
    } = relex_inline_code(diagnostics, code);
    let source_infos = TokenSI {
        source_infos,
        fallback: fallback_loc.clone(),
    };

    let name = select! { Token::Ident(ident) => ident }
        .map_with(|ident, e| {
            Rc::<str>::from(ident).with_loc(source_infos.resolve_source_info(&e.span()))
        })
        .padded_by(ws());
    let binding_parser = type_parser(&source_infos, spec_ctx)
        .then(name)
        .map(|(ty, var_name)| (var_name, ty));

    let result = binding_parser.parse(IterInput::new(
        tokens.iter().map(Clone::clone),
        (tokens.len()..tokens.len()).into(),
    ));

    match result.output() {
        Some(output) => Some(output.clone()),
        None => {
            diagnostics
                .diags
                .extend(result.errors().map(|err| Diagnostic {
                    loc: source_infos.resolve_error_location(err.span()),
                    level: DiagnosticLevel::Error,
                    msg: format!("in _ghost_arg: {}", err),
                }));
            None
        }
    }
}

/// Parse a `_refine_value` binding snippet of the form: `type_name binding_name`
/// Returns (binding_name, binding_type) or None on parse error.
pub fn parse_refine_value_binding(
    diagnostics: &mut Diagnostics,
    fallback_loc: &Rc<SourceInfo>,
    code: &InlineCode,
    spec_ctx: &SpecContext,
) -> Option<(Rc<Ident>, Rc<Type>)> {
    // Expect exactly two tokens: type_name and binding_name
    if code.tokens.len() == 2 {
        let type_tok = &code.tokens[0].text;
        let name_tok = &code.tokens[1].text;
        let type_str: &str = &type_tok.val;
        let name_str: &str = &name_tok.val;
        if !type_str.is_empty()
            && type_str
                .chars()
                .next()
                .map_or(false, |c| c.is_alphabetic() || c == '_')
            && !name_str.is_empty()
            && name_str
                .chars()
                .next()
                .map_or(false, |c| c.is_alphabetic() || c == '_')
        {
            let binding_name = name_tok.val.clone().with_loc(name_tok.loc.clone());
            let type_ident = type_tok.val.clone().with_loc(type_tok.loc.clone());
            if spec_ctx.hides_type(type_str) {
                diagnostics.diags.push(Diagnostic {
                    loc: type_tok.loc.location().clone(),
                    level: DiagnosticLevel::Error,
                    msg: format!("in _refine_value: `{type_str}` is not a type here"),
                });
                return None;
            }
            let binding_type = spec_ctx
                .typedef(type_str)
                .unwrap_or(TypeT::TypeRef(TypeRefKind::Typedef(type_ident)))
                .with_loc(type_tok.loc.clone());
            return Some((binding_name, binding_type));
        }
    }
    diagnostics.diags.push(Diagnostic {
        loc: fallback_loc.location().clone(),
        level: DiagnosticLevel::Error,
        msg: "in _refine_value: expected `type_name binding_name`".into(),
    });
    None
}

/// Parse a `_let` signature of the form: `_slprop foo(_array bool *r, _specnat n) _requires(...) _ensures(...)`
/// Returns (name, return_type, params, requires, ensures) or None on parse error.
pub fn parse_let_signature(
    diagnostics: &mut Diagnostics,
    fallback_loc: &Rc<SourceInfo>,
    code: &InlineCode,
    snippets: &SnippetMap,
    spec_ctx: &SpecContext,
) -> Option<(Rc<Ident>, Rc<Type>, Vec<FnArg>, Exprs, Exprs)> {
    let RelexedTokens {
        tokens,
        source_infos,
    } = relex_inline_code(diagnostics, code);
    let source_infos = TokenSI {
        source_infos,
        fallback: fallback_loc.clone(),
    };

    // Build the parser for the signature
    let diags_cell = RefCell::new(Diagnostics::empty());
    let sig_parser = let_signature_parser(snippets, &source_infos, spec_ctx, &diags_cell);

    let result = sig_parser.parse(IterInput::new(
        tokens.iter().map(Clone::clone),
        (tokens.len()..tokens.len()).into(),
    ));

    let output = match result.output() {
        Some(output) => Some(output.clone()),
        None => {
            diagnostics
                .diags
                .extend(result.errors().map(|err| Diagnostic {
                    loc: source_infos.resolve_error_location(err.span()),
                    level: DiagnosticLevel::Error,
                    msg: format!("in _let signature: {}", err),
                }));
            None
        }
    };
    drop(result);
    drop(sig_parser);
    diagnostics.merge(diags_cell.into_inner());
    output
}

fn let_signature_parser<
    'tokens,
    'src: 'tokens,
    I: ValueInput<'tokens, Token = Token<'src>, Span = SimpleSpan>,
    SIFT: SourceInfoForTokens,
>(
    snippets: &'src SnippetMap,
    sift: &'src SIFT,
    spec_ctx: &'src SpecContext,
    diags: &'src RefCell<Diagnostics>,
) -> impl Parser<'tokens, I, (Rc<Ident>, Rc<Type>, Vec<FnArg>, Exprs, Exprs), Extra<'tokens, 'src>>
{
    let ret_type = type_parser(sift, spec_ctx);

    let fn_name = select! { Token::Ident(ident) => ident }
        .map_with(|ident, e| {
            Rc::new(Ast {
                val: Rc::<str>::from(ident),
                loc: sift.resolve_source_info(&e.span()),
            })
        })
        .padded_by(ws());

    // Parameter mode annotations
    let param_mode = select! {
        Token::Ident("_plain") => ParamMode::Const,
        Token::Ident("const") => ParamMode::Const,
        Token::Ident("_consumes") => ParamMode::Consumed,
        Token::Ident("_out") => ParamMode::Out,
    }
    .padded_by(ws());

    // Nullable modifier
    let nullable = select! {
        Token::Ident("_nullable") => (),
    }
    .padded_by(ws());

    // Pointer kind annotations
    let pointer_kind = select! {
        Token::Ident("_array") => PointerKind::Array,
        Token::Ident("_arrayptr") => PointerKind::ArrayPtr,
    }
    .padded_by(ws());

    // A single parameter: [mode] [_nullable] [ptr_kind] type [name]
    let param = param_mode
        .or_not()
        .then(nullable.or_not())
        .then(pointer_kind.or_not())
        .then(type_parser(sift, spec_ctx))
        .then(
            select! { Token::Ident(ident) => ident }
                .map_with(|ident, e| {
                    Rc::new(Ast {
                        val: Rc::<str>::from(ident),
                        loc: sift.resolve_source_info(&e.span()),
                    })
                })
                .padded_by(ws())
                .or_not(),
        )
        .map(
            |((((mode_opt, nullable_opt), ptr_kind_opt), ty), name_opt)| {
                let mode = mode_opt.unwrap_or(ParamMode::Regular);
                // If a pointer kind annotation was given, override the pointer kind in the type
                let ty = if let Some(ptr_kind) = ptr_kind_opt {
                    match &ty.val {
                        TypeT::Pointer(inner, _) => {
                            let inner = match ptr_kind {
                                PointerKind::Array | PointerKind::ArrayPtr => array_elem(inner),
                                _ => inner.clone(),
                            };
                            TypeT::Pointer(inner, ptr_kind).with_loc(ty.loc.clone())
                        }
                        _ => ty,
                    }
                } else {
                    ty
                };
                // Wrap the type in a transparent Nullable marker if requested
                let ty = if nullable_opt.is_some() {
                    TypeT::Nullable(ty.clone()).with_loc(ty.loc.clone())
                } else {
                    ty
                };
                FnArg {
                    name: name_opt,
                    ty,
                    mode,
                    cursor_from: None,
                    c_mutable: false,
                    leads_to_void: false,
                }
            },
        );

    let params = param
        .separated_by(punct(Punct::Comma))
        .allow_trailing()
        .collect::<Vec<_>>()
        .delimited_by(punct(Punct::LParen), punct(Punct::RParen));

    // requires(expr) and ensures(expr) clauses (no underscore to avoid macro expansion)
    let requires_clause = select! {
        Token::Ident("requires") => (),
        Token::Ident("_requires") => (),
    }
    .padded_by(ws())
    .ignore_then(
        expr_parser(snippets, sift, spec_ctx, diags)
            .map(|e| e.to_rvalue())
            .delimited_by(punct(Punct::LParen), punct(Punct::RParen)),
    );

    let ensures_clause = select! {
        Token::Ident("ensures") => (),
        Token::Ident("_ensures") => (),
    }
    .padded_by(ws())
    .ignore_then(
        expr_parser(snippets, sift, spec_ctx, diags)
            .map(|e| e.to_rvalue())
            .delimited_by(punct(Punct::LParen), punct(Punct::RParen)),
    );

    ret_type
        .then(fn_name)
        .then(params)
        .then(requires_clause.repeated().collect::<Vec<_>>())
        .then(ensures_clause.repeated().collect::<Vec<_>>())
        .map(|((((ret_ty, name), params), requires), ensures)| {
            (name, ret_ty, params, requires, ensures)
        })
}

pub fn process_inline_pulse(
    diagnostics: &mut Diagnostics,
    fallback_loc: &Rc<SourceInfo>,
    code: &InlineCode,
    snippets: &SnippetMap,
    spec_ctx: &SpecContext,
) -> InlinePulseCode {
    // The top-level relex only classifies tokens to locate antiquotations;
    // verbatim Pulse tokens are emitted unchanged, so their lexer errors are
    // spurious and must not be reported. Diagnostics for antiquotation *content*
    // are surfaced separately by the parse_expr / parse_type calls below.
    let mut relex_diags = Diagnostics::empty();
    let RelexedTokens {
        tokens: relexed,
        source_infos: _,
    } = relex_inline_code(&mut relex_diags, code);

    // Intermediate representation: chumsky parser produces token index ranges,
    // then we post-process to parse antiquotation inner expressions.
    #[derive(Debug, Clone)]
    enum RawToken {
        Verbatim(SimpleSpan),
        Antiquot {
            is_lvalue: bool,
            dollar_span: SimpleSpan,
            body_span: SimpleSpan,
        },
        TypeAntiquot {
            dollar_span: SimpleSpan,
            body_span: SimpleSpan,
        },
        FieldAntiquot {
            dollar_span: SimpleSpan,
            body_span: SimpleSpan,
        },
        AuxFnAntiquot {
            dollar_span: SimpleSpan,
            body_span: SimpleSpan,
            kind: AuxFnKind,
        },
        DeclareAntiquot {
            dollar_span: SimpleSpan,
            body_span: SimpleSpan,
        },
        TickAntiquot {
            first_span: SimpleSpan,
            result_text: String,
        },
        WitnessAntiquot {
            dollar_span: SimpleSpan,
        },
        ArgAntiquot {
            dollar_span: SimpleSpan,
            body_span: SimpleSpan,
        },
    }

    // Balanced parentheses: matches everything between ( and ), handling nesting.
    let balanced_inner = recursive(|inner: Recursive<dyn Parser<_, _, Extra<'_, '_>>>| {
        choice((
            any()
                .filter(|t: &Token| {
                    *t != Token::Punct(Punct::LParen) && *t != Token::Punct(Punct::RParen)
                })
                .ignored(),
            just(Token::Punct(Punct::LParen))
                .ignored()
                .then(inner)
                .then(just(Token::Punct(Punct::RParen)).ignored())
                .ignored(),
        ))
        .repeated()
        .ignored()
        .map_with(|_, extra| extra.span())
    });

    let antiquot = just(Token::Punct(Punct::Dollar))
        .map_with(|_, extra| extra.span())
        .then(
            just(Token::Punct(Punct::Amp))
                .or_not()
                .map(|amp| amp.is_some()),
        )
        .then_ignore(just(Token::Punct(Punct::LParen)))
        .then(balanced_inner.clone())
        .then_ignore(just(Token::Punct(Punct::RParen)))
        .map(|((dollar_span, is_lvalue), body_span)| RawToken::Antiquot {
            is_lvalue,
            dollar_span,
            body_span,
        });

    let dollar_keyword = |kw| {
        just(Token::Punct(Punct::Dollar))
            .map_with(|_, extra| extra.span())
            .then_ignore(just(Token::Ident(kw)))
            .then_ignore(just(Token::Punct(Punct::LParen)))
            .then(balanced_inner.clone())
            .then_ignore(just(Token::Punct(Punct::RParen)))
    };

    let type_antiquot =
        dollar_keyword("type").map(|(dollar_span, body_span)| RawToken::TypeAntiquot {
            dollar_span,
            body_span,
        });

    let field_antiquot =
        dollar_keyword("field").map(|(dollar_span, body_span)| RawToken::FieldAntiquot {
            dollar_span,
            body_span,
        });

    // `$arg(k)`: the k-th argument of the call a `pal_at_call` hint is
    // attached to. It is text the lexer alone produces, which the emitter
    // replaces at that call and rejects anywhere else.
    let arg_antiquot =
        dollar_keyword("arg").map(|(dollar_span, body_span)| RawToken::ArgAntiquot {
            dollar_span,
            body_span,
        });

    let declare_antiquot =
        dollar_keyword("declare").map(|(dollar_span, body_span)| RawToken::DeclareAntiquot {
            dollar_span,
            body_span,
        });

    // $unfold-uninit(...) and $fold-uninit(...) need special handling since "-" is a separate token
    let dollar_keyword_uninit = |kw| {
        just(Token::Punct(Punct::Dollar))
            .map_with(|_, extra| extra.span())
            .then_ignore(just(Token::Ident(kw)))
            .then_ignore(just(Token::Punct(Punct::Dash)))
            .then_ignore(just(Token::Ident("uninit")))
            .then_ignore(just(Token::Punct(Punct::LParen)))
            .then(balanced_inner.clone())
            .then_ignore(just(Token::Punct(Punct::RParen)))
    };

    let unfold_antiquot =
        dollar_keyword("unfold").map(|(dollar_span, body_span)| RawToken::AuxFnAntiquot {
            dollar_span,
            body_span,
            kind: AuxFnKind::Unfold,
        });

    let fold_antiquot =
        dollar_keyword("fold").map(|(dollar_span, body_span)| RawToken::AuxFnAntiquot {
            dollar_span,
            body_span,
            kind: AuxFnKind::Fold,
        });

    let activate_antiquot =
        dollar_keyword("activate").map(|(dollar_span, body_span)| RawToken::AuxFnAntiquot {
            dollar_span,
            body_span,
            kind: AuxFnKind::Activate,
        });

    let unfold_uninit_antiquot =
        dollar_keyword_uninit("unfold").map(|(dollar_span, body_span)| RawToken::AuxFnAntiquot {
            dollar_span,
            body_span,
            kind: AuxFnKind::UnfoldUninit,
        });

    let fold_uninit_antiquot =
        dollar_keyword_uninit("fold").map(|(dollar_span, body_span)| RawToken::AuxFnAntiquot {
            dollar_span,
            body_span,
            kind: AuxFnKind::FoldUninit,
        });

    // `$witness` takes no parenthesised argument: unlike the others it names a
    // term rather than a type, and the term is the rest of the statement.
    let witness_antiquot = just(Token::Punct(Punct::Dollar))
        .map_with(|_, extra| extra.span())
        .then_ignore(just(Token::Ident("witness")))
        .map(|dollar_span| RawToken::WitnessAntiquot { dollar_span });

    let scattered_antiquot =
        dollar_keyword("scattered").map(|(dollar_span, body_span)| RawToken::AuxFnAntiquot {
            dollar_span,
            body_span,
            kind: AuxFnKind::Scattered,
        });

    let gathered_antiquot =
        dollar_keyword("gathered").map(|(dollar_span, body_span)| RawToken::AuxFnAntiquot {
            dollar_span,
            body_span,
            kind: AuxFnKind::Gathered,
        });

    let released_antiquot =
        dollar_keyword("released").map(|(dollar_span, body_span)| RawToken::AuxFnAntiquot {
            dollar_span,
            body_span,
            kind: AuxFnKind::Released,
        });

    // $`ident → emits 'ident (F* implicit/ticked argument)
    let tick_antiquot = just(Token::Punct(Punct::Dollar))
        .map_with(|_, extra| extra.span())
        .then_ignore(just(Token::Punct(Punct::Backtick)))
        .then(select! { Token::Ident(id) => id })
        .map(|(dollar_span, ident)| RawToken::TickAntiquot {
            first_span: dollar_span,
            result_text: format!("'{}", ident),
        });

    // ident$`ident or ident$` → emits ident'ident or ident'
    let ident_tick_antiquot = select! { Token::Ident(id) => id }
        .map_with(|id, extra| (id, extra.span()))
        .then_ignore(just(Token::Punct(Punct::Dollar)))
        .then_ignore(just(Token::Punct(Punct::Backtick)))
        .then(select! { Token::Ident(id) => id }.or_not())
        .map(|((prefix, first_span), suffix)| RawToken::TickAntiquot {
            first_span,
            result_text: match suffix {
                Some(s) => format!("{}'{}", prefix, s),
                None => format!("{}'", prefix),
            },
        });

    let verbatim = any()
        .filter(|t: &Token| *t != Token::Whitespace)
        .map_with(|_, extra| RawToken::Verbatim(extra.span()));

    let inline_pulse_parser = choice((
        type_antiquot,
        field_antiquot,
        declare_antiquot,
        arg_antiquot,
        unfold_uninit_antiquot,
        fold_uninit_antiquot,
        unfold_antiquot,
        fold_antiquot,
        activate_antiquot,
        scattered_antiquot,
        gathered_antiquot,
        released_antiquot,
        witness_antiquot,
        ident_tick_antiquot,
        tick_antiquot,
        antiquot,
        verbatim,
    ))
    .padded_by(ws())
    .repeated()
    .collect::<Vec<_>>();

    let parse_result = inline_pulse_parser.parse(IterInput::new(
        relexed.iter().map(Clone::clone),
        (relexed.len()..relexed.len()).into(),
    ));

    let raw_tokens = parse_result.output().cloned().unwrap_or_default();

    // Post-process: convert RawTokens to InlinePulseTokens
    let result = raw_tokens
        .into_iter()
        .map(|raw| match raw {
            RawToken::Verbatim(span) => {
                let mut ct = code.tokens[span.start].clone();
                // If the relexer merged tokens (e.g., EqEq+Gt → EqEqGt),
                // the span covers multiple original tokens; reconstruct text.
                if span.end > span.start + 1 || ct.pulse.is_some() {
                    let merged: String = (span.start..span.end)
                        .map(|i| {
                            let t = &code.tokens[i];
                            t.pulse.as_deref().unwrap_or(&t.text.val)
                        })
                        .collect();
                    ct.text = Ast {
                        val: Rc::from(merged.as_str()),
                        loc: ct.text.loc.clone(),
                    };
                }
                InlinePulseToken::Verbatim(ct)
            }
            RawToken::Antiquot {
                is_lvalue,
                dollar_span,
                body_span,
            } => {
                let before = code.tokens[dollar_span.start].before;
                let inner_code = InlineCode {
                    tokens: code.tokens[body_span.start..body_span.end].to_vec(),
                };
                let expr = parse_expr(diagnostics, fallback_loc, &inner_code, snippets, spec_ctx);
                if is_lvalue {
                    InlinePulseToken::LValueAntiquot { before, expr }
                } else {
                    InlinePulseToken::RValueAntiquot { before, expr }
                }
            }
            RawToken::WitnessAntiquot { dollar_span } => {
                InlinePulseToken::WitnessAntiquot(code.tokens[dollar_span.start].clone())
            }
            RawToken::ArgAntiquot {
                dollar_span,
                body_span,
            } => {
                let ct = &code.tokens[dollar_span.start];
                let k: String = (body_span.start..body_span.end)
                    .map(|i| code.tokens[i].text.val.as_ref())
                    .collect();
                InlinePulseToken::Verbatim(CodeToken {
                    before: ct.before,
                    text: Ast {
                        val: Rc::from(format!("$arg({})", k.trim()).as_str()),
                        loc: ct.text.loc.clone(),
                    },
                    pulse: None,
                })
            }
            RawToken::TypeAntiquot {
                dollar_span,
                body_span,
            } => {
                let before = code.tokens[dollar_span.start].before;
                let inner_code = InlineCode {
                    tokens: code.tokens[body_span.start..body_span.end].to_vec(),
                };
                let ty = parse_type_inner(diagnostics, fallback_loc, &inner_code, spec_ctx);
                InlinePulseToken::TypeAntiquot { before, ty }
            }
            RawToken::FieldAntiquot {
                dollar_span,
                body_span,
            } => {
                let before = code.tokens[dollar_span.start].before;
                let inner_code = InlineCode {
                    tokens: code.tokens[body_span.start..body_span.end].to_vec(),
                };
                let RelexedTokens {
                    tokens: inner_relexed,
                    source_infos: inner_si,
                } = relex_inline_code(diagnostics, &inner_code);
                let inner_sift = TokenSI {
                    source_infos: inner_si,
                    fallback: fallback_loc.clone(),
                };
                let mk_ident = select! { Token::Ident(ident) => ident }
                    .map_with(|ident, e| {
                        Rc::<str>::from(ident).with_loc(inner_sift.resolve_source_info(&e.span()))
                    })
                    .padded_by(ws());
                let field_parser = type_parser(&inner_sift, spec_ctx)
                    .then_ignore(just(Token::Punct(Punct::ColonColon)))
                    .then(mk_ident);
                let result = field_parser.parse(IterInput::new(
                    inner_relexed.iter().map(Clone::clone),
                    (inner_relexed.len()..inner_relexed.len()).into(),
                ));
                match result.output() {
                    Some((ty, f)) => InlinePulseToken::FieldAntiquot {
                        before,
                        ty: ty.clone(),
                        field_name: f.clone(),
                    },
                    _ => InlinePulseToken::Verbatim(code.tokens[dollar_span.start].clone()),
                }
            }
            RawToken::AuxFnAntiquot {
                dollar_span,
                body_span,
                kind,
            } => {
                let before = code.tokens[dollar_span.start].before;
                let inner_code = InlineCode {
                    tokens: code.tokens[body_span.start..body_span.end].to_vec(),
                };
                let RelexedTokens {
                    tokens: inner_relexed,
                    source_infos: inner_si,
                } = relex_inline_code(diagnostics, &inner_code);
                let inner_sift = TokenSI {
                    source_infos: inner_si,
                    fallback: fallback_loc.clone(),
                };
                let mk_ident = select! { Token::Ident(ident) => ident }
                    .map_with(|ident, e| {
                        Rc::<str>::from(ident).with_loc(inner_sift.resolve_source_info(&e.span()))
                    })
                    .padded_by(ws());
                // Try parsing as type::field first, fall back to just type
                let with_field_parser = type_parser(&inner_sift, spec_ctx)
                    .then_ignore(just(Token::Punct(Punct::ColonColon)))
                    .then(mk_ident)
                    .map(|(ty, f)| (ty, Some(f)));
                let without_field_parser = type_parser(&inner_sift, spec_ctx).map(|ty| (ty, None));
                let aux_parser = with_field_parser.or(without_field_parser);
                let result = aux_parser.parse(IterInput::new(
                    inner_relexed.iter().map(Clone::clone),
                    (inner_relexed.len()..inner_relexed.len()).into(),
                ));
                match result.output() {
                    Some((ty, field_name)) => InlinePulseToken::AuxFnAntiquot {
                        before,
                        ty: ty.clone(),
                        field_name: field_name.clone(),
                        kind,
                    },
                    _ => InlinePulseToken::Verbatim(code.tokens[dollar_span.start].clone()),
                }
            }
            RawToken::DeclareAntiquot {
                dollar_span,
                body_span,
            } => {
                let before = code.tokens[dollar_span.start].before;
                let inner_code = InlineCode {
                    tokens: code.tokens[body_span.start..body_span.end].to_vec(),
                };
                // Parse as type followed by identifier
                let RelexedTokens {
                    tokens: inner_relexed,
                    source_infos: inner_si,
                } = relex_inline_code(diagnostics, &inner_code);
                let inner_sift = TokenSI {
                    source_infos: inner_si,
                    fallback: fallback_loc.clone(),
                };
                let decl_parser = type_parser(&inner_sift, spec_ctx).then(
                    select! { Token::Ident(ident) => ident }
                        .map_with(|ident, e| {
                            Rc::<str>::from(ident)
                                .with_loc(inner_sift.resolve_source_info(&e.span()))
                        })
                        .padded_by(ws()),
                );
                let result = decl_parser.parse(IterInput::new(
                    inner_relexed.iter().map(Clone::clone),
                    (inner_relexed.len()..inner_relexed.len()).into(),
                ));
                match result.output() {
                    Some((ty, ident)) => InlinePulseToken::Declare {
                        ident: ident.clone(),
                        ty: ty.clone(),
                    },
                    None => {
                        // Fallback: emit nothing
                        let _ = before;
                        InlinePulseToken::Verbatim(code.tokens[dollar_span.start].clone())
                    }
                }
            }
            RawToken::TickAntiquot {
                first_span,
                result_text,
            } => {
                let ct = &code.tokens[first_span.start];
                InlinePulseToken::Verbatim(CodeToken {
                    before: ct.before,
                    text: Ast {
                        val: Rc::from(result_text.as_str()),
                        loc: ct.text.loc.clone(),
                    },
                    pulse: None,
                })
            }
        })
        .collect();

    InlinePulseCode { tokens: result }
}
