use num_bigint::BigInt;
use std::fmt::{Debug, Display};
use std::hash::{Hash, Hasher};
use std::rc::Rc;
pub mod pretty;

#[derive(Debug, PartialEq, Eq, Hash, Clone, Copy, PartialOrd, Ord)]
pub struct Position {
    pub line: u32,
    pub character: u32,
}

#[derive(PartialEq, Eq, Hash, Clone, Copy)]
pub struct Range {
    pub start: Position,
    pub end: Position,
}

impl Range {
    pub fn union(&self, other: &Range) -> Range {
        Range {
            start: self.start.min(other.start),
            end: self.end.max(other.end),
        }
    }
}

impl Display for Range {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(
            f,
            "{}:{}-{}:{}",
            self.start.line, self.start.character, self.end.line, self.end.character
        )
    }
}

impl Debug for Range {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        Display::fmt(&self, f)
    }
}

#[derive(PartialEq, Eq, Hash, Clone)]
pub struct Location {
    pub file_name: Rc<str>,
    pub range: Range,
}

impl Display for Location {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{}:{:#?}", self.file_name, self.range)
    }
}

impl Debug for Location {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        Display::fmt(&self, f)
    }
}

#[derive(PartialEq, Eq, Hash, Clone)]
pub enum SourceInfo {
    Original(Location),
    Fallback(Location),
}

impl SourceInfo {
    pub fn location(&self) -> &Location {
        match self {
            SourceInfo::Original(location) => location,
            SourceInfo::Fallback(location) => location,
        }
    }
}

impl Debug for SourceInfo {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Self::Original(loc) => write!(f, "Original({:#?})", loc),
            Self::Fallback(loc) => write!(f, "Fallback({:#?})", loc),
        }
    }
}

#[derive(Clone)]
pub struct Ast<T> {
    pub val: T,
    pub loc: Rc<SourceInfo>,
}

// `loc` is provenance, not identity: two nodes with the same `val` denote the
// same thing however they were written. Deriving these would compare `loc` at
// every level of the tree, so two specs that are identical apart from where
// they were written would never compare equal. `Hash` must agree with `Eq`.
impl<T: PartialEq> PartialEq for Ast<T> {
    fn eq(&self, other: &Self) -> bool {
        self.val == other.val
    }
}

impl<T: Eq> Eq for Ast<T> {}

impl<T: Hash> Hash for Ast<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.val.hash(state);
    }
}

impl<T> Ast<T> {
    pub fn reuse_loc<S>(&self, val: S) -> Ast<S> {
        Ast {
            loc: self.loc.clone(),
            val,
        }
    }
}

pub trait WithLoc: Sized {
    fn with_loc(self, loc: Rc<SourceInfo>) -> Rc<Ast<Self>> {
        Rc::new(self.with_loc_core(loc))
    }
    fn with_loc_core(self, loc: Rc<SourceInfo>) -> Ast<Self>;
}

impl<T> WithLoc for T {
    #[inline]
    fn with_loc_core(self, loc: Rc<SourceInfo>) -> Ast<Self> {
        Ast { val: self, loc }
    }
}

impl<T: Debug> Debug for Ast<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{:#?} @ {:#?}", self.val, self.loc)
    }
}

impl<T: Display> Display for Ast<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        self.val.fmt(f)
    }
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub enum PointerKind {
    Unknown,
    Ref,
    Array,
    ArrayPtr,
    /// An axiomatized, non-parametric raw pointer (`core_ref`). Used to break
    /// type/predicate cycles in (mutually) recursive structs: the pointee type
    /// is retained in the IR for documentation but is dropped on emission, and
    /// no automatic ownership predicate is generated. Introduced by `_core_ref`.
    Core,
}

pub type Type = Ast<TypeT>;
#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub enum TypeT {
    Void,
    Bool,
    Int {
        signed: bool,
        width: u32,
    },
    Float {
        width: u32,
    },
    SizeT,
    PtrdiffT,
    Pointer(Rc<Type>, PointerKind),
    /// C pointer-to-function type. `int (*)(int, int)` becomes
    /// `FnPtr { args: [int, int], ret: int }`.
    ///
    /// In the deep (physical) model a function-pointer value is stored as a real
    /// `Pulse.Lib.C.FuncPtr.func_ptr ARG RET` value, where `ARG` is the tupled
    /// argument type and `RET` the return type.
    FnPtr {
        args: Vec<Rc<Type>>,
        ret: Rc<Type>,
        /// Which parameters are `_out`: not part of the C type, but what a
        /// call through a pointer whose target is not known hands over.
        outs: OutParams,
    },
    /// Fixed-size C array type `T[N]`. Decays to `Pointer(T, Array)` in
    /// function parameters (handled by the decay pass).
    FixedArray(Rc<Type>, u64),
    /// Flexible (unsized) array member `T[]` appearing as the last field of a
    /// struct. Modeled inline as a ghost `array_spec T` in the struct's noeq
    /// record with no static length pin. An optional length refinement (e.g.
    /// relating it to a sibling `len` field) is attached via `_refines`, which
    /// wraps this in `RefineAlways`; emit lifts that relation into a `pure`
    /// fact in the struct predicate.
    FlexArray(Rc<Type>),

    SpecInt,
    SpecNat,
    SLProp,

    TypeRef(TypeRefKind),

    Refine(Rc<Type>, Rc<Expr>),
    RefineAlways(Rc<Type>, Rc<Expr>),
    /// Refinement that only applies to the uninit variant.
    RefineUninit(Rc<Type>, Rc<Expr>),
    /// Custom existential binding + predicate (init variant only).
    /// RefineValue(inner_type, binding_name, binding_type, predicate)
    RefineValue(Rc<Type>, Rc<Ident>, Rc<Type>, Rc<Expr>),
    Plain(Rc<Type>),

    /// Nullable pointer wrapper. Transparent to the F* type (emits the inner
    /// type unchanged), but the generated separation-logic prop is wrapped in
    /// `unless_null this (…)` so the resource is `emp` when the pointer is null.
    Nullable(Rc<Type>),

    /// `_pal_overread` on a pointer: a word read through it, or through a
    /// pointer stepped from it, may reach past the end of the byte array it
    /// walks, on the trusted assumption in `Pulse.Lib.C.Palow.Overread`.
    /// Transparent everywhere else.
    Overread(Rc<Type>),

    /// Placeholder for type inference (resolved during elaboration).
    Unknown,
    Error,
}

/// Which parameters of a function-pointer type are `_out`, empty where the
/// parameters as written are not known. It is not part of the type's
/// identity: C does not see it, and two declarations of one object may spell
/// the type with the parameters written out and without.
#[derive(Debug, Clone, Default)]
pub struct OutParams(pub Vec<bool>);

impl PartialEq for OutParams {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for OutParams {}

impl Hash for OutParams {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

/// The element type of an `_array`/`_arrayptr` pointer to `elem`. A `void *`
/// array (`memset`'s `dest`) is an array of bytes, `unsigned char` being the
/// type C lets any object's representation be read and written at.
pub fn array_elem(elem: &Rc<Type>) -> Rc<Type> {
    match elem.val {
        TypeT::Void => TypeT::Int {
            signed: false,
            width: 8,
        }
        .with_loc(elem.loc.clone()),
        _ => elem.clone(),
    }
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub enum TypeRefKind {
    Typedef(Rc<Ident>),
    Struct(Rc<Ident>),
    Union(Rc<Ident>),
}

impl TypeRefKind {
    // Equality ignoring positions
    pub fn alpha_eq(&self, b: &Self) -> bool {
        match (self, b) {
            (TypeRefKind::Typedef(a), TypeRefKind::Typedef(b))
            | (TypeRefKind::Struct(a), TypeRefKind::Struct(b))
            | (TypeRefKind::Union(a), TypeRefKind::Union(b)) => a.val == b.val,
            _ => false,
        }
    }
}

#[derive(Debug, PartialEq, Eq, Hash, Clone, Copy)]
pub enum UnOp {
    Not,
    Neg,
    BitNot,
}

impl UnOp {
    pub fn to_str(self) -> &'static str {
        match self {
            UnOp::Not => "!",
            UnOp::Neg => "-",
            UnOp::BitNot => "~",
        }
    }
}

impl Display for UnOp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.to_str())
    }
}

#[derive(Debug, PartialEq, Eq, Hash, Clone, Copy)]
pub enum BinOp {
    Eq,
    LEq,
    Lt,
    LogAnd,
    LogOr,
    Implies,
    Mul,
    Div,
    Mod,
    Add,
    Sub,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    /// GNU `a ?: b`: `a` if it is nonzero, else `b`.
    Elvis,
}

impl BinOp {
    pub fn to_str(self) -> &'static str {
        match self {
            BinOp::Eq => "==",
            BinOp::LEq => "<=",
            BinOp::Lt => "<",
            BinOp::LogAnd => "&&",
            BinOp::LogOr => "||",
            BinOp::Implies => "==>",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Mod => "%",
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::Elvis => "?:",
        }
    }
}

impl Display for BinOp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.to_str())
    }
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub enum VAttr {
    /// `array._length` — length of an array
    Length,
    /// `union.field._active` — whether the named field is active
    Active(Rc<Ident>),
}

pub type Expr = Ast<ExprT>;
pub type Exprs = Vec<Rc<Expr>>;
/// The SMT patterns of a quantifier: each `_trigger(e1, ..., en)` is one
/// multi-pattern, and several of them are alternatives. Empty when the source
/// gives none and the solver is left to choose.
pub type Triggers = Vec<Exprs>;
#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub enum ExprT {
    // LValue variants
    Var(Rc<Ident>),
    Deref(Rc<Expr>),
    Member(Rc<Expr>, Rc<Ident>),
    Index(Rc<Expr>, Rc<Expr>),

    // Virtual attribute (introduced by elab)
    VAttr(VAttr, Rc<Expr>),

    // RValue variants
    BoolLit(bool),
    IntLit(Rc<BigInt>, Rc<Type>),
    FloatLit(Rc<str>, Rc<Type>),
    Ref(Rc<Expr>),
    UnOp(UnOp, Rc<Expr>),
    BinOp(BinOp, Rc<Expr>, Rc<Expr>),
    FnCall(Rc<Ident>, Exprs),
    /// Reference to a named top-level C function used as a value (function-to-
    /// pointer decay `add` or address-of `&add`). In the deep model this becomes
    /// the concrete `Pulse.Lib.C.FuncPtr.of_fn (pre_of func_<name>__fp)
    /// (post_of func_<name>__fp) func_<name>__fp` value.
    FnRef(Rc<Ident>),
    /// Indirect call through a function-pointer value: `fptr(a, b)`. Holds the
    /// callee expression and the argument list. Emitted as a
    /// `Pulse.Lib.C.FuncPtr.call` through the read physical value, at the spec of
    /// the function the pointer currently holds.
    FnPtrCall(Rc<Expr>, Exprs),
    Cast(Rc<Expr>, Rc<Type>),
    /// `_container_of(ptr, struct T, field)` — recover a `ref` to the enclosing
    /// struct `T` from a `ref` to its `field` (the CONTAINING_RECORD / offsetof
    /// idiom). Holds the field pointer, the enclosing struct type, and the field
    /// name. Emitted as the generated `struct_T__field_container ptr`.
    ContainerOf(Rc<Expr>, Rc<Type>, Rc<Ident>),
    InlinePulse(Rc<InlinePulseCode>, Rc<Type>),
    Live(Rc<Expr>),
    /// `_unchanged(lv)`, in a postcondition: the bytes of the object `lv`
    /// names are the ones it had on entry, provenance and all. A bytewise
    /// frame, for storage a function does not interpret.
    Unchanged(Rc<Expr>),
    Old(Rc<Expr>),
    /// `_forall(T x, _trigger(..).., body)`: the bound variable, its type,
    /// the SMT patterns (see `Triggers`) and the body.
    Forall(Rc<Ident>, Rc<Type>, Triggers, Rc<Expr>),
    Exists(Rc<Ident>, Rc<Type>, Triggers, Rc<Expr>),
    StructInit(Rc<Ident>, Vec<(Rc<Ident>, Rc<Expr>)>),
    UnionInit(Rc<Ident>, Rc<Ident>, Rc<Expr>),
    /// Array initializer: element type + list of element values.
    /// Emitted as nested `array_spec_upd` on an `array_spec_zeroed` base.
    ArrayInit {
        elem_ty: Rc<Type>,
        elems: Vec<Rc<Expr>>,
        /// True for array literals with static storage duration (narrow
        /// string literals), false for automatic ones (initializer lists and
        /// compound literals).
        is_static: bool,
    },
    Malloc(Rc<Type>),
    MallocArray(Rc<Type>, Rc<Expr>),
    Calloc(Rc<Type>),
    CallocArray(Rc<Type>, Rc<Expr>),
    /// Flexible-array-member allocation `malloc(sizeof(struct S) + n*sizeof(E))`:
    /// the struct type `S` and the trailing array length `n`. Unlike `Malloc`,
    /// this threads `n` so the emitted allocator yields a struct whose flexible
    /// tail has length `n`. Emitted as the per-struct `struct_S__aux_malloc_flex`.
    MallocFlex(Rc<Type>, Rc<Expr>),
    /// Zeroing counterpart of `MallocFlex` for
    /// `calloc(1, sizeof(struct S) + n*sizeof(E))`. Emitted as
    /// `struct_S__aux_calloc_flex`; the flexible tail comes back zeroed.
    CallocFlex(Rc<Type>, Rc<Expr>),
    /// `memset(ptr, value, sizeof(T) * count)` — element type, destination
    /// pointer, fill value, and element count. Emitted as
    /// `Pulse.Lib.C.Array.memset`.
    Memset(Rc<Type>, Rc<Expr>, Rc<Expr>, Rc<Expr>),
    /// `memset(ptr, 0, sizeof(T))` — zeroing a single object of type `T`
    /// (struct, scalar, etc.) through `ptr`. Only the zero value is supported,
    /// for any type with a `has_zero_default` instance. Emitted as a whole
    /// object write `(*ptr) := zero_default`.
    MemsetZero(Rc<Type>, Rc<Expr>),
    /// `memset(ptr, c, sizeof(T))` with a nonzero byte `c` -- filling a
    /// single object of type `T` through `ptr`, such as a debug build's
    /// scribble over an object about to be rewritten. The bytes it leaves need
    /// not encode any value of `T` (a `bool` or an enum, say), so the object
    /// is uninitialized afterwards, and it must be uninitialized before:
    /// the fill needs its full ownership, and a value held for it is
    /// forgotten first.
    MemsetFill(Rc<Type>, Rc<Expr>, u8),
    Free(Rc<Expr>),
    PreIncr(Rc<Expr>),
    PostIncr(Rc<Expr>),
    PreDecr(Rc<Expr>),
    PostDecr(Rc<Expr>),
    Cond(Rc<Expr>, Rc<Expr>, Rc<Expr>),
    /// Assignment expression: assigns rhs to lhs, evaluates to rhs.
    /// Lowered to Assign statement + value in elab pass.
    AssignExpr(Rc<Expr>, Rc<Expr>),
    /// `(_ghost_stmt(code), e)`: the ghost step, then `e`.
    GhostSeq(Rc<InlinePulseCode>, Rc<Expr>),
    /// `sizeof(T)` — translated to an opaque `c_sizeof T` call where `T`
    /// is the F* type PAL uses to represent the C type being measured. A
    /// fixed-size array `T[N]` is measured as `c_sizeof (full_array_lspec T N)`,
    /// whose size is related to the element size by the `c_sizeof_array` axiom.
    SizeOf(Rc<Type>),
    /// `_Alignof(T)` / `__alignof__(T)` — translated to `c_alignof T`.
    AlignOf(Rc<Type>),
    Error(Rc<Type>),
}

pub type IdentT = str;
pub type Ident = Ast<Rc<IdentT>>;

pub type Stmt = Ast<StmtT>;
pub type Stmts = Vec<Rc<Stmt>>;

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct MatchBranch {
    pub patterns: Rc<Exprs>,
    pub body: Rc<Stmts>,
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub enum StmtT {
    Call(Rc<Expr>),
    Decl(Rc<Ident>, Rc<Type>),
    Let(Rc<Ident>, Rc<Type>, Rc<Expr>),
    DeclStackArray {
        name: Rc<Ident>,
        elem_type: Rc<Type>,
        size: Rc<Expr>,
    },
    Assign(Rc<Expr>, Rc<Expr>),
    If {
        cond: Rc<Expr>,
        then_branch: Rc<Stmts>,
        else_branch: Rc<Stmts>,
        ensures: Rc<Exprs>,
    },
    Match {
        scrutinee: Rc<Expr>,
        branches: Rc<Vec<Rc<MatchBranch>>>,
        default_branch: Rc<Stmts>,
        ensures: Rc<Exprs>,
    },
    While {
        cond: Rc<Expr>,
        inv: Rc<Exprs>,
        requires: Rc<Exprs>,
        ensures: Rc<Exprs>,
        body: Rc<Stmts>,
    },
    Break,
    Continue,
    Return(Option<Rc<Expr>>),
    Assert(Rc<Expr>),
    GhostStmt(Rc<InlinePulseCode>),
    /// The C scope of this local ends here. The frontend splices a nested block
    /// into the enclosing list, so this is what is left of its closing brace.
    /// Only a local whose address is taken gets one: nothing else can be
    /// reached once its name is out of scope.
    ScopeEnd(Rc<Ident>),
    Goto(Rc<Ident>),
    Label {
        name: Rc<Ident>,
        ensures: Rc<Exprs>,
    },
    GotoBlock {
        body: Rc<Stmts>,
        label: Rc<Ident>,
        ensures: Rc<Exprs>,
    },
    Error,
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct StructDefn {
    pub name: Rc<Ident>,
    /// The struct's self type wrapped in declaration-level PAL attributes.
    /// Keeping this tree on the definition lets every named use share one parse.
    pub refines: Rc<Type>,
    pub fields: Vec<Field>,
    pub eager_unfold_pred: bool,
    /// Pointer fields whose chain reaches `const` data: bit `k` is set when the
    /// pointee at depth `k + 1` is `const`.
    pub const_pointees: Vec<(Rc<str>, u32)>,
    /// The `_owning _nullable` fields: they own their pointee while not null.
    pub owning: Vec<Rc<Ident>>,
}

impl StructDefn {
    pub fn get_field(&self, name: &Ident) -> Option<Rc<Type>> {
        self.fields
            .iter()
            .find(|f| f.val.name().val == name.val)
            .map(|f| f.val.logical_type(&f.loc))
    }

    /// Whether this struct has a flexible array member (a trailing unsized
    /// array). Such a struct cannot be soundly copied by a whole-object
    /// assignment: in C the flexible array contents are not copied.
    pub fn has_flex_array_member(&self) -> bool {
        self.fields
            .iter()
            .any(|f| f.val.flex_array_info().is_some())
    }
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct UnionDefn {
    pub name: Rc<Ident>,
    pub fields: Vec<Field>,
    /// `_overlay`: the members are views of one object rather than
    /// alternatives, and the value is the object's bytes. See palow.md.
    pub overlay: bool,
    /// The `_owning` members of an `_overlay` union: the views whose pointer
    /// fields own what they point at. See palow.md.
    pub owning: Vec<Rc<Ident>>,
}

impl UnionDefn {
    pub fn get_field(&self, name: &Ident) -> Option<Rc<Type>> {
        self.fields
            .iter()
            .find(|f| f.val.name().val == name.val)
            .map(|f| f.val.logical_type(&f.loc))
    }
}

pub type Field = Ast<FieldT>;
#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub enum FieldT {
    /// A regular field: `T name;`
    /// For fixed-size C array fields (`T name[length]`), the type is `FixedArray(T, length)`.
    Plain { name: Ident, ty: Rc<Type> },
    /// An unsigned bit-field: `T name : width;`. `ty` is the declared underlying
    /// integer type (e.g. `unsigned int`); `width` is the number of bits. The
    /// value is stored directly in the struct record as a range-refined machine
    /// value `(v:UIntW.t{UIntW.v v < pow2 width})` and is not separately
    /// addressable (no extra `ref`/`pts_to` beyond the usual scalar cell).
    BitField {
        name: Ident,
        ty: Rc<Type>,
        width: u32,
    },
}

/// Strip refinement / plain / nullable wrappers from a type to reveal the
/// underlying structural type (e.g. to detect an array field regardless of an
/// enclosing `_refines` / `_plain` annotation).
pub fn peel_type(ty: &Rc<Type>) -> &Rc<Type> {
    match &ty.val {
        TypeT::Refine(inner, _)
        | TypeT::RefineAlways(inner, _)
        | TypeT::RefineUninit(inner, _)
        | TypeT::RefineValue(inner, ..)
        | TypeT::Plain(inner)
        | TypeT::Nullable(inner)
        | TypeT::Overread(inner) => peel_type(inner),
        _ => ty,
    }
}

impl FieldT {
    pub fn name(&self) -> &Ident {
        match self {
            FieldT::Plain { name, .. } => name,
            FieldT::BitField { name, .. } => name,
        }
    }
    /// For a bit-field, the number of bits in its declared width; `None` for a
    /// plain field. Doubles as a "this is a bit-field" predicate.
    pub fn bit_width(&self) -> Option<u32> {
        match self {
            FieldT::BitField { width, .. } => Some(*width),
            FieldT::Plain { .. } => None,
        }
    }

    /// For a flexible array member field, return the element type and the
    /// optional length refinement predicate supplied via `_refines`.
    pub fn flex_array_info(&self) -> Option<(&Rc<Type>, Option<&Rc<Expr>>)> {
        let FieldT::Plain { ty, .. } = self else {
            return None;
        };
        let refine = match &ty.val {
            TypeT::RefineAlways(_, p) => Some(p),
            _ => None,
        };
        match &peel_type(ty).val {
            TypeT::FlexArray(elem_ty) => Some((elem_ty, refine)),
            _ => None,
        }
    }

    /// Returns the "logical" type of the field. For a bit-field this is the
    /// declared underlying integer type (e.g. `unsigned int`), which is what a
    /// member access evaluates to before integer promotion.
    pub fn logical_type(&self, _loc: &Rc<SourceInfo>) -> Rc<Type> {
        match self {
            FieldT::Plain { ty, .. } => ty.clone(),
            FieldT::BitField { ty, .. } => ty.clone(),
        }
    }
}

#[derive(Debug, PartialEq, Eq, Hash, Clone, Copy)]
pub enum ParamMode {
    Regular,
    Consumed,
    Const,
    Out,
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct FnArg {
    pub name: Option<Rc<Ident>>,
    pub ty: Rc<Type>,
    pub mode: ParamMode,
    /// `_cursor_from(s)` on a `_cursor` parameter: the parameter `s` that,
    /// when not null, is where the cursor starts instead of the incoming
    /// `*p`.
    pub cursor_from: Option<Rc<Ident>>,
    /// C lets the callee write the pointee: no `const` on it, whatever the
    /// mode says (`const SP` for `typedef S *SP` is `S *const`).
    pub c_mutable: bool,
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct GhostArg {
    pub name: Rc<Ident>,
    pub ty: Rc<Type>,
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct FnDecl {
    pub name: Rc<Ident>,
    pub ret_type: Rc<Type>,
    pub args: Vec<FnArg>,
    pub ghost_args: Vec<GhostArg>,
    pub requires: Exprs,
    pub ensures: Exprs,
    pub is_pure: bool,
    pub is_rec: bool,
    pub is_total: bool,
    /// Declared for a function that a linker alias (`weak_alias(old, new)`)
    /// gave the alias's contract, or after the function's definition. The
    /// definition adopts the annotated parameter types and modes of such
    /// declarations, which the contract relies on, as it would by inheriting
    /// them from an earlier prototype.
    pub adopts_signature: bool,
    pub decreases: Option<Rc<Expr>>,
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct FnDefn {
    pub decl: FnDecl,
    pub body: Stmts,
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct TypeDefn {
    pub name: Rc<Ident>,
    pub body: Rc<Type>,
    pub is_pointer_view: bool,
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct CodeToken {
    pub before: &'static str,
    pub text: Ast<Rc<str>>,
    /// The token as Pulse text, where that differs from C (`true`, not `1`).
    pub pulse: Option<Rc<str>>,
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct InlineCode {
    pub tokens: Vec<CodeToken>,
}

#[derive(Debug, PartialEq, Eq, Hash, Clone, Copy)]
pub enum AuxFnKind {
    Unfold,
    UnfoldUninit,
    Fold,
    FoldUninit,
    /// `$activate(union U::arm)` — activates a union arm, leaving its payload
    /// uninitialized. Union-only; has no struct form. Emits the per-arm
    /// activation fn `union_<U>__activate_<arm>`.
    Activate,
    /// `$scattered(struct S) $(p)` — says that `*p` is already in pieces:
    /// its fields are owned one by one, those the body writes as storage.
    /// Palow-only; it emits nothing, and only tells the emitter to fill the
    /// remaining fields by address instead of opening the object.
    Scattered,
    /// `$gathered(struct S) $(p)` — the closing form of `$scattered`: says
    /// that `*p` is a whole object again, because a ghost step of the
    /// author's put it back together. Palow-only, and emits nothing; it only
    /// tells the emitter to stop treating the object as a heap of fields.
    Gathered,
    /// `$released(struct S) $(p)` — the other closing form of `$scattered`:
    /// says that a ghost step of the author's has taken the pieces of `*p`
    /// back, written or not, so the body no longer holds the object at all.
    /// Palow-only, and emits nothing; it only tells the emitter to forget
    /// the object, so that nothing after it -- a join, the function's end --
    /// asks for the pieces or for a whole object.
    Released,
}

impl AuxFnKind {
    pub fn keyword(self) -> &'static str {
        match self {
            AuxFnKind::Unfold => "unfold",
            AuxFnKind::UnfoldUninit => "unfold-uninit",
            AuxFnKind::Fold => "fold",
            AuxFnKind::FoldUninit => "fold-uninit",
            AuxFnKind::Activate => "activate",
            AuxFnKind::Scattered => "scattered",
            AuxFnKind::Gathered => "gathered",
            AuxFnKind::Released => "released",
        }
    }
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub enum InlinePulseToken {
    Verbatim(CodeToken),
    RValueAntiquot {
        before: &'static str,
        expr: Rc<Expr>,
    },
    LValueAntiquot {
        before: &'static str,
        expr: Rc<Expr>,
    },
    TypeAntiquot {
        before: &'static str,
        ty: Rc<Type>,
    },
    FieldAntiquot {
        before: &'static str,
        ty: Rc<Type>,
        field_name: Rc<Ident>,
    },
    AuxFnAntiquot {
        before: &'static str,
        ty: Rc<Type>,
        field_name: Option<Rc<Ident>>,
        kind: AuxFnKind,
    },
    Declare {
        ident: Rc<Ident>,
        ty: Rc<Type>,
    },
    /// `$witness` — the ghost arguments that instantiate the contract of the
    /// indirect call that follows. It stands at the head of the statement and
    /// emits nothing; the rest of the statement is the witness term. Only the
    /// author knows it, so there is nothing for the emitter to derive.
    /// Palow-only: the old model spells the same thing as a call to
    /// `Pulse.Lib.C.FuncPtr.eta_expanded_erased`, and wants a different tuple.
    WitnessAntiquot(CodeToken),
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct InlinePulseCode {
    pub tokens: Vec<InlinePulseToken>,
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct IncludeDecl {
    pub module_name: Rc<str>,
    pub code: InlinePulseCode,
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct LetDecl {
    pub name: Rc<Ident>,
    pub is_rec: bool,
    pub is_impure: bool,
    pub ret_type: Rc<Type>,
    pub params: Vec<FnArg>,
    pub requires: Exprs,
    pub ensures: Exprs,
    pub body: Rc<Expr>,
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct OpaqueTypeDecl {
    pub name: Rc<Ident>,
    pub code: InlinePulseCode,
}

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct GlobalVar {
    pub name: Rc<Ident>,
    pub ty: Rc<Type>,
    pub init: Option<Rc<Expr>>,
    /// Whether the object is immutable: `const`, or annotated `_pure`. This is
    /// about mutability alone; whether its value is *known here* is `init` and
    /// `is_extern`.
    pub is_pure: bool,
    /// Whether the object is defined in another translation unit, so that no
    /// file in this build supplies its value. Distinguishes `extern const T g;`
    /// from the tentative definition `const T g;`, which are otherwise alike in
    /// having no initializer but differ in value: unknown versus 0.
    pub is_extern: bool,
    pub opaque_to_smt: bool,
    /// An enumerator published so a contract can name it. C calls these
    /// *constants*, not objects: an enumerator has no storage and `&Color_Red`
    /// is not something that can be written, so unlike a real global it gets no
    /// address.
    pub is_enum_constant: bool,
}

/// Whether a global is an array. A *pure* array global is emitted as a *spec*
/// (`full_array_lspec`) rather than storage, so it is excluded from address-of
/// support; see `Env::addressable_global`. A mutable one is emitted as an
/// assumed `array` handle; see `global_array_object`.
pub fn global_var_is_array(gv: &GlobalVar) -> bool {
    global_array_object(gv).is_some()
}

/// The element type and declared extent of an array global.
///
/// The extent is `Some(N)` for `T g[N]` and `None` when this translation unit
/// does not know it: `extern T g[]` (an incomplete type, sized in the defining
/// unit) and the `_array T *g` spelling both arrive as an array pointer, which
/// carries no length.
pub fn global_array_object(gv: &GlobalVar) -> Option<(&Rc<Type>, Option<u64>)> {
    match &gv.ty.val {
        TypeT::FixedArray(elem, len) => Some((elem, Some(*len))),
        TypeT::FlexArray(elem) | TypeT::Pointer(elem, PointerKind::Array) => Some((elem, None)),
        _ => None,
    }
}

pub type Decl = Ast<DeclT>;
#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub enum DeclT {
    FnDefn(FnDefn),
    FnDecl(FnDecl),
    Typedef(TypeDefn),
    StructDefn(StructDefn),
    StructDecl(Rc<Ident>),
    UnionDefn(UnionDefn),
    IncludeDecl(IncludeDecl),
    LetDecl(LetDecl),
    OpaqueTypeDecl(OpaqueTypeDecl),
    GlobalVar(GlobalVar),
}

/// Identifies a named C type whose layout is recorded in [`LayoutTable`].
///
/// Only named types need an entry: the size and alignment of every other type
/// (scalars, pointers, arrays) follows from its structure.
#[derive(Debug, PartialEq, Eq, Hash, Clone, PartialOrd, Ord)]
pub enum LayoutKey {
    Typedef(Rc<str>),
    Struct(Rc<str>),
    Union(Rc<str>),
}

impl LayoutKey {
    pub fn of_type_ref(kind: &TypeRefKind) -> LayoutKey {
        match kind {
            TypeRefKind::Typedef(i) => LayoutKey::Typedef(i.val.clone()),
            TypeRefKind::Struct(i) => LayoutKey::Struct(i.val.clone()),
            TypeRefKind::Union(i) => LayoutKey::Union(i.val.clone()),
        }
    }
}

/// Layout of a named C type, as computed by clang for the target ABI.
///
/// Sizes and offsets are in bytes. `field_offsets` is empty for typedefs and
/// unions (all union members start at offset 0).
#[derive(Debug, PartialEq, Eq, Hash, Clone, Default)]
pub struct TypeLayout {
    pub size: u64,
    pub align: u64,
    pub field_offsets: Vec<(Rc<str>, u64)>,
    /// Bit offsets of the bit-fields, which have no byte offset of their own.
    /// A bit-field is addressed by the byte range its storage unit occupies
    /// plus its position inside it, and this is the second half of that.
    pub field_bit_offsets: Vec<(Rc<str>, u64)>,
}

/// Target-specific layout of every named C type in the translation unit.
///
/// Populated by the clang frontend (see `cpp/impl.cpp`) and consumed by the
/// emitter, which turns `sizeof`/`_Alignof` into concrete `SizeT` literals
/// instead of opaque, F*-type-indexed `c_sizeof`/`c_alignof` applications.
pub type LayoutTable = std::collections::BTreeMap<LayoutKey, TypeLayout>;

#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct TranslationUnit {
    pub main_file_names: Vec<Rc<str>>,
    pub decls: Vec<Decl>,
    /// Layout of named C types, keyed by [`LayoutKey`]. See [`LayoutTable`].
    pub layouts: LayoutTable,
    /// Size of a data pointer in bytes, as reported by clang.
    pub pointer_size: u64,
    /// Byte order of the target, as reported by clang.
    pub little_endian: bool,
    /// `_Alignof(max_align_t)` on the target, in bytes.
    pub max_align: u64,
    /// Functions whose body `--only-function` left out: it is checked in a
    /// run of its own, against the contract its declaration gets there.
    pub excluded_bodies: std::collections::BTreeSet<Rc<str>>,
    /// Whether a type in the unit has a non-default address space. Contracts
    /// do not see address spaces, so they refuse what depends on them.
    pub uses_address_spaces: bool,
    /// The locals that go by another name than in the source.
    pub local_names: Vec<LocalName>,
}

/// A local of `function` that the translation calls `name`, because its source
/// name also names something else there.
#[derive(Debug, PartialEq, Eq, Hash, Clone)]
pub struct LocalName {
    pub function: Location,
    pub name: Rc<str>,
    pub source: Rc<str>,
}
