#ifndef C2PULSE
#include <stdint.h>
#include <stdio.h>

int32_t in_if(int32_t v, int32_t a);
int32_t dispatch(int32_t cmd, int32_t len, int32_t flag);
int32_t arms(int32_t v, int32_t a, int32_t b);
int32_t decl_nested(int32_t v, int32_t a, int32_t b);
int32_t many(int32_t v, int32_t a, int32_t b);
int32_t block_same_name(int32_t v, int32_t a, int32_t b);
int32_t block_same_name_bad(int32_t v, int32_t a, int32_t b);
int32_t stmt_expr_same_name_bad(int32_t v, int32_t a, int32_t b);
int32_t dowhile_same_name_bad(int32_t v, int32_t a, int32_t b);
int32_t loop_counter_ok(int32_t v, int32_t a, int32_t b);
int32_t loop_counter_bad(int32_t v, int32_t a, int32_t b);
int32_t dw_simple(int32_t v, int32_t a, int32_t b);
int32_t in_arm(int32_t cmd, int32_t len, int32_t flag);
int32_t decl_in_arm(int32_t v, int32_t a, int32_t b);
int32_t in_block(int32_t v, int32_t a);
int32_t block_case(int32_t v, int32_t a);
int32_t scoped(int32_t v, int32_t a);
int32_t do_while_zero(int32_t v, int32_t a);
int32_t with_ensures(int32_t v, int32_t a);
int32_t with_ensures_bad(int32_t v, int32_t a);
int32_t with_ensures_nested_bad(int32_t v, int32_t a);
int32_t leaves(int32_t v, int32_t a);
int32_t goto_past(int32_t v, int32_t a);
int32_t loop_continue(int32_t n, int32_t a);

void bump(int32_t *p) { *p = *p + 1; }

static int failures;

#define CHECK(c)                                                               \
    do {                                                                       \
        if (!(c)) {                                                            \
            printf("native check failed at line %d\n", __LINE__);             \
            failures++;                                                        \
        }                                                                      \
    } while (0)
#define IMPLIES(p, q) (!(p) || (q))

/* Each function computes what its `_ensures` says, and the claim of each
 * must-fail twin with the same body is false for some input. */
enum {
    IN_IF,
    IN_IF_TWO,
    IN_BLOCK,
    BLOCK_CASE,
    SCOPED,
    LEAVES,
    GOTO_PAST,
    ARMS_ON,
    ARMS_NEITHER,
    BLOCK_SAME,
    STMT_EXPR_SAME,
    DOWHILE_SAME,
    LOOP_COUNTER,
    TWINS
};

int main(void) {
    int falsified[TWINS] = {0};
    for (int32_t v = -1; v <= 4; v++)
        for (int32_t a = -2; a <= 9; a++) {
            int32_t r = in_if(v, a);
            CHECK(IMPLIES(v == 1 && a == 0, r == 1));
            CHECK(IMPLIES(v == 1 && a != 0, r == 2));
            CHECK(IMPLIES(v == 2 && a == 0, r == 1));
            CHECK(IMPLIES(v == 2 && a == 1, r == 2));
            CHECK(IMPLIES(v == 2 && a != 0 && a != 1, r == 3));
            CHECK(IMPLIES(v != 1 && v != 2, r == 0));
            falsified[IN_IF] |= v == 1 && a == 0 && r != 2;
            falsified[IN_IF_TWO] |= v == 2 && a == 1 && r != 3;

            r = in_block(v, a);
            CHECK(IMPLIES(v == 1 && a == 0, r == 1));
            CHECK(IMPLIES(v == 1 && a != 0, r == 112));
            falsified[IN_BLOCK] |= v == 1 && a == 0 && r != 12 && r != 112;

            r = block_case(v, a);
            CHECK(IMPLIES(v == 2 && a == 0, r == 2));
            CHECK(IMPLIES(v == 2 && a != 0, r == 7));
            CHECK(IMPLIES(v == 3, r == 4));
            falsified[BLOCK_CASE] |= v == 2 && a == 0 && r != 3;

            r = scoped(v, a);
            CHECK(IMPLIES(v == 1 && a == 0, r == 0));
            CHECK(IMPLIES(v == 1 && a != 0, r == 5));
            CHECK(IMPLIES(v == 2 && a == 0, r == 0));
            CHECK(IMPLIES(v == 2 && a != 0, r == 8));
            falsified[SCOPED] |= v == 1 && a == 0 && r != 5;

            r = do_while_zero(v, a);
            CHECK(IMPLIES(v == 1 && a == 1, r == 10));
            CHECK(IMPLIES(v == 1 && a != 1, r == 20));
            CHECK(IMPLIES(v != 1, r == 0));

            r = leaves(v, a);
            CHECK(IMPLIES(v == 1 && a == 0, r == 1));
            CHECK(IMPLIES(v == 1 && a == 1, r == 7));
            CHECK(IMPLIES(v == 1 && a == 2, r == 40));
            CHECK(IMPLIES(v == 1 && a == 3, r == 22));
            CHECK(IMPLIES(v == 1 && (a < 0 || a > 3), r == 23));
            falsified[LEAVES] |= v == 1 && a == 0 && r != 21 && r != 23;

            r = goto_past(v, a);
            CHECK(IMPLIES(v == 1 && a == 5, r == 2));
            CHECK(IMPLIES(v == 1 && a == 0, r == 1));
            CHECK(IMPLIES(v == 1 && a != 0 && a != 5, r == 3));
            falsified[GOTO_PAST] |= v == 1 && a == 0 && r != 2 && r != 3;

            for (int32_t b = -1; b <= 4; b++) {
                r = dispatch(v, a, b);
                CHECK(IMPLIES(v == 1 && a > 0 && b == 1, r == 0));
                CHECK(IMPLIES(v == 1 && a > 1 && b == 2, r == 1));
                CHECK(IMPLIES(v == 1 && (a <= 0 || b != 1) && (a <= 1 || b != 2),
                              r == 2));
                CHECK(IMPLIES(v == 2, r == 5));
                CHECK(IMPLIES(v != 1 && v != 2, r == -1));

                r = arms(v, a, b);
                CHECK(IMPLIES(v == 1 && a == 0, r == 0));
                CHECK(IMPLIES(v == 1 && a != 0 && b == 0, r == 0));
                CHECK(IMPLIES(v == 1 && a != 0 && b != 0, r == 15));
                CHECK(IMPLIES(v == 2 && a == 0, r == 12));
                CHECK(IMPLIES(v == 2 && a != 0 && b == 0, r == 0));
                CHECK(IMPLIES(v == 2 && a != 0 && b != 0, r == 13));
                falsified[ARMS_ON] |= v == 1 && a != 0 && b == 0 && r != 10;
                falsified[ARMS_NEITHER] |= v == 2 && a != 0 && b != 0 && r != 3;

                r = decl_nested(v, a, b);
                CHECK(IMPLIES(v == 1 && a == 1 && b == 1, r == 1));
                CHECK(IMPLIES(v == 1 && a == 2 && b == 2, r == 2));
                CHECK(IMPLIES(v == 1 && !(a == 1 && b == 1) &&
                                  !(a == 2 && b == 2),
                              r == 4));
                CHECK(IMPLIES(v != 1, r == 1));

                r = many(v, a, b);
                CHECK(IMPLIES(v == 1 && a == 3 && b == 3, r == 2));
                CHECK(IMPLIES(v != 1, r == 0));

                int no_break = v == 1 && a != 1 && a != 2;
                r = block_same_name(v, a, b);
                CHECK(IMPLIES(no_break, r == 5));
                CHECK(IMPLIES(v != 1, r == 0));
                r = block_same_name_bad(v, a, b);
                falsified[BLOCK_SAME] |= no_break && r != 0 && r != 1;
                r = stmt_expr_same_name_bad(v, a, b);
                falsified[STMT_EXPR_SAME] |= no_break && r != 0;
                r = dowhile_same_name_bad(v, a, b);
                falsified[DOWHILE_SAME] |= no_break && r != 0 && r != 1;
                r = loop_counter_ok(v, a, b);
                CHECK(IMPLIES(no_break, r == 9));
                r = loop_counter_bad(v, a, b);
                falsified[LOOP_COUNTER] |= no_break && r != 3;
                r = dw_simple(v, a, b);
                CHECK(IMPLIES(no_break, r == 1));

                r = in_arm(v, a, b);
                CHECK(IMPLIES(v == 1 && a < 0, r == -2));
                CHECK(IMPLIES(v == 1 && a > 0 && b == 1, r == 0));
                CHECK(IMPLIES(v == 2, r == 5));
                CHECK(IMPLIES(v != 1 && v != 2, r == -1));

                r = decl_in_arm(v, a, b);
                CHECK(IMPLIES(v == 1 && a == 9, r == 9));
                CHECK(IMPLIES(v == 1 && a == 1 && b == 1, r == 1));
                CHECK(IMPLIES(v == 1 && a == 2 && b == 2, r == 2));
                CHECK(IMPLIES(v == 1 && a != 9 && !(a == 1 && b == 1) &&
                                  !(a == 2 && b == 2),
                              r == 4));
            }
        }
    for (int i = 0; i < TWINS; i++)
        CHECK(falsified[i]);
    for (int32_t v = 0; v <= 4; v++)
        for (int32_t a = 0; a <= 100; a++)
            CHECK(with_ensures(v, a) >= 0);
    CHECK(with_ensures_bad(1, 0) < 0);
    CHECK(with_ensures_nested_bad(3, 35) < 0);
    for (int32_t n = 0; n <= 5; n++)
        for (int32_t a = -1; a <= 3; a++) {
            int32_t r = loop_continue(n, a);
            CHECK(IMPLIES(a == 1, r == n));
            CHECK(IMPLIES(a == 2, r == 2 * n));
            CHECK(IMPLIES(a != 1 && a != 2, r == 0));
        }
    if (failures == 0)
        printf("native check passed\n");
    return failures != 0;
}
#endif
