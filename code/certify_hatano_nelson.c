/*
 * Zero-libm C99 exact integer/rational Sturm certifier for the
 * Hatano-Nelson impurity ring real-to-complex collision ordering.
 *
 * Proves for concrete rational (N, v) with v = v_num / v_den > 0:
 *   1. P_{N,v}(lam) = 2 T_N(lam/2) - v U_{N-1}(lam/2) has N simple real roots
 *      at P = 2 (equivalently N - 1 simple turning points of P').
 *   2. Exactly M = floor((N-1)/2) turning points are positive-lobe maxima
 *      H_j > 1 (P > 2), corresponding left-to-right in k (right-to-left in lam)
 *      to j = 1, ..., M.
 *   3. Exact dyadic brackets [lo_j, hi_j] around each H_j satisfy strict
 *      disjoint ordering hi_{j_k} < lo_{j_{k+1}} in the Theorem 2 global order:
 *      increasing |4j - (N+1)|, breaking ties by negative 4j - (N+1) first.
 *   4. Paired --selftest mode verifies unsabotaged controls pass and 5 distinct
 *      sabotaged mutants are rejected.
 *
 * Pure ISO C99, zero libm, zero floating-point arithmetic, zero FMA.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BI_LIMBS 48
#define BI_BASE_BITS 30U
#define BI_BASE (1U << BI_BASE_BITS)
#define BI_MASK (BI_BASE - 1U)
#define MAX_DEG 16
#define MAX_STURM 20
#define BISECT_STEPS 48

typedef struct {
    int sign; /* -1, 0, +1 */
    int len;
    uint32_t d[BI_LIMBS];
} BigInt;

typedef struct {
    int deg;
    BigInt c[MAX_DEG + 1];
} Poly;

typedef struct {
    BigInt num;
    int shift; /* value = num / 2^shift, shift >= 0 */
} Dyadic;

static void bi_die(const char *msg) {
    fprintf(stderr, "FATAL: %s\n", msg);
    exit(2);
}

static void bi_norm(BigInt *a) {
    while (a->len > 0 && a->d[a->len - 1] == 0U) {
        a->len--;
    }
    if (a->len == 0) {
        a->sign = 0;
    }
}

static BigInt bi_zero(void) {
    BigInt r;
    memset(&r, 0, sizeof(r));
    return r;
}

static BigInt bi_from_i64(int64_t v) {
    BigInt r = bi_zero();
    uint64_t u;
    if (v == 0) {
        return r;
    }
    if (v < 0) {
        r.sign = -1;
        u = (uint64_t)(-(v + 1)) + 1ULL;
    } else {
        r.sign = 1;
        u = (uint64_t)v;
    }
    while (u > 0ULL) {
        if (r.len >= BI_LIMBS) {
            bi_die("BigInt overflow in bi_from_i64");
        }
        r.d[r.len++] = (uint32_t)(u & (uint64_t)BI_MASK);
        u >>= BI_BASE_BITS;
    }
    return r;
}

static int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    int i;
    if (a->len != b->len) {
        return (a->len < b->len) ? -1 : 1;
    }
    for (i = a->len - 1; i >= 0; i--) {
        if (a->d[i] != b->d[i]) {
            return (a->d[i] < b->d[i]) ? -1 : 1;
        }
    }
    return 0;
}

static int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->sign != b->sign) {
        return (a->sign < b->sign) ? -1 : 1;
    }
    if (a->sign == 0) {
        return 0;
    }
    return a->sign * bi_cmp_abs(a, b);
}

static BigInt bi_neg(BigInt a) {
    a.sign = -a.sign;
    return a;
}

static BigInt bi_abs(BigInt a) {
    if (a.sign < 0) {
        a.sign = 1;
    }
    return a;
}

static BigInt bi_add_abs(const BigInt *a, const BigInt *b) {
    BigInt r = bi_zero();
    uint32_t carry = 0U;
    int maxl = (a->len > b->len) ? a->len : b->len;
    int i;
    for (i = 0; i < maxl || carry != 0U; i++) {
        uint64_t sum = (uint64_t)carry;
        if (i >= BI_LIMBS) {
            bi_die("BigInt overflow in bi_add_abs");
        }
        if (i < a->len) {
            sum += a->d[i];
        }
        if (i < b->len) {
            sum += b->d[i];
        }
        r.d[i] = (uint32_t)(sum & (uint64_t)BI_MASK);
        carry = (uint32_t)(sum >> BI_BASE_BITS);
        r.len = i + 1;
    }
    r.sign = (r.len > 0) ? 1 : 0;
    return r;
}

static BigInt bi_sub_abs(const BigInt *a, const BigInt *b) {
    /* Requires |a| >= |b| */
    BigInt r = bi_zero();
    int64_t borrow = 0;
    int i;
    for (i = 0; i < a->len; i++) {
        int64_t diff = (int64_t)a->d[i] - borrow - ((i < b->len) ? (int64_t)b->d[i] : 0);
        if (diff < 0) {
            diff += (int64_t)BI_BASE;
            borrow = 1;
        } else {
            borrow = 0;
        }
        r.d[i] = (uint32_t)diff;
        r.len = i + 1;
    }
    r.sign = 1;
    bi_norm(&r);
    return r;
}

static BigInt bi_add(const BigInt *a, const BigInt *b) {
    BigInt r;
    if (a->sign == 0) {
        return *b;
    }
    if (b->sign == 0) {
        return *a;
    }
    if (a->sign == b->sign) {
        r = bi_add_abs(a, b);
        r.sign = a->sign;
        return r;
    }
    int c = bi_cmp_abs(a, b);
    if (c == 0) {
        return bi_zero();
    }
    if (c > 0) {
        r = bi_sub_abs(a, b);
        r.sign = a->sign;
        return r;
    }
    r = bi_sub_abs(b, a);
    r.sign = b->sign;
    return r;
}

static BigInt bi_sub(const BigInt *a, const BigInt *b) {
    BigInt nb = bi_neg(*b);
    return bi_add(a, &nb);
}

static BigInt bi_mul(const BigInt *a, const BigInt *b) {
    BigInt r = bi_zero();
    int i, j;
    if (a->sign == 0 || b->sign == 0) {
        return r;
    }
    if (a->len + b->len > BI_LIMBS) {
        bi_die("BigInt overflow in bi_mul");
    }
    for (i = 0; i < a->len; i++) {
        uint64_t carry = 0ULL;
        for (j = 0; j < b->len; j++) {
            uint64_t cur = (uint64_t)r.d[i + j] + (uint64_t)a->d[i] * (uint64_t)b->d[j] + carry;
            r.d[i + j] = (uint32_t)(cur & (uint64_t)BI_MASK);
            carry = cur >> BI_BASE_BITS;
        }
        if (carry > 0ULL) {
            if (i + b->len >= BI_LIMBS) {
                bi_die("BigInt carry overflow in bi_mul");
            }
            r.d[i + b->len] += (uint32_t)carry;
        }
    }
    r.len = a->len + b->len;
    r.sign = a->sign * b->sign;
    bi_norm(&r);
    return r;
}

static BigInt bi_shl(const BigInt *a, int k) {
    BigInt r;
    int word_shift, bit_shift, i;
    uint32_t carry = 0U;
    if (a->sign == 0 || k == 0) {
        return *a;
    }
    word_shift = k / (int)BI_BASE_BITS;
    bit_shift = k % (int)BI_BASE_BITS;
    r = bi_zero();
    if (a->len + word_shift + 1 >= BI_LIMBS) {
        bi_die("BigInt overflow in bi_shl");
    }
    for (i = 0; i < a->len; i++) {
        uint64_t v = ((uint64_t)a->d[i] << bit_shift) | (uint64_t)carry;
        r.d[i + word_shift] = (uint32_t)(v & (uint64_t)BI_MASK);
        carry = (uint32_t)(v >> BI_BASE_BITS);
    }
    r.len = a->len + word_shift;
    if (carry > 0U) {
        r.d[r.len++] = carry;
    }
    r.sign = a->sign;
    bi_norm(&r);
    return r;
}

static int bi_is_even(const BigInt *a) {
    return (a->len == 0) || ((a->d[0] & 1U) == 0U);
}

static BigInt bi_shr1(const BigInt *a) {
    BigInt r = *a;
    uint32_t carry = 0U;
    int i;
    for (i = r.len - 1; i >= 0; i--) {
        uint32_t next_carry = (r.d[i] & 1U) ? (BI_BASE >> 1) : 0U;
        r.d[i] = (r.d[i] >> 1) | carry;
        carry = next_carry;
    }
    bi_norm(&r);
    return r;
}

static int bi_bitlen(const BigInt *a) {
    int bits;
    uint32_t top;
    if (a->len == 0) {
        return 0;
    }
    bits = (a->len - 1) * (int)BI_BASE_BITS;
    top = a->d[a->len - 1];
    while (top > 0U) {
        bits++;
        top >>= 1;
    }
    return bits;
}

/* Exact Euclidean division a = q * b + rem with |rem| < |b|, sign(rem) == sign(a) or 0 */
static void bi_divmod(const BigInt *a, const BigInt *b, BigInt *q_out, BigInt *r_out) {
    BigInt q = bi_zero();
    BigInt rem = bi_zero();
    BigInt b_abs = bi_abs(*b);
    int total_bits, bit;
    if (b->sign == 0) {
        bi_die("division by zero");
    }
    if (a->sign == 0) {
        if (q_out) *q_out = bi_zero();
        if (r_out) *r_out = bi_zero();
        return;
    }
    total_bits = bi_bitlen(a);
    for (bit = total_bits - 1; bit >= 0; bit--) {
        int w = bit / (int)BI_BASE_BITS;
        int o = bit % (int)BI_BASE_BITS;
        rem = bi_shl(&rem, 1);
        if ((a->d[w] >> o) & 1U) {
            if (rem.len == 0) {
                rem.len = 1;
                rem.sign = 1;
                rem.d[0] = 1U;
            } else {
                rem.d[0] |= 1U;
            }
        }
        if (bi_cmp_abs(&rem, &b_abs) >= 0) {
            rem = bi_sub_abs(&rem, &b_abs);
            if (w >= BI_LIMBS) {
                bi_die("BigInt overflow in bi_divmod");
            }
            q.d[w] |= (1U << o);
            if (w + 1 > q.len) {
                q.len = w + 1;
            }
        }
    }
    if (q.len > 0) {
        q.sign = a->sign * b->sign;
    }
    bi_norm(&q);
    if (rem.len > 0) {
        rem.sign = a->sign;
    }
    bi_norm(&rem);
    if (q_out) *q_out = q;
    if (r_out) *r_out = rem;
}

static BigInt bi_gcd(BigInt a, BigInt b) {
    int shift = 0;
    a = bi_abs(a);
    b = bi_abs(b);
    if (a.sign == 0) return b;
    if (b.sign == 0) return a;
    while (bi_is_even(&a) && bi_is_even(&b)) {
        a = bi_shr1(&a);
        b = bi_shr1(&b);
        shift++;
    }
    while (bi_is_even(&a)) {
        a = bi_shr1(&a);
    }
    do {
        while (bi_is_even(&b)) {
            b = bi_shr1(&b);
        }
        if (bi_cmp_abs(&a, &b) > 0) {
            BigInt t = a;
            a = b;
            b = t;
        }
        b = bi_sub_abs(&b, &a);
    } while (b.sign != 0);
    return bi_shl(&a, shift);
}

static void bi_print_dec(const BigInt *a, FILE *fp) {
    BigInt tmp = bi_abs(*a);
    BigInt ten = bi_from_i64(1000000000LL);
    uint32_t chunks[64];
    int nchunks = 0, i;
    if (a->sign == 0) {
        fputc('0', fp);
        return;
    }
    if (a->sign < 0) {
        fputc('-', fp);
    }
    while (tmp.sign > 0) {
        BigInt q, r;
        uint32_t val = 0U;
        bi_divmod(&tmp, &ten, &q, &r);
        if (r.len > 0) {
            val = r.d[0];
        }
        if (nchunks >= 64) {
            bi_die("decimal print overflow");
        }
        chunks[nchunks++] = val;
        tmp = q;
    }
    fprintf(fp, "%u", chunks[nchunks - 1]);
    for (i = nchunks - 2; i >= 0; i--) {
        fprintf(fp, "%09u", chunks[i]);
    }
}

/* Polynomial utilities */
static Poly poly_zero(void) {
    Poly p;
    int i;
    p.deg = -1;
    for (i = 0; i <= MAX_DEG; i++) {
        p.c[i] = bi_zero();
    }
    return p;
}

static void poly_norm(Poly *p) {
    while (p->deg >= 0 && p->c[p->deg].sign == 0) {
        p->deg--;
    }
}

static void poly_primitive(Poly *p) {
    BigInt g = bi_zero();
    int i;
    poly_norm(p);
    if (p->deg < 0) {
        return;
    }
    for (i = 0; i <= p->deg; i++) {
        if (p->c[i].sign != 0) {
            g = bi_gcd(g, p->c[i]);
        }
    }
    if (g.sign > 0 && !(g.len == 1 && g.d[0] == 1U)) {
        for (i = 0; i <= p->deg; i++) {
            if (p->c[i].sign != 0) {
                BigInt q;
                bi_divmod(&p->c[i], &g, &q, NULL);
                p->c[i] = q;
            }
        }
    }
}

/* Build 2 T_N(x/2) in Z[x]: C_0 = 2, C_1 = x, C_k = x C_{k-1} - C_{k-2} */
static Poly build_two_TN_half(int N) {
    Poly c0 = poly_zero(), c1 = poly_zero();
    int k, i;
    c0.deg = 0;
    c0.c[0] = bi_from_i64(2);
    if (N == 0) return c0;
    c1.deg = 1;
    c1.c[1] = bi_from_i64(1);
    if (N == 1) return c1;
    for (k = 2; k <= N; k++) {
        Poly next = poly_zero();
        next.deg = k;
        for (i = 1; i <= k; i++) {
            next.c[i] = c1.c[i - 1];
        }
        for (i = 0; i <= c0.deg; i++) {
            next.c[i] = bi_sub(&next.c[i], &c0.c[i]);
        }
        poly_norm(&next);
        c0 = c1;
        c1 = next;
    }
    return c1;
}

/* Build U_m(x/2) in Z[x]: S_0 = 1, S_1 = x, S_k = x S_{k-1} - S_{k-2} */
static Poly build_Um_half(int m) {
    Poly s0 = poly_zero(), s1 = poly_zero();
    int k, i;
    if (m < 0) return s0;
    s0.deg = 0;
    s0.c[0] = bi_from_i64(1);
    if (m == 0) return s0;
    s1.deg = 1;
    s1.c[1] = bi_from_i64(1);
    if (m == 1) return s1;
    for (k = 2; k <= m; k++) {
        Poly next = poly_zero();
        next.deg = k;
        for (i = 1; i <= k; i++) {
            next.c[i] = s1.c[i - 1];
        }
        for (i = 0; i <= s0.deg; i++) {
            next.c[i] = bi_sub(&next.c[i], &s0.c[i]);
        }
        poly_norm(&next);
        s0 = s1;
        s1 = next;
    }
    return s1;
}

/* Build q * P_{N,v}(lam) = q * (2 T_N(lam/2)) - p * U_{N-1}(lam/2) */
static Poly build_P_scaled(int N, int64_t v_num, int64_t v_den) {
    Poly tN = build_two_TN_half(N);
    Poly uNm1 = build_Um_half(N - 1);
    Poly res = poly_zero();
    BigInt bq = bi_from_i64(v_den);
    BigInt bp = bi_from_i64(v_num);
    int i;
    res.deg = N;
    for (i = 0; i <= N; i++) {
        BigInt term1 = bi_mul(&bq, &tN.c[i]);
        BigInt term2 = (i <= uNm1.deg) ? bi_mul(&bp, &uNm1.c[i]) : bi_zero();
        res.c[i] = bi_sub(&term1, &term2);
    }
    poly_norm(&res);
    return res;
}

static Poly poly_deriv(const Poly *p) {
    Poly d = poly_zero();
    int i;
    if (p->deg <= 0) {
        return d;
    }
    d.deg = p->deg - 1;
    for (i = 1; i <= p->deg; i++) {
        BigInt k = bi_from_i64((int64_t)i);
        d.c[i - 1] = bi_mul(&k, &p->c[i]);
    }
    poly_norm(&d);
    return d;
}

/* Sign-preserving pseudo-remainder: -rem(A, B) multiplied by positive squares of lc(B) */
static Poly poly_neg_prem(const Poly *A, const Poly *B) {
    Poly R = *A;
    BigInt lcB = B->c[B->deg];
    BigInt lcB2 = bi_mul(&lcB, &lcB);
    int i;
    poly_norm(&R);
    while (R.deg >= B->deg && R.deg >= 0) {
        int shift = R.deg - B->deg;
        BigInt lcR = R.c[R.deg];
        /* R := lcB^2 * R - (lcR * lcB) * x^shift * B */
        BigInt coeff = bi_mul(&lcR, &lcB);
        for (i = 0; i <= R.deg; i++) {
            R.c[i] = bi_mul(&lcB2, &R.c[i]);
        }
        for (i = 0; i <= B->deg; i++) {
            BigInt sub = bi_mul(&coeff, &B->c[i]);
            R.c[i + shift] = bi_sub(&R.c[i + shift], &sub);
        }
        poly_norm(&R);
        poly_primitive(&R);
    }
    for (i = 0; i <= R.deg; i++) {
        R.c[i] = bi_neg(R.c[i]);
    }
    poly_norm(&R);
    return R;
}

typedef struct {
    int count;
    Poly s[MAX_STURM];
} SturmSeq;

static SturmSeq build_sturm(const Poly *f) {
    SturmSeq st;
    memset(&st, 0, sizeof(st));
    st.s[0] = *f;
    poly_primitive(&st.s[0]);
    st.s[1] = poly_deriv(&st.s[0]);
    poly_primitive(&st.s[1]);
    st.count = (st.s[1].deg >= 0) ? 2 : 1;
    while (st.count >= 2 && st.s[st.count - 1].deg > 0) {
        Poly rem = poly_neg_prem(&st.s[st.count - 2], &st.s[st.count - 1]);
        if (rem.deg < 0) {
            break;
        }
        if (st.count >= MAX_STURM) {
            bi_die("Sturm sequence overflow");
        }
        st.s[st.count++] = rem;
    }
    return st;
}

/* Exact sign of p(num / 2^shift): returns -1, 0, +1 */
static int poly_sign_dyadic(const Poly *p, const BigInt *num, int shift) {
    BigInt acc = bi_zero();
    BigInt p_pow = bi_from_i64(1);
    int i;
    if (p->deg < 0) return 0;
    for (i = 0; i <= p->deg; i++) {
        if (p->c[i].sign != 0) {
            BigInt term = bi_mul(&p->c[i], &p_pow);
            int s2 = (p->deg - i) * shift;
            if (s2 > 0) {
                term = bi_shl(&term, s2);
            }
            acc = bi_add(&acc, &term);
        }
        if (i < p->deg) {
            p_pow = bi_mul(&p_pow, num);
        }
    }
    return acc.sign;
}

/* Evaluate exact integer p(num / 2^shift) * 2^(p->deg * shift) */
static BigInt poly_eval_scaled(const Poly *p, const BigInt *num, int shift) {
    BigInt acc = bi_zero();
    BigInt p_pow = bi_from_i64(1);
    int i;
    if (p->deg < 0) return bi_zero();
    for (i = 0; i <= p->deg; i++) {
        if (p->c[i].sign != 0) {
            BigInt term = bi_mul(&p->c[i], &p_pow);
            int s2 = (p->deg - i) * shift;
            if (s2 > 0) {
                term = bi_shl(&term, s2);
            }
            acc = bi_add(&acc, &term);
        }
        if (i < p->deg) {
            p_pow = bi_mul(&p_pow, num);
        }
    }
    return acc;
}

static int sturm_variations_dyadic(const SturmSeq *st, const BigInt *num, int shift) {
    int prev = 0, vars = 0, i;
    for (i = 0; i < st->count; i++) {
        int s = poly_sign_dyadic(&st->s[i], num, shift);
        if (s != 0) {
            if (prev != 0 && s != prev) {
                vars++;
            }
            prev = s;
        }
    }
    return vars;
}

static int sturm_variations_inf(const SturmSeq *st, int pos_inf) {
    int prev = 0, vars = 0, i;
    for (i = 0; i < st->count; i++) {
        int d = st->s[i].deg;
        int s;
        if (d < 0) continue;
        s = st->s[i].c[d].sign;
        if (!pos_inf && (d % 2 != 0)) {
            s = -s;
        }
        if (s != 0) {
            if (prev != 0 && s != prev) {
                vars++;
            }
            prev = s;
        }
    }
    return vars;
}

typedef struct {
    BigInt a_num;
    BigInt b_num;
    int shift;
    int is_exact;
} RootBracket;

static void isolate_rec(const SturmSeq *st, BigInt a_num, BigInt b_num, int shift,
                        RootBracket *out, int *out_count, int max_out) {
    int va = sturm_variations_dyadic(st, &a_num, shift);
    int vb = sturm_variations_dyadic(st, &b_num, shift);
    int diff = va - vb;
    if (diff <= 0) return;
    if (diff == 1) {
        int sa = poly_sign_dyadic(&st->s[0], &a_num, shift);
        int sb = poly_sign_dyadic(&st->s[0], &b_num, shift);
        if (sa == 0 || sb == 0 || sa == sb) {
            bi_die("endpoint sign failure in isolate_rec");
        }
        while (shift < BISECT_STEPS) {
            BigInt a2 = bi_shl(&a_num, 1);
            BigInt b2 = bi_shl(&b_num, 1);
            BigInt m2 = bi_add(&a2, &b2);
            m2 = bi_shr1(&m2);
            int sm = poly_sign_dyadic(&st->s[0], &m2, shift + 1);
            if (sm == 0) {
                if (*out_count >= max_out) bi_die("too many roots");
                out[*out_count].a_num = m2;
                out[*out_count].b_num = m2;
                out[*out_count].shift = shift + 1;
                out[*out_count].is_exact = 1;
                (*out_count)++;
                return;
            }
            if (sm == sa) {
                a_num = m2;
                b_num = b2;
            } else {
                a_num = a2;
                b_num = m2;
            }
            shift++;
        }
        if (*out_count >= max_out) bi_die("too many roots");
        out[*out_count].a_num = a_num;
        out[*out_count].b_num = b_num;
        out[*out_count].shift = shift;
        out[*out_count].is_exact = 0;
        (*out_count)++;
        return;
    }
    {
        BigInt a2 = bi_shl(&a_num, 1);
        BigInt b2 = bi_shl(&b_num, 1);
        BigInt m2 = bi_add(&a2, &b2);
        m2 = bi_shr1(&m2);
        int sm = poly_sign_dyadic(&st->s[0], &m2, shift + 1);
        if (sm == 0) {
            /* Midpoint m2 is an exact root! Find small eps = 1/2^(shift+k) isolating m2 */
            int s_ext = shift + 4;
            BigInt a_ext = bi_shl(&a2, 3);
            BigInt b_ext = bi_shl(&b2, 3);
            BigInt m_ext = bi_shl(&m2, 3);
            BigInt one = bi_from_i64(1);
            BigInt ml = bi_sub(&m_ext, &one);
            BigInt mr = bi_add(&m_ext, &one);
            while (poly_sign_dyadic(&st->s[0], &ml, s_ext) == 0 ||
                   poly_sign_dyadic(&st->s[0], &mr, s_ext) == 0 ||
                   (sturm_variations_dyadic(st, &ml, s_ext) -
                    sturm_variations_dyadic(st, &mr, s_ext)) > 1) {
                s_ext++;
                a_ext = bi_shl(&a_ext, 1);
                b_ext = bi_shl(&b_ext, 1);
                m_ext = bi_shl(&m_ext, 1);
                ml = bi_sub(&m_ext, &one);
                mr = bi_add(&m_ext, &one);
            }
            /* Right interval [mr, b_ext], then exact root [m_ext, m_ext], then left [a_ext, ml] */
            isolate_rec(st, mr, b_ext, s_ext, out, out_count, max_out);
            if (*out_count >= max_out) bi_die("too many roots");
            out[*out_count].a_num = m_ext;
            out[*out_count].b_num = m_ext;
            out[*out_count].shift = s_ext;
            out[*out_count].is_exact = 1;
            (*out_count)++;
            isolate_rec(st, a_ext, ml, s_ext, out, out_count, max_out);
            return;
        }
        /* Recurse right [m2, b2] then left [a2, m2] so roots emerge in decreasing lam order */
        isolate_rec(st, m2, b2, shift + 1, out, out_count, max_out);
        isolate_rec(st, a2, m2, shift + 1, out, out_count, max_out);
    }
}

typedef struct {
    int j;
    Dyadic lo;
    Dyadic hi;
} LobeCert;

/* Compare two dyadics a = a_num / 2^a_shift and b = b_num / 2^b_shift */
static int dyadic_cmp(const Dyadic *a, const Dyadic *b) {
    BigInt lhs = a->num;
    BigInt rhs = b->num;
    if (a->shift < b->shift) {
        lhs = bi_shl(&lhs, b->shift - a->shift);
    } else if (b->shift < a->shift) {
        rhs = bi_shl(&rhs, a->shift - b->shift);
    }
    return bi_cmp(&lhs, &rhs);
}

static int order_key_less(int N, int j1, int j2) {
    int d1 = 4 * j1 - (N + 1);
    int d2 = 4 * j2 - (N + 1);
    int a1 = (d1 < 0) ? -d1 : d1;
    int a2 = (d2 < 0) ? -d2 : d2;
    if (a1 != a2) return a1 < a2;
    return d1 < d2;
}

typedef struct {
    int N;
    int64_t v_num;
    int64_t v_den;
    int swap_lobes_0_1;
    int flip_v_sign;
    int perturb_poly_c1;
    int corrupt_sturm_count;
    int shrink_bracket_hi;
} CertConfig;

static int run_cert_case(const CertConfig *cfg, int verbose) {
    int N = cfg->N;
    int64_t v_num = cfg->flip_v_sign ? -cfg->v_num : cfg->v_num;
    int64_t v_den = cfg->v_den;
    int M = (N - 1) / 2;
    Poly P = build_P_scaled(N, v_num, v_den);
    Poly P_minus_2q, Pp;
    SturmSeq st_P2, st_Pp;
    int B = 8;
    RootBracket crit[MAX_DEG];
    int n_crit = 0;
    LobeCert lobes[MAX_DEG];
    int n_lobes = 0;
    int order[MAX_DEG];
    int i, k;
    BigInt two_q = bi_from_i64(2 * v_den);

    if (cfg->perturb_poly_c1) {
        BigInt one = bi_from_i64(1);
        P.c[1] = bi_add(&P.c[1], &one);
    }

    /* Check P - 2*v_den has N simple real roots at cosh(Ng) = 1 */
    P_minus_2q = P;
    P_minus_2q.c[0] = bi_sub(&P_minus_2q.c[0], &two_q);

    /* Verify v > 0 and exact Chebyshev boundary identity P_{N,v}(2) = 2 - v*N */
    {
        BigInt two_dy = bi_from_i64(2);
        BigInt neg_two_dy = bi_from_i64(-2);
        BigInt p_at_2 = poly_eval_scaled(&P_minus_2q, &two_dy, 0);
        BigInt want_p2 = bi_from_i64(-v_num * (int64_t)N);
        if (v_num <= 0 || v_den <= 0 || p_at_2.sign >= 0 || bi_cmp(&p_at_2, &want_p2) != 0) {
            if (verbose) printf("REJECT N=%d v=%lld/%lld: P(2) identity or v>0 failed\n",
                                N, (long long)v_num, (long long)v_den);
            return 1;
        }
        if ((N % 2) != 0) {
            BigInt p_at_m2 = poly_eval_scaled(&P_minus_2q, &neg_two_dy, 0);
            if (p_at_m2.sign >= 0) {
                if (verbose) printf("REJECT N=%d v=%lld/%lld: odd-N P(-2) >= 2\n",
                                    N, (long long)v_num, (long long)v_den);
                return 1;
            }
        }
    }

    st_P2 = build_sturm(&P_minus_2q);
    if (st_P2.s[st_P2.count - 1].deg != 0) {
        if (verbose) printf("REJECT N=%d v=%lld/%lld: P-2 not square-free\n",
                            N, (long long)v_num, (long long)v_den);
        return 1;
    }
    {
        int rcount = sturm_variations_inf(&st_P2, 0) - sturm_variations_inf(&st_P2, 1);
        if (cfg->corrupt_sturm_count) {
            rcount--;
        }
        if (rcount != N) {
            if (verbose) printf("REJECT N=%d v=%lld/%lld: P-2 root count %d != %d\n",
                                N, (long long)v_num, (long long)v_den, rcount, N);
            return 1;
        }
    }

    /* Build Sturm sequence for P' and isolate all N - 1 critical points */
    Pp = poly_deriv(&P);
    st_Pp = build_sturm(&Pp);
    if (st_Pp.s[st_Pp.count - 1].deg != 0) {
        if (verbose) printf("REJECT N=%d v=%lld/%lld: P' not square-free\n",
                            N, (long long)v_num, (long long)v_den);
        return 1;
    }
    while (B < 64 + (int)(v_num / v_den + 2)) {
        B *= 2;
    }
    {
        BigInt nB = bi_from_i64(-B);
        BigInt pB = bi_from_i64(B);
        int tot = sturm_variations_dyadic(&st_Pp, &nB, 0) - sturm_variations_dyadic(&st_Pp, &pB, 0);
        if (tot != N - 1) {
            if (verbose) printf("REJECT N=%d v=%lld/%lld: critical count %d != %d\n",
                                N, (long long)v_num, (long long)v_den, tot, N - 1);
            return 1;
        }
        isolate_rec(&st_Pp, nB, pB, 0, crit, &n_crit, MAX_DEG);
    }
    if (n_crit != N - 1) {
        if (verbose) printf("REJECT N=%d: isolated %d != %d critical points\n", N, n_crit, N - 1);
        return 1;
    }

    /* Classify critical points: local maxima have P'(a) > 0 > P'(b) (or P'' < 0 if exact) and P > 2q */
    for (i = 0; i < n_crit; i++) {
        int is_max = 0;
        if (crit[i].is_exact) {
            Poly Ppp = poly_deriv(&Pp);
            int s2 = poly_sign_dyadic(&Ppp, &crit[i].a_num, crit[i].shift);
            is_max = (s2 < 0);
        } else {
            int sa = poly_sign_dyadic(&Pp, &crit[i].a_num, crit[i].shift);
            int sb = poly_sign_dyadic(&Pp, &crit[i].b_num, crit[i].shift);
            is_max = (sa > 0 && sb < 0);
        }
        /* Evaluate P_minus_2q at a_num */
        {
            int sp2 = poly_sign_dyadic(&P_minus_2q, &crit[i].a_num, crit[i].shift);
            if (is_max && sp2 > 0) {
                /* Compute exact dyadic enclosure for H_j = P(c) / (2 * v_den) */
                /* Compare scaled integer values P(c) = 2*v_den*H_j directly since 2*v_den > 0 is constant across all lobes. */
                int s = crit[i].shift;
                BigInt Pa = poly_eval_scaled(&P, &crit[i].a_num, s);
                BigInt Pb = poly_eval_scaled(&P, &crit[i].b_num, s);
                BigInt lo_val = (bi_cmp(&Pa, &Pb) >= 0) ? Pa : Pb;
                /* MVT upper bound on [a, b]: max |P'(x)| <= sum_{k=1}^N |Pp.c[k-1]| * R_max^{k-1} */
                BigInt M1 = bi_zero();
                BigInt rmax_a = bi_abs(crit[i].a_num);
                BigInt rmax_b = bi_abs(crit[i].b_num);
                BigInt rmax = (bi_cmp(&rmax_a, &rmax_b) >= 0) ? rmax_a : rmax_b;
                /* Integer ceiling R_int >= |c| */
                BigInt rpow = bi_from_i64(1);
                BigInt width_num = bi_sub(&crit[i].b_num, &crit[i].a_num);
                BigInt err_scaled;
                int d;
                /* rmax_int = (rmax >> s) + 1 */
                BigInt rmax_int = rmax;
                for (d = 0; d < s; d++) {
                    rmax_int = bi_shr1(&rmax_int);
                }
                {
                    BigInt one = bi_from_i64(1);
                    rmax_int = bi_add(&rmax_int, &one);
                }
                for (d = 0; d <= Pp.deg; d++) {
                    BigInt ac = bi_abs(Pp.c[d]);
                    BigInt term = bi_mul(&ac, &rpow);
                    M1 = bi_add(&M1, &term);
                    if (d < Pp.deg) {
                        rpow = bi_mul(&rpow, &rmax_int);
                    }
                }
                /* MVT: P(c) <= P(a) + M1 * (b - a), scaled by 2^(N*s):
                   err * 2^(N*s) = M1 * width_num * 2^((N-1)*s) */
                err_scaled = bi_mul(&M1, &width_num);
                if (N > 1 && s > 0) {
                    err_scaled = bi_shl(&err_scaled, (N - 1) * s);
                }
                {
                    BigInt hi_val = bi_add(&Pa, &err_scaled);
                    if (cfg->shrink_bracket_hi && n_lobes == 0) {
                        BigInt delta = bi_shl(&err_scaled, 2);
                        BigInt one = bi_from_i64(1);
                        delta = bi_add(&delta, &one);
                        hi_val = bi_sub(&lo_val, &delta);
                    }
                    if (bi_cmp(&lo_val, &hi_val) > 0) {
                        if (verbose) printf("REJECT N=%d: inverted bracket lo > hi\n", N);
                        return 1;
                    }
                    /* Verify lower bound > 2 * v_den * 2^(N*s) */
                    {
                        BigInt thresh = bi_shl(&two_q, N * s);
                        if (bi_cmp(&lo_val, &thresh) <= 0) {
                            if (verbose) printf("REJECT N=%d: lobe max not strictly > 1\n", N);
                            return 1;
                        }
                    }
                    lobes[n_lobes].j = n_lobes + 1;
                    lobes[n_lobes].lo.num = lo_val;
                    lobes[n_lobes].lo.shift = N * s;
                    lobes[n_lobes].hi.num = hi_val;
                    lobes[n_lobes].hi.shift = N * s;
                    n_lobes++;
                }
            } else if (is_max && sp2 <= 0) {
                if (verbose) printf("REJECT N=%d: local max with P <= 2\n", N);
                return 1;
            } else if (!is_max && sp2 >= 0) {
                if (verbose) printf("REJECT N=%d: local min with P >= 2\n", N);
                return 1;
            }
        }
    }

    if (n_lobes != M) {
        if (verbose) printf("REJECT N=%d v=%lld/%lld: positive lobe count %d != %d\n",
                            N, (long long)v_num, (long long)v_den, n_lobes, M);
        return 1;
    }

    /* Compute Theorem 2 predicted order */
    for (i = 0; i < M; i++) {
        order[i] = i;
    }
    for (i = 0; i < M; i++) {
        for (k = i + 1; k < M; k++) {
            if (!order_key_less(N, lobes[order[i]].j, lobes[order[k]].j)) {
                int tmp = order[i];
                order[i] = order[k];
                order[k] = tmp;
            }
        }
    }
    if (cfg->swap_lobes_0_1 && M >= 2) {
        int tmp = order[0];
        order[0] = order[1];
        order[1] = tmp;
    }

    /* Verify strict disjoint separation hi_{order[k]} < lo_{order[k+1]} */
    for (k = 0; k < M - 1; k++) {
        int i1 = order[k];
        int i2 = order[k + 1];
        if (dyadic_cmp(&lobes[i1].hi, &lobes[i2].lo) >= 0) {
            if (verbose) {
                printf("REJECT N=%d v=%lld/%lld: ordering violation between j=%d and j=%d\n",
                       N, (long long)v_num, (long long)v_den, lobes[i1].j, lobes[i2].j);
            }
            return 1;
        }
    }

    if (verbose) {
        printf("PASS N=%2d v=%lld/%lld M=%d order=[", N, (long long)v_num, (long long)v_den, M);
        for (k = 0; k < M; k++) {
            printf("%s%d", (k > 0) ? "," : "", lobes[order[k]].j);
        }
        printf("] j_first=%d j_last=%d P_first_lo=", lobes[order[0]].j, lobes[order[M - 1]].j);
        bi_print_dec(&lobes[order[0]].lo.num, stdout);
        printf("/2^%d\n", lobes[order[0]].lo.shift);
    }
    return 0;
}

static int run_selftest(void) {
    static const struct {
        int N;
        int64_t vn;
        int64_t vd;
    } controls[] = {
        {5, 1, 1},
        {6, 2, 1},
        {7, 1, 2},
        {7, 2, 1},
        {8, 3, 1},
        {9, 2, 1},
        {10, 1, 1},
        {11, 2, 1}
    };
    int n_ctrl = (int)(sizeof(controls) / sizeof(controls[0]));
    int i;
    int pass_count = 0, reject_count = 0;

    printf("=== SELFTEST: Unsabotaged Controls ===\n");
    for (i = 0; i < n_ctrl; i++) {
        CertConfig cfg;
        memset(&cfg, 0, sizeof(cfg));
        cfg.N = controls[i].N;
        cfg.v_num = controls[i].vn;
        cfg.v_den = controls[i].vd;
        if (run_cert_case(&cfg, 1) != 0) return 1;
        pass_count++;
    }

    printf("=== SELFTEST: Sabotaged Mutants (Expect All Rejected) ===\n");
    for (i = 0; i < 5; i++) {
        CertConfig cfg;
        memset(&cfg, 0, sizeof(cfg));
        cfg.N = 7;
        cfg.v_num = 2;
        cfg.v_den = 1;
        if (i == 0) cfg.swap_lobes_0_1 = 1;
        if (i == 1) cfg.flip_v_sign = 1;
        if (i == 2) cfg.perturb_poly_c1 = 1;
        if (i == 3) cfg.corrupt_sturm_count = 1;
        if (i == 4) cfg.shrink_bracket_hi = 1;
        if (run_cert_case(&cfg, 1) == 0) return 1;
        reject_count++;
    }

    printf("SELFTEST SUMMARY: controls_passed=%d/%d mutants_rejected=%d/5\n",
           pass_count, n_ctrl, reject_count);
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    {
        static const struct {
            int N;
            int64_t vn;
            int64_t vd;
        } suite[] = {
            {3, 1, 1}, {3, 2, 1}, {4, 1, 1}, {4, 2, 1},
            {5, 1, 2}, {5, 1, 1}, {5, 2, 1}, {5, 3, 1},
            {6, 1, 2}, {6, 1, 1}, {6, 2, 1}, {6, 3, 1},
            {7, 1, 2}, {7, 1, 1}, {7, 2, 1}, {7, 3, 1},
            {8, 1, 2}, {8, 1, 1}, {8, 2, 1}, {8, 3, 1},
            {9, 1, 2}, {9, 1, 1}, {9, 2, 1}, {9, 3, 1},
            {10, 1, 1}, {10, 2, 1}, {11, 1, 1}, {11, 2, 1}
        };
        int n_suite = (int)(sizeof(suite) / sizeof(suite[0]));
        int i;
        for (i = 0; i < n_suite; i++) {
            CertConfig cfg;
            memset(&cfg, 0, sizeof(cfg));
            cfg.N = suite[i].N;
            cfg.v_num = suite[i].vn;
            cfg.v_den = suite[i].vd;
            if (run_cert_case(&cfg, 1) != 0) {
                return 1;
            }
        }
        printf("CERTIFIED ALL %d CASES CLEANLY\n", n_suite);
    }
    return 0;
}
