/*
 * sf_ltras_eval.c — Reproducible Native C11 Cryptanalysis of LTRAS
 * (arXiv:2602.05431v1, Liang & Han) and Single-Core Evaluation of Repaired
 * SF-LTRAS (Subset-Flexible Linkable Threshold Ring Adaptor Signature over
 * 256-Bit Prime-Order Ed25519 Subgroup G_L with Hash-to-Curve Event-Scoped
 * Sorted DLEQ Link Tags and Single-Anchor O(1) Schnorr Adaptor Binding)
 *
 * Author: Hao Xu, College of Electronic and Information Engineering, Tongji University
 * Preliminary academic research artifact (December 2026), provided strictly "AS IS".
 */

#ifndef _CRT_SECURE_NO_WARNINGS
#define _CRT_SECURE_NO_WARNINGS
#endif

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#include <windows.h>
static double now_ms(void) {
    static LARGE_INTEGER freq;
    static int init = 0;
    if (!init) { QueryPerformanceFrequency(&freq); init = 1; }
    LARGE_INTEGER c;
    QueryPerformanceCounter(&c);
    return (double)c.QuadPart * 1000.0 / (double)freq.QuadPart;
}
#else
#include <time.h>
static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}
#endif

static volatile int g_bench_sink = 0;

/* ===================== Deterministic Xoshiro256** PRNG ===================== */
static uint64_t rng_s[4] = {
    0x260205431DEC0801ULL, 0x9e3779b97f4a7c15ULL,
    0xbf58476d1ce4e5b9ULL, 0x94d049bb133111ebULL
};
static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_u64(void) {
    const uint64_t result = rotl64(rng_s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = rng_s[1] << 17;
    rng_s[2] ^= rng_s[0]; rng_s[3] ^= rng_s[1];
    rng_s[1] ^= rng_s[2]; rng_s[0] ^= rng_s[3];
    rng_s[2] ^= t; rng_s[3] = rotl64(rng_s[3], 45);
    return result;
}
static void rng_bytes(uint8_t *out, size_t n) {
    size_t i = 0;
    while (i < n) {
        uint64_t v = rng_u64();
        for (int b = 0; b < 8 && i < n; ++b, ++i) out[i] = (uint8_t)(v >> (8 * b));
    }
}

/* ===================== Self-Contained SHA-256 ===================== */
typedef struct {
    uint32_t state[8];
    uint64_t bitlen;
    uint8_t data[64];
    size_t datalen;
} sha256_ctx_t;

static const uint32_t SHA256_K[64] = {
    0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
    0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
    0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
    0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
    0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
    0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
    0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
    0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
};
static inline uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
static void sha256_transform(sha256_ctx_t *ctx, const uint8_t data[64]) {
    uint32_t m[64];
    for (int i = 0; i < 16; ++i)
        m[i] = ((uint32_t)data[i*4]<<24)|((uint32_t)data[i*4+1]<<16)|((uint32_t)data[i*4+2]<<8)|data[i*4+3];
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(m[i-15],7)^rotr32(m[i-15],18)^(m[i-15]>>3);
        uint32_t s1 = rotr32(m[i-2],17)^rotr32(m[i-2],19)^(m[i-2]>>10);
        m[i] = m[i-16] + s0 + m[i-7] + s1;
    }
    uint32_t a=ctx->state[0],b=ctx->state[1],c=ctx->state[2],d=ctx->state[3];
    uint32_t e=ctx->state[4],f=ctx->state[5],g=ctx->state[6],h=ctx->state[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = rotr32(e,6)^rotr32(e,11)^rotr32(e,25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA256_K[i] + m[i];
        uint32_t S0 = rotr32(a,2)^rotr32(a,13)^rotr32(a,22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
    }
    ctx->state[0]+=a; ctx->state[1]+=b; ctx->state[2]+=c; ctx->state[3]+=d;
    ctx->state[4]+=e; ctx->state[5]+=f; ctx->state[6]+=g; ctx->state[7]+=h;
}
static void sha256_init(sha256_ctx_t *ctx) {
    ctx->datalen = 0; ctx->bitlen = 0;
    ctx->state[0]=0x6a09e667U; ctx->state[1]=0xbb67ae85U;
    ctx->state[2]=0x3c6ef372U; ctx->state[3]=0xa54ff53aU;
    ctx->state[4]=0x510e527fU; ctx->state[5]=0x9b05688cU;
    ctx->state[6]=0x1f83d9abU; ctx->state[7]=0x5be0cd19U;
}
static void sha256_update(sha256_ctx_t *ctx, const uint8_t *data, size_t len) {
    for (size_t i = 0; i < len; ++i) {
        ctx->data[ctx->datalen++] = data[i];
        if (ctx->datalen == 64) {
            sha256_transform(ctx, ctx->data);
            ctx->bitlen += 512; ctx->datalen = 0;
        }
    }
}
static void sha256_final(sha256_ctx_t *ctx, uint8_t hash[32]) {
    size_t i = ctx->datalen;
    if (ctx->datalen < 56) {
        ctx->data[i++] = 0x80;
        while (i < 56) ctx->data[i++] = 0x00;
    } else {
        ctx->data[i++] = 0x80;
        while (i < 64) ctx->data[i++] = 0x00;
        sha256_transform(ctx, ctx->data);
        memset(ctx->data, 0, 56);
    }
    ctx->bitlen += ctx->datalen * 8ULL;
    for (int j = 0; j < 8; ++j) ctx->data[63 - j] = (uint8_t)(ctx->bitlen >> (j * 8));
    sha256_transform(ctx, ctx->data);
    for (int j = 0; j < 8; ++j) {
        hash[j*4]=(uint8_t)(ctx->state[j]>>24); hash[j*4+1]=(uint8_t)(ctx->state[j]>>16);
        hash[j*4+2]=(uint8_t)(ctx->state[j]>>8); hash[j*4+3]=(uint8_t)(ctx->state[j]);
    }
}

/* ===================== Field F_{2^255 - 19} & Ed25519 Subgroup G_L ===================== */
typedef struct { uint64_t v[5]; } fe255_t;
static const uint64_t MASK51 = (1ULL << 51) - 1ULL;
static inline void fe_from_u64(fe255_t *r, uint64_t x) {
    r->v[0] = x & MASK51; r->v[1] = x >> 51; r->v[2] = 0; r->v[3] = 0; r->v[4] = 0;
}
static inline void fe_carry(fe255_t *a) {
    uint64_t c;
    c = a->v[0] >> 51; a->v[0] &= MASK51; a->v[1] += c;
    c = a->v[1] >> 51; a->v[1] &= MASK51; a->v[2] += c;
    c = a->v[2] >> 51; a->v[2] &= MASK51; a->v[3] += c;
    c = a->v[3] >> 51; a->v[3] &= MASK51; a->v[4] += c;
    c = a->v[4] >> 51; a->v[4] &= MASK51; a->v[0] += c * 19ULL;
    c = a->v[0] >> 51; a->v[0] &= MASK51; a->v[1] += c;
}
static inline void fe_add(fe255_t *r, const fe255_t *a, const fe255_t *b) {
    for (int i = 0; i < 5; ++i) r->v[i] = a->v[i] + b->v[i];
    fe_carry(r);
}
static inline void fe_sub(fe255_t *r, const fe255_t *a, const fe255_t *b) {
    const uint64_t two_p0 = (MASK51 - 18ULL) * 2ULL;
    const uint64_t two_pi = MASK51 * 2ULL;
    r->v[0] = (a->v[0] + two_p0) - b->v[0];
    for (int i = 1; i < 5; ++i) r->v[i] = (a->v[i] + two_pi) - b->v[i];
    fe_carry(r);
}
static void fe_mul(fe255_t *r, const fe255_t *a, const fe255_t *b) {
    unsigned __int128 t[5];
    uint64_t b1_19=b->v[1]*19ULL, b2_19=b->v[2]*19ULL, b3_19=b->v[3]*19ULL, b4_19=b->v[4]*19ULL;
    t[0]=(unsigned __int128)a->v[0]*b->v[0]+(unsigned __int128)a->v[1]*b4_19+(unsigned __int128)a->v[2]*b3_19+(unsigned __int128)a->v[3]*b2_19+(unsigned __int128)a->v[4]*b1_19;
    t[1]=(unsigned __int128)a->v[0]*b->v[1]+(unsigned __int128)a->v[1]*b->v[0]+(unsigned __int128)a->v[2]*b4_19+(unsigned __int128)a->v[3]*b3_19+(unsigned __int128)a->v[4]*b2_19;
    t[2]=(unsigned __int128)a->v[0]*b->v[2]+(unsigned __int128)a->v[1]*b->v[1]+(unsigned __int128)a->v[2]*b->v[0]+(unsigned __int128)a->v[3]*b4_19+(unsigned __int128)a->v[4]*b3_19;
    t[3]=(unsigned __int128)a->v[0]*b->v[3]+(unsigned __int128)a->v[1]*b->v[2]+(unsigned __int128)a->v[2]*b->v[1]+(unsigned __int128)a->v[3]*b->v[0]+(unsigned __int128)a->v[4]*b4_19;
    t[4]=(unsigned __int128)a->v[0]*b->v[4]+(unsigned __int128)a->v[1]*b->v[3]+(unsigned __int128)a->v[2]*b->v[2]+(unsigned __int128)a->v[3]*b->v[1]+(unsigned __int128)a->v[4]*b->v[0];
    uint64_t c;
    r->v[0]=(uint64_t)t[0]&MASK51; c=(uint64_t)(t[0]>>51);
    t[1]+=c; r->v[1]=(uint64_t)t[1]&MASK51; c=(uint64_t)(t[1]>>51);
    t[2]+=c; r->v[2]=(uint64_t)t[2]&MASK51; c=(uint64_t)(t[2]>>51);
    t[3]+=c; r->v[3]=(uint64_t)t[3]&MASK51; c=(uint64_t)(t[3]>>51);
    t[4]+=c; r->v[4]=(uint64_t)t[4]&MASK51; c=(uint64_t)(t[4]>>51);
    r->v[0]+=c*19ULL; fe_carry(r);
}
static inline void fe_sq(fe255_t *r, const fe255_t *a) { fe_mul(r, a, a); }
static void fe_inv(fe255_t *out, const fe255_t *z) {
    fe255_t acc = *z;
    for (int bit = 253; bit >= 5; --bit) { fe_sq(&acc, &acc); fe_mul(&acc, &acc, z); }
    const int low5[5] = {0, 1, 0, 1, 1};
    for (int i = 0; i < 5; ++i) { fe_sq(&acc, &acc); if (low5[i]) fe_mul(&acc, &acc, z); }
    *out = acc;
}
/* w^((p+3)/8) = w^(2^252 - 2) mod (2^255 - 19) */
static void fe_pow_252_minus_2(fe255_t *out, const fe255_t *w) {
    fe255_t acc = *w;
    for (int i = 0; i < 250; ++i) { fe_sq(&acc, &acc); fe_mul(&acc, &acc, w); }
    fe_sq(&acc, &acc);
    *out = acc;
}
static void fe_to_bytes(const fe255_t *a_in, uint8_t out[32]) {
    fe255_t a = *a_in; fe_carry(&a); fe_carry(&a);
    uint64_t q = (a.v[0] + 19ULL) >> 51;
    q = (a.v[1] + q) >> 51; q = (a.v[2] + q) >> 51; q = (a.v[3] + q) >> 51; q = (a.v[4] + q) >> 51;
    a.v[0] += 19ULL * q;
    uint64_t c;
    c=a.v[0]>>51; a.v[0]&=MASK51;
    a.v[1]+=c; c=a.v[1]>>51; a.v[1]&=MASK51;
    a.v[2]+=c; c=a.v[2]>>51; a.v[2]&=MASK51;
    a.v[3]+=c; c=a.v[3]>>51; a.v[3]&=MASK51;
    a.v[4]+=c; a.v[4]&=MASK51;
    memset(out, 0, 32);
    int bitpos = 0;
    for (int limb = 0; limb < 5; ++limb) {
        uint64_t val = a.v[limb];
        for (int b = 0; b < 51; ++b, ++bitpos)
            if (val & (1ULL << b)) out[bitpos >> 3] |= (uint8_t)(1U << (bitpos & 7));
    }
}
static void fe_from_bytes(fe255_t *a, const uint8_t in[32]) {
    memset(a, 0, sizeof(*a));
    int bitpos = 0;
    for (int limb = 0; limb < 5; ++limb) {
        uint64_t val = 0;
        for (int b = 0; b < 51; ++b, ++bitpos)
            if (bitpos < 255 && (in[bitpos >> 3] & (1U << (bitpos & 7)))) val |= (1ULL << b);
        a->v[limb] = val;
    }
}

typedef struct { fe255_t X, Y, Z, T; } ed_pt_t;
static fe255_t ED_D, ED_2D;
static ed_pt_t ED_B, ED_ID;

static inline void ed_set_id(ed_pt_t *p) {
    fe_from_u64(&p->X, 0); fe_from_u64(&p->Y, 1); fe_from_u64(&p->Z, 1); fe_from_u64(&p->T, 0);
}
static inline void ed_neg(ed_pt_t *r, const ed_pt_t *p) {
    fe255_t zero; fe_from_u64(&zero, 0);
    fe_sub(&r->X, &zero, &p->X);
    r->Y = p->Y; r->Z = p->Z;
    fe_sub(&r->T, &zero, &p->T);
}
static void ed_add(ed_pt_t *r, const ed_pt_t *p, const ed_pt_t *q) {
    fe255_t A, B, C, D, E, F, G, H, t1, t2;
    fe_sub(&t1, &p->Y, &p->X); fe_sub(&t2, &q->Y, &q->X); fe_mul(&A, &t1, &t2);
    fe_add(&t1, &p->Y, &p->X); fe_add(&t2, &q->Y, &q->X); fe_mul(&B, &t1, &t2);
    fe_mul(&t1, &p->T, &q->T); fe_mul(&C, &ED_2D, &t1);
    fe_mul(&t1, &p->Z, &q->Z); fe_add(&D, &t1, &t1);
    fe_sub(&E, &B, &A); fe_sub(&F, &D, &C); fe_add(&G, &D, &C); fe_add(&H, &B, &A);
    fe_mul(&r->X, &E, &F); fe_mul(&r->Y, &G, &H); fe_mul(&r->T, &E, &H); fe_mul(&r->Z, &F, &G);
}
static inline void ed_sub(ed_pt_t *r, const ed_pt_t *p, const ed_pt_t *q) {
    ed_pt_t nq; ed_neg(&nq, q); ed_add(r, p, &nq);
}
static void ed_encode(const ed_pt_t *p, uint8_t out[32]) {
    fe255_t zinv, x, y; uint8_t xb[32];
    fe_inv(&zinv, &p->Z); fe_mul(&x, &p->X, &zinv); fe_mul(&y, &p->Y, &zinv);
    fe_to_bytes(&y, out); fe_to_bytes(&x, xb); out[31] |= (uint8_t)((xb[0] & 1U) << 7);
}
static int ed_eq(const ed_pt_t *p, const ed_pt_t *q) {
    /* Compare X1*Z2 == X2*Z1 and Y1*Z2 == Y2*Z1 without fe_inv! */
    fe255_t lhs, rhs; uint8_t b1[32], b2[32];
    fe_mul(&lhs, &p->X, &q->Z); fe_mul(&rhs, &q->X, &p->Z);
    fe_to_bytes(&lhs, b1); fe_to_bytes(&rhs, b2);
    if (memcmp(b1, b2, 32) != 0) return 0;
    fe_mul(&lhs, &p->Y, &q->Z); fe_mul(&rhs, &q->Y, &p->Z);
    fe_to_bytes(&lhs, b1); fe_to_bytes(&rhs, b2);
    return memcmp(b1, b2, 32) == 0 ? 1 : 0;
}
static int ed_is_id(const ed_pt_t *p) { return ed_eq(p, &ED_ID); }

static void ed25519_init(void) {
    fe255_t num, den, den_inv, zero;
    fe_from_u64(&zero, 0); fe_from_u64(&num, 121665); fe_sub(&num, &zero, &num);
    fe_from_u64(&den, 121666); fe_inv(&den_inv, &den);
    fe_mul(&ED_D, &num, &den_inv); fe_add(&ED_2D, &ED_D, &ED_D);
    static const uint8_t bx_le[32] = {
        0x1a,0xd5,0x25,0x8f,0x60,0x2d,0x56,0xc9,0xb2,0xa7,0x25,0x95,0x60,0xc7,0x2c,0x69,
        0x5c,0xdc,0xd6,0xfd,0x31,0xe2,0xa4,0xc0,0xfe,0x53,0x6e,0xcd,0xd3,0x36,0x69,0x21
    };
    static const uint8_t by_le[32] = {
        0x58,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,
        0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66
    };
    fe_from_bytes(&ED_B.X, bx_le); fe_from_bytes(&ED_B.Y, by_le);
    fe_from_u64(&ED_B.Z, 1); fe_mul(&ED_B.T, &ED_B.X, &ED_B.Y);
    ed_set_id(&ED_ID);
}

/* Nothing-up-my-sleeve cofactor-cleared hash-to-prime-order-subgroup G_L */
static void ed_hash_to_subgroup(const char *domain, const uint8_t *ctx, size_t ctx_len, ed_pt_t *out) {
    fe255_t one; fe_from_u64(&one, 1);
    for (uint32_t ctr = 0; ctr < 100000U; ++ctr) {
        uint8_t h[32], chk[32], lhs_b[32], rhs_b[32];
        sha256_ctx_t st; sha256_init(&st);
        sha256_update(&st, (const uint8_t *)domain, strlen(domain));
        sha256_update(&st, ctx, ctx_len);
        sha256_update(&st, (const uint8_t *)&ctr, 4);
        sha256_final(&st, h);
        h[31] &= 0x7FU;
        fe255_t y, y2, u, v, vinv, w, x, x2, lhs;
        fe_from_bytes(&y, h);
        fe_to_bytes(&y, chk);
        if (memcmp(chk, h, 32) != 0) continue;
        fe_sq(&y2, &y);
        fe_sub(&u, &y2, &one);              /* u = y^2 - 1 */
        fe_mul(&v, &ED_D, &y2);
        fe_add(&v, &v, &one);               /* v = d*y^2 + 1 */
        fe_inv(&vinv, &v);
        fe_mul(&w, &u, &vinv);              /* w = (y^2 - 1)/(d*y^2 + 1) */
        fe_pow_252_minus_2(&x, &w);         /* candidate x = w^((p+3)/8) */
        fe_sq(&x2, &x);
        fe_mul(&lhs, &x2, &v);
        fe_to_bytes(&lhs, lhs_b);
        fe_to_bytes(&u, rhs_b);
        if (memcmp(lhs_b, rhs_b, 32) != 0) continue;
        ed_pt_t P;
        P.X = x; P.Y = y; P.Z = one; fe_mul(&P.T, &x, &y);
        /* Clear cofactor 8: P <- 8 * P in prime-order subgroup G_L */
        ed_add(&P, &P, &P);
        ed_add(&P, &P, &P);
        ed_add(&P, &P, &P);
        if (!ed_is_id(&P)) { *out = P; return; }
    }
    fprintf(stderr, "FATAL: ed_hash_to_subgroup failed\n");
    exit(1);
}

/* ===================== Exact Prime-Field Scalar Arithmetic Z_L ===================== */
typedef struct { uint64_t w[4]; } sc_t;
static const uint64_t ED_L[4] = {
    0x5812631a5cf5d3edULL, 0x14def9dea2f79cd6ULL, 0x0000000000000000ULL, 0x1000000000000000ULL
};
static inline void sc_zero(sc_t *r) { memset(r->w, 0, 32); }
static inline void sc_from_u64(sc_t *r, uint64_t v) { r->w[0] = v; r->w[1] = 0; r->w[2] = 0; r->w[3] = 0; }
static inline int sc_is_zero(const sc_t *a) { return (a->w[0] | a->w[1] | a->w[2] | a->w[3]) == 0; }
static inline int sc_eq(const sc_t *a, const sc_t *b) { return memcmp(a->w, b->w, 32) == 0; }
static int sc256_ge(const uint64_t a[4], const uint64_t b[4]) {
    for (int i = 3; i >= 0; --i) { if (a[i] > b[i]) return 1; if (a[i] < b[i]) return 0; }
    return 1;
}
static void sc256_sub_raw(uint64_t out[4], const uint64_t a[4], const uint64_t b[4]) {
    unsigned __int128 borrow = 0;
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 diff = (unsigned __int128)a[i] - b[i] - borrow;
        out[i] = (uint64_t)diff; borrow = (diff >> 127) & 1U;
    }
}
static void sc_reduce512(const uint64_t prod[8], sc_t *out) {
    uint64_t rem[4] = {0};
    for (int bit = 511; bit >= 0; --bit) {
        rem[3]=(rem[3]<<1)|(rem[2]>>63); rem[2]=(rem[2]<<1)|(rem[1]>>63);
        rem[1]=(rem[1]<<1)|(rem[0]>>63); rem[0]=(rem[0]<<1)|((prod[bit>>6]>>(bit&63))&1ULL);
        if (sc256_ge(rem, ED_L)) sc256_sub_raw(rem, rem, ED_L);
    }
    memcpy(out->w, rem, 32);
}
static void sc_from_hash(const uint8_t h[32], sc_t *out) {
    uint64_t prod[8] = {0};
    memcpy(prod, h, 32);
    sc_reduce512(prod, out);
}
static void sc_rand_nonzero(sc_t *out) {
    do {
        uint8_t raw[32]; rng_bytes(raw, 32);
        sc_from_hash(raw, out);
    } while (sc_is_zero(out));
}
static void sc_add(sc_t *r, const sc_t *a, const sc_t *b) {
    uint64_t s[4]; unsigned __int128 carry = 0;
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 cur = (unsigned __int128)a->w[i] + b->w[i] + carry;
        s[i] = (uint64_t)cur; carry = cur >> 64;
    }
    if (carry || sc256_ge(s, ED_L)) sc256_sub_raw(s, s, ED_L);
    memcpy(r->w, s, 32);
}
static void sc_sub(sc_t *r, const sc_t *a, const sc_t *b) {
    if (sc256_ge(a->w, b->w)) {
        sc256_sub_raw(r->w, a->w, b->w);
    } else {
        uint64_t tmp[4]; unsigned __int128 carry = 0;
        for (int i = 0; i < 4; ++i) {
            unsigned __int128 cur = (unsigned __int128)a->w[i] + ED_L[i] + carry;
            tmp[i] = (uint64_t)cur; carry = cur >> 64;
        }
        sc256_sub_raw(r->w, tmp, b->w);
    }
}
static void sc_neg(sc_t *r, const sc_t *a) {
    sc_t z; sc_zero(&z); sc_sub(r, &z, a);
}
static void sc_mul(sc_t *r, const sc_t *a, const sc_t *b) {
    uint64_t prod[8] = {0};
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 carry = 0;
        for (int j = 0; j < 4; ++j) {
            unsigned __int128 cur = (unsigned __int128)prod[i+j] + (unsigned __int128)a->w[i]*b->w[j] + carry;
            prod[i+j] = (uint64_t)cur; carry = cur >> 64;
        }
        prod[i+4] += (uint64_t)carry;
    }
    sc_reduce512(prod, r);
}
static void sc_inv(sc_t *r, const sc_t *a) {
    /* ED_L - 2 */
    uint64_t exp[4] = { ED_L[0] - 2ULL, ED_L[1], ED_L[2], ED_L[3] };
    sc_t acc, base = *a;
    sc_from_u64(&acc, 1ULL);
    for (int bit = 0; bit < 253; ++bit) {
        if ((exp[bit >> 6] >> (bit & 63)) & 1ULL) sc_mul(&acc, &acc, &base);
        sc_mul(&base, &base, &base);
    }
    *r = acc;
}
static void ed_scalarmult_sc(ed_pt_t *r, const sc_t *s, const ed_pt_t *base) {
    ed_pt_t acc, cur = *base;
    ed_set_id(&acc);
    for (int bit = 0; bit < 253; ++bit) {
        if ((s->w[bit >> 6] >> (bit & 63)) & 1ULL) ed_add(&acc, &acc, &cur);
        ed_add(&cur, &cur, &cur);
    }
    *r = acc;
}

/* ===================== Section 4.3 Baseline LTRAS (arXiv:2602.05431v1) ===================== */
#define MAX_RING 64

typedef struct {
    ed_pt_t g;
    ed_pt_t h;
} ltras_pp_t;

typedef struct {
    sc_t sk;
    ed_pt_t pk;
    uint8_t pk_b[32];
} ring_key_t;

typedef struct {
    ed_pt_t W1;
    ed_pt_t W2;
} ltras_stmt_t;

typedef struct {
    sc_t z;                     /* z_tilde in PreSign, z in full Sign */
    sc_t C[MAX_RING];
    ed_pt_t TAG[MAX_RING];
    int n;
    int t;
} ltras_sig_t;

static void ltras_setup(ltras_pp_t *pp) {
    pp->g = ED_B;
    const uint8_t label[] = "LTRAS-STATIC-GLOBAL-H";
    ed_hash_to_subgroup("LTRAS-SETUP", label, sizeof(label) - 1, &pp->h);
}

static void ltras_keygen(const ltras_pp_t *pp, ring_key_t *k) {
    sc_rand_nonzero(&k->sk);
    ed_scalarmult_sc(&k->pk, &k->sk, &pp->g);
    ed_encode(&k->pk, k->pk_b);
}

static void ltras_genr(const ltras_pp_t *pp, ltras_stmt_t *W, sc_t *w) {
    sc_rand_nonzero(w);
    ed_scalarmult_sc(&W->W1, w, &pp->g);
    ed_scalarmult_sc(&W->W2, w, &pp->h);
}

/* d = H(PK) per Section 4.3 line 687 */
static void ltras_hash_pk(const ring_key_t *PK, int n, sc_t *d) {
    sha256_ctx_t st; sha256_init(&st);
    const char dom[] = "LTRAS-D-PK";
    sha256_update(&st, (const uint8_t *)dom, sizeof(dom) - 1);
    for (int i = 0; i < n; ++i) sha256_update(&st, PK[i].pk_b, 32);
    uint8_t dig[32]; sha256_final(&st, dig);
    sc_from_hash(dig, d);
    if (sc_is_zero(d)) sc_from_u64(d, 1ULL);
}

/* c = H(PK, R, T, m) per Section 4.3 line 687 */
static void ltras_hash_chal(const ring_key_t *PK, int n, const ed_pt_t *R, const ed_pt_t *T,
                            const uint8_t *msg, size_t mlen, sc_t *c_out) {
    uint8_t rb[32], tb[32], dig[32];
    ed_encode(R, rb); ed_encode(T, tb);
    sha256_ctx_t st; sha256_init(&st);
    const char dom[] = "LTRAS-CHAL";
    sha256_update(&st, (const uint8_t *)dom, sizeof(dom) - 1);
    for (int i = 0; i < n; ++i) sha256_update(&st, PK[i].pk_b, 32);
    sha256_update(&st, rb, 32);
    sha256_update(&st, tb, 32);
    sha256_update(&st, msg, mlen);
    sha256_final(&st, dig);
    sc_from_hash(dig, c_out);
}

/* Sliding window y_i = prod_{k=i}^{i+t-1} pk_{k mod n}^d = (sum_{k=i}^{i+t-1} pk_{k mod n})^d */
static void ltras_compute_windows(const ring_key_t *PK, int n, int t, const sc_t *d, ed_pt_t y[MAX_RING]) {
    /* O(n) sliding window addition + n scalar muls by d */
    ed_pt_t win; ed_set_id(&win);
    for (int k = 0; k < t; ++k) ed_add(&win, &win, &PK[k % n].pk);
    ed_scalarmult_sc(&y[0], d, &win);
    for (int i = 1; i < n; ++i) {
        ed_sub(&win, &win, &PK[i - 1].pk);
        ed_add(&win, &win, &PK[(i + t - 1) % n].pk);
        ed_scalarmult_sc(&y[i], d, &win);
    }
}

/* Honest PreSign per Section 4.3 line 684: contiguous block {j, ..., j+t-1} with j in [0, n-t] */
static int ltras_presign(const ltras_pp_t *pp, const ring_key_t *PK, int n, int t,
                         int j_start, const sc_t *SK_block,
                         const uint8_t *msg, size_t mlen, const ltras_stmt_t *W,
                         ltras_sig_t *psig) {
    if (j_start < 0 || j_start > n - t) return 0; /* Line 686: j in [0, n-t] */
    psig->n = n; psig->t = t;
    ed_pt_t tag_sum; ed_set_id(&tag_sum);
    for (int i = 0; i < t; ++i) {
        ed_scalarmult_sc(&psig->TAG[i], &SK_block[i], &pp->h);
        ed_add(&tag_sum, &tag_sum, &psig->TAG[i]);
    }
    sc_t d; ltras_hash_pk(PK, n, &d);
    ed_pt_t y[MAX_RING], l_pt;
    ltras_compute_windows(PK, n, t, &d, y);
    ed_scalarmult_sc(&l_pt, &d, &tag_sum);

    sc_t r, sum_c_other;
    sc_rand_nonzero(&r);
    sc_zero(&sum_c_other);

    ed_pt_t R, T, tmp;
    ed_scalarmult_sc(&R, &r, &pp->g);
    ed_add(&R, &R, &W->W1);
    for (int i = 0; i < n; ++i) {
        if (i == j_start) continue;
        sc_rand_nonzero(&psig->C[i]);
        sc_add(&sum_c_other, &sum_c_other, &psig->C[i]);
        ed_scalarmult_sc(&tmp, &psig->C[i], &y[i]);
        ed_add(&R, &R, &tmp);
    }
    /* T = h^r * W2 * l^(sum_{i != j} c_i) */
    ed_scalarmult_sc(&T, &r, &pp->h);
    ed_add(&T, &T, &W->W2);
    ed_scalarmult_sc(&tmp, &sum_c_other, &l_pt);
    ed_add(&T, &T, &tmp);

    sc_t c_all, sk_sum, cj_d, term;
    ltras_hash_chal(PK, n, &R, &T, msg, mlen, &c_all);
    sc_sub(&psig->C[j_start], &c_all, &sum_c_other);

    sc_zero(&sk_sum);
    for (int i = 0; i < t; ++i) sc_add(&sk_sum, &sk_sum, &SK_block[i]);
    sc_mul(&cj_d, &psig->C[j_start], &d);
    sc_mul(&term, &cj_d, &sk_sum);
    sc_sub(&psig->z, &r, &term);
    return 1;
}

static int ltras_preverify(const ltras_pp_t *pp, const ring_key_t *PK, int n, int t,
                           const ltras_sig_t *psig, const uint8_t *msg, size_t mlen,
                           const ltras_stmt_t *W) {
    if (psig->n != n || psig->t != t) return 0;
    sc_t d; ltras_hash_pk(PK, n, &d);
    ed_pt_t y[MAX_RING], tag_sum, l_pt, R, T, tmp;
    ltras_compute_windows(PK, n, t, &d, y);
    ed_set_id(&tag_sum);
    for (int k = 0; k < t; ++k) ed_add(&tag_sum, &tag_sum, &psig->TAG[k]);
    ed_scalarmult_sc(&l_pt, &d, &tag_sum);

    ed_scalarmult_sc(&R, &psig->z, &pp->g);
    ed_add(&R, &R, &W->W1);
    sc_t c_sum; sc_zero(&c_sum);
    for (int i = 0; i < n; ++i) {
        sc_add(&c_sum, &c_sum, &psig->C[i]);
        ed_scalarmult_sc(&tmp, &psig->C[i], &y[i]);
        ed_add(&R, &R, &tmp);
    }
    ed_scalarmult_sc(&T, &psig->z, &pp->h);
    ed_add(&T, &T, &W->W2);
    ed_scalarmult_sc(&tmp, &c_sum, &l_pt);
    ed_add(&T, &T, &tmp);

    sc_t c_chk;
    ltras_hash_chal(PK, n, &R, &T, msg, mlen, &c_chk);
    return sc_eq(&c_sum, &c_chk);
}

static void ltras_adapt(const ltras_sig_t *psig, const sc_t *w, ltras_sig_t *sig) {
    *sig = *psig;
    sc_add(&sig->z, &psig->z, w);
}

static int ltras_verify(const ltras_pp_t *pp, const ring_key_t *PK, int n, int t,
                        const ltras_sig_t *sig, const uint8_t *msg, size_t mlen) {
    if (sig->n != n || sig->t != t) return 0;
    sc_t d; ltras_hash_pk(PK, n, &d);
    ed_pt_t y[MAX_RING], tag_sum, l_pt, R, T, tmp;
    ltras_compute_windows(PK, n, t, &d, y);
    ed_set_id(&tag_sum);
    for (int k = 0; k < t; ++k) ed_add(&tag_sum, &tag_sum, &sig->TAG[k]);
    ed_scalarmult_sc(&l_pt, &d, &tag_sum);

    ed_scalarmult_sc(&R, &sig->z, &pp->g);
    sc_t c_sum; sc_zero(&c_sum);
    for (int i = 0; i < n; ++i) {
        sc_add(&c_sum, &c_sum, &sig->C[i]);
        ed_scalarmult_sc(&tmp, &sig->C[i], &y[i]);
        ed_add(&R, &R, &tmp);
    }
    ed_scalarmult_sc(&T, &sig->z, &pp->h);
    ed_scalarmult_sc(&tmp, &c_sum, &l_pt);
    ed_add(&T, &T, &tmp);

    sc_t c_chk;
    ltras_hash_chal(PK, n, &R, &T, msg, mlen, &c_chk);
    return sc_eq(&c_sum, &c_chk);
}

static int ltras_ext(const ltras_pp_t *pp, const ltras_stmt_t *W,
                     const ltras_sig_t *psig, const ltras_sig_t *sig, sc_t *w_out) {
    sc_t w;
    sc_sub(&w, &sig->z, &psig->z);
    ed_pt_t chk1, chk2;
    ed_scalarmult_sc(&chk1, &w, &pp->g);
    ed_scalarmult_sc(&chk2, &w, &pp->h);
    if (ed_eq(&chk1, &W->W1) && ed_eq(&chk2, &W->W2)) {
        *w_out = w;
        return 1;
    }
    return 0; /* outputs \bot */
}

static int ltras_link(const ltras_sig_t *s1, const ltras_sig_t *s2) {
    for (int i = 0; i < s1->t; ++i) {
        for (int j = 0; j < s2->t; ++j) {
            if (ed_eq(&s1->TAG[i], &s2->TAG[j])) return 1;
        }
    }
    return 0;
}

/* ===================== Repaired SF-LTRAS Construction ===================== */
/*
 * SF-LTRAS fixes all 4 security theorem breakdowns AND removes the contiguous-window constraint:
 *  1) Standard single-point Schnorr adaptor relation W = w * G (32 B, Bitcoin-compatible, 0 malformed-(W1,W2) vector);
 *  2) Event-scoped link base H_ctx = H_G(ctx) + lexicographically sorted non-identity link tags I_0 < ... < I_{t-1}
 *     over ANY arbitrary t-subset S subseteq {0, ..., n-1} (|S| = t, non-contiguous allowed!);
 *  3) Per-tag sequential Abe-Ohkubo-Suzuki (AOS) 1-of-n DLEQ proofs binding (ctx, PK, I, U, R_ad, m),
 *     enforcing exact membership I_m in {sk_0 H_ctx, ..., sk_{n-1} H_ctx} with pairwise-distinctness
 *     via I_0 < ... < I_{t-1} + distinct PK check -> true t-of-n unforgeability & unconditional pigeonhole linkability;
 *  4) Single ephemeral Schnorr adaptor anchor (U = u*G, R_ad = r_ad*G + W, z_tilde = r_ad - e_ad*u),
 *     preserving O(1) 1-scalar Adapt (z = z_tilde + w) and O(1) collision-free Ext (w = z - z_tilde).
 */

typedef struct {
    ed_pt_t U;
    uint8_t U_b[32];
    ed_pt_t R_ad;
    uint8_t R_ad_b[32];
    sc_t z;                         /* z_tilde in PreSign, z in full Sign */
    ed_pt_t I[MAX_RING];
    uint8_t I_b[MAX_RING][32];
    sc_t c0[MAX_RING];              /* t seed challenges c_{m, 0} */
    sc_t s[MAX_RING][MAX_RING];     /* t x n AOS DLEQ responses */
    int n;
    int t;
} sf_ltras_sig_t;

static void sf_ltras_genr(ed_pt_t *W, sc_t *w) {
    sc_rand_nonzero(w);
    ed_scalarmult_sc(W, w, &ED_B);
}

static void sf_ltras_transcript_digest(const uint8_t *ctx, size_t ctx_len,
                                       const ring_key_t *PK, int n, int t,
                                       const uint8_t I_b[MAX_RING][32],
                                       const uint8_t U_b[32], const uint8_t R_ad_b[32],
                                       const uint8_t *msg, size_t mlen,
                                       uint8_t tr_out[32]) {
    sha256_ctx_t st; sha256_init(&st);
    const char dom[] = "SF-LTRAS-TR-V1";
    sha256_update(&st, (const uint8_t *)dom, sizeof(dom) - 1);
    uint32_t meta[3] = { (uint32_t)ctx_len, (uint32_t)n, (uint32_t)t };
    sha256_update(&st, (const uint8_t *)meta, sizeof(meta));
    sha256_update(&st, ctx, ctx_len);
    for (int i = 0; i < n; ++i) sha256_update(&st, PK[i].pk_b, 32);
    for (int m = 0; m < t; ++m) sha256_update(&st, I_b[m], 32);
    sha256_update(&st, U_b, 32);
    sha256_update(&st, R_ad_b, 32);
    sha256_update(&st, msg, mlen);
    sha256_final(&st, tr_out);
}

static void sf_ltras_adaptor_chal(const uint8_t tr[32], sc_t *e_ad) {
    sha256_ctx_t st; sha256_init(&st);
    const char dom[] = "SF-LTRAS-EAD";
    sha256_update(&st, (const uint8_t *)dom, sizeof(dom) - 1);
    sha256_update(&st, tr, 32);
    uint8_t dig[32]; sha256_final(&st, dig);
    sc_from_hash(dig, e_ad);
    if (sc_is_zero(e_ad)) sc_from_u64(e_ad, 1ULL);
}

static void sf_ltras_ring_step_hash(const uint8_t tr[32], int tag_idx, int ring_idx,
                                    const ed_pt_t *L_pt, const ed_pt_t *R_pt, sc_t *c_next) {
    uint8_t lb[32], rb[32], dig[32];
    ed_encode(L_pt, lb); ed_encode(R_pt, rb);
    uint32_t idx_pair[2] = { (uint32_t)tag_idx, (uint32_t)ring_idx };
    sha256_ctx_t st; sha256_init(&st);
    const char dom[] = "SF-LTRAS-AOS";
    sha256_update(&st, (const uint8_t *)dom, sizeof(dom) - 1);
    sha256_update(&st, tr, 32);
    sha256_update(&st, (const uint8_t *)idx_pair, sizeof(idx_pair));
    sha256_update(&st, lb, 32);
    sha256_update(&st, rb, 32);
    sha256_final(&st, dig);
    sc_from_hash(dig, c_next);
}

static int sf_check_ring_valid(const ring_key_t *PK, int n, int t) {
    if (t < 1 || t > n || n > MAX_RING) return 0;
    for (int i = 0; i < n; ++i) {
        if (ed_is_id(&PK[i].pk)) return 0;
        for (int j = i + 1; j < n; ++j) {
            if (memcmp(PK[i].pk_b, PK[j].pk_b, 32) == 0) return 0;
        }
    }
    return 1;
}

typedef struct {
    int ring_idx;
    sc_t sk;
    ed_pt_t tag;
    uint8_t tag_b[32];
} sf_tag_slot_t;

static int cmp_tag_slot(const void *a, const void *b) {
    const sf_tag_slot_t *pa = (const sf_tag_slot_t *)a;
    const sf_tag_slot_t *pb = (const sf_tag_slot_t *)b;
    return memcmp(pa->tag_b, pb->tag_b, 32);
}

/* SF-LTRAS PreSign over ANY arbitrary t-subset S_idx[0..t-1] subseteq {0..n-1} */
static int sf_ltras_presign(const uint8_t *ctx, size_t ctx_len,
                            const ring_key_t *PK, int n, int t,
                            const int *S_idx, const sc_t *S_sk,
                            const uint8_t *msg, size_t mlen,
                            const ed_pt_t *W, sf_ltras_sig_t *psig) {
    if (!sf_check_ring_valid(PK, n, t) || ed_is_id(W)) return 0;
    for (int a = 0; a < t; ++a) {
        if (S_idx[a] < 0 || S_idx[a] >= n) return 0;
        for (int b = a + 1; b < t; ++b) if (S_idx[a] == S_idx[b]) return 0;
    }
    psig->n = n; psig->t = t;
    ed_pt_t H_ctx;
    ed_hash_to_subgroup("SF-LTRAS-HCTX", ctx, ctx_len, &H_ctx);

    sf_tag_slot_t slots[MAX_RING];
    for (int m = 0; m < t; ++m) {
        slots[m].ring_idx = S_idx[m];
        slots[m].sk = S_sk[m];
        ed_scalarmult_sc(&slots[m].tag, &S_sk[m], &H_ctx);
        ed_encode(&slots[m].tag, slots[m].tag_b);
    }
    /* Lexicographically sort link tags to hide ring index positions! */
    qsort(slots, (size_t)t, sizeof(sf_tag_slot_t), cmp_tag_slot);
    for (int m = 0; m < t; ++m) {
        psig->I[m] = slots[m].tag;
        memcpy(psig->I_b[m], slots[m].tag_b, 32);
        if (m > 0 && memcmp(psig->I_b[m - 1], psig->I_b[m], 32) >= 0) return 0;
    }

    /* Sample ephemeral anchor U = u*G and adaptor commitment R_ad = r_ad*G + W */
    sc_t u_ephem, r_ad;
    sc_rand_nonzero(&u_ephem);
    sc_rand_nonzero(&r_ad);
    ed_scalarmult_sc(&psig->U, &u_ephem, &ED_B);
    ed_encode(&psig->U, psig->U_b);
    ed_pt_t rG;
    ed_scalarmult_sc(&rG, &r_ad, &ED_B);
    ed_add(&psig->R_ad, &rG, W);
    ed_encode(&psig->R_ad, psig->R_ad_b);

    uint8_t tr[32];
    sf_ltras_transcript_digest(ctx, ctx_len, PK, n, t, psig->I_b, psig->U_b, psig->R_ad_b, msg, mlen, tr);

    /* Generate t sequential AOS 1-of-n DLEQ ring proofs */
    for (int m = 0; m < t; ++m) {
        int pi = slots[m].ring_idx;
        sc_t alpha, c_cur;
        sc_rand_nonzero(&alpha);
        ed_pt_t L_pt, R_pt, tmp1, tmp2;
        ed_scalarmult_sc(&L_pt, &alpha, &ED_B);
        ed_scalarmult_sc(&R_pt, &alpha, &H_ctx);
        int next_i = (pi + 1) % n;
        sf_ltras_ring_step_hash(tr, m, pi, &L_pt, &R_pt, &c_cur);
        if (next_i == 0) psig->c0[m] = c_cur;

        for (int step = 1; step < n; ++step) {
            int i = (pi + step) % n;
            sc_rand_nonzero(&psig->s[m][i]);
            ed_scalarmult_sc(&tmp1, &psig->s[m][i], &ED_B);
            ed_scalarmult_sc(&tmp2, &c_cur, &PK[i].pk);
            ed_add(&L_pt, &tmp1, &tmp2);

            ed_scalarmult_sc(&tmp1, &psig->s[m][i], &H_ctx);
            ed_scalarmult_sc(&tmp2, &c_cur, &psig->I[m]);
            ed_add(&R_pt, &tmp1, &tmp2);

            int ni = (i + 1) % n;
            sf_ltras_ring_step_hash(tr, m, i, &L_pt, &R_pt, &c_cur);
            if (ni == 0) psig->c0[m] = c_cur;
        }
        /* c_cur is now c_{m, pi}; close loop: s_{m, pi} = alpha - c_{m, pi} * sk_{pi} */
        sc_t c_sk;
        sc_mul(&c_sk, &c_cur, &slots[m].sk);
        sc_sub(&psig->s[m][pi], &alpha, &c_sk);
    }

    /* Compute single adaptor scalar z_tilde = r_ad - e_ad * u_ephem */
    sc_t e_ad, eu;
    sf_ltras_adaptor_chal(tr, &e_ad);
    sc_mul(&eu, &e_ad, &u_ephem);
    sc_sub(&psig->z, &r_ad, &eu);
    return 1;
}

static int sf_ltras_verify_core(const uint8_t *ctx, size_t ctx_len,
                                const ring_key_t *PK, int n, int t,
                                const sf_ltras_sig_t *sig,
                                const uint8_t *msg, size_t mlen,
                                const ed_pt_t *opt_W /* NULL for Verify, non-NULL for PreVerify */) {
    if (sig->n != n || sig->t != t) return 0;
    if (!sf_check_ring_valid(PK, n, t)) return 0;
    if (ed_is_id(&sig->U) || ed_is_id(&sig->R_ad)) return 0;
    if (opt_W != NULL && ed_is_id(opt_W)) return 0;

    uint8_t chk_b[32];
    ed_encode(&sig->U, chk_b);
    if (memcmp(chk_b, sig->U_b, 32) != 0) return 0;
    ed_encode(&sig->R_ad, chk_b);
    if (memcmp(chk_b, sig->R_ad_b, 32) != 0) return 0;

    /* Check strictly sorted non-identity link tags I_0 < I_1 < ... < I_{t-1} */
    for (int m = 0; m < t; ++m) {
        if (ed_is_id(&sig->I[m])) return 0;
        ed_encode(&sig->I[m], chk_b);
        if (memcmp(chk_b, sig->I_b[m], 32) != 0) return 0;
        if (m > 0 && memcmp(sig->I_b[m - 1], sig->I_b[m], 32) >= 0) return 0;
    }

    ed_pt_t H_ctx;
    ed_hash_to_subgroup("SF-LTRAS-HCTX", ctx, ctx_len, &H_ctx);

    uint8_t tr[32];
    sf_ltras_transcript_digest(ctx, ctx_len, PK, n, t, sig->I_b, sig->U_b, sig->R_ad_b, msg, mlen, tr);

    /* Verify all t sequential AOS DLEQ ring cycles */
    for (int m = 0; m < t; ++m) {
        sc_t c_cur = sig->c0[m];
        for (int i = 0; i < n; ++i) {
            ed_pt_t L_pt, R_pt, tmp1, tmp2;
            ed_scalarmult_sc(&tmp1, &sig->s[m][i], &ED_B);
            ed_scalarmult_sc(&tmp2, &c_cur, &PK[i].pk);
            ed_add(&L_pt, &tmp1, &tmp2);

            ed_scalarmult_sc(&tmp1, &sig->s[m][i], &H_ctx);
            ed_scalarmult_sc(&tmp2, &c_cur, &sig->I[m]);
            ed_add(&R_pt, &tmp1, &tmp2);

            sf_ltras_ring_step_hash(tr, m, i, &L_pt, &R_pt, &c_cur);
        }
        if (!sc_eq(&c_cur, &sig->c0[m])) return 0;
    }

    /* Verify Schnorr adaptor equation: z*G (+ W) + e_ad*U == R_ad */
    sc_t e_ad;
    sf_ltras_adaptor_chal(tr, &e_ad);
    ed_pt_t zG, eU, lhs;
    ed_scalarmult_sc(&zG, &sig->z, &ED_B);
    if (opt_W != NULL) ed_add(&zG, &zG, opt_W);
    ed_scalarmult_sc(&eU, &e_ad, &sig->U);
    ed_add(&lhs, &zG, &eU);
    return ed_eq(&lhs, &sig->R_ad);
}

static int sf_ltras_preverify(const uint8_t *ctx, size_t ctx_len,
                              const ring_key_t *PK, int n, int t,
                              const sf_ltras_sig_t *psig,
                              const uint8_t *msg, size_t mlen, const ed_pt_t *W) {
    return sf_ltras_verify_core(ctx, ctx_len, PK, n, t, psig, msg, mlen, W);
}

/* O(1) 1-scalar Adapt! */
static void sf_ltras_adapt(const sf_ltras_sig_t *psig, const sc_t *w, sf_ltras_sig_t *sig) {
    *sig = *psig;
    sc_add(&sig->z, &psig->z, w);
}

static int sf_ltras_verify(const uint8_t *ctx, size_t ctx_len,
                           const ring_key_t *PK, int n, int t,
                           const sf_ltras_sig_t *sig,
                           const uint8_t *msg, size_t mlen) {
    return sf_ltras_verify_core(ctx, ctx_len, PK, n, t, sig, msg, mlen, NULL);
}

/* O(1) collision-free Ext! */
static int sf_ltras_ext(const ed_pt_t *W, const sf_ltras_sig_t *psig,
                        const sf_ltras_sig_t *sig, sc_t *w_out) {
    sc_t w;
    sc_sub(&w, &sig->z, &psig->z);
    ed_pt_t chk;
    ed_scalarmult_sc(&chk, &w, &ED_B);
    if (ed_eq(&chk, W)) {
        *w_out = w;
        return 1;
    }
    return 0;
}

/* Sorted merge-scan Link in O(t) byte comparisons! */
static int sf_ltras_link(const sf_ltras_sig_t *s1, const sf_ltras_sig_t *s2) {
    int i = 0, j = 0;
    while (i < s1->t && j < s2->t) {
        int c = memcmp(s1->I_b[i], s2->I_b[j], 32);
        if (c == 0) return 1;
        if (c < 0) ++i; else ++j;
    }
    return 0;
}

/* ===================== Z_L Linear Solver for Circulant Sub-Threshold Forgery (ATK-2) ===================== */
static int gcd_int(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }

/*
 * Solves M_{t,n}^T * w = target over Z_L via exact Z_L Gaussian elimination,
 * where (M_{t,n})_{i, k} = 1 iff (k - i) mod n < t, and target_k = (t / gcd(t,n)) for k < gcd(t,n), 0 otherwise.
 */
static int solve_circulant_subthreshold_weights(int t, int n, sc_t w_out[MAX_RING]) {
    int g0 = gcd_int(t, n);
    sc_t A[MAX_RING][MAX_RING + 1];
    for (int r = 0; r < n; ++r) {
        for (int c = 0; c <= n; ++c) sc_zero(&A[r][c]);
        /* Row r of M_{t,n}^T: column i has M_{i, r} = 1 iff ((r - i) mod n) < t */
        for (int i = 0; i < n; ++i) {
            int diff = (r - i) % n;
            if (diff < 0) diff += n;
            if (diff < t) sc_from_u64(&A[r][i], 1ULL);
        }
        if (r < g0) sc_from_u64(&A[r][n], (uint64_t)(t / g0));
    }

    int pivot_col[MAX_RING];
    for (int i = 0; i < n; ++i) pivot_col[i] = -1;
    int row = 0;
    for (int col = 0; col < n && row < n; ++col) {
        int sel = -1;
        for (int r = row; r < n; ++r) {
            if (!sc_is_zero(&A[r][col])) { sel = r; break; }
        }
        if (sel < 0) continue;
        if (sel != row) {
            for (int c = col; c <= n; ++c) {
                sc_t tmp = A[row][c]; A[row][c] = A[sel][c]; A[sel][c] = tmp;
            }
        }
        sc_t inv_p; sc_inv(&inv_p, &A[row][col]);
        for (int c = col; c <= n; ++c) sc_mul(&A[row][c], &A[row][c], &inv_p);
        for (int r = 0; r < n; ++r) {
            if (r == row || sc_is_zero(&A[r][col])) continue;
            sc_t fac = A[r][col], prod;
            for (int c = col; c <= n; ++c) {
                sc_mul(&prod, &fac, &A[row][c]);
                sc_sub(&A[r][c], &A[r][c], &prod);
            }
        }
        pivot_col[row] = col;
        ++row;
    }
    for (int i = 0; i < n; ++i) sc_zero(&w_out[i]);
    for (int r = 0; r < row; ++r) {
        w_out[pivot_col[r]] = A[r][n];
    }
    return g0;
}

/* ===================== Main Reproducible Evaluation Driver ===================== */
int main(void) {
    ed25519_init();
    printf("========================================================================\n");
    printf(" Cryptanalysis of LTRAS (arXiv:2602.05431v1) & Evaluation of SF-LTRAS\n");
    printf(" 256-Bit Prime-Order Ed25519 Subgroup G_L (Native C11, Single-Core)\n");
    printf("========================================================================\n\n");

    ltras_pp_t pp;
    ltras_setup(&pp);

    /* Subgroup prime-order sanity check: L * pp.h == ED_ID */
    {
        ed_pt_t acc, cur = pp.h; ed_set_id(&acc);
        for (int bit = 0; bit < 253; ++bit) {
            if ((ED_L[bit >> 6] >> (bit & 63)) & 1ULL) ed_add(&acc, &acc, &cur);
            ed_add(&cur, &cur, &cur);
        }
        if (!ed_is_id(&acc)) { fprintf(stderr, "Subgroup order check failed!\n"); return 1; }
    }

    /* 0. Patched Honest Baseline Sanity Check (500/500) */
    int honest_ltras_ok = 0, honest_sf_ok = 0;
    {
        const int N = 10, T = 5;
        ring_key_t PK[MAX_RING];
        for (int i = 0; i < N; ++i) ltras_keygen(&pp, &PK[i]);
        const uint8_t msg[] = "honest-cross-chain-tx";
        const uint8_t ctx[] = "monero-epoch-2026-12";
        for (int tr = 0; tr < 500; ++tr) {
            ltras_stmt_t W; sc_t w, w_ext;
            ltras_genr(&pp, &W, &w);
            sc_t sk_blk[MAX_RING];
            for (int k = 0; k < T; ++k) sk_blk[k] = PK[2 + k].sk;
            ltras_sig_t ps, fs;
            ltras_presign(&pp, PK, N, T, 2, sk_blk, msg, sizeof(msg) - 1, &W, &ps);
            int pv = ltras_preverify(&pp, PK, N, T, &ps, msg, sizeof(msg) - 1, &W);
            ltras_adapt(&ps, &w, &fs);
            int fv = ltras_verify(&pp, PK, N, T, &fs, msg, sizeof(msg) - 1);
            int ex = ltras_ext(&pp, &W, &ps, &fs, &w_ext);
            if (pv && fv && ex && sc_eq(&w, &w_ext)) ++honest_ltras_ok;

            ed_pt_t W_sf; sc_t w_sf, w_sf_ext;
            sf_ltras_genr(&W_sf, &w_sf);
            int s_idx[5] = { 0, 3, 5, 7, 9 }; /* Non-contiguous 5-of-10 subset! */
            sc_t s_sk[5];
            for (int k = 0; k < T; ++k) s_sk[k] = PK[s_idx[k]].sk;
            sf_ltras_sig_t sps, sfs;
            sf_ltras_presign(ctx, sizeof(ctx) - 1, PK, N, T, s_idx, s_sk, msg, sizeof(msg) - 1, &W_sf, &sps);
            int spv = sf_ltras_preverify(ctx, sizeof(ctx) - 1, PK, N, T, &sps, msg, sizeof(msg) - 1, &W_sf);
            sf_ltras_adapt(&sps, &w_sf, &sfs);
            int sfv = sf_ltras_verify(ctx, sizeof(ctx) - 1, PK, N, T, &sfs, msg, sizeof(msg) - 1);
            int sex = sf_ltras_ext(&W_sf, &sps, &sfs, &w_sf_ext);
            if (spv && sfv && sex && sc_eq(&w_sf, &w_sf_ext)) ++honest_sf_ok;
        }
    }
    printf("[Sanity] Honest LTRAS completeness: %d/500 | Honest SF-LTRAS (non-contiguous): %d/500\n\n",
           honest_ltras_ok, honest_sf_ok);

    /* =========================================================================
     * EXP-1 (ATK-1): Theorem 3 (Witness Extractability) Falsification &
     * Cross-Chain Atomic Swap Asset Theft Across All (t, n)
     * ========================================================================= */
    const int atk1_cfgs[4][2] = { {1, 10}, {2, 10}, {5, 10}, {8, 16} };
    int atk1_ltras_theft[4] = {0}, atk1_sf_theft[4] = {0};
    for (int ci = 0; ci < 4; ++ci) {
        int t = atk1_cfgs[ci][0], n = atk1_cfgs[ci][1];
        ring_key_t PK[MAX_RING];
        for (int i = 0; i < n; ++i) ltras_keygen(&pp, &PK[i]);
        sc_t d; ltras_hash_pk(PK, n, &d);
        const uint8_t msg[] = "atomic-swap-monero-leg-tx";
        const uint8_t ctx[] = "swap-epoch-01";

        for (int tr = 0; tr < 500; ++tr) {
            /* Bob holds Bitcoin witness w2, sends malformed LTRAS W* = (w1*G, w2*H) with w1 != w2 */
            sc_t w1, w2;
            sc_rand_nonzero(&w1);
            do { sc_rand_nonzero(&w2); } while (sc_eq(&w1, &w2));
            ltras_stmt_t W_mal;
            ed_scalarmult_sc(&W_mal.W1, &w1, &pp.g);
            ed_scalarmult_sc(&W_mal.W2, &w2, &pp.h);

            sc_t sk_blk[MAX_RING];
            for (int k = 0; k < t; ++k) sk_blk[k] = PK[k].sk;
            ltras_sig_t psig, sig_forged;
            ltras_presign(&pp, PK, n, t, 0, sk_blk, msg, sizeof(msg) - 1, &W_mal, &psig);
            int pv_ok = ltras_preverify(&pp, PK, n, t, &psig, msg, sizeof(msg) - 1, &W_mal);

            /* Bob sets z* = z_tilde + w1 and shifts tag_0' = tag_0 + (w2 - w1)*(c* * d)^{-1} * H */
            sig_forged = psig;
            sc_add(&sig_forged.z, &psig.z, &w1);
            sc_t c_star; sc_zero(&c_star);
            for (int i = 0; i < n; ++i) sc_add(&c_star, &c_star, &psig.C[i]);
            sc_t cd, cd_inv, dw, shift;
            sc_mul(&cd, &c_star, &d);
            sc_inv(&cd_inv, &cd);
            sc_sub(&dw, &w2, &w1);
            sc_mul(&shift, &dw, &cd_inv);
            ed_pt_t delta_tag;
            ed_scalarmult_sc(&delta_tag, &shift, &pp.h);
            ed_add(&sig_forged.TAG[0], &sig_forged.TAG[0], &delta_tag);

            int fv_ok = ltras_verify(&pp, PK, n, t, &sig_forged, msg, sizeof(msg) - 1);
            sc_t w_rec;
            int ext_ok = ltras_ext(&pp, &W_mal, &psig, &sig_forged, &w_rec);
            /* Theft succeeds when Alice's PreVerify=1, Bob's Monero Verify=1, and Alice's Ext=0 (or != w2) */
            if (pv_ok && fv_ok && (!ext_ok || !sc_eq(&w_rec, &w2))) ++atk1_ltras_theft[ci];

            /* Test identical tag-mutation / wrong-witness adaptation attempt on SF-LTRAS */
            ed_pt_t W_sf;
            ed_scalarmult_sc(&W_sf, &w2, &ED_B);
            int s_idx[MAX_RING];
            for (int k = 0; k < t; ++k) s_idx[k] = k;
            sf_ltras_sig_t sps, sfs_bad;
            sf_ltras_presign(ctx, sizeof(ctx) - 1, PK, n, t, s_idx, sk_blk, msg, sizeof(msg) - 1, &W_sf, &sps);
            sfs_bad = sps;
            sc_add(&sfs_bad.z, &sps.z, &w1); /* wrong witness w1 != w2 */
            ed_add(&sfs_bad.I[0], &sfs_bad.I[0], &delta_tag);
            ed_encode(&sfs_bad.I[0], sfs_bad.I_b[0]);
            if (sf_ltras_verify(ctx, sizeof(ctx) - 1, PK, n, t, &sfs_bad, msg, sizeof(msg) - 1)) {
                ++atk1_sf_theft[ci];
            }
        }
        printf("[EXP-1 ATK-1 WitExt/Swap Theft] (t=%d, n=%2d): LTRAS theft = %3d/500 (%.1f%%) | SF-LTRAS = %d/500\n",
               t, n, atk1_ltras_theft[ci], atk1_ltras_theft[ci] / 5.0, atk1_sf_theft[ci]);
    }
    printf("\n");

    /* =========================================================================
     * EXP-2 (ATK-2): Theorem 4 (aEUF-CMA) Falsification via Circulant
     * Sliding-Window Sub-Threshold Forgery (k_corrupt = gcd(t, n) <= t - 1)
     * + Theorem 4 Eq. (925) DL Extraction Formula Verification (0% recovery)
     * ========================================================================= */
    const int atk2_cfgs[5][2] = { {3, 10}, {4, 10}, {6, 10}, {7, 16}, {15, 32} };
    int atk2_k_used[5] = {0}, atk2_ltras_forge[5] = {0}, atk2_ltras_preforge[5] = {0}, atk2_sf_forge[5] = {0};
    for (int ci = 0; ci < 5; ++ci) {
        int t = atk2_cfgs[ci][0], n = atk2_cfgs[ci][1];
        ring_key_t PK[MAX_RING];
        for (int i = 0; i < n; ++i) ltras_keygen(&pp, &PK[i]);
        sc_t d; ltras_hash_pk(PK, n, &d);

        sc_t w_vec[MAX_RING];
        int g0 = solve_circulant_subthreshold_weights(t, n, w_vec);
        atk2_k_used[ci] = g0; /* g0 = gcd(t, n) <= t - 1 corrupted keys! */

        /* Compute S_w = (t / g0) * sum_{k=0}^{g0 - 1} sk_k using ONLY the g0 corrupted keys! */
        sc_t S_w, mult_tg;
        sc_zero(&S_w);
        sc_from_u64(&mult_tg, (uint64_t)(t / g0));
        for (int k = 0; k < g0; ++k) {
            sc_t term; sc_mul(&term, &mult_tg, &PK[k].sk);
            sc_add(&S_w, &S_w, &term);
        }

        const uint8_t ctx[] = "forge-epoch-02";
        for (int tr = 0; tr < 500; ++tr) {
            uint8_t msg[32]; rng_bytes(msg, 32);
            ltras_stmt_t W; sc_t w_wit;
            ltras_genr(&pp, &W, &w_wit);

            /* 1) Forge full signature with 0 oracle queries and only g0 <= t-1 keys! */
            ltras_sig_t fsig;
            fsig.n = n; fsig.t = t;
            ed_scalarmult_sc(&fsig.TAG[0], &S_w, &pp.h);
            for (int m = 1; m < t; ++m) ed_set_id(&fsig.TAG[m]);

            sc_t r, c_chal, cd, cdS;
            sc_rand_nonzero(&r);
            ed_pt_t R_pt, T_pt;
            ed_scalarmult_sc(&R_pt, &r, &pp.g);
            ed_scalarmult_sc(&T_pt, &r, &pp.h);
            ltras_hash_chal(PK, n, &R_pt, &T_pt, msg, 32, &c_chal);
            for (int i = 0; i < n; ++i) sc_mul(&fsig.C[i], &c_chal, &w_vec[i]);
            sc_mul(&cd, &c_chal, &d);
            sc_mul(&cdS, &cd, &S_w);
            sc_sub(&fsig.z, &r, &cdS);

            if (ltras_verify(&pp, PK, n, t, &fsig, msg, 32)) ++atk2_ltras_forge[ci];

            /* 2) Also forge valid PreSignature on challenger's unknown-witness W! */
            ltras_sig_t fpsig;
            fpsig.n = n; fpsig.t = t;
            ed_scalarmult_sc(&fpsig.TAG[0], &S_w, &pp.h);
            for (int m = 1; m < t; ++m) ed_set_id(&fpsig.TAG[m]);
            sc_rand_nonzero(&r);
            ed_scalarmult_sc(&R_pt, &r, &pp.g); ed_add(&R_pt, &R_pt, &W.W1);
            ed_scalarmult_sc(&T_pt, &r, &pp.h); ed_add(&T_pt, &T_pt, &W.W2);
            ltras_hash_chal(PK, n, &R_pt, &T_pt, msg, 32, &c_chal);
            for (int i = 0; i < n; ++i) sc_mul(&fpsig.C[i], &c_chal, &w_vec[i]);
            sc_mul(&cd, &c_chal, &d);
            sc_mul(&cdS, &cd, &S_w);
            sc_sub(&fpsig.z, &r, &cdS);

            if (ltras_preverify(&pp, PK, n, t, &fpsig, msg, 32, &W)) ++atk2_ltras_preforge[ci];

            /* 3) Attempt sub-threshold forgery on SF-LTRAS with only t - 1 corrupted keys */
            /* Even given t - 1 valid keys, t-th tag must be faked or duplicated; both rejected! */
            sf_ltras_sig_t sf_try;
            ed_pt_t W_sf; sc_t w_sf; sf_ltras_genr(&W_sf, &w_sf);
            int hon_idx[MAX_RING]; sc_t hon_sk[MAX_RING];
            for (int k = 0; k < t; ++k) { hon_idx[k] = k; hon_sk[k] = PK[k].sk; }
            /* Attacker does NOT know PK[t-1].sk; replaces PK[t-1].sk with random guess sk_guess */
            sc_rand_nonzero(&hon_sk[t - 1]);
            if (sf_ltras_presign(ctx, sizeof(ctx) - 1, PK, n, t, hon_idx, hon_sk, msg, 32, &W_sf, &sf_try)) {
                sf_ltras_adapt(&sf_try, &w_sf, &sf_try);
                if (sf_ltras_verify(ctx, sizeof(ctx) - 1, PK, n, t, &sf_try, msg, 32)) ++atk2_sf_forge[ci];
            }
        }
        printf("[EXP-2 ATK-2 Sub-Threshold Forgery] (t=%2d, n=%2d) using ONLY k=%d <= %d keys: LTRAS SignForge=%d/500, PreForge=%d/500 | SF-LTRAS=%d/500\n",
               t, n, g0, t - 1, atk2_ltras_forge[ci], atk2_ltras_preforge[ci], atk2_sf_forge[ci]);
    }

    /* Check Theorem 4 line-925 DL extraction equation across t in {1, 2, 5} (500 forked pairs each) */
    int thm4_eq925_recover[3] = {0};
    const int eq_t_vals[3] = {1, 2, 5};
    for (int ti = 0; ti < 3; ++ti) {
        int t = eq_t_vals[ti], n = 10;
        ring_key_t PK[MAX_RING];
        for (int i = 0; i < n; ++i) ltras_keygen(&pp, &PK[i]);
        sc_t d; ltras_hash_pk(PK, n, &d);
        ed_pt_t y[MAX_RING]; ltras_compute_windows(PK, n, t, &d, y);
        int u_star = 2; /* target DL index pk_{u*} = g^alpha */

        for (int tr = 0; tr < 500; ++tr) {
            /* Construct two valid forked transcripts (z*, C*) and (z', C') sharing identical R* and T* with c* != c' and c*_{u*} != c'_{u*} */
            sc_t r, sk_sum; sc_rand_nonzero(&r); sc_zero(&sk_sum);
            for (int k = 0; k < t; ++k) sc_add(&sk_sum, &sk_sum, &PK[u_star + k].sk);

            sc_t C1[MAX_RING], C2[MAX_RING], c_tot1, c_tot2, sum1, sum2;
            sc_rand_nonzero(&c_tot1);
            do { sc_rand_nonzero(&c_tot2); } while (sc_eq(&c_tot1, &c_tot2));
            sc_zero(&sum1); sc_zero(&sum2);
            for (int i = 0; i < n; ++i) {
                if (i == u_star) continue;
                sc_rand_nonzero(&C1[i]);
                /* In second forked execution after random-oracle rewind, adversary picks fresh C2[i] (or even identical C2[i]=C1[i] for t=1!) */
                if (t == 1) C2[i] = C1[i]; else sc_rand_nonzero(&C2[i]);
                sc_add(&sum1, &sum1, &C1[i]);
                sc_add(&sum2, &sum2, &C2[i]);
            }
            sc_sub(&C1[u_star], &c_tot1, &sum1);
            sc_sub(&C2[u_star], &c_tot2, &sum2);
            if (sc_eq(&C1[u_star], &C2[u_star])) { sc_add(&C2[u_star], &C2[u_star], &d); }

            /* Compute true z1, z2 satisfying g^{z1} prod y_i^{C1[i]} == g^r == g^{z2} prod y_i^{C2[i]} */
            sc_t exp1, exp2, z1, z2;
            sc_zero(&exp1); sc_zero(&exp2);
            for (int i = 0; i < n; ++i) {
                sc_t win_sk; sc_zero(&win_sk);
                for (int k = 0; k < t; ++k) sc_add(&win_sk, &win_sk, &PK[(i + k) % n].sk);
                sc_t d_win, t1, t2;
                sc_mul(&d_win, &d, &win_sk);
                sc_mul(&t1, &C1[i], &d_win); sc_add(&exp1, &exp1, &t1);
                sc_mul(&t2, &C2[i], &d_win); sc_add(&exp2, &exp2, &t2);
            }
            sc_sub(&z1, &r, &exp1);
            sc_sub(&z2, &r, &exp2);

            /* Apply Paper's Theorem 4 Eq. (line 925): alpha_paper = (z* - z') / ((c*_{i*} - c'_{i*}) * d) - sum_{k=i*+1}^{i*+t-1} sk_k */
            sc_t num, dc, denom, denom_inv, frac, tail_sum, alpha_paper;
            sc_sub(&num, &z1, &z2);
            sc_sub(&dc, &C1[u_star], &C2[u_star]);
            sc_mul(&denom, &dc, &d);
            sc_inv(&denom_inv, &denom);
            sc_mul(&frac, &num, &denom_inv);
            sc_zero(&tail_sum);
            for (int k = 1; k < t; ++k) sc_add(&tail_sum, &tail_sum, &PK[(u_star + k) % n].sk);
            sc_sub(&alpha_paper, &frac, &tail_sum);

            if (sc_eq(&alpha_paper, &PK[u_star].sk)) ++thm4_eq925_recover[ti];
        }
        printf("[EXP-2 Theorem 4 Eq.(925) DL Recovery] (t=%d, n=10): recovered true alpha in %d/500 (%.1f%%)\n",
               t, thm4_eq925_recover[ti], thm4_eq925_recover[ti] / 5.0);
    }
    printf("\n");

    /* =========================================================================
     * EXP-3 (ATK-3): Theorem 6 (Linkability) Falsification —
     * (3a) Zero-Extra-Key Tag-Splitting Double-Spend (|F| = t <= 2t - 1) &
     * (3b) Zero-Key Public Third-Party Tag Malleability (|F| = 0)
     * ========================================================================= */
    const int atk3_cfgs[4][2] = { {2, 10}, {5, 10}, {4, 16}, {8, 16} };
    int atk3a_ltras_ds[4] = {0}, atk3b_ltras_mal[4] = {0};
    int atk3a_sf_ds[4] = {0}, atk3b_sf_mal[4] = {0}, sf_honest_pigeonhole_link[4] = {0};
    for (int ci = 0; ci < 4; ++ci) {
        int t = atk3_cfgs[ci][0], n = atk3_cfgs[ci][1];
        ring_key_t PK[MAX_RING];
        for (int i = 0; i < n; ++i) ltras_keygen(&pp, &PK[i]);
        const uint8_t m1[] = "double-spend-tx-1";
        const uint8_t m2[] = "double-spend-tx-2";
        const uint8_t ctx[] = "utxo-spend-epoch-03";

        sc_t sk_blk[MAX_RING], sk_sum;
        sc_zero(&sk_sum);
        for (int k = 0; k < t; ++k) {
            sk_blk[k] = PK[k].sk;
            sc_add(&sk_sum, &sk_sum, &sk_blk[k]);
        }

        for (int tr = 0; tr < 500; ++tr) {
            ltras_stmt_t W1, W2; sc_t w1, w2;
            ltras_genr(&pp, &W1, &w1);
            ltras_genr(&pp, &W2, &w2);
            ltras_sig_t ps1, ps2, s1, s2;
            ltras_presign(&pp, PK, n, t, 0, sk_blk, m1, sizeof(m1) - 1, &W1, &ps1);
            ltras_presign(&pp, PK, n, t, 0, sk_blk, m2, sizeof(m2) - 1, &W2, &ps2);

            /* Attack 3a: Alice replaces TAG in ps1 and ps2 with fresh random additive shares of sk_sum! */
            sc_t rem1 = sk_sum, rem2 = sk_sum;
            for (int m = 1; m < t; ++m) {
                sc_t d1, d2; sc_rand_nonzero(&d1); sc_rand_nonzero(&d2);
                ed_scalarmult_sc(&ps1.TAG[m], &d1, &pp.h);
                ed_scalarmult_sc(&ps2.TAG[m], &d2, &pp.h);
                sc_sub(&rem1, &rem1, &d1);
                sc_sub(&rem2, &rem2, &d2);
            }
            ed_scalarmult_sc(&ps1.TAG[0], &rem1, &pp.h);
            ed_scalarmult_sc(&ps2.TAG[0], &rem2, &pp.h);

            ltras_adapt(&ps1, &w1, &s1);
            ltras_adapt(&ps2, &w2, &s2);
            if (ltras_verify(&pp, PK, n, t, &s1, m1, sizeof(m1) - 1) &&
                ltras_verify(&pp, PK, n, t, &s2, m2, sizeof(m2) - 1) &&
                ltras_link(&s1, &s2) == 0) {
                ++atk3a_ltras_ds[ci];
            }

            /* Attack 3b: Zero-key observer malleates ALL t tags of honest signature without ANY secret key! */
            ltras_sig_t ps_hon, s_hon, s_mal;
            ltras_presign(&pp, PK, n, t, 0, sk_blk, m1, sizeof(m1) - 1, &W1, &ps_hon);
            ltras_adapt(&ps_hon, &w1, &s_hon);
            s_mal = s_hon;
            ed_pt_t sum_delta; ed_set_id(&sum_delta);
            for (int m = 1; m < t; ++m) {
                sc_t u_rand; sc_rand_nonzero(&u_rand);
                ed_pt_t delta_pt;
                ed_scalarmult_sc(&delta_pt, &u_rand, &pp.g); /* uses ONLY public generator g! */
                ed_add(&s_mal.TAG[m], &s_mal.TAG[m], &delta_pt);
                ed_add(&sum_delta, &sum_delta, &delta_pt);
            }
            ed_sub(&s_mal.TAG[0], &s_mal.TAG[0], &sum_delta);
            if (ltras_verify(&pp, PK, n, t, &s_mal, m1, sizeof(m1) - 1) &&
                ltras_link(&s_hon, &s_mal) == 0) {
                ++atk3b_ltras_mal[ci];
            }

            /* Test SF-LTRAS against (3a) tag-splitting, (3b) public tag malleability, and (3c) 2t-1 pigeonhole overlap */
            ed_pt_t W_sf1, W_sf2; sc_t wsf1, wsf2;
            sf_ltras_genr(&W_sf1, &wsf1); sf_ltras_genr(&W_sf2, &wsf2);
            int idx1[MAX_RING], idx2[MAX_RING];
            sc_t sk1[MAX_RING], sk2[MAX_RING];
            /* Two subsets chosen from at most 2t - 1 corrupted keys {0, ..., 2t - 2} -> must overlap in >= 1 key! */
            for (int k = 0; k < t; ++k) {
                idx1[k] = k; sk1[k] = PK[k].sk;
                idx2[k] = (t - 1) + k; sk2[k] = PK[(t - 1) + k].sk;
            }
            sf_ltras_sig_t sfps1, sfps2, sfs1, sfs2, sfs_mal;
            sf_ltras_presign(ctx, sizeof(ctx) - 1, PK, n, t, idx1, sk1, m1, sizeof(m1) - 1, &W_sf1, &sfps1);
            sf_ltras_presign(ctx, sizeof(ctx) - 1, PK, n, t, idx2, sk2, m2, sizeof(m2) - 1, &W_sf2, &sfps2);
            sf_ltras_adapt(&sfps1, &wsf1, &sfs1);
            sf_ltras_adapt(&sfps2, &wsf2, &sfs2);
            if (sf_ltras_verify(ctx, sizeof(ctx) - 1, PK, n, t, &sfs1, m1, sizeof(m1) - 1) &&
                sf_ltras_verify(ctx, sizeof(ctx) - 1, PK, n, t, &sfs2, m2, sizeof(m2) - 1) &&
                sf_ltras_link(&sfs1, &sfs2) == 1) {
                ++sf_honest_pigeonhole_link[ci];
            }
            /* Try mutating tags in SF-LTRAS */
            sfs_mal = sfs1;
            ed_add(&sfs_mal.I[0], &sfs_mal.I[0], &sum_delta);
            ed_encode(&sfs_mal.I[0], sfs_mal.I_b[0]);
            if (sf_ltras_verify(ctx, sizeof(ctx) - 1, PK, n, t, &sfs_mal, m1, sizeof(m1) - 1)) {
                ++atk3b_sf_mal[ci];
            }
            /* Try splitting sum into fake tags in SF-LTRAS */
            sf_ltras_sig_t sfs_split = sfs1;
            ed_scalarmult_sc(&sfs_split.I[0], &rem1, &pp.h);
            ed_encode(&sfs_split.I[0], sfs_split.I_b[0]);
            if (sf_ltras_verify(ctx, sizeof(ctx) - 1, PK, n, t, &sfs_split, m1, sizeof(m1) - 1)) {
                ++atk3a_sf_ds[ci];
            }
        }
        printf("[EXP-3 ATK-3 Linkability Break] (t=%d, n=%2d): LTRAS TagSplit-DS=%3d/500, 0-Key-Malleate=%3d/500 | SF-LTRAS DS=%d/500, Mal=%d/500, PigeonholeLink=%d/500\n",
               t, n, atk3a_ltras_ds[ci], atk3b_ltras_mal[ci], atk3a_sf_ds[ci], atk3b_sf_mal[ci], sf_honest_pigeonhole_link[ci]);
    }
    printf("\n");

    /* =========================================================================
     * EXP-4 (ATK-4): Theorem 5 (Pre-Signature Anonymity) Falsification,
     * Aborted-Swap Cross-Session Tracking & Non-Contiguous UTXO Failure
     * ========================================================================= */
    int atk4_fixed_ring_win = 0, atk4_t1_perm_win = 0;
    int atk4_aborted_swap_track_ltras = 0, atk4_aborted_swap_track_sf = 0;
    int atk4_cosigner_deanon_ltras = 0;
    int noncontig_ltras_ok = 0, noncontig_sf_ok = 0;
    {
        const int N = 16, T = 4;
        ring_key_t PK[MAX_RING];
        for (int i = 0; i < N; ++i) ltras_keygen(&pp, &PK[i]);
        const uint8_t m_qry[] = "pso-allowed-query";
        const uint8_t m_chal[] = "aanon-challenge-msg";

        for (int tr = 0; tr < 500; ++tr) {
            ltras_stmt_t W; sc_t w; ltras_genr(&pp, &W, &w);
            /* 1) Fixed-ring 1-query aAnon break (Algorithm 3): query S_qry={0,1,2,3}, challenge S0*={1,2,3,4} vs S1*={2,3,4,5} */
            sc_t sk_q[4] = { PK[0].sk, PK[1].sk, PK[2].sk, PK[3].sk };
            ltras_sig_t ps_q, ps_ch;
            ltras_presign(&pp, PK, N, T, 0, sk_q, m_qry, sizeof(m_qry) - 1, &W, &ps_q);

            int b_true = (int)(rng_u64() & 1ULL);
            int j_chal = (b_true == 0) ? 1 : 2;
            sc_t sk_ch[4];
            for (int k = 0; k < T; ++k) sk_ch[k] = PK[j_chal + k].sk;
            ltras_presign(&pp, PK, N, T, j_chal, sk_ch, m_chal, sizeof(m_chal) - 1, &W, &ps_ch);

            /* Distinguisher: check if TAG^*[0] == TAG_qry[1] (= h^{sk_1}) */
            int b_guess = ed_eq(&ps_ch.TAG[0], &ps_q.TAG[1]) ? 0 : 1;
            if (b_guess == b_true) ++atk4_fixed_ring_win;

            /* 2) t=1 permuted-ring 1-query aAnon break: query S={0} on PK_shift=(PK[1], PK[0], PK[2]..), challenge S0*={1} vs S1*={2} on PK */
            ring_key_t PK_shift[MAX_RING];
            memcpy(PK_shift, PK, sizeof(PK));
            PK_shift[0] = PK[1]; PK_shift[1] = PK[0];
            ltras_sig_t ps_t1_q, ps_t1_ch;
            ltras_presign(&pp, PK_shift, N, 1, 0, &PK_shift[0].sk, m_qry, sizeof(m_qry) - 1, &W, &ps_t1_q);
            int b1 = (int)(rng_u64() & 1ULL);
            int j1 = (b1 == 0) ? 1 : 2;
            ltras_presign(&pp, PK, N, 1, j1, &PK[j1].sk, m_chal, sizeof(m_chal) - 1, &W, &ps_t1_ch);
            int b1_guess = ed_eq(&ps_t1_ch.TAG[0], &ps_t1_q.TAG[0]) ? 0 : 1;
            if (b1_guess == b1) ++atk4_t1_perm_win;

            /* 3) Aborted off-chain atomic swap tracking across distinct epoch contexts */
            const uint8_t ctx_abort[] = "offchain-swap-channel-abort-99";
            const uint8_t ctx_chain[] = "onchain-ledger-epoch-2026-12";
            ltras_sig_t ps_abort, s_onchain;
            int j_alice = (int)(rng_u64() % (uint64_t)(N - T + 1));
            sc_t sk_al[4]; for (int k = 0; k < T; ++k) sk_al[k] = PK[j_alice + k].sk;
            ltras_presign(&pp, PK, N, T, j_alice, sk_al, m_qry, sizeof(m_qry) - 1, &W, &ps_abort);
            ltras_presign(&pp, PK, N, T, j_alice, sk_al, m_chal, sizeof(m_chal) - 1, &W, &s_onchain);
            ltras_adapt(&s_onchain, &w, &s_onchain);
            if (ltras_link(&ps_abort, &s_onchain)) ++atk4_aborted_swap_track_ltras;

            /* Also check 1-known-co-signer exact subset deanonymization in LTRAS:
             * knowing h^{sk_{j_alice + r}} at position r of ordered TAG immediately reveals j_alice = known_ring_idx - r! */
            int r_known = (int)(rng_u64() % (uint64_t)T);
            int known_ring_idx = j_alice + r_known;
            ed_pt_t known_tag; ed_scalarmult_sc(&known_tag, &PK[known_ring_idx].sk, &pp.h);
            int recovered_j = -1;
            for (int pos = 0; pos < T; ++pos) {
                if (ed_eq(&ps_abort.TAG[pos], &known_tag)) { recovered_j = known_ring_idx - pos; break; }
            }
            if (recovered_j == j_alice) ++atk4_cosigner_deanon_ltras;

            /* SF-LTRAS across distinct contexts: 0% cross-context link tracking! */
            ed_pt_t W_sf; sc_t w_sf; sf_ltras_genr(&W_sf, &w_sf);
            int al_idx[4] = { j_alice, j_alice + 1, j_alice + 2, j_alice + 3 };
            sf_ltras_sig_t sf_abort, sf_chain;
            sf_ltras_presign(ctx_abort, sizeof(ctx_abort) - 1, PK, N, T, al_idx, sk_al, m_qry, sizeof(m_qry) - 1, &W_sf, &sf_abort);
            sf_ltras_presign(ctx_chain, sizeof(ctx_chain) - 1, PK, N, T, al_idx, sk_al, m_chal, sizeof(m_chal) - 1, &W_sf, &sf_chain);
            sf_ltras_adapt(&sf_chain, &w_sf, &sf_chain);
            if (sf_ltras_link(&sf_abort, &sf_chain)) ++atk4_aborted_swap_track_sf;

            /* 4) Random uniform 4-of-16 UTXO subset test (simulating real blockchain UTXO positions!) */
            int perm[16];
            for (int i = 0; i < N; ++i) perm[i] = i;
            for (int i = N - 1; i > 0; --i) {
                int j = (int)(rng_u64() % (uint64_t)(i + 1));
                int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
            }
            /* Sort chosen 4 indices */
            int sub[4] = { perm[0], perm[1], perm[2], perm[3] };
            for (int a = 0; a < 4; ++a)
                for (int b = a + 1; b < 4; ++b)
                    if (sub[a] > sub[b]) { int tmp = sub[a]; sub[a] = sub[b]; sub[b] = tmp; }
            sc_t sub_sk[4] = { PK[sub[0]].sk, PK[sub[1]].sk, PK[sub[2]].sk, PK[sub[3]].sk };

            int is_contiguous_nonwrap = (sub[1] == sub[0] + 1 && sub[2] == sub[0] + 2 && sub[3] == sub[0] + 3);
            if (is_contiguous_nonwrap) {
                ltras_sig_t ps_u;
                if (ltras_presign(&pp, PK, N, T, sub[0], sub_sk, m_chal, sizeof(m_chal) - 1, &W, &ps_u) &&
                    ltras_preverify(&pp, PK, N, T, &ps_u, m_chal, sizeof(m_chal) - 1, &W)) {
                    ++noncontig_ltras_ok;
                }
            }
            sf_ltras_sig_t sf_u;
            if (sf_ltras_presign(ctx_chain, sizeof(ctx_chain) - 1, PK, N, T, sub, sub_sk, m_chal, sizeof(m_chal) - 1, &W_sf, &sf_u) &&
                sf_ltras_preverify(ctx_chain, sizeof(ctx_chain) - 1, PK, N, T, &sf_u, m_chal, sizeof(m_chal) - 1, &W_sf)) {
                ++noncontig_sf_ok;
            }
        }
    }
    printf("[EXP-4 ATK-4 Anonymity & Subset Flexibility (n=16, t=4)]:\n");
    printf("  - LTRAS aAnon 1-query fixed-ring win: %d/500 (%.1f%%) | t=1 permuted-ring win: %d/500 (%.1f%%)\n",
           atk4_fixed_ring_win, atk4_fixed_ring_win / 5.0, atk4_t1_perm_win, atk4_t1_perm_win / 5.0);
    printf("  - Aborted-swap cross-context tracking: LTRAS = %d/500 (%.1f%%) | SF-LTRAS = %d/500 (%.1f%%)\n",
           atk4_aborted_swap_track_ltras, atk4_aborted_swap_track_ltras / 5.0,
           atk4_aborted_swap_track_sf, atk4_aborted_swap_track_sf / 5.0);
    printf("  - 1-known-co-signer exact subset deanonymization: LTRAS = %d/500 (%.1f%%)\n",
           atk4_cosigner_deanon_ltras, atk4_cosigner_deanon_ltras / 5.0);
    printf("  - Random 4-of-16 UTXO subset signable: LTRAS = %d/500 (%.1f%%) | SF-LTRAS = %d/500 (%.1f%%)\n\n",
           noncontig_ltras_ok, noncontig_ltras_ok / 5.0, noncontig_sf_ok, noncontig_sf_ok / 5.0);

    /* =========================================================================
     * EXP-5: Single-Core Native C11 Runtime & Wire-Byte Benchmarks
     * ========================================================================= */
    const int bench_cfgs[6][2] = { {10, 2}, {10, 5}, {16, 2}, {16, 4}, {32, 4}, {64, 8} };
    double lt_ms[6][6] = {{0}}, sf_ms[6][6] = {{0}};
    int lt_sig_bytes[6] = {0}, sf_sig_bytes[6] = {0};

    for (int bi = 0; bi < 6; ++bi) {
        int n = bench_cfgs[bi][0], t = bench_cfgs[bi][1];
        int iters = (n <= 16) ? 200 : 80;
        ring_key_t PK[MAX_RING];
        for (int i = 0; i < n; ++i) ltras_keygen(&pp, &PK[i]);

        const uint8_t msg[] = "benchmark-cross-chain-payload-2026";
        const uint8_t ctx[] = "benchmark-epoch-ctx";
        sc_t sk_blk[MAX_RING];
        int s_idx[MAX_RING];
        for (int k = 0; k < t; ++k) {
            sk_blk[k] = PK[k].sk;
            s_idx[k] = (k * (n / t)); /* non-contiguous spread across ring! */
        }
        sc_t sf_sk[MAX_RING];
        for (int k = 0; k < t; ++k) sf_sk[k] = PK[s_idx[k]].sk;

        /* Wire bytes:
         * LTRAS: z (32) + n*c_i (32n) + t*TAG (32t) = 32*(n + t + 1) B (+ 64 B statement W1,W2)
         * SF-LTRAS: U (32) + R_ad (32) + z (32) + t*I (32t) + t*c0 (32t) + t*n*s (32tn) = 32*(t*n + 2*t + 3) B (+ 32 B statement W)
         */
        lt_sig_bytes[bi] = 32 * (n + t + 1);
        sf_sig_bytes[bi] = 32 * (t * n + 2 * t + 3);

        ltras_stmt_t W_lt; sc_t w_lt, w_out;
        ltras_sig_t lps, lfs;
        double t0 = now_ms();
        for (int it = 0; it < iters; ++it) { ltras_genr(&pp, &W_lt, &w_lt); g_bench_sink ^= (int)w_lt.w[0]; }
        lt_ms[bi][0] = (now_ms() - t0) / iters;

        t0 = now_ms();
        for (int it = 0; it < iters; ++it) {
            g_bench_sink += ltras_presign(&pp, PK, n, t, 0, sk_blk, msg, sizeof(msg) - 1, &W_lt, &lps);
        }
        lt_ms[bi][1] = (now_ms() - t0) / iters;

        t0 = now_ms();
        for (int it = 0; it < iters; ++it) {
            g_bench_sink += ltras_preverify(&pp, PK, n, t, &lps, msg, sizeof(msg) - 1, &W_lt);
        }
        lt_ms[bi][2] = (now_ms() - t0) / iters;

        t0 = now_ms();
        for (int it = 0; it < iters * 50; ++it) {
            ltras_adapt(&lps, &w_lt, &lfs); g_bench_sink ^= (int)lfs.z.w[0];
        }
        lt_ms[bi][3] = (now_ms() - t0) / (iters * 50);

        t0 = now_ms();
        for (int it = 0; it < iters; ++it) {
            g_bench_sink += ltras_verify(&pp, PK, n, t, &lfs, msg, sizeof(msg) - 1);
        }
        lt_ms[bi][4] = (now_ms() - t0) / iters;

        t0 = now_ms();
        for (int it = 0; it < iters; ++it) {
            g_bench_sink += ltras_ext(&pp, &W_lt, &lps, &lfs, &w_out);
        }
        lt_ms[bi][5] = (now_ms() - t0) / iters;

        /* SF-LTRAS benchmarks */
        ed_pt_t W_sf; sc_t w_sf;
        sf_ltras_sig_t sps, sfs;
        t0 = now_ms();
        for (int it = 0; it < iters; ++it) { sf_ltras_genr(&W_sf, &w_sf); g_bench_sink ^= (int)w_sf.w[0]; }
        sf_ms[bi][0] = (now_ms() - t0) / iters;

        t0 = now_ms();
        for (int it = 0; it < iters; ++it) {
            g_bench_sink += sf_ltras_presign(ctx, sizeof(ctx) - 1, PK, n, t, s_idx, sf_sk, msg, sizeof(msg) - 1, &W_sf, &sps);
        }
        sf_ms[bi][1] = (now_ms() - t0) / iters;

        t0 = now_ms();
        for (int it = 0; it < iters; ++it) {
            g_bench_sink += sf_ltras_preverify(ctx, sizeof(ctx) - 1, PK, n, t, &sps, msg, sizeof(msg) - 1, &W_sf);
        }
        sf_ms[bi][2] = (now_ms() - t0) / iters;

        t0 = now_ms();
        for (int it = 0; it < iters * 50; ++it) {
            sf_ltras_adapt(&sps, &w_sf, &sfs); g_bench_sink ^= (int)sfs.z.w[0];
        }
        sf_ms[bi][3] = (now_ms() - t0) / (iters * 50);

        t0 = now_ms();
        for (int it = 0; it < iters; ++it) {
            g_bench_sink += sf_ltras_verify(ctx, sizeof(ctx) - 1, PK, n, t, &sfs, msg, sizeof(msg) - 1);
        }
        sf_ms[bi][4] = (now_ms() - t0) / iters;

        t0 = now_ms();
        for (int it = 0; it < iters; ++it) {
            g_bench_sink += sf_ltras_ext(&W_sf, &sps, &sfs, &w_out);
        }
        sf_ms[bi][5] = (now_ms() - t0) / iters;

        printf("[EXP-5 Bench (n=%2d, t=%d)] SF-LTRAS: GenR=%.3f ms, PreSign=%.3f ms, PreVer=%.3f ms, Adapt=%.5f ms, Ver=%.3f ms, Ext=%.3f ms (%d B) | LTRAS Ver=%.3f ms, Ext=%.3f ms (%d B)\n",
               n, t, sf_ms[bi][0], sf_ms[bi][1], sf_ms[bi][2], sf_ms[bi][3], sf_ms[bi][4], sf_ms[bi][5], sf_sig_bytes[bi],
               lt_ms[bi][4], lt_ms[bi][5], lt_sig_bytes[bi]);
    }

    /* Write machine-readable JSON summary */
    FILE *fp = fopen("benchmark_results.json", "wb");
    if (fp) {
        fprintf(fp, "{\n");
        fprintf(fp, "  \"machine\": \"x86_64-workstation\",\n");
        fprintf(fp, "  \"cpu\": \"AMD Ryzen Threadripper 7960X (single-core C11 clang -O3)\",\n");
        fprintf(fp, "  \"curve\": \"Ed25519 prime-order subgroup G_L (252.6-bit prime order L)\",\n");
        fprintf(fp, "  \"honest_sanity\": {\"ltras_500\": %d, \"sf_ltras_noncontig_500\": %d},\n", honest_ltras_ok, honest_sf_ok);
        fprintf(fp, "  \"atk1_witext_swap_theft\": [\n");
        for (int i = 0; i < 4; ++i)
            fprintf(fp, "    {\"t\": %d, \"n\": %d, \"ltras_theft_500\": %d, \"sf_ltras_theft_500\": %d}%s\n",
                    atk1_cfgs[i][0], atk1_cfgs[i][1], atk1_ltras_theft[i], atk1_sf_theft[i], i < 3 ? "," : "");
        fprintf(fp, "  ],\n");
        fprintf(fp, "  \"atk2_circulant_subthreshold_forgery\": [\n");
        for (int i = 0; i < 5; ++i)
            fprintf(fp, "    {\"t\": %d, \"n\": %d, \"corrupted_keys_used\": %d, \"ltras_signforge_500\": %d, \"ltras_preforge_500\": %d, \"sf_ltras_forge_500\": %d}%s\n",
                    atk2_cfgs[i][0], atk2_cfgs[i][1], atk2_k_used[i], atk2_ltras_forge[i], atk2_ltras_preforge[i], atk2_sf_forge[i], i < 4 ? "," : "");
        fprintf(fp, "  ],\n");
        fprintf(fp, "  \"atk2_thm4_eq925_dl_recovery_500\": {\"t1\": %d, \"t2\": %d, \"t5\": %d},\n",
                thm4_eq925_recover[0], thm4_eq925_recover[1], thm4_eq925_recover[2]);
        fprintf(fp, "  \"atk3_linkability_break\": [\n");
        for (int i = 0; i < 4; ++i)
            fprintf(fp, "    {\"t\": %d, \"n\": %d, \"ltras_tagsplit_ds_500\": %d, \"ltras_0key_malleate_500\": %d, \"sf_ltras_ds_500\": %d, \"sf_ltras_mal_500\": %d, \"sf_pigeonhole_link_500\": %d}%s\n",
                    atk3_cfgs[i][0], atk3_cfgs[i][1], atk3a_ltras_ds[i], atk3b_ltras_mal[i], atk3a_sf_ds[i], atk3b_sf_mal[i], sf_honest_pigeonhole_link[i], i < 3 ? "," : "");
        fprintf(fp, "  ],\n");
        fprintf(fp, "  \"atk4_anonymity_and_subsets_n16_t4\": {\n");
        fprintf(fp, "    \"ltras_aanon_fixed_ring_win_500\": %d,\n", atk4_fixed_ring_win);
        fprintf(fp, "    \"ltras_aanon_t1_perm_win_500\": %d,\n", atk4_t1_perm_win);
        fprintf(fp, "    \"ltras_aborted_swap_track_500\": %d,\n", atk4_aborted_swap_track_ltras);
        fprintf(fp, "    \"sf_ltras_aborted_swap_track_500\": %d,\n", atk4_aborted_swap_track_sf);
        fprintf(fp, "    \"ltras_1cosigner_exact_subset_deanon_500\": %d,\n", atk4_cosigner_deanon_ltras);
        fprintf(fp, "    \"random_4of16_utxo_signable_ltras_500\": %d,\n", noncontig_ltras_ok);
        fprintf(fp, "    \"random_4of16_utxo_signable_sf_ltras_500\": %d\n", noncontig_sf_ok);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"benchmarks\": [\n");
        for (int i = 0; i < 6; ++i) {
            fprintf(fp, "    {\"n\": %d, \"t\": %d, \"ltras_bytes\": %d, \"sf_ltras_bytes\": %d, "
                        "\"ltras_ms\": {\"genr\": %.4f, \"presign\": %.4f, \"preverify\": %.4f, \"adapt\": %.6f, \"verify\": %.4f, \"ext\": %.4f}, "
                        "\"sf_ltras_ms\": {\"genr\": %.4f, \"presign\": %.4f, \"preverify\": %.4f, \"adapt\": %.6f, \"verify\": %.4f, \"ext\": %.4f}}%s\n",
                    bench_cfgs[i][0], bench_cfgs[i][1], lt_sig_bytes[i], sf_sig_bytes[i],
                    lt_ms[i][0], lt_ms[i][1], lt_ms[i][2], lt_ms[i][3], lt_ms[i][4], lt_ms[i][5],
                    sf_ms[i][0], sf_ms[i][1], sf_ms[i][2], sf_ms[i][3], sf_ms[i][4], sf_ms[i][5],
                    i < 5 ? "," : "");
        }
        fprintf(fp, "  ]\n");
        fprintf(fp, "}\n");
        fclose(fp);
        printf("\n[OK] Wrote benchmark_results.json (sink=%d)\n", g_bench_sink);
    }
    return 0;
}
