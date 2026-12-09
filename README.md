# Verified SF-LTRAS: Cryptanalysis of LTRAS (arXiv:2602.05431v1 — All 4 Security Theorems Falsified), Subset-Flexible Per-Tag DLEQ Repair & Lean 4 Formalization [Preliminary Work]

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


[![Lean CI](https://github.com/Tongji708A/verified-sf-ltras/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-sf-ltras/actions/workflows/lean_action_ci.yml)

> [!WARNING]
> **Preliminary Work Status Notice**: This repository hosts **preliminary academic research work** (December 2026), including an **unrefereed preliminary working manuscript** ([`paper/SF-LTRAS-Preliminary-Draft.pdf`](paper/SF-LTRAS-Preliminary-Draft.pdf)), reproducible native C11 256-bit prime-order Ed25519 cryptanalysis and benchmark code ([`experiments/sf_ltras_eval.c`](experiments/sf_ltras_eval.c)), and mechanized Lean 4.31.0 formal proofs ([`VerifiedSFLTRAS/`](VerifiedSFLTRAS)). All theoretical analyses, protocol specifications, and empirical measurements represent ongoing preliminary research that has **not yet undergone peer review** and may be revised in subsequent versions.

> [!NOTE]
> **Mandatory Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, protocol designs, any applicable patent rights, and academic credit for external baseline constructions analyzed in this repository—specifically *LTRAS: A Linkable Threshold Ring Adaptor Signature Scheme for Efficient and Private Cross-Chain Transactions* ([arXiv:2602.05431v1](https://arxiv.org/abs/2602.05431)) by Yi Liang and Jinguang Han—belong **exclusively to their respective original authors and rightsholders**. This repository is an independent, non-commercial academic effort provided strictly **"AS IS"**, without warranty of any kind, express or implied, for academic research and educational verification only; it claims no ownership, endorsement, affiliation, or license over any external work, and is not intended for production cryptocurrency deployment without independent security review.

---

## Preliminary Working Paper & Reproducible Artifacts

- **Preliminary Manuscript PDF**: [**`paper/SF-LTRAS-Preliminary-Draft.pdf`**](paper/SF-LTRAS-Preliminary-Draft.pdf) — *Subset-Flexible Linkable Threshold Ring Adaptor Signatures via Circulant-Window and Dual-Statement Cryptanalysis* by Hao Xu (College of Electronic and Information Engineering, Tongji University, December 2026, Preliminary Working Draft).
- **LaTeX Source & Vector Figures**: [`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib), [`paper/figures/fig_sf_ltras_eval.pdf`](paper/figures/fig_sf_ltras_eval.pdf).
- **Self-Contained Native C11 `LTRAS` Cryptanalysis & `SF-LTRAS` 256-Bit Ed25519 Subgroup Suite**: [`experiments/sf_ltras_eval.c`](experiments/sf_ltras_eval.c) and [`experiments/benchmark_results.json`](experiments/benchmark_results.json) (compiled via `clang 22.1.4 -O3 -std=c11`).
- **Zero-`sorry` Lean 4.31.0 Formalization**: [`VerifiedSFLTRAS/`](VerifiedSFLTRAS) (`28` machine-checked declarations pinned to `Lean 4.31.0` + `mathlib v4.31.0`, audited in [`VerifiedSFLTRAS/Audit/Axioms.lean`](VerifiedSFLTRAS/Audit/Axioms.lean)).

---

## What Problems Were Identified in `arXiv:2602.05431v1` (`LTRAS`) & How We Improved Them in `SF-LTRAS`

While mechanizing the algorithms (`Section 4.3`), security experiments (`Algorithms 1–4`), proofs (`Theorems 1–6`), and Bitcoin–Monero cross-chain atomic-swap protocol (`Section 6`) of `LTRAS` ([arXiv:2602.05431v1](https://arxiv.org/abs/2602.05431)), we discovered that **all four security theorems (`Theorems 3, 4, 5, and 6`) of `LTRAS` are completely falsified by polynomial-time algebraic attacks**, and constructed **`SF-LTRAS`** (*Subset-Flexible Linkable Threshold Ring Adaptor Signature*) to fix all four while removing the contiguous-account restriction:

1. **`ATK-1` — Complete Falsification of `Theorem 3 (Witness Extractability)` & `100%` Cross-Chain Atomic Swap Asset Theft Across All `t ≥ 1, n ≥ 1` (Refutes Algorithm 1, Theorem 3 & Section 6 Atomic Swap Fairness)**:
   - **Problem in `LTRAS`**: Neither `PreSign` nor `PreVerify` checks that `W = (W_1, W_2)` satisfies `log_g(W_1) = log_h(W_2)`, while `TAG` enters `c = H(PK, R, T, m)` solely via the aggregate power `T = h^z · l^c`. In `Experiment aWitExt` (`Algorithm 1`) or Step 1 of the Section 6 Bitcoin–Monero swap, Bob binds Bitcoin to witness `w_2`, sends `W^* = (g^{w_1}, h^{w_2})` (`w_1 != w_2`) on Monero (`PreVerify = 1`), sets `z^* = z_tilde^* + w_1`, and shifts `tag_0' = tag_0^* · h^{(w_2 - w_1)(c^* d)^{-1}}`. Both `R'' = R'` and `T'' = T'` match bit-for-bit (`Verify = 1` with zero hash collisions, claiming Alice's Monero in **`2,000/2,000` (`100.0%`)** trials across `(t, n) ∈ {(1,10), (2,10), (5,10), (8,16)}`), whereas Alice's `Ext` computes `w^* = w_1`, sees `h^{w_1} != W_2^*`, and outputs **`⊥` (`0/2,000` witness recovery — Bob steals Alice's Monero and keeps his Bitcoin)**.
   - **Improvement in `SF-LTRAS`**: Replaces dual statements with a **standard single-point `32`-byte Schnorr statement `W = w G`** (`2×` smaller statement, natively Bitcoin-compatible, syntactically eliminating `(W_1, W_2)` divergence) bound to a transcript-committed ephemeral anchor `(U, R_ad)` signed inside all `t` DLEQ ring transcripts, achieving **collision-free `O(1)` witness extraction** (`0/2,000` theft, **`0.062 ms`** `Ext` — `2.5×` faster than `LTRAS`!).

2. **`ATK-2` — Complete Falsification of `Theorem 4 (aEUF-CMA Unforgeability)` via Circulant Sliding-Window Sub-Threshold Forgery (`Effective Threshold Collapses From t to gcd(t, n)`) & Broken Eq. (925) DL Extractor**:
   - **Problem in `LTRAS`**: Whereas Sliding Window Transformation (`SWT`) is sound only inside `1-of-n` OR-proofs that force selecting a single window, `LTRAS` feeds `y_i = ∏_{k=i}^{i+t-1} pk_k^d` into an unconstrained linear multi-challenge product `∏_{i=0}^{n-1} y_i^{c_i}`. Over `Z_p`, the affine hyperplane `∑ w_i = 1` maps under `M_{t,n}^T` to vectors whose residue-class sums modulo `g_0 = gcd(t, n)` equal `t / g_0`, collapsing the true signing threshold from `t` down to **`gcd(t, n) ≤ t - 1` whenever `t ∤ n`** (`= 1` whenever `gcd(t, n) = 1`, with closed-form small integer weights over `Z`!). In native C11, **just `1` corrupted key** forged **`500/500` (`100.0%`)** full signatures and **`500/500`** pre-signatures on `(3, 10)`, `(7, 16)`, and `(15, 32)` with zero oracle queries, and **`2` keys** forged **`500/500`** on `(4, 10)` and `(6, 10)`. Furthermore, Theorem 4's DL extraction equation (`line 925`) outputs `-α != α` at `t = 1` and omits `t - 1` overlapping windows containing `α` plus `n - 1` forked challenge differences for `t ≥ 2` (**`0/1,500 = 0.0%` DL recovery**).
   - **Improvement in `SF-LTRAS`**: Proves each of the `t` sorted link tags individually via a **sequential Abe–Ohkubo–Suzuki (`AOS`) `1-of-n` DLEQ ring cycle** (`preventing multi-key linear combinations across all (t, n)`), reducing sub-threshold forgery to **`0/2,500` (`0.0%`)** regardless of `gcd(t, n)`.

3. **`ATK-3` — Complete Falsification of `Theorem 6 (Linkability)` via Zero-Extra-Key Tag-Splitting Double-Spends & Zero-Key Public Tag Malleability Across All `t ≥ 2` (Including `t = n / 2`)**:
   - **Problem in `LTRAS`**: `PreVerify` and `Verify` check only the aggregate tag product `l = (∏_{k=0}^{t-1} tag_k)^d`, whereas `Link` checks elementwise equality `tag_i' == tag_j''`. (a) Any single `t`-account user (`|F| = t ≤ 2t - 1`) splits `∑_{k=j}^{j+t-1} sk_k` into fresh random additive shares on every transaction, passing `Verify = 1` while `Link = 0` in **`2,000/2,000` (`100.0%`)** double-spends across `(2,10), (5,10), (4,16), (8,16)`. (b) Any **zero-key observer** (`|F| = 0`) multiplies `(tag_0, ..., tag_{t-1})` by `(∏ g^{-u_m}, g^{u_1}, ..., g^{u_{t-1}})` while keeping `(z, C)` bit-identical (`Verify = 1`, `Link = 0` in **`2,000/2,000` = `100.0%`**).
   - **Improvement in `SF-LTRAS`**: Enforces **strict lexicographic sorting `I_0 <_{lex} I_1 <_{lex} ... <_{lex} I_{t-1}`** + per-tag sequential AOS DLEQ proofs binding `I` inside the Fiat–Shamir transcript digest. Bijectivity of `x -> x H_ctx` forces `t` pairwise-distinct ring keys per signature, guaranteeing **`100.0%` (`2,000/2,000`) `(2t - 1)` pigeonhole linkability** and **`0/4,000` (`0.0%`)** tag-splitting or malleability survival.

4. **`ATK-4` — Falsification of `Theorem 5 (Pre-Signature Anonymity)`, Aborted-Swap Off-Chain Tracking & `99.3%` Non-Contiguous UTXO Rejection**:
   - **Problem in `LTRAS`**: `PreSign` outputs static deterministic tags `(h^{sk_j}, ..., h^{sk_{j+t-1}})` in exact ring-index order and restricts signers to `n - t + 1` non-wrapping contiguous blocks. Just **`1` permitted `PSO` query** in `Experiment aAnon` (`Algorithm 3`) distinguishes `S_0^*` vs. `S_1^*` in **`1,000/1,000` (`100.0%`, `Adv^aAnon = 0.500`)** runs; `1` known co-signer tag pinpoints the exact window start `j = idx - r` in **`500/500` (`100.0%`)** runs; aborted swaps permanently track users across epochs (`500/500`); and **`497/500` (`99.4%`)** random uniform `4-of-16` UTXO subsets cannot even be signed (`13` contiguous windows vs. `C(16, 4) = 1,820` subsets).
   - **Improvement in `SF-LTRAS`**: Scopes link tags to an explicit epoch base **`H_ctx = H_G(ctx)`** (`0/500 = 0.0%` aborted-swap cross-context tracking), **lexicographically sorts `I`** to erase ring-index positions, and supports **all `C(n, t)` arbitrary non-contiguous UTXO subsets** (`500/500 = 100.0%` random `4-of-16` subsets — **`140×`** larger subset space at `(16, 4)` and **`1,240×`** at `(32, 4)`!).

---

## What We Accomplished & Native C11 Benchmark Summary

| Security / Performance Metric | Baseline `LTRAS` (`arXiv:2602.05431v1`) | Proposed `SF-LTRAS` |
|---|---:|---:|
| Honest Completeness (`n = 10, t = 5`) | `500/500` (contiguous only) | **`500/500` (arbitrary `C(n, t)`)** |
| `ATK-1` `aWitExt` Break & Atomic-Swap Theft (`4` cfgs) | `2,000/2,000` (`100.0%` stolen, `Ext=⊥`) | **`0/2,000` (`0.0%`, 1-point `W = w G`)** |
| `ATK-2a` `1`-Key Sub-Threshold Forgery (`(3,10),(7,16),(15,32)`) | `1,500/1,500` (`100.0%` forged) | **`0/1,500` (`0.0%`, per-tag AOS DLEQ)** |
| `ATK-2b` `2`-Key Sub-Threshold Forgery (`(4,10),(6,10)`) | `1,000/1,000` (`100.0%` forged) | **`0/1,000` (`0.0%`)** |
| `ATK-2c` Theorem 4 Eq. (925) DL Secret Recovery | `0/1,500` (`0.0%`, sign/window bugs) | **Exact AOS DLEQ extraction** |
| `ATK-3a` Tag-Splitting Double-Spend (`|F| = t ≤ 2t - 1`) | `2,000/2,000` (`100.0%` unlinked DS) | **`0/2,000` (`0.0%`, `2,000/2,000` linked)** |
| `ATK-3b` Zero-Key Public Tag Malleability (`|F| = 0`) | `2,000/2,000` (`100.0%` malleated) | **`0/2,000` (`0.0%`)** |
| `ATK-4` `1`-Query `aAnon` Win / Aborted-Swap Cross-Ctx Track | `1,000/1,000` / `500/500` (`100.0%`) | **DDH-anonymous / `0/500` (`0.0%`)** |
| Random Uniform `4-of-16` UTXO Subset Signable | `3/500` (`0.60%`, `99.4%` rejected) | **`500/500` (`100.0%`, `140×` subsets)** |
| Statement Size / Single-Core C11 `GenR` (`n = 16, t = 2`) | `64 B` / `0.130 ms` | **`32 B` (`2×↓`) / `0.068 ms` (`1.9×↑`)** |
| Single-Core C11 `Adapt` / `Ext` (`n = 16, t = 2`) | `0.09 µs` / `0.155 ms` | **`2.24 µs` (`O(1)`) / `0.062 ms` (`2.5×↑`)** |
| Single-Core C11 `PreSign` / `Verify` (`n = 16, t = 2`) | `2.42 ms` / `2.31 ms` | **`9.00 ms` / `9.12 ms` (`1,248 B`)** |

### Lean 4.31.0 Mechanized Declaration Map (`28` Zero-`sorry` Theorems)

| Module Focus | Key Declarations | File |
|---|---|---|
| Falsification of `LTRAS` Theorem 3 (`Witness Extractability`) & `100%` cross-chain atomic-swap asset theft via malformed `(W_1, W_2)` + tag shift (`2,000/2,000`), and `SF-LTRAS` single-anchor collision-free witness extraction | `malformed_dual_statement_preserves_R_exponent`, `malformed_dual_statement_tag_shift_preserves_T_exponent`, `ltras_ext_fails_under_distinct_dual_witnesses`, `cross_chain_atomic_swap_theft_breaks_fairness`, `sf_ltras_single_anchor_adaptability`, `sf_ltras_unconditional_witness_extraction`, `sf_ltras_dleq_step_rejects_nonzero_tag_shift` | [`WitExtAndSwapTheftBreak.lean`](VerifiedSFLTRAS/WitExtAndSwapTheftBreak.lean) |
| Falsification of `LTRAS` Theorem 4 (`aEUF-CMA`) via circulant sliding-window sub-threshold integer forgery (`1` key forges `3-of-10`, `7-of-16`, `15-of-32`; `2` keys forge `4-of-10`, `6-of-10`) and broken Eq. (925) DL extractor (`0/1,500`) | `one_corrupted_key_forges_3_of_10_ltras`, `two_corrupted_keys_forge_4_of_10_ltras`, `one_corrupted_key_forges_7_of_16_monero_ring`, `subthreshold_weights_satisfy_full_ltras_verify`, `theorem4_eq925_extracts_negated_key_at_t1`, `overlapping_windows_annihilate_alpha_in_forked_transcript`, `benchmark_half_ring_threshold_has_nontrivial_nullspace` | [`CirculantSubthresholdForgery.lean`](VerifiedSFLTRAS/CirculantSubthresholdForgery.lean) |
| Falsification of `LTRAS` Theorem 6 (`Linkability`) via zero-extra-key tag-splitting double-spends (`2,000/2,000`) and zero-key public tag malleability (`2,000/2,000`), and `SF-LTRAS` sorted per-tag DLEQ `(2t - 1)` pigeonhole linkability | `tag_splitting_t2_preserves_aggregate_l`, `tag_splitting_produces_disjoint_valid_tag_sets`, `single_user_t_accounts_within_alink_corruption_bound`, `zero_key_observer_malleates_all_tags_preserving_transcript`, `strictly_sorted_valid_tags_enforce_distinct_ring_keys`, `sf_ltras_pigeonhole_linkability_under_2t_minus_1_corruptions`, `sf_ltras_subthreshold_forgery_forces_uncorrupted_key_extraction` | [`LinkabilityAndMalleabilityBreak.lean`](VerifiedSFLTRAS/LinkabilityAndMalleabilityBreak.lean) |
| Falsification of `LTRAS` Theorem 5 (`Pre-Signature Anonymity`) via `1`-query `aAnon` distinguishers (`1,000/1,000`), `140×–1,240×` non-contiguous UTXO subset expansion, and `SF-LTRAS` sequential AOS DLEQ witness extraction | `one_query_overlapping_window_recovers_challenge_bit_exactly`, `t1_ring_index_permutation_bypasses_query_guard_and_wins_aanon`, `ordered_tag_offset_pinpoints_exact_contiguous_window_start`, `sf_ltras_140x_larger_utxo_subset_space_at_n16_t4`, `sf_ltras_1240x_larger_utxo_subset_space_at_n32_t4`, `sf_ltras_sequential_aos_fork_enforces_exact_dleq_membership`, `sf_ltras_halves_statement_bytes_with_constant_one_op_adapt` | [`AnonymityAndSFLTRASSoundness.lean`](VerifiedSFLTRAS/AnonymityAndSFLTRASSoundness.lean) |

---

## Open Problems Encountered During Verification & Our Solutions

1. **Why Multi-Challenge DualRing DLEQ Still Breaks for `t ≥ 2` Linkable Threshold Rings ([`AnonymityAndSFLTRASSoundness.lean`](VerifiedSFLTRAS/AnonymityAndSFLTRASSoundness.lean))**:
   - **Open Problem During Verification**: Replacing `LTRAS`'s aggregate product `l = (∏ tag_k)^d` with `t` individual DualRing DLEQ equations (`L_m = s_m G + ∑ c_{m,i} pk_i`, `R_m = s_m H_ctx + (∑ c_{m,i}) I_m`) still fails whenever `t ≥ 2`! With just `2` corrupted keys `(sk_0, sk_1)`, an attacker could choose `c_{m,0} = α c`, `c_{m,1} = (1 - α) c` to synthesize infinitely many distinct affine tags `I_m = (α sk_0 + (1 - α) sk_1) H_ctx`, forging arbitrary `t`-of-`n` signatures from `2` keys!
   - **Our Solution**: Enforce **sequential Abe–Ohkubo–Suzuki (`AOS`) cyclic challenge chaining** (`c_{i+1} = H_ring(tr, m_0, i, s_i G + c_i pk_i, s_i H_ctx + c_i I_{m_0})`). As mechanized in `sf_ltras_sequential_aos_fork_enforces_exact_dleq_membership`, rewinding the single closing index `π_{m_0}` forces `I_{m_0} ∈ {sk_0 H_ctx, ..., sk_{n-1} H_ctx}` individually, blocking multi-key affine tag synthesis completely.
2. **Binding a Single-Element Bitcoin-Compatible Adaptor Statement `W = w G` Without `O(t)` Adaptation Overhead ([`WitExtAndSwapTheftBreak.lean`](VerifiedSFLTRAS/WitExtAndSwapTheftBreak.lean))**:
   - **Open Problem During Verification**: Shifting an AOS DLEQ response `s_{0, π} -> s_{0, π} + w` shifts *both* `s G` (`by +w G`) and `s H_ctx` (`by +w H_ctx`), which was why `LTRAS` introduced `W_2 = w H` (and fell prey to `ATK-1`!).
   - **Our Solution**: Commit an ephemeral Schnorr anchor `(U = u G, R_ad = r_ad G + W)` directly inside the shared transcript digest `tr` signed by all `t` AOS DLEQ ring proofs. Only `1` scalar `z = z_tilde + w` changes during `Adapt` (`2.24 µs`, `O(1)`), only `32 B` `W = w G` is needed, and matching `(I, U, R_ad)` guarantees deterministic collision-free witness recovery `z - z_tilde = w` (`sf_ltras_unconditional_witness_extraction`).

---

## Verification Guarantees & Build Instructions

- **Zero `sorry` / `admit` / custom `axiom` / `unsafe` / `native_decide`**: Audited by [`VerifiedSFLTRAS/Audit/Axioms.lean`](VerifiedSFLTRAS/Audit/Axioms.lean).
- **Build & Audit**:
  ```bash
  lake build
  lake env lean VerifiedSFLTRAS/Audit/Axioms.lean
  ```
