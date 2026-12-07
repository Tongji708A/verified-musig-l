# Verified MuSig-L Single-Round Online Lattice Multi-Signatures in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-musig-l/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-musig-l/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *MuSig-L: Lattice-Based Multi-Signature With Single-Round Online Phase* by Joppe W. Bos, Maxime Gourjon, Vadim Lyubashevsky, Thomas Prest, and Gregor Seiler (CRYPTO 2022, Part II, LNCS 13508, pp. 255–285 / [IACR ePrint 2022/1036](https://eprint.iacr.org/2022/1036)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **MuSig-L** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Single-Round Online Nonce Combination (`OfflineNoncePrecommitment.lean`)**: Proves `A · (∑_i (∑_b r_b y_{i,b}) + c · ∑_i a_i s_i) = ∑_b r_b (∑_i w_{i,b}) + c · pk_agg`, enabling `1`-round online signing once offline `w_{i,b}` commitments are exchanged!
- **Short-Coefficient Key Aggregation (`DelinearizedKeyAggregation.lean`)**: Proves `‖∑_{i=1}^K a_i s_i‖_∞ ≤ K · B_a · B_s` keeping the aggregated lattice witness short for verification.
- **`√K` Variance Scaling (`GaussianConvolutionTailBound.lean`)**: Proves `K * σ^2 < (K * σ)^2` for `K ≥ 2, σ > 0`, explaining MuSig-L's compact signature norm compared to naive `K`-fold concatenation.
- **Rogue-Key & Nonce-Reuse Security Boundaries (`MuSigLSoundnessExtractor.lean`)**: Exhibits both unweighted rogue-key cancellation (`pk_2 := pk_target - pk_1`) and two-session nonce-reuse secret recovery (`z - z' = (c - c') a_i s_i` when coefficients `(r_1, …, r_ℓ)` repeat!), plus proves special soundness!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Two-stage offline pre-commitment + message-dependent online nonce combination achieving a 1-round online signing phase | `single_signer_online_completeness`, `two_signer_aggregated_completeness`, `finset_k_signer_completeness`, `online_round_count_is_one`, `ell_combiner_linearity` | [`OfflineNoncePrecommitment.lean`](VerifiedMuSigL/OfflineNoncePrecommitment.lean) |
| Short-scalar key aggregation `pk_agg = ∑ a_i · pk_i` preserving short combined secret `sk_agg = ∑ a_i · sk_i` | `agg_pk_eq_matrix_times_agg_sk`, `short_agg_secret_bound_two`, `agg_pk_single_element_size`, `key_set_permutation_commutes`, `two_weight_target_key_extract` | [`DelinearizedKeyAggregation.lean`](VerifiedMuSigL/DelinearizedKeyAggregation.lean) |
| Variance additivity `∑_{i=1}^K σ^2 = K · σ^2` vs. naive triangle bound `(K · σ)^2 = K^2 · σ^2` | `variance_sum_beats_triangle_sq`, `concrete_k64_norm_sq_saving`, `sum_of_squares_cauchy_two`, `sum_of_squares_cauchy_four`, `muSigL_combined_verify_bound` | [`GaussianConvolutionTailBound.lean`](VerifiedMuSigL/GaussianConvolutionTailBound.lean) |
| Unweighted lattice rogue-key forgery (`a_i = 1`) & offline-nonce reuse key-recovery attack, plus 2-challenge MSIS extraction | `unweighted_lattice_rogue_key_forgery`, `offline_nonce_state_reuse_leaks_secret`, `fresh_combiner_prevents_direct_cancellation`, `musig_l_two_challenge_msis_extract` | [`MuSigLSoundnessExtractor.lean`](VerifiedMuSigL/MuSigLSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Offline Nonce-State Reuse Across Two Online Messages Leaks `a_i s_i` ([`MuSigLSoundnessExtractor.lean`](VerifiedMuSigL/MuSigLSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Because MuSig-L pre-shares offline nonce commitments before `m` is known, reusing the same stateful offline nonce tuple across two online sessions (or failing to bind `m` and `{w_{i,b}}` into the online linear combiners `r_b`) lets an attacker subtract `z_i - z_i'` to recover `(c - c') a_i s_i` directly!
   - **Our Solution**: We formalize this state-reuse secret extraction witness and prove linear independence when fresh one-time state + hash-derived `r_b` are enforced.
2. **Unweighted Key Sum Rogue-Key Attack (`a_i = 1`, [`MuSigLSoundnessExtractor.lean`](VerifiedMuSigL/MuSigLSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Setting `pk_agg = pk_1 + pk_2` lets corrupt signer 2 register `pk_2 = A s_att - pk_1` and forge solo.
   - **Our Solution**: We prove two-weight extraction recovering `s_1` from distinct `a_1 ≠ a_1'`.

## Scope

This repository mechanizes 1-round online nonce combination, short-scalar key aggregation, `√K` Gaussian variance scaling, and rogue-key/nonce-reuse security boundaries of MuSig-L.

## Axiom Audit

[`VerifiedMuSigL/Audit/Axioms.lean`](VerifiedMuSigL/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedMuSigL/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_musig_l,
  author       = {Xu, Hao},
  title        = {{Verified MuSig-L}: A {Lean~4} Formalization of Offline Nonce Pre-Commitment, Delinearized Lattice Key Aggregation, $\sqrt{K}$ Norm Growth, and Nonce-Reuse Extraction},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-musig-l}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *MuSig-L: Lattice-Based Multi-Signature With Single-Round Online Phase* by Joppe W. Bos, Maxime Gourjon, Vadim Lyubashevsky, Thomas Prest, and Gregor Seiler (CRYPTO 2022, Part II, LNCS 13508, pp. 255–285 / [IACR ePrint 2022/1036](https://eprint.iacr.org/2022/1036)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
