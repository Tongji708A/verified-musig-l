import Mathlib.Tactic.Ring

/-!
MuSig-L soundness gaps and the two-challenge MSIS extractor.

Unweighted aggregation `pk1 + pk2` admits a rogue-key forgery. Reusing one
offline nonce pair `(y0, y1)` under a fixed combiner across two challenges
cancels the nonce and exposes `a * s`. A fresh combiner blocks that
cancellation, and two accepting transcripts with the same commitment `w`
yield an MSIS solution for `pkAgg`.
-/

namespace VerifiedMuSigL.MuSigLSoundnessExtractor

variable {R : Type*} [CommRing R]

/-- When both aggregation weights are `1`, signer 2 sets `pk2 = A * s_att - pk1`.
The sum equals `A * s_att`, so `z = y + c * s_att` verifies against the victim
key with no message from signer 1. -/
theorem unweighted_lattice_rogue_key_forgery
    (A y c pk1 s_att a1 a2 : R) (ha1 : a1 = 1) (ha2 : a2 = 1) :
    let pk2 := A * s_att - pk1
    let z := y + c * s_att
    a1 * pk1 + a2 * pk2 = A * s_att ∧
      A * z = A * y + c * (a1 * pk1 + a2 * pk2) := by
  intro pk2 z
  have hsum : a1 * pk1 + a2 * pk2 = A * s_att := by
    simp only [pk2, ha1, ha2, one_mul]
    ring
  refine ⟨hsum, ?_⟩
  simp only [z]
  calc
    A * (y + c * s_att) = A * y + c * (A * s_att) := by ring
    _ = A * y + c * (a1 * pk1 + a2 * pk2) := by rw [hsum]

/-- Reusing `(y0, y1)` and combiner `r` on challenges `c1 ≠ c2` gives
`z - z' = (c1 - c2) * (a * s)`, so the scaled secret is a ring subtraction. -/
theorem offline_nonce_state_reuse_leaks_secret
    (y0 y1 r c1 c2 a s : R) (hc : c1 ≠ c2) :
    let z := y0 + r * y1 + c1 * (a * s)
    let z' := y0 + r * y1 + c2 * (a * s)
    z - z' = (c1 - c2) * (a * s) ∧ c1 - c2 ≠ 0 := by
  intro z z'
  refine ⟨?_, sub_ne_zero.mpr hc⟩
  simp only [z, z']
  ring

/-- Distinct combiners do not cancel a nonzero second nonce over `ℤ`. -/
theorem fresh_combiner_prevents_direct_cancellation
    (y0 r1 r2 y1 : ℤ) (hr : r1 ≠ r2) (hy : y1 ≠ 0) :
    (y0 + r1 * y1) - (y0 + r2 * y1) = (r1 - r2) * y1 ∧
      (y0 + r1 * y1) - (y0 + r2 * y1) ≠ 0 := by
  have hdiff : (y0 + r1 * y1) - (y0 + r2 * y1) = (r1 - r2) * y1 := by ring
  have hsub : r1 - r2 ≠ 0 := by
    intro hzero
    apply hr
    omega
  refine ⟨hdiff, ?_⟩
  rw [hdiff]
  exact mul_ne_zero hsub hy

/-- Two transcripts with the same `w` and distinct challenges extract an MSIS
relation `A * (z1 - z2) = (c1 - c2) * pkAgg`. -/
theorem musig_l_two_challenge_msis_extract
    (A z1 z2 w c1 c2 pkAgg : R)
    (h1 : A * z1 = w + c1 * pkAgg)
    (h2 : A * z2 = w + c2 * pkAgg) :
    A * (z1 - z2) = (c1 - c2) * pkAgg := by
  calc
    A * (z1 - z2) = A * z1 - A * z2 := by ring
    _ = (w + c1 * pkAgg) - (w + c2 * pkAgg) := by rw [h1, h2]
    _ = (c1 - c2) * pkAgg := by ring

end VerifiedMuSigL.MuSigLSoundnessExtractor
