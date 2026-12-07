import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
MuSig-L aggregates `K` independent discrete-Gaussian responses. Variances add, so the
squared-norm budget grows like `K * std^2`, while the triangle inequality only gives
`(K * std)^2 = K^2 * std^2`.
-/

namespace VerifiedMuSigL.GaussianConvolutionTailBound

/-- Variance of the sum of `K` i.i.d. centered discrete Gaussians. -/
def varSum (K varSingle : ℕ) : ℕ :=
  K * varSingle

/-- Squared Euclidean radius from the triangle bound on `K` copies of `std`. -/
def triangleSq (K std : ℕ) : ℕ :=
  (K * std) * (K * std)

/-- For `K ≥ 2` signers the additive variance is strictly tighter than the triangle square. -/
theorem variance_sum_beats_triangle_sq (K std : ℕ) (hK : 2 ≤ K) (hstd : 0 < std) :
    varSum K (std * std) < triangleSq K std := by
  unfold varSum triangleSq
  have h : (K : ℤ) * ((std : ℤ) * std) < ((K : ℤ) * std) * ((K : ℤ) * std) := by
    nlinarith
  exact_mod_cast h

/-- Sixty-four signers of unit standard deviation: `64` versus `64^2 = 4096`. -/
theorem concrete_k64_norm_sq_saving :
    varSum 64 (1 * 1) < triangleSq 64 1 ∧ varSum 64 (1 * 1) = 64 ∧ triangleSq 64 1 = 4096 := by
  unfold varSum triangleSq
  refine ⟨?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num

/-- Two integer coordinates: Cauchy in the form `(z1 + z2)^2 ≤ 2 (z1^2 + z2^2)`. -/
theorem sum_of_squares_cauchy_two (z1 z2 : ℤ) :
    (z1 + z2) ^ 2 ≤ 2 * (z1 ^ 2 + z2 ^ 2) := by
  have hdiff : 2 * (z1 ^ 2 + z2 ^ 2) - (z1 + z2) ^ 2 = (z1 - z2) ^ 2 := by
    ring
  have hnn : 0 ≤ (z1 - z2) ^ 2 := by
    positivity
  nlinarith [hdiff, hnn]

/-- Four integer coordinates: `(z1 + z2 + z3 + z4)^2 ≤ 4 (z1^2 + … + z4^2)`. -/
theorem sum_of_squares_cauchy_four (z1 z2 z3 z4 : ℤ) :
    (z1 + z2 + z3 + z4) ^ 2 ≤ 4 * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) := by
  have hdiff :
      4 * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) - (z1 + z2 + z3 + z4) ^ 2 =
        (z1 - z2) ^ 2 + (z1 - z3) ^ 2 + (z1 - z4) ^ 2 +
          (z2 - z3) ^ 2 + (z2 - z4) ^ 2 + (z3 - z4) ^ 2 := by
    ring
  have hnn :
      0 ≤ (z1 - z2) ^ 2 + (z1 - z3) ^ 2 + (z1 - z4) ^ 2 +
        (z2 - z3) ^ 2 + (z2 - z4) ^ 2 + (z3 - z4) ^ 2 := by
    positivity
  nlinarith [hdiff, hnn]

/-- Combined MuSig-L check: four responses each bounded by `B_sq` sum to at most `16 * B_sq`. -/
theorem muSigL_combined_verify_bound (z1 z2 z3 z4 B_sq : ℤ)
    (h1 : z1 ^ 2 ≤ B_sq) (h2 : z2 ^ 2 ≤ B_sq) (h3 : z3 ^ 2 ≤ B_sq) (h4 : z4 ^ 2 ≤ B_sq) :
    (z1 + z2 + z3 + z4) ^ 2 ≤ 16 * B_sq := by
  nlinarith [sum_of_squares_cauchy_four z1 z2 z3 z4]

end VerifiedMuSigL.GaussianConvolutionTailBound
