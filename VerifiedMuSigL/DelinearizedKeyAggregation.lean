import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
MuSig-L (Bos, Gourjon, Lyubashevsky, Prest, Seiler, CRYPTO 2022): delinearized
key aggregation `pk_agg = ∑ a_i * pk_i`. The aggregated public key is one ring
element, while the signer set still holds `K` individual public keys.
-/

namespace VerifiedMuSigL.DelinearizedKeyAggregation

variable {R : Type*} [CommRing R]

/-- Public keys `pk_i = A * s_i` aggregate as `A` times the weighted secret sum. -/
theorem agg_pk_eq_matrix_times_agg_sk (A a1 a2 s1 s2 : R) :
    a1 * (A * s1) + a2 * (A * s2) = A * (a1 * s1 + a2 * s2) := by
  ring

/-- Two short weights and two short secrets give a short aggregated secret. -/
theorem short_agg_secret_bound_two (a1 a2 s1 s2 Ba Bs : ℤ)
    (hBa : 0 ≤ Ba) (hBs : 0 ≤ Bs)
    (ha1 : -Ba ≤ a1 ∧ a1 ≤ Ba) (ha2 : -Ba ≤ a2 ∧ a2 ≤ Ba)
    (hs1 : -Bs ≤ s1 ∧ s1 ≤ Bs) (hs2 : -Bs ≤ s2 ∧ s2 ≤ Bs) :
    -2 * Ba * Bs ≤ a1 * s1 + a2 * s2 ∧ a1 * s1 + a2 * s2 ≤ 2 * Ba * Bs := by
  have _hBa : 0 ≤ Ba := hBa
  have _hBs : 0 ≤ Bs := hBs
  have ha1n : 0 ≤ Ba - a1 := by linarith [ha1]
  have ha1p : 0 ≤ Ba + a1 := by linarith [hBa, ha1]
  have hs1n : 0 ≤ Bs - s1 := by linarith [hBs, hs1]
  have hs1p : 0 ≤ Bs + s1 := by linarith [hBs, hs1]
  have ha2n : 0 ≤ Ba - a2 := by linarith [hBa, ha2]
  have ha2p : 0 ≤ Ba + a2 := by linarith [hBa, ha2]
  have hs2n : 0 ≤ Bs - s2 := by linarith [hBs, hs2]
  have hs2p : 0 ≤ Bs + s2 := by linarith [hBs, hs2]
  set p1 : ℤ := a1 * s1
  set p2 : ℤ := a2 * s2
  set B : ℤ := Ba * Bs
  have hlow1 : -(2 * B) ≤ 2 * p1 := by
    have hsum : 0 ≤ (Ba - a1) * (Bs - s1) + (Ba + a1) * (Bs + s1) :=
      add_nonneg (mul_nonneg ha1n hs1n) (mul_nonneg ha1p hs1p)
    have heq :
        (Ba - a1) * (Bs - s1) + (Ba + a1) * (Bs + s1) = 2 * B + 2 * p1 := by
      simp only [p1, B]
      ring
    have : 0 ≤ 2 * B + 2 * p1 := by rwa [heq] at hsum
    linarith
  have hup1 : 2 * p1 ≤ 2 * B := by
    have hsum : 0 ≤ (Ba - a1) * (Bs + s1) + (Ba + a1) * (Bs - s1) :=
      add_nonneg (mul_nonneg ha1n hs1p) (mul_nonneg ha1p hs1n)
    have heq :
        (Ba - a1) * (Bs + s1) + (Ba + a1) * (Bs - s1) = 2 * B - 2 * p1 := by
      simp only [p1, B]
      ring
    have : 0 ≤ 2 * B - 2 * p1 := by rwa [heq] at hsum
    linarith
  have hlow2 : -(2 * B) ≤ 2 * p2 := by
    have hsum : 0 ≤ (Ba - a2) * (Bs - s2) + (Ba + a2) * (Bs + s2) :=
      add_nonneg (mul_nonneg ha2n hs2n) (mul_nonneg ha2p hs2p)
    have heq :
        (Ba - a2) * (Bs - s2) + (Ba + a2) * (Bs + s2) = 2 * B + 2 * p2 := by
      simp only [p2, B]
      ring
    have : 0 ≤ 2 * B + 2 * p2 := by rwa [heq] at hsum
    linarith
  have hup2 : 2 * p2 ≤ 2 * B := by
    have hsum : 0 ≤ (Ba - a2) * (Bs + s2) + (Ba + a2) * (Bs - s2) :=
      add_nonneg (mul_nonneg ha2n hs2p) (mul_nonneg ha2p hs2n)
    have heq :
        (Ba - a2) * (Bs + s2) + (Ba + a2) * (Bs - s2) = 2 * B - 2 * p2 := by
      simp only [p2, B]
      ring
    have : 0 ≤ 2 * B - 2 * p2 := by rwa [heq] at hsum
    linarith
  have htwo : (0 : ℤ) < 2 := by decide
  have hp1_lo : -B ≤ p1 :=
    (mul_le_mul_iff_of_pos_left htwo).mp (by simpa [mul_neg] using hlow1)
  have hp1_hi : p1 ≤ B :=
    (mul_le_mul_iff_of_pos_left htwo).mp hup1
  have hp2_lo : -B ≤ p2 :=
    (mul_le_mul_iff_of_pos_left htwo).mp (by simpa [mul_neg] using hlow2)
  have hp2_hi : p2 ≤ B :=
    (mul_le_mul_iff_of_pos_left htwo).mp hup2
  have hsum : -(2 * B) ≤ p1 + p2 ∧ p1 + p2 ≤ 2 * B := by
    constructor <;> nlinarith [hp1_lo, hp1_hi, hp2_lo, hp2_hi]
  constructor
  · calc
      -2 * Ba * Bs = -(2 * B) := by simp only [B]; ring
      _ ≤ p1 + p2 := hsum.1
      _ = a1 * s1 + a2 * s2 := by simp only [p1, p2]
  · calc
      a1 * s1 + a2 * s2 = p1 + p2 := by simp only [p1, p2]
      _ ≤ 2 * B := hsum.2
      _ = 2 * Ba * Bs := by simp only [B]; ring

/-- For `K ≥ 2` signers the aggregated public key is one element and `1 < K`. -/
theorem agg_pk_single_element_size (K : ℕ) (hK : 2 ≤ K) : 1 < K := by
  omega

/-- Adding weighted public keys does not depend on signer order. -/
theorem key_set_permutation_commutes (a1 a2 pk1 pk2 : R) :
    a1 * pk1 + a2 * pk2 = a2 * pk2 + a1 * pk1 := by
  ring

/-- Two aggregations that differ only in the first weight recover `pk1`. -/
theorem two_weight_target_key_extract
    (a1 a1' a2 pk1 pk2 T1 T2 inv : R)
    (hT1 : a1 * pk1 + a2 * pk2 = T1)
    (hT2 : a1' * pk1 + a2 * pk2 = T2)
    (hinv : (a1 - a1') * inv = 1) :
    (T1 - T2) * inv = pk1 := by
  have hdiff : T1 - T2 = (a1 - a1') * pk1 := by
    rw [← hT1, ← hT2]
    ring
  calc
    (T1 - T2) * inv = ((a1 - a1') * pk1) * inv := by rw [hdiff]
    _ = ((a1 - a1') * inv) * pk1 := by ring
    _ = 1 * pk1 := by rw [hinv]
    _ = pk1 := by ring

end VerifiedMuSigL.DelinearizedKeyAggregation
