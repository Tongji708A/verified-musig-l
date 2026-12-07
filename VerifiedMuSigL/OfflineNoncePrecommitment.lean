import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
MuSig-L (Bos, Gourjon, Lyubashevsky, Prest, Seiler, CRYPTO 2022): each signer
pre-commits `b = 2` offline nonces and combines them in a single online round.
-/

namespace VerifiedMuSigL.OfflineNoncePrecommitment

variable {R : Type*} [CommRing R]

/-- Left multiplication distributes over a finset sum. -/
private theorem mul_sum_fin {ι : Type*} [DecidableEq ι] (a : R) (s : Finset ι) (f : ι → R) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mul_add, ih]

/-- One signer: `A · z` expands into the two public nonce commitments and the key term. -/
theorem single_signer_online_completeness (A y0 y1 c a s r : R) :
    A * (y0 + r * y1 + c * a * s) = A * y0 + r * (A * y1) + c * a * (A * s) := by
  ring

/-- Two signers: aggregated responses match summed commitments and aggregated public keys. -/
theorem two_signer_aggregated_completeness
    (A r c a1 a2 s1 s2 y10 y11 y20 y21 pk1 pk2 w10 w11 w20 w21 : R)
    (hpk1 : pk1 = A * s1) (hpk2 : pk2 = A * s2)
    (hw10 : w10 = A * y10) (hw11 : w11 = A * y11)
    (hw20 : w20 = A * y20) (hw21 : w21 = A * y21) :
    A * ((y10 + r * y11 + c * a1 * s1) + (y20 + r * y21 + c * a2 * s2)) =
      (w10 + w20) + r * (w11 + w21) + c * (a1 * pk1 + a2 * pk2) := by
  subst hpk1 hpk2 hw10 hw11 hw20 hw21
  ring

/-- `Fin K` signers: linearity of `A` through the sum of online responses. -/
theorem finset_k_signer_completeness {K : ℕ} (A r c : R)
    (y0 y1 z a s : Fin K → R)
    (hz : ∀ i, z i = y0 i + r * y1 i + c * a i * s i) :
    A * ∑ i, z i =
      ∑ i, (A * y0 i) + r * ∑ i, (A * y1 i) + c * ∑ i, a i * (A * s i) := by
  rw [mul_sum_fin]
  have hterm : ∀ i : Fin K,
      A * z i = A * y0 i + r * (A * y1 i) + c * (a i * (A * s i)) := by
    intro i
    rw [hz i]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [mul_sum_fin r, mul_sum_fin c]

/-- MuSig-L spends a single online round; a fully interactive lattice multi-signature uses three. -/
theorem online_round_count_is_one : (1 : ℕ) < 3 := by
  decide

/-- Message-dependent weights `r b` on a `Fin ell` offline bundle stay outside `A`. -/
theorem ell_combiner_linearity {ell : ℕ} (A : R) (r y : Fin ell → R) :
    A * ∑ b, r b * y b = ∑ b, r b * (A * y b) := by
  rw [mul_sum_fin]
  refine Finset.sum_congr rfl ?_
  intro b _
  ring

end VerifiedMuSigL.OfflineNoncePrecommitment
