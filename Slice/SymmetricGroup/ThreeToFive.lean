import Slice.SymmetricGroup.FourthMomentTight
import Slice.SymmetricGroup.PermutationFiniteRange
import Slice.SymmetricGroup.Gram.SingletonGlobal
import Slice.SymmetricGroup.Gram.CubicGlobal
import Slice.SymmetricGroup.Gram.QuarticGlobal
import Slice.SymmetricGroup.Gram.Quartic.ThreePrefix
import Slice.SymmetricGroup.Gram.Quartic.FivePrefix

/-!
# Symmetric-group hypercontractivity in degrees three through five

The pseudo-randomness to analytic-globalness comparison in degrees three through
five yields the corresponding cases of Braverman–Khot–Minzer's Theorem 2.9.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

/-- In degrees three through five, pseudo-randomness gives a normalized
representation with the stated analytic influence bound. -/
theorem exists_analyticallyGlobal_of_pseudoRandom_three_to_five {n d : ℕ} (hd : 3 ≤ d) (hdmax : d ≤ 5)
    (hn : 2 ^ (19 * d) < n) (F : Equiv.Perm (Fin n) → ℝ)
    (hdeg : F ∈ Slice.SymmetricGroup.permDegreeLE n d) {ε : ℝ} (hpr : Slice.SymmetricGroup.IsPseudoRandomPerm d ε F) :
    ∃ a : ∀ k, Slice.SymmetricGroup.OrderedTuple k n → Slice.SymmetricGroup.OrderedTuple k n → ℝ,
      IsLayeredNormalizedRepresentation d F a ∧
        Slice.SymmetricGroup.IsAnalyticallyGlobal d (2 ^ (4 * d ^ 2) * ε) a := by
  classical
  have hdn : d ≤ n := by
    have hdexp : d < 2 ^ d := Nat.lt_two_pow_self
    have hpow : (2 : ℕ) ^ d ≤ 2 ^ (19 * d) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩
  have hmean :
      (∑ π : Equiv.Perm (Fin n), F π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ ε := by
    have h := permCondSq_le_of_pseudoRandomPerm (Nat.zero_le d) hdn hpr R0 R0
    simpa [permCondSq] using h
  have hε : 0 ≤ ε := (show (0 : ℝ) ≤
      (∑ π : Equiv.Perm (Fin n), F π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) by positivity).trans hmean
  have hfactNat : d.factorial ≤ 2 ^ (4 * d ^ 2) := by
    calc
      d.factorial ≤ d ^ d := Nat.factorial_le_pow d
      _ ≤ (2 ^ d) ^ d := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) d
      _ = 2 ^ (d * d) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hfact : (Nat.factorial d : ℝ) ≤ 2 ^ (4 * d ^ 2) := by exact_mod_cast hfactNat
  obtain ⟨a, hrep⟩ := exists_isLayeredNormalizedRepresentation d F hdeg
  refine ⟨a, hrep, ?_⟩
  intro s R V
  by_cases hs : s = 0
  · subst s
    calc
      _ ≤ (Nat.factorial d : ℝ) *
          ((∑ π : Equiv.Perm (Fin n), F π ^ 2) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) :=
        permAnalyticInfluence_empty_le hdn F a hrep R V
      _ ≤ (Nat.factorial d : ℝ) * ε :=
        mul_le_mul_of_nonneg_left hmean (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hfact hε
  · by_cases hds : d < s
    · have hzero : permAnalyticInfluence d a R V = 0 := by
        unfold permAnalyticInfluence
        apply sum_eq_zero
        intro k hk
        have hsk : ¬s ≤ k := by
          have hk' := mem_range.mp hk
          omega
        rw [dite_eq_right hsk]
      rw [hzero]
      positivity
    · have hspos : 1 ≤ s := by omega
      have hsd : s ≤ d := by omega
      by_cases hs1 : s = 1
      · subst s
        exact permAnalyticInfluence_singleton_le hd hn F a hrep hpr R V
      · have hstwo : 2 ≤ s := by omega
        by_cases hd3 : d=3
        · subst d
          exact permAnalyticInfluence_cubic_le hn hstwo hsd F a hrep hpr R V
        · have hd4 : 4 ≤ d := by omega
          by_cases hquartic : d=4
          · subst d
            interval_cases s
            · exact permAnalyticInfluence_quartic_two_prefix_le hn F a hrep hpr R V
            · exact permAnalyticInfluence_quartic_three_prefix_le hn F a hrep hpr R V
            · exact permAnalyticInfluence_quartic_four_prefix_le hn F a hrep hpr R V
          · have hd5 : d = 5 := by omega
            subst d
            interval_cases s
            · exact permAnalyticInfluence_quintic_two_prefix_le hn F a hrep hpr R V
            · exact permAnalyticInfluence_quintic_three_prefix_le hn F a hrep hpr R V
            · exact permAnalyticInfluence_quintic_four_prefix_le hn F a hrep hpr R V
            · exact permAnalyticInfluence_quintic_five_prefix_le hn F a hrep hpr R V

/-- `32 d² ≤ 2^(19 d)` for `d ≥ 1`. -/
theorem thirtyTwo_mul_sq_le_two_pow {d : ℕ} (hd : 1 ≤ d) : 32 * d ^ 2 ≤ 2 ^ (19 * d) := by
  have h1 : d < 2 ^ d := Nat.lt_two_pow_self
  have h2 : d ^ 2 ≤ 2 ^ (2 * d) := by
    calc d ^ 2 = d * d := by ring
      _ ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul h1.le h1.le
      _ = 2 ^ (2 * d) := by rw [← pow_add]; ring_nf
  calc 32 * d ^ 2 ≤ 2 ^ 5 * 2 ^ (2 * d) := Nat.mul_le_mul (by norm_num) h2
    _ = 2 ^ (2 * d + 5) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (19 * d) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- For `d ≥ 2`, `2^(24 d² + 11 d + 2) · (2^(4 d²))² ≤ 2^(40 d²)`: the loss of
`exists_analyticallyGlobal_of_pseudoRandom_three_to_five`, squared, fits within the constant of
Theorem 2.9. -/
theorem loss_budget_le {d : ℕ} (hd : 2 ≤ d) :
    (2 : ℝ) ^ (24 * d ^ 2 + 11 * d + 2) * (2 ^ (4 * d ^ 2)) ^ 2 ≤ 2 ^ (40 * d ^ 2) := by
  rw [← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith

/-- The large-dimension case of the fourth-moment bound in degrees three through five. -/
theorem hypercontractivity_symmetricGroup_three_to_five_large {n d : ℕ} (hd : 3 ≤ d) (hdmax : d ≤ 5)
    (hn : 2 ^ (19 * d) < n) (F : Equiv.Perm (Fin n) → ℝ)
    (hdeg : F ∈ Slice.SymmetricGroup.permDegreeLE n d) {ε : ℝ} (hpr : Slice.SymmetricGroup.IsPseudoRandomPerm d ε F) :
    (∑ π : Equiv.Perm (Fin n), F π ^ 4) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
      ≤ 2 ^ (40 * d ^ 2) * ε ^ 2 := by
  obtain ⟨a, hrep, hglob⟩ := exists_analyticallyGlobal_of_pseudoRandom_three_to_five hd hdmax hn F hdeg hpr
  have h32 : 32 * d ^ 2 ≤ n := (thirtyTwo_mul_sq_le_two_pow (by omega)).trans hn.le
  have h := Slice.SymmetricGroup.AnalyticContraction.layered_permFourthMoment_le_large_tight
    (by omega) h32 F a hrep hglob
  refine h.trans ?_
  have hb := loss_budget_le (d := d) (by omega)
  calc (2 : ℝ) ^ (24 * d ^ 2 + 11 * d + 2) * (2 ^ (4 * d ^ 2) * ε) ^ 2
      = ((2 : ℝ) ^ (24 * d ^ 2 + 11 * d + 2) * (2 ^ (4 * d ^ 2)) ^ 2) * ε ^ 2 := by ring
    _ ≤ 2 ^ (40 * d ^ 2) * ε ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg ε)

/-- For `3 ≤ d ≤ 5` and `d ≤ n`, the fourth moment of an `ε`-pseudo-random
degree-at-most-`d` function on `S_n` is at most `2^(40 d²) ε²`. -/
theorem hypercontractivity_symmetricGroup_three_to_five {n d : ℕ}
    (hd : 3 ≤ d) (hdmax : d ≤ 5) (hdn : d ≤ n)
    (F : Equiv.Perm (Fin n) → ℝ) (hdeg : F ∈ permDegreeLE n d)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) :
    (∑ π : Equiv.Perm (Fin n), F π ^ 4) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 2 ^ (40 * d ^ 2) * ε ^ 2 := by
  by_cases hsize : n ≤ 2 ^ (19 * d)
  · exact hypercontractivity_symmetricGroup_finite_dimensional hdn (by omega) (by omega)
      hsize F hdeg hpr
  · exact hypercontractivity_symmetricGroup_three_to_five_large hd hdmax
      (lt_of_not_ge hsize) F hdeg hpr

end

end Slice.SymmetricGroup
