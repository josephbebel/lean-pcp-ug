import Slice.SymmetricGroup.PBiased.MomentCore
import Slice.SymmetricGroup.AnalyticContraction

/-!
# Singleton normalization in the upper half of Claim 6.10

The signed two-sided normalization step that changes a singleton source and target label in the
upper-half comparison of Claim 6.10 of Filmus–Kindler–Lifshitz–Minzer.
-/

open Finset UniqueGames.RichGames
open scoped BigOperators

namespace Slice.SymmetricGroup.AnalyticContraction

noncomputable section

/-!
The upper-half comparison first changes a singleton source and target label to values already
present in the other slots.  The identity below is that signed normalization step, stated before
any absolute value or carrier estimate is taken.  The assignment-allocation argument that follows
it is kept separate, because it must retain the two equality partitions created by the
independent source and target substitutions.
-/

theorem sum_compl_eq_neg_sum_of_sum_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (I : Finset α) (h : (∑ x : α, f x) = 0) :
    (∑ x ∈ (univ \ I), f x) = -(∑ x ∈ I, f x) := by
  have hpart := sum_sdiff (s₁ := I) (s₂ := (univ : Finset α)) (f := f) (subset_univ I)
  rw [h] at hpart
  linarith

/-- Claim 6.4 applied once on each side of a singleton label `l` (the only slot `(r0, j0)` of `s`
carrying `l`).  For a normalized coefficient array `a`, summing the four-fold product of raw
coefficients, with `l` sent to `i` in the source and to `j` in the target, over `i ∉ I`, `j ∉ J`
gives the same value as summing it over `i ∈ I`, `j ∈ J`.  The two minus signs cancel; the source
and target values are chosen independently, and no compatibility between them is asserted. -/
theorem singleton_source_target_normalization {k n : ℕ} {L : Type*} [DecidableEq L]
    (a : CoefficientArray (k+1) n) (ha : IsNormalizedRepresentation a)
    (s : Fin 4 → Fin (k+1) → L) (l : L)
    (r0 : Fin 4) (j0 : Fin (k+1))
    (hs : ∀ r j, s r j = l ↔ r = r0 ∧ j = j0)
    (x y : L → Fin n) (I J : Finset (Fin n)) :
    (∑ i ∈ (univ \ I), ∑ j ∈ (univ \ J), ∏ r : Fin 4,
      rawCoefficient a (fun q => Function.update x l i (s r q))
        (fun q => Function.update y l j (s r q))) =
    ∑ i ∈ I, ∑ j ∈ J, ∏ r : Fin 4,
      rawCoefficient a (fun q => Function.update x l i (s r q))
        (fun q => Function.update y l j (s r q)) := by
  classical
  let F : Fin n → Fin n → ℝ := fun i j =>
    ∏ r : Fin 4,
      rawCoefficient a (fun q => Function.update x l i (s r q))
        (fun q => Function.update y l j (s r q))
  have hsource (j : Fin n) :
      (∑ i : Fin n, F i j) = 0 := by
    exact isolated_source_label_product_sum_eq_zero a ha.source s l r0 j0 hs x
      (fun r q => Function.update y l j (s r q))
  have htranspose : IsSourceNormalized (fun U V => a V U) := by
    intro r R T
    exact ha.target r T R
  have hraw (U V : Fin (k+1) → Fin n) :
      rawCoefficient (fun U V => a V U) U V = rawCoefficient a V U := by
    by_cases hU : Function.Injective U <;>
      by_cases hV : Function.Injective V <;>
      simp [rawCoefficient, hU, hV]
  have htarget (i : Fin n) :
      (∑ j : Fin n, F i j) = 0 := by
    have h := isolated_source_label_product_sum_eq_zero
      (fun U V => a V U) htranspose s l r0 j0 hs y
      (fun r q => Function.update x l i (s r q))
    simp_rw [hraw] at h
    exact h
  have hsource_out (j : Fin n) :
      (∑ i ∈ (univ \ I), F i j) = -(∑ i ∈ I, F i j) :=
    sum_compl_eq_neg_sum_of_sum_eq_zero (fun i => F i j) I (hsource j)
  have htarget_out (i : Fin n) :
      (∑ j ∈ (univ \ J), F i j) = -(∑ j ∈ J, F i j) :=
    sum_compl_eq_neg_sum_of_sum_eq_zero (fun j => F i j) J (htarget i)
  change (∑ i ∈ (univ \ I), ∑ j ∈ (univ \ J), F i j) =
    ∑ i ∈ I, ∑ j ∈ J, F i j
  calc
    _ = ∑ j ∈ (univ \ J), ∑ i ∈ (univ \ I), F i j := by
      rw [sum_comm]
    _ = ∑ j ∈ (univ \ J), -(∑ i ∈ I, F i j) := by
      apply sum_congr rfl
      intro j hj
      exact hsource_out j
    _ = -∑ i ∈ I, ∑ j ∈ (univ \ J), F i j := by
      rw [sum_neg_distrib]
      rw [sum_comm]
    _ = -∑ i ∈ I, -(∑ j ∈ J, F i j) := by
      apply congrArg Neg.neg
      apply sum_congr rfl
      intro i hi
      exact htarget_out i
    _ = ∑ i ∈ I, ∑ j ∈ J, F i j := by
      simp

end

end Slice.SymmetricGroup.AnalyticContraction
