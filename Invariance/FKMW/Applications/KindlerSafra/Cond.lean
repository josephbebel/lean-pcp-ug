import Invariance.FKMW.Applications.KindlerSafra.Restrict
import Invariance.FKMW.Applications.HarmonicProjection.TailBound

/-!
# Conditional means over cylinders and the variance identity

`condMean r J f S` is the average of `f` over the cylinder `{S' : S' ∩ J = S ∩ J}`; this is the
function `g(S) = E[g_{S|_J}]` of the proof of Theorem 8.5 (Kindler–Safra on the slice) of
Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*. The main result,
`normSq_sub_condMean_le`, bounds `‖f - condMean r J f‖²` by the largest variance of `f` on a
cylinder. The file also proves that `lowPart k` and `highPart k` do not increase the slice norm.
-/

namespace Invariance.FKMW

section

namespace Applications
open Probability

open scoped BigOperators
open Invariance.FKMW

noncomputable section

section Cond

variable {n r : ℕ}

lemma highPart_contraction (hr : 0 < r) (hrn : r < n) (k : ℕ) (f : Slice n r → ℝ) :
    sliceNormSq (highPart k f) ≤ sliceNormSq f := by
  have h := l2NormSq_dampOp_le hr hrn (fun s => if k < s then (1 : ℝ) else 0)
    (fun s => by by_cases h : k < s <;> simp [h]) f
  rw [← highPart_eq_dampOp hr hrn, l2NormSq_eq_sliceNormSq, l2NormSq_eq_sliceNormSq] at h
  exact h

/-- Average of `f` over the cylinder of `S`. -/
def condMean (r : ℕ) (J : Finset (Fin n)) (f : Slice n r → ℝ) (S : Slice n r) : ℝ :=
  (∑ S' ∈ fiber r J (S.1 ∩ J), f S') / ((fiber r J (S.1 ∩ J)).card : ℝ)

lemma mem_fiber_self (J : Finset (Fin n)) (S : Slice n r) : S ∈ fiber r J (S.1 ∩ J) := by
  simp [fiber]

lemma condMean_dependsOnInter (J : Finset (Fin n)) (f : Slice n r → ℝ) :
    DependsOnInter J (condMean r J f) := by
  intro S T h
  simp only [condMean, h]

lemma sum_partition (J : Finset (Fin n)) (q : Slice n r → ℝ) :
    ∑ S, q S = ∑ x ∈ J.powerset, ∑ S ∈ fiber r J x, q S := by
  classical
  symm
  refine Finset.sum_fiberwise_of_maps_to (g := fun S : Slice n r => S.1 ∩ J) ?_ q
  intro S _
  exact Finset.mem_powerset.2 Finset.inter_subset_right

lemma sum_card_fiber (J : Finset (Fin n)) :
    ∑ x ∈ J.powerset, ((fiber r J x).card : ℝ) = (Nat.choose n r : ℝ) := by
  have := sum_partition (r := r) J (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Slice.card] at this
  exact this.symm

lemma condMean_eq_avg_restrict (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r)
    (f : Slice n r → ℝ) (S : Slice n r) (hS : S.1 ∩ J = x) :
    condMean r J f S = avg (restrictFn J x hx hxr f) := by
  classical
  have hsum : ∑ T, restrictFn J x hx hxr f T = ∑ S' ∈ fiber r J x, f S' :=
    sum_lift J x hx hxr f
  have hcard := card_fiber J x hx hxr
  simp only [condMean, hS]
  unfold avg
  rw [← hsum, hcard, Fintype.card_congr (Equiv.refl _), Slice.card]

lemma sum_fiber_sq_diff (J x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r)
    (f : Slice n r → ℝ) :
    ∑ S ∈ fiber r J x, (f S - condMean r J f S) ^ 2 =
      (Nat.choose (n - J.card) (r - x.card) : ℝ) * sliceVar (restrictFn J x hx hxr f) := by
  classical
  set g := restrictFn J x hx hxr f with hg
  set m := avg g with hm
  have h1 : ∀ S ∈ fiber r J x, condMean r J f S = m := by
    intro S hS
    exact condMean_eq_avg_restrict J x hx hxr f S (by simpa [fiber] using hS)
  rw [Finset.sum_congr rfl fun S hS => by rw [h1 S hS]]
  rw [← sum_lift J x hx hxr (fun S => (f S - m) ^ 2)]
  have e1 : ∑ T : Slice (n - J.card) (r - x.card), (f (cylLift J x hx hxr T) - m) ^ 2 =
      ∑ T, (g T - m) ^ 2 := rfl
  rw [e1]
  have hc : (Fintype.card (Slice (n - J.card) (r - x.card)) : ℝ) =
      (Nat.choose (n - J.card) (r - x.card) : ℝ) := card_slice_real _ _
  have hs1 := card_mul_avg g
  have hs2 := card_mul_avg (fun T => g T ^ 2)
  rw [hc] at hs1 hs2
  have hexp : ∑ T, (g T - m) ^ 2 = ∑ T, g T ^ 2 - 2 * m * ∑ T, g T +
      (Nat.choose (n - J.card) (r - x.card) : ℝ) * m ^ 2 := by
    have : ∀ T, (g T - m) ^ 2 = g T ^ 2 - 2 * m * g T + m ^ 2 := fun T => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Slice.card]
  rw [hexp, ← hs1, ← hs2, sliceVar]
  rw [hm]
  ring

lemma fiber_empty_of_card_gt (J x : Finset (Fin n)) (hxr : r < x.card) : fiber r J x = ∅ := by
  classical
  ext S
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro h
  have : x ⊆ S.1 := by rw [← h]; exact Finset.inter_subset_left
  have := Finset.card_le_card this
  rw [S.2] at this
  omega

lemma card_le_of_mem_fiber {J x : Finset (Fin n)} {S : Slice n r} (hS : S ∈ fiber r J x) :
    x.card ≤ r := by
  by_contra h
  rw [fiber_empty_of_card_gt J x (by omega)] at hS
  simp at hS

/-- Conditional-mean variance bound: the `L²` distance to the cylinder means is at most the
largest conditional variance. -/
lemma normSq_sub_condMean_le (J : Finset (Fin n)) (f : Slice n r → ℝ) {V : ℝ} (hV : 0 ≤ V)
    (h : ∀ (x : Finset (Fin n)) (hx : x ⊆ J) (hxr : x.card ≤ r),
      0 < Nat.choose (n - J.card) (r - x.card) →
        sliceVar (restrictFn J x hx hxr f) ≤ V) (hrn : r ≤ n) :
    sliceNormSq (fun S => f S - condMean r J f S) ≤ V := by
  classical
  have hcpos : (0 : ℝ) < Nat.choose n r := by exact_mod_cast Nat.choose_pos hrn
  have hinner : ∀ x ∈ J.powerset,
      ∑ S ∈ fiber r J x, (f S - condMean r J f S) ^ 2 ≤ V * ((fiber r J x).card : ℝ) := by
    intro x hxmem
    have hx : x ⊆ J := Finset.mem_powerset.1 hxmem
    by_cases hxr : x.card ≤ r
    · rw [sum_fiber_sq_diff J x hx hxr f, card_fiber J x hx hxr]
      by_cases hc : 0 < Nat.choose (n - J.card) (r - x.card)
      · have := h x hx hxr hc
        have hc' : (0 : ℝ) < Nat.choose (n - J.card) (r - x.card) := by exact_mod_cast hc
        nlinarith
      · have : Nat.choose (n - J.card) (r - x.card) = 0 := by omega
        simp [this]
    · rw [fiber_empty_of_card_gt J x (by omega)]
      simp
  have hsum := card_mul_avg (fun S : Slice n r => (f S - condMean r J f S) ^ 2)
  rw [card_slice_real, sum_partition J] at hsum
  have hbound : ∑ x ∈ J.powerset, ∑ S ∈ fiber r J x, (f S - condMean r J f S) ^ 2 ≤
      V * (Nat.choose n r : ℝ) := by
    calc _ ≤ ∑ x ∈ J.powerset, V * ((fiber r J x).card : ℝ) := Finset.sum_le_sum hinner
      _ = V * ∑ x ∈ J.powerset, ((fiber r J x).card : ℝ) := by rw [Finset.mul_sum]
      _ = V * (Nat.choose n r : ℝ) := by rw [sum_card_fiber]
  unfold sliceNormSq
  rw [← hsum] at hbound
  nlinarith

lemma sliceNormSq_add_le (a b : Slice n r → ℝ) :
    sliceNormSq (fun S => a S + b S) ≤ 2 * sliceNormSq a + 2 * sliceNormSq b := by
  unfold sliceNormSq
  have h1 : avg (fun S => (a S + b S) ^ 2) ≤ avg (fun S => 2 * a S ^ 2 + 2 * b S ^ 2) :=
    avg_le_avg' fun S => by nlinarith [sq_nonneg (a S - b S)]
  have h2 : avg (fun S => 2 * a S ^ 2 + 2 * b S ^ 2) =
      2 * avg (fun S => a S ^ 2) + 2 * avg (fun S => b S ^ 2) := by
    rw [avg_add', avg_const_mul', avg_const_mul']
  linarith

lemma sliceNormSq_nonneg' (a : Slice n r → ℝ) : 0 ≤ sliceNormSq a := by
  unfold sliceNormSq; exact avg_nonneg' fun S => sq_nonneg _

lemma lowPart_contraction (hr : 0 < r) (hrn : r < n) (k : ℕ) (f : Slice n r → ℝ) :
    sliceNormSq (lowPart k f) ≤ sliceNormSq f := by
  have h := l2NormSq_dampOp_le hr hrn (fun s => if s ≤ k then (1 : ℝ) else 0)
    (fun s => by by_cases h : s ≤ k <;> simp [h]) f
  rw [← lowPart_eq_dampOp hr hrn, l2NormSq_eq_sliceNormSq, l2NormSq_eq_sliceNormSq] at h
  exact h

end Cond

end

end Applications

end

end Invariance.FKMW
