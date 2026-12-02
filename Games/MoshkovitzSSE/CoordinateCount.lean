import Mathlib.Data.Nat.Dist
import Probability.FDist.IidEvents
import Games.MoshkovitzSSE.HammingThreshold

/-!
# Counting coordinates of an i.i.d. sample

Part of the formalization of Moshkovitz, *Strong Parallel Repetition for Unique Games on Small
Set Expanders* (arXiv:2103.08743 / ECCC TR21-042), a paper that has been withdrawn.

Two completeness calculations of the paper that do not depend on the retracted fortification
lemma, for take-it-or-leave-it (Section 3.1) and for the shuffling size estimate (Lemma 3.6; see
entry E13 of `Games/MoshkovitzSSE/ERRATA.md`), are statements about the number of coordinates of
an i.i.d. sample that satisfy some property:

* the two Hamming distances measured by the two provers differ by at most the number of **bad**
  coordinates (rejecting base edge or label noise): `dist_count_le_count_ne`;
* the expected number of bad coordinates is exactly `n · Pr[bad]`: `expected_count_iid`;
* hence a Markov bound on the number of bad (or of *taken*) coordinates:
  `prob_count_ge_le`.
-/

namespace Games.MoshkovitzSSE

open Games
open scoped BigOperators
open Probability

noncomputable section

/-! ## Deterministic counting -/

variable {ι : Type*} [Fintype ι]

/-- The number of coordinates satisfying `P`. -/
def count (P : ι → Prop) [DecidablePred P] : ℕ :=
  (Finset.univ.filter P).card

theorem count_eq_sum (P : ι → Prop) [DecidablePred P] :
    (count P : ℝ) = ∑ i : ι, if P i then (1 : ℝ) else 0 := by
  classical
  rw [count, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem count_mono (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i → Q i) : count P ≤ count Q := by
  classical
  refine Finset.card_le_card ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact h i hi

theorem count_le_add (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q] :
    count P ≤ count Q + count fun i => ¬ (P i ↔ Q i) := by
  classical
  have hsub :
      Finset.univ.filter P ⊆
        (Finset.univ.filter Q) ∪ (Finset.univ.filter fun i => ¬ (P i ↔ Q i)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hQ : Q i
    · exact Finset.mem_union_left _ (by simp [hQ])
    · refine Finset.mem_union_right _ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
  refine le_trans (Finset.card_le_card hsub) ?_
  exact Finset.card_union_le _ _

/-- **The coordinate discrepancy bound.**  Two `{0,1}`-patterns on the coordinates have counts
differing by at most the number of coordinates on which they differ.  In the take-it-or-leave-it
completeness argument the two patterns are "this coordinate's suggested label disagrees with the
fixed labeling" as seen by the first and by the second prover; they differ only at coordinates
where the base edge rejects the fixed labeling or where the label noise fired. -/
theorem dist_count_le_count_ne (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q] :
    Nat.dist (count P) (count Q) ≤ count fun i => ¬ (P i ↔ Q i) := by
  classical
  have h₁ := count_le_add P Q
  have h₂ := count_le_add Q P
  have hsymm : (count fun i => ¬ (Q i ↔ P i)) = count fun i => ¬ (P i ↔ Q i) := by
    unfold count
    congr 1
    apply Finset.filter_congr
    intro i _
    constructor <;> intro h hc <;> exact h hc.symm
  rw [hsymm] at h₂
  unfold Nat.dist
  omega

/-! ## Expected counts under an i.i.d. product -/

variable {α : Type*} [Fintype α]

/-- **Linearity of expectation for coordinate counts.**  Under the `n`-fold i.i.d. product of
`μ`, the expected number of coordinates satisfying `P` is `n · Pr_μ[P]`. -/
theorem expected_count_iid (μ : FDist α) (n : ℕ) (P : α → Prop) [DecidablePred P] :
    ∑ ω : Fin n → α, ((FDist.iid μ n).p ω : ℝ) * (count fun i => P (ω i) : ℝ)
      = n * μ.prob P := by
  classical
  have hstep : ∀ ω : Fin n → α,
      ((FDist.iid μ n).p ω : ℝ) * (count fun i => P (ω i) : ℝ)
        = ∑ i : Fin n, if P (ω i) then ((FDist.iid μ n).p ω : ℝ) else 0 := by
    intro ω
    rw [count_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases h : P (ω i) <;> simp [h]
  simp only [hstep]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin n,
      (∑ ω : Fin n → α, if P (ω i) then ((FDist.iid μ n).p ω : ℝ) else 0) = μ.prob P := by
    intro i
    rw [← prob_eq_sum]
    rw [← FDist.prob_map_preimage (FDist.iid μ n) (fun ω => ω i) P, FDist.iid_map_coord μ i]
  rw [Finset.sum_congr rfl (fun i _ => hcoord i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- **Markov's inequality for coordinate counts.**  Under the `n`-fold i.i.d. product, the
probability that at least `m` coordinates satisfy `P` is at most `n · Pr_μ[P] / m`. -/
theorem prob_count_ge_le (μ : FDist α) (n : ℕ) (P : α → Prop) [DecidablePred P]
    {m : ℕ} (hm : 0 < m) :
    (FDist.iid μ n).prob (fun ω => m ≤ count fun i => P (ω i)) ≤ n * μ.prob P / m := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm']
  calc (FDist.iid μ n).prob (fun ω => m ≤ count fun i => P (ω i)) * m
      = ∑ ω : Fin n → α,
          (if m ≤ count (fun i => P (ω i)) then ((FDist.iid μ n).p ω : ℝ) else 0) * m := by
        rw [prob_eq_sum, Finset.sum_mul]
    _ ≤ ∑ ω : Fin n → α, ((FDist.iid μ n).p ω : ℝ) * (count fun i => P (ω i) : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro ω _
        by_cases h : m ≤ count fun i => P (ω i)
        · have hcast : (m : ℝ) ≤ (count fun i => P (ω i) : ℝ) := by exact_mod_cast h
          simp only [h, reduceIte]
          exact mul_le_mul_of_nonneg_left hcast (by positivity)
        · simp only [h, reduceIte, zero_mul]
          positivity
    _ = n * μ.prob P := expected_count_iid μ n P

end

end Games.MoshkovitzSSE
