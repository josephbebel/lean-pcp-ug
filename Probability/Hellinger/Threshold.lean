import Probability.Hellinger.HeavyCoreDistribution

/-!
# Hellinger threshold lists

Thresholding lemmas for the Hellinger overlap `H(μ, ν) = ∑ a, √(μ a ν a)` of two finite
nonnegative mass functions `μ, ν : A → ℝ` of total mass at most one. The threshold list of `μ`
at level `t` is `{a | t ≤ μ a}`; it has at most `1/t` elements, and the mass outside it is at most
`|A| t`. The main result, `hellingerOverlap_le_indicator_add_tail_sqrts`, bounds `H(μ, ν)` by the
indicator that the two threshold lists meet plus the square roots of the two tail masses.
-/

open scoped BigOperators

noncomputable section

namespace Probability
namespace Hellinger

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Threshold list `{a : A | t ≤ μ a}`. -/
def thresholdList (μ : A → ℝ) (t : ℝ) : Finset A :=
  Finset.univ.filter (fun a => t ≤ μ a)

omit [DecidableEq A] in
@[simp]
theorem mem_thresholdList (μ : A → ℝ) (t : ℝ) (a : A) :
    a ∈ thresholdList μ t ↔ t ≤ μ a := by
  simp [thresholdList]

/-- The mass of `μ` outside the threshold list, i.e. on the points with `μ a < t`. -/
def thresholdTailMass (μ : A → ℝ) (t : ℝ) : ℝ :=
  ∑ a ∈ (Finset.univ \ thresholdList μ t), μ a

/-- The Hellinger (Bhattacharyya) overlap `∑ a, √(μ a ν a)` of two finite mass functions. -/
def hellingerOverlap (μ ν : A → ℝ) : ℝ :=
  ∑ a : A, Real.sqrt (μ a * ν a)

/-- The threshold lists of `μ` and `ν` at level `t` have a common point. -/
def thresholdOverlap (μ ν : A → ℝ) (t : ℝ) : Prop :=
  ∃ a, a ∈ thresholdList μ t ∧ a ∈ thresholdList ν t

/-- The `0/1` indicator of `thresholdOverlap μ ν t`. -/
def thresholdOverlapIndicator (μ ν : A → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if thresholdOverlap μ ν t then 1 else 0

omit [DecidableEq A] in
/-- The size of the threshold list times `t` is at most the `μ`-mass of the list. -/
theorem thresholdList_card_mul_le_sum (μ : A → ℝ) (t : ℝ) :
    ((thresholdList μ t).card : ℝ) * t ≤ ∑ a ∈ thresholdList μ t, μ a := by
  classical
  have hsum : ∑ a ∈ thresholdList μ t, t ≤ ∑ a ∈ thresholdList μ t, μ a := by
    apply Finset.sum_le_sum
    intro a ha
    exact (mem_thresholdList μ t a).1 ha
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum

omit [DecidableEq A] in
/-- If total mass is at most one, the threshold list has size at most `1/t`. -/
theorem thresholdList_card_le_inv_of_sum_le_one
    (μ : A → ℝ) {t : ℝ} (ht : 0 < t)
    (hμ_nonneg : ∀ a, 0 ≤ μ a) (hμ_sum : ∑ a : A, μ a ≤ 1) :
    ((thresholdList μ t).card : ℝ) ≤ 1 / t := by
  classical
  have hcard := thresholdList_card_mul_le_sum μ t
  have hsum_list : ∑ a ∈ thresholdList μ t, μ a ≤ ∑ a : A, μ a := by
    exact Finset.sum_le_univ_sum_of_nonneg hμ_nonneg
  rw [le_div_iff₀ ht]
  linarith

/-- The threshold tail is nonnegative for a nonnegative mass function. -/
theorem thresholdTailMass_nonneg (μ : A → ℝ) (t : ℝ)
    (hμ_nonneg : ∀ a, 0 ≤ μ a) :
    0 ≤ thresholdTailMass μ t := by
  unfold thresholdTailMass
  exact Finset.sum_nonneg fun a _ => hμ_nonneg a

/--
Mass outside the threshold list is at most `|A| * t`: outside the threshold,
each atom has mass `< t`.
-/
theorem thresholdTailMass_le_card_mul (μ : A → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    thresholdTailMass μ t ≤ (Fintype.card A : ℝ) * t := by
  classical
  set L := Finset.univ \ thresholdList μ t with hL
  have hpoint : ∀ a ∈ L, μ a ≤ t := by
    intro a ha
    rw [hL, Finset.mem_sdiff] at ha
    exact le_of_lt (not_le.mp (fun h => ha.2 ((mem_thresholdList μ t a).2 h)))
  have hsum : ∑ a ∈ L, μ a ≤ ∑ _a ∈ L, t :=
    Finset.sum_le_sum hpoint
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (L.card : ℝ) ≤ Fintype.card A := by
    exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) (Nat.le_refl _)
  unfold thresholdTailMass
  rw [← hL]
  calc
    ∑ a ∈ L, μ a ≤ (L.card : ℝ) * t := by simpa using hsum
    _ ≤ (Fintype.card A : ℝ) * t := mul_le_mul_of_nonneg_right hcard ht

/-- Cauchy-Schwarz for `∑ sqrt (a i * b i)`. -/
theorem sum_sqrt_mul_le_sqrt_sum_mul_sqrt_sum
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, Real.sqrt (a i * b i)) ≤
      Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i) := by
  classical
  have h_sum_a_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  have h_lhs_nn : 0 ≤ ∑ i ∈ s, Real.sqrt (a i * b i) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  rw [show Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i) =
        Real.sqrt ((∑ i ∈ s, a i) * (∑ i ∈ s, b i)) from
      (Real.sqrt_mul h_sum_a_nn _).symm]
  rw [← Real.sqrt_sq h_lhs_nn]
  apply Real.sqrt_le_sqrt
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (b i))
  have h_sqa : ∀ i ∈ s, (Real.sqrt (a i)) ^ 2 = a i :=
    fun i hi => Real.sq_sqrt (ha i hi)
  have h_sqb : ∀ i ∈ s, (Real.sqrt (b i)) ^ 2 = b i :=
    fun i hi => Real.sq_sqrt (hb i hi)
  rw [Finset.sum_congr rfl h_sqa, Finset.sum_congr rfl h_sqb] at hcs
  have h_combine :
      (∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i)) =
        ∑ i ∈ s, Real.sqrt (a i * b i) :=
    Finset.sum_congr rfl fun i hi => (Real.sqrt_mul (ha i hi) _).symm
  rw [h_combine] at hcs
  exact hcs

/-- If `a, b ≥ 0` on `s` and `∑_{i ∈ s} b i ≤ 1`, then `∑_{i ∈ s} √(a i b i) ≤ √(∑_{i ∈ s} a i)`. -/
theorem sum_sqrt_mul_le_sqrt_left
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hb_sum : ∑ i ∈ s, b i ≤ 1) :
    (∑ i ∈ s, Real.sqrt (a i * b i)) ≤ Real.sqrt (∑ i ∈ s, a i) := by
  have hcs := sum_sqrt_mul_le_sqrt_sum_mul_sqrt_sum s a b ha hb
  have hsqrta : 0 ≤ Real.sqrt (∑ i ∈ s, a i) := Real.sqrt_nonneg _
  have hsqrtb_le_one : Real.sqrt (∑ i ∈ s, b i) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hb_sum
  nlinarith

/-- Symmetric form of `sum_sqrt_mul_le_sqrt_left`. -/
theorem sum_sqrt_mul_le_sqrt_right
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (ha_sum : ∑ i ∈ s, a i ≤ 1) :
    (∑ i ∈ s, Real.sqrt (a i * b i)) ≤ Real.sqrt (∑ i ∈ s, b i) := by
  simpa [mul_comm] using
    sum_sqrt_mul_le_sqrt_left s b a hb ha ha_sum

omit [DecidableEq A] in
/-- Hellinger overlap is nonnegative. -/
theorem hellingerOverlap_nonneg (μ ν : A → ℝ) :
    0 ≤ hellingerOverlap μ ν := by
  unfold hellingerOverlap
  exact Finset.sum_nonneg fun a _ => Real.sqrt_nonneg _

omit [DecidableEq A] in
/-- Hellinger overlap is bounded by the square roots of total masses. -/
theorem hellingerOverlap_le_sqrt_sums
    (μ ν : A → ℝ) (hμ_nonneg : ∀ a, 0 ≤ μ a) (hν_nonneg : ∀ a, 0 ≤ ν a) :
    hellingerOverlap μ ν ≤
      Real.sqrt (∑ a : A, μ a) * Real.sqrt (∑ a : A, ν a) := by
  simpa [hellingerOverlap] using
    sum_sqrt_mul_le_sqrt_sum_mul_sqrt_sum (Finset.univ : Finset A) μ ν
      (fun a _ => hμ_nonneg a) (fun a _ => hν_nonneg a)

omit [DecidableEq A] in
/-- Hellinger overlap is at most one for subprobability masses. -/
theorem hellingerOverlap_le_one
    (μ ν : A → ℝ) (hμ_nonneg : ∀ a, 0 ≤ μ a) (hν_nonneg : ∀ a, 0 ≤ ν a)
    (hμ_sum : ∑ a : A, μ a ≤ 1) (hν_sum : ∑ a : A, ν a ≤ 1) :
    hellingerOverlap μ ν ≤ 1 := by
  have h := hellingerOverlap_le_sqrt_sums μ ν hμ_nonneg hν_nonneg
  have hμsqrt : Real.sqrt (∑ a : A, μ a) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hμ_sum
  have hνsqrt : Real.sqrt (∑ a : A, ν a) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hν_sum
  have hμsqrt_nonneg : 0 ≤ Real.sqrt (∑ a : A, μ a) := Real.sqrt_nonneg _
  nlinarith

/--
If the two threshold lists at level `t` are disjoint, the Hellinger overlap is at most the sum
of the square roots of the two tail masses.
-/
theorem hellingerOverlap_le_tail_sqrts_of_not_thresholdOverlap
    (μ ν : A → ℝ) (t : ℝ)
    (hμ_nonneg : ∀ a, 0 ≤ μ a) (hν_nonneg : ∀ a, 0 ≤ ν a)
    (hμ_sum : ∑ a : A, μ a ≤ 1) (hν_sum : ∑ a : A, ν a ≤ 1)
    (hno : ¬ thresholdOverlap μ ν t) :
    hellingerOverlap μ ν ≤
      Real.sqrt (thresholdTailMass μ t) + Real.sqrt (thresholdTailMass ν t) := by
  classical
  set S := thresholdList μ t with hS
  set Tν := Finset.univ \ thresholdList ν t with hTν
  set Scomp := Finset.univ \ S with hScomp
  have hSsub : S ⊆ Finset.univ := fun _ _ => Finset.mem_univ _
  have hsplit :
      hellingerOverlap μ ν =
        (∑ a ∈ S, Real.sqrt (μ a * ν a))
          + ∑ a ∈ Scomp, Real.sqrt (μ a * ν a) := by
    subst Scomp
    unfold hellingerOverlap
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    congr 1
    rw [Finset.union_sdiff_of_subset hSsub]
  have hS_sub_Tν : S ⊆ Tν := by
    intro a ha
    rw [hTν, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hν
    exact hno ⟨a, by simpa [hS] using ha, hν⟩
  have hν_S_le_tail : ∑ a ∈ S, ν a ≤ thresholdTailMass ν t := by
    unfold thresholdTailMass
    rw [← hTν]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub_Tν
      (fun a _ _ => hν_nonneg a)
  have hμ_S_le_one : ∑ a ∈ S, μ a ≤ 1 := by
    have hle : ∑ a ∈ S, μ a ≤ ∑ a : A, μ a :=
      Finset.sum_le_univ_sum_of_nonneg hμ_nonneg
    exact le_trans hle hμ_sum
  have hheavy :
      ∑ a ∈ S, Real.sqrt (μ a * ν a) ≤ Real.sqrt (thresholdTailMass ν t) := by
    have hright := sum_sqrt_mul_le_sqrt_right S μ ν
      (fun a _ => hμ_nonneg a) (fun a _ => hν_nonneg a) hμ_S_le_one
    have hsqrt_mono : Real.sqrt (∑ a ∈ S, ν a) ≤ Real.sqrt (thresholdTailMass ν t) :=
      Real.sqrt_le_sqrt hν_S_le_tail
    exact le_trans hright hsqrt_mono
  have hν_Scomp_le_one : ∑ a ∈ Scomp, ν a ≤ 1 := by
    have hle : ∑ a ∈ Scomp, ν a ≤ ∑ a : A, ν a :=
      Finset.sum_le_univ_sum_of_nonneg hν_nonneg
    exact le_trans hle hν_sum
  have hlight :
      ∑ a ∈ Scomp, Real.sqrt (μ a * ν a) ≤ Real.sqrt (thresholdTailMass μ t) := by
    have hleft := sum_sqrt_mul_le_sqrt_left Scomp μ ν
      (fun a _ => hμ_nonneg a) (fun a _ => hν_nonneg a) hν_Scomp_le_one
    have htail_eq : ∑ a ∈ Scomp, μ a = thresholdTailMass μ t := by
      unfold thresholdTailMass
      rw [hScomp, hS]
    rw [← htail_eq]
    exact hleft
  rw [hsplit]
  linarith

/--
For nonnegative `μ`, `ν` of total mass at most one, the Hellinger overlap is at most the
threshold-overlap indicator plus `√(thresholdTailMass μ t) + √(thresholdTailMass ν t)`.
-/
theorem hellingerOverlap_le_indicator_add_tail_sqrts
    (μ ν : A → ℝ) (t : ℝ)
    (hμ_nonneg : ∀ a, 0 ≤ μ a) (hν_nonneg : ∀ a, 0 ≤ ν a)
    (hμ_sum : ∑ a : A, μ a ≤ 1) (hν_sum : ∑ a : A, ν a ≤ 1) :
    hellingerOverlap μ ν ≤ thresholdOverlapIndicator μ ν t
      + Real.sqrt (thresholdTailMass μ t) + Real.sqrt (thresholdTailMass ν t) := by
  classical
  unfold thresholdOverlapIndicator
  by_cases hover : thresholdOverlap μ ν t
  · rw [ite_eq_left hover]
    have hH := hellingerOverlap_le_one μ ν hμ_nonneg hν_nonneg hμ_sum hν_sum
    have htailμ : 0 ≤ Real.sqrt (thresholdTailMass μ t) := Real.sqrt_nonneg _
    have htailν : 0 ≤ Real.sqrt (thresholdTailMass ν t) := Real.sqrt_nonneg _
    linarith
  · rw [ite_eq_right hover]
    have hH := hellingerOverlap_le_tail_sqrts_of_not_thresholdOverlap μ ν t
      hμ_nonneg hν_nonneg hμ_sum hν_sum hover
    linarith

/-- If both threshold tails are at most `β`, the overlap is bounded by the
threshold-overlap indicator plus `2 * sqrt β`. -/
theorem hellingerOverlap_le_indicator_add_two_sqrt
    (μ ν : A → ℝ) (t β : ℝ)
    (hμ_nonneg : ∀ a, 0 ≤ μ a) (hν_nonneg : ∀ a, 0 ≤ ν a)
    (hμ_sum : ∑ a : A, μ a ≤ 1) (hν_sum : ∑ a : A, ν a ≤ 1)
    (hμ_tail : thresholdTailMass μ t ≤ β) (hν_tail : thresholdTailMass ν t ≤ β) :
    hellingerOverlap μ ν ≤ thresholdOverlapIndicator μ ν t + 2 * Real.sqrt β := by
  have h := hellingerOverlap_le_indicator_add_tail_sqrts μ ν t
    hμ_nonneg hν_nonneg hμ_sum hν_sum
  have hμsqrt : Real.sqrt (thresholdTailMass μ t) ≤ Real.sqrt β :=
    Real.sqrt_le_sqrt hμ_tail
  have hνsqrt : Real.sqrt (thresholdTailMass ν t) ≤ Real.sqrt β :=
    Real.sqrt_le_sqrt hν_tail
  linarith

omit [DecidableEq A] in
/-- Combination of a value bound `value ≤ τ + (1 - τ) H(μ, ν)` (with `τ ≤ 1`) and a bound
`H(μ, ν) ≤ thresholdOverlapIndicator μ ν t + 2√β`: then
`value ≤ τ + (1 - τ) (thresholdOverlapIndicator μ ν t + 2√β)`. -/
theorem value_le_thresholdOverlap_of_hellinger
    {value τ : ℝ} (μ ν : A → ℝ) (t β : ℝ)
    (hτ : τ ≤ 1)
    (hvalue : value ≤ τ + (1 - τ) * hellingerOverlap μ ν)
    (hH : hellingerOverlap μ ν ≤ thresholdOverlapIndicator μ ν t + 2 * Real.sqrt β) :
    value ≤ τ + (1 - τ) * (thresholdOverlapIndicator μ ν t + 2 * Real.sqrt β) := by
  have hcoef : 0 ≤ 1 - τ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hH hcoef
  linarith

end Hellinger
end Probability

end
