import Probability.Hellinger.Pushforward

/-!
# Sampled-cover inequalities for finite masses

Deterministic finite inequalities used to bound how often a randomly sampled list of candidates
fails to cover a point. Let `μ` and `ν` be masses on a finite set `C`, and let `miss c ∈ [0, 1]`
be the probability that a list sampled from `ν` misses `c`. If `miss c ≤ ζ` whenever
`s ≤ ν c`, then the `μ`-weighted miss mass `∑ c, μ c * miss c` is at most

`ζ + |C| * s + ∑ c, (μ c - ν c)⁺`,

and hence, for probability masses, at most

`ζ + |C| * s + sqrt (2 * (1 - H(μ,ν)))`,

where `H` is the Hellinger overlap `hellingerOverlap`.
-/

open scoped BigOperators

noncomputable section

namespace Probability
namespace Hellinger

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The `μ`-weighted miss mass `∑ c, μ c * miss c`. -/
def weightedMissMass (μ miss : C → ℝ) : ℝ :=
  ∑ c : C, μ c * miss c

/-- The `μ`-mass of the points `c` with `ν c < s` (the complement of `thresholdList ν s`). -/
def smallSetMass (μ ν : C → ℝ) (s : ℝ) : ℝ :=
  ∑ c ∈ (Finset.univ \ thresholdList ν s), μ c

omit [Fintype C] [DecidableEq C] in
/-- `x ≤ y + (x - y)⁺`. -/
theorem le_add_positivePart_sub (x y : ℝ) :
    x ≤ y + positivePart (x - y) := by
  unfold positivePart
  by_cases h : 0 ≤ x - y
  · rw [max_eq_left h]
    ring_nf
    exact le_rfl
  · have hle : x - y ≤ 0 := le_of_lt (not_le.mp h)
    rw [max_eq_right hle]
    linarith

omit [Fintype C] [DecidableEq C] in
/-- Positive part is nonnegative. -/
theorem positivePart_nonneg (x : ℝ) : 0 ≤ positivePart x := by
  unfold positivePart
  exact le_max_right _ _

omit [DecidableEq C] in
/-- On any finset, `μ`-mass is controlled by `ν`-mass plus global positive-part distance. -/
theorem sum_le_sum_add_positivePart
    (S : Finset C) (μ ν : C → ℝ) :
    ∑ c ∈ S, μ c ≤ ∑ c ∈ S, ν c + ∑ c : C, positivePart (μ c - ν c) := by
  classical
  have hpoint : ∀ c ∈ S, μ c ≤ ν c + positivePart (μ c - ν c) :=
    fun c _ => le_add_positivePart_sub (μ c) (ν c)
  have hsum : ∑ c ∈ S, μ c ≤ ∑ c ∈ S, (ν c + positivePart (μ c - ν c)) :=
    Finset.sum_le_sum hpoint
  have hpos_subset :
      ∑ c ∈ S, positivePart (μ c - ν c) ≤ ∑ c : C, positivePart (μ c - ν c) := by
    exact Finset.sum_le_univ_sum_of_nonneg fun c => positivePart_nonneg (μ c - ν c)
  rw [Finset.sum_add_distrib] at hsum
  linarith

/-- Small-set `μ`-mass is controlled by small-set `ν`-mass plus positive-part distance. -/
theorem smallSetMass_le_thresholdTailMass_add_positivePart
    (μ ν : C → ℝ) (s : ℝ) :
    smallSetMass μ ν s ≤
      thresholdTailMass ν s + ∑ c : C, positivePart (μ c - ν c) := by
  classical
  unfold smallSetMass thresholdTailMass
  exact sum_le_sum_add_positivePart (Finset.univ \ thresholdList ν s) μ ν

/--
If `0 ≤ μ`, `∑ μ ≤ 1`, `0 ≤ ζ`, `miss c ≤ ζ` on the set `{c | s ≤ ν c}` and `miss c ≤ 1` everywhere,
then the weighted miss mass is at most `ζ` plus the `μ`-mass of the set `{c | ν c < s}`.
-/
theorem weightedMissMass_le_zeta_add_smallSetMass
    (μ ν miss : C → ℝ) {s ζ : ℝ}
    (hμ_nonneg : ∀ c, 0 ≤ μ c)
    (hμ_sum : ∑ c : C, μ c ≤ 1)
    (hζ : 0 ≤ ζ)
    (hlarge : ∀ c, s ≤ ν c → miss c ≤ ζ)
    (hmiss_le_one : ∀ c, miss c ≤ 1) :
    weightedMissMass μ miss ≤ ζ + smallSetMass μ ν s := by
  classical
  set S := thresholdList ν s with hS
  set T := Finset.univ \ S with hT
  have hSsub : S ⊆ Finset.univ := fun _ _ => Finset.mem_univ _
  have hsplit :
      weightedMissMass μ miss =
        (∑ c ∈ S, μ c * miss c) + ∑ c ∈ T, μ c * miss c := by
    subst T
    unfold weightedMissMass
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    congr 1
    rw [Finset.union_sdiff_of_subset hSsub]
  have hlarge_sum : ∑ c ∈ S, μ c * miss c ≤ ζ := by
    have hpoint : ∀ c ∈ S, μ c * miss c ≤ μ c * ζ := by
      intro c hc
      have hc_large : s ≤ ν c := by
        simpa [hS] using (mem_thresholdList ν s c).1 hc
      exact mul_le_mul_of_nonneg_left (hlarge c hc_large) (hμ_nonneg c)
    have hsum : ∑ c ∈ S, μ c * miss c ≤ ∑ c ∈ S, μ c * ζ :=
      Finset.sum_le_sum hpoint
    have hμS : ∑ c ∈ S, μ c ≤ 1 := by
      have hle : ∑ c ∈ S, μ c ≤ ∑ c : C, μ c :=
        Finset.sum_le_univ_sum_of_nonneg hμ_nonneg
      exact le_trans hle hμ_sum
    have hzeta_sum : ∑ c ∈ S, μ c * ζ = (∑ c ∈ S, μ c) * ζ := by
      rw [Finset.sum_mul]
    rw [hzeta_sum] at hsum
    exact le_trans hsum (by nlinarith)
  have hsmall_sum : ∑ c ∈ T, μ c * miss c ≤ ∑ c ∈ T, μ c := by
    apply Finset.sum_le_sum
    intro c _
    calc
      μ c * miss c ≤ μ c * 1 :=
        mul_le_mul_of_nonneg_left (hmiss_le_one c) (hμ_nonneg c)
      _ = μ c := mul_one _
  rw [hsplit]
  unfold smallSetMass
  rw [← hT]
  linarith

/-- Under the hypotheses of `weightedMissMass_le_zeta_add_smallSetMass`, the weighted miss mass
is at most `ζ + thresholdTailMass ν s + ∑ c, (μ c - ν c)⁺`. -/
theorem weightedMissMass_le_zeta_add_tail_add_positivePart
    (μ ν miss : C → ℝ) {s ζ : ℝ}
    (hμ_nonneg : ∀ c, 0 ≤ μ c)
    (hμ_sum : ∑ c : C, μ c ≤ 1)
    (hζ : 0 ≤ ζ)
    (hlarge : ∀ c, s ≤ ν c → miss c ≤ ζ)
    (hmiss_le_one : ∀ c, miss c ≤ 1) :
    weightedMissMass μ miss ≤
      ζ + thresholdTailMass ν s + ∑ c : C, positivePart (μ c - ν c) := by
  have hsplit := weightedMissMass_le_zeta_add_smallSetMass μ ν miss
    hμ_nonneg hμ_sum hζ hlarge hmiss_le_one
  have hsmall := smallSetMass_le_thresholdTailMass_add_positivePart μ ν s
  linarith

/-- Under the hypotheses of `weightedMissMass_le_zeta_add_smallSetMass` and `0 ≤ s`, the
weighted miss mass is at most `ζ + |C| s + ∑ c, (μ c - ν c)⁺`. -/
theorem weightedMissMass_le_zeta_add_card_mul_add_positivePart
    (μ ν miss : C → ℝ) {s ζ : ℝ}
    (hs : 0 ≤ s)
    (hμ_nonneg : ∀ c, 0 ≤ μ c)
    (hμ_sum : ∑ c : C, μ c ≤ 1)
    (hζ : 0 ≤ ζ)
    (hlarge : ∀ c, s ≤ ν c → miss c ≤ ζ)
    (hmiss_le_one : ∀ c, miss c ≤ 1) :
    weightedMissMass μ miss ≤
      ζ + (Fintype.card C : ℝ) * s + ∑ c : C, positivePart (μ c - ν c) := by
  have h := weightedMissMass_le_zeta_add_tail_add_positivePart μ ν miss
    hμ_nonneg hμ_sum hζ hlarge hmiss_le_one
  have htail := thresholdTailMass_le_card_mul ν hs
  linarith

/--
Sampled-cover bound for probability masses: if `μ`, `ν` are probability masses on `C`,
`0 ≤ s`, `0 ≤ ζ`, `miss ≤ 1`, and `miss c ≤ ζ` whenever `s ≤ ν c`, then the weighted miss mass
is at most `ζ + |C| s + √(2 (1 - H(μ, ν)))`.
-/
theorem weightedMissMass_le_zeta_add_card_mul_add_sqrt_hellinger_deficit
    (μ ν miss : C → ℝ) {s ζ : ℝ}
    (hs : 0 ≤ s)
    (hμ_nonneg : ∀ c, 0 ≤ μ c)
    (hν_nonneg : ∀ c, 0 ≤ ν c)
    (hμ_sum : ∑ c : C, μ c = 1)
    (hν_sum : ∑ c : C, ν c = 1)
    (hζ : 0 ≤ ζ)
    (hlarge : ∀ c, s ≤ ν c → miss c ≤ ζ)
    (hmiss_le_one : ∀ c, miss c ≤ 1) :
    weightedMissMass μ miss ≤
      ζ + (Fintype.card C : ℝ) * s
        + Real.sqrt (2 * (1 - hellingerOverlap μ ν)) := by
  have h := weightedMissMass_le_zeta_add_card_mul_add_positivePart μ ν miss
    hs hμ_nonneg (le_of_eq hμ_sum) hζ hlarge hmiss_le_one
  have hpos := sum_positivePart_sub_le_sqrt_two_mul_one_sub_hellinger
    μ ν hμ_nonneg hν_nonneg hμ_sum hν_sum
  linarith

end Hellinger
end Probability

end
