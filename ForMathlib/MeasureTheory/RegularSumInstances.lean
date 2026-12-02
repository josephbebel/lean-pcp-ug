import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Algebra.Order.AddGroupWithTop

/-!
# Regularity instances for sums of measures

The properties `OuterRegular`, `IsFiniteMeasureOnCompacts` and `Regular` are preserved under
addition of measures. This applies for example to the total variation `μ⁺ + μ⁻` of a signed
measure. Outer regularity intersects open approximations for the two summands; inner regularity
(`innerRegularWRT_add_of_innerRegularWRT`) takes the union of inner approximations.
-/

open scoped ENNReal

noncomputable section

namespace MeasureTheory

namespace Measure

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α]

lemma add_apply_le_add_apply_of_inter (μ ν : Measure α) (s t : Set α) :
    (μ + ν) (s ∩ t) ≤ μ s + ν t := by
  have hμ : μ (s ∩ t) ≤ μ s := measure_mono Set.inter_subset_left
  have hν : ν (s ∩ t) ≤ ν t := measure_mono Set.inter_subset_right
  simpa [Measure.add_apply] using add_le_add hμ hν

instance instOuterRegular_add (μ ν : Measure α) [OuterRegular μ] [OuterRegular ν] :
    OuterRegular (μ + ν) where
  outerRegular := by
    classical
    intro A hA r hr
    -- Work with a finite bound `r0`: if `r = ∞` replace it by `(μ+ν)A + 1`.
    let r0 : ℝ≥0∞ := if r = ⊤ then (μ + ν) A + 1 else r
    have hr0 : (μ + ν) A < r0 := by
      by_cases hrTop : r = ⊤
      · subst hrTop
        have hfin : (μ + ν) A ≠ ⊤ := hr.ne
        simpa [r0, hfin] using ENNReal.lt_add_right hfin (by simp)
      · simpa [r0, hrTop] using hr
    have hμνA : μ A + ν A < r0 := by simpa [Measure.add_apply] using hr0
    rcases ENNReal.exists_add_lt_of_add_lt hμνA with ⟨r1, hr1, r2, hr2, hsum⟩
    rcases OuterRegular.outerRegular (μ := μ) hA r1 hr1 with ⟨U1, hAU1, hU1o, hμU1⟩
    rcases OuterRegular.outerRegular (μ := ν) hA r2 hr2 with ⟨U2, hAU2, hU2o, hνU2⟩
    refine ⟨U1 ∩ U2, Set.subset_inter hAU1 hAU2, hU1o.inter hU2o, ?_⟩
    have hle : (μ + ν) (U1 ∩ U2) ≤ μ U1 + ν U2 :=
      add_apply_le_add_apply_of_inter (μ := μ) (ν := ν) U1 U2
    have hlt : μ U1 + ν U2 < r1 + r2 := ENNReal.add_lt_add hμU1 hνU2
    have hlt0 : (μ + ν) (U1 ∩ U2) < r0 := lt_of_le_of_lt hle (hlt.trans hsum)
    by_cases hrTop : r = ⊤
    · subst hrTop
      exact lt_of_lt_of_le hlt0 le_top
    · simpa [r0, hrTop] using hlt0

instance instIsFiniteMeasureOnCompacts_add (μ ν : Measure α)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] :
    IsFiniteMeasureOnCompacts (μ + ν) where
  lt_top_of_isCompact := by
    intro K hK
    have hμ : μ K < ⊤ := IsFiniteMeasureOnCompacts.lt_top_of_isCompact (μ := μ) hK
    have hν : ν K < ⊤ := IsFiniteMeasureOnCompacts.lt_top_of_isCompact (μ := ν) hK
    simpa [Measure.add_apply] using (ENNReal.add_lt_top.2 ⟨hμ, hν⟩)

/-- If `μ` and `ν` are inner regular for the pair of set classes `(p, q)` and `p` is closed under
binary unions, then `μ + ν` is inner regular for `(p, q)`. -/
theorem innerRegularWRT_add_of_innerRegularWRT
    {p q : Set α → Prop} {μ ν : Measure α}
    (hμ : μ.InnerRegularWRT p q) (hν : ν.InnerRegularWRT p q)
    (hp_union : ∀ s t, p s → p t → p (s ∪ t)) :
    (μ + ν).InnerRegularWRT p q := by
  intro U hU r hr
  have hr' : r < μ U + ν U := by
    simpa [Measure.add_apply] using hr
  rcases eq_or_ne (μ U) 0 with hμ0 | hμ0
  · have hrν : r < ν U := by simpa [hμ0, zero_add] using hr'
    rcases hν hU r hrν with ⟨K, hKU, hKp, hK⟩
    refine ⟨K, hKU, hKp, ?_⟩
    -- `r < ν K ≤ (μ+ν)K`
    have : ν K ≤ (μ + ν) K := by simp [Measure.add_apply]
    exact lt_of_lt_of_le hK this
  rcases eq_or_ne (ν U) 0 with hν0 | hν0
  · have hrμ : r < μ U := by simpa [hν0, add_zero] using hr'
    rcases hμ hU r hrμ with ⟨K, hKU, hKp, hK⟩
    refine ⟨K, hKU, hKp, ?_⟩
    have : μ K ≤ (μ + ν) K := by simp [Measure.add_apply]
    exact lt_of_lt_of_le hK this
  rcases ENNReal.exists_lt_add_of_lt_add hr' hμ0 hν0 with ⟨r1, hr1, r2, hr2, hlt⟩
  rcases hμ hU r1 hr1 with ⟨K1, hK1U, hK1p, hK1⟩
  rcases hν hU r2 hr2 with ⟨K2, hK2U, hK2p, hK2⟩
  refine ⟨K1 ∪ K2, Set.union_subset hK1U hK2U, hp_union _ _ hK1p hK2p, ?_⟩
  have hμmono : μ K1 ≤ μ (K1 ∪ K2) := measure_mono Set.subset_union_left
  have hνmono : ν K2 ≤ ν (K1 ∪ K2) := measure_mono Set.subset_union_right
  calc
    r < r1 + r2 := hlt
    _ < μ K1 + ν K2 := ENNReal.add_lt_add hK1 hK2
    _ ≤ μ (K1 ∪ K2) + ν (K1 ∪ K2) := add_le_add hμmono hνmono
    _ = (μ + ν) (K1 ∪ K2) := by simp [Measure.add_apply]

instance instRegular_add (μ ν : Measure α) [Regular μ] [Regular ν] :
    Regular (μ + ν) where
  __ := instIsFiniteMeasureOnCompacts_add (μ := μ) (ν := ν)
  __ := instOuterRegular_add (μ := μ) (ν := ν)
  innerRegular := by
    -- Use inner-regularity on open sets, with compact sets and union closure.
    have hμ : μ.InnerRegularWRT IsCompact IsOpen := Regular.innerRegular (μ := μ)
    have hν : ν.InnerRegularWRT IsCompact IsOpen := Regular.innerRegular (μ := ν)
    have hp_union : ∀ (s t : Set α), IsCompact s → IsCompact t → IsCompact (s ∪ t) := by
      intro s t hs ht
      simpa using (hs.union ht)
    exact innerRegularWRT_add_of_innerRegularWRT (μ := μ) (ν := ν) hμ hν hp_union

end Measure

end MeasureTheory
