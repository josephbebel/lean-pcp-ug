import PCP.RazSafra.ThreeFlat.Bootstrap
import PCP.RazSafra.KFlat.Chart
import Grassmann.Affine.Flat.QuotientCounts

/-!
# Constant-multiplicity `k`-flat decomposition of the RS97 pair sampler

The general-dimension case of the Raz–Safra (RS97) analysis inducts over hyperplane slices, and
for this it decomposes the RS97 sampler of line-intersecting plane pairs through affine
`k`-flats, `3 ≤ k`. Unlike the case `k = 3`, a sampled pair lies in many `k`-flats; the
decomposition works because the number of containing `k`-flats is the same for every sampled
pair:

* a `k`-flat contains a line-intersecting pair iff it contains the unique
  three-flat the pair spans (`containsPlane_pair_iff_contains_span`);
* the number of `k`-flats containing a fixed three-flat is independent of
  the three-flat (`CarrierAffFlat.card_containing_eq_card_containing`).

The main result, `conditionalLinePairEventProb_eq_avg_containedPairEventProb`, writes the
probability of any pair event on the global sampler as the average over `k`-flats of its
probability on the sampler inside the flat.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Grassmann.Affine

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d k : ℕ}

namespace RS97KFlat

/--
A `k`-flat containing both members of a line-intersecting pair contains the
three-flat spanned by the pair.
-/
theorem contains_span_of_containsPlane_pair
    {H : RS97KFlat F d k} {P Q : RS97PlaneSet F d} {ℓ : AffLine F d}
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ)
    (hHP : ContainsPlane H P) (hHQ : ContainsPlane H Q) :
    CarrierAffFlat.Contains
      (RS97ThreeFlat.spanOfPlaneSetLineIntersection P Q ℓ hline) H := by
  intro x hx
  have hsub : x - (P.chart : AffPlane F d).base ∈
      (P.chart : AffPlane F d).dirSpan ⊔ (Q.chart : AffPlane F d).dirSpan := by
    have hxquot :
        Submodule.Quotient.mk
            (p := (P.chart : AffPlane F d).dirSpan ⊔ (Q.chart : AffPlane F d).dirSpan) x =
          Submodule.Quotient.mk
            (p := (P.chart : AffPlane F d).dirSpan ⊔ (Q.chart : AffPlane F d).dirSpan)
            (P.chart : AffPlane F d).base := hx
    exact (Submodule.Quotient.eq
      (p := (P.chart : AffPlane F d).dirSpan ⊔ (Q.chart : AffPlane F d).dirSpan)).mp hxquot
  have hsup :
      (P.chart : AffPlane F d).dirSpan ⊔ (Q.chart : AffPlane F d).dirSpan ≤
        H.dir.carrier :=
    sup_le (chart_dirSpan_le_kFlat_of_containsPlane hHP)
      (chart_dirSpan_le_kFlat_of_containsPlane hHQ)
  have hbase : (P.chart : AffPlane F d).base ∈ H.carrier :=
    chart_base_mem_kFlat hHP
  have hmem :=
    CarrierAffFlat.add_dir_mem_carrier hbase (hsup hsub)
  have hpoint : (P.chart : AffPlane F d).base +
      (x - (P.chart : AffPlane F d).base) = x := by
    ext i
    simp [Pi.add_apply, Pi.sub_apply]
  rwa [hpoint] at hmem

/--
Conversely, a `k`-flat containing the spanned three-flat contains both
members of the pair.
-/
theorem containsPlane_pair_of_contains_span
    {H : RS97KFlat F d k} {P Q : RS97PlaneSet F d} {ℓ : AffLine F d}
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ)
    (hcontains : CarrierAffFlat.Contains
      (RS97ThreeFlat.spanOfPlaneSetLineIntersection P Q ℓ hline) H) :
    ContainsPlane H P ∧ ContainsPlane H Q := by
  constructor
  · intro x hx
    exact hcontains
      (RS97ThreeFlat.containsPlane_left_spanOfPlaneSetLineIntersection P Q ℓ hline x hx)
  · intro x hx
    exact hcontains
      (RS97ThreeFlat.containsPlane_right_spanOfPlaneSetLineIntersection P Q ℓ hline x hx)

/--
A `k`-flat contains a line-intersecting pair iff it contains the three-flat
the pair spans.
-/
theorem containsPlane_pair_iff_contains_span
    {H : RS97KFlat F d k} {P Q : RS97PlaneSet F d} {ℓ : AffLine F d}
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ) :
    (ContainsPlane H P ∧ ContainsPlane H Q) ↔
      CarrierAffFlat.Contains
        (RS97ThreeFlat.spanOfPlaneSetLineIntersection P Q ℓ hline) H := by
  constructor
  · intro h
    exact contains_span_of_containsPlane_pair hline h.1 h.2
  · exact containsPlane_pair_of_contains_span hline

/-- The `k`-flats containing both members of a sampled pair. -/
def ContainingPair (g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d) (k : ℕ) : Type _ :=
  {H : RS97KFlat F d k // ContainsPlane H g.1.1 ∧ ContainsPlane H g.1.2}

instance (g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d) :
    Fintype (ContainingPair (F := F) g k) := by
  classical
  unfold ContainingPair
  infer_instance

/-- The `k`-flats containing a sampled pair are the `k`-flats containing its
spanned three-flat. -/
noncomputable def containingPairEquivContaining
    (g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d) (k : ℕ) :
    ContainingPair (F := F) g k ≃
      CarrierAffFlat.Containing
        (RS97ThreeFlat.spanOfPlaneSetLineIntersection g.1.1 g.1.2
          (Classical.choose g.2) (Classical.choose_spec g.2)) k where
  toFun H := ⟨H.1,
    contains_span_of_containsPlane_pair (Classical.choose_spec g.2) H.2.1 H.2.2⟩
  invFun H := ⟨H.1,
    containsPlane_pair_of_contains_span (Classical.choose_spec g.2) H.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/--
**Constant pair multiplicity.**  The number of `k`-flats containing a sampled
line-intersecting pair is the same for all sampled pairs.
-/
theorem card_containingPair_eq_card_containingPair
    (hk : 3 ≤ k)
    (g g' : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d) :
    Fintype.card (ContainingPair (F := F) g k) =
      Fintype.card (ContainingPair (F := F) g' k) := by
  classical
  rw [Fintype.card_congr (containingPairEquivContaining g k),
    Fintype.card_congr (containingPairEquivContaining g' k)]
  exact CarrierAffFlat.card_containing_eq_card_containing hk _ _

/--
For every `k`-flat, its contained coordinate sampled-pair space is the
`F^k` RS97 line-intersection sampled-pair space.  (`k`-flat version of
`containedCoordinateLinePairEquivGlobalLinePairDim3`.)
-/
noncomputable def containedCoordinateLinePairEquivGlobalLinePair
    (U : RS97KFlat F d k) :
    {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq} ≃
      RS97ThreeFlat.GlobalLineIntersectingPlanePair F k where
  toFun pq := ⟨(containedLocalPlane U pq.1.1, containedLocalPlane U pq.1.2), pq.2⟩
  invFun g :=
    ⟨(⟨pushforwardPlaneSet U g.1.1, containsPlane_pushforwardPlaneSet U g.1.1⟩,
      ⟨pushforwardPlaneSet U g.1.2, containsPlane_pushforwardPlaneSet U g.1.2⟩),
      by
        simpa [containedCoordinatePairSpace, containedLocalPlane,
          localPlaneSet_pushforwardPlaneSet] using g.2⟩
  left_inv pq := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      simpa [containedLocalPlane] using
        pushforwardPlaneSet_localPlaneSet U pq.1.1.1 pq.1.1.2
    · apply Subtype.ext
      simpa [containedLocalPlane] using
        pushforwardPlaneSet_localPlaneSet U pq.1.2.1 pq.1.2.2
  right_inv g := by
    apply Subtype.ext
    apply Prod.ext
    · simpa [containedLocalPlane] using localPlaneSet_pushforwardPlaneSet U g.1.1
    · simpa [containedLocalPlane] using localPlaneSet_pushforwardPlaneSet U g.1.2

/-- Each `k`-flat fiber of the sampled-pair incidence has the `F^k` sampler
cardinality. -/
theorem card_containedCoordinateLinePair_eq_globalLinePair
    (U : RS97KFlat F d k) :
    Fintype.card {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq} =
      Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k) :=
  Fintype.card_congr (containedCoordinateLinePairEquivGlobalLinePair U)

/--
**Sampled-pair incidence, fibered both ways.**  The pairs `(H, sampled pair
contained in H)` are simultaneously fibered over `k`-flats (with `F^k`
sampler fibers) and over global sampled pairs (with constant-multiplicity
containing-flat fibers).
-/
noncomputable def kFlatPairIncidenceEquiv (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (d k : ℕ) :
    (Σ H : RS97KFlat F d k,
        {pq : ContainedPlanePair H // containedCoordinatePairSpace H pq}) ≃
      (Σ g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d,
        ContainingPair (F := F) g k) where
  toFun s :=
    ⟨⟨(s.2.1.1.1, s.2.1.2.1),
        (containedCoordinatePairSpace_iff_ambient_intersectByLine
          s.1 s.2.1.1 s.2.1.2).mp s.2.2⟩,
      ⟨s.1, s.2.1.1.2, s.2.1.2.2⟩⟩
  invFun s :=
    ⟨s.2.1,
      ⟨(⟨s.1.1.1, s.2.2.1⟩, ⟨s.1.1.2, s.2.2.2⟩),
        (containedCoordinatePairSpace_iff_ambient_intersectByLine
          s.2.1 ⟨s.1.1.1, s.2.2.1⟩ ⟨s.1.1.2, s.2.2.2⟩).mpr s.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/--
**Constant-multiplicity double counting.**  Summed over all `k`-flats, the
contained sampled-pair counts equal the containing-flat multiplicity times
the global sampled-pair count.
-/
theorem card_kFlat_mul_card_sampler_eq_multiplicity_mul_card_global
    (hk : 3 ≤ k) (g₀ : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d) :
    (Fintype.card (RS97KFlat F d k)) *
        Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k) =
      Fintype.card (ContainingPair (F := F) g₀ k) *
        Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F d) := by
  classical
  have hsigma :=
    Fintype.card_congr (kFlatPairIncidenceEquiv F d k)
  rw [Fintype.card_sigma, Fintype.card_sigma] at hsigma
  calc
    (Fintype.card (RS97KFlat F d k)) *
        Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k) =
        ∑ H : RS97KFlat F d k,
          Fintype.card
            {pq : ContainedPlanePair H // containedCoordinatePairSpace H pq} := by
          rw [Finset.sum_congr rfl
            (fun H _ => card_containedCoordinateLinePair_eq_globalLinePair H)]
          simp [Finset.sum_const, Finset.card_univ, mul_comm]
    _ = ∑ g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d,
          Fintype.card (ContainingPair (F := F) g k) := hsigma
    _ = Fintype.card (ContainingPair (F := F) g₀ k) *
          Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F d) := by
          rw [Finset.sum_congr rfl
            (fun g _ => card_containingPair_eq_card_containingPair hk g g₀)]
          simp [Finset.sum_const, Finset.card_univ, mul_comm]

/-! ### Pair events: from the global sampler to `k`-flat samplers -/

/-- Conditional probability of an ambient pair event on the contained
`k`-flat sampler. -/
def containedPairEventProb (U : RS97KFlat F d k)
    (E : RS97PlaneSet F d × RS97PlaneSet F d → Prop) : ℝ :=
  conditionalEventProb (containedCoordinatePairSpace U)
    (fun pq : ContainedPlanePair U => E (pq.1.1, pq.2.1))

/-- Event numerator of the contained `k`-flat sampler. -/
def containedEventNumerator (U : RS97KFlat F d k)
    (E : RS97PlaneSet F d × RS97PlaneSet F d → Prop) : ℝ :=
  ∑ pq : {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq},
    Probability.propIndicator (E (pq.1.1.1, pq.1.2.1))

/-- The contained pair event probability is its event count over the constant
`F^k` sampler size. -/
theorem containedPairEventProb_eq_numerator_div_sampler
    [Nonempty (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k)]
    (U : RS97KFlat F d k)
    (E : RS97PlaneSet F d × RS97PlaneSet F d → Prop) :
    containedPairEventProb U E =
      containedEventNumerator U E /
        (Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k) : ℝ) := by
  classical
  unfold containedPairEventProb
  rw [show conditionalEventProb (containedCoordinatePairSpace U)
      (fun pq : ContainedPlanePair U => E (pq.1.1, pq.2.1)) =
      Probability.eventProb
        (fun pq : {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq} =>
          E (pq.1.1.1, pq.1.2.1)) from
    (RS97ThreeFlat.eventProb_subtype_eq_conditionalEventProb_noNonempty
      (space := containedCoordinatePairSpace U)
      (event := fun pq : ContainedPlanePair U => E (pq.1.1, pq.2.1))).symm]
  unfold Probability.eventProb Probability.avg containedEventNumerator
  rw [card_containedCoordinateLinePair_eq_globalLinePair]
  congr 1

/--
Summed over all `k`-flats, the contained event numerators equal the
containing-flat multiplicity times the global event numerator.
-/
theorem sum_containedEventNumerator_eq_multiplicity_mul
    (hk : 3 ≤ k) (g₀ : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d)
    (E : RS97PlaneSet F d × RS97PlaneSet F d → Prop) :
    (∑ H : RS97KFlat F d k, containedEventNumerator H E) =
      (Fintype.card (ContainingPair (F := F) g₀ k) : ℝ) *
        ∑ g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d,
          Probability.propIndicator (E g.1) := by
  classical
  have hsigma_left :
      (∑ s : (Σ H : RS97KFlat F d k,
          {pq : ContainedPlanePair H // containedCoordinatePairSpace H pq}),
        Probability.propIndicator (E (s.2.1.1.1, s.2.1.2.1))) =
      ∑ H : RS97KFlat F d k, containedEventNumerator H E := by
    rw [Fintype.sum_sigma]
    rfl
  have hsigma_right :
      (∑ t : (Σ g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d,
          ContainingPair (F := F) g k),
        Probability.propIndicator (E t.1.1)) =
      ∑ g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d,
        (Fintype.card (ContainingPair (F := F) g k) : ℝ) *
          Probability.propIndicator (E g.1) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl ?_
    intro g _hg
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    (∑ H : RS97KFlat F d k, containedEventNumerator H E) =
        ∑ s : (Σ H : RS97KFlat F d k,
            {pq : ContainedPlanePair H // containedCoordinatePairSpace H pq}),
          Probability.propIndicator (E (s.2.1.1.1, s.2.1.2.1)) := hsigma_left.symm
    _ = ∑ t : (Σ g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d,
            ContainingPair (F := F) g k),
          Probability.propIndicator (E t.1.1) :=
        Equiv.sum_comp (kFlatPairIncidenceEquiv F d k)
          (fun t => Probability.propIndicator (E t.1.1))
    _ = ∑ g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d,
          (Fintype.card (ContainingPair (F := F) g k) : ℝ) *
            Probability.propIndicator (E g.1) := hsigma_right
    _ = ∑ g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d,
          (Fintype.card (ContainingPair (F := F) g₀ k) : ℝ) *
            Probability.propIndicator (E g.1) := by
          refine Finset.sum_congr rfl ?_
          intro g _hg
          rw [card_containingPair_eq_card_containingPair hk g g₀]
    _ = (Fintype.card (ContainingPair (F := F) g₀ k) : ℝ) *
          ∑ g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d,
            Probability.propIndicator (E g.1) := by
          rw [Finset.mul_sum]

/--
**Event-generic `k`-flat sampler decomposition.**

The conditional probability of any pair event on the RS97
line-intersection sampler is the uniform average over affine `k`-flats of
its conditional probability on the contained `k`-flat samplers.
-/
theorem conditionalLinePairEventProb_eq_avg_containedPairEventProb
    (hk : 3 ≤ k)
    [Nonempty (RS97KFlat F d k)]
    [Nonempty (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k)]
    [Nonempty (RS97ThreeFlat.GlobalLineIntersectingPlanePair F d)]
    (E : RS97PlaneSet F d × RS97PlaneSet F d → Prop) :
    conditionalEventProb
      (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
        (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
      E =
      Probability.avg (fun H : RS97KFlat F d k => containedPairEventProb H E) := by
  classical
  obtain ⟨g₀⟩ :=
    (inferInstance : Nonempty (RS97ThreeFlat.GlobalLineIntersectingPlanePair F d))
  have hcH_pos :
      (0 : ℝ) < (Fintype.card (RS97KFlat F d k) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hck_pos :
      (0 : ℝ) <
        (Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hcg_pos :
      (0 : ℝ) <
        (Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F d) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hcount :
      (Fintype.card (RS97KFlat F d k) : ℝ) *
          (Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k) : ℝ) =
        (Fintype.card (ContainingPair (F := F) g₀ k) : ℝ) *
          (Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F d) : ℝ) := by
    exact_mod_cast
      card_kFlat_mul_card_sampler_eq_multiplicity_mul_card_global hk g₀
  have hN_pos :
      (0 : ℝ) < (Fintype.card (ContainingPair (F := F) g₀ k) : ℝ) := by
    by_contra hcon
    push Not at hcon
    have hN0 : (Fintype.card (ContainingPair (F := F) g₀ k) : ℝ) = 0 :=
      le_antisymm hcon (by positivity)
    rw [hN0, zero_mul] at hcount
    nlinarith
  have hglobal :
      conditionalEventProb
        (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
          (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
        E =
        (∑ g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d,
            Probability.propIndicator (E g.1)) /
          (Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F d) : ℝ) := by
    rw [show conditionalEventProb
        (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
          (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
        E =
        Probability.eventProb
          (fun g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d => E g.1) from
      (RS97ThreeFlat.eventProb_subtype_eq_conditionalEventProb_noNonempty
        (space := fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
          (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
        (event := E)).symm]
    unfold Probability.eventProb Probability.avg
    rfl
  have havg :
      Probability.avg (fun H : RS97KFlat F d k => containedPairEventProb H E) =
        ((Fintype.card (ContainingPair (F := F) g₀ k) : ℝ) *
            ∑ g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d,
              Probability.propIndicator (E g.1)) /
          ((Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k) : ℝ) *
            (Fintype.card (RS97KFlat F d k) : ℝ)) := by
    unfold Probability.avg
    have hsum :
        (∑ H : RS97KFlat F d k, containedPairEventProb H E) =
          ((Fintype.card (ContainingPair (F := F) g₀ k) : ℝ) *
              ∑ g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d,
                Probability.propIndicator (E g.1)) /
            (Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k) : ℝ) := by
      calc
        (∑ H : RS97KFlat F d k, containedPairEventProb H E) =
            ∑ H : RS97KFlat F d k,
              containedEventNumerator H E /
                (Fintype.card
                  (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k) : ℝ) := by
              refine Finset.sum_congr rfl ?_
              intro H _hH
              rw [containedPairEventProb_eq_numerator_div_sampler H E]
        _ = (∑ H : RS97KFlat F d k, containedEventNumerator H E) /
              (Fintype.card
                (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k) : ℝ) := by
              rw [Finset.sum_div]
        _ = ((Fintype.card (ContainingPair (F := F) g₀ k) : ℝ) *
              ∑ g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d,
                Probability.propIndicator (E g.1)) /
              (Fintype.card
                (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k) : ℝ) := by
              rw [sum_containedEventNumerator_eq_multiplicity_mul hk g₀ E]
    rw [hsum]
    rw [div_div]
  rw [hglobal, havg]
  rw [div_eq_div_iff (ne_of_gt hcg_pos) (by positivity)]
  linear_combination
    (∑ g : RS97ThreeFlat.GlobalLineIntersectingPlanePair F d,
      Probability.propIndicator (E g.1)) * hcount

end RS97KFlat

end

end
end PCP.RazSafra
