import PCP.RazSafra.ThreeFlat.Bootstrap
import PCP.RazSafra.ThreeFlat.Lift

/-!
# Three-flat decomposition of the plane-pair sampler for arbitrary events

This file belongs to the formalization of Raz–Safra (RS97), "A Sub-Constant Error-Probability
Low-Degree Test, and a Sub-Constant Error-Probability PCP Characterization of NP".
`PCP.RazSafra.ThreeFlat.Bootstrap` decomposes the RS97 sampler of line-intersecting plane
pairs of `F^d` through random three-flats of `F^d`, for the acceptance event. Here the same
decomposition is proved for an arbitrary event on plane pairs (such as same-label,
impermissible or deletion events), together with

* the converse chart transport for acceptance: local acceptance of the recharted table on a
  three-flat implies acceptance of the original pair in `F^d`, so averaged slice same-label
  mass lower-bounds the acceptance probability;
* triangle localization: a plane that line-intersects both planes of a sampled pair lies in
  the three-flat they span, unless it contains their intersection line.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Grassmann.Affine

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}

namespace RS97ThreeFlat

/-- Conditional probability of an arbitrary ambient pair event on the
contained three-flat sampler. -/
def containedPairEventProb (U : RS97ThreeFlat F d)
    (E : RS97PlaneSet F d × RS97PlaneSet F d → Prop) : ℝ :=
  conditionalEventProb (containedCoordinatePairSpace U)
    (fun pq : ContainedPlanePair U => E (pq.1.1, pq.2.1))

/-- The number of pairs in the support of the contained three-flat sampler of `U` at which the
event `E` holds; the numerator of `containedPairEventProb U E`. -/
def containedEventNumerator (U : RS97ThreeFlat F d)
    (E : RS97PlaneSet F d × RS97PlaneSet F d → Prop) : ℝ :=
  ∑ pq : {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq},
    Probability.propIndicator (E (pq.1.1.1, pq.1.2.1))

/-- Counting form of the three-flat decomposition: the number of line-intersecting plane pairs
of `F^d` satisfying `E` is the sum, over three-flats `U`, of the number of pairs of planes
contained in `U` that satisfy `E` and intersect in a line. -/
theorem sum_globalLineIntersectingPlanePair_event_indicator_eq_sum_contained
    (E : RS97PlaneSet F d × RS97PlaneSet F d → Prop) :
    (∑ g : GlobalLineIntersectingPlanePair F d, Probability.propIndicator (E g.1)) =
      ∑ U : RS97ThreeFlat F d,
        ∑ pq : {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq},
          Probability.propIndicator (E (pq.1.1.1, pq.1.2.1)) := by
  classical
  rw [sum_globalLineIntersectingPlanePair_eq_sum_ambientContainedLinePair]
  apply Finset.sum_congr rfl
  intro U _hU
  let e := ambientContainedLinePairEquivContainedCoordinateLinePair (F := F) (d := d) U
  calc
    (∑ sU : AmbientContainedLinePair U,
        Probability.propIndicator
          (E (threeFlatAmbientContainedToGlobalLinePair ⟨U, sU⟩).1)) =
        ∑ pq : {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq},
          Probability.propIndicator
            (E (threeFlatAmbientContainedToGlobalLinePair ⟨U, e.symm pq⟩).1) := by
          rw [← Equiv.sum_comp e.symm
            (fun sU : AmbientContainedLinePair U =>
              Probability.propIndicator
                (E (threeFlatAmbientContainedToGlobalLinePair ⟨U, sU⟩).1))]
    _ = ∑ pq : {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq},
          Probability.propIndicator (E (pq.1.1.1, pq.1.2.1)) := by
          apply Finset.sum_congr rfl
          intro pq _hpq
          have hpq : e (e.symm pq) = pq := e.apply_symm_apply pq
          rw [← hpq]
          rfl

/-- The contained pair event probability as a uniform subtype average. -/
theorem containedPairEventProb_eq_eventProb (U : RS97ThreeFlat F d)
    (E : RS97PlaneSet F d × RS97PlaneSet F d → Prop) :
    containedPairEventProb U E =
      Probability.eventProb
        (fun pq : {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq} =>
          E (pq.1.1.1, pq.1.2.1)) := by
  classical
  unfold containedPairEventProb
  exact (eventProb_subtype_eq_conditionalEventProb_noNonempty
    (space := containedCoordinatePairSpace U)
    (event := fun pq : ContainedPlanePair U => E (pq.1.1, pq.2.1))).symm

/-- The contained pair event probability is its event count over the constant
`d = 3` fiber size. -/
theorem containedPairEventProb_eq_numerator_div_dim3Sampler
    [Nonempty (GlobalLineIntersectingPlanePair F 3)]
    (U : RS97ThreeFlat F d)
    (E : RS97PlaneSet F d × RS97PlaneSet F d → Prop) :
    containedPairEventProb U E =
      containedEventNumerator U E /
        (Fintype.card (GlobalLineIntersectingPlanePair F 3) : ℝ) := by
  classical
  rw [containedPairEventProb_eq_eventProb]
  unfold Probability.eventProb Probability.avg containedEventNumerator
  rw [card_containedCoordinateLinePair_eq_globalLinePairDim3]
  congr 1

/--
**Three-flat sampler decomposition for an arbitrary event.**

The conditional probability of any pair event on the RS97 line-intersection sampler of `F^d`
is the uniform average over three-flats `U` of its conditional probability on the sampler of
line-intersecting plane pairs contained in `U`.
-/
theorem conditionalLinePairEventProb_eq_avg_containedPairEventProb
    [Nonempty (RS97ThreeFlat F d)] [Nonempty (GlobalLineIntersectingPlanePair F 3)]
    (E : RS97PlaneSet F d × RS97PlaneSet F d → Prop) :
    conditionalEventProb
      (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
        (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
      E =
      Probability.avg (fun U : RS97ThreeFlat F d => containedPairEventProb U E) := by
  classical
  let cU : ℝ := Fintype.card (RS97ThreeFlat F d)
  let c3 : ℝ := Fintype.card (GlobalLineIntersectingPlanePair F 3)
  let localNum : RS97ThreeFlat F d → ℝ := fun U => containedEventNumerator U E
  have hcU_ne : cU ≠ 0 := by
    have hpos : 0 < Fintype.card (RS97ThreeFlat F d) :=
      Fintype.card_pos_iff.mpr inferInstance
    unfold cU
    exact_mod_cast (ne_of_gt hpos)
  have hc3_ne : c3 ≠ 0 := by
    have hpos : 0 < Fintype.card (GlobalLineIntersectingPlanePair F 3) :=
      Fintype.card_pos_iff.mpr inferInstance
    unfold c3
    exact_mod_cast (ne_of_gt hpos)
  have hglobal :
      conditionalEventProb
        (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
          (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
        E =
        (∑ U : RS97ThreeFlat F d, localNum U) / (cU * c3) := by
    rw [show conditionalEventProb
        (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
          (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
        E =
        Probability.eventProb
          (fun g : GlobalLineIntersectingPlanePair F d => E g.1) from
      (eventProb_subtype_eq_conditionalEventProb_noNonempty
        (space := fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
          (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
        (event := E)).symm]
    unfold Probability.eventProb Probability.avg localNum containedEventNumerator cU c3
    change
      (∑ g : GlobalLineIntersectingPlanePair F d, Probability.propIndicator (E g.1)) /
          (Fintype.card (GlobalLineIntersectingPlanePair F d) : ℝ) =
        (∑ U : RS97ThreeFlat F d,
          ∑ pq : {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq},
            Probability.propIndicator (E (pq.1.1.1, pq.1.2.1))) /
          ((Fintype.card (RS97ThreeFlat F d) : ℝ) *
            (Fintype.card (GlobalLineIntersectingPlanePair F 3) : ℝ))
    rw [sum_globalLineIntersectingPlanePair_event_indicator_eq_sum_contained E]
    rw [card_globalLineIntersectingPlanePair_eq_threeFlat_mul_dim3Sampler]
    rw [Nat.cast_mul]
  have havg :
      Probability.avg (fun U : RS97ThreeFlat F d => containedPairEventProb U E) =
        (∑ U : RS97ThreeFlat F d, localNum U) / (c3 * cU) := by
    unfold Probability.avg
    have hsum :
        (∑ U : RS97ThreeFlat F d, containedPairEventProb U E) =
          (∑ U : RS97ThreeFlat F d, localNum U) / c3 := by
      calc
        (∑ U : RS97ThreeFlat F d, containedPairEventProb U E) =
            ∑ U : RS97ThreeFlat F d, localNum U / c3 := by
              apply Finset.sum_congr rfl
              intro U _hU
              simpa [localNum, c3] using
                containedPairEventProb_eq_numerator_div_dim3Sampler U E
        _ = (∑ U : RS97ThreeFlat F d, localNum U) / c3 := by
              rw [Finset.sum_div]
    rw [hsum]
    unfold cU
    field_simp [hc3_ne]
  rw [hglobal, havg]
  ring

/--
The contained three-flat sampler of `U` is the local `F^3` sampler: an event on the local
planes `containedLocalPlane U P`, `containedLocalPlane U Q` has the same conditional
probability as that event under the line-intersection sampler of `F^3`.
-/
theorem containedPairEventProb_localEvent_eq (U : RS97ThreeFlat F d)
    (E : RS97PlaneSet F 3 × RS97PlaneSet F 3 → Prop) :
    conditionalEventProb (containedCoordinatePairSpace U)
      (fun pq : ContainedPlanePair U =>
        E (containedLocalPlane U pq.1, containedLocalPlane U pq.2)) =
      conditionalEventProb
        (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
          (pq.1.chart : AffPlane F 3).intersectByLine (pq.2.chart : AffPlane F 3))
        E := by
  classical
  rw [conditionalEventProb_containedPlanePair_eq_local U]
  congr 1
  · ext pq
    cases pq with
    | mk P Q =>
      have hP :
          containedLocalPlane U ((containedPlaneEquivLocal U).symm P) = P :=
        (containedPlaneEquivLocal U).apply_symm_apply P
      have hQ :
          containedLocalPlane U ((containedPlaneEquivLocal U).symm Q) = Q :=
        (containedPlaneEquivLocal U).apply_symm_apply Q
      change
        ((containedLocalPlane U ((containedPlaneEquivLocal U).symm P)).chart :
            AffPlane F 3).intersectByLine
          ((containedLocalPlane U ((containedPlaneEquivLocal U).symm Q)).chart :
            AffPlane F 3) ↔
          (P.chart : AffPlane F 3).intersectByLine (Q.chart : AffPlane F 3)
      rw [hP, hQ]
  · ext pq
    cases pq with
    | mk P Q =>
      have hP :
          containedLocalPlane U ((containedPlaneEquivLocal U).symm P) = P :=
        (containedPlaneEquivLocal U).apply_symm_apply P
      have hQ :
          containedLocalPlane U ((containedPlaneEquivLocal U).symm Q) = Q :=
        (containedPlaneEquivLocal U).apply_symm_apply Q
      change
        E (containedLocalPlane U ((containedPlaneEquivLocal U).symm P),
            containedLocalPlane U ((containedPlaneEquivLocal U).symm Q)) ↔
          E (P, Q)
      rw [hP, hQ]

/-!
### Converse chart transport: recharted acceptance implies ambient acceptance

Acceptance is value agreement on the geometric intersection, and values do not depend on the
chart, so the rechart transport holds in both directions. The converse direction lets slice
same-label mass lower-bound the acceptance probability on `F^d`, so hypotheses about slice
labelings reduce to an acceptance hypothesis.
-/

/--
Local acceptance of a contained pair for the recharted table
pushes forward to ambient acceptance of the original pair.
-/
theorem ambientPairAccepts_of_containedPairAccepts_rechartTableToThreeFlat
    (U : RS97ThreeFlat F d)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (P Q : ContainedPlaneSet U)
    (haccept : rs97PlaneSetPairAccepts (rechartTableToThreeFlat U T r hTdeg)
      (containedLocalPlane U P, containedLocalPlane U Q)) :
    rs97PlaneSetPairAccepts T (P.1, Q.1) := by
  classical
  rcases haccept with ⟨ℓ₃, hline₃, hagree₃⟩
  have hspace : containedCoordinatePairSpace U (P, Q) := ⟨ℓ₃, hline₃⟩
  obtain ⟨ℓ, hline⟩ :=
    (containedCoordinatePairSpace_iff_ambient_intersectByLine U P Q).mp hspace
  refine ⟨ℓ, hline, ?_⟩
  intro x st su hst hsu
  -- the shared ambient point lies in both planes and in the three-flat
  have hxP : x ∈ P.1.1 := by
    rw [← hst]
    exact chart_pointAt_mem_plane P.1 st
  have hxQ : x ∈ Q.1.1 := by
    rw [← hsu]
    exact chart_pointAt_mem_plane Q.1 su
  have hxU : x ∈ U.carrier := P.2 _ hxP
  set a : Fin 3 → F := pointCoord U x hxU with ha
  have hax : pointAt U a = x := pointAt_pointCoord U hxU
  -- read the point in the two local charts
  have haP : a ∈ (containedLocalPlane U P).1 := by
    have hpoints := localPlaneSet_points_eq_pullback U P.1 P.2
    change a ∈ (localPlaneSet U P.1 P.2).1
    rw [hpoints]
    simp only [pullbackPlanePoints, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hax]
    exact hxP
  have haQ : a ∈ (containedLocalPlane U Q).1 := by
    have hpoints := localPlaneSet_points_eq_pullback U Q.1 Q.2
    change a ∈ (localPlaneSet U Q.1 Q.2).1
    rw [hpoints]
    simp only [pullbackPlanePoints, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hax]
    exact hxQ
  obtain ⟨st₃, hst₃⟩ :=
    (AffPlane.mem_points _ a).mp (by
      rw [(containedLocalPlane U P).chart_points]
      exact haP)
  obtain ⟨su₃, hsu₃⟩ :=
    (AffPlane.mem_points _ a).mp (by
      rw [(containedLocalPlane U Q).chart_points]
      exact haQ)
  -- recharted local agreement at the local parameters
  have hlocal := hagree₃ a st₃ su₃ hst₃ hsu₃
  -- translate both recharted values into ambient extension values at `x`
  have hPpush : pushforwardPlaneSet U (containedLocalPlane U P) = P.1 := by
    simpa [containedLocalPlane] using pushforwardPlaneSet_localPlaneSet U P.1 P.2
  have hQpush : pushforwardPlaneSet U (containedLocalPlane U Q) = Q.1 := by
    simpa [containedLocalPlane] using pushforwardPlaneSet_localPlaneSet U Q.1 Q.2
  set GP : RS97Encoding F d r :=
    ambientPlaneSetLocalExtension hTdeg (pushforwardPlaneSet U (containedLocalPlane U P))
    with hGP
  set GQ : RS97Encoding F d r :=
    ambientPlaneSetLocalExtension hTdeg (pushforwardPlaneSet U (containedLocalPlane U Q))
    with hGQ
  have hGPrest : P.1.restrictsTo T GP := by
    rw [hGP, ← hPpush] at *
    exact hPpush ▸ ambientPlaneSetLocalExtension_restrictsTo hTdeg _
  have hGQrest : Q.1.restrictsTo T GQ := by
    rw [hGQ, ← hQpush] at *
    exact hQpush ▸ ambientPlaneSetLocalExtension_restrictsTo hTdeg _
  have hPrechart :
      MvPolynomial.eval st₃
          (rechartTableToThreeFlat U T r hTdeg (containedLocalPlane U P)) =
        MvPolynomial.eval x (GP : MvPolynomial (Fin d) F) := by
    unfold rechartTableToThreeFlat
    rw [eval_restrictToPlanePolynomial, pushforwardChart_pointAt, hst₃, hax]
  have hQrechart :
      MvPolynomial.eval su₃
          (rechartTableToThreeFlat U T r hTdeg (containedLocalPlane U Q)) =
        MvPolynomial.eval x (GQ : MvPolynomial (Fin d) F) := by
    unfold rechartTableToThreeFlat
    rw [eval_restrictToPlanePolynomial, pushforwardChart_pointAt, hsu₃, hax]
  calc
    MvPolynomial.eval st (T P.1) =
        MvPolynomial.eval x (GP : MvPolynomial (Fin d) F) := by
          rw [← hst]
          exact (hGPrest st).symm
    _ = MvPolynomial.eval st₃
          (rechartTableToThreeFlat U T r hTdeg (containedLocalPlane U P)) :=
        hPrechart.symm
    _ = MvPolynomial.eval su₃
          (rechartTableToThreeFlat U T r hTdeg (containedLocalPlane U Q)) := hlocal
    _ = MvPolynomial.eval x (GQ : MvPolynomial (Fin d) F) := hQrechart
    _ = MvPolynomial.eval su (T Q.1) := by
          rw [← hsu]
          exact hGQrest su

/--
Slice same-label mass of a restricting labeling lower-bounds the ambient
acceptance probability on the same three-flat.
-/
theorem containedSliceSameLabelProb_le_containedAmbientPairAcceptProb
    (U : RS97ThreeFlat F d)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (A : ContainedPlaneSet U → RS97Encoding F 3 r)
    (hA : ∀ P : ContainedPlaneSet U,
      (containedLocalPlane U P).restrictsTo (rechartTableToThreeFlat U T r hTdeg) (A P)) :
    containedSliceSameLabelProb U A ≤ containedAmbientPairAcceptProb U T := by
  unfold containedSliceSameLabelProb containedAmbientPairAcceptProb
  refine conditionalEventProb_mono_event ?_
  intro pq hspace hsame
  refine ambientPairAccepts_of_containedPairAccepts_rechartTableToThreeFlat
    U hTdeg pq.1 pq.2 ?_
  refine rs97PlaneSetPairAccepts_of_common_encoding (g := A pq.1) hspace (hA pq.1) ?_
  rw [hsame]
  exact hA pq.2

/--
**Averaged slice same-label mass lower-bounds the acceptance probability.** If for every
three-flat `U` the labeling `A U` restricts the recharted table on `U`, then the average over
`U` of the slice same-label probability of `A U` is at most `rs97PlaneSetPairAcceptProb T`.
-/
theorem avg_containedSliceSameLabelProb_le_pairAcceptProb
    [Nonempty (RS97ThreeFlat F d)] [Nonempty (GlobalLineIntersectingPlanePair F 3)]
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (A : ∀ U : RS97ThreeFlat F d, ContainedPlaneSet U → RS97Encoding F 3 r)
    (hA : ∀ U : RS97ThreeFlat F d, ∀ P : ContainedPlaneSet U,
      (containedLocalPlane U P).restrictsTo (rechartTableToThreeFlat U T r hTdeg) (A U P)) :
    Probability.avg (fun U : RS97ThreeFlat F d => containedSliceSameLabelProb U (A U)) ≤
      rs97PlaneSetPairAcceptProb T := by
  rw [rs97PlaneSetPairAcceptProb_eq_avg_containedAmbientPairAcceptProb]
  exact Probability.avg_le_avg (fun U =>
    containedSliceSameLabelProb_le_containedAmbientPairAcceptProb U hTdeg (A U) (hA U))

end RS97ThreeFlat

/-! ### Triangle localization geometry

A third plane line-intersecting both members of a sampled pair lies inside
the three-flat they span, unless it belongs to the pencil through their
intersection line.  This is what localizes the conditional sampler's
transitivity structure into single three-flats.
-/

omit [Fintype F] [DecidableEq F] in
/--
If a nondegenerate line `m` has two of its points (`m.base` and
`m.pointAt 1`) on a line `ℓ`, then every point of `ℓ` lies on `m`.
-/
lemma AffLine.mem_of_mem_line_through {d : ℕ} {ℓ m : AffLine F d}
    (hm : m.Nondegenerate)
    (h0 : ℓ.mem m.base) (h1 : ℓ.mem (m.pointAt 1))
    {x : Fin d → F} (hx : ℓ.mem x) :
    m.mem x := by
  have hdir : m.dir = m.pointAt 1 - m.base := by
    ext i
    simp [AffLine.pointAt, Pi.sub_apply]
  have hmem_dir : m.dir ∈ F ∙ ℓ.dir := by
    have h1' : m.pointAt 1 - ℓ.base ∈ F ∙ ℓ.dir :=
      (AffLine.mem_iff_sub_base_mem_span_singleton ℓ _).1 h1
    have h0' : m.base - ℓ.base ∈ F ∙ ℓ.dir :=
      (AffLine.mem_iff_sub_base_mem_span_singleton ℓ _).1 h0
    have hsub := (F ∙ ℓ.dir).sub_mem h1' h0'
    have heq : (m.pointAt 1 - ℓ.base) - (m.base - ℓ.base) = m.dir := by
      rw [hdir]
      ext i
      simp [Pi.sub_apply]
    rwa [heq] at hsub
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_dir
  have hmdir_ne : m.dir ≠ 0 := AffLine.dir_ne_zero_of_nondegenerate hm
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hc
    exact hmdir_ne hc.symm
  have hspan_eq : F ∙ ℓ.dir = F ∙ m.dir := by
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem]
      have : ℓ.dir = c⁻¹ • m.dir := by
        rw [← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem, ← hc]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hbase : m.mem ℓ.base := by
    rw [AffLine.mem_iff_sub_base_mem_span_singleton]
    have h0' : m.base - ℓ.base ∈ F ∙ ℓ.dir :=
      (AffLine.mem_iff_sub_base_mem_span_singleton ℓ _).1 h0
    have hneg : ℓ.base - m.base = -(m.base - ℓ.base) := by
      ext i
      simp [Pi.sub_apply]
    rw [hneg, ← hspan_eq]
    exact (F ∙ ℓ.dir).neg_mem h0'
  exact AffLine.mem_of_mem_of_span_eq hbase hspan_eq hx

omit [Fintype F] [DecidableEq F] in
/--
A plane's direction span is contained in any submodule containing two
non-proportional directions of the plane.  This is the `2 × 2` linear solve
recovering the chart directions from any independent pair.
-/
theorem AffPlane.dirSpan_le_of_nonproportional_dirs {d : ℕ} {p : AffPlane F d}
    {W : Submodule F (Fin d → F)} {v₁ v₂ : Fin d → F}
    (h₁ : v₁ ∈ p.dirSpan) (h₂ : v₂ ∈ p.dirSpan)
    (h₁W : v₁ ∈ W) (h₂W : v₂ ∈ W)
    (hv₁ : v₁ ≠ 0)
    (hprop : ∀ c : F, v₂ ≠ c • v₁) :
    p.dirSpan ≤ W := by
  rw [AffPlane.dirSpan, Submodule.mem_span_pair] at h₁ h₂
  obtain ⟨a₁, b₁, hv₁eq⟩ := h₁
  obtain ⟨a₂, b₂, hv₂eq⟩ := h₂
  have hdet : a₁ * b₂ - a₂ * b₁ ≠ 0 := by
    intro hdet0
    have hsmul_a : a₁ • v₂ = a₂ • v₁ := by
      rw [← hv₁eq, ← hv₂eq]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination p.dir2 i * hdet0
    have hsmul_b : b₁ • v₂ = b₂ • v₁ := by
      rw [← hv₁eq, ← hv₂eq]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination (-(p.dir1 i)) * hdet0
    by_cases ha₁ : a₁ = 0
    · have hb₁ : b₁ ≠ 0 := by
        intro hb₁0
        apply hv₁
        rw [← hv₁eq, ha₁, hb₁0]
        simp
      refine hprop (b₁⁻¹ * b₂) ?_
      calc v₂ = b₁⁻¹ • (b₁ • v₂) := (inv_smul_smul₀ hb₁ v₂).symm
      _ = b₁⁻¹ • (b₂ • v₁) := by rw [hsmul_b]
      _ = (b₁⁻¹ * b₂) • v₁ := by rw [smul_smul]
    · refine hprop (a₁⁻¹ * a₂) ?_
      calc v₂ = a₁⁻¹ • (a₁ • v₂) := (inv_smul_smul₀ ha₁ v₂).symm
      _ = a₁⁻¹ • (a₂ • v₁) := by rw [hsmul_a]
      _ = (a₁⁻¹ * a₂) • v₁ := by rw [smul_smul]
  have hd1 : (a₁ * b₂ - a₂ * b₁) • p.dir1 = b₂ • v₁ - b₁ • v₂ := by
    rw [← hv₁eq, ← hv₂eq]
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hd2 : (a₁ * b₂ - a₂ * b₁) • p.dir2 = a₁ • v₂ - a₂ • v₁ := by
    rw [← hv₁eq, ← hv₂eq]
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hdir1W : p.dir1 ∈ W := by
    have hrw : p.dir1 =
        (a₁ * b₂ - a₂ * b₁)⁻¹ • ((a₁ * b₂ - a₂ * b₁) • p.dir1) :=
      (inv_smul_smul₀ hdet _).symm
    rw [hrw, hd1]
    exact W.smul_mem _ (W.sub_mem (W.smul_mem _ h₁W) (W.smul_mem _ h₂W))
  have hdir2W : p.dir2 ∈ W := by
    have hrw : p.dir2 =
        (a₁ * b₂ - a₂ * b₁)⁻¹ • ((a₁ * b₂ - a₂ * b₁) • p.dir2) :=
      (inv_smul_smul₀ hdet _).symm
    rw [hrw, hd2]
    exact W.smul_mem _ (W.sub_mem (W.smul_mem _ h₂W) (W.smul_mem _ h₁W))
  exact AffPlane.dirSpan_le_of_dir_mem hdir1W hdir2W

namespace RS97ThreeFlat

/--
A plane lies inside a three-flat once one of its points does and its direction
span is contained in the flat's direction.
-/
theorem containsPlane_of_mem_of_dirSpan_le
    {U : RS97ThreeFlat F d} {R : RS97PlaneSet F d} {z : Fin d → F}
    (hzR : (R.chart : AffPlane F d).mem z) (hzU : z ∈ U.carrier)
    (hdir : (R.chart : AffPlane F d).dirSpan ≤ U.dir.carrier) :
    ContainsPlane U R := by
  intro x hx
  have hxmem : (R.chart : AffPlane F d).mem x := by
    have hxpoints : x ∈ (R.chart : AffPlane F d).points := by
      rwa [R.chart_points]
    exact (AffPlane.mem_points (R.chart : AffPlane F d) x).mp hxpoints
  have hsub : x - z ∈ U.dir.carrier :=
    hdir ((R.chart : AffPlane F d).sub_mem_dirSpan_of_mem hzR hxmem)
  have hmem := CarrierAffFlat.add_dir_mem_carrier hzU hsub
  have hzx : z + (x - z) = x := by
    ext i
    simp [Pi.add_apply, Pi.sub_apply]
  rwa [hzx] at hmem

/--
**Triangle localization.**

Let `(P, Q)` be a sampled pair whose intersection is the line `ℓ`, and let `R` meet `P` in the
line `m₁` and `Q` in the line `m₂`. If `R` does not contain every point of `ℓ` (it is not in
the pencil of planes through `ℓ`), then `R` lies inside the three-flat spanned by `P` and `Q`.
Thus triangles of the line-intersection sampler localize into single three-flats, up to the
pencil case.
-/
theorem containsPlane_spanOfPlaneSetLineIntersection_of_mutual_lineIntersection
    {P Q R : RS97PlaneSet F d} {ℓ : AffLine F d}
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ)
    {m₁ m₂ : AffLine F d}
    (hm₁ : (R.chart : AffPlane F d).lineIntersection (P.chart : AffPlane F d) m₁)
    (hm₂ : (R.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) m₂)
    (hndeg : ¬ ∀ t : F, (R.chart : AffPlane F d).mem (ℓ.pointAt t)) :
    ContainsPlane (spanOfPlaneSetLineIntersection P Q ℓ hline) R := by
  classical
  set U : RS97ThreeFlat F d := spanOfPlaneSetLineIntersection P Q ℓ hline with hU
  have hP : ContainsPlane U P :=
    containsPlane_left_spanOfPlaneSetLineIntersection P Q ℓ hline
  have hQ : ContainsPlane U Q :=
    containsPlane_right_spanOfPlaneSetLineIntersection P Q ℓ hline
  have hdirP : (P.chart : AffPlane F d).dirSpan ≤ U.dir.carrier :=
    chart_dirSpan_le_threeFlat_of_containsPlane hP
  have hdirQ : (Q.chart : AffPlane F d).dirSpan ≤ U.dir.carrier :=
    chart_dirSpan_le_threeFlat_of_containsPlane hQ
  -- the base point of `m₁` anchors `R` inside `U`
  have hz₁m₁ : m₁.mem m₁.base := ⟨0, by ext i; simp [AffLine.pointAt]⟩
  have hz₁R : (R.chart : AffPlane F d).mem m₁.base := ((hm₁.2 _).mp hz₁m₁).1
  have hz₁P : (P.chart : AffPlane F d).mem m₁.base := ((hm₁.2 _).mp hz₁m₁).2
  have hz₁U : m₁.base ∈ U.carrier := by
    refine hP _ ?_
    rw [← P.chart_points]
    exact (AffPlane.mem_points _ _).mpr hz₁P
  -- the direction of `m₁` is a shared direction of `R` and `U`
  have hv₁R : m₁.dir ∈ (R.chart : AffPlane F d).dirSpan :=
    AffPlane.lineIntersection_line_dir_mem_left hm₁
  have hv₁U : m₁.dir ∈ U.dir.carrier :=
    hdirP (AffPlane.lineIntersection_line_dir_mem_right hm₁)
  have hv₁ne : m₁.dir ≠ 0 := AffLine.dir_ne_zero_of_nondegenerate hm₁.1
  -- second independent direction: either the direction of `m₂`, or a
  -- cross-line offset when the two intersection lines are parallel
  by_cases hcase : ∀ c : F, m₂.dir ≠ c • m₁.dir
  · -- transversal case: the two line directions are non-proportional
    have hv₂R : m₂.dir ∈ (R.chart : AffPlane F d).dirSpan :=
      AffPlane.lineIntersection_line_dir_mem_left hm₂
    have hv₂U : m₂.dir ∈ U.dir.carrier :=
      hdirQ (AffPlane.lineIntersection_line_dir_mem_right hm₂)
    exact containsPlane_of_mem_of_dirSpan_le hz₁R hz₁U
      (AffPlane.dirSpan_le_of_nonproportional_dirs hv₁R hv₂R hv₁U hv₂U hv₁ne hcase)
  · -- pencil-or-offset case: the two line directions are proportional
    push Not at hcase
    obtain ⟨c, hc⟩ := hcase
    -- a point of `m₂` off `m₁` must exist, else `ℓ` would lie inside `R`
    have hz₂ : ∃ z₂ : Fin d → F, m₂.mem z₂ ∧ ¬ m₁.mem z₂ := by
      by_contra hcon
      push Not at hcon
      apply hndeg
      intro t
      -- every point of `m₂` is on `m₁`, hence on `P ∩ Q = ℓ`; conversely all
      -- of `ℓ` then lies on `m₂ ⊆ R`
      have hm₂base_ℓ : ℓ.mem m₂.base := by
        have hbase_m₂ : m₂.mem m₂.base := ⟨0, by ext i; simp [AffLine.pointAt]⟩
        have hbase_m₁ : m₁.mem m₂.base := hcon _ hbase_m₂
        exact (hline.2 _).mpr ⟨((hm₁.2 _).mp hbase_m₁).2, ((hm₂.2 _).mp hbase_m₂).2⟩
      have hpt1_ℓ : ℓ.mem (m₂.pointAt 1) := by
        have hpt1_m₂ : m₂.mem (m₂.pointAt 1) := ⟨1, rfl⟩
        have hpt1_m₁ : m₁.mem (m₂.pointAt 1) := hcon _ hpt1_m₂
        exact (hline.2 _).mpr ⟨((hm₁.2 _).mp hpt1_m₁).2, ((hm₂.2 _).mp hpt1_m₂).2⟩
      have hmem_m₂ : m₂.mem (ℓ.pointAt t) :=
        AffLine.mem_of_mem_line_through hm₂.1 hm₂base_ℓ hpt1_ℓ ⟨t, rfl⟩
      exact ((hm₂.2 _).mp hmem_m₂).1
    obtain ⟨z₂, hz₂m₂, hz₂m₁⟩ := hz₂
    have hz₂R : (R.chart : AffPlane F d).mem z₂ := ((hm₂.2 _).mp hz₂m₂).1
    have hz₂Q : (Q.chart : AffPlane F d).mem z₂ := ((hm₂.2 _).mp hz₂m₂).2
    have hz₂U : z₂ ∈ U.carrier := by
      refine hQ _ ?_
      rw [← Q.chart_points]
      exact (AffPlane.mem_points _ _).mpr hz₂Q
    have hv₂R : z₂ - m₁.base ∈ (R.chart : AffPlane F d).dirSpan :=
      (R.chart : AffPlane F d).sub_mem_dirSpan_of_mem hz₁R hz₂R
    have hv₂U : z₂ - m₁.base ∈ U.dir.carrier := by
      rw [CarrierAffFlat.mem_carrier] at hz₁U hz₂U
      have hquot := hz₂U.trans hz₁U.symm
      rwa [Submodule.Quotient.eq] at hquot
    have hprop : ∀ c' : F, z₂ - m₁.base ≠ c' • m₁.dir := by
      intro c' hc'
      apply hz₂m₁
      refine ⟨c', ?_⟩
      have hi := congrFun hc'
      ext i
      have hii := hi i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hii
      simp [AffLine.pointAt]
      linear_combination -hii
    exact containsPlane_of_mem_of_dirSpan_le hz₁R hz₁U
      (AffPlane.dirSpan_le_of_nonproportional_dirs hv₁R hv₂R hv₁U hv₂U hv₁ne hprop)

end RS97ThreeFlat

end

end
end PCP.RazSafra
