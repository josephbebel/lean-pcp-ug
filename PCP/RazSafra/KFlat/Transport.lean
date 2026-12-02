import PCP.RazSafra.KFlat.Chart
import PCP.RazSafra.KFlat.Sampler

/-!
# Chart transports and slice vocabulary for `k`-flat tables

For the Raz–Safra (RS97) plane-vs-plane test restricted to a `k`-flat `U ⊆ F^d`: acceptance of
a contained plane pair by the ambient table `T` is equivalent to acceptance of the corresponding
local pair by the recharted slice table `rechartTableToKFlat U T` (each ambient plane entry
rewritten in the chart of the matching plane of `F^k`). The file proves both directions,
identifies the contained samplers with the local `F^k` sampler (the `_eq_local` lemmas), and
defines the same-label probability of a labeling of the planes in `U`. The main result is
`containedRechartCoordinatePairAcceptProb_eq_containedAmbientPairAcceptProb`. The proofs follow
the `k = 3` versions in `PCP.RazSafra.ThreeFlat.Bootstrap` and
`PCP.RazSafra.ThreeFlat.Incidence`.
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
If the pushed-forward ambient pair accepts, then the corresponding local pair
accepts for the chart-faithful recharted k-flat table.
-/
theorem pairAccepts_rechartTableToKFlat_of_ambientPairAccepts
    (U : RS97KFlat F d k)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) {P Q : RS97PlaneSet F k}
    (haccept : rs97PlaneSetPairAccepts T (pushforwardPlaneSet U P, pushforwardPlaneSet U Q)) :
    rs97PlaneSetPairAccepts (rechartTableToKFlat U T r hTdeg) (P, Q) := by
  rcases haccept with ⟨ℓ, hline, hagree⟩
  let Pamb : RS97PlaneSet F d := pushforwardPlaneSet U P
  let Qamb : RS97PlaneSet F d := pushforwardPlaneSet U Q
  let CP : ContainedPlaneSet U := ⟨Pamb, containsPlane_pushforwardPlaneSet U P⟩
  let CQ : ContainedPlaneSet U := ⟨Qamb, containsPlane_pushforwardPlaneSet U Q⟩
  have hspace : containedCoordinatePairSpace U (CP, CQ) :=
    containedCoordinatePairSpace_of_ambient_intersectByLine ⟨ℓ, hline⟩
  have hlocalInter :
      (P.chart : AffPlane F k).intersectByLine (Q.chart : AffPlane F k) := by
    simpa [CP, CQ, Pamb, Qamb, containedCoordinatePairSpace, containedLocalPlane,
      localPlaneSet_pushforwardPlaneSet] using hspace
  rcases hlocalInter with ⟨ℓlocal, hlineLocal⟩
  refine ⟨ℓlocal, hlineLocal, ?_⟩
  have hPrest :
      restrictsToPlane
        ((ambientPlaneSetLocalExtension hTdeg Pamb : RS97Encoding F d r) :
          MvPolynomial (Fin d) F)
        (Pamb.chart : AffPlane F d) (T Pamb) := by
    simpa [Pamb, RS97PlaneSet.restrictsTo] using
      ambientPlaneSetLocalExtension_restrictsTo hTdeg Pamb
  have hQrest :
      restrictsToPlane
        ((ambientPlaneSetLocalExtension hTdeg Qamb : RS97Encoding F d r) :
          MvPolynomial (Fin d) F)
        (Qamb.chart : AffPlane F d) (T Qamb) := by
    simpa [Qamb, RS97PlaneSet.restrictsTo] using
      ambientPlaneSetLocalExtension_restrictsTo hTdeg Qamb
  have hPpoints :
      (pushforwardChart U P.chart : AffPlane F d).points =
        (Pamb.chart : AffPlane F d).points := by
    rw [RS97PlaneSet.chart_points]
    rfl
  have hQpoints :
      (pushforwardChart U Q.chart : AffPlane F d).points =
        (Qamb.chart : AffPlane F d).points := by
    rw [RS97PlaneSet.chart_points]
    rfl
  have hambientAgree :
      planesAgreeOnInter
        (restrictToPlanePolynomial
          ((ambientPlaneSetLocalExtension hTdeg Pamb : RS97Encoding F d r) :
            MvPolynomial (Fin d) F)
          (pushforwardChart U P.chart : AffPlane F d))
        (restrictToPlanePolynomial
          ((ambientPlaneSetLocalExtension hTdeg Qamb : RS97Encoding F d r) :
            MvPolynomial (Fin d) F)
          (pushforwardChart U Q.chart : AffPlane F d))
        (pushforwardChart U P.chart : AffPlane F d)
        (pushforwardChart U Q.chart : AffPlane F d) :=
    planesAgreeOnInter_restrictToPlanePolynomial_of_restrictsToPlane
      hPrest hQrest hagree hPpoints hQpoints
  have hlocalAgree :
      planesAgreeOnInter
        (restrictToPlanePolynomial
          ((ambientPlaneSetLocalExtension hTdeg Pamb : RS97Encoding F d r) :
            MvPolynomial (Fin d) F)
          (pushforwardChart U P.chart : AffPlane F d))
        (restrictToPlanePolynomial
          ((ambientPlaneSetLocalExtension hTdeg Qamb : RS97Encoding F d r) :
            MvPolynomial (Fin d) F)
          (pushforwardChart U Q.chart : AffPlane F d))
        (P.chart : AffPlane F k) (Q.chart : AffPlane F k) :=
    planesAgreeOnInter_of_pushforwardChart U hambientAgree
  simpa [rechartTableToKFlat, Pamb, Qamb] using hlocalAgree

/--
Ambient acceptance of a contained plane pair pulls back to local acceptance for
the chart-faithful recharted k-flat table.
-/
theorem containedPairAccepts_rechartTableToKFlat_of_ambientPairAccepts
    (U : RS97KFlat F d k)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (P Q : ContainedPlaneSet U)
    (haccept : rs97PlaneSetPairAccepts T (P.1, Q.1)) :
    rs97PlaneSetPairAccepts (rechartTableToKFlat U T r hTdeg)
      (containedLocalPlane U P, containedLocalPlane U Q) := by
  have haccept' :
      rs97PlaneSetPairAccepts T
        (pushforwardPlaneSet U (containedLocalPlane U P),
          pushforwardPlaneSet U (containedLocalPlane U Q)) := by
    have hPpush : pushforwardPlaneSet U (containedLocalPlane U P) = P.1 := by
      simpa [containedLocalPlane] using pushforwardPlaneSet_localPlaneSet U P.1 P.2
    have hQpush : pushforwardPlaneSet U (containedLocalPlane U Q) = Q.1 := by
      simpa [containedLocalPlane] using pushforwardPlaneSet_localPlaneSet U Q.1 Q.2
    rw [hPpush, hQpush]
    exact haccept
  exact pairAccepts_rechartTableToKFlat_of_ambientPairAccepts U hTdeg haccept'

/-- Ambient acceptance event, restricted to ordered plane pairs contained in `U`. -/
def containedAmbientPairAccepts (U : RS97KFlat F d k)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (pq : ContainedPlanePair U) : Prop :=
  rs97PlaneSetPairAccepts T (pq.1.1, pq.2.1)

/-- Acceptance event for the chart-faithful recharted local table in `U`. -/
def containedRechartCoordinatePairAccepts (U : RS97KFlat F d k)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (pq : ContainedPlanePair U) : Prop :=
  rs97PlaneSetPairAccepts (rechartTableToKFlat U T r hTdeg)
    (containedLocalPlane U pq.1, containedLocalPlane U pq.2)
/-- Acceptance probability of the chart-faithful recharted local table in `U`. -/
def containedRechartCoordinatePairAcceptProb (U : RS97KFlat F d k)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r) : ℝ :=
  conditionalEventProb (containedCoordinatePairSpace U)
    (containedRechartCoordinatePairAccepts U T r hTdeg)

/-- Contained ambient acceptance probability, conditioned on the same
line-intersection space as the local coordinate sampler. -/
def containedAmbientPairAcceptProb (U : RS97KFlat F d k)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) : ℝ :=
  conditionalEventProb (containedCoordinatePairSpace U) (containedAmbientPairAccepts U T)

/--
On a fixed k-flat, every ambient accepting contained pair is accepted by the
chart-faithful recharted local table.
-/
theorem containedAmbientPairAcceptProb_le_rechartCoordinatePairAcceptProb
    (U : RS97KFlat F d k)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    containedAmbientPairAcceptProb U T ≤
      containedRechartCoordinatePairAcceptProb U T r hTdeg := by
  unfold containedAmbientPairAcceptProb containedRechartCoordinatePairAcceptProb
  exact conditionalEventProb_mono_event (fun pq _hspace haccept =>
    containedPairAccepts_rechartTableToKFlat_of_ambientPairAccepts
      U hTdeg pq.1 pq.2 haccept)

/-- Acceptance probability of the coordinate sampler on contained plane pairs. -/
def containedCoordinatePairAcceptProb (U : RS97KFlat F d k)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) : ℝ :=
  conditionalEventProb (containedCoordinatePairSpace U) (containedCoordinatePairAccepts U T)

/-- Same-label probability for a slice-local labeling of contained plane pairs. -/
def containedSliceSameLabelProb {r : ℕ} (U : RS97KFlat F d k)
    (A : ContainedPlaneSet U → RS97Encoding F k r) : ℝ :=
  conditionalEventProb (containedCoordinatePairSpace U)
    (fun pq : ContainedPlanePair U => A pq.1 = A pq.2)

/-- The contained-coordinate plane sampler is exactly the local `F^k` sampler. -/
theorem containedCoordinatePairAcceptProb_eq_local (U : RS97KFlat F d k)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) :
    containedCoordinatePairAcceptProb U T =
      rs97PlaneSetPairAcceptProb (restrictTableToKFlat U T) := by
  classical
  unfold containedCoordinatePairAcceptProb rs97PlaneSetPairAcceptProb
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
            AffPlane F k).intersectByLine
          ((containedLocalPlane U ((containedPlaneEquivLocal U).symm Q)).chart :
            AffPlane F k) ↔
          (P.chart : AffPlane F k).intersectByLine (Q.chart : AffPlane F k)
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
        rs97PlaneSetPairAccepts (restrictTableToKFlat U T)
            (containedLocalPlane U ((containedPlaneEquivLocal U).symm P),
              containedLocalPlane U ((containedPlaneEquivLocal U).symm Q)) ↔
          rs97PlaneSetPairAccepts (restrictTableToKFlat U T) (P, Q)
      rw [hP, hQ]

/-- The recharted contained-coordinate sampler is exactly the local `F^k` sampler. -/
theorem containedRechartCoordinatePairAcceptProb_eq_local (U : RS97KFlat F d k)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    containedRechartCoordinatePairAcceptProb U T r hTdeg =
      rs97PlaneSetPairAcceptProb (rechartTableToKFlat U T r hTdeg) := by
  classical
  unfold containedRechartCoordinatePairAcceptProb rs97PlaneSetPairAcceptProb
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
            AffPlane F k).intersectByLine
          ((containedLocalPlane U ((containedPlaneEquivLocal U).symm Q)).chart :
            AffPlane F k) ↔
          (P.chart : AffPlane F k).intersectByLine (Q.chart : AffPlane F k)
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
        rs97PlaneSetPairAccepts (rechartTableToKFlat U T r hTdeg)
            (containedLocalPlane U ((containedPlaneEquivLocal U).symm P),
              containedLocalPlane U ((containedPlaneEquivLocal U).symm Q)) ↔
          rs97PlaneSetPairAccepts (rechartTableToKFlat U T r hTdeg) (P, Q)
      rw [hP, hQ]

/-- Reindexing a slice-local labeling preserves its same-label probability. -/
theorem containedSliceSameLabelProb_eq_local {r : ℕ} (U : RS97KFlat F d k)
    (A : RS97PlaneSet F k → RS97Encoding F k r) :
    containedSliceSameLabelProb U (fun P => A (containedLocalPlane U P)) =
      rs97PlaneSetExtensionSameLabelProb A := by
  classical
  unfold containedSliceSameLabelProb rs97PlaneSetExtensionSameLabelProb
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
            AffPlane F k).intersectByLine
          ((containedLocalPlane U ((containedPlaneEquivLocal U).symm Q)).chart :
            AffPlane F k) ↔
          (P.chart : AffPlane F k).intersectByLine (Q.chart : AffPlane F k)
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
        A (containedLocalPlane U ((containedPlaneEquivLocal U).symm P)) =
            A (containedLocalPlane U ((containedPlaneEquivLocal U).symm Q)) ↔
          A P = A Q
      rw [hP, hQ]

/--
Local acceptance of a contained pair for the chart-faithful recharted table
pushes forward to ambient acceptance of the original pair (the `k`-flat version of
`ambientPairAccepts_of_containedPairAccepts_rechartTableToThreeFlat`).
-/
theorem ambientPairAccepts_of_containedPairAccepts_rechartTableToKFlat
    (U : RS97KFlat F d k)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (P Q : ContainedPlaneSet U)
    (haccept : rs97PlaneSetPairAccepts (rechartTableToKFlat U T r hTdeg)
      (containedLocalPlane U P, containedLocalPlane U Q)) :
    rs97PlaneSetPairAccepts T (P.1, Q.1) := by
  classical
  rcases haccept with ⟨ℓₖ, hlineₖ, hagreeₖ⟩
  have hspace : containedCoordinatePairSpace U (P, Q) := ⟨ℓₖ, hlineₖ⟩
  obtain ⟨ℓ, hline⟩ :=
    (containedCoordinatePairSpace_iff_ambient_intersectByLine U P Q).mp hspace
  refine ⟨ℓ, hline, ?_⟩
  intro x st su hst hsu
  have hxP : x ∈ P.1.1 := by
    rw [← hst]
    exact chart_pointAt_mem_plane P.1 st
  have hxQ : x ∈ Q.1.1 := by
    rw [← hsu]
    exact chart_pointAt_mem_plane Q.1 su
  have hxU : x ∈ U.carrier := P.2 _ hxP
  set a : Fin k → F := pointCoord U x hxU with ha
  have hax : pointAt U a = x := pointAt_pointCoord U hxU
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
  obtain ⟨stₖ, hstₖ⟩ :=
    (AffPlane.mem_points _ a).mp (by
      rw [(containedLocalPlane U P).chart_points]
      exact haP)
  obtain ⟨suₖ, hsuₖ⟩ :=
    (AffPlane.mem_points _ a).mp (by
      rw [(containedLocalPlane U Q).chart_points]
      exact haQ)
  have hlocal := hagreeₖ a stₖ suₖ hstₖ hsuₖ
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
      MvPolynomial.eval stₖ
          (rechartTableToKFlat U T r hTdeg (containedLocalPlane U P)) =
        MvPolynomial.eval x (GP : MvPolynomial (Fin d) F) := by
    unfold rechartTableToKFlat
    rw [eval_restrictToPlanePolynomial, pushforwardChart_pointAt, hstₖ, hax]
  have hQrechart :
      MvPolynomial.eval suₖ
          (rechartTableToKFlat U T r hTdeg (containedLocalPlane U Q)) =
        MvPolynomial.eval x (GQ : MvPolynomial (Fin d) F) := by
    unfold rechartTableToKFlat
    rw [eval_restrictToPlanePolynomial, pushforwardChart_pointAt, hsuₖ, hax]
  calc
    MvPolynomial.eval st (T P.1) =
        MvPolynomial.eval x (GP : MvPolynomial (Fin d) F) := by
          rw [← hst]
          exact (hGPrest st).symm
    _ = MvPolynomial.eval stₖ
          (rechartTableToKFlat U T r hTdeg (containedLocalPlane U P)) :=
        hPrechart.symm
    _ = MvPolynomial.eval suₖ
          (rechartTableToKFlat U T r hTdeg (containedLocalPlane U Q)) := hlocal
    _ = MvPolynomial.eval x (GQ : MvPolynomial (Fin d) F) := hQrechart
    _ = MvPolynomial.eval su (T Q.1) := by
          rw [← hsu]
          exact hGQrest su

/--
Slice same-label mass of a restricting labeling lower-bounds the ambient
acceptance probability on the same `k`-flat.
-/
theorem containedSliceSameLabelProb_le_containedAmbientPairAcceptProb
    (U : RS97KFlat F d k)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (A : ContainedPlaneSet U → RS97Encoding F k r)
    (hA : ∀ P : ContainedPlaneSet U,
      (containedLocalPlane U P).restrictsTo (rechartTableToKFlat U T r hTdeg) (A P)) :
    containedSliceSameLabelProb U A ≤ containedAmbientPairAcceptProb U T := by
  unfold containedSliceSameLabelProb containedAmbientPairAcceptProb
  refine conditionalEventProb_mono_event ?_
  intro pq hspace hsame
  refine ambientPairAccepts_of_containedPairAccepts_rechartTableToKFlat
    U hTdeg pq.1 pq.2 ?_
  refine rs97PlaneSetPairAccepts_of_common_encoding (g := A pq.1) hspace (hA pq.1) ?_
  rw [hsame]
  exact hA pq.2

/--
The recharted slice acceptance probability equals the ambient contained
acceptance probability: the two transports compose to an event equivalence on
the conditioned space.
-/
theorem containedRechartCoordinatePairAcceptProb_eq_containedAmbientPairAcceptProb
    (U : RS97KFlat F d k)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    containedRechartCoordinatePairAcceptProb U T r hTdeg =
      containedAmbientPairAcceptProb U T := by
  unfold containedRechartCoordinatePairAcceptProb containedAmbientPairAcceptProb
  apply le_antisymm
  · refine conditionalEventProb_mono_event ?_
    intro pq _hspace haccept
    exact ambientPairAccepts_of_containedPairAccepts_rechartTableToKFlat
      U hTdeg pq.1 pq.2 haccept
  · refine conditionalEventProb_mono_event ?_
    intro pq _hspace haccept
    exact containedPairAccepts_rechartTableToKFlat_of_ambientPairAccepts
      U hTdeg pq.1 pq.2 haccept

end RS97KFlat

end

end
end PCP.RazSafra
