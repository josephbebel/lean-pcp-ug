import PCP.MRLowDegree.Section8.Incidence.NonbadPointMarginal
import PCP.MRLowDegree.Section7.Hyperplane.PointProbability
import PCP.MRLowDegree.Section8.Incidence.ConcreteCut
import PCP.MRLowDegree.Section8.Incidence.TransverseCutCounting
import PCP.MRLowDegree.Section8.Incidence.LocalizedRegularFibration

/-!
# Counting for the localized common-neighbor incidence sampler

This file proves the finite counting statements behind the incidence sampler of Lemma 7.1
(almost-transitivity) of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear
size*.  Instead of a globally balanced point-fiber relation, it bounds the point fibers of the
samples that are not bad, which gives the localized point marginal
(`NonbadPointMarginalDomination`) used in Lemma 7.1.

## Main results

* `CommonNeighborLocalizedRegularIncidenceCounting`: view-regular incidence data with counted
  good point fibers, and its conversion to a localized fibration.
* `eventProb_regularIncidenceNontransverseViewBad_le_inv_card`: equation (3) of Lemma 7.1, a
  random third hyperplane is non-transverse to the chart with probability at most `1 / |K|`.
* `regularIncidenceNonbadPointMarginal`: the localized point marginal of `regularIncidence`.
* `regularIncidence_toLocalizedFiberBadFibration_of_paper`: the chart fibration of Lemma 7.1
  with bad-event bound `1 / |K|`.
-/

namespace PCP.MRLowDegree
section
open Probability PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller PCP.IncidenceSampler.Incidence Probability PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

namespace PlowDimFixedCoreSection8IntersectionChart

variable {i j : PlowDimRepresentedHyperplaneIndex K F k}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/--
View-regular incidence data with finite counting of good point fibers.

This is the localized counterpart of globally balanced incidence data
(`CommonNeighborBalancedTransverseCutIncidenceCounting`).  The bad event is bounded directly,
and the point marginal is derived only on its complement, by counting the good preimages of
each chart point.
-/
structure CommonNeighborLocalizedRegularIncidenceCounting (β : ℝ) where
  I :
    IncidenceSampler.Incidence
      (PlowDimRepresentedHyperplaneIndex K F k) (ManifoldAmbient F (k - 1))
  thirdNonempty : Nonempty (PlowDimRepresentedHyperplaneIndex K F k)
  viewFiberNonempty :
    ∀ view : PlowDimRepresentedHyperplaneIndex K F k,
      Nonempty (I.ViewFiber view)
  viewFiberCard : ℕ
  hViewCard :
    ∀ view : PlowDimRepresentedHyperplaneIndex K F k,
      Fintype.card (I.ViewFiber view) = viewFiberCard
  bad : I.ViewSample → Prop
  bad_event_bound : eventProb bad ≤ β
  nonbadPointMultiplicity : ℕ
  total_card :
    Fintype.card I.ViewSample =
      Fintype.card (ManifoldAmbient F (k - 1)) * nonbadPointMultiplicity
  nonbad_point_fiber_card_le :
    ∀ point : ManifoldAmbient F (k - 1),
      (nonbadFiberPreimageFinset bad I.viewSamplePoint point).card ≤
          nonbadPointMultiplicity
  spotPoint_mem_third :
    ∀ sample : I.ViewSample, ¬ bad sample →
      C.point (I.viewSamplePoint sample) ∈
        (plowDimFixedCoreSection8Hyperplane
          (K := K) (F := F) sample.1).carrier

namespace CommonNeighborLocalizedRegularIncidenceCounting

variable {C}

/--
The localized incidence fibration determined by view-regular incidence data with counted good
point fibers.
-/
def toLocalizedFiberBadFibration
    {β : ℝ}
    (data : C.CommonNeighborLocalizedRegularIncidenceCounting β) :
    C.CommonNeighborLocalizedIncidenceFiberBadFibration β := by
  classical
  have : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) :=
    data.thirdNonempty
  exact
    CommonNeighborLocalizedIncidenceFiberBadFibration.ofViewRegularIncidenceNonbadMarginal
      (C := C) data.I data.viewFiberNonempty data.viewFiberCard data.hViewCard
      data.bad data.bad_event_bound
      (nonbadPointMarginalDomination_of_card_nonbad_fiber_le_expected
        data.bad data.I.viewSamplePoint data.nonbadPointMultiplicity
        data.total_card data.nonbad_point_fiber_card_le)
      data.spotPoint_mem_third

end CommonNeighborLocalizedRegularIncidenceCounting

section ConcreteRegularIncidence

variable {n : ℕ}
variable {i j : PlowDimRepresentedHyperplaneIndex K F (n + 2)}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/--
The bad event of Lemma 7.1 on the uniformly sampled third hyperplane: the third hyperplane does
not cut the codimension-two chart transversely.  This is the formal version of the paper's
"`s₃` contains `a` or misses it".
-/
def regularIncidenceNontransverseViewBad :
    PlowDimRepresentedHyperplaneIndex K F (n + 2) → Prop :=
  fun w => ¬ C.thirdTransverse w

/--
The bad event on incidence samples: the pullback of `regularIncidenceNontransverseViewBad`
along the projection of a sample of `regularIncidence` to its third hyperplane.
-/
def regularIncidenceNontransverseBad :
    (regularIncidence (K := K) (F := F) C).ViewSample → Prop :=
  fun sample => C.regularIncidenceNontransverseViewBad (K := K) (F := F) sample.1

omit [DecidableEq F] [Fintype Fˣ] in
/--
The nontransverse view-bad event is exactly containment of the fixed chart
direction carrier in the sampled third hyperplane direction carrier.
-/
theorem regularIncidenceNontransverseViewBad_iff_directionCarrier_subset
    (w : PlowDimRepresentedHyperplaneIndex K F (n + 2)) :
    C.regularIncidenceNontransverseViewBad (K := K) (F := F) w ↔
      C.chart.directionCarrier ⊆
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).directionCarrier := by
  classical
  unfold regularIncidenceNontransverseViewBad thirdTransverse
  tauto

omit [DecidableEq F] [Fintype Fˣ] in
/-- The first represented chart direction is nonzero. -/
theorem chart_firstDirection_ne_zero :
    C.chart.direction (0 : Fin (n + 1)) ≠ 0 := by
  intro hzero
  have hemb_ne :
      embeddedSubfieldVector (K := K) (F := F)
        (C.chart.direction (0 : Fin (n + 1))) ≠ 0 :=
    C.chart.independent.ne_zero (0 : Fin (n + 1))
  exact hemb_ne (by simp [hzero])

omit [DecidableEq F] [Fintype Fˣ] in
/--
The embedded first represented chart direction lies in the chart direction carrier.  This is
the nonzero direction used to reduce the bad event of Lemma 7.1 to Proposition 3.2.
-/
theorem embedded_chart_firstDirection_mem_directionCarrier :
    embeddedSubfieldVector (K := K) (F := F)
        (C.chart.direction (0 : Fin (n + 1))) ∈ C.chart.directionCarrier := by
  refine ⟨Pi.single (0 : Fin (n + 1)) (1 : F), ?_⟩
  ext q
  unfold SubfieldAffineFlat.directionVector subfieldCoordinateCombination embeddedSubfieldVector
  trans
    ((Pi.single (0 : Fin (n + 1)) (1 : F) : Fin (n + 1) → F) (0 : Fin (n + 1))) *
      algebraMap K F (C.chart.direction (0 : Fin (n + 1)) q)
  · exact
      Finset.sum_eq_single (0 : Fin (n + 1))
        (fun x _hx hx => by
          have hsingle :
              (Pi.single (0 : Fin (n + 1)) (1 : F) : Fin (n + 1) → F) x = 0 :=
            Pi.single_eq_of_ne (M := fun _ : Fin (n + 1) => F) hx (1 : F)
          exact mul_eq_zero_of_left hsingle _)
        (by simp)
  · simp

omit [DecidableEq F] [Fintype Fˣ] in
/--
Equation (3) of Lemma 7.1 (Moshkovitz–Raz), third-hyperplane form: for `1 ≤ n`, a uniformly
random represented third hyperplane is non-transverse to the chart `a = s₁ ∩ s₂` with
probability at most `1 / |K|`.

A non-transverse hyperplane contains the whole chart direction carrier, in particular the
first chart direction, and Proposition 3.2
(`eventProb_plowDimRepresentedHyperplaneIndex_contains_fixed_nonzero_le_inv_card`) bounds the
probability of containing a fixed nonzero direction by `1 / |K|`.
-/
theorem eventProb_regularIncidenceNontransverseViewBad_le_inv_card :
    1 ≤ n →
    eventProb (C.regularIncidenceNontransverseViewBad (K := K) (F := F)) ≤
      1 / (Fintype.card K : ℝ) := by
  intro hn
  classical
  let u : Fin (n + 3) → K := C.chart.direction (0 : Fin (n + 1))
  have hu_ne : u ≠ 0 := C.chart_firstDirection_ne_zero (K := K) (F := F)
  have hbad_le :
      eventProb (C.regularIncidenceNontransverseViewBad (K := K) (F := F)) ≤
        eventProb (fun w : PlowDimRepresentedHyperplaneIndex K F (n + 2) =>
          embeddedSubfieldVector (K := K) (F := F) u ∈
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).directionCarrier) := by
    apply eventProb_mono
    intro w hbad
    have hsubset :
        C.chart.directionCarrier ⊆
          (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).directionCarrier :=
      (C.regularIncidenceNontransverseViewBad_iff_directionCarrier_subset
        (K := K) (F := F) w).1 hbad
    exact hsubset
      (by
        change embeddedSubfieldVector (K := K) (F := F)
            (C.chart.direction (0 : Fin (n + 1))) ∈ C.chart.directionCarrier
        exact C.embedded_chart_firstDirection_mem_directionCarrier (K := K) (F := F))
  exact hbad_le.trans
    (by
      simpa [plowDimFixedCoreSection8Hyperplane, u] using
        eventProb_plowDimRepresentedHyperplaneIndex_contains_fixed_nonzero_le_inv_card
          (K := K) (F := F) (k := n + 2) u hu_ne)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Equation (3) of Lemma 7.1, incidence-sample form: for `1 ≤ n`, the bad event on samples of
`regularIncidence` has probability at most `1 / |K|`.  The third-hyperplane component of
`regularIncidence` is uniform because every view fiber has cardinality `|F|^n`, so the
third-hyperplane bound transfers to incidence samples.
-/
theorem eventProb_regularIncidenceNontransverseBad_le_inv_card :
    1 ≤ n →
    eventProb (C.regularIncidenceNontransverseBad (K := K) (F := F)) ≤
      1 / (Fintype.card K : ℝ) := by
  intro hn
  classical
  have : Nonempty (PlowDimRepresentedHyperplaneIndex K F (n + 2)) :=
    plowDimRepresentedHyperplaneIndex_nonempty (K := K) (F := F) (k := n + 2)
  calc
    eventProb (C.regularIncidenceNontransverseBad (K := K) (F := F))
        =
          eventProb
            (C.regularIncidenceNontransverseViewBad (K := K) (F := F)) := by
          exact
            IncidenceSampler.Incidence.viewSample_viewMarginalUniform
              (regularIncidence (K := K) (F := F) C)
              (regularIncidence_viewFiberNonempty (K := K) (F := F) C)
              (regularIncidenceViewFiberCard (F := F) (n := n))
              (regularIncidence_hViewCard (K := K) (F := F) C)
              (C.regularIncidenceNontransverseViewBad (K := K) (F := F))
    _ ≤ 1 / (Fintype.card K : ℝ) :=
          C.eventProb_regularIncidenceNontransverseViewBad_le_inv_card
            (K := K) (F := F) hn

/--
The chart-point multiplicity `|frames| · |F|^(n+2)` given by the frame/base decomposition of
represented hyperplanes: for each chart point `a`, the number of represented third-hyperplane
indices whose carrier contains the ambient point `C.point a`.
-/
def regularIncidenceNonbadPointMultiplicity : ℕ :=
  Fintype.card (PlowDimRepresentedHyperplaneFrame K F (n + 2)) *
    Fintype.card F ^ (n + 2)

omit [DecidableEq F] [Fintype Fˣ] in
/--
The incidence sampler `regularIncidence` has
`|F|^(n+1) * regularIncidenceNonbadPointMultiplicity` samples.

Each represented third hyperplane has `|F|^n` chart points over it, and represented third
hyperplanes decompose into an ordered frame and an affine base.
-/
theorem regularIncidence_viewSample_card_eq_chartPoint_mul_fixedPointMultiplicity :
    Fintype.card ((regularIncidence (K := K) (F := F) C).ViewSample) =
      Fintype.card (ManifoldAmbient F (n + 1)) *
        regularIncidenceNonbadPointMultiplicity (K := K) (F := F) (n := n) := by
  classical
  have hview :
      Fintype.card ((regularIncidence (K := K) (F := F) C).ViewSample) =
        Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 2)) *
          Fintype.card F ^ n := by
    change
      Fintype.card
          (Sigma fun w : PlowDimRepresentedHyperplaneIndex K F (n + 2) =>
            (regularIncidence (K := K) (F := F) C).ViewFiber w) =
        Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 2)) *
          Fintype.card F ^ n
    calc
      Fintype.card
          (Sigma fun w : PlowDimRepresentedHyperplaneIndex K F (n + 2) =>
            (regularIncidence (K := K) (F := F) C).ViewFiber w) =
          ∑ w : PlowDimRepresentedHyperplaneIndex K F (n + 2),
            Fintype.card ((regularIncidence (K := K) (F := F) C).ViewFiber w) := by
            exact Fintype.card_sigma
      _ =
          ∑ _w : PlowDimRepresentedHyperplaneIndex K F (n + 2),
            Fintype.card F ^ n := by
            apply Finset.sum_congr rfl
            intro w _hw
            exact regularIncidence_hViewCard (K := K) (F := F) C w
      _ =
          Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 2)) *
            Fintype.card F ^ n := by
            simp [Finset.sum_const, Nat.mul_comm]
  have hpoint :
      Fintype.card (ManifoldAmbient F (n + 1)) = Fintype.card F ^ (n + 1) := by
    simp [ManifoldAmbient, Fintype.card_fin]
  rw [hview,
    card_plowDimRepresentedHyperplaneIndex_eq_frame_mul_base
      (K := K) (F := F) (k := n + 2),
    hpoint, regularIncidenceNonbadPointMultiplicity]
  let M := Fintype.card (PlowDimRepresentedHyperplaneFrame K F (n + 2))
  let q := Fintype.card F
  have hpows : q ^ ((n + 2) + 1) * q ^ n = q ^ (n + 1) * q ^ (n + 2) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  change (M * q ^ ((n + 2) + 1)) * q ^ n = q ^ (n + 1) * (M * q ^ (n + 2))
  calc
    (M * q ^ ((n + 2) + 1)) * q ^ n =
        M * (q ^ ((n + 2) + 1) * q ^ n) := by
        ring
    _ = M * (q ^ (n + 1) * q ^ (n + 2)) := by
        rw [hpows]
    _ = q ^ (n + 1) * (M * q ^ (n + 2)) := by
        ring

omit [Fintype Fˣ] in
/--
For a fixed chart point, the good incidence samples over that point inject into the represented
third hyperplanes whose carrier contains the corresponding ambient point, so there are at most
`regularIncidenceNonbadPointMultiplicity` of them.  The fixed-point count comes from
`PCP.MRLowDegree.Section7.Hyperplane.PointProbability`.
-/
theorem regularIncidence_nonbadPointFiber_card_le_fixedPointMultiplicity
    (point : ManifoldAmbient F (n + 1)) :
    (nonbadFiberPreimageFinset
      (C.regularIncidenceNontransverseBad (K := K) (F := F))
      (regularIncidence (K := K) (F := F) C).viewSamplePoint point).card ≤
        regularIncidenceNonbadPointMultiplicity (K := K) (F := F) (n := n) := by
  classical
  let I := regularIncidence (K := K) (F := F) C
  let bad := C.regularIncidenceNontransverseBad (K := K) (F := F)
  let encode :
      {sample : I.ViewSample // ¬ bad sample ∧ I.viewSamplePoint sample = point} →
        {w : PlowDimRepresentedHyperplaneIndex K F (n + 2) //
          C.point point ∈
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier} :=
    fun sample =>
      ⟨sample.1.1, by
        have htrans : C.thirdTransverse sample.1.1 := by
          by_contra hnottrans
          exact sample.2.1 (by
            simpa [bad, regularIncidenceNontransverseBad, regularIncidenceNontransverseViewBad]
              using hnottrans)
        have hcut :
            I.viewSamplePoint sample.1 ∈
              (C.thirdCoordinateCutOfTransverseDirection
                (K := K) (F := F) sample.1.1 htrans).carrier :=
          C.mem_thirdCoordinateCutOfTransverseDirection_of_mem_thirdIncidenceCut
            (K := K) (F := F) htrans sample.1.2.2
        have hmem :
            C.point (I.viewSamplePoint sample.1) ∈
              (plowDimFixedCoreSection8Hyperplane
                (K := K) (F := F) sample.1.1).carrier :=
          C.point_mem_third_of_mem_thirdCoordinateCutOfTransverseDirection
            (K := K) (F := F) (w := sample.1.1) (htrans := htrans) hcut
        simpa [sample.2.2] using hmem⟩
  have hencode_inj : Function.Injective encode := by
    intro s t hst
    apply Subtype.ext
    cases s with
    | mk sample hs =>
      cases t with
      | mk sample' ht =>
        cases sample with
        | mk w a =>
          cases sample' with
          | mk w' a' =>
            have hw : w = w' := congrArg Subtype.val hst
            subst hw
            have ha : a = a' := by
              apply Subtype.ext
              exact hs.2.trans ht.2.symm
            subst ha
            rfl
  have hfinite :
      (nonbadFiberPreimageFinset bad I.viewSamplePoint point).card =
        Fintype.card {sample : I.ViewSample // ¬ bad sample ∧ I.viewSamplePoint sample = point} := by
    unfold nonbadFiberPreimageFinset
    rw [Fintype.card_subtype]
    congr 1
    ext sample
    simp
  rw [hfinite]
  exact
    (Fintype.card_le_of_injective encode hencode_inj).trans
      (le_of_eq
        (by
          simpa [plowDimFixedCoreSection8Hyperplane, regularIncidenceNonbadPointMultiplicity]
            using
              card_plowDimRepresentedHyperplaneIndex_carrier_contains_point
                (K := K) (F := F) (k := n + 2) (C.point point)))

omit [Fintype Fˣ] in
/--
Localized chart-point marginal for Lemma 7.1: for `1 ≤ n`, the chart point of a sample of
`regularIncidence` that is not bad has a marginal dominated by the uniform distribution.

The paper proves this by averaging the good intersections `s₃ ∩ a`.  The formal proof uses the
equivalent finite count: a good sample over a fixed chart point injects into represented third
hyperplanes through the corresponding ambient point, and that incidence count is exact by the
frame/base decomposition in `PCP.MRLowDegree.Section7.Hyperplane.PointProbability`.
-/
theorem regularIncidenceNonbadPointMarginal :
    1 ≤ n →
    NonbadPointMarginalDomination
      (C.regularIncidenceNontransverseBad (K := K) (F := F))
      (regularIncidence (K := K) (F := F) C).viewSamplePoint := by
  intro hn
  classical
  exact
    nonbadPointMarginalDomination_of_card_nonbad_fiber_le_expected
      (C.regularIncidenceNontransverseBad (K := K) (F := F))
      (regularIncidence (K := K) (F := F) C).viewSamplePoint
      (regularIncidenceNonbadPointMultiplicity (K := K) (F := F) (n := n))
      (C.regularIncidence_viewSample_card_eq_chartPoint_mul_fixedPointMultiplicity
        (K := K) (F := F))
      (C.regularIncidence_nonbadPointFiber_card_le_fixedPointMultiplicity
        (K := K) (F := F))

omit [DecidableEq F] [Fintype Fˣ] in
/--
In `regularIncidence`, the chart point of a sample whose third hyperplane is transverse lies in
that third represented hyperplane.  This recovers the paper's incidence relation from the
chart cut on transverse hyperplanes.
-/
theorem regularIncidence_spotPoint_mem_third_of_thirdTransverse
    (sample : (regularIncidence (K := K) (F := F) C).ViewSample)
    (htrans : C.thirdTransverse sample.1) :
    C.point ((regularIncidence (K := K) (F := F) C).viewSamplePoint sample) ∈
      (plowDimFixedCoreSection8Hyperplane
        (K := K) (F := F) sample.1).carrier := by
  have hcut :
      (regularIncidence (K := K) (F := F) C).viewSamplePoint sample ∈
        (C.thirdCoordinateCutOfTransverseDirection
          (K := K) (F := F) sample.1 htrans).carrier :=
    C.mem_thirdCoordinateCutOfTransverseDirection_of_mem_thirdIncidenceCut
      (K := K) (F := F) htrans sample.2.2
  exact
    C.point_mem_third_of_mem_thirdCoordinateCutOfTransverseDirection
      (K := K) (F := F) (w := sample.1) (htrans := htrans) hcut

/--
A localized incidence fibration on `regularIncidence` from a bad event with probability at most
`β`, a proof that good samples are transverse, and a bound on the good point fibers.  View
regularity and the membership of good chart points in the third hyperplane are proved from the
definition of `regularIncidence`.
-/
def regularIncidence_toLocalizedFiberBadFibration_of_nonbadPointCounting
    {β : ℝ}
    (bad : (regularIncidence (K := K) (F := F) C).ViewSample → Prop)
    (hbad : eventProb bad ≤ β)
    (htrans :
      ∀ sample : (regularIncidence (K := K) (F := F) C).ViewSample,
        ¬ bad sample → C.thirdTransverse sample.1)
    (nonbadPointMultiplicity : ℕ)
    (total_card :
      Fintype.card ((regularIncidence (K := K) (F := F) C).ViewSample) =
        Fintype.card (ManifoldAmbient F (n + 1)) * nonbadPointMultiplicity)
    (nonbad_point_fiber_card_le :
      ∀ point : ManifoldAmbient F (n + 1),
        (nonbadFiberPreimageFinset bad
          (regularIncidence (K := K) (F := F) C).viewSamplePoint point).card ≤
            nonbadPointMultiplicity) :
    C.CommonNeighborLocalizedIncidenceFiberBadFibration β :=
  (CommonNeighborLocalizedRegularIncidenceCounting.toLocalizedFiberBadFibration
    (C := C)
    { I := regularIncidence (K := K) (F := F) C
      thirdNonempty := plowDimRepresentedHyperplaneIndex_nonempty
        (K := K) (F := F) (k := n + 2)
      viewFiberNonempty := regularIncidence_viewFiberNonempty (K := K) (F := F) C
      viewFiberCard := regularIncidenceViewFiberCard (F := F) (n := n)
      hViewCard := regularIncidence_hViewCard (K := K) (F := F) C
      bad := bad
      bad_event_bound := hbad
      nonbadPointMultiplicity := nonbadPointMultiplicity
      total_card := total_card
      nonbad_point_fiber_card_le := nonbad_point_fiber_card_le
      spotPoint_mem_third := by
        intro sample hgood
        exact
          C.regularIncidence_spotPoint_mem_third_of_thirdTransverse
            (K := K) (F := F) sample (htrans sample hgood) })

/--
The chart fibration of Lemma 7.1: for `1 ≤ n`, a localized incidence fibration on
`regularIncidence` with bad event "the third hyperplane is not transverse" and bad-event bound
`1 / |K|`.  It combines `eventProb_regularIncidenceNontransverseBad_le_inv_card`,
`regularIncidenceNonbadPointMarginal`, view regularity of `regularIncidence`, and
`regularIncidence_spotPoint_mem_third_of_thirdTransverse`.
-/
def regularIncidence_toLocalizedFiberBadFibration_of_paper :
    1 ≤ n →
    C.CommonNeighborLocalizedIncidenceFiberBadFibration
      (1 / (Fintype.card K : ℝ)) := by
  intro hn
  classical
  have : Nonempty (PlowDimRepresentedHyperplaneIndex K F (n + 2)) :=
    plowDimRepresentedHyperplaneIndex_nonempty (K := K) (F := F) (k := n + 2)
  exact
    CommonNeighborLocalizedIncidenceFiberBadFibration.ofViewRegularIncidenceNonbadMarginal
      (C := C)
      (regularIncidence (K := K) (F := F) C)
      (regularIncidence_viewFiberNonempty (K := K) (F := F) C)
      (regularIncidenceViewFiberCard (F := F) (n := n))
      (regularIncidence_hViewCard (K := K) (F := F) C)
      (C.regularIncidenceNontransverseBad (K := K) (F := F))
      (C.eventProb_regularIncidenceNontransverseBad_le_inv_card (K := K) (F := F) hn)
      (C.regularIncidenceNonbadPointMarginal (K := K) (F := F) hn)
      (by
        intro sample hgood
        have htrans : C.thirdTransverse sample.1 := by
          by_contra hnottrans
          exact hgood hnottrans
        exact
          C.regularIncidence_spotPoint_mem_third_of_thirdTransverse
            (K := K) (F := F) sample htrans)

/--
A localized incidence fibration on `regularIncidence` whose bad event is `fiberBadGeometry` of a
pair-fiber map `fiber` with dominated marginal, for any `β ≥ 1 / |K|`.  The bad event has
probability at most `1 / |K|` by the chart tangency estimate
`eventProb_incidenceFiberBadGeometry_le_inv_card`; the remaining inputs are the total sample
count, the good point-fiber bound, and the transversality of samples that are not fiber-bad.
-/
def regularIncidence_toLocalizedFiberBadFibration_of_fiberBadNonbadPointCounting
    {β : ℝ}
    (fiber :
      (regularIncidence (K := K) (F := F) C).ViewSample →
        PlowDimFixedCoreSection8PairFiber K F (n + 2))
    (fiber_marginal : PointMarginalDomination fiber)
    (hβ : 1 / (Fintype.card K : ℝ) ≤ β)
    (htrans :
      ∀ sample : (regularIncidence (K := K) (F := F) C).ViewSample,
        ¬ C.fiberBadGeometry (fiber sample) → C.thirdTransverse sample.1)
    (nonbadPointMultiplicity : ℕ)
    (total_card :
      Fintype.card ((regularIncidence (K := K) (F := F) C).ViewSample) =
        Fintype.card (ManifoldAmbient F (n + 1)) * nonbadPointMultiplicity)
    (nonbad_point_fiber_card_le :
      ∀ point : ManifoldAmbient F (n + 1),
        (nonbadFiberPreimageFinset
          (fun sample : (regularIncidence (K := K) (F := F) C).ViewSample =>
            C.fiberBadGeometry (fiber sample))
          (regularIncidence (K := K) (F := F) C).viewSamplePoint point).card ≤
            nonbadPointMultiplicity) :
    C.CommonNeighborLocalizedIncidenceFiberBadFibration β := by
  have hbad :
      eventProb
        (fun sample : (regularIncidence (K := K) (F := F) C).ViewSample =>
          C.fiberBadGeometry (fiber sample)) ≤ β := by
    exact
      (C.eventProb_incidenceFiberBadGeometry_le_inv_card
        (K := K) (F := F) (fiber := fiber) fiber_marginal).trans hβ
  exact
    C.regularIncidence_toLocalizedFiberBadFibration_of_nonbadPointCounting
      (K := K) (F := F)
      (bad := fun sample : (regularIncidence (K := K) (F := F) C).ViewSample =>
        C.fiberBadGeometry (fiber sample))
      hbad htrans nonbadPointMultiplicity total_card nonbad_point_fiber_card_le

end ConcreteRegularIncidence

end PlowDimFixedCoreSection8IntersectionChart

end

end
end PCP.MRLowDegree
