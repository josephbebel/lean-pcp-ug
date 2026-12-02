import PCP.MRAlmostLinear.HonestCompleteness
import PCP.MRAlmostLinear.PowerSubstitution
import PCP.Polynomial.Arithmetization

/-!
# Honest-prover completeness for the Moshkovitz–Raz reader stack (Lemma 7.2), part 2

This file continues `PCP.MRAlmostLinear.HonestCompleteness` (Steps 1–3: the honest manifold
tester, curve, and large-answer reader oracles) toward Lemma 7.2 of Moshkovitz–Raz,
*Sub-constant error probabilistically checkable proof of almost-linear size*:

* **Step 4** (`honestSmallDimensionReaderOracle`): the honest Section 5
  small-dimension reader, built by lifting `Q` through the powered-coordinate
  substitution (`PCP.MRAlmostLinear.ppcptoPowerLift`) to a polynomial `Q*` on the
  `Fin (m * d*)`-indexed powered space, and taking the Step 3
  honest large-answer reader there.
* **Step 5** (`honestFinalTesterOracle`): the honest Section 6 final tester,
  which for every sampled manifold view is the honest small-dimension reader for `Q`'s
  trivariate restriction to that manifold.
* **Step 6** (`honestBalancedCurveReaderOracle`): the honest Section 7
  balanced curve reader, and its completeness theorem
  `lemma72_balancedCurveReader_completeness`, which is Lemma 7.2 of the paper.
* **Step 7** (`lemma72_balancedCurveReader_completeness_of_circuit_satisfiable`): for a
  satisfiable circuit `C`, the honest balanced curve reader is accepted on
  every sample, and its output at the designated tuple positions is a
  satisfying `QSystem` assignment `a` of `C.toQSystem`.
-/

namespace PCP.MRAlmostLinear
section
open DHK DHK.ReedMuller PCP.MRLowDegree

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype F] [DecidableEq F]

/-! ## Step 4 preliminaries: the powered-coordinate lift indexed by `Fin (m * d*)` -/

/--
The powered-coordinate lift of `Q`, reindexed from `Fin m × Fin d*` to the
flat `Fin (m * d*)` index type used by `SmallDimensionReaderOracle`'s
underlying `LargeAnswerReaderOracle`.
-/
def ppcptoPowerLiftFin (m d : ℕ) (Q : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin (m * ppcptoDegreeStar d)) F :=
  MvPolynomial.renameEquiv F
    (finProdFinEquiv : Fin m × Fin (ppcptoDegreeStar d) ≃ Fin (m * ppcptoDegreeStar d))
    (ppcptoPowerLift (K := F) d Q)

/-- Evaluating the flat powered lift at the flat powered embedding recovers
`Q`'s own evaluation. -/
theorem eval_ppcptoPowerLiftFin (m d : ℕ) (Q : MvPolynomial (Fin m) F)
    (hQ : Q.totalDegree ≤ d) (x : PpcptoPoint F m) :
    MvPolynomial.eval (ppcptoPowerEmbeddingFin m d x) (ppcptoPowerLiftFin (F := F) m d Q) =
      MvPolynomial.eval x Q := by
  unfold ppcptoPowerLiftFin
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
  have hcomp :
      (ppcptoPowerEmbeddingFin (F := F) m d x) ∘
          (finProdFinEquiv : Fin m × Fin (ppcptoDegreeStar d) ≃ Fin (m * ppcptoDegreeStar d)) =
        ppcptoPowerEmbedding (K := F) (ppcptoDegreeStar d) x := by
    funext p
    show ppcptoPowerEmbedding (K := F) (ppcptoDegreeStar d) x
        (finProdFinEquiv.symm (finProdFinEquiv p)) = _
    rw [Equiv.symm_apply_apply]
  rw [hcomp]
  exact eval_ppcptoPowerLift (K := F) d Q hQ x

/-- The flat powered lift has total degree at most `m * d*`. -/
theorem ppcptoPowerLiftFin_totalDegree_le (m d : ℕ) (Q : MvPolynomial (Fin m) F)
    (hQ : Q.totalDegree ≤ d) :
    (ppcptoPowerLiftFin (F := F) m d Q).totalDegree ≤ m * ppcptoDegreeStar d := by
  unfold ppcptoPowerLiftFin
  rw [MvPolynomial.totalDegree_renameEquiv]
  have h := ppcptoPowerLift_totalDegree_le (K := F) (σ := Fin m) d Q hQ
  simpa using h

/-! ## Step 4: honest small-dimension reader -/

/--
**The honest Section 5 small-dimension reader.** It lifts `Q` through the
powered-coordinate substitution to `Q*` on the flat `Fin (m * d*)` powered
space, and is the Step 3 honest large-answer reader for `Q*` there.
-/
def honestSmallDimensionReaderOracle {m k : ℕ} (Q : MvPolynomial (Fin m) F) (d : ℕ)
    (hQ : Q.totalDegree ≤ d) (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars) :
    SmallDimensionReaderOracle K F m d k where
  largeOracle :=
    honestLargeAnswerReaderOracle (K := K) (ppcptoPowerLiftFin (F := F) m d Q)
      (m * ppcptoDegreeStar d) (ppcptoPowerLiftFin_totalDegree_le m d Q hQ) scalars hscalars

/-- **Step 4 completeness.** The honest small-dimension reader is accepted for
every input tuple and every randomness. -/
theorem smallDimensionReaderAccepts_honestSmallDimensionReaderOracle
    {m k : ℕ} (Q : MvPolynomial (Fin m) F) (d : ℕ) (hQ : Q.totalDegree ≤ d)
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (input : Fin k → PpcptoPoint F m)
    (rand : SmallDimensionReaderRand K F m d (scalars := scalars)) :
    smallDimensionReaderAccepts (K := K) (F := F) (m := m) (d := d) scalars
      (honestSmallDimensionReaderOracle (K := K) Q d hQ scalars hscalars) input rand :=
  largeAnswerReaderAccepts_honestLargeAnswerReaderOracle (K := K)
    (ppcptoPowerLiftFin (F := F) m d Q) (m * ppcptoDegreeStar d)
    (ppcptoPowerLiftFin_totalDegree_le m d Q hQ) scalars hscalars
    (smallDimensionPoweredInput input) rand

/-- **Step 4 output identity.** The honest small-dimension reader's output on
every forced tuple position is exactly `Q` evaluated at the corresponding
input point. -/
theorem smallDimensionReaderOutput_honestSmallDimensionReaderOracle
    {m k : ℕ} (Q : MvPolynomial (Fin m) F) (d : ℕ) (hQ : Q.totalDegree ≤ d)
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (input : Fin k → PpcptoPoint F m)
    (rand : SmallDimensionReaderRand K F m d (scalars := scalars)) (j : Fin k) :
    smallDimensionReaderOutput (K := K) (F := F) (m := m) (d := d) scalars
      (honestSmallDimensionReaderOracle (K := K) Q d hQ scalars hscalars) input rand j =
      MvPolynomial.eval (input j) Q := by
  show
    largeAnswerReaderOutput (K := K) (F := F) (m := m * ppcptoDegreeStar d)
        (d := m * ppcptoDegreeStar d) scalars
        (honestLargeAnswerReaderOracle (K := K) (ppcptoPowerLiftFin (F := F) m d Q)
          (m * ppcptoDegreeStar d) (ppcptoPowerLiftFin_totalDegree_le m d Q hQ) scalars hscalars)
        (smallDimensionPoweredInput input) rand j =
      MvPolynomial.eval (input j) Q
  rw [largeAnswerReaderOutput_honestLargeAnswerReaderOracle (K := K)
    (ppcptoPowerLiftFin (F := F) m d Q) (m * ppcptoDegreeStar d)
    (ppcptoPowerLiftFin_totalDegree_le m d Q hQ) scalars hscalars
    (smallDimensionPoweredInput input) rand j]
  exact eval_ppcptoPowerLiftFin m d Q hQ (input j)

/-! ## Step 5: honest final tester -/

/--
**The honest Section 6 final tester.** For every sampled manifold view
`(z, y₁, y₂)`, it is the honest small-dimension reader for `Q`'s trivariate
restriction to that manifold.
-/
def honestFinalTesterOracle {m : ℕ} (Q : MvPolynomial (Fin m) F) (d : ℕ) (hQ : Q.totalDegree ≤ d)
    (readerScalars : Fin 2 → F) (hreaderScalars : Function.Injective readerScalars) :
    FinalTesterOracle K F m d readerScalars where
  subspaceReader := fun view =>
    honestSmallDimensionReaderOracle (K := K)
      (manifoldRestrictionPolynomial (F := F) view.1 view.2.1 view.2.2 Q) d
      ((manifoldRestrictionPolynomial_totalDegree_le (F := F) view.1 view.2.1 view.2.2 Q).trans hQ)
      readerScalars hreaderScalars

/-- **Step 5 completeness.** The honest final tester, paired with the honest
point oracle `Q.eval`, is accepted on every sample: both the inner
small-dimension-reader acceptance and the point-consistency equation hold. -/
theorem finalTesterAccepts_honestFinalTesterOracle
    {m : ℕ} (Q : MvPolynomial (Fin m) F) (d : ℕ) (hQ : Q.totalDegree ≤ d)
    (readerScalars : Fin 2 → F) (hreaderScalars : Function.Injective readerScalars)
    (sample : PpcptoPoint F m × Theorem21PointRand K F m ×
      SmallDimensionReaderRand K F 3 d (scalars := readerScalars)) :
    finalTesterAccepts (K := K) (F := F) (m := m) readerScalars
      (fun x => MvPolynomial.eval x Q)
      (honestFinalTesterOracle (K := K) Q d hQ readerScalars hreaderScalars) sample := by
  refine ⟨smallDimensionReaderAccepts_honestSmallDimensionReaderOracle
    (manifoldRestrictionPolynomial (F := F)
      (manifoldNonzeroView (K := K) (F := F) (m := m)
        (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))).1
      (manifoldNonzeroView (K := K) (F := F) (m := m)
        (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))).2.1
      (manifoldNonzeroView (K := K) (F := F) (m := m)
        (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))).2.2
      Q) d
    ((manifoldRestrictionPolynomial_totalDegree_le (F := F)
      (manifoldNonzeroView (K := K) (F := F) (m := m)
        (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))).1
      (manifoldNonzeroView (K := K) (F := F) (m := m)
        (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))).2.1
      (manifoldNonzeroView (K := K) (F := F) (m := m)
        (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))).2.2
      Q).trans hQ)
    readerScalars hreaderScalars _ sample.2.2, ?_⟩
  show
    smallDimensionReaderOutput (K := K) (F := F) (m := 3) (d := d) (k := 1) readerScalars
        (honestSmallDimensionReaderOracle (K := K)
          (manifoldRestrictionPolynomial (F := F)
            (manifoldNonzeroView (K := K) (F := F) (m := m)
              (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))).1
            (manifoldNonzeroView (K := K) (F := F) (m := m)
              (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))).2.1
            (manifoldNonzeroView (K := K) (F := F) (m := m)
              (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))).2.2
            Q) d
          ((manifoldRestrictionPolynomial_totalDegree_le (F := F)
            (manifoldNonzeroView (K := K) (F := F) (m := m)
              (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))).1
            (manifoldNonzeroView (K := K) (F := F) (m := m)
              (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))).2.1
            (manifoldNonzeroView (K := K) (F := F) (m := m)
              (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))).2.2
            Q).trans hQ)
          readerScalars hreaderScalars)
        (fun _ : Fin 1 =>
          manifoldNonzeroParam (K := K) (F := F) (m := m)
            (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1)))
        sample.2.2 0 =
      MvPolynomial.eval sample.1 Q
  rw [smallDimensionReaderOutput_honestSmallDimensionReaderOracle]
  show
    MvPolynomial.eval
        (manifoldParam (manifoldNonzeroToFull (K := K) (F := F) (m := m)
          (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))))
        (manifoldRestrictionPolynomial (F := F)
          (manifoldNonzeroToFull (K := K) (F := F) (m := m)
            (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))).2.z
          (manifoldNonzeroToFull (K := K) (F := F) (m := m)
            (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))).2.y₁
          (manifoldNonzeroToFull (K := K) (F := F) (m := m)
            (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))).2.y₂
          Q) =
      MvPolynomial.eval sample.1 Q
  rw [eval_manifoldRestrictionPolynomial_manifoldParam
    (manifoldNonzeroToFull (K := K) (F := F) (m := m)
      (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))) Q]
  congr 1
  congr 1
  exact manifoldNonzeroQuery_theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1)

/-! ## Step 6: honest balanced curve reader -/

/-- Degree bound for the honest per-curve univariate restriction, shared by
the Step 6 oracle and its completeness proof. -/
theorem honestBalancedCurveReader_curveRestriction_totalDegree_le
    {m d k : ℕ} (Q : MvPolynomial (Fin m) F) (hQ : Q.totalDegree ≤ d)
    (curveScalars : Fin (k + 1) → F) (hcurve : Function.Injective curveScalars)
    (nodePoint : Fin (k + 1) → PpcptoPoint F m) :
    (ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) curveScalars nodePoint Q).totalDegree ≤
      k * d := by
  have hle :=
    ppcptoCurveRestriction_totalDegree_le (K := F) (ι := Fin (k + 1)) (σ := Fin m)
      (Finset.univ : Finset (Fin (k + 1))) curveScalars nodePoint hcurve.injOn Q
  have hcard : (Finset.univ : Finset (Fin (k + 1))).card - 1 = k := by simp
  rw [hcard] at hle
  calc
    (ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) curveScalars nodePoint Q).totalDegree ≤
        Q.totalDegree * k := hle
    _ ≤ d * k := Nat.mul_le_mul_right k hQ
    _ = k * d := Nat.mul_comm d k

/--
**The honest Section 7 balanced curve reader**, assembled from the honest point
oracle `Q.eval`, the Step 5 honest final tester, and, for each curve node
tuple, the Step 4 honest small-dimension reader for `Q`'s univariate
restriction along the interpolating curve through that tuple.
-/
def honestBalancedCurveReaderOracle {m d k : ℕ} (Q : MvPolynomial (Fin m) F)
    (hQ : Q.totalDegree ≤ d)
    (testerScalars : Fin 2 → F) (htester : Function.Injective testerScalars)
    (curveScalars : Fin (k + 1) → F) (hcurve : Function.Injective curveScalars)
    (curveReaderScalars : Fin (k + 2) → F) (hreader : Function.Injective curveReaderScalars) :
    BalancedCurveReaderOracle K F m d k testerScalars curveReaderScalars where
  pointOracle := fun x => MvPolynomial.eval x Q
  finalOracle := honestFinalTesterOracle (K := K) Q d hQ testerScalars htester
  curveReader := fun nodePoint =>
    honestSmallDimensionReaderOracle (K := K) (m := 1) (k := k + 1)
      (ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) curveScalars nodePoint Q)
      (k * d)
      (honestBalancedCurveReader_curveRestriction_totalDegree_le Q hQ curveScalars hcurve nodePoint)
      curveReaderScalars hreader

/--
**Lemma 7.2 (completeness of the balanced curve reader).** For a polynomial `Q` of total degree
at most `d` and injective scalar families, there is a balanced curve reader oracle (namely
`honestBalancedCurveReaderOracle`) that, for every tuple/anchor family and every sample, is
accepted and outputs `Q` evaluated at the tuple points.
-/
theorem lemma72_balancedCurveReader_completeness
    {m d k : ℕ} (Q : MvPolynomial (Fin m) F) (hQ : Q.totalDegree ≤ d)
    (testerScalars : Fin 2 → F) (htester : Function.Injective testerScalars)
    (curveScalars : Fin (k + 1) → F) (hcurve : Function.Injective curveScalars)
    (curveReaderScalars : Fin (k + 2) → F) (hreader : Function.Injective curveReaderScalars) :
    ∃ O : BalancedCurveReaderOracle K F m d k testerScalars curveReaderScalars,
      ∀ {N : ℕ} (tuplePoint : Fin N → Fin k → PpcptoPoint F m)
        (anchorPoint : Fin N → PpcptoPoint F m)
        (sample : Fin N × BalancedCurveReaderRand K F m
          (curveScalars := curveScalars) testerScalars curveReaderScalars d),
        balancedCurveReaderAccepts (K := K) (F := F) (m := m) (d := d) (k := k) (N := N)
            curveScalars testerScalars curveReaderScalars O tuplePoint anchorPoint sample ∧
          balancedCurveReaderOutput (K := K) (F := F) (m := m) (d := d) (k := k) (N := N)
              curveScalars testerScalars curveReaderScalars O tuplePoint anchorPoint sample =
            fun j => MvPolynomial.eval (tuplePoint sample.1 j) Q := by
  refine ⟨honestBalancedCurveReaderOracle (K := K) Q hQ testerScalars htester
    curveScalars hcurve curveReaderScalars hreader, ?_⟩
  intro N tuplePoint anchorPoint sample
  set nodePoint := ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1 with hnodePoint
  set curvePoint :=
    ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1))) curveScalars nodePoint
      (sample.2.1.1 0) with hcurvePoint
  have hcurveInput :
      ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0) (Fin.last k) =
        (fun _ : Fin 1 => sample.2.1.1 0) :=
    ppcptoCurveReaderScalarInput_check curveScalars (sample.2.1.1 0)
  constructor
  · refine ⟨finalTesterAccepts_honestFinalTesterOracle Q d hQ testerScalars htester
      (curvePoint, sample.2.2.1),
      smallDimensionReaderAccepts_honestSmallDimensionReaderOracle
        (ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) curveScalars nodePoint Q)
        (k * d)
        (honestBalancedCurveReader_curveRestriction_totalDegree_le Q hQ curveScalars hcurve nodePoint)
        curveReaderScalars hreader _ sample.2.2.2, ?_⟩
    show smallDimensionReaderOutput (K := K) (F := F) (m := 1) (d := k * d) (k := k + 1)
        curveReaderScalars
        (honestSmallDimensionReaderOracle (K := K) (m := 1) (k := k + 1)
          (ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) curveScalars nodePoint Q)
          (k * d)
          (honestBalancedCurveReader_curveRestriction_totalDegree_le Q hQ curveScalars hcurve nodePoint)
          curveReaderScalars hreader)
        (ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0)) sample.2.2.2 (Fin.last k) =
      MvPolynomial.eval curvePoint Q
    rw [smallDimensionReaderOutput_honestSmallDimensionReaderOracle, hcurveInput]
    show MvPolynomial.eval (fun _ : Fin 1 => sample.2.1.1 0)
        (ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) curveScalars nodePoint Q) =
      MvPolynomial.eval curvePoint Q
    rw [eval_ppcptoCurveRestriction]
  · funext j
    show smallDimensionReaderOutput (K := K) (F := F) (m := 1) (d := k * d) (k := k + 1)
        curveReaderScalars
        (honestSmallDimensionReaderOracle (K := K) (m := 1) (k := k + 1)
          (ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) curveScalars nodePoint Q)
          (k * d)
          (honestBalancedCurveReader_curveRestriction_totalDegree_le Q hQ curveScalars hcurve nodePoint)
          curveReaderScalars hreader)
        (ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0)) sample.2.2.2 (Fin.castSucc j) =
      MvPolynomial.eval (tuplePoint sample.1 j) Q
    rw [smallDimensionReaderOutput_honestSmallDimensionReaderOracle,
      ppcptoCurveReaderScalarInput_forced, eval_ppcptoCurveRestriction]
    congr 1
    congr 1
    rw [hnodePoint]
    rw [ppcptoInterpolatingCurve_eval_node (Finset.univ : Finset (Fin (k + 1))) curveScalars
      (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1) hcurve.injOn (Finset.mem_univ _)]
    exact ppcptoBalancedNodePoint_forced tuplePoint anchorPoint sample.1 j

/-! ## Step 7: completeness from a satisfiable circuit -/

/-- The coordinatewise image under `algebraMap` of a `ZMod p`-valued point in `F^m`. -/
def ppcptoValToF (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F] {m : ℕ}
    (x : Fin m → ZMod p) : PpcptoPoint F m :=
  fun j => algebraMap (ZMod p) F (x j)

/-- Evaluation commutes with `MvPolynomial.map (algebraMap (ZMod p) F)`: mapping `Q` to `F` and
evaluating at the image of `x` gives the image of `Q(x)`. This decodes the honest oracle's
`F`-valued answers back to `ZMod p` values. -/
theorem ppcptoEval_map_algebraMap_comp {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {m : ℕ} (Q : MvPolynomial (Fin m) (ZMod p)) (x : Fin m → ZMod p) :
    MvPolynomial.eval (ppcptoValToF p F x) (MvPolynomial.map (algebraMap (ZMod p) F) Q) =
      algebraMap (ZMod p) F (MvPolynomial.eval x Q) := by
  have h1 : MvPolynomial.eval x Q = Q.eval₂ (RingHom.id (ZMod p)) x :=
    (MvPolynomial.eval₂_id (g := x) Q).symm
  show MvPolynomial.eval (fun j => algebraMap (ZMod p) F (x j))
      (MvPolynomial.map (algebraMap (ZMod p) F) Q) = _
  rw [h1, MvPolynomial.hom_eval₂, RingHom.comp_id, MvPolynomial.eval₂_eq_eval_map]

/--
**Honest balanced-curve-reader completeness from a satisfiable circuit.**

For a satisfiable circuit `C`, `PCP.exists_lowDegreePolynomial_of_circuit_satisfiable`
produces an injective grid embedding `E`, a polynomial `Q` over `ZMod p` of total degree at most
`m (|H| - 1)`, and a satisfying `QSystem` assignment `a` of `C.toQSystem`, with `Q`
equal to `a i` at every designated grid point `E i`. Mapping `Q` into
the field `F` and applying `lemma72_balancedCurveReader_completeness` gives a
`BalancedCurveReaderOracle` that:

1. is accepted on every sample, for every tuple/anchor family, with output `Q` at the tuple
   points;
2. at the tuple built from `E`, outputs the satisfying assignment `a` (mapped into `F`).

The theorem returns `E`, `Q` and `a` together with the fact that `a` satisfies `C.toQSystem`.
-/
theorem lemma72_balancedCurveReader_completeness_of_circuit_satisfiable
    {p n : ℕ} [Fact p.Prime] (C : PCP.Circuit n) (hsat : C.Satisfiable)
    (H : Finset (ZMod p)) (m : ℕ) (hgrid : 2 * C.m ≤ H.card ^ m)
    (F : Type*) [Field F] [Algebra (ZMod p) F] [Fintype F] [DecidableEq F]
    (testerScalars : Fin 2 → F) (htester : Function.Injective testerScalars)
    (curveScalars : Fin (2 * C.m + 1) → F) (hcurve : Function.Injective curveScalars)
    (curveReaderScalars : Fin (2 * C.m + 2) → F)
    (hreader : Function.Injective curveReaderScalars) :
    ∃ (E : Fin (2 * C.m) ↪ (Fin m → H)) (Q : MvPolynomial (Fin m) (ZMod p))
      (a : Fin (2 * C.m) → ZMod p)
      (O : BalancedCurveReaderOracle (ZMod p) F m (m * (H.card - 1)) (2 * C.m)
        testerScalars curveReaderScalars),
      (C.toQSystem (p := p)).fullySat a ∧
      (∀ i, MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val (E i)) Q = a i) ∧
      (∀ {N : ℕ} (tuplePoint : Fin N → Fin (2 * C.m) → PpcptoPoint F m)
        (anchorPoint : Fin N → PpcptoPoint F m)
        (sample : Fin N × BalancedCurveReaderRand (ZMod p) F m
          (curveScalars := curveScalars) testerScalars curveReaderScalars (m * (H.card - 1))),
        balancedCurveReaderAccepts (K := ZMod p) (F := F) (m := m) (d := m * (H.card - 1))
            (k := 2 * C.m) (N := N) curveScalars testerScalars curveReaderScalars O
            tuplePoint anchorPoint sample ∧
          balancedCurveReaderOutput (K := ZMod p) (F := F) (m := m) (d := m * (H.card - 1))
              (k := 2 * C.m) (N := N) curveScalars testerScalars curveReaderScalars O
              tuplePoint anchorPoint sample =
            fun j => MvPolynomial.eval (tuplePoint sample.1 j)
              (MvPolynomial.map (algebraMap (ZMod p) F) Q)) ∧
      (∀ sample : Fin 1 × BalancedCurveReaderRand (ZMod p) F m
          (curveScalars := curveScalars) testerScalars curveReaderScalars (m * (H.card - 1)),
        balancedCurveReaderOutput (K := ZMod p) (F := F) (m := m) (d := m * (H.card - 1))
            (k := 2 * C.m) (N := 1) curveScalars testerScalars curveReaderScalars O
            (fun _ : Fin 1 => fun i : Fin (2 * C.m) =>
              ppcptoValToF p F (DHK.ReedMuller.LDE.GridPoint.val (E i)))
            (fun _ : Fin 1 => (fun _ : Fin m => (0 : F)))
            sample =
          fun i => algebraMap (ZMod p) F (a i)) := by
  classical
  obtain ⟨E, Q, a, hfullysat, hQdeg, hQeval⟩ :=
    PCP.exists_lowDegreePolynomial_of_circuit_satisfiable C hsat H m hgrid
  set Qf : MvPolynomial (Fin m) F := MvPolynomial.map (algebraMap (ZMod p) F) Q with hQf
  have hQfdeg : Qf.totalDegree ≤ m * (H.card - 1) := by
    have hmap : Qf.totalDegree ≤ Q.totalDegree := by
      rw [hQf]
      unfold MvPolynomial.totalDegree
      exact Finset.sup_mono (MvPolynomial.support_map_subset (algebraMap (ZMod p) F) Q)
    exact hmap.trans hQdeg
  obtain ⟨O, hO⟩ :=
    lemma72_balancedCurveReader_completeness (K := ZMod p) (F := F) Qf hQfdeg
      testerScalars htester curveScalars hcurve curveReaderScalars hreader
  refine ⟨E, Q, a, O, hfullysat, hQeval, ?_, ?_⟩
  · intro N tuplePoint anchorPoint sample
    obtain ⟨hacc, hout⟩ := hO tuplePoint anchorPoint sample
    exact ⟨hacc, hout⟩
  · intro sample
    have hout :=
      (hO (N := 1)
        (fun _ : Fin 1 => fun i : Fin (2 * C.m) =>
          ppcptoValToF p F (DHK.ReedMuller.LDE.GridPoint.val (E i)))
        (fun _ : Fin 1 => (fun _ : Fin m => (0 : F))) sample).2
    rw [hout]
    funext j
    rw [hQf]
    rw [ppcptoEval_map_algebraMap_comp Q (DHK.ReedMuller.LDE.GridPoint.val (E j))]
    congr 1
    exact hQeval j

end

end
end PCP.MRAlmostLinear
