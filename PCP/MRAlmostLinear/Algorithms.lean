import PCP.MRAlmostLinear.PointCertificate
import PCP.MRAlmostLinear.Reader.Soundness

/-!
# Testers and readers of the Moshkovitz–Raz almost-linear PCP

This module gives concrete Lean predicates for the tester and reader algorithms of
Moshkovitz–Raz (MR), *Sub-constant error probabilistically checkable proof of almost-linear
size*: the large-answer tester and reader, the small-dimension reader, the final tester and the
balanced curve reader.  The soundness theorems in `PCP.MRAlmostLinear.Statements` are stated for
these predicates rather than for arbitrary acceptance/output relations.
-/

namespace PCP.MRAlmostLinear
section
open DHK

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

/-- Ambient points in `F^m`. -/
abbrev PpcptoPoint (F : Type*) (m : ℕ) := Fin m → F

/-- The first `k` forced scalar nodes among the `k+1` curve nodes. -/
def ppcptoForcedScalars {F : Type*} [DecidableEq F] {k : ℕ}
    (scalars : Fin (k + 1) → F) : Finset F :=
  Finset.univ.image fun j : Fin k => scalars (Fin.castSucc j)

/-- The forced scalar set has exactly the first `k` scalar nodes. -/
theorem ppcptoForcedScalars_card {F : Type*} [DecidableEq F] {k : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars) :
    (ppcptoForcedScalars scalars).card = k := by
  classical
  unfold ppcptoForcedScalars
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact Fin.castSucc_injective k (hscalars hij)

/-- Under the paper's `k < |F|` hypothesis, the non-forced scalar type is nonempty. -/
theorem ppcptoForcedScalars_card_lt {F : Type*} [DecidableEq F] [Fintype F] {k : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (hk_card : k < Fintype.card F) :
    (ppcptoForcedScalars scalars).card < Fintype.card F := by
  rw [ppcptoForcedScalars_card scalars hscalars]
  exact hk_card

/-- Under `k < |F|`, there is at least one scalar outside the forced curve nodes. -/
theorem ppcptoNonForcedScalars_nonempty
    {F : Type*} [Fintype F] [DecidableEq F] {k : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (hk_card : k < Fintype.card F) :
    Nonempty {t : F // t ∉ ppcptoForcedScalars scalars} := by
  by_contra hnone
  have hall : ∀ t : F, t ∈ ppcptoForcedScalars scalars := by
    intro t
    by_contra ht
    exact hnone ⟨t, ht⟩
  have hforced_univ : ppcptoForcedScalars scalars = (Finset.univ : Finset F) := by
    ext t
    simp [hall t]
  have hcard_lt := ppcptoForcedScalars_card_lt scalars hscalars hk_card
  rw [hforced_univ, Finset.card_univ] at hcard_lt
  exact (lt_irrefl _ hcard_lt).elim

/-- The concrete one-coordinate non-forced scalar type is nonempty under `k < |F|`. -/
theorem ppcptoNonForcedScalarPoint_nonempty
    {F : Type*} [Fintype F] [DecidableEq F] {k : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (hk_card : k < Fintype.card F) :
    Nonempty (PpcptoCurveBadScalars.NonForcedScalar (K := F)
      (ppcptoForcedScalars scalars)) := by
  rcases ppcptoNonForcedScalars_nonempty scalars hscalars hk_card with ⟨t, ht⟩
  exact ⟨⟨fun _ : Fin 1 => t, by simpa using ht⟩⟩

/-- Node data for the `i`-th tuple of a balanced family: node `j < k` is the `j`-th point of
tuple `i`, and the last node `k` is the balancing anchor point of tuple `i`. -/
def ppcptoBalancedNodePoint
    {F : Type*} {m k N : ℕ}
    (tuplePoint : Fin N → Fin k → PpcptoPoint F m)
    (anchorPoint : Fin N → PpcptoPoint F m)
    (i : Fin N) (node : Fin (k + 1)) : PpcptoPoint F m :=
  if hnode : (node : ℕ) < k then
    tuplePoint i ⟨node, hnode⟩
  else
    anchorPoint i

@[simp]
theorem ppcptoBalancedNodePoint_forced
    {F : Type*} {m k N : ℕ}
    (tuplePoint : Fin N → Fin k → PpcptoPoint F m)
    (anchorPoint : Fin N → PpcptoPoint F m)
    (i : Fin N) (j : Fin k) :
    ppcptoBalancedNodePoint tuplePoint anchorPoint i (Fin.castSucc j) =
      tuplePoint i j := by
  simp [ppcptoBalancedNodePoint]

@[simp]
theorem ppcptoBalancedNodePoint_anchor
    {F : Type*} {m k N : ℕ}
    (tuplePoint : Fin N → Fin k → PpcptoPoint F m)
    (anchorPoint : Fin N → PpcptoPoint F m)
    (i : Fin N) :
    ppcptoBalancedNodePoint tuplePoint anchorPoint i (Fin.last k) =
      anchorPoint i := by
  simp [ppcptoBalancedNodePoint]

/-- Single-tuple node data: the `k` queried points plus one anchor point. -/
def ppcptoTupleNodePoint
    {F : Type*} {m k : ℕ}
    (tuplePoint : Fin k → PpcptoPoint F m)
    (anchorPoint : PpcptoPoint F m)
    (node : Fin (k + 1)) : PpcptoPoint F m :=
  if hnode : (node : ℕ) < k then
    tuplePoint ⟨node, hnode⟩
  else
    anchorPoint

@[simp]
theorem ppcptoTupleNodePoint_forced
    {F : Type*} {m k : ℕ}
    (tuplePoint : Fin k → PpcptoPoint F m)
    (anchorPoint : PpcptoPoint F m)
    (j : Fin k) :
    ppcptoTupleNodePoint tuplePoint anchorPoint (Fin.castSucc j) =
      tuplePoint j := by
  simp [ppcptoTupleNodePoint]

@[simp]
theorem ppcptoTupleNodePoint_anchor
    {F : Type*} {m k : ℕ}
    (tuplePoint : Fin k → PpcptoPoint F m)
    (anchorPoint : PpcptoPoint F m) :
    ppcptoTupleNodePoint tuplePoint anchorPoint (Fin.last k) =
      anchorPoint := by
  simp [ppcptoTupleNodePoint]

/-- The curve interpolating a tuple and an anchor: it passes through `tuplePoint j` at
`scalars j` for `j < k` and through `anchorPoint` at `scalars k`. -/
def ppcptoTupleCurvePoint
    {F : Type*} [Field F] {m k : ℕ}
    (scalars : Fin (k + 1) → F)
    (tuplePoint : Fin k → PpcptoPoint F m)
    (anchorPoint : PpcptoPoint F m) (t : F) : PpcptoPoint F m :=
  ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1))) scalars
    (ppcptoTupleNodePoint tuplePoint anchorPoint) t

/--
The scalar inputs passed to the curve-local small-dimension reader in
Section 7: the first `k` forced curve scalars and the sampled check scalar.
-/
def ppcptoCurveReaderScalarInput
    {F : Type*} {k : ℕ}
    (curveScalars : Fin (k + 1) → F) (sampleScalar : F) :
  Fin (k + 1) → PpcptoPoint F 1 :=
  fun node =>
    if (node : ℕ) < k then
      fun _ : Fin 1 => curveScalars node
    else
      fun _ : Fin 1 => sampleScalar

@[simp]
theorem ppcptoCurveReaderScalarInput_forced
    {F : Type*} {k : ℕ}
    (curveScalars : Fin (k + 1) → F) (sampleScalar : F) (j : Fin k) :
    ppcptoCurveReaderScalarInput curveScalars sampleScalar (Fin.castSucc j) =
      (fun _ : Fin 1 => curveScalars (Fin.castSucc j)) := by
  simp [ppcptoCurveReaderScalarInput]

@[simp]
theorem ppcptoCurveReaderScalarInput_check
    {F : Type*} {k : ℕ}
    (curveScalars : Fin (k + 1) → F) (sampleScalar : F) :
    ppcptoCurveReaderScalarInput curveScalars sampleScalar (Fin.last k) =
      (fun _ : Fin 1 => sampleScalar) := by
  simp [ppcptoCurveReaderScalarInput]

/-- The powered-coordinate embedding `F^m → F^(m · d*)`, `x ↦ (x_i^(2^e))_{i, e < d*}`
(`ppcptoPowerEmbedding`), with the index set `Fin m × Fin d*` flattened to `Fin (m * d*)`. -/
def ppcptoPowerEmbeddingFin
    {F : Type*} [Field F] (m d : ℕ) (x : PpcptoPoint F m) :
    PpcptoPoint F (m * ppcptoDegreeStar d) :=
  fun i =>
    let p : Fin m × Fin (ppcptoDegreeStar d) :=
      (finProdFinEquiv :
        Fin m × Fin (ppcptoDegreeStar d) ≃ Fin (m * ppcptoDegreeStar d)).symm i
    ppcptoPowerEmbedding (K := F) (ppcptoDegreeStar d) x p

/-- Pull back a polynomial on the powered coordinates `Fin (m * d*)` to a polynomial in `m`
variables, by substituting `X_i^(2^e)` for the coordinate `(i, e)` (`ppcptoPowerPullback`). -/
def ppcptoPowerPullbackFin
    {F : Type*} [Field F] (m d : ℕ)
    (P : MvPolynomial (Fin (m * ppcptoDegreeStar d)) F) :
    MvPolynomial (Fin m) F :=
  ppcptoPowerPullback (K := F) (σ := Fin m) (ppcptoDegreeStar d)
    ((MvPolynomial.renameEquiv F
      ((finProdFinEquiv :
        Fin m × Fin (ppcptoDegreeStar d) ≃ Fin (m * ppcptoDegreeStar d)).symm)) P)

/-- Evaluation commutes with the `Fin (m * d*)` powered-coordinate pullback. -/
theorem eval_ppcptoPowerPullbackFin
    {F : Type*} [Field F] (m d : ℕ)
    (P : MvPolynomial (Fin (m * ppcptoDegreeStar d)) F) (x : PpcptoPoint F m) :
    MvPolynomial.eval x (ppcptoPowerPullbackFin m d P) =
      MvPolynomial.eval (ppcptoPowerEmbeddingFin m d x) P := by
  classical
  unfold ppcptoPowerPullbackFin ppcptoPowerEmbeddingFin
  rw [eval_ppcptoPowerPullback]
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
  rfl

/-- The `Fin (m * d*)` powered-coordinate pullback multiplies total degree by at most `d`. -/
theorem ppcptoPowerPullbackFin_totalDegree_le
    {F : Type*} [Field F] (m d : ℕ)
    (P : MvPolynomial (Fin (m * ppcptoDegreeStar d)) F) :
    (ppcptoPowerPullbackFin m d P).totalDegree ≤ P.totalDegree * d := by
  classical
  unfold ppcptoPowerPullbackFin
  calc
    (ppcptoPowerPullback (K := F) (σ := Fin m) (ppcptoDegreeStar d)
        ((MvPolynomial.renameEquiv F
          ((finProdFinEquiv :
            Fin m × Fin (ppcptoDegreeStar d) ≃
              Fin (m * ppcptoDegreeStar d)).symm)) P)).totalDegree
        ≤
          (((MvPolynomial.renameEquiv F
            ((finProdFinEquiv :
              Fin m × Fin (ppcptoDegreeStar d) ≃
                Fin (m * ppcptoDegreeStar d)).symm)) P).totalDegree) * d :=
            ppcptoPowerPullback_totalDegree_le (K := F) (σ := Fin m) d _
    _ = P.totalDegree * d := by
          rw [MvPolynomial.totalDegree_renameEquiv]

/-- A curve oracle: for every choice of `k + 1` node points in `F^m`, a univariate polynomial
(in one variable, `Fin 1`) of total degree at most `curveDegree`, the claimed restriction of
the point oracle to the curve through those nodes. -/
structure PpcptoCurveOracle (F : Type*) [Field F] (m k curveDegree : ℕ) where
  poly : (Fin (k + 1) → PpcptoPoint F m) → MvPolynomial (Fin 1) F
  degree_le :
    ∀ nodePoint : Fin (k + 1) → PpcptoPoint F m,
      (poly nodePoint).totalDegree ≤ curveDegree

/-- Point-first randomness for the large-answer low-degree tester. -/
abbrev LargeAnswerTesterRand (K F : Type*) [Field F] (m : ℕ) :=
  Theorem21PointRand K F m

/-- Acceptance of the large-answer low-degree tester on a point-first sample: the sample is
converted to a nonzero manifold low-degree-test sample (`theorem21PointFirstToNonzeroSample`),
and the test accepts iff `manifoldNonzeroLDTAccepts` holds for the point oracle `B` and the
subspace oracle `A` on it. -/
def largeAnswerTesterAccepts
    {K F : Type*} [Field K] [Field F] [Algebra K F] {m d : ℕ}
    (B : PpcptoPoint F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d)
    (sample : PpcptoPoint F m × LargeAnswerTesterRand K F m) : Prop :=
  manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B A
    (theorem21PointFirstToNonzeroSample (K := K) (F := F) sample)

/-- A point value is unexplained by every global candidate in a finite list. -/
def ppcptoPointMissesGlobalList
    {F : Type*} [CommSemiring F] {m : ℕ}
    (B : PpcptoPoint F m → F)
    (Qs : Finset (MvPolynomial (Fin m) F))
    (x : PpcptoPoint F m) : Prop :=
  ∀ Q : MvPolynomial (Fin m) F, Q ∈ Qs → B x ≠ MvPolynomial.eval x Q

/-- A tuple output is not explained by a common global candidate. -/
def ppcptoTupleOutputMissesGlobalList
    {F : Type*} [CommSemiring F] {m k : ℕ}
    (output : Fin k → F)
    (Qs : Finset (MvPolynomial (Fin m) F))
    (input : Fin k → PpcptoPoint F m) : Prop :=
  ∀ Q : MvPolynomial (Fin m) F, Q ∈ Qs →
    ∃ j : Fin k, output j ≠ MvPolynomial.eval (input j) Q

/-- Oracles for the Section 4 large-answer reader: a point oracle on `F^m`, the tester's
subspace oracle, and a curve oracle of degree `k · d`. -/
structure LargeAnswerReaderOracle
    (K F : Type*) [Field K] [Field F] [Algebra K F] (m d k : ℕ) where
  pointOracle : PpcptoPoint F m → F
  testerOracle : LowDegreeManifoldLDTOracle K F m d
  curveOracle : PpcptoCurveOracle F m k (k * d)

/-- Randomness for the Section 4 large-answer reader: an anchor point, a curve scalar outside
the `k` forced nodes, and randomness for the large-answer tester. -/
abbrev LargeAnswerReaderRand
    (K F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) {k : ℕ}
    (scalars : Fin (k + 1) → F) :=
  PpcptoPoint F m ×
    PpcptoCurveBadScalars.NonForcedScalar
      (K := F) (ppcptoForcedScalars scalars) ×
      LargeAnswerTesterRand K F m

/-- The point checked by the Section 4 large-answer reader: the curve through the input tuple
and the sampled anchor, evaluated at the sampled non-forced scalar. -/
def largeAnswerReaderCheckPoint
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m k : ℕ} (scalars : Fin (k + 1) → F)
    (input : Fin k → PpcptoPoint F m)
    (rand : LargeAnswerReaderRand K F m (scalars := scalars)) :
    PpcptoPoint F m :=
  ppcptoTupleCurvePoint scalars input rand.1 (rand.2.1.1 0)

/-- The Section 4 large-answer reader output: the curve oracle's polynomial for the input tuple
and sampled anchor, evaluated at the `k` forced scalars. -/
def largeAnswerReaderOutput
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m d k : ℕ} (scalars : Fin (k + 1) → F)
    (O : LargeAnswerReaderOracle K F m d k)
    (input : Fin k → PpcptoPoint F m)
    (rand : LargeAnswerReaderRand K F m (scalars := scalars)) :
    Fin k → F :=
  fun j =>
    MvPolynomial.eval (fun _ : Fin 1 => scalars (Fin.castSucc j))
      (O.curveOracle.poly (ppcptoTupleNodePoint input rand.1))

/-- The Section 4 large-answer reader accepts iff the large-answer tester accepts at the checked
point and the curve oracle's polynomial agrees with the point oracle there. -/
def largeAnswerReaderAccepts
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m d k : ℕ} (scalars : Fin (k + 1) → F)
    (O : LargeAnswerReaderOracle K F m d k)
    (input : Fin k → PpcptoPoint F m)
    (rand : LargeAnswerReaderRand K F m (scalars := scalars)) : Prop :=
  let checkPoint := largeAnswerReaderCheckPoint (K := K) (F := F)
    (m := m) scalars input rand
  let curvePoly := O.curveOracle.poly (ppcptoTupleNodePoint input rand.1)
  largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d)
      O.pointOracle O.testerOracle (checkPoint, rand.2.2) ∧
    MvPolynomial.eval rand.2.1.1 curvePoly = O.pointOracle checkPoint

/-- Oracles for the Section 5 small-dimension reader: a large-answer reader oracle on the
powered space `F^(m · d*)`, at degree `m · d*`. -/
structure SmallDimensionReaderOracle
    (K F : Type*) [Field K] [Field F] [Algebra K F] (m d k : ℕ) where
  largeOracle :
    LargeAnswerReaderOracle K F (m * ppcptoDegreeStar d) (m * ppcptoDegreeStar d) k

/-- Randomness for the Section 5 small-dimension reader. -/
abbrev SmallDimensionReaderRand
    (K F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m d : ℕ) {k : ℕ} (scalars : Fin (k + 1) → F) :=
  LargeAnswerReaderRand K F (m * ppcptoDegreeStar d) (scalars := scalars)

/-- Apply the powered-coordinate embedding `ppcptoPowerEmbeddingFin` to each point of a
tuple, for the Section 5 reader. -/
def smallDimensionPoweredInput
    {F : Type*} [Field F] {m d k : ℕ}
    (input : Fin k → PpcptoPoint F m) :
    Fin k → PpcptoPoint F (m * ppcptoDegreeStar d) :=
  fun j => ppcptoPowerEmbeddingFin m d (input j)

/-- The Section 5 small-dimension reader output: the large-answer reader output on the powered
input tuple. -/
def smallDimensionReaderOutput
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m d k : ℕ} (scalars : Fin (k + 1) → F)
    (O : SmallDimensionReaderOracle K F m d k)
    (input : Fin k → PpcptoPoint F m)
    (rand : SmallDimensionReaderRand K F m d (scalars := scalars)) :
    Fin k → F :=
  largeAnswerReaderOutput (K := K) (F := F) (m := m * ppcptoDegreeStar d)
    (d := m * ppcptoDegreeStar d) scalars O.largeOracle
    (smallDimensionPoweredInput input) rand

/-- The Section 5 small-dimension reader accepts iff the large-answer reader accepts on the
powered input tuple. -/
def smallDimensionReaderAccepts
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m d k : ℕ} (scalars : Fin (k + 1) → F)
    (O : SmallDimensionReaderOracle K F m d k)
    (input : Fin k → PpcptoPoint F m)
    (rand : SmallDimensionReaderRand K F m d (scalars := scalars)) : Prop :=
  largeAnswerReaderAccepts (K := K) (F := F) (m := m * ppcptoDegreeStar d)
    (d := m * ppcptoDegreeStar d) scalars O.largeOracle
    (smallDimensionPoweredInput input) rand

/-- Oracles for the Section 6 final tester: for each sampled subspace view, a
small-dimension reader oracle on `F^3` reading a single point. -/
structure FinalTesterOracle
    (K F : Type*) [Field K] [Field F] [Algebra K F] (m d : ℕ)
    (readerScalars : Fin 2 → F) where
  subspaceReader :
    ManifoldLDTView K F m → SmallDimensionReaderOracle K F 3 d 1

/-- The nonzero manifold LDT sample exposed by a final-tester sample. -/
def finalTesterNonzeroSample
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m d : ℕ} {readerScalars : Fin 2 → F}
    (sample : PpcptoPoint F m × Theorem21PointRand K F m ×
      SmallDimensionReaderRand K F 3 d (scalars := readerScalars)) :
    ManifoldLDTNonzeroSample K F m :=
  theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1)

/-- The sampled subspace view used by the final tester. -/
def finalTesterView
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m d : ℕ} {readerScalars : Fin 2 → F}
    (sample : PpcptoPoint F m × Theorem21PointRand K F m ×
      SmallDimensionReaderRand K F 3 d (scalars := readerScalars)) :
    ManifoldLDTView K F m :=
  manifoldNonzeroView (K := K) (F := F) (m := m)
    (finalTesterNonzeroSample (K := K) (F := F) sample)

/-- The local trivariate point whose image is the final tester's queried point. -/
def finalTesterLocalPoint
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m d : ℕ} {readerScalars : Fin 2 → F}
    (sample : PpcptoPoint F m × Theorem21PointRand K F m ×
      SmallDimensionReaderRand K F 3 d (scalars := readerScalars)) :
    PpcptoPoint F 3 :=
  manifoldNonzeroParam (K := K) (F := F) (m := m)
    (finalTesterNonzeroSample (K := K) (F := F) sample)

/-- The subspace reader selected by the final tester's sampled view. -/
def finalTesterSubspaceReader
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m d : ℕ} {readerScalars : Fin 2 → F}
    (O : FinalTesterOracle K F m d readerScalars)
    (sample : PpcptoPoint F m × Theorem21PointRand K F m ×
      SmallDimensionReaderRand K F 3 d (scalars := readerScalars)) :
    SmallDimensionReaderOracle K F 3 d 1 :=
  O.subspaceReader (finalTesterView (K := K) (F := F) sample)

/-- The singleton input tuple passed to the final tester's subspace reader. -/
def finalTesterReaderInput
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m d : ℕ} {readerScalars : Fin 2 → F}
    (sample : PpcptoPoint F m × Theorem21PointRand K F m ×
      SmallDimensionReaderRand K F 3 d (scalars := readerScalars)) :
    Fin 1 → PpcptoPoint F 3 :=
  fun _ : Fin 1 => finalTesterLocalPoint (K := K) (F := F) sample

/-- The Section 6 final tester in point-first form: it samples a point and a subspace view,
runs that view's small-dimension reader on the local coordinates of the point, and accepts iff
the reader accepts and its output equals the point oracle `B` at the sampled point. -/
def finalTesterAccepts
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m d : ℕ} (readerScalars : Fin 2 → F)
    (B : PpcptoPoint F m → F)
    (O : FinalTesterOracle K F m d readerScalars)
    (sample : PpcptoPoint F m × Theorem21PointRand K F m ×
      SmallDimensionReaderRand K F 3 d (scalars := readerScalars)) : Prop :=
  let ldtSample :=
    theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1)
  let view := manifoldNonzeroView (K := K) (F := F) (m := m) ldtSample
  let localPoint := manifoldNonzeroParam (K := K) (F := F) (m := m) ldtSample
  let reader := O.subspaceReader view
  smallDimensionReaderAccepts (K := K) (F := F) (m := 3) (d := d)
      (k := 1) readerScalars reader (fun _ : Fin 1 => localPoint) sample.2.2 ∧
    smallDimensionReaderOutput (K := K) (F := F) (m := 3) (d := d)
        (k := 1) readerScalars reader (fun _ : Fin 1 => localPoint) sample.2.2 0 =
      B sample.1

/-- Oracles for the Section 7 balanced curve reader: a point oracle, the final tester's
oracles, and for every set of `k + 1` curve nodes a small-dimension reader for the univariate
curve restriction (degree `k · d`, reading `k + 1` scalars). -/
structure BalancedCurveReaderOracle
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    (m d k : ℕ) (testerScalars : Fin 2 → F)
    (curveReaderScalars : Fin (k + 2) → F) where
  pointOracle : PpcptoPoint F m → F
  finalOracle : FinalTesterOracle K F m d testerScalars
  curveReader :
    (Fin (k + 1) → PpcptoPoint F m) →
      SmallDimensionReaderOracle K F 1 (k * d) (k + 1)

/-- Randomness for the Section 7 balanced curve reader after anchors are fixed: a non-forced
curve scalar, randomness for the final tester, and randomness for the curve's small-dimension
reader. -/
abbrev BalancedCurveReaderRand
    (K F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) {k : ℕ} (curveScalars : Fin (k + 1) → F)
    (testerScalars : Fin 2 → F) (curveReaderScalars : Fin (k + 2) → F)
    (d : ℕ) :=
  PpcptoCurveBadScalars.NonForcedScalar
      (K := F) (ppcptoForcedScalars curveScalars) ×
    (Theorem21PointRand K F m ×
      SmallDimensionReaderRand K F 3 d (scalars := testerScalars)) ×
      SmallDimensionReaderRand K F 1 (k * d) (scalars := curveReaderScalars)

/-- The Section 7 curve-reader output: for the sampled tuple and its anchor, the curve
reader's output at the `k` forced nodes. -/
def balancedCurveReaderOutput
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m d k N : ℕ}
    (curveScalars : Fin (k + 1) → F) (testerScalars : Fin 2 → F)
    (curveReaderScalars : Fin (k + 2) → F)
    (O : BalancedCurveReaderOracle K F m d k testerScalars curveReaderScalars)
    (tuplePoint : Fin N → Fin k → PpcptoPoint F m)
    (anchorPoint : Fin N → PpcptoPoint F m)
    (sample : Fin N × BalancedCurveReaderRand K F m
      (curveScalars := curveScalars) testerScalars curveReaderScalars d) :
    Fin k → F :=
  let nodePoint :=
    ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1
  let curveInput :=
    ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0)
  fun j =>
    smallDimensionReaderOutput (K := K) (F := F) (m := 1) (d := k * d)
      (k := k + 1) curveReaderScalars (O.curveReader nodePoint)
      curveInput sample.2.2.2 (Fin.castSucc j)

/-- The Section 7 balanced curve reader accepts (anchors fixed) iff the final tester accepts
at the sampled point of the curve through the tuple and anchor, the curve's small-dimension
reader accepts, and that reader's value at the check scalar equals the point oracle at the curve
point. -/
def balancedCurveReaderAccepts
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m d k N : ℕ}
    (curveScalars : Fin (k + 1) → F) (testerScalars : Fin 2 → F)
    (curveReaderScalars : Fin (k + 2) → F)
    (O : BalancedCurveReaderOracle K F m d k testerScalars curveReaderScalars)
    (tuplePoint : Fin N → Fin k → PpcptoPoint F m)
    (anchorPoint : Fin N → PpcptoPoint F m)
    (sample : Fin N × BalancedCurveReaderRand K F m
      (curveScalars := curveScalars) testerScalars curveReaderScalars d) : Prop :=
  let nodePoint :=
    ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1
  let curvePoint :=
    ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1))) curveScalars
      nodePoint (sample.2.1.1 0)
  let curveInput :=
    ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0)
  finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
      testerScalars O.pointOracle O.finalOracle
      (curvePoint, sample.2.2.1) ∧
    smallDimensionReaderAccepts (K := K) (F := F) (m := 1) (d := k * d)
      (k := k + 1) curveReaderScalars (O.curveReader nodePoint)
      curveInput sample.2.2.2 ∧
    smallDimensionReaderOutput (K := K) (F := F) (m := 1) (d := k * d)
        (k := k + 1) curveReaderScalars (O.curveReader nodePoint)
        curveInput sample.2.2.2 (Fin.last k) =
      O.pointOracle curvePoint

end

end
end PCP.MRAlmostLinear
