import PCP.MRAlmostLinear.Algorithms
import PCP.MRLowDegree.Degree.ManifoldRestriction

/-!
# Honest-prover completeness for the Moshkovitz–Raz reader stack (Lemma 7.2), part 1

Lemma 7.2 of Moshkovitz–Raz, *Sub-constant error probabilistically checkable proof of
almost-linear size*, is the completeness of the balanced curve reader: *given a global
polynomial `Q` of degree at most `d`, there are nested proof oracles for which the balanced
curve reader always accepts and returns `Q` on the requested tuple.*

This file constructs the innermost oracles of that construction:

* **Step 1** (`honestManifoldTesterOracle`): the honest manifold-vs-point
  tester oracle, answering every sampled manifold view with the restriction of
  `Q` (`PCP.MRLowDegree.manifoldRestrictionPolynomial`). It is accepted on every
  nonzero manifold sample (`manifoldNonzeroLDTAccepts_honestManifoldTesterOracle`).
* **Step 2** (`honestCurveOracle`): the honest curve oracle, answering every
  node-tuple query with the univariate restriction of `Q` along the
  interpolating curve through the tuple (`PCP.MRAlmostLinear.ppcptoCurveRestriction`).
* **Step 3** (`honestLargeAnswerReaderOracle`): the point oracle `Q.eval`, the Step 1
  tester and the Step 2 curve oracle combined into a `LargeAnswerReaderOracle`, which is
  accepted for every input and randomness and whose output on the forced tuple positions is
  exactly `Q` (`largeAnswerReaderAccepts_honestLargeAnswerReaderOracle`,
  `largeAnswerReaderOutput_honestLargeAnswerReaderOracle`).

The module `PCP.MRAlmostLinear.HonestCompletenessFinal` contains Steps 4–7 (the
powered-coordinate small-dimension reader, the final tester, the balanced
curve reader, and the completeness statement for satisfiable circuits).
-/

namespace PCP.MRAlmostLinear
section
open DHK PCP.MRLowDegree

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-! ## Step 1: honest manifold tester oracle -/

/--
**The honest manifold-vs-point tester oracle.** For a fixed global
polynomial `Q` of degree at most `d0`, it answers every sampled manifold view
`(z, y₁, y₂)` with the trivariate restriction of `Q` to that manifold.
-/
def honestManifoldTesterOracle {m : ℕ} (Q : MvPolynomial (Fin m) F) (d0 : ℕ)
    (hQ : Q.totalDegree ≤ d0) : LowDegreeManifoldLDTOracle K F m d0 where
  poly := fun view => manifoldRestrictionPolynomial (F := F) view.1 view.2.1 view.2.2 Q
  degree_le := fun view =>
    (manifoldRestrictionPolynomial_totalDegree_le (F := F) view.1 view.2.1 view.2.2 Q).trans hQ

@[simp]
theorem honestManifoldTesterOracle_apply {m : ℕ} (Q : MvPolynomial (Fin m) F) (d0 : ℕ)
    (hQ : Q.totalDegree ≤ d0) (view : ManifoldLDTView K F m) :
    (honestManifoldTesterOracle (K := K) Q d0 hQ) view =
      manifoldRestrictionPolynomial (F := F) view.1 view.2.1 view.2.2 Q := rfl

/--
**Step 1 completeness.** The honest point oracle `Q.eval` and the honest
manifold tester oracle are accepted by the nonzero manifold-vs-point test on
*every* sample, not merely with high probability: both sides of
`manifoldNonzeroLDTAccepts` reduce to evaluating `Q` at the same ambient
point.
-/
theorem manifoldNonzeroLDTAccepts_honestManifoldTesterOracle
    {m : ℕ} (Q : MvPolynomial (Fin m) F) (d0 : ℕ) (hQ : Q.totalDegree ≤ d0)
    (R : ManifoldLDTNonzeroSample K F m) :
    manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m)
      (fun x => MvPolynomial.eval x Q) (honestManifoldTesterOracle (K := K) Q d0 hQ) R := by
  show
    MvPolynomial.eval (manifoldNonzeroParam (K := K) (F := F) (m := m) R)
        (manifoldRestrictionPolynomial (F := F) R.2.z R.2.y₁ R.2.y₂ Q) =
      MvPolynomial.eval (manifoldNonzeroQuery (K := K) (F := F) (m := m) R) Q
  exact eval_manifoldRestrictionPolynomial_manifoldParam
    (manifoldNonzeroToFull (K := K) (F := F) (m := m) R) Q

/-! ## Step 2: honest curve oracle -/

/--
**The honest curve oracle.** For a fixed global polynomial `Q` and a fixed
family of `k + 1` distinct interpolation scalars, it answers every node-tuple
query with the univariate restriction of `Q` along the interpolating curve
through the tuple (of degree at most `k * d`).
-/
def honestCurveOracle {m k : ℕ} (Q : MvPolynomial (Fin m) F)
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars) (d : ℕ)
    (hQ : Q.totalDegree ≤ d) :
    PpcptoCurveOracle F m k (k * d) where
  poly := fun nodePoint =>
    ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) scalars nodePoint Q
  degree_le := fun nodePoint => by
    have hle :=
      ppcptoCurveRestriction_totalDegree_le (K := F) (ι := Fin (k + 1)) (σ := Fin m)
        (Finset.univ : Finset (Fin (k + 1))) scalars nodePoint hscalars.injOn Q
    have hcard : (Finset.univ : Finset (Fin (k + 1))).card - 1 = k := by
      simp
    rw [hcard] at hle
    calc
      (ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) scalars nodePoint Q).totalDegree
          ≤ Q.totalDegree * k := hle
      _ ≤ d * k := Nat.mul_le_mul_right k hQ
      _ = k * d := Nat.mul_comm d k

@[simp]
theorem honestCurveOracle_poly {m k : ℕ} (Q : MvPolynomial (Fin m) F)
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars) (d : ℕ)
    (hQ : Q.totalDegree ≤ d) (nodePoint : Fin (k + 1) → PpcptoPoint F m) :
    (honestCurveOracle Q scalars hscalars d hQ).poly nodePoint =
      ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) scalars nodePoint Q := rfl

/-- Evaluating the honest curve oracle at an arbitrary scalar is evaluating `Q`
at the corresponding point on the interpolating curve. -/
theorem eval_honestCurveOracle {m k : ℕ} (Q : MvPolynomial (Fin m) F)
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars) (d : ℕ)
    (hQ : Q.totalDegree ≤ d) (nodePoint : Fin (k + 1) → PpcptoPoint F m) (t : F) :
    MvPolynomial.eval (fun _ : Fin 1 => t)
        ((honestCurveOracle Q scalars hscalars d hQ).poly nodePoint) =
      MvPolynomial.eval (ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1)))
        scalars nodePoint t) Q := by
  rw [honestCurveOracle_poly]
  exact eval_ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) scalars nodePoint Q t

/-- Evaluating the honest curve oracle at a forced interpolation node recovers
`Q`'s value at that node's designated point exactly. -/
theorem eval_honestCurveOracle_node {m k : ℕ} (Q : MvPolynomial (Fin m) F)
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars) (d : ℕ)
    (hQ : Q.totalDegree ≤ d) (nodePoint : Fin (k + 1) → PpcptoPoint F m) (i : Fin (k + 1)) :
    MvPolynomial.eval (fun _ : Fin 1 => scalars i)
        ((honestCurveOracle Q scalars hscalars d hQ).poly nodePoint) =
      MvPolynomial.eval (nodePoint i) Q := by
  rw [honestCurveOracle_poly]
  exact eval_ppcptoCurveRestriction_node (Finset.univ : Finset (Fin (k + 1))) scalars nodePoint
    hscalars.injOn (Finset.mem_univ i) Q

/-! ## Step 3: honest large-answer reader oracle -/

/--
**The honest large-answer reader oracle**, combining the honest point oracle
`Q.eval`, the Step 1 honest manifold tester, and the Step 2 honest curve
oracle for a fixed scalar family.
-/
def honestLargeAnswerReaderOracle {m k : ℕ} (Q : MvPolynomial (Fin m) F) (d : ℕ)
    (hQ : Q.totalDegree ≤ d) (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars) :
    LargeAnswerReaderOracle K F m d k where
  pointOracle := fun x => MvPolynomial.eval x Q
  testerOracle := honestManifoldTesterOracle (K := K) Q d hQ
  curveOracle := honestCurveOracle Q scalars hscalars d hQ

variable [Fintype F] [DecidableEq F]

/--
**Step 3 completeness.** The honest large-answer reader oracle is accepted
for *every* input tuple and *every* randomness.
-/
theorem largeAnswerReaderAccepts_honestLargeAnswerReaderOracle
    {m k : ℕ} (Q : MvPolynomial (Fin m) F) (d : ℕ) (hQ : Q.totalDegree ≤ d)
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (input : Fin k → PpcptoPoint F m)
    (rand : LargeAnswerReaderRand K F m (scalars := scalars)) :
    largeAnswerReaderAccepts (K := K) (F := F) (m := m) (d := d) scalars
      (honestLargeAnswerReaderOracle (K := K) Q d hQ scalars hscalars) input rand := by
  refine ⟨manifoldNonzeroLDTAccepts_honestManifoldTesterOracle Q d hQ
    (theorem21PointFirstToNonzeroSample (K := K) (F := F)
      (largeAnswerReaderCheckPoint (K := K) (F := F) (m := m) scalars input rand, rand.2.2)), ?_⟩
  show MvPolynomial.eval rand.2.1.1
      ((honestCurveOracle Q scalars hscalars d hQ).poly (ppcptoTupleNodePoint input rand.1)) =
    MvPolynomial.eval (largeAnswerReaderCheckPoint (K := K) (F := F) (m := m) scalars input rand) Q
  have heq : (fun _ : Fin 1 => rand.2.1.1 0) = rand.2.1.1 := by
    funext i; fin_cases i; rfl
  rw [← heq,
    eval_honestCurveOracle Q scalars hscalars d hQ (ppcptoTupleNodePoint input rand.1) (rand.2.1.1 0)]
  rfl

/--
**Step 3 output identity.** The honest large-answer reader's output on every
forced tuple position is exactly `Q` evaluated at the corresponding input
point.
-/
theorem largeAnswerReaderOutput_honestLargeAnswerReaderOracle
    {m k : ℕ} (Q : MvPolynomial (Fin m) F) (d : ℕ) (hQ : Q.totalDegree ≤ d)
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (input : Fin k → PpcptoPoint F m)
    (rand : LargeAnswerReaderRand K F m (scalars := scalars)) (j : Fin k) :
    largeAnswerReaderOutput (K := K) (F := F) (m := m) (d := d) scalars
      (honestLargeAnswerReaderOracle (K := K) Q d hQ scalars hscalars) input rand j =
      MvPolynomial.eval (input j) Q := by
  show MvPolynomial.eval (fun _ : Fin 1 => scalars (Fin.castSucc j))
      ((honestCurveOracle Q scalars hscalars d hQ).poly (ppcptoTupleNodePoint input rand.1)) = _
  rw [eval_honestCurveOracle_node Q scalars hscalars d hQ
    (ppcptoTupleNodePoint input rand.1) (Fin.castSucc j), ppcptoTupleNodePoint_forced]

end

end
end PCP.MRAlmostLinear
