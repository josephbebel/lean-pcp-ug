import PCP.Composition.Soundness
import PCP.MRAlmostLinear.Algorithms

/-!
# Soundness of the large-answer reader: the two error events

This module proves the probabilistic estimates in Lemma 4.3 of Moshkovitz–Raz,
*Sub-constant error probabilistically checkable proof of almost-linear size*.
Once the Section 3 point tester has produced a global list, any accepted
large-answer reader output that is not explained by that list is forced into
one of two events (`largeAnswerReaderAccepts_misses_imp_pointMiss_or_curveCollision`):

* the checked point value is outside the global list;
* the curve oracle polynomial is not a restriction of a global candidate but
  agrees with such a restriction at the sampled scalar.

The second event has probability at most `|Qs| · k d / (|F| - k)` by Schwartz–Zippel
(`largeAnswerReader_curveCollision_eventProb_le`).  For the first, the random anchor makes the
checked point uniform (Proposition 4.1, `largeAnswerReader_checkPoint_anchor_eventProb_eq`), so
its probability equals that of the Lemma 3.5 point-test event
(`largeAnswerReader_pointCheck_eventProb_eq`).
-/

namespace PCP.MRAlmostLinear
section

noncomputable section

open DHK
open scoped BigOperators
open Probability PCP.MRLowDegree.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]

/--
Pointwise split behind Lemma 4.3 of the paper.

If the large-answer reader accepts and its forced-node output is not explained
by any global candidate, then either the sampled point value is outside the
global list, or the curve-local oracle polynomial collides at the sampled
scalar with the restriction of a global candidate.
-/
theorem largeAnswerReaderAccepts_misses_imp_pointMiss_or_curveCollision
    {m d k : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (O : LargeAnswerReaderOracle K F m d k)
    (input : Fin k → PpcptoPoint F m)
    (rand : LargeAnswerReaderRand K F m (scalars := scalars))
    (Qs : Finset (MvPolynomial (Fin m) F))
    (hbad :
      largeAnswerReaderAccepts (K := K) (F := F) (m := m) (d := d)
          scalars O input rand ∧
        ppcptoTupleOutputMissesGlobalList
          (largeAnswerReaderOutput (K := K) (F := F) (m := m) (d := d)
            scalars O input rand) Qs input) :
    ppcptoPointMissesGlobalList O.pointOracle Qs
        (largeAnswerReaderCheckPoint (K := K) (F := F) (m := m) scalars input rand) ∨
      ∃ Q : MvPolynomial (Fin m) F, Q ∈ Qs ∧
        O.curveOracle.poly (ppcptoTupleNodePoint input rand.1) ≠
          ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) scalars
            (ppcptoTupleNodePoint input rand.1) Q ∧
        MvPolynomial.eval rand.2.1.1
            (O.curveOracle.poly (ppcptoTupleNodePoint input rand.1)) =
          MvPolynomial.eval rand.2.1.1
            (ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) scalars
              (ppcptoTupleNodePoint input rand.1) Q) := by
  classical
  let checkPoint :=
    largeAnswerReaderCheckPoint (K := K) (F := F) (m := m) scalars input rand
  let curvePoly := O.curveOracle.poly (ppcptoTupleNodePoint input rand.1)
  let curveRestriction :=
    fun Q : MvPolynomial (Fin m) F =>
      ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) scalars
        (ppcptoTupleNodePoint input rand.1) Q
  rcases hbad with ⟨haccept, htupleMiss⟩
  by_cases hpointMiss : ppcptoPointMissesGlobalList O.pointOracle Qs checkPoint
  · exact Or.inl hpointMiss
  · right
    rw [ppcptoPointMissesGlobalList] at hpointMiss
    push Not at hpointMiss
    rcases hpointMiss with ⟨Q, hQ, hQmatch⟩
    have hacceptCurve :
        MvPolynomial.eval rand.2.1.1 curvePoly =
          O.pointOracle checkPoint := by
      simpa [largeAnswerReaderAccepts, largeAnswerReaderCheckPoint, checkPoint, curvePoly]
        using haccept.2
    have hcollisionEval :
        MvPolynomial.eval rand.2.1.1 curvePoly =
          MvPolynomial.eval rand.2.1.1 (curveRestriction Q) := by
      have hrestrictEval :
          MvPolynomial.eval rand.2.1.1 (curveRestriction Q) =
            MvPolynomial.eval checkPoint Q := by
        change
          MvPolynomial.eval rand.2.1.1
              (ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) scalars
                (ppcptoTupleNodePoint input rand.1) Q) =
            MvPolynomial.eval checkPoint Q
        rw [PpcptoReaderSoundness.eval_ppcptoCurveRestriction_scalarSample]
        simp [PpcptoReaderSoundness.scalarCurvePoint, checkPoint,
          largeAnswerReaderCheckPoint, ppcptoTupleCurvePoint]
      calc
        MvPolynomial.eval rand.2.1.1 curvePoly = O.pointOracle checkPoint := hacceptCurve
        _ = MvPolynomial.eval checkPoint Q := hQmatch
        _ = MvPolynomial.eval rand.2.1.1 (curveRestriction Q) := hrestrictEval.symm
    have hnotRestriction : curvePoly ≠ curveRestriction Q := by
      intro hsame
      rcases htupleMiss Q hQ with ⟨j, hj⟩
      exact hj (by
        have hcoord : Set.InjOn scalars (Finset.univ : Finset (Fin (k + 1))) := by
          intro i _hi j _hj hij
          exact hscalars hij
        calc
          largeAnswerReaderOutput (K := K) (F := F) (m := m) (d := d)
              scalars O input rand j
              =
                MvPolynomial.eval (fun _ : Fin 1 => scalars (Fin.castSucc j))
                  curvePoly := by
                  rfl
          _ =
                MvPolynomial.eval (fun _ : Fin 1 => scalars (Fin.castSucc j))
                  (curveRestriction Q) := by
                  rw [hsame]
          _ = MvPolynomial.eval (ppcptoTupleNodePoint input rand.1 (Fin.castSucc j)) Q :=
                eval_ppcptoCurveRestriction_node
                  (nodes := (Finset.univ : Finset (Fin (k + 1))))
                  (coord := scalars)
                  (point := ppcptoTupleNodePoint input rand.1)
                  hcoord (Finset.mem_univ (Fin.castSucc j)) Q
          _ = MvPolynomial.eval (input j) Q := by
                simp)
    exact ⟨Q, hQ, hnotRestriction, hcollisionEval⟩

/--
Fixed-curve collision bound used in Lemma 4.3 of the paper.

For a fixed interpolating curve and a fixed curve-oracle polynomial of degree
at most `k * d`, the probability over the non-forced scalar that this polynomial differs from,
but agrees at that scalar with, the restriction of one of the global degree-`d` candidates `Qs`
is at most `|Qs| · k d / (|F| - k)` (Schwartz–Zippel and a union bound).
-/
theorem largeAnswerReader_fixedCurveCollision_prob_le
    {m d k : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (nodePoint : Fin (k + 1) → PpcptoPoint F m)
    (curvePoly : MvPolynomial (Fin 1) F)
    (Qs : Finset (MvPolynomial (Fin m) F))
    (hcurveDeg : curvePoly.totalDegree ≤ k * d)
    (hQdeg : ∀ Q : MvPolynomial (Fin m) F, Q ∈ Qs → Q.totalDegree ≤ d) :
    eventProb
        (PpcptoReaderSoundness.badCurveScalar
          (K := F) (Finset.univ : Finset (Fin (k + 1))) scalars nodePoint
          ({curvePoly} : Finset (MvPolynomial (Fin 1) F)) Qs
          (forbidden := ppcptoForcedScalars scalars)) ≤
      (Qs.card : ℝ) *
        (((k * d : ℕ) : ℝ) /
          (((Fintype.card F - k : ℕ) : ℝ))) := by
  classical
  have hforbidden : (ppcptoForcedScalars scalars).card < Fintype.card F := by
    rw [ppcptoForcedScalars_card scalars hscalars]
    have hcard :
        Fintype.card (Fin (k + 1)) ≤ Fintype.card F :=
      Fintype.card_le_of_injective scalars hscalars
    exact Nat.lt_of_succ_le (by simpa using hcard)
  have hcoord :
      Set.InjOn scalars (Finset.univ : Finset (Fin (k + 1))) := by
    intro i _hi j _hj hij
    exact hscalars hij
  have hdegreeBudget :
      d * ((Finset.univ : Finset (Fin (k + 1))).card - 1) ≤ k * d := by
    simp [Nat.mul_comm]
  have hcurveDeg' :
      ∀ C : MvPolynomial (Fin 1) F,
        C ∈ ({curvePoly} : Finset (MvPolynomial (Fin 1) F)) →
          C.totalDegree ≤ k * d := by
    intro C hC
    rw [Finset.mem_singleton] at hC
    subst C
    exact hcurveDeg
  have hraw :=
    PpcptoReaderSoundness.badCurveScalar_prob_le_card_mul_degree_div_card_sub_card
      (K := F)
      (nodes := (Finset.univ : Finset (Fin (k + 1))))
      (coord := scalars) (point := nodePoint)
      hcoord (ppcptoForcedScalars scalars)
      (dpoly := d) (dcurve := k * d)
      hforbidden hdegreeBudget
      ({curvePoly} : Finset (MvPolynomial (Fin 1) F)) Qs
      hcurveDeg' hQdeg
  simpa [ppcptoForcedScalars_card scalars hscalars, mul_comm, mul_left_comm,
    mul_assoc] using hraw

/--
Full-reader collision bound used in Lemma 4.3 of the paper.

For a fixed global candidate list `Qs` of degree-`d` polynomials, the probability over the
reader's anchor, non-forced scalar, and tester randomness that the curve oracle polynomial
differs from, but agrees at the sampled scalar with, the restriction of some `Q ∈ Qs` is at most
`|Qs| · k d / (|F| - k)`, the bound of the fixed-curve statement.
-/
theorem largeAnswerReader_curveCollision_eventProb_le
    [Fintype K] [Fintype Fˣ]
    {m d k : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (O : LargeAnswerReaderOracle K F m d k)
    (input : Fin k → PpcptoPoint F m)
    (Qs : Finset (MvPolynomial (Fin m) F))
    (hQdeg : ∀ Q : MvPolynomial (Fin m) F, Q ∈ Qs → Q.totalDegree ≤ d) :
    eventProb (fun rand : LargeAnswerReaderRand K F m (scalars := scalars) =>
      ∃ Q : MvPolynomial (Fin m) F, Q ∈ Qs ∧
        O.curveOracle.poly (ppcptoTupleNodePoint input rand.1) ≠
          ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) scalars
            (ppcptoTupleNodePoint input rand.1) Q ∧
        MvPolynomial.eval rand.2.1.1
            (O.curveOracle.poly (ppcptoTupleNodePoint input rand.1)) =
          MvPolynomial.eval rand.2.1.1
            (ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) scalars
              (ppcptoTupleNodePoint input rand.1) Q)) ≤
      (Qs.card : ℝ) *
        (((k * d : ℕ) : ℝ) /
          (((Fintype.card F - k : ℕ) : ℝ))) := by
  classical
  let Scalar :=
    PpcptoCurveBadScalars.NonForcedScalar (K := F) (ppcptoForcedScalars scalars)
  change
    eventProb (fun rand :
        PpcptoPoint F m × (Scalar × LargeAnswerTesterRand K F m) =>
      ∃ Q : MvPolynomial (Fin m) F, Q ∈ Qs ∧
        O.curveOracle.poly (ppcptoTupleNodePoint input rand.1) ≠
          ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) scalars
            (ppcptoTupleNodePoint input rand.1) Q ∧
        MvPolynomial.eval rand.2.1.1
            (O.curveOracle.poly (ppcptoTupleNodePoint input rand.1)) =
          MvPolynomial.eval rand.2.1.1
            (ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) scalars
              (ppcptoTupleNodePoint input rand.1) Q)) ≤
      (Qs.card : ℝ) *
        (((k * d : ℕ) : ℝ) /
          (((Fintype.card F - k : ℕ) : ℝ)))
  let : Nonempty (LargeAnswerTesterRand K F m) :=
    ⟨{ t₀ := 1, y₁ := 0, y₂ := 0, t₁ := 0, t₂ := 0 }⟩
  apply eventProb_prod_rightAssoc_le_of_middle_fiber_bound
  intro anchorPoint testerRand
  let nodePoint : Fin (k + 1) → PpcptoPoint F m :=
    ppcptoTupleNodePoint input anchorPoint
  let curvePoly : MvPolynomial (Fin 1) F := O.curveOracle.poly nodePoint
  have hcurveDeg : curvePoly.totalDegree ≤ k * d := by
    exact O.curveOracle.degree_le nodePoint
  have hfixed :=
    largeAnswerReader_fixedCurveCollision_prob_le
      (F := F) (m := m) (d := d) (k := k)
      scalars hscalars nodePoint curvePoly Qs hcurveDeg hQdeg
  refine (eventProb_mono ?_).trans hfixed
  intro sampleScalar hsample
  rcases hsample with ⟨Q, hQ, hne, heq⟩
  exact ⟨curvePoly, by simp, Q, hQ, hne, heq⟩

/--
Proposition 4.1 of the paper for the sample space of the large-answer reader.

After fixing the input tuple, a non-forced scalar, and the tester randomness,
the checked point `c(t)` is uniform over `F^m` when the anchor point is
uniform.  This is what allows Lemma 3.5 to be applied inside the
large-answer reader soundness proof.
-/
theorem largeAnswerReader_checkPoint_anchor_eventProb_eq
    {m k : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (input : Fin k → PpcptoPoint F m)
    (sampleScalar :
      PpcptoCurveBadScalars.NonForcedScalar (K := F)
        (ppcptoForcedScalars scalars))
    (testerRand : LargeAnswerTesterRand K F m)
    (E : PpcptoPoint F m → Prop) [DecidablePred E] :
    eventProb (fun anchorPoint : PpcptoPoint F m =>
      E
        (largeAnswerReaderCheckPoint (K := K) (F := F) (m := m)
          scalars input (anchorPoint, (sampleScalar, testerRand)))) =
      eventProb E := by
  classical
  let fixedPoint : Fin (k + 1) → PpcptoPoint F m :=
    fun node =>
      if hnode : (node : ℕ) < k then
        input ⟨node, hnode⟩
      else
        fun _ => 0
  have hnodePoint :
      ∀ anchorPoint : PpcptoPoint F m,
        (fun node : Fin (k + 1) =>
          if node = Fin.last k then anchorPoint else fixedPoint node) =
          ppcptoTupleNodePoint input anchorPoint := by
    intro anchorPoint
    funext node s
    by_cases hlast : node = Fin.last k
    · subst node
      simp [ppcptoTupleNodePoint]
    · have hlt : (node : ℕ) < k := by
        have hle : (node : ℕ) ≤ k := Nat.le_of_lt_succ node.isLt
        have hne : (node : ℕ) ≠ k := by
          intro hval
          apply hlast
          exact Fin.ext hval
        omega
      simp [fixedPoint, ppcptoTupleNodePoint, hlast, hlt]
  have hcoord :
      Set.InjOn scalars (Finset.univ : Finset (Fin (k + 1))) := by
    intro i _hi j _hj hij
    exact hscalars hij
  have ht :
      ∀ i : Fin (k + 1), i ∈ (Finset.univ : Finset (Fin (k + 1))) →
        i ≠ Fin.last k → sampleScalar.1 0 ≠ scalars i := by
    intro i _hi hi_ne
    have hlt : (i : ℕ) < k := by
      have hle : (i : ℕ) ≤ k := Nat.le_of_lt_succ i.isLt
      have hne : (i : ℕ) ≠ k := by
        intro hval
        apply hi_ne
        exact Fin.ext hval
      omega
    have hforced : scalars i ∈ ppcptoForcedScalars scalars := by
      unfold ppcptoForcedScalars
      refine Finset.mem_image.mpr ?_
      refine ⟨⟨i, hlt⟩, Finset.mem_univ _, ?_⟩
      exact congrArg scalars (Fin.ext rfl)
    intro hti
    exact sampleScalar.2 (by simpa [hti] using hforced)
  have hindexed :=
    PpcptoRandomCurve.randomAnchorCurve_eventProb_eq_indexed
      (K := F) (σ := Fin m)
      (nodes := (Finset.univ : Finset (Fin (k + 1))))
      (coord := scalars) (anchor := Fin.last k)
      (Finset.mem_univ _) hcoord ht fixedPoint E
  have hrewrite :
      (fun anchorPoint : PpcptoPoint F m =>
        E
          (largeAnswerReaderCheckPoint (K := K) (F := F) (m := m)
            scalars input (anchorPoint, (sampleScalar, testerRand)))) =
        (fun anchorPoint : PpcptoPoint F m =>
          E
            (ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1)))
              scalars
              (fun node : Fin (k + 1) =>
                if node = Fin.last k then anchorPoint else fixedPoint node)
              (sampleScalar.1 0))) := by
    funext anchorPoint
    congr 1
    simp [largeAnswerReaderCheckPoint, ppcptoTupleCurvePoint,
      hnodePoint anchorPoint]
  rw [hrewrite]
  exact hindexed

/--
Fixed-scalar point-check transfer for Lemma 4.3 of the paper.

For each sampled non-forced scalar, averaging over the random anchor and the
large-answer tester randomness gives exactly the Lemma 3.5 point-sample event.
-/
theorem largeAnswerReader_pointCheck_fixedScalar_eventProb_eq
    [Fintype K] [Fintype Fˣ]
    {m d k : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (f : PpcptoPoint F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d)
    (input : Fin k → PpcptoPoint F m)
    (sampleScalar :
      PpcptoCurveBadScalars.NonForcedScalar (K := F)
        (ppcptoForcedScalars scalars))
    (Qs : Finset (MvPolynomial (Fin m) F)) :
    eventProb (fun sample : PpcptoPoint F m × LargeAnswerTesterRand K F m =>
      largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d)
          f A
          (largeAnswerReaderCheckPoint (K := K) (F := F) (m := m)
            scalars input (sample.1, (sampleScalar, sample.2)), sample.2) ∧
        ppcptoPointMissesGlobalList f Qs
          (largeAnswerReaderCheckPoint (K := K) (F := F) (m := m)
            scalars input (sample.1, (sampleScalar, sample.2)))) =
      eventProb (fun sample : PpcptoPoint F m × LargeAnswerTesterRand K F m =>
        largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d)
            f A sample ∧
          ppcptoPointMissesGlobalList f Qs sample.1) := by
  classical
  rw [eventProb_prod_eq_avg_left, eventProb_prod_eq_avg_left]
  congr 1
  funext testerRand
  exact largeAnswerReader_checkPoint_anchor_eventProb_eq
    (K := K) (F := F) scalars hscalars input sampleScalar testerRand
    (fun x : PpcptoPoint F m =>
      largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d)
          f A (x, testerRand) ∧
        ppcptoPointMissesGlobalList f Qs x)

/--
Full point-check transfer for Lemma 4.3 of the paper.

The event that the large reader's point low-degree test accepts while the
checked point is outside the global list has exactly the same probability as
the Lemma 3.5 event over a uniform point and tester randomness.
-/
theorem largeAnswerReader_pointCheck_eventProb_eq
    [Fintype K] [Fintype Fˣ]
    {m d k : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (f : PpcptoPoint F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d)
    (input : Fin k → PpcptoPoint F m)
    (Qs : Finset (MvPolynomial (Fin m) F)) :
    eventProb (fun rand : LargeAnswerReaderRand K F m (scalars := scalars) =>
      largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d)
          f A
          (largeAnswerReaderCheckPoint (K := K) (F := F) (m := m)
            scalars input rand, rand.2.2) ∧
        ppcptoPointMissesGlobalList f Qs
          (largeAnswerReaderCheckPoint (K := K) (F := F) (m := m)
            scalars input rand)) =
      eventProb (fun sample : PpcptoPoint F m × LargeAnswerTesterRand K F m =>
        largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d)
            f A sample ∧
          ppcptoPointMissesGlobalList f Qs sample.1) := by
  classical
  let Scalar :=
    PpcptoCurveBadScalars.NonForcedScalar (K := F) (ppcptoForcedScalars scalars)
  let Point := PpcptoPoint F m
  let Tester := LargeAnswerTesterRand K F m
  let lhsEvent : Point × (Scalar × Tester) → Prop :=
    fun rand =>
      largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d)
          f A
          (largeAnswerReaderCheckPoint (K := K) (F := F) (m := m)
            scalars input rand, rand.2.2) ∧
        ppcptoPointMissesGlobalList f Qs
          (largeAnswerReaderCheckPoint (K := K) (F := F) (m := m)
            scalars input rand)
  let reassocEvent : Scalar × (Point × Tester) → Prop :=
    fun sample =>
      largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d)
          f A
          (largeAnswerReaderCheckPoint (K := K) (F := F) (m := m)
            scalars input (sample.2.1, (sample.1, sample.2.2)), sample.2.2) ∧
        ppcptoPointMissesGlobalList f Qs
          (largeAnswerReaderCheckPoint (K := K) (F := F) (m := m)
            scalars input (sample.2.1, (sample.1, sample.2.2)))
  let pointEvent : Point × Tester → Prop :=
    fun sample =>
      largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d)
          f A sample ∧
        ppcptoPointMissesGlobalList f Qs sample.1
  let e : Point × (Scalar × Tester) ≃ Scalar × (Point × Tester) :=
  {
    toFun := fun rand => (rand.2.1, (rand.1, rand.2.2))
    invFun := fun sample => (sample.2.1, (sample.1, sample.2.2))
    left_inv := by
      intro rand
      rfl
    right_inv := by
      intro sample
      rfl
  }
  have hreassoc :
      eventProb lhsEvent = eventProb reassocEvent := by
    exact eventProb_equiv e lhsEvent reassocEvent (by intro rand; rfl)
  have hScalarNonempty : Nonempty Scalar := by
    refine ⟨⟨fun _ : Fin 1 => scalars (Fin.last k), ?_⟩⟩
    intro hmem
    rw [ppcptoForcedScalars] at hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _hj, hj⟩
    have hidx : Fin.castSucc j = Fin.last k := hscalars hj
    have hval := congrArg Fin.val hidx
    simp at hval
    omega
  let : Nonempty Scalar := hScalarNonempty
  change eventProb lhsEvent = eventProb pointEvent
  calc
    eventProb lhsEvent = eventProb reassocEvent := hreassoc
    _ = Probability.avg (fun sampleScalar : Scalar =>
          eventProb (fun sample : Point × Tester =>
            reassocEvent (sampleScalar, sample))) := by
          exact eventProb_prod_eq_avg_right reassocEvent
    _ = Probability.avg (fun _sampleScalar : Scalar => eventProb pointEvent) := by
          apply Probability.avg_eq_of_const
          intro sampleScalar
          exact largeAnswerReader_pointCheck_fixedScalar_eventProb_eq
            (K := K) (F := F) scalars hscalars f A input sampleScalar Qs
    _ = eventProb pointEvent := by
          unfold Probability.avg
          have hcard : (Fintype.card Scalar : ℝ) ≠ 0 := by
            exact_mod_cast (Fintype.card_ne_zero : Fintype.card Scalar ≠ 0)
          simp [Finset.sum_const, nsmul_eq_mul, hcard]

end

end
end PCP.MRAlmostLinear
