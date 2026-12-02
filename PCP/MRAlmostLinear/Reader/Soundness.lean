import PCP.MRAlmostLinear.Curve.BadScalars
import Codes.ListDecoding.DistributionalSoundness

/-!
# Curve-reader soundness for Moshkovitz–Raz curves (Lemma 7.3)

This file proves the counting part of Lemma 7.3 of Moshkovitz–Raz, *Sub-constant error
probabilistically checkable proof of almost-linear size*, for given finite candidate lists.

The point low-degree test enters as a `ListDecoderCertificate` (a finite global list with an
outside-list acceptance bound), and the curve reader as an outside-list bound against a finite
list of univariate curve candidates.  The main theorem `curveReaderSoundness_prob_le` shows: if
the curve reader output passes the point check but does not agree with any global candidate on
the forced query nodes, then the curve reader was outside its curve list, or the point test was
outside its global list, or a bad scalar collision occurred; the probability is at most the sum
of the three error terms.
-/

namespace PCP.MRAlmostLinear
section
open PCP.MRLowDegree
open DHK

noncomputable section

open scoped BigOperators
open Probability Codes

namespace PpcptoReaderSoundness

variable {K ι σ : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [DecidableEq ι] [DecidableEq σ]

/-- Scalar samples for the curve reader, conditioned away from the forced nodes. -/
abbrev ScalarSample (forbidden : Finset K) : Type _ :=
  PpcptoCurveBadScalars.NonForcedScalar (K := K) forbidden

/-- The ambient point reached by the interpolating curve at a scalar sample. -/
def scalarCurvePoint
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    {forbidden : Finset K} (x : ScalarSample (K := K) forbidden) : σ → K :=
  ppcptoInterpolatingCurve nodes coord point (x.1 0)

/--
The curve-reader output at a scalar sample `x` is explained by one of the univariate curve
candidates `C`: its value at the check scalar is `C(x)` and its value at each forced node `i` is
`C(coord i)`.
-/
def curveListMatch
    (nodes : Finset ι) (coord : ι → K)
    (curveCandidates : Finset (MvPolynomial (Fin 1) K))
    {forbidden : Finset K}
    (scalarOutput : ScalarSample (K := K) forbidden → K)
    (nodeOutput : ScalarSample (K := K) forbidden → ι → K)
    (x : ScalarSample (K := K) forbidden) : Prop :=
  ∃ C : MvPolynomial (Fin 1) K, C ∈ curveCandidates ∧
    scalarOutput x = MvPolynomial.eval x.1 C ∧
      ∀ i : ι, i ∈ nodes →
        nodeOutput x i = MvPolynomial.eval (fun _ : Fin 1 => coord i) C

/--
The reader's node outputs at a scalar sample are explained by one of the global candidates `P`:
the output at each forced node `i` is `P(point i)`.
-/
def globalOutputMatches
    (nodes : Finset ι) (point : ι → σ → K)
    (globalCandidates : Finset (MvPolynomial σ K))
    {forbidden : Finset K}
    (nodeOutput : ScalarSample (K := K) forbidden → ι → K)
    (x : ScalarSample (K := K) forbidden) : Prop :=
  ∃ P : MvPolynomial σ K, P ∈ globalCandidates ∧
    ∀ i : ι, i ∈ nodes → nodeOutput x i = MvPolynomial.eval (point i) P

/--
A bad scalar collision: some curve-list candidate differs from the restriction of some global
candidate to the current interpolating curve, but agrees with it at the sampled scalar.
-/
def badCurveScalar
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (curveCandidates : Finset (MvPolynomial (Fin 1) K))
    (globalCandidates : Finset (MvPolynomial σ K))
    {forbidden : Finset K}
    (x : ScalarSample (K := K) forbidden) : Prop :=
  ∃ C : MvPolynomial (Fin 1) K, C ∈ curveCandidates ∧
    ∃ P : MvPolynomial σ K, P ∈ globalCandidates ∧
      C ≠ ppcptoCurveRestriction nodes coord point P ∧
        MvPolynomial.eval x.1 C =
          MvPolynomial.eval x.1 (ppcptoCurveRestriction nodes coord point P)

omit [Fintype K] [DecidableEq K] in
/-- Evaluation of a one-variable polynomial is insensitive to the unique `Fin 1` coordinate. -/
theorem eval_finOne_eq_scalar
    {forbidden : Finset K} (x : ScalarSample (K := K) forbidden)
    (P : MvPolynomial (Fin 1) K) :
    MvPolynomial.eval x.1 P =
      MvPolynomial.eval (fun _ : Fin 1 => x.1 0) P := by
  have hx : x.1 = fun _ : Fin 1 => x.1 0 := by
    funext i
    fin_cases i
    rfl
  rw [hx]

omit [Fintype K] [DecidableEq K] in
/-- Evaluating a curve restriction at a scalar sample is evaluating the original polynomial at
the corresponding curve point. -/
theorem eval_ppcptoCurveRestriction_scalarSample
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (P : MvPolynomial σ K) {forbidden : Finset K}
    (x : ScalarSample (K := K) forbidden) :
    MvPolynomial.eval x.1 (ppcptoCurveRestriction nodes coord point P) =
      MvPolynomial.eval (scalarCurvePoint nodes coord point x) P := by
  rw [eval_finOne_eq_scalar x]
  exact eval_ppcptoCurveRestriction nodes coord point P (x.1 0)

omit [Fintype K] [DecidableEq K] in
/-- Global degree bounds transfer to the univariate curve restrictions. -/
theorem ppcptoCurveRestriction_totalDegree_le_bound
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (hcoord : Set.InjOn coord nodes)
    {dpoly dcurve : ℕ}
    (hdegreeBudget : dpoly * (nodes.card - 1) ≤ dcurve)
    (P : MvPolynomial σ K) (hPdeg : P.totalDegree ≤ dpoly) :
    (ppcptoCurveRestriction nodes coord point P).totalDegree ≤ dcurve := by
  exact (ppcptoCurveRestriction_totalDegree_le nodes coord point hcoord P).trans
    ((Nat.mul_le_mul_right (nodes.card - 1) hPdeg).trans hdegreeBudget)

/--
The bad-scalar collision probability is at most
`|curveCandidates| · |globalCandidates| · dcurve / (|K| - |forbidden|)`, when the curve
candidates have degree at most `dcurve`, the global candidates degree at most `dpoly`, and
`dpoly (|nodes| - 1) ≤ dcurve`. The proof applies
`PpcptoCurveBadScalars.badCurveCollision_prob_le_card_mul_degree_div_card_sub_card` to the list
of curve restrictions of the global candidates.
-/
theorem badCurveScalar_prob_le_card_mul_degree_div_card_sub_card
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (hcoord : Set.InjOn coord nodes)
    (forbidden : Finset K) {dpoly dcurve : ℕ}
    (hforbidden : forbidden.card < Fintype.card K)
    (hdegreeBudget : dpoly * (nodes.card - 1) ≤ dcurve)
    (curveCandidates : Finset (MvPolynomial (Fin 1) K))
    (globalCandidates : Finset (MvPolynomial σ K))
    (hcurveDeg :
      ∀ C : MvPolynomial (Fin 1) K, C ∈ curveCandidates → C.totalDegree ≤ dcurve)
    (hglobalDeg :
      ∀ P : MvPolynomial σ K, P ∈ globalCandidates → P.totalDegree ≤ dpoly) :
    eventProb (badCurveScalar
      (K := K) nodes coord point curveCandidates globalCandidates
      (forbidden := forbidden)) ≤
      ((curveCandidates.card * globalCandidates.card : ℕ) : ℝ) *
        ((dcurve : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ)) := by
  classical
  let globalRestrictions : Finset (MvPolynomial (Fin 1) K) :=
    globalCandidates.image (ppcptoCurveRestriction nodes coord point)
  have hglobalRestrictionsDeg :
      ∀ R : MvPolynomial (Fin 1) K, R ∈ globalRestrictions → R.totalDegree ≤ dcurve := by
    intro R hR
    rcases Finset.mem_image.mp hR with ⟨P, hP, rfl⟩
    exact ppcptoCurveRestriction_totalDegree_le_bound
      nodes coord point hcoord hdegreeBudget P (hglobalDeg P hP)
  have hcollision :=
    PpcptoCurveBadScalars.badCurveCollision_prob_le_card_mul_degree_div_card_sub_card
      (K := K) forbidden hforbidden curveCandidates globalRestrictions
      hcurveDeg hglobalRestrictionsDeg
  have hsubset :
      ∀ x : ScalarSample (K := K) forbidden,
        badCurveScalar
          (K := K) nodes coord point curveCandidates globalCandidates
          (forbidden := forbidden) x →
          ∃ C : MvPolynomial (Fin 1) K, C ∈ curveCandidates ∧
            ∃ R : MvPolynomial (Fin 1) K, R ∈ globalRestrictions ∧
              C ≠ R ∧ MvPolynomial.eval x.1 C = MvPolynomial.eval x.1 R := by
    intro x hx
    rcases hx with ⟨C, hC, P, hP, hne, heq⟩
    exact ⟨C, hC, ppcptoCurveRestriction nodes coord point P,
      Finset.mem_image.mpr ⟨P, hP, rfl⟩, hne, heq⟩
  have hmono := eventProb_mono hsubset
  have hcardImage : globalRestrictions.card ≤ globalCandidates.card :=
    Finset.card_image_le
  have hcardReal :
      ((curveCandidates.card * globalRestrictions.card : ℕ) : ℝ) ≤
        ((curveCandidates.card * globalCandidates.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left curveCandidates.card hcardImage
  have hmu_nonneg :
      0 ≤ (dcurve : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ) := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    eventProb (badCurveScalar
      (K := K) nodes coord point curveCandidates globalCandidates
      (forbidden := forbidden))
        ≤ eventProb (fun x : ScalarSample (K := K) forbidden =>
            ∃ C : MvPolynomial (Fin 1) K, C ∈ curveCandidates ∧
              ∃ R : MvPolynomial (Fin 1) K, R ∈ globalRestrictions ∧
                C ≠ R ∧ MvPolynomial.eval x.1 C = MvPolynomial.eval x.1 R) := hmono
    _ ≤ ((curveCandidates.card * globalRestrictions.card : ℕ) : ℝ) *
          ((dcurve : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ)) := hcollision
    _ ≤ ((curveCandidates.card * globalCandidates.card : ℕ) : ℝ) *
          ((dcurve : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hcardReal hmu_nonneg

omit [Fintype K] in
/--
The pointwise case split in the proof of Lemma 7.3.

Suppose the curve reader output is explained by a univariate curve-list
candidate `C`, and the scalar check value also equals the restriction of a
global candidate `P` to the sampled curve.  Then either:

* `C` is exactly the restriction of `P`, in which case the forced node outputs
  are explained by `P`; or
* `C` is different from that restriction, in which case the sampled scalar is
  a bad scalar collision.
-/
theorem globalOutputMatches_or_badCurveScalar_of_curveListMatch_and_globalScalarMatch
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (hcoord : Set.InjOn coord nodes)
    (curveCandidates : Finset (MvPolynomial (Fin 1) K))
    (globalCandidates : Finset (MvPolynomial σ K))
    {forbidden : Finset K}
    (scalarOutput : ScalarSample (K := K) forbidden → K)
    (nodeOutput : ScalarSample (K := K) forbidden → ι → K)
    (x : ScalarSample (K := K) forbidden)
    (hcurveMatch :
      curveListMatch nodes coord curveCandidates scalarOutput nodeOutput x)
    (P : MvPolynomial σ K) (hP : P ∈ globalCandidates)
    (hscalarP :
      scalarOutput x =
        MvPolynomial.eval (scalarCurvePoint nodes coord point x) P) :
    globalOutputMatches nodes point globalCandidates nodeOutput x ∨
      badCurveScalar nodes coord point curveCandidates globalCandidates x := by
  classical
  rcases hcurveMatch with ⟨curvePoly, hcurvePoly, hscalar, hnodes⟩
  have hcollisionEq :
      MvPolynomial.eval x.1 curvePoly =
        MvPolynomial.eval x.1 (ppcptoCurveRestriction nodes coord point P) := by
    calc
      MvPolynomial.eval x.1 curvePoly = scalarOutput x := hscalar.symm
      _ = MvPolynomial.eval (scalarCurvePoint nodes coord point x) P := hscalarP
      _ = MvPolynomial.eval x.1 (ppcptoCurveRestriction nodes coord point P) :=
            (eval_ppcptoCurveRestriction_scalarSample nodes coord point P x).symm
  by_cases hsame : curvePoly = ppcptoCurveRestriction nodes coord point P
  · left
    refine ⟨P, hP, ?_⟩
    intro i hi
    calc
      nodeOutput x i = MvPolynomial.eval (fun _ : Fin 1 => coord i) curvePoly :=
            hnodes i hi
      _ =
          MvPolynomial.eval (fun _ : Fin 1 => coord i)
            (ppcptoCurveRestriction nodes coord point P) := by
            rw [hsame]
      _ = MvPolynomial.eval (point i) P :=
            eval_ppcptoCurveRestriction_node nodes coord point hcoord hi P
  · right
    exact ⟨curvePoly, hcurvePoly, P, hP, hsame, hcollisionEq⟩

/--
Pointwise cover for the three bad events in Lemma 7.3.

An accepting checked reader output that is not explained by any global
candidate lies in one of three events:

* the curve reader was outside its curve list;
* the point low-degree test value was outside the global list; or
* a curve-list polynomial and a global restriction collide at the sampled
  scalar.

`curveReaderSoundness_prob_le` union-bounds these three events.
-/
theorem curveReaderUnexplainedAccept_imp_curveOutside_or_pointOutside_or_badCurveScalar
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (hcoord : Set.InjOn coord nodes)
    (curveCandidates : Finset (MvPolynomial (Fin 1) K))
    (globalCandidates : Finset (MvPolynomial σ K))
    {forbidden : Finset K}
    (pointCert :
      ExternalIngredients.ListDecoderCertificate
        (ScalarSample (K := K) forbidden)
        {P : MvPolynomial σ K // P ∈ globalCandidates} K)
    (curveAccepts : ScalarSample (K := K) forbidden → Prop)
    (scalarOutput : ScalarSample (K := K) forbidden → K)
    (nodeOutput : ScalarSample (K := K) forbidden → ι → K)
    (hCandidateValue :
      ∀ (P : {P : MvPolynomial σ K // P ∈ globalCandidates})
          (x : ScalarSample (K := K) forbidden),
        pointCert.candidateValue P x =
          MvPolynomial.eval (scalarCurvePoint nodes coord point x) P.1)
    (x : ScalarSample (K := K) forbidden)
    (hbad :
      curveAccepts x ∧ pointCert.accepts x ∧ scalarOutput x = pointCert.observed x ∧
        ¬ globalOutputMatches nodes point globalCandidates nodeOutput x) :
    (curveAccepts x ∧
        ¬ curveListMatch nodes coord curveCandidates scalarOutput nodeOutput x) ∨
      (pointCert.accepts x ∧
        ListSoundness.missesAll pointCert.observed pointCert.candidateValue x) ∨
        badCurveScalar nodes coord point curveCandidates globalCandidates x := by
  classical
  rcases hbad with ⟨hcurveAccept, hpointAccept, hcheck, hnotGlobal⟩
  by_cases hcurveMatch :
      curveListMatch nodes coord curveCandidates scalarOutput nodeOutput x
  · by_cases hpointMiss :
      ListSoundness.missesAll pointCert.observed pointCert.candidateValue x
    · exact Or.inr (Or.inl ⟨hpointAccept, hpointMiss⟩)
    · have hglobalMatch :
          ∃ P : {P : MvPolynomial σ K // P ∈ globalCandidates},
            pointCert.observed x = pointCert.candidateValue P x := by
        simpa [ListSoundness.missesAll] using hpointMiss
      rcases hcurveMatch with ⟨curvePoly, hcurvePoly, hscalar, hnodes⟩
      rcases hglobalMatch with ⟨P, hobs⟩
      have hscalarP :
          scalarOutput x =
            MvPolynomial.eval (scalarCurvePoint nodes coord point x) P.1 := by
        calc
          scalarOutput x = pointCert.observed x := hcheck
          _ = pointCert.candidateValue P x := hobs
          _ = MvPolynomial.eval (scalarCurvePoint nodes coord point x) P.1 :=
                hCandidateValue P x
      rcases
          globalOutputMatches_or_badCurveScalar_of_curveListMatch_and_globalScalarMatch
            nodes coord point hcoord curveCandidates globalCandidates
            scalarOutput nodeOutput x
            ⟨curvePoly, hcurvePoly, hscalar, hnodes⟩ P.1 P.2 hscalarP with
        hglobal | hcollision
      · exfalso
        exact hnotGlobal hglobal
      · exact Or.inr (Or.inr hcollision)
  · exact Or.inl ⟨hcurveAccept, hcurveMatch⟩

/--
Curve-reader soundness bound for Lemma 7.3.

The list-decoding inputs are:

* `pointCert`, the low-degree-test certificate with global list `globalCandidates` for the
  checked point `c(t)` (`hCandidateValue`: its candidate values are evaluations at the curve
  point);
* `hcurveOutside`, the bound `curveError` on the probability that the curve reader accepts with
  an output outside the curve list.

Conclusion: the probability that the curve reader and the point test accept, the scalar output
equals the observed point value, and the node outputs are not explained by any global candidate
is at most `curveError + pointCert.listError + c`, where
`c = |curveCandidates| · |globalCandidates| · dcurve / (|K| - |forbidden|)` is the bad-scalar
collision term.
-/
theorem curveReaderSoundness_prob_le
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (hcoord : Set.InjOn coord nodes)
    (forbidden : Finset K) {dpoly dcurve : ℕ}
    (hforbidden : forbidden.card < Fintype.card K)
    (hdegreeBudget : dpoly * (nodes.card - 1) ≤ dcurve)
    (curveCandidates : Finset (MvPolynomial (Fin 1) K))
    (globalCandidates : Finset (MvPolynomial σ K))
    (pointCert :
      ExternalIngredients.ListDecoderCertificate
        (ScalarSample (K := K) forbidden)
        {P : MvPolynomial σ K // P ∈ globalCandidates} K)
    (curveAccepts : ScalarSample (K := K) forbidden → Prop)
    (scalarOutput : ScalarSample (K := K) forbidden → K)
    (nodeOutput : ScalarSample (K := K) forbidden → ι → K)
    {curveError : ℝ}
    (hCandidateValue :
      ∀ (P : {P : MvPolynomial σ K // P ∈ globalCandidates})
          (x : ScalarSample (K := K) forbidden),
        pointCert.candidateValue P x =
          MvPolynomial.eval (scalarCurvePoint nodes coord point x) P.1)
    (hcurveOutside :
      eventProb (fun x : ScalarSample (K := K) forbidden =>
        curveAccepts x ∧
          ¬ curveListMatch nodes coord curveCandidates scalarOutput nodeOutput x) ≤
        curveError)
    (hcurveDeg :
      ∀ C : MvPolynomial (Fin 1) K, C ∈ curveCandidates → C.totalDegree ≤ dcurve)
    (hglobalDeg :
      ∀ P : MvPolynomial σ K, P ∈ globalCandidates → P.totalDegree ≤ dpoly) :
    eventProb (fun x : ScalarSample (K := K) forbidden =>
        curveAccepts x ∧ pointCert.accepts x ∧ scalarOutput x = pointCert.observed x ∧
          ¬ globalOutputMatches nodes point globalCandidates nodeOutput x)
      ≤ curveError + pointCert.listError +
        ((curveCandidates.card * globalCandidates.card : ℕ) : ℝ) *
          ((dcurve : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ)) := by
  classical
  let Bad : ScalarSample (K := K) forbidden → Prop :=
    fun x =>
      curveAccepts x ∧ pointCert.accepts x ∧ scalarOutput x = pointCert.observed x ∧
        ¬ globalOutputMatches nodes point globalCandidates nodeOutput x
  let CurveOutside : ScalarSample (K := K) forbidden → Prop :=
    fun x =>
      curveAccepts x ∧
        ¬ curveListMatch nodes coord curveCandidates scalarOutput nodeOutput x
  let PointOutside : ScalarSample (K := K) forbidden → Prop :=
    fun x =>
      pointCert.accepts x ∧
        ListSoundness.missesAll pointCert.observed pointCert.candidateValue x
  let Collision : ScalarSample (K := K) forbidden → Prop :=
    badCurveScalar nodes coord point curveCandidates globalCandidates
  have hpartition :
      ∀ x : ScalarSample (K := K) forbidden,
        Bad x → CurveOutside x ∨ PointOutside x ∨ Collision x := by
    intro x hx
    simpa [Bad, CurveOutside, PointOutside, Collision] using
      curveReaderUnexplainedAccept_imp_curveOutside_or_pointOutside_or_badCurveScalar
        nodes coord point hcoord curveCandidates globalCandidates
        pointCert curveAccepts scalarOutput nodeOutput hCandidateValue x hx
  have hcollision :
      eventProb Collision ≤
        ((curveCandidates.card * globalCandidates.card : ℕ) : ℝ) *
          ((dcurve : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ)) := by
    simpa [Collision] using
      badCurveScalar_prob_le_card_mul_degree_div_card_sub_card
        nodes coord point hcoord forbidden hforbidden hdegreeBudget
        curveCandidates globalCandidates hcurveDeg hglobalDeg
  have hmain :
      eventProb Bad ≤ curveError + pointCert.listError +
        ((curveCandidates.card * globalCandidates.card : ℕ) : ℝ) *
          ((dcurve : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ)) := by
    exact eventProb_union3_le_of_bounds
      (Ω := ScalarSample (K := K) forbidden)
      (Bad := Bad) (A := CurveOutside) (B := PointOutside) (C := Collision)
      hpartition hcurveOutside pointCert.outsideListBound hcollision
  simpa [Bad] using hmain

end PpcptoReaderSoundness

end

end
end PCP.MRAlmostLinear
