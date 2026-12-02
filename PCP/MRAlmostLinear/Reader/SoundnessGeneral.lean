import PCP.MRAlmostLinear.Reader.Soundness

/-!
# Curve-reader soundness over an arbitrary sample space

`PCP.MRAlmostLinear.PpcptoReaderSoundness.curveReaderSoundness_prob_le` (Lemma 7.3 of
Moshkovitz–Raz, *Sub-constant error probabilistically checkable proof of almost-linear size*)
has sample space `ScalarSample forbidden`, the conditioned curve parameter.  That is the right
space for the Moshkovitz–Raz reader, whose point check is a function of the scalar.

Other applications sample more than the scalar.  The reconstruction procedure of
Arora–Sudan, *Improved low-degree testing and its applications*, picks a scalar `a`, computes
the curve point `C(a)`, and then picks a random line through `C(a)` on which to run the
low-degree test; the test's acceptance is therefore a function of the pair, not of `a` alone.
The same is true of the plane–point test `PCP.HarshaSudan.ldtAcceptsAt`, whose randomness is a
plane together with a parameter.

This file proves the same bound over an arbitrary finite sample space `Ω` with a projection
`proj : Ω → ScalarSample forbidden` whose pushforward is uniform
(`curveReaderSoundness_prob_le_of_proj`).  The pointwise case split
(`globalOutputMatches_or_badCurveScalar_of_curveListMatch_and_globalScalarMatch`) is applied to
the constant functions `fun _ => scalarOutput ω`, `fun _ => nodeOutput ω`, and the collision
bound is transported along `proj`.  Taking `Ω := ScalarSample forbidden` and `proj := id`
gives the original theorem (`curveReaderSoundness_prob_le_of_proj_id`).
-/

namespace PCP.MRAlmostLinear
section
open PCP.MRLowDegree
open DHK

noncomputable section

open scoped BigOperators
open Codes Probability

namespace PpcptoReaderSoundness

variable {K ι σ : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [DecidableEq ι] [DecidableEq σ]
variable {Ω : Type*}

/-- `curveListMatch`, read at a sample `ω` whose curve parameter is `proj ω`. -/
def curveListMatchOn
    (nodes : Finset ι) (coord : ι → K)
    (curveCandidates : Finset (MvPolynomial (Fin 1) K))
    {forbidden : Finset K} (proj : Ω → ScalarSample (K := K) forbidden)
    (scalarOutput : Ω → K) (nodeOutput : Ω → ι → K) (ω : Ω) : Prop :=
  ∃ C : MvPolynomial (Fin 1) K, C ∈ curveCandidates ∧
    scalarOutput ω = MvPolynomial.eval (proj ω).1 C ∧
      ∀ i : ι, i ∈ nodes →
        nodeOutput ω i = MvPolynomial.eval (fun _ : Fin 1 => coord i) C

/-- `globalOutputMatches`, read at a sample `ω`; it does not depend on the curve parameter. -/
def globalOutputMatchesOn
    (nodes : Finset ι) (point : ι → σ → K)
    (globalCandidates : Finset (MvPolynomial σ K))
    (nodeOutput : Ω → ι → K) (ω : Ω) : Prop :=
  ∃ P : MvPolynomial σ K, P ∈ globalCandidates ∧
    ∀ i : ι, i ∈ nodes → nodeOutput ω i = MvPolynomial.eval (point i) P

omit [Fintype K] [DecidableEq K] [DecidableEq ι] in
/-- The `Ω`-indexed predicates are the original ones read at the constant functions
`fun _ => scalarOutput ω` and `fun _ => nodeOutput ω`, evaluated at `proj ω`. -/
theorem curveListMatchOn_iff
    (nodes : Finset ι) (coord : ι → K)
    (curveCandidates : Finset (MvPolynomial (Fin 1) K))
    {forbidden : Finset K} (proj : Ω → ScalarSample (K := K) forbidden)
    (scalarOutput : Ω → K) (nodeOutput : Ω → ι → K) (ω : Ω) :
    curveListMatchOn nodes coord curveCandidates proj scalarOutput nodeOutput ω ↔
      curveListMatch nodes coord curveCandidates
        (fun _ : ScalarSample (K := K) forbidden => scalarOutput ω)
        (fun _ : ScalarSample (K := K) forbidden => nodeOutput ω) (proj ω) :=
  Iff.rfl

omit [Fintype K] [DecidableEq K] [DecidableEq ι] [DecidableEq σ] in
theorem globalOutputMatchesOn_iff
    (nodes : Finset ι) (point : ι → σ → K)
    (globalCandidates : Finset (MvPolynomial σ K))
    {forbidden : Finset K} (proj : Ω → ScalarSample (K := K) forbidden)
    (nodeOutput : Ω → ι → K) (ω : Ω) :
    globalOutputMatchesOn nodes point globalCandidates nodeOutput ω ↔
      globalOutputMatches nodes point globalCandidates
        (fun _ : ScalarSample (K := K) forbidden => nodeOutput ω) (proj ω) :=
  Iff.rfl

omit [Fintype K] in
/-- **Three-way split at an arbitrary sample.** An accepting checked reader output at `ω` that
is not explained by any global candidate is outside the curve list, or outside the global list
of the point test, or `proj ω` is a bad scalar collision. The proof applies the
`ScalarSample`-indexed split
(`globalOutputMatches_or_badCurveScalar_of_curveListMatch_and_globalScalarMatch`) to the constant
functions carrying `ω`'s outputs. -/
theorem unexplainedAccept_imp_curveOutside_or_pointOutside_or_badCurveScalar_on
    [Fintype Ω]
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (hcoord : Set.InjOn coord nodes)
    (curveCandidates : Finset (MvPolynomial (Fin 1) K))
    (globalCandidates : Finset (MvPolynomial σ K))
    {forbidden : Finset K} (proj : Ω → ScalarSample (K := K) forbidden)
    (pointCert :
      ExternalIngredients.ListDecoderCertificate Ω
        {P : MvPolynomial σ K // P ∈ globalCandidates} K)
    (curveAccepts : Ω → Prop)
    (scalarOutput : Ω → K) (nodeOutput : Ω → ι → K)
    (hCandidateValue :
      ∀ (P : {P : MvPolynomial σ K // P ∈ globalCandidates}) (ω : Ω),
        pointCert.candidateValue P ω =
          MvPolynomial.eval (scalarCurvePoint nodes coord point (proj ω)) P.1)
    (ω : Ω)
    (hbad :
      curveAccepts ω ∧ pointCert.accepts ω ∧ scalarOutput ω = pointCert.observed ω ∧
        ¬ globalOutputMatchesOn nodes point globalCandidates nodeOutput ω) :
    (curveAccepts ω ∧
        ¬ curveListMatchOn nodes coord curveCandidates proj scalarOutput nodeOutput ω) ∨
      (pointCert.accepts ω ∧
        ListSoundness.missesAll pointCert.observed pointCert.candidateValue ω) ∨
        badCurveScalar nodes coord point curveCandidates globalCandidates (proj ω) := by
  classical
  rcases hbad with ⟨hcurveAccept, hpointAccept, hcheck, hnotGlobal⟩
  by_cases hcurveMatch :
      curveListMatchOn nodes coord curveCandidates proj scalarOutput nodeOutput ω
  · by_cases hpointMiss :
      ListSoundness.missesAll pointCert.observed pointCert.candidateValue ω
    · exact Or.inr (Or.inl ⟨hpointAccept, hpointMiss⟩)
    · have hglobalMatch :
          ∃ P : {P : MvPolynomial σ K // P ∈ globalCandidates},
            pointCert.observed ω = pointCert.candidateValue P ω := by
        simpa [ListSoundness.missesAll] using hpointMiss
      rcases hglobalMatch with ⟨P, hobs⟩
      have hscalarP :
          scalarOutput ω =
            MvPolynomial.eval (scalarCurvePoint nodes coord point (proj ω)) P.1 := by
        calc
          scalarOutput ω = pointCert.observed ω := hcheck
          _ = pointCert.candidateValue P ω := hobs
          _ = MvPolynomial.eval (scalarCurvePoint nodes coord point (proj ω)) P.1 :=
                hCandidateValue P ω
      rcases
          globalOutputMatches_or_badCurveScalar_of_curveListMatch_and_globalScalarMatch
            nodes coord point hcoord curveCandidates globalCandidates
            (fun _ : ScalarSample (K := K) forbidden => scalarOutput ω)
            (fun _ : ScalarSample (K := K) forbidden => nodeOutput ω) (proj ω)
            ((curveListMatchOn_iff nodes coord curveCandidates proj scalarOutput
              nodeOutput ω).1 hcurveMatch) P.1 P.2 hscalarP with
        hglobal | hcollision
      · exact absurd
          ((globalOutputMatchesOn_iff nodes point globalCandidates proj nodeOutput ω).2 hglobal)
          hnotGlobal
      · exact Or.inr (Or.inr hcollision)
  · exact Or.inl ⟨hcurveAccept, hcurveMatch⟩

/-- **Curve-reader soundness over an arbitrary sample space.**

`proj` extracts the curve parameter from a sample, and `hproj` says the extraction is
measure-preserving: the curve parameter is uniform on `ScalarSample forbidden`.  The other
hypotheses are those of `curveReaderSoundness_prob_le`, read on `Ω`.

The bound has the same three summands: the curve reader's outside-list error, the point test's
list-decoding error, and the bad-scalar collision term. -/
theorem curveReaderSoundness_prob_le_of_proj
    [Fintype Ω]
    (nodes : Finset ι) (coord : ι → K) (point : ι → σ → K)
    (hcoord : Set.InjOn coord nodes)
    (forbidden : Finset K) {dpoly dcurve : ℕ}
    (hforbidden : forbidden.card < Fintype.card K)
    (hdegreeBudget : dpoly * (nodes.card - 1) ≤ dcurve)
    (curveCandidates : Finset (MvPolynomial (Fin 1) K))
    (globalCandidates : Finset (MvPolynomial σ K))
    (proj : Ω → ScalarSample (K := K) forbidden)
    (hproj : ∀ E : ScalarSample (K := K) forbidden → Prop,
      eventProb (fun ω : Ω => E (proj ω)) = eventProb E)
    (pointCert :
      ExternalIngredients.ListDecoderCertificate Ω
        {P : MvPolynomial σ K // P ∈ globalCandidates} K)
    (curveAccepts : Ω → Prop)
    (scalarOutput : Ω → K) (nodeOutput : Ω → ι → K)
    {curveError : ℝ}
    (hCandidateValue :
      ∀ (P : {P : MvPolynomial σ K // P ∈ globalCandidates}) (ω : Ω),
        pointCert.candidateValue P ω =
          MvPolynomial.eval (scalarCurvePoint nodes coord point (proj ω)) P.1)
    (hcurveOutside :
      eventProb (fun ω : Ω =>
        curveAccepts ω ∧
          ¬ curveListMatchOn nodes coord curveCandidates proj scalarOutput nodeOutput ω) ≤
        curveError)
    (hcurveDeg :
      ∀ C : MvPolynomial (Fin 1) K, C ∈ curveCandidates → C.totalDegree ≤ dcurve)
    (hglobalDeg :
      ∀ P : MvPolynomial σ K, P ∈ globalCandidates → P.totalDegree ≤ dpoly) :
    eventProb (fun ω : Ω =>
        curveAccepts ω ∧ pointCert.accepts ω ∧ scalarOutput ω = pointCert.observed ω ∧
          ¬ globalOutputMatchesOn nodes point globalCandidates nodeOutput ω)
      ≤ curveError + pointCert.listError +
        ((curveCandidates.card * globalCandidates.card : ℕ) : ℝ) *
          ((dcurve : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ)) := by
  classical
  have hcollision :
      eventProb (fun ω : Ω =>
          badCurveScalar nodes coord point curveCandidates globalCandidates (proj ω)) ≤
        ((curveCandidates.card * globalCandidates.card : ℕ) : ℝ) *
          ((dcurve : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ)) := by
    rw [hproj (badCurveScalar nodes coord point curveCandidates globalCandidates)]
    exact badCurveScalar_prob_le_card_mul_degree_div_card_sub_card
      nodes coord point hcoord forbidden hforbidden hdegreeBudget
      curveCandidates globalCandidates hcurveDeg hglobalDeg
  exact eventProb_union3_le_of_bounds
    (Ω := Ω)
    (hBad := fun ω hω =>
      unexplainedAccept_imp_curveOutside_or_pointOutside_or_badCurveScalar_on
        nodes coord point hcoord curveCandidates globalCandidates proj pointCert
        curveAccepts scalarOutput nodeOutput hCandidateValue ω hω)
    hcurveOutside pointCert.outsideListBound hcollision

/-- At `Ω := ScalarSample forbidden` and `proj := id` the general theorem gives
`curveReaderSoundness_prob_le` (with `hproj` holding by `rfl`). -/
theorem curveReaderSoundness_prob_le_of_proj_id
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
          ((dcurve : ℝ) / ((Fintype.card K - forbidden.card : ℕ) : ℝ)) :=
  curveReaderSoundness_prob_le_of_proj nodes coord point hcoord forbidden hforbidden
    hdegreeBudget curveCandidates globalCandidates id (fun _ => rfl) pointCert
    curveAccepts scalarOutput nodeOutput hCandidateValue hcurveOutside hcurveDeg hglobalDeg

end PpcptoReaderSoundness

end

end
end PCP.MRAlmostLinear
