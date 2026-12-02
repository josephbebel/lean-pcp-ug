import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.SuccRightGrowth

/-!
# Rao front-end completion for the actual-MIST growth route

This file connects the concrete bounded-occurrence Max-3LIN/Rao affine outer
front end to the actual quantitative MIST successor-right compiler.  It does
not assume arbitrary core outer data: the core data, size bound, ordinary gap,
and right-degree envelope are built from the existing Rao construction.

The only remaining front-end datum is the genuine scalar growth feasibility
budget for the explicit actual-MIST list sizes.
-/

namespace UniqueGames.ConstantRegime

open Invariance.Mossel
open Invariance.Mossel.FiniteProbabilityMass
open scoped BigOperators

noncomputable section

namespace PCPMax3LIN

universe w

namespace SourceUniformBoundedOccurrenceMax3LINPCPCertificate

variable {Source : Type w} {IsYes : Source → Prop}

/-- The nonempty-equation side condition for the Rao affine outer from the source certificate. -/
theorem raoAffineOuter_eq_nonempty
    (H : SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{0, w}
      Source IsYes) :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      Nonempty (H.toBoundedOccurrenceMax3LINHardness.reduce η hη φ).Eq := by
  intro η hη φ
  change Nonempty (H.reduce η hη φ).I.Constraint
  infer_instance

/--
Size bound selected from the concrete Rao quantitative envelope.  It is just
large enough to dominate native folded vertices, native folded edges, and the
fixed q-ary long-code alphabet.
-/
def raoMosselMISTCoreSize
    (H : SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{0, w}
      Source IsYes)
    {q : ℕ} [NeZero q]
    {ε δ : ℝ} (params : SuccRightProjectionSelectedScalars q ε δ)
    (hepsOut : 0 < params.epsOut)
    (s : ℝ) (hs : 0 < s) (φ : Source) : ℕ :=
  let HB := H.toBoundedOccurrenceMax3LINHardness
  let Env :=
    HB.raoAffineOuter_quantitativeEnvelope
      (q := q)
      H.raoAffineOuter_eq_nonempty params.epsOut s hepsOut hs φ
  max (max Env.V Env.E) (Fintype.card (LongCodeValue q))

/--
Concrete Rao core data for the actual-MIST growth route.

The old analytic `Hprod` field is filled from the same actual quantitative
MIST theorem used later for growth-controlled list sizes, so this construction
does not reintroduce the existential analytic mismatch.
-/
def raoMosselMISTCoreData
    (H : SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{0, w}
      Source IsYes)
    {q : ℕ} [NeZero q]
    {ε δ : ℝ} (params : SuccRightProjectionSelectedScalars q ε δ)
    (hepsOut : 0 < params.epsOut)
    (s : ℝ) (hs : 0 < s) (φ : Source)
    (ordinarySize : Source → ℕ)
    (hsize :
      H.raoMosselMISTCoreSize params hepsOut s hs φ ≤ ordinarySize φ)
    (hcorr :
      projectionBlockMixtureCorrelationBound
          (H.toBoundedOccurrenceMax3LINHardness.raoAffineProjectionOuter
            params.epsOut s hepsOut hs φ).leftCoordCard params.ρ
        ≤ params.r)
    (hr0 : 0 < params.r)
    (hr1 : params.r < 1) :
    SuccRightProjectionSourceOuterDataCore
      (qOuter := 2) (q := q)
      IsYes ordinarySize params φ := by
  let HB := H.toBoundedOccurrenceMax3LINHardness
  let G := HB.raoAffineProjectionOuter params.epsOut s hepsOut hs φ
  let Env :=
    HB.raoAffineOuter_quantitativeEnvelope
      (q := q)
      H.raoAffineOuter_eq_nonempty params.epsOut s hepsOut hs φ
  let sizeφ : ℕ := H.raoMosselMISTCoreSize params hepsOut s hs φ
  have hdeg :
      NeZero (BoundedOccurrenceMax3LINHardness.raoOuterDegree s hs) := by
    dsimp [BoundedOccurrenceMax3LINHardness.raoOuterDegree,
      BoundedOccurrenceMax3LINHardness.raoOuterRepetitionCount]
    infer_instance
  have hvertex : Env.V ≤ sizeφ := by
    dsimp [sizeφ, raoMosselMISTCoreSize]
    exact (Nat.le_max_left Env.V Env.E).trans
      (Nat.le_max_left (max Env.V Env.E) (Fintype.card (LongCodeValue q)))
  have hedge : Env.E ≤ sizeφ := by
    dsimp [sizeφ, raoMosselMISTCoreSize]
    exact (Nat.le_max_right Env.V Env.E).trans
      (Nat.le_max_left (max Env.V Env.E) (Fintype.card (LongCodeValue q)))
  have hlabel : Fintype.card (LongCodeValue q) ≤ sizeφ := by
    dsimp [sizeφ, raoMosselMISTCoreSize]
    exact Nat.le_max_right (max Env.V Env.E) (Fintype.card (LongCodeValue q))
  have hprod :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
        (projectionBlockCommonSquarePadUniformAtomLower q G.leftCoordCard params.ρ)
        (projectionBlockMixtureCorrelationBound G.leftCoordCard params.ρ)
        params.r :=
    (projectionBlockUniformProductOverlapGrowthBoundsOfMosselMIST
      q G.leftCoordCard params.hρ1 hcorr hr0 hr1).quantitative.toExistential
  refine
    { deg := BoundedOccurrenceMax3LINHardness.raoOuterDegree s hs
      hdeg := hdeg
      G := G
      hU := Env.hU
      B :=
        HB.raoOuterRightDegreeBound params.epsOut s hepsOut hs
      s := s
      Hprod := hprod
      rightDegree := ?_
      completeness := ?_
      soundness := ?_
      vertexBudget := ?_
      edgeBudget := ?_
      labelBudget := hlabel.trans hsize }
  · exact
      HB.raoAffineProjectionOuter_rightDegreeBound
        params.epsOut s hepsOut hs φ
  · intro hyes
    exact
      HB.raoAffineProjectionOuter_completeness
        H.raoAffineOuter_eq_nonempty params.epsOut s hepsOut hs φ hyes
  · intro hno
    exact
      HB.raoAffineProjectionOuter_soundness
        H.raoAffineOuter_eq_nonempty params.epsOut s hepsOut hs φ hno
  · exact Env.vertexBound.trans (hvertex.trans hsize)
  · exact Env.edgeBound.trans (hedge.trans hsize)

/--
The scalar soundness budget associated to the concrete Rao core data and the
actual-MIST growth list sizes.
-/
def raoMosselMISTSoundBudget
    (H : SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{0, w}
      Source IsYes)
    {q : ℕ} [NeZero q]
    {ε δ : ℝ} (params : SuccRightProjectionSelectedScalars q ε δ)
    (hepsOut : 0 < params.epsOut)
    (s : ℝ) (hs : 0 < s) (φ : Source)
    (ordinarySize : Source → ℕ)
    (hsize :
      H.raoMosselMISTCoreSize params hepsOut s hs φ ≤ ordinarySize φ)
    (hcorr :
      projectionBlockMixtureCorrelationBound
          (H.toBoundedOccurrenceMax3LINHardness.raoAffineProjectionOuter
            params.epsOut s hepsOut hs φ).leftCoordCard params.ρ
        ≤ params.r)
    (hr0 : 0 < params.r)
    (hr1 : params.r < 1) : Prop :=
  let D :=
    H.raoMosselMISTCoreData params hepsOut s hs φ ordinarySize hsize
      hcorr hr0 hr1
  let hcorrD :
    projectionBlockMixtureCorrelationBound D.G.leftCoordCard params.ρ ≤
      params.r := by
    simpa [D, raoMosselMISTCoreData] using hcorr
  D.mosselMISTGrowthSoundBudget hcorrD hr0 hr1

/--
Concrete scalar-growth completion data for the source-uniform bounded
occurrence Max-3LIN/Rao front end.

All affine outer data and size bounds are produced internally from the Rao
construction.  The fields here are only the remaining parameter choices and the
true scalar feasibility proof for the explicit actual-MIST list budgets.
-/
structure MosselMISTGrowthCompletion
    (H : SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{0, w}
      Source IsYes) where
  q : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ℕ
  hq0 : ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ), NeZero (q hε hδ)
  scalars :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      SuccRightProjectionSelectedScalars (q hε hδ) ε δ
  epsOut_pos :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      0 < (scalars hε hδ).epsOut
  s : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ℝ
  s_pos :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      0 < s hε hδ
  corrBound :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      let params := scalars hε hδ
      let hepsOut := epsOut_pos hε hδ
      let hs := s_pos hε hδ
      projectionBlockMixtureCorrelationBound
          (H.toBoundedOccurrenceMax3LINHardness.raoAffineProjectionOuter
            params.epsOut (s hε hδ) hepsOut hs φ).leftCoordCard params.ρ
        ≤ params.r
  r_pos :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      0 < (scalars hε hδ).r
  r_lt_one :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      (scalars hε hδ).r < 1
  tau_le_one :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      qaryGaussianBenchmark (q hε hδ) (scalars hε hδ).r +
          (scalars hε hδ).η ≤ 1
  soundBudget :
    ∀ {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (φ : Source),
      letI : NeZero (q hε hδ) := hq0 hε hδ
      let params := scalars hε hδ
      let hepsOut := epsOut_pos hε hδ
      let hs := s_pos hε hδ
      let hcorr := corrBound hε hδ φ
      let ordinarySize : Source → ℕ := fun ψ =>
        H.raoMosselMISTCoreSize params hepsOut (s hε hδ) hs ψ
      let hsize :
        H.raoMosselMISTCoreSize params hepsOut (s hε hδ) hs φ ≤
          ordinarySize φ := le_rfl
      H.raoMosselMISTSoundBudget params hepsOut (s hε hδ) hs φ
        ordinarySize
        hsize hcorr (r_pos hε hδ) (r_lt_one hε hδ)

namespace MosselMISTGrowthCompletion

variable
  {H : SourceUniformBoundedOccurrenceMax3LINPCPCertificate.{0, w}
    Source IsYes}

/-- The source-size function induced by the concrete Rao quantitative envelope. -/
def size (C : MosselMISTGrowthCompletion H) (ε δ : ℝ) (φ : Source) : ℕ :=
  if hε : 0 < ε then
    if hδ : 0 < δ then
      letI : NeZero (C.q hε hδ) := C.hq0 hε hδ
      let params := C.scalars hε hδ
      H.raoMosselMISTCoreSize params (C.epsOut_pos hε hδ)
        (C.s hε hδ) (C.s_pos hε hδ) φ
    else 0
  else 0

/--
For fixed positive verifier targets, the concrete Rao growth completion
constructs the final compressed Unique Games output family directly.
-/
def outputFamily
    (C : MosselMISTGrowthCompletion H)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes (C.size ε δ) ε δ := by
  let q := C.q hε hδ
  letI : NeZero q := C.hq0 hε hδ
  let params := C.scalars hε hδ
  let hepsOut := C.epsOut_pos hε hδ
  let s := C.s hε hδ
  let hs := C.s_pos hε hδ
  let ordinarySize : Source → ℕ := fun φ =>
    H.raoMosselMISTCoreSize params hepsOut s hs φ
  have hsize : C.size ε δ = ordinarySize := by
    funext φ
    dsimp [size, ordinarySize]
    rw [dite_eq_left hε, dite_eq_left hδ]
  let compiled :
      ∀ φ : Source,
        SuccRightProjectionCompiledOutput q (ordinarySize φ) (IsYes φ) ε δ := by
    intro φ
    let hcorr := C.corrBound hε hδ φ
    have hsizeφ :
        H.raoMosselMISTCoreSize params hepsOut s hs φ ≤ ordinarySize φ := le_rfl
    let D :=
      H.raoMosselMISTCoreData params hepsOut s hs φ ordinarySize hsizeφ
        hcorr (C.r_pos hε hδ) (C.r_lt_one hε hδ)
    have budget : D.MosselMISTGrowthBudget := by
      refine
        { corrBound := hcorr
          r_pos := C.r_pos hε hδ
          r_lt_one := C.r_lt_one hε hδ
          soundBudget := ?_
          tau_le_one := C.tau_le_one hε hδ }
      simpa [D, raoMosselMISTSoundBudget, ordinarySize, hsizeφ]
        using C.soundBudget hε hδ φ
    exact D.compileFromMosselMISTGrowthBudget hε budget
  let output : ∀ φ : Source, LongCodeCompressedUGGapOutput (IsYes φ) ε δ := by
    intro φ
    exact (compiled φ).output
  let family : LongCodeCompressedUGGapOutputFamily IsYes ordinarySize ε δ :=
    { output := output
      sizeBounds := by
        intro φ
        dsimp [output]
        exact (compiled φ).sizeBounds }
  have hfamily :
      LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes ordinarySize ε δ := by
    exact
      { family := family
        labelBound := q
        labelCardBound := by
          intro φ
          dsimp [output]
          have hcard : Fintype.card (LongCodeValue q) = q := by
            simp [q, LongCodeValue, ZMod.card]
          exact (compiled φ).labelCardBound.trans (le_of_eq hcard) }
  rw [hsize]
  exact hfamily

/--
Concrete bounded-occurrence Max-3LIN/Rao growth completion gives the final
fixed-alphabet Unique Games source theorem.
-/
def toSourceFixedAlphabetUGCTheorem
    (C : MosselMISTGrowthCompletion H) :
    SourceFixedAlphabetUGCTheorem Source IsYes :=
  { size := C.size
    output := by
      intro ε δ hε hδ
      exact C.outputFamily hε hδ }

end MosselMISTGrowthCompletion

end SourceUniformBoundedOccurrenceMax3LINPCPCertificate

end PCPMax3LIN

end

end UniqueGames.ConstantRegime
