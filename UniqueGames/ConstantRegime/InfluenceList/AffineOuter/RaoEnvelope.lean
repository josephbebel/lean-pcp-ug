import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.SuccRight
import UniqueGames.ConstantRegime.InfluenceList.MosselProduct.FixedAlphabet
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.OuterGapFromMax3LINRao

/-!
# Quantitative envelopes for Rao affine projection outers

This file packages the explicit finite quantities attached to the concrete Rao
tensor-repeated affine projection outer.  The data here is the front-end
growth envelope needed by the successor-right Mossel compiler: repetition
count, Max-3LIN slack, right-degree bound, affine label-cardinality, and native
folded query vertex/edge bounds.
-/

namespace UniqueGames.ConstantRegime

open Invariance.Mossel
open Invariance.Mossel.FiniteProbabilityMass
open scoped BigOperators

noncomputable section

universe u v w

section
open UniqueGames.ProjectionOuter

variable {RL RR D : ℕ}

section Vertex

variable [NeZero RL] [NeZero RR] (G : ProjectionOuter RL RR D)

omit [NeZero RR] in
/-- Exact canonical-slice cardinality for left native folded vertices. -/
theorem _root_.UniqueGames.ProjectionOuter.card_nativeLeftVertex_eq_canonical
    (q : ℕ) [NeZero q] :
    Fintype.card (G.NativeLeftVertex q)
      =
    Fintype.card G.U * Fintype.card (LongCodeCanonicalSlice q RL) := by
  let e :
      G.NativeLeftVertex q ≃ G.U × LongCodeCanonicalSlice q RL :=
    Equiv.prodCongr (Equiv.refl G.U)
      (longCodeShiftQuotientEquivCanonicalSlice (q := q) (R := RL))
  simpa [NativeLeftVertex, Fintype.card_prod] using Fintype.card_congr e

omit [NeZero RR] in
/-- The left native folded vertex set is bounded by the full left query cube. -/
theorem _root_.UniqueGames.ProjectionOuter.card_nativeLeftVertex_le
    (q : ℕ) [NeZero q] :
    Fintype.card (G.NativeLeftVertex q)
      ≤
    Fintype.card G.U * q ^ RL := by
  rw [G.card_nativeLeftVertex_eq_canonical q]
  exact Nat.mul_le_mul_left _ (card_LongCodeCanonicalSlice_le q RL)

omit [NeZero RL] in
/-- Exact canonical-slice cardinality for right native folded vertices. -/
theorem _root_.UniqueGames.ProjectionOuter.card_nativeRightVertex_eq_canonical
    (q : ℕ) [NeZero q] :
    Fintype.card (G.NativeRightVertex q)
      =
    Fintype.card G.V * Fintype.card (LongCodeCanonicalSlice q RR) := by
  let e :
      G.NativeRightVertex q ≃ G.V × LongCodeCanonicalSlice q RR :=
    Equiv.prodCongr (Equiv.refl G.V)
      (longCodeShiftQuotientEquivCanonicalSlice (q := q) (R := RR))
  simpa [NativeRightVertex, Fintype.card_prod] using Fintype.card_congr e

omit [NeZero RL] in
/-- The right native folded vertex set is bounded by the full right query cube. -/
theorem _root_.UniqueGames.ProjectionOuter.card_nativeRightVertex_le
    (q : ℕ) [NeZero q] :
    Fintype.card (G.NativeRightVertex q)
      ≤
    Fintype.card G.V * q ^ RR := by
  rw [G.card_nativeRightVertex_eq_canonical q]
  exact Nat.mul_le_mul_left _ (card_LongCodeCanonicalSlice_le q RR)

/-- Exact canonical-slice cardinality for bipartite native folded vertices. -/
theorem _root_.UniqueGames.ProjectionOuter.card_nativeFoldedVertex_eq_canonical
    (q : ℕ) [NeZero q] :
    Fintype.card (G.NativeFoldedVertex q)
      =
    Fintype.card G.U * Fintype.card (LongCodeCanonicalSlice q RL) +
      Fintype.card G.V * Fintype.card (LongCodeCanonicalSlice q RR) := by
  rw [show
      Fintype.card (G.NativeFoldedVertex q)
        =
      Fintype.card (G.NativeLeftVertex q) +
      Fintype.card (G.NativeRightVertex q) by
        simp [NativeFoldedVertex]]
  rw [G.card_nativeLeftVertex_eq_canonical q, G.card_nativeRightVertex_eq_canonical q]

/--
The native folded vertex type is bounded by the two outer vertex sets times
full long-code cubes.
-/
theorem _root_.UniqueGames.ProjectionOuter.card_nativeFoldedVertex_le
    (q : ℕ) [NeZero q] :
    Fintype.card (G.NativeFoldedVertex q)
      ≤
    Fintype.card G.U * q ^ RL + Fintype.card G.V * q ^ RR := by
  rw [G.card_nativeFoldedVertex_eq_canonical q]
  have hleft := G.card_nativeLeftVertex_le q
  have hright := G.card_nativeRightVertex_le q
  rw [G.card_nativeLeftVertex_eq_canonical q] at hleft
  rw [G.card_nativeRightVertex_eq_canonical q] at hright
  exact Nat.add_le_add hleft hright

end Vertex

section Edge

variable (G : ProjectionOuter RL RR D)

/-- Exact cardinality for bipartite native folded projection samples. -/
theorem _root_.UniqueGames.ProjectionOuter.card_nativeFoldedEdge_eq
    (q : ℕ) [NeZero q] :
    Fintype.card (G.NativeFoldedEdge q)
      =
    Fintype.card G.E * q ^ RR * q ^ RL := by
  rw [show
      Fintype.card (G.NativeFoldedEdge q)
        =
      Fintype.card G.E * Fintype.card (LongCodePoint q RR) *
        Fintype.card (LongCodePoint q RL) by
        simp [NativeFoldedEdge, Fintype.card_prod, mul_assoc]]
  rw [card_LongCodePoint q RR, card_LongCodePoint q RL]

end Edge

end

/--
Quantitative finite envelope for the successor-right native UG attached to an
affine projection outer.

The fields are intentionally bundled so downstream scalar feasibility lemmas
can refer to named quantities rather than repeating the native folded types.
-/
structure RaoAffineOuterQuantitativeEnvelope
    {qOuter deg q : ℕ} [NeZero qOuter] [NeZero q]
    (G : AffineProjectionOuter qOuter deg) where
  hU : Nonempty G.U
  hdeg : NeZero deg
  D : ℕ
  C : ℕ
  B : ℕ
  V : ℕ
  E : ℕ
  degree_eq : D = deg
  rightDegree : G.RightDegreeBound B
  leftCoordCard_eq : G.leftCoordCard = C
  vertexBound :
    letI : Nonempty G.U := hU
    letI : NeZero deg := hdeg
    Fintype.card ((G.toSuccRightProjectionOuter).NativeFoldedVertex q) ≤ V
  edgeBound :
    letI : Nonempty G.U := hU
    letI : NeZero deg := hdeg
    Fintype.card ((G.toSuccRightProjectionOuter).NativeFoldedEdge q) ≤ E

/--
Gap and quantitative envelope for an affine projection outer.

This is the finite front-end package used by the successor-right Mossel
compiler: the ordinary YES/NO gap, right-degree/size envelope, and fixed
alphabet cardinality.
-/
structure RaoAffineOuterGapEnvelope
    {qOuter deg q : ℕ} [NeZero qOuter] [NeZero q]
    (G : AffineProjectionOuter qOuter deg) (p : Prop) (ε s : ℝ) where
  quantitative : RaoAffineOuterQuantitativeEnvelope (q := q) G
  completeness :
    p →
      ∃ labU : G.LeftLabeling,
      ∃ labV : G.RightLabeling,
        1 - ε ≤ G.value labU labV
  soundness :
    ¬ p →
      ∀ labU : G.LeftLabeling,
      ∀ labV : G.RightLabeling,
        G.value labU labV ≤ s
  labelCard_eq : Fintype.card (LongCodeValue q) = q

namespace RaoAffineOuterQuantitativeEnvelope

variable {qOuter deg q : ℕ} [NeZero qOuter] [NeZero q]
variable {G : AffineProjectionOuter qOuter deg}

/--
Analytic inputs with which the successor-right Mossel compiler is run on an
outer envelope.

The actual block length and threshold are chosen existentially by the compiler
from these parameters and the envelope's right-degree bound.
-/
structure MosselCompilerInput
    (Env : RaoAffineOuterQuantitativeEnvelope (q := q) G) where
  ρ : ℝ
  r : ℝ
  η : ℝ
  ν : ℝ
  epsOut : ℝ
  s : ℝ
  hρ0 : 0 ≤ ρ
  hρ1 : ρ < 1
  hη : 0 < η
  Hprod :
    CompleteFiniteOrthonormalEnsemble.UniformProductOverlapUpperBoundFromAtomCorrelation
      (projectionBlockCommonSquarePadUniformAtomLower q G.leftCoordCard ρ)
      (projectionBlockMixtureCorrelationBound G.leftCoordCard ρ)
      r
  hepsOut : 0 ≤ epsOut

variable (Env : RaoAffineOuterQuantitativeEnvelope (q := q) G)

/-- The existential package selected by the successor-right Mossel compiler. -/
def chosenMosselCompilerPackage
    (I : MosselCompilerInput Env) :
    ℕ × { Θ : ℝ // 0 < Θ } := by
  letI : Nonempty G.U := Env.hU
  letI : NeZero deg := Env.hdeg
  let hpack :=
    G.toSuccRightProjectionOuter_nativeUG_gapCompiler_of_uniformProductOverlap_mixture
      (q := q) (ρ := I.ρ) (r := I.r) (η := I.η)
      (ν := I.ν) (epsOut := I.epsOut) (s := I.s) (B := Env.B)
      I.hρ0 I.hρ1 I.hη I.Hprod Env.rightDegree I.hepsOut
  let Lblock : ℕ := Classical.choose hpack
  let hpackΘ := Classical.choose_spec hpack
  let Θ : ℝ := Classical.choose hpackΘ
  exact ⟨Lblock, ⟨Θ, (Classical.choose_spec hpackΘ).1⟩⟩

/-- The block length chosen by the successor-right Mossel compiler. -/
def chosenMosselLblock
    (I : MosselCompilerInput Env) : ℕ :=
  (Env.chosenMosselCompilerPackage I).1

/-- The threshold chosen by the successor-right Mossel compiler. -/
def chosenMosselTheta
    (I : MosselCompilerInput Env) : ℝ :=
  (Env.chosenMosselCompilerPackage I).2.1

/-- Positivity of the compiler-selected Mossel threshold. -/
theorem chosenMosselTheta_pos
    (I : MosselCompilerInput Env) :
    0 < Env.chosenMosselTheta I :=
  (Env.chosenMosselCompilerPackage I).2.2

/-- The common padded answer-block budget at the chosen Mossel block length. -/
def chosenMosselBlockBudget
    (I : MosselCompilerInput Env) : ℝ :=
  ProjectionOuter.commonPaddedAnswerBlockBudget q (Env.chosenMosselLblock I)

/-- The real left-list budget expression determined by the outer envelope. -/
def chosenMosselLeftRealBudget
    (I : MosselCompilerInput Env) : ℝ :=
  (Env.D : ℝ) * (Env.C : ℝ) *
    (Env.chosenMosselBlockBudget I / Env.chosenMosselTheta I)

/-- The real right-list budget expression determined by the outer envelope. -/
def chosenMosselRightRealBudget
    (I : MosselCompilerInput Env) : ℝ :=
  (Env.B : ℝ) *
    (Env.chosenMosselBlockBudget I / Env.chosenMosselTheta I)

/--
Natural list sizes selected by ceiling from the actual compiler block length
and threshold.
-/
structure MosselChosenListBudget
    (I : MosselCompilerInput Env) where
  NU : ℕ
  NV : ℕ
  leftBudgetEnvelope :
    Env.chosenMosselLeftRealBudget I ≤ (NU : ℝ)
  rightBudgetEnvelope :
    Env.chosenMosselRightRealBudget I ≤ (NV : ℝ)
  leftBudgetCompiler :
    (deg : ℝ) * (G.leftCoordCard : ℝ) *
        (Env.chosenMosselBlockBudget I / Env.chosenMosselTheta I) ≤
      (NU : ℝ)
  rightBudgetCompiler :
    (Env.B : ℝ) *
        (Env.chosenMosselBlockBudget I / Env.chosenMosselTheta I) ≤
      (NV : ℝ)

/--
Theorem 4.1: chosen Mossel list budget.

After the successor-right Mossel compiler has selected `Lblock` and `Θ`, the
real list-budget expressions are bounded by concrete natural list sizes chosen
by `Nat.ceil`.
-/
def chosenMosselListBudget
    (I : MosselCompilerInput Env) :
    MosselChosenListBudget Env I where
  NU := Nat.ceil (Env.chosenMosselLeftRealBudget I)
  NV := Nat.ceil (Env.chosenMosselRightRealBudget I)
  leftBudgetEnvelope := Nat.le_ceil _
  rightBudgetEnvelope := Nat.le_ceil _
  leftBudgetCompiler := by
    have hceil := Nat.le_ceil (Env.chosenMosselLeftRealBudget I)
    have hD : (Env.D : ℝ) = (deg : ℝ) := by
      exact_mod_cast Env.degree_eq
    have hC : (G.leftCoordCard : ℝ) = (Env.C : ℝ) := by
      exact_mod_cast Env.leftCoordCard_eq
    rw [← hD, hC]
    simpa [chosenMosselLeftRealBudget] using hceil
  rightBudgetCompiler := by
    simpa [chosenMosselRightRealBudget]
      using Nat.le_ceil (Env.chosenMosselRightRealBudget I)

/--
Existential form of the chosen Mossel list-budget theorem, matching the
paper-level statement with `D_s`, `C_s`, `B_s`, `M_s`, and `Θ_s`.
-/
theorem exists_chosenMosselListBudget
    (I : MosselCompilerInput Env) :
    ∃ NU NV : ℕ,
      (Env.D : ℝ) * (Env.C : ℝ) *
          (Env.chosenMosselBlockBudget I / Env.chosenMosselTheta I) ≤
        (NU : ℝ) ∧
      (Env.B : ℝ) *
          (Env.chosenMosselBlockBudget I / Env.chosenMosselTheta I) ≤
        (NV : ℝ) := by
  let budget := Env.chosenMosselListBudget I
  exact ⟨budget.NU, budget.NV, budget.leftBudgetEnvelope, budget.rightBudgetEnvelope⟩

end RaoAffineOuterQuantitativeEnvelope

namespace AffineProjectionOuter

/-- Lemma 8.3: repeated affine label dimensions multiply by the repetition count. -/
theorem tensorLabelDim_eq_mul (k m : ℕ) :
    tensorLabelDim k m = k * m := by
  simp [tensorLabelDim]

variable {q deg : ℕ} [NeZero q] (G : AffineProjectionOuter q deg)

/-- Left affine dimension after tensor repetition. -/
theorem tensorRepeat_leftDim_eq (k : ℕ) :
    (G.tensorRepeat k).a = k * G.a := by
  simp [tensorLabelDim_eq_mul]

/-- Right affine dimension after tensor repetition. -/
theorem tensorRepeat_rightDim_eq (k : ℕ) :
    (G.tensorRepeat k).b = k * G.b := by
  simp [tensorLabelDim_eq_mul]

/-- Cardinality of an affine label space over `ZMod q`. -/
theorem card_affineLabelSpace (q m : ℕ) [NeZero q] :
    Fintype.card (AffineLabelSpace q m) = q ^ m := by
  simp [AffineLabelSpace, ZMod.card]

/-- Lemma 8.4 input: binary affine label spaces have cardinality `2^m`. -/
theorem card_affineLabelSpace_two (m : ℕ) :
    Fintype.card (AffineLabelSpace 2 m) = 2 ^ m := by
  simp

/-- Lemma 8.4: the binary left coordinate cardinality is `2^a`. -/
theorem leftCoordCard_eq_pow_two {deg : ℕ}
    (G : AffineProjectionOuter 2 deg) :
    G.leftCoordCard = 2 ^ G.a := by
  simp [leftCoordCard]

/-- Lemma 8.4 after tensor repetition: binary left coordinates have size `2^(k*a₀)`. -/
theorem tensorRepeat_leftCoordCard_eq_pow_two {deg : ℕ}
    (G : AffineProjectionOuter 2 deg) (k : ℕ) :
    (G.tensorRepeat k).leftCoordCard = 2 ^ (k * G.a) := by
  rw [leftCoordCard_eq_pow_two]
  rw [G.tensorRepeat_leftDim_eq k]

/--
Left half of Lemma 8.5: for the successor-right projection outer, left native
folded vertices are bounded by the full left query cube.
-/
theorem toSuccRightProjectionOuter_card_nativeLeftVertex_le
    {qInner : ℕ} [NeZero qInner] [Nonempty G.U] [NeZero deg] :
    Fintype.card ((G.toSuccRightProjectionOuter).NativeLeftVertex qInner)
      ≤
    Fintype.card G.U * qInner ^ G.leftCoordCard :=
  (G.toSuccRightProjectionOuter).card_nativeLeftVertex_le qInner

/--
Total Lemma 8.5 vertex bound for the current bipartite native folded vertex
type.  The total vertex set is a sum of left and right folded vertices, so the
valid bound has both endpoint terms.
-/
theorem toSuccRightProjectionOuter_card_nativeFoldedVertex_le_sum
    {qInner : ℕ} [NeZero qInner] [Nonempty G.U] [NeZero deg] :
    Fintype.card ((G.toSuccRightProjectionOuter).NativeFoldedVertex qInner)
      ≤
    Fintype.card G.U * qInner ^ G.leftCoordCard +
      Fintype.card G.V * qInner ^ G.rightSuccCoordCard :=
  (G.toSuccRightProjectionOuter).card_nativeFoldedVertex_le qInner

/--
Lemma 8.5 edge bound, sharpened to equality: successor-right native folded
edges are an affine incidence `(u, k)` and full right/left query points.
-/
theorem toSuccRightProjectionOuter_card_nativeFoldedEdge_eq
    {qInner : ℕ} [NeZero qInner] [Nonempty G.U] [NeZero deg] :
    Fintype.card ((G.toSuccRightProjectionOuter).NativeFoldedEdge qInner)
      =
    Fintype.card G.U * deg * qInner ^ G.leftCoordCard *
      qInner ^ G.rightSuccCoordCard := by
  have hE :
      Fintype.card (G.toSuccRightProjectionOuter).E = Fintype.card G.U * deg := by
    change Fintype.card (G.U × Fin deg) = Fintype.card G.U * deg
    simp [Fintype.card_prod]
  rw [(G.toSuccRightProjectionOuter).card_nativeFoldedEdge_eq qInner]
  rw [hE]
  ac_rfl

/-- Lemma 8.5 edge bound in inequality form. -/
theorem toSuccRightProjectionOuter_card_nativeFoldedEdge_le
    {qInner : ℕ} [NeZero qInner] [Nonempty G.U] [NeZero deg] :
    Fintype.card ((G.toSuccRightProjectionOuter).NativeFoldedEdge qInner)
      ≤
    Fintype.card G.U * deg * qInner ^ G.leftCoordCard *
      qInner ^ G.rightSuccCoordCard := by
  exact le_of_eq G.toSuccRightProjectionOuter_card_nativeFoldedEdge_eq

end AffineProjectionOuter

namespace BoundedOccurrenceMax3LINHardness

variable {Source : Type w} {IsYes : Source → Prop}

/-- Lemma 8.2: the three-query repeated edge dimension is `3^k`. -/
theorem tensorEdgeDim_three_eq_pow (k : ℕ) :
    AffineProjectionOuter.tensorEdgeDim 3 k = 3 ^ k := by
  simp [AffineProjectionOuter.tensorEdgeDim]

/-- The concrete Rao repetition count selected for ordinary soundness `s`. -/
def raoOuterRepetitionCount (s : ℝ) (hs : 0 < s) : ℕ :=
  affineProjectionOuterRaoRepetitionCountF2 s hs

/-- The Max-3LIN slack fed to the base affine projection outer before Rao repetition. -/
def raoOuterEta (ε s : ℝ) (hs : 0 < s) : ℝ :=
  affineProjectionGapMax3LINEta ε (raoOuterRepetitionCount s hs)

/-- Positivity of the slack used by the Rao affine outer envelope. -/
theorem raoOuterEta_pos (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) :
    0 < raoOuterEta ε s hs := by
  unfold raoOuterEta raoOuterRepetitionCount
  exact affineProjectionGapMax3LINEta_pos hε _

/-- The degree/index dimension of the concrete Rao tensor-repeated affine outer. -/
def raoOuterDegree (s : ℝ) (hs : 0 < s) : ℕ :=
  AffineProjectionOuter.tensorEdgeDim 3 (raoOuterRepetitionCount s hs)

/-- The concrete Rao outer degree is the expected `3^k` edge-index dimension. -/
theorem raoOuterDegree_eq_pow (s : ℝ) (hs : 0 < s) :
    raoOuterDegree s hs = 3 ^ raoOuterRepetitionCount s hs := by
  simp [raoOuterDegree, tensorEdgeDim_three_eq_pow]

/-- The explicit right-degree bound for the concrete Rao affine outer. -/
def raoOuterRightDegreeBound
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) : ℕ :=
  let η := raoOuterEta ε s hs
  let hη : 0 < η := raoOuterEta_pos ε s hε hs
  (3 * H.occurrenceBound η hη) ^ raoOuterRepetitionCount s hs

/-- The concrete tensor-repeated affine projection outer used by the Rao family. -/
def raoAffineProjectionOuter
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (φ : Source) :
    AffineProjectionOuter 2 (raoOuterDegree s hs) :=
  let k := raoOuterRepetitionCount s hs
  let η := raoOuterEta ε s hs
  let hη : 0 < η := raoOuterEta_pos ε s hε hs
  show AffineProjectionOuter 2 (AffineProjectionOuter.tensorEdgeDim 3 k) from
    (H.affineProjectionOuter η hη φ).tensorRepeat k

/-- Lemma 8.1: Rao repetition gives the concrete repeated right-degree bound. -/
theorem raoAffineProjectionOuter_rightDegreeBound
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (φ : Source) :
    (H.raoAffineProjectionOuter ε s hε hs φ).RightDegreeBound
      (raoOuterRightDegreeBound H ε s hε hs) := by
  let k := raoOuterRepetitionCount s hs
  let η := raoOuterEta ε s hs
  let hη : 0 < η := raoOuterEta_pos ε s hε hs
  dsimp [raoAffineProjectionOuter, raoOuterRightDegreeBound,
    raoOuterDegree, raoOuterRepetitionCount, raoOuterEta, k, η, hη]
  exact (H.affineProjectionOuter η hη φ).tensorRepeat_rightDegreeBound
    (H.affineProjectionOuter_rightDegreeBound η hη φ)

/-- Lemma 8.3 for the concrete Rao outer: left affine dimension after repetition. -/
theorem raoAffineProjectionOuter_leftDim_eq
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (φ : Source) :
    (H.raoAffineProjectionOuter ε s hε hs φ).a =
      raoOuterRepetitionCount s hs *
        (H.affineProjectionOuter (raoOuterEta ε s hs)
          (raoOuterEta_pos ε s hε hs) φ).a := by
  let k := raoOuterRepetitionCount s hs
  let η := raoOuterEta ε s hs
  let hη : 0 < η := raoOuterEta_pos ε s hε hs
  dsimp [raoAffineProjectionOuter, raoOuterDegree, raoOuterEta,
    raoOuterRepetitionCount, k, η, hη]
  exact (H.affineProjectionOuter η hη φ).tensorRepeat_leftDim_eq k

/-- Lemma 8.3 for the concrete Rao outer: right affine dimension after repetition. -/
theorem raoAffineProjectionOuter_rightDim_eq
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (φ : Source) :
    (H.raoAffineProjectionOuter ε s hε hs φ).b =
      raoOuterRepetitionCount s hs *
        (H.affineProjectionOuter (raoOuterEta ε s hs)
          (raoOuterEta_pos ε s hε hs) φ).b := by
  let k := raoOuterRepetitionCount s hs
  let η := raoOuterEta ε s hs
  let hη : 0 < η := raoOuterEta_pos ε s hε hs
  dsimp [raoAffineProjectionOuter, raoOuterDegree, raoOuterEta,
    raoOuterRepetitionCount, k, η, hη]
  exact (H.affineProjectionOuter η hη φ).tensorRepeat_rightDim_eq k

/-- Lemma 8.4 for the concrete Rao outer: binary left coordinate cardinality. -/
theorem raoAffineProjectionOuter_leftCoordCard_eq_pow
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (φ : Source) :
    (H.raoAffineProjectionOuter ε s hε hs φ).leftCoordCard =
      2 ^ (raoOuterRepetitionCount s hs *
        (H.affineProjectionOuter (raoOuterEta ε s hs)
          (raoOuterEta_pos ε s hε hs) φ).a) := by
  let k := raoOuterRepetitionCount s hs
  let η := raoOuterEta ε s hs
  let hη : 0 < η := raoOuterEta_pos ε s hε hs
  dsimp [raoAffineProjectionOuter, raoOuterDegree, raoOuterEta,
    raoOuterRepetitionCount, k, η, hη]
  exact (H.affineProjectionOuter η hη φ).tensorRepeat_leftCoordCard_eq_pow_two k

/--
The named Rao outer is definitionally the `outer` emitted by the existing Rao
affine-outer reduction family.
-/
theorem raoAffineProjectionOuter_eq_family_outer
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (hEq_nonempty :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source), Nonempty (H.reduce η hη φ).Eq)
    (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (φ : Source) :
    H.raoAffineProjectionOuter ε s hε hs φ
      =
    (H.affineProjectionOuterGapReductionFamilyRao hEq_nonempty).outer ε s hε hs φ := by
  rfl

/--
Theorem 3.1: quantitative Rao affine-outer envelope.

For a target ordinary soundness `s`, the concrete Rao family chooses
`k = affineProjectionOuterRaoRepetitionCountF2 s`, sets
`η = affineProjectionGapMax3LINEta ε k`, tensors the base affine projection
outer `k` times, and exposes the finite quantities needed by the
successor-right Mossel compiler.
-/
def raoAffineOuter_quantitativeEnvelope
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (hEq_nonempty :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source), Nonempty (H.reduce η hη φ).Eq)
    {q : ℕ} [NeZero q]
    (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (φ : Source) :
    RaoAffineOuterQuantitativeEnvelope (q := q)
      (H.raoAffineProjectionOuter ε s hε hs φ) := by
  let k := raoOuterRepetitionCount s hs
  let η := raoOuterEta ε s hs
  let hη : 0 < η := raoOuterEta_pos ε s hε hs
  let G0 := H.affineProjectionOuter η hη φ
  let G := H.raoAffineProjectionOuter ε s hε hs φ
  have hU0 : Nonempty G0.U := by
    change Nonempty (H.reduce η hη φ).Eq
    exact hEq_nonempty η hη φ
  letI : Nonempty G0.U := hU0
  have hU : Nonempty G.U := by
    dsimp [G, raoAffineProjectionOuter, raoOuterDegree, k, η, hη]
    exact ⟨fun _ => Classical.choice hU0⟩
  have hdeg : NeZero (raoOuterDegree s hs) := by
    dsimp [raoOuterDegree, raoOuterRepetitionCount]
    infer_instance
  letI : Nonempty G.U := hU
  letI : NeZero (raoOuterDegree s hs) := hdeg
  refine
    { hU := hU
      hdeg := hdeg
      D := raoOuterDegree s hs
      C := G.leftCoordCard
      B := raoOuterRightDegreeBound H ε s hε hs
      V := Fintype.card G.U * q ^ G.leftCoordCard +
        Fintype.card G.V * q ^ G.rightSuccCoordCard
      E := Fintype.card G.U * raoOuterDegree s hs *
        q ^ G.leftCoordCard * q ^ G.rightSuccCoordCard
      degree_eq := rfl
      rightDegree := ?_
      leftCoordCard_eq := rfl
      vertexBound := ?_
      edgeBound := ?_ }
  · exact H.raoAffineProjectionOuter_rightDegreeBound ε s hε hs φ
  · exact G.toSuccRightProjectionOuter_card_nativeFoldedVertex_le_sum
  · exact G.toSuccRightProjectionOuter_card_nativeFoldedEdge_le

/-- YES completeness for the concrete Rao affine-projection outer. -/
theorem raoAffineProjectionOuter_completeness
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (hEq_nonempty :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source), Nonempty (H.reduce η hη φ).Eq)
    (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (φ : Source) :
    IsYes φ →
      ∃ labU : (H.raoAffineProjectionOuter ε s hε hs φ).LeftLabeling,
      ∃ labV : (H.raoAffineProjectionOuter ε s hε hs φ).RightLabeling,
        1 - ε ≤ (H.raoAffineProjectionOuter ε s hε hs φ).value labU labV := by
  intro hyes
  let F := H.affineProjectionOuterGapReductionFamilyRao hEq_nonempty
  have hcomp := F.completeness ε s hε hs φ hyes
  change
    ∃ labU : (F.outer ε s hε hs φ).LeftLabeling,
    ∃ labV : (F.outer ε s hε hs φ).RightLabeling,
      1 - ε ≤ (F.outer ε s hε hs φ).value labU labV
  exact hcomp

/-- NO ordinary soundness for the concrete Rao affine-projection outer. -/
theorem raoAffineProjectionOuter_soundness
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (hEq_nonempty :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source), Nonempty (H.reduce η hη φ).Eq)
    (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (φ : Source) :
    ¬ IsYes φ →
      ∀ labU : (H.raoAffineProjectionOuter ε s hε hs φ).LeftLabeling,
      ∀ labV : (H.raoAffineProjectionOuter ε s hε hs φ).RightLabeling,
        (H.raoAffineProjectionOuter ε s hε hs φ).value labU labV ≤ s := by
  intro hno
  let F := H.affineProjectionOuterGapReductionFamilyRao hEq_nonempty
  have hsound := F.soundness ε s hε hs φ hno
  change
    ∀ labU : (F.outer ε s hε hs φ).LeftLabeling,
    ∀ labV : (F.outer ε s hε hs φ).RightLabeling,
      (F.outer ε s hε hs φ).value labU labV ≤ s
  exact hsound

/--
The concrete Rao/affine-projection front end packages the ordinary gap, finite
degree/coordinate/size envelope, and q-ary label cardinality for the
successor-right Mossel compiler.
-/
def raoAffineOuter_gapEnvelope
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (hEq_nonempty :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source), Nonempty (H.reduce η hη φ).Eq)
    {q : ℕ} [NeZero q]
    (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (φ : Source) :
    RaoAffineOuterGapEnvelope (q := q)
      (H.raoAffineProjectionOuter ε s hε hs φ) (IsYes φ) ε s where
  quantitative := H.raoAffineOuter_quantitativeEnvelope hEq_nonempty ε s hε hs φ
  completeness := H.raoAffineProjectionOuter_completeness hEq_nonempty ε s hε hs φ
  soundness := H.raoAffineProjectionOuter_soundness hEq_nonempty ε s hε hs φ
  labelCard_eq := card_LongCodeValue q

end BoundedOccurrenceMax3LINHardness

end

end UniqueGames.ConstantRegime
