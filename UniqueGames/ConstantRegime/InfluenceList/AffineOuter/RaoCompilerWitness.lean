import UniqueGames.ConstantRegime.InfluenceList.AffineOuter.RaoEnvelope
import UniqueGames.ConstantRegime.InfluenceList.Projection.MosselCompilerWitness

/-!
# Explicit Mossel compiler witnesses for Rao outer envelopes

This file connects the explicit edge-local compiler witness package to the
`RaoAffineOuterQuantitativeEnvelope.MosselCompilerInput` API.
-/

namespace UniqueGames.ConstantRegime

open Invariance.Mossel
open Invariance.Mossel.FiniteProbabilityMass
open scoped BigOperators

noncomputable section

namespace RaoAffineOuterQuantitativeEnvelope

variable {qOuter deg q : ℕ} [NeZero qOuter] [NeZero q]
variable {G : AffineProjectionOuter qOuter deg}

variable (Env : RaoAffineOuterQuantitativeEnvelope (q := q) G)

/--
The explicit successor-right Mossel compiler witness selected for this Rao
outer envelope from a fixed-error product-overlap witness.
-/
def explicitMosselCompilerWitnessOfProductOverlapWitness
    {ρ r η ν : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (W :
      CompleteFiniteOrthonormalEnsemble.UniformProductOverlapWitness
        (projectionBlockCommonSquarePadUniformAtomLower q G.leftCoordCard ρ)
        (projectionBlockMixtureCorrelationBound G.leftCoordCard ρ)
        r (η / (q : ℝ))) :
    letI : Nonempty G.U := Env.hU
    letI : NeZero deg := Env.hdeg
    (G.toSuccRightProjectionOuter).CommonPaddedEdgeLocalCompilerWitness
      q ρ r η ν := by
  letI : Nonempty G.U := Env.hU
  letI : NeZero deg := Env.hdeg
  exact
    G.toSuccRightProjectionOuter_edgeLocalCompilerWitnessOfUniformProductOverlapMixtureWitness
      hρ0 hρ1 W

/--
The explicit successor-right Mossel compiler witness selected for this Rao
outer envelope and analytic input.

Unlike `chosenMosselCompilerPackage`, this exposes the intermediate
product-overlap threshold `κ` and the formula for `Θ`.
-/
def explicitMosselCompilerWitness
    (I : MosselCompilerInput Env) :
    letI : Nonempty G.U := Env.hU
    letI : NeZero deg := Env.hdeg
    (G.toSuccRightProjectionOuter).CommonPaddedEdgeLocalCompilerWitness
      q I.ρ I.r I.η I.ν := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hη_div_q : 0 < I.η / (q : ℝ) := div_pos I.hη hq_pos
  exact
    Env.explicitMosselCompilerWitnessOfProductOverlapWitness
      I.hρ0 I.hρ1 (I.Hprod.witness hη_div_q)

/-- Explicit compiler block length from the witness package. -/
def explicitMosselLblock
    (I : MosselCompilerInput Env) : ℕ :=
  (Env.explicitMosselCompilerWitness I).Lblock

/-- Product-overlap threshold selected by the analytic theorem. -/
def explicitMosselKappa
    (I : MosselCompilerInput Env) : ℝ :=
  (Env.explicitMosselCompilerWitness I).kappa

/-- No-common threshold used by the list decoder. -/
def explicitMosselTheta
    (I : MosselCompilerInput Env) : ℝ :=
  (Env.explicitMosselCompilerWitness I).Theta

/-- Positivity of the explicit no-common threshold. -/
theorem explicitMosselTheta_pos
    (I : MosselCompilerInput Env) :
    0 < Env.explicitMosselTheta I :=
  (Env.explicitMosselCompilerWitness I).theta_pos

/-- Exact formula for the explicit no-common threshold. -/
theorem explicitMosselTheta_eq
    (I : MosselCompilerInput Env) :
    Env.explicitMosselTheta I =
      CompleteFiniteOrthonormalEnsemble.productOverlapNoCommonThreshold
        (Env.explicitMosselLblock I) (Env.explicitMosselKappa I) :=
  (Env.explicitMosselCompilerWitness I).theta_eq

/--
The control inequality converting block no-common influence to product-overlap
smallness.
-/
theorem explicitMosselTheta_mul_le_kappa
    (I : MosselCompilerInput Env) :
    2 * (Env.explicitMosselLblock I : ℝ) *
        Env.explicitMosselTheta I ≤
      Env.explicitMosselKappa I :=
  (Env.explicitMosselCompilerWitness I).theta_mul_le_kappa

/-- The common padded answer-block budget at the explicit block length. -/
def explicitMosselBlockBudget
    (I : MosselCompilerInput Env) : ℝ :=
  ProjectionOuter.commonPaddedAnswerBlockBudget q (Env.explicitMosselLblock I)

/-- The real left-list budget expression for the explicit witness. -/
def explicitMosselLeftRealBudget
    (I : MosselCompilerInput Env) : ℝ :=
  (Env.D : ℝ) * (Env.C : ℝ) *
    (Env.explicitMosselBlockBudget I / Env.explicitMosselTheta I)

/-- The real right-list budget expression for the explicit witness. -/
def explicitMosselRightRealBudget
    (I : MosselCompilerInput Env) : ℝ :=
  (Env.B : ℝ) *
    (Env.explicitMosselBlockBudget I / Env.explicitMosselTheta I)

/--
Natural list sizes selected by ceiling from the explicit compiler witness.
-/
structure ExplicitMosselListBudget
    (I : MosselCompilerInput Env) where
  NU : ℕ
  NV : ℕ
  leftBudgetEnvelope :
    Env.explicitMosselLeftRealBudget I ≤ (NU : ℝ)
  rightBudgetEnvelope :
    Env.explicitMosselRightRealBudget I ≤ (NV : ℝ)
  leftBudgetCompiler :
    (deg : ℝ) * (G.leftCoordCard : ℝ) *
        (Env.explicitMosselBlockBudget I / Env.explicitMosselTheta I) ≤
      (NU : ℝ)
  rightBudgetCompiler :
    (Env.B : ℝ) *
        (Env.explicitMosselBlockBudget I / Env.explicitMosselTheta I) ≤
      (NV : ℝ)

/--
Ceiling list sizes for the explicit compiler witness.
-/
def explicitMosselListBudget
    (I : MosselCompilerInput Env) :
    ExplicitMosselListBudget Env I where
  NU := Nat.ceil (Env.explicitMosselLeftRealBudget I)
  NV := Nat.ceil (Env.explicitMosselRightRealBudget I)
  leftBudgetEnvelope := Nat.le_ceil _
  rightBudgetEnvelope := Nat.le_ceil _
  leftBudgetCompiler := by
    have hceil := Nat.le_ceil (Env.explicitMosselLeftRealBudget I)
    have hD : (Env.D : ℝ) = (deg : ℝ) := by
      exact_mod_cast Env.degree_eq
    have hC : (G.leftCoordCard : ℝ) = (Env.C : ℝ) := by
      exact_mod_cast Env.leftCoordCard_eq
    rw [← hD, hC]
    simpa [explicitMosselLeftRealBudget] using hceil
  rightBudgetCompiler := by
    simpa [explicitMosselRightRealBudget]
      using Nat.le_ceil (Env.explicitMosselRightRealBudget I)

attribute [local irreducible] projectionBlockCommonSquarePadUniformAtomLower
  projectionBlockMixtureCorrelationBound

/--
Quantitative analytic input for a Rao envelope.  Unlike `MosselCompilerInput`,
this stores growth bounds for the product-overlap witnesses, not only the
existential product-overlap theorem.
-/
structure QuantitativeMosselCompilerInput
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
  Hgrowth :
    CompleteFiniteOrthonormalEnsemble.UniformProductOverlapGrowthBounds
      (projectionBlockCommonSquarePadUniformAtomLower q G.leftCoordCard ρ)
      (projectionBlockMixtureCorrelationBound G.leftCoordCard ρ)
      r
  hepsOut : 0 ≤ epsOut

namespace QuantitativeMosselCompilerInput

variable {Env : RaoAffineOuterQuantitativeEnvelope (q := q) G}

/-- Forget quantitative growth data to the older existential compiler input. -/
def toMosselCompilerInput
    (I : QuantitativeMosselCompilerInput Env) :
    MosselCompilerInput Env where
  ρ := I.ρ
  r := I.r
  η := I.η
  ν := I.ν
  epsOut := I.epsOut
  s := I.s
  hρ0 := I.hρ0
  hρ1 := I.hρ1
  hη := I.hη
  Hprod := I.Hgrowth.quantitative.toExistential
  hepsOut := I.hepsOut

end QuantitativeMosselCompilerInput

/-- The product-overlap error parameter used by the edge-local compiler. -/
def growthMosselProductError
    (I : QuantitativeMosselCompilerInput Env) : ℝ :=
  I.η / (q : ℝ)

theorem growthMosselProductError_pos
    (I : QuantitativeMosselCompilerInput Env) :
    0 < Env.growthMosselProductError I := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  exact div_pos I.hη hq_pos

/-- Positive natural upper envelope for the selected product-overlap degree. -/
def growthMosselLBoundPos
    (I : QuantitativeMosselCompilerInput Env) : ℕ :=
  max (I.Hgrowth.LBound (Env.growthMosselProductError I)) 1

theorem growthMosselLBoundPos_pos
    (I : QuantitativeMosselCompilerInput Env) :
    0 < Env.growthMosselLBoundPos I := by
  unfold growthMosselLBoundPos
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)

/-- Lower envelope for the selected product-overlap threshold. -/
def growthMosselKappaLower
    (I : QuantitativeMosselCompilerInput Env) : ℝ :=
  I.Hgrowth.kappaLower (Env.growthMosselProductError I)

/--
Lower envelope for the no-common threshold used by the edge-local compiler.
The `max _ 1` in `growthMosselLBoundPos` avoids exposing a zero denominator.
-/
def growthMosselThetaLower
    (I : QuantitativeMosselCompilerInput Env) : ℝ :=
  min 1
    (Env.growthMosselKappaLower I /
      (2 * (Env.growthMosselLBoundPos I : ℝ)))

theorem growthMosselThetaLower_pos
    (I : QuantitativeMosselCompilerInput Env) :
    0 < Env.growthMosselThetaLower I := by
  have hκ :
      0 < Env.growthMosselKappaLower I := by
    simpa [growthMosselKappaLower] using
      I.Hgrowth.kappaLower_pos (Env.growthMosselProductError_pos I)
  have hL : 0 < (Env.growthMosselLBoundPos I : ℝ) := by
    exact_mod_cast Env.growthMosselLBoundPos_pos I
  unfold growthMosselThetaLower
  exact lt_min (by norm_num) (div_pos hκ (mul_pos (by norm_num) hL))

/--
The explicit compiler witness selected from the quantitative product-overlap
growth input.
-/
def growthMosselCompilerWitness
    (I : QuantitativeMosselCompilerInput Env) :
    letI : Nonempty G.U := Env.hU
    letI : NeZero deg := Env.hdeg
    (G.toSuccRightProjectionOuter).CommonPaddedEdgeLocalCompilerWitness
      q I.ρ I.r I.η I.ν :=
  Env.explicitMosselCompilerWitnessOfProductOverlapWitness
    I.hρ0 I.hρ1
    (I.Hgrowth.quantitative.witness (Env.growthMosselProductError_pos I))

/-- Exact block length selected by the quantitative compiler witness. -/
def growthMosselLblock
    (I : QuantitativeMosselCompilerInput Env) : ℕ :=
  (Env.growthMosselCompilerWitness I).Lblock

/-- Exact no-common threshold selected by the quantitative compiler witness. -/
def growthMosselTheta
    (I : QuantitativeMosselCompilerInput Env) : ℝ :=
  (Env.growthMosselCompilerWitness I).Theta

theorem growthMosselTheta_pos
    (I : QuantitativeMosselCompilerInput Env) :
    0 < Env.growthMosselTheta I :=
  (Env.growthMosselCompilerWitness I).theta_pos

/-- The selected block length is bounded by the quantitative `LBound`. -/
theorem growthMosselLblock_le
    (I : QuantitativeMosselCompilerInput Env) :
    Env.growthMosselLblock I ≤ Env.growthMosselLBoundPos I := by
  have hL :=
    I.Hgrowth.L_le (Env.growthMosselProductError_pos I)
  exact hL.trans (Nat.le_max_left _ _)

/--
The selected no-common threshold is bounded below by the quantitative
threshold envelope.
-/
theorem growthMosselThetaLower_le
    (I : QuantitativeMosselCompilerInput Env) :
    Env.growthMosselThetaLower I ≤ Env.growthMosselTheta I := by
  let W :=
    I.Hgrowth.quantitative.witness (Env.growthMosselProductError_pos I)
  have hL : W.L ≤ Env.growthMosselLBoundPos I := by
    have hL0 :=
      I.Hgrowth.L_le (Env.growthMosselProductError_pos I)
    exact hL0.trans (Nat.le_max_left _ _)
  have hκ :
      Env.growthMosselKappaLower I ≤ W.kappa := by
    simpa [growthMosselKappaLower, W] using
      I.Hgrowth.kappaLower_le (Env.growthMosselProductError_pos I)
  have hmain :
      min 1
          (Env.growthMosselKappaLower I /
            (2 * (Env.growthMosselLBoundPos I : ℝ)))
        ≤
      CompleteFiniteOrthonormalEnsemble.productOverlapNoCommonThreshold
        W.L W.kappa :=
    CompleteFiniteOrthonormalEnsemble.min_one_kappaLower_div_two_LBound_le_productOverlapNoCommonThreshold
        (Env.growthMosselLBoundPos_pos I) hL
        (by
          simpa [growthMosselKappaLower] using
            I.Hgrowth.kappaLower_pos (Env.growthMosselProductError_pos I))
        hκ
  have htheta :
      Env.growthMosselTheta I =
        CompleteFiniteOrthonormalEnsemble.productOverlapNoCommonThreshold
          W.L W.kappa := by
    simp [growthMosselTheta, growthMosselCompilerWitness,
      explicitMosselCompilerWitnessOfProductOverlapWitness,
      AffineProjectionOuter.toSuccRightProjectionOuter_edgeLocalCompilerWitnessOfUniformProductOverlapMixtureWitness,
      ProjectionOuter.edgeLocalCompilerWitnessOfUniformProductOverlapMixtureWitness,
      ProjectionOuter.commonPaddedEdgeLocalCompilerWitnessOfProductOverlapWitness,
      Invariance.Mossel.ProjectionPaddedNoCommonEndpoint.commonPaddedProductOverlapWitness_of_uniformAtomMixtureCorrelation,
      W]
    rfl
  rw [growthMosselThetaLower, htheta]
  exact hmain

/-- Monotonicity of the common-padded answer-block budget in `Lblock`. -/
theorem commonPaddedAnswerBlockBudget_mono
    {L L' : ℕ} (hL : L ≤ L') :
    ProjectionOuter.commonPaddedAnswerBlockBudget q L
      ≤ ProjectionOuter.commonPaddedAnswerBlockBudget q L' := by
  unfold ProjectionOuter.commonPaddedAnswerBlockBudget
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hL) (by positivity)

/-- Quantitative upper envelope for the answer-block budget. -/
def growthMosselBlockBudgetUpper
    (I : QuantitativeMosselCompilerInput Env) : ℝ :=
  ProjectionOuter.commonPaddedAnswerBlockBudget q (Env.growthMosselLBoundPos I)

/-- The selected answer-block budget is bounded by the quantitative envelope. -/
theorem growthMosselBlockBudget_le
    (I : QuantitativeMosselCompilerInput Env) :
    ProjectionOuter.commonPaddedAnswerBlockBudget q (Env.growthMosselLblock I)
      ≤ Env.growthMosselBlockBudgetUpper I := by
  exact commonPaddedAnswerBlockBudget_mono (q := q) (Env.growthMosselLblock_le I)

theorem div_le_div_of_le_num_of_le_den
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) :
    a / d ≤ b / c := by
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hb : 0 ≤ b := ha.trans hab
  calc
    a / d ≤ b / d := div_le_div_of_nonneg_right hab hd.le
    _ ≤ b / c := div_le_div_of_nonneg_left hb hc hcd

/--
The exact ratio `blockBudget / Θ` selected by the compiler is controlled by
the quantitative `LBound/kappaLower` envelope.
-/
theorem growthMosselBudgetRatio_le
    (I : QuantitativeMosselCompilerInput Env) :
    ProjectionOuter.commonPaddedAnswerBlockBudget q (Env.growthMosselLblock I) /
        Env.growthMosselTheta I
      ≤
    Env.growthMosselBlockBudgetUpper I /
        Env.growthMosselThetaLower I := by
  exact div_le_div_of_le_num_of_le_den
    (by
      unfold ProjectionOuter.commonPaddedAnswerBlockBudget
      positivity)
    (Env.growthMosselBlockBudget_le I)
    (Env.growthMosselThetaLower_pos I)
    (Env.growthMosselThetaLower_le I)

/-- Left real-list budget using only the quantitative growth envelope. -/
def growthMosselLeftRealBudget
    (I : QuantitativeMosselCompilerInput Env) : ℝ :=
  (Env.D : ℝ) * (Env.C : ℝ) *
    (Env.growthMosselBlockBudgetUpper I / Env.growthMosselThetaLower I)

/-- Right real-list budget using only the quantitative growth envelope. -/
def growthMosselRightRealBudget
    (I : QuantitativeMosselCompilerInput Env) : ℝ :=
  (Env.B : ℝ) *
    (Env.growthMosselBlockBudgetUpper I / Env.growthMosselThetaLower I)

/-- The exact left compiler budget is controlled by the growth-envelope budget. -/
theorem growthMosselLeftCompilerBudget_le
    (I : QuantitativeMosselCompilerInput Env) :
    (deg : ℝ) * (G.leftCoordCard : ℝ) *
        (ProjectionOuter.commonPaddedAnswerBlockBudget q (Env.growthMosselLblock I) /
          Env.growthMosselTheta I)
      ≤ Env.growthMosselLeftRealBudget I := by
  have hD : (deg : ℝ) = (Env.D : ℝ) := by
    exact_mod_cast Env.degree_eq.symm
  have hC : (G.leftCoordCard : ℝ) = (Env.C : ℝ) := by
    exact_mod_cast Env.leftCoordCard_eq
  rw [hD, hC]
  exact mul_le_mul_of_nonneg_left (Env.growthMosselBudgetRatio_le I)
    (mul_nonneg (by positivity) (by positivity))

/-- The exact right compiler budget is controlled by the growth-envelope budget. -/
theorem growthMosselRightCompilerBudget_le
    (I : QuantitativeMosselCompilerInput Env) :
    (Env.B : ℝ) *
        (ProjectionOuter.commonPaddedAnswerBlockBudget q (Env.growthMosselLblock I) /
          Env.growthMosselTheta I)
      ≤ Env.growthMosselRightRealBudget I := by
  exact mul_le_mul_of_nonneg_left (Env.growthMosselBudgetRatio_le I) (by positivity)

/--
Natural list sizes selected by ceiling from the quantitative growth envelope.
These sizes automatically dominate the exact compiler budgets.
-/
structure GrowthMosselListBudget
    (I : QuantitativeMosselCompilerInput Env) where
  NU : ℕ
  NV : ℕ
  leftBudgetEnvelope :
    Env.growthMosselLeftRealBudget I ≤ (NU : ℝ)
  rightBudgetEnvelope :
    Env.growthMosselRightRealBudget I ≤ (NV : ℝ)
  leftBudgetCompiler :
    (deg : ℝ) * (G.leftCoordCard : ℝ) *
        (ProjectionOuter.commonPaddedAnswerBlockBudget q (Env.growthMosselLblock I) /
          Env.growthMosselTheta I) ≤
      (NU : ℝ)
  rightBudgetCompiler :
    (Env.B : ℝ) *
        (ProjectionOuter.commonPaddedAnswerBlockBudget q (Env.growthMosselLblock I) /
          Env.growthMosselTheta I) ≤
      (NV : ℝ)

/--
Ceiling list sizes from the quantitative product-overlap growth envelope.
-/
def growthMosselListBudget
    (I : QuantitativeMosselCompilerInput Env) :
    GrowthMosselListBudget Env I where
  NU := Nat.ceil (Env.growthMosselLeftRealBudget I)
  NV := Nat.ceil (Env.growthMosselRightRealBudget I)
  leftBudgetEnvelope := Nat.le_ceil _
  rightBudgetEnvelope := Nat.le_ceil _
  leftBudgetCompiler :=
    (Env.growthMosselLeftCompilerBudget_le I).trans (Nat.le_ceil _)
  rightBudgetCompiler :=
    (Env.growthMosselRightCompilerBudget_le I).trans (Nat.le_ceil _)

end RaoAffineOuterQuantitativeEnvelope

end

end UniqueGames.ConstantRegime
