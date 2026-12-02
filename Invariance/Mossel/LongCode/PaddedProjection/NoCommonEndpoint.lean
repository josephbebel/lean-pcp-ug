import Invariance.Mossel.LongCode.PaddedProjection.ProductOverlap

/-!
# No-common-influence bound for a projection edge via padded blocks

For a projection `π : Fin RL → Fin (N + 1)` with fibers of size at most `D`, group the left
long-code coordinates into the fibers `π⁻¹(j)` and pad every fiber to size `D`, so that the
projection test becomes a product of `N + 1` copies of one finite correlated space
(`CommonPaddedLeft q D × CommonPaddedRight q D`). The main theorem,
`exists_twoFunctionProjectionMarginalNoCommon_nonempty_of_commonPaddedProductOverlap`, shows: for
`[0,1]`-valued `f, g` of mean `1/q`, if no coordinate `i` has both `f`-influence at `i` and
`g`-influence at `π i` above `θ`, then the projection inner product of `f` and `g` is at most
`(Γ_q(r) + ε) / q`, where `Γ_q(r) = q J_r(1/q, 1/q)` is the `q`-ary Gaussian benchmark.

It assumes two hypotheses, stated as structures:

* `CommonPaddedProductOverlapUpperBound`: a Majority-Is-Stablest (MIST) bound in product-overlap
  form for the common-padded projection source, uniform over all such projection edges;
* `CommonPaddedBlockInfluenceComparison`: block influences of the lifted functions are bounded by
  constant multiples of the individual coordinate influences.

The remaining steps are finite: the individual no-common condition gives the block no-common
condition, which bounds the block product overlap, and the common-padded product source pushes
forward to the projection sampler.
-/

namespace Invariance.Mossel

open UniqueGames
open Invariance.Mossel.FiniteProbabilityMass Probability.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace ProjectionPaddedNoCommonEndpoint

/-- Left block space `[q]^D × [q]` of the common-padded projection source. -/
abbrev CommonPaddedLeft (q D : ℕ) [NeZero q] :=
  FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D

/-- Right block space of the common-padded projection source. -/
abbrev CommonPaddedRight (q D : ℕ) [NeZero q] :=
  FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D

/--
The sequence of block laws of the common-padded projection source: block `j` is the padded
projection fiber `π⁻¹(j)`.
-/
def commonPaddedPXY
    (q D : ℕ) [NeZero q] (ρ : ℝ) {RL N : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D) :
    ℕ → FiniteProbabilityMass (CommonPaddedLeft q D × CommonPaddedRight q D) :=
  ProjectionPaddedProductOverlap.projectionFiberCommonPaddedPXY
    q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult

/-- Complete orthonormal bases of the left block marginals of `commonPaddedPXY`. -/
def commonPaddedLeftBasisSeq
    {q D : ℕ} [NeZero q] {ρ : ℝ} {RL N : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D) :
    ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (CompleteFiniteOrthonormalEnsemble.paperLeftMarginalSeq
          (commonPaddedPXY q D ρ hρ0 hρ1 π hmult) i)
        (CompleteFiniteOrthonormalEnsemble.projectionBlockCommonSquarePadBasisDim q D) :=
  ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBasisSeq
    hρ0 hρ1 π hmult

/-- Complete orthonormal bases of the right block marginals of `commonPaddedPXY`. -/
def commonPaddedRightBasisSeq
    {q D : ℕ} [NeZero q] {ρ : ℝ} {RL N : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D) :
    ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (CompleteFiniteOrthonormalEnsemble.paperRightMarginalSeq
          (commonPaddedPXY q D ρ hρ0 hρ1 π hmult) i)
        (CompleteFiniteOrthonormalEnsemble.projectionBlockCommonSquarePadBasisDim q D) :=
  ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBasisSeq
    hρ0 hρ1 π hmult

/--
Block product overlap `∑ j I_j^{≤L}(F) I_j^{≤L}(G)` of the low-degree block influences of `F` and
`G` on the common-padded projection source.
-/
def commonPaddedBlockProductOverlap
    {q D : ℕ} [NeZero q] {ρ : ℝ} {RL N : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (Lblock : ℕ)
    (f : NonemptyTensorPowerType (CommonPaddedLeft q D) N → ℝ)
    (g : NonemptyTensorPowerType (CommonPaddedRight q D) N → ℝ) : ℝ :=
  CompleteFiniteOrthonormalEnsemble.mistPaperBlockProductOverlap
    (commonPaddedPXY q D ρ hρ0 hρ1 π hmult)
    (commonPaddedLeftBasisSeq hρ0 hρ1 π hmult)
    (commonPaddedRightBasisSeq hρ0 hρ1 π hmult)
    N Lblock f g

/-- Expectation of `F(X) G(Y)` under the `(N + 1)`-fold common-padded projection source. -/
def commonPaddedPairAvg
    {q D : ℕ} [NeZero q] {ρ : ℝ} {RL N : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (f : NonemptyTensorPowerType (CommonPaddedLeft q D) N → ℝ)
    (g : NonemptyTensorPowerType (CommonPaddedRight q D) N → ℝ) : ℝ :=
  FiniteProbabilityMass.pairAvg
    (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource
      (commonPaddedPXY q D ρ hρ0 hρ1 π hmult) N)
    f g

/-- Mean of `F` under the left marginal of the common-padded projection source. -/
def commonPaddedLeftAvg
    {q D : ℕ} [NeZero q] {ρ : ℝ} {RL N : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (f : NonemptyTensorPowerType (CommonPaddedLeft q D) N → ℝ) : ℝ :=
  (FiniteProbabilityMass.marginalLeft
    (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource
      (commonPaddedPXY q D ρ hρ0 hρ1 π hmult) N)).avg f

/-- Mean of `G` under the right marginal of the common-padded projection source. -/
def commonPaddedRightAvg
    {q D : ℕ} [NeZero q] {ρ : ℝ} {RL N : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (g : NonemptyTensorPowerType (CommonPaddedRight q D) N → ℝ) : ℝ :=
  (FiniteProbabilityMass.marginalRight
    (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource
      (commonPaddedPXY q D ρ hρ0 hρ1 π hmult) N)).avg g

/--
Hypothesis: a MIST bound in product-overlap form for the common-padded projection sources at
Gaussian correlation `r`. For every `ε > 0` there are a block degree `Lblock` and `κ > 0` such that,
for every projection edge with fibers of size at most `D` and all `[0,1]`-valued `F, G` whose block
product overlap is at most `κ`, `E[F G] ≤ J_r(E F, E G) + ε`.

`Lblock` and `κ` depend only on `ε` (and `q, D, ρ, r`), not on the edge, so the final theorem can
fix one degree cutoff and threshold for all projection edges.
-/
structure CommonPaddedProductOverlapUpperBound
    (q D : ℕ) [NeZero q] (ρ r : ℝ) : Prop where
  bound :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ Lblock : ℕ, ∃ κ : ℝ, 0 < κ ∧
        ∀ {RL N : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
          (π : Fin RL → Fin (N + 1))
          (hmult :
            ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
          (f : NonemptyTensorPowerType (CommonPaddedLeft q D) N → ℝ)
          (g : NonemptyTensorPowerType (CommonPaddedRight q D) N → ℝ),
          CompleteFiniteOrthonormalEnsemble.PairFunctionsMemIccLeftRight f g →
          commonPaddedBlockProductOverlap hρ0 hρ1 π hmult Lblock f g ≤ κ →
          commonPaddedPairAvg hρ0 hρ1 π hmult f g ≤
          stabThrMax₂ r
            (commonPaddedLeftAvg hρ0 hρ1 π hmult f)
            (commonPaddedRightAvg hρ0 hρ1 π hmult g) + ε

/--
Hypothesis: block-to-individual influence comparison for the common-padded lifts. For each block
degree `Lblock` there are positive constants `CLeft Lblock` and `CRight Lblock` such that

* the degree-`Lblock` block influence of the lifted `f` at block `j` is at most `CLeft Lblock`
  times the sum of the degree-`D * Lblock` influences of `f` over the fiber `π⁻¹(j)`;
* the degree-`Lblock` block influence of the lifted `g` at block `j` is at most `CRight Lblock`
  times the degree-`D * Lblock` influence of `g` at `j`.
-/
structure CommonPaddedBlockInfluenceComparison
    (q D : ℕ) [NeZero q] (ρ : ℝ) where
  CLeft : ℕ → ℝ
  CRight : ℕ → ℝ
  CLeft_pos : ∀ Lblock : ℕ, 0 < CLeft Lblock
  CRight_pos : ∀ Lblock : ℕ, 0 < CRight Lblock
  left :
    ∀ {RL N : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
      (π : Fin RL → Fin (N + 1))
      (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
      (Lblock : ℕ) (f : LongCodeRealFunc q RL),
      ProjectionBlockInfluence.LeftBlockInfluenceControlled
        q (D * Lblock) π f
        (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBlockInfluence
          hρ0 hρ1 π hmult Lblock f)
        (CLeft Lblock)
  right :
    ∀ {RL N : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
      (π : Fin RL → Fin (N + 1))
      (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
      (Lblock : ℕ) (g : LongCodeRealFunc q (N + 1))
      (j : Fin (N + 1)),
      ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBlockInfluence
          hρ0 hρ1 π hmult Lblock g j
        ≤
      CRight Lblock *
        ProjectionBlockInfluence.rightInfluence q (D * Lblock) g j

/--
No-common-influence bound for a projection edge with right label set `Fin (N + 1)`, assuming
`CommonPaddedProductOverlapUpperBound` and `CommonPaddedBlockInfluenceComparison`. For `0 ≤ ρ < 1`,
`D > 0` and `ε > 0` there are `Lcoord` and `θ > 0` such that for every `π` with fibers of size at
most `D` and all `[0,1]`-valued `f, g` of mean `1/q`: if every `i` has
`min(I_i^{≤Lcoord}(f), I_{π i}^{≤Lcoord}(g)) ≤ θ`, then the projection inner product of `f` and `g`
is at most `(Γ_q(r) + ε) / q`.
-/
theorem exists_twoFunctionProjectionMarginalNoCommon_nonempty_of_commonPaddedProductOverlap
    {q D : ℕ} [NeZero q] {ρ r ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hD_pos : 0 < D) (hε : 0 < ε)
    (Hprod : CommonPaddedProductOverlapUpperBound q D ρ r)
    (Hcomp : CommonPaddedBlockInfluenceComparison q D ρ) :
    ∃ Lcoord : ℕ, ∃ θ : ℝ, 0 < θ ∧
      ∀ {RL N : ℕ}
        (π : Fin RL → Fin (N + 1))
        (_ :
          ∀ j : Fin (N + 1),
            (Finset.univ.filter fun i : Fin RL => π i = j).card ≤ D)
        (f : LongCodeRealFunc q RL) (g : LongCodeRealFunc q (N + 1)),
        (∀ x : LongCodePoint q RL, 0 ≤ f x) →
        (∀ x : LongCodePoint q RL, f x ≤ 1) →
        (∀ y : LongCodePoint q (N + 1), 0 ≤ g y) →
        (∀ y : LongCodePoint q (N + 1), g y ≤ 1) →
        (FiniteProbabilityMass.marginalLeft
          (FiniteProbabilityMass.projectionLRJointMass
            q RL (N + 1) ρ ⟨hρ0, le_of_lt hρ1⟩ π)).avg f = 1 / q →
        (FiniteProbabilityMass.marginalRight
          (FiniteProbabilityMass.projectionLRJointMass
            q RL (N + 1) ρ ⟨hρ0, le_of_lt hρ1⟩ π)).avg g = 1 / q →
        (∀ i : Fin RL,
          min
            (longCodeLowDegreeInfluence (q := q) (R := RL) Lcoord f i)
            (longCodeLowDegreeInfluence (q := q) (R := N + 1) Lcoord g (π i))
            ≤ θ) →
        longCodeProjectionInnerLR
            (q := q) (RL := RL) (RR := N + 1) ρ π f g
          ≤
        (qaryGaussianBenchmark q r + ε) / q := by
  classical
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hε_div_q : 0 < ε / (q : ℝ) := div_pos hε hq_pos
  rcases Hprod.bound hε_div_q with ⟨Lblock, κ, hκ_pos, Hbound⟩
  let Θ : ℝ :=
    CompleteFiniteOrthonormalEnsemble.productOverlapNoCommonThreshold Lblock κ
  have hΘ_pos : 0 < Θ :=
    CompleteFiniteOrthonormalEnsemble.productOverlapNoCommonThreshold_pos hκ_pos
  let Lcoord : ℕ := D * Lblock
  let θ : ℝ :=
    ProjectionBlockInfluence.individualThresholdForBlockNoCommonTwoConstants
      (Hcomp.CLeft Lblock) (Hcomp.CRight Lblock) D Θ
  refine ⟨Lcoord, θ, ?_, ?_⟩
  · exact ProjectionBlockInfluence.individualThresholdForBlockNoCommonTwoConstants_pos
      (Hcomp.CLeft_pos Lblock) (Hcomp.CRight_pos Lblock) hD_pos hΘ_pos
  · intro RL N π hmult f g hf0 hf1 hg0 hg1 hmeanLeft hmeanRight hnoCommon
    have hmult_card :
        ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D :=
      projectionFiber_card_le_of_multiplicity π hmult
    let F : NonemptyTensorPowerType (CommonPaddedLeft q D) N → ℝ :=
      ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftLift
        π hmult_card f
    let G : NonemptyTensorPowerType (CommonPaddedRight q D) N → ℝ :=
      ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightLift
        (D := D) g
    have hfg :
        CompleteFiniteOrthonormalEnsemble.PairFunctionsMemIccLeftRight F G := by
      constructor
      · intro x
        exact ⟨hf0 _, hf1 _⟩
      · intro y
        exact ⟨hg0 _, hg1 _⟩
    have hblock :
        CompleteFiniteOrthonormalEnsemble.MistPaperBlockNoCommon
          (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedPXY
            q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult_card)
          (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBasisSeq
            hρ0 hρ1 π hmult_card)
          (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBasisSeq
            hρ0 hρ1 π hmult_card)
          N Lblock F G Θ :=
      ProjectionPaddedProductOverlap.mistPaperBlockNoCommon_of_projectionIndividualNoCommon_twoConstants
        (q := q) (RL := RL) (N := N) (D := D)
        (Lcoord := Lcoord) (Lblock := Lblock)
        hρ0 hρ1 π hmult hmult_card f g
        (Hcomp.CLeft_pos Lblock) (Hcomp.CRight_pos Lblock)
        hD_pos hΘ_pos
        (by
          simpa [Lcoord] using
            Hcomp.left hρ0 hρ1 π hmult_card Lblock f)
        (by
          intro j
          simpa [Lcoord] using
            Hcomp.right hρ0 hρ1 π hmult_card Lblock g j)
        (by
          simpa [Lcoord, θ] using hnoCommon)
    have hoverlap :
        CompleteFiniteOrthonormalEnsemble.mistPaperBlockProductOverlap
          (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedPXY
            q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult_card)
          (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBasisSeq
            hρ0 hρ1 π hmult_card)
          (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBasisSeq
            hρ0 hρ1 π hmult_card)
          N Lblock F G ≤ κ := by
      calc
        CompleteFiniteOrthonormalEnsemble.mistPaperBlockProductOverlap
            (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedPXY
              q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult_card)
            (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBasisSeq
              hρ0 hρ1 π hmult_card)
            (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBasisSeq
              hρ0 hρ1 π hmult_card)
            N Lblock F G
            ≤ 2 * (Lblock : ℝ) * Θ :=
          CompleteFiniteOrthonormalEnsemble.mistPaperBlockProductOverlap_le_two_degree_mul_threshold_of_noCommon
            (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedPXY
              q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult_card)
            (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftBasisSeq
              hρ0 hρ1 π hmult_card)
            (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightBasisSeq
              hρ0 hρ1 π hmult_card)
            N Lblock F G hfg (le_of_lt hΘ_pos) hblock
        _ ≤ κ := by
          simpa [Θ] using
            CompleteFiniteOrthonormalEnsemble.two_degree_mul_productOverlapNoCommonThreshold_le
              (L := Lblock) hκ_pos
    have hinner_selected :
        longCodeProjectionInnerLR
            (q := q) (RL := RL) (RR := N + 1) ρ π f g
          ≤
        stabThrMax₂ r
          ((FiniteProbabilityMass.marginalLeft
            (FiniteProbabilityMass.projectionLRJointMass
              q RL (N + 1) ρ ⟨hρ0, le_of_lt hρ1⟩ π)).avg f)
          ((FiniteProbabilityMass.marginalRight
            (FiniteProbabilityMass.projectionLRJointMass
              q RL (N + 1) ρ ⟨hρ0, le_of_lt hρ1⟩ π)).avg g) + ε / (q : ℝ) := by
      have hpaper :=
        Hbound hρ0 hρ1 π hmult_card F G hfg hoverlap
      calc
        longCodeProjectionInnerLR
            (q := q) (RL := RL) (RR := N + 1) ρ π f g
            =
          FiniteProbabilityMass.pairAvg
            (CompleteFiniteOrthonormalEnsemble.mistPaperPairSource
              (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedPXY
                q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult_card) N)
            F G := by
            exact ProjectionPaddedProductOverlap.longCodeProjectionInnerLR_eq_mistPaperPairSource_commonPadded
              (q := q) (RL := RL) (N := N) (D := D)
              ⟨hρ0, le_of_lt hρ1⟩ π hmult_card f g
        _ ≤
          stabThrMax₂ r
            ((FiniteProbabilityMass.marginalLeft
              (FiniteProbabilityMass.projectionLRJointMass
                q RL (N + 1) ρ ⟨hρ0, le_of_lt hρ1⟩ π)).avg f)
            ((FiniteProbabilityMass.marginalRight
              (FiniteProbabilityMass.projectionLRJointMass
                q RL (N + 1) ρ ⟨hρ0, le_of_lt hρ1⟩ π)).avg g) + ε / (q : ℝ) := by
            change commonPaddedPairAvg hρ0 hρ1 π hmult_card F G ≤
              stabThrMax₂ r
                ((FiniteProbabilityMass.marginalLeft
                  (FiniteProbabilityMass.projectionLRJointMass
                    q RL (N + 1) ρ ⟨hρ0, le_of_lt hρ1⟩ π)).avg f)
                ((FiniteProbabilityMass.marginalRight
                  (FiniteProbabilityMass.projectionLRJointMass
                    q RL (N + 1) ρ ⟨hρ0, le_of_lt hρ1⟩ π)).avg g) + ε / (q : ℝ)
            exact
              hpaper.trans_eq
                (by
                  dsimp [commonPaddedLeftAvg, commonPaddedRightAvg,
                    commonPaddedPXY]
                  rw [ProjectionPaddedProductOverlap.projectionFiberCommonPaddedLeftLift_marginal_avg_eq_projectionLR
                    (q := q) (RL := RL) (N := N) (D := D)
                    ⟨hρ0, le_of_lt hρ1⟩ π hmult_card f]
                  rw [ProjectionPaddedProductOverlap.projectionFiberCommonPaddedRightLift_marginal_avg_eq_projectionLR
                    (q := q) (RL := RL) (N := N) (D := D)
                    ⟨hρ0, le_of_lt hρ1⟩ π hmult_card g])
    have hbench :
        stabThrMax₂ r (1 / q) (1 / q) + ε / (q : ℝ)
          =
        (qaryGaussianBenchmark q r + ε) / q := by
      unfold qaryGaussianBenchmark
      field_simp [hq_ne]
    calc
      longCodeProjectionInnerLR
          (q := q) (RL := RL) (RR := N + 1) ρ π f g
          ≤
        stabThrMax₂ r
          ((FiniteProbabilityMass.marginalLeft
            (FiniteProbabilityMass.projectionLRJointMass
              q RL (N + 1) ρ ⟨hρ0, le_of_lt hρ1⟩ π)).avg f)
          ((FiniteProbabilityMass.marginalRight
            (FiniteProbabilityMass.projectionLRJointMass
              q RL (N + 1) ρ ⟨hρ0, le_of_lt hρ1⟩ π)).avg g) + ε / (q : ℝ) :=
        hinner_selected
      _ = (qaryGaussianBenchmark q r + ε) / q := by
        rw [hmeanLeft, hmeanRight, hbench]

end ProjectionPaddedNoCommonEndpoint

end

end Invariance.Mossel
