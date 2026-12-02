import Grassmann.Pseudorandom.Eq30.SignedBatchBound.FourthMapCharacterFrequency

/-!
# The paper role coefficient product and the residual characters

For equations (29) and (30) in the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets
in Grassmann graph have near-perfect expansion* (ECCC TR18-006). Equation (29) writes the Fourier
coefficients of `λ₁, …, λ₄` in the eleven frequency blocks ("roles") `W, Y, Z, B, P, T, Q, N, S,
D, X`. This file treats the equation-(29) coefficient product at a fixed assignment of the static
coordinates (those outside the Fourier-expanded variables `K₁, …, K₄` of §7). Summed over the
roles, it equals the clean-`K` pullback `paperRoleCommonLivePullback`: the average over the live
variables of the product of the four row factors, read through the cleared (`σ`-free) `K₁`, `K₂`,
`K₃` maps. The file also shows that the product depends only on the four row spaces, and collects
the three residual modulations of equation (29) into one character of the fourth source.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v


/-- The equation-(29) coefficient product at a fixed static assignment, summed over all eleven-block
paper frequencies. -/
noncomputable def MainTheorem.Eq30.paperRoleCoefficientProductAtStaticSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) : ℝ :=
  ∑ paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count,
    MainTheorem.Eq30.paperRoleCoefficientProductAtStatic
      data hnormal B F rows static paper

/-- The product of the four restricted row Fourier coefficients evaluated at the sources obtained
by applying the equation-(29) residual translation (induced by the `K₄` fourth-row residual) to
the paper frequency `paper`. -/
noncomputable def MainTheorem.Eq30.paperRoleResidualWeight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) : ℝ :=
  let source := Eq29.residualTranslation
    data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount
    data.source.delta1Count
    (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal)
    (Eq29.PaperFrequency.kSourceFourOfProduct paper)
  fourierCoeff B
      (MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 0)
        (Basis26.FirstRow.sourceMap data) static) source.1 *
    fourierCoeff B
      (MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 1)
        (Basis26.SecondRow.sourceMap data hnormal) static) source.2.1 *
    fourierCoeff B
      (MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 2)
        (Basis26.ThirdRow.sourceMap data hnormal) static) source.2.2.1 *
    fourierCoeff B
      (MainTheorem.Eq30.restrictedPaperRowFactor data F
        (data.paperRows hnormal 3)
        (data.fourthK4SourceMap hnormal) static) source.2.2.2

/-- When the live maps of the first three paper rows factor through the cleared `K₁`, `K₂`, `K₃`
maps, the fixed-static coefficient product equals `paperRoleResidualWeight`. -/
theorem MainTheorem.Eq30.paperRoleCoefficientProductAtStatic_eq_paperRoleResidualWeight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hfirst : data.paperLiveMap (rows 0) =
      (Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data))
    (hsecond : data.paperLiveMap (rows 1) =
      (Basis26.SecondRow.k2Map data).comp
        (Basis26.SecondRow.sourceMap data hnormal))
    (hthird : data.paperLiveMap (rows 2) =
      (Basis26.ThirdRow.k3Map data).comp
        (Basis26.ThirdRow.sourceMap data hnormal))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count) :
    MainTheorem.Eq30.paperRoleCoefficientProductAtStatic
      data hnormal B F rows static paper =
    MainTheorem.Eq30.paperRoleResidualWeight
      data hnormal B F rows static paper := by
  classical
  simp only [MainTheorem.Eq30.paperRoleCoefficientProductAtStatic,
    MainTheorem.Eq30.paperRoleResidualWeight,
    MainTheorem.Eq30.paperRoleTranslatedSource]
  have hthirdRole :
      data.paperLiveMap
          ((MainTheorem.Eq30.paperRoleRows data hnormal rows) 2) =
        (Basis26.ThirdRow.k3Map data).comp
          (Basis26.ThirdRow.sourceMap data hnormal) := by
    simpa [MainTheorem.Eq30.paperRoleRows] using hthird
  have hsecondRole :
      data.paperLiveMap
          ((MainTheorem.Eq30.paperRoleRows data hnormal rows) 1) =
        (Basis26.SecondRow.k2Map data).comp
          (Basis26.SecondRow.sourceMap data hnormal) := by
    simpa [MainTheorem.Eq30.paperRoleRows] using hsecond
  have hfirstRole :
      data.paperLiveMap
          ((MainTheorem.Eq30.paperRoleRows data hnormal rows) 0) =
        (Basis26.FirstRow.k1Map data).comp
          (Basis26.FirstRow.sourceMap data) := by
    simpa [MainTheorem.Eq30.paperRoleRows] using hfirst
  rw [MainTheorem.Eq30.paperSplitRowFourierCoeff_at_injectiveSource
    data B F (MainTheorem.Eq30.paperRoleRows data hnormal rows) 2
    (Basis26.ThirdRow.sourceMap data hnormal)
    (Basis26.ThirdRow.k3Map data) hthirdRole
    (Basis26.ThirdRow.k3Map_injective data hnormal) static]
  rw [MainTheorem.Eq30.paperSplitRowFourierCoeff_at_injectiveSource
    data B F (MainTheorem.Eq30.paperRoleRows data hnormal rows) 1
    (Basis26.SecondRow.sourceMap data hnormal)
    (Basis26.SecondRow.k2Map data) hsecondRole
    (Basis26.SecondRow.k2Map_injective data) static]
  rw [MainTheorem.Eq30.paperSplitRowFourierCoeff_at_injectiveSource
    data B F (MainTheorem.Eq30.paperRoleRows data hnormal rows) 0
    (Basis26.FirstRow.sourceMap data)
    (Basis26.FirstRow.k1Map data) hfirstRole
    (Basis26.FirstRow.k1Map_injective data) static]
  rw [show MainTheorem.Eq30.paperRoleRows data hnormal rows 2 = rows 2 by
    simp [MainTheorem.Eq30.paperRoleRows]]
  rw [show MainTheorem.Eq30.paperRoleRows data hnormal rows 1 = rows 1 by
    simp [MainTheorem.Eq30.paperRoleRows]]
  rw [show MainTheorem.Eq30.paperRoleRows data hnormal rows 0 = rows 0 by
    simp [MainTheorem.Eq30.paperRoleRows]]

/-- Summing the fixed-static coefficient product over all paper frequencies gives the common-live
pullback `paperRoleCommonLivePullback`, when the live maps of the first three paper rows factor
through the cleared `K₁`, `K₂`, `K₃` maps. -/
theorem MainTheorem.Eq30.sum_paperRoleCoefficientProductAtStatic_eq_genuineKPullback
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hfirst : data.paperLiveMap (rows 0) =
      (Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data))
    (hsecond : data.paperLiveMap (rows 1) =
      (Basis26.SecondRow.k2Map data).comp
        (Basis26.SecondRow.sourceMap data hnormal))
    (hthird : data.paperLiveMap (rows 2) =
      (Basis26.ThirdRow.k3Map data).comp
        (Basis26.ThirdRow.sourceMap data hnormal))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) :
    MainTheorem.Eq30.paperRoleCoefficientProductAtStaticSum
      data hnormal B F rows static =
      MainTheorem.Eq30.paperRoleCommonLivePullback (A := A) (V := V)
        data hnormal F rows static := by
  classical
  let F₁ := MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 0)
    (Basis26.FirstRow.sourceMap data) static
  let F₂ := MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 1)
    (Basis26.SecondRow.sourceMap data hnormal) static
  let F₃ := MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 2)
    (Basis26.ThirdRow.sourceMap data hnormal) static
  let F₄ := MainTheorem.Eq30.restrictedPaperRowFactor data F
    (data.paperRows hnormal 3) (data.fourthK4SourceMap hnormal) static
  have hpullback := MainTheorem.Eq30.avg_genuineKPullback_eq_residualConstraint
    data hnormal B hB F₁ F₂ F₃ F₄
  unfold MainTheorem.Eq30.paperRoleCoefficientProductAtStaticSum
  unfold MainTheorem.Eq30.paperRoleCommonLivePullback
  let residual := MainTheorem.Eq30.fourthK4ResidualAfterThirdShear
    data hnormal
  let weight : Eq29.ClearedSourceFour V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count → ℝ := fun source =>
    fourierCoeff B F₁ source.1 *
      fourierCoeff B F₂ source.2.1 *
      fourierCoeff B F₃ source.2.2.1 *
      fourierCoeff B F₄ source.2.2.2
  calc
    _ =
        ∑ paper, weight
          (Eq29.residualTranslation
            data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count residual
            (Eq29.PaperFrequency.kSourceFourOfProduct paper)) := by
      apply Finset.sum_congr rfl
      intro paper _
      simpa [weight, MainTheorem.Eq30.paperRoleResidualWeight, residual] using
        (MainTheorem.Eq30.paperRoleCoefficientProductAtStatic_eq_paperRoleResidualWeight
          data hnormal B F rows hfirst hsecond hthird static paper)
    _ = ∑ source, weight source *
        Eq29.constraintIndicator residual source :=
      (Eq29.residualToPaper_reindex B hB
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count residual weight).symm
    _ = _ := by
      calc
        (∑ source, weight source *
            Eq29.constraintIndicator residual source) =
            ∑ first, ∑ second, ∑ third, ∑ fourth,
              weight (first, second, third, fourth) *
                Eq29.constraintIndicator residual
                  (first, second, third, fourth) := by
          simp only [Eq29.ClearedSourceFour, Fintype.sum_prod_type]
        _ = ∑ first, ∑ second, ∑ fourth, ∑ third,
              weight (first, second, third, fourth) *
                Eq29.constraintIndicator residual
                  (first, second, third, fourth) := by
          apply Finset.sum_congr rfl
          intro first _
          apply Finset.sum_congr rfl
          intro second _
          rw [Finset.sum_comm]
        _ = ∑ first, ∑ fourth, ∑ second, ∑ third,
              weight (first, second, third, fourth) *
                Eq29.constraintIndicator residual
                  (first, second, third, fourth) := by
          apply Finset.sum_congr rfl
          intro first _
          rw [Finset.sum_comm]
        _ = ∑ fourth, ∑ first, ∑ second, ∑ third,
              weight (first, second, third, fourth) *
                Eq29.constraintIndicator residual
                  (first, second, third, fourth) := by
          rw [Finset.sum_comm]
        _ = ∑ fourth, ∑ first, ∑ third, ∑ second,
              weight (first, second, third, fourth) *
                Eq29.constraintIndicator residual
                  (first, second, third, fourth) := by
          apply Finset.sum_congr rfl
          intro fourth _
          apply Finset.sum_congr rfl
          intro first _
          rw [Finset.sum_comm]
        _ = ∑ fourth, ∑ third, ∑ first, ∑ second,
              weight (first, second, third, fourth) *
                Eq29.constraintIndicator residual
                  (first, second, third, fourth) := by
          apply Finset.sum_congr rfl
          intro fourth _
          rw [Finset.sum_comm]
        _ = ∑ fourth, ∑ third, ∑ second, ∑ first,
              weight (first, second, third, fourth) *
                Eq29.constraintIndicator residual
                  (first, second, third, fourth) := by
          apply Finset.sum_congr rfl
          intro fourth _
          apply Finset.sum_congr rfl
          intro third _
          rw [Finset.sum_comm]
        _ = _ := by
          simpa [weight, F₁, F₂, F₃, F₄, residual] using hpullback.symm

/-- The equation-(29) coefficient product depends only on the four row
spaces.  Thus the canonical normal-form rows may be replaced by the
representatives used in the two final batch masses. -/
theorem MainTheorem.Eq30.paperRoleCoefficientProduct_eq_of_rowSpace_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (hF : BasisInvariant F)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    MainTheorem.Eq30.paperRoleCoefficientProduct data hnormal B F rows
        outer gammaBarValues psiValues deltaP deltaQ paper =
      MainTheorem.Eq30.paperRoleCoefficientProduct data hnormal B F
        (data.paperRows hnormal) outer gammaBarValues psiValues
        deltaP deltaQ paper := by
  let roleRows := MainTheorem.Eq30.paperRoleRows data hnormal rows
  have hroleRows (s : Fin 4) :
      (roleRows s).rowSpace = (data.paperRows hnormal s).rowSpace := by
    fin_cases s <;>
      simp [roleRows, MainTheorem.Eq30.paperRoleRows, hrows]
  have hcanonicalRoleRows :
      MainTheorem.Eq30.paperRoleRows data hnormal (data.paperRows hnormal) =
        data.paperRows hnormal := by
    funext s
    fin_cases s <;> simp [MainTheorem.Eq30.paperRoleRows]
  unfold MainTheorem.Eq30.paperRoleCoefficientProduct
    MainTheorem.Eq30.paperRoleCoefficientProductAtStatic
  dsimp only
  rw [MainTheorem.Eq30.paperSplitRowFourierCoeff_eq_of_rowSpace_eq
    data B F hF roleRows (data.paperRows hnormal) 0 (hroleRows 0)]
  rw [MainTheorem.Eq30.paperSplitRowFourierCoeff_eq_of_rowSpace_eq
    data B F hF roleRows (data.paperRows hnormal) 1 (hroleRows 1)]
  rw [MainTheorem.Eq30.paperSplitRowFourierCoeff_eq_of_rowSpace_eq
    data B F hF roleRows (data.paperRows hnormal) 2 (hroleRows 2)]
  rw [hcanonicalRoleRows]

/-- The three residual modulations in equation (29) form one character on
the complete fourth source.  This is the coordinate-level character
factorization used by the signed five-batch reindex: translating the `K₁`, `K₂`
and `K₃` inputs by their residual source maps contributes exactly the character
of their summed translation against the retained complete-fourth frequency. -/
theorem MainTheorem.Eq30.residualModulationCharacters_eq_fourthCharacter
    {κ ι₁ ι₂ ι₃ : Type*}
    [Fintype κ] [DecidableEq κ]
    [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃]
    {V : Type v} [Fintype V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    (firstMap : (κ → F2) →ₗ[F2] (ι₁ → F2))
    (secondMap : (κ → F2) →ₗ[F2] (ι₂ → F2))
    (thirdMap : (κ → F2) →ₗ[F2] (ι₃ → F2))
    (frequency : κ → V)
    (first : ι₁ → V) (second : ι₂ → V) (third : ι₃ → V) :
    hCharacter B (dualFrequencyAction firstMap frequency) first *
        hCharacter B (dualFrequencyAction secondMap frequency) second *
      hCharacter B (dualFrequencyAction thirdMap frequency) third =
      hCharacter B frequency
        (fun coordinate =>
          tupleLinearMapAction firstMap first coordinate +
            tupleLinearMapAction secondMap second coordinate +
          tupleLinearMapAction thirdMap third coordinate) := by
  rw [← hCharacter_tupleLinearMapAction]
  rw [← hCharacter_tupleLinearMapAction]
  rw [← hCharacter_tupleLinearMapAction]
  exact (hCharacter_add_right_three B frequency
    (tupleLinearMapAction firstMap first)
    (tupleLinearMapAction secondMap second)
    (tupleLinearMapAction thirdMap third)).symm

-- `maxRecDepth` is raised: at the default, elaboration hits "maximum recursion
-- depth has been reached".
set_option maxRecDepth 4000 in
/-- On one clean-`K` assignment, the three equation-(29) residual
modulations are exactly the fourth-row `σ` character.

The proof uses the linear section of the `K₁`–`K₃` maps, so this is the primal
coordinate identity used by the signed five-batch reindex. -/
theorem MainTheorem.Eq30.cleanKResidualCharacters_eq_fourthSigmaCharacter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (frequency : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V)
    (x : CleanKVariableIndex
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count → V) :
    hCharacter B
          (dualFrequencyAction
            (MainTheorem.Eq30.firstResidualSourceShift data hnormal) frequency)
          (tupleLinearMapAction
            (eq29ClearedK1Map data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count) x) *
        hCharacter B
          (dualFrequencyAction
            (MainTheorem.Eq30.secondResidualSourceShift data hnormal) frequency)
          (tupleLinearMapAction
            (eq29ClearedK2Map data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count) x) *
      hCharacter B
        (dualFrequencyAction
          (MainTheorem.Eq30.thirdResidualSourceShift data hnormal) frequency)
        (tupleLinearMapAction
          (eq29ClearedK3Map data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count) x) =
      hCharacter B frequency
        (tupleLinearMapAction
          (data.source.fourthResidualAfterThirdShear
            A hnormal data.hUsup) x) := by
  classical
  let residual :=
    data.source.fourthResidualAfterThirdShear A hnormal data.hUsup
  let sectionMap := Eq29.firstThreeSection
    data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount
    data.source.delta1Count
  let firstMap := eq29ClearedK1Map
    data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount
    data.source.delta1Count
  let secondMap := eq29ClearedK2Map
    data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount
    data.source.delta1Count
  let thirdMap := eq29ClearedK3Map
    data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount
    data.source.delta1Count
  have hprimal :
      (fun coordinate =>
        tupleLinearMapAction
              (MainTheorem.Eq30.firstResidualSourceShift data hnormal)
              (tupleLinearMapAction firstMap x) coordinate +
          tupleLinearMapAction
              (MainTheorem.Eq30.secondResidualSourceShift data hnormal)
              (tupleLinearMapAction secondMap x) coordinate +
        tupleLinearMapAction
            (MainTheorem.Eq30.thirdResidualSourceShift data hnormal)
            (tupleLinearMapAction thirdMap x) coordinate) =
        tupleLinearMapAction residual x := by
    funext coordinate
    let e : Basis26.FourthRow.CoefficientSplitIndex
        data.source.sharedA2 data.source.finePartition → F2 :=
      Pi.single coordinate 1
    have hreconstruct := dualFrequencyAction_firstThreeSection
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count (residual e)
    rw [dualFrequencyAction_eq_linearMap_apply] at hreconstruct
    rw [dualFrequencyAction_eq_linearMap_apply] at hreconstruct
    rw [dualFrequencyAction_eq_linearMap_apply] at hreconstruct
    change frequencyCombination
          (tupleLinearMapAction firstMap x) (sectionMap (residual e)).1 +
        frequencyCombination
          (tupleLinearMapAction secondMap x) (sectionMap (residual e)).2.1 +
      frequencyCombination
          (tupleLinearMapAction thirdMap x) (sectionMap (residual e)).2.2 =
        frequencyCombination x (residual e)
    rw [frequencyCombination_tupleLinearMapAction]
    rw [frequencyCombination_tupleLinearMapAction]
    rw [frequencyCombination_tupleLinearMapAction]
    have hfreq := congrArg (frequencyCombination x) hreconstruct
    simpa [frequencyCombination] using hfreq
  rw [MainTheorem.Eq30.residualModulationCharacters_eq_fourthCharacter]
  rw [hprimal]


end Grassmann.Pseudorandom
