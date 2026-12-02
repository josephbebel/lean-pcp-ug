import Grassmann.Pseudorandom.Eq30.FourthSquare.FinalGammaBarSquare
import Grassmann.Pseudorandom.Eq30.Second.FinalGammaBarSquare

/-!
# The `GammaBar` Cauchy–Schwarz step of equation (30) in final coordinates

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), §7. Here `Gamma` and `GammaBar` are the pure-left
coordinates `u_Γ` (the pivots of the family `A₁₂` of basis (19)) and `u_{Γ̄}`, `Psi7b` is
`z_{Ψ₇b}`, and the two private-`Delta` batches are `p_{Δ[2:m]}` and `q_{Δ[2:m]}`. *Final*
coordinates are those after Step 3 of §5.5, which moves part of `Span(A₁₁)` into `A₁₂` and so
enlarges `Γ`. This Step-3 basis change of the pure-left coordinates is applied *before* the
`GammaBar` Cauchy–Schwarz step of equation (30):

```text
one Gamma/GammaBar assignment
  → joint Step-3 basis change              (cleanCoefficientAggregate_eq_final)
  → one enlarged final Gamma + one final GammaBar
  → Cauchy–Schwarz over final GammaBar    (this file)
  → one shared final Gamma + two final GammaBars.
```

The order matters. `Basis26.NormalForm.semanticSharedGammaTwoGammaBar_count` proves

```text
fourthGamma + fourthGammaBar + fourthGammaBar
  = finalGammaCount + finalGammaBarCount + finalGammaBarCount + absorbedCount,
```

so after `GammaBar` has been duplicated by Cauchy–Schwarz the two coordinate systems no longer
match: the `A₁₁` directions absorbed into `Γ` are duplicated on one side and shared on the
other.

## Main results

* `avg_finalPaperRoleClearedPostDeltaTerm_le_separatedGamma` and its aggregate form: the
  `GammaBar` Cauchy–Schwarz step at a fixed final outer assignment, with every static argument
  assembled by `MainTheorem.Eq30.semanticStaticOfFinalBatches`.
* `avg_sum_finalPaperRoleSeparatedGammaTerm_le_batchMasses`: the final Cauchy–Schwarz step,
  bounding the separated terms by `√finalFirstThirdBatchMass * √finalFourthSecondBatchMass`.
* `abs_finalCleanCoefficientAggregate_le_finalClearedPostDelta`: the steps before it (role
  reindex, absolute value, `Psi7b` and private-`Delta` Cauchy–Schwarz steps, clearing of the M4
  `GammaBar` translation, i.e. dropping `u_{Γ̄}` from the averaged `M₄` square as in footnote 4
  of §7), starting from `finalCleanCoefficientAggregate`. The pre-Step-3
  argument is reused up to the uncleared post-`Delta` mass
  (`abs_cleanCoefficientAggregate_le_paperRolePostDelta`); from there, once the M2 factor is read
  at the same `GammaBar` argument as the others, the whole expression is moved to final
  coordinates by substituting the transported `(outer, GammaBar)` pair. The M4 clearing is
  `avg_finalPostDelta_le_finalClearedPostDelta`, stated as `≤` and proved from the rolewise
  equality `finalPaperRolePostDeltaTerm_eq_finalClearedPostDeltaTerm`; the M2 equality is
  `finalPaperRoleUniformPostDeltaTerm_eq_postDelta`.
* `form18FrequencyDiagonal_abs_le_finalBatchMasses` and
  `paperStaticLiveCorrelation_abs_le_finalBatchMasses`: equation (30) in final coordinates, for
  the form-(18) diagonal and for the static/live correlation.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The double average over the final `(outer, GammaBar)` pair equals the double average over the
pre-Step-3 pair of the same function composed with the Step-3 pair equivalence
`data.semanticOuterGammaBarEquivFinal V`. The two coordinate systems differ only in this pair;
the reindex is valid as long as `GammaBar` has not been duplicated by Cauchy–Schwarz (see
`Basis26.NormalForm.semanticSharedGammaTwoGammaBar_count`). -/
theorem MainTheorem.Eq30.avg_avg_finalOuterGammaBar_eq_avg_avg_semantic
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (weight : MainTheorem.Eq30.FinalStaticOuter data V →
      MainTheorem.Eq30.FinalStaticGammaBar data V → ℝ) :
    Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        Probability.avg (fun gammaBarValues :
          MainTheorem.Eq30.FinalStaticGammaBar data V =>
          weight outer gammaBarValues)) =
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.StaticGammaBar data V =>
          weight
            ((data.semanticOuterGammaBarEquivFinal V)
              (outer, gammaBarValues)).1
            ((data.semanticOuterGammaBarEquivFinal V)
              (outer, gammaBarValues)).2)) := by
  classical
  rw [← Probability.avg_prod_eq_avg_avg
    (f := fun (outer : MainTheorem.Eq30.FinalStaticOuter data V)
        (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V) =>
      weight outer gammaBarValues)]
  rw [← Probability.avg_prod_eq_avg_avg
    (f := fun (outer : MainTheorem.Eq30.StaticOuter data V)
        (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V) =>
      weight
        ((data.semanticOuterGammaBarEquivFinal V)
          (outer, gammaBarValues)).1
        ((data.semanticOuterGammaBarEquivFinal V)
          (outer, gammaBarValues)).2)]
  exact (avg_comp_equiv (data.semanticOuterGammaBarEquivFinal V)
    (fun pair => weight pair.1 pair.2)).symm

/-- The post-`Delta` role term with the M4 factor cleared, in final coordinates: the product of the
square roots of the four batch masses (M1 over `deltaP`, M2 and M4 over `deltaQ` and `Psi7b`, M3
over `deltaQ`), with one shared final `GammaBar` assignment `gammaBarValues` read by M1 and M3,
and the enlarged final `Gamma` inside `outer`. It is the final-coordinate counterpart of
`MainTheorem.Eq30.paperRoleClearedPostDeltaTerm`. -/
noncomputable def MainTheorem.Eq30.finalPaperRoleClearedPostDeltaTerm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) : ℝ :=
  let source :=
    MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper
  let frequency1 :=
    dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1
  let frequency2 :=
    dualFrequencyAction (Basis26.SecondRow.k2Map data) source.2.1
  let frequency3 :=
    dualFrequencyAction
      (Basis26.ThirdRow.k3Map data) source.2.2.1
  let roleRows := MainTheorem.Eq30.paperRoleRows data hnormal rows
  Real.sqrt (Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
        gammaBarValues deltaP 0 0 frequency1 0 ^ 2)) *
    Real.sqrt (Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
        MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
          0 0 deltaQ 1 frequency2 psiValues ^ 2))) *
    Real.sqrt (Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
        gammaBarValues 0 deltaQ 2 frequency3 0 ^ 2)) *
    Real.sqrt (Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
        MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff data hnormal B F outer
          0 psiValues 0 deltaQ source.2.2.2 ^ 2)))

/-- The role term after the final `GammaBar` Cauchy–Schwarz step: the product of the square roots
of four masses, in which the M1 and M3 masses each carry their own average over the final
`GammaBar` batch, and the enlarged final `Gamma` stays shared inside `outer`. -/
noncomputable def MainTheorem.Eq30.finalPaperRoleSeparatedGammaTerm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) : ℝ :=
  let source :=
    MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper
  let frequency1 :=
    dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1
  let frequency2 :=
    dualFrequencyAction (Basis26.SecondRow.k2Map data) source.2.1
  let frequency3 :=
    dualFrequencyAction
      (Basis26.ThirdRow.k3Map data) source.2.2.1
  let roleRows := MainTheorem.Eq30.paperRoleRows data hnormal rows
  let firstMass :=
    Probability.avg (fun gammaBarValues :
        MainTheorem.Eq30.FinalStaticGammaBar data V =>
      Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
        MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
          gammaBarValues deltaP 0 0 frequency1 0 ^ 2))
  let thirdMass :=
    Probability.avg (fun gammaBarValues :
        MainTheorem.Eq30.FinalStaticGammaBar data V =>
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
          gammaBarValues 0 deltaQ 2 frequency3 0 ^ 2))
  let fourthMass :=
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
        MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff data hnormal B F outer
          0 psiValues 0 deltaQ source.2.2.2 ^ 2))
  let secondMass :=
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
        MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
          0 0 deltaQ 1 frequency2 psiValues ^ 2))
  Real.sqrt firstMass * Real.sqrt thirdMass *
    Real.sqrt fourthMass * Real.sqrt secondMass

/-- The `Term₁` batch mass of equation (30) in final coordinates: the average over
`FinalStaticOuter` of the sum over equation-(29) frequencies of the product of the M1 mass and
the M3 mass, each with its own average over `FinalStaticGammaBar`. It is the counterpart of
`MainTheorem.Eq30.firstThirdBatchMass`. -/
noncomputable def MainTheorem.Eq30.finalFirstThirdBatchMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    ℝ := by
  classical
  exact Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
    ∑ paper : Eq29.PaperFrequency.Product V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count,
      let source :=
        MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper
      let firstFrequency :=
        dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1
      let thirdFrequency :=
        dualFrequencyAction
          (Basis26.ThirdRow.k3Map data) source.2.2.1
      Probability.avg (fun gammaBarValues :
          MainTheorem.Eq30.FinalStaticGammaBar data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
            MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer
              gammaBarValues deltaP 0 0 firstFrequency 0 ^ 2)) *
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
            MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer
              gammaBarValues 0 deltaQ 2 thirdFrequency 0 ^ 2)))

/-- The `Term₂` batch mass of equation (30) in final coordinates: the average over
`FinalStaticOuter` of the sum over equation-(29) frequencies of the product of the M4 `K4` mass
and the M2 mass, both averaged over `deltaQ` and `Psi7b`. It is the counterpart of
`MainTheorem.Eq30.fourthSecondBatchMass`. -/
noncomputable def MainTheorem.Eq30.finalFourthSecondBatchMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    ℝ := by
  classical
  exact Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
    ∑ paper : Eq29.PaperFrequency.Product V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count,
      let source :=
        MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper
      let secondFrequency :=
        dualFrequencyAction (Basis26.SecondRow.k2Map data) source.2.1
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
            MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff data hnormal B F
              outer 0 psiValues 0 deltaQ source.2.2.2 ^ 2)) *
        Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
            MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer
              0 0 deltaQ 1 secondFrequency psiValues ^ 2)))

/-- The `GammaBar` Cauchy–Schwarz step of equation (30) in final coordinates: at a fixed final outer
assignment, the average over the final `GammaBar` batch of `finalPaperRoleClearedPostDeltaTerm`
is at most `finalPaperRoleSeparatedGammaTerm`. The M2 and M4 factors do not read the final
`GammaBar` batch, so the step acts on M1 and M3 only. -/
theorem MainTheorem.Eq30.avg_finalPaperRoleClearedPostDeltaTerm_le_separatedGamma
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    Probability.avg (fun gammaBarValues :
        MainTheorem.Eq30.FinalStaticGammaBar data V =>
      MainTheorem.Eq30.finalPaperRoleClearedPostDeltaTerm
        data hnormal B F rows outer gammaBarValues paper) ≤
      MainTheorem.Eq30.finalPaperRoleSeparatedGammaTerm
        data hnormal B F rows outer paper := by
  classical
  let source :=
    MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper
  let frequency1 :=
    dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1
  let frequency2 :=
    dualFrequencyAction (Basis26.SecondRow.k2Map data) source.2.1
  let frequency3 :=
    dualFrequencyAction
      (Basis26.ThirdRow.k3Map data) source.2.2.1
  let roleRows := MainTheorem.Eq30.paperRoleRows data hnormal rows
  let firstMass := fun
      gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V =>
    Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
        gammaBarValues deltaP 0 0 frequency1 0 ^ 2)
  let thirdMass := fun
      gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V =>
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
        gammaBarValues 0 deltaQ 2 frequency3 0 ^ 2)
  let fourthMass :=
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
        MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff data hnormal B F outer
          0 psiValues 0 deltaQ source.2.2.2 ^ 2))
  let secondMass :=
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
        MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
          0 0 deltaQ 1 frequency2 psiValues ^ 2))
  have hfirst (gammaBarValues) : 0 ≤ firstMass gammaBarValues :=
    Probability.avg_nonneg fun _ => sq_nonneg _
  have hthird (gammaBarValues) : 0 ≤ thirdMass gammaBarValues :=
    Probability.avg_nonneg fun _ => sq_nonneg _
  have hcauchy :=
    avg_abs_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq
      (fun gammaBarValues => Real.sqrt (firstMass gammaBarValues))
      (fun gammaBarValues => Real.sqrt (thirdMass gammaBarValues))
  have hcauchy' :
      Probability.avg (fun gammaBarValues :
          MainTheorem.Eq30.FinalStaticGammaBar data V =>
        Real.sqrt (firstMass gammaBarValues) *
          Real.sqrt (thirdMass gammaBarValues)) ≤
        Real.sqrt (Probability.avg firstMass) * Real.sqrt (Probability.avg thirdMass) := by
    calc
      _ = Probability.avg (fun gammaBarValues :
          MainTheorem.Eq30.FinalStaticGammaBar data V =>
        |Real.sqrt (firstMass gammaBarValues) *
          Real.sqrt (thirdMass gammaBarValues)|) := by
        apply congrArg Probability.avg
        funext gammaBarValues
        rw [abs_of_nonneg
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      _ ≤ Real.sqrt (Probability.avg (fun gammaBarValues =>
            Real.sqrt (firstMass gammaBarValues) ^ 2)) *
          Real.sqrt (Probability.avg (fun gammaBarValues =>
            Real.sqrt (thirdMass gammaBarValues) ^ 2)) :=
        hcauchy
      _ = _ := by
        apply congrArg₂ (· * ·)
        · apply congrArg Real.sqrt
          apply congrArg Probability.avg
          funext gammaBarValues
          rw [Real.sq_sqrt (hfirst gammaBarValues)]
        · apply congrArg Real.sqrt
          apply congrArg Probability.avg
          funext gammaBarValues
          rw [Real.sq_sqrt (hthird gammaBarValues)]
  have hcleared (gammaBarValues :
      MainTheorem.Eq30.FinalStaticGammaBar data V) :
      MainTheorem.Eq30.finalPaperRoleClearedPostDeltaTerm
          data hnormal B F rows outer gammaBarValues paper =
        (Real.sqrt (firstMass gammaBarValues) *
          Real.sqrt (thirdMass gammaBarValues)) *
        (Real.sqrt fourthMass * Real.sqrt secondMass) := by
    unfold MainTheorem.Eq30.finalPaperRoleClearedPostDeltaTerm
    dsimp only
    change Real.sqrt (firstMass gammaBarValues) * Real.sqrt secondMass *
        Real.sqrt (thirdMass gammaBarValues) * Real.sqrt fourthMass = _
    ring
  calc
    Probability.avg (fun gammaBarValues :
        MainTheorem.Eq30.FinalStaticGammaBar data V =>
      MainTheorem.Eq30.finalPaperRoleClearedPostDeltaTerm
        data hnormal B F rows outer gammaBarValues paper) =
        Probability.avg (fun gammaBarValues :
          MainTheorem.Eq30.FinalStaticGammaBar data V =>
          Real.sqrt (firstMass gammaBarValues) *
            Real.sqrt (thirdMass gammaBarValues)) *
          (Real.sqrt fourthMass * Real.sqrt secondMass) := by
      rw [show Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          MainTheorem.Eq30.finalPaperRoleClearedPostDeltaTerm
            data hnormal B F rows outer gammaBarValues paper) =
          Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
            (Real.sqrt (firstMass gammaBarValues) *
              Real.sqrt (thirdMass gammaBarValues)) *
            (Real.sqrt fourthMass * Real.sqrt secondMass)) by
        apply congrArg Probability.avg
        funext gammaBarValues
        exact hcleared gammaBarValues]
      exact avg_mul_right _ _
    _ ≤ (Real.sqrt (Probability.avg firstMass) * Real.sqrt (Probability.avg thirdMass)) *
          (Real.sqrt fourthMass * Real.sqrt secondMass) :=
      mul_le_mul_of_nonneg_right hcauchy'
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = MainTheorem.Eq30.finalPaperRoleSeparatedGammaTerm
          data hnormal B F rows outer paper := by
      unfold MainTheorem.Eq30.finalPaperRoleSeparatedGammaTerm
      dsimp only
      change Real.sqrt (Probability.avg firstMass) * Real.sqrt (Probability.avg thirdMass) *
          (Real.sqrt fourthMass * Real.sqrt secondMass) =
        Real.sqrt (Probability.avg firstMass) * Real.sqrt (Probability.avg thirdMass) *
          Real.sqrt fourthMass * Real.sqrt secondMass
      ring

/-- The `GammaBar` Cauchy–Schwarz step summed over equation-(29) frequencies and averaged over
the final outer assignment. -/
theorem MainTheorem.Eq30.avg_avg_sum_finalPaperRoleClearedPostDeltaTerm_le_separated
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
      Probability.avg (fun gammaBarValues :
          MainTheorem.Eq30.FinalStaticGammaBar data V =>
        ∑ paper : Eq29.PaperFrequency.Product V
            data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count,
          MainTheorem.Eq30.finalPaperRoleClearedPostDeltaTerm
            data hnormal B F rows outer gammaBarValues paper)) ≤
      Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        ∑ paper : Eq29.PaperFrequency.Product V
            data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count,
          MainTheorem.Eq30.finalPaperRoleSeparatedGammaTerm
            data hnormal B F rows outer paper) := by
  apply Probability.avg_le_avg
  intro outer
  rw [Probability.avg_sum_comm]
  exact Finset.sum_le_sum fun paper _ =>
    MainTheorem.Eq30.avg_finalPaperRoleClearedPostDeltaTerm_le_separatedGamma
      data hnormal B F rows outer paper

/-- The final Cauchy–Schwarz step of equation (30) in final coordinates: the outer average of the
sum of `finalPaperRoleSeparatedGammaTerm` is at most
`√finalFirstThirdBatchMass * √finalFourthSecondBatchMass`. -/
theorem MainTheorem.Eq30.avg_sum_finalPaperRoleSeparatedGammaTerm_le_batchMasses
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
      ∑ paper : Eq29.PaperFrequency.Product V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count,
        MainTheorem.Eq30.finalPaperRoleSeparatedGammaTerm
          data hnormal B F rows outer paper) ≤
      Real.sqrt (MainTheorem.Eq30.finalFirstThirdBatchMass
          data hnormal B F rows) *
        Real.sqrt (MainTheorem.Eq30.finalFourthSecondBatchMass
          data hnormal B F rows) := by
  classical
  let Paper := Eq29.PaperFrequency.Product V
    data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount
    data.source.delta1Count
  let roleRows := MainTheorem.Eq30.paperRoleRows data hnormal rows
  have hroleZero : roleRows 0 = rows 0 := by
    simp [roleRows, MainTheorem.Eq30.paperRoleRows]
  have hroleOne : roleRows 1 = rows 1 := by
    simp [roleRows, MainTheorem.Eq30.paperRoleRows]
  have hroleTwo : roleRows 2 = rows 2 := by
    simp [roleRows, MainTheorem.Eq30.paperRoleRows]
  let firstMass := fun
      (outer : MainTheorem.Eq30.FinalStaticOuter data V) (paper : Paper) =>
    let source :=
      MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper
    let frequency1 :=
      dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1
    Probability.avg (fun gammaBarValues :
        MainTheorem.Eq30.FinalStaticGammaBar data V =>
      Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
        MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
          gammaBarValues deltaP 0 0 frequency1 0 ^ 2))
  let thirdMass := fun
      (outer : MainTheorem.Eq30.FinalStaticOuter data V) (paper : Paper) =>
    let source :=
      MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper
    let frequency3 :=
      dualFrequencyAction
        (Basis26.ThirdRow.k3Map data) source.2.2.1
    Probability.avg (fun gammaBarValues :
        MainTheorem.Eq30.FinalStaticGammaBar data V =>
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
          gammaBarValues 0 deltaQ 2 frequency3 0 ^ 2))
  let fourthMass := fun
      (outer : MainTheorem.Eq30.FinalStaticOuter data V) (paper : Paper) =>
    let source :=
      MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
        MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff data hnormal B F outer
          0 psiValues 0 deltaQ source.2.2.2 ^ 2))
  let secondMass := fun
      (outer : MainTheorem.Eq30.FinalStaticOuter data V) (paper : Paper) =>
    let source :=
      MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper
    let frequency2 :=
      dualFrequencyAction (Basis26.SecondRow.k2Map data) source.2.1
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
        MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
          0 0 deltaQ 1 frequency2 psiValues ^ 2))
  let firstThird := fun outer paper =>
    firstMass outer paper * thirdMass outer paper
  let fourthSecond := fun outer paper =>
    fourthMass outer paper * secondMass outer paper
  have hfirst (outer) (paper : Paper) : 0 ≤ firstMass outer paper := by
    exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _
  have hthird (outer) (paper : Paper) : 0 ≤ thirdMass outer paper := by
    exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _
  have hfourth (outer) (paper : Paper) : 0 ≤ fourthMass outer paper := by
    exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _
  have hsecond (outer) (paper : Paper) : 0 ≤ secondMass outer paper := by
    exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _
  have hfirstThird (outer) (paper : Paper) :
      0 ≤ firstThird outer paper :=
    mul_nonneg (hfirst outer paper) (hthird outer paper)
  have hfourthSecond (outer) (paper : Paper) :
      0 ≤ fourthSecond outer paper :=
    mul_nonneg (hfourth outer paper) (hsecond outer paper)
  have hcauchy :=
    avg_sum_abs_mul_le_sqrt_avg_sum_sq_mul_sqrt_avg_sum_sq
      (fun outer paper => Real.sqrt (firstThird outer paper))
      (fun outer paper => Real.sqrt (fourthSecond outer paper))
  calc
    Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        ∑ paper : Paper,
          MainTheorem.Eq30.finalPaperRoleSeparatedGammaTerm
            data hnormal B F rows outer paper) =
        Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
          ∑ paper : Paper,
            |Real.sqrt (firstThird outer paper) *
              Real.sqrt (fourthSecond outer paper)|) := by
      apply congrArg Probability.avg
      funext outer
      apply Finset.sum_congr rfl
      intro paper _
      rw [abs_of_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      unfold MainTheorem.Eq30.finalPaperRoleSeparatedGammaTerm
        firstThird fourthSecond
      rw [Real.sqrt_mul (hfirst outer paper),
        Real.sqrt_mul (hfourth outer paper)]
      ring
    _ ≤ Real.sqrt (Probability.avg (fun outer =>
          ∑ paper : Paper, Real.sqrt (firstThird outer paper) ^ 2)) *
        Real.sqrt (Probability.avg (fun outer =>
          ∑ paper : Paper, Real.sqrt (fourthSecond outer paper) ^ 2)) :=
      hcauchy
    _ = Real.sqrt (MainTheorem.Eq30.finalFirstThirdBatchMass
          data hnormal B F rows) *
        Real.sqrt (MainTheorem.Eq30.finalFourthSecondBatchMass
          data hnormal B F rows) := by
      apply congrArg₂ (· * ·)
      · apply congrArg Real.sqrt
        apply congrArg Probability.avg
        funext outer
        apply Finset.sum_congr rfl
        intro paper _
        rw [Real.sq_sqrt (hfirstThird outer paper)]
        unfold firstThird firstMass thirdMass
        simp_rw [MainTheorem.Eq30.finalPaperBatchFourierCoeff_eq_of_row_eq
          data B F roleRows rows 0 hroleZero]
        simp_rw [MainTheorem.Eq30.finalPaperBatchFourierCoeff_eq_of_row_eq
          data B F roleRows rows 2 hroleTwo]
      · apply congrArg Real.sqrt
        apply congrArg Probability.avg
        funext outer
        apply Finset.sum_congr rfl
        intro paper _
        rw [Real.sq_sqrt (hfourthSecond outer paper)]
        unfold fourthSecond fourthMass secondMass
        simp_rw [MainTheorem.Eq30.finalPaperBatchFourierCoeff_eq_of_row_eq
          data B F roleRows rows 1 hroleOne]

/-- The static assignment assembled from the final batches at the transported pair
`(data.semanticOuterGammaBarEquivFinal V) (outer, gammaBarValues)` equals the one assembled from
the pre-Step-3 batches at `(outer, gammaBarValues)`. This is
`semanticStaticOfFinalBatches_eq_staticAssignmentOfBatches` read in the forward direction; it
lets each fixed-assignment statement in pre-Step-3 coordinates be restated in final coordinates.
-/
theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_equiv_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V
        ((data.semanticOuterGammaBarEquivFinal V) (outer, gammaBarValues)).1
        ((data.semanticOuterGammaBarEquivFinal V) (outer, gammaBarValues)).2
        psiValues deltaP deltaQ =
      MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
        psiValues deltaP deltaQ := by
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticAssignmentOfBatches]
  simp only [Prod.mk.eta, Equiv.symm_apply_apply]

/-- A final M1/M2/M3 batch coefficient at the transported `(outer, GammaBar)`
pair is the pre-Step-3 batch coefficient at the original pair. -/
theorem MainTheorem.Eq30.finalPaperBatchFourierCoeff_equiv_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (row : Fin 4) (frequency : data.source.simultaneousLiveIndex → V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V) :
    MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows
        ((data.semanticOuterGammaBarEquivFinal V) (outer, gammaBarValues)).1
        ((data.semanticOuterGammaBarEquivFinal V) (outer, gammaBarValues)).2
        deltaP deltaQ row frequency psiValues =
      MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
        gammaBarValues deltaP deltaQ row frequency psiValues := by
  unfold MainTheorem.Eq30.finalPaperBatchFourierCoeff
    MainTheorem.Eq30.paperBatchFourierCoeff
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_equiv_apply]

/-- The M4 `K4` coefficient in final coordinates at the transported `(outer, GammaBar)` pair is
the pre-Step-3 coefficient at the original pair. -/
theorem MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff_equiv_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (frequency : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → V) :
    MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff data hnormal B F
        ((data.semanticOuterGammaBarEquivFinal V) (outer, gammaBarValues)).1
        ((data.semanticOuterGammaBarEquivFinal V) (outer, gammaBarValues)).2
        psiValues deltaP deltaQ frequency =
      MainTheorem.Eq30.paperFourthBatchFourierCoeff data hnormal B F outer
        gammaBarValues psiValues deltaP deltaQ frequency := by
  unfold MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff
    MainTheorem.Eq30.paperFourthBatchFourierCoeff
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_equiv_apply]

/-- Equation (30) in pre-Step-3 coordinates up to the uncleared post-`Delta` mass:
`|cleanCoefficientAggregate|` is at most the average over the outer and `GammaBar` batches of the
sum of `paperRolePostDeltaTerm` over equation-(29) frequencies. The eleven roles are exposed, the
absolute value is taken and the `Psi7b` and private-`Delta` Cauchy–Schwarz steps are applied;
the affine `GammaBar` translation of M4 is not yet cleared. Up to this point every factor except
M2 reads the same `GammaBar` argument, which is what allows the bound to be moved to the Step-3
coordinates. -/
theorem MainTheorem.Eq30.abs_cleanCoefficientAggregate_le_paperRolePostDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace) :
    |MainTheorem.Eq30.cleanCoefficientAggregate data hnormal B F| ≤
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.StaticGammaBar data V =>
          ∑ paper : Eq29.PaperFrequency.Product V
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count,
            MainTheorem.Eq30.paperRolePostDeltaTerm
              data hnormal B F rows outer gammaBarValues paper)) := by
  classical
  obtain ⟨C1, hC1space, hC1map⟩ :=
    MainTheorem.Eq30.exists_firstRowRepresentative data hnormal
  obtain ⟨C2, hC2space, hC2map⟩ :=
    MainTheorem.Eq30.exists_secondRowRepresentative data hnormal
  obtain ⟨C3, hC3space, hC3map⟩ :=
    MainTheorem.Eq30.exists_thirdRowRepresentative data hnormal
  let normalizedRows :
      Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension) :=
    ![C1, C2, C3, data.paperRows hnormal 3]
  have hnormalizedRows (s : Fin 4) :
      (normalizedRows s).rowSpace =
        (data.paperRows hnormal s).rowSpace := by
    fin_cases s <;>
      simp [normalizedRows, hC1space, hC2space, hC3space]
  have hfixedStatic (static :
      HVertex (data.source.simultaneousStaticIndex A) V) :
      MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
          data hnormal B F static =
        MainTheorem.Eq30.paperFixedStaticLiveAverage
          data F normalizedRows static := by
    calc
      MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
          data hnormal B F static =
        MainTheorem.Eq30.paperFixedStaticLiveAverage
          data F (data.paperRows hnormal) static :=
        (MainTheorem.Eq30.fixedStaticLiveAvg_eq_cleanCoefficientDiagonal
          data hnormal B hB F static).symm
      _ = MainTheorem.Eq30.paperFixedStaticLiveAverage
          data F normalizedRows static := by
        unfold MainTheorem.Eq30.paperFixedStaticLiveAverage
        apply congrArg Probability.avg
        funext live
        apply Finset.prod_congr rfl
        intro s _
        unfold MainTheorem.Eq30.paperSplitRowFactor
        exact MainTheorem.Boundary.commonAmbientFactor_eq_of_rowSpace_eq
          hBasis idx (data.paperRows hnormal) normalizedRows s
            (hnormalizedRows s).symm
            (fun coordinate =>
              Sum.elim static live (data.paperSplit coordinate))
  unfold MainTheorem.Eq30.cleanCoefficientAggregate
  rw [show
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
            Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
              Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
                MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
                  data hnormal B F
                    (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                      gammaBarValues psiValues deltaP deltaQ)))))) =
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
            Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
              Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
                MainTheorem.Eq30.paperFixedStaticLiveAverage
                  data F normalizedRows
                    (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                      gammaBarValues psiValues deltaP deltaQ)))))) by
    apply congrArg Probability.avg
    funext outer
    apply congrArg Probability.avg
    funext gammaBarValues
    apply congrArg Probability.avg
    funext psiValues
    apply congrArg Probability.avg
    funext deltaP
    apply congrArg Probability.avg
    funext deltaQ
    exact hfixedStatic
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
        gammaBarValues psiValues deltaP deltaQ)]
  have hfirst :
      data.paperLiveMap (normalizedRows 0) =
        (Basis26.FirstRow.k1Map data).comp
          (Basis26.FirstRow.sourceMap data) := by
    simp [normalizedRows, hC1map]
  have hsecond :
      data.paperLiveMap (normalizedRows 1) =
        (Basis26.SecondRow.k2Map data).comp
          (Basis26.SecondRow.sourceMap data hnormal) := by
    simp [normalizedRows, hC2map]
  have hthird :
      data.paperLiveMap (normalizedRows 2) =
        (Basis26.ThirdRow.k3Map data).comp
          (Basis26.ThirdRow.sourceMap data hnormal) := by
    simp [normalizedRows, hC3map]
  have hfourth :
      data.paperLiveMap (normalizedRows 3) =
        (data.source.fourthSourceLiveMap A hnormal data.hUsup).comp
          (data.fourthCoefficientSourceMap hnormal) := by
    simpa [normalizedRows] using
      data.paperLiveMap_fourth_factorization hnormal
  have hbatch :=
    MainTheorem.Eq30.paperStaticLiveCorrelation_eq_signedBatchDiagonal
      data hnormal B hB F normalizedRows hfirst hsecond hthird hfourth
  unfold MainTheorem.Eq30.paperStaticLiveCorrelation at hbatch
  have hbatch' :
      Probability.avg (fun static =>
        MainTheorem.Eq30.paperFixedStaticLiveAverage
          data F normalizedRows static) =
        MainTheorem.Eq30.signedBatchDiagonal
          data hnormal B F normalizedRows := by
    exact hbatch
  have hbatchAverage :
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
            Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
              Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
                MainTheorem.Eq30.paperFixedStaticLiveAverage
                  data F normalizedRows
                    (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                      gammaBarValues psiValues deltaP deltaQ)))))) =
        Probability.avg (fun static =>
          MainTheorem.Eq30.paperFixedStaticLiveAverage
            data F normalizedRows static) := by
    symm
    exact avg_cleanKStatic_eq_batch_averages
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
      (fun static =>
        MainTheorem.Eq30.paperFixedStaticLiveAverage
          data F normalizedRows static)
  rw [hbatchAverage, hbatch']
  have hcoefficient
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
      MainTheorem.Eq30.paperRoleCoefficientProduct
          data hnormal B F normalizedRows outer gammaBarValues psiValues
            deltaP deltaQ paper =
        MainTheorem.Eq30.paperRoleCoefficientProduct
          data hnormal B F rows outer gammaBarValues psiValues
            deltaP deltaQ paper := by
    calc
      _ = MainTheorem.Eq30.paperRoleCoefficientProduct
          data hnormal B F (data.paperRows hnormal) outer gammaBarValues
            psiValues deltaP deltaQ paper :=
        MainTheorem.Eq30.paperRoleCoefficientProduct_eq_of_rowSpace_eq
          data hnormal B F hBasis normalizedRows
            (fun s => (hnormalizedRows s).symm)
            outer gammaBarValues psiValues deltaP deltaQ paper
      _ = _ :=
        (MainTheorem.Eq30.paperRoleCoefficientProduct_eq_of_rowSpace_eq
          data hnormal B F hBasis rows hrows
            outer gammaBarValues psiValues deltaP deltaQ paper).symm
  refine
    (MainTheorem.Eq30.abs_signedBatchDiagonal_le_paperRoleAbsoluteSum
      data hnormal B hB F normalizedRows hfirst hsecond hthird
        (by simp [normalizedRows])).trans ?_
  simp_rw [hcoefficient]
  exact
    (MainTheorem.Eq30.paperRoleAbsoluteSum_le_postDelta
      data hnormal B hB F rows hrows)

/-- The post-`Delta` role term with the M2 square read at `gammaBarValues`. It differs from
`MainTheorem.Eq30.paperRolePostDeltaTerm` only in the M2 factor, which there is read at `0`; the
two are equal (`paperRoleUniformPostDeltaTerm_eq_postDelta`) since the M2 square does not depend
on `GammaBar` (`paperRoleSecondSquare_gammaBar_independent`). With every factor reading the same
`GammaBar` argument, the term can be moved through the Step-3 pair equivalence. A factor read at
the pre-Step-3 `GammaBar` zero would not correspond to one read at the final `GammaBar` zero,
since the Step-3 change mixes `Gamma` and `GammaBar`. -/
noncomputable def MainTheorem.Eq30.paperRoleUniformPostDeltaTerm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) : ℝ :=
  let source :=
    MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper
  let frequency1 :=
    dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1
  let frequency2 :=
    dualFrequencyAction (Basis26.SecondRow.k2Map data) source.2.1
  let frequency3 :=
    dualFrequencyAction
      (Basis26.ThirdRow.k3Map data) source.2.2.1
  let roleRows := MainTheorem.Eq30.paperRoleRows data hnormal rows
  Real.sqrt (Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
      MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
        gammaBarValues deltaP 0 0 frequency1 0 ^ 2)) *
    Real.sqrt (Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
          gammaBarValues 0 deltaQ 1 frequency2 psiValues ^ 2))) *
    Real.sqrt (Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
        gammaBarValues 0 deltaQ 2 frequency3 0 ^ 2)) *
    Real.sqrt (Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        MainTheorem.Eq30.paperFourthBatchFourierCoeff data hnormal B F outer
          gammaBarValues psiValues 0 deltaQ source.2.2.2 ^ 2)))

/-- The final-coordinate counterpart of `MainTheorem.Eq30.paperRoleUniformPostDeltaTerm`: every
factor, including M2, reads the final `GammaBar` assignment `gammaBarValues`. -/
noncomputable def MainTheorem.Eq30.finalPaperRoleUniformPostDeltaTerm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) : ℝ :=
  let source :=
    MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper
  let frequency1 :=
    dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1
  let frequency2 :=
    dualFrequencyAction (Basis26.SecondRow.k2Map data) source.2.1
  let frequency3 :=
    dualFrequencyAction
      (Basis26.ThirdRow.k3Map data) source.2.2.1
  let roleRows := MainTheorem.Eq30.paperRoleRows data hnormal rows
  Real.sqrt (Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
        gammaBarValues deltaP 0 0 frequency1 0 ^ 2)) *
    Real.sqrt (Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
        MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
          gammaBarValues 0 deltaQ 1 frequency2 psiValues ^ 2))) *
    Real.sqrt (Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
        gammaBarValues 0 deltaQ 2 frequency3 0 ^ 2)) *
    Real.sqrt (Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
        MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff data hnormal B F outer
          gammaBarValues psiValues 0 deltaQ source.2.2.2 ^ 2)))

/-- Reading the M2 square at `gammaBarValues` rather than at `0` does not change the term, by
`paperRoleSecondSquare_gammaBar_independent`. -/
theorem MainTheorem.Eq30.paperRoleUniformPostDeltaTerm_eq_postDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    MainTheorem.Eq30.paperRoleUniformPostDeltaTerm data hnormal B F rows
        outer gammaBarValues paper =
      MainTheorem.Eq30.paperRolePostDeltaTerm data hnormal B F rows
        outer gammaBarValues paper := by
  unfold MainTheorem.Eq30.paperRoleUniformPostDeltaTerm
    MainTheorem.Eq30.paperRolePostDeltaTerm
  dsimp only
  rw [MainTheorem.Eq30.paperRoleSecondSquare_gammaBar_independent
    data hnormal B hB F rows hrows outer gammaBarValues 0
    (dualFrequencyAction (Basis26.SecondRow.k2Map data)
      (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper).2.1)]

/-- The final-coordinate uniform post-`Delta` term at the transported pair
`(data.semanticOuterGammaBarEquivFinal V) (outer, gammaBarValues)` equals the pre-Step-3 term at
`(outer, gammaBarValues)`. Every factor reads the same `GammaBar` argument, and the `Psi7b` and
private-`Delta` batches are the same in both coordinate systems (`FinalStaticPsi = StaticPsi`,
`FinalStaticDelta = StaticDelta`). -/
theorem MainTheorem.Eq30.finalPaperRoleUniformPostDeltaTerm_equiv_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    MainTheorem.Eq30.finalPaperRoleUniformPostDeltaTerm data hnormal B F rows
        ((data.semanticOuterGammaBarEquivFinal V) (outer, gammaBarValues)).1
        ((data.semanticOuterGammaBarEquivFinal V) (outer, gammaBarValues)).2
        paper =
      MainTheorem.Eq30.paperRoleUniformPostDeltaTerm data hnormal B F rows
        outer gammaBarValues paper := by
  unfold MainTheorem.Eq30.finalPaperRoleUniformPostDeltaTerm
    MainTheorem.Eq30.paperRoleUniformPostDeltaTerm
  dsimp only
  simp only [MainTheorem.Eq30.finalPaperBatchFourierCoeff_equiv_eq,
    MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff_equiv_eq]

/-- The outer and `GammaBar` average of the summed uniform post-`Delta` term is the same in final
and in pre-Step-3 coordinates. The proof reindexes by the Step-3 pair equivalence
(`avg_avg_finalOuterGammaBar_eq_avg_avg_semantic`) and applies
`finalPaperRoleUniformPostDeltaTerm_equiv_eq` pointwise. -/
theorem MainTheorem.Eq30.avg_avg_sum_finalPaperRoleUniformPostDeltaTerm_eq_old
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ paper : Eq29.PaperFrequency.Product V
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count,
            MainTheorem.Eq30.finalPaperRoleUniformPostDeltaTerm
              data hnormal B F rows outer gammaBarValues paper)) =
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.StaticGammaBar data V =>
          ∑ paper : Eq29.PaperFrequency.Product V
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count,
            MainTheorem.Eq30.paperRoleUniformPostDeltaTerm
              data hnormal B F rows outer gammaBarValues paper)) := by
  classical
  rw [MainTheorem.Eq30.avg_avg_finalOuterGammaBar_eq_avg_avg_semantic data
    (fun (outer : MainTheorem.Eq30.FinalStaticOuter data V)
        (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V) =>
      ∑ paper : Eq29.PaperFrequency.Product V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count,
        MainTheorem.Eq30.finalPaperRoleUniformPostDeltaTerm
          data hnormal B F rows outer gammaBarValues paper)]
  apply congrArg Probability.avg
  funext outer
  apply congrArg Probability.avg
  funext gammaBarValues
  exact Finset.sum_congr rfl fun paper _ =>
    MainTheorem.Eq30.finalPaperRoleUniformPostDeltaTerm_equiv_eq
      data hnormal B F rows outer gammaBarValues paper

/-- The final-coordinate counterpart of `MainTheorem.Eq30.paperRolePostDeltaTerm`: the M2 square
is read at the final `GammaBar` zero and every other factor at `gammaBarValues`. It differs from
`finalPaperRoleClearedPostDeltaTerm` only in the M4 factor. -/
noncomputable def MainTheorem.Eq30.finalPaperRolePostDeltaTerm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) : ℝ :=
  let source :=
    MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper
  let frequency1 :=
    dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1
  let frequency2 :=
    dualFrequencyAction (Basis26.SecondRow.k2Map data) source.2.1
  let frequency3 :=
    dualFrequencyAction
      (Basis26.ThirdRow.k3Map data) source.2.2.1
  let roleRows := MainTheorem.Eq30.paperRoleRows data hnormal rows
  Real.sqrt (Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
        gammaBarValues deltaP 0 0 frequency1 0 ^ 2)) *
    Real.sqrt (Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
        MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
          0 0 deltaQ 1 frequency2 psiValues ^ 2))) *
    Real.sqrt (Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F roleRows outer
        gammaBarValues 0 deltaQ 2 frequency3 0 ^ 2)) *
    Real.sqrt (Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
        MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff data hnormal B F outer
          gammaBarValues psiValues 0 deltaQ source.2.2.2 ^ 2)))

/-- The M2 part of the final clearing: `finalPaperRoleUniformPostDeltaTerm` equals
`finalPaperRolePostDeltaTerm`, i.e. reading the M2 square at the final `GammaBar` assignment
rather than at zero changes nothing. In pre-Step-3 coordinates this follows from
`secondRow_gammaBar_eq_zero`; after Step 3 re-splits the pure-left pair `(Gamma, GammaBar)`, it
needs that the M2 square does not depend on the whole pair, which is
`MainTheorem.Eq30.finalPaperRoleSecondSquare_gammaBar_independent` (combining the `GammaBar`
half with the `Gamma` half `Basis26.Source.secondRow_gamma_eq_zero`). -/
theorem MainTheorem.Eq30.finalPaperRoleUniformPostDeltaTerm_eq_postDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    MainTheorem.Eq30.finalPaperRoleUniformPostDeltaTerm data hnormal B F rows
        outer gammaBarValues paper =
      MainTheorem.Eq30.finalPaperRolePostDeltaTerm data hnormal B F rows
        outer gammaBarValues paper := by
  unfold MainTheorem.Eq30.finalPaperRoleUniformPostDeltaTerm
    MainTheorem.Eq30.finalPaperRolePostDeltaTerm
  dsimp only
  rw [MainTheorem.Eq30.finalPaperRoleSecondSquare_gammaBar_independent
    data hnormal B hB F rows hrows outer gammaBarValues 0
    (dualFrequencyAction (Basis26.SecondRow.k2Map data)
      (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper).2.1)]

/-- The M4 part of the final clearing, for one role: `finalPaperRolePostDeltaTerm` equals
`finalPaperRoleClearedPostDeltaTerm`. Footnote 4 of §7 drops `u_{Γ̄}` from `λ₄` once the
`z_{Ψ₇b}` expectation has been taken; after Step 3 this needs that the averaged M4 square does
not depend on the whole pure-left pair `(Gamma, GammaBar)`, which is
`MainTheorem.Eq30.avg_qDelta_avg_psi_finalPaperFourthBatchFourierCoeff_sq_finalGammaBar_independent`.
-/
theorem MainTheorem.Eq30.finalPaperRolePostDeltaTerm_eq_finalClearedPostDeltaTerm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    MainTheorem.Eq30.finalPaperRolePostDeltaTerm
        data hnormal B F rows outer gammaBarValues paper =
      MainTheorem.Eq30.finalPaperRoleClearedPostDeltaTerm
        data hnormal B F rows outer gammaBarValues paper := by
  unfold MainTheorem.Eq30.finalPaperRolePostDeltaTerm
    MainTheorem.Eq30.finalPaperRoleClearedPostDeltaTerm
  dsimp only
  rw [MainTheorem.Eq30.avg_qDelta_avg_psi_finalPaperFourthBatchFourierCoeff_sq_finalGammaBar_independent
    data hnormal B hB F outer gammaBarValues 0
    (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper).2.2.2]

/-- The M4 clearing in final coordinates, between the private-`Delta` and `GammaBar` steps of
equation (30): the averaged sum of `finalPaperRolePostDeltaTerm` is at most that of
`finalPaperRoleClearedPostDeltaTerm`. It holds with equality, rolewise, by
`finalPaperRolePostDeltaTerm_eq_finalClearedPostDeltaTerm`. -/
theorem MainTheorem.Eq30.avg_finalPostDelta_le_finalClearedPostDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ paper : Eq29.PaperFrequency.Product V
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count,
            MainTheorem.Eq30.finalPaperRolePostDeltaTerm
              data hnormal B F rows outer gammaBarValues paper)) ≤
      Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ paper : Eq29.PaperFrequency.Product V
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count,
            MainTheorem.Eq30.finalPaperRoleClearedPostDeltaTerm
              data hnormal B F rows outer gammaBarValues paper)) := by
  refine le_of_eq ?_
  apply congrArg Probability.avg
  funext outer
  apply congrArg Probability.avg
  funext gammaBarValues
  exact Finset.sum_congr rfl fun paper _ =>
    MainTheorem.Eq30.finalPaperRolePostDeltaTerm_eq_finalClearedPostDeltaTerm
      data hnormal B hB F rows outer gammaBarValues paper

/-- The averaged sum of `finalPaperRoleUniformPostDeltaTerm` is at most that of
`finalPaperRoleClearedPostDeltaTerm`; it combines the rolewise M2 and M4 equalities in final
coordinates. -/
theorem MainTheorem.Eq30.avg_finalUniformPostDelta_le_finalClearedPostDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace) :
    Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ paper : Eq29.PaperFrequency.Product V
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count,
            MainTheorem.Eq30.finalPaperRoleUniformPostDeltaTerm
              data hnormal B F rows outer gammaBarValues paper)) ≤
      Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ paper : Eq29.PaperFrequency.Product V
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count,
            MainTheorem.Eq30.finalPaperRoleClearedPostDeltaTerm
              data hnormal B F rows outer gammaBarValues paper)) := by
  refine le_trans (le_of_eq ?_)
    (MainTheorem.Eq30.avg_finalPostDelta_le_finalClearedPostDelta
      data hnormal B hB F rows)
  apply congrArg Probability.avg
  funext outer
  apply congrArg Probability.avg
  funext gammaBarValues
  exact Finset.sum_congr rfl fun paper _ =>
    MainTheorem.Eq30.finalPaperRoleUniformPostDeltaTerm_eq_postDelta
      data hnormal B hB F rows hrows outer gammaBarValues paper

/-- Equation (30) in final coordinates up to the M4 clearing: `|finalCleanCoefficientAggregate|` is
at most the outer and `GammaBar` average of the summed `finalPaperRoleClearedPostDeltaTerm`.

The proof moves the pre-Step-3 bound to final coordinates rather than repeating it:

* `cleanCoefficientAggregate_eq_final` identifies the two aggregates, which are two batch
  decompositions of the same average over all static assignments;
* `abs_cleanCoefficientAggregate_le_paperRolePostDelta` gives the pre-Step-3 bound by the
  uncleared post-`Delta` mass;
* `paperRoleUniformPostDeltaTerm_eq_postDelta` reads the M2 factor at the common `GammaBar`
  argument, and `avg_avg_sum_finalPaperRoleUniformPostDeltaTerm_eq_old` moves the result through
  the Step-3 pair equivalence `data.semanticOuterGammaBarEquivFinal`;
* `avg_finalUniformPostDelta_le_finalClearedPostDelta` performs the clearing in final
  coordinates, where it cannot be obtained by the same substitution.

The subsequent `GammaBar` Cauchy–Schwarz step
(`avg_finalPaperRoleClearedPostDeltaTerm_le_separatedGamma`) duplicates `GammaBar` and is
therefore taken in final coordinates only. -/
theorem MainTheorem.Eq30.abs_finalCleanCoefficientAggregate_le_finalClearedPostDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace) :
    |MainTheorem.Eq30.finalCleanCoefficientAggregate data hnormal B F| ≤
      Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ paper : Eq29.PaperFrequency.Product V
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count,
            MainTheorem.Eq30.finalPaperRoleClearedPostDeltaTerm
              data hnormal B F rows outer gammaBarValues paper)) := by
  classical
  rw [← MainTheorem.Eq30.cleanCoefficientAggregate_eq_final data hnormal B F]
  refine le_trans ?_
    (MainTheorem.Eq30.avg_finalUniformPostDelta_le_finalClearedPostDelta
      data hnormal B hB F rows hrows)
  rw [MainTheorem.Eq30.avg_avg_sum_finalPaperRoleUniformPostDeltaTerm_eq_old
    data hnormal B F rows]
  refine le_trans
    (MainTheorem.Eq30.abs_cleanCoefficientAggregate_le_paperRolePostDelta
      data hnormal B hB F hBasis rows hrows) (le_of_eq ?_)
  apply congrArg Probability.avg
  funext outer
  apply congrArg Probability.avg
  funext gammaBarValues
  exact (Finset.sum_congr rfl fun paper _ =>
    MainTheorem.Eq30.paperRoleUniformPostDeltaTerm_eq_postDelta
      data hnormal B hB F rows hrows outer gammaBarValues paper).symm

/-- Equation (30) for the form-(18) diagonal, with the `GammaBar` Cauchy–Schwarz step taken after
the Step-3 basis change: for orthogonal `B`, basis-invariant `F` and rows with the row spaces of
`data.paperRows hnormal`, `|form18ThreeStaticFrequencyDiagonal|` is at most
`√finalFirstThirdBatchMass * √finalFourthSecondBatchMass`. -/
theorem MainTheorem.Eq30.form18FrequencyDiagonal_abs_le_finalBatchMasses
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace) :
    |MainTheorem.Eq30.form18ThreeStaticFrequencyDiagonal
        data hnormal B F| ≤
      Real.sqrt (MainTheorem.Eq30.finalFirstThirdBatchMass
          data hnormal B F rows) *
        Real.sqrt (MainTheorem.Eq30.finalFourthSecondBatchMass
          data hnormal B F rows) := by
  classical
  rw [MainTheorem.Eq30.form18ThreeStaticFrequencyDiagonal_eq_finalCleanCoefficientAggregate
    data hnormal B hB F]
  calc
    _ ≤ Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          ∑ paper : Eq29.PaperFrequency.Product V
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count,
            MainTheorem.Eq30.finalPaperRoleClearedPostDeltaTerm
              data hnormal B F rows outer gammaBarValues paper)) :=
      MainTheorem.Eq30.abs_finalCleanCoefficientAggregate_le_finalClearedPostDelta
        data hnormal B hB F hBasis rows hrows
    _ ≤ Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        ∑ paper : Eq29.PaperFrequency.Product V
            data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count,
          MainTheorem.Eq30.finalPaperRoleSeparatedGammaTerm
            data hnormal B F rows outer paper) :=
      MainTheorem.Eq30.avg_avg_sum_finalPaperRoleClearedPostDeltaTerm_le_separated
        data hnormal B F rows
    _ ≤ _ :=
      MainTheorem.Eq30.avg_sum_finalPaperRoleSeparatedGammaTerm_le_batchMasses
        data hnormal B F rows

/-- Equation (30) in final coordinates for the static/live correlation: under the hypotheses of
`form18FrequencyDiagonal_abs_le_finalBatchMasses`, `|paperStaticLiveCorrelation data F rows|` is
at most `√finalFirstThirdBatchMass * √finalFourthSecondBatchMass`. -/
theorem MainTheorem.Eq30.paperStaticLiveCorrelation_abs_le_finalBatchMasses
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace) :
    |MainTheorem.Eq30.paperStaticLiveCorrelation data F rows| ≤
      Real.sqrt (MainTheorem.Eq30.finalFirstThirdBatchMass
          data hnormal B F rows) *
        Real.sqrt (MainTheorem.Eq30.finalFourthSecondBatchMass
          data hnormal B F rows) := by
  have hcorrelation :
      MainTheorem.Eq30.paperStaticLiveCorrelation data F rows =
        MainTheorem.Eq30.basis26Correlation data hnormal F := by
    calc
      MainTheorem.Eq30.paperStaticLiveCorrelation data F rows =
          MainTheorem.Boundary.commonAmbientCorrelation F idx rows :=
        (MainTheorem.Eq30.commonAmbientCorrelation_eq_avg_paperSplit
          data F rows).symm
      _ = MainTheorem.Boundary.commonAmbientCorrelation
          F idx (data.paperRows hnormal) :=
        MainTheorem.Boundary.commonAmbientCorrelation_eq_of_pointwise_rowSpace_eq
          hBasis idx rows (data.paperRows hnormal) (fun s => (hrows s).symm)
      _ = MainTheorem.Eq30.basis26Correlation data hnormal F := rfl
  rw [hcorrelation]
  rw [MainTheorem.Eq30.basis26Correlation_eq_cleanStaticFrequencyDiagonal
    data hnormal B hB F]
  rw [MainTheorem.Eq30.cleanStaticFrequencyDiagonal_eq_threeStatic]
  rw [MainTheorem.Eq30.cleanThreeStaticFrequencyDiagonal_eq_form18]
  exact MainTheorem.Eq30.form18FrequencyDiagonal_abs_le_finalBatchMasses
    data hnormal B hB F hBasis rows hrows

end Grassmann.Pseudorandom
