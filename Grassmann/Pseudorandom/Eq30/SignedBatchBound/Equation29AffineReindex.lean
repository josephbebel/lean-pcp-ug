import Grassmann.Pseudorandom.Eq30.SignedBatchBound.FourthRowK4SourceRestricted

/-!
# The equation-(29) affine reindexing and the first absolute value

For equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). The absolute value of the signed batch diagonal
`MainTheorem.Eq30.signedBatchDiagonal` is bounded by the role-wise absolute sum: after the
equation-(29) affine reindexing, the paper's first absolute value is taken, with the sum over
the fourth static frequency folded into the K4 partial coefficient before the absolute value.
Here a *role* is one of the eleven frequency blocks `W, Y, Z, B, P, T, Q, N, S, D, X` of (29),
and the five static *batches* are the remaining outer coordinates together with the four groups
of static coordinates averaged in the Cauchy–Schwarz steps of (30): `GammaBar` (`u_{Γ̄}`),
`Psi7b` (`z_{Ψ₇b}`) and the two private `Δ_{[2:m]}` batches.

## Main results

* `MainTheorem.Eq30.abs_signedBatchDiagonal_le_paperRoleAbsoluteSum`: the bound by the sum of
  `|paperRoleCoefficientProduct|`.
* `MainTheorem.Eq30.paperRoleSecondSquare_gammaBar_independent`: the `M₂` square in a role block
  does not depend on `GammaBar`.
* `MainTheorem.Eq30.abs_signedBatchDiagonal_le_translatedRoleAbsoluteMass`: the first triangle
  inequality with the translated sources and the fourth-static sum kept.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The first absolute value after the equation-(29) affine reindexing. If the live maps of the
first three rows are the cleared maps K1, K2, K3 composed with their source maps and the fourth
row is the paper's fourth row, then `|signedBatchDiagonal|` is at most the average over the five
static batches of `∑ paper, |paperRoleCoefficientProduct … paper|`. The proof applies the
triangle inequality to the five batch averages and the role sum, and then
`MainTheorem.Eq30.signedPaperFrequencyAmplitude_eq_paperRoleCoefficientProductAtStatic` inside
each absolute value, which folds the fourth-static frequency into the K4 coefficient. -/
theorem MainTheorem.Eq30.abs_signedBatchDiagonal_le_paperRoleAbsoluteSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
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
    (hfourth : rows 3 = data.paperRows hnormal 3) :
    |MainTheorem.Eq30.signedBatchDiagonal data hnormal B F rows| ≤
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
            Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
              Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
                ∑ paper : Eq29.PaperFrequency.Product V
                    data.source.sharedA2.n1 data.source.sharedA2.n2
                    data.source.sharedA2.n3 data.source.sharedA2.n4
                    data.source.sharedA2.n5 data.source.sharedA2.n6
                    data.source.a7Rank data.source.a7ComplementCount
                    data.source.delta1Count,
                  |MainTheorem.Eq30.paperRoleCoefficientProduct
                    data hnormal B F rows outer gammaBarValues psiValues
                    deltaP deltaQ paper|))))) := by
  /- Why the fourth-static sum folds into the K4 coefficient
  (`MainTheorem.Eq30.signedPaperFrequencyAmplitude_eq_paperRoleCoefficientProductAtStatic`).

  Fix a batch assignment `static` and an eleven-role frequency `paper`, and write
  `k = Eq29.PaperFrequency.kSourceFourOfProduct paper`,
  `Δ_s(k4, fs) = dualFrequencyAction (Eq29.residualShift_s …
      (data.source.fourthResidualAfterThirdShear A hnormal data.hUsup))
      (Sum.elim k4 fs)`
  (`MainTheorem.Eq30.translatedSource`, `Eq29.fullFourthResidualTranslation`),
  and `c_s` for the four restricted partial coefficients of
  `MainTheorem.Eq30.normalizedCoefficientProduct`. The two sides are

    LHS(static, paper)
      = ∑_{fs} c₁(k₁+Δ₁(k4,fs)) c₂(k₂+Δ₂(k4,fs)) c₃(k₃+Δ₃(k4,fs))
                 · c₄^{K4⊕Static}(Sum.elim k4 fs)

    RHS(static, paper)
      = c₁(k₁+Δ₁(k4,0)) c₂(k₂+Δ₂(k4,0)) c₃(k₃+Δ₃(k4,0)) · c₄^{K4}(k4)

  Fourth factor: `c₄^{K4}(k4) = ∑_{fs} c₄^{K4⊕Static}(Sum.elim k4 fs)` is
  `MainTheorem.Eq30.sum_fourthStatic_fourierCoeff_restrictedPaperRowFactor`
  (finite Fourier inversion at the zero static source, via `sum_fourierCoeff_sumElim_right`).

  First three factors: `Δ_s(k4, fs) = Δ_s(k4, 0)`, because `fourthResidualAfterThirdShear`
  vanishes on the `Static` summand of `Basis26.FourthRow.CoefficientSplitIndex`
  (`MainTheorem.Eq30.translatedSource_first_static_irrel` and its second and third analogues,
  from `Basis26.Source.fourthResidualAfterThirdShear_static_eq_zero`). On the `Static` summand
  the residual `Basis26.Source.fourthSigmaMap = fourthSourceLiveMap - fourthCleanSourceMap`
  equals the live map, since `fourthCleanSourceMap` vanishes there, and the live map vanishes
  there too: the paper puts `z_{Ψ7b}` and `A₉`–`A₁₃` in `J₄`, whose generators involve only
  `q_{Δ[2:m]}`, `p_{Ω₁∪Ω₂}`, `q_{Ω₁∪Ω₂}`, `u_Γ`, `v`, `w`, none of them a clean `K` variable.
  Accordingly equation (29) writes `λ̂₄(V₄)` with the eight `K₄` blocks only.

  Order of the steps: moving `∑_{fs}` out through an absolute value would give `∑_{fs} |c₄|`,
  while the bound needs `|∑_{fs} c₄|`. So the fold is applied inside each absolute value, after
  the triangle inequalities over the five batches and the role sum. -/
  classical
  unfold MainTheorem.Eq30.signedBatchDiagonal
  refine (Probability.abs_avg_le_avg_abs _).trans (Probability.avg_le_avg fun outer => ?_)
  refine (Probability.abs_avg_le_avg_abs _).trans
    (Probability.avg_le_avg fun gammaBarValues => ?_)
  refine (Probability.abs_avg_le_avg_abs _).trans
    (Probability.avg_le_avg fun psiValues => ?_)
  refine (Probability.abs_avg_le_avg_abs _).trans
    (Probability.avg_le_avg fun deltaP => ?_)
  refine (Probability.abs_avg_le_avg_abs _).trans
    (Probability.avg_le_avg fun deltaQ => ?_)
  refine (Finset.abs_sum_le_sum_abs (G := ℝ) _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun paper _ => congrArg abs ?_)
  exact
    MainTheorem.Eq30.signedPaperFrequencyAmplitude_eq_paperRoleCoefficientProductAtStatic
      data hnormal B hB F rows
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
        psiValues deltaP deltaQ)
      hfirst hsecond hthird hfourth paper


/-- In a paper role block with the `P`-side private `Δ_{[2:m]}` batch `deltaP` set to `0`, the
average over `deltaQ` and `psiValues` of the squared `M₂` batch Fourier coefficient takes the
same value for any two `GammaBar` assignments. Hence, of the `M₂` and `M₄` squares, only the `M₄`
square depends on `GammaBar` in the paper's `GammaBar` step. -/
theorem MainTheorem.Eq30.paperRoleSecondSquare_gammaBar_independent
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
    (gammaBarValues gammaBarValues' :
      MainTheorem.Eq30.StaticGammaBar data V)
    (frequency : data.source.simultaneousLiveIndex → V) :
    Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        MainTheorem.Eq30.paperBatchFourierCoeff data B F
          (MainTheorem.Eq30.paperRoleRows data hnormal rows) outer
          gammaBarValues 0 deltaQ 1 frequency psiValues ^ 2)) =
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          MainTheorem.Eq30.paperBatchFourierCoeff data B F
            (MainTheorem.Eq30.paperRoleRows data hnormal rows) outer
            gammaBarValues' 0 deltaQ 1 frequency psiValues ^ 2)) := by
  let roleRows := MainTheorem.Eq30.paperRoleRows data hnormal rows
  have hroleRows (s : Fin 4) :
      (data.paperRows hnormal s).rowSpace = (roleRows s).rowSpace := by
    fin_cases s <;> simp [roleRows, MainTheorem.Eq30.paperRoleRows, hrows]
  apply congrArg Probability.avg
  funext deltaQ
  apply congrArg Probability.avg
  funext psiValues
  apply congrArg (fun value : ℝ => value ^ 2)
  unfold MainTheorem.Eq30.paperBatchFourierCoeff
  change MainTheorem.Eq30.paperSplitRowFourierCoeff data B F roleRows 1
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
        gammaBarValues psiValues 0 deltaQ) frequency =
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F roleRows 1
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
        gammaBarValues' psiValues 0 deltaQ) frequency
  rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    data B hB F]
  rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    data B hB F]
  unfold MainTheorem.Eq30.paperRowSourceFiber
  exact MainTheorem.Eq30.secondRowFiber_gammaBar_independent
    data hnormal B F roleRows hroleRows outer gammaBarValues gammaBarValues'
    psiValues 0 deltaQ
    (MainTheorem.Eq30.paperRowSourceLiveFrequency data roleRows 1)
    frequency

/-- The mass after the paper's first absolute value, following the equation-(29) reindexing: the
average over the five static batches of `∑ paper, |∑ fourthStatic, translatedRoleCoefficientProduct
… paper fourthStatic|`. The sum over the fourth static frequency stays inside the absolute
value. -/
noncomputable def MainTheorem.Eq30.translatedRoleAbsoluteMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    ℝ := by
  classical
  letI : Fintype
      (Basis26.FourthRow.StaticIndex data.source.sharedA2
        data.source.finePartition → V) :=
    Fintype.ofFinite _
  exact Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            ∑ paper : Eq29.PaperFrequency.Product V
                data.source.sharedA2.n1 data.source.sharedA2.n2
                data.source.sharedA2.n3 data.source.sharedA2.n4
                data.source.sharedA2.n5 data.source.sharedA2.n6
                data.source.a7Rank data.source.a7ComplementCount
                data.source.delta1Count,
              |∑ fourthStatic,
                MainTheorem.Eq30.translatedRoleCoefficientProduct
                  data hnormal B F rows
                    (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                      gammaBarValues psiValues deltaP deltaQ)
                    paper fourthStatic|)))))

/-- The first triangle inequality in equation (30): the absolute value of the five-batch average
of `translatedRoleCoefficientSum` is at most `translatedRoleAbsoluteMass`. -/
theorem MainTheorem.Eq30.abs_avg_translatedRoleCoefficientSum_le_absoluteMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    |Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
      Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              MainTheorem.Eq30.translatedRoleCoefficientSum
                data hnormal B F rows
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                    gammaBarValues psiValues deltaP deltaQ))))))| ≤
      MainTheorem.Eq30.translatedRoleAbsoluteMass
        data hnormal B F rows := by
  classical
  let : Fintype
      (Basis26.FourthRow.StaticIndex data.source.sharedA2
        data.source.finePartition → V) :=
    Fintype.ofFinite _
  unfold MainTheorem.Eq30.translatedRoleAbsoluteMass
  refine (Probability.abs_avg_le_avg_abs _).trans
    (Probability.avg_le_avg fun outer => ?_)
  refine (Probability.abs_avg_le_avg_abs _).trans
    (Probability.avg_le_avg fun gammaBarValues => ?_)
  refine (Probability.abs_avg_le_avg_abs _).trans
    (Probability.avg_le_avg fun psiValues => ?_)
  refine (Probability.abs_avg_le_avg_abs _).trans
    (Probability.avg_le_avg fun deltaP => ?_)
  refine (Probability.abs_avg_le_avg_abs _).trans
    (Probability.avg_le_avg fun deltaQ => ?_)
  unfold MainTheorem.Eq30.translatedRoleCoefficientSum
  rw [Finset.sum_comm]
  let amplitude := fun
      paper : Eq29.PaperFrequency.Product V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count =>
    ∑ fourthStatic,
      MainTheorem.Eq30.translatedRoleCoefficientProduct
        data hnormal B F rows
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues psiValues deltaP deltaQ)
          paper fourthStatic
  calc
    _ = |∑ paper, amplitude paper| := by
      apply congrArg abs
      apply Finset.sum_congr rfl
      intro paper _
      unfold amplitude
      apply Finset.sum_congr
      · ext fourthStatic
        simp
      · intro fourthStatic _
        rfl
    _ ≤ ∑ paper, |amplitude paper| := by
      simpa using
        (Finset.abs_sum_le_sum_abs (G := ℝ) amplitude Finset.univ)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro paper _
      rfl

/-! `MainTheorem.Eq30.translatedRoleAbsoluteMass` is the form-(18) mass before the Cauchy–Schwarz
steps, with the translated sources kept. The next theorem bounds the signed form-(18) diagonal by
it without replacing the translated sources by `paperRoleCoefficientProduct`; that replacement is
made in `MainTheorem.Eq30.abs_signedBatchDiagonal_le_paperRoleAbsoluteSum`. -/

/-- If the live maps of the four rows are the equation-(29) maps (K1, K2, K3 composed with their
source maps, and `fourthSourceLiveMap` composed with `fourthCoefficientSourceMap`), then the
absolute value of the signed form-(18) diagonal is at most `translatedRoleAbsoluteMass`, with all
residual translations and the fourth-static sum still present. -/
theorem MainTheorem.Eq30.abs_signedBatchDiagonal_le_translatedRoleAbsoluteMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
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
    (hfourth : data.paperLiveMap (rows 3) =
      (data.source.fourthSourceLiveMap A hnormal data.hUsup).comp
        (data.fourthCoefficientSourceMap hnormal)) :
    |MainTheorem.Eq30.signedBatchDiagonal data hnormal B F rows| ≤
      MainTheorem.Eq30.translatedRoleAbsoluteMass data hnormal B F rows := by
  classical
  have hstatic :
      MainTheorem.Eq30.paperStaticLiveCorrelation data F rows =
        Probability.avg (fun static :
            HVertex (data.source.simultaneousStaticIndex A) V =>
          MainTheorem.Eq30.translatedRoleCoefficientSum
            data hnormal B F rows static) := by
    unfold MainTheorem.Eq30.paperStaticLiveCorrelation
    apply congrArg Probability.avg
    funext static
    exact MainTheorem.Eq30.paperFixedStaticLiveAverage_eq_translatedRoleSum
      data hnormal B hB F rows static hfirst hsecond hthird hfourth
  have hbatch :
      MainTheorem.Eq30.paperStaticLiveCorrelation data F rows =
        Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
          Probability.avg (fun gammaBarValues :
              MainTheorem.Eq30.StaticGammaBar data V =>
            Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
              Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
                Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
                  MainTheorem.Eq30.translatedRoleCoefficientSum data hnormal B F
                    rows
                    (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                      gammaBarValues psiValues deltaP deltaQ)))))) := by
    rw [hstatic]
    exact avg_cleanKStatic_eq_batch_averages
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      data.source.deltaTailCount data.source.omega1Count
      data.source.omega2Count
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
      (fun static =>
        MainTheorem.Eq30.translatedRoleCoefficientSum
          data hnormal B F rows static)
  calc
    |MainTheorem.Eq30.signedBatchDiagonal data hnormal B F rows| =
        |MainTheorem.Eq30.paperStaticLiveCorrelation data F rows| := by
          rw [MainTheorem.Eq30.paperStaticLiveCorrelation_eq_signedBatchDiagonal
            data hnormal B hB F rows hfirst hsecond hthird hfourth]
    _ = |Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
          Probability.avg (fun gammaBarValues :
              MainTheorem.Eq30.StaticGammaBar data V =>
            Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
              Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
                Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
                  MainTheorem.Eq30.translatedRoleCoefficientSum data hnormal B F
                    rows
                    (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                      gammaBarValues psiValues deltaP deltaQ))))))| := by
          rw [hbatch]
    _ ≤ MainTheorem.Eq30.translatedRoleAbsoluteMass data hnormal B F rows :=
      MainTheorem.Eq30.abs_avg_translatedRoleCoefficientSum_le_absoluteMass
        data hnormal B F rows


end Grassmann.Pseudorandom
