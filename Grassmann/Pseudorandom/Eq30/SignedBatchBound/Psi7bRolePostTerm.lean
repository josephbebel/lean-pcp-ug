import Grassmann.Pseudorandom.Eq30.SignedBatchBound.SignedFiveBatchAggregate

/-!
# One role block after the `Psi7b` and private-`Delta` Cauchy–Schwarz steps

For equation (30) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), in the proof of Lemma 7.2. A *batch* is a group of static coordinates
averaged in one Cauchy–Schwarz step of (30): here the `Psi7b` batch `z_{Ψ₇b}` (the pivots of the
Step-2 family `A₇b` of §5.5), the two private `Delta` batches (the `p` and `q` copies of the
`Δ₂ ∪ … ∪ Δ_m` coordinates of Lemma A.3), and the `GammaBar` batch `u_{Γ̄}`. One equation-(29)
role block (a product of four batch Fourier coefficients of `M₁, …, M₄`, at one of the eleven
frequency blocks `W, …, X` of (29)) is bounded first by Cauchy–Schwarz over the `Psi7b` batch
(`MainTheorem.Eq30.avg_abs_paperRoleCoefficientProduct_le_postPsi`), and then by Cauchy–Schwarz
over the two private `Delta` batches
(`MainTheorem.Eq30.avg_paperRolePostPsiTerm_le_postDelta`), which gives the product of the four
square roots of square expectations displayed in equation (30).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- One equation-(29) role block after the Cauchy–Schwarz step over `Psi7b`:
`|c₁| · √(E_ψ c₂²) · |c₃| · √(E_ψ c₄²)`, where `c₁, c₂, c₃` are the batch Fourier coefficients of
`M₁`, `M₂`, `M₃` at the live frequencies of the translated role source (`M₁` and `M₃` taken at
`ψ = 0`) and `c₄` is the `M₄` batch coefficient. -/
noncomputable def MainTheorem.Eq30.paperRolePostPsiTerm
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
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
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
  |MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
      gammaBarValues deltaP deltaQ 0 frequency1 0| *
      Real.sqrt (Probability.avg (fun psiValues =>
        MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
          gammaBarValues deltaP deltaQ 1 frequency2 psiValues ^ 2)) *
    |MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
      gammaBarValues deltaP deltaQ 2 frequency3 0| *
      Real.sqrt (Probability.avg (fun psiValues =>
        MainTheorem.Eq30.paperFourthBatchFourierCoeff data hnormal B F outer
          gammaBarValues psiValues deltaP deltaQ source.2.2.2 ^ 2))

/-- The Cauchy–Schwarz step over `Psi7b` for one role block: the `ψ`-average of
`|paperRoleCoefficientProduct|` is at most `paperRolePostPsiTerm`. The `M₁` and `M₃` coefficients
do not depend on `ψ` (`MainTheorem.Eq30.paperSplitRowFourierCoeff_psi_independent`), so
Cauchy–Schwarz is applied to the `M₂` and `M₄` factors. -/
theorem MainTheorem.Eq30.avg_abs_paperRoleCoefficientProduct_le_postPsi
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      |MainTheorem.Eq30.paperRoleCoefficientProduct data hnormal B F rows
        outer gammaBarValues psiValues deltaP deltaQ paper|) ≤
      MainTheorem.Eq30.paperRolePostPsiTerm data hnormal B F rows outer
        gammaBarValues deltaP deltaQ paper := by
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
  let fourth := fun psiValues =>
    MainTheorem.Eq30.paperFourthBatchFourierCoeff data hnormal B F outer
      gammaBarValues psiValues deltaP deltaQ source.2.2.2
  have hroleRows (s : Fin 4) :
      (data.paperRows hnormal s).rowSpace = (roleRows s).rowSpace := by
    fin_cases s <;> simp [roleRows, MainTheorem.Eq30.paperRoleRows, hrows]
  have hfirst (psiValues : MainTheorem.Eq30.StaticPsi data V) :
      MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
          gammaBarValues deltaP deltaQ 0 frequency1 psiValues =
        MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
          gammaBarValues deltaP deltaQ 0 frequency1 0 := by
    exact MainTheorem.Eq30.paperSplitRowFourierCoeff_psi_independent
      data hnormal B hB F roleRows hroleRows 0 (Or.inl rfl) outer
      gammaBarValues psiValues 0 deltaP deltaQ frequency1
  have hthird (psiValues : MainTheorem.Eq30.StaticPsi data V) :
      MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
          gammaBarValues deltaP deltaQ 2 frequency3 psiValues =
        MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
          gammaBarValues deltaP deltaQ 2 frequency3 0 := by
    exact MainTheorem.Eq30.paperSplitRowFourierCoeff_psi_independent
      data hnormal B hB F roleRows hroleRows 2 (Or.inr rfl) outer
      gammaBarValues psiValues 0 deltaP deltaQ frequency3
  change Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      |MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
              gammaBarValues deltaP deltaQ 0 frequency1 psiValues *
          MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
              gammaBarValues deltaP deltaQ 1 frequency2 psiValues *
        MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
              gammaBarValues deltaP deltaQ 2 frequency3 psiValues *
          fourth psiValues|) ≤ _
  rw [show (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      |MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
            gammaBarValues deltaP deltaQ 0 frequency1 psiValues *
          MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
            gammaBarValues deltaP deltaQ 1 frequency2 psiValues *
          MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
            gammaBarValues deltaP deltaQ 2 frequency3 psiValues *
          fourth psiValues|) =
      fun psiValues =>
        |MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
          gammaBarValues deltaP deltaQ 0 frequency1 0| *
        |MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
          gammaBarValues deltaP deltaQ 1 frequency2 psiValues| *
        |MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
          gammaBarValues deltaP deltaQ 2 frequency3 0| *
        |fourth psiValues| by
    funext psiValues
    rw [hfirst psiValues, hthird psiValues]
    simp only [abs_mul]]
  exact avg_const_abs_mul_abs_mul_le_const_mul_sqrt_avg_sq_mul _ _ _ _

/-- One equation-(29) role block after the two private-`Delta` averages: the product of the four
square roots `√(E_{δP} c₁²) · √(E_{δQ} E_ψ c₂²) · √(E_{δQ} c₃²) · √(E_{δQ} E_ψ c₄²)` displayed
in equation (30). The `M₂` coefficient is evaluated with `GammaBar = 0`, which does not change it
(`MainTheorem.Eq30.secondRowFiber_gammaBar_independent`); the `M₄` coefficient keeps the
`GammaBar` assignment. -/
noncomputable def MainTheorem.Eq30.paperRolePostDeltaTerm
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
          0 0 deltaQ 1 frequency2 psiValues ^ 2))) *
    Real.sqrt (Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
        gammaBarValues 0 deltaQ 2 frequency3 0 ^ 2)) *
    Real.sqrt (Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        MainTheorem.Eq30.paperFourthBatchFourierCoeff data hnormal B F outer
          gammaBarValues psiValues 0 deltaQ source.2.2.2 ^ 2)))

/-- The same product as `paperRolePostDeltaTerm` with the `M₄` coefficient also evaluated at
`GammaBar = 0`, the form after the paper's affine `σ` translations have been cleared. Here
`GammaBar` occurs only in `M₁` and `M₃`, as in the paragraph before equation (30). -/
noncomputable def MainTheorem.Eq30.paperRoleClearedPostDeltaTerm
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
          0 0 deltaQ 1 frequency2 psiValues ^ 2))) *
    Real.sqrt (Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
        gammaBarValues 0 deltaQ 2 frequency3 0 ^ 2)) *
    Real.sqrt (Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        MainTheorem.Eq30.paperFourthBatchFourierCoeff data hnormal B F outer
          0 psiValues 0 deltaQ source.2.2.2 ^ 2)))

/-- The Cauchy–Schwarz step over the private `Delta` batches for one role block: the average over
`deltaP` and `deltaQ` of `paperRolePostPsiTerm` is at most `paperRolePostDeltaTerm`. -/
theorem MainTheorem.Eq30.avg_paperRolePostPsiTerm_le_postDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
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
    Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        MainTheorem.Eq30.paperRolePostPsiTerm data hnormal B F rows outer
          gammaBarValues deltaP deltaQ paper)) ≤
      MainTheorem.Eq30.paperRolePostDeltaTerm data hnormal B F rows outer
        gammaBarValues paper := by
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
  have hroleRows (s : Fin 4) :
      (data.paperRows hnormal s).rowSpace = (roleRows s).rowSpace := by
    fin_cases s <;> simp [roleRows, MainTheorem.Eq30.paperRoleRows, hrows]
  let first := fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
    MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
      gammaBarValues deltaP 0 0 frequency1 0
  let second := fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
        gammaBarValues 0 deltaQ 1 frequency2 psiValues ^ 2)
  let third := fun delta : MainTheorem.Eq30.StaticDelta data V =>
    MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
      gammaBarValues 0 delta 2 frequency3 0
  let fourth := fun
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) =>
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      MainTheorem.Eq30.paperFourthBatchFourierCoeff data hnormal B F outer
        gammaBarValues psiValues deltaP deltaQ source.2.2.2 ^ 2)
  have hfirst
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
          gammaBarValues deltaP deltaQ 0 frequency1 0 =
        first deltaP := by
    exact MainTheorem.Eq30.firstBatchCoeff_qDelta_independent
      data hnormal B hB F roleRows hroleRows outer gammaBarValues 0
      deltaP deltaQ 0 frequency1
  have hsecond
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
          gammaBarValues deltaP deltaQ 1 frequency2 psiValues ^ 2) =
        second deltaQ := by
    apply congrArg Probability.avg
    funext psiValues
    rw [MainTheorem.Eq30.secondBatchCoeff_pDelta_independent
      data hnormal B hB F roleRows hroleRows outer gammaBarValues
      psiValues deltaP 0 deltaQ frequency2]
  have hthird
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
          gammaBarValues deltaP deltaQ 2 frequency3 0 =
        third (deltaP + deltaQ) := by
    exact MainTheorem.Eq30.thirdBatchCoeff_delta_sum
      data hnormal B hB F roleRows hroleRows outer gammaBarValues 0
      deltaP deltaQ frequency3
  have hfourthAvg (deltaP : MainTheorem.Eq30.StaticDelta data V) :
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        fourth deltaP deltaQ) =
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          fourth 0 deltaQ) := by
    change Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          MainTheorem.Eq30.paperFourthBatchFourierCoeff data hnormal B F
            outer gammaBarValues psiValues deltaP deltaQ
              source.2.2.2 ^ 2)) =
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          MainTheorem.Eq30.paperFourthBatchFourierCoeff data hnormal B F
            outer gammaBarValues psiValues 0 deltaQ source.2.2.2 ^ 2))
    exact
      MainTheorem.Eq30.avg_qDelta_avg_psi_paperFourthBatchFourierCoeff_sq_eq_clear_pDelta
        data hnormal B hB F outer gammaBarValues deltaP source.2.2.2
  have hsecondGamma :
      Probability.avg second =
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
            MainTheorem.Eq30.paperBatchFourierCoeff data B F roleRows outer
              0 0 deltaQ 1 frequency2 psiValues ^ 2)) := by
    apply congrArg Probability.avg
    funext deltaQ
    apply congrArg Probability.avg
    funext psiValues
    apply congrArg (fun value : ℝ => value ^ 2)
    unfold MainTheorem.Eq30.paperBatchFourierCoeff
    change MainTheorem.Eq30.paperSplitRowFourierCoeff data B F roleRows 1
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
          gammaBarValues psiValues 0 deltaQ) frequency2 =
      MainTheorem.Eq30.paperSplitRowFourierCoeff data B F roleRows 1
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
          0 psiValues 0 deltaQ) frequency2
    rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F]
    rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F]
    unfold MainTheorem.Eq30.paperRowSourceFiber
    exact MainTheorem.Eq30.secondRowFiber_gammaBar_independent
      data hnormal B F roleRows hroleRows outer gammaBarValues 0
      psiValues 0 deltaQ
      (MainTheorem.Eq30.paperRowSourceLiveFrequency data roleRows 1)
      frequency2
  have hsecondNonneg
      (deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      0 ≤ second deltaQ := by
    exact Probability.avg_nonneg fun _ => sq_nonneg _
  have hfourthNonneg
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      0 ≤ fourth deltaP deltaQ := by
    exact Probability.avg_nonneg fun _ => sq_nonneg _
  have hweight
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      MainTheorem.Eq30.paperRolePostPsiTerm data hnormal B F rows outer
          gammaBarValues deltaP deltaQ paper =
        |first deltaP| * Real.sqrt (second deltaQ) *
          |third (deltaP + deltaQ)| * Real.sqrt (fourth deltaP deltaQ) := by
    unfold MainTheorem.Eq30.paperRolePostPsiTerm
    dsimp only
    rw [hfirst deltaP deltaQ, hsecond deltaP deltaQ,
      hthird deltaP deltaQ]
  calc
    Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.paperRolePostPsiTerm data hnormal B F rows outer
            gammaBarValues deltaP deltaQ paper)) =
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            |first deltaP| * Real.sqrt (second deltaQ) *
              |third (deltaP + deltaQ)| *
                Real.sqrt (fourth deltaP deltaQ))) := by
      rw [Probability.avg_avg_comm]
      apply congrArg Probability.avg
      funext deltaQ
      apply congrArg Probability.avg
      funext deltaP
      exact hweight deltaP deltaQ
    _ ≤ Real.sqrt (Probability.avg (fun deltaP => first deltaP ^ 2)) *
          Real.sqrt (Probability.avg second) *
          Real.sqrt (Probability.avg (fun delta => third delta ^ 2)) *
          Real.sqrt (Probability.avg (fun deltaQ => fourth 0 deltaQ)) :=
      avg_add_four_sqrt_fiber_le_sqrt_avgs first third second fourth
        hsecondNonneg hfourthNonneg hfourthAvg
    _ = MainTheorem.Eq30.paperRolePostDeltaTerm
          data hnormal B F rows outer gammaBarValues paper := by
      unfold MainTheorem.Eq30.paperRolePostDeltaTerm
      rw [hsecondGamma]


end Grassmann.Pseudorandom
