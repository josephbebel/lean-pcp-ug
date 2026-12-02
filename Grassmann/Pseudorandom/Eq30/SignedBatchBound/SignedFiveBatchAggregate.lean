import Grassmann.Pseudorandom.Eq30.SignedBatchBound.FourthCommonLivePullback

/-!
# The signed five-batch aggregate

For equations (29) and (30) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), in the proof of Lemma 7.2. The five batches are the
groups of static coordinates that the Cauchy–Schwarz steps of (30) treat separately: the outer
coordinates, `GammaBar` (`u_{Γ̄}`), `Psi7b` (`z_{Ψ₇b}`) and the two private `Δ₂ ∪ … ∪ Δ_m`
batches (`Eq30.StaticBatch.Basic`). This file defines the signed five-batch aggregate
`MainTheorem.Eq30.paperRoleAggregate` of the eleven equation-(29) roles (the frequency blocks
`W, …, X`) and, for one role, the full static-frequency diagonal
`MainTheorem.Eq30.paperRoleFullStaticDiagonal`, which is the static average of the four partial
coefficients (`MainTheorem.Eq30.avg_paperRoleCoefficientProductAtStatic_eq_diagonal`). It also
proves that the zero-sum condition on the four source frequencies is the same in the static/live
split of basis (26) and in the form-(18) coordinates
(`MainTheorem.Eq30.paperSourceSplitSum_eq_zero_iff_form18`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The signed five-batch aggregate: the average over the five static batches of the sum over the
eleven-role paper frequencies of `paperRoleCoefficientProduct`, a product of four partial
Fourier coefficients. -/
noncomputable def MainTheorem.Eq30.paperRoleAggregate
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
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
              MainTheorem.Eq30.paperRoleCoefficientProduct
                data hnormal B F rows outer gammaBarValues psiValues
                  deltaP deltaQ paper)))))

/-- The static diagonal weight of a cleared source tuple: the sum, over four static frequencies
with zero sum, of the product of the four full Fourier coefficients at
`Sum.elim staticₛ frequencyₛ`, where `frequencyₛ` is the live frequency of the `s`-th source
(the dual action of `K₁`, `K₂`, `K₃` for `s ≤ 3`, and the `K₄` source itself for the fourth). The
fourth coefficient is that of the full row factor restricted along `fourthK4SourceMap`. -/
noncomputable def MainTheorem.Eq30.paperRoleStaticDiagonalWeight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (source : Eq29.ClearedSourceFour V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) : ℝ :=
  let frequency1 :=
    dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1
  let frequency2 :=
    dualFrequencyAction (Basis26.SecondRow.k2Map data) source.2.1
  let frequency3 :=
    dualFrequencyAction
      (Basis26.ThirdRow.k3Map data) source.2.2.1
  let frequency4 :
      Basis26.FourthRow.K4Index data.source.sharedA2
          data.source.finePartition → V :=
    source.2.2.2
  ∑ static4 : data.source.simultaneousStaticIndex A → V,
    ∑ static3 : data.source.simultaneousStaticIndex A → V,
      ∑ static2 : data.source.simultaneousStaticIndex A → V,
        ∑ static1 : data.source.simultaneousStaticIndex A → V,
          fourierCoeff B
                (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 0)
                (Sum.elim static1 frequency1) *
              fourierCoeff B
                (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 1)
                (Sum.elim static2 frequency2) *
            fourierCoeff B
              (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 2)
              (Sum.elim static3 frequency3) *
          fourierCoeff B
            (MainTheorem.Eq30.restrictedPaperRowFullFactor data F
              (data.paperRows hnormal 3) (data.fourthK4SourceMap hnormal))
            (Sum.elim static4 frequency4) *
          (if ∀ static,
              static1 static + static2 static +
                  static3 static + static4 static = 0
            then 1 else 0)

/-- The full static-frequency diagonal of one equation-(29) role: `paperRoleStaticDiagonalWeight`
at the translated role source `paperRoleTranslatedSource`. -/
noncomputable def MainTheorem.Eq30.paperRoleFullStaticDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) : ℝ :=
  MainTheorem.Eq30.paperRoleStaticDiagonalWeight data hnormal B F
    (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper)

/-- For one equation-(29) role, the average over the static assignment of the four partial
coefficients `paperRoleCoefficientProductAtStatic` equals the full static-frequency diagonal
`paperRoleFullStaticDiagonal`. -/
theorem MainTheorem.Eq30.avg_paperRoleCoefficientProductAtStatic_eq_diagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    Probability.avg (fun static =>
      MainTheorem.Eq30.paperRoleCoefficientProductAtStatic
        data hnormal B F (data.paperRows hnormal) static paper) =
      MainTheorem.Eq30.paperRoleFullStaticDiagonal
        data hnormal B F paper := by
  classical
  have hroleRows :
      MainTheorem.Eq30.paperRoleRows data hnormal (data.paperRows hnormal) =
        data.paperRows hnormal := by
    funext s
    fin_cases s <;> simp [MainTheorem.Eq30.paperRoleRows]
  unfold MainTheorem.Eq30.paperRoleCoefficientProductAtStatic
    MainTheorem.Eq30.paperRoleFullStaticDiagonal
    MainTheorem.Eq30.paperRoleStaticDiagonalWeight
  dsimp only
  rw [hroleRows]
  let source :=
    MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper
  let frequency1 :=
    dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1
  let frequency2 :=
    dualFrequencyAction (Basis26.SecondRow.k2Map data) source.2.1
  let frequency3 :=
    dualFrequencyAction
      (Basis26.ThirdRow.k3Map data) source.2.2.1
  let frequency4 :
      Basis26.FourthRow.K4Index data.source.sharedA2
          data.source.finePartition → V :=
    source.2.2.2
  exact avg_mixedPartialFourierCoeff_product_four B hB
    (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 0)
    (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 1)
    (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 2)
    (MainTheorem.Eq30.restrictedPaperRowFullFactor data F
      (data.paperRows hnormal 3) (data.fourthK4SourceMap hnormal))
    frequency1 frequency2 frequency3 frequency4

/-- Dual frequency transport by a linear equivalence preserves the zero
frequency, also when its source and target coordinate types differ. -/
theorem dualFrequencyAction_linearEquiv_eq_zero_iff_general
    {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (equiv : (I → F2) ≃ₗ[F2] (J → F2)) (frequency : I → V) :
    dualFrequencyAction equiv.toLinearMap frequency = 0 ↔ frequency = 0 := by
  constructor
  · intro h
    have hinverse :=
      congrArg (dualFrequencyAction equiv.symm.toLinearMap) h
    rw [dualFrequencyAction_comp] at hinverse
    have hcomp :
        equiv.symm.toLinearMap.comp equiv.toLinearMap =
          (LinearMap.id : (I → F2) →ₗ[F2] (I → F2)) := by
      apply LinearMap.ext
      intro x
      exact equiv.symm_apply_apply x
    rw [hcomp, dualFrequencyAction_id] at hinverse
    have hzero : dualFrequencyAction equiv.symm.toLinearMap
        (0 : J → V) = 0 := by
      funext coordinate
      simp [dualFrequencyAction]
    rw [hzero] at hinverse
    exact hinverse
  · intro h
    rw [h]
    funext coordinate
    simp [dualFrequencyAction]

/-- For four source frequencies `t₁, …, t₄`, the static and live parts of the paper-row source
frequencies both sum to zero if and only if the corresponding four form-(18) frequencies sum to
zero. The form-(18) and basis-(26) coordinates differ by the linear equivalence
`form18ToBasis26CoordinateEquiv`. -/
theorem MainTheorem.Eq30.paperSourceSplitSum_eq_zero_iff_form18
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (t₁ t₂ t₃ t₄ : Fin idx.1 → V) :
    (MainTheorem.Eq30.paperRowSourceStaticFrequency
          data (data.paperRows hnormal) 0 t₁ +
        MainTheorem.Eq30.paperRowSourceStaticFrequency
          data (data.paperRows hnormal) 1 t₂ +
      MainTheorem.Eq30.paperRowSourceStaticFrequency
          data (data.paperRows hnormal) 2 t₃ +
        MainTheorem.Eq30.paperRowSourceStaticFrequency
          data (data.paperRows hnormal) 3 t₄ = 0 ∧
      MainTheorem.Eq30.paperRowSourceLiveFrequency
          data (data.paperRows hnormal) 0 t₁ +
        MainTheorem.Eq30.paperRowSourceLiveFrequency
          data (data.paperRows hnormal) 1 t₂ +
      MainTheorem.Eq30.paperRowSourceLiveFrequency
          data (data.paperRows hnormal) 2 t₃ +
        MainTheorem.Eq30.paperRowSourceLiveFrequency
          data (data.paperRows hnormal) 3 t₄ = 0) ↔
      dualFrequencyAction
            (termOneCreprFin data 0 :
              (Fin idx.1 → F2) →ₗ[F2]
                (Fin (Fintype.card data.form18BasisIndex) → F2)) t₁ +
          dualFrequencyAction
            (termOneCreprFin data 1 :
              (Fin idx.1 → F2) →ₗ[F2]
                (Fin (Fintype.card data.form18BasisIndex) → F2)) t₂ +
        dualFrequencyAction
          (termOneCreprFin data 2 :
            (Fin idx.1 → F2) →ₗ[F2]
              (Fin (Fintype.card data.form18BasisIndex) → F2)) t₃ +
      dualFrequencyAction
        (termOneCreprFin data 3 :
          (Fin idx.1 → F2) →ₗ[F2]
            (Fin (Fintype.card data.form18BasisIndex) → F2)) t₄ = 0 := by
  let coordinateEquiv := data.form18ToBasis26CoordinateEquiv hnormal
  let formFrequency :=
    fun (s : Fin 4) (t : Fin idx.1 → V) =>
      dualFrequencyAction
        (termOneCreprFin data s :
          (Fin idx.1 → F2) →ₗ[F2]
            (Fin (Fintype.card data.form18BasisIndex) → F2)) t
  let splitFrequency :=
    fun (s : Fin 4) (t : Fin idx.1 → V) =>
      Sum.elim
        (MainTheorem.Eq30.paperRowSourceStaticFrequency
          data (data.paperRows hnormal) s t)
        (MainTheorem.Eq30.paperRowSourceLiveFrequency
          data (data.paperRows hnormal) s t)
  have hrow (s : Fin 4) (t : Fin idx.1 → V) :
      splitFrequency s t =
        dualFrequencyAction coordinateEquiv.toLinearMap
          (formFrequency s t) := by
    exact data.paperSourceFrequency_eq_form18Action hnormal s t
  have htransport :
      splitFrequency 0 t₁ + splitFrequency 1 t₂ +
          splitFrequency 2 t₃ + splitFrequency 3 t₄ =
        dualFrequencyAction coordinateEquiv.toLinearMap
          (formFrequency 0 t₁ + formFrequency 1 t₂ +
            formFrequency 2 t₃ + formFrequency 3 t₄) := by
    rw [MainTheorem.Eq30.dualFrequencyAction_add]
    rw [MainTheorem.Eq30.dualFrequencyAction_add]
    rw [MainTheorem.Eq30.dualFrequencyAction_add]
    rw [← hrow 0 t₁, ← hrow 1 t₂, ← hrow 2 t₃, ← hrow 3 t₄]
  have hzero :
      dualFrequencyAction coordinateEquiv.toLinearMap
          (formFrequency 0 t₁ + formFrequency 1 t₂ +
            formFrequency 2 t₃ + formFrequency 3 t₄) = 0 ↔
        formFrequency 0 t₁ + formFrequency 1 t₂ +
            formFrequency 2 t₃ + formFrequency 3 t₄ = 0 := by
    exact dualFrequencyAction_linearEquiv_eq_zero_iff_general
      coordinateEquiv _
  rw [← hzero, ← htransport]
  constructor
  · rintro ⟨hstatic, hlive⟩
    funext coordinate
    rcases coordinate with static | live
    · exact congrFun hstatic static
    · exact congrFun hlive live
  · intro h
    constructor
    · funext static
      exact congrFun h (Sum.inl static)
    · funext live
      exact congrFun h (Sum.inr live)



end Grassmann.Pseudorandom
