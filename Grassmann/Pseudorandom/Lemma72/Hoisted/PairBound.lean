import Grassmann.Pseudorandom.Lemma72.Hoisted.FirstFactor
import Grassmann.Pseudorandom.Lemma72.Hoisted.Formation

/-!
# The bound of Lemma 7.2 for the first term at the hoisted key

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion*. The paper's form of the first term of equation (30),
`paperNativeTermOneHoisted`, is an average over the key `(common, ρ)` of a product of a first-row
and a third-row conditional mass. The argument of Appendix A.5 of the paper bounds it by the
Lemma 3.20 bound for the first-row factor times the averaged square of the zoom-level table
(`paperNativeTermOneHoisted_le_bound_mul_zoomAvgSq`), and hence by `pairTermBound`
(`paperNativeTermOneHoisted_le_pairBound`). With
`finalFirstThirdRoleMass_eq_paperNativeTermOneHoisted` this bounds the first term of
equation (30) itself (`finalFirstThirdRoleMass_le_pairBound`).

The exponent is the paper's `d₁`, which is `FourWiseGeneral.termOneDim` at `r13 := 0`: the count
`v` already includes `|r(1)\r(3)|`. The first-row bound used is
`firstHoistedConditionalSquareMass_le_final`, which assumes `hb`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- `paperNativeTermOneHoisted` as a single average over the product key `(common, ρ)`
(finite Fubini). -/
theorem MainTheorem.Eq30.paperNativeTermOneHoisted_eq_avg_prodKey
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.paperNativeTermOneHoisted data hnormal B F =
      Probability.avg (fun key :
          (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
            (Fin data.HN.carriers.r13 → V) =>
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          MainTheorem.Eq30.firstHoistedConditionalSquareMass
              data hnormal B F key.1 key.2 shared *
            MainTheorem.Eq30.thirdHoistedConditionalSquareMass
              data hnormal B F key.1 key.2 shared) := by
  classical
  have : Nonempty V := ⟨0⟩
  unfold MainTheorem.Eq30.paperNativeTermOneHoisted
  rw [Probability.avg_prod_eq_avg_avg
    (fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
      fun rho : Fin data.HN.carriers.r13 → V =>
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          MainTheorem.Eq30.firstHoistedConditionalSquareMass
              data hnormal B F common rho shared *
            MainTheorem.Eq30.thirdHoistedConditionalSquareMass
              data hnormal B F common rho shared)]

/-- **Appendix A.5 at the hoisted key.** If `F` is `0/1`-valued, basis invariant and
`HPseudorandom F idx.1 eps` with `0 ≤ eps`, `idx.1 < l` and `B` is orthogonal, then
`paperNativeTermOneHoisted` is at most the Lemma 3.20 bound
`lemma320FinalBound idx.1 (termOneDim 0 … * l) eps` times the average of the squared zoom-level
table. The first-row factor is bounded by `firstHoistedConditionalSquareMass_le_final` at every
key, and the averaged sum of the third-row masses is at most the zoom-level average
(`avg_avg_sum_thirdHoistedConditionalSquareMass_le_zoomAvgSq`). -/
theorem MainTheorem.Eq30.paperNativeTermOneHoisted_le_bound_mul_zoomAvgSq
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (heps : 0 ≤ eps) (hpr : HPseudorandom F idx.1 eps)
    (hidxlt : idx.1 < l) :
    MainTheorem.Eq30.paperNativeTermOneHoisted data hnormal B F ≤
      lemma320FinalBound idx.1
          (FourWiseGeneral.termOneDim 0
            data.HN.carriers.deltaTail data.HN.carriers.omega1
            data.HN.carriers.omega2 data.HN.carriers.v
            data.HN.carriers.gammaBar data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right
            data.HN.carriers.psi7a data.HN.carriers.delta1
            data.HN.carriers.phi5 data.HN.carriers.phi6 * l) eps *
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  have : Nonempty V := ⟨0⟩
  rw [MainTheorem.Eq30.paperNativeTermOneHoisted_eq_avg_prodKey
    data hnormal B F]
  refine le_trans
    (avg_sum_mul_le_const_mul_avg_sum
      (fun key : (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
          (Fin data.HN.carriers.r13 → V) =>
        fun shared => MainTheorem.Eq30.firstHoistedConditionalSquareMass
          data hnormal B F key.1 key.2 shared)
      (fun key : (MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
          (Fin data.HN.carriers.r13 → V) =>
        fun shared => MainTheorem.Eq30.thirdHoistedConditionalSquareMass
          data hnormal B F key.1 key.2 shared)
      _
      (fun key shared =>
        MainTheorem.Eq30.firstHoistedConditionalSquareMass_le_final
          data hnormal hb B hB F hBasis h01 hpr hidxlt key.1 key.2 shared)
      (fun key shared =>
        MainTheorem.Eq30.thirdHoistedConditionalSquareMass_nonneg
          data hnormal B F key.1 key.2 shared))
    ?_
  refine mul_le_mul_of_nonneg_left ?_ (lemma320FinalBound_nonneg _ _ heps)
  rw [Probability.avg_prod_eq_avg_avg
    (fun common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V =>
      fun rho : Fin data.HN.carriers.r13 → V =>
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          MainTheorem.Eq30.thirdHoistedConditionalSquareMass
            data hnormal B F common rho shared)]
  exact
    MainTheorem.Eq30.avg_avg_sum_thirdHoistedConditionalSquareMass_le_zoomAvgSq
      data hnormal B hB F

namespace FourWiseCorrelation.Equation30

/-- **Lemma 7.2 for the first term at the hoisted key.** Under the hypotheses of
`paperNativeTermOneHoisted_le_bound_mul_zoomAvgSq`, `paperNativeTermOneHoisted` is at most
`pairTermBound idx.1 d₁ l (fourierLevelSqMass B F idx) eps`, where `d₁` is `termOneDim` at
`r13 := 0`. The proof applies `FourCorrelation.termOneBound` to the bound of
`paperNativeTermOneHoisted_le_bound_mul_zoomAvgSq`. -/
theorem paperNativeTermOneHoisted_le_pairBound
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (heps : 0 ≤ eps) (hpr : HPseudorandom F idx.1 eps)
    (hidxlt : idx.1 < l) :
    MainTheorem.Eq30.paperNativeTermOneHoisted data hnormal B F ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termOneDim 0
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.v
          data.HN.carriers.gammaBar data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6)
        l (MainTheorem.Boundary.fourierLevelSqMass B F idx) eps := by
  classical
  let finalBound :=
    lemma320FinalBound idx.1
      (FourWiseGeneral.termOneDim 0
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.v
        data.HN.carriers.gammaBar data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right
        data.HN.carriers.psi7a data.HN.carriers.delta1
        data.HN.carriers.phi5 data.HN.carriers.phi6 * l) eps
  let zoomMass :=
    Probability.avg (fun z : HVertex (Fin idx.1) V =>
      (theorem213ZoomLevelTable F idx z) ^ 2)
  apply FourCorrelation.termOneBound
    (Shared := Unit) (Right := Unit) B hB hBasis idx
    (MainTheorem.Eq30.paperNativeTermOneHoisted data hnormal B F)
    (fun _ : Unit => finalBound) (fun _ _ : Unit => zoomMass) heps
  · exact le_rfl
  · intro _
    unfold finalBound
    exact lemma320FinalBound_nonneg _ _ heps
  · intro _ _
    unfold zoomMass
    exact Probability.avg_nonneg fun _ => sq_nonneg _
  · calc
      MainTheorem.Eq30.paperNativeTermOneHoisted data hnormal B F ≤
          finalBound * zoomMass :=
        MainTheorem.Eq30.paperNativeTermOneHoisted_le_bound_mul_zoomAvgSq
          data hnormal hb B hB F hBasis h01 heps hpr hidxlt
      _ = Probability.avg (fun _ : Unit =>
          finalBound * Probability.avg (fun _ : Unit => zoomMass)) := by
        rw [Probability.avg_const, Probability.avg_const]
  · intro _
    exact le_rfl
  · rw [Probability.avg_const]

/-- **Lemma 7.2 for the first term of equation (30).** Under the same hypotheses, the first term
`finalFirstThirdRoleMass` of equation (30) (in the coordinates after step 3) is at most
`pairTermBound idx.1 d₁ l (fourierLevelSqMass B F idx) eps`. It combines
`finalFirstThirdRoleMass_eq_paperNativeTermOneHoisted` with
`paperNativeTermOneHoisted_le_pairBound`. -/
theorem finalFirstThirdRoleMass_le_pairBound
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (heps : 0 ≤ eps) (hpr : HPseudorandom F idx.1 eps)
    (hidxlt : idx.1 < l) :
    MainTheorem.Eq30.finalFirstThirdRoleMass data hnormal B F ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termOneDim 0
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.v
          data.HN.carriers.gammaBar data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6)
        l (MainTheorem.Boundary.fourierLevelSqMass B F idx) eps := by
  rw [MainTheorem.Eq30.finalFirstThirdRoleMass_eq_paperNativeTermOneHoisted
    data hnormal B hB F]
  exact paperNativeTermOneHoisted_le_pairBound
    data hnormal hb B hB F hBasis h01 heps hpr hidxlt

end FourWiseCorrelation.Equation30

end Grassmann.Pseudorandom
