import Grassmann.Pseudorandom.Eq30.CorrelationBound
import Grassmann.Pseudorandom.Lemma72.TradedPairBound

/-!
# Equation-(30) correlation bound with the traded Term₁

This file proves the bound of equation (30) in the proof of Lemma 7.2 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), with Term₁
given by `MainTheorem.Eq30.finalFirstThirdTradedRoleMass`. That mass is obtained from Term₁ by a
change of variables in the joint role sum that moves the residual shift onto the shared role of
the `M3` factor (`MainTheorem.Eq30.finalFirstThirdBatchMass_eq_finalFirstThirdTradedRoleMass`).
`FourWiseCorrelation.Equation30.finalFirstThirdTradedRoleMass_le_pairBound` bounds it by the
Lemma 7.2 pair bound, and `MainTheorem.Eq30.normalFormCorrelation_abs_le_finalBoundTraded` combines
the Term₁ and Term₂ bounds into the final bound on the normal-form correlation.

The change of variables relies on `firstResidualK1SourceShift_termOneRoles_eq`: every `σ` in the
`V1` of equation (29) is a function of `B` or of `(B,Z)`, hence of the residual role alone. The
residual shift itself is in general nonzero, so a pointwise translation of each summand would not
work; the change of variables acts on the joint sum.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The equation-(30) Cauchy–Schwarz bound with the traded Term₁: for an orthogonal pairing `B`
and basis-invariant `F`, the absolute basis-(26) correlation is at most
`√(finalFirstThirdTradedRoleMass) · √(finalFourthSecondBatchMass)`. -/
theorem MainTheorem.Eq30.basis26Correlation_abs_le_finalPaperTermsTraded
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F) :
    |MainTheorem.Eq30.basis26Correlation data hnormal F| ≤
      Real.sqrt
          (MainTheorem.Eq30.finalFirstThirdTradedRoleMass data hnormal B F) *
        Real.sqrt
          (MainTheorem.Eq30.finalFourthSecondBatchMass data hnormal B F
            (data.paperRows hnormal)) := by
  classical
  let rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension) :=
    data.paperRows hnormal
  have hrows (s : Fin 4) :
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace := rfl
  have hcorrelation :
      MainTheorem.Eq30.basis26Correlation data hnormal F =
        MainTheorem.Eq30.paperStaticLiveCorrelation data F rows := by
    calc
      MainTheorem.Eq30.basis26Correlation data hnormal F =
          MainTheorem.Boundary.commonAmbientCorrelation
            F idx (data.paperRows hnormal) := rfl
      _ = MainTheorem.Eq30.paperStaticLiveCorrelation data F rows :=
        MainTheorem.Eq30.commonAmbientCorrelation_eq_avg_paperSplit
          data F rows
  rw [hcorrelation]
  calc
    |MainTheorem.Eq30.paperStaticLiveCorrelation data F rows| ≤
        Real.sqrt (MainTheorem.Eq30.finalFirstThirdBatchMass
            data hnormal B F rows) *
          Real.sqrt (MainTheorem.Eq30.finalFourthSecondBatchMass
            data hnormal B F rows) :=
      MainTheorem.Eq30.paperStaticLiveCorrelation_abs_le_finalBatchMasses
        data hnormal B hB F hBasis rows hrows
    _ = Real.sqrt
          (MainTheorem.Eq30.finalFirstThirdTradedRoleMass data hnormal B F) *
        Real.sqrt
          (MainTheorem.Eq30.finalFourthSecondBatchMass data hnormal B F
            (data.paperRows hnormal)) := by
      rw [MainTheorem.Eq30.finalFirstThirdBatchMass_eq_finalFirstThirdTradedRoleMass
        data hnormal B F hBasis rows hrows]

/-- The bound of `basis26Correlation_abs_le_finalPaperTermsTraded` for the normal-form
correlation. -/
theorem MainTheorem.Eq30.normalFormCorrelation_abs_le_finalPaperTermsTraded
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F) :
    |MainTheorem.Eq30.normalFormCorrelation data F| ≤
      Real.sqrt
          (MainTheorem.Eq30.finalFirstThirdTradedRoleMass data hnormal B F) *
        Real.sqrt
          (MainTheorem.Eq30.finalFourthSecondBatchMass data hnormal B F
            (data.paperRows hnormal)) := by
  rw [MainTheorem.Eq30.commonAmbientCorrelation_eq_paperRows data hnormal F]
  exact MainTheorem.Eq30.basis26Correlation_abs_le_finalPaperTermsTraded
    data hnormal B hB F hBasis

namespace FourWiseCorrelation.Equation30

/-- Lemma 7.2 of TR18-006 for the traded Term₁: under the hypotheses of `termOne_le_pairBound`
(basis (26), orthogonal `B`, `F` basis-invariant, `0/1`-valued and `(idx, eps)`-pseudorandom with
`0 ≤ eps` and `idx < l`), `finalFirstThirdTradedRoleMass` is at most
`pairTermBound idx (termOneDim data.HN.carriers.r13 ...) l η eps` with
`η = fourierLevelSqMass B F idx`. As in `termOne_le_pairBound`, `Basis26.NormalForm.r13_eq_zero`
turns the exponent into the paper's `termOneDim 0 ...`. -/
theorem tradedTermOne_le_pairBound
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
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
    MainTheorem.Eq30.finalFirstThirdTradedRoleMass data hnormal B F ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termOneDim data.HN.carriers.r13
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.v
          data.HN.carriers.gammaBar data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6)
        l (MainTheorem.Boundary.fourierLevelSqMass B F idx) eps := by
  classical
  rw [data.r13_eq_zero]
  exact finalFirstThirdTradedRoleMass_le_pairBound
    data hnormal hb B hB F hBasis h01 heps hpr hidxlt

end FourWiseCorrelation.Equation30

/-- The equation-(30) geometric mean with the traded Term₁ and Term₂: the absolute normal-form
correlation is at most `√(finalFirstThirdTradedRoleMass) · √(termTwo)`. -/
theorem MainTheorem.Eq30.normalFormCorrelation_abs_le_paperTermsTraded
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F) :
    |MainTheorem.Eq30.normalFormCorrelation data F| ≤
      Real.sqrt
          (MainTheorem.Eq30.finalFirstThirdTradedRoleMass data hnormal B F) *
        Real.sqrt
          (FourWiseCorrelation.Equation30.termTwo data hnormal B F) := by
  classical
  refine (MainTheorem.Eq30.normalFormCorrelation_abs_le_finalPaperTermsTraded
    data hnormal B hB F hBasis).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt
      (MainTheorem.Eq30.finalFourthSecondBatchMass_le_termTwo
        data hnormal B F))
    (Real.sqrt_nonneg _)

/-- The equation-(30) bound on the normal-form correlation, with Term₁ bounded through the
shared-role change of variables. If the normal form uses basis (26), `B` is orthogonal, and `F` is
basis-invariant, `0/1`-valued and `(idx, eps)`-pseudorandom with `0 ≤ eps` and `idx < l`, then
the absolute normal-form correlation is at most `finalBound (7 · idx³) d l η eps`, that is
`2^(7 idx³) · η · eps / 2^(d l)`, where `d` is the dimension of the span of the four rowspaces of
`A` and `η = fourierLevelSqMass B F idx`. -/
theorem MainTheorem.Eq30.normalFormCorrelation_abs_le_finalBoundTraded
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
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
    |MainTheorem.Eq30.normalFormCorrelation data F| ≤
      FourWiseScalar.finalBound (7 * idx.1 ^ 3)
        (FullRowRankMap.fourRowSpaceDim A) l
        (MainTheorem.Boundary.fourierLevelSqMass B F idx) eps := by
  have htermOne :=
    FourWiseCorrelation.Equation30.tradedTermOne_le_pairBound
      data hnormal hb B hB F hBasis h01 heps hpr hidxlt
  have htermTwo :=
    FourWiseCorrelation.Equation30.termTwo_le_pairBound
      data B hB F hBasis h01 heps hpr hnormal hidxlt
  have hdim := data.HN.normalForm.dimension_identity
  rw [data.HN.normalForm.d13_eq, data.HN.normalForm.d42_eq,
    data.HN.termOneDim_eq, data.HN.termTwoDim_eq] at hdim
  exact (MainTheorem.Eq30.normalFormCorrelation_abs_le_paperTermsTraded
      data hnormal B hB F hBasis).trans
    (FourWiseScalar.sqrt_term_product_le_paper_finalBound
      (d1 := FourWiseGeneral.termOneDim data.HN.carriers.r13
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.v data.HN.carriers.gammaBar
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
      (d2 := FourWiseGeneral.termTwoDim data.HN.carriers.r24
        data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.psi7b
        data.HN.carriers.sigma1 data.HN.carriers.sigma3
        data.HN.carriers.phi5 data.HN.carriers.psi7a
        data.HN.carriers.sigma2 data.HN.carriers.sigma4
        data.HN.carriers.phi6 data.HN.carriers.delta1)
      (i := idx.1) (d := FullRowRankMap.fourRowSpaceDim A)
      (MainTheorem.Boundary.fourierLevelSqMass_nonneg B F idx)
      heps htermOne htermTwo hdim le_rfl)

end Grassmann.Pseudorandom
