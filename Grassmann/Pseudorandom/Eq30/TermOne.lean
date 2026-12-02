import Grassmann.Pseudorandom.Theorem215.PaperBounds
import Grassmann.Pseudorandom.Lemma72.PaperNativeTermOne
import Grassmann.Pseudorandom.Lemma72.Hoisted.PairBound

/-!
# Lemma 7.2 for Term₁ of equation (30)

This file bounds Term₁ of equation (30) in the proof of Lemma 7.2 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006). Term₁ pairs
the factors `λ₁` and `λ₃` of the matrices `M₁` and `M₃`. As in the paper, the common `(W,Y,D)`
Fourier frequency (the equation-(29) frequency blocks on `Σ₁`, `Σ₂`, `Δ₀''`, which form the
`p`-block of Lemma 3.20) is kept until the `M₁` and `M₃` squares have been paired by
Cauchy–Schwarz.

`termOne` is the mass `MainTheorem.Eq30.finalFirstThirdRoleMass`, formed after the basis change of
Step 3 of §5.5. The bound `termOne_le_pairBound` combines Lemma A.5, the Lemma 3.20 bound for
`M₁` and Parseval for `M₃`. The bound for the hoisted mass (the form of Term₁ in which the
`r13 = |r(1) ∖ r(3)|` block is moved into the conditioning key) has exponent `termOneDim 0 ...`;
it agrees with the exponent `termOneDim data.HN.carriers.r13 ...` stated here because
`Basis26.NormalForm.r13_eq_zero` gives `data.HN.carriers.r13 = 0`.
-/

noncomputable section

namespace Grassmann.Pseudorandom.FourWiseCorrelation.Equation30


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe u v

/-- Term₁ of equation (30), the mass left by the final Cauchy–Schwarz step:
`MainTheorem.Eq30.finalFirstThirdRoleMass`, in which the `GammaBar` Cauchy–Schwarz is performed
after the joint basis change of Step 3 of §5.5, as the paper prescribes.

The analogous mass `MainTheorem.Eq30.firstThirdRoleMass` in the coordinates before Step 3 is not
Term₁: after Cauchy–Schwarz the two masses live on index types whose sizes differ by the
coordinates of the `A₁₁` rows that Step 3 absorbs into `A₁₂`
(`Basis26.NormalForm.semanticSharedGammaTwoGammaBar_count`). -/
noncomputable def termOne
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  MainTheorem.Eq30.finalFirstThirdRoleMass data hnormal B F

/-- Term₁ of equation (30) is nonnegative. -/
theorem termOne_nonneg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    0 ≤ termOne data hnormal B F := by
  classical
  unfold termOne MainTheorem.Eq30.finalFirstThirdRoleMass
    MainTheorem.Eq30.paperFixedRolesFirstCoefficientSquareFinal
    MainTheorem.Eq30.paperFixedRolesThirdCoefficientSquareFinal
  apply Probability.avg_nonneg
  intro outer
  apply Finset.sum_nonneg
  intro shared _
  apply Finset.sum_nonneg
  intro left _
  apply Finset.sum_nonneg
  intro residual _
  apply mul_nonneg
  · apply Probability.avg_nonneg
    intro gammaBar
    apply Probability.avg_nonneg
    intro delta
    exact sq_nonneg _
  · apply Probability.avg_nonneg
    intro gammaBar
    apply Probability.avg_nonneg
    intro delta
    exact sq_nonneg _

/--
Lemma 7.2 of TR18-006 for Term₁ of equation (30). Let `F` be a basis-invariant `0/1`-valued
function that is `(idx, eps)`-pseudorandom (`HPseudorandom F idx.1 eps`, `0 ≤ eps`), with
`idx < l`, `B` an orthogonal pairing, and suppose the normal form uses basis (26)
(`hb : data.form18Basis = data.migratedForm18Basis`). Then `termOne` is at most
`pairTermBound idx d l η eps`, that is `2^(7 i³) · η · eps / 2^((d + i) l)` with `i = idx`,
`d = termOneDim ...` and `η = fourierLevelSqMass B F idx`.

At the maximizing key (the translated prefix together with the common `(W,Y,D)` frequency),
Lemma 3.20 bounds the `M₁` fiber uniformly, and Parseval at a fixed static assignment bounds the
total `M₃` mass over the shared frequencies. The proof is
`FourWiseCorrelation.Equation30.finalFirstThirdRoleMass_le_pairBound` after rewriting the exponent
with `Basis26.NormalForm.r13_eq_zero`.
-/
theorem termOne_le_pairBound
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (heps : 0 ≤ eps) (hpr : HPseudorandom F idx.1 eps)
    (hidxlt : idx.1 < l) :
    termOne data hnormal B F ≤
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
  unfold termOne
  -- The exponent of the final bound is the paper's hoisted `d₁`.
  rw [data.r13_eq_zero]
  exact finalFirstThirdRoleMass_le_pairBound
    data hnormal hb B hB F hBasis h01 heps hpr hidxlt

end Grassmann.Pseudorandom.FourWiseCorrelation.Equation30
