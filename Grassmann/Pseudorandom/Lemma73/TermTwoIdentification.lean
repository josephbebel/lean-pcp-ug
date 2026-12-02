import Grassmann.Pseudorandom.Eq30.TermTwo
import Grassmann.Pseudorandom.Lemma72.Kernel.RowRepresentativeCovariance

/-!
# Lemma 7.3 of Khot–Minzer–Safra: the `M₄`/`M₂` mass depends only on row spaces

Part of the formalization of Lemma 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The `M₄`/`M₂` square mass produced by the
Cauchy–Schwarz step on equation (30), before §5.5 Step 3, is
`MainTheorem.Eq30.fourthSecondBatchMass` (module `Grassmann.Pseudorandom.Eq30.GammaCauchy`).
This file proves that, for a basis-invariant `F`, it depends on the four selected rows only
through their row spaces.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- For a basis-invariant `F`, the `M₄`/`M₂` square mass (before §5.5 Step 3) at rows with
the same row spaces as `data.paperRows hnormal` equals its value at `data.paperRows hnormal`. -/
theorem MainTheorem.Eq30.fourthSecondBatchMass_eq_paperRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace) :
    MainTheorem.Eq30.fourthSecondBatchMass data hnormal B F rows =
      MainTheorem.Eq30.fourthSecondBatchMass data hnormal B F
        (data.paperRows hnormal) := by
  classical
  unfold MainTheorem.Eq30.fourthSecondBatchMass
  apply congrArg Probability.avg
  funext outer
  apply Finset.sum_congr rfl
  intro paper _
  dsimp only
  apply congrArg₂ (fun fourth second : ℝ => fourth * second) rfl
  apply congrArg Probability.avg
  funext deltaQ
  apply congrArg Probability.avg
  funext psiValues
  apply congrArg (fun coefficient : ℝ => coefficient ^ 2)
  rw [MainTheorem.Eq30.paperBatchFourierCoeff_eq_of_rowSpace_eq
    data B F hBasis rows (data.paperRows hnormal) 1 (hrows 1).symm]

end Grassmann.Pseudorandom
