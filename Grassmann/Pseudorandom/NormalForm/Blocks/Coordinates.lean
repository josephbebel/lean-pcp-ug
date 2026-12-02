import Grassmann.Pseudorandom.NormalForm.Positive
import Grassmann.Pseudorandom.Section7.BlockCoordinates

/-!
# Block counts and coordinates of the normal form

This file defines the block decomposition of the ambient space used for basis (26) of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006), §5.5: `AmbientBlocks` records the block counts and a coordinate equivalence of the
ambient space with the block index, and `RowCoordinates` records the row coordinatizations of
the second and third matrices. It also derives the dimension and row-count identities that
follow by counting.
-/

namespace Grassmann.Pseudorandom
namespace NormalForm

open scoped BigOperators

open Fourier.NormalForm

noncomputable section

universe u


/--
`Fintype.card` of the `ofVectorSpaceIndex` basis index is `Module.finrank`.

The §5.5 block counts are stated with `Module.finrank`, which needs no `Fintype` instance on
a basis index (synthesizing that instance for a large submodule is very expensive); this lemma
converts to the card form where a proof needs it.
-/
theorem finrank_eq_basisIndex_card
    {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    Module.finrank K V = Fintype.card (Module.Basis.ofVectorSpaceIndex K V) :=
  Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace K V)

/--
The ambient block structure of §5.5 for basis (26): the block counts, the `A₇` cardinality
identity `|Ψ7a| = |Δ0'|` (`hpsi : psi7a = d0Left`), and a coordinate equivalence
`ambientCoordEquiv` from the coordinates of the ambient space `Fin (fourRowSpaceDim A)` to the
block index `CleanKAmbientSplitIndex`. The row coordinatizations of `M₃` and `M₂` are
recorded separately, in `RowCoordinates`.
-/
structure AmbientBlocks {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) where
  g : ℕ
  v : ℕ
  d0Left : ℕ
  d0Right : ℕ
  delta1 : ℕ
  deltaTail : ℕ
  omega1 : ℕ
  omega2 : ℕ
  gamma : ℕ
  gammaBar : ℕ
  w : ℕ
  sigma1 : ℕ
  sigma2 : ℕ
  sigma3 : ℕ
  sigma4 : ℕ
  phi5 : ℕ
  phi6 : ℕ
  psi7a : ℕ
  psi7b : ℕ
  /-- The fields `n0`, `n1`, `n2`, `n3` count the three-wise removed rows omitted from matrix
  `s = 0, 1, 2, 3` respectively, so that `r3 = n0 + n1 + n3` and `r2 = n0 + n2 + n3`. -/
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  hpsi : psi7a = d0Left
  ambientCoordEquiv :
    Fin (FullRowRankMap.fourRowSpaceDim A) ≃
      CleanKAmbientSplitIndex g (n0 + n1 + n2 + n3) v deltaTail omega1 omega2
        gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1

/-- Total removed-row count `|r| = n0+n1+n2+n3`. -/
abbrev AmbientBlocks.rRows {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : AmbientBlocks A) : ℕ :=
  H.n0 + H.n1 + H.n2 + H.n3

/-- Third-matrix present removed rows `|r(3)| = n0+n1+n3`. -/
abbrev AmbientBlocks.r3 {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : AmbientBlocks A) : ℕ :=
  H.n0 + H.n1 + H.n3

/-- Second-matrix present removed rows `|r(2)| = n0+n2+n3`. -/
abbrev AmbientBlocks.r2 {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : AmbientBlocks A) : ℕ :=
  H.n0 + H.n2 + H.n3

/--
The ambient dimension formula `FourWiseGeneral.ambientDim` evaluated at the block counts is
the dimension of the ambient space, by counting through `ambientCoordEquiv`.
-/
theorem AmbientBlocks.ambientDim {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : AmbientBlocks A) :
    FourWiseGeneral.ambientDim H.g H.rRows H.v H.d0Left H.d0Right H.delta1
        H.deltaTail H.omega1 H.omega2 H.gamma H.gammaBar H.w H.sigma1 H.sigma2
        H.sigma3 H.sigma4 H.phi5 H.phi6 H.psi7a H.psi7b =
      FullRowRankMap.fourRowSpaceDim A := by
  rw [← card_cleanKAmbientSplitIndex_eq_ambientDim_of_hpsi H.hpsi,
    ← Fintype.card_congr H.ambientCoordEquiv, Fintype.card_fin]

/--
Row coordinatizations of the third and second matrices over fixed §5.5 ambient blocks:
equivalences of the row index `Fin i` with the row-block indices `ThirdInputRowsIndex` and
`SecondInputRowsIndex` at the block counts of `H`.
-/
structure RowCoordinates {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : AmbientBlocks A) where
  thirdRowEquiv :
    Fin i ≃
      ThirdInputRowsIndex H.g H.r3 H.sigma1 H.sigma2 H.sigma3 H.sigma4
        H.d0Left H.d0Right H.delta1 H.deltaTail H.omega1 H.omega2 H.gamma
        H.gammaBar H.w
  secondRowEquiv :
    Fin i ≃
      SecondInputRowsIndex H.g H.r2 H.v H.d0Left H.d0Right H.delta1
        H.deltaTail H.omega1 H.omega2 H.w H.sigma1 H.sigma3 H.phi5 H.psi7a
        H.psi7b

/-- The row count `FourWiseGeneral.thirdInputRows` at the block counts is `i`, by counting
through `thirdRowEquiv`. -/
theorem RowCoordinates.thirdRowCount {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {H : AmbientBlocks A}
    (R : RowCoordinates H) :
    FourWiseGeneral.thirdInputRows H.g H.r3 H.sigma1 H.sigma2 H.sigma3
        H.sigma4 H.d0Left H.d0Right H.delta1 H.deltaTail H.omega1 H.omega2
        H.gamma H.gammaBar H.w =
      i := by
  simpa [FourWiseGeneral.thirdInputRows] using
    (Fintype.card_congr R.thirdRowEquiv).symm

/-- The row count `FourWiseGeneral.secondInputRows` at the block counts is `i`, by counting
through `secondRowEquiv`. -/
theorem RowCoordinates.secondRowCount {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {H : AmbientBlocks A}
    (R : RowCoordinates H) :
    FourWiseGeneral.secondInputRows H.g H.r2 H.v H.d0Left H.d0Right H.delta1
        H.deltaTail H.omega1 H.omega2 H.w H.sigma1 H.sigma3 H.phi5 H.psi7a
        H.psi7b =
      i := by
  simpa [FourWiseGeneral.secondInputRows] using
    (Fintype.card_congr R.secondRowEquiv).symm

end
end NormalForm
end Grassmann.Pseudorandom
