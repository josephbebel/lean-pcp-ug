import Grassmann.Pseudorandom.NormalForm.RowTwoCoordinates

/-!
# Section 5.5 block data

This file defines the structure `Blocks` of TR18-006 Section 5.5 block counts and coordinate
equivalences for a positive-normal common-ambient representative, together with its
removed-row counts (`r13`, `r24`, …) and the dimension and row-count identities of
Lemmas 7.1 and 7.4. It also defines the structure `Carried`, which pairs such block data with
the normal-form record built from it, and the coordinate equivalence `ambientCoordEquiv`
obtained from the ambient basis.
-/

namespace Grassmann.Pseudorandom
open Grassmann.Pseudorandom.Fourier.NormalForm
namespace NormalForm

open scoped BigOperators

open Boolean

noncomputable section

universe u

/--
Section 5.5 block counts and coordinate equivalences for a positive-normal
common-ambient representative.

The block counts are the paper's `|g|, |r|, |v|, …, |Ψ7b|`. The three
equivalences are the Section 5.5 coordinates: `ambientCoordEquiv` (from `AmbientBlocks`)
identifies the ambient `Fin d` with the assembled ambient blocks `CleanKAmbientSplitIndex`,
and `thirdRowEquiv`/`secondRowEquiv` identify the `i` rows of `M₃`/`M₂` with the
assembled third/second input blocks.
-/
structure Blocks {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    extends AmbientBlocks A where
  thirdRowEquiv :
    Fin i ≃
      ThirdInputRowsIndex g (n0 + n1 + n3) sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
  secondRowEquiv :
    Fin i ≃
      SecondInputRowsIndex g (n0 + n2 + n3) v d0Left d0Right delta1 deltaTail
        omega1 omega2 w sigma1 sigma3 phi5 psi7a psi7b

/-- Total removed-row count `|r| = n0 + n1 + n2 + n3`. -/
abbrev Blocks.rRows {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : Blocks A) : ℕ :=
  H.n0 + H.n1 + H.n2 + H.n3

/-- Number of removed rows present in the third matrix, `|r(3)| = n0 + n1 + n3`. -/
abbrev Blocks.r3 {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : Blocks A) : ℕ :=
  H.n0 + H.n1 + H.n3

/-- Number of removed rows present in the second matrix, `|r(2)| = n0 + n2 + n3`. -/
abbrev Blocks.r2 {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : Blocks A) : ℕ :=
  H.n0 + H.n2 + H.n3

/-- The concrete three-wise removed-row list associated to matrix `s`. -/
abbrev Blocks.removedRows {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : Blocks A) (s : Fin 4) :
    Finset (ThreeWiseRemovedIndex H.n0 H.n1 H.n2 H.n3) :=
  threeWiseRemovedPresent (n0 := H.n0) (n1 := H.n1) (n2 := H.n2)
    (n3 := H.n3) s

/-- The removed-row difference count `|r(1) \ r(3)|`. -/
abbrev Blocks.r13 {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : Blocks A) : ℕ :=
  (H.removedRows 0 \ H.removedRows 2).card

/-- The removed-row difference count `|r(4) \ r(2)|`. -/
abbrev Blocks.r24 {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : Blocks A) : ℕ :=
  (H.removedRows 3 \ H.removedRows 1).card

/-- The paper count `|r(1) \ r(3)|` is the `n2` block. -/
theorem Blocks.r13_eq_n2 {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : Blocks A) :
    H.r13 = H.n2 := by
  dsimp [Blocks.r13, Blocks.removedRows]
  exact threeWiseRemovedPresent_card_sdiff_0_2

/-- The paper count `|r(4) \ r(2)|` is the `n1` block. -/
theorem Blocks.r24_eq_n1 {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : Blocks A) :
    H.r24 = H.n1 := by
  dsimp [Blocks.r24, Blocks.removedRows]
  exact threeWiseRemovedPresent_card_sdiff_3_1

/-- Assemble the Section 5.5 block data from the ambient blocks and the row coordinates. -/
def Blocks.ofCoordinates {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : AmbientBlocks A)
    (R : RowCoordinates H) :
    Blocks A where
  toAmbientBlocks := H
  thirdRowEquiv := R.thirdRowEquiv
  secondRowEquiv := R.secondRowEquiv

/--
The ambient dimension identity `d = |g| + |r| + …` (paper Lemma 7.1), from the
ambient coordinate equivalence.
-/
theorem Blocks.ambientDim {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : Blocks A) :
    FourWiseGeneral.ambientDim H.g (H.n0 + H.n1 + H.n2 + H.n3) H.v H.d0Left
        H.d0Right H.delta1 H.deltaTail H.omega1 H.omega2 H.gamma H.gammaBar H.w
        H.sigma1 H.sigma2 H.sigma3 H.sigma4 H.phi5 H.phi6 H.psi7a H.psi7b =
      FullRowRankMap.fourRowSpaceDim A := by
  rw [← card_cleanKAmbientSplitIndex_eq_ambientDim_of_hpsi H.hpsi,
    ← Fintype.card_congr H.ambientCoordEquiv, Fintype.card_fin]

/--
The third-input row-count identity `|M₃ rows| = i` (paper Lemma 7.4), from the
third input-row coordinate equivalence.
-/
theorem Blocks.thirdRowCount {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : Blocks A) :
    FourWiseGeneral.thirdInputRows H.g (H.n0 + H.n1 + H.n3) H.sigma1 H.sigma2
        H.sigma3 H.sigma4 H.d0Left H.d0Right H.delta1 H.deltaTail H.omega1
        H.omega2 H.gamma H.gammaBar H.w =
      i := by
  simpa [FourWiseGeneral.thirdInputRows] using
    (Fintype.card_congr H.thirdRowEquiv).symm

/--
The second-input row-count identity `|M₂ rows| = i` (paper Lemma 7.4), from the
second input-row coordinate equivalence.
-/
theorem Blocks.secondRowCount {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : Blocks A) :
    FourWiseGeneral.secondInputRows H.g (H.n0 + H.n2 + H.n3) H.v H.d0Left
        H.d0Right H.delta1 H.deltaTail H.omega1 H.omega2 H.w H.sigma1 H.sigma3
        H.phi5 H.psi7a H.psi7b =
      i := by
  simpa [FourWiseGeneral.secondInputRows] using
    (Fintype.card_congr H.secondRowEquiv).symm

/--
Lemma 7.4 row-count identity in terms of the block counts.

This is the Section 7 dimension identity before the displayed
`M₃`/`M₂` row counts are replaced by the common level `i`.
-/
theorem Blocks.termDims_add_rowCounts {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : Blocks A) :
    FourWiseGeneral.termOneDim H.r13 H.deltaTail H.omega1 H.omega2 H.v
        H.gammaBar H.sigma1 H.sigma2 H.d0Right H.psi7a H.delta1 H.phi5
        H.phi6 +
        FourWiseGeneral.thirdInputRows H.g H.r3 H.sigma1 H.sigma2 H.sigma3
          H.sigma4 H.d0Left H.d0Right H.delta1 H.deltaTail H.omega1 H.omega2
          H.gamma H.gammaBar H.w +
        FourWiseGeneral.termTwoDim H.r24 H.deltaTail H.omega1 H.omega2 H.gamma
          H.psi7b H.sigma1 H.sigma3 H.phi5 H.psi7a H.sigma2 H.sigma4
          H.phi6 H.delta1 +
        FourWiseGeneral.secondInputRows H.g H.r2 H.v H.d0Left H.d0Right
          H.delta1 H.deltaTail H.omega1 H.omega2 H.w H.sigma1 H.sigma3
          H.phi5 H.psi7a H.psi7b =
      2 * FullRowRankMap.fourRowSpaceDim A := by
  have hr13 : H.rRows = H.r3 + H.r13 := by
    rw [Blocks.r13_eq_n2 H]
    dsimp [Blocks.rRows, Blocks.r3]
    omega
  have hr24 : H.rRows = H.r2 + H.r24 := by
    rw [Blocks.r24_eq_n1 H]
    dsimp [Blocks.rRows, Blocks.r2]
    omega
  have h :=
    Fourier.Section7.term_dims_add_rows_eq_two_ambient
      (g := H.g) (rRows := H.rRows) (v := H.v) (d0Left := H.d0Left)
      (d0Right := H.d0Right) (delta1 := H.delta1) (deltaTail := H.deltaTail)
      (omega1 := H.omega1) (omega2 := H.omega2) (gamma := H.gamma)
      (gammaBar := H.gammaBar) (w := H.w) (sigma1 := H.sigma1)
      (sigma2 := H.sigma2) (sigma3 := H.sigma3) (sigma4 := H.sigma4)
      (phi5 := H.phi5) (phi6 := H.phi6) (psi7a := H.psi7a)
      (psi7b := H.psi7b) (r13 := H.r13) (r24 := H.r24) (r3 := H.r3)
      (r2 := H.r2) hr13 hr24 H.hpsi
  rw [Blocks.ambientDim H] at h
  exact h

/--
Lemma 7.4 in terms of the block counts, in the paper's displayed form:
`d₁ + i + d₂ + i = 2d`.
-/
theorem Blocks.termDims_add_level {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : Blocks A) :
    FourWiseGeneral.termOneDim H.r13 H.deltaTail H.omega1 H.omega2 H.v
        H.gammaBar H.sigma1 H.sigma2 H.d0Right H.psi7a H.delta1 H.phi5
        H.phi6 +
        i +
        (FourWiseGeneral.termTwoDim H.r24 H.deltaTail H.omega1 H.omega2
            H.gamma H.psi7b H.sigma1 H.sigma3 H.phi5 H.psi7a H.sigma2
            H.sigma4 H.phi6 H.delta1 +
          i) =
      2 * FullRowRankMap.fourRowSpaceDim A := by
  have hrows := Blocks.termDims_add_rowCounts H
  have hthird := Blocks.thirdRowCount H
  have hsecond := Blocks.secondRowCount H
  rw [hthird, hsecond] at hrows
  omega

/--
Section 5.5 block data together with a positive normal-form record for the same matrices.

The two equality fields say that the term dimensions `termOneDim` and `termTwoDim` computed
from the normal form agree with those computed from the block data; this is the agreement
Theorem 2.15 uses. Recording the term dimensions directly avoids a separate equality field
for every block.
-/
structure Carried {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) where
  carriers : Blocks A
  normalForm : NormalForm.Positive A
  termOneDim_eq :
    FourWiseGeneral.termOneDim normalForm.r13 normalForm.deltaTail
        normalForm.omega1 normalForm.omega2 normalForm.v normalForm.gammaBar
        normalForm.sigma1 normalForm.sigma2 normalForm.d0Right normalForm.psi7a
        normalForm.delta1 normalForm.phi5 normalForm.phi6 =
      FourWiseGeneral.termOneDim carriers.r13 carriers.deltaTail carriers.omega1
        carriers.omega2 carriers.v carriers.gammaBar carriers.sigma1
        carriers.sigma2 carriers.d0Right carriers.psi7a carriers.delta1
        carriers.phi5 carriers.phi6
  termTwoDim_eq :
    FourWiseGeneral.termTwoDim normalForm.r24 normalForm.deltaTail
        normalForm.omega1 normalForm.omega2 normalForm.gamma normalForm.psi7b
        normalForm.sigma1 normalForm.sigma3 normalForm.phi5 normalForm.psi7a
        normalForm.sigma2 normalForm.sigma4 normalForm.phi6 normalForm.delta1 =
      FourWiseGeneral.termTwoDim carriers.r24 carriers.deltaTail carriers.omega1
        carriers.omega2 carriers.gamma carriers.psi7b carriers.sigma1
        carriers.sigma3 carriers.phi5 carriers.psi7a carriers.sigma2
        carriers.sigma4 carriers.phi6 carriers.delta1

/-- The Section 7 ambient coordinate index type determined by the block data. -/
abbrev Carried.ambientIndex {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : Carried A) : Type :=
  AmbientIndex H.carriers.g H.carriers.rRows H.carriers.v H.carriers.d0Left
    H.carriers.d0Right H.carriers.delta1 H.carriers.deltaTail H.carriers.omega1
    H.carriers.omega2 H.carriers.gamma H.carriers.gammaBar H.carriers.w
    H.carriers.sigma1 H.carriers.sigma2 H.carriers.sigma3 H.carriers.sigma4
    H.carriers.phi5 H.carriers.phi6 H.carriers.psi7a H.carriers.psi7b

/-- The coefficient map of row `s` in the carried common-ambient representative. -/
abbrev Carried.coeffMap {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : Carried A) (s : Fin 4) :
    (Fin i → F2) →ₗ[F2] (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :=
  H.normalForm.C s

/-- Source-frequency quadruples in the paper order `(T₁,T₂,T₃,T₄)`. -/
abbrev SourceFrequencies (i : ℕ) (V : Type*) :=
  ((Fin i → V) × (Fin i → V)) × ((Fin i → V) × (Fin i → V))

/--
The coordinate equivalence
`Fin (fourRowSpaceDim A) ≃ (form18FullVariableIndex ⊕ Fin firstThree) ⊕ Fin fourwise`
obtained from the ambient `Module.Basis`.

It is not an arbitrary `Fintype.equivOfCardEq`: it is `Module.Basis.indexEquiv`
of the standard coordinate basis `Pi.basisFun` against the Section 5.1–5.2
quotient-pullback basis `ambientBasis`, so the two sides are matched through
basis vectors of the ambient module. The rest of §5.5
reorganizes only the right-hand index (a combinatorial renaming of blocks
`... ≃ CleanKAmbientSplitIndex ...`).
-/
noncomputable def ambientCoordEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Fin (FullRowRankMap.fourRowSpaceDim A) ≃
      ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) := by
  classical
  letI := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype A U
  exact (Pi.basisFun F2 (Fin (FullRowRankMap.fourRowSpaceDim A))).indexEquiv
    (ambientBasis
      A hnormal hPairDis hUsup)

end
end NormalForm
end Grassmann.Pseudorandom
