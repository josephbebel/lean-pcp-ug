import Grassmann.Pseudorandom.Basis26.FirstRow.YRange
import Grassmann.Pseudorandom.Basis26.GraphBasis

/-!
# Y-copy transport through the A₇ shear

In the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), the original first-row `y` axis occupies four
cleaned coordinate blocks `Y1, Y2, Y5, Y6`: the `y` coordinates `y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆}`
of the Lemma A.2 blocks, which form the `y` part of the live block `K₁` of §7. This file shows
that both the A₇ coefficient shear (the §5.5 Step 2 change of coordinates that splits `A₇` into
`A₇a` and `A₇b`) and its simultaneous `q`-side refinement (the same change of the `p_{Δ₀}`
coordinates repeated on `q_{Δ₀}`, so that `pᵢ + qᵢ` stays in `M₃`) fix each of these coordinate
vectors.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The four Y copies `Y1, Y2, Y5, Y6` of the original `y` axis, as indices of the cleaned
`a`/`y`/`z` coordinate block `CleanKAYZCopiesIndex`. -/
def FinePartition.SevenBlockData.a2YCleanTargetIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :
    (((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n5) ⊕ Fin S.n6) →
      CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6
  | Sum.inl (Sum.inl (Sum.inl y1)) => cleanKAYZ_Y1Index y1
  | Sum.inl (Sum.inl (Sum.inr y2)) => cleanKAYZ_Y2Index y2
  | Sum.inl (Sum.inr y5) => cleanKAYZ_Y5Index y5
  | Sum.inr y6 => cleanKAYZ_Y6Index y6

/-- The Lemma A.2 target of every original `y` coordinate lies in the cleaned `a`/`y`/`z`
block, never in the seventh (`A₇`) block. -/
theorem FinePartition.SevenBlockData.a2YTargetIndex_eq_clean
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (j : (((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n5) ⊕ Fin S.n6)) :
    S.a2YTargetIndex j = Sum.inl (S.a2YCleanTargetIndex j) := by
  rcases j with ((y1 | y2) | y5) | y6 <;> rfl

/-- A Y copy as an index of the post-A₇ coefficient index `S.fullA7CoefficientIndex H`. -/
def FinePartition.SevenBlockData.a7YTargetIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : (((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n5) ⊕ Fin S.n6)) :
    S.fullA7CoefficientIndex H :=
  Sum.inl (Sum.inr (S.a2YCleanTargetIndex j))

/-- The A₇ coefficient shear fixes the standard basis vector at every Y copy. -/
theorem FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_single_yTarget
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : (((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n5) ⊕ Fin S.n6)) (a : F2) :
    S.a7MatchedCoordinateEquiv H
        (Finsupp.single (Sum.inr (S.a2YTargetIndex j)) a) =
      Finsupp.single (S.a7YTargetIndex H j) a := by
  rw [S.a2YTargetIndex_eq_clean]
  rw [FinePartition.SevenBlockData.a7MatchedCoordinateEquiv,
    LinearEquiv.trans_apply, Finsupp.domLCongr_single]
  change
    ((Finsupp.sumFinsuppLEquivProdFinsupp F2).trans
      (((LinearEquiv.refl F2 _).prodCongr
        ((Finsupp.sumFinsuppLEquivProdFinsupp F2).trans
          (S.a7CoefficientCoordinateEquiv H))).trans
            (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm))
      (Finsupp.single (Sum.inl (Sum.inr (S.a2YCleanTargetIndex j))) a) = _
  rw [LinearEquiv.trans_apply, Basis26.sumFinsuppEquiv_single_left,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, map_zero,
    Basis26.sumFinsuppEquiv_symm_single_left]
  rfl

/-- A Y copy as an index of `S.fullA7SimultaneousCoefficientIndex H`, the coefficient index
after the simultaneous `q`-side A₇ refinement. -/
def FinePartition.SevenBlockData.a7SimultaneousYTargetIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : (((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n5) ⊕ Fin S.n6)) :
    S.fullA7SimultaneousCoefficientIndex H :=
  Sum.inl (Sum.inl (Sum.inr (S.a2YCleanTargetIndex j)))

/-- The simultaneous `q`-side A₇ refinement also fixes the standard basis vector at every Y
copy. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_yTarget
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : (((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n5) ⊕ Fin S.n6)) (a : F2) :
    S.fullA7SimultaneousCoordinateEquiv H
        (Finsupp.single (S.a7YTargetIndex H j) a) =
      Finsupp.single (S.a7SimultaneousYTargetIndex H j) a := by
  apply Basis26.refineLeftFinsuppEquiv_single_left
  apply Basis26.isolateAndRefineRightFinsuppEquiv_single_left
  rfl

end Grassmann.Pseudorandom
