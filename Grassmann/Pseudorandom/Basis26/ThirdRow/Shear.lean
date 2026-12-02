import Grassmann.Pseudorandom.Basis26.FirstRow.K1Atoms
import Grassmann.Pseudorandom.Basis26.ThirdRow.ACoordinates

/-!
# The third-row `A₄` coordinates and the `sigma4` data

In the basis-(26) construction of §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), this file records the `y`-coordinate data
attached to the Lemma A.2 block `A₄ = {a_i + σ(y_{Φ₁,Φ₅})}`: the four `Y` blocks
`Basis26.Source.YIndex` (the `y` pivots on `Φ₁, Φ₂, Φ₅, Φ₆`), their live coordinates
`Basis26.Source.yLiveTarget` (live coordinates are those Fourier-expanded in (27)–(29)), the
`Y`-coordinates of the inverse Step-1 image of a `y` vector
(`Basis26.Source.step1InverseYAxisCoordinates`), and the `Y`-coefficients
`Basis26.Source.a4ShearCoefficients` of `sigma4 j`. The main result,
`Basis26.Source.a4AtomCoordinates`, shows that the `a` atom `a4 j` has the single basis-(26)
coordinate `cleanKAYZ_A4Index j`, the live coordinate `a_{Σ₄}`: Step 1 of §5.5 puts no
`σ`-correction on the `a` pivots, so the third row needs no `sigma4`-weighted `Y` correction
(the `A₄`-to-`Y` correction `Basis26.Source.a4YCorrection` is the zero map).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The index type of the four `Y` blocks `Y1, Y2, Y5, Y6` of the Lemma A.2 data, i.e. of the
`y` pivots `y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆}`. -/
abbrev Basis26.Source.YIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :=
  (((Fin source.sharedA2.n1 ⊕ Fin source.sharedA2.n2) ⊕
      Fin source.sharedA2.n5) ⊕ Fin source.sharedA2.n6)

/-- The live basis-(26) coordinate occupied by one `y` atom. -/
def Basis26.Source.yLiveTarget
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) (j : source.YIndex) :
    source.simultaneousLiveIndex :=
  eq29ClearedK1Target
    (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4)
    (source.a2YK1Index j)

/-- For a vector `y` of the `y` axis, undoing the two Step 1 shears and then applying the full
basis-(26) coordinate change and the static/live equivalence gives the live vector whose
`Y1, Y2, Y5, Y6` coordinates are the coefficients of `y` in the Lemma A.2 basis
`yCoordinateBasis`. -/
theorem Basis26.Source.step1InverseYAxisCoordinates
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    (y : NormalForm.BlockCount.YIndex A →₀ F2) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
            (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
              source.finePartition
              ((FinePartition.Step1.step1AmbientShear A source.finePartition).symm
                ((FinePartition.Step1.step1YAmbientShear A U
                    (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
                      source.finePartition)).symm
                  (Basis26.fullYAxisMap A U y)))))) =
      Finsupp.mapDomain (fun j => Sum.inr (source.yLiveTarget j))
        ((source.sharedA2.yCoordinateBasis A hnormal hUsup).repr y) := by
  let S := source.sharedA2
  let H := source.finePartition
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_yAxis,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply, Basis26.ambientShear_apply_yAxis,
    FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_yAxis,
    FinePartition.SevenBlockData.a2YCoordinateMap_eq]
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply]
  generalize hcoords : (S.yCoordinateBasis A hnormal hUsup).repr y = coords
  clear hcoords y
  induction coords using Finsupp.induction with
  | zero => simp
  | single_add j a coords hj ha ih =>
      simp only [Finsupp.mapDomain_add, map_add, ih]
      congr 1
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        S.a7MatchedCoordinateEquiv_single_yTarget H,
        S.fullA7SimultaneousCoordinateEquiv_single_yTarget H,
        Finsupp.mapDomain_single,
        Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
        Finsupp.domLCongr_single]
      change
        Finsupp.single
            (source.simultaneousStaticLiveEquiv A
              (Sum.inl (Sum.inl (S.a7SimultaneousYTargetIndex H j)))) a = _
      rw [source.simultaneousStaticLiveEquiv_apply_yTarget A,
        Finsupp.mapDomain_single]
      rfl

/-- The `Y`-coordinate coefficients of the Lemma A.2 vector `sigma4 j` (the `σ(y_{Φ₁,Φ₅})` term)
attached to the `j`-th `A₄` atom. -/
noncomputable def Basis26.Source.a4ShearCoefficients
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis) (j : Fin source.sharedA2.n4) :
    source.YIndex →₀ F2 :=
  (source.sharedA2.yCoordinateBasis A hnormal hUsup).repr
    (source.sharedA2.sigma4 j)

/-- **The fourth `a` atom is the clean `K₃` atom `A4`.**  The `a` atom `a4 j` has the single
basis-(26) live coordinate `cleanKAYZ_A4Index j`.  Step 1 of TR18-006 §5.5
absorbs nothing into the `a` pivots (the `σ(y_{Φ₁,Φ₅})` tail stays on
the `A₄` row of `M₄`, eq. (19)/(20)), so the ambient `a` family is untouched
and the third row acquires no `sigma4`-weighted `Y` correction.  This matches
equation (29)'s clean third Fourier factor `λ̂₃(W, Y, Z, B, S, D, X)`, whose
`V₃` has no `σ(·)` term. -/
theorem Basis26.Source.a4AtomCoordinates
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis) (j : Fin source.sharedA2.n4) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
            (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
              source.finePartition
              (Basis26.fullAAxisMap A U (source.sharedA2.a4 j))))) =
      Finsupp.single (Sum.inr (Sum.inl (cleanKAYZ_A4Index j))) 1 := by
  let S := source.sharedA2
  let H := source.finePartition
  have hdisplayed :
      S.fullA2DisplayedCoordinateEquiv A hnormal hUsup
          (Basis26.fullAAxisMap A U (S.a4 j)) =
        Finsupp.single (Sum.inr (Sum.inl (cleanKAYZ_A4Index j))) 1 := by
    rw [FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv,
      LinearEquiv.trans_apply,
      Basis26.fullVariableCoreThreeWayEquiv_apply_aAxis,
      LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply,
      S.a2DisplayedCoordinateEquiv_apply_a4 A hnormal hUsup]
    change
      (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
          (0, Finsupp.single (Sum.inl (cleanKAYZ_A4Index j)) 1) = _
    rw [Basis26.sumFinsuppEquiv_symm_single_right]
  have hmatched :
      S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
          (Basis26.fullAAxisMap A U (S.a4 j)) =
        Finsupp.single (Sum.inr (Sum.inl (cleanKAYZ_A4Index j))) 1 := by
    rw [FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv,
      LinearEquiv.trans_apply, hdisplayed, LinearEquiv.trans_apply,
      Basis26.sumFinsuppEquiv_single_right, LinearEquiv.trans_apply,
      LinearEquiv.prodCongr_apply, map_zero, LinearEquiv.refl_apply,
      Basis26.sumFinsuppEquiv_symm_single_right]
  have hclean := S.fullA7SimultaneousCoordinateEquiv_clean H
    (Finsupp.single (cleanKAYZ_A4Index j) 1)
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single] at hclean
  have hroute :
      source.simultaneousStaticLiveCoordinateEquiv A
          (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
            (Finsupp.single
              (Sum.inl (Sum.inl (Sum.inr (cleanKAYZ_A4Index j)))) 1)) =
        Finsupp.single (Sum.inr (Sum.inl (cleanKAYZ_A4Index j))) 1 := by
    rw [Finsupp.mapDomain_single,
      Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
      Finsupp.domLCongr_single]
    rfl
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1AmbientShear_apply_aAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1YAmbientShear_apply_aAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_aAxis,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply, Basis26.ambientShear_apply_aAxis,
    FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply, hmatched, hclean, hroute]

end Grassmann.Pseudorandom
