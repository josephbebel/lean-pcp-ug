import Grassmann.Pseudorandom.Basis26.ThirdRow.Correction

/-!
# The third-row shear on the first two cleared maps

The `A₄`-to-`Y` shear `Basis26.Source.a4YShear` (identity plus the correction
`Basis26.Source.a4YCorrection`, which is the zero map) is used to put the third coefficient map
of equation (29) into its cleared (`σ`-free) form in the basis-(26) construction of §7 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006). Its correction reads only the live `a_{Σ₄}` coordinates of the Lemma A.2 block
`A₄`, so it vanishes on the cleared `K₁` and `K₂` maps `eq29ClearedK1Map`, `eq29ClearedK2Map`,
and the shear fixes the first two equation-(29) factors.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The `A₄`-to-`Y` correction vanishes on the cleared `K₁` map. -/
theorem Basis26.Source.a4YCorrection_comp_k1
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
    (source : Basis26.Source A hPairDis) :
    (source.a4YCorrection A hnormal hUsup).comp
        (eq29ClearedK1Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count) = 0 := by
  classical
  apply LinearMap.ext
  intro w
  have hproj :
      (LinearMap.funLeft F2 F2
        (fun j : Fin source.sharedA2.n4 =>
          (Sum.inl (cleanKAYZ_A4Index j) : source.simultaneousLiveIndex)))
          (eq29ClearedK1Map source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
            source.sharedA2.n6 source.a7Rank source.a7ComplementCount
            source.delta1Count w) = 0 := by
    funext j
    rw [LinearMap.funLeft_apply]
    rw [← dualFrequencyAction_eq_linearMap_apply]
    simp [eq29ClearedT1, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_A4Index]
  funext live
  simp only [Basis26.Source.a4YCorrection, LinearMap.comp_apply]
  rw [hproj, map_zero, Pi.zero_apply]
  change (0 : F2) = 0
  rfl

/-- The `A₄`-to-`Y` correction vanishes on the cleared `K₂` map. -/
theorem Basis26.Source.a4YCorrection_comp_k2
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
    (source : Basis26.Source A hPairDis) :
    (source.a4YCorrection A hnormal hUsup).comp
        (eq29ClearedK2Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count) = 0 := by
  classical
  apply LinearMap.ext
  intro w
  have hproj :
      (LinearMap.funLeft F2 F2
        (fun j : Fin source.sharedA2.n4 =>
          (Sum.inl (cleanKAYZ_A4Index j) : source.simultaneousLiveIndex)))
          (eq29ClearedK2Map source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
            source.sharedA2.n6 source.a7Rank source.a7ComplementCount
            source.delta1Count w) = 0 := by
    funext j
    rw [LinearMap.funLeft_apply]
    rw [← dualFrequencyAction_eq_linearMap_apply]
    simp [eq29ClearedT2, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_A4Index]
  funext live
  simp only [Basis26.Source.a4YCorrection, LinearMap.comp_apply]
  rw [hproj, map_zero, Pi.zero_apply]
  change (0 : F2) = 0
  rfl

/-- The triangular `A₄`-to-`Y` shear fixes the cleared `K₁` coefficient map. -/
theorem Basis26.Source.a4YShear_comp_k1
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
    (source : Basis26.Source A hPairDis) :
    (source.a4YShear A hnormal hUsup).toLinearMap.comp
        (eq29ClearedK1Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count) =
      eq29ClearedK1Map source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
        source.sharedA2.n6 source.a7Rank source.a7ComplementCount
        source.delta1Count := by
  apply LinearMap.ext
  intro w
  change
    (((LinearMap.id :
      (source.simultaneousLiveIndex → F2) →ₗ[F2]
        (source.simultaneousLiveIndex → F2)) +
      source.a4YCorrection A hnormal hUsup) _ = _)
  rw [LinearMap.add_apply, LinearMap.id_apply]
  have hcorr :
      source.a4YCorrection A hnormal hUsup
          (eq29ClearedK1Map source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
            source.sharedA2.n6 source.a7Rank source.a7ComplementCount
            source.delta1Count w) = 0 := by
    change
      ((source.a4YCorrection A hnormal hUsup).comp
        (eq29ClearedK1Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count)) w = 0
    rw [source.a4YCorrection_comp_k1 A hnormal hUsup]
    rfl
  rw [hcorr, add_zero]

/-- The triangular `A₄`-to-`Y` shear fixes the cleared `K₂` coefficient map. -/
theorem Basis26.Source.a4YShear_comp_k2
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
    (source : Basis26.Source A hPairDis) :
    (source.a4YShear A hnormal hUsup).toLinearMap.comp
        (eq29ClearedK2Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count) =
      eq29ClearedK2Map source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
        source.sharedA2.n6 source.a7Rank source.a7ComplementCount
        source.delta1Count := by
  apply LinearMap.ext
  intro w
  change
    (((LinearMap.id :
      (source.simultaneousLiveIndex → F2) →ₗ[F2]
        (source.simultaneousLiveIndex → F2)) +
      source.a4YCorrection A hnormal hUsup) _ = _)
  rw [LinearMap.add_apply, LinearMap.id_apply]
  have hcorr :
      source.a4YCorrection A hnormal hUsup
          (eq29ClearedK2Map source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
            source.sharedA2.n6 source.a7Rank source.a7ComplementCount
            source.delta1Count w) = 0 := by
    change
      ((source.a4YCorrection A hnormal hUsup).comp
        (eq29ClearedK2Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count)) w = 0
    rw [source.a4YCorrection_comp_k2 A hnormal hUsup]
    rfl
  rw [hcorr, add_zero]

end Grassmann.Pseudorandom
