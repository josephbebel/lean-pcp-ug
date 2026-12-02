import Grassmann.Pseudorandom.Basis26.ThirdRow.Map

/-!
# The third-row `A₄`-to-`Y` correction

The third-row map `Basis26.Source.thirdRowMap` of basis (26) equals the cleared `K₃` map
`eq29ClearedK3Map` of equation (29) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006); "cleared" means with the `σ(·)` shifts
removed, as in the proofs of Lemmas 7.2 and 7.3. The file states this in the form
`a4YShear ∘ thirdRowMap = eq29ClearedK3Map`, where `a4YShear = id + a4YCorrection` and the
correction `a4YCorrection`, which reads the live `a_{Σ₄}` coordinates of the Lemma A.2 family
`A₄ = {a_i + σ(y_{Φ₁,Φ₅})}`, is the zero map. It derives that `thirdRowMap` is injective
(`Basis26.Source.thirdRowMap_injective`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

set_option linter.unusedVariables false in
/-- The `A₄`-to-`Y` correction on live vectors: it reads the `A₄` coordinates and combines the
rows of a family indexed by `A₄`, which is the zero family. The correction is zero because Step 1
of §5.5 absorbs nothing into the `a` pivots (the `σ(y_{Φ₁,Φ₅})` term stays on the `A₄` row of
`M₄`, eq. (19)/(20)), so the third row is already the cleared map of equation (29). -/
noncomputable def Basis26.Source.a4YCorrection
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
    (source.simultaneousLiveIndex → F2) →ₗ[F2]
      (source.simultaneousLiveIndex → F2) :=
  (frequencyCombination
    (fun _ : Fin source.sharedA2.n4 =>
      (0 : source.simultaneousLiveIndex → F2))).comp
    (LinearMap.funLeft F2 F2
      (fun j : Fin source.sharedA2.n4 =>
        (Sum.inl (cleanKAYZ_A4Index j) : source.simultaneousLiveIndex)))

/-- The `A₄`-to-`Y` correction composed with the cleared `K₃` map is the combination
`frequencyCombination a4YShearRows`, the correction term of the third-row map. -/
theorem Basis26.Source.a4YCorrection_comp_k3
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
        (eq29ClearedK3Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count) =
      frequencyCombination (source.a4YShearRows A hnormal hUsup) := by
  classical
  apply LinearMap.ext
  intro w
  have hA4 (j : Fin source.sharedA2.n4) :
      eq29ClearedK3Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count w (Sum.inl (cleanKAYZ_A4Index j)) =
        w (eq29ClearedK3_A4 j) := by
    rw [← dualFrequencyAction_eq_linearMap_apply]
    simp [eq29ClearedT3, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_A4Index, eq29ClearedK3_A4]
  have hproj :
      (LinearMap.funLeft F2 F2
        (fun j : Fin source.sharedA2.n4 =>
          (Sum.inl (cleanKAYZ_A4Index j) : source.simultaneousLiveIndex)))
          (eq29ClearedK3Map source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
            source.sharedA2.n6 source.a7Rank source.a7ComplementCount
            source.delta1Count w) =
        fun j => w (eq29ClearedK3_A4 j) := by
    funext j
    rw [LinearMap.funLeft_apply]
    exact hA4 j
  funext live
  simp only [Basis26.Source.a4YCorrection, LinearMap.comp_apply]
  rw [hproj]
  simp [frequencyCombination, Fintype.linearCombination_apply,
    Basis26.Source.a4YShearRows,
    eq29ClearedK3_A4]

/-- The correction squares to zero. -/
theorem Basis26.Source.a4YCorrection_sq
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
    (x : source.simultaneousLiveIndex → F2) :
    source.a4YCorrection A hnormal hUsup
        (source.a4YCorrection A hnormal hUsup x) = 0 := by
  classical
  have hne (y : source.YIndex) (j : Fin source.sharedA2.n4) :
      source.yLiveTarget y ≠
        (Sum.inl (cleanKAYZ_A4Index j) : source.simultaneousLiveIndex) := by
    rcases y with ((y | y) | y) | y
    all_goals
      simp [Basis26.Source.yLiveTarget, Basis26.Source.a2YK1Index,
        eq29ClearedK1Target, eq29ClearedK1_Y1, eq29ClearedK1_Y2,
        eq29ClearedK1_Y5, eq29ClearedK1_Y6, cleanKAYZ_A4Index,
        cleanKAYZ_Y1Index, cleanKAYZ_Y2Index, cleanKAYZ_Y5Index,
        cleanKAYZ_Y6Index]
  have hrow (k : Fin source.sharedA2.n4) (j : Fin source.sharedA2.n4) :
      Finsupp.mapDomain source.yLiveTarget
          (source.a4ShearCoefficients A hnormal hUsup k)
          (Sum.inl (cleanKAYZ_A4Index j)) = 0 := by
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, hy⟩
    exact hne y j hy
  have hproj :
      (LinearMap.funLeft F2 F2
        (fun j : Fin source.sharedA2.n4 =>
          (Sum.inl (cleanKAYZ_A4Index j) : source.simultaneousLiveIndex)))
          (source.a4YCorrection A hnormal hUsup x) = 0 := by
    funext j
    rw [LinearMap.funLeft_apply]
    simp [Basis26.Source.a4YCorrection, frequencyCombination,
      Fintype.linearCombination_apply]
  change
    frequencyCombination
        (fun _ : Fin source.sharedA2.n4 =>
          (0 : source.simultaneousLiveIndex → F2))
        ((LinearMap.funLeft F2 F2
          (fun j : Fin source.sharedA2.n4 =>
            (Sum.inl (cleanKAYZ_A4Index j) : source.simultaneousLiveIndex)))
          (source.a4YCorrection A hnormal hUsup x)) = 0
  rw [hproj, map_zero]

/-- The `A₄`-to-`Y` shear `id + a4YCorrection` as a linear equivalence; it is an involution over
`F2`. -/
noncomputable def Basis26.Source.a4YShear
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
    (source.simultaneousLiveIndex → F2) ≃ₗ[F2]
      (source.simultaneousLiveIndex → F2) :=
  LinearEquiv.ofInvolutive
    (LinearMap.id + source.a4YCorrection A hnormal hUsup) (by
      intro x
      simp only [LinearMap.add_apply, LinearMap.id_apply, map_add]
      rw [source.a4YCorrection_sq A hnormal hUsup x]
      rw [add_zero, add_assoc, add_self_eq_zero_of_f2, add_zero])

/-- The `A₄`-to-`Y` shear composed with the third-row map is the cleared `K₃` map of
equation (29). -/
theorem Basis26.Source.a4YShear_clears_thirdRow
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
        (source.thirdRowMap A) =
      eq29ClearedK3Map source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
        source.sharedA2.n6 source.a7Rank source.a7ComplementCount
        source.delta1Count := by
  let K3 := eq29ClearedK3Map source.sharedA2.n1 source.sharedA2.n2
    source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
    source.sharedA2.n6 source.a7Rank source.a7ComplementCount
    source.delta1Count
  let correction := source.a4YCorrection A hnormal hUsup
  let remainder := frequencyCombination (source.a4YShearRows A hnormal hUsup)
  have hcorr : correction.comp K3 = remainder :=
    source.a4YCorrection_comp_k3 A hnormal hUsup
  have hthird : source.thirdRowMap A = K3 + remainder :=
    source.thirdRowMap_eq_k3Map_add_a4YShear A hnormal hUsup
  apply LinearMap.ext
  intro w
  have hcorrw : correction (K3 w) = remainder w :=
    LinearMap.congr_fun hcorr w
  have hcorrRemainder : correction (remainder w) = 0 := by
    rw [← hcorrw]
    exact source.a4YCorrection_sq A hnormal hUsup (K3 w)
  change
    ((LinearMap.id :
      (source.simultaneousLiveIndex → F2) →ₗ[F2]
        (source.simultaneousLiveIndex → F2)) + correction)
        (source.thirdRowMap A w) = K3 w
  rw [LinearMap.congr_fun hthird w]
  simp only [LinearMap.add_apply, LinearMap.id_apply, map_add]
  rw [hcorrw, hcorrRemainder]
  rw [add_zero, add_assoc, add_self_eq_zero_of_f2, add_zero]

/-- On Fourier frequencies, the `A₄`-to-`Y` shear after the third-row map acts as the cleared `K₃`
map of equation (29). -/
theorem Basis26.Source.dualFrequencyAction_a4YShear_thirdRow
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
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Eq29.ClearedK3Index source.sharedA2.n1 source.sharedA2.n2
      source.sharedA2.n3 source.sharedA2.n4 source.a7Rank
      source.a7ComplementCount source.delta1Count → V) :
    dualFrequencyAction (source.a4YShear A hnormal hUsup).toLinearMap
        (dualFrequencyAction (source.thirdRowMap A) T) =
      dualFrequencyAction
        (eq29ClearedK3Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count) T := by
  rw [dualFrequencyAction_comp]
  rw [source.a4YShear_clears_thirdRow A hnormal hUsup]

/-- The third-row map `thirdRowMap` is injective. Through the shear it reduces to the cleared
`K₃` map, which is injective on frequencies (`dualFrequencyAction_eq29ClearedK3Map_injective`). -/
theorem Basis26.Source.thirdRowMap_injective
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
    Function.Injective (source.thirdRowMap A) := by
  intro x y hxy
  apply dualFrequencyAction_eq29ClearedK3Map_injective
    source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
    source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
    source.a7Rank source.a7ComplementCount source.delta1Count
  rw [← source.dualFrequencyAction_a4YShear_thirdRow A hnormal hUsup x]
  rw [← source.dualFrequencyAction_a4YShear_thirdRow A hnormal hUsup y]
  congr 1
  rw [dualFrequencyAction_eq_linearMap_apply,
    dualFrequencyAction_eq_linearMap_apply, hxy]

end Grassmann.Pseudorandom
