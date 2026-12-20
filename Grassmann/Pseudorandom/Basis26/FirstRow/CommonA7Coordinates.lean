import Grassmann.Pseudorandom.Basis26.FirstRow.CommonA2

/-!
# The common-`v` axis under the A₇ coordinate changes

Part of the first row (the matrix `M₁`) of basis (26) in Khot–Minzer–Safra, *Pseudorandom sets
in Grassmann graph have near-perfect expansion* (ECCC TR18-006), §5.5, Step 2. Here `v` is the
form-(18) family common to `M₁` and `M₂`. The A₇ coordinate change is the Step 2 split of the
family `A₇ = {z_k + σ(p, u) : k ∈ Ψ₇}` along the map `z_{Ψ₇} → p_{Δ₀}`; it changes only the
`z_{Ψ₇}` and `p_{Δ₀}` coordinates, and the others form its *rest* block
(`a7CoefficientRestIndex`). The *q-side* (simultaneous) refinement repeats the change of `p_{Δ₀}`
on the matched `q_{Δ₀}` block, so that `pᵢ + qᵢ` stays in `M₃`. Both fix the `v` coordinates.
This file names the `v` index at each stage and shows that the full coordinate change
`fullBasis26CoordinateEquiv` (the Step 1 shears, the A₁₁ shear of Step 3, and the coordinate
changes of Lemmas A.2, A.3 and Step 2) maps a common-`v` coordinate vector to the coordinate
vector of the post-A₇ `v` index (`fullBasis26CoordinateEquiv_single_v`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The index of a common-`v` coordinate in `a7CoefficientRestIndex`, the coordinates that the
A₇ change of Step 2 leaves alone. -/
def FinePartition.SevenBlockData.a7CoefficientRestVIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) : S.a7CoefficientRestIndex H :=
  Sum.inl (Sum.inl v)

/-- `separateA7CoefficientIndexEquiv`, which isolates `z_{Ψ₇} ⊕ p_{Δ₀}`, sends the common-`v`
coordinate to its copy in the unchanged summand `a7CoefficientRestIndex`. -/
theorem FinePartition.SevenBlockData.separateA7CoefficientIndexEquiv_fullA2FineMatchedVIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) :
    S.separateA7CoefficientIndexEquiv H (S.fullA2FineMatchedVIndex H v) =
      Sum.inl (S.a7CoefficientRestVIndex H v) := by
  rfl

/-- The index of a common-`v` coordinate in `fullA7CoefficientIndex`, the coefficient index
after the A₇ change. -/
def FinePartition.SevenBlockData.fullA7VIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) : S.fullA7CoefficientIndex H :=
  Sum.inl (Sum.inl (Sum.inl v))

/-- The index of a common-`v` coordinate in `a7SimultaneousRestIndex`, the remainder after the
`q_{Δ₀}` block is split off. -/
def FinePartition.SevenBlockData.a7SimultaneousRestVIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) : S.a7SimultaneousRestIndex H :=
  Sum.inl (Sum.inl v)

/-- The index of a common-`v` coordinate in `fullA7SimultaneousCoefficientIndex`, the
coefficient index after the simultaneous (q-side) A₇ refinement. -/
def FinePartition.SevenBlockData.fullA7SimultaneousVIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) :
    S.fullA7SimultaneousCoefficientIndex H :=
  Sum.inl (Sum.inl (S.a7SimultaneousRestVIndex H v))

/-- Splitting off the `q_{Δ₀}` block (`separateQDelta0Equiv`) leaves the common-`v` coordinate in
the remainder `a7SimultaneousRestIndex`. -/
theorem FinePartition.SevenBlockData.separateQDelta0Equiv_a7CoefficientRestVIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) :
    S.separateQDelta0Equiv H (S.a7CoefficientRestVIndex H v) =
      Sum.inl (S.a7SimultaneousRestVIndex H v) := by
  rfl

/-- The simultaneous (q-side) A₇ refinement fixes every common-`v` coordinate vector. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_v
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) (a : F2) :
    S.fullA7SimultaneousCoordinateEquiv H
        (Finsupp.single (S.fullA7VIndex H v) a) =
      Finsupp.single (S.fullA7SimultaneousVIndex H v) a := by
  apply Basis26.refineLeftFinsuppEquiv_single_left
  apply Basis26.isolateAndRefineRightFinsuppEquiv_single_left
  rfl

/-- Extending the simultaneous A₇ refinement over the two kernel blocks of the original ambient
space preserves every common-`v` coordinate vector. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv_single_v
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) (a : F2) :
    S.fullA7SimultaneousOriginalRefinementEquiv A H
        (Finsupp.embDomain (Function.Embedding.inl.trans Function.Embedding.inl)
          (Finsupp.single (S.fullA7VIndex H v) a)) =
      Finsupp.single
        (Sum.inl (Sum.inl (S.fullA7SimultaneousVIndex H v))) a := by
  rw [Finsupp.embDomain_single,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv]
  change
    extendFinsuppLinearEquivByTwoKernelBlocks
        (S.fullA7SimultaneousCoordinateEquiv H)
        (Finsupp.single (Sum.inl (Sum.inl (S.fullA7VIndex H v))) a) = _
  rw [extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
    FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_v]
  rw [Finsupp.embDomain_single]
  rfl

/-- The full coordinate change `fullBasis26CoordinateEquiv` (Step 1 shears, the A₁₁ shear and the
Lemma A.2, A.3 and A₇ changes) maps a common-`v` coordinate vector to the coordinate vector, with
the same coefficient, of the post-A₇ `v` index `fullA7VIndex`. -/
theorem FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_single_v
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) (a : F2) :
    S.fullBasis26CoordinateEquiv A hnormal hUsup H
        (Finsupp.single (Basis26.FullVIndex A U v) a) =
      Finsupp.single (S.fullA7VIndex H v) a := by
  have ha2 :
      NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
          (Finsupp.single (Basis26.FullVIndex A U v) a) = 0 := by
    ext j
    rcases j with av | tail
    · rw [NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_a]
      simp [Basis26.FullVIndex]
    · rw [NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_tail]
      simp [Basis26.FullVIndex]
  have hstep :=
    FinePartition.Step1.step1YAmbientShear_eq_self_of_a2Projection_eq_zero A U
      (FinePartition.Step1.step1YSupportedCorrection S H) _ ha2
  have hstepZ :=
    FinePartition.Step1.step1ZAmbientShear_eq_self_of_a2Projection_eq_zero A U
      (FinePartition.Step1.step1ZSupportedCorrection S H) _ ha2
  have hstepP :
      FinePartition.Step1.step1AmbientShear A H
          (Finsupp.single (Basis26.FullVIndex A U v) a) =
        Finsupp.single (Basis26.FullVIndex A U v) a := by
    apply FinePartition.Step1.step1AmbientShear_eq_self_of_corePProj_eq_zero
    ext s
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    change (Finsupp.single (Basis26.FullVIndex A U v) a)
        (Sum.inr (Sum.inl
          (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A
            s))) = 0
    apply Finsupp.single_eq_of_ne
    simp [Basis26.FullVIndex,
      NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply, hstepP,
    LinearEquiv.trans_apply, hstep, LinearEquiv.trans_apply, hstepZ,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply, Basis26.ambientShear_single_v]
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_single_v]
  rw [FinePartition.SevenBlockData.a7MatchedCoordinateEquiv,
    LinearEquiv.trans_apply, Finsupp.domLCongr_single,
    FinePartition.SevenBlockData.separateA7CoefficientIndexEquiv_fullA2FineMatchedVIndex]
  rw [LinearEquiv.trans_apply, Basis26.sumFinsuppEquiv_single_left]
  rw [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
  simp only [LinearEquiv.refl_apply, map_zero]
  rw [Basis26.sumFinsuppEquiv_symm_single_left]
  rfl

end Grassmann.Pseudorandom
