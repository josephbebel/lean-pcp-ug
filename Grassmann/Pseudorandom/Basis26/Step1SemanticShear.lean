import Grassmann.Pseudorandom.FinePartition.Step1.PPivotShear
import Grassmann.Pseudorandom.Basis26.FirstRowSupport.PureLeftShear
import Grassmann.Pseudorandom.Basis26.FirstRowSupport.PsiAtoms
import Grassmann.Pseudorandom.Basis26.FirstRowSupport.A11Delta
import Grassmann.Pseudorandom.Basis26.Genuine.LiveComparison
import Grassmann.Pseudorandom.Basis26.KernelBlockExtension
import Mathlib.LinearAlgebra.Finsupp.SumProd

/-!
# The Step-1 shear in basis-(26) coordinates

Step 1 of Section 5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006) changes the form-(18) coefficient space by the
simultaneous `p`-pivot shear, which absorbs the pure-left variables `u` into the `p` pivots.
This file conjugates that shear into the semantic basis-(26) coordinates, the static/live index
`data.source.simultaneousSplitIndex` of basis (26)
(`Basis26.NormalForm.step1SemanticCoefficientEquiv`, and its version on functions
`step1SemanticCoefficientEquivFun`).

The resulting automorphism is triangular: it fixes every live coefficient (the variables of the
`K₁ … K₄` expansion of §7), every `Psi7b` coefficient (the `z_{Ψ₇b}` pivots of `A₇b`) and every
private-`Δ` coefficient (the `p` and `q` copies of `Δtail = Δ₂ ∪ … ∪ Δ_m`), and restricts to an
automorphism of the static block (`Basis26.NormalForm.step1SemanticStaticCoefficientEquiv`). The
reason is that the shear adds pure-left corrections, which are supported on static coordinates.
This is used to transport partial Fourier squares through Step 1.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The Step-1 `p`-pivot shear on the form-(18) coefficient space, extended by the identity on the
two intersection summands. -/
noncomputable def Basis26.NormalForm.step1Form18CoefficientEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (data.form18BasisIndex →₀ F2) ≃ₗ[F2]
      (data.form18BasisIndex →₀ F2) := by
  let X := NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
    A data.U
  let I3 := Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
  let I4 := Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
  let innerSplit : ((X ⊕ I3) →₀ F2) ≃ₗ[F2]
      (X →₀ F2) × (I3 →₀ F2) :=
    Finsupp.sumFinsuppLEquivProdFinsupp F2
  let innerShear : ((X ⊕ I3) →₀ F2) ≃ₗ[F2]
      ((X ⊕ I3) →₀ F2) :=
    innerSplit.trans
      (((FinePartition.Step1.step1AmbientShear A
          data.source.finePartition).prodCongr (LinearEquiv.refl F2 _)).trans
        innerSplit.symm)
  let outerSplit : (((X ⊕ I3) ⊕ I4) →₀ F2) ≃ₗ[F2]
      ((X ⊕ I3) →₀ F2) × (I4 →₀ F2) :=
    Finsupp.sumFinsuppLEquivProdFinsupp F2
  exact outerSplit.trans
    ((innerShear.prodCongr (LinearEquiv.refl F2 _)).trans outerSplit.symm)

/-- The extended form-(18) Step-1 map is the identity plus the embedded
pure-left correction on the generated first-three block. -/
theorem Basis26.NormalForm.step1Form18CoefficientEquiv_eq_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (x : data.form18BasisIndex →₀ F2) :
    data.step1Form18CoefficientEquiv x =
      x + Finsupp.embDomain
        (Function.Embedding.inl.trans Function.Embedding.inl)
        (FinePartition.Step1.step1AmbientNilpotent A
          data.source.finePartition
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2
            ((Finsupp.sumFinsuppLEquivProdFinsupp F2 x).1)).1)) := by
  ext ((j | j) | j)
  · simp [Basis26.NormalForm.step1Form18CoefficientEquiv,
      FinePartition.Step1.step1AmbientShear,
      linearEquivIdAddOfSquareZero, Finsupp.embDomain_trans_apply]
  · simp [Basis26.NormalForm.step1Form18CoefficientEquiv,
      FinePartition.Step1.step1AmbientShear,
      linearEquivIdAddOfSquareZero, Finsupp.embDomain_trans_apply]
  · simp [Basis26.NormalForm.step1Form18CoefficientEquiv,
      FinePartition.Step1.step1AmbientShear,
      linearEquivIdAddOfSquareZero, Finsupp.embDomain_trans_apply]

/-- Every pure-left correction is supported on semantic static coordinates. -/
theorem Basis26.NormalForm.basis26CoordinateChange_pureLeftAxis_live_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (x : FinePartition.FourthRowRank.PureLeftCoeff A)
    (live : data.source.simultaneousLiveIndex) :
    data.basis26CoordinateChange
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A data.U x))
        (Sum.inr live) = 0 := by
  rw [Basis26.NormalForm.basis26CoordinateChange, LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1AmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_pureLeftAxis,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply]
  have h := data.source.a7LiveCoordinate_ambientShear_pureLeft_eq_zero
    A data.hnormal data.hUsup x live
  rw [Basis26.Source.a7LiveCoordinate] at h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply] at h
  rw [Finsupp.embDomain_eq_mapDomain]
  exact h

/-- A pure-left Step-1 correction has no semantic `Psi7b` coordinate. -/
theorem Basis26.NormalForm.basis26CoordinateChange_pureLeftAxis_psi_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (x : FinePartition.FourthRowRank.PureLeftCoeff A)
    (psi : Fin data.source.a7KernelCount) :
    data.basis26CoordinateChange
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A data.U x))
        (Sum.inl (Sum.inr psi)) = 0 := by
  rw [Basis26.NormalForm.basis26CoordinateChange, LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1AmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_pureLeftAxis,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply]
  have h := data.source.a7PsiCoordinate_pureLeftAxis_eq_zero
    A data.hnormal data.hUsup x psi
  rw [Basis26.Source.a7PsiCoordinate] at h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply] at h
  rw [Finsupp.embDomain_eq_mapDomain]
  rw [FinePartition.A11.AmbientShear.fineA11AmbientShear_apply]
  simpa only [Finsupp.lapply_apply] using h

/-- A pure-left Step-1 correction has no semantic private-`Δ` coordinate. -/
theorem Basis26.NormalForm.basis26CoordinateChange_pureLeftAxis_privateDelta_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (x : FinePartition.FourthRowRank.PureLeftCoeff A)
    (slot : Fin data.source.deltaTailCount ⊕
      Fin data.source.deltaTailCount) :
    data.basis26CoordinateChange
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A data.U x))
        (Sum.inl (data.source.privateDeltaStaticIndex A slot)) = 0 := by
  rw [Basis26.NormalForm.basis26CoordinateChange, LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1AmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_pureLeftAxis,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply]
  have h := data.source.pureLeftAxis_privateDelta_eq_zero
    A data.hnormal data.hUsup x slot
  rw [Basis26.Source.privateDeltaReadout] at h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply] at h
  rw [Finsupp.embDomain_eq_mapDomain]
  rw [FinePartition.A11.AmbientShear.fineA11AmbientShear_apply]
  simpa only [Finsupp.lapply_apply] using h

/-- The Step-1 shear conjugated into the semantic basis-(26) coordinates, as a linear
automorphism of finitely supported coefficient vectors. -/
noncomputable def Basis26.NormalForm.step1SemanticCoefficientEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (data.source.simultaneousSplitIndex A →₀ F2) ≃ₗ[F2]
      (data.source.simultaneousSplitIndex A →₀ F2) :=
  data.basis26CoordinateChange.symm.trans
    (data.step1Form18CoefficientEquiv.trans data.basis26CoordinateChange)

/-- The Step-1 semantic shear fixes every live coefficient. -/
theorem Basis26.NormalForm.step1SemanticCoefficientEquiv_live
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (coefficient : data.source.simultaneousSplitIndex A →₀ F2)
    (live : data.source.simultaneousLiveIndex) :
    data.step1SemanticCoefficientEquiv coefficient (Sum.inr live) =
      coefficient (Sum.inr live) := by
  let raw := data.basis26CoordinateChange.symm coefficient
  change data.basis26CoordinateChange
      (data.step1Form18CoefficientEquiv raw) (Sum.inr live) = _
  rw [data.step1Form18CoefficientEquiv_eq_add]
  rw [map_add, Finsupp.add_apply]
  have hcorrection :
      data.basis26CoordinateChange
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (FinePartition.Step1.step1AmbientNilpotent A
              data.source.finePartition
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                ((Finsupp.sumFinsuppLEquivProdFinsupp F2 raw).1)).1)))
          (Sum.inr live) = 0 := by
    simpa [FinePartition.Step1.step1AmbientNilpotent] using
      data.basis26CoordinateChange_pureLeftAxis_live_eq_zero
        (FinePartition.Step1.step1PCorrection A data.source.finePartition
          (NormalForm.BlockCount.corePProj A data.U
            ((Finsupp.sumFinsuppLEquivProdFinsupp F2
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2 raw).1)).1))) live
  rw [hcorrection, add_zero]
  exact congrArg (fun value => value (Sum.inr live))
    (data.basis26CoordinateChange.apply_symm_apply coefficient)

/-- Step 1 fixes every semantic `Psi7b` coefficient. -/
theorem Basis26.NormalForm.step1SemanticCoefficientEquiv_psi
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (coefficient : data.source.simultaneousSplitIndex A →₀ F2)
    (psi : Fin data.source.a7KernelCount) :
    data.step1SemanticCoefficientEquiv coefficient
        (Sum.inl (Sum.inr psi)) =
      coefficient (Sum.inl (Sum.inr psi)) := by
  let raw := data.basis26CoordinateChange.symm coefficient
  change data.basis26CoordinateChange
      (data.step1Form18CoefficientEquiv raw) (Sum.inl (Sum.inr psi)) = _
  rw [data.step1Form18CoefficientEquiv_eq_add]
  rw [map_add, Finsupp.add_apply]
  have hcorrection :
      data.basis26CoordinateChange
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (FinePartition.Step1.step1AmbientNilpotent A
              data.source.finePartition
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                ((Finsupp.sumFinsuppLEquivProdFinsupp F2 raw).1)).1)))
          (Sum.inl (Sum.inr psi)) = 0 := by
    simpa [FinePartition.Step1.step1AmbientNilpotent] using
      data.basis26CoordinateChange_pureLeftAxis_psi_eq_zero
        (FinePartition.Step1.step1PCorrection A data.source.finePartition
          (NormalForm.BlockCount.corePProj A data.U
            ((Finsupp.sumFinsuppLEquivProdFinsupp F2
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2 raw).1)).1))) psi
  rw [hcorrection, add_zero]
  exact congrArg (fun value => value (Sum.inl (Sum.inr psi)))
    (data.basis26CoordinateChange.apply_symm_apply coefficient)

/-- Step 1 fixes every semantic private-`Δ` coefficient. -/
theorem Basis26.NormalForm.step1SemanticCoefficientEquiv_privateDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (coefficient : data.source.simultaneousSplitIndex A →₀ F2)
    (slot : Fin data.source.deltaTailCount ⊕
      Fin data.source.deltaTailCount) :
    data.step1SemanticCoefficientEquiv coefficient
        (Sum.inl (data.source.privateDeltaStaticIndex A slot)) =
      coefficient (Sum.inl (data.source.privateDeltaStaticIndex A slot)) := by
  let raw := data.basis26CoordinateChange.symm coefficient
  change data.basis26CoordinateChange
      (data.step1Form18CoefficientEquiv raw)
        (Sum.inl (data.source.privateDeltaStaticIndex A slot)) = _
  rw [data.step1Form18CoefficientEquiv_eq_add]
  rw [map_add, Finsupp.add_apply]
  have hcorrection :
      data.basis26CoordinateChange
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (FinePartition.Step1.step1AmbientNilpotent A
              data.source.finePartition
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                ((Finsupp.sumFinsuppLEquivProdFinsupp F2 raw).1)).1)))
          (Sum.inl (data.source.privateDeltaStaticIndex A slot)) = 0 := by
    simpa [FinePartition.Step1.step1AmbientNilpotent] using
      data.basis26CoordinateChange_pureLeftAxis_privateDelta_eq_zero
        (FinePartition.Step1.step1PCorrection A data.source.finePartition
          (NormalForm.BlockCount.corePProj A data.U
            ((Finsupp.sumFinsuppLEquivProdFinsupp F2
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2 raw).1)).1))) slot
  rw [hcorrection, add_zero]
  exact congrArg
    (fun value => value
      (Sum.inl (data.source.privateDeltaStaticIndex A slot)))
    (data.basis26CoordinateChange.apply_symm_apply coefficient)

/-- The Step-1 semantic shear as a linear automorphism of all functions on the basis-(26) index
(the form used for tuple assignments and Fourier frequencies). -/
noncomputable def Basis26.NormalForm.step1SemanticCoefficientEquivFun
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (data.source.simultaneousSplitIndex A → F2) ≃ₗ[F2]
      (data.source.simultaneousSplitIndex A → F2) :=
  (Finsupp.linearEquivFunOnFinite F2 F2
      (data.source.simultaneousSplitIndex A)).symm.trans
    (data.step1SemanticCoefficientEquiv.trans
      (Finsupp.linearEquivFunOnFinite F2 F2
        (data.source.simultaneousSplitIndex A)))

/-- The Step-1 semantic shear on functions fixes every live coefficient. -/
theorem Basis26.NormalForm.step1SemanticCoefficientEquivFun_live
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (coefficient : data.source.simultaneousSplitIndex A → F2)
    (live : data.source.simultaneousLiveIndex) :
    data.step1SemanticCoefficientEquivFun coefficient (Sum.inr live) =
      coefficient (Sum.inr live) := by
  change data.step1SemanticCoefficientEquiv
      ((Finsupp.linearEquivFunOnFinite F2 F2
        (data.source.simultaneousSplitIndex A)).symm coefficient)
        (Sum.inr live) = _
  rw [data.step1SemanticCoefficientEquiv_live]
  rfl

/-- The Step-1 semantic shear on functions fixes every `Psi7b` coefficient. -/
theorem Basis26.NormalForm.step1SemanticCoefficientEquivFun_psi
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (coefficient : data.source.simultaneousSplitIndex A → F2)
    (psi : Fin data.source.a7KernelCount) :
    data.step1SemanticCoefficientEquivFun coefficient
        (Sum.inl (Sum.inr psi)) =
      coefficient (Sum.inl (Sum.inr psi)) := by
  change data.step1SemanticCoefficientEquiv
      ((Finsupp.linearEquivFunOnFinite F2 F2
        (data.source.simultaneousSplitIndex A)).symm coefficient)
        (Sum.inl (Sum.inr psi)) = _
  rw [data.step1SemanticCoefficientEquiv_psi]
  rfl

/-- The Step-1 semantic shear on functions fixes every private-`Δ` coefficient. -/
theorem Basis26.NormalForm.step1SemanticCoefficientEquivFun_privateDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (coefficient : data.source.simultaneousSplitIndex A → F2)
    (slot : Fin data.source.deltaTailCount ⊕
      Fin data.source.deltaTailCount) :
    data.step1SemanticCoefficientEquivFun coefficient
        (Sum.inl (data.source.privateDeltaStaticIndex A slot)) =
      coefficient (Sum.inl (data.source.privateDeltaStaticIndex A slot)) := by
  change data.step1SemanticCoefficientEquiv
      ((Finsupp.linearEquivFunOnFinite F2 F2
        (data.source.simultaneousSplitIndex A)).symm coefficient)
        (Sum.inl (data.source.privateDeltaStaticIndex A slot)) = _
  rw [data.step1SemanticCoefficientEquiv_privateDelta]
  rfl

/-- The inverse Step-1 semantic shear also fixes every live coefficient. -/
theorem Basis26.NormalForm.step1SemanticCoefficientEquivFun_symm_live
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (coefficient : data.source.simultaneousSplitIndex A → F2)
    (live : data.source.simultaneousLiveIndex) :
    data.step1SemanticCoefficientEquivFun.symm coefficient (Sum.inr live) =
      coefficient (Sum.inr live) := by
  have h := data.step1SemanticCoefficientEquivFun_live
    (data.step1SemanticCoefficientEquivFun.symm coefficient) live
  rw [data.step1SemanticCoefficientEquivFun.apply_symm_apply] at h
  exact h.symm

/-- A linear equivalence of a sum-coordinate function space that fixes every
right coordinate restricts to a linear equivalence of the left block. -/
noncomputable def leftBlockLinearEquivOfRightFixed
    {Static Live : Type*}
    (E : (Static ⊕ Live → F2) ≃ₗ[F2] (Static ⊕ Live → F2))
    (hE : ∀ coefficient live,
      E coefficient (Sum.inr live) = coefficient (Sum.inr live))
    (hEsymm : ∀ coefficient live,
      E.symm coefficient (Sum.inr live) = coefficient (Sum.inr live)) :
    (Static → F2) ≃ₗ[F2] (Static → F2) := by
  let embed : (Static → F2) →ₗ[F2] (Static ⊕ Live → F2) :=
    { toFun := fun static => Sum.elim static 0
      map_add' := by
        intro first second
        funext coordinate
        cases coordinate <;> rfl
      map_smul' := by
        intro scalar static
        funext coordinate
        cases coordinate <;> simp }
  let restrict : (Static ⊕ Live → F2) →ₗ[F2] (Static → F2) :=
    LinearMap.funLeft F2 F2 Sum.inl
  let forward := restrict.comp (E.toLinearMap.comp embed)
  let inverse := restrict.comp (E.symm.toLinearMap.comp embed)
  exact LinearEquiv.ofLinearMap forward inverse
    (by
      apply LinearMap.ext
      intro static
      have hinverse : embed (inverse static) = E.symm (embed static) := by
        funext coordinate
        rcases coordinate with coordinate | coordinate
        · rfl
        · change 0 = E.symm (embed static) (Sum.inr coordinate)
          rw [hEsymm]
          rfl
      funext coordinate
      change E (embed (inverse static)) (Sum.inl coordinate) =
        static coordinate
      rw [hinverse, E.apply_symm_apply]
      rfl)
    (by
      apply LinearMap.ext
      intro static
      have hforward : embed (forward static) = E (embed static) := by
        funext coordinate
        rcases coordinate with coordinate | coordinate
        · rfl
        · change 0 = E (embed static) (Sum.inr coordinate)
          rw [hE]
          rfl
      funext coordinate
      change E.symm (embed (forward static)) (Sum.inl coordinate) =
        static coordinate
      rw [hforward, E.symm_apply_apply]
      rfl)

@[simp] theorem leftBlockLinearEquivOfRightFixed_apply
    {Static Live : Type*}
    (E : (Static ⊕ Live → F2) ≃ₗ[F2] (Static ⊕ Live → F2))
    (hE : ∀ coefficient live,
      E coefficient (Sum.inr live) = coefficient (Sum.inr live))
    (hEsymm : ∀ coefficient live,
      E.symm coefficient (Sum.inr live) = coefficient (Sum.inr live))
    (coefficient : Static → F2) (static : Static) :
    leftBlockLinearEquivOfRightFixed E hE hEsymm coefficient static =
      E (Sum.elim coefficient 0) (Sum.inl static) := by
  rfl

/-- The automorphism of the static coefficient block induced by the Step-1 semantic shear (which
fixes every live coordinate), via `leftBlockLinearEquivOfRightFixed`. -/
noncomputable def Basis26.NormalForm.step1SemanticStaticCoefficientEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (data.source.simultaneousStaticIndex A → F2) ≃ₗ[F2]
      (data.source.simultaneousStaticIndex A → F2) :=
  leftBlockLinearEquivOfRightFixed
    data.step1SemanticCoefficientEquivFun
    data.step1SemanticCoefficientEquivFun_live
    data.step1SemanticCoefficientEquivFun_symm_live

end Grassmann.Pseudorandom
