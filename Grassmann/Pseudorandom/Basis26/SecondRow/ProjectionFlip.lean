import Grassmann.Pseudorandom.Eq30.FourthStep1.GammaBarResidue
import Grassmann.Pseudorandom.Basis26.Step1SemanticShear
import Grassmann.Pseudorandom.Basis26.FirstRow.FinalPureLeft

/-!
# R2 scratch — the Step-1 `p`-pivot producer flip, compiler-validated

Validation targets for the (R2) migration plan (`R2-plan.md` in the session
scratchpad): compose `FinePartition.Step1.step1AmbientShear` into the ambient
basis layer below `Basis26.finalPureLeftAmbientReadout`.

Checked here, in order:

1. `step1FullAmbientCoefficientEquiv` — the H-parametric lift of the `p`-pivot
   shear to the full ambient index `(X ⊕ I3) ⊕ I4` (identity on the two
   intersection-kernel blocks).  This is the `data`-free clone of
   `Basis26.NormalForm.step1Form18CoefficientEquiv`.
2. `step1PAmbientBasis` — the sheared ambient basis
   `ofRepr (ambientBasis.repr.trans lift)` IS a `Module.Basis` (claim: the
   composed basis is still a basis).
3. `lcomapDomain_step1FullAmbientCoefficientEquiv` — restricting the lifted
   shear to the form-(18) full-variable block is exactly
   `step1AmbientShear`.
4. `physicalPureLeftReadout_step1PAmbientBasis` — **the exact corrected law**:
   the absolute pure-left readout through the sheared basis differs from the
   unsheared one by the numeric image of
   `step1PCorrection ∘ corePProj ∘ (form-18 restriction of ambientBasis.repr)`.
5. `step1AmbientShear_pureLeftAxisMap` / `physicalPureLeftVector_step1PAmbientBasis` —
   the shear fixes every pure-left axis vector, so the installed final
   `Gamma`/`GammaBar` physical rows are literally unchanged, and
6. `physicalPureLeftReadout_step1PAmbientBasis_vector` — the Kronecker readout
   law survives the flip verbatim.
7. `pureLeftProj_step1AmbientShear_coe_kernel` /
   `gammaBar_step1PAmbientReadout_eq_step1KernelReadout` — on the post-A.2
   fourth-row kernel the sheared readout IS
   `FinePartition.Step1.step1GammaBarKernelReadout`; with the already-proved
   `Basis26.Source.step1GammaBarKernelReadout_eq_zero_of_k4_psi_qDelta_zero`
   this is the exact content that makes
   `MainTheorem.Eq30.finalGammaBarStaticFrequency_eq_of_k4_psi_qDelta_eq`
   true by construction after the producer flip ("`step1PCorrection = 0` in
   the new coordinates": the corrected A₈/A₁₀ values are
   `pureLeftProj_step1AmbientShear_a8`/`_a10`-zero).
8. `corePProj_step1AmbientShear` / `a2Projection_step1P_then_step1Y` /
   `pureLeftProj_step1Y_then_step1P` / `corePProj_step1Y_then_step1P` — order
   coherence with the `y`-pivot shear: applying the `p`-shear FIRST (innermost,
   which is where both `basis26` insertion points put it) leaves the `y`-clause
   correction, the A.2 projection, and the `y`-absorption law all literally
   unchanged, while the composite's pure-left readout is exactly the Step-1
   `p`-readout.

Nothing here is imported by the production build.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

namespace ScratchR2

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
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
  (H : Basis26.FinePartition A hPairDis)

/-- The full ambient coefficient index of `NormalForm.ambientBasis`. -/
abbrev FullAmbientIndex : Type :=
  (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
    Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))

/-- **(1) The `H`-parametric lift of the Step-1 `p`-pivot shear** to the full
ambient coefficient index: the `data`-free clone of
`Basis26.NormalForm.step1Form18CoefficientEquiv`. -/
noncomputable def step1FullAmbientCoefficientEquiv :
    (FullAmbientIndex A (U := U) →₀ F2) ≃ₗ[F2]
      (FullAmbientIndex A (U := U) →₀ F2) := by
  let X := NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
    A U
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
      (((FinePartition.Step1.step1AmbientShear A H).prodCongr
        (LinearEquiv.refl F2 _)).trans innerSplit.symm)
  let outerSplit : (((X ⊕ I3) ⊕ I4) →₀ F2) ≃ₗ[F2]
      ((X ⊕ I3) →₀ F2) × (I4 →₀ F2) :=
    Finsupp.sumFinsuppLEquivProdFinsupp F2
  exact outerSplit.trans
    ((innerShear.prodCongr (LinearEquiv.refl F2 _)).trans outerSplit.symm)

/-- The lifted `p`-pivot shear is the identity plus the embedded pure-left
correction, read off the form-(18) full-variable block. -/
theorem step1FullAmbientCoefficientEquiv_eq_add
    (x : FullAmbientIndex A (U := U) →₀ F2) :
    step1FullAmbientCoefficientEquiv A H x =
      x + Finsupp.embDomain
        (Function.Embedding.inl.trans Function.Embedding.inl)
        (FinePartition.Step1.step1AmbientNilpotent A H
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2
            ((Finsupp.sumFinsuppLEquivProdFinsupp F2 x).1)).1)) := by
  ext ((j | j) | j)
  · simp [ScratchR2.step1FullAmbientCoefficientEquiv,
      FinePartition.Step1.step1AmbientShear,
      linearEquivIdAddOfSquareZero, Finsupp.embDomain_trans_apply]
  · simp [ScratchR2.step1FullAmbientCoefficientEquiv,
      FinePartition.Step1.step1AmbientShear,
      linearEquivIdAddOfSquareZero, Finsupp.embDomain_trans_apply]
  · simp [ScratchR2.step1FullAmbientCoefficientEquiv,
      FinePartition.Step1.step1AmbientShear,
      linearEquivIdAddOfSquareZero, Finsupp.embDomain_trans_apply]

/-- **(2) The sheared ambient basis.**  The Step-1 `p`-pivot normalised
ambient basis: the raw quotient-pullback basis with the lifted shear composed
into its coordinates.  This is the (R2) flip object. -/
noncomputable def step1PAmbientBasis :
    Module.Basis (FullAmbientIndex A (U := U)) F2
      (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :=
  Module.Basis.ofRepr
    ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.trans
      (step1FullAmbientCoefficientEquiv A H))

/-- The sheared basis representation, by construction. -/
theorem step1PAmbientBasis_repr
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :
    (step1PAmbientBasis A hnormal hUsup H).repr x =
      step1FullAmbientCoefficientEquiv A H
        ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x) := rfl

/-- The first-block component of the double `sumFinsuppLEquivProdFinsupp`
split is the `lcomapDomain` restriction along `inl ∘ inl`. -/
theorem fst_fst_sumFinsupp_eq_lcomapDomain
    (x : FullAmbientIndex A (U := U) →₀ F2) :
    ((Finsupp.sumFinsuppLEquivProdFinsupp F2
        ((Finsupp.sumFinsuppLEquivProdFinsupp F2 x).1)).1) =
      (Finsupp.lcomapDomain (R := F2) (M := F2)
        (Function.Embedding.inl.trans Function.Embedding.inl)
        (Function.Embedding.inl.trans Function.Embedding.inl).injective) x := by
  ext j
  rw [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
    Finsupp.fst_sumFinsuppLEquivProdFinsupp]
  rfl

/-- **(3) Restriction law.**  Reading the form-(18) full-variable block of the
lifted shear is exactly the Step-1 `p`-pivot shear of the restricted
coefficient. -/
theorem lcomapDomain_step1FullAmbientCoefficientEquiv
    (x : FullAmbientIndex A (U := U) →₀ F2) :
    (Finsupp.lcomapDomain (R := F2) (M := F2)
        (Function.Embedding.inl.trans Function.Embedding.inl)
        (Function.Embedding.inl.trans Function.Embedding.inl).injective)
        (step1FullAmbientCoefficientEquiv A H x) =
      FinePartition.Step1.step1AmbientShear A H
        ((Finsupp.lcomapDomain (R := F2) (M := F2)
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Function.Embedding.inl.trans Function.Embedding.inl).injective) x) := by
  rw [step1FullAmbientCoefficientEquiv_eq_add, map_add,
    Finsupp.embDomain_eq_mapDomain,
    Finsupp.leftInverse_lcomapDomain_mapDomain,
    fst_fst_sumFinsupp_eq_lcomapDomain]
  rfl

/-- **(4) The exact corrected pure-left readout law.**  The absolute final
pure-left readout through the sheared ambient basis is the unsheared readout
plus the numeric image of the Step-1 `p`-pivot absorption of the core-`p`
content. -/
theorem physicalPureLeftReadout_step1PAmbientBasis
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :
    Basis26.physicalPureLeftReadout
        (step1PAmbientBasis A hnormal hUsup H) H x =
      Basis26.physicalPureLeftReadout
          (NormalForm.ambientBasis A hnormal hPairDis hUsup) H x +
        (Finsupp.linearEquivFunOnFinite F2 F2 _)
          (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv
            A H
            (FinePartition.Step1.step1PCorrection A H
              (NormalForm.BlockCount.corePProj A U
                ((Finsupp.lcomapDomain (R := F2) (M := F2)
                  (Function.Embedding.inl.trans Function.Embedding.inl)
                  (Function.Embedding.inl.trans Function.Embedding.inl).injective)
                  ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
                    x))))) := by
  unfold Basis26.physicalPureLeftReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [step1PAmbientBasis_repr, lcomapDomain_step1FullAmbientCoefficientEquiv,
    FinePartition.Step1.pureLeftProj_step1AmbientShear, map_add, map_add]

/-- **(5a) The `p`-pivot shear fixes every pure-left axis vector**: its
core-`p` readout vanishes, so the correction is zero. -/
theorem step1AmbientShear_pureLeftAxisMap
    (v : FinePartition.FourthRowRank.PureLeftCoeff A) :
    FinePartition.Step1.step1AmbientShear A H
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U v) =
      FinePartition.A11.AmbientShear.pureLeftAxisMap A U v := by
  change FinePartition.A11.AmbientShear.pureLeftAxisMap A U v +
      FinePartition.Step1.step1AmbientNilpotent A H
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U v) = _
  rw [FinePartition.Step1.step1AmbientNilpotent, LinearMap.comp_apply,
    LinearMap.comp_apply, FinePartition.Step1.corePProj_pureLeftAxisMap]
  simp

/-- The lifted shear fixes every embedded pure-left axis vector. -/
theorem step1FullAmbientCoefficientEquiv_pureLeftAxis
    (v : FinePartition.FourthRowRank.PureLeftCoeff A) :
    step1FullAmbientCoefficientEquiv A H
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A U v)) =
      Finsupp.embDomain
        (Function.Embedding.inl.trans Function.Embedding.inl)
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U v) := by
  rw [step1FullAmbientCoefficientEquiv_eq_add,
    fst_fst_sumFinsupp_eq_lcomapDomain]
  have hrestrict :
      (Finsupp.lcomapDomain (R := F2) (M := F2)
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Function.Embedding.inl.trans Function.Embedding.inl).injective)
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl :
              NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
                A U ↪ FullAmbientIndex A (U := U))
            (FinePartition.A11.AmbientShear.pureLeftAxisMap A U v)) =
        FinePartition.A11.AmbientShear.pureLeftAxisMap A U v := by
    rw [Finsupp.embDomain_eq_mapDomain]
    exact Finsupp.leftInverse_lcomapDomain_mapDomain _ _ _
  rw [hrestrict, FinePartition.Step1.step1AmbientNilpotent,
    LinearMap.comp_apply, LinearMap.comp_apply,
    FinePartition.Step1.corePProj_pureLeftAxisMap]
  simp

/-- **(5b) The installed final `Gamma`/`GammaBar` physical rows do not move**:
the sheared and unsheared ambient bases produce the SAME physical pure-left
vectors. -/
theorem physicalPureLeftVector_step1PAmbientBasis
    (index :
      Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount A H) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount A H)) :
    Basis26.physicalPureLeftVector
        (step1PAmbientBasis A hnormal hUsup H) H index =
      Basis26.physicalPureLeftVector
        (NormalForm.ambientBasis A hnormal hPairDis hUsup) H index := by
  unfold Basis26.physicalPureLeftVector
  change ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.trans
      (step1FullAmbientCoefficientEquiv A H)).symm _ = _
  rw [LinearEquiv.symm_trans_apply]
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  exact (step1FullAmbientCoefficientEquiv_pureLeftAxis A H _).symm

/-- **(6) The Kronecker readout law survives the flip verbatim.** -/
theorem physicalPureLeftReadout_step1PAmbientBasis_vector
    (index :
      Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount A H) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount A H)) :
    Basis26.physicalPureLeftReadout
        (step1PAmbientBasis A hnormal hUsup H) H
        (Basis26.physicalPureLeftVector
          (step1PAmbientBasis A hnormal hUsup H) H index) =
      Pi.single index 1 := by
  rw [physicalPureLeftVector_step1PAmbientBasis,
    physicalPureLeftReadout_step1PAmbientBasis]
  have hcoeff :
      (Finsupp.lcomapDomain (R := F2) (M := F2)
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Function.Embedding.inl.trans Function.Embedding.inl).injective)
          ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
            (Basis26.physicalPureLeftVector
              (NormalForm.ambientBasis A hnormal hPairDis hUsup) H index)) =
        FinePartition.A11.AmbientShear.pureLeftAxisMap A U
          (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericBasis
            A H index) := by
    unfold Basis26.physicalPureLeftVector
    rw [LinearEquiv.apply_symm_apply, Finsupp.embDomain_eq_mapDomain,
      Finsupp.leftInverse_lcomapDomain_mapDomain]
  rw [hcoeff, FinePartition.Step1.corePProj_pureLeftAxisMap]
  simp only [map_zero, add_zero]
  exact Basis26.rawPureLeftAmbientReadout_vector A hnormal hUsup H index

/-- **(7a) Kernel identification.**  On the post-A.2 fourth-row kernel the
sheared pure-left readout is exactly the Step-1 normalised readout. -/
theorem pureLeftProj_step1AmbientShear_coe_kernel
    (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (FinePartition.Step1.step1AmbientShear A H
          ((x : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
              A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
              A U →₀ F2)) =
      FinePartition.Step1.step1PureLeftProjOnFourthA2Kernel A H x := by
  rw [FinePartition.Step1.pureLeftProj_step1AmbientShear]
  rfl

/-- **(7b) The sheared final `GammaBar` kernel readout IS
`step1GammaBarKernelReadout`** — the object whose guarded vanishing is already
proved (`Basis26.Source.step1GammaBarKernelReadout_eq_zero_of_k4_psi_qDelta_zero`).
This is what makes
`MainTheorem.Eq30.finalGammaBarStaticFrequency_eq_of_k4_psi_qDelta_eq` — which
is false in the *unsheared* ambient, and is now proved — true by construction
once the producer reads the sheared basis. -/
theorem gammaBar_step1PAmbientReadout_eq_step1KernelReadout
    (gammaBar :
      FinePartition.A11.FinalPureLeftBasis.FinalGammaBarIndex A
        (hPairDis := hPairDis) H)
    (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
    (FinePartition.A11.FinalPureLeftBasis.finalPureLeftBasis A H).repr
        (FinePartition.FourthRowRank.pureLeftProj A U
          (FinePartition.Step1.step1AmbientShear A H
            ((x : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                A hPairDis) :
              NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
                A U →₀ F2)))
        (Sum.inr gammaBar) =
      FinePartition.Step1.step1GammaBarKernelReadout A H gammaBar x := by
  rw [pureLeftProj_step1AmbientShear_coe_kernel]
  rfl

/-! ### (8) Order coherence with the `y`-pivot clause -/

/-- The `p`-pivot shear leaves every core-`p` readout unchanged: it writes
only into the pure-left block. -/
theorem corePProj_step1AmbientShear
    (c : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
      A U →₀ F2) :
    NormalForm.BlockCount.corePProj A U
        (FinePartition.Step1.step1AmbientShear A H c) =
      NormalForm.BlockCount.corePProj A U c := by
  change NormalForm.BlockCount.corePProj A U
      (c + FinePartition.Step1.step1AmbientNilpotent A H c) = _
  rw [map_add, FinePartition.Step1.step1AmbientNilpotent, LinearMap.comp_apply,
    FinePartition.Step1.corePProj_pureLeftAxisMap, add_zero]

/-- Applying the `p`-shear first leaves the A.2 projection of the
`y`-then-`p` composite unchanged — so the `y`-clause correction is computed
from the SAME A.2 data as before the flip. -/
theorem a2Projection_step1P_then_step1Y
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A)
    (c : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
      A U →₀ F2) :
    NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
        (FinePartition.Step1.step1YAmbientShear A U T
          (FinePartition.Step1.step1AmbientShear A H c)) =
      NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U c := by
  rw [FinePartition.Step1.a2Projection_step1YAmbientShear,
    FinePartition.Step1.a2Projection_step1AmbientShear]

/-- The composite `y ∘ p` chart's pure-left readout is exactly the Step-1
`p`-pivot readout: the `y`-clause is invisible to the pure-left block. -/
theorem pureLeftProj_step1Y_then_step1P
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A)
    (c : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
      A U →₀ F2) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (FinePartition.Step1.step1YAmbientShear A U T
          (FinePartition.Step1.step1AmbientShear A H c)) =
      FinePartition.FourthRowRank.pureLeftProj A U c +
        FinePartition.Step1.step1PCorrection A H
          (NormalForm.BlockCount.corePProj A U c) := by
  rw [FinePartition.Step1.pureLeftProj_step1YAmbientShear,
    FinePartition.Step1.pureLeftProj_step1AmbientShear]

/-- The composite `y ∘ p` chart's `y`-absorption law is EXACTLY the pre-flip
one: the `p`-shear changes neither the core-`p` readout nor the A.2 data the
`y`-correction reads. -/
theorem corePProj_step1Y_then_step1P
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A)
    (c : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
      A U →₀ F2) :
    NormalForm.BlockCount.corePProj A U
        (FinePartition.Step1.step1YAmbientShear A U T
          (FinePartition.Step1.step1AmbientShear A H c)) =
      NormalForm.BlockCount.corePProj A U c +
        T (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U c) := by
  rw [FinePartition.Step1.corePProj_step1YAmbientShear,
    corePProj_step1AmbientShear,
    FinePartition.Step1.a2Projection_step1AmbientShear]

end ScratchR2

end Grassmann.Pseudorandom
