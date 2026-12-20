import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.PsiAtoms
import Grassmann.Pseudorandom.Basis26.ThirdRow.Shear

/-!
# Third-row axes away from Psi7b

Part of the proof of the `M₃` line `M₃x = g, r(3), a, p₁+q₁, …, pₙ+qₙ, u, w` of display (26) in
§7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), which contains no `z` variable. The static `Psi7b` block holds the coordinates
`z_{Ψ₇b}` of the family `A₇b`, the kernel part of `A₇` in the Step 2 split of §5.5. The images
of the original `q` and `a` axis vectors have zero coefficient on this block after the complete
*simultaneous* basis change (the one applying the same matrix to the matched `p` and `q`
bases).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Every vector supported on the matched `q` coordinates (indexed by `a7QHeadIndex`: the split
`Δ₀` block and the four non-`Δ₀` blocks of Lemma A.3, after the `A₇` change) has zero `Psi7b`
coordinate. -/
theorem Basis26.Source.qHeadCoordinates_psi_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (q : source.sharedA2.a7QHeadIndex source.finePartition →₀ F2)
    (psi : Fin source.a7KernelCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain
          (fun j => Sum.inl (Sum.inl
            (source.sharedA2.a7QHeadTargetIndex source.finePartition j))) q)
        (Sum.inl (Sum.inr psi)) = 0 := by
  induction q using Finsupp.induction with
  | zero => simp
  | single_add j a q hj ha ih =>
      simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
        Finsupp.add_apply]
      rw [source.simultaneousStaticLiveCoordinateEquiv_single_qHead_psi A j a psi,
        ih, zero_add]

/-- The image of a `q`-axis vector under the complete basis-(26) transform has zero `Psi7b`
coefficient. -/
theorem Basis26.Source.fullBasis26_single_q_psi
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
    (q : NormalForm.BlockCount.CoreQIndex A) (a : F2)
    (psi : Fin source.a7KernelCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single
            (Sum.inl (Sum.inl (Basis26.FullQIndex A U q))) a))
        (Sum.inl (Sum.inr psi)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show Finsupp.single (Basis26.FullQIndex A U q) a =
      Basis26.fullQAxisMap A U (Finsupp.single q a) by
    ext j
    simp [Basis26.fullQAxisMap]]
  rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_qAxis]
  rw [FinePartition.SevenBlockData.a7QFullCoordinateMap,
    LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  exact source.qHeadCoordinates_psi_eq_zero A
    (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition
      (Finsupp.single q a)) psi

/-- The image of the A axis (the inclusion of the `a` variables) has zero `Psi7b` coordinate.
In the Lemma A.2 basis of the A axis, the atoms of the first three blocks `A₁, A₂, A₃` go to
single live coordinates (`cleanAAtomCoordinates`), and each `A₄` atom goes to a single live
coordinate (`a4AtomCoordinates`). -/
theorem Basis26.Source.fullBasis26_aAxis_psi_eq_zero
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
    (a : NormalForm.BlockCount.AIndex U →₀ F2)
    (psi : Fin source.a7KernelCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (Basis26.fullAAxisMap A U a)))
        (Sum.inl (Sum.inr psi)) = 0 := by
  rw [FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables]
  rw [Finsupp.embDomain_eq_mapDomain]
  let S := source.sharedA2
  let b := S.aCoordinateBasis A hnormal hUsup
  let readPsi : (NormalForm.BlockCount.AIndex U →₀ F2) →ₗ[F2] F2 :=
    (Finsupp.lapply (Sum.inl (Sum.inr psi))).comp
      ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
        ((Finsupp.lmapDomain F2 F2
          (Function.Embedding.inl.trans Function.Embedding.inl)).comp
          ((S.fullA7SimultaneousCoordinateEquiv
            source.finePartition).toLinearMap.comp
            ((S.fullBasis26CoordinateEquiv A hnormal hUsup
              source.finePartition).toLinearMap.comp
              (Basis26.fullAAxisMap A U)))))
  change readPsi a = 0
  have ha :
      a = ∑ j, (b.repr a j) • AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 j := by
    calc
      a = ∑ j, (b.repr a j) • b j := (b.sum_repr a).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show b j = AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 j by
          simp [b, S, FinePartition.SevenBlockData.aCoordinateBasis]]
  rw [ha, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul]
  suffices readPsi (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 j) = 0 by
    rw [this, smul_zero]
  rcases j with clean | a4
  · have hcoordinates := source.cleanAAtomCoordinates A hnormal hUsup clean
    have hpsi := congrArg (fun x => x (Sum.inl (Sum.inr psi))) hcoordinates
    simpa [readPsi, S, Finsupp.lapply_apply] using hpsi
  · have hcoordinates := source.a4AtomCoordinates A hnormal hUsup a4
    have hpsi := congrArg (fun x => x (Sum.inl (Sum.inr psi))) hcoordinates
    rw [Finsupp.single_eq_of_ne (by simp)] at hpsi
    simpa [readPsi, S, Finsupp.lapply_apply, AppendixA2.aFamily] using hpsi

end Grassmann.Pseudorandom
