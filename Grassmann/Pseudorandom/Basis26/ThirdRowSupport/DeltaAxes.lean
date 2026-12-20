import Grassmann.Pseudorandom.Basis26.DeltaCoordinates
import Grassmann.Pseudorandom.Basis26.ThirdRow.Shear

/-!
# Third-row A axis on static coordinates

Part of the proof of the `M₃` line `M₃x = g, r(3), a, p₁+q₁, …, pₙ+qₙ, u, w` of display (26) in
§7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006). The *A axis* (`Basis26.fullAAxisMap`) is the inclusion of the form-(18) `a`
variables, which occur only in `M₃`. Its image lies entirely in the *live* basis-(26)
coordinates, the variables of the `K` blocks that §7 Fourier-expands; so every *static*
coordinate (one held fixed in that expansion), including the `p` and `q` copies of the private
static blocks `Δ_{[2:m]}`, `Ω₁`, `Ω₂`, vanishes on it
(`Basis26.Source.fullBasis26_aAxis_static_eq_zero`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Every static basis-(26) coordinate vanishes on the image of the A axis.
In the Lemma A.2 basis of the A axis, the atoms of the first three blocks `A₁, A₂, A₃` go to
single live coordinates of the `σ`-free (*clean*) `K₃` index (`cleanAAtomCoordinates`), and each
`A₄` atom goes to a single live coordinate (`a4AtomCoordinates`). -/
theorem Basis26.Source.fullBasis26_aAxis_static_eq_zero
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
    (static : source.simultaneousStaticIndex A) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (Basis26.fullAAxisMap A U a)))
        (Sum.inl static) = 0 := by
  rw [FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables]
  rw [Finsupp.embDomain_eq_mapDomain]
  let S := source.sharedA2
  let b := S.aCoordinateBasis A hnormal hUsup
  let readStatic : (NormalForm.BlockCount.AIndex U →₀ F2) →ₗ[F2] F2 :=
    (Finsupp.lapply (Sum.inl static)).comp
      ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
        ((Finsupp.lmapDomain F2 F2
          (Function.Embedding.inl.trans Function.Embedding.inl)).comp
          ((S.fullA7SimultaneousCoordinateEquiv
            source.finePartition).toLinearMap.comp
            ((S.fullBasis26CoordinateEquiv A hnormal hUsup
              source.finePartition).toLinearMap.comp
              (Basis26.fullAAxisMap A U)))))
  change readStatic a = 0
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
  suffices readStatic (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 j) = 0 by
    rw [this, smul_zero]
  rcases j with clean | a4
  · have hcoordinates := source.cleanAAtomCoordinates A hnormal hUsup clean
    have hstatic := congrArg (fun x => x (Sum.inl static)) hcoordinates
    simpa [readStatic, S, Finsupp.lapply_apply] using hstatic
  · have hcoordinates := source.a4AtomCoordinates A hnormal hUsup a4
    have hstatic := congrArg (fun x => x (Sum.inl static)) hcoordinates
    rw [Finsupp.single_eq_of_ne (by simp)] at hstatic
    simpa [readStatic, S, Finsupp.lapply_apply, AppendixA2.aFamily] using hstatic

end Grassmann.Pseudorandom
