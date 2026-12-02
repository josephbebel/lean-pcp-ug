import Grassmann.Pseudorandom.NormalForm.AmbientBasis
import Grassmann.Pseudorandom.FinePartition.Step1.PPivotShear

/-!
# The basis after the `p`-substitution of Step 1

Step 1 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), absorbs the `u` variables into the `p` pivots, i.e. substitutes
`p_i ↦ p_i + σ_i(u)` in the form-(18) variables. This happens before the §7 split of the inputs
of each `M_s` into `(L_s, J_s, K_s)` and before the refinements that lead to basis (26).
`FinePartition.Step1.step1AmbientShear` realizes that substitution as an automorphism of the
form-(18) coefficient space. This file extends it to the full coefficient index `(X ⊕ I3) ⊕ I4`
of `NormalForm.ambientBasis`, as the identity on the two intersection blocks `I3` and `I4`
(`step1FullAmbientCoefficientEquiv`), and composes it into the basis itself
(`step1PAmbientBasis`), the basis in whose coordinates the paper works after Step 1.

Its properties proved here:

* `step1FullAmbientCoefficientEquiv_eq_add`: the extended shear is the identity plus a
  correction that reads the form-(18) block and writes into the pure-left (`u`) block;
* `lcomapDomain_step1FullAmbientCoefficientEquiv`: restricted to the form-(18) block it is
  `step1AmbientShear`;
* `step1FullAmbientCoefficientEquiv_pureLeftAxis`: it fixes every pure-left axis vector;
* `step1FullAmbientCoefficientEquiv_involutive`: it is an involution;
* `step1PAmbientBasis_repr_apply_of_ne_pureLeft`: coordinates outside the pure-left block agree
  with those in `NormalForm.ambientBasis`;
* `step1PAmbientBasis_apply`: each new basis vector is the old one plus the correction applied to
  its form-(18) coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

namespace NormalForm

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
  (H :
    FinePartition.TriangularPartition
      (K := F2) (P := NormalForm.BlockCount.CoreP A)
      (Q := NormalForm.BlockCount.CoreQ A)
      (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
      (NormalForm.BlockCount.corePQBlock A hPairDis))

/-- The coefficient index of `NormalForm.ambientBasis`: the form-(18) variable index, then the
first-three intersection block, then the four-wise intersection block. -/
abbrev FullAmbientIndex : Type :=
  (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
    Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))

/-- The Step-1 `p`-substitution `FinePartition.Step1.step1AmbientShear` (for the triangular
partition `H`), extended to the full coefficient index `FullAmbientIndex` by the identity on the
two intersection blocks. It is the analogue of `Basis26.NormalForm.step1Form18CoefficientEquiv`
stated directly over `A`, `U` and `H`. -/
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
  · simp [step1FullAmbientCoefficientEquiv,
      FinePartition.Step1.step1AmbientShear,
      linearEquivIdAddOfSquareZero, Finsupp.embDomain_trans_apply]
  · simp [step1FullAmbientCoefficientEquiv,
      FinePartition.Step1.step1AmbientShear,
      linearEquivIdAddOfSquareZero, Finsupp.embDomain_trans_apply]
  · simp [step1FullAmbientCoefficientEquiv,
      FinePartition.Step1.step1AmbientShear,
      linearEquivIdAddOfSquareZero, Finsupp.embDomain_trans_apply]

/-- The basis of the original space after Step 1: `NormalForm.ambientBasis` with the extended
`p`-substitution `step1FullAmbientCoefficientEquiv` applied to its coordinates. -/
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

/-- Restricted to the form-(18) variable block, the extended shear is the Step-1
`p`-substitution `step1AmbientShear` of the restricted coefficients. -/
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

/-- The lifted shear fixes every embedded pure-left axis vector — the lift of
`FinePartition.Step1.step1AmbientShear_apply_pureLeftAxis`. -/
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

/-- The lifted shear is an involution: `id + N` with `N ∘ N = 0` squares to the
identity in characteristic two. -/
theorem step1FullAmbientCoefficientEquiv_involutive
    (x : FullAmbientIndex A (U := U) →₀ F2) :
    step1FullAmbientCoefficientEquiv A H
        (step1FullAmbientCoefficientEquiv A H x) = x := by
  have hself : ∀ w : (FullAmbientIndex A (U := U) →₀ F2), w + w = 0 := by
    intro w
    have h2 : (2 : F2) = 0 := by decide
    have h : (2 : F2) • w = (0 : F2) • w := congrArg (fun a : F2 => a • w) h2
    simpa [two_smul] using h
  have hrestrict :=
    lcomapDomain_step1FullAmbientCoefficientEquiv A H x
  have hnil :
      FinePartition.Step1.step1AmbientNilpotent A H
          (FinePartition.Step1.step1AmbientShear A H
            ((Finsupp.lcomapDomain (R := F2) (M := F2)
              (Function.Embedding.inl.trans Function.Embedding.inl)
              (Function.Embedding.inl.trans Function.Embedding.inl).injective) x)) =
        FinePartition.Step1.step1AmbientNilpotent A H
          ((Finsupp.lcomapDomain (R := F2) (M := F2)
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (Function.Embedding.inl.trans Function.Embedding.inl).injective) x) := by
    rw [FinePartition.Step1.step1AmbientNilpotent, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      FinePartition.Step1.corePProj_step1AmbientShear]
  rw [step1FullAmbientCoefficientEquiv_eq_add A H
      (step1FullAmbientCoefficientEquiv A H x),
    fst_fst_sumFinsupp_eq_lcomapDomain, hrestrict, hnil,
    step1FullAmbientCoefficientEquiv_eq_add A H x,
    fst_fst_sumFinsupp_eq_lcomapDomain, add_assoc, hself, add_zero]

/-- Outside the pure-left block, the coordinates of a vector in `step1PAmbientBasis` equal its
coordinates in `NormalForm.ambientBasis`: the `p`-substitution of Step 1 reads the core-`p` block
and writes only into the pure-left (`u`) variables. The hypothesis `hindex` has the form used by
`Basis26.finalPureLeftAmbientVector_repr_eq_zero`. -/
theorem step1PAmbientBasis_repr_apply_of_ne_pureLeft
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (index : FullAmbientIndex A (U := U))
    (hindex :
      ∀ pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A,
        index ≠ Sum.inl (Sum.inl
          (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
            A U pl))) :
    (step1PAmbientBasis A hnormal hUsup H).repr x index =
      (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x index := by
  classical
  let pureLeftEmbedding :
      NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A ↪
        NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
    ⟨FinePartition.FourthRowRank.pureLeftVariableIncl A U,
      FinePartition.FourthRowRank.pureLeftVariableIncl_injective A U⟩
  let outerEmbedding :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ↪
        FullAmbientIndex A (U := U) :=
    Function.Embedding.inl.trans Function.Embedding.inl
  have hmiss : ∀ v : FinePartition.FourthRowRank.PureLeftCoeff A,
      Finsupp.embDomain outerEmbedding
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U v) index = 0 := by
    intro v
    have hmap :
        FinePartition.A11.AmbientShear.pureLeftAxisMap A U v =
          Finsupp.embDomain pureLeftEmbedding v := by
      rw [FinePartition.A11.AmbientShear.pureLeftAxisMap,
        Finsupp.lmapDomain_apply, Finsupp.embDomain_eq_mapDomain]
      rfl
    rw [hmap, ← Finsupp.embDomain_trans_apply]
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨pl, hpl⟩
    exact hindex pl hpl.symm
  rw [step1PAmbientBasis_repr, step1FullAmbientCoefficientEquiv_eq_add,
    Finsupp.add_apply, FinePartition.Step1.step1AmbientNilpotent,
    LinearMap.comp_apply, LinearMap.comp_apply, hmiss, add_zero]

/-- Each vector of `step1PAmbientBasis` is the corresponding vector of `NormalForm.ambientBasis`
plus the vector whose coordinates are the Step-1 correction `step1AmbientNilpotent` applied to
its form-(18) coordinates. The correction factors through the projection
`NormalForm.BlockCount.corePProj` onto the core-`p` block, so for an index outside that block the
two vectors agree. -/
theorem step1PAmbientBasis_apply
    (j : FullAmbientIndex A (U := U)) :
    step1PAmbientBasis A hnormal hUsup H j =
      (NormalForm.ambientBasis A hnormal hPairDis hUsup) j +
        (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (FinePartition.Step1.step1AmbientNilpotent A H
              ((Finsupp.lcomapDomain (R := F2) (M := F2)
                (Function.Embedding.inl.trans Function.Embedding.inl)
                (Function.Embedding.inl.trans Function.Embedding.inl).injective)
                (Finsupp.single j 1)))) := by
  have hrepr :
      (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
          (step1PAmbientBasis A hnormal hUsup H j) =
        step1FullAmbientCoefficientEquiv A H (Finsupp.single j 1) := by
    apply (step1FullAmbientCoefficientEquiv A H).injective
    rw [step1FullAmbientCoefficientEquiv_involutive]
    exact (step1PAmbientBasis A hnormal hUsup H).repr_self j
  apply (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.injective
  rw [hrepr, step1FullAmbientCoefficientEquiv_eq_add,
    fst_fst_sumFinsupp_eq_lcomapDomain, map_add,
    LinearEquiv.apply_symm_apply,
    (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr_self]

end NormalForm

end Grassmann.Pseudorandom
