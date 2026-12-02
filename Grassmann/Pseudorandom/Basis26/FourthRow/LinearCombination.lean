import Grassmann.Pseudorandom.Basis26.FourthRow.Aggregate

/-!
# The complete fourth-row linear combination

This file states equation (29) of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have
near-perfect expansion" (ECCC TR18-006), §7, for the whole fourth row. The eight families of
fourth-row generators (the six head Lemma A.2 blocks `A₁ … A₆`, the A7 range vectors
`A₇a = {z_k + p_s : k ∈ Ψ₇a, s ∈ Δ₀'}` of Step 2 of §5.5, and the `Δ₁` vectors of `A₈`) are
indexed by the `K₄` source index of equation (29), the inputs of the factor `λ₄`. A *physical*
atom (`Basis26.Source.physicalK4Atom`) is the static/live coordinate vector of a generator of
the fourth row, `σ` terms included, and the *cleared* atom (`Basis26.Source.clearedK4Atom`) is
the corresponding row of the cleared `K₄` map `eq29ClearedK4Map`. Each physical atom is its `σ`
residual plus its cleared atom, and the same holds for linear combinations and for the whole
fourth-row map (`Basis26.Source.physicalFourthMap_eq_residual_add_cleared`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

section

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
variable {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
variable {hPairDis :
  Disjoint
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
variable (source : Basis26.Source A hPairDis)

/-- The static/live coordinate vector of the fourth-row generator with `K₄` source index `k`:
`fourthHeadAtom`, `fourthA7RangeAtom` or `fourthDeltaOneAtom` according to the block. -/
noncomputable def Basis26.Source.physicalK4Atom
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Basis26.FourthRow.K4Index source.sharedA2 source.finePartition →
      source.simultaneousSplitIndex A →₀ F2
  | Sum.inl head => source.fourthHeadAtom A hnormal hUsup head
  | Sum.inr (Sum.inl range) =>
      source.fourthA7RangeAtom A hnormal hUsup range
  | Sum.inr (Sum.inr deltaOne) =>
      source.fourthDeltaOneAtom A hnormal hUsup
        (source.deltaOneIndexEquiv.symm deltaOne)

/-- The `σ` residual of the fourth-row generator with `K₄` source index `k`. -/
noncomputable def Basis26.Source.k4ResidualAtom
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Basis26.FourthRow.K4Index source.sharedA2 source.finePartition →
      source.simultaneousSplitIndex A →₀ F2
  | Sum.inl head => source.fourthHeadResidual A hnormal hUsup head
  | Sum.inr (Sum.inl range) =>
      source.fourthA7RangeResidual A hnormal hUsup range
  | Sum.inr (Sum.inr deltaOne) =>
      source.fourthDeltaOneResidual A hnormal hUsup
        (source.deltaOneIndexEquiv.symm deltaOne)

/-- The row of the cleared `K₄` map of equation (29) for the `K₄` source index `k`, as a vector
of live coordinates. -/
noncomputable def Basis26.Source.clearedK4Atom :
    Basis26.FourthRow.K4Index source.sharedA2 source.finePartition →
      source.simultaneousLiveIndex →₀ F2
  | Sum.inl head =>
      Finsupp.mapDomain Sum.inl
        (Basis26.FourthRow.cleanHeadRow A source.sharedA2 head)
  | Sum.inr (Sum.inl range) => source.fourthA7CleanRow range
  | Sum.inr (Sum.inr deltaOne) =>
      source.fourthDeltaOneCleanRow A
        (source.deltaOneIndexEquiv.symm deltaOne)

/-- Each cleared atom is the corresponding row of `eq29ClearedK4Rows`. -/
theorem Basis26.Source.clearedK4Atom_toFun
    (k : Basis26.FourthRow.K4Index source.sharedA2 source.finePartition) :
    Finsupp.linearEquivFunOnFinite F2 F2 source.simultaneousLiveIndex
        (source.clearedK4Atom A k) =
      eq29ClearedK4Rows source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
        source.sharedA2.n6 source.a7Rank source.a7ComplementCount
        source.delta1Count k := by
  rcases k with (((((k | k) | k) | k) | k) | k) | (k | k) <;>
    simp [Basis26.Source.clearedK4Atom,
      Basis26.FourthRow.cleanHeadRow,
      Basis26.Source.fourthA7CleanRow,
      Basis26.Source.fourthDeltaOneCleanRow,
      eq29ClearedK4Rows, Finsupp.mapDomain_add]

/-- A linear combination of the cleared atoms, with coefficients `w`, is `eq29ClearedK4Map`
applied to `w` (after identifying finitely supported functions with functions). -/
theorem Basis26.Source.clearedK4LinearCombination_toFun
    (w : Basis26.FourthRow.K4Index source.sharedA2
      source.finePartition →₀ F2) :
    Finsupp.linearEquivFunOnFinite F2 F2 source.simultaneousLiveIndex
        (Finsupp.linearCombination F2 (source.clearedK4Atom A) w) =
      eq29ClearedK4Map source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
        source.sharedA2.n6 source.a7Rank source.a7ComplementCount
        source.delta1Count
        (Finsupp.linearEquivFunOnFinite F2 F2
          (Basis26.FourthRow.K4Index source.sharedA2 source.finePartition) w) := by
  let liveEquiv :=
    Finsupp.linearEquivFunOnFinite F2 F2 source.simultaneousLiveIndex
  let sourceEquiv :=
    Finsupp.linearEquivFunOnFinite F2 F2
      (Basis26.FourthRow.K4Index source.sharedA2 source.finePartition)
  let rows :=
    eq29ClearedK4Rows source.sharedA2.n1 source.sharedA2.n2
      source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
      source.sharedA2.n6 source.a7Rank source.a7ComplementCount
      source.delta1Count
  calc
    liveEquiv (Finsupp.linearCombination F2 (source.clearedK4Atom A) w) =
        Finsupp.linearCombination F2
          (fun k => liveEquiv (source.clearedK4Atom A k)) w := by
      exact Finsupp.apply_linearCombination F2 liveEquiv.toLinearMap
        (source.clearedK4Atom A) w
    _ = Finsupp.linearCombination F2 rows w := by
      exact congrArg (fun family => Finsupp.linearCombination F2 family w)
        (funext (source.clearedK4Atom_toFun A))
    _ = Fintype.linearCombination F2 rows (sourceEquiv w) := by
      rw [← sourceEquiv.symm_apply_apply w]
      exact Finsupp.linearCombination_eq_fintype_linearCombination_apply F2 rows
        (sourceEquiv w)
    _ = eq29ClearedK4Map source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
        source.sharedA2.n6 source.a7Rank source.a7ComplementCount
        source.delta1Count (sourceEquiv w) := by
      rfl

/-- Every physical fourth-row atom is its `σ` residual plus its cleared `K₄` row, placed in the
live coordinates. -/
theorem Basis26.Source.physicalK4Atom_eq_residual_add_cleared
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (k : Basis26.FourthRow.K4Index source.sharedA2 source.finePartition) :
    source.physicalK4Atom A hnormal hUsup k =
      source.k4ResidualAtom A hnormal hUsup k +
        Finsupp.mapDomain Sum.inr (source.clearedK4Atom A k) := by
  rcases k with head | range | deltaOne
  · exact source.fourthHeadAtom_eq_residual_add_clean A hnormal hUsup head
  · exact source.fourthA7RangeAtom_eq_residual_add_clean A hnormal hUsup range
  · simpa [Basis26.Source.physicalK4Atom,
      Basis26.Source.k4ResidualAtom, Basis26.Source.clearedK4Atom] using
        source.fourthDeltaOneAtom_eq_residual_add_clean A hnormal hUsup
          (source.deltaOneIndexEquiv.symm deltaOne)

/-- Equation (29) of TR18-006 for the whole fourth row: every linear combination of physical
atoms is the same combination of `σ` residuals plus the same combination of cleared `K₄` rows,
placed in the live coordinates. -/
theorem Basis26.Source.k4LinearCombinationCoordinates
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (w : Basis26.FourthRow.K4Index source.sharedA2
      source.finePartition →₀ F2) :
    Finsupp.linearCombination F2
        (source.physicalK4Atom A hnormal hUsup) w =
      Finsupp.linearCombination F2
          (source.k4ResidualAtom A hnormal hUsup) w +
        Finsupp.mapDomain Sum.inr
          (Finsupp.linearCombination F2 (source.clearedK4Atom A) w) := by
  induction w using Finsupp.induction with
  | zero => simp
  | single_add k a w hk ha ih =>
      simp only [map_add, Finsupp.linearCombination_single]
      rw [source.physicalK4Atom_eq_residual_add_cleared A hnormal hUsup k,
        ih, smul_add, Finsupp.mapDomain_add, Finsupp.mapDomain_smul]
      ac_rfl

/-- The fourth-row map in the static/live coordinates of basis (26): the linear map sending
`w` to the combination of the eight families of physical atoms with coefficients `w`. -/
noncomputable def Basis26.Source.physicalFourthMap
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    (Basis26.FourthRow.K4Index source.sharedA2 source.finePartition → F2) →ₗ[F2]
      (source.simultaneousSplitIndex A → F2) :=
  frequencyCombination fun k =>
    Finsupp.linearEquivFunOnFinite F2 F2 (source.simultaneousSplitIndex A)
      (source.physicalK4Atom A hnormal hUsup k)

/-- The `σ` residual part of `physicalFourthMap`: the combination of the residual atoms. -/
noncomputable def Basis26.Source.fourthResidualMap
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    (Basis26.FourthRow.K4Index source.sharedA2 source.finePartition → F2) →ₗ[F2]
      (source.simultaneousSplitIndex A → F2) :=
  frequencyCombination fun k =>
    Finsupp.linearEquivFunOnFinite F2 F2 (source.simultaneousSplitIndex A)
      (source.k4ResidualAtom A hnormal hUsup k)

/-- The cleared part of the fourth-row map: the combination of the cleared atoms, valued in the
live coordinates. -/
noncomputable def Basis26.Source.clearedFourthMap :
    (Basis26.FourthRow.K4Index source.sharedA2 source.finePartition → F2) →ₗ[F2]
      (source.simultaneousLiveIndex → F2) :=
  frequencyCombination fun k =>
    Finsupp.linearEquivFunOnFinite F2 F2 source.simultaneousLiveIndex
      (source.clearedK4Atom A k)

/-- Extend a vector of live coordinates by zero on the static coordinates of the simultaneous
basis. -/
def Basis26.Source.embedFourthLive
    {M : Type*} [Zero M] (x : source.simultaneousLiveIndex → M) :
    source.simultaneousSplitIndex A → M
  | Sum.inl _ => 0
  | Sum.inr live => x live

/-- Equation (29) of TR18-006 as an identity of linear maps: the fourth-row map is its `σ`
residual part plus the cleared `K₄` map, extended by zero on the static coordinates. -/
theorem Basis26.Source.physicalFourthMap_eq_residual_add_cleared
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (w : Basis26.FourthRow.K4Index source.sharedA2
      source.finePartition → F2) :
    source.physicalFourthMap A hnormal hUsup w =
      source.fourthResidualMap A hnormal hUsup w +
        source.embedFourthLive A (source.clearedFourthMap A w) := by
  classical
  funext coord
  unfold Basis26.Source.physicalFourthMap Basis26.Source.fourthResidualMap
    Basis26.Source.clearedFourthMap frequencyCombination
  simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
    Pi.add_apply]
  rcases coord with static | live
  · simp only [Basis26.Source.embedFourthLive, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    have hatom := congrArg
      (fun x : source.simultaneousSplitIndex A →₀ F2 => x (Sum.inl static))
      (source.physicalK4Atom_eq_residual_add_cleared A hnormal hUsup k)
    have hclean :
        Finsupp.mapDomain Sum.inr (source.clearedK4Atom A k)
            (Sum.inl static) = 0 := by
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨live, h⟩
      exact Sum.inr_ne_inl h
    simp only [Finsupp.add_apply, hclean, add_zero] at hatom
    simp only [Finsupp.linearEquivFunOnFinite_apply]
    rw [hatom]
  · simp only [Basis26.Source.embedFourthLive, Finset.sum_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hatom := congrArg
      (fun x : source.simultaneousSplitIndex A →₀ F2 => x (Sum.inr live))
      (source.physicalK4Atom_eq_residual_add_cleared A hnormal hUsup k)
    simp only [Finsupp.add_apply,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at hatom
    simp only [Finsupp.linearEquivFunOnFinite_apply, Pi.smul_apply]
    rw [hatom, smul_add]

/-- The cleared part of the fourth-row map is the cleared `K4` map `eq29ClearedK4Map`. -/
theorem Basis26.Source.clearedFourthMap_eq_k4
    (w : Basis26.FourthRow.K4Index source.sharedA2
      source.finePartition → F2) :
    source.clearedFourthMap A w =
      eq29ClearedK4Map source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
        source.sharedA2.n6 source.a7Rank source.a7ComplementCount
        source.delta1Count (fun k => w k) := by
  classical
  let sourceEquiv :=
    Finsupp.linearEquivFunOnFinite F2 F2
      (Basis26.FourthRow.K4Index source.sharedA2 source.finePartition)
  let liveEquiv :=
    Finsupp.linearEquivFunOnFinite F2 F2 source.simultaneousLiveIndex
  let wF := sourceEquiv.symm w
  calc
    source.clearedFourthMap A w =
        Finsupp.linearCombination F2
          (fun k => liveEquiv (source.clearedK4Atom A k)) wF := by
      unfold Basis26.Source.clearedFourthMap frequencyCombination
      rw [show w = sourceEquiv wF by
        exact (sourceEquiv.apply_symm_apply w).symm]
      exact (Finsupp.linearCombination_eq_fintype_linearCombination_apply F2
        (fun k => liveEquiv (source.clearedK4Atom A k)) (sourceEquiv wF)).symm
    _ = liveEquiv
          (Finsupp.linearCombination F2 (source.clearedK4Atom A) wF) := by
      exact (Finsupp.apply_linearCombination F2 liveEquiv.toLinearMap
        (source.clearedK4Atom A) wF).symm
    _ = eq29ClearedK4Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count (sourceEquiv wF) :=
      source.clearedK4LinearCombination_toFun A wF
    _ = _ := by
      rw [sourceEquiv.apply_symm_apply]

end

end Grassmann.Pseudorandom
