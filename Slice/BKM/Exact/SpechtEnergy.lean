import Slice.FKN.Spectrum.FrobeniusDecomposition
import Slice.BKM.Exact.TranspositionEnergy
import Slice.BKM.Exact.CycleClassSums
import Slice.BKM.Exact.DisjointDerivative
import Slice.BKM.Exact.TranspositionAlgebra
import Slice.BKM.Exact.KernelIsolation
import Slice.BKM.Exact.FKNBridge
import ForMathlib.Data.Finset.FilterTrichotomy
import RepresentationTheory.Auxiliary.PartitionIndexedAlgebra
import RepresentationTheory.PermutationPartitionActions
import RepresentationTheory.Auxiliary.FDRepPartitions
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# BKM balanced multislice: the polynomial spectral gap appendix

The class-algebra and representation-theoretic part of the appendix on the polynomial spectral
gap of the BKM exact-theorem notes (see `Slice.BKM.Exact.Basic`): the unconditional
`n^{-2}`-type spectral gap for `T` outside `1 ⊕ L₁`, in the equivalent form `‖Bh‖² ≥ c(N)‖h‖²`.
The theorem itself, `polynomial_spectral_gap`, is assembled in `Slice.BKM.Exact.PolynomialGap` from
the results here and the energy comparison of `Slice.BKM.Exact.GapBridge`.

The Specht-module scalars are computed through the Jucys–Murphy square sum: the content-square
recurrence, its scalar action on every Specht module, the resulting three-cycle and `(2,2)`
class-sum eigenvalues, and the normalized operator scalar. The file then transports these
scalars to the balanced permutation module, normalizes the operator, and proves the elementary
three-row-partition polynomial inequality, together with its `k`-dependent strengthening
`appendix_specht_scalar_ge_dirichlet_sq`, a per-partition form of the Dirichlet-form comparison
in Section 4 of the proof of Theorem B (`Slice.BKM.Gap`).
-/

namespace Slice.BKM.Exact

open UniqueGames UniqueGames.RichGames UniqueGames
open scoped BigOperators Classical

local notation "sortedParts" =>
  RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList
local notation "toYoungDiagram" =>
  RepresentationTheory.YoungDiagram.PartitionConstructions.auxiliaryYoungDiagramOfPartition

noncomputable section

-- `maxHeartbeats` is raised for the nested finite-support reindexing in the class-algebra
-- calculation.
set_option maxHeartbeats 1000000

/-! ## Appendix class-algebra factorization

The appendix expands the square of the transposition class sum and groups the two
transpositions by the intersection of their supports.  The definitions below keep the
factorization carriers explicit: `appendixThreeCycleFactorizationSum` and
`appendixDoubleTranspositionFactorizationSum` are the normalized shared-support and
disjoint-support sums.  Their exact identification with the usual `(3,1^(N-3))` and
`(2,2,1^(N-4))` conjugacy-class sums is proved below, as are the individual Specht-module
eigenvalues needed by the appendix operator calculation.
-/

/-- The Jucys–Murphy element `J_k = ∑_{i < k} (i k)` in the group algebra of `S_N`. -/

noncomputable def appendixJucysMurphy (N : ℕ) (k : Fin N) : RepresentationTheory.PartitionAuxiliary.natIndexedType N :=
  ∑ i ∈ (Finset.univ.filter (fun i : Fin N => i < k)),
    MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (Equiv.swap i k)

lemma appendixPermEmb_swap (N : ℕ) (x k : Fin N) :
    RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.permutation_hom_succ N (Equiv.swap x k) =
      Equiv.swap x.castSucc k.castSucc := by
  apply Equiv.Perm.ext
  intro y
  rcases Fin.eq_castSucc_or_eq_last y with ⟨z, rfl⟩ | rfl
  · rw [RepresentationTheory.PermutationPartitionActions.fixLastPermutationHom_apply_castSucc]
    simp only [Equiv.swap_apply_def]
    by_cases hzx : z = x <;> by_cases hzk : z = k <;>
      simp_all [Fin.castSucc_inj]
  · rw [RepresentationTheory.PermutationPartitionActions.fixLastPermutationHom_apply_last]
    symm
    apply Equiv.swap_apply_of_ne_of_ne <;>
      exact (Fin.castSucc_ne_last _).symm

lemma appendixJucysMurphy_castSucc (N : ℕ) (k : Fin N) :
    appendixJucysMurphy (N + 1) (Fin.castSucc k) =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.permutation_hom_succ N)
        (appendixJucysMurphy N k) := by
  unfold appendixJucysMurphy
  rw [map_sum]
  symm
  apply Finset.sum_bij (fun x hx => x.castSucc)
  · intro x hx
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (Fin.castSucc_lt_castSucc_iff).mpr
      (Finset.mem_filter.mp hx).2⟩
  · intro x₁ hx₁ x₂ hx₂ h
    exact Fin.castSucc_injective _ h
  · intro b hb
    have hb' : b < k.castSucc := (Finset.mem_filter.mp hb).2
    have hlast : b ≠ Fin.last N := Fin.ne_last_of_lt hb'
    obtain ⟨a, ha⟩ := Fin.eq_castSucc_of_ne_last hlast
    refine ⟨a, ?_, ha⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (Fin.castSucc_lt_castSucc_iff).mp (ha ▸ hb')⟩
  · intro x hx
    rw [MonoidAlgebra.mapDomainAlgHom_apply]
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
    rw [appendixPermEmb_swap]

lemma appendixJucysMurphy_last (N : ℕ) :
    appendixJucysMurphy (N + 1) (Fin.last N) =
      ∑ i : Fin N, MonoidAlgebra.of ℂ (Equiv.Perm (Fin (N + 1)))
        (Equiv.swap i.castSucc (Fin.last N)) := by
  unfold appendixJucysMurphy
  symm
  apply Finset.sum_bij (fun x hx => x.castSucc)
  · intro x hx
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, Fin.castSucc_lt_last x⟩
  · intro x₁ hx₁ x₂ hx₂ h
    exact Fin.castSucc_injective _ h
  · intro b hb
    have hlast : b ≠ Fin.last N := Fin.ne_last_of_lt (Finset.mem_filter.mp hb).2
    obtain ⟨a, ha⟩ := Fin.eq_castSucc_of_ne_last hlast
    exact ⟨a, Finset.mem_univ _, ha⟩
  · intro x hx
    rfl

lemma appendixJucysMurphy_last_eq_sumTranspositions_sub (N : ℕ) :
    appendixJucysMurphy (N + 1) (Fin.last N) =
      RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement (N + 1) -
        MonoidAlgebra.mapDomainAlgHom ℂ ℂ (RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.permutation_hom_succ N)
          (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N) := by
  have hemb :
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.permutation_hom_succ N)
          (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N) =
        ∑ p ∈ (Finset.univ.filter
            (fun p : Fin N × Fin N => p.1 < p.2)),
          MonoidAlgebra.of ℂ (Equiv.Perm (Fin (N + 1)))
            (Equiv.swap p.1.castSucc p.2.castSucc) := by
    unfold RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [MonoidAlgebra.mapDomainAlgHom_apply]
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
    rw [appendixPermEmb_swap]
  rw [hemb, appendixJucysMurphy_last N]
  unfold RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement
  have hfirst :
      (∑ p ∈ (Finset.univ.filter
          (fun p : Fin (N + 1) × Fin (N + 1) => p.1 < p.2)).filter
            (fun p => p.2 ≠ Fin.last N),
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin (N + 1)))
          (Equiv.swap p.1 p.2)) =
        ∑ p ∈ (Finset.univ.filter
          (fun p : Fin N × Fin N => p.1 < p.2)),
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin (N + 1)))
          (Equiv.swap p.1.castSucc p.2.castSucc) := by
    symm
    apply Finset.sum_bij
      (fun p hp => (p.1.castSucc, p.2.castSucc))
    · intro p hp
      apply Finset.mem_filter.mpr
      refine ⟨?_, Fin.castSucc_ne_last _⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (Fin.castSucc_lt_castSucc_iff).mpr
        (Finset.mem_filter.mp hp).2⟩
    · intro p₁ hp₁ p₂ hp₂ h
      have h₁ : p₁.1.castSucc = p₂.1.castSucc := congrArg Prod.fst h
      have h₂ : p₁.2.castSucc = p₂.2.castSucc := congrArg Prod.snd h
      exact Prod.ext (Fin.castSucc_injective _ h₁) (Fin.castSucc_injective _ h₂)
    · intro q hq
      have hqpair : q.1 < q.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have hq2last : q.2 ≠ Fin.last N := (Finset.mem_filter.mp hq).2
      have hq1last : q.1 ≠ Fin.last N := Fin.ne_last_of_lt hqpair
      obtain ⟨a, ha⟩ := Fin.eq_castSucc_of_ne_last hq1last
      obtain ⟨b, hb⟩ := Fin.eq_castSucc_of_ne_last hq2last
      refine ⟨(a, b), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, (Fin.castSucc_lt_castSucc_iff).mp
          (ha ▸ hb ▸ hqpair)⟩
      · exact Prod.ext ha hb
    · intro p hp
      rfl
  have hlast :
      (∑ p ∈ (Finset.univ.filter
          (fun p : Fin (N + 1) × Fin (N + 1) => p.1 < p.2)).filter
            (fun p => p.2 = Fin.last N),
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin (N + 1)))
          (Equiv.swap p.1 p.2)) =
        ∑ i : Fin N, MonoidAlgebra.of ℂ (Equiv.Perm (Fin (N + 1)))
          (Equiv.swap i.castSucc (Fin.last N)) := by
    symm
    apply Finset.sum_bij (fun i hi => (i.castSucc, Fin.last N))
    · intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨?_, rfl⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, Fin.castSucc_lt_last i⟩
    · intro i₁ hi₁ i₂ hi₂ h
      exact Fin.castSucc_injective _ (congrArg Prod.fst h)
    · intro p hp
      have hpair : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hlast' : p.2 = Fin.last N := (Finset.mem_filter.mp hp).2
      have h1last : p.1 ≠ Fin.last N := Fin.ne_last_of_lt (hlast' ▸ hpair)
      obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last h1last
      refine ⟨i, Finset.mem_univ _, ?_⟩
      exact Prod.ext hi hlast'.symm
    · intro i hi
      rfl
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter
      (fun p : Fin (N + 1) × Fin (N + 1) => p.1 < p.2))
    (fun p => p.2 = Fin.last N)]
  rw [hlast, hfirst]
  abel

/-- The Jucys–Murphy square sum `∑_k J_k²`. -/
noncomputable def appendixJucysSquareSum (N : ℕ) : RepresentationTheory.PartitionAuxiliary.natIndexedType N :=
  ∑ k : Fin N, appendixJucysMurphy N k * appendixJucysMurphy N k

lemma appendixJucysSquareSum_succ (N : ℕ) :
    appendixJucysSquareSum (N + 1) =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.permutation_hom_succ N)
        (appendixJucysSquareSum N) +
      appendixJucysMurphy (N + 1) (Fin.last N) *
        appendixJucysMurphy (N + 1) (Fin.last N) := by
  unfold appendixJucysSquareSum
  rw [Fin.sum_univ_succAbove
    (fun k : Fin (N + 1) => appendixJucysMurphy (N + 1) k *
      appendixJucysMurphy (N + 1) k) (Fin.last N)]
  rw [Fin.succAbove_last]
  have hlow :
      (∑ k : Fin N,
        appendixJucysMurphy (N + 1) k.castSucc *
          appendixJucysMurphy (N + 1) k.castSucc) =
        MonoidAlgebra.mapDomainAlgHom ℂ ℂ (RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.permutation_hom_succ N)
          (∑ k : Fin N, appendixJucysMurphy N k * appendixJucysMurphy N k) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [appendixJucysMurphy_castSucc N k, map_mul]
  rw [hlow]
  ac_rfl

/-! ### Content-square transport along branching

The Jucys square sum acts by the sum of squared Young-diagram contents.  The recursive
proof below needs only the cell-set form of that statistic.  A removed partition is contained
in the original partition and has one fewer cell, so the cell-set difference is a singleton;
the two content sums and the content-square sum then split over that singleton.
-/
lemma appendixContentSquareSum_removeSquare {m : ℕ} (la : Nat.Partition (m + 1))
    (μ : Nat.Partition m) (hμ : μ ∈ RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.partition_finset_pred la) :
    appendixContentSquareSum μ +
        ((RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ) - (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt μ : ℂ)) ^ 2 =
      appendixContentSquareSum la := by
  have hle : toYoungDiagram μ ≤ toYoungDiagram la := by
    simpa [RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.partition_finset_pred] using hμ
  have hsub : (toYoungDiagram μ).cells ⊆ (toYoungDiagram la).cells :=
    YoungDiagram.cells_subset_iff.mpr hle
  have hcardsdiff :
      ((toYoungDiagram la).cells \ (toYoungDiagram μ).cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub,
      RepresentationTheory.Combinatorics.YoungDiagram.CornerStatistics.Partition.card_toYoungDiagram_cells, RepresentationTheory.Combinatorics.YoungDiagram.CornerStatistics.Partition.card_toYoungDiagram_cells]
    omega
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcardsdiff
  have hsumContent := Finset.sum_sdiff (f := fun c : ℕ × ℕ =>
    ((c.2 : ℤ) - (c.1 : ℤ))) hsub
  rw [hd, Finset.sum_singleton] at hsumContent
  have hcontent :
      ((d.2 : ℤ) - (d.1 : ℤ)) + RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt μ =
        RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la := by
    dsimp [RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt]
    exact hsumContent
  have hdiff :
      RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la - RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt μ =
        (d.2 : ℤ) - (d.1 : ℤ) := by
    linarith [hcontent]
  have hdiffC :
      (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ) - (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt μ : ℂ) =
        (((d.2 : ℤ) - (d.1 : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast hdiff
  have hsumSquare := Finset.sum_sdiff (f := fun c : ℕ × ℕ =>
    ((((c.2 : ℤ) - (c.1 : ℤ) : ℤ) : ℂ) ^ 2)) hsub
  rw [hd, Finset.sum_singleton] at hsumSquare
  rw [hdiffC]
  change (∑ c ∈ (toYoungDiagram μ).cells, ((((c.2 : ℤ) - (c.1 : ℤ) : ℤ) : ℂ) ^ 2)) +
      _ = ∑ c ∈ (toYoungDiagram la).cells, ((((c.2 : ℤ) - (c.1 : ℤ) : ℤ) : ℂ) ^ 2)
  rw [← hsumSquare]
  ring

/-! ### Scalar action of the Jucys square sum

The Jucys square sum acts on the Specht module `S^λ` by the content-square sum of `λ`. The proof
is by branching induction: transport the square sum on `N` points through the restriction
isomorphism, use the last-point Jucys identity, and evaluate the resulting direct sum one
removed partition at a time.
-/

lemma appendixJucysSquareSum_mul_specht_contentSquare :
    ∀ (N : ℕ) (la : Nat.Partition N)
      (x : (RepresentationTheory.PartitionAuxiliary.partitionSubmodule N la : Type)),
      Representation.asAlgebraHom (RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter.partitionSubspaceRepresentation N la)
          (appendixJucysSquareSum N) x =
        appendixContentSquareSum la • x := by
  intro N
  induction N with
  | zero =>
      intro la x
      have hcard : (toYoungDiagram la).cells.card = 0 :=
        RepresentationTheory.Combinatorics.YoungDiagram.CornerStatistics.Partition.card_toYoungDiagram_cells la
      have hempty : (toYoungDiagram la).cells = ∅ := Finset.card_eq_zero.mp hcard
      have hb : appendixContentSquareSum la = 0 := by
        change (∑ c ∈ (toYoungDiagram la).cells,
          ((((c.2 : ℤ) - (c.1 : ℤ) : ℤ) : ℂ) ^ 2)) = 0
        rw [hempty, Finset.sum_empty]
      have hz : appendixJucysSquareSum 0 = 0 := by
        simp [appendixJucysSquareSum]
      rw [hz, hb]
      simp
  | succ N ih =>
      intro la x
      obtain ⟨e⟩ := RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartitionIso N la
      let e' : (RepresentationTheory.PartitionAuxiliary.partitionSubmodule (N + 1) la : Type) ≃ₗ[ℂ]
          (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la : Type) := by
        change (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartitionPrime N la : Type) ≃ₗ[ℂ]
          (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la : Type)
        exact FDRep.isoToLinearEquiv e
      have hpi :
          ∀ (a : RepresentationTheory.PartitionAuxiliary.natIndexedType N)
            (y : (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la : Type))
            (p : ↥(RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.partition_finset_pred la)),
            (Representation.asAlgebraHom (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la).ρ a y) p =
              Representation.asAlgebraHom (RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter.partitionFDRep N p.1).ρ
                a (y p) := by
        intro a y p
        induction a using MonoidAlgebra.induction_on with
        | of g =>
            simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul]
            rfl
        | add f g hf hg =>
            simp only [map_add, LinearMap.add_apply]
            change ((Representation.asAlgebraHom
                (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la).ρ f) y p +
                (Representation.asAlgebraHom
                  (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la).ρ g) y p) =
              ((Representation.asAlgebraHom
                (RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter.partitionFDRep N p.1).ρ f) (y p) +
                (Representation.asAlgebraHom
                  (RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter.partitionFDRep N p.1).ρ g) (y p))
            rw [hf, hg]
        | smul r f hf =>
            simp only [map_smul, LinearMap.smul_apply]
            change r • ((Representation.asAlgebraHom
                (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la).ρ f) y p) =
              r • ((Representation.asAlgebraHom
                (RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter.partitionFDRep N p.1).ρ f) (y p))
            exact congrArg (fun z => r • z) hf
      have hCscalar :
          ∀ (z : (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la : Type))
            (p : ↥(RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.partition_finset_pred la)),
            (Representation.asAlgebraHom (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la).ρ
                (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N) z) p =
              (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt p.1 : ℂ) • z p := by
        intro z p
        have hp := hpi (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N) z p
        rw [hp]
        change ∀ q : ↥(RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.partition_finset_pred la),
          (RepresentationTheory.PartitionAuxiliary.partitionSubmodule N q.1 : Type) at z
        change Representation.asAlgebraHom (RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter.partitionSubspaceRepresentation N p.1)
            (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N) (z p) =
          (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt p.1 : ℂ) • (z p)
        apply Subtype.ext
        rw [RepresentationTheory.PermutationPartitionActions.auxiliaryPartitionRepresentation_apply_eq_mul]
        have hC := RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement_mul_eq_smul_of_mem N p.1
          (z p : RepresentationTheory.PartitionAuxiliary.natIndexedType N) (z p).property
        simpa only [Submodule.coe_smul_of_tower] using hC
      have hZscalar :
          ∀ (z : (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la : Type))
            (p : ↥(RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.partition_finset_pred la)),
            (Representation.asAlgebraHom (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la).ρ
                (appendixJucysSquareSum N) z) p =
              appendixContentSquareSum p.1 • z p := by
        intro z p
        have hp := hpi (appendixJucysSquareSum N) z p
        rw [hp]
        change ∀ q : ↥(RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.partition_finset_pred la),
          (RepresentationTheory.PartitionAuxiliary.partitionSubmodule N q.1 : Type) at z
        change Representation.asAlgebraHom (RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter.partitionSubspaceRepresentation N p.1)
            (appendixJucysSquareSum N) (z p) =
          appendixContentSquareSum p.1 • (z p)
        exact ih p.1 (z p)
      have hCvector :
          ∀ (z : (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la : Type)),
            Representation.asAlgebraHom (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la).ρ
                (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N) z =
              fun p => (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt p.1 : ℂ) • z p := by
        intro z
        apply funext
        intro p
        exact hCscalar z p
      have hZvector :
          ∀ (z : (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la : Type)),
            Representation.asAlgebraHom (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la).ρ
                (appendixJucysSquareSum N) z =
              fun p => appendixContentSquareSum p.1 • z p := by
        intro z
        apply funext
        intro p
        exact hZscalar z p
      have htransport :
          ∀ (a : RepresentationTheory.PartitionAuxiliary.natIndexedType N)
            (y : (RepresentationTheory.PartitionAuxiliary.partitionSubmodule (N + 1) la : Type)),
            e' (Representation.asAlgebraHom (RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter.partitionSubspaceRepresentation (N + 1) la)
                (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.permutation_hom_succ N) a) y) =
              Representation.asAlgebraHom (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la).ρ
                a (e' y) := by
        intro a y
        induction a using MonoidAlgebra.induction_on with
        | of g =>
            simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul,
              MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
            let yr : (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartitionPrime N la : Type) := y
            change e' ((RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter.partitionSubspaceRepresentation (N + 1) la) (RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.permutation_hom_succ N g) y) =
              (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la).ρ g (e' y)
            change (FDRep.isoToLinearEquiv e)
                ((RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartitionPrime N la).ρ g yr) =
              (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la).ρ g
                ((FDRep.isoToLinearEquiv e) yr)
            have hconj := FDRep.Iso.conj_ρ e g
            rw [hconj, LinearEquiv.conj_apply, LinearMap.comp_apply]
            have hyr := (FDRep.isoToLinearEquiv e).symm_apply_apply yr
            have hfy := congrArg ((RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartitionPrime N la).ρ g) hyr.symm
            exact congrArg (fun z => (FDRep.isoToLinearEquiv e) z) hfy
        | add f g hf hg =>
            simp only [map_add, LinearMap.add_apply, hf, hg]
        | smul r f hf =>
            simp only [map_smul, LinearMap.smul_apply, hf]
      have hJ :
          ∀ (y : (RepresentationTheory.PartitionAuxiliary.partitionSubmodule (N + 1) la : Type)),
            Representation.asAlgebraHom (RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter.partitionSubspaceRepresentation (N + 1) la)
                (appendixJucysMurphy (N + 1) (Fin.last N)) y =
              (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ) • y -
                Representation.asAlgebraHom
                  (RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter.partitionSubspaceRepresentation (N + 1) la)
                  (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.permutation_hom_succ N)
                    (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N)) y := by
        intro y
        apply Subtype.ext
        simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower]
        rw [RepresentationTheory.PermutationPartitionActions.auxiliaryPartitionRepresentation_apply_eq_mul,
          RepresentationTheory.PermutationPartitionActions.auxiliaryPartitionRepresentation_apply_eq_mul]
        rw [appendixJucysMurphy_last_eq_sumTranspositions_sub, sub_mul]
        have hC := RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement_mul_eq_smul_of_mem
          (N + 1) la (y : RepresentationTheory.PartitionAuxiliary.natIndexedType (N + 1)) y.property
        rw [hC]
      have hJtransport :
          ∀ (y : (RepresentationTheory.PartitionAuxiliary.partitionSubmodule (N + 1) la : Type)),
            e' (Representation.asAlgebraHom (RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter.partitionSubspaceRepresentation (N + 1) la)
                (appendixJucysMurphy (N + 1) (Fin.last N)) y) =
              (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ) • e' y -
                Representation.asAlgebraHom
                  (RepresentationTheory.Auxiliary.FDRepPartitions.auxiliaryFDRepOfSuccessorPartition N la).ρ
                  (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N) (e' y) := by
        intro y
        rw [hJ y, map_sub, map_smul]
        rw [htransport (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N) y]
      have hrec :
          Representation.asAlgebraHom (RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter.partitionSubspaceRepresentation (N + 1) la)
              (appendixJucysSquareSum (N + 1)) x =
            Representation.asAlgebraHom (RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter.partitionSubspaceRepresentation (N + 1) la)
              (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (RepresentationTheory.Auxiliary.PartitionPermutationRelations.Auxiliary.permutation_hom_succ N)
                (appendixJucysSquareSum N)) x +
              Representation.asAlgebraHom (RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter.partitionSubspaceRepresentation (N + 1) la)
                (appendixJucysMurphy (N + 1) (Fin.last N))
                (Representation.asAlgebraHom (RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter.partitionSubspaceRepresentation (N + 1) la)
                  (appendixJucysMurphy (N + 1) (Fin.last N)) x) := by
        rw [appendixJucysSquareSum_succ]
        simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply]
      apply e'.injective
      rw [hrec, map_add, htransport, hJtransport]
      rw [hJtransport x, map_smul]
      rw [hZvector, hCvector, hCvector]
      apply funext
      intro p
      change
        appendixContentSquareSum p.1 • (e' x p) +
            ((RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ) •
                ((RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ) • (e' x p) -
                  (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt p.1 : ℂ) • (e' x p)) -
              (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt p.1 : ℂ) •
                ((RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ) • (e' x p) -
                  (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt p.1 : ℂ) • (e' x p))) =
          appendixContentSquareSum la • (e' x p)
      have hcorner := appendixContentSquareSum_removeSquare la p.1 p.property
      rw [← hcorner]
      module

lemma appendixJucysSquareSum_expand (N : ℕ) :
    appendixJucysSquareSum N =
      ∑ k : Fin N,
        ∑ i ∈ (Finset.univ.filter (fun i : Fin N => i < k)),
          ∑ j ∈ (Finset.univ.filter (fun j : Fin N => j < k)),
            MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
              (Equiv.swap i k * Equiv.swap j k) := by
  unfold appendixJucysSquareSum appendixJucysMurphy
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul]

lemma appendixJucysSquareSum_split (N : ℕ) :
    appendixJucysSquareSum N =
      (∑ k : Fin N,
        (Finset.univ.filter (fun i : Fin N => i < k)).card •
          MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N))) +
      (∑ k : Fin N,
        ∑ i ∈ (Finset.univ.filter (fun i : Fin N => i < k)),
          ∑ j ∈ (Finset.univ.filter (fun j : Fin N => j < k)).filter
            (fun j => i ≠ j),
            MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
      (Equiv.swap i k * Equiv.swap j k)) := by
  rw [appendixJucysSquareSum_expand, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_const, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun j : Fin N => j < k)) (fun j : Fin N => j = i)
    (fun j => MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
      (Equiv.swap i k * Equiv.swap j k))]
  rw [Finset.filter_eq']
  simp only [hi, ite_true, Finset.sum_singleton]
  simp [Equiv.swap_mul_self, eq_comm]

lemma appendixJucysSquareSum_eq_classSum (N : ℕ) :
    appendixJucysSquareSum N =
      (appendixTranspositionPairs N).card •
          (MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N))) +
        appendixThreeCycleClassSum N := by
  rw [appendixJucysSquareSum_split, appendixJucysDiagonalSum_eq_card,
    appendixJucysOffDiagonalSum_eq_threeCycleClassSum]

/-- The identity `K_2² = |K_2| e + 3 K_3 + 2 K_{2,2}`, with `K_2`, `K_3`, `K_{2,2}` the
transposition, 3-cycle and `(2,2)` class sums, acting on a Specht module `S^λ`: there the left
side is `c(λ)²`, with `c(λ)` the content sum. The two non-diagonal class sums are kept together;
their individual eigenvalues are derived below from the Jucys scalar action. -/
theorem appendixTranspositionSquare_classSum_mul_specht
    (N : ℕ) (la : Nat.Partition N)
    (x : RepresentationTheory.PartitionAuxiliary.natIndexedType N)
    (hx : x ∈ RepresentationTheory.PartitionAuxiliary.partitionSubmodule N la) :
    ((appendixTranspositionPairs N).card •
        (MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N))) +
      (3 : ℂ) • appendixThreeCycleClassSum N +
      (2 : ℂ) • appendixDoubleTranspositionClassSum N) * x =
      (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ)^2 • x := by
  have hCx : RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N * x ∈ RepresentationTheory.PartitionAuxiliary.partitionSubmodule N la :=
    (RepresentationTheory.PartitionAuxiliary.partitionSubmodule N la).smul_mem _ hx
  have h1 := RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement_mul_eq_smul_of_mem N la x hx
  have h2 := RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement_mul_eq_smul_of_mem N la
    (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N * x) hCx
  have hsquare :
      RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N ^ 2 * x =
        (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ)^2 • x := by
    calc
      RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N ^ 2 * x =
          RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N *
            (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N * x) := by
              rw [pow_two, mul_assoc]
      _ = (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ) •
          (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N * x) := h2
      _ = (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ) •
          ((RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ) • x) := by rw [h1]
      _ = (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ)^2 • x := by
        rw [smul_smul, pow_two]
  rw [← appendixThreeCycleFactorizationSum_eq_classSum,
    ← appendixDoubleTranspositionFactorizationSum_eq_classSum]
  rw [← appendixTranspositionSquare_partition]
  exact hsquare

/-! ### Individual nontrivial class-sum eigenvalues

The square-sum identity gives the three-cycle eigenvalue from the scalar action of
`appendixJucysSquareSum`.  Combining that value with the transposition-square factorization
isolates the `(2, 2)` class sum.  These are the exact individual Specht-level inputs used by the
appendix operator calculation; their balanced permutation-module transport follows.
-/

lemma appendixThreeCycleClassSum_mul_specht_contentSquare
    (N : ℕ) (la : Nat.Partition N)
    (x : RepresentationTheory.PartitionAuxiliary.natIndexedType N)
    (hx : x ∈ RepresentationTheory.PartitionAuxiliary.partitionSubmodule N la) :
    appendixThreeCycleClassSum N * x =
      (appendixContentSquareSum la -
        (appendixTranspositionPairs N).card) • x := by
  have hZ := appendixJucysSquareSum_mul_specht_contentSquare N la
    (⟨x, hx⟩ : (RepresentationTheory.PartitionAuxiliary.partitionSubmodule N la : Type))
  have hZ' := congrArg (fun z : (RepresentationTheory.PartitionAuxiliary.partitionSubmodule N la : Type) =>
    (z : RepresentationTheory.PartitionAuxiliary.natIndexedType N)) hZ
  rw [RepresentationTheory.PermutationPartitionActions.auxiliaryPartitionRepresentation_apply_eq_mul] at hZ'
  have hZclass :
      ((appendixTranspositionPairs N).card •
          (MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N))) +
        appendixThreeCycleClassSum N) * x =
        appendixContentSquareSum la • x := by
    rw [← appendixJucysSquareSum_eq_classSum N]
    exact hZ'
  have hone :
      MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N)) =
        (1 : RepresentationTheory.PartitionAuxiliary.natIndexedType N) := by
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.one_def]
  rw [add_mul, smul_mul_assoc, hone, one_mul] at hZclass
  rw [← Nat.cast_smul_eq_nsmul ℂ] at hZclass
  rw [sub_smul]
  apply (eq_sub_iff_add_eq).2
  rw [add_comm]
  exact hZclass

lemma appendixDoubleTranspositionClassSum_mul_specht_contentSquare
    (N : ℕ) (la : Nat.Partition N)
    (x : RepresentationTheory.PartitionAuxiliary.natIndexedType N)
    (hx : x ∈ RepresentationTheory.PartitionAuxiliary.partitionSubmodule N la) :
    appendixDoubleTranspositionClassSum N * x =
      (((RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ)^2 -
          (appendixTranspositionPairs N).card -
          3 * (appendixContentSquareSum la -
            (appendixTranspositionPairs N).card)) / 2) • x := by
  have h3 := appendixThreeCycleClassSum_mul_specht_contentSquare N la x hx
  have h2 := appendixTranspositionSquare_classSum_mul_specht N la x hx
  have hone :
      MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N)) =
        (1 : RepresentationTheory.PartitionAuxiliary.natIndexedType N) := by
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.one_def]
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    hone, one_mul] at h2
  rw [← Nat.cast_smul_eq_nsmul ℂ] at h2
  rw [h3] at h2
  have h2' :
      (2 : ℂ) • (appendixDoubleTranspositionClassSum N * x) =
        (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ)^2 • x -
          (((appendixTranspositionPairs N).card : ℂ) • x +
            (3 : ℂ) •
              (appendixContentSquareSum la -
                (appendixTranspositionPairs N).card) • x) := by
    apply (eq_sub_iff_add_eq).2
    simpa [add_assoc, add_comm, add_left_comm] using h2
  have h2inv := congrArg (fun z => (2 : ℂ)⁻¹ • z) h2'
  rw [inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at h2inv
  rw [h2inv]
  simp only [smul_sub, smul_add, smul_smul]
  module

/-! ### Normalized disjoint-transposition operator

The previous lemmas compute the two nontrivial class sums before normalization.  The operator in
the appendix is their finite-class average, so this is the exact point where the class-cardinality
identities enter. -/

/-- The appendix operator `A = I - 2S + D`, with `S` and `D` the transposition and `(2,2)` class
averages. -/
noncomputable def appendixDisjointOperator (N : ℕ) : RepresentationTheory.PartitionAuxiliary.natIndexedType N :=
  (1 : RepresentationTheory.PartitionAuxiliary.natIndexedType N) -
      (2 / ((appendixTranspositionPairs N).card : ℂ)) •
        RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N +
    (1 / ((appendixDoubleTranspositionClassSupport N).card : ℂ)) •
      appendixDoubleTranspositionClassSum N

/-- Specht-level action of the normalized disjoint-transposition operator, before substituting the
explicit factorial/cardinality formulas. -/
lemma appendixDisjointOperator_mul_specht
    (N : ℕ) (hN : 4 ≤ N) (la : Nat.Partition N)
    (x : RepresentationTheory.PartitionAuxiliary.natIndexedType N)
    (hx : x ∈ RepresentationTheory.PartitionAuxiliary.partitionSubmodule N la) :
    appendixDisjointOperator N * x =
      (1 -
        2 * ((RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ) /
          ((appendixTranspositionPairs N).card : ℂ)) +
        (((RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ)^2 -
            (appendixTranspositionPairs N).card -
            3 * (appendixContentSquareSum la -
              (appendixTranspositionPairs N).card)) / 2) /
          ((appendixDoubleTranspositionClassSupport N).card : ℂ)) • x := by
  have hpairPos : 0 < (appendixTranspositionPairs N).card := by
    rw [appendixTranspositionPairs_card]
    have hprod : 0 < N * (N - 1) := by
      have hN1 : 1 < N := by omega
      have hNm : 0 < N - 1 := Nat.sub_pos_of_lt hN1
      exact Nat.mul_pos (by omega) hNm
    have htwo : 2 ≤ N * (N - 1) := by
      have hmul := Nat.mul_le_mul (show 2 ≤ N by omega) (show 1 ≤ N - 1 by omega)
      simpa using hmul
    exact Nat.div_pos htwo (by norm_num)
  have hdoublePos : 0 < (appendixDoubleTranspositionClassSupport N).card := by
    rw [appendixDoubleTranspositionClassSupport_card]
    have hprod : 0 < N * (N - 1) * (N - 2) * (N - 3) := by
      have h0 : 0 < N := by omega
      have h1 : 0 < N - 1 := by omega
      have h2 : 0 < N - 2 := by omega
      have h3 : 0 < N - 3 := by omega
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h0 h1) h2) h3
    have hfour := appendixFourConsecutiveProduct_dvd_eight N hN
    rcases hfour with ⟨w, hw⟩
    have hwpos : 0 < w := by omega
    exact Nat.div_pos (by omega) (by norm_num)
  have hp : ((appendixTranspositionPairs N).card : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpairPos)
  have hd : ((appendixDoubleTranspositionClassSupport N).card : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdoublePos)
  have h1 := RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement_mul_eq_smul_of_mem N la x hx
  have h2 := appendixDoubleTranspositionClassSum_mul_specht_contentSquare N la x hx
  unfold appendixDisjointOperator
  rw [add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, h1, h2]
  simp only [smul_smul]
  module

/-- After inserting the class sizes, the normalized operator scalar is the appendix's character
ratio expression `1 - 2r_λ + q_λ`. -/
lemma appendixDisjointOperator_mul_specht_explicit
    (N : ℕ) (hN : 4 ≤ N) (la : Nat.Partition N)
    (x : RepresentationTheory.PartitionAuxiliary.natIndexedType N)
    (hx : x ∈ RepresentationTheory.PartitionAuxiliary.partitionSubmodule N la) :
    appendixDisjointOperator N * x =
      (1 -
          4 * (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ) /
            ((N * (N - 1) : ℕ) : ℂ) +
        4 * ((RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt la : ℂ)^2 -
          3 * appendixContentSquareSum la +
          ((N * (N - 1) : ℕ) : ℂ)) /
          ((N * (N - 1) * (N - 2) * (N - 3) : ℕ) : ℂ)) • x := by
  rw [appendixDisjointOperator_mul_specht N hN la x hx,
    appendixTranspositionPairs_card, appendixDoubleTranspositionClassSupport_card]
  have hprod : 0 < N * (N - 1) * (N - 2) * (N - 3) := by
    have h0 : 0 < N := by omega
    have h1 : 0 < N - 1 := by omega
    have h2 : 0 < N - 2 := by omega
    have h3 : 0 < N - 3 := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h0 h1) h2) h3
  have hpairDvd : 2 ∣ N * (N - 1) := by
    have hrepr := Nat.mod_add_div N 2
    rcases Nat.mod_two_eq_zero_or_one N with h | h
    · have hd : 2 ∣ N := ⟨N / 2, by omega⟩
      exact dvd_mul_of_dvd_left hd (N - 1)
    · have hd : 2 ∣ N - 1 := ⟨N / 2, by omega⟩
      simpa [mul_comm] using dvd_mul_of_dvd_right hd N
  have hfour := appendixFourConsecutiveProduct_dvd_eight N hN
  have hpairCast :
      ((N * (N - 1) / 2 : ℕ) : ℂ) =
        ((N * (N - 1) : ℕ) : ℂ) / 2 := by
    exact Nat.cast_div hpairDvd (by norm_num)
  have hdoubleCast :
      ((N * (N - 1) * (N - 2) * (N - 3) / 8 : ℕ) : ℂ) =
        ((N * (N - 1) * (N - 2) * (N - 3) : ℕ) : ℂ) / 8 := by
    exact Nat.cast_div hfour (by norm_num)
  have hprodC : ((N * (N - 1) * (N - 2) * (N - 3) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hprod)
  rw [hpairCast, hdoubleCast]
  module

/-- The normalized disjoint-transposition operator acts by the appendix scalar on every
isotypic component in the Young-rule decomposition of a multislice permutation module. -/
lemma componentVector_appendixDisjointOperator_smul
    {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (hN : 4 ≤ N) (lam : Nat.Partition N)
    (x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType N (Slice.FKN.weightPartition κ hsum hpos)) :
    appendixDisjointOperator N •
        Slice.FKN.componentVector κ hsum hpos lam x =
      (1 -
          4 * (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℂ) /
            ((N * (N - 1) : ℕ) : ℂ) +
        4 * ((RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℂ)^2 -
          3 * appendixContentSquareSum lam +
          ((N * (N - 1) : ℕ) : ℂ)) /
          ((N * (N - 1) * (N - 2) * (N - 3) : ℕ) : ℂ)) •
        Slice.FKN.componentVector κ hsum hpos lam x := by
  apply Slice.FKN.componentVector_smul_of_specht_scalar κ hsum hpos
  intro v
  apply Subtype.ext
  exact appendixDisjointOperator_mul_specht_explicit N hN lam v.1 v.2

/-! ### Function-level action of the appendix operator

The Young-rule calculation above lives in the permutation module. The next definition is the
same action transported to functions on the multislice through the coefficient/function
equivalence. The energy calculation uses this form, applied to whole Young-rule components. -/

/-- The action of a symmetric-group algebra element on functions on a fixed multislice. -/
def appendixFunctionAction {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (z : RepresentationTheory.PartitionAuxiliary.natIndexedType N)
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    Slice.FKN.Multislice N c κ → ℂ :=
  Slice.FKN.permutationModuleFunctions κ hsum hpos
    (z • (Slice.FKN.permutationModuleFunctions κ hsum hpos).symm f)

/-- The appendix operator acts on every function-level Young-rule component by its Specht scalar. -/
lemma appendixFunctionAction_componentComplex
    {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (hN : 4 ≤ N) (lam : Nat.Partition N)
    (f : Slice.FKN.Multislice N c κ → ℝ) :
    appendixFunctionAction hsum hpos (appendixDisjointOperator N)
        (Slice.FKN.componentComplex κ hsum hpos lam f) =
      (1 -
          4 * (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℂ) /
            ((N * (N - 1) : ℕ) : ℂ) +
        4 * ((RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℂ)^2 -
          3 * appendixContentSquareSum lam +
          ((N * (N - 1) : ℕ) : ℂ)) /
          ((N * (N - 1) * (N - 2) * (N - 3) : ℕ) : ℂ)) •
        Slice.FKN.componentComplex κ hsum hpos lam f := by
  let pfun := Slice.FKN.permutationModuleFunctions κ hsum hpos
  let x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType N
      (Slice.FKN.weightPartition κ hsum hpos) :=
    pfun.symm (fun u => (f u : ℂ))
  have hcomp := componentVector_appendixDisjointOperator_smul
    hsum hpos hN lam x
  have hfun := congrArg pfun hcomp
  simpa [appendixFunctionAction, Slice.FKN.componentComplex, pfun, x] using hfun

lemma appendixFunctionAction_of {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (g : Equiv.Perm (Fin N)) (f : Slice.FKN.Multislice N c κ → ℂ) :
    appendixFunctionAction hsum hpos
        (MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) g) f =
      Slice.FKN.functionAction κ g f := by
  let pfun := Slice.FKN.permutationModuleFunctions κ hsum hpos
  let x := pfun.symm f
  rw [show appendixFunctionAction hsum hpos
      (MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) g) f =
      pfun ((MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) g) • x) by
    rfl]
  rw [Slice.FKN.permutationModuleFunctions_action]
  simp [x, pfun]

lemma appendixFunctionAction_transpositionSum {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    appendixFunctionAction hsum hpos (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement N) f =
      ∑ p ∈ appendixTranspositionPairs N,
        Slice.FKN.functionAction κ (appendixSwapPair p) f := by
  unfold RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement appendixTranspositionPairs appendixFunctionAction
  rw [Finset.sum_smul, map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  exact appendixFunctionAction_of hsum hpos (Equiv.swap p.1 p.2) f

lemma appendixFunctionAction_doubleTranspositionSum {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    appendixFunctionAction hsum hpos
      (appendixDoubleTranspositionClassSum N) f =
      ∑ g ∈ appendixDoubleTranspositionClassSupport N,
        Slice.FKN.functionAction κ g f := by
  unfold appendixDoubleTranspositionClassSum appendixFunctionAction
  rw [Finset.sum_smul, map_sum]
  apply Finset.sum_congr rfl
  intro g hg
  exact appendixFunctionAction_of hsum hpos g f

lemma appendixFunctionAction_add {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (z w : RepresentationTheory.PartitionAuxiliary.natIndexedType N)
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    appendixFunctionAction hsum hpos (z + w) f =
      appendixFunctionAction hsum hpos z f +
        appendixFunctionAction hsum hpos w f := by
  unfold appendixFunctionAction
  rw [add_smul, map_add]

lemma appendixFunctionAction_sub {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (z w : RepresentationTheory.PartitionAuxiliary.natIndexedType N)
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    appendixFunctionAction hsum hpos (z - w) f =
      appendixFunctionAction hsum hpos z f -
        appendixFunctionAction hsum hpos w f := by
  unfold appendixFunctionAction
  rw [sub_smul, map_sub]

lemma appendixFunctionAction_smul {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (a : ℂ) (z : RepresentationTheory.PartitionAuxiliary.natIndexedType N)
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    appendixFunctionAction hsum hpos (a • z) f =
      a • appendixFunctionAction hsum hpos z f := by
  unfold appendixFunctionAction
  rw [Algebra.smul_def, mul_smul, IsScalarTower.algebraMap_smul,
    map_smul]

lemma appendixFunctionAction_one {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    appendixFunctionAction hsum hpos
        (1 : RepresentationTheory.PartitionAuxiliary.natIndexedType N) f = f := by
  unfold appendixFunctionAction
  rw [one_smul]
  exact (Slice.FKN.permutationModuleFunctions κ hsum hpos).apply_symm_apply f

lemma appendixFunctionAction_eq_asAlgebraHom {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (z : MonoidAlgebra ℂ (Equiv.Perm (Fin N))) (f : Slice.FKN.Multislice N c κ → ℂ) :
    appendixFunctionAction hsum hpos z f = (multisliceFunctionRepresentation κ).asAlgebraHom z f := by
  induction z using MonoidAlgebra.induction_on with
  | of g =>
    rw [appendixFunctionAction_of, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul]
    rfl
  | add g h hg hh =>
    rw [appendixFunctionAction_add, hg, hh, map_add, LinearMap.add_apply]
  | smul a z hz =>
    rw [appendixFunctionAction_smul, hz, map_smul, LinearMap.smul_apply]

lemma appendixFunctionAction_disjointOperator_eq
    {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    appendixFunctionAction hsum hpos (appendixDisjointOperator N) f =
      f -
        (2 / ((appendixTranspositionPairs N).card : ℂ)) •
          (∑ p ∈ appendixTranspositionPairs N,
            Slice.FKN.functionAction κ (appendixSwapPair p) f) +
        (1 / ((appendixDoubleTranspositionClassSupport N).card : ℂ)) •
          (∑ g ∈ appendixDoubleTranspositionClassSupport N,
            Slice.FKN.functionAction κ g f) := by
  unfold appendixDisjointOperator
  rw [appendixFunctionAction_add, appendixFunctionAction_sub,
    appendixFunctionAction_one, appendixFunctionAction_smul,
    appendixFunctionAction_smul]
  rw [appendixFunctionAction_transpositionSum,
    appendixFunctionAction_doubleTranspositionSum]

/-- The appendix class-sum operator is self-adjoint for the uniform Hermitian pairing. -/
lemma appendixComplexInner_appendixFunctionAction_selfAdjoint
    {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (f k : Slice.FKN.Multislice N c κ → ℂ) :
    appendixComplexInner f
        (appendixFunctionAction hsum hpos (appendixDisjointOperator N) k) =
      appendixComplexInner
        (appendixFunctionAction hsum hpos (appendixDisjointOperator N) f) k := by
  rw [appendixFunctionAction_disjointOperator_eq,
    appendixFunctionAction_disjointOperator_eq]
  rw [appendixComplexInner_add_right, appendixComplexInner_sub_right,
    appendixComplexInner_smul_right, appendixComplexInner_smul_right,
    appendixComplexInner_sum_right, appendixComplexInner_sum_right]
  rw [appendixComplexInner_add_left, appendixComplexInner_sub_left,
    appendixComplexInner_smul_left, appendixComplexInner_smul_left,
    appendixComplexInner_sum_left, appendixComplexInner_sum_left]
  have hpair :
      star (2 / ((appendixTranspositionPairs N).card : ℂ)) =
        2 / ((appendixTranspositionPairs N).card : ℂ) := by
    norm_num
  have hdouble :
      star (1 / ((appendixDoubleTranspositionClassSupport N).card : ℂ)) =
        1 / ((appendixDoubleTranspositionClassSupport N).card : ℂ) := by
    norm_num
  rw [hpair, hdouble]
  have htrans :
      (∑ p ∈ appendixTranspositionPairs N,
        appendixComplexInner f
          (Slice.FKN.functionAction κ (appendixSwapPair p) k)) =
      ∑ p ∈ appendixTranspositionPairs N,
        appendixComplexInner
          (Slice.FKN.functionAction κ (appendixSwapPair p) f) k := by
    apply Finset.sum_congr rfl
    intro p hp
    apply appendixComplexInner_functionAction_involution
    simp [appendixSwapPair]
  have hdoubleSum :
      (∑ g ∈ appendixDoubleTranspositionClassSupport N,
        appendixComplexInner f (Slice.FKN.functionAction κ g k)) =
      ∑ g ∈ appendixDoubleTranspositionClassSupport N,
        appendixComplexInner (Slice.FKN.functionAction κ g f) k := by
    apply Finset.sum_congr rfl
    intro g hg
    exact appendixComplexInner_functionAction_involution g
      (appendixDoubleTransposition_involution hg) f k
  rw [htrans, hdoubleSum]

/-! ### Fixed disjoint-pair derivative energy

The disjoint second difference of the appendix, written through the function-level action. The
next lemmas record the group-action identities used in the fixed-pair energy calculation. -/

lemma appendixFunctionAction_algebra_mul
    {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (z w : RepresentationTheory.PartitionAuxiliary.natIndexedType N)
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    appendixFunctionAction hsum hpos (z * w) f =
      appendixFunctionAction hsum hpos z
        (appendixFunctionAction hsum hpos w f) := by
  let pfun := Slice.FKN.permutationModuleFunctions κ hsum hpos
  let x := pfun.symm f
  change pfun ((z * w) • x) =
    pfun (z • pfun.symm (pfun (w • x)))
  rw [pfun.symm_apply_apply]
  rw [mul_smul]

lemma appendixFunctionAction_disjointFactorizationSum
    {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    appendixFunctionAction hsum hpos
        (appendixDisjointFactorizationSum N) f =
      ∑ z ∈ appendixDisjointSource N,
        Slice.FKN.functionAction κ
          (appendixSwapPair z.1 * appendixSwapPair z.2) f := by
  unfold appendixDisjointFactorizationSum
  rw [Finset.sum_sigma']
  unfold appendixFunctionAction
  rw [Finset.sum_smul, map_sum]
  apply Finset.sum_congr rfl
  intro z hz
  change (Slice.FKN.permutationModuleFunctions κ hsum hpos)
      ((appendixPairTerm z.1 * appendixPairTerm z.2) •
        (Slice.FKN.permutationModuleFunctions κ hsum hpos).symm f) =
      _
  rw [show appendixPairTerm z.1 * appendixPairTerm z.2 =
      MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
        (appendixSwapPair z.1 * appendixSwapPair z.2) by
        exact appendixPairTerm_mul N z.1 z.2]
  rw [Slice.FKN.permutationModuleFunctions_action]
  simp [Slice.FKN.functionAction]

lemma appendixDisjointSource_sum_deriv {N c : ℕ} (hN : 4 ≤ N)
    {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    (∑ z ∈ appendixDisjointSource N,
      appendixDisjointSecondDerivComplex z.1 z.2 f) =
      (appendixDisjointSource N).card • f -
        ((N - 2) * (N - 3) / 2 : ℕ) •
          (∑ p ∈ appendixTranspositionPairs N,
            Slice.FKN.functionAction κ (appendixSwapPair p) f) -
        ((N - 2) * (N - 3) / 2 : ℕ) •
          (∑ p ∈ appendixTranspositionPairs N,
            Slice.FKN.functionAction κ (appendixSwapPair p) f) +
        appendixFunctionAction hsum hpos
          (appendixDisjointFactorizationSum N) f := by
  unfold appendixDisjointSecondDerivComplex
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_const, appendixDisjointSource_sum_firstAction hN,
    appendixDisjointSource_sum_secondAction hN]
  have hproduct :
      (∑ z ∈ appendixDisjointSource N,
        Slice.FKN.functionAction κ (appendixSwapPair z.1)
          (Slice.FKN.functionAction κ (appendixSwapPair z.2) f)) =
      ∑ z ∈ appendixDisjointSource N,
        Slice.FKN.functionAction κ
          (appendixSwapPair z.1 * appendixSwapPair z.2) f := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [appendixMultisliceFunctionAction_mul]
  rw [hproduct, ← appendixFunctionAction_disjointFactorizationSum hsum hpos f]

/-- In the balanced 3-color multislice, every partition `λ` majorizing the weight partition
`(2n, 2n, 2n)` has at most three rows. This restricts the component sum in
`polynomial_spectral_gap` to three-row partitions. -/

lemma bkm_three_row_support (n : ℕ) (hn : 2 ≤ n) (lam : Nat.Partition (wordLen n))
    (hmajor : Slice.FKN.majorizes (wordLen n) lam
      (Slice.FKN.weightPartition (fun _ : Fin 3 => 2 * n)
        (by simp [wordLen]; ring) (by intro _i; omega))) :
    (sortedParts lam).length ≤ 3 := by
  have hsum : ∑ i : Fin 3, 2 * n = wordLen n := by
    simp [wordLen]
    ring
  have hpos : ∀ _i : Fin 3, 0 < 2 * n := by
    intro _i
    omega
  have hprefix_lt (c : ℕ) (hc : c < (sortedParts lam).length) :
      ((sortedParts lam).take c).sum < wordLen n := by
    have hpos_lam : ∀ x ∈ (sortedParts lam), 0 < x := by
      intro x hx
      have hsort := Multiset.sort_eq lam.parts (· ≥ ·)
      have hx' : x ∈ lam.parts := by
        rw [← hsort]
        exact hx
      exact lam.parts_pos hx'
    have hsum_lam : (sortedParts lam).sum = wordLen n :=
      RepresentationTheory.Partition.YoungDiagram.sum_sortedParts (wordLen n) lam
    have htake_le :
        ((sortedParts lam).take (c + 1)).sum ≤ (sortedParts lam).sum :=
      List.Sublist.sum_le_sum (List.take_sublist (c + 1) (sortedParts lam)) (by
        intro x hx
        exact Nat.zero_le x)
    have hstep :
        ((sortedParts lam).take c).sum < ((sortedParts lam).take (c + 1)).sum := by
      rw [List.sum_take_succ (sortedParts lam) c hc]
      have hentry : 0 < (sortedParts lam)[c] := hpos_lam _ (List.getElem_mem hc)
      omega
    rw [hsum_lam] at htake_le
    exact hstep.trans_le htake_le
  by_contra hle
  have hc : 3 < (sortedParts lam).length := Nat.lt_of_not_ge hle
  have hprefix := hprefix_lt 3 hc
  have hweight_len :
      (sortedParts (Slice.FKN.weightPartition (fun _ : Fin 3 => 2 * n) hsum hpos)).length = 3 :=
    Slice.FKN.weight_sorted_length _ hsum hpos
  have hweight_take :
      ((sortedParts (Slice.FKN.weightPartition (fun _ : Fin 3 => 2 * n) hsum hpos)).take 3).sum =
        wordLen n := by
    rw [List.take_of_length_le (by omega)]
    exact RepresentationTheory.Partition.YoungDiagram.sum_sortedParts (wordLen n)
      (Slice.FKN.weightPartition (fun _ : Fin 3 => 2 * n) hsum hpos)
  have hmajor_c :
      ((sortedParts (Slice.FKN.weightPartition (fun _ : Fin 3 => 2 * n) hsum hpos)).take 3).sum ≤
        ((sortedParts lam).take 3).sum := by
    simpa only [RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList] using hmajor 3
  rw [hweight_take] at hmajor_c
  exact (not_lt_of_ge hmajor_c) hprefix

/-- A partition with at most three rows is `(N - k, k - s, s)` with `2s ≤ k` and
`N = 2k - s + m`. -/

lemma appendix_three_row_parameterization (N : ℕ)
    (lam : Nat.Partition N) (hrows : (sortedParts lam).length ≤ 3) :
    ∃ k s m : ℕ,
      2 * s ≤ k ∧ N = 2 * k - s + m ∧
      (sortedParts lam).getD 0 0 = N - k ∧
      (sortedParts lam).getD 1 0 = k - s ∧
      (sortedParts lam).getD 2 0 = s := by
  let l := (sortedParts lam)
  have hsum : l.sum = N := by
    simpa [l] using RepresentationTheory.Partition.YoungDiagram.sum_sortedParts N lam
  have hlen : l.length ≤ 3 := by
    simpa [l] using hrows
  have hsorted : l.Pairwise (fun x y : ℕ => x ≥ y) := by
    dsimp [l, RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList]
    exact Multiset.pairwise_sort lam.parts (fun a b : ℕ => a ≥ b)
  change ∃ k s m : ℕ,
      2 * s ≤ k ∧ N = 2 * k - s + m ∧
      l.getD 0 0 = N - k ∧
      l.getD 1 0 = k - s ∧
      l.getD 2 0 = s
  cases hlist : l with
  | nil =>
      have hN : N = 0 := by
        simpa [hlist] using hsum.symm
      refine ⟨0, 0, 0, by omega, ?_, ?_, ?_, ?_⟩ <;>
        simp [hN]
  | cons a t =>
      cases ht : t with
      | nil =>
          have hN : N = a := by
            simpa [hlist, ht] using hsum.symm
          refine ⟨0, 0, a, by omega, ?_, ?_, ?_, ?_⟩ <;>
            simp [hN]
      | cons b t =>
          cases ht' : t with
          | nil =>
              have hsum' := hsum
              simp [hlist, ht, ht'] at hsum'
              have hsorted' := hsorted
              rw [hlist, ht, ht'] at hsorted'
              have hab : b ≤ a := by
                exact (List.pairwise_cons.mp hsorted').1 b (by simp)
              refine ⟨b, 0, a - b, by omega, ?_, ?_, ?_, ?_⟩ <;>
                (try simp) <;> omega
          | cons c t =>
              cases ht'' : t with
              | nil =>
                  have hsum' := hsum
                  simp [hlist, ht, ht', ht''] at hsum'
                  have hsorted' := hsorted
                  rw [hlist, ht, ht', ht''] at hsorted'
                  have hab : b ≤ a := by
                    exact (List.pairwise_cons.mp hsorted').1 b (by simp)
                  have hbc : c ≤ b := by
                    exact (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted').2).1 c
                      (by simp)
                  refine ⟨b + c, c, a - b, by omega, ?_, ?_, ?_, ?_⟩ <;>
                    (try simp) <;> omega
              | cons d t =>
                  simp [hlist, ht, ht', ht''] at *
                  omega

/-- For the three-row partition `(N - k, k - s, s)`, the content sum is `appendixContentSumOne`. -/

lemma appendix_content_sum_one_three_row
    (N : ℕ) (hN : 3 ≤ N) (lam : Nat.Partition N)
    (hrows : (sortedParts lam).length ≤ 3)
    (k s m : ℕ)
    (hparam : 2 * s ≤ k ∧ N = 2 * k - s + m ∧
      (sortedParts lam).getD 0 0 = N - k ∧
      (sortedParts lam).getD 1 0 = k - s ∧
      (sortedParts lam).getD 2 0 = s) :
    (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℝ) =
      appendixContentSumOne (N : ℝ) (k : ℝ) (s : ℝ) := by
  have hnum := Slice.FKN.frobenius_numerator_eq_twice_content
    (n := N) lam
  have hw : (lam.parts.sort (· ≥ ·)).length ≤ 3 := by
    simpa [RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList] using hrows
  have h0 : (sortedParts lam).getD 0 0 = N - k := hparam.2.2.1
  have h1 : (sortedParts lam).getD 1 0 = k - s := hparam.2.2.2.1
  have h2 : (sortedParts lam).getD 2 0 = s := hparam.2.2.2.2
  have hcontent :
      (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℝ) =
        (1 / 2 : ℝ) *
          (∑ i ∈ Finset.range N,
            (((sortedParts lam).getD i 0 : ℝ) ^ 2 -
              (2 * ((i : ℝ) + 1) - 1) * ((sortedParts lam).getD i 0 : ℝ))) := by
    rw [hnum]
    ring
  rw [hcontent]
  change (1 / 2 : ℝ) *
      (∑ i ∈ Finset.range N,
        (((sortedParts lam).getD i 0 : ℝ) ^ 2 -
          (2 * ((i : ℝ) + 1) - 1) * ((sortedParts lam).getD i 0 : ℝ))) =
    appendixContentSumOne (N : ℝ) (k : ℝ) (s : ℝ)
  let f : ℕ → ℝ → ℝ := fun i a =>
    a ^ 2 - (2 * ((i : ℝ) + 1) - 1) * a
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range N := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
  have hzero : ∀ i ∈ Finset.range N, i ∉ ({0, 1, 2} : Finset ℕ) →
      f i ((sortedParts lam).getD i 0 : ℝ) = 0 := by
    intro i hi hnot
    have hi3 : 3 ≤ i := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      omega
    have hlen : (sortedParts lam).length ≤ i := hw.trans hi3
    have hget : (sortedParts lam).getD i 0 = 0 :=
      List.getD_eq_default _ _ hlen
    rw [hget]
    simp [f]
  have hsum := Finset.sum_subset hsub hzero
  have hsum' :
      (∑ i ∈ Finset.range N, f i ((sortedParts lam).getD i 0 : ℝ)) =
        f 0 ((sortedParts lam).getD 0 0 : ℝ) +
          f 1 ((sortedParts lam).getD 1 0 : ℝ) +
            f 2 ((sortedParts lam).getD 2 0 : ℝ) := by
    rw [← hsum]
    simp [f]
    ring
  change (1 / 2 : ℝ) *
      (∑ i ∈ Finset.range N, f i ((sortedParts lam).getD i 0 : ℝ)) =
    appendixContentSumOne (N : ℝ) (k : ℝ) (s : ℝ)
  rw [hsum']
  rw [h0, h1, h2]
  have hsk : s ≤ k := by omega
  have hkN : k ≤ N := by omega
  rw [Nat.cast_sub hkN, Nat.cast_sub hsk]
  simp only [appendixContentSumOne]
  ring

/-- The Specht scalar of the appendix operator on `S^λ`, as a real number:
`1 - 4C₁/(N(N-1)) + 4(C₁² - 3C₂ + N(N-1))/(N(N-1)(N-2)(N-3))`, with `C₁` the content sum and
`C₂` the content-square sum of `λ`. -/

def appendixSpechtScalar (N : ℕ) (lam : Nat.Partition N) : ℝ :=
  1 - 4 * (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℝ) / ((N * (N - 1) : ℕ) : ℝ) +
    4 * ((RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℝ)^2 -
      3 * (appendixContentSquareSum lam).re +
      ((N * (N - 1) : ℕ) : ℝ)) /
      ((N * (N - 1) * (N - 2) * (N - 3) : ℕ) : ℝ)

/-- The appendix operator acts on each Young-rule component by the real scalar
`appendixSpechtScalar`. -/

lemma appendixFunctionAction_componentComplex_realScalar
    {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (hN : 4 ≤ N) (lam : Nat.Partition N)
    (f : Slice.FKN.Multislice N c κ → ℝ) :
    appendixFunctionAction hsum hpos (appendixDisjointOperator N)
        (Slice.FKN.componentComplex κ hsum hpos lam f) =
      (appendixSpechtScalar N lam : ℂ) •
        Slice.FKN.componentComplex κ hsum hpos lam f := by
  rw [appendixFunctionAction_componentComplex hsum hpos hN lam f]
  apply congrArg (fun a : ℂ =>
    a • Slice.FKN.componentComplex κ hsum hpos lam f)
  unfold appendixSpechtScalar
  rw [appendixContentSquareSum_real lam]
  push_cast
  rfl

lemma appendixFunctionAction_sum_fn {N c : ℕ} {κ : Fin c → ℕ}
    {ι : Type*} [DecidableEq ι]
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (s : Finset ι) (z : RepresentationTheory.PartitionAuxiliary.natIndexedType N)
    (f : ι → Slice.FKN.Multislice N c κ → ℂ) :
    appendixFunctionAction hsum hpos z (∑ i ∈ s, f i) =
      ∑ i ∈ s, appendixFunctionAction hsum hpos z (f i) := by
  unfold appendixFunctionAction
  rw [map_sum, Finset.smul_sum, map_sum]

lemma appendixFunctionAction_spectralGrouped_componentComplex
    {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (hN : 4 ≤ N) (s : Finset (Nat.Partition N))
    (a : Nat.Partition N)
    (f : Slice.FKN.Multislice N c κ → ℝ) :
    appendixFunctionAction hsum hpos (appendixDisjointOperator N)
        (Slice.FKN.spectralGrouped s
          (fun mu => appendixSpechtScalar N mu)
          (fun mu => Slice.FKN.componentComplex κ hsum hpos mu f) a) =
      (appendixSpechtScalar N a : ℂ) •
        Slice.FKN.spectralGrouped s
          (fun mu => appendixSpechtScalar N mu)
          (fun mu => Slice.FKN.componentComplex κ hsum hpos mu f) a := by
  let e := fun mu : Nat.Partition N => appendixSpechtScalar N mu
  let g := fun mu : Nat.Partition N =>
    Slice.FKN.componentComplex κ hsum hpos mu f
  have hsumfun :
      Slice.FKN.spectralGrouped s e g a =
        ∑ b ∈ s, if Slice.FKN.spectralRepresentative s e a = a ∧
            Slice.FKN.spectralRepresentative s e b = a then
          g b else 0 := by
    funext u
    change (∑ b ∈ s,
      if Slice.FKN.spectralRepresentative s e a = a ∧
          Slice.FKN.spectralRepresentative s e b = a then
        g b else 0) u = _
    rw [Finset.sum_apply]
  rw [hsumfun]
  rw [appendixFunctionAction_sum_fn hsum hpos]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hcond : Slice.FKN.spectralRepresentative s e a = a ∧
      Slice.FKN.spectralRepresentative s e b = a
  · simp only [hcond, true_and, ite_true]
    dsimp [g]
    rw [appendixFunctionAction_componentComplex_realScalar hsum hpos hN b f]
    have heq : appendixSpechtScalar N b = appendixSpechtScalar N a := by
      calc
        appendixSpechtScalar N b =
            appendixSpechtScalar N
              (Slice.FKN.spectralRepresentative s e b) :=
          (Slice.FKN.spectralRepresentative_eigen hb).symm
        _ = appendixSpechtScalar N a := by
          rw [hcond.2]
    rw [heq]
    rfl
  · simp only [hcond, ite_false, smul_zero]
    simp [appendixFunctionAction]

lemma appendixComplexInner_spectralGrouped_cross_eq_zero
    {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (hN : 4 ≤ N) (s : Finset (Nat.Partition N))
    (a b : Nat.Partition N)
    (hne : appendixSpechtScalar N a ≠ appendixSpechtScalar N b)
    (f : Slice.FKN.Multislice N c κ → ℝ) :
    appendixComplexInner
        (Slice.FKN.spectralGrouped s
          (fun mu => appendixSpechtScalar N mu)
          (fun mu => Slice.FKN.componentComplex κ hsum hpos mu f) a)
        (Slice.FKN.spectralGrouped s
          (fun mu => appendixSpechtScalar N mu)
          (fun mu => Slice.FKN.componentComplex κ hsum hpos mu f) b) = 0 := by
  let Ga :=
    Slice.FKN.spectralGrouped s
      (fun mu => appendixSpechtScalar N mu)
      (fun mu => Slice.FKN.componentComplex κ hsum hpos mu f) a
  let Gb :=
    Slice.FKN.spectralGrouped s
      (fun mu => appendixSpechtScalar N mu)
      (fun mu => Slice.FKN.componentComplex κ hsum hpos mu f) b
  have hself :=
    appendixComplexInner_appendixFunctionAction_selfAdjoint hsum hpos Ga Gb
  have hGa :=
    appendixFunctionAction_spectralGrouped_componentComplex
      hsum hpos hN s a f
  have hGb :=
    appendixFunctionAction_spectralGrouped_componentComplex
      hsum hpos hN s b f
  change appendixComplexInner Ga Gb = 0
  rw [hGa] at hself
  rw [hGb] at hself
  rw [appendixComplexInner_smul_right, appendixComplexInner_smul_left] at hself
  have hstar_a :
      star (appendixSpechtScalar N a : ℂ) =
        appendixSpechtScalar N a := by
    simp
  rw [hstar_a] at hself
  have hdiff :
      ((appendixSpechtScalar N b : ℂ) - appendixSpechtScalar N a) *
          appendixComplexInner Ga Gb = 0 := by
    rw [sub_mul]
    exact sub_eq_zero.mpr hself
  have hneC : (appendixSpechtScalar N b : ℂ) -
      appendixSpechtScalar N a ≠ 0 := by
    intro hzero
    apply hne
    have hba : appendixSpechtScalar N b = appendixSpechtScalar N a := by
      apply_mod_cast sub_eq_zero.mp hzero
    exact hba.symm
  rcases mul_eq_zero.mp hdiff with hzero | hinner
  · exact (hneC hzero).elim
  · exact hinner

lemma appendixComplexInner_spectralGrouped_pair_eq_zero
    {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (hN : 4 ≤ N) (s : Finset (Nat.Partition N))
    (a b : Nat.Partition N) (ha : a ∈ s) (hb : b ∈ s)
    (hne : a ≠ b)
    (f : Slice.FKN.Multislice N c κ → ℝ) :
    appendixComplexInner
        (Slice.FKN.spectralGrouped s
          (fun mu => appendixSpechtScalar N mu)
          (fun mu => Slice.FKN.componentComplex κ hsum hpos mu f) a)
        (Slice.FKN.spectralGrouped s
          (fun mu => appendixSpechtScalar N mu)
          (fun mu => Slice.FKN.componentComplex κ hsum hpos mu f) b) = 0 := by
  let e : Nat.Partition N → ℝ :=
    fun mu => appendixSpechtScalar N mu
  let g : Nat.Partition N →
      Slice.FKN.Multislice N c κ → ℂ :=
    fun mu => Slice.FKN.componentComplex κ hsum hpos mu f
  let Ga : Slice.FKN.Multislice N c κ → ℂ :=
    Slice.FKN.spectralGrouped s e g a
  let Gb : Slice.FKN.Multislice N c κ → ℂ :=
    Slice.FKN.spectralGrouped s e g b
  change appendixComplexInner Ga Gb = 0
  by_cases he : appendixSpechtScalar N a ≠ appendixSpechtScalar N b
  · simpa [Ga, Gb, e, g] using
      (appendixComplexInner_spectralGrouped_cross_eq_zero
        (κ := κ) (hsum := hsum) (hpos := hpos) (hN := hN) (s := s)
        (a := a) (b := b) (hne := he) (f := f))
  · have heq : e a = e b := by
      simpa [e] using not_ne_iff.mp he
    by_cases hfixa : Slice.FKN.spectralRepresentative s e a = a
    · by_cases hfixb : Slice.FKN.spectralRepresentative s e b = b
      · have hrep := Slice.FKN.spectralRepresentative_eq_of_eq
          (s := s) (e := e) heq ha hb
        have hab : a = b := hfixa.symm.trans (hrep.trans hfixb)
        exact (hne hab).elim
      · have hz := Slice.FKN.spectralGrouped_zero_of_not_fixed
          (g := g) hfixb
        change appendixComplexInner Ga
          (Slice.FKN.spectralGrouped s e g b) = 0
        rw [hz]
        simp [appendixComplexInner, appendixComplexAverage]
    · have hz := Slice.FKN.spectralGrouped_zero_of_not_fixed
          (g := g) hfixa
      change appendixComplexInner
          (Slice.FKN.spectralGrouped s e g a) Gb = 0
      rw [hz]
      simp [appendixComplexInner, appendixComplexAverage]

lemma appendixComplexInner_spectralGrouped_energy
    {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (hN : 4 ≤ N) (s : Finset (Nat.Partition N))
    (f : Slice.FKN.Multislice N c κ → ℝ) :
    appendixComplexInner
        (∑ a ∈ s, Slice.FKN.spectralGrouped s
          (fun mu => appendixSpechtScalar N mu)
          (fun mu => Slice.FKN.componentComplex κ hsum hpos mu f) a)
        (appendixFunctionAction hsum hpos (appendixDisjointOperator N)
          (∑ a ∈ s, Slice.FKN.spectralGrouped s
            (fun mu => appendixSpechtScalar N mu)
            (fun mu => Slice.FKN.componentComplex κ hsum hpos mu f) a)) =
      ∑ a ∈ s, (appendixSpechtScalar N a : ℂ) *
        appendixComplexInner
          (Slice.FKN.spectralGrouped s
            (fun mu => appendixSpechtScalar N mu)
            (fun mu => Slice.FKN.componentComplex κ hsum hpos mu f) a)
          (Slice.FKN.spectralGrouped s
            (fun mu => appendixSpechtScalar N mu)
            (fun mu => Slice.FKN.componentComplex κ hsum hpos mu f) a) := by
  let e : Nat.Partition N → ℝ :=
    fun mu => appendixSpechtScalar N mu
  let g : Nat.Partition N →
      Slice.FKN.Multislice N c κ → ℂ :=
    fun mu => Slice.FKN.componentComplex κ hsum hpos mu f
  let G : Nat.Partition N →
      Slice.FKN.Multislice N c κ → ℂ :=
    fun a => Slice.FKN.spectralGrouped s e g a
  have haction :
      appendixFunctionAction hsum hpos (appendixDisjointOperator N)
          (∑ a ∈ s, G a) =
        ∑ a ∈ s, (e a : ℂ) • G a := by
    rw [appendixFunctionAction_sum_fn hsum hpos]
    apply Finset.sum_congr rfl
    intro a ha
    simpa [G, e, g] using
      (appendixFunctionAction_spectralGrouped_componentComplex
        (κ := κ) (hsum := hsum) (hpos := hpos) (hN := hN) (s := s)
        (a := a) (f := f))
  change appendixComplexInner (∑ a ∈ s, G a)
      (appendixFunctionAction hsum hpos (appendixDisjointOperator N)
        (∑ a ∈ s, G a)) =
    ∑ a ∈ s, (e a : ℂ) * appendixComplexInner (G a) (G a)
  rw [haction, appendixComplexInner_sum_left]
  apply Finset.sum_congr rfl
  intro a ha
  have hrow :
      appendixComplexInner (G a)
          (∑ b ∈ s, (e b : ℂ) • G b) =
        (e a : ℂ) * appendixComplexInner (G a) (G a) := by
    rw [appendixComplexInner_sum_right]
    rw [Finset.sum_eq_single a]
    · rw [appendixComplexInner_smul_right]
    · intro b hb hba
      rw [appendixComplexInner_smul_right]
      rw [appendixComplexInner_spectralGrouped_pair_eq_zero
        hsum hpos hN s a b ha hb hba.symm f]
      simp
    · intro hnot
      exact (hnot ha).elim
  exact hrow

/-- Parseval identity for the components grouped by equal Specht scalar. -/

lemma appendixComplexInner_spectralGrouped_parseval
    {N c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i, κ i = N) (hpos : ∀ i, 0 < κ i)
    (hN : 4 ≤ N) (s : Finset (Nat.Partition N))
    (f : Slice.FKN.Multislice N c κ → ℝ) :
    appendixComplexInner
        (∑ a ∈ s, Slice.FKN.spectralGrouped s
          (fun mu => appendixSpechtScalar N mu)
          (fun mu => Slice.FKN.componentComplex κ hsum hpos mu f) a)
        (∑ a ∈ s, Slice.FKN.spectralGrouped s
          (fun mu => appendixSpechtScalar N mu)
          (fun mu => Slice.FKN.componentComplex κ hsum hpos mu f) a) =
      ∑ a ∈ s, appendixComplexInner
        (Slice.FKN.spectralGrouped s
          (fun mu => appendixSpechtScalar N mu)
          (fun mu => Slice.FKN.componentComplex κ hsum hpos mu f) a)
        (Slice.FKN.spectralGrouped s
          (fun mu => appendixSpechtScalar N mu)
          (fun mu => Slice.FKN.componentComplex κ hsum hpos mu f) a) := by
  let e : Nat.Partition N → ℝ :=
    fun mu => appendixSpechtScalar N mu
  let g : Nat.Partition N →
      Slice.FKN.Multislice N c κ → ℂ :=
    fun mu => Slice.FKN.componentComplex κ hsum hpos mu f
  let G : Nat.Partition N →
      Slice.FKN.Multislice N c κ → ℂ :=
    fun a => Slice.FKN.spectralGrouped s e g a
  change appendixComplexInner (∑ a ∈ s, G a) (∑ a ∈ s, G a) =
    ∑ a ∈ s, appendixComplexInner (G a) (G a)
  rw [appendixComplexInner_sum_left]
  apply Finset.sum_congr rfl
  intro a ha
  rw [appendixComplexInner_sum_right]
  apply Finset.sum_eq_single a
  · intro b hb hba
    simpa [G, e, g] using
      (appendixComplexInner_spectralGrouped_pair_eq_zero
        (κ := κ) (hsum := hsum) (hpos := hpos) (hN := hN) (s := s)
        (a := a) (b := b) ha hb hba.symm f)
  · intro hnot
    exact (hnot ha).elim

/-- The top Young component (the indiscrete partition) of any function is constant. -/

lemma appendixComponentComplex_top_isConstant
    {n c : ℕ} {κ : Fin c → ℕ}
    (hn : 2 ≤ n) (hsum : ∑ i, κ i = n) (hpos : ∀ i, 0 < κ i)
    (f : Slice.FKN.Multislice n c κ → ℝ) :
    ∃ r : ℂ,
      Slice.FKN.componentComplex κ hsum hpos
          (Nat.Partition.indiscrete n) f = fun _ => r := by
  classical
  let pfun := Slice.FKN.permutationModuleFunctions κ hsum hpos
  let x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n
      (Slice.FKN.weightPartition κ hsum hpos) :=
    pfun.symm (fun u => (f u : ℂ))
  have hfix (σ : Equiv.Perm (Fin n)) :
      Slice.FKN.functionAction κ σ
          (Slice.FKN.componentComplex κ hsum hpos
            (Nat.Partition.indiscrete n) f) =
        Slice.FKN.componentComplex κ hsum hpos
          (Nat.Partition.indiscrete n) f := by
    have hvec := Slice.FKN.componentVector_top_group_fixed
      (κ := κ) (hsum := hsum) (hpos := hpos) hn σ x
    have hfun := congrArg pfun hvec
    rw [Slice.FKN.permutationModuleFunctions_action] at hfun
    simpa [pfun, x, Slice.FKN.componentComplex] using hfun
  obtain ⟨u₀⟩ := Slice.FKN.Multislice.nonempty hsum
  refine ⟨Slice.FKN.componentComplex κ hsum hpos
      (Nat.Partition.indiscrete n) f u₀, ?_⟩
  funext u
  obtain ⟨σ, hσ⟩ := Slice.FKN.permAction_transitive u₀ u
  have hu := congrFun (hfix σ) u₀
  simpa [Slice.FKN.functionAction,
    Slice.FKN.smul_eq_permAction_inv, hσ] using hu

lemma appendix_content_square_sum_three_row
    (N : ℕ) (lam : Nat.Partition N) (hrows : (sortedParts lam).length ≤ 3)
    (k s m : ℕ)
    (hparam : 2 * s ≤ k ∧ N = 2 * k - s + m ∧
      (sortedParts lam).getD 0 0 = N - k ∧
      (sortedParts lam).getD 1 0 = k - s ∧
      (sortedParts lam).getD 2 0 = s) :
    appendixContentSquareSum lam =
      (appendixContentSumTwo (N : ℝ) (k : ℝ) (s : ℝ) : ℂ) := by
  have hw : (lam.parts.sort (· ≥ ·)).length ≤ 3 := by
    simpa [RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList] using hrows
  have hrow := appendix_content_square_rows_three (lam.parts.sort (· ≥ ·)) hw
  have h0 :
      (lam.parts.sort (· ≥ ·)).getD 0 0 = N - k := by
    simpa [RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList] using hparam.2.2.1
  have h1 :
      (lam.parts.sort (· ≥ ·)).getD 1 0 = k - s := by
    simpa [RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList] using hparam.2.2.2.1
  have h2 :
      (lam.parts.sort (· ≥ ·)).getD 2 0 = s := by
    simpa [RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList] using hparam.2.2.2.2
  unfold appendixContentSquareSum
  change (∑ p ∈ YoungDiagram.cellsOfRowLens (lam.parts.sort (· ≥ ·)),
      ((((p.2 : ℤ) - (p.1 : ℤ) : ℤ) : ℂ) ^ 2)) =
    (appendixContentSumTwo (N : ℝ) (k : ℝ) (s : ℝ) : ℂ)
  rw [hrow, h0, h1, h2]
  unfold appendixContentSumTwo
  have hsk : s ≤ k := by
    omega
  have hkN : k ≤ N := by
    omega
  rw [Nat.cast_sub hkN, Nat.cast_sub hsk]
  push_cast
  ring

/-- For a three-row partition `(N - k, k - s, s)`, the Specht scalar is `4 P_{N,k,s}` over
`N(N-1)(N-2)(N-3)`. -/

lemma appendix_specht_scalar_eq_fourP_three_row
    (N : ℕ) (hN : 4 ≤ N) (lam : Nat.Partition N)
    (hrows : (sortedParts lam).length ≤ 3)
    (k s m : ℕ)
    (hparam : 2 * s ≤ k ∧ N = 2 * k - s + m ∧
      (sortedParts lam).getD 0 0 = N - k ∧
      (sortedParts lam).getD 1 0 = k - s ∧
      (sortedParts lam).getD 2 0 = s) :
    appendixSpechtScalar N lam =
      4 * appendixP (N : ℝ) (k : ℝ) (s : ℝ) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) := by
  have hcontent := appendix_content_sum_one_three_row N (by omega) lam hrows k s m hparam
  have hsquare := appendix_content_square_sum_three_row N lam hrows k s m hparam
  have hsquareR :
      (appendixContentSquareSum lam).re =
        appendixContentSumTwo (N : ℝ) (k : ℝ) (s : ℝ) := by
    rw [hsquare]
    norm_num
  unfold appendixSpechtScalar
  rw [hcontent, hsquareR]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N),
    Nat.cast_sub (by omega : 3 ≤ N)]
  push_cast
  have hN0 : (N : ℝ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  have hN1R : (1 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 1 < N by omega)
  have hN2R : (2 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 2 < N by omega)
  have hN3R : (3 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 3 < N by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    linarith
  have hN2 : (N : ℝ) - 2 ≠ 0 := by
    linarith
  have hN3 : (N : ℝ) - 3 ≠ 0 := by
    linarith
  have hden1 : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 :=
    mul_ne_zero hN0 hN1
  have hden4 :
      (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hN0 hN1) hN2) hN3
  simp only [appendixP]
  field_simp [hden1, hden4]
  ring

/-- The appendix polynomial bound in Specht-scalar form: for a three-row partition
`(N - k, k - s, s)` with `k ≥ 2`, `appendixSpechtScalar N λ ≥ 8/((N-1)(N-2))`. -/

theorem appendix_specht_scalar_ge_bound
    (N : ℕ) (hN : 4 ≤ N) (lam : Nat.Partition N)
    (hrows : (sortedParts lam).length ≤ 3)
    (k s m : ℕ)
    (hparam : 2 * s ≤ k ∧ N = 2 * k - s + m ∧
      (sortedParts lam).getD 0 0 = N - k ∧
      (sortedParts lam).getD 1 0 = k - s ∧
      (sortedParts lam).getD 2 0 = s)
    (hk : 2 ≤ k) :
    8 / (((N : ℝ) - 1) * ((N : ℝ) - 2)) ≤
      appendixSpechtScalar N lam := by
  have hscalar := appendix_specht_scalar_eq_fourP_three_row
    N hN lam hrows k s m hparam
  rw [hscalar]
  have hNrepr : (N : ℝ) =
      2 * (k : ℝ) - (s : ℝ) + (m : ℝ) := by
    have hNat := hparam.2.1
    have hsk : s ≤ k := by omega
    have hcast : (N : ℝ) = ((2 * k - s + m : ℕ) : ℝ) := by
      exact_mod_cast hNat
    rw [hcast, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  rw [hNrepr]
  have hP := appendixP_ge_bound k s m hk hparam.1
  let A : ℝ := 2 * (k : ℝ) - (s : ℝ) + (m : ℝ)
  have h4R : (4 : ℝ) ≤ A := by
    dsimp [A]
    rw [← hNrepr]
    exact_mod_cast hN
  have hN0 : 0 < A := by
    linarith
  have hN1 : 0 < A - 1 := by
    linarith
  have hN2 : 0 < A - 2 := by
    linarith
  have hN3 : 0 < A - 3 := by
    linarith
  have hdenShort : 0 < (A - 1) * (A - 2) := mul_pos hN1 hN2
  have hden : 0 < A * (A - 1) * (A - 2) * (A - 3) :=
    mul_pos (mul_pos (mul_pos hN0 hN1) hN2) hN3
  have hleft :
      8 / ((A - 1) * (A - 2)) =
        (8 * A * (A - 3)) / (A * (A - 1) * (A - 2) * (A - 3)) := by
    field_simp [ne_of_gt hdenShort, ne_of_gt hden]
  change 8 / ((A - 1) * (A - 2)) ≤
    4 * appendixP A (k : ℝ) (s : ℝ) /
      (A * (A - 1) * (A - 2) * (A - 3))
  rw [hleft]
  apply (div_le_div_iff_of_pos_right hden).2
  nlinarith [hP]

/-- **The Dirichlet-form comparison for the Specht scalar.**

`(1/4)·(1 - r_λ)² ≤ appendixSpechtScalar N λ`, where `r_λ = Slice.FKN.frobeniusEigenvalue N λ`
is the transposition character ratio. This is the per-partition estimate behind the Section 4
comparison in the proof of Theorem B: substituted for `appendix_specht_scalar_ge_bound` in
`appendix_bkm_grouped_scalar_lower_bound`, it turns the appendix's polynomial gap into the
Dirichlet-form bound needed for the constant gap. -/
theorem appendix_specht_scalar_ge_dirichlet_sq
    (N : ℕ) (hN : 4 ≤ N) (lam : Nat.Partition N)
    (hrows : (sortedParts lam).length ≤ 3)
    (k s m : ℕ)
    (hparam : 2 * s ≤ k ∧ N = 2 * k - s + m ∧
      (sortedParts lam).getD 0 0 = N - k ∧
      (sortedParts lam).getD 1 0 = k - s ∧
      (sortedParts lam).getD 2 0 = s)
    (hk : 2 ≤ k) :
    (1 / 4 : ℝ) * (1 - Slice.FKN.frobeniusEigenvalue N lam) ^ 2 ≤
      appendixSpechtScalar N lam := by
  have hscalar := appendix_specht_scalar_eq_fourP_three_row
    N hN lam hrows k s m hparam
  have hNrepr : (N : ℝ) = 2 * (k : ℝ) - (s : ℝ) + (m : ℝ) := by
    have hNat := hparam.2.1
    have hsk : s ≤ k := by omega
    have hcast : (N : ℝ) = ((2 * k - s + m : ℕ) : ℝ) := by
      exact_mod_cast hNat
    rw [hcast, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  have hcontent := appendix_content_sum_one_three_row N (by omega) lam hrows k s m hparam
  have hfrob : Slice.FKN.frobeniusEigenvalue N lam =
      2 * appendixContentSumOne (N : ℝ) (k : ℝ) (s : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    rw [Slice.FKN.frobeniusEigenvalue_eq_content_fraction, hcontent]
  set A : ℝ := 2 * (k : ℝ) - (s : ℝ) + (m : ℝ) with hA
  have h4R : (4 : ℝ) ≤ A := by
    rw [← hNrepr]
    exact_mod_cast hN
  have hN0 : 0 < A := by linarith
  have hN1 : 0 < A - 1 := by linarith
  have hN2 : 0 < A - 2 := by linarith
  have hN3 : 0 < A - 3 := by linarith
  have hden : 0 < A * (A - 1) * (A - 2) * (A - 3) :=
    mul_pos (mul_pos (mul_pos hN0 hN1) hN2) hN3
  have hAA : 0 < A * (A - 1) := mul_pos hN0 hN1
  have hP := appendixP_ge_dirichlet_sq k s m hk hparam.1
  rw [hscalar, hfrob, hNrepr]
  have hrewrite :
      (1 / 4 : ℝ) * (1 - 2 * appendixContentSumOne A (k : ℝ) (s : ℝ) / (A * (A - 1))) ^ 2 =
        ((A * (A - 1) - 2 * appendixContentSumOne A (k : ℝ) (s : ℝ)) ^ 2 * (A - 2) * (A - 3)) /
          (4 * (A * (A - 1)) ^ 2 * (A - 2) * (A - 3)) := by
    field_simp
  have hright :
      4 * appendixP A (k : ℝ) (s : ℝ) / (A * (A - 1) * (A - 2) * (A - 3)) =
        (16 * appendixP A (k : ℝ) (s : ℝ) * A * (A - 1)) /
          (4 * (A * (A - 1)) ^ 2 * (A - 2) * (A - 3)) := by
    field_simp
    ring
  rw [hrewrite, hright]
  have hdenpos : 0 < 4 * (A * (A - 1)) ^ 2 * (A - 2) * (A - 3) := by positivity
  exact (div_le_div_iff_of_pos_right hdenpos).2 hP

/-! The two endpoint Young shapes, the top `(N)` and the second `(N-1,1)`, have Specht scalar
zero. -/

lemma appendix_specht_scalar_top_eq_zero (N : ℕ) (hN : 4 ≤ N) :
    appendixSpechtScalar N (Nat.Partition.indiscrete N) = 0 := by
  have hrows : (sortedParts (Nat.Partition.indiscrete N)).length ≤ 3 := by
    simp [RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList, Nat.Partition.indiscrete_parts,
      show N ≠ 0 by omega]
  have hparam :
      2 * 0 ≤ 0 ∧ N = 2 * 0 - 0 + N ∧
        (sortedParts (Nat.Partition.indiscrete N)).getD 0 0 = N - 0 ∧
        (sortedParts (Nat.Partition.indiscrete N)).getD 1 0 = 0 - 0 ∧
        (sortedParts (Nat.Partition.indiscrete N)).getD 2 0 = 0 := by
    simp [RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList, Nat.Partition.indiscrete_parts,
      show N ≠ 0 by omega]
  rw [appendix_specht_scalar_eq_fourP_three_row N hN
    (Nat.Partition.indiscrete N) hrows 0 0 N hparam]
  have hN0 : (N : ℝ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    linarith
  have hN2 : (N : ℝ) - 2 ≠ 0 := by
    have h : (2 : ℝ) < N := by exact_mod_cast (show 2 < N by omega)
    linarith
  have hN3 : (N : ℝ) - 3 ≠ 0 := by
    have h : (3 : ℝ) < N := by exact_mod_cast (show 3 < N by omega)
    linarith
  simp only [appendixP, appendixContentSumOne, appendixContentSumTwo]
  field_simp [hN0, hN1, hN2, hN3]
  ring_nf

lemma appendix_specht_scalar_second_eq_zero (N : ℕ) (hN : 4 ≤ N) :
    appendixSpechtScalar N
        (Slice.FKN.secondPartition N (by omega)) = 0 := by
  have hNtwo : 2 ≤ N := by omega
  let second : Nat.Partition N := Slice.FKN.secondPartition N hNtwo
  have hsort : (sortedParts second) = [N - 1, 1] := by
    simpa [second, RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList] using
      Slice.FKN.sort_secondPartition N hNtwo
  have hrows : (sortedParts second).length ≤ 3 := by
    rw [hsort]
    simp
  have hparam :
      2 * 0 ≤ 1 ∧ N = 2 * 1 - 0 + (N - 2) ∧
        (sortedParts second).getD 0 0 = N - 1 ∧
        (sortedParts second).getD 1 0 = 1 - 0 ∧
        (sortedParts second).getD 2 0 = 0 := by
    rw [hsort]
    simp
    omega
  have hN0 : (N : ℝ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    linarith
  have hN2 : (N : ℝ) - 2 ≠ 0 := by
    have h : (2 : ℝ) < N := by exact_mod_cast (show 2 < N by omega)
    linarith
  have hN3 : (N : ℝ) - 3 ≠ 0 := by
    have h : (3 : ℝ) < N := by exact_mod_cast (show 3 < N by omega)
    linarith
  rw [show Slice.FKN.secondPartition N hNtwo = second by rfl]
  rw [appendix_specht_scalar_eq_fourP_three_row N hN second hrows 1 0 (N - 2) hparam]
  simp only [appendixP, appendixContentSumOne, appendixContentSumTwo]
  field_simp [hN0, hN1, hN2, hN3]
  ring_nf

/-- In the balanced BKM multislice, every partition majorizing the weight partition
`(2n, 2n, 2n)`, other than the two endpoint shapes, has Specht scalar at least `8/((N-1)(N-2))`,
`N = 6n`. -/

lemma appendix_specht_scalar_ge_bound_bkm_nonendpoint
    (n : ℕ) (hn : 2 ≤ n) (lam : Nat.Partition (wordLen n))
    (hmajor : Slice.FKN.majorizes (wordLen n) lam
      (Slice.FKN.weightPartition (fun _ : Fin 3 => 2 * n)
        (by simp [wordLen]; ring) (by intro _i; omega)))
    (htop : lam ≠ Nat.Partition.indiscrete (wordLen n))
    (hsecond : lam ≠ Slice.FKN.secondPartition (wordLen n)
      (by simp [wordLen]; omega)) :
    8 / (((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2)) ≤
      appendixSpechtScalar (wordLen n) lam := by
  have hrows := bkm_three_row_support n hn lam hmajor
  obtain ⟨k, s, m, hparam⟩ :=
    appendix_three_row_parameterization (wordLen n) lam hrows
  have hhead := Slice.FKN.head_le_of_not_top_second
    (wordLen n) (by simp [wordLen]; omega) lam htop hsecond
  have hhead' : (sortedParts lam).getD 0 0 ≤ wordLen n - 2 := by
    simpa only [RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList] using hhead
  have hfirst : (sortedParts lam).getD 0 0 = wordLen n - k :=
    hparam.2.2.1
  have hkN : k ≤ wordLen n := by
    omega
  have hineq : wordLen n - k ≤ wordLen n - 2 := by
    rw [← hfirst]
    exact hhead'
  have hN : 2 ≤ wordLen n := by
    simp [wordLen]
    omega
  have hk : 2 ≤ k := by
    omega
  exact appendix_specht_scalar_ge_bound (wordLen n) (by simp [wordLen]; omega) lam hrows
    k s m hparam hk

/-- In the balanced BKM multislice, the spectral group of scalar zero consists of the top and
second Young components. -/

lemma appendix_spectralGrouped_zero_class_eq_top_add_second
    (n : ℕ) (hn : 2 ≤ n)
    (g : Nat.Partition (wordLen n) →
      Slice.FKN.Multislice (wordLen n) 3 (fun _ : Fin 3 => 2 * n) → ℂ) :
    let S : Finset (Nat.Partition (wordLen n)) :=
      Finset.univ.filter (fun lam =>
        Slice.FKN.majorizes (wordLen n) lam
          (Slice.FKN.weightPartition (fun _ : Fin 3 => 2 * n)
            (by simp [wordLen]; ring) (by intro _i; omega)))
    let top : Nat.Partition (wordLen n) := Nat.Partition.indiscrete (wordLen n)
    let second : Nat.Partition (wordLen n) :=
      Slice.FKN.secondPartition (wordLen n) (by simp [wordLen]; omega)
    Slice.FKN.spectralGrouped S (fun lam => appendixSpechtScalar (wordLen n) lam) g
      (Slice.FKN.spectralRepresentative S
        (fun lam => appendixSpechtScalar (wordLen n) lam) top) =
      g top + g second := by
  dsimp
  let S : Finset (Nat.Partition (wordLen n)) :=
    Finset.univ.filter (fun lam =>
      Slice.FKN.majorizes (wordLen n) lam
        (Slice.FKN.weightPartition (fun _ : Fin 3 => 2 * n)
          (by simp [wordLen]; ring) (by intro _i; omega)))
  let top : Nat.Partition (wordLen n) := Nat.Partition.indiscrete (wordLen n)
  let second : Nat.Partition (wordLen n) :=
    Slice.FKN.secondPartition (wordLen n) (by simp [wordLen]; omega)
  let e : Nat.Partition (wordLen n) → ℝ :=
    fun lam => appendixSpechtScalar (wordLen n) lam
  have hN : 2 ≤ wordLen n := by
    simp [wordLen]
    omega
  have hsum : ∑ i : Fin 3, 2 * n = wordLen n := by
    simp [wordLen]
    ring
  have hpos : ∀ i : Fin 3, 0 < 2 * n := by
    intro i
    omega
  have hweightne :
      Slice.FKN.weightPartition (fun _ : Fin 3 => 2 * n) hsum hpos ≠ top := by
    simpa [top] using
      (Slice.FKN.weightPartition_ne_top (wordLen n) 3
        (by simp [wordLen]; omega) (by omega)
        (fun _ : Fin 3 => 2 * n) hsum hpos)
  have htop_mem : top ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Slice.FKN.majorizes_top (wordLen n)
      (by simp [wordLen]; omega) _
  have hsecond_mem : second ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Slice.FKN.majorizes_second_of_not_top (wordLen n) hN
      (Slice.FKN.weightPartition (fun _ : Fin 3 => 2 * n) hsum hpos)
      (by simpa [top] using hweightne)
  have hne : top ≠ second := by
    intro h
    have hcard := congrArg (fun p : Nat.Partition (wordLen n) => p.parts.card) h
    have htopcard : top.parts.card = 1 := by
      simp [top, Nat.Partition.indiscrete_parts,
        show wordLen n ≠ 0 by simp [wordLen]; omega]
    have hsecondcard : second.parts.card = 2 := by
      simp [second, Slice.FKN.secondPartition]
    rw [htopcard, hsecondcard] at hcard
    omega
  have hscalar_top : e top = 0 := by
    simpa [e, top] using
      (appendix_specht_scalar_top_eq_zero (wordLen n)
        (by simp [wordLen]; omega))
  have hscalar_second : e second = 0 := by
    simpa [e, second] using
      (appendix_specht_scalar_second_eq_zero (wordLen n)
        (by simp [wordLen]; omega))
  have hclass : ∀ x ∈ S, e x = 0 → x = top ∨ x = second := by
    intro x hx hxscalar
    by_cases hxtop : x = top
    · exact Or.inl hxtop
    by_cases hxsecond : x = second
    · exact Or.inr hxsecond
    have hmajor :
        Slice.FKN.majorizes (wordLen n) x
          (Slice.FKN.weightPartition (fun _ : Fin 3 => 2 * n) hsum hpos) :=
      (Finset.mem_filter.mp hx).2
    have hbound := appendix_specht_scalar_ge_bound_bkm_nonendpoint
      n hn x hmajor
      (by simpa [top] using hxtop)
      (by simpa [second] using hxsecond)
    have hdenpos :
        0 < ((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2) := by
      have hN1 : (0 : ℝ) < wordLen n - 1 := by
        have h : (1 : ℝ) < wordLen n := by
          exact_mod_cast (show 1 < wordLen n by
            simp [wordLen]
            omega)
        linarith
      have hN2 : (0 : ℝ) < wordLen n - 2 := by
        have h : (2 : ℝ) < wordLen n := by
          exact_mod_cast (show 2 < wordLen n by
            simp [wordLen]
            omega)
        linarith
      exact mul_pos hN1 hN2
    have hdelta : 0 < 8 / (((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2)) :=
      div_pos (by norm_num) hdenpos
    exfalso
    linarith
  let r := Slice.FKN.spectralRepresentative S e top
  have hrf : Slice.FKN.spectralRepresentative S e r = r := by
    exact Slice.FKN.spectralRepresentative_fixed htop_mem
  have hrep_top : Slice.FKN.spectralRepresentative S e top = r := by
    rfl
  have hrep_ab :
      Slice.FKN.spectralRepresentative S e top =
        Slice.FKN.spectralRepresentative S e second :=
    Slice.FKN.spectralRepresentative_eq_of_eq
      (hscalar_top.trans hscalar_second.symm)
      htop_mem hsecond_mem
  have hrep_second : Slice.FKN.spectralRepresentative S e second = r := by
    exact hrep_ab.symm.trans hrep_top
  unfold Slice.FKN.spectralGrouped
  change (∑ x ∈ S,
      if Slice.FKN.spectralRepresentative S e r = r ∧
          Slice.FKN.spectralRepresentative S e x = r then g x else 0) =
        g top + g second
  have hzero_out : ∀ x ∈ S, x ∉ ({top, second} : Finset (Nat.Partition (wordLen n))) →
      (if Slice.FKN.spectralRepresentative S e r = r ∧
          Slice.FKN.spectralRepresentative S e x = r then g x else 0) = 0 := by
    intro x hx hnot
    by_cases hcond :
        Slice.FKN.spectralRepresentative S e r = r ∧
          Slice.FKN.spectralRepresentative S e x = r
    · have hxrep := Slice.FKN.spectralRepresentative_eigen (e := e) hx
      have hrrep : e r = e top := by
        simpa [r] using Slice.FKN.spectralRepresentative_eigen (e := e) htop_mem
      rw [hcond.2] at hxrep
      have hxe : e x = 0 := by
        calc
          e x = e r := hxrep.symm
          _ = e top := hrrep
          _ = 0 := hscalar_top
      rcases hclass x hx hxe with rfl | rfl
      · exact (hnot (by simp)).elim
      · exact (hnot (by simp)).elim
    · simp [hcond]
  have hpair : ({top, second} : Finset (Nat.Partition (wordLen n))) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact htop_mem
    · exact hsecond_mem
  have hsum' := Finset.sum_subset hpair hzero_out
  rw [← hsum']
  simp [hrf, hrep_top, hrep_second, hne]

/-- The scalar-zero spectral group has zero mass for functions orthogonal to `1 ⊕ L₁`. -/

lemma appendix_bkm_zero_scalar_group_mass
    (n : ℕ) (hn : 2 ≤ n)
    (f : Slice.FKN.Multislice (wordLen n) 3
      (fun _ : Fin 3 => 2 * n) → ℝ)
    (havg : Probability.avg f = 0)
    (hcoord : ∀ (j : Fin (wordLen n)) (i : Fin 3),
      Probability.avg (fun u => f u * Slice.FKN.coordIndicator j i u) = 0) :
    let S : Finset (Nat.Partition (wordLen n)) :=
      Finset.univ.filter (fun lam =>
        Slice.FKN.majorizes (wordLen n) lam
          (Slice.FKN.weightPartition (fun _ : Fin 3 => 2 * n)
            (by simp [wordLen]; ring) (by intro _i; omega)))
    let top : Nat.Partition (wordLen n) := Nat.Partition.indiscrete (wordLen n)
    appendixComplexInner
      (Slice.FKN.spectralGrouped S
        (fun lam => appendixSpechtScalar (wordLen n) lam)
        (fun lam => Slice.FKN.componentComplex
          (fun _ : Fin 3 => 2 * n)
          (by simp [wordLen]; ring) (by intro _i; omega) lam f)
        (Slice.FKN.spectralRepresentative S
          (fun lam => appendixSpechtScalar (wordLen n) lam) top))
      (Slice.FKN.spectralGrouped S
        (fun lam => appendixSpechtScalar (wordLen n) lam)
        (fun lam => Slice.FKN.componentComplex
          (fun _ : Fin 3 => 2 * n)
          (by simp [wordLen]; ring) (by intro _i; omega) lam f)
        (Slice.FKN.spectralRepresentative S
          (fun lam => appendixSpechtScalar (wordLen n) lam) top)) = 0 := by
  dsimp
  let κ : Fin 3 → ℕ := fun _ => 2 * n
  have hsum : ∑ i : Fin 3, κ i = wordLen n := by
    simp [κ, wordLen]
    ring
  have hpos : ∀ i : Fin 3, 0 < κ i := by
    intro i
    simp [κ]
    omega
  have hN : 2 ≤ wordLen n := by
    simp [wordLen]
    omega
  have hN4 : 4 ≤ wordLen n := by
    simp [wordLen]
    omega
  let S : Finset (Nat.Partition (wordLen n)) :=
    Finset.univ.filter (fun lam =>
      Slice.FKN.majorizes (wordLen n) lam
        (Slice.FKN.weightPartition κ hsum hpos))
  let top : Nat.Partition (wordLen n) := Nat.Partition.indiscrete (wordLen n)
  let second : Nat.Partition (wordLen n) :=
    Slice.FKN.secondPartition (wordLen n) hN
  let e : Nat.Partition (wordLen n) → ℝ :=
    fun lam => appendixSpechtScalar (wordLen n) lam
  let g : Nat.Partition (wordLen n) →
      Slice.FKN.Multislice (wordLen n) 3 κ → ℂ :=
    fun lam => Slice.FKN.componentComplex κ hsum hpos lam f
  let G : Nat.Partition (wordLen n) →
      Slice.FKN.Multislice (wordLen n) 3 κ → ℂ :=
    fun a => Slice.FKN.spectralGrouped S e g a
  have htop_mem : top ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Slice.FKN.majorizes_top (wordLen n)
      (by simp [wordLen]; omega) _
  have hweightne :
      Slice.FKN.weightPartition κ hsum hpos ≠ top := by
    simpa [top] using
      (Slice.FKN.weightPartition_ne_top (wordLen n) 3
        (by simp [wordLen]; omega) (by omega) κ hsum hpos)
  have hsecond_mem : second ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Slice.FKN.majorizes_second_of_not_top (wordLen n) hN
      (Slice.FKN.weightPartition κ hsum hpos)
      (by simpa [top] using hweightne)
  have hzero_nonmajor : ∀ lam ∉ S, g lam = 0 := by
    intro lam hlam
    have hnot :
        ¬ Slice.FKN.majorizes (wordLen n) lam
          (Slice.FKN.weightPartition κ hsum hpos) := by
      intro hmajor
      apply hlam
      simp [S, hmajor]
    dsimp [g]
    funext u
    simp [Slice.FKN.componentComplex,
      Slice.FKN.componentVector_zero_of_not_majorizes κ hsum hpos lam
        ((Slice.FKN.permutationModuleFunctions κ hsum hpos).symm
          (fun u => f u)) hnot]
  have hfiltered :
      (∑ lam ∈ S, g lam) =
        ∑ lam : Nat.Partition (wordLen n), g lam := by
    apply Finset.sum_subset (by simp)
    intro lam hlam hnot
    exact hzero_nonmajor lam hnot
  have hcomponent_sum :
      (fun u => (f u : ℂ)) =
        ∑ lam : Nat.Partition (wordLen n), g lam := by
    funext u
    have h := Slice.FKN.componentComplex_sum κ hsum hpos f
    have hu := congrFun h u
    simpa [Finset.sum_apply] using hu
  have hgroup :
      (∑ a ∈ S, G a) = ∑ lam ∈ S, g lam := by
    simpa [G] using Slice.FKN.spectralGrouped_sum_eq S e g
  have hfull :
      (fun u => (f u : ℂ)) = ∑ a ∈ S, G a := by
    calc
      (fun u => (f u : ℂ)) = ∑ lam : Nat.Partition (wordLen n), g lam :=
        hcomponent_sum
      _ = ∑ lam ∈ S, g lam := hfiltered.symm
      _ = ∑ a ∈ S, G a := hgroup.symm
  let r := Slice.FKN.spectralRepresentative S e top
  have hr_mem : r ∈ S := by
    exact Slice.FKN.spectralRepresentative_mem htop_mem
  have hendpoint : G r = g top + g second := by
    have h := appendix_spectralGrouped_zero_class_eq_top_add_second n hn
      (fun lam => Slice.FKN.componentComplex κ hsum hpos lam f)
    simpa [G, g, e, r, S, top, second, κ] using h
  obtain ⟨rconst, htopconst⟩ :=
    appendixComponentComplex_top_isConstant hN hsum hpos f
  have hc : 1 ≤ 3 := by omega
  have hspan :
      Slice.FKN.componentComplex κ hsum hpos second f ∈
        Slice.FKN.rectangleComplexSpan κ hN hc := by
    rw [Slice.FKN.rectangleComplexSpan_eq_secondEigenspace
      κ hN hc hsum hpos]
    exact Slice.FKN.componentComplex_mem_secondEigenspace
      κ hsum hpos hN f
  have hparts := Slice.FKN.rectangleComplexSpan_parts_isPolyDegreeOne
    κ hN hc
    (Slice.FKN.componentComplex κ hsum hpos second f) hspan
  have hlow_re :
      Slice.FKN.IsDegreeOne (fun u => ((g top + g second) u).re) := by
    change Slice.FKN.IsPolyDegreeOne _
    rw [show g top =
      Slice.FKN.componentComplex κ hsum hpos top f by rfl]
    rw [show g second =
      Slice.FKN.componentComplex κ hsum hpos second f by rfl]
    rw [show Slice.FKN.componentComplex κ hsum hpos top f =
      (fun _ => rconst) by exact htopconst]
    simpa [Complex.add_re] using
      (Slice.FKN.isPolyDegreeOne_const (κ := κ) rconst.re).add hparts.1
  have hlow_im :
      Slice.FKN.IsDegreeOne (fun u => ((g top + g second) u).im) := by
    change Slice.FKN.IsPolyDegreeOne _
    rw [show g top =
      Slice.FKN.componentComplex κ hsum hpos top f by rfl]
    rw [show g second =
      Slice.FKN.componentComplex κ hsum hpos second f by rfl]
    rw [show Slice.FKN.componentComplex κ hsum hpos top f =
      (fun _ => rconst) by exact htopconst]
    simpa [Complex.add_im] using
      (Slice.FKN.isPolyDegreeOne_const (κ := κ) rconst.im).add hparts.2
  have horth :
      appendixComplexInner (fun u => (f u : ℂ)) (g top + g second) = 0 :=
    appendixComplexInner_real_of_isDegreeOne_parts
      f havg hcoord hlow_re hlow_im
  have horth_low :
      appendixComplexInner (fun u => (f u : ℂ)) (G r) = 0 := by
    rw [hendpoint]
    exact horth
  have hcross_left :
      appendixComplexInner
          (∑ a ∈ S.erase r, G a) (G r) = 0 := by
    rw [appendixComplexInner_sum_left]
    apply Finset.sum_eq_zero
    intro a ha
    have haS : a ∈ S := Finset.mem_of_mem_erase ha
    have har : a ≠ r := Finset.ne_of_mem_erase ha
    simpa [G, e, g] using
      (appendixComplexInner_spectralGrouped_pair_eq_zero
        (κ := κ) (hsum := hsum) (hpos := hpos) (hN := hN4)
        (s := S) (a := a) (b := r) haS hr_mem har f)
  have hdecomp :
      (∑ a ∈ S, G a) = G r + ∑ a ∈ S.erase r, G a := by
    exact (Finset.add_sum_erase S (fun a => G a) hr_mem).symm
  have hmass : appendixComplexInner (G r) (G r) = 0 := by
    calc
      appendixComplexInner (G r) (G r) =
          appendixComplexInner
            (G r + ∑ a ∈ S.erase r, G a) (G r) := by
        rw [appendixComplexInner_add_left, hcross_left, add_zero]
      _ = appendixComplexInner (∑ a ∈ S, G a) (G r) := by
        rw [hdecomp]
      _ = appendixComplexInner (fun u => (f u : ℂ)) (G r) := by
        rw [hfull]
      _ = 0 := horth_low
  exact hmass

/-- The grouped operator lower bound: for `f` orthogonal to `1 ⊕ L₁` on the balanced multislice,
`⟨f, A f⟩ ≥ 8/((N-1)(N-2)) ⟨f, f⟩`, with `A = appendixDisjointOperator`. -/

lemma appendix_bkm_grouped_scalar_lower_bound
    (n : ℕ) (hn : 2 ≤ n)
    (f : Slice.FKN.Multislice (wordLen n) 3
      (fun _ : Fin 3 => 2 * n) → ℝ)
    (havg : Probability.avg f = 0)
    (hcoord : ∀ (j : Fin (wordLen n)) (i : Fin 3),
      Probability.avg (fun u => f u * Slice.FKN.coordIndicator j i u) = 0) :
    8 / (((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2)) *
        (appendixComplexInner (fun u => (f u : ℂ)) (fun u => (f u : ℂ))).re ≤
      (appendixComplexInner (fun u => (f u : ℂ))
        (appendixFunctionAction
          (by simp [wordLen]; ring) (by intro _i; omega)
          (appendixDisjointOperator (wordLen n))
          (fun u => (f u : ℂ)))).re := by
  classical
  let κ : Fin 3 → ℕ := fun _ => 2 * n
  have hsum : ∑ i : Fin 3, κ i = wordLen n := by
    simp [κ, wordLen]
    ring
  have hpos : ∀ i : Fin 3, 0 < κ i := by
    intro i
    simp [κ]
    omega
  have hN : 2 ≤ wordLen n := by
    simp [wordLen]
    omega
  have hN4 : 4 ≤ wordLen n := by
    simp [wordLen]
    omega
  have hnonempty : Nonempty (Slice.FKN.Multislice (wordLen n) 3 κ) :=
    Slice.FKN.Multislice.nonempty hsum
  let S : Finset (Nat.Partition (wordLen n)) :=
    Finset.univ.filter (fun lam =>
      Slice.FKN.majorizes (wordLen n) lam
        (Slice.FKN.weightPartition κ hsum hpos))
  let top : Nat.Partition (wordLen n) := Nat.Partition.indiscrete (wordLen n)
  let second : Nat.Partition (wordLen n) :=
    Slice.FKN.secondPartition (wordLen n) hN
  let e : Nat.Partition (wordLen n) → ℝ :=
    fun lam => appendixSpechtScalar (wordLen n) lam
  let g : Nat.Partition (wordLen n) →
      Slice.FKN.Multislice (wordLen n) 3 κ → ℂ :=
    fun lam => Slice.FKN.componentComplex κ hsum hpos lam f
  let G : Nat.Partition (wordLen n) →
      Slice.FKN.Multislice (wordLen n) 3 κ → ℂ :=
    fun a => Slice.FKN.spectralGrouped S e g a
  let F : Slice.FKN.Multislice (wordLen n) 3 κ → ℂ :=
    fun u => (f u : ℂ)
  let δ : ℝ := 8 / (((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2))
  have htop_mem : top ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Slice.FKN.majorizes_top (wordLen n)
      (by simp [wordLen]; omega) _
  have hweightne :
      Slice.FKN.weightPartition κ hsum hpos ≠ top := by
    simpa [top] using
      (Slice.FKN.weightPartition_ne_top (wordLen n) 3
        (by simp [wordLen]; omega) (by omega) κ hsum hpos)
  have hsecond_mem : second ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Slice.FKN.majorizes_second_of_not_top (wordLen n) hN
      (Slice.FKN.weightPartition κ hsum hpos)
      (by simpa [top] using hweightne)
  have hzero_nonmajor : ∀ lam ∉ S, g lam = 0 := by
    intro lam hlam
    have hnot :
        ¬ Slice.FKN.majorizes (wordLen n) lam
          (Slice.FKN.weightPartition κ hsum hpos) := by
      intro hmajor
      apply hlam
      simp [S, hmajor]
    dsimp [g]
    funext u
    simp [Slice.FKN.componentComplex,
      Slice.FKN.componentVector_zero_of_not_majorizes κ hsum hpos lam
        ((Slice.FKN.permutationModuleFunctions κ hsum hpos).symm
          (fun u => f u)) hnot]
  have hfiltered :
      (∑ lam ∈ S, g lam) =
        ∑ lam : Nat.Partition (wordLen n), g lam := by
    apply Finset.sum_subset (by simp)
    intro lam hlam hnot
    exact hzero_nonmajor lam hnot
  have hcomponent_sum :
      F = ∑ lam : Nat.Partition (wordLen n), g lam := by
    funext u
    have h := Slice.FKN.componentComplex_sum κ hsum hpos f
    have hu := congrFun h u
    simpa [F, Finset.sum_apply] using hu
  have hgroup :
      (∑ a ∈ S, G a) = ∑ lam ∈ S, g lam := by
    simpa [G] using Slice.FKN.spectralGrouped_sum_eq S e g
  have hfull : F = ∑ a ∈ S, G a := by
    calc
      F = ∑ lam : Nat.Partition (wordLen n), g lam := hcomponent_sum
      _ = ∑ lam ∈ S, g lam := hfiltered.symm
      _ = ∑ a ∈ S, G a := hgroup.symm
  have hparseval :
      appendixComplexInner F F =
        ∑ a ∈ S, appendixComplexInner (G a) (G a) := by
    rw [hfull]
    simpa [G, e, g] using
      (appendixComplexInner_spectralGrouped_parseval
        (κ := κ) (hsum := hsum) (hpos := hpos) (hN := hN4)
        (s := S) (f := f))
  have henergy :
      appendixComplexInner F
          (appendixFunctionAction hsum hpos
            (appendixDisjointOperator (wordLen n)) F) =
        ∑ a ∈ S, (e a : ℂ) * appendixComplexInner (G a) (G a) := by
    rw [hfull]
    simpa [G, e, g] using
      (appendixComplexInner_spectralGrouped_energy
        (κ := κ) (hsum := hsum) (hpos := hpos) (hN := hN4)
        (s := S) (f := f))
  let r := Slice.FKN.spectralRepresentative S e top
  have hr_mem : r ∈ S := by
    exact Slice.FKN.spectralRepresentative_mem htop_mem
  have hmass_low : appendixComplexInner (G r) (G r) = 0 := by
    simpa [G, e, g, r, S, κ, top, second] using
      (appendix_bkm_zero_scalar_group_mass n hn f havg hcoord)
  have hscalar_top : e top = 0 := by
    simpa [e, top] using
      (appendix_specht_scalar_top_eq_zero (wordLen n)
        (by simp [wordLen]; omega))
  have hscalar_second : e second = 0 := by
    simpa [e, second] using
      (appendix_specht_scalar_second_eq_zero (wordLen n)
        (by simp [wordLen]; omega))
  have hrep_top :
      Slice.FKN.spectralRepresentative S e top = r := by
    rfl
  have hrep_ab :
      Slice.FKN.spectralRepresentative S e top =
        Slice.FKN.spectralRepresentative S e second :=
    Slice.FKN.spectralRepresentative_eq_of_eq
      (hscalar_top.trans hscalar_second.symm)
      htop_mem hsecond_mem
  have hrep_second :
      Slice.FKN.spectralRepresentative S e second = r := by
    exact hrep_ab.symm.trans hrep_top
  have hparseval_erase :
      appendixComplexInner F F =
        ∑ a ∈ S.erase r, appendixComplexInner (G a) (G a) := by
    calc
      appendixComplexInner F F =
          ∑ a ∈ S, appendixComplexInner (G a) (G a) := hparseval
      _ = appendixComplexInner (G r) (G r) +
          ∑ a ∈ S.erase r, appendixComplexInner (G a) (G a) := by
        rw [← Finset.add_sum_erase S
          (fun a => appendixComplexInner (G a) (G a)) hr_mem]
      _ = ∑ a ∈ S.erase r, appendixComplexInner (G a) (G a) := by
        rw [hmass_low, zero_add]
  have henergy_erase :
      appendixComplexInner F
          (appendixFunctionAction hsum hpos
            (appendixDisjointOperator (wordLen n)) F) =
        ∑ a ∈ S.erase r, (e a : ℂ) * appendixComplexInner (G a) (G a) := by
    calc
      appendixComplexInner F
          (appendixFunctionAction hsum hpos
            (appendixDisjointOperator (wordLen n)) F) =
          ∑ a ∈ S, (e a : ℂ) * appendixComplexInner (G a) (G a) := henergy
      _ = (e r : ℂ) * appendixComplexInner (G r) (G r) +
          ∑ a ∈ S.erase r, (e a : ℂ) * appendixComplexInner (G a) (G a) := by
        rw [← Finset.add_sum_erase S
          (fun a => (e a : ℂ) * appendixComplexInner (G a) (G a)) hr_mem]
      _ = ∑ a ∈ S.erase r, (e a : ℂ) * appendixComplexInner (G a) (G a) := by
        rw [hmass_low, mul_zero, zero_add]
  have hterm : ∀ a ∈ S.erase r,
      δ * (appendixComplexInner (G a) (G a)).re ≤
        ((e a : ℂ) * appendixComplexInner (G a) (G a)).re := by
    intro a ha
    have haS : a ∈ S := Finset.mem_of_mem_erase ha
    have har : a ≠ r := Finset.ne_of_mem_erase ha
    by_cases hfix : Slice.FKN.spectralRepresentative S e a = a
    · have htop_a : a ≠ top := by
        intro hat
        subst a
        apply har
        simpa [r] using hfix.symm
      have hsecond_a : a ≠ second := by
        intro hsecond
        subst a
        apply har
        calc
          second = Slice.FKN.spectralRepresentative S e second := hfix.symm
          _ = r := hrep_second
      have hmajor :
          Slice.FKN.majorizes (wordLen n) a
            (Slice.FKN.weightPartition κ hsum hpos) :=
        (Finset.mem_filter.mp haS).2
      have hbound : δ ≤ e a := by
        have h :=
          appendix_specht_scalar_ge_bound_bkm_nonendpoint
            n hn a hmajor htop_a hsecond_a
        simpa [δ, e] using h
      have hself := @appendixComplexInner_self_eq_normSq_average _
        inferInstance hnonempty (G a)
      have hmass_im : (appendixComplexInner (G a) (G a)).im = 0 := by
        rw [hself]
        simp
      have hmass_nonneg : 0 ≤ (appendixComplexInner (G a) (G a)).re := by
        rw [hself]
        simp only [Complex.ofReal_re]
        apply div_nonneg
        · exact Finset.sum_nonneg (fun x _ => Complex.normSq_nonneg (G a x))
        · have hcardpos :
              0 < Fintype.card (Slice.FKN.Multislice (wordLen n) 3 κ) :=
            Fintype.card_pos_iff.mpr hnonempty
          exact le_of_lt (by exact_mod_cast hcardpos)
      have hmul_re :
          ((e a : ℂ) * appendixComplexInner (G a) (G a)).re =
            e a * (appendixComplexInner (G a) (G a)).re := by
        rw [Complex.mul_re]
        simp [hmass_im]
      rw [hmul_re]
      have hprod :
          0 ≤ (e a - δ) * (appendixComplexInner (G a) (G a)).re :=
        mul_nonneg (sub_nonneg.mpr hbound) hmass_nonneg
      nlinarith
    · have hz : G a = 0 := by
        simpa [G] using
          (Slice.FKN.spectralGrouped_zero_of_not_fixed
            (s := S) (e := e) (g := g) hfix)
      rw [hz]
      simp [appendixComplexInner, appendixComplexAverage]
  have hsumineq :
      (∑ a ∈ S.erase r,
          δ * (appendixComplexInner (G a) (G a)).re) ≤
        ∑ a ∈ S.erase r,
          ((e a : ℂ) * appendixComplexInner (G a) (G a)).re := by
    apply Finset.sum_le_sum
    intro a ha
    exact hterm a ha
  have hparseval_re :
      (appendixComplexInner F F).re =
        ∑ a ∈ S.erase r, (appendixComplexInner (G a) (G a)).re := by
    rw [hparseval_erase]
    simp
  have henergy_re :
      (appendixComplexInner F
          (appendixFunctionAction hsum hpos
            (appendixDisjointOperator (wordLen n)) F)).re =
        ∑ a ∈ S.erase r,
          ((e a : ℂ) * appendixComplexInner (G a) (G a)).re := by
    rw [henergy_erase]
    simp
  have hscalar_sum :
      δ * (∑ a ∈ S.erase r,
          (appendixComplexInner (G a) (G a)).re) =
        ∑ a ∈ S.erase r,
          δ * (appendixComplexInner (G a) (G a)).re := by
    rw [Finset.mul_sum]
  have hbound :
      δ * (appendixComplexInner F F).re ≤
        (appendixComplexInner F
          (appendixFunctionAction hsum hpos
            (appendixDisjointOperator (wordLen n)) F)).re := by
    rw [hparseval_re, hscalar_sum]
    exact hsumineq.trans_eq henergy_re.symm
  simpa [F, δ] using hbound

/-- The average squared disjoint second derivative of `h` on `V_n`, over all ordered disjoint
transposition pairs, equals `4 ⟨h, A h⟩` with `A = appendixDisjointOperator`. -/
lemma appendix_bkm_disjoint_derivative_energy_eq_operator
    (n : ℕ) (hn : 2 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ) :
    Probability.avgOn (appendixDisjointSource (wordLen n))
        (fun z => Probability.avgOn (multislice n) (fun x =>
          (disjointSecondDeriv h z.1.1 z.1.2 z.2.1 z.2.2 x) ^ 2)) =
      4 * (appendixComplexInner
        (fun u : Slice.FKN.Multislice (wordLen n) 3
          (fun _ : Fin 3 => 2 * n) =>
            (h ((bkmVertexToFkn n).symm u).1 : ℂ))
        (appendixFunctionAction
          (by simp [wordLen]; ring) (by intro _i; omega)
          (appendixDisjointOperator (wordLen n))
          (fun u => (h ((bkmVertexToFkn n).symm u).1 : ℂ)))).re := by
  classical
  have hN4 : 4 ≤ wordLen n := by
    simp [wordLen]
    omega
  have hNpos : 0 < wordLen n := by omega
  have hNminus1 : 0 < wordLen n - 1 := by omega
  have hNminus2 : 0 < wordLen n - 2 := by omega
  have hNminus3 : 0 < wordLen n - 3 := by omega
  have hsource_pos : 0 < (appendixDisjointSource (wordLen n)).card := by
    rw [appendixDisjointSource_card_eq_pair_mul_filter hN4]
    have hp_pos : 0 < (appendixTranspositionPairs (wordLen n)).card := by
      rw [appendixTranspositionPairs_card]
      have hnum : 2 ≤ wordLen n * (wordLen n - 1) := by
        calc
          2 = 2 * 1 := by norm_num
          _ ≤ wordLen n * (wordLen n - 1) :=
            Nat.mul_le_mul (by omega) (by omega)
      exact Nat.div_pos hnum (by norm_num)
    have hf_pos : 0 < ((wordLen n - 2) * (wordLen n - 3) / 2) := by
      have hnum : 2 ≤ (wordLen n - 2) * (wordLen n - 3) := by
        calc
          2 = 2 * 1 := by norm_num
          _ ≤ (wordLen n - 2) * (wordLen n - 3) :=
            Nat.mul_le_mul (by omega) (by omega)
      exact Nat.div_pos hnum (by norm_num)
    exact Nat.mul_pos hp_pos hf_pos
  have hsource_ne : (appendixDisjointSource (wordLen n)).card ≠ 0 :=
    Nat.ne_of_gt hsource_pos
  let κ : Fin 3 → ℕ := fun _ => 2 * n
  have hsum : ∑ i : Fin 3, κ i = wordLen n := by
    simp [κ, wordLen]
    ring
  have hpos : ∀ i : Fin 3, 0 < κ i := by
    intro i
    simp [κ]
    omega
  let F : Slice.FKN.Multislice (wordLen n) 3 κ → ℂ :=
    fun u => (h ((bkmVertexToFkn n).symm u).1 : ℂ)
  have hsum_re :
      (∑ z ∈ appendixDisjointSource (wordLen n),
          (appendixComplexInner
            (appendixDisjointSecondDerivComplex z.1 z.2 F)
            (appendixDisjointSecondDerivComplex z.1 z.2 F)).re) =
        4 * (((appendixDisjointSource (wordLen n)).card : ℝ) *
          (appendixComplexInner F
            (appendixFunctionAction hsum hpos
              (appendixDisjointOperator (wordLen n)) F)).re) := by
    have hagg := appendixComplexInner_disjointSource_sum_sq_eq_operator hN4 F
    have hop : appendixDisjointOperator (wordLen n) =
        disjointTranspositionClassOperator (wordLen n) := rfl
    have hagg_re := congrArg Complex.re hagg
    simpa [Complex.mul_re, appendixFunctionAction_eq_asAlgebraHom, hop] using hagg_re
  have havg_sum :
      Probability.avgOn (appendixDisjointSource (wordLen n))
          (fun z => Probability.avgOn (multislice n) (fun x =>
            (disjointSecondDeriv h z.1.1 z.1.2 z.2.1 z.2.2 x) ^ 2)) =
        (∑ z ∈ appendixDisjointSource (wordLen n),
          (appendixComplexInner
            (appendixDisjointSecondDerivComplex z.1 z.2 F)
            (appendixDisjointSecondDerivComplex z.1 z.2 F)).re) /
          ((appendixDisjointSource (wordLen n)).card : ℝ) := by
    unfold Probability.avgOn
    rw [dite_eq_right hsource_ne]
    congr 1
    apply Finset.sum_congr rfl
    intro z hz
    rcases z with ⟨p, q⟩
    have hz' : p ∈ appendixTranspositionPairs (wordLen n) ∧
        q ∈ (appendixTranspositionPairs (wordLen n)).filter
          (appendixDisjointPair p) := by
      simpa [appendixDisjointSource] using (Finset.mem_sigma.mp hz)
    have hq' := Finset.mem_filter.mp hz'.2
    exact (appendix_bkm_fkn_disjoint_deriv_self_energy n h p q
      hz'.1 hq'.1 hq'.2).symm
  have hsourceR : ((appendixDisjointSource (wordLen n)).card : ℝ) ≠ 0 := by
    exact_mod_cast hsource_ne
  calc
    Probability.avgOn (appendixDisjointSource (wordLen n))
        (fun z => Probability.avgOn (multislice n) (fun x =>
          (disjointSecondDeriv h z.1.1 z.1.2 z.2.1 z.2.2 x) ^ 2)) =
        (∑ z ∈ appendixDisjointSource (wordLen n),
          (appendixComplexInner
            (appendixDisjointSecondDerivComplex z.1 z.2 F)
            (appendixDisjointSecondDerivComplex z.1 z.2 F)).re) /
          ((appendixDisjointSource (wordLen n)).card : ℝ) := havg_sum
    _ = 4 * (appendixComplexInner F
        (appendixFunctionAction hsum hpos
          (appendixDisjointOperator (wordLen n)) F)).re := by
      rw [hsum_re]
      field_simp [hsourceR]

/-- **Disjoint-derivative lower bound.** For `n ≥ 2` and `h` orthogonal to the constants and to
`L₁` on `V_n`, the average squared disjoint second derivative of `h` is at least
`32/((N-1)(N-2))` times `E[h²]`, `N = 6n`. This is the appendix's polynomial gap before the
comparison with the triangle energy (`polynomial_spectral_gap`). -/
lemma appendix_bkm_disjoint_derivative_lower_bound
    (n : ℕ) (hn : 2 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    (hconst : Probability.avgOn (multislice n) h = 0)
    (hL1 : ∀ (i : Fin (wordLen n)) (a : ZMod 3),
      Probability.avgOn (multislice n) (fun x => h x * coordIndicator i a x) = 0) :
    32 / (((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2)) *
        Probability.avgOn (multislice n) (fun x => (h x) ^ 2) ≤
      Probability.avgOn (appendixDisjointSource (wordLen n))
        (fun z => Probability.avgOn (multislice n) (fun x =>
          (disjointSecondDeriv h z.1.1 z.1.2 z.2.1 z.2.2 x) ^ 2)) := by
  classical
  have hN4 : 4 ≤ wordLen n := by
    simp [wordLen]
    omega
  let κ : Fin 3 → ℕ := fun _ => 2 * n
  have hsum : ∑ i : Fin 3, κ i = wordLen n := by
    simp [κ, wordLen]
    ring
  have hpos : ∀ i : Fin 3, 0 < κ i := by
    intro i
    simp [κ]
    omega
  have hnonempty : Nonempty (Slice.FKN.Multislice (wordLen n) 3 κ) :=
    Slice.FKN.Multislice.nonempty hsum
  let f : Slice.FKN.Multislice (wordLen n) 3 κ → ℝ :=
    fun u => h ((bkmVertexToFkn n).symm u).1
  let F : Slice.FKN.Multislice (wordLen n) 3 κ → ℂ :=
    fun u => (f u : ℂ)
  have horth := appendix_bkm_fkn_orthogonality n h hconst hL1
  have hscalar :
      8 / (((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2)) *
          (appendixComplexInner F F).re ≤
        (appendixComplexInner F
          (appendixFunctionAction hsum hpos
            (appendixDisjointOperator (wordLen n)) F)).re := by
    simpa [f, F, κ] using
      (appendix_bkm_grouped_scalar_lower_bound n hn f horth.1 horth.2)
  have hself :
      (appendixComplexInner F F).re =
        Probability.avgOn (multislice n) (fun x => (h x) ^ 2) := by
    have hpoint :
        (fun u => Complex.normSq (F u)) =
          (fun u => (h ((bkmVertexToFkn n).symm u).1) ^ 2) := by
      funext u
      simp [F, f, pow_two]
    have havg_norm :
        Probability.avg (fun u => Complex.normSq (F u)) =
          Probability.avgOn (multislice n) (fun x => (h x) ^ 2) := by
      calc
        Probability.avg (fun u => Complex.normSq (F u)) =
            Probability.avg (fun u =>
              (h ((bkmVertexToFkn n).symm u).1) ^ 2) :=
          congrArg Probability.avg hpoint
        _ = Probability.avgOn (multislice n) (fun x => (h x) ^ 2) :=
          (avgOn_multislice_eq_avg_fkn n (fun x => (h x) ^ 2)).symm
    have hself' : appendixComplexInner F F =
        (Probability.avg (fun u => Complex.normSq (F u)) : ℂ) := by
      rw [@appendixComplexInner_self_eq_normSq_average _ inferInstance hnonempty F]
      rfl
    rw [hself']
    simpa using havg_norm
  have henergy := appendix_bkm_disjoint_derivative_energy_eq_operator n hn h
  calc
    32 / (((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2)) *
        Probability.avgOn (multislice n) (fun x => (h x) ^ 2) =
      4 * (8 / (((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2)) *
        (appendixComplexInner F F).re) := by
          rw [hself]
          ring
    _ ≤ 4 * (appendixComplexInner F
        (appendixFunctionAction hsum hpos
          (appendixDisjointOperator (wordLen n)) F)).re := by
      exact mul_le_mul_of_nonneg_left hscalar (by norm_num)
    _ = Probability.avgOn (appendixDisjointSource (wordLen n))
        (fun z => Probability.avgOn (multislice n) (fun x =>
          (disjointSecondDeriv h z.1.1 z.1.2 z.2.1 z.2.2 x) ^ 2)) := by
      simpa [f, F, κ] using henergy.symm

end

end Slice.BKM.Exact
