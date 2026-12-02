import Slice.FKN.Spectrum.ExpansionStability
import Slice.FKN.ConsecutiveBlocks
import Slice.FKN.ExactDictators
import Slice.FKN.MainTheorems
import Grassmann.DegreeOne.Multislice
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.GetD
import Probability.Average.OnFinset
import RepresentationTheory.AuxiliaryPartitionDecomposition
import RepresentationTheory.AuxiliaryPartitionLinearEquivalences
import RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial
import RepresentationTheory.Partition.YoungDiagram
import RepresentationTheory.Auxiliary.PartitionIndexedAlgebra
import RepresentationTheory.YoungDiagram.PartitionFormulas
import RepresentationTheory.SymmetricGroup.PartitionDominance
import RepresentationTheory.AuxiliaryPartitionOrder
import RepresentationTheory.SymmetricGroup.PartitionSubspaceAuxiliary
import RepresentationTheory.PartitionFinrank

/-!
# Frobenius decomposition on the multislice

This file formalizes Section 4 of Filmus, *FKN theorem for the multislice, with applications*:
the edge expansion `Φ(A)` of a family `A` of multislice points (defined in §1.1), Frobenius's
formula for the average over random transpositions (§4.1), the eigenvalue computations of
Lemma 4.1, the spectral formula for `Φ(A)` of Lemma 4.2, the edge-isoperimetric inequality of
Lemma 4.3 with its tightness and stability clauses, and Corollary 4.4.

Frobenius's formula is proved through the permutation modules of the `RepresentationTheoryFormalization`
dependency. Functions on the multislice with weights `κ` are identified with the permutation
module of the Young subgroup of the weight partition, and the Young-rule decomposition of that
module and the action of the sum of transpositions on Specht modules are used as stated there.
The identification of the multislice with a quotient of `S_n`, the grouping of components by
eigenvalue, their orthogonality, and the identification of the `(n)` and `(n-1,1)` components
with the degree-one functions are proved here.

## Main definitions

* `expansion`: the expansion `Φ(A)`.
* `dictatorSet j S`: the family `A_{j,S} = \{u : u_j ∈ S\}`, the extremal families of
  Corollary 4.4.
* `majorizes`, `frobeniusEigenvalue`: the majorization order on partitions of `n` and the
  eigenvalue `c_λ` of Frobenius's formula.

## Main results

* `frobenius_transposition_average`: Frobenius's formula.
* `expansion_eq_frobenius_components`: Lemma 4.2.
* `edge_isoperimetric_lower_bound`, `edge_isoperimetric_tight_forces_dictator`,
  `edge_isoperimetric_stability`: the lower bound, tightness and stability clauses of Lemma 4.3.
* `edge_isoperimetric_tight_iff_dictator`: Corollary 4.4. Its converse direction (tightness
  forces a dictator family) needs every colour class to have size at least `2`, a hypothesis the
  printed corollary omits; see `Slice/FKN/ERRATA.md` (E218).
-/

noncomputable section

open scoped BigOperators
open Finset
open scoped Classical

namespace Slice.FKN
open Probability

local notation "sortedParts" =>
  RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList
local notation "toYoungDiagram" =>
  RepresentationTheory.YoungDiagram.PartitionConstructions.auxiliaryYoungDiagramOfPartition
local notation "cumulativeProfile" =>
  RepresentationTheory.AuxiliaryPartitionCardinality.auxiliaryFamily.auxiliaryNatFunction
local notation "hookLengthProduct" =>
  RepresentationTheory.Combinatorics.YoungDiagram.CornerStatistics.YoungDiagram.auxiliaryDiagramStatistic

variable {n c : ℕ} {κ : Fin c → ℕ}

/-! ## Basic multislice counting -/

lemma cell_filter_card {n : ℕ} {mu : Nat.Partition n}
    (pfn : ℕ × ℕ → Prop) :
    (Finset.univ.filter (fun c : RepresentationTheory.Combinatorics.PartitionPermutation.PartitionIndex n mu => pfn c.1)).card =
      ((toYoungDiagram mu).cells.filter pfn).card := by
  classical
  apply Finset.card_bij (fun c _ => c.1)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [Finset.mem_filter]
    refine ⟨?_, hc⟩
    change c.1 ∈ (toYoungDiagram mu)
    rw [YoungDiagram.mem_iff_lt_rowLen,
      RepresentationTheory.YoungDiagram.PartitionFormulas.Partition.toYoungDiagram_rowLen_eq_getD]
    exact c.2.2
  · intro c hc d hd hcd
    exact Subtype.ext hcd
  · intro p hp
    simp only [Finset.mem_filter] at hp
    have hpCell : p ∈ (toYoungDiagram mu) := hp.1
    rw [YoungDiagram.mem_iff_lt_rowLen,
      RepresentationTheory.YoungDiagram.PartitionFormulas.Partition.toYoungDiagram_rowLen_eq_getD] at hpCell
    have hrow : p.1 < (sortedParts mu).length := by
      by_contra h
      have hz : (sortedParts mu).getD p.1 0 = 0 :=
        List.getD_eq_default _ _ (not_lt.mp h)
      rw [hz] at hpCell
      omega
    refine ⟨⟨p, hrow, hpCell⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp.2

lemma test_shape (n : ℕ) (hn : 2 ≤ n) :
    (toYoungDiagram (secondPartition n hn)) =
      YoungDiagram.ofRowLens [n - 1, 1] (by
        norm_num [List.sortedGE_iff_pairwise]
        omega) := by
  unfold RepresentationTheory.YoungDiagram.PartitionConstructions.auxiliaryYoungDiagramOfPartition
  simp only [sort_secondPartition]

lemma weight_sorted_length {n c : ℕ} (κ : Fin c → ℕ)
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i) :
    (sortedParts (weightPartition κ hsum hpos)).length = c := by
  simp [weightPartition,
    RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList]

lemma test_shape_cells (n : ℕ) (hn : 2 ≤ n) (p : ℕ × ℕ) :
    p ∈ (toYoungDiagram (secondPartition n hn)) ↔
      (p.1 = 0 ∧ p.2 < n - 1) ∨ (p.1 = 1 ∧ p.2 = 0) := by
  rw [test_shape n hn, YoungDiagram.mem_ofRowLens]
  rcases p with ⟨a,b⟩
  constructor
  · rintro ⟨ha, hb⟩
    simp at ha
    have ha' : a = 0 ∨ a = 1 := by omega
    rcases ha' with rfl | rfl <;> simp_all
  · intro h
    rcases h with h | h
    · rcases h with ⟨rfl, hb⟩
      refine ⟨by norm_num, ?_⟩
      exact hb
    · rcases h with ⟨rfl, hb⟩
      refine ⟨by norm_num, ?_⟩
      have hb' : b = 0 := by simpa using hb
      subst b
      simp

lemma profile_simp2 {n : ℕ} (hn : 2 ≤ n) {la : Nat.Partition n}
    (T : RepresentationTheory.AuxiliaryPartitionCardinality.auxiliaryFamily n (secondPartition n hn) la) (a : ℕ) :
    cumulativeProfile T a 1 =
    ((Finset.range (n - 1)).filter
        (fun j => T.1 0 j < a)).card := by
  change (Finset.univ.filter
      (fun c : RepresentationTheory.Combinatorics.PartitionPermutation.PartitionIndex n (secondPartition n hn) =>
        T.1 c.1.1 c.1.2 < a ∧ c.1.1 < 1)).card = _
  calc
    _ = ((toYoungDiagram (secondPartition n hn)).cells.filter
        (fun p : ℕ × ℕ => T.1 p.1 p.2 < a ∧ p.1 < 1)).card := by
      convert cell_filter_card (mu := secondPartition n hn)
        (fun p : ℕ × ℕ => T.1 p.1 p.2 < a ∧ p.1 < 1) using 1
      all_goals simp
    _ = _ := by
      simp only [test_shape n hn]
      change ((YoungDiagram.cellsOfRowLens [n - 1, 1]).filter
          (fun p : ℕ × ℕ => T.1 p.1 p.2 < a ∧ p.1 < 1)).card = _
      simp [YoungDiagram.cellsOfRowLens]
      rw [Finset.filter_insert]
      rw [Finset.filter_map]
      simp

lemma profile_zero {n : ℕ} {la : Nat.Partition n} (hn : 2 ≤ n)
    (T : RepresentationTheory.AuxiliaryPartitionCardinality.auxiliaryFamily n (secondPartition n hn) la) (a : ℕ) :
    cumulativeProfile T a 0 = 0 := by
  change (Finset.univ.filter
      (fun c : RepresentationTheory.Combinatorics.PartitionPermutation.PartitionIndex n (secondPartition n hn) =>
        T.1 c.1.1 c.1.2 < a ∧ c.1.1 < 0)).card = 0
  simp

lemma profile_ge_two {n : ℕ} {la : Nat.Partition n} (hn : 2 ≤ n)
    (T : RepresentationTheory.AuxiliaryPartitionCardinality.auxiliaryFamily n (secondPartition n hn) la) (a i : ℕ)
    (hi : 2 ≤ i) :
    cumulativeProfile T a i =
      ((toYoungDiagram (secondPartition n hn)).cells.filter
        (fun p : ℕ × ℕ => T.1 p.1 p.2 < a)).card := by
  have hrow : ∀ p : ℕ × ℕ,
      p ∈ (toYoungDiagram (secondPartition n hn)).cells → p.1 < 2 := by
    intro p hp
    have hp' := test_shape_cells n hn p |>.mp hp
    rcases hp' with hp' | hp' <;> omega
  let pfn : ℕ × ℕ → Prop := fun p => T.1 p.1 p.2 < a ∧ p.1 < i
  change (Finset.univ.filter
      (fun c : RepresentationTheory.Combinatorics.PartitionPermutation.PartitionIndex n (secondPartition n hn) =>
        pfn c.1)).card = _
  calc
    _ = ((toYoungDiagram (secondPartition n hn)).cells.filter
        pfn).card := by
      apply Finset.card_bij (fun c _ => c.1)
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp only [Finset.mem_filter]
        refine ⟨?_, hc⟩
        change c.1 ∈ (toYoungDiagram (secondPartition n hn))
        rw [YoungDiagram.mem_iff_lt_rowLen,
          RepresentationTheory.YoungDiagram.PartitionFormulas.Partition.toYoungDiagram_rowLen_eq_getD]
        exact c.2.2
      · intro c hc d hd hcd
        exact Subtype.ext hcd
      · intro p hp
        simp only [Finset.mem_filter] at hp
        have hpCell : p ∈ (toYoungDiagram (secondPartition n hn)) := hp.1
        rw [YoungDiagram.mem_iff_lt_rowLen,
          RepresentationTheory.YoungDiagram.PartitionFormulas.Partition.toYoungDiagram_rowLen_eq_getD] at hpCell
        have hrow' : p.1 < (sortedParts (secondPartition n hn)).length := by
          by_contra h
          have hz : (sortedParts (secondPartition n hn)).getD p.1 0 = 0 :=
            List.getD_eq_default _ _ (not_lt.mp h)
          rw [hz] at hpCell
          omega
        refine ⟨⟨p, hrow', hpCell⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hp.2
    _ = ((toYoungDiagram (secondPartition n hn)).cells.filter
        (fun p : ℕ × ℕ => T.1 p.1 p.2 < a)).card := by
      apply congrArg Finset.card
      ext p
      simp only [Finset.mem_filter, pfn]
      constructor
      · intro h
        exact ⟨h.1, h.2.1⟩
      · intro h
        exact ⟨h.1, h.2, (hrow p h.1).trans_le hi⟩

/-- The entry in the second-row cell `(1, 0)` of a semistandard tableau of shape `(n-1, 1)` and
content the weight partition, minus one. Column strictness makes the entry positive, so the
result lies in `Fin (c - 1)`; `hookLowerEntry_injective` uses this to count such tableaux. -/
def hookLowerEntry {n c : ℕ} (κ : Fin c → ℕ)
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i) (hn : 2 ≤ n)
    (T : RepresentationTheory.AuxiliaryPartitionCardinality.auxiliaryFamily n (secondPartition n hn)
      (weightPartition κ hsum hpos)) : Fin (c - 1) := by
  let k : ℕ := T.1 1 0
  have hcell : (1, 0) ∈ (toYoungDiagram (secondPartition n hn)) := by
    rw [test_shape n hn, YoungDiagram.mem_ofRowLens]
    exact ⟨by norm_num, by simp⟩
  have hposk : 0 < k := by
    have hlt := T.1.col_strict (i1 := 0) (i2 := 1) (j := 0) (by omega) hcell
    change 0 < T.1 1 0
    omega
  have hcardpos : 0 < ((toYoungDiagram (secondPartition n hn)).cells.filter
      (fun p => T.1 p.1 p.2 = k)).card := by
    apply Finset.card_pos.mpr
    refine ⟨(1, 0), ?_⟩
    simp only [Finset.mem_filter]
    refine ⟨?_, rfl⟩
    simpa using hcell
  rw [T.2 k] at hcardpos
  have hindex : k < (sortedParts (weightPartition κ hsum hpos)).length := by
    by_contra h
    have hz : (sortedParts (weightPartition κ hsum hpos)).getD k 0 = 0 :=
      List.getD_eq_default _ _ (not_lt.mp h)
    rw [hz] at hcardpos
    omega
  have hkc : k < c := by
    rw [weight_sorted_length κ hsum hpos] at hindex
    exact hindex
  exact ⟨k - 1, by omega⟩

lemma hookLowerEntry_val {n c : ℕ} (κ : Fin c → ℕ)
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i) (hn : 2 ≤ n)
    (T : RepresentationTheory.AuxiliaryPartitionCardinality.auxiliaryFamily n (secondPartition n hn)
      (weightPartition κ hsum hpos)) :
    (hookLowerEntry κ hsum hpos hn T : ℕ) + 1 = T.1 1 0 := by
  simp [hookLowerEntry]
  have hcell : (1, 0) ∈ (toYoungDiagram (secondPartition n hn)) := by
    rw [test_shape n hn, YoungDiagram.mem_ofRowLens]
    exact ⟨by norm_num, by simp⟩
  have hlt := T.1.col_strict (i1 := 0) (i2 := 1) (j := 0) (by omega) hcell
  have hposk : 0 < T.1 1 0 := by omega
  omega

lemma profile_one_add {n : ℕ} {la : Nat.Partition n} (hn : 2 ≤ n)
    (T : RepresentationTheory.AuxiliaryPartitionCardinality.auxiliaryFamily n (secondPartition n hn) la) (a : ℕ) :
    cumulativeProfile T a 1 + (if T.1 1 0 < a then 1 else 0) =
      ((toYoungDiagram (secondPartition n hn)).cells.filter
        (fun p : ℕ × ℕ => T.1 p.1 p.2 < a)).card := by
  classical
  rw [profile_simp2 hn T a]
  simp only [test_shape n hn]
  change ((Finset.range (n - 1)).filter (fun j => T.1 0 j < a)).card +
      (if T.1 1 0 < a then 1 else 0) =
    ((YoungDiagram.cellsOfRowLens [n - 1, 1]).filter
      (fun p : ℕ × ℕ => T.1 p.1 p.2 < a)).card
  by_cases h : T.1 1 0 < a
  · simp [YoungDiagram.cellsOfRowLens, Finset.filter_map,
      Finset.filter_insert, h]
  · simp only [h, ite_false]
    simp [YoungDiagram.cellsOfRowLens, Finset.filter_map,
      Finset.filter_insert, h]

lemma hookLowerEntry_injective {n c : ℕ} (κ : Fin c → ℕ)
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i) (hn : 2 ≤ n) :
    Function.Injective (fun T : RepresentationTheory.AuxiliaryPartitionCardinality.auxiliaryFamily n (secondPartition n hn)
      (weightPartition κ hsum hpos) => hookLowerEntry κ hsum hpos hn T) := by
  intro T U hTU
  have hval : T.1 1 0 = U.1 1 0 := by
    have hT : (hookLowerEntry κ hsum hpos hn T : ℕ) + 1 = T.1 1 0 :=
      hookLowerEntry_val κ hsum hpos hn T
    have hU : (hookLowerEntry κ hsum hpos hn U : ℕ) + 1 = U.1 1 0 :=
      hookLowerEntry_val κ hsum hpos hn U
    have hfin : (hookLowerEntry κ hsum hpos hn T : ℕ) =
        (hookLowerEntry κ hsum hpos hn U : ℕ) := congrArg Fin.val hTU
    omega
  have hprofile : ∀ a i : ℕ, cumulativeProfile T a i = cumulativeProfile U a i := by
    intro a i
    by_cases hi0 : i = 0
    · subst i
      rw [profile_zero hn T a, profile_zero hn U a]
    · by_cases hi1 : i = 1
      · subst i
        have hTadd := profile_one_add hn T a
        have hUadd := profile_one_add hn U a
        have htotal :
            ((toYoungDiagram (secondPartition n hn)).cells.filter
                (fun p : ℕ × ℕ => T.1 p.1 p.2 < a)).card =
              ((toYoungDiagram (secondPartition n hn)).cells.filter
                (fun p : ℕ × ℕ => U.1 p.1 p.2 < a)).card := by
          calc
            _ = ((sortedParts (weightPartition κ hsum hpos)).take a).sum :=
              RepresentationTheory.AuxiliaryPartitionCardinality.auxiliaryFamily.auxiliary_card_filter_lt_eq_sum_take T a
            _ = _ := (RepresentationTheory.AuxiliaryPartitionCardinality.auxiliaryFamily.auxiliary_card_filter_lt_eq_sum_take U a).symm
        have hif : (if T.1 1 0 < a then 1 else 0) =
            (if U.1 1 0 < a then 1 else 0) := by rw [hval]
        omega
      · have hi2 : 2 ≤ i := by omega
        have hTge := profile_ge_two hn T a i hi2
        have hUge := profile_ge_two hn U a i hi2
        have htotal :
            ((toYoungDiagram (secondPartition n hn)).cells.filter
                (fun p : ℕ × ℕ => T.1 p.1 p.2 < a)).card =
              ((toYoungDiagram (secondPartition n hn)).cells.filter
                (fun p : ℕ × ℕ => U.1 p.1 p.2 < a)).card := by
          calc
            _ = ((sortedParts (weightPartition κ hsum hpos)).take a).sum :=
              RepresentationTheory.AuxiliaryPartitionCardinality.auxiliaryFamily.auxiliary_card_filter_lt_eq_sum_take T a
            _ = _ := (RepresentationTheory.AuxiliaryPartitionCardinality.auxiliaryFamily.auxiliary_card_filter_lt_eq_sum_take U a).symm
        omega
  apply RepresentationTheory.AuxiliaryPartitionCardinality.auxiliaryFamily.auxiliaryRelation_antisymm
  · intro a i
    exact (hprofile a i).symm.le
  · intro a i
    exact (hprofile a i).le

lemma kostkaNumber_second_le {n c : ℕ} (κ : Fin c → ℕ)
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i) (hn : 2 ≤ n) :
    RepresentationTheory.YoungDiagram.PartitionConstructions.auxiliaryPartitionPairNat n (secondPartition n hn)
      (weightPartition κ hsum hpos) ≤ c - 1 := by
  simpa [RepresentationTheory.AuxiliaryPartitionCardinality.auxiliaryCard_eq_natCard] using
    Nat.card_le_card_of_injective
      (hookLowerEntry κ hsum hpos hn)
      (hookLowerEntry_injective κ hsum hpos hn)

lemma second_hookLengthProduct (n : ℕ) (hn : 2 ≤ n) :
    hookLengthProduct (toYoungDiagram (secondPartition n hn)) =
      n * (n - 2).factorial := by
  refine RepresentationTheory.SymmetricGroup.PartitionSubspaceAuxiliary.hookLengthProduct_eq_of_sortedParts_prod_eq _ [n - 1, 1] _
    (sort_secondPartition n hn) ?_
  have hcells : YoungDiagram.cellsOfRowLens [n - 1, 1] =
      (({0} : Finset ℕ) ×ˢ Finset.range (n - 1)) ∪
        (({1} : Finset ℕ) ×ˢ Finset.range 1) := by
    simp [YoungDiagram.cellsOfRowLens]
  rw [hcells]
  have hdis : Disjoint
      (({0} : Finset ℕ) ×ˢ Finset.range (n - 1))
      (({1} : Finset ℕ) ×ˢ Finset.range 1) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp_all
  rw [Finset.prod_union hdis, Finset.prod_product, Finset.prod_product]
  simp only [Finset.prod_singleton]
  have hrow1 :
      (∏ x ∈ Finset.range 1,
        ([n - 1, 1].getD 1 0 + #({x_1 ∈ Finset.range [n - 1, 1].length |
          x < [n - 1, 1].getD x_1 0}) - 1 - x - 1)) = 1 := by
    have hfilter : (Finset.range 2).filter
        (fun r => 0 < [n - 1, 1].getD r 0) = Finset.range 2 := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · exact And.left
      · intro hr
        interval_cases r
        · simp
          omega
        · simp
    simp only [List.length_cons, List.length_nil, Nat.zero_add,
      Finset.prod_range_succ, Finset.prod_range_zero]
    have hfilter' : (Finset.range (1 + 1)).filter
        (fun r => 0 < [n - 1, 1].getD r 0) = Finset.range (1 + 1) := by
      simpa using hfilter
    rw [hfilter']
    norm_num [List.getD]
  rw [hrow1, mul_one]
  have hrow0 :
      (∏ x ∈ Finset.range (n - 1),
        ([n - 1, 1].getD 0 0 + #({x_1 ∈ Finset.range [n - 1, 1].length |
          x < [n - 1, 1].getD x_1 0}) - 0 - x - 1)) =
        n * (n - 2).factorial := by
    simp only [List.getD_cons_zero, List.length_cons, List.length_nil]
    have hnsub : n - 1 = (n - 2) + 1 := by omega
    rw [hnsub, Finset.prod_range_succ']
    simp only [Nat.zero_add]
    have hfilter0 : (Finset.range 2).filter
        (fun r => 0 < [n - 2 + 1, 1].getD r 0) = Finset.range 2 := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · exact And.left
      · intro hr
        interval_cases r
        · simp
        · simp
    have hlast : n - 2 + 1 + #((Finset.range 2).filter
        (fun r => 0 < [n - 2 + 1, 1].getD r 0)) - 0 - 0 - 1 = n := by
      rw [hfilter0]
      simp
      omega
    rw [hlast]
    have hfactor (k : ℕ) (hk : k < n - 2) :
        n - 2 + 1 + #((Finset.range 2).filter
          (fun r => k + 1 < [n - 2 + 1, 1].getD r 0)) - 0 - (k + 1) - 1 =
          n - 2 - k := by
      have hfilter : (Finset.range 2).filter
          (fun r => k + 1 < [n - 2 + 1, 1].getD r 0) = ({0} : Finset ℕ) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro h
          have hr : r < 2 := h.1
          interval_cases r
          · simp
          · simp
            simp at h
        · intro hr
          subst r
          simp
          omega
      rw [hfilter]
      simp
      omega
    have hprod :
        (∏ k ∈ Finset.range (n - 2),
          (n - 2 + 1 + #((Finset.range 2).filter
            (fun r => k + 1 < [n - 2 + 1, 1].getD r 0)) - 0 - (k + 1) - 1)) =
          ∏ k ∈ Finset.range (n - 2), (n - 2 - k) := by
      apply Finset.prod_congr rfl
      intro k hk
      exact hfactor k (Finset.mem_range.mp hk)
    rw [hprod, RepresentationTheory.SymmetricGroup.PartitionSubspaceAuxiliary.prod_range_sub_eq_factorial]
    ring
  exact hrow0

lemma second_specht_finrank (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank ℂ (RepresentationTheory.PartitionAuxiliary.partitionSubmodule n (secondPartition n hn)) = n - 1 := by
  rw [RepresentationTheory.PartitionFinrank.finrank_eq_factorial_div_hookLengthProduct, second_hookLengthProduct n hn]
  have hfact : n.factorial = n * (n - 1) * (n - 2).factorial := by
    calc
      n.factorial = ((n - 1) + 1).factorial := by
        congr 1
        omega
      _ = ((n - 1) + 1) * (n - 1).factorial := by
        rw [Nat.factorial_succ]
      _ = n * (n - 1).factorial := by
        congr 1
        omega
      _ = n * ((n - 2) + 1).factorial := by
        congr 2
        omega
      _ = n * ((n - 2) + 1) * (n - 2).factorial := by
        rw [Nat.factorial_succ]
        simp [mul_assoc]
      _ = n * (n - 1) * (n - 2).factorial := by
        rw [show n - 2 + 1 = n - 1 by omega]
  rw [hfact]
  have hpos : 0 < (n - 2).factorial := Nat.factorial_pos _
  rw [show n * (n - 1) * (n - 2).factorial =
      n * ((n - 1) * (n - 2).factorial) by ring]
  rw [Nat.mul_div_mul_left _ _ (by positivity : 0 < n)]
  rw [show (n - 1) * (n - 2).factorial /
      (n - 2).factorial = n - 1 by
    rw [Nat.mul_comm, Nat.mul_div_cancel_left _ hpos]]

/-! The identification of functions on the multislice with a permutation module starts from a
reference point: the multislice element that colours consecutive blocks of positions, with the
colours in decreasing order of weight. Its stabilizer is the row subgroup of the weight
partition. The representation-theory dependency is used only through its public declarations;
the transport of carriers and actions below is proved in this file. -/

variable {n c : ℕ} {κ : Fin c → ℕ}

open RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions (flatIndexRow)

lemma flatIndexRow_sum_take_add (parts : List ℕ) (r j : ℕ) (hj : j < parts.getD r 0) :
    flatIndexRow parts ((parts.take r).sum + j) = r := by
  induction parts generalizing r with
  | nil => simp at hj
  | cons p ps ih =>
    cases r with
    | zero =>
      simp [flatIndexRow, show j < p from hj]
    | succ r =>
      change j < ps.getD r 0 at hj
      rw [List.take_succ_cons, List.sum_cons, flatIndexRow, if_neg (by omega)]
      rw [show p + (ps.take r).sum + j - p = (ps.take r).sum + j by omega, ih r hj]
      omega

lemma flatIndexRow_sortedRow (κ : Fin c → ℕ) (hsum : ∑ i : Fin c, κ i = n)
    (hpos : ∀ i, 0 < κ i) (j : Fin n) :
    flatIndexRow (sortedParts (weightPartition κ hsum hpos)) j.val =
      (sortedRow κ hsum j).val := by
  let e := sortedBlockPositions κ hsum
  obtain ⟨⟨r, k⟩, rfl⟩ := e.surjective j
  have hrow : sortedRow κ hsum (e ⟨r, k⟩) = r := by
    simp [e, sortedRow]
  have hsum' :
      ((List.ofFn (κ ∘ weightSort κ)).take r.val).sum =
        ∑ i : Fin r, κ (weightSort κ (Fin.castLE r.isLt.le i)) := by
    rw [List.sum_take_ofFn]
    symm
    apply Finset.sum_bij (fun i _ => Fin.castLE r.isLt.le i)
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
    · intro i _ l _ hil
      exact Fin.ext (congrArg (fun x : Fin c => x.val) hil)
    · intro i hi
      exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intros
      rfl
  change flatIndexRow ((sortedWeight κ hsum hpos).parts.sort (· ≥ ·)) _ = _
  rw [hrow, sortedWeight_parts_sort_eq κ hsum hpos]
  rw [show (e ⟨r, k⟩ : ℕ) = _ from sortedBlockPositions_val κ hsum r k, ← hsum']
  apply flatIndexRow_sum_take_add
  simpa [Function.comp_apply] using k.isLt

section ActionBridge

attribute [local instance] multisliceMulAction

variable (κ : Fin c → ℕ) (hsum : ∑ i : Fin c, κ i = n)
  (hpos : ∀ i, 0 < κ i)

lemma stabilizer_eq_rowSubgroup :
    MulAction.stabilizer (Equiv.Perm (Fin n)) (sortedMultislice κ hsum) =
      RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionPermutationSubgroupB n (weightPartition κ hsum hpos) := by
  rw [stabilizer_sortedMultislice]
  ext σ
  change (∀ k : Fin n, sortedRow κ hsum (σ k) = sortedRow κ hsum k) ↔
    ∀ k : Fin n, flatIndexRow (sortedParts (weightPartition κ hsum hpos)) (σ k).val =
      flatIndexRow (sortedParts (weightPartition κ hsum hpos)) k.val
  simp only [flatIndexRow_sortedRow κ hsum hpos, Fin.val_inj]

/-- The bijection between `S_n` modulo the row subgroup of the weight partition and the
multislice; the row subgroup is the stabilizer of `sortedMultislice`
(`stabilizer_eq_rowSubgroup`). -/
def quotientToCarrierRow :
    (Equiv.Perm (Fin n)) ⧸ RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionPermutationSubgroupB n (weightPartition κ hsum hpos) ≃
      Multislice n c κ := by
  let hq := congrArg
    (fun S : Subgroup (Equiv.Perm (Fin n)) => (Equiv.Perm (Fin n)) ⧸ S)
    (stabilizer_eq_rowSubgroup κ hsum hpos)
  exact (Equiv.cast hq).symm.trans (quotientToMultislice (sortedMultislice κ hsum))

lemma quotientToCarrierRow_smul (g : Equiv.Perm (Fin n))
    (q : (Equiv.Perm (Fin n)) ⧸ RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionPermutationSubgroupB n (weightPartition κ hsum hpos)) :
    quotientToCarrierRow κ hsum hpos (g • q) =
      g • quotientToCarrierRow κ hsum hpos q := by
  obtain ⟨σ, rfl⟩ := Quotient.exists_rep q
  have hrep : ∀ τ : Equiv.Perm (Fin n),
      quotientToCarrierRow κ hsum hpos (QuotientGroup.mk τ) =
        τ • sortedMultislice κ hsum := by
    intro τ
    rw [quotientToCarrierRow, Equiv.trans_apply]
    rw [quotientCast_mk (stabilizer_eq_rowSubgroup κ hsum hpos) τ]
    rfl
  calc
    quotientToCarrierRow κ hsum hpos (g • QuotientGroup.mk σ) =
        quotientToCarrierRow κ hsum hpos (QuotientGroup.mk (g * σ)) := by rfl
    _ = (g * σ) • sortedMultislice κ hsum := hrep (g * σ)
    _ = g • (σ • sortedMultislice κ hsum) := by rw [mul_smul]
    _ = g • quotientToCarrierRow κ hsum hpos (QuotientGroup.mk σ) := by rw [hrep σ]

/-- The `ℂ`-linear identification of the permutation module of the weight partition with the
complex-valued functions on the multislice, through the coefficients on cosets and
`quotientToCarrierRow`. -/
def permutationModuleFunctions :
    RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos) ≃ₗ[ℂ]
      (Multislice n c κ → ℂ) := by
  exact
    (MonoidAlgebra.coeffLinearEquiv ℂ).trans
      ((Finsupp.linearEquivFunOnFinite ℂ ℂ
          ((Equiv.Perm (Fin n)) ⧸ RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionPermutationSubgroupB n (weightPartition κ hsum hpos))).trans
        (funCongrLinearEquiv (quotientToCarrierRow κ hsum hpos)))

lemma permutationModuleFunctions_action (g : Equiv.Perm (Fin n))
    (x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos))
    :
    permutationModuleFunctions κ hsum hpos
        ((MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) g) • x) =
      functionAction κ g (permutationModuleFunctions κ hsum hpos x) := by
  funext u
  change ((MonoidAlgebra.coeffLinearEquiv ℂ)
      ((MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) g) • x))
      ((quotientToCarrierRow κ hsum hpos).symm u) =
    (permutationModuleFunctions κ hsum hpos x) (g⁻¹ • u)
  have hmodule :
      (MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) g) • x =
        (Representation.ofMulAction ℂ (Equiv.Perm (Fin n))
          ((Equiv.Perm (Fin n)) ⧸
            RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionPermutationSubgroupB n (weightPartition κ hsum hpos))) g x := by
    change (Representation.ofMulAction ℂ (Equiv.Perm (Fin n))
        ((Equiv.Perm (Fin n)) ⧸ RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionPermutationSubgroupB n (weightPartition κ hsum hpos))).asAlgebraHom
        (MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) g) x = _
    rw [show MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) g =
        MonoidAlgebra.single g 1 by rfl]
    rw [Representation.asAlgebraHom_single]
    simp
  rw [hmodule]
  change (((Representation.ofMulAction ℂ (Equiv.Perm (Fin n))
      ((Equiv.Perm (Fin n)) ⧸ RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionPermutationSubgroupB n (weightPartition κ hsum hpos))) g x).coeff
        ((quotientToCarrierRow κ hsum hpos).symm u)) = _
  rw [Representation.coeff_ofMulAction]
  have htransport :
      g⁻¹ • (quotientToCarrierRow κ hsum hpos).symm u =
        (quotientToCarrierRow κ hsum hpos).symm (g⁻¹ • u) := by
    apply (quotientToCarrierRow κ hsum hpos).injective
    rw [quotientToCarrierRow_smul]
    simp
  rw [htransport]
  rfl

/-- Young's rule: the decomposition of the permutation module of `mu` as a direct sum, over
partitions `nu`, of Kostka-number many copies of the Specht module of `nu`. -/
def fullDecomposition (mu : Nat.Partition n) :
    RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n mu ≃ₗ[RepresentationTheory.PartitionAuxiliary.natIndexedType n]
      DirectSum (Nat.Partition n) (fun nu => RepresentationTheory.AuxiliaryPartitionLinearEquivalences.auxiliaryFamily n mu nu) :=
  RepresentationTheory.AuxiliaryPartitionLinearEquivalences.auxiliaryDirectSumLinearEquiv n mu

/-- The projection of `x` onto the `lam`-summand of Young's rule decomposition. -/
def componentVector (lam : Nat.Partition n)
    (x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos)) :
      RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos) := by
  classical
  exact (fullDecomposition (weightPartition κ hsum hpos)).symm
    (DFinsupp.single lam
      ((fullDecomposition (weightPartition κ hsum hpos)) x lam))

lemma componentVector_zero_of_not_majorizes (lam : Nat.Partition n)
    (x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos))
    (h : ¬ majorizes n lam (weightPartition κ hsum hpos)) :
    componentVector κ hsum hpos lam x = 0 := by
  have hK : RepresentationTheory.YoungDiagram.PartitionConstructions.auxiliaryPartitionPairNat n lam (weightPartition κ hsum hpos) = 0 :=
    RepresentationTheory.AuxiliaryPartitionCardinality.auxiliaryCard_eq_zero_of_not_relation n lam
      (weightPartition κ hsum hpos) h
  have hsub : Subsingleton
      (RepresentationTheory.AuxiliaryPartitionLinearEquivalences.auxiliaryFamily n (weightPartition κ hsum hpos) lam) := by
    change Subsingleton
      (Fin (RepresentationTheory.YoungDiagram.PartitionConstructions.auxiliaryPartitionPairNat n lam (weightPartition κ hsum hpos)) →
        ↥(RepresentationTheory.PartitionAuxiliary.partitionSubmodule n lam))
    rw [hK]
    infer_instance
  unfold componentVector
  have hz : (fullDecomposition (weightPartition κ hsum hpos) x lam) = 0 :=
    Subsingleton.elim _ _
  rw [hz]
  simp

/-- The `lam`-isotypic component of a real function `f`, as a complex-valued function on the
multislice, computed in the permutation module through `permutationModuleFunctions`. -/
def componentComplex (lam : Nat.Partition n)
    (f : Multislice n c κ → ℝ) : Multislice n c κ → ℂ := by
  let x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos) :=
    (permutationModuleFunctions κ hsum hpos).symm (fun u => f u)
  exact permutationModuleFunctions κ hsum hpos (componentVector κ hsum hpos lam x)

lemma componentVector_sum (x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos)) :
    x = ∑ lam : Nat.Partition n, componentVector κ hsum hpos lam x := by
  classical
  apply (fullDecomposition (weightPartition κ hsum hpos)).injective
  apply DFinsupp.ext
  intro lam
  rw [map_sum]
  change ((fullDecomposition (weightPartition κ hsum hpos)) x) lam =
    (DFinsupp.lapply (R := RepresentationTheory.PartitionAuxiliary.natIndexedType n) lam)
      (∑ nu : Nat.Partition n,
        (fullDecomposition (weightPartition κ hsum hpos))
          (componentVector κ hsum hpos nu x))
  rw [map_sum]
  have happly (nu : Nat.Partition n) :
      (DFinsupp.lapply (R := RepresentationTheory.PartitionAuxiliary.natIndexedType n) lam)
          ((fullDecomposition (weightPartition κ hsum hpos))
            (componentVector κ hsum hpos nu x)) =
        ((fullDecomposition (weightPartition κ hsum hpos))
          (componentVector κ hsum hpos nu x)) lam := by
    exact DFinsupp.lapply_apply lam _
  have hsumapply :
      (∑ nu : Nat.Partition n,
        (DFinsupp.lapply (R := RepresentationTheory.PartitionAuxiliary.natIndexedType n) lam)
          ((fullDecomposition (weightPartition κ hsum hpos))
            (componentVector κ hsum hpos nu x))) =
        ∑ nu : Nat.Partition n,
          ((fullDecomposition (weightPartition κ hsum hpos))
            (componentVector κ hsum hpos nu x)) lam := by
    apply Finset.sum_congr rfl
    intro nu hnu
    exact happly nu
  rw [hsumapply]
  have hcoord (nu : Nat.Partition n) :
      ((fullDecomposition (weightPartition κ hsum hpos))
        (componentVector κ hsum hpos nu x)) lam =
        if nu = lam then
          ((fullDecomposition (weightPartition κ hsum hpos)) x lam) else 0 := by
    by_cases h : nu = lam
    · subst nu
      simp [componentVector, DFinsupp.single_apply]
    · simp [componentVector, DFinsupp.single_apply, h]
  have hsumcoord :
      (∑ nu : Nat.Partition n,
        ((fullDecomposition (weightPartition κ hsum hpos))
          (componentVector κ hsum hpos nu x)) lam) =
        ∑ nu : Nat.Partition n,
          if nu = lam then
            ((fullDecomposition (weightPartition κ hsum hpos)) x lam) else 0 := by
    apply Finset.sum_congr rfl
    intro nu hnu
    exact hcoord nu
  rw [hsumcoord]
  rw [Finset.sum_eq_single lam]
  · simp
  · intro nu hnu hne
    simp [hne]
  · simp

lemma componentComplex_sum (f : Multislice n c κ → ℝ) :
    (fun u => (f u : ℂ)) =
      (fun u => ∑ lam : Nat.Partition n,
        componentComplex κ hsum hpos lam f u) := by
  let pfun := permutationModuleFunctions κ hsum hpos
  let x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos) :=
    pfun.symm (fun u => (f u : ℂ))
  have hx := componentVector_sum κ hsum hpos x
  have hP := congrArg pfun hx
  rw [map_sum] at hP
  funext u
  have hu := congrFun hP u
  simpa [pfun, x, componentComplex, componentVector] using hu

lemma sumTranspositions_specht (lam : Nat.Partition n)
    (v : RepresentationTheory.PartitionAuxiliary.partitionSubmodule n lam) :
  (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement n) • v =
      (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℂ) • v := by
  apply Subtype.ext
  exact RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement_mul_eq_smul_of_mem n lam v v.property

/-- An algebra element which is scalar on the Specht module of shape `lam` is scalar on the
corresponding isotypic component of the Young-rule decomposition. -/
lemma componentVector_smul_of_specht_scalar
    (z : RepresentationTheory.PartitionAuxiliary.natIndexedType n) (a : ℂ) (lam : Nat.Partition n)
    (hz : ∀ v : RepresentationTheory.PartitionAuxiliary.partitionSubmodule n lam, z • v = a • v)
    (x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos)) :
    z • componentVector κ hsum hpos lam x =
      a • componentVector κ hsum hpos lam x := by
  classical
  let D := fullDecomposition (weightPartition κ hsum hpos)
  apply D.injective
  have hcomp : D (componentVector κ hsum hpos lam x) =
      DFinsupp.single lam (D x lam) := by
    simp [componentVector, D]
  calc
    D (z • componentVector κ hsum hpos lam x) =
        z • D (componentVector κ hsum hpos lam x) :=
      D.map_smul _ _
    _ = z • (DFinsupp.single lam (D x lam)) := by rw [hcomp]
    _ = a • (DFinsupp.single lam (D x lam)) := by
      apply DFinsupp.ext
      intro nu
      by_cases hnu : nu = lam
      · subst nu
        simp only [DFinsupp.smul_apply, DFinsupp.single_eq_same]
        apply funext
        intro j
        exact hz ((D x lam) j)
      · have hne : ¬ lam = nu := Ne.symm hnu
        simp [DFinsupp.smul_apply, DFinsupp.single_apply, hne]
    _ = a • D (componentVector κ hsum hpos lam x) := by rw [hcomp]
    _ = D (a • componentVector κ hsum hpos lam x) := by
      exact (D.map_smul_of_tower _ _).symm

lemma componentVector_transposition_eigen (lam : Nat.Partition n)
    (x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos)) :
    (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement n) • componentVector κ hsum hpos lam x =
      (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℂ) • componentVector κ hsum hpos lam x := by
  apply componentVector_smul_of_specht_scalar κ hsum hpos
  intro v
  exact sumTranspositions_specht lam v

lemma permutationModuleFunctions_sumTranspositions
    (x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos)) :
    permutationModuleFunctions κ hsum hpos
        ((RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement n) • x) =
      (fun u => ∑ p ∈ Finset.univ.filter
          (fun p : Fin n × Fin n => p.1 < p.2),
        permutationModuleFunctions κ hsum hpos x
          (transposeCoords p.1 p.2 u)) := by
  funext u
  rw [RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement]
  simp only [Finset.sum_smul]
  rw [map_sum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro p hp
  rw [permutationModuleFunctions_action]
  simp [functionAction, smul_eq_permAction_inv, transposeCoords]

/-- The real part of `componentComplex`: the `lam`-isotypic component of `f`. -/
def componentReal (lam : Nat.Partition n)
    (f : Multislice n c κ → ℝ) : Multislice n c κ → ℝ :=
  fun u => (componentComplex κ hsum hpos lam f u).re

lemma componentReal_zero_of_not_majorizes (lam : Nat.Partition n)
    (f : Multislice n c κ → ℝ)
    (h : ¬ majorizes n lam (weightPartition κ hsum hpos)) :
    componentReal κ hsum hpos lam f = 0 := by
  funext u
  simp [componentReal, componentComplex,
    componentVector_zero_of_not_majorizes κ hsum hpos lam
      ((permutationModuleFunctions κ hsum hpos).symm (fun u => f u)) h]

lemma componentReal_sum (f : Multislice n c κ → ℝ) :
    f = (fun u => ∑ lam : Nat.Partition n,
      componentReal κ hsum hpos lam f u) := by
  have hC := componentComplex_sum κ hsum hpos f
  funext u
  have hu := congrFun hC u
  have hR := congrArg Complex.re hu
  simpa [componentReal] using hR

lemma componentReal_sum_filtered (f : Multislice n c κ → ℝ) :
    f = (fun u => ∑ lam ∈ Finset.univ.filter
      (fun lam => majorizes n lam (weightPartition κ hsum hpos)),
      componentReal κ hsum hpos lam f u) := by
  have hAll := componentReal_sum κ hsum hpos f
  funext u
  have hu := congrFun hAll u
  rw [hu]
  symm
  apply Finset.sum_subset (s₁ := Finset.univ.filter
      (fun lam : Nat.Partition n =>
        majorizes n lam (weightPartition κ hsum hpos)))
    (s₂ := Finset.univ)
  · exact Finset.filter_subset _ _
  · intro lam hlam hnot
    exact congrFun (componentReal_zero_of_not_majorizes κ hsum hpos lam f
      (by simpa using hnot)) u

lemma frobenius_numerator_eq_twice_content (lam : Nat.Partition n) :
    (∑ i ∈ Finset.range n,
      (((sortedParts lam).getD i 0 : ℝ) ^ 2 -
        (2 * ((i : ℝ) + 1) - 1) * ((sortedParts lam).getD i 0 : ℝ))) =
      2 * (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℝ) := by
  rw [RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt]
  simp only [RepresentationTheory.YoungDiagram.PartitionConstructions.auxiliaryYoungDiagramOfPartition,
    YoungDiagram.ofRowLens,
    RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList]
  push_cast
  change (∑ i ∈ Finset.range n,
      (((lam.parts.sort (· ≥ ·)).getD i 0 : ℝ) ^ 2 -
        (2 * ((i : ℝ) + 1) - 1) * ((lam.parts.sort (· ≥ ·)).getD i 0 : ℝ))) =
    2 * (∑ p ∈ YoungDiagram.cellsOfRowLens (lam.parts.sort (· ≥ ·)),
      ((p.2 : ℤ) - (p.1 : ℤ)) : ℝ)
  have hrows := youngDiagram_content_rows (lam.parts.sort (· ≥ ·))
  have hrowsR := congrArg (fun z : ℤ => (z : ℝ)) hrows
  push_cast at hrowsR
  have hrowsR' :
      (∑ p ∈ YoungDiagram.cellsOfRowLens (lam.parts.sort (· ≥ ·)),
          (((p.2 : ℤ) - (p.1 : ℤ) : ℤ) : ℝ)) =
        ∑ i ∈ Finset.range (lam.parts.sort (· ≥ ·)).length,
          ∑ j ∈ Finset.range ((lam.parts.sort (· ≥ ·)).getD i 0),
            ((j : ℤ) - (i : ℤ) : ℝ) := by
    simpa only [Int.cast_sub, Int.cast_natCast] using hrowsR
  have hnorm :
      (∑ p ∈ YoungDiagram.cellsOfRowLens (lam.parts.sort (· ≥ ·)),
          (((p.2 : ℤ) : ℝ) - ((p.1 : ℤ) : ℝ))) =
        ∑ p ∈ YoungDiagram.cellsOfRowLens (lam.parts.sort (· ≥ ·)),
          (((p.2 : ℤ) - (p.1 : ℤ) : ℤ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro p hp
    norm_num
  rw [hnorm, hrowsR']
  have hlen : (sortedParts lam).length ≤ n := by
    calc
          (sortedParts lam).length ≤ (sortedParts lam).sum :=
        List.length_le_sum_of_one_le _ (fun x hx =>
          (Nat.succ_le_iff).mpr (lam.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)))
      _ = n := RepresentationTheory.Partition.YoungDiagram.sum_sortedParts n lam
  let phi : ℕ → ℝ := fun i =>
    (((sortedParts lam).getD i 0 : ℝ) ^ 2 -
      (2 * ((i : ℝ) + 1) - 1) * ((sortedParts lam).getD i 0 : ℝ))
  have hsum_range : (∑ i ∈ Finset.range n, phi i) =
      ∑ i ∈ Finset.range (sortedParts lam).length, phi i := by
    symm
    apply Finset.sum_subset (by
      intro i hi
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hlen))
    intro i hi hnot
    have hi_not : ¬ i < (sortedParts lam).length := by
      simpa only [Finset.mem_range] using hnot
    have hi' : (sortedParts lam).length ≤ i := Nat.le_of_not_gt hi_not
    have hget : (sortedParts lam).getD i 0 = 0 :=
      List.getD_eq_default _ _ hi'
    dsimp [phi]
    rw [hget]
    norm_num
  have hsum_range' : (∑ i ∈ Finset.range n,
      (((sortedParts lam).getD i 0 : ℝ) ^ 2 -
        (2 * ((i : ℝ) + 1) - 1) * ((sortedParts lam).getD i 0 : ℝ))) =
      ∑ i ∈ Finset.range (sortedParts lam).length, phi i := by
    exact hsum_range
  have hsum_range'' :
      (∑ i ∈ Finset.range n,
        (((lam.parts.sort (· ≥ ·)).getD i 0 : ℝ) ^ 2 -
          (2 * ((i : ℝ) + 1) - 1) * ((lam.parts.sort (· ≥ ·)).getD i 0 : ℝ))) =
        ∑ i ∈ Finset.range (lam.parts.sort (· ≥ ·)).length,
          phi i := by
    simpa [RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList] using hsum_range'
  rw [hsum_range'']
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < (lam.parts.sort (· ≥ ·)).length := Finset.mem_range.mp hi
  have hget : (lam.parts.sort (· ≥ ·)).getD i 0 =
      (lam.parts.sort (· ≥ ·))[i] :=
    List.getD_eq_getElem _ _ hi'
  dsimp [phi]
  rw [show (sortedParts lam).getD i 0 = (lam.parts.sort (· ≥ ·))[i] by
    simpa [RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList] using hget]
  rw [hget]
  have htwice := twice_row_content i (lam.parts.sort (· ≥ ·))[i]
  have htwiceR := congrArg (fun z : ℤ => (z : ℝ)) htwice
  push_cast at htwiceR
  convert htwiceR.symm using 1
  · ring

lemma componentComplex_unordered_sum (lam : Nat.Partition n)
    (f : Multislice n c κ → ℝ) :
    (fun u => ∑ p ∈ Finset.univ.filter
        (fun p : Fin n × Fin n => p.1 < p.2),
      componentComplex κ hsum hpos lam f (transposeCoords p.1 p.2 u)) =
  (fun u => (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℂ) *
        componentComplex κ hsum hpos lam f u) := by
  let x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos) :=
    (permutationModuleFunctions κ hsum hpos).symm (fun u => f u)
  have heig := componentVector_transposition_eigen κ hsum hpos lam x
  have hfun := congrArg (permutationModuleFunctions κ hsum hpos) heig
  rw [permutationModuleFunctions_sumTranspositions κ hsum hpos] at hfun
  rw [(permutationModuleFunctions κ hsum hpos).map_smul] at hfun
  funext u
  have hfun_u := congrFun hfun u
  simpa [x, componentComplex, mul_comm] using hfun_u

lemma componentReal_unordered_sum (lam : Nat.Partition n)
    (f : Multislice n c κ → ℝ) :
    (fun u => ∑ p ∈ Finset.univ.filter
        (fun p : Fin n × Fin n => p.1 < p.2),
      componentReal κ hsum hpos lam f (transposeCoords p.1 p.2 u)) =
      (fun u => (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℝ) *
        componentReal κ hsum hpos lam f u) := by
  have hC := componentComplex_unordered_sum κ hsum hpos lam f
  funext u
  have hu := congrFun hC u
  simpa [componentReal, Complex.mul_re] using congrArg Complex.re hu

lemma frobeniusEigenvalue_eq_content_fraction (lam : Nat.Partition n) :
    frobeniusEigenvalue n lam =
      (2 * (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℝ)) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  simpa [frobeniusEigenvalue,
    RepresentationTheory.SymmetricGroup.PartitionAuxiliaryConstructions.auxiliaryPartitionNatList] using
    congrArg (fun z : ℝ => z / ((n : ℝ) * ((n : ℝ) - 1)))
      (frobenius_numerator_eq_twice_content lam)

lemma componentReal_transpositionAverage (hn : 2 ≤ n)
    (lam : Nat.Partition n) (f : Multislice n c κ → ℝ) :
    transpositionAverage (componentReal κ hsum hpos lam f) =
      (fun u => frobeniusEigenvalue n lam * componentReal κ hsum hpos lam f u) := by
  let pSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  have hcard : pSet.card = n * (n - 1) := by
    simpa [pSet] using orderedDistinctPairs_card n
  have hne : pSet.card ≠ 0 := by
    rw [hcard]
    exact Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
  unfold transpositionAverage
  funext u
  rw [show Probability.avgOn pSet
      (fun p => componentReal κ hsum hpos lam f (transposeCoords p.1 p.2 u)) =
      (∑ p ∈ pSet,
        componentReal κ hsum hpos lam f (transposeCoords p.1 p.2 u)) /
        (pSet.card : ℝ) by rw [avgOn_eq_sum_div hne]]
  have hordered := ordered_transposition_sum_eq_two_unordered
    κ (componentReal κ hsum hpos lam f) u
  rw [show (∑ p ∈ pSet,
      componentReal κ hsum hpos lam f (transposeCoords p.1 p.2 u)) =
      2 * (∑ p ∈ Finset.univ.filter
        (fun p : Fin n × Fin n => p.1 < p.2),
        componentReal κ hsum hpos lam f (transposeCoords p.1 p.2 u)) by
    simpa [pSet] using hordered]
  have hunordered := congrFun (componentReal_unordered_sum κ hsum hpos lam f) u
  rw [hunordered, hcard, frobeniusEigenvalue_eq_content_fraction]
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]
  ring

lemma componentReal_action_sum_filtered (hn : 2 ≤ n)
    (f : Multislice n c κ → ℝ) :
    transpositionAverage f =
      (fun u => ∑ lam ∈ Finset.univ.filter
        (fun lam => majorizes n lam (weightPartition κ hsum hpos)),
        frobeniusEigenvalue n lam * componentReal κ hsum hpos lam f u) := by
  let pSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  have hcard : pSet.card = n * (n - 1) := by
    simpa [pSet] using orderedDistinctPairs_card n
  have hne : pSet.card ≠ 0 := by
    rw [hcard]
    exact Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
  have hdecomp := componentReal_sum_filtered κ hsum hpos f
  conv_lhs => rw [hdecomp]
  unfold transpositionAverage
  funext u
  rw [show Probability.avgOn pSet
      (fun p => (fun u => ∑ lam ∈ Finset.univ.filter
        (fun lam => majorizes n lam (weightPartition κ hsum hpos)),
        componentReal κ hsum hpos lam f u) (transposeCoords p.1 p.2 u)) =
      (∑ p ∈ pSet, (fun u => ∑ lam ∈ Finset.univ.filter
        (fun lam => majorizes n lam (weightPartition κ hsum hpos)),
        componentReal κ hsum hpos lam f u) (transposeCoords p.1 p.2 u)) /
        (pSet.card : ℝ) by rw [avgOn_eq_sum_div hne]]
  rw [Finset.sum_comm]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro lam hlam
  have hlu := congrFun
    (componentReal_transpositionAverage κ hsum hpos hn lam f) u
  unfold transpositionAverage at hlu
  rw [show Probability.avgOn pSet (fun p =>
      componentReal κ hsum hpos lam f (transposeCoords p.1 p.2 u)) =
      (∑ p ∈ pSet,
        componentReal κ hsum hpos lam f (transposeCoords p.1 p.2 u)) /
        (pSet.card : ℝ) by rw [avgOn_eq_sum_div hne]] at hlu
  exact hlu

section DegreeOneAction

end DegreeOneAction

/-! ## The second transposition eigenspace over `ℂ`

This section studies the eigenspace of the sum of transpositions for the eigenvalue `n(n-3)/2`,
that is, the `(n-1, 1)` component. The operator is transported from the permutation module of
`RepresentationTheoryFormalization`; the main result is that the eigenspace is spanned by the
functions `rectangleComplex` (`rectangleComplexSpan_eq_secondEigenspace`), which have degree one.
-/

section SecondEigenspace

/-- Multiplication by the sum of all transpositions, as a `ℂ`-linear endomorphism of the
permutation module. -/
def sumTranspositionsEnd :
    RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos) →ₗ[ℂ]
      RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos) :=
  { toFun := fun x => (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement n) • x
    map_add' := by intro x y; exact smul_add _ _ _
    map_smul' := by
      intro a x
      exact smul_comm (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement n) a x }

/-- The sum of transpositions acting on complex-valued functions on the multislice: by
`complexSumTranspositionsEnd_apply`, `g ↦ (u ↦ ∑_{a < b} g(u^{(a b)}))`. -/
def complexSumTranspositionsEnd :
    (Multislice n c κ → ℂ) →ₗ[ℂ] (Multislice n c κ → ℂ) :=
  (permutationModuleFunctions κ hsum hpos).toLinearMap.comp
    ((sumTranspositionsEnd κ hsum hpos).comp
      (permutationModuleFunctions κ hsum hpos).symm.toLinearMap)

lemma complexSumTranspositionsEnd_apply (g : Multislice n c κ → ℂ) (u : Multislice n c κ) :
    complexSumTranspositionsEnd κ hsum hpos g u =
      ∑ p ∈ Finset.univ.filter
        (fun p : Fin n × Fin n => p.1 < p.2),
        g (transposeCoords p.1 p.2 u) := by
  change (permutationModuleFunctions κ hsum hpos)
      ((sumTranspositionsEnd κ hsum hpos)
        ((permutationModuleFunctions κ hsum hpos).symm g)) u = _
  change permutationModuleFunctions κ hsum hpos
      ((RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement n) •
        (permutationModuleFunctions κ hsum hpos).symm g) u = _
  have h := congrFun (permutationModuleFunctions_sumTranspositions κ hsum hpos
    ((permutationModuleFunctions κ hsum hpos).symm g)) u
  simpa using h

lemma complexSumTranspositionsEnd_coordIndicator (hn : 2 ≤ n)
    (j : Fin n) (i : Fin c) (u : Multislice n c κ) :
    complexSumTranspositionsEnd κ hsum hpos (complexCoordIndicator (κ := κ) j i) u =
      (((n : ℂ) * ((n : ℂ) - 3)) * complexCoordIndicator (κ := κ) j i u +
        2 * (κ i : ℂ)) / 2 := by
  rw [complexSumTranspositionsEnd_apply]
  have hreal := sum_transpose_coordIndicator (κ := κ) (hn := hn) j i u
  have hordered := ordered_transposition_sum_eq_two_unordered
    (κ := κ) (coordIndicator (κ := κ) j i) u
  rw [hordered] at hreal
  have hunordered :
      (∑ p ∈ Finset.univ.filter
        (fun p : Fin n × Fin n => p.1 < p.2),
        coordIndicator j i (transposeCoords p.1 p.2 u)) =
        (((n : ℝ) * ((n : ℝ) - 3)) * coordIndicator j i u +
          2 * (κ i : ℝ)) / 2 := by
    linarith
  have hcast := congrArg (fun z : ℝ => (z : ℂ)) hunordered
  simpa [complexCoordIndicator, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_natCast] using hcast

lemma complexSumTranspositionsEnd_coordIndicator_affine (hn : 2 ≤ n)
    (j : Fin n) (i : Fin c) :
    complexSumTranspositionsEnd κ hsum hpos (complexCoordIndicator (κ := κ) j i) =
      (fun u => (((n : ℂ) * ((n : ℂ) - 3)) / 2) *
        complexCoordIndicator (κ := κ) j i u + (κ i : ℂ)) := by
  funext u
  rw [complexSumTranspositionsEnd_coordIndicator κ hsum hpos hn j i u]
  ring

lemma complexSumTranspositionsEnd_rectangle (hn : 2 ≤ n) (hc : 1 ≤ c)
    (j : Fin (n - 1)) (i : Fin (c - 1)) :
    complexSumTranspositionsEnd κ hsum hpos (rectangleComplex κ hn hc j i) =
      (fun u => (((n : ℂ) * ((n : ℂ) - 3)) / 2) * rectangleComplex κ hn hc j i u) := by
  let eigen : ℂ := ((n : ℂ) * ((n : ℂ) - 3)) / 2
  let j' := predFin (n := n) (c := c) κ (m := n) (by omega) j
  let i' := predFin (n := n) (c := c) κ (m := c) hc i
  let j₀ := lastFin (n := n) (c := c) κ (m := n) (by omega)
  let i₀ := lastFin (n := n) (c := c) κ (m := c) (by omega)
  have hji := complexSumTranspositionsEnd_coordIndicator_affine κ hsum hpos hn j' i'
  have hj0i := complexSumTranspositionsEnd_coordIndicator_affine κ hsum hpos hn j₀ i'
  have hji0 := complexSumTranspositionsEnd_coordIndicator_affine κ hsum hpos hn j' i₀
  have hj0i0 := complexSumTranspositionsEnd_coordIndicator_affine κ hsum hpos hn j₀ i₀
  rw [show rectangleComplex κ hn hc j i =
      (fun u => complexCoordIndicator (κ := κ) j' i' u -
        complexCoordIndicator (κ := κ) j₀ i' u -
        complexCoordIndicator (κ := κ) j' i₀ u +
        complexCoordIndicator (κ := κ) j₀ i₀ u) by
    funext u; rfl]
  change complexSumTranspositionsEnd κ hsum hpos
      ((complexCoordIndicator (κ := κ) j' i' -
        complexCoordIndicator (κ := κ) j₀ i' -
        complexCoordIndicator (κ := κ) j' i₀ +
        complexCoordIndicator (κ := κ) j₀ i₀)) = _
  rw [map_add, map_sub, map_sub]
  rw [hji, hj0i, hji0, hj0i0]
  funext u
  dsimp [eigen, rectangleComplex, j', i', j₀, i₀]
  ring

section EigenspaceUpper

lemma secondCopies_finrank_le :
    Module.finrank ℂ
        (RepresentationTheory.AuxiliaryPartitionLinearEquivalences.auxiliaryFamily n (weightPartition κ hsum hpos)
          (secondPartition n hn)) ≤ (c - 1) * (n - 1) := by
  rw [Module.finrank_pi_fintype]
  simp only [second_specht_finrank]
  have hK := kostkaNumber_second_le κ hsum hpos hn
  have hK' : RepresentationTheory.YoungDiagram.PartitionConstructions.auxiliaryPartitionPairNat n (secondPartition n hn)
      (weightPartition κ hsum hpos) ≤ c - 1 := hK
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  change RepresentationTheory.YoungDiagram.PartitionConstructions.auxiliaryPartitionPairNat n (secondPartition n hn)
      (weightPartition κ hsum hpos) * (n - 1) ≤ (c - 1) * (n - 1)
  exact Nat.mul_le_mul_right (n - 1) hK'

lemma content_ne_second (lam : Nat.Partition n)
    (hne : lam ≠ secondPartition n hn) :
    (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℂ) ≠
      (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt (secondPartition n hn) : ℂ) := by
  intro heq
  have heqR := congrArg Complex.re heq
  have heqR' : (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℝ) =
      (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt (secondPartition n hn) : ℝ) := by
    simpa using heqR
  have hden : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1R : (0 : ℝ) < (n : ℝ) - 1 := by
      have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      linarith
    positivity
  have heqEig : frobeniusEigenvalue n lam =
      frobeniusEigenvalue n (secondPartition n hn) := by
    rw [frobeniusEigenvalue_eq_content_fraction lam,
      frobeniusEigenvalue_eq_content_fraction (secondPartition n hn), heqR']
  by_cases htop : lam = Nat.Partition.indiscrete n
  · subst lam
    rw [frobeniusEigenvalue_top n hn, frobeniusEigenvalue_second n hn] at heqEig
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn1ne : (n : ℝ) - 1 ≠ 0 := by
      have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      linarith
    field_simp [hn1ne] at heqEig
    linarith
  · have hmajor : majorizes n (secondPartition n hn) lam :=
      majorizes_second_of_not_top n hn lam htop
    have hlt : frobeniusEigenvalue n lam <
        frobeniusEigenvalue n (secondPartition n hn) :=
      frobeniusEigenvalue_strict_of_majorizes n hn
        (secondPartition n hn) lam hmajor (Ne.symm hne)
    linarith

lemma content_second_complex :
    (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt (secondPartition n hn) : ℂ) =
      ((n : ℂ) * ((n : ℂ) - 3)) / 2 := by
  have h := frobeniusEigenvalue_eq_content_fraction
    (n := n) (secondPartition n hn)
  rw [frobeniusEigenvalue_second n hn] at h
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hn1R : (n : ℝ) - 1 ≠ 0 := by
    have hpos : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    linarith
  have hcontentR : (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt (secondPartition n hn) : ℝ) =
      ((n : ℝ) * ((n : ℝ) - 3)) / 2 := by
    field_simp [hnR, hn1R] at h
    linarith
  exact_mod_cast hcontentR

/-- The eigenspace of the sum of transpositions on complex-valued multislice functions for the
eigenvalue `secondEigenvalue`. -/
def complexSecondEigenspace :
    Submodule ℂ (Multislice n c κ → ℂ) :=
  Module.End.eigenspace (complexSumTranspositionsEnd κ hsum hpos)
    (secondEigenvalue (n := n))

/-- The `lam`-coordinate of Young's rule decomposition, as a `ℂ`-linear map. -/
def complexComponentCoordinate (lam : Nat.Partition n) :
    RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos) →ₗ[ℂ]
      RepresentationTheory.AuxiliaryPartitionLinearEquivalences.auxiliaryFamily n (weightPartition κ hsum hpos) lam := by
  let D := fullDecomposition (weightPartition κ hsum hpos)
  exact
    { toFun := fun x => D x lam
      map_add' := by
        intro x y
        exact congrArg (fun z => z lam) (D.map_add x y)
      map_smul' := by
        intro a x
        have h := congrArg (fun z => z lam)
          (D.map_smul (algebraMap ℂ (RepresentationTheory.PartitionAuxiliary.natIndexedType n) a) x)
        simpa only [RingHom.id_apply, IsScalarTower.algebraMap_smul, DirectSum.smul_apply] using h }

lemma complexComponentCoordinate_sumTranspositions (lam : Nat.Partition n)
    (x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos)) :
    complexComponentCoordinate κ hsum hpos lam
        ((sumTranspositionsEnd κ hsum hpos) x) =
      (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℂ) •
        complexComponentCoordinate κ hsum hpos lam x := by
  let D := fullDecomposition (weightPartition κ hsum hpos)
  change D ((RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.auxiliaryElement n) • x) lam =
    (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℂ) • D x lam
  rw [D.map_smul]
  apply funext
  intro j
  simp only [DirectSum.smul_apply, Pi.smul_apply]
  exact sumTranspositions_specht lam ((D x lam) j)

lemma complexComponentCoordinate_zero_of_mem_secondEigenspace
    (g : Multislice n c κ → ℂ)
    (hg : g ∈ complexSecondEigenspace κ hsum hpos)
    (lam : Nat.Partition n) (hne : lam ≠ secondPartition n hn) :
    complexComponentCoordinate κ hsum hpos lam
        ((permutationModuleFunctions κ hsum hpos).symm g) = 0 := by
  let pfun := permutationModuleFunctions κ hsum hpos
  let x := pfun.symm g
  have hgeig := Module.End.mem_eigenspace_iff.mp hg
  have hx : sumTranspositionsEnd κ hsum hpos x =
      secondEigenvalue (n := n) • x := by
    apply pfun.injective
    simpa [pfun, x, complexSecondEigenspace, complexSumTranspositionsEnd,
      secondEigenvalue] using hgeig
  have hc := congrArg (complexComponentCoordinate κ hsum hpos lam) hx
  rw [complexComponentCoordinate_sumTranspositions] at hc
  rw [(complexComponentCoordinate κ hsum hpos lam).map_smul] at hc
  have hscalar :
      (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℂ) -
      secondEigenvalue (n := n) ≠ 0 := by
    intro hz
    apply content_ne_second (n := n) (hn := hn) lam hne
    calc
      (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℂ) = secondEigenvalue (n := n) :=
        sub_eq_zero.mp hz
      _ = (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt (secondPartition n hn) : ℂ) :=
        (content_second_complex (n := n) (hn := hn)).symm
  have hz : ((RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℂ) -
      secondEigenvalue (n := n)) •
        complexComponentCoordinate κ hsum hpos lam x = 0 := by
    calc
      _ = (RepresentationTheory.Auxiliary.PartitionIndexedAlgebra.partitionAuxiliaryInt lam : ℂ) •
          complexComponentCoordinate κ hsum hpos lam x -
          secondEigenvalue (n := n) •
            complexComponentCoordinate κ hsum hpos lam x := sub_smul _ _ _
      _ = 0 := sub_eq_zero.mpr hc
  simpa [x] using (smul_eq_zero.mp hz).resolve_left hscalar

/-- The `(n-1, 1)`-coordinate of Young's rule decomposition of a complex-valued multislice
function. -/
def secondCoordinateFunction :
    (Multislice n c κ → ℂ) →ₗ[ℂ]
      RepresentationTheory.AuxiliaryPartitionLinearEquivalences.auxiliaryFamily n (weightPartition κ hsum hpos)
        (secondPartition n hn) :=
  (complexComponentCoordinate κ hsum hpos (secondPartition n hn)).comp
    (permutationModuleFunctions κ hsum hpos).symm.toLinearMap

/-- The restriction of `secondCoordinateFunction` to `complexSecondEigenspace`. -/
def secondCoordinateOnEigenspace :
    complexSecondEigenspace κ hsum hpos →ₗ[ℂ]
      RepresentationTheory.AuxiliaryPartitionLinearEquivalences.auxiliaryFamily n (weightPartition κ hsum hpos)
        (secondPartition n hn) :=
  (secondCoordinateFunction (n := n) (c := c) (κ := κ)
    (hsum := hsum) (hpos := hpos) (hn := hn)).comp
    (complexSecondEigenspace κ hsum hpos).subtype

lemma eigenspace_vector_eq_second_component
    (g : Multislice n c κ → ℂ)
    (hg : g ∈ complexSecondEigenspace κ hsum hpos) :
    (permutationModuleFunctions κ hsum hpos).symm g =
      componentVector κ hsum hpos (secondPartition n hn)
        ((permutationModuleFunctions κ hsum hpos).symm g) := by
  let pfun := permutationModuleFunctions κ hsum hpos
  let x := pfun.symm g
  let D := fullDecomposition (weightPartition κ hsum hpos)
  apply D.injective
  apply DFinsupp.ext
  intro lam
  by_cases h : lam = secondPartition n hn
  · subst lam
    simp [componentVector, D]
  · have hz := complexComponentCoordinate_zero_of_mem_secondEigenspace
      (n := n) (c := c) (κ := κ) (hsum := hsum) (hpos := hpos) (hn := hn)
      g hg lam h
    change (D x) lam = 0 at hz
    have h' : ¬ secondPartition n hn = lam := Ne.symm h
    calc
      (D x) lam = 0 := hz
      _ = (D (componentVector κ hsum hpos (secondPartition n hn) x)) lam := by
        simp [componentVector, D, h']

lemma secondCoordinateOnEigenspace_injective :
    Function.Injective (secondCoordinateOnEigenspace
      (κ := κ) (hn := hn) hsum hpos) := by
  intro g h heq
  apply Subtype.ext
  let pfun := permutationModuleFunctions κ hsum hpos
  have hxg := eigenspace_vector_eq_second_component
    (n := n) (c := c) (κ := κ) (hsum := hsum) (hpos := hpos) (hn := hn)
    (g : Multislice n c κ → ℂ) g.property
  have hxh := eigenspace_vector_eq_second_component
    (n := n) (c := c) (κ := κ) (hsum := hsum) (hpos := hpos) (hn := hn)
    (h : Multislice n c κ → ℂ) h.property
  have hcoord :
      complexComponentCoordinate κ hsum hpos (secondPartition n hn)
          (pfun.symm (g : Multislice n c κ → ℂ)) =
        complexComponentCoordinate κ hsum hpos (secondPartition n hn)
          (pfun.symm (h : Multislice n c κ → ℂ)) := by
    simpa [secondCoordinateOnEigenspace, secondCoordinateFunction, pfun] using heq
  have hvec : pfun.symm (g : Multislice n c κ → ℂ) =
      pfun.symm (h : Multislice n c κ → ℂ) := by
    let D := fullDecomposition (weightPartition κ hsum hpos)
    rw [hxg, hxh]
    apply D.injective
    apply DFinsupp.ext
    intro lam
    by_cases hLam : lam = secondPartition n hn
    · subst lam
      calc
        (D (componentVector κ hsum hpos (secondPartition n hn)
          (pfun.symm (g : Multislice n c κ → ℂ))))
            (secondPartition n hn) =
            (D (pfun.symm (g : Multislice n c κ → ℂ)))
              (secondPartition n hn) := by simp [componentVector, D]
        _ = (D (pfun.symm (h : Multislice n c κ → ℂ)))
              (secondPartition n hn) := hcoord
        _ = (D (componentVector κ hsum hpos (secondPartition n hn)
          (pfun.symm (h : Multislice n c κ → ℂ))))
            (secondPartition n hn) := by simp [componentVector, D]
    · have hzg := complexComponentCoordinate_zero_of_mem_secondEigenspace
        (n := n) (c := c) (κ := κ) (hsum := hsum) (hpos := hpos) (hn := hn)
        (g : Multislice n c κ → ℂ) g.property lam hLam
      have hzh := complexComponentCoordinate_zero_of_mem_secondEigenspace
        (n := n) (c := c) (κ := κ) (hsum := hsum) (hpos := hpos) (hn := hn)
        (h : Multislice n c κ → ℂ) h.property lam hLam
      change (D (pfun.symm (g : Multislice n c κ → ℂ))) lam = 0 at hzg
      change (D (pfun.symm (h : Multislice n c κ → ℂ))) lam = 0 at hzh
      have hLam' : ¬ secondPartition n hn = lam := Ne.symm hLam
      calc
        (D (componentVector κ hsum hpos (secondPartition n hn)
          (pfun.symm (g : Multislice n c κ → ℂ)))) lam = 0 := by
            simp [componentVector, D, hLam']
        _ = (D (componentVector κ hsum hpos (secondPartition n hn)
          (pfun.symm (h : Multislice n c κ → ℂ)))) lam := by
            simp [componentVector, D, hLam']
  exact pfun.symm.injective hvec

lemma rectangleComplexSpan_le_secondEigenspace (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i) :
    rectangleComplexSpan κ hn hc ≤ complexSecondEigenspace κ hsum hpos := by
  rw [rectangleComplexSpan, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  apply Module.End.mem_eigenspace_iff.mpr
  change complexSumTranspositionsEnd κ hsum hpos
      (rectangleComplex κ hn hc p.1 p.2) =
    secondEigenvalue (n := n) • rectangleComplex κ hn hc p.1 p.2
  calc
    _ = (fun u => (((n : ℂ) * ((n : ℂ) - 3)) / 2) *
        rectangleComplex κ hn hc p.1 p.2 u) :=
      complexSumTranspositionsEnd_rectangle κ hsum hpos hn hc p.1 p.2
    _ = secondEigenvalue (n := n) • rectangleComplex κ hn hc p.1 p.2 := by
      funext u
      simp [secondEigenvalue, Pi.smul_apply, smul_eq_mul]

lemma rectangleComplexSpan_eq_secondEigenspace (hn : 2 ≤ n)
    (hc : 1 ≤ c) (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i) :
    rectangleComplexSpan κ hn hc = complexSecondEigenspace κ hsum hpos := by
  let S := rectangleComplexSpan κ hn hc
  let E := complexSecondEigenspace κ hsum hpos
  have hle : S ≤ E := rectangleComplexSpan_le_secondEigenspace
    κ hn hc hsum hpos
  have hspanrank : Module.finrank ℂ S = (c - 1) * (n - 1) := by
    rw [show S = Submodule.span ℂ (Set.range (fun p : Fin (n - 1) × Fin (c - 1) =>
        rectangleComplex κ hn hc p.1 p.2)) by rfl]
    rw [finrank_span_eq_card (rectangleComplex_linearIndependent κ hn hc hsum hpos)]
    simp [Fintype.card_prod, Nat.mul_comm]
  have hupper : Module.finrank ℂ E ≤ (c - 1) * (n - 1) := by
    have hi := LinearMap.finrank_le_finrank_of_injective
      (secondCoordinateOnEigenspace_injective
        (n := n) (c := c) (κ := κ) (hsum := hsum) (hpos := hpos) (hn := hn))
    exact hi.trans (secondCopies_finrank_le κ hsum hpos)
  have hfin : Module.finrank ℂ S = Module.finrank ℂ E := by
    apply le_antisymm
    · exact Submodule.finrank_mono hle
    · calc
        Module.finrank ℂ E ≤ (c - 1) * (n - 1) := hupper
        _ = Module.finrank ℂ S := hspanrank.symm
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

lemma componentComplex_mem_secondEigenspace (hn : 2 ≤ n)
    (f : Multislice n c κ → ℝ) :
    componentComplex κ hsum hpos (secondPartition n hn) f ∈
      complexSecondEigenspace κ hsum hpos := by
  apply Module.End.mem_eigenspace_iff.mpr
  funext u
  rw [complexSumTranspositionsEnd_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hu := congrFun (componentComplex_unordered_sum κ hsum hpos
    (secondPartition n hn) f) u
  rw [hu, content_second_complex (n := n) (hn := hn)]
  rfl

lemma secondComponent_isPolyDegreeOne (hn : 2 ≤ n)
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i)
    (f : Multislice n c κ → ℝ) :
    IsDegreeOne (componentReal κ hsum hpos (secondPartition n hn) f) := by
  have hc : 1 ≤ c := by
    by_contra hc'
    have hc0 : c = 0 := by omega
    subst c
    simp at hsum
    omega
  have hg := componentComplex_mem_secondEigenspace κ hsum hpos hn f
  have hspan : componentComplex κ hsum hpos (secondPartition n hn) f ∈
      rectangleComplexSpan κ hn hc := by
    rw [rectangleComplexSpan_eq_secondEigenspace κ hn hc hsum hpos]
    exact hg
  have hparts := rectangleComplexSpan_parts_isPolyDegreeOne κ hn hc
    (componentComplex κ hsum hpos (secondPartition n hn) f) hspan
  change IsPolyDegreeOne (fun u =>
    (componentComplex κ hsum hpos (secondPartition n hn) f u).re)
  exact hparts.1

lemma complexComponentCoordinate_apply (lam : Nat.Partition n)
    (x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos)) :
    complexComponentCoordinate κ hsum hpos lam x =
      (fullDecomposition (weightPartition κ hsum hpos) x lam) := rfl

lemma componentVector_add (lam : Nat.Partition n)
    (x y : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos)) :
    componentVector κ hsum hpos lam (x + y) =
      componentVector κ hsum hpos lam x + componentVector κ hsum hpos lam y := by
  apply (fullDecomposition (weightPartition κ hsum hpos)).injective
  simp [componentVector, map_add]

lemma componentVector_smul (lam : Nat.Partition n) (a : ℂ)
    (x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos)) :
    componentVector κ hsum hpos lam (a • x) =
      a • componentVector κ hsum hpos lam x := by
  let D := fullDecomposition (weightPartition κ hsum hpos)
  apply D.injective
  simp only [componentVector]
  rw [← IsScalarTower.algebraMap_smul (RepresentationTheory.PartitionAuxiliary.natIndexedType n) a
    (D.symm (DFinsupp.single lam (D x lam)))]
  rw [D.map_smul, D.apply_symm_apply]
  simp only [← IsScalarTower.algebraMap_smul (RepresentationTheory.PartitionAuxiliary.natIndexedType n) a]
  apply DFinsupp.ext
  intro i
  by_cases hi : lam = i
  · subst i
    simp [DirectSum.smul_apply, D]
  · simp [DirectSum.smul_apply, D, hi]

lemma componentVector_group_smul (lam : Nat.Partition n)
    (σ : Equiv.Perm (Fin n))
    (x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos)) :
    componentVector κ hsum hpos lam
        ((MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) σ) • x) =
      (MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) σ) •
        componentVector κ hsum hpos lam x := by
  let D := fullDecomposition (weightPartition κ hsum hpos)
  apply D.injective
  simp only [componentVector]
  rw [D.apply_symm_apply, D.map_smul, D.map_smul]
  simp only [D]
  apply DFinsupp.ext
  intro i
  by_cases hi : i = lam
  · subst i
    simp [DirectSum.smul_apply]
  · simp [DirectSum.smul_apply]

lemma componentVector_top_group_fixed (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n))
    (x : RepresentationTheory.PartitionLinearMapVanishing.partitionIndexedType n (weightPartition κ hsum hpos)) :
    (MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) σ) •
        componentVector κ hsum hpos (Nat.Partition.indiscrete n) x =
      componentVector κ hsum hpos (Nat.Partition.indiscrete n) x := by
  let D := fullDecomposition (weightPartition κ hsum hpos)
  have hrow : RepresentationTheory.SymmetricGroup.PartitionSubspaceAuxiliary.positivePartitionAuxiliaryAlt n (by omega) =
      Nat.Partition.indiscrete n := by
    apply Nat.Partition.ext
    change {n} = (Nat.Partition.indiscrete n).parts
    rw [Nat.Partition.indiscrete_parts (show n ≠ 0 by omega)]
  have hspecht : RepresentationTheory.PartitionAuxiliary.partitionSubmodule n
        (RepresentationTheory.SymmetricGroup.PartitionSubspaceAuxiliary.positivePartitionAuxiliaryAlt n (by omega)) =
      RepresentationTheory.PartitionAuxiliary.partitionSubmodule n (Nat.Partition.indiscrete n) :=
    congrArg (RepresentationTheory.PartitionAuxiliary.partitionSubmodule n) hrow
  have htriv (v : RepresentationTheory.PartitionAuxiliary.partitionSubmodule n (Nat.Partition.indiscrete n)) :
      (MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) σ) • v = v := by
    have hvrow : (v : RepresentationTheory.PartitionAuxiliary.natIndexedType n) ∈
        RepresentationTheory.PartitionAuxiliary.partitionSubmodule n
          (RepresentationTheory.SymmetricGroup.PartitionSubspaceAuxiliary.positivePartitionAuxiliaryAlt n (by omega)) := by
      rw [hspecht]
      exact v.property
    let vr : RepresentationTheory.PartitionAuxiliary.partitionSubmodule n
        (RepresentationTheory.SymmetricGroup.PartitionSubspaceAuxiliary.positivePartitionAuxiliaryAlt n (by omega)) :=
      ⟨v.1, hvrow⟩
    have hv := RepresentationTheory.SymmetricGroup.PartitionSubspaceAuxiliary.perm_smul_positivePartitionAuxiliaryAlt_eq_self
      n (by omega) σ vr
    apply Subtype.ext
    change (MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) σ) *
        (v : RepresentationTheory.PartitionAuxiliary.natIndexedType n) =
      (v : RepresentationTheory.PartitionAuxiliary.natIndexedType n)
    simpa [vr] using congrArg Subtype.val hv
  apply D.injective
  rw [D.map_smul]
  simp only [componentVector, D, D.apply_symm_apply]
  apply DFinsupp.ext
  intro i
  by_cases hi : i = Nat.Partition.indiscrete n
  · subst i
    apply funext
    intro j
    simp only [DirectSum.smul_apply, DFinsupp.single_eq_same, Pi.smul_apply]
    apply Subtype.ext
    simpa only [Submodule.coe_smul, Submodule.coe_smul_of_tower, smul_eq_mul] using
      congrArg Subtype.val (htriv ((D x (Nat.Partition.indiscrete n)) j))
  · simp [DirectSum.smul_apply, DFinsupp.single_apply, Ne.symm hi]

section SpectralGrouping

variable {α β : Type*} [Fintype α] [DecidableEq α] [Inhabited α]
  [AddCommMonoid β]

/-- The component of `f` for the Frobenius eigenvalue of `lam`: the sum of the isotypic components
`componentReal mu f` over the majorizing partitions `mu` with `c_mu = c_lam`, placed at the class
representative (`spectralGrouped`). -/
def spectralComponent (f : Multislice n c κ → ℝ) (lam : Nat.Partition n) :
    Multislice n c κ → ℝ :=
  spectralGrouped (majorizingPartitions κ hsum hpos)
    (fun mu => frobeniusEigenvalue n mu)
    (fun mu => componentReal κ hsum hpos mu f) lam

lemma spectralComponent_eq_sum (f : Multislice n c κ → ℝ) (lam : Nat.Partition n) :
    spectralComponent κ hsum hpos f lam =
      (fun u => ∑ mu ∈ majorizingPartitions κ hsum hpos,
        if spectralRepresentative (majorizingPartitions κ hsum hpos)
            (fun mu => frobeniusEigenvalue n mu) lam = lam ∧
            spectralRepresentative (majorizingPartitions κ hsum hpos)
      (fun mu => frobeniusEigenvalue n mu) mu = lam then
          componentReal κ hsum hpos mu f u else 0) := by
  funext u
  change (∑ mu ∈ majorizingPartitions κ hsum hpos,
      if spectralRepresentative (majorizingPartitions κ hsum hpos)
          (fun mu => frobeniusEigenvalue n mu) lam = lam ∧
          spectralRepresentative (majorizingPartitions κ hsum hpos)
            (fun mu => frobeniusEigenvalue n mu) mu = lam then
        componentReal κ hsum hpos mu f else 0) u = _
  rw [Finset.sum_apply]
  simp only [ite_apply, Pi.zero_apply]

lemma spectralComponent_sum (f : Multislice n c κ → ℝ) :
    (∑ lam ∈ majorizingPartitions κ hsum hpos,
      spectralComponent κ hsum hpos f lam) = f := by
  have hgroup := spectralGrouped_sum_eq
    (s := majorizingPartitions κ hsum hpos)
    (e := fun mu => frobeniusEigenvalue n mu)
    (g := fun mu => componentReal κ hsum hpos mu f)
  change (∑ lam ∈ majorizingPartitions κ hsum hpos,
      spectralGrouped (majorizingPartitions κ hsum hpos)
        (fun mu => frobeniusEigenvalue n mu)
        (fun mu => componentReal κ hsum hpos mu f) lam) = f
  rw [hgroup]
  funext u
  have h := congrFun (componentReal_sum_filtered κ hsum hpos f).symm u
  simpa [majorizingPartitions] using h

lemma spectralComponent_transpositionAverage (hn : 2 ≤ n)
    (f : Multislice n c κ → ℝ) (lam : Nat.Partition n) :
    transpositionAverage (spectralComponent κ hsum hpos f lam) =
      (fun u => frobeniusEigenvalue n lam *
        spectralComponent κ hsum hpos f lam u) := by
  apply spectralGrouped_transpositionAverage (κ := κ) hn
    (majorizingPartitions κ hsum hpos)
    (fun mu => frobeniusEigenvalue n mu)
    (fun mu => componentReal κ hsum hpos mu f)
  · intro mu hmu
    exact componentReal_transpositionAverage κ hsum hpos hn mu f

lemma spectralComponent_avg_zero_of_ne_top (hn : 2 ≤ n)
    (f : Multislice n c κ → ℝ) (lam : Nat.Partition n)
    (hne : lam ≠ Nat.Partition.indiscrete n) :
    Probability.avg (spectralComponent κ hsum hpos f lam) = 0 := by
  let A : Multislice n c κ → ℝ := spectralComponent κ hsum hpos f lam
  have hlt := frobeniusEigenvalue_strict_of_majorizes n hn
    (Nat.Partition.indiscrete n) lam (majorizes_top n (by omega) lam) (Ne.symm hne)
  rw [frobeniusEigenvalue_top n hn] at hlt
  have heq : frobeniusEigenvalue n lam ≠ 1 := ne_of_lt hlt
  have havg := avg_transpositionAverage_eq (κ := κ) hn A
  rw [spectralComponent_transpositionAverage κ hsum hpos hn f lam] at havg
  have hscalar : frobeniusEigenvalue n lam * Probability.avg A = Probability.avg A := by
    calc
      frobeniusEigenvalue n lam * Probability.avg A =
          Probability.avg (fun u => frobeniusEigenvalue n lam * A u) := by
            symm
            exact avg_const_mul (κ := κ) (frobeniusEigenvalue n lam) A
      _ = Probability.avg A := havg
  have hzero : (frobeniusEigenvalue n lam - 1) * Probability.avg A = 0 := by
    calc
      (frobeniusEigenvalue n lam - 1) * Probability.avg A =
          frobeniusEigenvalue n lam * Probability.avg A - Probability.avg A := by ring
      _ = 0 := sub_eq_zero.mpr hscalar
  have hdiff : frobeniusEigenvalue n lam - 1 ≠ 0 :=
    sub_ne_zero.mpr heq
  simpa [A] using (mul_eq_zero.mp hzero).resolve_left hdiff

lemma spectralComponent_top_eq_avg (hn : 2 ≤ n)
    (f : Multislice n c κ → ℝ) :
    ∀ u : Multislice n c κ,
      spectralComponent κ hsum hpos f (Nat.Partition.indiscrete n) u = Probability.avg f := by
  let top : Nat.Partition n := Nat.Partition.indiscrete n
  let topComp : Multislice n c κ → ℝ :=
    spectralComponent κ hsum hpos f top
  have htopaction := spectralComponent_transpositionAverage
    κ hsum hpos hn f top
  have hfix : transpositionAverage topComp = topComp := by
    rw [show topComp = spectralComponent κ hsum hpos f top by rfl]
    rw [htopaction, frobeniusEigenvalue_top n hn]
    funext u
    simp
  obtain ⟨r, hr⟩ := transpositionAverage_fixed_is_const
    (κ := κ) hn hsum hfix
  have htopL : top ∈ majorizingPartitions κ hsum hpos := by
    simp [majorizingPartitions, top, majorizes_top n (by omega)]
  have hdecomp := spectralComponent_sum κ hsum hpos f
  have hdecompfun : f = (fun u => ∑ lam ∈ majorizingPartitions κ hsum hpos,
      spectralComponent κ hsum hpos f lam u) := by
    funext u
    have hu := congrFun hdecomp.symm u
    simpa [Finset.sum_apply] using hu
  have havg0 : Probability.avg f =
      Probability.avg (fun u => ∑ lam ∈ majorizingPartitions κ hsum hpos,
        spectralComponent κ hsum hpos f lam u) := by
    exact congrArg Probability.avg hdecompfun
  have havg : Probability.avg f =
      ∑ lam ∈ majorizingPartitions κ hsum hpos,
        Probability.avg (spectralComponent κ hsum hpos f lam) := by
    calc
      Probability.avg f = Probability.avg (fun u => ∑ lam ∈ majorizingPartitions κ hsum hpos,
          spectralComponent κ hsum hpos f lam u) := havg0
      _ = ∑ lam ∈ majorizingPartitions κ hsum hpos,
          Probability.avg (spectralComponent κ hsum hpos f lam) := by
        exact avg_finset_sum (κ := κ) (majorizingPartitions κ hsum hpos)
          (fun lam => spectralComponent κ hsum hpos f lam)
  have hsumavg :
      (∑ lam ∈ majorizingPartitions κ hsum hpos,
        Probability.avg (spectralComponent κ hsum hpos f lam)) =
        Probability.avg topComp := by
    apply Finset.sum_eq_single_of_mem top htopL
    intro lam hlam hne
    exact spectralComponent_avg_zero_of_ne_top κ hsum hpos hn f lam
      (by simpa [top] using hne)
  have hcardR : (Fintype.card (Multislice n c κ) : ℝ) ≠ 0 := by
    have hMultisliceNonempty : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos_iff.mpr hMultisliceNonempty))
  have htopavg : Probability.avg topComp = r := by
    rw [hr]
    unfold Probability.avg
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp [hcardR]
    rw [Finset.card_univ]
    ring
  intro u
  calc
    spectralComponent κ hsum hpos f (Nat.Partition.indiscrete n) u = r := by
      exact congrFun hr u
    _ = Probability.avg topComp := htopavg.symm
    _ = Probability.avg f := by rw [← hsumavg, ← havg]

set_option maxHeartbeats 1000000 in
lemma spectralComponent_second_eq_raw (hn : 2 ≤ n)
    (f : Multislice n c κ → ℝ) :
    spectralComponent κ hsum hpos f (secondPartition n hn) =
      componentReal κ hsum hpos (secondPartition n hn) f := by
  let L := majorizingPartitions κ hsum hpos
  let e : Nat.Partition n → ℝ := fun mu => frobeniusEigenvalue n mu
  let second : Nat.Partition n := secondPartition n hn
  by_cases hsL : second ∈ L
  · have hrep : spectralRepresentative L e second = second := by
      have hrmem := spectralRepresentative_mem (e := e) hsL
      have hre := spectralRepresentative_eigen (e := e) hsL
      by_contra hneRep
      apply frobeniusEigenvalue_ne_second hn (spectralRepresentative L e second)
        (by simpa [second] using hneRep)
      simpa [e] using hre
    funext u
    rw [spectralComponent_eq_sum]
    change (∑ mu ∈ L, if spectralRepresentative L e second = second ∧
        spectralRepresentative L e mu = second then
          componentReal κ hsum hpos mu f u else 0) =
      componentReal κ hsum hpos second f u
    have hsingle :
        (∑ mu ∈ L, if spectralRepresentative L e second = second ∧
            spectralRepresentative L e mu = second then
              componentReal κ hsum hpos mu f u else 0) =
          (if spectralRepresentative L e second = second ∧
              spectralRepresentative L e second = second then
            componentReal κ hsum hpos second f u else 0) := by
      apply Finset.sum_eq_single_of_mem (f := fun mu =>
        if spectralRepresentative L e second = second ∧
            spectralRepresentative L e mu = second then
          componentReal κ hsum hpos mu f u else 0) second hsL
      intro mu hmu hneMu
      have hnot : spectralRepresentative L e mu ≠ second := by
        intro hrepMu
        have hmuEq : e mu = e second := by
          calc
            e mu = e (spectralRepresentative L e mu) :=
              (spectralRepresentative_eigen hmu).symm
            _ = e second := by rw [hrepMu]
        exact frobeniusEigenvalue_ne_second hn mu (by simpa [second] using hneMu)
          (by simpa [e] using hmuEq)
      simp [hrep, hnot]
    simpa [hrep] using hsingle
  · have hnotMajor : ¬ majorizes n second (weightPartition κ hsum hpos) := by
      intro hmajor
      apply hsL
      change second ∈ majorizingPartitions κ hsum hpos
      simp [majorizingPartitions, hmajor, second]
    have hraw : componentReal κ hsum hpos second f = 0 :=
      componentReal_zero_of_not_majorizes κ hsum hpos second f hnotMajor
    have hgroup : spectralComponent κ hsum hpos f second = 0 := by
      funext u
      rw [spectralComponent_eq_sum]
      change (∑ mu ∈ L, if spectralRepresentative L e second = second ∧
          spectralRepresentative L e mu = second then
            componentReal κ hsum hpos mu f u else 0) = 0
      apply Finset.sum_eq_zero
      intro mu hmu
      by_cases hfirst : spectralRepresentative L e second = second
      · have hnot : spectralRepresentative L e mu ≠ second := by
          intro hrepMu
          have hrmem := spectralRepresentative_mem (e := e) hmu
          apply hsL
          rw [← hrepMu]
          exact hrmem
        simp [hfirst, hnot]
      · simp [hfirst]
    exact hgroup.trans hraw.symm

lemma spectralComponent_top_plus_second_isDegreeOne (hn : 2 ≤ n)
    (f : Multislice n c κ → ℝ) :
    IsDegreeOne (fun u =>
      spectralComponent κ hsum hpos f (Nat.Partition.indiscrete n) u +
        spectralComponent κ hsum hpos f (secondPartition n hn) u) := by
  have htop : spectralComponent κ hsum hpos f (Nat.Partition.indiscrete n) =
      (fun _ => Probability.avg f) := by
    funext u
    exact spectralComponent_top_eq_avg κ hsum hpos hn f u
  have hsecond := secondComponent_isPolyDegreeOne κ hn hsum hpos f
  rw [htop, spectralComponent_second_eq_raw κ hsum hpos hn f]
  change IsPolyDegreeOne _
  exact (isPolyDegreeOne_const (κ := κ) (Probability.avg f)).add hsecond

lemma spectralComponent_orthogonal (hn : 2 ≤ n)
    (f : Multislice n c κ → ℝ) (lam mu : Nat.Partition n)
    (hlam : lam ∈ majorizingPartitions κ hsum hpos)
    (hmu : mu ∈ majorizingPartitions κ hsum hpos) (hne : lam ≠ mu) :
    Probability.avg (fun u => spectralComponent κ hsum hpos f lam u *
      spectralComponent κ hsum hpos f mu u) = 0 := by
  let L := majorizingPartitions κ hsum hpos
  let e : Nat.Partition n → ℝ := fun nu => frobeniusEigenvalue n nu
  let A : Multislice n c κ → ℝ := spectralComponent κ hsum hpos f lam
  let B : Multislice n c κ → ℝ := spectralComponent κ hsum hpos f mu
  by_cases hlamRep : spectralRepresentative L e lam = lam
  · by_cases hmuRep : spectralRepresentative L e mu = mu
    · have heq : e lam ≠ e mu := by
        intro heq
        have hrep := spectralRepresentative_eq_of_eq
          (s := L) (e := e) heq hlam hmu
        exact hne (hlamRep.symm.trans (hrep.trans hmuRep))
      have hsa := transpositionAverage_selfAdjoint (κ := κ) hn A B
      rw [spectralComponent_transpositionAverage κ hsum hpos hn f lam,
        spectralComponent_transpositionAverage κ hsum hpos hn f mu] at hsa
      have hleft :
          Probability.avg (fun u => A u * (e mu * B u)) =
            e mu * Probability.avg (fun u => A u * B u) := by
        calc
          _ = Probability.avg (fun u => e mu * (A u * B u)) := by
            apply Probability.avg_eq_of_const
            intro u
            ring
          _ = _ := avg_const_mul (κ := κ) (e mu) (fun u => A u * B u)
      have hright :
          Probability.avg (fun u => (e lam * A u) * B u) =
            e lam * Probability.avg (fun u => A u * B u) := by
        calc
          _ = Probability.avg (fun u => e lam * (A u * B u)) := by
            apply Probability.avg_eq_of_const
            intro u
            ring
          _ = _ := avg_const_mul (κ := κ) (e lam) (fun u => A u * B u)
      have hscalar :
          e mu * Probability.avg (fun u => A u * B u) =
            e lam * Probability.avg (fun u => A u * B u) := by
        rw [← hleft, ← hright]
        exact hsa
      have hzero :
          (e mu - e lam) * Probability.avg (fun u => A u * B u) = 0 := by
        rw [sub_mul]
        exact sub_eq_zero.mpr hscalar
      have hdiff : e mu - e lam ≠ 0 := by
        exact sub_ne_zero.mpr (Ne.symm heq)
      have := (mul_eq_zero.mp hzero).resolve_left hdiff
      simpa [A, B, e, L] using this
    · have hzero : B = 0 := by
        change spectralComponent κ hsum hpos f mu = 0
        unfold spectralComponent
        exact spectralGrouped_zero_of_not_fixed hmuRep
      change Probability.avg (fun u => A u * B u) = 0
      rw [hzero]
      simp [Probability.avg]
  · have hzero : A = 0 := by
      change spectralComponent κ hsum hpos f lam = 0
      unfold spectralComponent
      exact spectralGrouped_zero_of_not_fixed hlamRep
    change Probability.avg (fun u => A u * B u) = 0
    rw [hzero]
    simp [Probability.avg]

lemma spectralComponent_action_sum (hn : 2 ≤ n)
    (f : Multislice n c κ → ℝ) :
    transpositionAverage f =
      (fun u => ∑ lam ∈ majorizingPartitions κ hsum hpos,
        frobeniusEigenvalue n lam *
          spectralComponent κ hsum hpos f lam u) := by
  have hdecomp := spectralComponent_sum κ hsum hpos f
  conv_lhs => rw [← hdecomp]
  have hfun :
      (∑ lam ∈ majorizingPartitions κ hsum hpos,
        spectralComponent κ hsum hpos f lam) =
      (fun u => ∑ lam ∈ majorizingPartitions κ hsum hpos,
        spectralComponent κ hsum hpos f lam u) := by
    funext u
    rw [Finset.sum_apply]
  rw [hfun]
  rw [transpositionAverage_sum (κ := κ) hn
    (majorizingPartitions κ hsum hpos)
    (fun lam => spectralComponent κ hsum hpos f lam)]
  funext u
  apply Finset.sum_congr rfl
  intro lam hlam
  exact congrFun (spectralComponent_transpositionAverage
    κ hsum hpos hn f lam) u

theorem spectral_frobenius_transposition_average
    (n c : ℕ) (κ : Fin c → ℕ)
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i) (hn : 2 ≤ n)
    (f : Multislice n c κ → ℝ) :
    ∃ component : Nat.Partition n → Multislice n c κ → ℝ,
      (f = fun u => ∑ lam ∈ Finset.univ.filter
          (fun lam => majorizes n lam (weightPartition κ hsum hpos)),
        component lam u) ∧
      (transpositionAverage f = fun u =>
        ∑ lam ∈ Finset.univ.filter
          (fun lam => majorizes n lam (weightPartition κ hsum hpos)),
          frobeniusEigenvalue n lam * component lam u) ∧
      (∀ lam mu : Nat.Partition n,
        majorizes n lam (weightPartition κ hsum hpos) →
        majorizes n mu (weightPartition κ hsum hpos) → lam ≠ mu →
        Probability.avg (fun u => component lam u * component mu u) = 0) ∧
      (∀ u : Multislice n c κ,
        component (Nat.Partition.indiscrete n) u = Probability.avg f) ∧
      IsDegreeOne (fun u : Multislice n c κ =>
        component (Nat.Partition.indiscrete n) u +
          component (secondPartition n hn) u) := by
  refine ⟨fun lam => spectralComponent κ hsum hpos f lam, ?_, ?_, ?_, ?_, ?_⟩
  · have hdec := spectralComponent_sum κ hsum hpos f
    funext u
    have hu := congrFun hdec.symm u
    simpa [majorizingPartitions, Finset.sum_apply] using hu
  · simpa [majorizingPartitions] using
      (spectralComponent_action_sum κ hsum hpos hn f)
  · intro lam mu hlam hmu hne
    exact spectralComponent_orthogonal κ hsum hpos hn f lam mu
      (by simpa [majorizingPartitions] using hlam)
      (by simpa [majorizingPartitions] using hmu) hne
  · exact spectralComponent_top_eq_avg κ hsum hpos hn f
  · exact spectralComponent_top_plus_second_isDegreeOne κ hsum hpos hn f

end SpectralGrouping

end EigenspaceUpper

end SecondEigenspace

end ActionBridge
/-- **Frobenius's formula** (§4.1 of Filmus's paper, citing Frobenius and Diaconis–Shahshahani
[DS81]). For `n ≥ 2` and positive weights, every `f` on the multislice is a sum of components
indexed by the partitions `λ ⪰ κ`, such that the transposition average multiplies the
`λ`-component by `c_λ = frobeniusEigenvalue n λ`, distinct components are orthogonal in the
uniform inner product, the `(n)` component is the constant `E[f]`, and the sum of the `(n)` and
`(n-1, 1)` components has degree one.

The components are the isotypic components of the Young-rule decomposition, grouped by
eigenvalue (`spectralComponent`). The Young-rule decomposition and the action of the sum of
transpositions on Specht modules come from `RepresentationTheoryFormalization`; the transport to the
multislice and the remaining finite spectral argument are proved in this file. -/
theorem frobenius_transposition_average (n c : ℕ) (κ : Fin c → ℕ)
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i) (hn : 2 ≤ n)
    (f : Multislice n c κ → ℝ) :
    ∃ component : Nat.Partition n → Multislice n c κ → ℝ,
      (f = fun u => ∑ lam ∈ Finset.univ.filter
          (fun lam => majorizes n lam (weightPartition κ hsum hpos)),
        component lam u) ∧
      (transpositionAverage f = fun u =>
        ∑ lam ∈ Finset.univ.filter
          (fun lam => majorizes n lam (weightPartition κ hsum hpos)),
          frobeniusEigenvalue n lam * component lam u) ∧
      (∀ lam mu : Nat.Partition n,
        majorizes n lam (weightPartition κ hsum hpos) →
        majorizes n mu (weightPartition κ hsum hpos) → lam ≠ mu →
        Probability.avg (fun u => component lam u * component mu u) = 0) ∧
      (∀ u : Multislice n c κ,
        component (Nat.Partition.indiscrete n) u =
          Probability.avg f) ∧
      IsDegreeOne (fun u : Multislice n c κ =>
        component (Nat.Partition.indiscrete n) u +
          component (secondPartition n hn) u) := by
  exact spectral_frobenius_transposition_average n c κ hsum hpos hn f

/-- **Lemma 4.2** (expansion formula). For nonempty `A` there are components `1_A^{=λ}`,
`λ ⪰ κ`, of the indicator `1_A`, pairwise orthogonal and summing to `1_A`, with
`Φ(A) = vol(A)⁻¹ ∑_λ (1 - c_λ) ‖1_A^{=λ}‖²`, `∑_λ ‖1_A^{=λ}‖² = vol(A)`, `‖1_A^{=(n)}‖² = vol(A)²`,
and the sum of the `(n)` and `(n-1, 1)` components of degree one. It follows from
`expansion_eq_one_sub_transposition_inner` and Frobenius's formula. -/
theorem expansion_eq_frobenius_components
    (n c : ℕ) (κ : Fin c → ℕ) (hn : 2 ≤ n)
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i)
    (A : Finset (Multislice n c κ)) (hA : A.Nonempty) :
    ∃ component : Nat.Partition n → Multislice n c κ → ℝ,
      expansion A =
        (1 / vol A) *
          ∑ lam ∈ Finset.univ.filter
            (fun lam => majorizes n lam (weightPartition κ hsum hpos)),
            (1 - frobeniusEigenvalue n lam) *
              Probability.avg (fun u => (component lam u) ^ 2) ∧
      (∑ lam ∈ Finset.univ.filter
          (fun lam => majorizes n lam (weightPartition κ hsum hpos)),
          Probability.avg (fun u => (component lam u) ^ 2) = vol A) ∧
      Probability.avg (fun u => (component (Nat.Partition.indiscrete n) u) ^ 2) =
        (vol A) ^ 2 ∧
      IsDegreeOne (fun u : Multislice n c κ =>
        component (Nat.Partition.indiscrete n) u +
          component (secondPartition n hn) u) ∧
      (∀ u : Multislice n c κ,
        (if u ∈ A then (1 : ℝ) else 0) =
          ∑ lam ∈ Finset.univ.filter
            (fun lam => majorizes n lam (weightPartition κ hsum hpos)),
            component lam u) ∧
      (∀ lam mu : Nat.Partition n,
        majorizes n lam (weightPartition κ hsum hpos) →
        majorizes n mu (weightPartition κ hsum hpos) → lam ≠ mu →
        Probability.avg (fun u => component lam u * component mu u) = 0) ∧
      (∀ u : Multislice n c κ,
        component (Nat.Partition.indiscrete n) u =
          Probability.avg (fun v : Multislice n c κ =>
            if v ∈ A then (1 : ℝ) else 0)) := by
  classical
  let : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  obtain ⟨component, hdecomp, haction, horth, htop, hdegree⟩ :=
    frobenius_transposition_average n c κ hsum hpos hn
      (fun u => if u ∈ A then (1 : ℝ) else 0)
  refine ⟨component, ?_⟩
  let L : Finset (Nat.Partition n) := Finset.univ.filter
    (fun lam => majorizes n lam (weightPartition κ hsum hpos))
  have hdecomp' (u : Multislice n c κ) :
      (if u ∈ A then (1 : ℝ) else 0) = ∑ lam ∈ L, component lam u := by
    have hu := congrFun hdecomp u
    simpa [L] using hu
  have haction' (u : Multislice n c κ) :
      transpositionAverage (fun u => if u ∈ A then (1 : ℝ) else 0) u =
        ∑ lam ∈ L, frobeniusEigenvalue n lam * component lam u := by
    have hu := congrFun haction u
    simpa [L] using hu
  have havg_sum (s : Finset (Nat.Partition n))
      (g : Multislice n c κ → Nat.Partition n → ℝ) :
      Probability.avg (fun u => ∑ lam ∈ s, g u lam) =
        ∑ lam ∈ s, Probability.avg (fun u => g u lam) := by
    unfold Probability.avg
    rw [Finset.sum_comm, Finset.sum_div]
  have hmajor (x : Nat.Partition n) (hx : x ∈ L) :
      majorizes n x (weightPartition κ hsum hpos) := by
    simpa [L] using hx
  have hparseval :
      Probability.avg (fun u : Multislice n c κ =>
        (if u ∈ A then (1 : ℝ) else 0) ^ 2) =
        ∑ lam ∈ L, Probability.avg (fun u => component lam u ^ 2) := by
    have hsq (u : Multislice n c κ) :
        (if u ∈ A then (1 : ℝ) else 0) ^ 2 =
          ∑ lam ∈ L, ∑ mu ∈ L, component lam u * component mu u := by
      rw [hdecomp' u, pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [show Probability.avg (fun u : Multislice n c κ =>
        (if u ∈ A then (1 : ℝ) else 0) ^ 2) =
        Probability.avg (fun u => ∑ lam ∈ L, ∑ mu ∈ L,
          component lam u * component mu u) by
      apply Probability.avg_eq_of_const
      exact hsq]
    rw [havg_sum L]
    apply Finset.sum_congr rfl
    intro lam hlam
    rw [havg_sum L]
    calc
      (∑ mu ∈ L, Probability.avg (fun u => component lam u * component mu u)) =
          ∑ mu ∈ L,
            if mu = lam then Probability.avg (fun u => component lam u ^ 2) else 0 := by
        apply Finset.sum_congr rfl
        intro mu hmu
        by_cases h : mu = lam
        · subst mu
          simp [pow_two]
        · have hzero := horth lam mu (hmajor lam hlam) (hmajor mu hmu) (Ne.symm h)
          rw [hzero]
          simp [h]
      _ = Probability.avg (fun u => component lam u ^ 2) := by
        rw [Finset.sum_ite_eq' L lam]
        simp [hlam]
  have hinner :
      Probability.avg (fun u =>
        (if u ∈ A then (1 : ℝ) else 0) *
          transpositionAverage (fun v => if v ∈ A then (1 : ℝ) else 0) u) =
        ∑ lam ∈ L, frobeniusEigenvalue n lam *
          Probability.avg (fun u => component lam u ^ 2) := by
    have hprod (u : Multislice n c κ) :
        (if u ∈ A then (1 : ℝ) else 0) *
            transpositionAverage (fun v => if v ∈ A then (1 : ℝ) else 0) u =
          (∑ lam ∈ L, component lam u) *
            (∑ mu ∈ L, frobeniusEigenvalue n mu * component mu u) := by
      rw [hdecomp' u, haction' u]
    have hdouble (u : Multislice n c κ) :
        (∑ lam ∈ L, component lam u) *
            (∑ mu ∈ L, frobeniusEigenvalue n mu * component mu u) =
          ∑ lam ∈ L, ∑ mu ∈ L,
            component lam u * (frobeniusEigenvalue n mu * component mu u) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [show Probability.avg (fun u =>
        (if u ∈ A then (1 : ℝ) else 0) *
          transpositionAverage (fun v => if v ∈ A then (1 : ℝ) else 0) u) =
        Probability.avg (fun u => ∑ lam ∈ L, ∑ mu ∈ L,
          component lam u * (frobeniusEigenvalue n mu * component mu u)) by
      apply Probability.avg_eq_of_const
      intro u
      rw [hprod u, hdouble u]]
    rw [havg_sum L]
    apply Finset.sum_congr rfl
    intro lam hlam
    rw [havg_sum L]
    calc
      (∑ mu ∈ L, Probability.avg (fun u =>
          component lam u * (frobeniusEigenvalue n mu * component mu u))) =
          ∑ mu ∈ L, if mu = lam then
            frobeniusEigenvalue n lam * Probability.avg (fun u => component lam u ^ 2)
          else 0 := by
        apply Finset.sum_congr rfl
        intro mu hmu
        by_cases h : mu = lam
        · subst mu
          rw [ite_eq_left rfl]
          calc
            Probability.avg (fun u =>
                component lam u * (frobeniusEigenvalue n lam * component lam u)) =
                frobeniusEigenvalue n lam *
                  Probability.avg (fun u => component lam u * component lam u) := by
              calc
                Probability.avg (fun u =>
                    component lam u * (frobeniusEigenvalue n lam * component lam u)) =
                    Probability.avg (fun u => frobeniusEigenvalue n lam *
                      (component lam u * component lam u)) := by
                  apply Probability.avg_eq_of_const
                  intro u
                  ring
                _ = frobeniusEigenvalue n lam *
                    Probability.avg (fun u => component lam u * component lam u) := by
                  unfold Probability.avg
                  rw [← Finset.mul_sum]
                  ring
            _ = frobeniusEigenvalue n lam *
                Probability.avg (fun u => component lam u ^ 2) := by
              congr 1
              apply Probability.avg_eq_of_const
              intro u
              ring
        · have hzero := horth lam mu (hmajor lam hlam) (hmajor mu hmu) (Ne.symm h)
          have hfactor : Probability.avg (fun u =>
              component lam u * (frobeniusEigenvalue n mu * component mu u)) =
              frobeniusEigenvalue n mu *
                Probability.avg (fun u => component lam u * component mu u) := by
            calc
              Probability.avg (fun u =>
                  component lam u * (frobeniusEigenvalue n mu * component mu u)) =
                  Probability.avg (fun u => frobeniusEigenvalue n mu *
                    (component lam u * component mu u)) := by
                apply Probability.avg_eq_of_const
                intro u
                ring
              _ = frobeniusEigenvalue n mu *
                  Probability.avg (fun u => component lam u * component mu u) := by
                unfold Probability.avg
                rw [← Finset.mul_sum]
                ring
          rw [hfactor, hzero]
          simp [h]
      _ = frobeniusEigenvalue n lam *
          Probability.avg (fun u => component lam u ^ 2) := by
        rw [Finset.sum_ite_eq' L lam]
        simp [hlam]
  have henergy :
      Probability.avg (fun u : Multislice n c κ =>
        (if u ∈ A then (1 : ℝ) else 0) ^ 2) = vol A := by
    rw [show Probability.avg (fun u : Multislice n c κ =>
        (if u ∈ A then (1 : ℝ) else 0) ^ 2) =
        Probability.avg (fun u => if u ∈ A then (1 : ℝ) else 0) by
      apply Probability.avg_eq_of_const
      intro u
      by_cases hu : u ∈ A <;> simp [hu]]
    simpa [vol] using (Probability.avg_indicator_finset A)
  have hsumE :
      ∑ lam ∈ L, Probability.avg (fun u => component lam u ^ 2) = vol A := by
    have hp : Probability.avg (fun u : Multislice n c κ =>
        (if u ∈ A then (1 : ℝ) else 0) ^ 2) =
        ∑ lam ∈ L, Probability.avg (fun u => component lam u ^ 2) := by
      simpa [L] using hparseval
    exact hp.symm.trans henergy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  have hexp := expansion_eq_one_sub_transposition_inner n c κ hn hsum A hA
  rw [hexp, hinner]
  have hvolne : vol A ≠ 0 := by
    unfold vol
    have hcard : 0 < A.card := Finset.card_pos.mpr hA
    have hUcard : 0 < Fintype.card (Multislice n c κ) := Fintype.card_pos
    positivity
  rw [show (∑ lam ∈ Finset.univ.filter
      (fun lam => majorizes n lam (weightPartition κ hsum hpos)),
      (1 - frobeniusEigenvalue n lam) *
        Probability.avg (fun u => component lam u ^ 2)) =
      ∑ lam ∈ L, (1 - frobeniusEigenvalue n lam) *
        Probability.avg (fun u => component lam u ^ 2) by rfl]
  field_simp [hvolne]
  rw [← hsumE]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  simp_rw [one_mul]
  · simpa [L] using hsumE
  · have htopconst (u : Multislice n c κ) :
        component (Nat.Partition.indiscrete n) u = vol A := by
      calc
        component (Nat.Partition.indiscrete n) u =
            Probability.avg (fun v : Multislice n c κ =>
              if v ∈ A then (1 : ℝ) else 0) := htop u
        _ = vol A := by
          simpa [vol] using (Probability.avg_indicator_finset A)
    rw [show Probability.avg (fun u : Multislice n c κ =>
        (component (Nat.Partition.indiscrete n) u) ^ 2) =
        Probability.avg (fun _ : Multislice n c κ => (vol A) ^ 2) by
      apply Probability.avg_eq_of_const
      intro u
      rw [htopconst u]]
    exact Probability.avg_const _
  · exact hdegree
  · intro u
    exact hdecomp' u
  · intro lam mu hlam hmu hne
    exact horth lam mu hlam hmu hne
  · intro u
    exact htop u

/-! ## Degree-one equality classification -/

/- The following carrier equivalence lets us apply the classification of Boolean degree-one
functions on the multislice from the `grassmann-degree-one` dependency (cited as [FI18a] in the
paper) to the carrier `Fin n → Fin c` used here; that theorem uses `Fin (∑ κ)` as its coordinate
type. -/
set_option maxHeartbeats 1000000 in
/-- If the bound of Lemma 4.3 is tight for a nonempty `A` and every colour class has size at
least `2`, the indicator of `A` has degree one. -/
theorem tight_expansion_indicator_isDegreeOne (n c : ℕ) (κ : Fin c → ℕ) (hn : 2 ≤ n)
    (hsum : ∑ i : Fin c, κ i = n) (hκ : ∀ i, 2 ≤ κ i)
    (A : Finset (Multislice n c κ)) (hA : A.Nonempty)
    (htight : expansion A = 2 * (1 - vol A) / ((n : ℝ) - 1)) :
    IsDegreeOne (fun u => if u ∈ A then (1 : ℝ) else 0) := by
  classical
  let : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  have hpos : ∀ i, 0 < κ i := fun i => by
    have := hκ i
    omega
  have hvolpos : 0 < vol A := by
    unfold vol
    have hcard : 0 < A.card := Finset.card_pos.mpr hA
    have hUcard : 0 < Fintype.card (Multislice n c κ) := Fintype.card_pos
    positivity
  have hvolne : vol A ≠ 0 := ne_of_gt hvolpos
  have hn1pos : 0 < (n : ℝ) - 1 := by
    have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    linarith
  have hn1ne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1pos
  obtain ⟨component, hformula, hsumE, htopE, hdegree, hdecomp, horthE, htopEconst⟩ :=
    expansion_eq_frobenius_components n c κ hn hsum hpos A hA
  obtain ⟨component', hdecomp', haction', horth', htop', hdegree'⟩ :=
    frobenius_transposition_average n c κ hsum hpos hn
      (fun u => if u ∈ A then (1 : ℝ) else 0)
  let L : Finset (Nat.Partition n) := Finset.univ.filter
    (fun lam => majorizes n lam (weightPartition κ hsum hpos))
  let E : Nat.Partition n → ℝ := fun lam =>
    Probability.avg (fun u => (component lam u) ^ 2)
  have hsumEL : (∑ lam ∈ L, E lam) = vol A := by
    simpa [L, E] using hsumE
  have htopEL : E (Nat.Partition.indiscrete n) = (vol A) ^ 2 := by
    simpa [E] using htopE
  have htop_mem : Nat.Partition.indiscrete n ∈ L := by
    apply Finset.mem_filter.mpr
    constructor
    · simp
    · exact majorizes_top n (by omega) (weightPartition κ hsum hpos)
  have hE_nonneg (lam : Nat.Partition n) : 0 ≤ E lam := by
    unfold E Probability.avg
    positivity
  have hgap :
      1 - frobeniusEigenvalue n (secondPartition n hn) =
        2 / ((n : ℝ) - 1) := by
    rw [frobeniusEigenvalue_second n hn]
    field_simp [hn1ne]
    ring
  have hformulaL :
      expansion A = (1 / vol A) *
        (∑ lam ∈ L, (1 - frobeniusEigenvalue n lam) * E lam) := by
    simpa [L, E] using hformula
  have hleft :
      2 * (1 - vol A) / ((n : ℝ) - 1) =
        (1 / vol A) *
          ((2 / ((n : ℝ) - 1)) * (vol A - (vol A) ^ 2)) := by
    field_simp [hvolne, hn1ne]
  have hsumR_eq :
      (∑ lam ∈ L, (1 - frobeniusEigenvalue n lam) * E lam) =
        (2 / ((n : ℝ) - 1)) * (vol A - (vol A) ^ 2) := by
    have h := htight.trans hleft
    rw [hformulaL] at h
    have h' := congrArg (fun z : ℝ => vol A * z) h
    field_simp [hvolne] at h'
    field_simp [hn1ne]
    nlinarith [h']
  have hstrict (lam : Nat.Partition n) (hlam : lam ∈ L)
      (hnot_top : lam ≠ Nat.Partition.indiscrete n)
      (hnot_second : lam ≠ secondPartition n hn) :
      2 / ((n : ℝ) - 1) < 1 - frobeniusEigenvalue n lam := by
    have hsecondMajor : majorizes n (secondPartition n hn) lam :=
      majorizes_second_of_not_top n hn lam hnot_top
    have hlt : frobeniusEigenvalue n lam <
        frobeniusEigenvalue n (secondPartition n hn) :=
      frobeniusEigenvalue_strict_of_majorizes n hn (secondPartition n hn) lam
        hsecondMajor (Ne.symm hnot_second)
    linarith [hgap]
  by_cases hsecond_mem : secondPartition n hn ∈ L
  · let L0 := L.erase (Nat.Partition.indiscrete n)
    let R := L0.erase (secondPartition n hn)
    have hsecond_mem_top : secondPartition n hn ∈ L0 := by
      apply Finset.mem_erase.mpr
      constructor
      · intro heq
        have hparts := congrArg (fun p : Nat.Partition n => p.parts) heq
        have hcard := congrArg Multiset.card hparts
        simp [secondPartition] at hcard
        have htopcard : (Nat.Partition.indiscrete n).parts.card = 1 := by
          simp [Nat.Partition.indiscrete_parts, show n ≠ 0 by omega]
        omega
      · exact hsecond_mem
    have hsplitWtop := Finset.sum_erase_add L
      (fun lam => (1 - frobeniusEigenvalue n lam) * E lam) htop_mem
    have hsplitWsecond := Finset.sum_erase_add L0
      (fun lam => (1 - frobeniusEigenvalue n lam) * E lam) hsecond_mem_top
    have hsplitEtop := Finset.sum_erase_add L E htop_mem
    have hsplitEsecond := Finset.sum_erase_add L0 E hsecond_mem_top
    have htopW :
        (1 - frobeniusEigenvalue n (Nat.Partition.indiscrete n)) *
            E (Nat.Partition.indiscrete n) = 0 := by
      rw [frobeniusEigenvalue_top n hn]
      ring
    have hsecondW :
        (1 - frobeniusEigenvalue n (secondPartition n hn)) *
            E (secondPartition n hn) =
          (2 / ((n : ℝ) - 1)) * E (secondPartition n hn) := by
      rw [hgap]
    have hsplitDiff :
        (∑ lam ∈ R, ((1 - frobeniusEigenvalue n lam) *
            E lam - (2 / ((n : ℝ) - 1)) * E lam)) = 0 := by
      have hRmass :
          (∑ lam ∈ R, E lam) =
            vol A - (vol A) ^ 2 - E (secondPartition n hn) := by
        have hRmass0 : (∑ lam ∈ R, E lam) =
            (∑ lam ∈ L0, E lam) - E (secondPartition n hn) := by
          linarith [hsplitEsecond]
        have hL0mass : (∑ lam ∈ L0, E lam) =
            (∑ lam ∈ L, E lam) - E (Nat.Partition.indiscrete n) := by
          linarith [hsplitEtop]
        rw [hRmass0, hL0mass, hsumEL, htopEL]
      have hRweight :
          (∑ lam ∈ R, (1 - frobeniusEigenvalue n lam) * E lam) =
            (2 / ((n : ℝ) - 1)) * (vol A - (vol A) ^ 2) -
              (2 / ((n : ℝ) - 1)) * E (secondPartition n hn) := by
        have hRweight0 : (∑ lam ∈ R,
              (1 - frobeniusEigenvalue n lam) * E lam) =
            (∑ lam ∈ L0, (1 - frobeniusEigenvalue n lam) * E lam) -
              (1 - frobeniusEigenvalue n (secondPartition n hn)) *
                E (secondPartition n hn) := by
          linarith [hsplitWsecond]
        have hL0weight : (∑ lam ∈ L0,
              (1 - frobeniusEigenvalue n lam) * E lam) =
            (∑ lam ∈ L, (1 - frobeniusEigenvalue n lam) * E lam) -
              (1 - frobeniusEigenvalue n (Nat.Partition.indiscrete n)) *
                E (Nat.Partition.indiscrete n) := by
          linarith [hsplitWtop]
        rw [hRweight0, hL0weight, hsumR_eq, htopW, hsecondW]
        ring
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hRweight, hRmass]
      ring
    have hdiff_nonneg : ∀ lam ∈ R,
        0 ≤ ((1 - frobeniusEigenvalue n lam) * E lam -
          (2 / ((n : ℝ) - 1)) * E lam) := by
      intro lam hlam
      have hmem0 := Finset.mem_erase.mp hlam
      have hmem1 := Finset.mem_erase.mp hmem0.2
      have hc := hstrict lam hmem1.2 hmem1.1 hmem0.1
      have he : 0 ≤ E lam := hE_nonneg lam
      nlinarith
    have hdiff_zero : ∀ lam ∈ R,
        ((1 - frobeniusEigenvalue n lam) * E lam -
          (2 / ((n : ℝ) - 1)) * E lam) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hsplitDiff
    have hEzero : ∀ lam ∈ R, E lam = 0 := by
      intro lam hlam
      have hmem0 := Finset.mem_erase.mp hlam
      have hmem1 := Finset.mem_erase.mp hmem0.2
      have hc := hstrict lam hmem1.2 hmem1.1 hmem0.1
      have hz := hdiff_zero lam hlam
      have he : 0 ≤ E lam := hE_nonneg lam
      nlinarith
    have hcompzero : ∀ lam ∈ R, ∀ u : Multislice n c κ, component lam u = 0 := by
      intro lam hlam
      have hEzero' := hEzero lam hlam
      have havg :
          Probability.avg (fun u : Multislice n c κ => (component lam u) ^ 2) = 0 := by
        simpa [E] using hEzero'
      exact avg_sq_zero_imp (fun u : Multislice n c κ => component lam u) havg
    have hsumComp :
        ∀ u : Multislice n c κ,
          (∑ lam ∈ L, component lam u) =
            component (Nat.Partition.indiscrete n) u +
              component (secondPartition n hn) u := by
      intro u
      have hsplitCompTop := Finset.sum_erase_add L
        (fun lam => component lam u) htop_mem
      have hsplitCompSecond := Finset.sum_erase_add L0
        (fun lam => component lam u) hsecond_mem_top
      have hzero : (∑ lam ∈ R, component lam u) = 0 := by
        apply Finset.sum_eq_zero
        intro lam hlam
        exact hcompzero lam hlam u
      linarith
    have heq :
        (fun u : Multislice n c κ => if u ∈ A then (1 : ℝ) else 0) =
          (fun u => component (Nat.Partition.indiscrete n) u +
            component (secondPartition n hn) u) := by
      funext u
      have hdecomp_u := hdecomp u
      exact hdecomp_u.trans (hsumComp u)
    rw [heq]
    exact hdegree
  · let R := L.erase (Nat.Partition.indiscrete n)
    have hsplitWtop := Finset.sum_erase_add L
      (fun lam => (1 - frobeniusEigenvalue n lam) * E lam) htop_mem
    have hsplitEtop := Finset.sum_erase_add L E htop_mem
    have htopW :
        (1 - frobeniusEigenvalue n (Nat.Partition.indiscrete n)) *
            E (Nat.Partition.indiscrete n) = 0 := by
      rw [frobeniusEigenvalue_top n hn]
      ring
    have hsplitDiff :
        (∑ lam ∈ R, ((1 - frobeniusEigenvalue n lam) *
            E lam - (2 / ((n : ℝ) - 1)) * E lam)) = 0 := by
      have hRmass :
          (∑ lam ∈ R, E lam) = vol A - (vol A) ^ 2 := by
        have hRmass0 : (∑ lam ∈ R, E lam) =
            (∑ lam ∈ L, E lam) - E (Nat.Partition.indiscrete n) := by
          linarith [hsplitEtop]
        rw [hRmass0, hsumEL, htopEL]
      have hRweight :
          (∑ lam ∈ R, (1 - frobeniusEigenvalue n lam) * E lam) =
            (2 / ((n : ℝ) - 1)) * (vol A - (vol A) ^ 2) := by
        have hRweight0 : (∑ lam ∈ R,
              (1 - frobeniusEigenvalue n lam) * E lam) =
            (∑ lam ∈ L, (1 - frobeniusEigenvalue n lam) * E lam) -
              (1 - frobeniusEigenvalue n (Nat.Partition.indiscrete n)) *
                E (Nat.Partition.indiscrete n) := by
          linarith [hsplitWtop]
        rw [hRweight0, hsumR_eq, htopW]
        ring
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hRweight, hRmass]
      ring
    have hdiff_nonneg : ∀ lam ∈ R,
        0 ≤ ((1 - frobeniusEigenvalue n lam) * E lam -
          (2 / ((n : ℝ) - 1)) * E lam) := by
      intro lam hlam
      have hmem := Finset.mem_erase.mp hlam
      have hsecond_not : lam ≠ secondPartition n hn := by
        intro heq
        apply hsecond_mem
        simpa [heq] using hmem.2
      have hc := hstrict lam hmem.2 hmem.1 hsecond_not
      have he : 0 ≤ E lam := hE_nonneg lam
      nlinarith
    have hdiff_zero : ∀ lam ∈ R,
        ((1 - frobeniusEigenvalue n lam) * E lam -
          (2 / ((n : ℝ) - 1)) * E lam) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hsplitDiff
    have hEzero : ∀ lam ∈ R, E lam = 0 := by
      intro lam hlam
      have hmem := Finset.mem_erase.mp hlam
      have hsecond_not : lam ≠ secondPartition n hn := by
        intro heq
        apply hsecond_mem
        simpa [heq] using hmem.2
      have hc := hstrict lam hmem.2 hmem.1 hsecond_not
      have hz := hdiff_zero lam hlam
      have he : 0 ≤ E lam := hE_nonneg lam
      nlinarith
    have hcompzero : ∀ lam ∈ R, ∀ u : Multislice n c κ, component lam u = 0 := by
      intro lam hlam
      have havg :
          Probability.avg (fun u : Multislice n c κ => (component lam u) ^ 2) = 0 := by
        simpa [E] using hEzero lam hlam
      exact avg_sq_zero_imp (fun u : Multislice n c κ => component lam u) havg
    have hsumComp :
        ∀ u : Multislice n c κ,
          (∑ lam ∈ L, component lam u) =
            component (Nat.Partition.indiscrete n) u := by
      intro u
      have hsplitCompTop := Finset.sum_erase_add L
        (fun lam => component lam u) htop_mem
      have hzero : (∑ lam ∈ R, component lam u) = 0 := by
        apply Finset.sum_eq_zero
        intro lam hlam
        exact hcompzero lam hlam u
      linarith
    have heq :
        (fun u : Multislice n c κ => if u ∈ A then (1 : ℝ) else 0) =
          (fun u => component (Nat.Partition.indiscrete n) u) := by
      funext u
      have hdecomp_u := hdecomp u
      exact hdecomp_u.trans (hsumComp u)
    have htopDegree :
        IsDegreeOne (fun u : Multislice n c κ =>
          component (Nat.Partition.indiscrete n) u) := by
      have hconst (u : Multislice n c κ) :
          component (Nat.Partition.indiscrete n) u = vol A := by
        calc
          component (Nat.Partition.indiscrete n) u = Probability.avg
              (fun v : Multislice n c κ => if v ∈ A then (1 : ℝ) else 0) :=
            htopEconst u
          _ = vol A := by simpa [vol] using Probability.avg_indicator_finset A
      rw [show (fun u : Multislice n c κ => component (Nat.Partition.indiscrete n) u) =
          (fun _ => vol A) by funext u; exact hconst u]
      exact isPolyDegreeOne_const _
    rw [heq]
    exact htopDegree

/-! ## Lemma 4.3 and Corollary 4.4 -/

/-- **Lemma 4.3, lower bound.** For positive weights and nonempty `A`,
`Φ(A) ≥ 2(1-vol(A))/(n-1)`.

The paper's `Φ(A) = Pr_{u~A,τ}[...]` is a probability conditioned on `u ~ A`, which presupposes
`A` nonempty; the Lean `expansion` uses the total `avgOn` convention (`0` on the empty index
set), under which the statement is false at `A = ∅` (`expansion ∅ = 0 < 2/(n-1)` for every
`n ≥ 2`). We add `A.Nonempty` explicitly, matching the paper's implicit convention. -/
theorem edge_isoperimetric_lower_bound (n c : ℕ) (κ : Fin c → ℕ) (hn : 2 ≤ n)
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i)
    (A : Finset (Multislice n c κ)) (hA : A.Nonempty) :
    2 * (1 - vol A) / ((n : ℝ) - 1) ≤ expansion A := by
  classical
  let : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  have hvolpos : 0 < vol A := by
    unfold vol
    have hcard : 0 < A.card := Finset.card_pos.mpr hA
    have hUcard : 0 < Fintype.card (Multislice n c κ) := Fintype.card_pos
    positivity
  have hvolne : vol A ≠ 0 := ne_of_gt hvolpos
  have hn1pos : 0 < (n : ℝ) - 1 := by
    have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    linarith
  have hn1ne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1pos
  obtain ⟨component, hformula, hsumE, htopE, hdegreeE, hdecompE, horthE, htopEconst⟩ :=
    expansion_eq_frobenius_components n c κ hn hsum hpos A hA
  obtain ⟨component', hdecomp', haction', horth', htop', hdegree'⟩ :=
    frobenius_transposition_average n c κ hsum hpos hn
      (fun u => if u ∈ A then (1 : ℝ) else 0)
  let L : Finset (Nat.Partition n) := Finset.univ.filter
    (fun lam => majorizes n lam (weightPartition κ hsum hpos))
  let E : Nat.Partition n → ℝ := fun lam =>
    Probability.avg (fun u => (component lam u) ^ 2)
  have hsumEL : (∑ lam ∈ L, E lam) = vol A := by
    simpa [L, E] using hsumE
  have htopEL : E (Nat.Partition.indiscrete n) = (vol A) ^ 2 := by
    simpa [E] using htopE
  have htop_mem : Nat.Partition.indiscrete n ∈ L := by
    apply Finset.mem_filter.mpr
    constructor
    · simp
    · exact majorizes_top n (by omega) (weightPartition κ hsum hpos)
  have hE_nonneg (lam : Nat.Partition n) : 0 ≤ E lam := by
    unfold E Probability.avg
    positivity
  have hgap :
      1 - frobeniusEigenvalue n (secondPartition n hn) =
        2 / ((n : ℝ) - 1) := by
    rw [frobeniusEigenvalue_second n hn]
    field_simp [hn1ne]
    ring
  have hcoef (lam : Nat.Partition n) (hnot_top :
      lam ≠ Nat.Partition.indiscrete n) (hlam : lam ∈ L) :
      2 / ((n : ℝ) - 1) ≤ 1 - frobeniusEigenvalue n lam := by
    have hmajorW : majorizes n lam (weightPartition κ hsum hpos) := by
      simpa [L] using hlam
    by_cases hsecond : lam = secondPartition n hn
    · subst lam
      exact le_of_eq hgap.symm
    have hsecondMajor : majorizes n (secondPartition n hn) lam :=
      majorizes_second_of_not_top n hn lam hnot_top
    have hlt : frobeniusEigenvalue n lam <
        frobeniusEigenvalue n (secondPartition n hn) :=
      frobeniusEigenvalue_strict_of_majorizes n hn (secondPartition n hn) lam
        hsecondMajor (Ne.symm hsecond)
    linarith [hgap]
  have hrest :
      (∑ lam ∈ L.erase (Nat.Partition.indiscrete n), E lam) =
        vol A - (vol A) ^ 2 := by
    have hsplit := Finset.sum_erase_add L E htop_mem
    rw [hsumEL, htopEL] at hsplit
    linarith
  have htopterm :
      (1 - frobeniusEigenvalue n (Nat.Partition.indiscrete n)) *
        E (Nat.Partition.indiscrete n) = 0 := by
    rw [frobeniusEigenvalue_top n hn]
    ring
  have hsumR :
      (∑ lam ∈ L.erase (Nat.Partition.indiscrete n),
        (1 - frobeniusEigenvalue n lam) * E lam) =
        ∑ lam ∈ L, (1 - frobeniusEigenvalue n lam) * E lam := by
    have hsplit := Finset.sum_erase_add L
      (fun lam => (1 - frobeniusEigenvalue n lam) * E lam) htop_mem
    rw [htopterm] at hsplit
    linarith
  have hsumLower :
      (2 / ((n : ℝ) - 1)) * (vol A - (vol A) ^ 2) ≤
        ∑ lam ∈ L, (1 - frobeniusEigenvalue n lam) * E lam := by
    rw [← hrest, ← hsumR]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro lam hlam
    have hmem := Finset.mem_erase.mp hlam
    have hc := hcoef lam hmem.1 hmem.2
    exact mul_le_mul_of_nonneg_right hc (hE_nonneg lam)
  have hleft :
      2 * (1 - vol A) / ((n : ℝ) - 1) =
        (1 / vol A) *
          ((2 / ((n : ℝ) - 1)) * (vol A - (vol A) ^ 2)) := by
    field_simp [hvolne, hn1ne]
  rw [hformula, hleft]
  exact mul_le_mul_of_nonneg_left hsumLower (by positivity)

/-- **Lemma 4.3, tightness forces a dictator.** If every colour class has size at
least `2` and the lower bound is tight, `A` is a dictator family. -/
theorem edge_isoperimetric_tight_forces_dictator (n c : ℕ) (κ : Fin c → ℕ) (hn : 2 ≤ n)
    (hsum : ∑ i : Fin c, κ i = n) (hκ : ∀ i, 2 ≤ κ i)
    (A : Finset (Multislice n c κ)) (hA : A.Nonempty)
    (htight : expansion A = 2 * (1 - vol A) / ((n : ℝ) - 1)) :
    ∃ (j : Fin n) (S : Finset (Fin c)), A = dictatorSet j S := by
  have hdegree := tight_expansion_indicator_isDegreeOne n c κ hn hsum hκ A hA htight
  have hbool : IsBooleanFun (fun u : Multislice n c κ =>
      if u ∈ A then (1 : ℝ) else 0) := by
    intro u
    by_cases hu : u ∈ A <;> simp [hu]
  have hcpos : 0 < c := by
    by_contra hc
    have hc0 : c = 0 := Nat.eq_zero_of_not_pos hc
    subst c
    simp at hsum
    omega
  obtain ⟨j, S, hpoint⟩ := boolean_degree_one_fkn_dictator hcpos hsum hκ
    (fun u : Multislice n c κ => if u ∈ A then (1 : ℝ) else 0) hdegree hbool
  refine ⟨j, S, ?_⟩
  apply Finset.ext
  intro u
  simp only [dictatorSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hu : u ∈ A
  · have hSmem : u.val j ∈ S := by
      by_contra hS
      have hp := hpoint u
      simp [hu, hS] at hp
    exact iff_of_true hu hSmem
  · have hSnot : u.val j ∉ S := by
      intro hS
      have hp := hpoint u
      simp [hu, hS] at hp
    exact iff_of_false hu hSnot

set_option maxHeartbeats 1000000
/-- **Corollary 4.4.** For `α > 0`, a family `A` of volume `α` attains the bound of Lemma 4.3
exactly when `A = A_{j,S}` for some coordinate `j` and some set of colours `S` with
`αn = ∑_{i∈S} κ_i`. The converse direction (tightness forces `A = A_{j,S}`) assumes that every
colour class has size at least `2`, which the printed corollary omits (`ERRATA.md` E218). The
lower bound on `α` excludes the empty family, whose expansion is zero by the `avgOn` empty-set
convention. The classification also holds at `α = 1`, where both sides characterize the full
multislice. -/
theorem edge_isoperimetric_tight_iff_dictator (n c : ℕ) (κ : Fin c → ℕ) (hn : 2 ≤ n)
    (hκ : ∀ i, 2 ≤ κ i) (A : Finset (Multislice n c κ)) (α : ℝ) (hα : vol A = α)
    (hα0 : 0 < α) :
    expansion A = 2 * (1 - α) / ((n : ℝ) - 1) ↔
      ∃ (j : Fin n) (S : Finset (Fin c)), (α * (n : ℝ) = ∑ i ∈ S, (κ i : ℝ)) ∧
        A = dictatorSet j S := by
  constructor
  · intro htight
    have hA : A.Nonempty := by
      by_contra hA
      have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      rw [hA0] at hα
      simp [vol] at hα
      linarith
    have hsum : ∑ i : Fin c, κ i = n := by
      obtain ⟨u, hu⟩ := hA
      exact sum_multislice_weights_eq_n (u := u)
    have htight' : expansion A = 2 * (1 - vol A) / ((n : ℝ) - 1) := by
      simpa [hα] using htight
    obtain ⟨j, S, hEq⟩ :=
      edge_isoperimetric_tight_forces_dictator n c κ hn hsum hκ A hA htight'
    refine ⟨j, S, ?_, hEq⟩
    have hvolD : vol (dictatorSet (κ := κ) j S) = α := by
      rw [← hEq]
      exact hα
    have hvolFormula :
        vol (dictatorSet (κ := κ) j S) =
          (∑ i ∈ S, (κ i : ℝ)) / (n : ℝ) :=
      vol_dictatorSet (κ := κ) j S hsum
    have hmass' : (∑ i ∈ S, (κ i : ℝ)) / (n : ℝ) = α := by
      calc
        _ = vol (dictatorSet (κ := κ) j S) := hvolFormula.symm
        _ = α := hvolD
    have hnR : (n : ℝ) ≠ 0 := by positivity
    field_simp [hnR] at hmass'
    nlinarith [hmass']
  · rintro ⟨j, S, hmass, hEq⟩
    have hA : A.Nonempty := by
      by_contra hA
      have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      rw [hA0] at hα
      simp [vol] at hα
      linarith
    have hsum : ∑ i : Fin c, κ i = n := by
      obtain ⟨u, hu⟩ := hA
      exact sum_multislice_weights_eq_n (u := u)
    have hdictA : (dictatorSet (κ := κ) j S).Nonempty := by
      rw [← hEq]
      exact hA
    have hvolA : vol (dictatorSet (κ := κ) j S) = α := by
      rw [← hEq]
      exact hα
    rw [hEq, expansion_dictatorSet (κ := κ) j S hsum hn hdictA]
    rw [hvolA]

end Slice.FKN
