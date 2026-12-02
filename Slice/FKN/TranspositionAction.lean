import Slice.FKN.MainTheorems
import Grassmann.DegreeOne.Multislice
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.GetD
import Probability.Average.OnFinset
import Slice.FKN.DictatorExpansion
import Slice.FKN.FrobeniusEigenvalue

/-!
# Multislice transposition averages and the degree-one action
-/

noncomputable section

open scoped BigOperators
open Finset
open scoped Classical

namespace Slice.FKN
open Probability

variable {n c : ℕ} {κ : Fin c → ℕ}

variable {n c : ℕ} {κ : Fin c → ℕ}

/-- The weight partition `weightPartition κ`, under a name used for the sorted row layout. -/
def sortedWeight (κ : Fin c → ℕ) (hsum : ∑ i : Fin c, κ i = n)
    (hpos : ∀ i, 0 < κ i) : Nat.Partition n :=
  weightPartition κ hsum hpos

/-- A permutation of the colours listing them in decreasing order of weight. -/
def weightSort (κ : Fin c → ℕ) : Equiv.Perm (Fin c) :=
  Tuple.sort (α := OrderDual ℕ) κ

lemma weightSort_antitone (κ : Fin c → ℕ) :
    Antitone (κ ∘ weightSort κ) := by
  exact Tuple.monotone_sort (α := OrderDual ℕ) κ

lemma weightSort_multiset (κ : Fin c → ℕ) :
    ((List.ofFn (κ ∘ weightSort κ) : List ℕ) : Multiset ℕ) =
      (Finset.univ : Finset (Fin c)).val.map κ := by
  have hp := Equiv.Perm.ofFn_comp_perm (weightSort κ) κ
  have hcoe :
      ((List.ofFn (κ ∘ weightSort κ) : List ℕ) : Multiset ℕ) =
        (List.ofFn κ : List ℕ) := Multiset.coe_eq_coe.mpr hp
  simpa [weightSort, List.ofFn_eq_map] using hcoe

section ActionBridge

variable (κ : Fin c → ℕ) (hsum : ∑ i : Fin c, κ i = n)
  (hpos : ∀ i, 0 < κ i)

local instance multisliceMulAction : MulAction (Equiv.Perm (Fin n)) (Multislice n c κ) where
  smul σ u := permAction σ⁻¹ u
  one_smul u := by
    change permAction (1 : Equiv.Perm (Fin n))⁻¹ u = u
    simp
  mul_smul σ τ u := by
    change permAction (σ * τ)⁻¹ u =
      permAction σ⁻¹ (permAction τ⁻¹ u)
    rw [show (σ * τ)⁻¹ = τ⁻¹ * σ⁻¹ by simp]
    rw [permAction_mul]

lemma smul_eq_permAction_inv (σ : Equiv.Perm (Fin n)) (u : Multislice n c κ) :
    σ • u = permAction σ⁻¹ u := rfl

lemma quotientCast_mk {G : Type} [Group G] {H K : Subgroup G} (h : H = K) (τ : G) :
    (Equiv.cast (congrArg (fun S : Subgroup G => G ⧸ S) h)).symm
        (QuotientGroup.mk τ : G ⧸ K) =
      (QuotientGroup.mk τ : G ⧸ H) := by
  cases h
  rfl

/-- Precomposition with `e.symm`, as a `ℂ`-linear equivalence between function spaces. -/
def funCongrLinearEquiv {α β : Type} (e : α ≃ β) :
    (α → ℂ) ≃ₗ[ℂ] (β → ℂ) :=
  { toFun := fun f => f ∘ e.symm
    invFun := fun g => g ∘ e
    left_inv := by
      intro f
      funext x
      simp
    right_inv := by
      intro g
      funext x
      simp
    map_add' := by
      intro f g
      funext x
      simp [Function.comp_apply]
    map_smul' := by
      intro a f
      funext x
      simp [Function.comp_apply] }

/-- The action of `g ∈ S_n` on complex-valued functions on the multislice:
`f ↦ (u ↦ f(g⁻¹ • u))`. -/
def functionAction (g : Equiv.Perm (Fin n)) :
    (Multislice n c κ → ℂ) →ₗ[ℂ] (Multislice n c κ → ℂ) :=
  { toFun := fun f u => f (g⁻¹ • u)
    map_add' := by
      intro f h
      rfl
    map_smul' := by
      intro a f
      rfl }

lemma youngDiagram_content_rows (w : List ℕ) :
    (∑ p ∈ YoungDiagram.cellsOfRowLens w,
        ((p.2 : ℤ) - (p.1 : ℤ))) =
      ∑ i ∈ Finset.range w.length, ∑ j ∈ Finset.range (w.getD i 0),
        ((j : ℤ) - (i : ℤ)) := by
  let rows : Finset ℕ := Finset.range w.length
  let rowSet : ℕ → Finset (ℕ × ℕ) :=
    fun i => ({i} : Finset ℕ) ×ˢ Finset.range (w.getD i 0)
  have hdis : (↑rows : Set ℕ).PairwiseDisjoint rowSet := by
    intro i hi j hj hij
    change Disjoint (rowSet i) (rowSet j)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hpi' := (Finset.mem_product.mp hpi).1
    have hpj' := (Finset.mem_product.mp hpj).1
    simp only [Finset.mem_singleton] at hpi' hpj'
    exact hij (hpi'.symm.trans hpj')
  have hbi : rows.biUnion rowSet = YoungDiagram.cellsOfRowLens w := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
      have hpi' := Finset.mem_product.mp (show p ∈ rowSet i from hpi)
      have hfirst : p.1 = i := Finset.mem_singleton.mp hpi'.1
      subst i
      rw [YoungDiagram.mem_cellsOfRowLens]
      have hi' : p.1 < w.length := Finset.mem_range.mp hi
      have hget : w.getD p.1 0 = w[p.1] := List.getD_eq_getElem w 0 hi'
      have h2 := hpi'.2
      rw [hget] at h2
      exact ⟨hi', Finset.mem_range.mp h2⟩
    · intro hp
      rw [YoungDiagram.mem_cellsOfRowLens] at hp
      obtain ⟨hi, hj⟩ := hp
      apply Finset.mem_biUnion.mpr
      have hi' : p.1 ∈ rows := Finset.mem_range.mpr hi
      refine ⟨p.1, hi', ?_⟩
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_singleton.mpr rfl, ?_⟩
      have hget : w.getD p.1 0 = w[p.1] := List.getD_eq_getElem w 0 hi
      rw [hget]
      exact Finset.mem_range.mpr hj
  rw [← hbi, Finset.sum_biUnion hdis]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_product]
  simp only [Finset.sum_singleton]

lemma twice_row_content (i k : ℕ) :
  2 * (∑ j ∈ Finset.range k, ((j : ℤ) - (i : ℤ))) =
      (k : ℤ) ^ 2 - (2 * (i : ℤ) + 1) * (k : ℤ) := by
  cases k with
  | zero => simp
  | succ k =>
    have hsum : ∀ m : ℕ, 2 * (∑ j ∈ Finset.range m, (j : ℤ)) =
        (m : ℤ) * ((m : ℤ) - 1) := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        rw [Finset.sum_range_succ]
        push_cast
        nlinarith
    have hsum' := hsum (k + 1)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast
    rw [mul_sub, hsum']
    simp only [Nat.cast_add, Nat.cast_one]
    ring

lemma transposeCoords_comm (a b : Fin n) (u : Multislice n c κ) :
    transposeCoords a b u = transposeCoords b a u := by
  apply Subtype.ext
  funext j
  simp [transposeCoords, permAction, Equiv.swap_comm]

lemma ordered_transposition_sum_eq_two_unordered
    (g : Multislice n c κ → ℝ) (u : Multislice n c κ) :
    (∑ p ∈ Finset.univ.filter
        (fun p : Fin n × Fin n => p.1 ≠ p.2),
      g (transposeCoords p.1 p.2 u)) =
      2 * (∑ p ∈ Finset.univ.filter
        (fun p : Fin n × Fin n => p.1 < p.2),
      g (transposeCoords p.1 p.2 u)) := by
  let offSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  let ltSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  let gtSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 > p.2)
  have hoff : offSet = ltSet ∪ gtSet := by
    ext p
    simp [offSet, ltSet, gtSet]
  have hdis : Disjoint ltSet gtSet := by
    rw [Finset.disjoint_left]
    intro p hlt hgt
    simp only [ltSet, gtSet, Finset.mem_filter, Finset.mem_univ, true_and] at hlt hgt
    omega
  have hgt :
      (∑ p ∈ gtSet, g (transposeCoords p.1 p.2 u)) =
        ∑ p ∈ ltSet, g (transposeCoords p.1 p.2 u) := by
    apply Finset.sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1))
    · intro p hp
      simp only [gtSet, ltSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p hp
      simp only [ltSet, gtSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p hp
      simp
    · intro p hp
      simp
    · intro p hp
      rw [transposeCoords_comm]
  change (∑ p ∈ offSet, g (transposeCoords p.1 p.2 u)) =
    2 * (∑ p ∈ ltSet, g (transposeCoords p.1 p.2 u))
  rw [hoff]
  rw [Finset.sum_union hdis, hgt]
  ring

lemma transpositionAverage_selfAdjoint (hn : 2 ≤ n)
    (f g : Multislice n c κ → ℝ) :
    Probability.avg (fun u => f u * transpositionAverage g u) =
      Probability.avg (fun u => transpositionAverage f u * g u) := by
  let pSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  have hcard : pSet.card = n * (n - 1) := by
    simpa [pSet] using orderedDistinctPairs_card n
  have hne : pSet.card ≠ 0 := by
    rw [hcard]
    exact Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
  unfold Probability.avg
  unfold transpositionAverage
  dsimp [pSet] at hne ⊢
  simp_rw [avgOn_eq_sum_div hne]
  have hpoint (u : Multislice n c κ) :
      f u * ((∑ p ∈ pSet, g (transposeCoords p.1 p.2 u)) /
        (pSet.card : ℝ)) =
      (∑ p ∈ pSet, f u * g (transposeCoords p.1 p.2 u)) /
        (pSet.card : ℝ) := by
    calc
      _ = (f u * (∑ p ∈ pSet, g (transposeCoords p.1 p.2 u))) /
          (pSet.card : ℝ) := by ring
      _ = (∑ p ∈ pSet, f u * g (transposeCoords p.1 p.2 u)) /
          (pSet.card : ℝ) := by rw [Finset.mul_sum]
  have hsumPoint :
      (∑ u : Multislice n c κ,
        f u * ((∑ p ∈ pSet, g (transposeCoords p.1 p.2 u)) /
          (pSet.card : ℝ))) =
      (∑ u : Multislice n c κ,
        (∑ p ∈ pSet, f u * g (transposeCoords p.1 p.2 u)) /
          (pSet.card : ℝ)) := by
    apply Finset.sum_congr rfl
    intro u hu
    exact hpoint u
  rw [hsumPoint]
  rw [← Finset.sum_div]
  rw [Finset.sum_comm]
  have hright :
      (∑ x : Multislice n c κ,
        (∑ p ∈ pSet, f (transposeCoords p.1 p.2 x)) /
          (pSet.card : ℝ) * g x) =
      (∑ p ∈ pSet, ∑ x : Multislice n c κ,
        f (transposeCoords p.1 p.2 x) * g x) /
        (pSet.card : ℝ) := by
    calc
      _ = (∑ x : Multislice n c κ,
          ((∑ p ∈ pSet, f (transposeCoords p.1 p.2 x)) * g x) /
            (pSet.card : ℝ)) := by
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = ((∑ x : Multislice n c κ,
          (∑ p ∈ pSet, f (transposeCoords p.1 p.2 x)) * g x) /
            (pSet.card : ℝ)) := by rw [Finset.sum_div]
      _ = (∑ p ∈ pSet, ∑ x : Multislice n c κ,
          f (transposeCoords p.1 p.2 x) * g x) /
            (pSet.card : ℝ) := by
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
  rw [hright]
  apply congrArg (fun z : ℝ => z / (Fintype.card (Multislice n c κ) : ℝ))
  apply congrArg (fun z : ℝ => z / (pSet.card : ℝ))
  apply Finset.sum_congr rfl
  intro p hp
  have hsum := (transposeCoordsEquiv (κ := κ) p.1 p.2).sum_comp
    (fun v : Multislice n c κ => f v * g (transposeCoords p.1 p.2 v))
  simpa [transposeCoordsEquiv, transposeCoords_transposeCoords, mul_comm] using hsum.symm

section DegreeOneAction

lemma coordIndicator_transpose_cases (j : Fin n) (i : Fin c)
    (p : Fin n × Fin n) (u : Multislice n c κ) :
    coordIndicator j i (transposeCoords p.1 p.2 u) =
      if p.1 = j then coordIndicator p.2 i u
      else if p.2 = j then coordIndicator p.1 i u
      else coordIndicator j i u := by
  by_cases h1 : p.1 = j
  · subst j
    by_cases h2 : p.2 = p.1
    · simp [transposeCoords, permAction, coordIndicator, h2]
    · simp [transposeCoords, permAction, coordIndicator]
  · by_cases h2 : p.2 = j
    · subst j
      simp [transposeCoords, permAction, coordIndicator, h1]
    · have hswap : Equiv.swap p.1 p.2 j = j :=
        Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2)
      simp [transposeCoords, permAction, coordIndicator, hswap, h1, h2]

lemma sum_transpose_coordIndicator (hn : 2 ≤ n) (j : Fin n) (i : Fin c)
    (u : Multislice n c κ) :
    (∑ p ∈ Finset.univ.filter
        (fun p : Fin n × Fin n => p.1 ≠ p.2),
      coordIndicator j i (transposeCoords p.1 p.2 u)) =
      ((n : ℝ) * ((n : ℝ) - 3)) * coordIndicator j i u +
        2 * (κ i : ℝ) := by
  let pSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  let A : Finset (Fin n × Fin n) := pSet.filter (fun p => p.1 = j)
  let B : Finset (Fin n × Fin n) :=
    pSet.filter (fun p => p.1 ≠ j ∧ p.2 = j)
  let C : Finset (Fin n × Fin n) :=
    pSet.filter (fun p => p.1 ≠ j ∧ p.2 ≠ j)
  have hA_sub : A ⊆ pSet := by intro p hp; exact (Finset.mem_filter.mp hp).1
  have hB_sub : B ⊆ pSet := by intro p hp; exact (Finset.mem_filter.mp hp).1
  have hC_sub : C ⊆ pSet := by intro p hp; exact (Finset.mem_filter.mp hp).1
  have hABdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have hA := (Finset.mem_filter.mp hpA).2
    have hB := (Finset.mem_filter.mp hpB).2.1
    exact hB hA
  have hACdis : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro p hpA hpC
    exact (Finset.mem_filter.mp hpC).2.1 (Finset.mem_filter.mp hpA).2
  have hBCdis : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro p hpB hpC
    exact (Finset.mem_filter.mp hpC).2.2 (Finset.mem_filter.mp hpB).2.2
  have hp_partition : pSet = A ∪ B ∪ C := by
    ext p
    simp only [A, B, C, Finset.mem_filter, Finset.mem_union]
    by_cases h1 : p.1 = j
    · simp [h1]
    · by_cases h2 : p.2 = j
      · simp [h1, h2]
      · simp [h1, h2]
  have hA_sum :
      (∑ p ∈ A, coordIndicator p.2 i u) =
        ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j, coordIndicator k i u := by
    apply Finset.sum_bij (fun p _ => p.2)
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp)
      have hne : p.2 ≠ j := by
        intro h
        have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp'.1).2
        exact hpne (hp'.2.trans h.symm)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    · intro p hp q hq heq
      apply Prod.ext
      · exact ((Finset.mem_filter.mp hp).2).trans ((Finset.mem_filter.mp hq).2).symm
      · exact heq
    · intro k hk
      have hk' := Finset.mem_erase.mp hk
      refine ⟨(j, k), ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_, rfl⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, Ne.symm hk'.1⟩
    · intro p hp
      rfl
  have hB_sum :
      (∑ p ∈ B, coordIndicator p.1 i u) =
        ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j, coordIndicator k i u := by
    apply Finset.sum_bij (fun p _ => p.1)
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact Finset.mem_erase.mpr ⟨hp'.1, Finset.mem_univ _⟩
    · intro p hp q hq heq
      apply Prod.ext
      · exact heq
      · exact (Finset.mem_filter.mp hp).2.2 ▸ (Finset.mem_filter.mp hq).2.2 ▸ rfl
    · intro k hk
      have hk' := Finset.mem_erase.mp hk
      refine ⟨(k, j), ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_, ⟨hk'.1, rfl⟩⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hk'.1⟩
    · intro p hp
      rfl
  have hA_card' : A.card = ((Finset.univ : Finset (Fin n)).erase j).card := by
    apply Finset.card_bij (s := A)
      (t := (Finset.univ : Finset (Fin n)).erase j) (fun p _ => p.2)
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp'.1).2
      have hne : p.2 ≠ j := fun h => hpne (hp'.2.trans h.symm)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    · intro p hp q hq heq
      apply Prod.ext
      · exact ((Finset.mem_filter.mp hp).2).trans ((Finset.mem_filter.mp hq).2).symm
      · exact heq
    · intro k hk
      have hk' := Finset.mem_erase.mp hk
      refine ⟨(j, k), ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_, rfl⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, Ne.symm hk'.1⟩
  have hA_card : A.card = n - 1 := by
    simpa using hA_card'
  have hB_card' : B.card = ((Finset.univ : Finset (Fin n)).erase j).card := by
    apply Finset.card_bij (s := B)
      (t := (Finset.univ : Finset (Fin n)).erase j) (fun p _ => p.1)
    · intro p hp
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2.1, Finset.mem_univ _⟩
    · intro p hp q hq heq
      apply Prod.ext
      · exact heq
      · exact ((Finset.mem_filter.mp hp).2.2).trans ((Finset.mem_filter.mp hq).2.2).symm
    · intro k hk
      have hk' := Finset.mem_erase.mp hk
      refine ⟨(k, j), ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_, ⟨hk'.1, rfl⟩⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hk'.1⟩
  have hB_card : B.card = n - 1 := by
    simpa using hB_card'
  have hC_card : C.card = (n - 1) * (n - 2) := by
    have hABC : A ∪ B ∪ C = pSet := hp_partition.symm
    have hCsum : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
      have hOuter : Disjoint (A ∪ B) C :=
        Finset.disjoint_union_left.mpr ⟨hACdis, hBCdis⟩
      rw [Finset.card_union_of_disjoint hOuter]
      rw [Finset.card_union_of_disjoint hABdis]
    have hpCard : pSet.card = n * (n - 1) := by
      simpa [pSet] using orderedDistinctPairs_card n
    have hOuter : Disjoint (A ∪ B) C :=
      Finset.disjoint_union_left.mpr ⟨hACdis, hBCdis⟩
    have hEq : pSet.card = A.card + B.card + C.card := by
      rw [← hABC]
      rw [Finset.card_union_of_disjoint hOuter,
        Finset.card_union_of_disjoint hABdis]
    rw [hA_card, hB_card] at hEq
    rw [hpCard] at hEq
    have hn2 : n - 2 + 2 = n := by omega
    have hpoly : n * (n - 1) = (n - 1) + (n - 1) + (n - 1) * (n - 2) := by
      calc
        n * (n - 1) = (n - 1) * n := by ring
        _ = (n - 1) * ((n - 2) + 2) := by rw [hn2]
        _ = (n - 1) * (n - 2) + (n - 1) * 2 := by rw [mul_add]
        _ = (n - 1) + (n - 1) + (n - 1) * (n - 2) := by ring
    rw [hpoly] at hEq
    omega
  have hsum_const :
      (∑ p ∈ C, coordIndicator j i u) =
        (C.card : ℝ) * coordIndicator j i u := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_split :
      (∑ p ∈ pSet,
        coordIndicator j i (transposeCoords p.1 p.2 u)) =
      (∑ p ∈ A, coordIndicator p.2 i u) +
        (∑ p ∈ B, coordIndicator p.1 i u) +
        (∑ p ∈ C, coordIndicator j i u) := by
    have hOuter : Disjoint (A ∪ B) C :=
      Finset.disjoint_union_left.mpr ⟨hACdis, hBCdis⟩
    rw [hp_partition, Finset.sum_union hOuter,
      Finset.sum_union hABdis]
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro p hp
        rw [coordIndicator_transpose_cases (κ := κ) (j := j) (i := i)
          (p := p) (u := u)]
        have hpA := (Finset.mem_filter.mp hp).2
        simp [hpA]
      · apply Finset.sum_congr rfl
        intro p hp
        rw [coordIndicator_transpose_cases (κ := κ) (j := j) (i := i)
          (p := p) (u := u)]
        have hpB := (Finset.mem_filter.mp hp).2
        simp [hpB.1, hpB.2]
    · apply Finset.sum_congr rfl
      intro p hp
      rw [coordIndicator_transpose_cases (κ := κ) (j := j) (i := i)
        (p := p) (u := u)]
      have hpC := (Finset.mem_filter.mp hp).2
      simp [hpC.1, hpC.2]
  rw [show (∑ p ∈ Finset.univ.filter
      (fun p : Fin n × Fin n => p.1 ≠ p.2),
      coordIndicator j i (transposeCoords p.1 p.2 u)) =
      ∑ p ∈ pSet, coordIndicator j i (transposeCoords p.1 p.2 u) by rfl]
  have hsum_erase :
      (∑ k ∈ (Finset.univ : Finset (Fin n)).erase j, coordIndicator k i u) =
        (κ i : ℝ) - coordIndicator j i u := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
      (fun k => coordIndicator k i u) (Finset.mem_univ j)
    rw [sum_coordIndicator_coord] at h
    linarith
  rw [hsum_split, hA_sum, hB_sum, hsum_const, hC_card, hsum_erase]
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

lemma transpositionAverage_coordIndicator (hn : 2 ≤ n) (j : Fin n) (i : Fin c) :
    transpositionAverage (coordIndicator (κ := κ) j i) =
      (fun u => ((n : ℝ) - 3) / ((n : ℝ) - 1) * coordIndicator j i u +
        (2 * (κ i : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))) := by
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
      (fun p => coordIndicator j i (transposeCoords p.1 p.2 u)) =
      (∑ p ∈ pSet, coordIndicator j i (transposeCoords p.1 p.2 u)) /
        (pSet.card : ℝ) by rw [avgOn_eq_sum_div hne]]
  have hsum := sum_transpose_coordIndicator (κ := κ) (hn := hn) (j := j) (i := i) (u := u)
  rw [show (∑ p ∈ pSet,
      coordIndicator j i (transposeCoords p.1 p.2 u)) =
      ((n : ℝ) * ((n : ℝ) - 3)) * coordIndicator j i u +
        2 * (κ i : ℝ) by simpa [pSet] using hsum]
  rw [hcard]
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1R : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    linarith
  field_simp [hnR, hn1R]
  ring

lemma transpositionAverage_add (hn : 2 ≤ n)
    (f g : Multislice n c κ → ℝ) :
    transpositionAverage (fun u => f u + g u) =
      (fun u => transpositionAverage f u + transpositionAverage g u) := by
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
      (fun p => f (transposeCoords p.1 p.2 u) + g (transposeCoords p.1 p.2 u)) =
      (∑ p ∈ pSet, (f (transposeCoords p.1 p.2 u) +
        g (transposeCoords p.1 p.2 u))) / (pSet.card : ℝ) by
        rw [avgOn_eq_sum_div hne]]
  rw [show Probability.avgOn pSet (fun p => f (transposeCoords p.1 p.2 u)) =
      (∑ p ∈ pSet, f (transposeCoords p.1 p.2 u)) / (pSet.card : ℝ) by
        rw [avgOn_eq_sum_div hne]]
  rw [show Probability.avgOn pSet (fun p => g (transposeCoords p.1 p.2 u)) =
      (∑ p ∈ pSet, g (transposeCoords p.1 p.2 u)) / (pSet.card : ℝ) by
        rw [avgOn_eq_sum_div hne]]
  rw [Finset.sum_add_distrib]
  ring

lemma transpositionAverage_smul (hn : 2 ≤ n) (r : ℝ)
    (f : Multislice n c κ → ℝ) :
    transpositionAverage (fun u => r * f u) =
      (fun u => r * transpositionAverage f u) := by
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
      (fun p => r * f (transposeCoords p.1 p.2 u)) =
      (∑ p ∈ pSet, r * f (transposeCoords p.1 p.2 u)) /
        (pSet.card : ℝ) by rw [avgOn_eq_sum_div hne]]
  rw [show Probability.avgOn pSet (fun p => f (transposeCoords p.1 p.2 u)) =
      (∑ p ∈ pSet, f (transposeCoords p.1 p.2 u)) / (pSet.card : ℝ) by
        rw [avgOn_eq_sum_div hne]]
  rw [← Finset.mul_sum]
  ring

lemma transpositionAverage_const (hn : 2 ≤ n) (r : ℝ) :
    transpositionAverage (fun _ : Multislice n c κ => r) =
      (fun _ => r) := by
  have h := transpositionAverage_smul (κ := κ) hn r
    (fun _ : Multislice n c κ => (1 : ℝ))
  have hOne : transpositionAverage (fun _ : Multislice n c κ => (1 : ℝ)) =
      (fun _ => (1 : ℝ)) := by
    let pSet : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
    have hcard : pSet.card = n * (n - 1) := by
      simpa [pSet] using orderedDistinctPairs_card n
    have hne : pSet.card ≠ 0 := by
      rw [hcard]
      exact Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
    unfold transpositionAverage
    funext u
    rw [show Probability.avgOn pSet (fun _ => (1 : ℝ)) =
        (∑ _p ∈ pSet, (1 : ℝ)) / (pSet.card : ℝ) by
          rw [avgOn_eq_sum_div hne]]
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [hOne] at h
  simpa using h

lemma transpositionAverage_sum {α : Type*} (hn : 2 ≤ n)
    (s : Finset α) (g : α → Multislice n c κ → ℝ) :
    transpositionAverage (fun u => ∑ a ∈ s, g a u) =
      (fun u => ∑ a ∈ s, transpositionAverage (g a) u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hzero := transpositionAverage_smul (κ := κ) hn (0 : ℝ)
        (fun _ : Multislice n c κ => (1 : ℝ))
      simpa using hzero
  | @insert a s ha ih =>
      have hfun : (fun u => ∑ b ∈ insert a s, g b u) =
          (fun u => g a u + ∑ b ∈ s, g b u) := by
        funext u
        rw [Finset.sum_insert ha]
      rw [hfun, transpositionAverage_add (κ := κ) hn, ih]
      funext u
      rw [Finset.sum_insert ha]

lemma transpositionAverage_coordIndicator_isDegreeOne (hn : 2 ≤ n)
    (j : Fin n) (i : Fin c) :
    IsDegreeOne (transpositionAverage (coordIndicator (κ := κ) j i)) := by
  rw [transpositionAverage_coordIndicator (κ := κ) hn j i]
  change IsPolyDegreeOne _
  simpa [add_comm] using
    ((isPolyDegreeOne_coordIndicator (κ := κ) j i).smul _).add
      (isPolyDegreeOne_const _)

lemma transpositionAverage_isDegreeOne (hn : 2 ≤ n)
    {f : Multislice n c κ → ℝ} (hf : IsDegreeOne f) :
    IsDegreeOne (transpositionAverage f) := by
  obtain ⟨c0, a, hfa⟩ := hf
  have hcoord : ∀ p : Fin n × Fin c,
      IsDegreeOne (transpositionAverage
        (fun u : Multislice n c κ =>
          a p.1 p.2 * coordIndicator (κ := κ) p.1 p.2 u)) := by
    intro p
    rw [transpositionAverage_smul (κ := κ) hn]
    exact (transpositionAverage_coordIndicator_isDegreeOne (κ := κ) hn p.1 p.2).smul _
  have hsum : IsDegreeOne (fun u => ∑ p : Fin n × Fin c,
      transpositionAverage (fun v : Multislice n c κ =>
        a p.1 p.2 * coordIndicator (κ := κ) p.1 p.2 v) u) := by
    change IsPolyDegreeOne _
    have h := isPolyDegreeOne_sum (Finset.univ : Finset (Fin n × Fin c))
      (fun p => (1 : ℝ))
      (fun p u => transpositionAverage
        (fun v : Multislice n c κ =>
          a p.1 p.2 * coordIndicator (κ := κ) p.1 p.2 v) u) (by
          intro p hp
          exact hcoord p)
    simpa [Fintype.sum_prod_type] using h
  have hconst : IsDegreeOne
      (transpositionAverage (fun _ : Multislice n c κ => c0)) := by
    rw [transpositionAverage_const (κ := κ) hn]
    exact isPolyDegreeOne_const c0
  have hsumLin :
      transpositionAverage (fun u => ∑ p : Fin n × Fin c,
        a p.1 p.2 * coordIndicator (κ := κ) p.1 p.2 u) =
      (fun u => ∑ p : Fin n × Fin c,
        transpositionAverage (fun v : Multislice n c κ =>
          a p.1 p.2 * coordIndicator (κ := κ) p.1 p.2 v) u) := by
    simpa [Fintype.sum_prod_type] using
      transpositionAverage_sum (κ := κ) hn (Finset.univ : Finset (Fin n × Fin c))
        (fun (p : Fin n × Fin c) (v : Multislice n c κ) =>
          a p.1 p.2 * coordIndicator (κ := κ) p.1 p.2 v)
  have htotal : IsDegreeOne
      (fun u => transpositionAverage (fun _ : Multislice n c κ => c0) u +
        transpositionAverage (fun v => ∑ p : Fin n × Fin c,
          a p.1 p.2 * coordIndicator (κ := κ) p.1 p.2 v) u) := by
    change IsPolyDegreeOne _
    change IsPolyDegreeOne _ at hconst hsum
    have hsumT : IsPolyDegreeOne
        (transpositionAverage (fun v => ∑ p : Fin n × Fin c,
          a p.1 p.2 * coordIndicator (κ := κ) p.1 p.2 v)) := by
      rw [hsumLin]
      exact hsum
    exact hconst.add hsumT
  have hgrid :
      (fun u => ∑ j : Fin n, ∑ i : Fin c,
        a j i * coordIndicator (κ := κ) j i u) =
      (fun u => ∑ p : Fin n × Fin c,
        a p.1 p.2 * coordIndicator (κ := κ) p.1 p.2 u) := by
    funext u
    simp [Fintype.sum_prod_type]
  rw [hfa]
  rw [transpositionAverage_add (κ := κ) hn, hgrid]
  exact htotal

end DegreeOneAction

section SecondEigenspace

/-- The complex-valued coordinate indicator `u ↦ [u_j = i]`. -/
def complexCoordIndicator (j : Fin n) (i : Fin c) :
    Multislice n c κ → ℂ := fun u => (coordIndicator j i u : ℂ)

/-- The inclusion `Fin (m - 1) → Fin m`, keeping the value. -/
def predFin (m : ℕ) (hm : 1 ≤ m) (j : Fin (m - 1)) : Fin m :=
  ⟨j.1, by omega⟩

/-- The last element `m - 1` of `Fin m`. -/
def lastFin (m : ℕ) (hm : 0 < m) : Fin m :=
  ⟨m - 1, by omega⟩

/-- The rectangle function
`[u_j = i] - [u_{n-1} = i] - [u_j = c-1] + [u_{n-1} = c-1]` for `j < n - 1` and `i < c - 1`.
These functions span the centered degree-one space over `ℂ`, as proved in
`Slice.FKN.ComplexRectangleSpectrum`. -/
def rectangleComplex (hn : 2 ≤ n) (hc : 1 ≤ c)
    (j : Fin (n - 1)) (i : Fin (c - 1)) :
    Multislice n c κ → ℂ :=
  fun u => complexCoordIndicator (κ := κ)
      (predFin (n := n) (c := c) κ (m := n) (by omega) j)
      (predFin (n := n) (c := c) κ (m := c) hc i) u -
    complexCoordIndicator (κ := κ)
      (lastFin (n := n) (c := c) κ (m := n) (by omega))
      (predFin (n := n) (c := c) κ (m := c) hc i) u -
    complexCoordIndicator (κ := κ)
      (predFin (n := n) (c := c) κ (m := n) (by omega) j)
      (lastFin (n := n) (c := c) κ (m := c) (by omega)) u +
    complexCoordIndicator (κ := κ)
      (lastFin (n := n) (c := c) κ (m := n) (by omega))
      (lastFin (n := n) (c := c) κ (m := c) (by omega)) u

/-- The real-valued version of `rectangleComplex`. -/
def rectangleReal (hn : 2 ≤ n) (hc : 1 ≤ c)
    (j : Fin (n - 1)) (i : Fin (c - 1)) :
    Multislice n c κ → ℝ :=
  fun u => coordIndicator (predFin (n := n) (c := c) κ (m := n) (by omega) j)
      (predFin (n := n) (c := c) κ (m := c) hc i) u -
    coordIndicator (lastFin (n := n) (c := c) κ (m := n) (by omega))
      (predFin (n := n) (c := c) κ (m := c) hc i) u -
    coordIndicator (predFin (n := n) (c := c) κ (m := n) (by omega) j)
      (lastFin (n := n) (c := c) κ (m := c) (by omega)) u +
    coordIndicator (lastFin (n := n) (c := c) κ (m := n) (by omega))
      (lastFin (n := n) (c := c) κ (m := c) (by omega)) u

/-- The coefficient of the coordinate indicator `[u_j = i]` in `rectangleReal p.1 p.2`. -/
def rectangleCoeff (hn : 2 ≤ n) (hc : 1 ≤ c)
    (p : Fin (n - 1) × Fin (c - 1)) (j : Fin n) (i : Fin c) : ℝ :=
  (if j = predFin (n := n) (c := c) κ (m := n) (by omega) p.1 then
      if i = predFin (n := n) (c := c) κ (m := c) hc p.2 then 1 else 0 else 0) -
    (if j = lastFin (n := n) (c := c) κ (m := n) (by omega) then
      if i = predFin (n := n) (c := c) κ (m := c) hc p.2 then 1 else 0 else 0) -
    (if j = predFin (n := n) (c := c) κ (m := n) (by omega) p.1 then
      if i = lastFin (n := n) (c := c) κ (m := c) (by omega) then 1 else 0 else 0) +
    (if j = lastFin (n := n) (c := c) κ (m := n) (by omega) then
      if i = lastFin (n := n) (c := c) κ (m := c) (by omega) then 1 else 0 else 0)

lemma rectangleReal_eq_coeff_sum (hn : 2 ≤ n) (hc : 1 ≤ c)
    (p : Fin (n - 1) × Fin (c - 1)) :
    rectangleReal κ hn hc p.1 p.2 =
      (fun u => ∑ j : Fin n, ∑ i : Fin c,
        rectangleCoeff κ hn hc p j i * coordIndicator j i u) := by
  funext u
  unfold rectangleReal rectangleCoeff
  ring_nf
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq']

lemma rectangleCoeff_row_sum (hn : 2 ≤ n) (hc : 1 ≤ c)
    (p : Fin (n - 1) × Fin (c - 1)) (j : Fin n) :
    ∑ i : Fin c, rectangleCoeff κ hn hc p j i = 0 := by
  have hrowne : predFin (n := n) (c := c) κ (m := n) (by omega) p.1 ≠
      lastFin (n := n) (c := c) κ (m := n) (by omega) := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [predFin, lastFin] at hv
    omega
  by_cases h₁ : j = predFin (n := n) (c := c) κ (m := n) (by omega) p.1
  · by_cases h₂ : j = lastFin (n := n) (c := c) κ (m := n) (by omega)
    · exact (hrowne (h₁.symm.trans h₂)).elim
    · simp [rectangleCoeff, h₁, hrowne, Finset.sum_ite_eq']
  · by_cases h₂ : j = lastFin (n := n) (c := c) κ (m := n) (by omega)
    · simp [rectangleCoeff, h₂, hrowne.symm,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq']
    · simp [rectangleCoeff, h₁, h₂]

lemma rectangleCoeff_col_sum (hn : 2 ≤ n) (hc : 1 ≤ c)
    (p : Fin (n - 1) × Fin (c - 1)) (i : Fin c) :
    ∑ j : Fin n, rectangleCoeff κ hn hc p j i = 0 := by
  have hcolne : predFin (n := n) (c := c) κ (m := c) hc p.2 ≠
      lastFin (n := n) (c := c) κ (m := c) (by omega) := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [predFin, lastFin] at hv
    omega
  by_cases h₁ : i = predFin (n := n) (c := c) κ (m := c) hc p.2
  · by_cases h₂ : i = lastFin (n := n) (c := c) κ (m := c) (by omega)
    · exact (hcolne (h₁.symm.trans h₂)).elim
    · simp [rectangleCoeff, h₁, hcolne, Finset.sum_ite_eq']
  · by_cases h₂ : i = lastFin (n := n) (c := c) κ (m := c) (by omega)
    · simp [rectangleCoeff, h₂, hcolne.symm,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq']
    · simp [rectangleCoeff, h₁, h₂]

/-- The coefficient of `[u_j = i]` in the linear combination `∑_p g p · rectangleReal p.1 p.2`. -/
def rectangleAggregateCoeff (hn : 2 ≤ n) (hc : 1 ≤ c)
    (g : Fin (n - 1) × Fin (c - 1) → ℝ) (j : Fin n) (i : Fin c) : ℝ :=
  ∑ p : Fin (n - 1) × Fin (c - 1),
    g p * rectangleCoeff κ hn hc p j i

lemma rectangleAggregateCoeff_row_sum (hn : 2 ≤ n) (hc : 1 ≤ c)
    (g : Fin (n - 1) × Fin (c - 1) → ℝ) (j : Fin n) :
    ∑ i : Fin c, rectangleAggregateCoeff κ hn hc g j i = 0 := by
  unfold rectangleAggregateCoeff
  rw [Finset.sum_comm]
  rw [show (0 : ℝ) = ∑ p : Fin (n - 1) × Fin (c - 1), 0 by simp]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.mul_sum, rectangleCoeff_row_sum κ hn hc p j, mul_zero]

lemma rectangleAggregateCoeff_col_sum (hn : 2 ≤ n) (hc : 1 ≤ c)
    (g : Fin (n - 1) × Fin (c - 1) → ℝ) (i : Fin c) :
    ∑ j : Fin n, rectangleAggregateCoeff κ hn hc g j i = 0 := by
  unfold rectangleAggregateCoeff
  rw [Finset.sum_comm]
  rw [show (0 : ℝ) = ∑ p : Fin (n - 1) × Fin (c - 1), 0 by simp]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.mul_sum, rectangleCoeff_col_sum κ hn hc p i, mul_zero]

lemma rectangleAggregate_repr (hn : 2 ≤ n) (hc : 1 ≤ c)
    (g : Fin (n - 1) × Fin (c - 1) → ℝ) :
    (fun u => ∑ p : Fin (n - 1) × Fin (c - 1),
      g p * rectangleReal κ hn hc p.1 p.2 u) =
      (fun u => ∑ j : Fin n, ∑ i : Fin c,
        rectangleAggregateCoeff κ hn hc g j i * coordIndicator j i u) := by
  funext u
  calc
    (∑ p : Fin (n - 1) × Fin (c - 1),
        g p * rectangleReal κ hn hc p.1 p.2 u) =
        ∑ p : Fin (n - 1) × Fin (c - 1),
          g p * (∑ j : Fin n, ∑ i : Fin c,
            rectangleCoeff κ hn hc p j i * coordIndicator j i u) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [rectangleReal_eq_coeff_sum κ hn hc p]
    _ = ∑ p : Fin (n - 1) × Fin (c - 1),
          ∑ j : Fin n, ∑ i : Fin c,
            g p * (rectangleCoeff κ hn hc p j i * coordIndicator j i u) := by
      simp_rw [Finset.mul_sum]
    _ = ∑ j : Fin n, ∑ p : Fin (n - 1) × Fin (c - 1),
          ∑ i : Fin c,
            g p * (rectangleCoeff κ hn hc p j i * coordIndicator j i u) := by
      rw [Finset.sum_comm]
    _ = ∑ j : Fin n, ∑ i : Fin c, ∑ p : Fin (n - 1) × Fin (c - 1),
          g p * (rectangleCoeff κ hn hc p j i * coordIndicator j i u) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
    _ = ∑ j : Fin n, ∑ i : Fin c,
          (∑ p : Fin (n - 1) × Fin (c - 1),
            g p * rectangleCoeff κ hn hc p j i) * coordIndicator j i u := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      rw [show (∑ p : Fin (n - 1) × Fin (c - 1),
          g p * (rectangleCoeff κ hn hc p j i * coordIndicator j i u)) =
          ∑ p : Fin (n - 1) × Fin (c - 1),
            (g p * rectangleCoeff κ hn hc p j i) * coordIndicator j i u by
        apply Finset.sum_congr rfl
        intro p hp
        ring]
      rw [← Finset.sum_mul]
    _ = (∑ j : Fin n, ∑ i : Fin c,
          rectangleAggregateCoeff κ hn hc g j i * coordIndicator j i u) := by
      rfl

lemma rectangleCoeff_top_left (hn : 2 ≤ n) (hc : 1 ≤ c)
    (p q : Fin (n - 1) × Fin (c - 1)) :
    rectangleCoeff κ hn hc q
        (predFin (n := n) (c := c) κ (m := n) (by omega) p.1)
        (predFin (n := n) (c := c) κ (m := c) hc p.2) =
      if q = p then 1 else 0 := by
  have hrowne : predFin (n := n) (c := c) κ (m := n) (by omega) p.1 ≠
      lastFin (n := n) (c := c) κ (m := n) (by omega) := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [predFin, lastFin] at hv
    omega
  have hcolne : predFin (n := n) (c := c) κ (m := c) hc p.2 ≠
      lastFin (n := n) (c := c) κ (m := c) (by omega) := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [predFin, lastFin] at hv
    omega
  by_cases hqp : q = p
  · subst q
    simp [rectangleCoeff, hrowne, hcolne]
  · by_cases hq1 : q.1 = p.1
    · have hq2 : q.2 ≠ p.2 := by
        intro h
        apply hqp
        exact Prod.ext hq1 h
      have hcol : predFin (n := n) (c := c) κ (m := c) hc p.2 ≠
          predFin (n := n) (c := c) κ (m := c) hc q.2 := by
        intro h
        apply hq2
        apply Fin.ext
        exact (congrArg Fin.val h).symm
      simp [rectangleCoeff, hqp, hrowne, hcolne, hq1, hcol]
    · have hrow : predFin (n := n) (c := c) κ (m := n) (by omega) p.1 ≠
          predFin (n := n) (c := c) κ (m := n) (by omega) q.1 := by
        intro h
        apply hq1
        apply Fin.ext
        exact (congrArg Fin.val h).symm
      simp [rectangleCoeff, hqp, hrowne, hrow]

lemma rectangleReal_linearIndependent (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i) :
    LinearIndependent ℝ (fun p : Fin (n - 1) × Fin (c - 1) =>
      rectangleReal κ hn hc p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  let F : Multislice n c κ → ℝ := fun u =>
    ∑ q : Fin (n - 1) × Fin (c - 1),
      g q * rectangleReal κ hn hc q.1 q.2 u
  have hFzero : F = (fun _ : Multislice n c κ => 0) := by
    funext u
    have hu := congrFun hg u
    simpa [F, smul_eq_mul] using hu
  let a : Fin n → Fin c → ℝ := rectangleAggregateCoeff κ hn hc g
  have hrepr : F = (fun u => ∑ j : Fin n, ∑ i : Fin c,
      a j i * coordIndicator j i u) := by
    simpa [F, a] using rectangleAggregate_repr κ hn hc g
  have hzero_repr : (fun u => ∑ j : Fin n, ∑ i : Fin c,
      a j i * coordIndicator j i u) =
      (fun _ : Multislice n c κ => 0) := by
    rw [← hrepr, hFzero]
  have ha_row : ∀ j, ∑ i, a j i = 0 := by
    intro j
    exact rectangleAggregateCoeff_row_sum κ hn hc g j
  have ha_col : ∀ i, ∑ j, a j i = 0 := by
    intro i
    exact rectangleAggregateCoeff_col_sum κ hn hc g i
  have hnormal := degreeOne_normalForm (fun _ : Multislice n c κ => 0)
    (isPolyDegreeOne_const 0) hsum hpos
  obtain ⟨p₀, hp₀, huniq⟩ := hnormal
  let q : ℝ × (Fin n → Fin c → ℝ) := (0, a)
  have hq : (∀ j, ∑ i, q.2 j i = 0) ∧
      (∀ i, ∑ j, q.2 j i = 0) ∧
      (fun _ : Multislice n c κ => 0) =
        (fun u => q.1 + ∑ j : Fin n, ∑ i : Fin c,
          q.2 j i * coordIndicator j i u) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [q] using ha_row
    · simpa [q] using ha_col
    · simpa [q] using hzero_repr.symm
  have hzero_pair : (0, (fun _ _ => 0 : Fin n → Fin c → ℝ)) = p₀ := by
    apply huniq
    refine ⟨?_, ?_, ?_⟩
    · intro j; simp
    · intro i; simp
    · funext u; simp
  have hq_pair : q = p₀ := huniq q hq
  have hqzero : q = (0, (fun _ _ => 0 : Fin n → Fin c → ℝ)) :=
    hq_pair.trans hzero_pair.symm
  have hqa := congrArg Prod.snd hqzero
  have hqa' := congrFun (congrFun hqa
    (predFin (n := n) (c := c) κ (m := n) (by omega) p.1))
    (predFin (n := n) (c := c) κ (m := c) hc p.2)
  have htop : rectangleAggregateCoeff κ hn hc g
      (predFin (n := n) (c := c) κ (m := n) (by omega) p.1)
      (predFin (n := n) (c := c) κ (m := c) hc p.2) = g p := by
    unfold rectangleAggregateCoeff
    rw [show g p = ∑ q : Fin (n - 1) × Fin (c - 1),
        g q * (if q = p then 1 else 0) by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q hq hne
        simp [hne]
      · simp]
    apply Finset.sum_congr rfl
    intro q hq
    rw [rectangleCoeff_top_left κ hn hc p q]
  dsimp [q] at hqa'
  change rectangleAggregateCoeff κ hn hc g
      (predFin (n := n) (c := c) κ (m := n) (by omega) p.1)
      (predFin (n := n) (c := c) κ (m := c) hc p.2) = 0 at hqa'
  rw [htop] at hqa'
  simpa using hqa'

section EigenspaceUpper

lemma rectangleComplex_linearIndependent (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i) :
    LinearIndependent ℂ (fun p : Fin (n - 1) × Fin (c - 1) =>
      rectangleComplex κ hn hc p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hreal :
      (∑ q : Fin (n - 1) × Fin (c - 1),
        (g q).re • rectangleReal κ hn hc q.1 q.2) =
        (0 : Multislice n c κ → ℝ) := by
    funext u
    have hu := congrArg Complex.re (congrFun hg u)
    simpa [rectangleComplex, rectangleReal, complexCoordIndicator,
      Complex.mul_re, Complex.add_re, Complex.sub_re, smul_eq_mul] using hu
  have him :
      (∑ q : Fin (n - 1) × Fin (c - 1),
        (g q).im • rectangleReal κ hn hc q.1 q.2) =
        (0 : Multislice n c κ → ℝ) := by
    funext u
    have hu := congrArg Complex.im (congrFun hg u)
    simpa [rectangleComplex, rectangleReal, complexCoordIndicator,
      Complex.mul_im, Complex.add_im, Complex.sub_im, smul_eq_mul] using hu
  have hrealp := (Fintype.linearIndependent_iff.mp
    (rectangleReal_linearIndependent κ hn hc hsum hpos)) (fun q => (g q).re) hreal p
  have himp := (Fintype.linearIndependent_iff.mp
    (rectangleReal_linearIndependent κ hn hc hsum hpos)) (fun q => (g q).im) him p
  exact Complex.ext hrealp himp

/-- The eigenvalue `n(n-3)/2` of the sum of transpositions on the `(n-1, 1)` component. -/
def secondEigenvalue : ℂ := ((n : ℂ) * ((n : ℂ) - 3)) / 2

/-- The `ℂ`-span of the rectangle functions `rectangleComplex`. -/
def rectangleComplexSpan (hn : 2 ≤ n) (hc : 1 ≤ c) :
    Submodule ℂ (Multislice n c κ → ℂ) :=
  Submodule.span ℂ (Set.range (fun p : Fin (n - 1) × Fin (c - 1) =>
    rectangleComplex κ hn hc p.1 p.2))

lemma rectangleReal_isPolyDegreeOne (hn : 2 ≤ n) (hc : 1 ≤ c)
    (p : Fin (n - 1) × Fin (c - 1)) :
    IsPolyDegreeOne (rectangleReal κ hn hc p.1 p.2) := by
  rw [rectangleReal_eq_coeff_sum κ hn hc p]
  exact ⟨0, rectangleCoeff κ hn hc p, by
    funext u
    simp⟩

lemma rectangleComplexSpan_parts_isPolyDegreeOne (hn : 2 ≤ n) (hc : 1 ≤ c)
    (g : Multislice n c κ → ℂ)
    (hg : g ∈ rectangleComplexSpan κ hn hc) :
    IsPolyDegreeOne (fun u => (g u).re) ∧
      IsPolyDegreeOne (fun u => (g u).im) := by
  refine Submodule.span_induction (p := fun g _ =>
    IsPolyDegreeOne (fun u => (g u).re) ∧
      IsPolyDegreeOne (fun u => (g u).im)) ?_ ?_ ?_ ?_ hg
  · rintro x ⟨q, rfl⟩
    constructor
    · have heq : (fun u =>
          (rectangleComplex κ hn hc q.1 q.2 u).re) =
          rectangleReal κ hn hc q.1 q.2 := by
        funext u
        simp [rectangleComplex, rectangleReal, complexCoordIndicator,
          Complex.sub_re, Complex.add_re]
      rw [heq]
      exact rectangleReal_isPolyDegreeOne κ hn hc q
    · have heq : (fun u =>
          (rectangleComplex κ hn hc q.1 q.2 u).im) =
          (fun _ : Multislice n c κ => (0 : ℝ)) := by
        funext u
        simp [rectangleComplex, complexCoordIndicator,
          Complex.sub_im, Complex.add_im]
      rw [heq]
      exact isPolyDegreeOne_const (κ := κ) (0 : ℝ)
  · constructor <;> simpa using (isPolyDegreeOne_const (κ := κ) (0 : ℝ))
  · intro x y hx hy hxp hyp
    constructor
    · have h := hxp.1.add hyp.1
      simpa [Complex.add_re] using h
    · have h := hxp.2.add hyp.2
      simpa [Complex.add_im] using h
  · intro a x hx hxp
    constructor
    · have h₁ := hxp.1.smul a.re
      have h₂ := hxp.2.smul (-a.im)
      have h := h₁.add h₂
      simpa [Complex.mul_re, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg] using h
    · have h₁ := hxp.2.smul a.re
      have h₂ := hxp.1.smul a.im
      have h := h₁.add h₂
      simpa [Complex.mul_im, Pi.smul_apply, smul_eq_mul] using h

lemma transpositionAverage_fixed_is_const (hn : 2 ≤ n)
    (hsum : ∑ i : Fin c, κ i = n)
    {g : Multislice n c κ → ℝ}
    (hg : transpositionAverage g = g) :
    ∃ r : ℝ, g = fun _ => r := by
  classical
  let hMultisliceNonempty : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  let V : Finset ℝ := (Finset.univ : Finset (Multislice n c κ)).image g
  have hV : V.Nonempty := by
    obtain ⟨u⟩ := hMultisliceNonempty
    exact ⟨g u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩
  let M : ℝ := V.max' hV
  obtain ⟨uM, huM⟩ : ∃ u : Multislice n c κ, g u = M := by
    obtain ⟨r, hr⟩ := Finset.mem_image.mp (Finset.max'_mem V hV)
    exact ⟨r, hr.2⟩
  have hle (u : Multislice n c κ) : g u ≤ M := by
    exact Finset.le_max' V (g u)
      (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
  let pSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  have hcard : pSet.card = n * (n - 1) := by
    simpa [pSet] using orderedDistinctPairs_card n
  have hne : pSet.card ≠ 0 := by
    rw [hcard]
    exact Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
  have hcardR : (pSet.card : ℝ) ≠ 0 := by exact_mod_cast hne
  have hneighbor : ∀ u : Multislice n c κ, g u = M →
      ∀ p ∈ pSet, g (transposeCoords p.1 p.2 u) = M := by
    intro u hu p hp
    have huavg := congrFun hg u
    unfold transpositionAverage at huavg
    rw [show Probability.avgOn pSet
        (fun q => g (transposeCoords q.1 q.2 u)) =
        (∑ q ∈ pSet, g (transposeCoords q.1 q.2 u)) /
          (pSet.card : ℝ) by rw [avgOn_eq_sum_div hne]] at huavg
    have huavg' :
        (∑ q ∈ pSet, g (transposeCoords q.1 q.2 u)) /
            (pSet.card : ℝ) = M := by
      simpa [hu] using huavg
    have hsumg : ∑ q ∈ pSet, g (transposeCoords q.1 q.2 u) =
        (pSet.card : ℝ) * M := by
      have h := (div_eq_iff hcardR).mp huavg'
      simpa [mul_comm] using h
    have hdiff : ∑ q ∈ pSet,
        (M - g (transposeCoords q.1 q.2 u)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsumg]
      ring
    have hnonneg : ∀ q ∈ pSet,
        0 ≤ M - g (transposeCoords q.1 q.2 u) := by
      intro q hq
      exact sub_nonneg.mpr (hle (transposeCoords q.1 q.2 u))
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff p hp
    linarith
  have hP : ∀ σ : Equiv.Perm (Fin n), ∀ u : Multislice n c κ,
      g u = M → g (permAction σ u) = M := by
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one =>
        intro u hu
        simpa using hu
    | @swap_mul f x y hxy ih =>
        intro u hu
        have hswap := hneighbor u hu (x, y) (by simp [pSet, hxy])
        have hnext := ih (permAction (Equiv.swap x y) u) hswap
        simpa [permAction_mul] using hnext
  refine ⟨M, ?_⟩
  funext v
  obtain ⟨σ, hσ⟩ := permAction_transitive uM v
  have hv := hP σ uM huM
  simpa [hσ] using hv

section SpectralGrouping

variable {α β : Type*} [Fintype α] [DecidableEq α] [Inhabited α]
  [AddCommMonoid β]

/-- An element of `s` (the head of `s.toList`; the default element if `s` is empty). -/
noncomputable def spectralChoice (s : Finset α) : α := s.toList.head!

/-- The elements of `s` with the same value of `e` as `a`. -/
def spectralClass (s : Finset α) (e : α → ℝ) (a : α) : Finset α :=
  s.filter (fun b => e b = e a)

/-- A representative of the class `spectralClass s e a`, chosen by `spectralChoice` when the class
is nonempty, and `a` itself otherwise. -/
noncomputable def spectralRepresentative (s : Finset α) (e : α → ℝ) (a : α) : α :=
  if (spectralClass s e a).Nonempty then spectralChoice (spectralClass s e a) else a

omit [Fintype α] [DecidableEq α] [Inhabited α] in
lemma spectralClass_nonempty {s : Finset α} {e : α → ℝ} {a : α} (ha : a ∈ s) :
    (spectralClass s e a).Nonempty := by
  refine ⟨a, ?_⟩
  simp [spectralClass, ha]

omit [Fintype α] [DecidableEq α] [Inhabited α] in
lemma spectralClass_eq_of_eq {s : Finset α} {e : α → ℝ} {a b : α}
    (h : e a = e b) : spectralClass s e a = spectralClass s e b := by
  ext x
  simp [spectralClass, h]

omit [Fintype α] [DecidableEq α] in
lemma spectralChoice_mem {s : Finset α} (hs : s.Nonempty) : spectralChoice s ∈ s := by
  have hlist : s.toList ≠ [] := by
    intro h
    have hne : ¬s.Nonempty := by
      intro hs'
      obtain ⟨x, hx⟩ := hs'
      have hxl : x ∈ s.toList := Finset.mem_toList.mpr hx
      simp [h] at hxl
    exact hne hs
  exact Finset.mem_toList.mp (List.head!_mem_self hlist)

omit [Fintype α] [DecidableEq α] in
lemma spectralRepresentative_eq_of_eq {s : Finset α} {e : α → ℝ} {a b : α}
    (h : e a = e b) (ha : a ∈ s) (hb : b ∈ s) :
    spectralRepresentative s e a = spectralRepresentative s e b := by
  have hs := spectralClass_eq_of_eq (s := s) h
  simp only [spectralRepresentative,
    ite_eq_left (spectralClass_nonempty ha),
    ite_eq_left (spectralClass_nonempty hb)]
  rw [hs]

omit [Fintype α] [DecidableEq α] in
lemma spectralRepresentative_mem {s : Finset α} {e : α → ℝ} {a : α} (ha : a ∈ s) :
    spectralRepresentative s e a ∈ s := by
  rw [spectralRepresentative, ite_eq_left (spectralClass_nonempty ha)]
  exact Finset.mem_of_mem_filter _ (spectralChoice_mem (spectralClass_nonempty ha))

omit [Fintype α] [DecidableEq α] in
lemma spectralRepresentative_eigen {s : Finset α} {e : α → ℝ} {a : α} (ha : a ∈ s) :
    e (spectralRepresentative s e a) = e a := by
  have hm : spectralRepresentative s e a ∈ spectralClass s e a := by
    rw [spectralRepresentative, ite_eq_left (spectralClass_nonempty ha)]
    exact spectralChoice_mem (spectralClass_nonempty ha)
  exact (Finset.mem_filter.mp hm).2

/-- The sum of `g` over the class of `a` in `s` (elements with the same value of `e`), placed at
the class representative: it is `0` unless `a` is its own representative. -/
noncomputable def spectralGrouped (s : Finset α) (e : α → ℝ) (g : α → β) (a : α) : β :=
  ∑ b ∈ s, if spectralRepresentative s e a = a ∧
      spectralRepresentative s e b = a then g b else 0

omit [Fintype α] [DecidableEq α] in
lemma spectralRepresentative_fixed {s : Finset α} {e : α → ℝ} {a : α} (ha : a ∈ s) :
    spectralRepresentative s e (spectralRepresentative s e a) =
      spectralRepresentative s e a := by
  symm
  apply spectralRepresentative_eq_of_eq (s := s) (e := e) (a := a)
    (b := spectralRepresentative s e a)
  · exact (spectralRepresentative_eigen ha).symm
  · exact ha
  · exact spectralRepresentative_mem ha

omit [Fintype α] in
lemma spectralGrouped_sum_eq (s : Finset α) (e : α → ℝ) (g : α → β) :
    ∑ a ∈ s, spectralGrouped s e g a = ∑ b ∈ s, g b := by
  simp only [spectralGrouped]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  let r := spectralRepresentative s e b
  have hr : r ∈ s := spectralRepresentative_mem hb
  have hrf : spectralRepresentative s e r = r := spectralRepresentative_fixed hb
  have hbr : spectralRepresentative s e b = r := rfl
  rw [Finset.sum_eq_single r]
  · simp [r, hrf, hbr]
  · intro a ha hne
    have hneq : spectralRepresentative s e b ≠ a := by
      intro h
      apply hne
      exact h.symm.trans hbr.symm
    simp [hneq]
  · intro h
    exact (h hr).elim

omit [Fintype α] in
lemma spectralGrouped_zero_of_not_fixed {s : Finset α} {e : α → ℝ}
    {g : α → β} {a : α} (h : spectralRepresentative s e a ≠ a) :
    spectralGrouped s e g a = 0 := by
  unfold spectralGrouped
  apply Finset.sum_eq_zero
  intro b hb
  simp [h]

/-- The partitions of `n` that majorize the weight partition. -/
def majorizingPartitions : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun lam => majorizes n lam (weightPartition κ hsum hpos))

lemma spectralGrouped_transpositionAverage
    {α : Type*} [Fintype α] [DecidableEq α] [Inhabited α]
    (hn : 2 ≤ n) (s : Finset α) (e : α → ℝ)
    (g : α → Multislice n c κ → ℝ)
    (heig : ∀ b ∈ s, transpositionAverage (g b) =
      (fun u => e b * g b u)) (a : α) :
    transpositionAverage (spectralGrouped s e g a) =
      (fun u => e a * spectralGrouped s e g a u) := by
  have hsumfun :
      spectralGrouped s e g a =
        (fun u => ∑ b ∈ s,
          if spectralRepresentative s e a = a ∧
              spectralRepresentative s e b = a then g b u else 0) := by
    funext u
    change (∑ b ∈ s, if spectralRepresentative s e a = a ∧
        spectralRepresentative s e b = a then g b else 0) u = _
    rw [Finset.sum_apply]
    simp only [ite_apply, Pi.zero_apply]
  rw [hsumfun]
  rw [transpositionAverage_sum (κ := κ) hn s
    (fun b => fun u => if spectralRepresentative s e a = a ∧
      spectralRepresentative s e b = a then g b u else 0)]
  funext u
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hcond : spectralRepresentative s e a = a ∧
      spectralRepresentative s e b = a
  · rw [ite_eq_left hcond]
    have hfun : (fun u => if spectralRepresentative s e a = a ∧
        spectralRepresentative s e b = a then g b u else 0) = g b := by
      funext v
      simp [hcond]
    rw [hfun]
    have hraw := congrFun (heig b hb) u
    have heq : e b = e a := by
      calc
        e b = e (spectralRepresentative s e b) :=
          (spectralRepresentative_eigen hb).symm
        _ = e a := by rw [hcond.2]
    simpa [heq] using hraw
  · rw [ite_eq_right hcond]
    have hfun : (fun u => if spectralRepresentative s e a = a ∧
        spectralRepresentative s e b = a then g b u else 0) =
        (fun _ => (0 : ℝ)) := by
      funext v
      simp [hcond]
    rw [hfun]
    have hzero := transpositionAverage_const (κ := κ) hn (0 : ℝ)
    simpa [hcond] using congrFun hzero u

lemma avg_transpositionAverage_eq (hn : 2 ≤ n)
    (g : Multislice n c κ → ℝ) :
    Probability.avg (transpositionAverage g) = Probability.avg g := by
  let pSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  have hcard : pSet.card = n * (n - 1) := by
    simpa [pSet] using orderedDistinctPairs_card n
  have hne : pSet.card ≠ 0 := by
    rw [hcard]
    exact Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
  unfold Probability.avg
  unfold transpositionAverage
  have hinner (u : Multislice n c κ) :
      Probability.avgOn pSet (fun p => g (transposeCoords p.1 p.2 u)) =
        (∑ p ∈ pSet, g (transposeCoords p.1 p.2 u)) /
          (pSet.card : ℝ) := by
    rw [avgOn_eq_sum_div hne]
  rw [show (∑ u : Multislice n c κ,
      Probability.avgOn pSet (fun p => g (transposeCoords p.1 p.2 u))) =
      ∑ u : Multislice n c κ,
        (∑ p ∈ pSet, g (transposeCoords p.1 p.2 u)) /
          (pSet.card : ℝ) by
    apply Finset.sum_congr rfl
    intro u hu
    exact hinner u]
  rw [← Finset.sum_div]
  rw [Finset.sum_comm]
  have hp (p : Fin n × Fin n) (hp : p ∈ pSet) :
      (∑ u : Multislice n c κ, g (transposeCoords p.1 p.2 u)) =
        ∑ u : Multislice n c κ, g u := by
    have hsum := (transposeCoordsEquiv (κ := κ) p.1 p.2).sum_comp g
    simpa [transposeCoordsEquiv, transposeCoords_transposeCoords] using hsum
  rw [show (∑ x ∈ pSet, ∑ u : Multislice n c κ,
      g (transposeCoords x.1 x.2 u)) =
      ∑ x ∈ pSet, ∑ u : Multislice n c κ, g u by
    apply Finset.sum_congr rfl
    intro p hp'
    exact hp p hp']
  have hcardR : (pSet.card : ℝ) ≠ 0 := by exact_mod_cast hne
  have hprodR : ((n * (n - 1) : ℕ) : ℝ) ≠ 0 := by
    rw [← hcard]
    exact hcardR
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [hcard]
  field_simp [hprodR]

lemma avg_const_mul (r : ℝ) (g : Multislice n c κ → ℝ) :
    Probability.avg (fun u => r * g u) = r * Probability.avg g := by
  unfold Probability.avg
  rw [← Finset.mul_sum]
  ring

lemma avg_finset_sum {α : Type*} (s : Finset α)
    (g : α → Multislice n c κ → ℝ) :
    Probability.avg (fun u => ∑ a ∈ s, g a u) =
      ∑ a ∈ s, Probability.avg (g a) := by
  unfold Probability.avg
  rw [Finset.sum_comm, Finset.sum_div]

lemma frobeniusEigenvalue_ne_second (hn : 2 ≤ n)
    (lam : Nat.Partition n) (hne : lam ≠ secondPartition n hn) :
    frobeniusEigenvalue n lam ≠
      frobeniusEigenvalue n (secondPartition n hn) := by
  by_cases htop : lam = Nat.Partition.indiscrete n
  · subst lam
    have hlt := frobeniusEigenvalue_strict_of_majorizes n hn
      (Nat.Partition.indiscrete n) (secondPartition n hn)
      (majorizes_top n (by omega) (secondPartition n hn)) hne
    exact Ne.symm (ne_of_lt hlt)
  · have hmajor : majorizes n (secondPartition n hn) lam :=
      majorizes_second_of_not_top n hn lam htop
    have hlt := frobeniusEigenvalue_strict_of_majorizes n hn
      (secondPartition n hn) lam hmajor (Ne.symm hne)
    exact ne_of_lt hlt

end SpectralGrouping

end EigenspaceUpper

end SecondEigenspace

end ActionBridge
/-- The multislice of the `grassmann-degree-one` dependency, with coordinates `Fin (∑ κ)`. -/
abbrev BDMultislice (c : ℕ) (κ : Fin c → ℕ) :=
  Grassmann.DegreeOne.Multislice κ

/-- Transport of a point of `BDMultislice c κ` to `Multislice n c κ` along `∑ κ = n`. -/
def bdToFkn {n c : ℕ} {κ : Fin c → ℕ} (hsum : ∑ i : Fin c, κ i = n) :
    BDMultislice c κ → Multislice n c κ := by
  intro x
  refine ⟨fun j => x.1 (Fin.cast hsum.symm j), ?_⟩
  intro i
  let e : {j : Fin n // x.1 (Fin.cast hsum.symm j) = i} ≃
      {j : Fin (∑ i : Fin c, κ i) // x.1 j = i} := {
    toFun := fun j => ⟨Fin.cast hsum.symm j.1, j.2⟩
    invFun := fun j => ⟨Fin.cast hsum j.1, j.2⟩
    left_inv := by intro j; simp
    right_inv := by intro j; simp
  }
  have hcard : Fintype.card {j : Fin (∑ i : Fin c, κ i) // x.1 j = i} = κ i := by
    simpa [Fintype.card_subtype] using x.2 i
  simpa [BDMultislice, Fintype.card_subtype] using (Fintype.card_congr e).trans hcard

/-- Transport of a point of `Multislice n c κ` to `BDMultislice c κ` along `∑ κ = n`;
the inverse of `bdToFkn`. -/
def fknToBd {n c : ℕ} {κ : Fin c → ℕ} (hsum : ∑ i : Fin c, κ i = n) :
    Multislice n c κ → BDMultislice c κ := by
  intro u
  refine ⟨fun j => u.1 (Fin.cast hsum j), ?_⟩
  intro i
  let e : {j : Fin (∑ i : Fin c, κ i) // u.1 (Fin.cast hsum j) = i} ≃
      {j : Fin n // u.1 j = i} := {
    toFun := fun j => ⟨Fin.cast hsum j.1, j.2⟩
    invFun := fun j => ⟨Fin.cast hsum.symm j.1, j.2⟩
    left_inv := by intro j; simp
    right_inv := by intro j; simp
  }
  have hcard : Fintype.card {j : Fin n // u.1 j = i} = κ i := by
    simpa [Fintype.card_subtype] using u.2 i
  simpa [BDMultislice, Fintype.card_subtype] using (Fintype.card_congr e).trans hcard

lemma bdToFkn_fknToBd {n c : ℕ} {κ : Fin c → ℕ} (hsum : ∑ i : Fin c, κ i = n)
    (u : Multislice n c κ) : bdToFkn hsum (fknToBd hsum u) = u := by
  cases hsum
  rfl

lemma fknToBd_bdToFkn {n c : ℕ} {κ : Fin c → ℕ} (hsum : ∑ i : Fin c, κ i = n)
    (x : BDMultislice c κ) : fknToBd hsum (bdToFkn hsum x) = x := by
  cases hsum
  rfl

lemma sum_fin_cast {n c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i : Fin c, κ i = n) (g : Fin n → ℝ) :
    (∑ j : Fin n, g j) = ∑ j : Fin (∑ i : Fin c, κ i), g (Fin.cast hsum j) := by
  apply Eq.symm
  let e : Fin (∑ i : Fin c, κ i) ≃ Fin n := {
    toFun := Fin.cast hsum
    invFun := Fin.cast hsum.symm
    left_inv := by intro j; simp
    right_inv := by intro j; simp
  }
  exact Fintype.sum_equiv e _ _ (fun j => rfl)

lemma transfer_isBooleanDegreeOne {n c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i : Fin c, κ i = n) (f : Multislice n c κ → ℝ)
    (hf : IsDegreeOne f) (hbool : IsBooleanFun f) :
    Grassmann.DegreeOne.IsBooleanDegreeOne
      (Grassmann.DegreeOne.MultisliceTheory.colorIndicator (k := κ))
      (fun x : BDMultislice c κ => f (bdToFkn hsum x)) := by
  classical
  obtain ⟨c0, a, ha⟩ := hf
  let coeff : (Fin (∑ i : Fin c, κ i) × Fin c) → ℝ :=
    fun p => a (Fin.cast hsum p.1) p.2
  refine ⟨?_, c0, coeff, ?_⟩
  · intro x
    exact hbool (bdToFkn hsum x)
  · intro x
    change f (bdToFkn hsum x) = _
    have hsum_reindex :
        (∑ j : Fin n, ∑ i : Fin c,
          a j i * Slice.FKN.coordIndicator j i (bdToFkn hsum x)) =
        ∑ j : Fin (∑ i : Fin c, κ i), ∑ i : Fin c,
          a (Fin.cast hsum j) i * Slice.FKN.coordIndicator
            (Fin.cast hsum j) i (bdToFkn hsum x) := by
      apply sum_fin_cast hsum
    rw [ha]
    dsimp
    rw [hsum_reindex]
    have hprod := Fintype.sum_prod_type (fun p :
        Fin (∑ i : Fin c, κ i) × Fin c =>
          a (Fin.cast hsum p.1) p.2 * Slice.FKN.coordIndicator
            (Fin.cast hsum p.1) p.2 (bdToFkn hsum x))
    rw [← hprod]
    apply congrArg (fun z => c0 + z)
    apply Finset.sum_congr rfl
    intro j hj
    simp [coeff, Grassmann.DegreeOne.MultisliceTheory.colorIndicator, Slice.FKN.coordIndicator,
      bdToFkn, Fin.cast_cast]
    by_cases h : x.1 j.1 = j.2 <;> simp [h]

lemma avg_sq_zero_imp {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : Probability.avg (fun x => (f x) ^ 2) = 0) : ∀ x, f x = 0 := by
  intro x
  have hsum : (∑ y : α, (f y) ^ 2) = 0 := by
    unfold Probability.avg at hf
    have hcard : (Fintype.card α : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
    field_simp [hcard] at hf
    simpa using hf
  have hterm : (f x) ^ 2 = 0 := by
    apply (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (f y))).mp hsum
      x (Finset.mem_univ x)
  nlinarith

set_option maxHeartbeats 1000000
end Slice.FKN
