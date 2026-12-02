import ForMathlib.Combinatorics.Young.Hook
import Mathlib.Combinatorics.Young.SemistandardTableau
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.GetD

/-!
# Semistandard tableaux of hook shape

The top row and the leg determine the tableau. The top row is weakly
increasing, and the leg is strictly increasing with entries greater than
the first entry of the top row.
-/

namespace SemistandardYoungTableau

open YoungDiagram

variable {r s : ℕ}

/-- The top row of a hook tableau, including its corner. -/
def hookTopEntries (T : SemistandardYoungTableau (hookShape r s)) : List ℕ :=
  List.ofFn (fun j : Fin (r + 1) => T 0 j)

/-- The first-column entries strictly below the corner of a hook tableau. -/
def hookLegEntries (T : SemistandardYoungTableau (hookShape r s)) : List ℕ :=
  List.ofFn (fun i : Fin s => T (i.val + 1) 0)

theorem hookTopEntries_sorted (T : SemistandardYoungTableau (hookShape r s)) :
    T.hookTopEntries.SortedLE := by
  rw [List.sortedLE_iff_pairwise, hookTopEntries, List.pairwise_ofFn]
  intro i j hij
  exact T.row_weak hij (mem_hookShape.2 (Or.inl ⟨rfl, Nat.le_of_lt_succ j.isLt⟩))

theorem hookLegEntries_sorted (T : SemistandardYoungTableau (hookShape r s)) :
    T.hookLegEntries.SortedLT := by
  rw [List.sortedLT_iff_pairwise, hookLegEntries, List.pairwise_ofFn]
  intro i j hij
  exact T.col_strict (Nat.succ_lt_succ hij) (mem_hookShape.2 (Or.inr ⟨by omega, j.isLt, rfl⟩))

/-- The multiset of entries in the cells of a semistandard tableau. -/
def content {μ : YoungDiagram} (T : SemistandardYoungTableau μ) : Multiset ℕ :=
  μ.cells.val.map (fun p => T p.1 p.2)

theorem content_hookShape (T : SemistandardYoungTableau (hookShape r s)) :
    T.content = (T.hookTopEntries : Multiset ℕ) + (T.hookLegEntries : Multiset ℕ) := by
  rw [content, hookShape_cells, ← Finset.disjUnion_eq_union _ _
    (hookTopCells_disjoint_hookLegCells r s)]
  change ((_ : Multiset (ℕ × ℕ)) + _).map _ = _
  rw [Multiset.map_add]
  simp only [Finset.map_val]
  rw [Multiset.map_map, Multiset.map_map, Fin.univ_val_map, Fin.univ_val_map]
  rfl

theorem corner_le_of_mem_hookTopEntries (T : SemistandardYoungTableau (hookShape r s))
    {a : ℕ} (ha : a ∈ T.hookTopEntries) : T 0 0 ≤ a := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
  exact T.row_weak_of_le (Nat.zero_le _) (mem_hookShape.2 (Or.inl ⟨rfl, Nat.le_of_lt_succ j.isLt⟩))

theorem corner_lt_of_mem_hookLegEntries (T : SemistandardYoungTableau (hookShape r s))
    {a : ℕ} (ha : a ∈ T.hookLegEntries) : T 0 0 < a := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  exact T.col_strict (Nat.zero_lt_succ _)
    (mem_hookShape.2 (Or.inr ⟨Nat.zero_lt_succ _, i.isLt, rfl⟩))

theorem corner_mem_content (T : SemistandardYoungTableau (hookShape r s)) :
    T 0 0 ∈ T.content := by
  rw [content_hookShape, Multiset.mem_add]
  exact Or.inl (Multiset.mem_coe.2 (List.mem_ofFn.2 ⟨0, rfl⟩))

theorem corner_le_of_mem_content (T : SemistandardYoungTableau (hookShape r s))
    {a : ℕ} (ha : a ∈ T.content) : T 0 0 ≤ a := by
  rw [content_hookShape, Multiset.mem_add] at ha
  exact ha.elim (fun h => T.corner_le_of_mem_hookTopEntries (Multiset.mem_coe.1 h))
    (fun h => (T.corner_lt_of_mem_hookLegEntries (Multiset.mem_coe.1 h)).le)

/-- Assemble a hook tableau from its top row and leg in order of appearance. -/
def ofHookEntries (top leg : List ℕ) (htop : top.length = r + 1) (hleg : leg.length = s)
    (htopSorted : top.SortedLE) (hlegSorted : leg.SortedLT)
    (hcorner : ∀ a ∈ leg, top.getD 0 0 < a) :
    SemistandardYoungTableau (hookShape r s) where
  entry i j := if i = 0 then top.getD j 0 else if j = 0 then leg.getD (i - 1) 0 else 0
  row_weak' {i j₁ j₂} hj hcell := by
    rcases mem_hookShape.1 hcell with ⟨rfl, hj₂⟩ | ⟨_, _, rfl⟩
    · change top.getD j₁ 0 ≤ top.getD j₂ 0
      rw [List.getD_eq_getElem _ _ (by omega : j₁ < top.length),
        List.getD_eq_getElem _ _ (by omega : j₂ < top.length)]
      exact List.pairwise_iff_getElem.1 htopSorted.pairwise _ _ _ _ hj
    · omega
  col_strict' {i₁ i₂ j} hi hcell := by
    rcases mem_hookShape.1 hcell with ⟨rfl, _⟩ | ⟨hi₂, his, rfl⟩
    · omega
    · have h₂ : i₂ - 1 < leg.length := by omega
      by_cases h₁ : i₁ = 0
      · simp only [h₁, hi₂.ne', ite_true, ite_false]
        rw [List.getD_eq_getElem _ _ h₂]
        exact hcorner _ (List.getElem_mem _)
      · have h₁' : i₁ - 1 < leg.length := by omega
        simp only [h₁, hi₂.ne', ite_true, ite_false]
        rw [List.getD_eq_getElem _ _ h₁', List.getD_eq_getElem _ _ h₂]
        exact List.pairwise_iff_getElem.1 hlegSorted.pairwise _ _ _ _ (by omega)
  zeros' {i j} hout := by
    rw [mem_hookShape] at hout
    by_cases hi : i = 0
    · subst i
      simp only [ite_true]
      exact List.getD_eq_default _ _ (by omega)
    · by_cases hj : j = 0
      · subst j
        simp only [hi, ite_false, ite_true]
        exact List.getD_eq_default _ _ (by omega)
      · simp [hi, hj]

@[simp]
theorem hookTopEntries_ofHookEntries (top leg : List ℕ)
    (htop : top.length = r + 1) (hleg : leg.length = s) (htopSorted : top.SortedLE)
    (hlegSorted : leg.SortedLT) (hcorner : ∀ a ∈ leg, top.getD 0 0 < a) :
    (ofHookEntries top leg htop hleg htopSorted hlegSorted hcorner).hookTopEntries = top := by
  apply List.ext_getElem
  · simpa [hookTopEntries] using htop.symm
  · intro n hn hn'
    simp only [hookTopEntries, List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hn'

@[simp]
theorem hookLegEntries_ofHookEntries (top leg : List ℕ)
    (htop : top.length = r + 1) (hleg : leg.length = s) (htopSorted : top.SortedLE)
    (hlegSorted : leg.SortedLT) (hcorner : ∀ a ∈ leg, top.getD 0 0 < a) :
    (ofHookEntries top leg htop hleg htopSorted hlegSorted hcorner).hookLegEntries = leg := by
  apply List.ext_getElem
  · simpa [hookLegEntries] using hleg.symm
  · intro n hn hn'
    simp only [hookLegEntries, List.getElem_ofFn]
    change (if n + 1 = 0 then top.getD 0 0 else leg.getD (n + 1 - 1) 0) = _
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    exact List.getD_eq_getElem _ _ hn'

theorem hookEntries_injective {T U : SemistandardYoungTableau (hookShape r s)}
    (htop : T.hookTopEntries = U.hookTopEntries) (hleg : T.hookLegEntries = U.hookLegEntries) :
    T = U := by
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases hcell : (i, j) ∈ hookShape r s
  · rcases mem_hookShape.1 hcell with ⟨rfl, hj⟩ | ⟨hi, his, rfl⟩
    · have h := congrArg (fun l : List ℕ => l.getD j 0) htop
      change T.hookTopEntries.getD j 0 = U.hookTopEntries.getD j 0 at h
      unfold hookTopEntries at h
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using Nat.lt_succ_of_le hj),
        List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using Nat.lt_succ_of_le hj)] at h
      simp only [List.getElem_ofFn] at h
      exact h
    · have h := congrArg (fun l : List ℕ => l.getD (i - 1) 0) hleg
      have hi' : i - 1 + 1 = i := by omega
      change T.hookLegEntries.getD (i - 1) 0 = U.hookLegEntries.getD (i - 1) 0 at h
      have hindex : i - 1 < s := by omega
      unfold hookLegEntries at h
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hindex),
        List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hindex)] at h
      simp only [List.getElem_ofFn, hi'] at h
      exact h
  · rw [T.zeros hcell, U.zeros hcell]

end SemistandardYoungTableau
