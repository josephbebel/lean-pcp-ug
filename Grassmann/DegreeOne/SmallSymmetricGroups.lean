import Grassmann.DegreeOne.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Boolean degree-one functions on small symmetric groups

The row-or-column classification for `S₁`, `S₂`, and `S₃`, in the permutation-matrix
coordinates of Filmus–Ihringer's Theorem 7.2.
-/

namespace Grassmann.DegreeOne

namespace SymmGroup

noncomputable section

variable {n : ℕ}

/-- **The permutation-matrix entry `x_{ij}^+`**: `1` if `π(i) = j`, else `0`. -/
def entryIndicator (n : ℕ) (p : Fin n × Fin n) : Equiv.Perm (Fin n) → ℝ :=
  fun π => if π p.1 = p.2 then 1 else 0

/-- The one-point symmetric group has only constant Boolean functions, which are row indicators
with an empty or full target set. -/
theorem eq_rowIndicator_or_colIndicator_one (f : Equiv.Perm (Fin 1) → ℝ)
    (hf : IsBooleanDegreeOne (entryIndicator 1) f) :
    (∃ (i : Fin 1) (J : Finset (Fin 1)), f = fun π => if π i ∈ J then (1 : ℝ) else 0) ∨
    (∃ (j : Fin 1) (I : Finset (Fin 1)), f = fun π => if π⁻¹ j ∈ I then (1 : ℝ) else 0) := by
  let i : Fin 1 := ⟨0, by omega⟩
  have hconst : ∀ π : Equiv.Perm (Fin 1), f π = f (Equiv.refl (Fin 1)) := by
    intro π
    have hπ : π = Equiv.refl (Fin 1) := by
      apply Equiv.ext
      intro x
      apply Fin.ext
      omega
    rw [hπ]
  rcases hf.1 (Equiv.refl (Fin 1)) with hzero | hone
  · left
    refine ⟨i, ∅, ?_⟩
    funext π
    rw [hconst π, hzero]
    simp
  · left
    refine ⟨i, Finset.univ, ?_⟩
    funext π
    rw [hconst π, hone]
    have hpi : π (0 : Fin 1) = 0 := by
      apply Fin.ext
      omega
    simp [hpi, i]

lemma perm_fin_two_eq_refl_or_swap (π : Equiv.Perm (Fin 2)) :
    π = Equiv.refl (Fin 2) ∨ π = Equiv.swap (0 : Fin 2) 1 := by
  have h0 : π (0 : Fin 2) = 0 ∨ π (0 : Fin 2) = 1 := by
    rcases Fin.eq_zero_or_eq_succ (π (0 : Fin 2)) with h0 | ⟨j, h0⟩
    · exact Or.inl h0
    · right
      have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      simpa [hj] using h0
  rcases h0 with h0 | h0
  · left
    apply Equiv.ext
    intro x
    fin_cases x
    · simpa using h0
    · have h1 : π (1 : Fin 2) = 1 := by
        rcases Fin.eq_zero_or_eq_succ (π (1 : Fin 2)) with h1 | ⟨j, h1⟩
        · exfalso
          have hne : π (1 : Fin 2) ≠ π (0 : Fin 2) := by
            intro heq
            have hp : (1 : Fin 2) = 0 := π.injective heq
            omega
          exact hne (h1.trans h0.symm)
        · have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
          simpa [hj] using h1
      simpa using h1
  · right
    apply Equiv.ext
    intro x
    fin_cases x
    · simpa using h0
    · have h1 : π (1 : Fin 2) = 0 := by
        rcases Fin.eq_zero_or_eq_succ (π (1 : Fin 2)) with h1 | ⟨j, h1⟩
        · exact h1
        · exfalso
          have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
          have h1' : π (1 : Fin 2) = 1 := by simpa [hj] using h1
          have hne : π (1 : Fin 2) ≠ π (0 : Fin 2) := by
            intro heq
            have hp : (1 : Fin 2) = 0 := π.injective heq
            omega
          exact hne (h1'.trans h0.symm)
      simpa using h1

lemma eq_rowIndicator_or_colIndicator_two (f : Equiv.Perm (Fin 2) → ℝ)
    (hf : IsBooleanDegreeOne (entryIndicator 2) f) :
    (∃ (i : Fin 2) (J : Finset (Fin 2)), f = fun π => if π i ∈ J then (1 : ℝ) else 0) ∨
    (∃ (j : Fin 2) (I : Finset (Fin 2)), f = fun π => if π⁻¹ j ∈ I then (1 : ℝ) else 0) := by
  let r : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
  let s : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
  have hcase : ∀ π : Equiv.Perm (Fin 2), π = r ∨ π = s := by
    intro π
    rcases perm_fin_two_eq_refl_or_swap π with h | h
    · exact Or.inl (by simpa [r] using h)
    · exact Or.inr (by simpa [s] using h)
  rcases hf.1 r with hr0 | hr1 <;> rcases hf.1 s with hs0 | hs1
  · left
    refine ⟨0, ∅, ?_⟩
    funext π
    rcases hcase π with h | h
    · simp [h, r, hr0]
    · simp [h, s, hs0]
  · left
    refine ⟨0, {1}, ?_⟩
    funext π
    rcases hcase π with h | h
    · simp [h, r, hr0]
    · simp [h, s, hs1]
  · left
    refine ⟨0, {0}, ?_⟩
    funext π
    rcases hcase π with h | h
    · simp [h, r, hr1]
    · simp [h, s, hs0]
  · left
    refine ⟨0, Finset.univ, ?_⟩
    funext π
    rcases hcase π with h | h
    · simp [h, r, hr1]
    · simp [h, s, hs1]

/-! ### The case `n = 3`

The degree-one expansion gives a parity identity on the six permutations; Booleanity then leaves
exactly the row and column indicators.
-/
lemma fin_three_cases (z : Fin 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  rcases Fin.eq_zero_or_eq_succ z with h | ⟨j, h⟩
  · exact Or.inl h
  · rcases Fin.eq_zero_or_eq_succ j with h' | ⟨l, h'⟩
    · right; left; simpa [h'] using h
    · right; right
      have hl : l = (0 : Fin 1) := Subsingleton.elim _ _
      have hj : j = (1 : Fin 2) := by simpa [hl] using h'
      simpa [hj] using h

lemma perm_fin_three_eq_cases (π : Equiv.Perm (Fin 3)) :
    π = Equiv.refl (Fin 3) ∨
      π = Equiv.swap (0 : Fin 3) 1 ∨
      π = Equiv.swap (0 : Fin 3) 2 ∨
      π = Equiv.swap (1 : Fin 3) 2 ∨
      π = (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2) ∨
      π = (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1) := by
  have hinj : ∀ {u v : Fin 3}, u ≠ v → π u ≠ π v := by
    intro u v huv heq
    exact huv (π.injective heq)
  have h0 := fin_three_cases (π (0 : Fin 3))
  have h1 := fin_three_cases (π (1 : Fin 3))
  rcases h0 with h0 | h0 | h0
  · rcases h1 with h1 | h1 | h1
    · exfalso
      exact (hinj (u := 1) (v := 0) (by omega)) (h1.trans h0.symm)
    · have h2 : π (2 : Fin 3) = 2 := by
        rcases fin_three_cases (π (2 : Fin 3)) with h2 | h2 | h2
        · exfalso
          exact (hinj (u := 2) (v := 0) (by omega)) (h2.trans h0.symm)
        · exfalso
          exact (hinj (u := 2) (v := 1) (by omega)) (h2.trans h1.symm)
        · exact h2
      left
      apply Equiv.ext
      intro x
      fin_cases x
      · simpa [Equiv.swap_apply_def] using h0
      · simpa [Equiv.swap_apply_def] using h1
      · simpa [Equiv.swap_apply_def] using h2
    · have h2 : π (2 : Fin 3) = 1 := by
        rcases fin_three_cases (π (2 : Fin 3)) with h2 | h2 | h2
        · exfalso
          exact (hinj (u := 2) (v := 0) (by omega)) (h2.trans h0.symm)
        · exact h2
        · exfalso
          exact (hinj (u := 2) (v := 1) (by omega)) (h2.trans h1.symm)
      right
      right
      right
      left
      apply Equiv.ext
      intro x
      fin_cases x
      · simpa [Equiv.swap_apply_def] using h0
      · simpa [Equiv.swap_apply_def] using h1
      · simpa [Equiv.swap_apply_def] using h2
  · rcases h1 with h1 | h1 | h1
    · have h2 : π (2 : Fin 3) = 2 := by
        rcases fin_three_cases (π (2 : Fin 3)) with h2 | h2 | h2
        · exfalso
          exact (hinj (u := 2) (v := 1) (by omega)) (h2.trans h1.symm)
        · exfalso
          exact (hinj (u := 2) (v := 0) (by omega)) (h2.trans h0.symm)
        · exact h2
      right
      left
      apply Equiv.ext
      intro x
      fin_cases x
      · simpa [Equiv.swap_apply_def] using h0
      · simpa [Equiv.swap_apply_def] using h1
      · simpa [Equiv.swap_apply_def] using h2
    · exfalso
      exact (hinj (u := 1) (v := 0) (by omega)) (h1.trans h0.symm)
    · have h2 : π (2 : Fin 3) = 0 := by
        rcases fin_three_cases (π (2 : Fin 3)) with h2 | h2 | h2
        · exact h2
        · exfalso
          exact (hinj (u := 2) (v := 0) (by omega)) (h2.trans h0.symm)
        · exfalso
          exact (hinj (u := 2) (v := 1) (by omega)) (h2.trans h1.symm)
      right
      right
      right
      right
      right
      apply Equiv.ext
      intro x
      fin_cases x
      · simpa [Equiv.swap_apply_def] using h0
      · simpa [Equiv.swap_apply_def] using h1
      · simpa [Equiv.swap_apply_def] using h2
  · rcases h1 with h1 | h1 | h1
    · have h2 : π (2 : Fin 3) = 1 := by
        rcases fin_three_cases (π (2 : Fin 3)) with h2 | h2 | h2
        · exfalso
          exact (hinj (u := 2) (v := 1) (by omega)) (h2.trans h1.symm)
        · exact h2
        · exfalso
          exact (hinj (u := 2) (v := 0) (by omega)) (h2.trans h0.symm)
      right
      right
      right
      right
      left
      apply Equiv.ext
      intro x
      fin_cases x
      · simpa [Equiv.swap_apply_def] using h0
      · simpa [Equiv.swap_apply_def] using h1
      · simpa [Equiv.swap_apply_def] using h2
    · have h2 : π (2 : Fin 3) = 0 := by
        rcases fin_three_cases (π (2 : Fin 3)) with h2 | h2 | h2
        · exact h2
        · exfalso
          exact (hinj (u := 2) (v := 1) (by omega)) (h2.trans h1.symm)
        · exfalso
          exact (hinj (u := 2) (v := 0) (by omega)) (h2.trans h0.symm)
      right
      right
      left
      apply Equiv.ext
      intro x
      fin_cases x
      · simpa [Equiv.swap_apply_def] using h0
      · simpa [Equiv.swap_apply_def] using h1
      · simpa [Equiv.swap_apply_def] using h2
    · exfalso
      exact (hinj (u := 1) (v := 0) (by omega)) (h1.trans h0.symm)

lemma parity_relation_three (f : Equiv.Perm (Fin 3) → ℝ)
    (hf : IsBooleanDegreeOne (entryIndicator 3) f) :
    let r : Equiv.Perm (Fin 3) := Equiv.refl (Fin 3)
    let a : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
    let b : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2
    let c : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
    let d : Equiv.Perm (Fin 3) := (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)
    let e : Equiv.Perm (Fin 3) := (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)
    f r + f d + f e = f a + f b + f c := by
  dsimp
  obtain ⟨hbool, c0, coeff, heq⟩ := hf
  rw [heq, heq, heq, heq, heq, heq]
  simp [entryIndicator, Equiv.swap_apply_def, Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 1000000 in
lemma boolean_six_pattern (e a b c d e2 : ℝ)
    (he : e = 0 ∨ e = 1) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (he2 : e2 = 0 ∨ e2 = 1)
    (hpar : e + d + e2 = a + b + c) :
    (e = c ∧ a = d ∧ b = e2) ∨
    (e = b ∧ a = e2 ∧ c = d) ∨
    (e = a ∧ b = d ∧ c = e2) ∨
    (e = c ∧ a = e2 ∧ b = d) ∨
    (e = b ∧ a = d ∧ c = e2) ∨
    (e = a ∧ b = e2 ∧ c = d) := by
  rcases he with rfl | rfl <;> rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> rcases he2 with rfl | rfl <;>
      (try norm_num at hpar) <;> norm_num

lemma row_indicator_of_pair_equalities (f : Equiv.Perm (Fin 3) → ℝ)
    (r a b c d e : Equiv.Perm (Fin 3))
    (hrep : ∀ π : Equiv.Perm (Fin 3),
      π = r ∨ π = a ∨ π = b ∨ π = c ∨ π = d ∨ π = e)
    (hrow : f r = f c ∧ f a = f d ∧ f b = f e)
    (hbool : ∀ π, f π = 0 ∨ f π = 1)
    (i : Fin 3)
    (hr0 : r i = 0) (ha0 : a i = 1) (hb0 : b i = 2)
    (hc0 : c i = 0) (hd0 : d i = 1) (he0 : e i = 2) :
    ∃ (i' : Fin 3) (J : Finset (Fin 3)), f = fun π => if π i' ∈ J then (1 : ℝ) else 0 := by
  let g : Fin 3 → ℝ := fun j => if j = 0 then f r else if j = 1 then f a else f b
  let J : Finset (Fin 3) := Finset.univ.filter (fun j => g j = 1)
  have hmem_if : ∀ (x : Fin 3) (y : ℝ), (x ∈ J ↔ y = 1) →
      (y = 0 ∨ y = 1) → (if x ∈ J then (1 : ℝ) else 0) = y := by
    intro x y hxy hy
    by_cases hx : x ∈ J
    · rw [ite_eq_left hx, hxy.mp hx]
    · rw [ite_eq_right hx]
      rcases hy with hy | hy
      · exact hy.symm
      · exact False.elim (hx (hxy.mpr hy))
  refine ⟨i, J, ?_⟩
  funext π
  have hπ := hrep π
  rcases hπ with hπ | hπ | hπ | hπ | hπ | hπ
  · rw [hπ]
    have hg : g 0 = f r := by simp [g]
    have hmem : (0 : Fin 3) ∈ J ↔ g 0 = 1 := by simp [J]
    have hmem' : r i ∈ J ↔ g 0 = 1 := by simpa [hr0] using hmem
    have hmem'' : r i ∈ J ↔ f r = 1 := by simpa [hg] using hmem'
    exact (hmem_if (r i) (f r) hmem'' (hbool r)).symm
  · rw [hπ]
    have hg : g 1 = f a := by simp [g]
    have hmem : (1 : Fin 3) ∈ J ↔ g 1 = 1 := by simp [J]
    have hmem' : a i ∈ J ↔ g 1 = 1 := by simpa [ha0] using hmem
    have hmem'' : a i ∈ J ↔ f a = 1 := by simpa [hg] using hmem'
    exact (hmem_if (a i) (f a) hmem'' (hbool a)).symm
  · rw [hπ]
    have hg : g 2 = f b := by simp [g]
    have hmem : (2 : Fin 3) ∈ J ↔ g 2 = 1 := by simp [J]
    have hmem' : b i ∈ J ↔ g 2 = 1 := by simpa [hb0] using hmem
    have hmem'' : b i ∈ J ↔ f b = 1 := by simpa [hg] using hmem'
    exact (hmem_if (b i) (f b) hmem'' (hbool b)).symm
  · rw [hπ, ← hrow.1]
    have hg : g 0 = f r := by simp [g]
    have hmem : (0 : Fin 3) ∈ J ↔ g 0 = 1 := by simp [J]
    have hmem' : c i ∈ J ↔ g 0 = 1 := by simpa [hc0] using hmem
    have hmem'' : c i ∈ J ↔ f r = 1 := by simpa [hg] using hmem'
    exact (hmem_if (c i) (f r) hmem'' (hbool r)).symm
  · rw [hπ, ← hrow.2.1]
    have hg : g 1 = f a := by simp [g]
    have hmem : (1 : Fin 3) ∈ J ↔ g 1 = 1 := by simp [J]
    have hmem' : d i ∈ J ↔ g 1 = 1 := by simpa [hd0] using hmem
    have hmem'' : d i ∈ J ↔ f a = 1 := by simpa [hg] using hmem'
    exact (hmem_if (d i) (f a) hmem'' (hbool a)).symm
  · rw [hπ, ← hrow.2.2]
    have hg : g 2 = f b := by simp [g]
    have hmem : (2 : Fin 3) ∈ J ↔ g 2 = 1 := by simp [J]
    have hmem' : e i ∈ J ↔ g 2 = 1 := by simpa [he0] using hmem
    have hmem'' : e i ∈ J ↔ f b = 1 := by simpa [hg] using hmem'
    exact (hmem_if (e i) (f b) hmem'' (hbool b)).symm

lemma column_indicator_of_pair_equalities (f : Equiv.Perm (Fin 3) → ℝ)
    (j : Fin 3) (p0 p1 p2 q0 q1 q2 : Equiv.Perm (Fin 3))
    (hrep : ∀ π : Equiv.Perm (Fin 3),
      π = p0 ∨ π = p1 ∨ π = p2 ∨ π = q0 ∨ π = q1 ∨ π = q2)
    (hcol : f p0 = f q0 ∧ f p1 = f q1 ∧ f p2 = f q2)
    (hbool : ∀ π, f π = 0 ∨ f π = 1)
    (hp0 : p0.symm j = 0) (hp1 : p1.symm j = 1) (hp2 : p2.symm j = 2)
    (hq0 : q0.symm j = 0) (hq1 : q1.symm j = 1) (hq2 : q2.symm j = 2) :
    ∃ (I : Finset (Fin 3)),
      f = fun π => if π⁻¹ j ∈ I then (1 : ℝ) else 0 := by
  let g : Fin 3 → ℝ := fun t => if t = 0 then f p0 else if t = 1 then f p1 else f p2
  let I : Finset (Fin 3) := Finset.univ.filter (fun t => g t = 1)
  have hmem_if : ∀ (x : Fin 3) (y : ℝ), (x ∈ I ↔ y = 1) →
      (y = 0 ∨ y = 1) → (if x ∈ I then (1 : ℝ) else 0) = y := by
    intro x y hxy hy
    by_cases hx : x ∈ I
    · rw [ite_eq_left hx, hxy.mp hx]
    · rw [ite_eq_right hx]
      rcases hy with hy | hy
      · exact hy.symm
      · exact False.elim (hx (hxy.mpr hy))
  refine ⟨I, ?_⟩
  funext π
  have hπ := hrep π
  rcases hπ with hπ | hπ | hπ | hπ | hπ | hπ
  · rw [hπ]
    have hg : g 0 = f p0 := by simp [g]
    have hmem : (0 : Fin 3) ∈ I ↔ g 0 = 1 := by simp [I]
    have hmem₀ : p0.symm j ∈ I ↔ g 0 = 1 := by simpa [hp0] using hmem
    have hmem' : p0.symm j ∈ I ↔ f p0 = 1 := by simpa [hg] using hmem₀
    exact (hmem_if (p0.symm j) (f p0) hmem' (hbool p0)).symm
  · rw [hπ]
    have hg : g 1 = f p1 := by simp [g]
    have hmem : (1 : Fin 3) ∈ I ↔ g 1 = 1 := by simp [I]
    have hmem₁ : p1.symm j ∈ I ↔ g 1 = 1 := by simpa [hp1] using hmem
    have hmem' : p1.symm j ∈ I ↔ f p1 = 1 := by simpa [hg] using hmem₁
    exact (hmem_if (p1.symm j) (f p1) hmem' (hbool p1)).symm
  · rw [hπ]
    have hg : g 2 = f p2 := by simp [g]
    have hmem : (2 : Fin 3) ∈ I ↔ g 2 = 1 := by simp [I]
    have hmem₂ : p2.symm j ∈ I ↔ g 2 = 1 := by simpa [hp2] using hmem
    have hmem' : p2.symm j ∈ I ↔ f p2 = 1 := by simpa [hg] using hmem₂
    exact (hmem_if (p2.symm j) (f p2) hmem' (hbool p2)).symm
  · rw [hπ, ← hcol.1]
    have hg : g 0 = f p0 := by simp [g]
    have hmem : (0 : Fin 3) ∈ I ↔ g 0 = 1 := by simp [I]
    have hmem₀ : q0.symm j ∈ I ↔ g 0 = 1 := by simpa [hq0] using hmem
    have hmem' : q0.symm j ∈ I ↔ f p0 = 1 := by simpa [hg] using hmem₀
    exact (hmem_if (q0.symm j) (f p0) hmem' (hbool p0)).symm
  · rw [hπ, ← hcol.2.1]
    have hg : g 1 = f p1 := by simp [g]
    have hmem : (1 : Fin 3) ∈ I ↔ g 1 = 1 := by simp [I]
    have hmem₁ : q1.symm j ∈ I ↔ g 1 = 1 := by simpa [hq1] using hmem
    have hmem' : q1.symm j ∈ I ↔ f p1 = 1 := by simpa [hg] using hmem₁
    exact (hmem_if (q1.symm j) (f p1) hmem' (hbool p1)).symm
  · rw [hπ, ← hcol.2.2]
    have hg : g 2 = f p2 := by simp [g]
    have hmem : (2 : Fin 3) ∈ I ↔ g 2 = 1 := by simp [I]
    have hmem₂ : q2.symm j ∈ I ↔ g 2 = 1 := by simpa [hq2] using hmem
    have hmem' : q2.symm j ∈ I ↔ f p2 = 1 := by simpa [hg] using hmem₂
    exact (hmem_if (q2.symm j) (f p2) hmem' (hbool p2)).symm

/-- The `n = 3` case of the Ellis–Friedgut–Pilpel classification. -/
theorem eq_rowIndicator_or_colIndicator_three
    (f : Equiv.Perm (Fin 3) → ℝ)
    (hf : IsBooleanDegreeOne (entryIndicator 3) f) :
    (∃ (i : Fin 3) (J : Finset (Fin 3)), f = fun π => if π i ∈ J then (1 : ℝ) else 0) ∨
    (∃ (j : Fin 3) (I : Finset (Fin 3)), f = fun π => if π⁻¹ j ∈ I then (1 : ℝ) else 0) := by
  let r : Equiv.Perm (Fin 3) := Equiv.refl (Fin 3)
  let a : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2
  let c : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
  let d : Equiv.Perm (Fin 3) := (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)
  let e : Equiv.Perm (Fin 3) := (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)
  have hrep : ∀ π : Equiv.Perm (Fin 3), π = r ∨ π = a ∨ π = b ∨ π = c ∨ π = d ∨ π = e := by
    intro π
    simpa [r, a, b, c, d, e] using perm_fin_three_eq_cases π
  have hpar : f r + f d + f e = f a + f b + f c := by
    simpa [r, a, b, c, d, e] using parity_relation_three f hf
  have hbool : ∀ π : Equiv.Perm (Fin 3), f π = 0 ∨ f π = 1 := hf.1
  have hpat := boolean_six_pattern (f r) (f a) (f b) (f c) (f d) (f e)
    (hbool r) (hbool a) (hbool b) (hbool c) (hbool d) (hbool e) hpar
  rcases hpat with hR0 | hR1 | hR2 | hC0 | hC1 | hC2
  · right
    refine ⟨0, ?_⟩
    exact column_indicator_of_pair_equalities f 0 r a b c d e hrep hR0 hbool
      (by decide)
      (by decide)
      (by decide)
      (by decide)
      (by decide)
      (by decide)
  · right
    refine ⟨1, ?_⟩
    have hrep1 : ∀ π : Equiv.Perm (Fin 3), π = a ∨ π = r ∨ π = c ∨ π = e ∨ π = b ∨ π = d := by
      intro π
      rcases hrep π with h | h | h | h | h | h <;> simp only [h, eq_self_iff_true, true_or, or_true]
    exact column_indicator_of_pair_equalities f 1 a r c e b d hrep1
      ⟨hR1.2.1, hR1.1, hR1.2.2⟩ hbool
      (by decide)
      (by decide)
      (by decide)
      (by decide)
      (by decide)
      (by decide)
  · right
    refine ⟨2, ?_⟩
    have hrep2 : ∀ π : Equiv.Perm (Fin 3), π = b ∨ π = c ∨ π = r ∨ π = d ∨ π = e ∨ π = a := by
      intro π
      rcases hrep π with h | h | h | h | h | h <;> simp only [h, eq_self_iff_true, true_or, or_true]
    exact column_indicator_of_pair_equalities f 2 b c r d e a hrep2
      ⟨hR2.2.1, hR2.2.2, hR2.1⟩ hbool
      (by decide)
      (by decide)
      (by decide)
      (by decide)
      (by decide)
      (by decide)
  · left
    have hrep0 : ∀ π : Equiv.Perm (Fin 3), π = r ∨ π = a ∨ π = b ∨ π = c ∨ π = e ∨ π = d := by
      intro π
      rcases hrep π with h | h | h | h | h | h <;> simp only [h, eq_self_iff_true, true_or, or_true]
    exact row_indicator_of_pair_equalities f r a b c e d hrep0 hC0 hbool 0
      (by decide)
      (by decide)
      (by decide)
      (by decide)
      (by decide)
      (by decide)
  · left
    have hrep1 : ∀ π : Equiv.Perm (Fin 3), π = a ∨ π = r ∨ π = c ∨ π = d ∨ π = b ∨ π = e := by
      intro π
      rcases hrep π with h | h | h | h | h | h <;> simp only [h, eq_self_iff_true, true_or, or_true]
    exact row_indicator_of_pair_equalities f a r c d b e hrep1
      ⟨hC1.2.1, hC1.1, hC1.2.2⟩ hbool 1
      (by decide)
      (by decide)
      (by decide)
      (by decide)
      (by decide)
      (by decide)
  · left
    have hrep2 : ∀ π : Equiv.Perm (Fin 3), π = b ∨ π = c ∨ π = r ∨ π = e ∨ π = d ∨ π = a := by
      intro π
      rcases hrep π with h | h | h | h | h | h <;> simp only [h, eq_self_iff_true, true_or, or_true]
    exact row_indicator_of_pair_equalities f b c r e d a hrep2
      ⟨hC2.2.1, hC2.2.2, hC2.1⟩ hbool 2
      (by decide)
      (by decide)
      (by decide)
      (by decide)
      (by decide)
      (by decide)

end

end SymmGroup

end Grassmann.DegreeOne
