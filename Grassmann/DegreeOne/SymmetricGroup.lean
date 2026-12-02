import ForMathlib.LinearAlgebra.AssignmentSupport
import Grassmann.DegreeOne.SmallSymmetricGroups

/-!
# Boolean degree-one functions on the symmetric group

We prove the permutation-matrix form of the Ellis–Friedgut–Pilpel theorem
cited as Theorem 7.2 by Filmus and Ihringer. The proof follows the
successive removal of positive 1-cosets in Corollary 2 of [EFP].

[EFP]: https://arxiv.org/pdf/1011.3342#page=40
-/

namespace Grassmann.DegreeOne.SymmGroup

open Finset ForMathlib

noncomputable section

variable {n : ℕ}

lemma exists_assignmentCost_eq {f : Equiv.Perm (Fin n) → ℝ} (hn : 0 < n)
    (hf : IsBooleanDegreeOne (entryIndicator n) f) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, ∀ π, assignmentCost A π = f π := by
  classical
  obtain ⟨c, a, ha⟩ := hf.2
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨fun i j => a (i, j) + if i = i₀ then c else 0, fun π => ?_⟩
  rw [ha π, Fintype.sum_prod_type]
  simp only [assignmentCost, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
    entryIndicator, mul_ite, mul_one, mul_zero, sum_ite_eq]
  exact add_comm _ _

/-- Two entries in distinct rows and columns can occur in one permutation. -/
lemma exists_perm_two_entries {ι : Type*} [DecidableEq ι] {i i' j j' : ι}
    (hi : i ≠ i') (hj : j ≠ j') :
    ∃ π : Equiv.Perm ι, π i = j ∧ π i' = j' := by
  let σ := Equiv.swap i j
  have hs : σ i = j := Equiv.swap_apply_left _ _
  have hσ : σ i' ≠ j := fun h => hi (σ.injective (hs.trans h.symm))
  refine ⟨σ.trans (Equiv.swap (σ i') j'), ?_, ?_⟩
  · change Equiv.swap (σ i') j' (σ i) = j
    rw [hs, Equiv.swap_apply_of_ne_of_ne hσ.symm hj]
  · exact Equiv.swap_apply_left _ _

/-- Removing a 1-coset from the support preserves Boolean degree one. -/
lemma sub_entryIndicator_of_eq_one {f : Equiv.Perm (Fin n) → ℝ}
    (hf : IsBooleanDegreeOne (entryIndicator n) f) (p : Fin n × Fin n)
    (hp : ∀ π : Equiv.Perm (Fin n), π p.1 = p.2 → f π = 1) :
    IsBooleanDegreeOne (entryIndicator n) (fun π => f π - entryIndicator n p π) := by
  classical
  refine ⟨?_, ?_⟩
  · intro π
    by_cases h : π p.1 = p.2
    · simp [entryIndicator, h, hp π h]
    · simpa only [entryIndicator, ite_eq_right h, sub_zero] using hf.1 π
  · obtain ⟨c, a, ha⟩ := hf.2
    refine ⟨c, fun q => a q - if q = p then 1 else 0, fun π => ?_⟩
    simp only [ha π, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true]
    ring

/-- The support of a Boolean degree-one function is a union of disjoint
1-cosets. Two different entries indexing these cosets share a row or a column. -/
theorem exists_disjoint_entry_cover (hn : 0 < n) (f : Equiv.Perm (Fin n) → ℝ)
    (hf : IsBooleanDegreeOne (entryIndicator n) f) :
    ∃ S : Finset (Fin n × Fin n),
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 = q.1 ∨ p.2 = q.2) ∧
      ∀ π : Equiv.Perm (Fin n), f π = 1 ↔ ∃ p ∈ S, π p.1 = p.2 := by
  classical
  let support (g : Equiv.Perm (Fin n) → ℝ) := univ.filter fun π => g π = 1
  generalize hsize : (support f).card = m
  induction m using Nat.strong_induction_on generalizing f with
  | ind m ih =>
    by_cases hnonempty : (support f).Nonempty
    · obtain ⟨π, hπ⟩ := hnonempty
      have hπ₁ : f π = 1 := (mem_filter.mp hπ).2
      obtain ⟨A, hA⟩ := exists_assignmentCost_eq hn hf
      have hnonneg (ρ : Equiv.Perm (Fin n)) : 0 ≤ assignmentCost A ρ := by
        rw [hA]
        rcases hf.1 ρ with h | h <;> simp [h]
      obtain ⟨i, hi⟩ := exists_forcedEntry_of_assignmentCost_pos A hnonneg π
        (by rw [hA, hπ₁]; exact zero_lt_one)
      let p : Fin n × Fin n := (i, π i)
      have hp (ρ : Equiv.Perm (Fin n)) (hρ : ρ p.1 = p.2) : f ρ = 1 := by
        have hpos := hi ρ hρ
        rw [hA] at hpos
        exact (hf.1 ρ).resolve_left hpos.ne'
      let g := fun ρ => f ρ - entryIndicator n p ρ
      have hg := sub_entryIndicator_of_eq_one hf p hp
      have strictlySmaller : support g ⊂ support f := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro ρ hρ
          have hg₁ : g ρ = 1 := (mem_filter.mp hρ).2
          apply mem_filter.mpr
          refine ⟨mem_univ _, ?_⟩
          by_cases h : ρ p.1 = p.2
          · simp [g, entryIndicator, h, hp ρ h] at hg₁
          · simpa [g, entryIndicator, h] using hg₁
        · intro he
          have hm : π ∈ support g := he.symm ▸ hπ
          have hg₁ : g π = 1 := (mem_filter.mp hm).2
          simp [g, entryIndicator, p, hπ₁] at hg₁
      obtain ⟨S, hpair, hcover⟩ :=
        ih (support g).card (hsize ▸ card_lt_card strictlySmaller) g hg rfl
      have hcompatible (q : Fin n × Fin n) (hq : q ∈ S) :
          p.1 = q.1 ∨ p.2 = q.2 := by
        by_contra! hmiss
        obtain ⟨ρ, hpρ, hqρ⟩ := exists_perm_two_entries hmiss.1 hmiss.2
        have hg₁ : g ρ = 1 := (hcover ρ).2 ⟨q, hq, hqρ⟩
        simp [g, entryIndicator, hpρ, hp ρ hpρ] at hg₁
      refine ⟨insert p S, ?_, ?_⟩
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | ha
        · exact hcompatible b (mem_of_mem_insert_of_ne hb hab.symm)
        · rcases mem_insert.mp hb with rfl | hb
          · exact (hcompatible a ha).imp Eq.symm Eq.symm
          · exact hpair a ha b hb hab
      · intro ρ
        by_cases h : ρ p.1 = p.2
        · exact ⟨fun _ => ⟨p, mem_insert_self _ _, h⟩, fun _ => hp ρ h⟩
        · have hgf : g ρ = f ρ := by simp [g, entryIndicator, h]
          rw [← hgf, hcover ρ]
          constructor
          · rintro ⟨q, hq, hqρ⟩
            exact ⟨q, mem_insert_of_mem hq, hqρ⟩
          · rintro ⟨q, hq, hqρ⟩
            rcases mem_insert.mp hq with rfl | hq
            · exact (h hqρ).elim
            · exact ⟨q, hq, hqρ⟩
    · refine ⟨∅, by simp, fun ρ => ?_⟩
      simp only [not_nonempty_iff_eq_empty] at hnonempty
      simp only [notMem_empty, false_and, exists_false, iff_false]
      intro h
      have : ρ ∈ support f := mem_filter.mpr ⟨mem_univ _, h⟩
      simp [hnonempty] at this

/-- Boolean degree one on a nonempty symmetric group is a row or column indicator. -/
theorem eq_rowIndicator_or_colIndicator_of_isBooleanDegreeOne (hn : 0 < n)
    (f : Equiv.Perm (Fin n) → ℝ) (hf : IsBooleanDegreeOne (entryIndicator n) f) :
    (∃ (i : Fin n) (J : Finset (Fin n)), f = fun π => if π i ∈ J then (1 : ℝ) else 0) ∨
    (∃ (j : Fin n) (I : Finset (Fin n)), f = fun π => if π⁻¹ j ∈ I then (1 : ℝ) else 0) := by
  classical
  obtain ⟨S, hpair, hcover⟩ := exists_disjoint_entry_cover hn f hf
  have hline : (∃ i, ∀ p ∈ S, p.1 = i) ∨ ∃ j, ∀ p ∈ S, p.2 = j := by
    by_cases hrow : ∃ i, ∀ p ∈ S, p.1 = i
    · exact Or.inl hrow
    · right
      push Not at hrow
      obtain ⟨p, hp, _⟩ := hrow (⟨0, hn⟩ : Fin n)
      obtain ⟨q, hq, hqp⟩ := hrow p.1
      have hpq : p.2 = q.2 :=
        (hpair p hp q hq (fun h => hqp (congrArg Prod.fst h).symm)).resolve_left hqp.symm
      refine ⟨p.2, fun r hr => ?_⟩
      by_cases h : r.1 = p.1
      · have hrq : r.1 ≠ q.1 := by exact h.trans_ne hqp.symm
        exact ((hpair r hr q hq (fun e => hrq (congrArg Prod.fst e))).resolve_left hrq).trans hpq.symm
      · exact (hpair r hr p hp (fun e => h (congrArg Prod.fst e))).resolve_left h
  rcases hline with ⟨i, hrow⟩ | ⟨j, hcol⟩
  · left
    refine ⟨i, S.image Prod.snd, ?_⟩
    funext π
    have he : f π = 1 ↔ π i ∈ S.image Prod.snd := by
      rw [hcover, mem_image]
      constructor
      · rintro ⟨p, hp, hpπ⟩
        exact ⟨p, hp, (hrow p hp ▸ hpπ).symm⟩
      · rintro ⟨p, hp, hpπ⟩
        exact ⟨p, hp, (hrow p hp).symm ▸ hpπ.symm⟩
    by_cases h : π i ∈ S.image Prod.snd
    · simp [h, he.mpr h]
    · simp [h, (hf.1 π).resolve_right (fun h' => h (he.mp h'))]
  · right
    refine ⟨j, S.image Prod.fst, ?_⟩
    funext π
    have he : f π = 1 ↔ π⁻¹ j ∈ S.image Prod.fst := by
      rw [hcover, mem_image]
      constructor
      · rintro ⟨p, hp, hpπ⟩
        exact ⟨p, hp, π.eq_symm_apply.mpr (hpπ.trans (hcol p hp))⟩
      · rintro ⟨p, hp, hpπ⟩
        exact ⟨p, hp, (π.eq_symm_apply.mp hpπ).trans (hcol p hp).symm⟩
    by_cases h : π⁻¹ j ∈ S.image Prod.fst
    · rw [ite_eq_left h, he.mpr h]
    · rw [ite_eq_right h, (hf.1 π).resolve_right (fun h' => h (he.mp h'))]

end

end Grassmann.DegreeOne.SymmGroup
