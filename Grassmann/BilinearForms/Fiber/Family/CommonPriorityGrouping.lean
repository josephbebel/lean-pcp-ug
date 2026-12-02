import Grassmann.BilinearForms.Fiber.Family.CommonFamilyGrouping

/-! Exact signed P-priority partition, with the Q-only exclusion retained. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

def tensorCommonQOnlyFamilyConvolution {p q r : ℕ} (f : TensorSpace p q r → ℝ)
    (v : Fin q → F2) (a a' : NonzeroVector p) (X : TensorSpace p q r) : ℝ :=
  ∑ b : NonzeroVector q, ∑ b' : NonzeroVector q,
    if b.val + b'.val = v ∧ tensorCommonQCofactor X a.val a'.val b.val b'.val ∧
        ¬ tensorCommonPCofactor X a.val a'.val b.val b'.val then
      tensorSoftStripPairConvolution f (a,b) (a',b') X else 0

/-- The unique binary sum label is nonzero exactly for distinct factors. -/
theorem nonzeroVector_add_ne_zero_iff {n : ℕ} (a a' : NonzeroVector n) :
    a.val + a'.val ≠ 0 ↔ a ≠ a' := by
  have he : a.val + a'.val = 0 ↔ a = a' := by
    constructor
    · intro h
      apply Subtype.ext
      funext i
      exact (f2_add_eq_zero_iff_eq _ _).mp (congrFun h i)
    · intro h
      subst a'
      funext i
      exact f2_add_self _
  exact not_congr he

/-- HR3.14: all P-priority pairs are assigned to their unique full family. -/
theorem tensorCommonPFamilyConvolution_sum_labels {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (X : TensorSpace p q r) :
    (∑ u : Fin p → F2, ∑ b : NonzeroVector q, ∑ b' : NonzeroVector q,
      if u ≠ 0 ∧ b ≠ b' then tensorCommonPFamilyConvolution f u b b' X else 0) =
    ∑ a : NonzeroVector p, ∑ a' : NonzeroVector p,
      ∑ b : NonzeroVector q, ∑ b' : NonzeroVector q,
        if a ≠ a' ∧ b ≠ b' ∧ tensorCommonPCofactor X a.val a'.val b.val b'.val then
          tensorSoftStripPairConvolution f (a,b) (a',b') X else 0 := by
  have hexpand (u : Fin p → F2) (b b' : NonzeroVector q) :
      (if u ≠ 0 ∧ b ≠ b' then tensorCommonPFamilyConvolution f u b b' X else 0) =
      ∑ a : NonzeroVector p, ∑ a' : NonzeroVector p,
        if a.val + a'.val = u then
          if u ≠ 0 ∧ b ≠ b' ∧ tensorCommonPCofactor X a.val a'.val b.val b'.val then
            tensorSoftStripPairConvolution f (a,b) (a',b') X else 0
        else 0 := by
    by_cases h : u ≠ 0 ∧ b ≠ b'
    · rw [ite_eq_left h]
      unfold tensorCommonPFamilyConvolution
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro a' _
      by_cases hs : a.val + a'.val = u <;>
        by_cases hc : tensorCommonPCofactor X a.val a'.val b.val b'.val <;>
        simp [hs, hc, h.1, h.2]
    · simp only [h, ite_false]
      apply Eq.symm
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro a' _
      have hh : ¬(u ≠ 0 ∧ b ≠ b' ∧ tensorCommonPCofactor X a.val a'.val b.val b'.val) :=
        fun hh => h ⟨hh.1, hh.2.1⟩
      simp [hh]
  simp_rw [hexpand]
  simp_rw [Finset.sum_comm (γ := NonzeroVector q) (α := NonzeroVector p)]
  simp_rw [Finset.sum_comm (γ := Fin p → F2) (α := NonzeroVector p),
    Finset.sum_comm (γ := Fin p → F2) (α := NonzeroVector q)]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro a' _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro b' _
  simp [nonzeroVector_add_ne_zero_iff]

/-- HR3.18: the Q-only label preserves the split-dependent P exclusion. -/
theorem tensorCommonQOnlyFamilyConvolution_sum_labels {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (X : TensorSpace p q r) :
    (∑ v : Fin q → F2, ∑ a : NonzeroVector p, ∑ a' : NonzeroVector p,
      if v ≠ 0 ∧ a ≠ a' then tensorCommonQOnlyFamilyConvolution f v a a' X else 0) =
    ∑ a : NonzeroVector p, ∑ a' : NonzeroVector p,
      ∑ b : NonzeroVector q, ∑ b' : NonzeroVector q,
        if a ≠ a' ∧ b ≠ b' ∧ tensorCommonQCofactor X a.val a'.val b.val b'.val ∧
            ¬ tensorCommonPCofactor X a.val a'.val b.val b'.val then
          tensorSoftStripPairConvolution f (a,b) (a',b') X else 0 := by
  have hexpand (v : Fin q → F2) (a a' : NonzeroVector p) :
      (if v ≠ 0 ∧ a ≠ a' then tensorCommonQOnlyFamilyConvolution f v a a' X else 0) =
      ∑ b : NonzeroVector q, ∑ b' : NonzeroVector q,
        if b.val + b'.val = v then
          if v ≠ 0 ∧ a ≠ a' ∧ tensorCommonQCofactor X a.val a'.val b.val b'.val ∧
              ¬ tensorCommonPCofactor X a.val a'.val b.val b'.val then
            tensorSoftStripPairConvolution f (a,b) (a',b') X else 0
        else 0 := by
    by_cases h : v ≠ 0 ∧ a ≠ a'
    · rw [ite_eq_left h]
      unfold tensorCommonQOnlyFamilyConvolution
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro b' _
      by_cases hs : b.val + b'.val = v <;>
        by_cases hQ : tensorCommonQCofactor X a.val a'.val b.val b'.val <;>
        by_cases hP : tensorCommonPCofactor X a.val a'.val b.val b'.val <;>
        simp [hs, hQ, hP, h.1, h.2]
    · simp only [h, ite_false]
      apply Eq.symm
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro b' _
      have hh : ¬(v ≠ 0 ∧ a ≠ a' ∧ tensorCommonQCofactor X a.val a'.val b.val b'.val ∧
          ¬ tensorCommonPCofactor X a.val a'.val b.val b'.val) := fun hh => h ⟨hh.1, hh.2.1⟩
      simp [hh]
  simp_rw [hexpand]
  simp_rw [Finset.sum_comm (γ := Fin q → F2) (α := NonzeroVector p),
    Finset.sum_comm (γ := Fin q → F2) (α := NonzeroVector q)]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro a' _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro b' _
  simp [nonzeroVector_add_ne_zero_iff, and_comm, and_left_comm, and_assoc]

/-- The complete distinct-factor coefficient is exactly P-priority plus
Q-only plus neither-common, before any absolute value or square. -/
theorem tensorSoftStripPairConvolution_common_priority_partition {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (X : TensorSpace p q r) :
    (∑ s : NonzeroVector p × NonzeroVector q,
      ∑ t : NonzeroVector p × NonzeroVector q,
        if s.1 ≠ t.1 ∧ s.2 ≠ t.2 then tensorSoftStripPairConvolution f s t X else 0) =
      (∑ u : Fin p → F2, ∑ b : NonzeroVector q, ∑ b' : NonzeroVector q,
        if u ≠ 0 ∧ b ≠ b' then tensorCommonPFamilyConvolution f u b b' X else 0) +
      (∑ v : Fin q → F2, ∑ a : NonzeroVector p, ∑ a' : NonzeroVector p,
        if v ≠ 0 ∧ a ≠ a' then tensorCommonQOnlyFamilyConvolution f v a a' X else 0) +
      (∑ s : NonzeroVector p × NonzeroVector q,
        ∑ t : NonzeroVector p × NonzeroVector q,
          if s.1 ≠ t.1 ∧ s.2 ≠ t.2 ∧
            ¬ tensorCommonPCofactor X s.1.val t.1.val s.2.val t.2.val ∧
            ¬ tensorCommonQCofactor X s.1.val t.1.val s.2.val t.2.val then
            tensorSoftStripPairConvolution f s t X else 0) := by
  rw [tensorCommonPFamilyConvolution_sum_labels, tensorCommonQOnlyFamilyConvolution_sum_labels]
  simp only [Fintype.sum_prod_type]
  simp_rw [Finset.sum_comm (γ := NonzeroVector q) (α := NonzeroVector p)]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro a' _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro b' _
  by_cases ha : a = a' <;> by_cases hb : b = b' <;>
    by_cases hP : tensorCommonPCofactor X a.val a'.val b.val b'.val <;>
    by_cases hQ : tensorCommonQCofactor X a.val a'.val b.val b'.val <;>
    simp [ha, hb, hP, hQ]

end Grassmann.BilinearForms
