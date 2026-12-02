import Grassmann.BilinearForms.Fiber.Cofactor.FixedCofactorShiftEnergy

/-! Part I, equation (6.1): exact fixed-cofactor output classes. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical

/-- QR cofactors supported on the two fixed Q directions. -/
def cofactorColumnPairSpace {q r : ℕ} (b b' : Fin q → F2) :
    Submodule F2 (MatrixSpace q r) where
  carrier := {B | ∃ z z' : Fin r → F2,
    B = outerProduct b z + outerProduct b' z'}
  zero_mem' := ⟨0, 0, by ext j k; simp⟩
  add_mem' := by
    rintro B D ⟨z, z', rfl⟩ ⟨w, w', rfl⟩
    refine ⟨z + w, z' + w', ?_⟩
    ext j k
    simp [outerProduct, mul_add]
    ring
  smul_mem' := by
    rintro c B ⟨z, z', rfl⟩
    refine ⟨c • z, c • z', ?_⟩
    ext j k
    simp [outerProduct]
    ring

/-- A first-factor tensor of a two-column cofactor belongs to the matching
sum of tensor column spaces. -/
theorem tensorOfU_mem_twoColumns_of_mem_cofactorColumnPairSpace {p q r : ℕ}
    (xi : Fin p → F2) (b b' : Fin q → F2) (B : MatrixSpace q r)
    (hB : B ∈ cofactorColumnPairSpace b b') :
    tensorOfU xi B ∈ tensorStrip 0 b ⊔ tensorStrip 0 b' := by
  obtain ⟨z, z', rfl⟩ := hB
  rw [show tensorOfU xi (outerProduct b z + outerProduct b' z') =
      tensorOfU xi (outerProduct b z) + tensorOfU xi (outerProduct b' z') by
    ext i j k
    simp [tensorOfU, outerProduct, mul_add]]
  apply Submodule.add_mem
  · apply Submodule.mem_sup_left
    apply (mem_tensorStrip_column_iff _ _).mpr
    refine ⟨outerProduct xi z, ?_⟩
    ext i j k
    simp [tensorOfU, tensorOfV, outerProduct]
    ring
  · apply Submodule.mem_sup_right
    apply (mem_tensorStrip_column_iff _ _).mpr
    refine ⟨outerProduct xi z', ?_⟩
    ext i j k
    simp [tensorOfU, tensorOfV, outerProduct]
    ring

/-- For a nonzero first-factor shift, two fixed-cofactor affine output cosets
intersect exactly when the cofactors differ by the two column directions. -/
theorem fixedCofactor_outputCosets_intersect_iff {p q r : ℕ}
    (xi : Fin p → F2) (hxi : xi ≠ 0) (b b' : NonzeroVector q)
    (B D : MatrixSpace q r) :
    (∃ X : TensorSpace p q r,
      X + tensorOfU xi B ∈ tensorStrip 0 b.val ⊔ tensorStrip 0 b'.val ∧
      X + tensorOfU xi D ∈ tensorStrip 0 b.val ⊔ tensorStrip 0 b'.val) ↔
      B + D ∈ cofactorColumnPairSpace b.val b'.val := by
  have hself (X : TensorSpace p q r) : X + X = 0 := by
    ext i j k
    exact f2_add_self _
  constructor
  · rintro ⟨X, hB, hD⟩
    have hsum := (tensorStrip (r := r) 0 b.val ⊔ tensorStrip 0 b'.val).add_mem hB hD
    have heq : (X + tensorOfU xi B) + (X + tensorOfU xi D) =
        tensorOfU xi (B + D) := by
      ext i j k
      simp [tensorOfU]
      ring_nf
      simp only [mul_two, f2_add_self, zero_add]
    rw [heq] at hsum
    obtain ⟨Y, hY, Z, hZ, hYZ⟩ := Submodule.mem_sup.mp hsum
    obtain ⟨C, rfl⟩ := (mem_tensorStrip_column_iff _ _).mp hY
    obtain ⟨C', rfl⟩ := (mem_tensorStrip_column_iff _ _).mp hZ
    obtain ⟨i, hi⟩ : ∃ i, xi i ≠ 0 := by
      by_contra hn
      apply hxi
      funext i
      exact not_ne_iff.mp (not_exists.mp hn i)
    have hi1 : xi i = 1 := (f2_eq_zero_or_one (xi i)).resolve_left hi
    refine ⟨C i, C' i, ?_⟩
    ext j k
    have he := congrFun (congrFun (congrFun hYZ i) j) k
    change b.val j * C i k + b'.val j * C' i k = xi i * (B j k + D j k) at he
    rw [hi1, one_mul] at he
    change B j k + D j k = b.val j * C i k + b'.val j * C' i k
    exact he.symm
  · intro hBD
    refine ⟨tensorOfU xi B, ?_, ?_⟩
    · have hz : tensorOfU xi B + tensorOfU xi B = 0 := hself _
      rw [hz]
      exact Submodule.zero_mem _
    · have hm := tensorOfU_mem_twoColumns_of_mem_cofactorColumnPairSpace xi b.val b'.val
        (B + D) hBD
      have heq : tensorOfU xi B + tensorOfU xi D = tensorOfU xi (B + D) := by
        ext i j k
        simp [tensorOfU, mul_add]
      rw [heq]
      exact hm

/-- Cofactors in different quotient classes have disjoint actual shifted
product Fourier supports. -/
theorem fixedCofactorShiftProduct_cofactorClass_disjoint {p q r : ℕ}
    (xi : Fin p → F2) (hxi : xi ≠ 0) (b b' : NonzeroVector q)
    (B D : MatrixSpace q r)
    (hclass : B + D ∉ cofactorColumnPairSpace b.val b'.val)
    (f : TensorSpace p q r → ℝ) (X : TensorSpace p q r)
    (hB : tensorFourierCoeff (fixedCofactorShiftProduct B xi b b' f) X ≠ 0) :
    tensorFourierCoeff (fixedCofactorShiftProduct D xi b b' f) X = 0 := by
  by_contra hD
  apply hclass
  rw [← fixedCofactor_outputCosets_intersect_iff xi hxi b b' B D]
  exact ⟨X, fixedCofactorShiftProduct_coefficient_support B xi b b' f X hB,
    fixedCofactorShiftProduct_coefficient_support D xi b b' f X hD⟩

end Grassmann.BilinearForms
