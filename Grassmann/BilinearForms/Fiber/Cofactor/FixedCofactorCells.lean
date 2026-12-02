import Grassmann.BilinearForms.Fiber.Cofactor.FixedCofactorStarGeometry
import Grassmann.BilinearForms.Fiber.Family.CommonBilinearMoment

/-! The literal cell partition in Part I, equation (4.1). -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- An actual nonzero cofactor-label cell, excluding the zero column cofactor. -/
def fixedCofactorCell {p q r : ℕ} (B : MatrixSpace q r) (a : Fin p → F2)
    (b : NonzeroVector q) (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) : ℝ :=
  ∑ A, if a ≠ 0 ∧ A + tensorOfU a B ∈ tensorStrip 0 b.val ∧ A ≠ tensorOfU a B then
    tensorFourierCoeff f A * tensorCharacter A x else 0

/-- A nonzero bilinear cofactor preserves its literal singleton label. -/
theorem tensorOfU_fixedCofactor_injective {p q r : ℕ}
    (B : MatrixSpace q r) (hB : B ≠ 0) :
    Function.Injective (fun a : Fin p → F2 => tensorOfU a B) := by
  obtain ⟨j,k,hjk⟩ : ∃ j k, B j k ≠ 0 := by
    by_contra hn
    apply hB
    ext j k
    exact not_ne_iff.mp (not_exists.mp (not_exists.mp hn j) k)
  intro a a' hh
  ext i
  have he := congrFun (congrFun (congrFun hh i) j) k
  change a i * B j k = a' i * B j k at he
  exact mul_right_cancel₀ hjk he

/-- Directness of the fixed-cofactor and column spaces gives exactly one
nonzero label for every frequency in the centered arm. -/
theorem fixedCofactorCell_frequency_partition {p q r : ℕ}
    (B : MatrixSpace q r) (hB : 2 < B.rank) (b : NonzeroVector q) (A : TensorSpace p q r) :
    (A ∈ fixedCofactorSpace B ⊔ tensorStrip 0 b.val ∧
      A ∉ fixedCofactorSpace B ∧ A ∉ tensorStrip 0 b.val) ↔
    ∃! a : Fin p → F2,
      a ≠ 0 ∧ A + tensorOfU a B ∈ tensorStrip 0 b.val ∧ A ≠ tensorOfU a B := by
  have hself (T : TensorSpace p q r) : T+T=0 := by ext i j k; exact f2_add_self _
  have hzero (T : TensorSpace p q r) (hU : T ∈ fixedCofactorSpace B)
      (hC : T ∈ tensorStrip 0 b.val) : T=0 := by
    have hh : T ∈ fixedCofactorSpace B ⊓ tensorStrip 0 b.val := ⟨hU,hC⟩
    rw [fixedCofactorSpace_inf_column B hB b.val] at hh
    exact hh
  have hBinj := tensorOfU_fixedCofactor_injective (p := p) B
    (show B ≠ 0 by intro he; simp [he] at hB)
  have hbase (a : Fin p → F2) : tensorOfU a B ∈ fixedCofactorSpace B := ⟨a,rfl⟩
  have hzbase : tensorOfU (0 : Fin p → F2) B = 0 := by ext i j k; simp [tensorOfU]
  constructor
  · rintro ⟨hS,hU,hC⟩
    obtain ⟨u,⟨a,hu⟩,v,hv,hs⟩ := Submodule.mem_sup.mp hS
    have he : A + tensorOfU a B = v := by
      rw [← hs,hu,add_right_comm,hself,zero_add]
    have ha : a ≠ 0 := by
      intro hh
      apply hC
      rw [hh,hzbase,add_zero] at he
      exact he.symm ▸ hv
    refine ⟨a,⟨ha,he.symm ▸ hv,fun hh => hU (hh.symm ▸ hbase a)⟩,?_⟩
    intro a' ha'
    have hc : tensorOfU a' B + tensorOfU a B ∈ tensorStrip 0 b.val := by
      have hh := (tensorStrip (r := r) 0 b.val).add_mem ha'.2.1 (he.symm ▸ hv)
      have heq : (A + tensorOfU a' B) + (A + tensorOfU a B) =
          tensorOfU a' B + tensorOfU a B := by
        rw [add_add_add_comm,hself,zero_add]
      rw [heq] at hh
      exact hh
    have hh := hzero _ ((fixedCofactorSpace B).add_mem (hbase a') (hbase a)) hc
    apply hBinj
    have heq : tensorOfU a' B = tensorOfU a B := by
      have he := congrArg (fun T => T + tensorOfU a B) hh
      rw [add_assoc,hself,add_zero,zero_add] at he
      exact he
    exact heq
  · rintro ⟨a,ha,_⟩
    have hA : A = tensorOfU a B + (A + tensorOfU a B) := by
      rw [add_left_comm,hself,add_zero]
    refine ⟨?_,?_,?_⟩
    · rw [hA]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hbase a)) (Submodule.mem_sup_right ha.2.1)
    · intro hU
      have hh := hzero _ ((fixedCofactorSpace B).add_mem hU (hbase a)) ha.2.1
      apply ha.2.2
      have he := congrArg (fun T => T + tensorOfU a B) hh
      rw [add_assoc,hself,add_zero,zero_add] at he
      exact he
    · intro hC
      have hh : tensorOfU a B ∈ tensorStrip 0 b.val := by
        have he := (tensorStrip (r := r) 0 b.val).add_mem hC ha.2.1
        rw [← add_assoc,hself,zero_add] at he
        exact he
      have he := hzero _ (hbase a) hh
      exact ha.1 (hBinj (he.trans hzbase.symm))

/-- A literal nonzero cell frequency lies outside both axes of its arm. -/
theorem fixedCofactorCell_frequency_mem {p q r : ℕ}
    (B : MatrixSpace q r) (hB : 2 < B.rank) (a : Fin p → F2) (b : NonzeroVector q)
    (A : TensorSpace p q r)
    (ha : a ≠ 0 ∧ A + tensorOfU a B ∈ tensorStrip 0 b.val ∧ A ≠ tensorOfU a B) :
    A ∈ fixedCofactorSpace B ⊔ tensorStrip 0 b.val ∧
      A ∉ fixedCofactorSpace B ∧ A ∉ tensorStrip 0 b.val := by
  have hself (T : TensorSpace p q r) : T+T=0 := by ext i j k; exact f2_add_self _
  have hbase : tensorOfU a B ∈ fixedCofactorSpace B := ⟨a,rfl⟩
  have hzero (T : TensorSpace p q r) (hU : T ∈ fixedCofactorSpace B)
      (hC : T ∈ tensorStrip 0 b.val) : T=0 := by
    have hh : T ∈ fixedCofactorSpace B ⊓ tensorStrip 0 b.val := ⟨hU,hC⟩
    rw [fixedCofactorSpace_inf_column B hB b.val] at hh
    exact hh
  refine ⟨?_,?_,?_⟩
  · have he : tensorOfU a B + (A + tensorOfU a B) = A := by
      rw [add_left_comm,hself,add_zero]
    rw [← he]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hbase) (Submodule.mem_sup_right ha.2.1)
  · intro hU
    have hh := hzero _ ((fixedCofactorSpace B).add_mem hU hbase) ha.2.1
    apply ha.2.2
    have he := congrArg (fun T => T + tensorOfU a B) hh
    rw [add_assoc,hself,add_zero,zero_add] at he
    exact he
  · intro hC
    have hh : tensorOfU a B ∈ tensorStrip 0 b.val := by
      have he := (tensorStrip (r := r) 0 b.val).add_mem hC ha.2.1
      rw [← add_assoc,hself,zero_add] at he
      exact he
    have hz := hzero _ hbase hh
    obtain ⟨i,hi⟩ := exists_apply_eq_one_of_ne_zero ha.1
    have hBzero : B=0 := by
      ext j k
      have he := congrFun (congrFun (congrFun hz i) j) k
      change a i * B j k = 0 at he
      rw [hi,one_mul] at he
      exact he
    simp [hBzero] at hB

/-- Equation (4.1): the actual cells partition the centered arm with no
multiplicity and no normalization factor. -/
theorem sum_fixedCofactorCell_eq_mixed {p q r : ℕ}
    (B : MatrixSpace q r) (hB : 2 < B.rank) (b : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) :
    (∑ a : Fin p → F2, fixedCofactorCell B a b f x) =
      tensorMixedFamilyProjection (fixedCofactorSpace B) (tensorStrip 0 b.val) f x := by
  unfold fixedCofactorCell tensorMixedFamilyProjection
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : A ∈ fixedCofactorSpace B ⊔ tensorStrip 0 b.val ∧
      A ∉ fixedCofactorSpace B ∧ A ∉ tensorStrip 0 b.val
  · obtain ⟨a,ha,hunique⟩ := (fixedCofactorCell_frequency_partition B hB b A).mp hA
    rw [ite_eq_left hA,Finset.sum_eq_single a]
    · simp [ha]
    · intro a' _ hne
      have hn : ¬(a' ≠ 0 ∧ A + tensorOfU a' B ∈ tensorStrip 0 b.val ∧ A ≠ tensorOfU a' B) :=
        fun hh => hne (hunique a' hh)
      simp [hn]
    · simp
  · rw [ite_eq_right hA]
    apply Finset.sum_eq_zero
    intro a _
    have hn : ¬(a ≠ 0 ∧ A + tensorOfU a B ∈ tensorStrip 0 b.val ∧ A ≠ tensorOfU a B) :=
      fun hh => hA (fixedCofactorCell_frequency_mem B hB a b A hh)
    simp [hn]

/-- The cell retains exactly the original signed Fourier coefficient on its
literal affine window, and zero elsewhere. -/
theorem tensorFourierCoeff_fixedCofactorCell {p q r : ℕ}
    (B : MatrixSpace q r) (a : Fin p → F2) (b : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) (A : TensorSpace p q r) :
    tensorFourierCoeff (fixedCofactorCell B a b f) A =
      if a ≠ 0 ∧ A + tensorOfU a B ∈ tensorStrip 0 b.val ∧ A ≠ tensorOfU a B then
        tensorFourierCoeff f A else 0 := by
  have hchar (D : TensorSpace p q r) :
      tensorFourierCoeff (tensorCharacter D) A = if D=A then 1 else 0 := by
    unfold tensorFourierCoeff tensorCharacter
    simp [matrixFourierCoeff_character]
  rw [show fixedCofactorCell B a b f = fun x => ∑ D,
      (if a ≠ 0 ∧ D + tensorOfU a B ∈ tensorStrip 0 b.val ∧ D ≠ tensorOfU a B then
        tensorFourierCoeff f D else 0) * tensorCharacter D x by
    funext x
    simp [fixedCofactorCell,ite_mul]]
  rw [tensorFourierCoeff_sum]
  simp only [tensorFourierCoeff_const_mul,hchar]
  simp

end Grassmann.BilinearForms
