import Probability.Average.Basic
import Grassmann.BilinearForms.Fiber.Cofactor.CofactorOutputCosets
import Grassmann.BilinearForms.Fiber.Cofactor.ElevatedCommonCofactorResolution

/-! Part I, equation 6.2: orthogonal output packets indexed by actual cofactor classes. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- The complete signed rank-five-or-higher cofactor sum in one quotient class. -/
def fixedCofactorClassProduct {p q r : ℕ} (xi : Fin p → F2)
    (b b' : NonzeroVector q) (f : TensorSpace p q r → ℝ)
    (c : MatrixSpace q r ⧸ cofactorColumnPairSpace b.val b'.val)
    (x : TensorSpace p q r) : ℝ :=
  ∑ B : MatrixSpace q r, if 5 ≤ B.rank ∧ Submodule.Quotient.mk B = c then
    fixedCofactorShiftProduct B xi b b' f x else 0

/-- Partitioning by the actual quotient label preserves every signed cofactor term. -/
theorem sum_fixedCofactorClassProduct {p q r : ℕ} (xi : Fin p → F2)
    (b b' : NonzeroVector q) (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) :
    (∑ c : MatrixSpace q r ⧸ cofactorColumnPairSpace b.val b'.val,
      fixedCofactorClassProduct xi b b' f c x) =
    ∑ B : MatrixSpace q r, if 5 ≤ B.rank then fixedCofactorShiftProduct B xi b b' f x else 0 := by
  unfold fixedCofactorClassProduct
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  by_cases hB : 5 ≤ B.rank <;> simp [hB]

/-- Distinct cofactor classes have disjoint actual Fourier support, although
all interference inside an individual class remains present. -/
theorem fixedCofactorClassProduct_coefficient_disjoint {p q r : ℕ}
    (xi : Fin p → F2) (hxi : xi ≠ 0) (b b' : NonzeroVector q)
    (f : TensorSpace p q r → ℝ)
    (c d : MatrixSpace q r ⧸ cofactorColumnPairSpace b.val b'.val) (hcd : c ≠ d)
    (X : TensorSpace p q r)
    (hc : tensorFourierCoeff (fixedCofactorClassProduct xi b b' f c) X ≠ 0) :
    tensorFourierCoeff (fixedCofactorClassProduct xi b b' f d) X = 0 := by
  unfold fixedCofactorClassProduct at hc ⊢
  rw [tensorFourierCoeff_sum] at hc ⊢
  obtain ⟨B, _, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hBg : 5 ≤ B.rank ∧ Submodule.Quotient.mk B = c := by
    by_contra hn
    simp [hn, tensorFourierCoeff, matrixFourierCoeff, Probability.avg] at hB
  simp only [hBg] at hB
  apply Finset.sum_eq_zero
  intro D _
  by_cases hDg : 5 ≤ D.rank ∧ Submodule.Quotient.mk D = d
  · simp only [hDg]
    apply fixedCofactorShiftProduct_cofactorClass_disjoint xi hxi b b' B D _ f X hB
    intro hBD
    have hneg : -D = D := by
      ext j k
      exact CharTwo.neg_eq _
    have hclass : (Submodule.Quotient.mk B :
        MatrixSpace q r ⧸ cofactorColumnPairSpace b.val b'.val) = Submodule.Quotient.mk D := by
      apply (Submodule.Quotient.eq _).mpr
      rw [sub_eq_add_neg, hneg]
      exact hBD
    exact hcd (hBg.2.symm.trans (hclass.trans hDg.2))
  · simp [hDg, tensorFourierCoeff, matrixFourierCoeff, Probability.avg]

/-- Equation6.2 with any fixed output-frequency guard; squares retain their
complete signed sums within each actual quotient class. -/
theorem fixedCofactorClass_guarded_energy {p q r : ℕ}
    (xi : Fin p → F2) (hxi : xi ≠ 0) (b b' : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) (Omega : Finset (TensorSpace p q r)) :
    (∑ X ∈ Omega, tensorFourierCoeff (fun x => ∑ B : MatrixSpace q r,
      if 5 ≤ B.rank then fixedCofactorShiftProduct B xi b b' f x else 0) X ^ 2) =
    ∑ c : MatrixSpace q r ⧸ cofactorColumnPairSpace b.val b'.val,
      ∑ X ∈ Omega, tensorFourierCoeff (fixedCofactorClassProduct xi b b' f c) X ^ 2 := by
  have hsum := funext (sum_fixedCofactorClassProduct xi b b' f)
  rw [← hsum]
  simp_rw [tensorFourierCoeff_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single c, pow_two]
  · intro d _ hdc
    by_cases hc : tensorFourierCoeff (fixedCofactorClassProduct xi b b' f c) X = 0
    · simp [hc]
    · rw [fixedCofactorClassProduct_coefficient_disjoint xi hxi b b' f c d hdc.symm X hc]
      simp
  · simp

/-- Unguarded physical Parseval form of equation6.2. -/
theorem fixedCofactorClass_energy {p q r : ℕ}
    (xi : Fin p → F2) (hxi : xi ≠ 0) (b b' : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) :
    Probability.avg (fun x => (∑ B : MatrixSpace q r,
      if 5 ≤ B.rank then fixedCofactorShiftProduct B xi b b' f x else 0)^2) =
    ∑ c : MatrixSpace q r ⧸ cofactorColumnPairSpace b.val b'.val,
      Probability.avg (fun x => fixedCofactorClassProduct xi b b' f c x ^ 2) := by
  simp_rw [tensorFourier_parseval]
  exact fixedCofactorClass_guarded_energy xi hxi b b' f Finset.univ

/-- The original common-P family has exactly the guarded energy of its
complete signed cofactor classes, as in equations5.3 and6.2. -/
theorem elevated_commonP_family_guarded_class_energy {p q r : ℕ}
    (xi : Fin p → F2) (hxi : xi ≠ 0) (b b' : NonzeroVector q) (hbb : b ≠ b')
    (f : TensorSpace p q r → ℝ) (Omega : Finset (TensorSpace p q r)) :
    (∑ X ∈ Omega, tensorFourierCoeff
      (tensorSubmoduleProjection (tensorCommonPFamilySpace xi b b')
        (fun y => ∑ a : Fin p → F2,
          elevatedSoftTensorProjection 5 Finset.univ
            (tensorSubmoduleProjection (tensorStrip a b.val) f) y *
          elevatedSoftTensorProjection 5 Finset.univ
            (tensorSubmoduleProjection (tensorStrip (a + xi) b'.val) f) y)) X ^ 2) =
    ∑ c : MatrixSpace q r ⧸ cofactorColumnPairSpace b.val b'.val,
      ∑ X ∈ Omega, tensorFourierCoeff (fixedCofactorClassProduct xi b b' f c) X ^ 2 := by
  rw [funext (elevated_commonP_family_resolution xi hxi b b' hbb f)]
  exact fixedCofactorClass_guarded_energy xi hxi b b' f Omega

/-- Physical L2 form of equation6.2 for the original projected common-P
family, with all interference inside each cofactor class retained. -/
theorem elevated_commonP_family_class_energy {p q r : ℕ}
    (xi : Fin p → F2) (hxi : xi ≠ 0) (b b' : NonzeroVector q) (hbb : b ≠ b')
    (f : TensorSpace p q r → ℝ) :
    Probability.avg (fun x =>
      (tensorSubmoduleProjection (tensorCommonPFamilySpace xi b b')
        (fun y => ∑ a : Fin p → F2,
          elevatedSoftTensorProjection 5 Finset.univ
            (tensorSubmoduleProjection (tensorStrip a b.val) f) y *
          elevatedSoftTensorProjection 5 Finset.univ
            (tensorSubmoduleProjection (tensorStrip (a + xi) b'.val) f) y) x) ^ 2) =
    ∑ c : MatrixSpace q r ⧸ cofactorColumnPairSpace b.val b'.val,
      Probability.avg (fun x => fixedCofactorClassProduct xi b b' f c x ^ 2) := by
  simp_rw [tensorFourier_parseval]
  exact elevated_commonP_family_guarded_class_energy xi hxi b b' hbb f Finset.univ

end Grassmann.BilinearForms
