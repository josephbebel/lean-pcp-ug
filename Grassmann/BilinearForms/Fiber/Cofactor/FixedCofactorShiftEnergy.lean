import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Cofactor.FixedCofactorCells
import Grassmann.BilinearForms.Fiber.Fourier.TensorDisjointFourierEnergy
import Grassmann.BilinearForms.Fiber.Cofactor.FixedCofactorStarFiltered

/-! Part I, Theorem 4.1: the exact all-shifts fixed-cofactor identity. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- The actual cutoff-five image of one literal fixed-cofactor cell. -/
def fixedCofactorSoftCell {p q r : ℕ} (B : MatrixSpace q r) (a : Fin p → F2)
    (b : NonzeroVector q) (f : TensorSpace p q r → ℝ) : TensorSpace p q r → ℝ :=
  elevatedSoftTensorProjection 5 Finset.univ (fixedCofactorCell B a b f)

/-- The complete signed cell product at one additive first-factor shift. -/
def fixedCofactorShiftProduct {p q r : ℕ} (B : MatrixSpace q r) (xi : Fin p → F2)
    (b b' : NonzeroVector q) (f : TensorSpace p q r → ℝ)
    (x : TensorSpace p q r) : ℝ :=
  ∑ a : Fin p → F2,
    fixedCofactorSoftCell B a b f x * fixedCofactorSoftCell B (a + xi) b' f x

/-- A nonzero Fourier coefficient of a softened cell remains in its literal
affine column coset. -/
theorem fixedCofactorSoftCell_coefficient_support {p q r : ℕ}
    (B : MatrixSpace q r) (a : Fin p → F2) (b : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) (A : TensorSpace p q r)
    (hA : tensorFourierCoeff (fixedCofactorSoftCell B a b f) A ≠ 0) :
    A + tensorOfU a B ∈ tensorStrip 0 b.val := by
  rw [fixedCofactorSoftCell, tensorFourierCoeff_elevatedSoftTensorProjection] at hA
  simp only [Finset.mem_univ, ite_true] at hA
  have hc := (mul_ne_zero_iff.mp hA).2
  rw [tensorFourierCoeff_fixedCofactorCell] at hc
  split at hc
  · exact ‹a ≠ 0 ∧ A + tensorOfU a B ∈ tensorStrip 0 b.val ∧ A ≠ tensorOfU a B›.2.1
  · exact (hc rfl).elim

/-- The signed shifted product has Fourier support in the exact affine output
coset `xi tensor B + C_b + C_b'`. -/
theorem fixedCofactorShiftProduct_coefficient_support {p q r : ℕ}
    (B : MatrixSpace q r) (xi : Fin p → F2) (b b' : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) (X : TensorSpace p q r)
    (hX : tensorFourierCoeff (fixedCofactorShiftProduct B xi b b' f) X ≠ 0) :
    X + tensorOfU xi B ∈ tensorStrip 0 b.val ⊔ tensorStrip 0 b'.val := by
  unfold fixedCofactorShiftProduct at hX
  rw [tensorFourierCoeff_sum] at hX
  have ha : ∃ a : Fin p → F2,
      tensorFourierCoeff (fun x => fixedCofactorSoftCell B a b f x *
        fixedCofactorSoftCell B (a + xi) b' f x) X ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hX (Finset.sum_eq_zero (fun a _ => hn a))
  obtain ⟨a, ha⟩ := ha
  rw [tensorFourierCoeff_mul] at ha
  have hA : ∃ A : TensorSpace p q r,
      tensorFourierCoeff (fixedCofactorSoftCell B a b f) A *
        tensorFourierCoeff (fixedCofactorSoftCell B (a + xi) b' f) (A + X) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha (Finset.sum_eq_zero (fun A _ => hn A))
  obtain ⟨A, hA⟩ := hA
  have hleft := fixedCofactorSoftCell_coefficient_support B a b f A
    (mul_ne_zero_iff.mp hA).1
  have hright := fixedCofactorSoftCell_coefficient_support B (a + xi) b' f (A + X)
    (mul_ne_zero_iff.mp hA).2
  have hs := (tensorStrip (r := r) 0 b.val ⊔ tensorStrip 0 b'.val).add_mem
    (Submodule.mem_sup_left hleft) (Submodule.mem_sup_right hright)
  have heq : (A + tensorOfU a B) + ((A + X) + tensorOfU (a + xi) B) =
      X + tensorOfU xi B := by
    ext i j k
    simp [tensorOfU]
    ring_nf
    simp only [mul_two, f2_add_self, zero_add]
  rw [heq] at hs
  exact hs

/-- Distinct first-factor shifts give disjoint actual Fourier supports. -/
theorem fixedCofactorShiftProduct_coefficients_disjoint {p q r : ℕ}
    (B : MatrixSpace q r) (hB : 2 < B.rank) (b b' : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) (xi eta : Fin p → F2) (hne : xi ≠ eta)
    (X : TensorSpace p q r)
    (hxi : tensorFourierCoeff (fixedCofactorShiftProduct B xi b b' f) X ≠ 0) :
    tensorFourierCoeff (fixedCofactorShiftProduct B eta b b' f) X = 0 := by
  by_contra heta
  have hxs := fixedCofactorShiftProduct_coefficient_support B xi b b' f X hxi
  have hes := fixedCofactorShiftProduct_coefficient_support B eta b b' f X heta
  have hsum := (tensorStrip (r := r) 0 b.val ⊔ tensorStrip 0 b'.val).add_mem hxs hes
  have heq : (X + tensorOfU xi B) + (X + tensorOfU eta B) =
      tensorOfU (xi + eta) B := by
    ext i j k
    simp [tensorOfU]
    ring_nf
    simp only [mul_two, f2_add_self, zero_add]
  rw [heq] at hsum
  have hcenter : tensorOfU (xi + eta) B ∈ fixedCofactorSpace B := ⟨xi + eta, rfl⟩
  have hz : tensorOfU (xi + eta) B = 0 := by
    have hmem : tensorOfU (xi + eta) B ∈
        fixedCofactorSpace B ⊓ (tensorStrip 0 b.val ⊔ tensorStrip 0 b'.val) :=
      ⟨hcenter, hsum⟩
    rw [fixedCofactorSpace_inf_two_columns B hB b.val b'.val] at hmem
    exact hmem
  have hzero : tensorOfU (0 : Fin p → F2) B = 0 := by
    ext i j k
    simp [tensorOfU]
  have hBn : B ≠ 0 := by
    intro h
    simp [h] at hB
  have hxe : xi + eta = 0 :=
    tensorOfU_fixedCofactor_injective B hBn (hz.trans hzero.symm)
  apply hne
  funext i
  have hi := congrFun hxe i
  have hh := congrArg (fun z : F2 => z + eta i) hi
  simpa only [Pi.add_apply, Pi.zero_apply, add_assoc, f2_add_self, add_zero, zero_add] using hh

/-- Summing the softened literal cells recovers the softened centered arm. -/
theorem sum_fixedCofactorSoftCell_eq_mixed {p q r : ℕ}
    (B : MatrixSpace q r) (hB : 2 < B.rank) (b : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) :
    (∑ a : Fin p → F2, fixedCofactorSoftCell B a b f x) =
      elevatedSoftTensorProjection 5 Finset.univ
        (tensorMixedFamilyProjection (fixedCofactorSpace B) (tensorStrip 0 b.val) f) x := by
  unfold fixedCofactorSoftCell elevatedSoftTensorProjection
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  have hfun : (fun y => ∑ a : Fin p → F2, fixedCofactorCell B a b f y) =
      tensorMixedFamilyProjection (fixedCofactorSpace B) (tensorStrip 0 b.val) f := by
    funext y
    exact sum_fixedCofactorCell_eq_mixed B hB b f y
  have hc : (∑ a : Fin p → F2, tensorFourierCoeff (fixedCofactorCell B a b f) A) =
      tensorFourierCoeff (tensorMixedFamilyProjection
        (fixedCofactorSpace B) (tensorStrip 0 b.val) f) A := by
    rw [← tensorFourierCoeff_sum, hfun]
  calc
    (∑ a : Fin p → F2, tensorRankCutoffMultiplier 5 A *
        tensorFourierCoeff (fixedCofactorCell B a b f) A * tensorCharacter A x) =
        tensorRankCutoffMultiplier 5 A *
          (∑ a : Fin p → F2, tensorFourierCoeff (fixedCofactorCell B a b f) A) *
            tensorCharacter A x := by
      simp only [mul_assoc]
      rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by rw [hc]

/-- Addition by a fixed binary vector permutes the complete label sum. -/
theorem fixedCofactorCell_sum_add_reindex {p : ℕ} (a : Fin p → F2)
    (v : (Fin p → F2) → ℝ) :
    (∑ xi : Fin p → F2, v (a + xi)) = ∑ a' : Fin p → F2, v a' :=
  Equiv.sum_comp (Equiv.addLeft a) v

/-- The complete shift sum reconstructs the intact product of the two
softened centered arms. -/
theorem sum_fixedCofactorShiftProduct {p q r : ℕ}
    (B : MatrixSpace q r) (hB : 2 < B.rank) (b b' : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) :
    (∑ xi : Fin p → F2, fixedCofactorShiftProduct B xi b b' f x) =
      elevatedSoftTensorProjection 5 Finset.univ
          (tensorMixedFamilyProjection (fixedCofactorSpace B) (tensorStrip 0 b.val) f) x *
        elevatedSoftTensorProjection 5 Finset.univ
          (tensorMixedFamilyProjection (fixedCofactorSpace B) (tensorStrip 0 b'.val) f) x := by
  unfold fixedCofactorShiftProduct
  rw [Finset.sum_comm]
  calc
    (∑ a : Fin p → F2, ∑ xi : Fin p → F2,
        fixedCofactorSoftCell B a b f x * fixedCofactorSoftCell B (a + xi) b' f x) =
        ∑ a : Fin p → F2, fixedCofactorSoftCell B a b f x *
          (∑ a' : Fin p → F2, fixedCofactorSoftCell B a' b' f x) := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        (∑ xi : Fin p → F2, fixedCofactorSoftCell B a b f x *
            fixedCofactorSoftCell B (a + xi) b' f x) =
            fixedCofactorSoftCell B a b f x *
              (∑ xi : Fin p → F2, fixedCofactorSoftCell B (a + xi) b' f x) := by
          rw [Finset.mul_sum]
        _ = fixedCofactorSoftCell B a b f x *
              (∑ a' : Fin p → F2, fixedCofactorSoftCell B a' b' f x) := by
          exact congrArg (fun y : ℝ => fixedCofactorSoftCell B a b f x * y)
            (fixedCofactorCell_sum_add_reindex a
              (fun a' : Fin p → F2 => fixedCofactorSoftCell B a' b' f x))
    _ = (∑ a : Fin p → F2, fixedCofactorSoftCell B a b f x) *
        (∑ a' : Fin p → F2, fixedCofactorSoftCell B a' b' f x) := by
      rw [Finset.sum_mul]
    _ = _ := by rw [sum_fixedCofactorSoftCell_eq_mixed B hB,
      sum_fixedCofactorSoftCell_eq_mixed B hB]

/-- Theorem 4.1, exact part: all shifts and all ordered partner labels are
precisely the fourth moment of the complete softened fixed-cofactor star. -/
theorem tensorFixedCofactorShift_energy_eq {p q r : ℕ}
    (B : MatrixSpace q r) (hB : 2 < B.rank) (f : TensorSpace p q r → ℝ) :
    (∑ xi : Fin p → F2, ∑ b : NonzeroVector q, ∑ b' : NonzeroVector q,
      Probability.avg (fun x => fixedCofactorShiftProduct B xi b b' f x ^ 2)) =
    Probability.avg (fun x => (∑ b : NonzeroVector q,
      elevatedSoftTensorProjection 5 Finset.univ
        (tensorMixedFamilyProjection (fixedCofactorSpace B) (tensorStrip 0 b.val) f) x ^ 2) ^ 2) := by
  let G := fun (b b' : NonzeroVector q) (xi : Fin p → F2) =>
    fixedCofactorShiftProduct B xi b b' f
  have henergy (b b' : NonzeroVector q) :
      (∑ xi : Fin p → F2, Probability.avg (fun x => G b b' xi x ^ 2)) =
        Probability.avg (fun x => (∑ xi : Fin p → F2, G b b' xi x) ^ 2) := by
    apply tensorDisjointFourier_energy_sum
    intro xi eta hne X hX
    exact fixedCofactorShiftProduct_coefficients_disjoint B hB b b' f xi eta hne X hX
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, b]
    rw [Finset.sum_comm]
  change (∑ b : NonzeroVector q, ∑ b' : NonzeroVector q,
    ∑ xi : Fin p → F2, Probability.avg (fun x => G b b' xi x ^ 2)) = _
  calc
    _ = ∑ b : NonzeroVector q, ∑ b' : NonzeroVector q,
        Probability.avg (fun x => (∑ xi : Fin p → F2, G b b' xi x) ^ 2) := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro b' _
      exact henergy b b'
    _ = ∑ b : NonzeroVector q, ∑ b' : NonzeroVector q,
    Probability.avg (fun x => (∑ xi : Fin p → F2,
      fixedCofactorShiftProduct B xi b b' f x) ^ 2) := by rfl
    _ = _ := by
      simp_rw [sum_fixedCofactorShiftProduct B hB]
      simp_rw [← Probability.avg_sum_comm]
      apply Probability.avg_eq_of_const
      intro x
      simp only [mul_pow]
      rw [pow_two, Finset.sum_mul_sum]

/-- Corollary 4.2: the complete cutoff-five all-shifts aggregate is controlled
by the original fixed-cofactor star energy. -/
theorem tensorFixedCofactorShift_soft_aggregate_le {n : ℕ}
    (B : MatrixSpace n n) (hB : 2 < B.rank)
    (f : TensorSpace n n n → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (Delta : ℝ) (hD0 : 0 ≤ Delta) (hD1 : Delta ≤ 1)
    (hAnchor : ∀ D : Anchors.ProperCutAnchor n, D.complexity ≤ 2 →
      ∀ x, tensorFiberDensity D.frequencySpace f x ≤ Delta) :
    (∑ xi : Fin n → F2, ∑ b : NonzeroVector n, ∑ b' : NonzeroVector n,
      Probability.avg (fun x => fixedCofactorShiftProduct B xi b b' f x ^ 2)) ≤
      8 * (151470 : ℝ) ^ 12 * Delta * ∑ b : NonzeroVector n, Probability.avg (fun x =>
        tensorMixedFamilyProjection (fixedCofactorSpace B) (tensorStrip 0 b.val) f x ^ 2) := by
  rw [tensorFixedCofactorShift_energy_eq B hB]
  exact tensorFixedCofactorStar_filtered_squareFunction_le B hB f hf Delta hD0 hD1 hAnchor

end Grassmann.BilinearForms
