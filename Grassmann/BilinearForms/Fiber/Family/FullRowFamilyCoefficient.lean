import Grassmann.BilinearForms.Fiber.Family.FullRowFamilyGeometry

/-! Exact full-row coefficient splitting before the common-P energy bound. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- The actual softened strip family summed coherently over every first label. -/
def tensorFullRowFamily {p q r : ℕ} (b : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) : ℝ :=
  ∑ a : Fin p → F2, elevatedSoftTensorProjection 5 Finset.univ
    (tensorSubmoduleProjection (tensorStrip a b.val) f) x

/-- On a high-Q-rank output anchor, the complete raw-label product splits
into its original common-P shift family and the single repeated-label correction. -/
theorem tensorFullRowFamily_coefficient_split {p q r : ℕ}
    (xi : Fin p → F2) (hxi : xi ≠ 0) (b b' : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) (X : TensorSpace p q r)
    (hQ : 2 < (tensorFlattenV p q r X).rank)
    (hX : X ∈ tensorCommonPFamilySpace xi b b') :
    tensorFourierCoeff (fun x => tensorFullRowFamily b f x * tensorFullRowFamily b' f x) X =
      tensorFourierCoeff (tensorSubmoduleProjection (tensorCommonPFamilySpace xi b b')
        (fun x => ∑ a : Fin p → F2,
          elevatedSoftTensorProjection 5 Finset.univ
            (tensorSubmoduleProjection (tensorStrip a b.val) f) x *
          elevatedSoftTensorProjection 5 Finset.univ
            (tensorSubmoduleProjection (tensorStrip (a + xi) b'.val) f) x)) X +
      tensorFourierCoeff (fun x =>
        elevatedSoftTensorProjection 5 Finset.univ
          (tensorSubmoduleProjection (tensorStrip xi b.val) f) x *
        elevatedSoftTensorProjection 5 Finset.univ
          (tensorSubmoduleProjection (tensorStrip xi b'.val) f) x) X := by
  let g (a : Fin p → F2) (v : NonzeroVector q) := elevatedSoftTensorProjection 5 Finset.univ
    (tensorSubmoduleProjection (tensorStrip a v.val) f)
  let c (a a' : Fin p → F2) := tensorFourierCoeff (fun x => g a b x * g a' b' x) X
  have hcancel (a : Fin p → F2) : a + (a + xi) = xi := by
    ext i
    change a i + (a i + xi i) = xi i
    rw [← add_assoc, f2_add_self, zero_add]
  have hadd (a a' : Fin p → F2) : a + a' = xi ↔ a' = a + xi := by
    constructor
    · intro h
      rw [← h, ← add_assoc]
      have hz : a + a = 0 := by ext i; exact f2_add_self _
      rw [hz, zero_add]
    · intro h
      rw [h, hcancel]
  have hpair (a a' : Fin p → F2) : c a a' =
      (if a' = a + xi then c a a' else 0) +
      (if a = xi ∧ a' = xi then c a a' else 0) := by
    by_cases hs : a' = a + xi
    · have hn : ¬(a = xi ∧ a' = xi) := by
        rintro ⟨ha, ha'⟩
        have he : xi = xi + xi :=
          ha'.symm.trans (hs.trans (congrArg (fun v => v + xi) ha))
        have hz : xi + xi = 0 := by ext i; exact f2_add_self _
        exact hxi (he.trans hz)
      rw [ite_eq_left hs, ite_eq_right hn, add_zero]
    · by_cases hd : a = xi ∧ a' = xi
      · rw [ite_eq_right hs, ite_eq_left hd, zero_add]
      · have hc : c a a' = 0 := by
          dsimp only [c]
          rw [tensorFourierCoeff_mul]
          apply Finset.sum_eq_zero
          intro A _
          by_contra hn
          have hx : A + (A + X) = X := by
            ext i j k
            change A i j k + (A i j k + X i j k) = X i j k
            rw [← add_assoc, f2_add_self, zero_add]
          have hp := elevated_fullRow_pair_classification a a' xi hxi b b' f A (A+X)
            (mul_ne_zero_iff.mp hn).1 (mul_ne_zero_iff.mp hn).2
            (hx.symm ▸ hX) (hx.symm ▸ hQ)
          rcases hp with hp | hp
          · exact hs ((hadd a a').mp hp)
          · exact hd hp
        simp [hs, hd, hc]
  have hsum : (∑ a : Fin p → F2, ∑ a' : Fin p → F2, c a a') =
      (∑ a : Fin p → F2, c a (a + xi)) + c xi xi := by
    conv_lhs =>
      enter [2, a, 2, a']
      rw [hpair a a']
    simp only [Finset.sum_add_distrib]
    simp [ite_and]
  rw [tensorFourierCoeff_tensorSubmoduleProjection, ite_eq_left hX, tensorFourierCoeff_sum]
  change tensorFourierCoeff (fun x => (∑ a, g a b x) * (∑ a', g a' b' x)) X =
    (∑ a, c a (a + xi)) + c xi xi
  simp_rw [Finset.sum_mul_sum, tensorFourierCoeff_sum]
  exact hsum

end Grassmann.BilinearForms
