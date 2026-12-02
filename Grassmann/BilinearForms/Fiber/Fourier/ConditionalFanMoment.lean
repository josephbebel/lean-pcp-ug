import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Family.CommonBilinearMoment
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripWeighted
import Grassmann.BilinearForms.Fiber.Fourier.ConditionalFanIndependence

/-! The fixed-cofactor fan argument, on actual complete frequency subspaces. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- Equation (3.3): conditional Bessel controls the entire centered fan
energy at the common conditioning space. -/
theorem conditionalFan_conditional_energy_le {p q r : ℕ} {I : Type*} [Fintype I]
    (U : Submodule F2 (TensorSpace p q r))
    (C : I → Submodule F2 (TensorSpace p q r))
    (hUC : ∀ i, U ⊓ C i = ⊥)
    (hCC : ∀ i j, i ≠ j → C i ⊓ C j = ⊥)
    (hfan : ∀ i j, i ≠ j → (U ⊔ C i) ⊓ (U ⊔ C j) = U)
    (f : TensorSpace p q r → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (Delta : ℝ) (hU : ∀ x, tensorSubmoduleProjection U f x ≤ Delta)
    (x : TensorSpace p q r) :
    (∑ i, tensorSubmoduleProjection U
      (fun y => tensorMixedFamilyProjection U (C i) f y ^ 2) x) ≤ 4 * Delta := by
  let v (i : I) (y : TensorSpace p q r) :=
    tensorSubmoduleProjection (U ⊔ C i) f y - tensorSubmoduleProjection U f y
  let qf (i : I) (y : TensorSpace p q r) :=
    tensorSubmoduleProjection (C i) f y - Probability.avg f
  have hsq (y) : f y ^ 2 ≤ f y := by nlinarith [(hf y).1, (hf y).2]
  have hmu : Probability.avg f ≤ Delta := by
    rw [← tensorSubmoduleProjection_avg U f]
    exact (Probability.avg_le_avg hU).trans_eq (Probability.avg_const Delta)
  have hv : (∑ i, tensorSubmoduleProjection U (fun y => v i y ^ 2) x) ≤
      tensorSubmoduleProjection U f x := by
    have hb := tensorSubmoduleProjection_conditional_bessel U (fun i => U ⊔ C i)
      (fun _ => le_sup_left) hfan f x
    have hm := tensorSubmoduleProjection_mono U (fun y => f y ^ 2) f hsq x
    change (∑ i, tensorSubmoduleProjection U (fun y => v i y ^ 2) x) ≤ _ at hb
    nlinarith [sq_nonneg (tensorSubmoduleProjection U f x)]
  have hqfix (i : I) (y) : tensorSubmoduleProjection (C i) (qf i) y = qf i y := by
    dsimp [qf]
    rw [tensorSubmoduleProjection_sub, tensorSubmoduleProjection_nested _ _ le_rfl,
      tensorSubmoduleProjection_const]
  have hqfixsq (i : I) (y) :
      tensorSubmoduleProjection (C i) (fun z => qf i z ^ 2) y = qf i y ^ 2 := by
    exact tensorSubmoduleProjection_sq_fixed (C i) (qf i) (hqfix i) y
  have hqcond (i : I) : tensorSubmoduleProjection U (fun y => qf i y ^ 2) x =
      Probability.avg (fun y => qf i y ^ 2) := by
    have he : (fun y => qf i y ^ 2) =
        tensorSubmoduleProjection (C i) (fun y => qf i y ^ 2) := by
      funext y
      exact (hqfixsq i y).symm
    conv_lhs => rw [he, tensorSubmoduleProjection_inter, hUC i,
      tensorSubmoduleProjection_bot]
  have hq : (∑ i, tensorSubmoduleProjection U (fun y => qf i y ^ 2) x) ≤ Probability.avg f := by
    simp_rw [hqcond]
    have hb := tensorSubmoduleProjection_conditional_bessel ⊥ C (fun _ => bot_le) hCC f x
    simp only [tensorSubmoduleProjection_bot] at hb
    change (∑ i, Probability.avg (fun y => qf i y ^ 2)) ≤ _ at hb
    have hm := Probability.avg_le_avg hsq
    nlinarith [sq_nonneg (Probability.avg f)]
  have hk (i : I) (y) : tensorMixedFamilyProjection U (C i) f y = v i y - qf i y := by
    rw [tensorMixedFamilyProjection_eq, hUC i, tensorSubmoduleProjection_bot]
    dsimp [v, qf]
    ring
  calc
    _ ≤ ∑ i, (2 * tensorSubmoduleProjection U (fun y => v i y ^ 2) x +
        2 * tensorSubmoduleProjection U (fun y => qf i y ^ 2) x) := by
      apply Finset.sum_le_sum
      intro i _
      have hh := tensorSubmoduleProjection_mono U
        (fun y => tensorMixedFamilyProjection U (C i) f y ^ 2)
        (fun y => 2 * v i y ^ 2 + 2 * qf i y ^ 2)
        (fun y => by rw [hk]; nlinarith [sq_nonneg (v i y + qf i y)]) x
      rw [tensorSubmoduleProjection_add, tensorSubmoduleProjection_const_mul,
        tensorSubmoduleProjection_const_mul] at hh
      exact hh
    _ = 2 * (∑ i, tensorSubmoduleProjection U (fun y => v i y ^ 2) x) +
        2 * (∑ i, tensorSubmoduleProjection U (fun y => qf i y ^ 2) x) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 4 * Delta := by linarith [hU x]

/-- Theorem 3.1: the whole conditional fan has a fourth-moment bound
relative to its own energy, rather than to a prescribed fraction of the mean. -/
theorem conditionalFan_squareFunction_le {p q r : ℕ} {I : Type*} [Fintype I]
    (U : Submodule F2 (TensorSpace p q r))
    (C : I → Submodule F2 (TensorSpace p q r))
    (hUC : ∀ i, U ⊓ C i = ⊥)
    (hCC : ∀ i j, i ≠ j → C i ⊓ C j = ⊥)
    (hfan : ∀ i j, i ≠ j → (U ⊔ C i) ⊓ (U ⊔ C j) = U)
    (f : TensorSpace p q r → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (Delta : ℝ) (hD0 : 0 ≤ Delta) (hD1 : Delta ≤ 1)
    (hU : ∀ x, tensorSubmoduleProjection U f x ≤ Delta)
    (hS : ∀ i x, tensorSubmoduleProjection (U ⊔ C i) f x ≤ Delta) :
    Probability.avg (fun x => (∑ i, tensorMixedFamilyProjection U (C i) f x ^ 2)^2) ≤
      8 * Delta * ∑ i, Probability.avg (fun x => tensorMixedFamilyProjection U (C i) f x ^ 2) := by
  let k (i : I) := tensorMixedFamilyProjection U (C i) f
  let e (i : I) (x : TensorSpace p q r) := tensorSubmoduleProjection U (fun y => k i y ^ 2) x
  have he0 (i : I) (x) : 0 ≤ e i x :=
    tensorSubmoduleProjection_nonneg U _ (fun _ => sq_nonneg _) x
  have he (x) : (∑ i, e i x) ≤ 4 * Delta :=
    conditionalFan_conditional_energy_le U C hUC hCC hfan f hf Delta hU x
  have hkfix (i : I) (x) : tensorSubmoduleProjection (U ⊔ C i) (k i) x = k i x := by
    have hkdef : k i = fun y => tensorSubmoduleProjection (U ⊔ C i) f y -
        tensorSubmoduleProjection U f y - tensorSubmoduleProjection (C i) f y +
          tensorSubmoduleProjection (U ⊓ C i) f y := by
      funext y
      exact tensorMixedFamilyProjection_eq U (C i) f y
    rw [hkdef]
    simp_rw [tensorSubmoduleProjection_add,
      tensorSubmoduleProjection_sub, tensorSubmoduleProjection_inter]
    rw [inf_idem, inf_eq_right.mpr le_sup_left, inf_eq_right.mpr le_sup_right,
      inf_eq_right.mpr (inf_le_left.trans le_sup_left)]
  have hksqfix (i : I) (x) :
      tensorSubmoduleProjection (U ⊔ C i) (fun y => k i y ^ 2) x = k i x ^ 2 := by
    exact tensorSubmoduleProjection_sq_fixed (U ⊔ C i) (k i) (hkfix i) x
  have hksq (i : I) (x) : k i x ^ 2 ≤ 4 * Delta ^ 2 := by
    have hcap (H : Submodule F2 (TensorSpace p q r)) (hH : H ≤ U ⊔ C i) :
        tensorSubmoduleProjection H f x ≤ Delta := by
      rw [← tensorSubmoduleProjection_nested H (U ⊔ C i) hH]
      exact tensorSubmoduleProjection_le_const H _ Delta (hS i) x
    have hp := tensorSubmoduleProjection_nonneg (U ⊔ C i) f (fun y => (hf y).1) x
    have hq := tensorSubmoduleProjection_nonneg U f (fun y => (hf y).1) x
    have hr := tensorSubmoduleProjection_nonneg (C i) f (fun y => (hf y).1) x
    have ht := tensorSubmoduleProjection_nonneg (U ⊓ C i) f (fun y => (hf y).1) x
    have habs : |k i x| ≤ 2 * Delta := by
      dsimp [k]
      rw [tensorMixedFamilyProjection_eq]
      apply abs_le.mpr
      constructor <;> linarith [hcap U le_sup_left, hcap (C i) le_sup_right,
        hcap (U ⊓ C i) (inf_le_left.trans le_sup_left), hS i x]
    have hh := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hh
    nlinarith only [hh]
  have hpair (i j : I) (x) :
      tensorSubmoduleProjection U (fun y => k i y ^ 2 * k j y ^ 2) x ≤
        (if i = j then 4 * Delta ^ 2 * e i x else 0) + e i x * e j x := by
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      have hh := tensorSubmoduleProjection_mono U _ _
        (fun y => mul_le_mul_of_nonneg_right (hksq i y) (sq_nonneg (k i y))) x
      rw [tensorSubmoduleProjection_const_mul] at hh
      exact hh.trans (le_add_of_nonneg_right (mul_nonneg (he0 i x) (he0 i x)))
    · simp only [hij, ite_false, zero_add]
      -- The independent-square identity is proved on the actual fan spaces.
      exact le_of_eq (tensorSubmoduleProjection_conditional_independent U (U ⊔ C i)
        (U ⊔ C j) le_sup_left (hfan i j hij)
        (fun y => k i y ^ 2) (fun y => k j y ^ 2) (hksqfix i) (hksqfix j) x)
  have hpoint (x) : tensorSubmoduleProjection U (fun y => (∑ i, k i y ^ 2)^2) x ≤
      8 * Delta * (∑ i, e i x) := by
    have hexpand (y) : (∑ i, k i y ^ 2)^2 = ∑ i, ∑ j, k i y ^ 2 * k j y ^ 2 := by
      rw [pow_two, Finset.sum_mul_sum]
    simp_rw [hexpand, tensorSubmoduleProjection_sum]
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpair i j x))
    have hsum : (∑ i, ∑ j, ((if i = j then 4 * Delta ^ 2 * e i x else 0) + e i x * e j x)) =
        4 * Delta ^ 2 * (∑ i, e i x) + (∑ i, e i x)^2 := by
      simp_rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← Finset.mul_sum, ← Finset.sum_mul_sum, ← pow_two]
    rw [hsum] at hh
    have hepos : 0 ≤ ∑ i, e i x := Finset.sum_nonneg (fun i _ => he0 i x)
    have hesq := mul_le_mul_of_nonneg_right (he x) hepos
    have hd := mul_le_mul_of_nonneg_left hD1 hD0
    have hds := mul_le_mul_of_nonneg_right hd hepos
    nlinarith only [hh, hesq, hds]
  have hh := Probability.avg_le_avg hpoint
  rw [tensorSubmoduleProjection_avg, Probability.avg_mul_left, Probability.avg_sum_comm] at hh
  simp only [e, tensorSubmoduleProjection_avg] at hh
  exact hh

/-- Equation (3.4): disjoint removed-axis windows spend each original
Fourier coefficient's energy at most once. -/
theorem conditionalFan_energy_le_mean {p q r : ℕ} {I : Type*} [Fintype I]
    (U : Submodule F2 (TensorSpace p q r))
    (C : I → Submodule F2 (TensorSpace p q r))
    (hfan : ∀ i j, i ≠ j → (U ⊔ C i) ⊓ (U ⊔ C j) = U)
    (f : TensorSpace p q r → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (∑ i, Probability.avg (fun x => tensorMixedFamilyProjection U (C i) f x ^ 2)) ≤ Probability.avg f := by
  simp_rw [tensorMixedFamilyProjection_second_moment]
  rw [Finset.sum_comm]
  have hpoint (A : TensorSpace p q r) :
      (∑ i : I, if A ∈ U ⊔ C i ∧ A ∉ U ∧ A ∉ C i then tensorFourierCoeff f A ^ 2 else 0) ≤
        tensorFourierCoeff f A ^ 2 := by
    by_cases hex : ∃ i : I, A ∈ U ⊔ C i ∧ A ∉ U ∧ A ∉ C i
    · obtain ⟨i, hi⟩ := hex
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        have hj : ¬(A ∈ U ⊔ C j ∧ A ∉ U ∧ A ∉ C j) := by
          intro hj
          apply hi.2.1
          have hh : A ∈ (U ⊔ C i) ⊓ (U ⊔ C j) := ⟨hi.1, hj.1⟩
          rw [hfan i j hji.symm] at hh
          exact hh
        simp [hj]
      · simp
    · have hz (i : I) : ¬(A ∈ U ⊔ C i ∧ A ∉ U ∧ A ∉ C i) := fun hi => hex ⟨i, hi⟩
      simp [hz, sq_nonneg]
  calc
    _ ≤ ∑ A : TensorSpace p q r, tensorFourierCoeff f A ^ 2 :=
      Finset.sum_le_sum (fun A _ => hpoint A)
    _ = Probability.avg (fun x => f x ^ 2) := (tensorFourier_parseval f).symm
    _ ≤ Probability.avg f := Probability.avg_le_avg (fun x => by nlinarith [(hf x).1, (hf x).2])

end Grassmann.BilinearForms
