import Probability.Average.Basic
import Probability.Average.IndicatorHolder
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripOutput

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- Actual interior incidence, including the axis case where no centered
strip contains the frequency. -/
theorem card_centeredStrip_mem_le_three {p q r : ℕ} (A : TensorSpace p q r) :
    Fintype.card {ab : NonzeroVector p × NonzeroVector q //
      A ∈ tensorStrip ab.1.val ab.2.val ∧
      A ∉ tensorStrip ab.1.val 0 ∧ A ∉ tensorStrip 0 ab.2.val} ≤ 3 := by
  let D := {ab : NonzeroVector p × NonzeroVector q //
    A ∈ tensorStrip ab.1.val ab.2.val ∧
    A ∉ tensorStrip ab.1.val 0 ∧ A ∉ tensorStrip 0 ab.2.val}
  change Fintype.card D ≤ 3
  by_cases hR : ∃ a : NonzeroVector p, A ∈ tensorStrip a.val 0
  · obtain ⟨a, ha⟩ := hR
    obtain ⟨B, hB⟩ := (mem_tensorStrip_row_iff _ _).mp ha
    have hempty : IsEmpty D := ⟨fun d => by
      obtain ⟨⟨u, v⟩, hs, hnR, hnC⟩ := d
      by_cases hd : u = a
      · exact hnR (hd.symm ▸ ha)
      · apply hnC
        rw [hB] at hs ⊢
        exact (tensorOfU_mem_tensorStrip_iff_column a u
          (Ne.symm hd) v.val B).mp hs⟩
    have := hempty
    simp
  · by_cases hC : ∃ b : NonzeroVector q, A ∈ tensorStrip 0 b.val
    · obtain ⟨b, hb⟩ := hC
      obtain ⟨B, hB⟩ := (mem_tensorStrip_column_iff _ _).mp hb
      have hempty : IsEmpty D := ⟨fun d => by
        obtain ⟨⟨u, v⟩, hs, hnR, hnC⟩ := d
        by_cases hd : v = b
        · exact hnC (hd.symm ▸ hb)
        · apply hnR
          rw [hB] at hs ⊢
          exact (tensorOfV_mem_tensorStrip_iff_row b v
            (Ne.symm hd) u.val B).mp hs⟩
      have := hempty
      simp
    · push Not at hR hC
      let encode : D → {ab : NonzeroVector p × NonzeroVector q //
          A ∈ tensorStrip ab.1.val ab.2.val} := fun d => ⟨d.val, d.property.1⟩
      have hinj : Function.Injective encode := by
        intro d e h
        have he := congrArg Subtype.val h
        exact Subtype.ext he
      exact (Fintype.card_le_of_injective encode hinj).trans
        (card_tensorStrip_mem_le_three A hR hC)

/-- CSF budget (A): the total genuine centered-strip energy is at most
three times the original indicator density. -/
theorem tensorCenteredSquareFunction_mean_le {p q r : ℕ}
    (S : TensorSpace p q r → Bool) :
    Probability.avg (tensorCenteredSquareFunction (Probability.boolIndicator S)) ≤
      3 * Probability.avg (Probability.boolIndicator S) := by
  let f := Probability.boolIndicator S
  have hm : Probability.avg (tensorCenteredSquareFunction f) =
      ∑ A : TensorSpace p q r, ∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
        if A ∈ tensorStrip a.val b.val ∧ A ∉ tensorStrip a.val 0 ∧
            A ∉ tensorStrip 0 b.val then tensorFourierCoeff f A ^ 2 else 0 := by
    unfold tensorCenteredSquareFunction
    rw [Probability.avg_sum_comm]
    simp_rw [Probability.avg_sum_comm, tensorCenteredStripProjection,
      tensorMixedFamilyProjection_second_moment, tensorStrip_sup_axes]
    conv_lhs =>
      enter [2, a]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hpoint (A : TensorSpace p q r) :
      (∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
        if A ∈ tensorStrip a.val b.val ∧ A ∉ tensorStrip a.val 0 ∧
            A ∉ tensorStrip 0 b.val then tensorFourierCoeff f A ^ 2 else 0) ≤
      3 * tensorFourierCoeff f A ^ 2 := by
    let P := fun ab : NonzeroVector p × NonzeroVector q =>
      A ∈ tensorStrip ab.1.val ab.2.val ∧ A ∉ tensorStrip ab.1.val 0 ∧
        A ∉ tensorStrip 0 ab.2.val
    have hsum : (∑ ab : NonzeroVector p × NonzeroVector q,
        if P ab then tensorFourierCoeff f A ^ 2 else 0) =
        (Fintype.card {ab // P ab} : ℝ) * tensorFourierCoeff f A ^ 2 := by
      rw [← Finset.sum_filter]
      simp [Fintype.card_subtype]
    rw [← Fintype.sum_prod_type (fun ab : NonzeroVector p × NonzeroVector q =>
      if P ab then tensorFourierCoeff f A ^ 2 else 0), hsum]
    have hc : (Fintype.card {ab // P ab} : ℝ) ≤ 3 := by
      exact_mod_cast card_centeredStrip_mem_le_three A
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  calc
    _ = _ := hm
    _ ≤ ∑ A : TensorSpace p q r, 3 * tensorFourierCoeff f A ^ 2 :=
      Finset.sum_le_sum (fun A _ => hpoint A)
    _ = 3 * Probability.avg (fun x => f x ^ 2) := by
      rw [← Finset.mul_sum, tensorFourier_parseval]
    _ = _ := by
      congr 1
      apply Probability.avg_eq_of_const
      intro x
      by_cases hx : S x <;> simp [f, Probability.boolIndicator, hx]

/-- CSF budget (B): summing the complete strip fourth moments costs only
the actual total centered energy, then the proved three-fold input incidence. -/
theorem tensorCenteredStrip_sum_fourth_le {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (Delta : ℝ)
    (hstrip : ∀ (a : NonzeroVector p) (b : NonzeroVector q) x,
      tensorFiberDensity (tensorStrip a.val b.val) (Probability.boolIndicator S) x ≤ Delta) :
    (∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
      Probability.avg (fun x => tensorCenteredStripProjection a b (Probability.boolIndicator S) x ^ 4)) ≤
      12 * Delta ^ 2 * Probability.avg (Probability.boolIndicator S) := by
  let f := Probability.boolIndicator S
  have hf (x : TensorSpace p q r) : 0 ≤ f x := by
    by_cases hx : S x <;> simp [f, Probability.boolIndicator, hx]
  have hpoint (a : NonzeroVector p) (b : NonzeroVector q) :
      Probability.avg (fun x => tensorCenteredStripProjection a b f x ^ 4) ≤
        4 * Delta ^ 2 * Probability.avg (fun x => tensorCenteredStripProjection a b f x ^ 2) := by
    have hr : tensorStrip (r := r) a.val 0 ≤ tensorStrip a.val b.val := by
      rw [← tensorStrip_sup_axes a.val b.val]
      exact le_sup_left
    have hc : tensorStrip (r := r) 0 b.val ≤ tensorStrip a.val b.val := by
      rw [← tensorStrip_sup_axes a.val b.val]
      exact le_sup_right
    have h := tensorMixedFamilyProjection_fourth_moment_le
      (tensorStrip a.val 0) (tensorStrip 0 b.val) (tensorStrip a.val b.val)
      hr hc f hf Delta (hstrip a b)
    change Probability.avg (fun x => tensorMixedFamilyProjection _ _ f x ^ 4) ≤
      4 * Delta ^ 2 * Probability.avg (fun x => tensorMixedFamilyProjection _ _ f x ^ 2)
    rw [tensorMixedFamilyProjection_second_moment]
    exact h
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hpoint a b))
  simp_rw [← Finset.mul_sum] at hsum
  have he : (∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
      Probability.avg (fun x => tensorCenteredStripProjection a b f x ^ 2)) =
      Probability.avg (tensorCenteredSquareFunction f) := by
    unfold tensorCenteredSquareFunction
    rw [Probability.avg_sum_comm]
    simp_rw [Probability.avg_sum_comm]
  rw [he] at hsum
  have hM := tensorCenteredSquareFunction_mean_le S
  calc
    _ ≤ 4 * Delta ^ 2 * Probability.avg (tensorCenteredSquareFunction f) := hsum
    _ ≤ 4 * Delta ^ 2 * (3 * Probability.avg f) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ = _ := by ring

end Grassmann.BilinearForms
