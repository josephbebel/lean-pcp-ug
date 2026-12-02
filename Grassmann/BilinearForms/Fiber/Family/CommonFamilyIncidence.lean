import Grassmann.BilinearForms.Fiber.Family.CommonFamilySupport

/-! Minimal common-P family labels at exact slice rank three. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- At an all-R rank-three output, only boundedly many complete common-P
family values can be nonzero. The internal factor splits are not counted. -/
theorem tensorCommonPFamilyConvolution_card_le {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (X : TensorSpace p q r)
    (hR : (tensorFlattenUV p q r X).rank ≤ 3)
    (hnot : ¬IsPartitionRankAtMostTwo X) :
    (Finset.univ.filter fun t : (Fin p → F2) × NonzeroVector q × NonzeroVector q =>
      t.1 ≠ 0 ∧ t.2.1 ≠ t.2.2 ∧
        tensorCommonPFamilyConvolution f t.1 t.2.1 t.2.2 X ≠ 0).card ≤ 2^24 := by
  let T := Finset.univ.filter fun t : (Fin p → F2) × NonzeroVector q × NonzeroVector q =>
    t.1 ≠ 0 ∧ t.2.1 ≠ t.2.2 ∧
      tensorCommonPFamilyConvolution f t.1 t.2.1 t.2.2 X ≠ 0
  change T.card ≤ 2^24
  have hsupport (t) (ht : t ∈ T) :
      (t.1 ∈ tensorPModeSpace X ∧ t.2.1.val ∈ tensorQModeSpace X ∧
        t.2.2.val ∈ tensorQModeSpace X) ∧
      Module.finrank F2 (tensorPModeSpace X) ≤ 8 ∧
      Module.finrank F2 (tensorQModeSpace X) ≤ 8 := by
    have hG := (Finset.mem_filter.mp ht).2.2.2
    have hD : X ∈ tensorCommonPFamilySpace t.1 t.2.1 t.2.2 := by
      by_contra hn
      rw [tensorCommonPFamilyConvolution_eq_fourier] at hG
      simp [hn] at hG
    refine ⟨tensorCommonPFamilySpace_factors_mem X t.1 t.2.1 t.2.2 hD hnot, ?_⟩
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hG
    obtain ⟨a', _, haa⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    have hC : tensorSoftStripPairConvolution f (a,t.2.1) (a',t.2.2) X ≠ 0 := by
      split_ifs at haa with h
      · exact haa
      · exact False.elim (haa rfl)
    obtain ⟨A, hA, hAX⟩ := tensorSoftStripPairConvolution_ne_zero_witness
      f (a,t.2.1) (a',t.2.2) X hC
    have he : X = A + (A + X) := by
      ext i j k
      change X i j k = A i j k + (A i j k + X i j k)
      rw [← add_assoc, f2_add_self, zero_add]
    have hs : X ∈ tensorStrip a.val t.2.1.val ⊔ tensorStrip a'.val t.2.2.val := by
      rw [he]
      exact Submodule.add_mem_sup hA.1 hAX.1
    exact tensorModeSpaces_finrank_le_eight_of_mem_two_strips X _ _ _ _ hs hR
  by_cases hempty : T = ∅
  · simp [hempty]
  obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hdim := (hsupport t ht).2
  let E := tensorPModeSpace X
  let F := tensorQModeSpace X
  let encode (s : T) : E × F × F :=
    (⟨s.val.1, (hsupport s.val s.property).1.1⟩,
      ⟨s.val.2.1.val, (hsupport s.val s.property).1.2.1⟩,
      ⟨s.val.2.2.val, (hsupport s.val s.property).1.2.2⟩)
  have hinj : Function.Injective encode := by
    intro s t he
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun y : E × F × F => y.1.val) he
    · apply Prod.ext
      · apply Subtype.ext
        exact congrArg (fun y : E × F × F => y.2.1.val) he
      · apply Subtype.ext
        exact congrArg (fun y : E × F × F => y.2.2.val) he
  have hE : Fintype.card E ≤ 2^8 := by
    rw [Module.card_eq_pow_finrank (K := F2)]
    change 2 ^ Module.finrank F2 E ≤ 2^8
    exact Nat.pow_le_pow_right (by decide) hdim.1
  have hF : Fintype.card F ≤ 2^8 := by
    rw [Module.card_eq_pow_finrank (K := F2)]
    change 2 ^ Module.finrank F2 F ≤ 2^8
    exact Nat.pow_le_pow_right (by decide) hdim.2
  have hc := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_coe] at hc
  simp only [Fintype.card_prod] at hc
  calc
    T.card ≤ Fintype.card E * (Fintype.card F * Fintype.card F) := hc
    _ ≤ 2^8 * (2^8 * 2^8) := Nat.mul_le_mul hE (Nat.mul_le_mul hF hF)
    _ = 2^24 := by norm_num

/-- Cauchy--Schwarz counts whole family values and keeps the exact-rank
output fixed. No internal split is squared separately. -/
theorem tensorCommonPFamilyConvolution_sq_le {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (X : TensorSpace p q r)
    (hR : (tensorFlattenUV p q r X).rank ≤ 3)
    (hnot : ¬IsPartitionRankAtMostTwo X) :
    (∑ t : (Fin p → F2) × NonzeroVector q × NonzeroVector q,
      if t.1 ≠ 0 ∧ t.2.1 ≠ t.2.2 then
        tensorCommonPFamilyConvolution f t.1 t.2.1 t.2.2 X else 0)^2 ≤
      (2 : ℝ)^24 * ∑ t : (Fin p → F2) × NonzeroVector q × NonzeroVector q,
        if t.1 ≠ 0 ∧ t.2.1 ≠ t.2.2 then
          tensorCommonPFamilyConvolution f t.1 t.2.1 t.2.2 X ^ 2 else 0 := by
  let J := (Fin p → F2) × NonzeroVector q × NonzeroVector q
  let G : J → ℝ := fun t => tensorCommonPFamilyConvolution f t.1 t.2.1 t.2.2 X
  let P : J → Prop := fun t => t.1 ≠ 0 ∧ t.2.1 ≠ t.2.2
  let T := Finset.univ.filter (fun t : J => P t ∧ G t ≠ 0)
  have hcard : T.card ≤ 2^24 := by
    convert tensorCommonPFamilyConvolution_card_le f X hR hnot using 1
    simp only [T, P, G, and_assoc]
    rfl
  have hsum : (∑ t ∈ T, G t) = ∑ t : J, if P t then G t else 0 := by
    rw [show T = Finset.univ.filter (fun t => P t ∧ G t ≠ 0) from rfl,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases hp : P t <;> by_cases hg : G t = 0 <;> simp [hp, hg]
  have henergy : (∑ t ∈ T, G t ^ 2) = ∑ t : J, if P t then G t ^ 2 else 0 := by
    rw [show T = Finset.univ.filter (fun t => P t ∧ G t ≠ 0) from rfl,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases hp : P t <;> by_cases hg : G t = 0 <;> simp [hp, hg]
  have hcardR : (T.card : ℝ) ≤ (2 : ℝ)^24 := by exact_mod_cast hcard
  change (∑ t : J, if P t then G t else 0)^2 ≤
    (2 : ℝ)^24 * ∑ t : J, if P t then G t ^ 2 else 0
  rw [← hsum, ← henergy]
  exact sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul_of_nonneg_right hcardR (Finset.sum_nonneg (fun t _ => sq_nonneg _)))

/-- The common-P coefficient reduces to family energy with BOTH output
restrictions retained. The unguarded family-energy majorant is false. -/
theorem tensorCommonPFamilyConvolution_rank_three_aggregate_le {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) :
    (∑ X : TensorSpace p q r,
      if (tensorFlattenUV p q r X).rank = 3 ∧ ¬IsPartitionRankAtMostTwo X then
        (∑ t : (Fin p → F2) × NonzeroVector q × NonzeroVector q,
          if t.1 ≠ 0 ∧ t.2.1 ≠ t.2.2 then
            tensorCommonPFamilyConvolution f t.1 t.2.1 t.2.2 X else 0)^2
      else 0) ≤ (2 : ℝ)^24 * ∑ X : TensorSpace p q r,
        if (tensorFlattenUV p q r X).rank = 3 ∧ ¬IsPartitionRankAtMostTwo X then
          ∑ t : (Fin p → F2) × NonzeroVector q × NonzeroVector q,
            if t.1 ≠ 0 ∧ t.2.1 ≠ t.2.2 then
              tensorCommonPFamilyConvolution f t.1 t.2.1 t.2.2 X ^ 2 else 0
        else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro X _
  split_ifs with h
  · exact tensorCommonPFamilyConvolution_sq_le f X (by omega) h.2
  · simp

end Grassmann.BilinearForms
