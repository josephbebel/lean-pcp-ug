import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Family.CommonBilinearMoment
import Grassmann.BilinearForms.Fiber.Fourier.TensorFourierProduct
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripGeometry

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- The actual centered strip, with both complete axes removed. -/
def tensorCenteredStripProjection {p q r : ℕ} (a : NonzeroVector p) (b : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) : TensorSpace p q r → ℝ :=
  tensorMixedFamilyProjection (tensorStrip a.1 0) (tensorStrip 0 b.1) f

/-- The CSF source is a sum of genuine centered projection squares. -/
def tensorCenteredSquareFunction {p q r : ℕ} (f : TensorSpace p q r → ℝ)
    (x : TensorSpace p q r) : ℝ :=
  ∑ a : NonzeroVector p, ∑ b : NonzeroVector q, tensorCenteredStripProjection a b f x ^ 2

/-- The entire row energy is conditioned before its square is taken. -/
def tensorCenteredRowEnergy {p q r : ℕ} (a : NonzeroVector p)
    (f : TensorSpace p q r → ℝ) : TensorSpace p q r → ℝ :=
  tensorSubmoduleProjection (tensorStrip a.1 0)
    (fun x => ∑ b : NonzeroVector q, tensorCenteredStripProjection a b f x ^ 2)

def tensorCenteredColumnEnergy {p q r : ℕ} (b : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) : TensorSpace p q r → ℝ :=
  tensorSubmoduleProjection (tensorStrip 0 b.1)
    (fun x => ∑ a : NonzeroVector p, tensorCenteredStripProjection a b f x ^ 2)

/-- Exact interior coefficient, keeping the original signed Fourier value. -/
theorem tensorFourierCoeff_centeredStrip {p q r : ℕ}
    (a : NonzeroVector p) (b : NonzeroVector q) (f : TensorSpace p q r → ℝ)
    (A : TensorSpace p q r) :
    tensorFourierCoeff (tensorCenteredStripProjection a b f) A =
      if A ∈ tensorStrip a.1 0 ⊔ tensorStrip 0 b.1 ∧
          A ∉ tensorStrip a.1 0 ∧ A ∉ tensorStrip 0 b.1 then tensorFourierCoeff f A else 0 := by
  rw [tensorFourierCoeff_eq_avg_mul_character]
  simp_rw [tensorCenteredStripProjection, tensorMixedFamilyProjection_eq, add_mul, sub_mul]
  rw [Probability.avg_add, Probability.avg_sub, Probability.avg_sub]
  simp_rw [← tensorFourierCoeff_eq_avg_mul_character, tensorFourierCoeff_tensorSubmoduleProjection]
  by_cases hU : A ∈ tensorStrip a.1 0
  · have hUV : A ∈ tensorStrip a.1 0 ⊔ tensorStrip 0 b.1 := Submodule.mem_sup_left hU
    by_cases hV : A ∈ tensorStrip 0 b.1 <;> simp [hU, hV, hUV]
  · by_cases hV : A ∈ tensorStrip 0 b.1
    · have hUV : A ∈ tensorStrip a.1 0 ⊔ tensorStrip 0 b.1 := Submodule.mem_sup_right hV
      simp [hU, hV, hUV]
    · by_cases hUV : A ∈ tensorStrip a.1 0 ⊔ tensorStrip 0 b.1 <;> simp [hU, hV, hUV]

/-- Squaring creates axis frequencies, but cannot leave the complete strip. -/
theorem tensorFourierCoeff_centeredStrip_sq_eq_zero {p q r : ℕ}
    (a : NonzeroVector p) (b : NonzeroVector q) (f : TensorSpace p q r → ℝ)
    (A : TensorSpace p q r) (hA : A ∉ tensorStrip a.1 0 ⊔ tensorStrip 0 b.1) :
    tensorFourierCoeff (fun x => tensorCenteredStripProjection a b f x ^ 2) A = 0 := by
  simp_rw [pow_two]
  rw [tensorFourierCoeff_mul]
  apply Finset.sum_eq_zero
  intro B _
  rw [tensorFourierCoeff_centeredStrip, tensorFourierCoeff_centeredStrip]
  by_cases hB : B ∈ tensorStrip a.1 0 ⊔ tensorStrip 0 b.1
  · have hBA : B + A ∉ tensorStrip a.1 0 ⊔ tensorStrip 0 b.1 := by
      intro ht
      have h := (tensorStrip a.1 0 ⊔ tensorStrip 0 b.1).sub_mem ht hB
      have hcancel : B + A - B = A := by abel
      rw [hcancel] at h
      exact hA h
    simp [hBA]
  · simp [hB]

/-- Rank at most one in the first flattening gives an actual nonzero row direction. -/
theorem exists_row_of_rank_le_one {p q r : ℕ} (A : TensorSpace p q r) (hA : A ≠ 0)
    (h : (tensorFlattenU p q r A).rank ≤ 1) :
    ∃ a : NonzeroVector p, A ∈ tensorStrip a.1 0 := by
  obtain ⟨a, B, ha⟩ := (exists_tensorOfU_iff_rank_tensorFlattenU_le_one A hA).mpr h
  have ha0 : a ≠ 0 := by
    intro he
    apply hA
    rw [ha, he]
    ext i j k
    simp [tensorOfU]
  refine ⟨⟨a, ha0⟩, B, 0, ?_⟩
  rw [ha]
  ext i j k
  simp [tensorOfU, tensorOfV]

theorem exists_column_of_rank_le_one {p q r : ℕ} (A : TensorSpace p q r) (hA : A ≠ 0)
    (h : (tensorFlattenV p q r A).rank ≤ 1) :
    ∃ b : NonzeroVector q, A ∈ tensorStrip 0 b.1 := by
  obtain ⟨b, B, hb⟩ := (exists_tensorOfV_iff_rank_tensorFlattenV_le_one A hA).mpr h
  have hb0 : b ≠ 0 := by
    intro he
    apply hA
    rw [hb, he]
    ext i j k
    simp [tensorOfV]
  refine ⟨⟨b, hb0⟩, 0, B, ?_⟩
  rw [hb]
  ext i j k
  simp [tensorOfU, tensorOfV]

/-- The signed output classification of CSF, before the ambient Parseval sum.
Pure outputs retain their complete row-plus-column-minus-cell coefficient. -/
theorem tensorCenteredSquareFunction_coefficient_sq_le {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (A : TensorSpace p q r) :
    tensorFourierCoeff (tensorCenteredSquareFunction f) A ^ 2 ≤
      (if A = 0 then Probability.avg (tensorCenteredSquareFunction f) ^ 2 else 0) +
      3 * (∑ a : NonzeroVector p, ∑ b : NonzeroVector q,
        tensorFourierCoeff (fun x => tensorCenteredStripProjection a b f x ^ 2) A ^ 2) +
      3 * (∑ a : NonzeroVector p, tensorFourierCoeff (tensorCenteredRowEnergy a f) A ^ 2) +
      3 * (∑ b : NonzeroVector q, tensorFourierCoeff (tensorCenteredColumnEnergy b f) A ^ 2) := by
  let e := fun (a : NonzeroVector p) (b : NonzeroVector q) =>
    tensorFourierCoeff (fun x => tensorCenteredStripProjection a b f x ^ 2) A
  have he0 (a : NonzeroVector p) (b : NonzeroVector q)
      (h : A ∉ tensorStrip a.1 b.1) : e a b = 0 := by
    apply tensorFourierCoeff_centeredStrip_sq_eq_zero
    rw [tensorStrip_sup_axes]
    exact h
  have hF : tensorFourierCoeff (tensorCenteredSquareFunction f) A = ∑ a, ∑ b, e a b := by
    unfold tensorCenteredSquareFunction
    rw [tensorFourierCoeff_sum]
    simp_rw [tensorFourierCoeff_sum]
    rfl
  have hV (a : NonzeroVector p) (ha : A ∈ tensorStrip a.1 0) :
      tensorFourierCoeff (tensorCenteredRowEnergy a f) A = ∑ b, e a b := by
    rw [tensorCenteredRowEnergy, tensorFourierCoeff_tensorSubmoduleProjection,
      ite_eq_left ha, tensorFourierCoeff_sum]
  have hW (b : NonzeroVector q) (hb : A ∈ tensorStrip 0 b.1) :
      tensorFourierCoeff (tensorCenteredColumnEnergy b f) A = ∑ a, e a b := by
    rw [tensorCenteredColumnEnergy, tensorFourierCoeff_tensorSubmoduleProjection,
      ite_eq_left hb, tensorFourierCoeff_sum]
  have hE : 0 ≤ ∑ a, ∑ b, e a b ^ 2 :=
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg (e a b)))
  have hVE : 0 ≤ ∑ a : NonzeroVector p,
      tensorFourierCoeff (tensorCenteredRowEnergy a f) A ^ 2 :=
    Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have hWE : 0 ≤ ∑ b : NonzeroVector q,
      tensorFourierCoeff (tensorCenteredColumnEnergy b f) A ^ 2 :=
    Finset.sum_nonneg (fun b _ => sq_nonneg _)
  by_cases hA : A = 0
  · subst A
    rw [tensorFourierCoeff_zero]
    simp only [ite_true]
    change _ ≤ _ + 3 * (∑ a, ∑ b, e a b ^ 2) + _ + _
    nlinarith only [hE, hVE, hWE]
  rw [ite_eq_right hA, zero_add]
  change tensorFourierCoeff (tensorCenteredSquareFunction f) A ^ 2 ≤
    3 * (∑ a, ∑ b, e a b ^ 2) + _ + _
  have hrow (a : NonzeroVector p) (ha : A ∈ tensorStrip a.1 0)
      (a' : NonzeroVector p) (haa' : a' ≠ a) (b : NonzeroVector q) :
      A ∈ tensorStrip a'.1 b.1 ↔ A ∈ tensorStrip 0 b.1 := by
    obtain ⟨B, hB⟩ := (mem_tensorStrip_row_iff _ _).mp ha
    rw [hB]
    exact tensorOfU_mem_tensorStrip_iff_column a a' (Ne.symm haa') b.1 B
  have hcol (b : NonzeroVector q) (hb : A ∈ tensorStrip 0 b.1)
      (b' : NonzeroVector q) (hbb' : b' ≠ b) (a : NonzeroVector p) :
      A ∈ tensorStrip a.1 b'.1 ↔ A ∈ tensorStrip a.1 0 := by
    obtain ⟨B, hB⟩ := (mem_tensorStrip_column_iff _ _).mp hb
    rw [hB]
    exact tensorOfV_mem_tensorStrip_iff_row b b' (Ne.symm hbb') a.1 B
  by_cases hU : (tensorFlattenU p q r A).rank ≤ 1
  · obtain ⟨a0, ha0⟩ := exists_row_of_rank_le_one A hA hU
    have hvbound := Finset.single_le_sum
      (fun (a : NonzeroVector p) (_ : a ∈ Finset.univ) =>
        sq_nonneg (tensorFourierCoeff (tensorCenteredRowEnergy a f) A))
      (Finset.mem_univ a0)
    by_cases hVrank : (tensorFlattenV p q r A).rank ≤ 1
    · obtain ⟨b0, hb0⟩ := exists_column_of_rank_le_one A hA hVrank
      have hwbound := Finset.single_le_sum
        (fun (b : NonzeroVector q) (_ : b ∈ Finset.univ) =>
          sq_nonneg (tensorFourierCoeff (tensorCenteredColumnEnergy b f) A))
        (Finset.mem_univ b0)
      have hcell : e a0 b0 ^ 2 ≤ ∑ a, ∑ b, e a b ^ 2 := by
        apply (Finset.single_le_sum (fun b _ => sq_nonneg (e a0 b)) (Finset.mem_univ b0)).trans
        exact Finset.single_le_sum
          (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg (e a b))) (Finset.mem_univ a0)
      have hoff (a : NonzeroVector p) (b : NonzeroVector q) (ha : a ≠ a0) (hb : b ≠ b0) :
          e a b = 0 := by
        apply he0
        intro hS
        have hC := (hrow a0 ha0 a ha b).mp hS
        have hI : A ∈ tensorStrip 0 b.1 ⊓ tensorStrip 0 b0.1 := ⟨hC, hb0⟩
        rw [tensorStrip_column_inf_column b b0 hb] at hI
        exact hA hI
      have hdiff : (∑ a, ∑ b, e a b) - (∑ a, e a b0) =
          (∑ b, e a0 b) - e a0 b0 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_eq_single a0
        · intro a _ ha
          have hz : (∑ b, e a b) = e a b0 := by
            apply Finset.sum_eq_single b0
            · intro b _ hb
              exact hoff a b ha hb
            · simp
          rw [hz, sub_self]
        · simp
      have htotal : tensorFourierCoeff (tensorCenteredSquareFunction f) A =
          tensorFourierCoeff (tensorCenteredRowEnergy a0 f) A +
          tensorFourierCoeff (tensorCenteredColumnEnergy b0 f) A - e a0 b0 := by
        rw [hF, hV a0 ha0, hW b0 hb0]
        linarith only [hdiff]
      rw [htotal]
      nlinarith [sq_nonneg (tensorFourierCoeff (tensorCenteredRowEnergy a0 f) A -
          tensorFourierCoeff (tensorCenteredColumnEnergy b0 f) A),
        sq_nonneg (tensorFourierCoeff (tensorCenteredRowEnergy a0 f) A + e a0 b0),
        sq_nonneg (tensorFourierCoeff (tensorCenteredColumnEnergy b0 f) A + e a0 b0)]
    · have hnC (b : NonzeroVector q) : A ∉ tensorStrip 0 b.1 := by
        intro hb
        apply hVrank
        obtain ⟨B, hB⟩ := (mem_tensorStrip_column_iff _ _).mp hb
        exact (exists_tensorOfV_iff_rank_tensorFlattenV_le_one A hA).mp
          ⟨b.val, B, hB⟩
      have htotal : tensorFourierCoeff (tensorCenteredSquareFunction f) A =
          tensorFourierCoeff (tensorCenteredRowEnergy a0 f) A := by
        rw [hF, hV a0 ha0]
        apply Finset.sum_eq_single a0
        · intro a _ ha
          apply Finset.sum_eq_zero
          intro b _
          exact he0 a b (fun h => hnC b ((hrow a0 ha0 a ha b).mp h))
        · simp
      rw [htotal]
      nlinarith only [hvbound, hE, hVE, hWE]
  · by_cases hVrank : (tensorFlattenV p q r A).rank ≤ 1
    · obtain ⟨b0, hb0⟩ := exists_column_of_rank_le_one A hA hVrank
      have hwbound := Finset.single_le_sum
        (fun (b : NonzeroVector q) (_ : b ∈ Finset.univ) =>
          sq_nonneg (tensorFourierCoeff (tensorCenteredColumnEnergy b f) A))
        (Finset.mem_univ b0)
      have hnR (a : NonzeroVector p) : A ∉ tensorStrip a.1 0 := by
        intro ha
        apply hU
        obtain ⟨B, hB⟩ := (mem_tensorStrip_row_iff _ _).mp ha
        exact (exists_tensorOfU_iff_rank_tensorFlattenU_le_one A hA).mp
          ⟨a.val, B, hB⟩
      have htotal : tensorFourierCoeff (tensorCenteredSquareFunction f) A =
          tensorFourierCoeff (tensorCenteredColumnEnergy b0 f) A := by
        rw [hF, hW b0 hb0, Finset.sum_comm]
        apply Finset.sum_eq_single b0
        · intro b _ hb
          apply Finset.sum_eq_zero
          intro a _
          exact he0 a b (fun h => hnR a ((hcol b0 hb0 b hb a).mp h))
        · simp
      rw [htotal]
      nlinarith only [hwbound, hE, hVE, hWE]
    · have hnR (a : NonzeroVector p) : A ∉ tensorStrip a.val 0 := by
        intro ha
        apply hU
        obtain ⟨B, hB⟩ := (mem_tensorStrip_row_iff _ _).mp ha
        exact (exists_tensorOfU_iff_rank_tensorFlattenU_le_one A hA).mp ⟨a.val, B, hB⟩
      have hnC (b : NonzeroVector q) : A ∉ tensorStrip 0 b.val := by
        intro hb
        apply hVrank
        obtain ⟨B, hB⟩ := (mem_tensorStrip_column_iff _ _).mp hb
        exact (exists_tensorOfV_iff_rank_tensorFlattenV_le_one A hA).mp ⟨b.val, B, hB⟩
      let T : Finset (NonzeroVector p × NonzeroVector q) :=
        Finset.univ.filter (fun ab => A ∈ tensorStrip ab.1.val ab.2.val)
      have hcard : T.card ≤ 3 := by
        have hc := card_tensorStrip_mem_le_three A hnR hnC
        simpa only [Fintype.card_subtype] using hc
      have hsum : (∑ a, ∑ b, e a b) = ∑ ab ∈ T, e ab.1 ab.2 := by
        rw [← Fintype.sum_prod_type (fun ab : NonzeroVector p × NonzeroVector q => e ab.1 ab.2)]
        symm
        apply Finset.sum_subset (Finset.subset_univ T)
        intro ab _ hab
        apply he0
        intro h
        exact hab (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hsq : (∑ ab ∈ T, e ab.1 ab.2 ^ 2) ≤ ∑ a, ∑ b, e a b ^ 2 := by
        rw [← Fintype.sum_prod_type (fun ab : NonzeroVector p × NonzeroVector q => e ab.1 ab.2 ^ 2)]
        exact Finset.sum_le_univ_sum_of_nonneg (fun ab => sq_nonneg (e ab.1 ab.2))
      have hcardR : (T.card : ℝ) ≤ 3 := by exact_mod_cast hcard
      have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := fun ab => e ab.1 ab.2)
      have hnon : 0 ≤ ∑ ab ∈ T, e ab.1 ab.2 ^ 2 :=
        Finset.sum_nonneg (fun ab _ => sq_nonneg _)
      rw [hF, hsum]
      calc
        _ ≤ (T.card : ℝ) * ∑ ab ∈ T, e ab.1 ab.2 ^ 2 := hcs
        _ ≤ 3 * ∑ ab ∈ T, e ab.1 ab.2 ^ 2 :=
          mul_le_mul_of_nonneg_right hcardR hnon
        _ ≤ 3 * (∑ a, ∑ b, e a b ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ ≤ _ := by nlinarith only [hVE, hWE]

end Grassmann.BilinearForms
