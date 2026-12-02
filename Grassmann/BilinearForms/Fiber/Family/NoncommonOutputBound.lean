import Probability.Average.Basic
import Probability.Average.IndicatorHolder
import Grassmann.BilinearForms.Fiber.Family.NoncommonIncidence

/-! HR3.12: the global neither-common block, retaining complete signed pairs. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Anchors Classical
open scoped BigOperators

/-- Count complete convolution values before applying Cauchy--Schwarz. -/
theorem tensorSoftStripPairConvolution_neither_common_sq_le {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (X : TensorSpace p q r)
    (hR : (tensorFlattenUV p q r X).rank ≤ 3) :
    (∑ s : NonzeroVector p × NonzeroVector q,
      ∑ t : NonzeroVector p × NonzeroVector q,
        if s.1 ≠ t.1 ∧ s.2 ≠ t.2 ∧
          ¬tensorCommonPCofactor X s.1.val t.1.val s.2.val t.2.val ∧
          ¬tensorCommonQCofactor X s.1.val t.1.val s.2.val t.2.val then
          tensorSoftStripPairConvolution f s t X else 0)^2 ≤
      (2 : ℝ)^32 * ∑ s : NonzeroVector p × NonzeroVector q,
        ∑ t : NonzeroVector p × NonzeroVector q,
          tensorSoftStripPairConvolution f s t X ^ 2 := by
  let J := NonzeroVector p × NonzeroVector q
  let C : J × J → ℝ := fun st => tensorSoftStripPairConvolution f st.1 st.2 X
  let P : J × J → Prop := fun st =>
    st.1.1 ≠ st.2.1 ∧ st.1.2 ≠ st.2.2 ∧
      ¬tensorCommonPCofactor X st.1.1.val st.2.1.val st.1.2.val st.2.2.val ∧
      ¬tensorCommonQCofactor X st.1.1.val st.2.1.val st.1.2.val st.2.2.val
  let T : Finset (J × J) := Finset.univ.filter (fun st => P st ∧ C st ≠ 0)
  have hcard : T.card ≤ 2^32 := by
    convert tensorSoftStripPairConvolution_neither_common_card_le f X hR using 1
    simp only [T, P, C, and_assoc]
    rfl
  have hsum : (∑ st ∈ T, C st) = ∑ s : J, ∑ t : J,
      if P (s, t) then C (s, t) else 0 := by
    rw [show T = Finset.univ.filter (fun st => P st ∧ C st ≠ 0) from rfl,
      Finset.sum_filter, ← Fintype.sum_prod_type (fun st : J × J =>
        if P st then C st else 0)]
    apply Finset.sum_congr rfl
    intro st _
    by_cases hp : P st <;> by_cases hc : C st = 0 <;> simp [hp, hc]
  have henergy : (∑ st ∈ T, C st ^ 2) ≤ ∑ st : J × J, C st ^ 2 := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (fun st _ _ => sq_nonneg (C st))
  have hcardR : (T.card : ℝ) ≤ (2 : ℝ)^32 := by exact_mod_cast hcard
  change (∑ s : J, ∑ t : J, if P (s, t) then C (s, t) else 0)^2 ≤
    (2 : ℝ)^32 * ∑ s : J, ∑ t : J, C (s, t)^2
  rw [← hsum, ← Fintype.sum_prod_type (fun st : J × J => C st ^ 2)]
  calc
    _ ≤ (T.card : ℝ) * ∑ st ∈ T, C st ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (2 : ℝ)^32 * ∑ st ∈ T, C st ^ 2 :=
      mul_le_mul_of_nonneg_right hcardR (Finset.sum_nonneg (fun st _ => sq_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy (by positivity)

/-- The literal rank-three neither-common output block has a global density
bound. The inner convolution and the signed sum of strip pairs remain intact. -/
theorem tensorSoftStripPairConvolution_neither_common_rank_three_aggregate_le {n : ℕ}
    (S : TensorSpace n n n → Bool) (Delta : ℝ) (hDelta : Delta ≤ 1)
    (hAnchor : ∀ D : ProperCutAnchor n, D.complexity ≤ 2 → ∀ x,
      tensorFiberDensity D.frequencySpace (Probability.boolIndicator S) x ≤ Delta) :
    (∑ X : TensorSpace n n n,
      if (tensorFlattenUV n n n X).rank = 3 ∧ ¬IsPartitionRankAtMostTwo X then
        (∑ s : NonzeroVector n × NonzeroVector n,
          ∑ t : NonzeroVector n × NonzeroVector n,
            if s.1 ≠ t.1 ∧ s.2 ≠ t.2 ∧
              ¬tensorCommonPCofactor X s.1.val t.1.val s.2.val t.2.val ∧
              ¬tensorCommonQCofactor X s.1.val t.1.val s.2.val t.2.val then
              tensorSoftStripPairConvolution (Probability.boolIndicator S) s t X else 0)^2
      else 0) ≤ (2 : ℝ)^32 * 4590^12 * 11307 * Delta * Probability.avg (Probability.boolIndicator S) := by
  have hlocal (X : TensorSpace n n n) :=
    tensorSoftStripPairConvolution_neither_common_sq_le (Probability.boolIndicator S) X
  have hsum : (∑ X : TensorSpace n n n,
      if (tensorFlattenUV n n n X).rank = 3 ∧ ¬IsPartitionRankAtMostTwo X then
        (∑ s : NonzeroVector n × NonzeroVector n,
          ∑ t : NonzeroVector n × NonzeroVector n,
            if s.1 ≠ t.1 ∧ s.2 ≠ t.2 ∧
              ¬tensorCommonPCofactor X s.1.val t.1.val s.2.val t.2.val ∧
              ¬tensorCommonQCofactor X s.1.val t.1.val s.2.val t.2.val then
              tensorSoftStripPairConvolution (Probability.boolIndicator S) s t X else 0)^2
      else 0) ≤ (2 : ℝ)^32 * ∑ X : TensorSpace n n n,
        ∑ s : NonzeroVector n × NonzeroVector n,
          ∑ t : NonzeroVector n × NonzeroVector n,
            tensorSoftStripPairConvolution (Probability.boolIndicator S) s t X ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro X _
    split_ifs with h
    · exact hlocal X (by omega)
    · positivity
  have henergy : (∑ X : TensorSpace n n n,
        ∑ s : NonzeroVector n × NonzeroVector n,
          ∑ t : NonzeroVector n × NonzeroVector n,
            tensorSoftStripPairConvolution (Probability.boolIndicator S) s t X ^ 2) =
      Probability.avg (fun x => (∑ a : NonzeroVector n, ∑ b : NonzeroVector n,
        softTensorProjection Finset.univ
          (tensorCenteredStripProjection a b (Probability.boolIndicator S)) x ^ 2)^2) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (γ := TensorSpace n n n)]
    exact tensorSoftStripPairConvolution_energy (Probability.boolIndicator S)
  rw [henergy] at hsum
  calc
    _ ≤ _ := hsum
    _ ≤ (2 : ℝ)^32 *
        (11307 * (4590 : ℝ)^12 * Delta * Probability.avg (Probability.boolIndicator S)) :=
      mul_le_mul_of_nonneg_left
        (tensorSoftCenteredSquareFunction_indicator_second_moment_le S Delta hDelta hAnchor)
        (by positivity)
    _ = _ := by ring

end Grassmann.BilinearForms
