import Probability.Average.Basic
import Probability.Average.IndicatorHolder
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Cofactor.CofactorAffinePackets
import Grassmann.BilinearForms.Fiber.Cofactor.CofactorPacketRow
import Grassmann.BilinearForms.Fiber.Cofactor.SharedCofactorCount
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripBudgets
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripAnchor

/-! HR3.22b: the separately squared per-cofactor packet budget. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Anchors Classical
open scoped BigOperators

/-- The actual affine packets, summed only over nonzero columns in B's
column space. This definition does not square a signed sum over B. -/
def tensorCofactorPacketSquareFunction {p q r : ℕ}
    (B : MatrixSpace q r) (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) : ℝ :=
  ∑ b : NonzeroVector q, if b.val ∈ Submodule.span F2 (Set.range B.col) then
    ∑ a : NonzeroVector p,
      tensorFrequencyCosetComponent
        (tensorCofactorColumnSpace b.val (Submodule.span F2 (Set.range B.row)))
        (softTensorProjection Finset.univ f) (tensorOfU a.val B) x ^ 2
  else 0

/-- The broader rank-five row-matched cofactor set has a separate cardinality bound of 32.
This bound does not follow by enlarging the incidence theorem for actual partners. -/
theorem tensor_rankFive_rowMatched_cofactors_card_le {p q r : ℕ}
    (a : NonzeroVector p) (b : NonzeroVector q) (A : TensorSpace p q r) :
    (Finset.univ.filter fun B : MatrixSpace q r => B.rank = 5 ∧
      (∃ C : MatrixSpace p r, A = tensorOfU a.val B + tensorOfV b.val C) ∧
      Submodule.span F2 (Set.range (tensorFlattenUV p q r A).row) =
        Submodule.span F2 (Set.range B.row)).card ≤ 32 := by
  let E := Submodule.span F2 (Set.range (tensorFlattenUV p q r A).row)
  let T := Finset.univ.filter fun B : MatrixSpace q r => B.rank = 5 ∧
    (∃ C : MatrixSpace p r, A = tensorOfU a.val B + tensorOfV b.val C) ∧
    E = Submodule.span F2 (Set.range B.row)
  change T.card ≤ 32
  by_cases hempty : T = ∅
  · simp [hempty]
  obtain ⟨B, hB⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hprop := (Finset.mem_filter.mp hB).2
  have hdim : Module.finrank F2 E = 5 := by
    rw [hprop.2.2, ← Matrix.rank_eq_finrank_span_row]
    exact hprop.1
  have hsub : T ⊆ Finset.univ.filter (fun B : MatrixSpace q r =>
      (∃ C : MatrixSpace p r, A = tensorOfU a.val B + tensorOfV b.val C) ∧
      Submodule.span F2 (Set.range B.row) ≤ E) := by
    intro B hB
    have hh := (Finset.mem_filter.mp hB).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2.1, le_of_eq hh.2.2.symm⟩
  have hc := (Finset.card_le_card hsub).trans (tensorStrip_cofactors_rowSpace_card_le a b A E)
  rw [hdim] at hc
  exact hc

/-- Filtering preserves the existing three-fold centered-strip L2 frame. -/
theorem tensorSoftCentered_total_coefficient_energy_le {p q r : ℕ}
    (S : TensorSpace p q r → Bool) :
    (∑ a : NonzeroVector p, ∑ b : NonzeroVector q, ∑ A : TensorSpace p q r,
      tensorFourierCoeff (softTensorProjection Finset.univ
        (tensorCenteredStripProjection a b (Probability.boolIndicator S))) A ^ 2) ≤
      3 * Probability.avg (Probability.boolIndicator S) := by
  have hmult (A : TensorSpace p q r) : tensorSoftMultiplier A ^ 2 ≤ 1 := by
    by_cases hm : tensorSoftMultiplier A = 0
    · simp [hm]
    have hU : 4 < (tensorFlattenU p q r A).rank := by
      by_contra hn
      exact hm (tensorSoftMultiplier_low A (Or.inl (by omega)))
    have hV : 4 < (tensorFlattenV p q r A).rank := by
      by_contra hn
      exact hm (tensorSoftMultiplier_low A (Or.inr (Or.inl (by omega))))
    have hR : 4 < (tensorFlattenUV p q r A).rank := by
      by_contra hn
      exact hm (tensorSoftMultiplier_low A (Or.inr (Or.inr (by omega))))
    have hh := tensorSoftMultiplier_high A hU hV hR
    nlinarith
  have hle : (∑ a : NonzeroVector p, ∑ b : NonzeroVector q, ∑ A : TensorSpace p q r,
      tensorFourierCoeff (softTensorProjection Finset.univ
        (tensorCenteredStripProjection a b (Probability.boolIndicator S))) A ^ 2) ≤
      ∑ a : NonzeroVector p, ∑ b : NonzeroVector q, ∑ A : TensorSpace p q r,
        tensorFourierCoeff (tensorCenteredStripProjection a b (Probability.boolIndicator S)) A ^ 2 := by
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    apply Finset.sum_le_sum
    intro A _
    rw [tensorFourierCoeff_softTensorProjection_univ, mul_pow]
    exact (mul_le_mul_of_nonneg_right (hmult A) (sq_nonneg _)).trans_eq (one_mul _)
  have hframe := tensorCenteredSquareFunction_mean_le S
  unfold tensorCenteredSquareFunction at hframe
  simp_rw [Probability.avg_sum_comm, tensorFourier_parseval] at hframe
  exact hle.trans hframe

/-- A rank-five cofactor has at most31 nonzero column directions. -/
theorem tensor_rankFive_column_directions_card_le {q r : ℕ}
    (B : MatrixSpace q r) (hB : B.rank = 5) :
    (Finset.univ.filter fun b : NonzeroVector q =>
      b.val ∈ Submodule.span F2 (Set.range B.col)).card ≤ 31 := by
  let E := Submodule.span F2 (Set.range B.col)
  let T := Finset.univ.filter fun b : NonzeroVector q => b.val ∈ E
  have hdim : Module.finrank F2 E = 5 := by
    rw [← Matrix.rank_eq_finrank_span_cols]
    exact hB
  have hcard : Fintype.card E = 32 := by
    rw [Module.card_eq_pow_finrank (K := F2)]
    change 2 ^ Module.finrank F2 E = 32
    rw [hdim]
    norm_num
  let encode (b : T) : {v : E // v ≠ 0} :=
    ⟨⟨b.val.val, (Finset.mem_filter.mp b.property).2⟩,
      fun h => b.val.property (congrArg Subtype.val h)⟩
  have hinj : Function.Injective encode := by
    intro b c h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun v : {v : E // v ≠ 0} => v.val.val) h
  have hc := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_coe, Fintype.card_subtype_compl] at hc
  simp [hcard] at hc
  exact hc

/-- Conditional Bessel is summed over only the31 actual column directions. -/
theorem tensorCofactorPacketSquareFunction_pointwise_le {p q r : ℕ}
    (B : MatrixSpace q r) (hB : B.rank = 5) (S : TensorSpace p q r → Bool)
    (Delta : ℝ)
    (hcol : ∀ b : NonzeroVector q, ∀ x,
      tensorSubmoduleProjection (tensorStrip (r := r) (0 : Fin p → F2) b.val)
        (Probability.boolIndicator S) x ≤ Delta) (x : TensorSpace p q r) :
    tensorCofactorPacketSquareFunction B (Probability.boolIndicator S) x ≤
      31 * (4590 : ℝ)^6 * Delta := by
  have hD : 0 ≤ Delta := by
    have hq : 0 < q := by
      have hh := Matrix.rank_le_height B
      omega
    let b : NonzeroVector q := ⟨Pi.single ⟨0, hq⟩ 1, by simp⟩
    exact (tensorSubmoduleProjection_nonneg _ _
      (fun y => by cases h : S y <;> simp [Probability.boolIndicator, h]) x).trans (hcol b x)
  let P : NonzeroVector q → Prop := fun b => b.val ∈ Submodule.span F2 (Set.range B.col)
  have hsum : tensorCofactorPacketSquareFunction B (Probability.boolIndicator S) x ≤
      ∑ b : NonzeroVector q, if P b then (4590 : ℝ)^6 * Delta else 0 := by
    apply Finset.sum_le_sum
    intro b _
    by_cases hb : P b
    · simp only [P] at hb
      simp only [P, hb, ite_true]
      exact tensorCofactorPacket_row_sq_le B hB b S Delta (hcol b) x
    · simp only [P] at hb
      simp [hb, P]
  have hc : ((Finset.univ.filter P).card : ℝ) ≤ 31 := by
    exact_mod_cast tensor_rankFive_column_directions_card_le B hB
  rw [← Finset.sum_filter] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  calc
    _ ≤ _ := hsum
    _ ≤ 31 * ((4590 : ℝ)^6 * Delta) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) hD)
    _ = _ := by ring

end Grassmann.BilinearForms
