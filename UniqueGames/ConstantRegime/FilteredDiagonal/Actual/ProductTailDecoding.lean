import Probability.FDist.LinearForm
import Probability.FDist.Partition
import Probability.FDist.TotalVariation.Basic
import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ProductTail

/-!
# Singleton decoding for the explicit product tail law

Off-codebook rank-one frequencies have uniform zero probability. They fit inside the ordinary
nonsingleton mass budget. Only mass outside the entire rank-one image contributes an error term.
-/

namespace UniqueGames.ConstantRegime

open Boolean Probability

noncomputable section

theorem filteredDiagAmbientZeroProb_productTailLaw_offCodebook
    {q m r : ℕ} [NeZero q] [Fact q.Prime]
    (y : FilteredDiagAmbient q m r) (hy : ¬filteredDiagCodebookPred y) :
    filteredDiagAmbientZeroProb (filteredDiagProductTailLaw q m r).p y = 1 / q := by
  classical
  let P (b : FilteredDiagAmbient q m r) := (∑ z, y z * b z) = 0
  let w (z : FilteredDiagTuple m r) := if filteredDiagIsDiagTuple z then 0 else y z
  let D (X : Fin m → Fin (r + 1) → ZMod q) :=
    ∑ z, if filteredDiagIsDiagTuple z then y z * filteredDiagCoordProduct (X (z 0)) else 0
  have hw : ∃ z, w z ≠ 0 := by
    by_contra! h
    apply hy
    intro z hz
    simpa [w, hz] using h z
  rcases hw with ⟨z, hz⟩
  have hP : filteredDiagAmbientZeroProb (filteredDiagProductTailLaw q m r).p y =
      (filteredDiagProductTailLaw q m r).prob P := by
    unfold filteredDiagAmbientZeroProb wavg FDist.prob FDist.probNNReal
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : P b <;> simp [P] at hb ⊢ <;> simp [hb]
  have hsection (X : Fin m → Fin (r + 1) → ZMod q) :
      (FDist.uniform (FilteredDiagAmbient q m r)).prob
        (fun U => P (filteredDiagProductTail X U)) = 1 / q := by
    have hsplit (U : FilteredDiagAmbient q m r) :
        (∑ z, y z * filteredDiagProductTail X U z) = D X + ∑ z, w z * U z := by
      unfold D
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : filteredDiagIsDiagTuple j <;> simp [w, filteredDiagProductTail, hj]
    have heq (U : FilteredDiagAmbient q m r) :
        P (filteredDiagProductTail X U) ↔ (∑ j, w j * U j) = -D X := by
      change (∑ j, y j * filteredDiagProductTail X U j) = 0 ↔ _
      rw [hsplit]
      constructor <;> intro h <;> linear_combination h
    refine ((FDist.uniform _).prob_congr heq).trans ?_
    simpa using FDist.uniform_prob_sum_mul_eq w hz (-D X)
  rw [hP, filteredDiagProductTailLaw, FDist.prob_map_preimage, FDist.prob_prod_fiberwise_fst]
  simp_rw [hsection, ← Finset.sum_mul, ← NNReal.coe_sum, (FDist.uniform _).mass_one]
  simp

theorem filteredDiagOffCodebookAcceptance_productTailLaw
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    filteredDiagOffCodebookAcceptance (filteredDiagProductTailLaw q m r).p F =
      (1 : ℝ) / q * filteredDiagOffCodebookMass (filteredDiagNormalizedProofMass F) := by
  classical
  unfold filteredDiagOffCodebookAcceptance filteredDiagOffCodebookMass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy => by
    rw [filteredDiagAmbientZeroProb_productTailLaw_offCodebook y (Finset.mem_filter.mp hy).2]

theorem filteredDiagGap_pos_of_arity {q d : ℕ} (hq : 2 ≤ q) (hd : 3 ≤ d) :
    0 < filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq1
  let b : ℝ := ((q : ℝ) - 1) / q
  have hb0 : 0 < b := div_pos (sub_pos.mpr hq1) hq0
  have hb1 : b < 1 := (div_lt_iff₀ hq0).mpr (by linarith)
  have hc0 : 0 < filteredDiagC q d := by
    change 0 < 1 - b ^ (d - 2)
    apply sub_pos.mpr
    simpa using (pow_right_strictAnti₀ hb0 hb1 (show 0 < d - 2 by omega))
  have hc1 : filteredDiagC q d < 1 := by
    change 1 - b ^ (d - 2) < 1
    exact sub_lt_self _ (pow_pos hb0 _)
  have hmin : 1 < filteredDiagFoldedMinSupport q := by
    unfold filteredDiagFoldedMinSupport
    split <;> omega
  have hpow := pow_right_strictAnti₀ hc0 hc1 hmin
  apply sub_pos.mpr
  unfold filteredDiagHonestCoeff filteredDiagBadCoeff filteredDiagAcceptCoeff filteredDiagRawCoeff
  exact div_lt_div_of_pos_right
    (add_lt_add_right (mul_lt_mul_of_pos_left hpow (sub_pos.mpr hq1)) _) hq0

/-- For the explicit sampler, only omitted rank-one mass reduces the decoding margin. -/
theorem exists_filteredDiagSingletonLineMass_ge_of_productTailAcceptance
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime] (hq : 2 ≤ q) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof F) {ε : ℝ}
    (hacc : filteredDiagBaseline q (r + 2) (filteredDiagAnswerSize q ℓ) +
        (1 - filteredDiagBadCoeff q (r + 2)) * filteredDiagOmittedRankOneMass F + ε ≤
      filteredDiagEdgeAcceptance (filteredDiagProductTailLaw q m r).p F F (Equiv.refl (Fin m))) :
    ∃ i : Fin m,
      ε / ((m : ℝ) * (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))) ≤
        filteredDiagAmbientBasisMass (filteredDiagNormalizedProofMass F) i := by
  have hgap := filteredDiagGap_pos_of_arity hq (show 3 ≤ r + 2 by omega)
  apply exists_filteredDiagBasisMass_ge_of_normalizedCoeffAcceptance hq hm F hF hgap
  let μ := (filteredDiagProductTailLaw q m r).p
  let ν := filteredDiagNormalizedProofMass F
  have hz : ν 0 = 0 := by
    unfold ν filteredDiagNormalizedProofMass
    rw [filteredDiagProofMass_zero_eq_zero F hF, zero_div]
  have hμ := filteredDiagProductTailLaw_sum (q := q) (m := m) (r := r)
  have hexpand := filteredDiagEdgeAcceptance_self_eq_codebook_add_outside μ hμ F
  have hcode (c : Fin m → ZMod q) := filteredDiagCodebookZeroProb_productTailLaw (r := r) hq c
  simp_rw [show ∀ c, filteredDiagCodebookZeroProb μ c = _ from hcode,
    show filteredDiagOffCodebookAcceptance μ F = _ from filteredDiagOffCodebookAcceptance_productTailLaw F]
    at hexpand
  rw [filteredDiagAugmentedCoeffAcceptance_eq_codebook_add_empty _ hz]
  have hoff := filteredDiagOffCodebookMass_nonneg ν (filteredDiagNormalizedProofMass_nonneg F)
  have hout := mul_le_mul_of_nonneg_right
    (filteredDiagUniformCoeff_le_badCoeff (q := q) (d := r + 2) hq) hoff
  have homit := filteredDiagOmittedRankOneAcceptance_le_mass μ hμ F
  linarith only [hacc, hexpand, hout, homit]

end

end UniqueGames.ConstantRegime
