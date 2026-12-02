import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ProductTailGame
import UniqueGames.ConstantRegime.FilteredDiagonal.ProductTail.RankTwo

/-!
# Soundness of the product-tail test

The baseline uses the larger of the bad folded coefficient and the square of the
honest coefficient. This bounds the entire non-dictator sector, so the remaining
acceptance above the baseline is controlled by the unique-game value.
-/

namespace UniqueGames.ConstantRegime

open Games

noncomputable section

/-- Coefficient bound covering both the retained and omitted non-dictator sectors. -/
def filteredDiagProductTailBadCoeff (q d : ℕ) : ℝ :=
  max (filteredDiagBadCoeff q d) (filteredDiagHonestCoeff q d ^ 2)

def filteredDiagProductTailBaseline (q d Q : ℕ) : ℝ :=
  1 / Q + (1 - 1 / Q) * filteredDiagProductTailBadCoeff q d

theorem filteredDiagHonestCoeff_lt_one {q d : ℕ} (hq : 2 ≤ q) :
    filteredDiagHonestCoeff q d < 1 := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq0 : (0 : ℝ) < q := by linarith
  have hC : filteredDiagC q d < 1 := by
    unfold filteredDiagC
    exact sub_lt_self _ (pow_pos (div_pos (sub_pos.mpr hq1) hq0) _)
  unfold filteredDiagHonestCoeff filteredDiagAcceptCoeff filteredDiagRawCoeff
  rw [pow_one, div_lt_iff₀ hq0, one_mul]
  have h := mul_lt_mul_of_pos_left hC (sub_pos.mpr hq1)
  linarith only [h]

theorem filteredDiagProductTailBadCoeff_lt_honest {q d : ℕ} (hq : 2 ≤ q) (hd : 3 ≤ d) :
    filteredDiagProductTailBadCoeff q d < filteredDiagHonestCoeff q d := by
  let : NeZero q := ⟨by omega⟩
  have hb := sub_pos.mp (filteredDiagGap_pos_of_arity hq hd)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hH : 0 < filteredDiagHonestCoeff q d :=
    (one_div_pos.mpr hq0).trans_le
      ((filteredDiagUniformCoeff_le_badCoeff hq).trans hb.le)
  apply max_lt hb
  simpa only [pow_two, one_mul] using mul_lt_mul_of_pos_right (filteredDiagHonestCoeff_lt_one hq) hH

/-- For nonbinary alphabets the rank-two bound is covered by the original bad coefficient. -/
theorem filteredDiagProductTailBadCoeff_eq_of_three_le {q d : ℕ} (hq : 3 ≤ q) :
    filteredDiagProductTailBadCoeff q d = filteredDiagBadCoeff q d := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ q by omega))
  apply max_eq_left
  apply sub_nonneg.mp
  unfold filteredDiagBadCoeff filteredDiagHonestCoeff filteredDiagFoldedMinSupport
  simp only [ite_eq_right (show q ≠ 2 by omega), filteredDiagAcceptCoeff,
    filteredDiagRawCoeff, pow_one]
  let c := filteredDiagC q d
  change (1 + ((q : ℝ) - 1) * c ^ 2) / q - ((1 + ((q : ℝ) - 1) * c) / q) ^ 2 ≥ 0
  have he : (1 + ((q : ℝ) - 1) * c ^ 2) / q - ((1 + ((q : ℝ) - 1) * c) / q) ^ 2 =
      (((q : ℝ) - 1) / (q : ℝ) ^ 2) * (1 - c) ^ 2 := by
    field_simp
    ring
  rw [he]
  positivity

theorem filteredDiagProductTailEdgeAcceptance_le_singletonOverlap
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime] (hq : 2 ≤ q) (hr : 1 ≤ r)
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hFv : filteredDiagFoldedProof Fv) (σ : Equiv.Perm (Fin m)) :
    filteredDiagEdgeAcceptance (filteredDiagProductTailLaw q m r).p Fu Fv σ ≤
      filteredDiagProductTailBaseline q (r + 2) (filteredDiagAnswerSize q ℓ) +
      (filteredDiagHonestCoeff q (r + 2) - filteredDiagProductTailBadCoeff q (r + 2)) *
        ∑ i : Fin m, Real.sqrt
          (filteredDiagNormalizedProofMass Fu (filteredDiagBasisVector i) *
            filteredDiagNormalizedProofMass Fv (filteredDiagBasisVector (σ i))) := by
  have h := filteredDiagProductTailEdgeAcceptance_le_alignedSingletonMass_of_omitted_bound
    hq Fu Fv hFv σ (b := filteredDiagProductTailBadCoeff q (r + 2))
    (le_max_left _ _) (filteredDiagProductTailBadCoeff_lt_honest hq (by omega)).le le_rfl
    (fun α β ha hb hm =>
      (filteredDiagProductTailOmittedEdgeCoeff_le_honest_sq hq Fv hFv σ α ha β hb hm).trans
        (le_max_right _ _))
  simpa only [filteredDiagProductTailBaseline, sub_self, zero_mul, add_zero] using h

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- Soundness for an arbitrary folded right proof, with no extra omitted-mass term. -/
theorem filteredDiagProductTailGameAcceptance_le_value_full
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime] [NeZero m] (hq : 2 ≤ q) (hr : 1 ≤ r)
    (G : EdgeUniqueGame X Y (Fin m) E)
    (Fu : X → FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (Fv : Y → FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hFv : ∀ y, filteredDiagFoldedProof (Fv y)) :
    filteredDiagProductTailGameAcceptance G Fu Fv ≤
      filteredDiagProductTailBaseline q (r + 2) (filteredDiagAnswerSize q ℓ) +
      (filteredDiagHonestCoeff q (r + 2) - filteredDiagProductTailBadCoeff q (r + 2)) *
        Real.sqrt (m * G.value) := by
  classical
  let w (e : E) : ℝ := G.q.p e
  let B := filteredDiagProductTailBaseline q (r + 2) (filteredDiagAnswerSize q ℓ)
  let g := filteredDiagHonestCoeff q (r + 2) - filteredDiagProductTailBadCoeff q (r + 2)
  let L (e : E) := ∑ i : Fin m, Real.sqrt
    (filteredDiagNormalizedProofMass (Fu (G.left e)) (filteredDiagBasisVector i) *
      filteredDiagNormalizedProofMass (Fv (G.right e))
        (filteredDiagBasisVector ((G.perm e).symm i)))
  let A (e : E) := filteredDiagEdgeAcceptance (filteredDiagProductTailLaw q m r).p
    (Fu (G.left e)) (Fv (G.right e)) (G.perm e).symm
  have hg : 0 ≤ g := sub_nonneg.mpr (filteredDiagProductTailBadCoeff_lt_honest hq (by omega)).le
  have hw : ∑ e, w e = 1 := by
    change (∑ e, (G.q.p e : ℝ)) = 1
    exact_mod_cast G.q.mass_one
  have hexpand (e : E) : w e * (B + g * L e) = w e * B + g * (w e * L e) := by ring
  have hL : (∑ e, w e * L e) ≤ Real.sqrt (m * G.value) :=
    filteredDiagGameSingletonOverlap_le_sqrt_value G Fu Fv
  have hA (e : E) : A e ≤ B + g * L e :=
    filteredDiagProductTailEdgeAcceptance_le_singletonOverlap hq hr
      (Fu (G.left e)) (Fv (G.right e)) (hFv (G.right e)) (G.perm e).symm
  change (∑ e, w e * A e) ≤ B + g * Real.sqrt (m * G.value)
  calc
    (∑ e, w e * A e) ≤ ∑ e, w e * (B + g * L e) :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hA e) (NNReal.coe_nonneg _)
    _ = B + g * (∑ e, w e * L e) := by
      simp only [hexpand, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, ← Finset.mul_sum]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hL hg)

/-- A positive acceptance margin forces a quantitative lower bound on the unique-game value. -/
theorem filteredDiagGameValue_ge_of_productTailAcceptance_full
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime] [NeZero m] (hq : 2 ≤ q) (hr : 1 ≤ r)
    (G : EdgeUniqueGame X Y (Fin m) E)
    (Fu : X → FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (Fv : Y → FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hFv : ∀ y, filteredDiagFoldedProof (Fv y))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hacc : filteredDiagProductTailBaseline q (r + 2) (filteredDiagAnswerSize q ℓ) + ε ≤
      filteredDiagProductTailGameAcceptance G Fu Fv) :
    (ε / (filteredDiagHonestCoeff q (r + 2) - filteredDiagProductTailBadCoeff q (r + 2))) ^ 2 / m ≤
      G.value := by
  let g := filteredDiagHonestCoeff q (r + 2) - filteredDiagProductTailBadCoeff q (r + 2)
  have hg : 0 < g := sub_pos.mpr (filteredDiagProductTailBadCoeff_lt_honest hq (by omega))
  have h := filteredDiagProductTailGameAcceptance_le_value_full hq hr G Fu Fv hFv
  have hc : ε / g ≤ Real.sqrt (m * G.value) := by
    apply (div_le_iff₀ hg).mpr
    rw [mul_comm]
    linarith only [h, hacc]
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hs := (Real.le_sqrt (div_nonneg hε hg.le)
    (mul_nonneg hm.le G.toEdgeProjectionGame.value_nonneg)).mp hc
  apply (div_le_iff₀ hm).mpr
  rwa [mul_comm]

end

end UniqueGames.ConstantRegime
