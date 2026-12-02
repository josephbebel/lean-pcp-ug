import PCP.MRLowDegree.DimensionInduction.Parameters
import PCP.MRLowDegree.FourthRoot

/-!
# The error scale `θ_k` of the dimension induction

`PCP.MRLowDegree.DimensionInduction.Parameters` proves the real arithmetic of Lemma 9.1 of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, for an abstract error
scale `θ`.  This file instantiates it with the scale of Lemma 9.1,

`θ_k = 16 * ((k d / |F|)^(1/4) + (1 / |H|)^(1/8))`,

and proves the two facts about it that the arithmetic needs:

* `mrDimensionTheta_le_succ`: `θ_k` is monotone in the dimension `k`;
* `two_mul_dimensionInductionEpsilon_le_mrDimensionTheta_of_le_four`: when `θ_k ≤ 4`, `θ_k`
  dominates the interpolation loss `2 * sqrt(2 (k - 1) d / |F|)`.
-/

namespace PCP.MRLowDegree
section


noncomputable section

/-- The scale `θ_k = 16 * ((k d / |F|)^(1/4) + (1 / |H|)^(1/8))` of Lemma 9.1. -/
def mrDimensionTheta (H F : Type*) [Fintype H] [Fintype F] (k d : ℕ) : ℝ :=
  16 *
    (mrFourthRoot ((k : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) +
      mrEighthRoot (1 / (Fintype.card H : ℝ)))

/-- The MR dimension-induction scale is nonnegative. -/
theorem mrDimensionTheta_nonneg
    (H F : Type*) [Fintype H] [Fintype F] (k d : ℕ) :
    0 ≤ mrDimensionTheta H F k d := by
  have hterm_nonneg :
      0 ≤ mrFourthRoot ((k : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have hbase_nonneg :
      0 ≤ mrEighthRoot (1 / (Fintype.card H : ℝ)) :=
    mrEighthRoot_nonneg
  unfold mrDimensionTheta
  nlinarith

/-- The dimension-induction scale is positive when `H` is a field. -/
theorem mrDimensionTheta_pos
    (H F : Type*) [Field H] [Fintype H] [Fintype F] (k d : ℕ) :
    0 < mrDimensionTheta H F k d := by
  have hcardH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : H)⟩
  have hroot_pos : 0 < mrEighthRoot (1 / (Fintype.card H : ℝ)) :=
    mrEighthRoot_pos (by positivity)
  have hroot_nonneg :
      0 ≤ mrFourthRoot ((k : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  unfold mrDimensionTheta
  nlinarith

/--
`θ_k ≤ θ_(k+1)`: the term `(k d / |F|)^(1/4)` is monotone in `k`.
-/
theorem mrDimensionTheta_le_succ
    (H F : Type*) [Fintype H] [Fintype F] (k d : ℕ) :
    mrDimensionTheta H F k d ≤ mrDimensionTheta H F (k + 1) d := by
  let a : ℝ := (d : ℝ) / (Fintype.card F : ℝ)
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    positivity
  have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ k
  have hmul : (k : ℝ) * a ≤ ((k + 1 : ℕ) : ℝ) * a :=
    mul_le_mul_of_nonneg_right hk ha_nonneg
  have hroot :
      mrFourthRoot ((k : ℝ) * a) ≤ mrFourthRoot (((k + 1 : ℕ) : ℝ) * a) :=
    mrFourthRoot_le hmul
  unfold mrDimensionTheta
  dsimp [a] at hroot
  nlinarith [hroot]

/--
If `(k a)^(1/4) ≤ 1/16` and `a ≥ 0`, then `2 * sqrt(2 (k - 1) a) ≤ 64 * (k a)^(1/4)`.  This is the
elementary comparison behind the inequality `θ_k ≥ 2 ε₀` that Lemma 9.1 uses when `θ_k` is small.
-/
theorem two_mul_sqrt_two_pred_mul_le_sixty_four_fourthRoot_of_le_four
    {a : ℝ} (ha_nonneg : 0 ≤ a) (k : ℕ) :
    mrFourthRoot ((k : ℝ) * a) ≤ 1 / 16 →
      2 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) * a) ≤
        64 * mrFourthRoot ((k : ℝ) * a) := by
  intro hroot_le
  let x : ℝ := (k : ℝ) * a
  let z : ℝ := mrFourthRoot x
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    positivity
  have hz_nonneg : 0 ≤ z := by
    dsimp [z]
    exact mrFourthRoot_nonneg
  have hz_pow : z ^ (4 : ℕ) = x := by
    dsimp [z]
    exact mrFourthRoot_pow_four hx_nonneg
  have hpred_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.sub_le k 1
  have harg_left_nonneg : 0 ≤ 2 * ((k - 1 : ℕ) : ℝ) * a := by
    positivity
  have hleft_nonneg : 0 ≤ 2 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) * a) := by
    positivity
  have hright_nonneg : 0 ≤ 64 * z := by
    positivity
  have hpred_mul :
      ((k - 1 : ℕ) : ℝ) * a ≤ x := by
    dsimp [x]
    exact mul_le_mul_of_nonneg_right hpred_le ha_nonneg
  have hz_le : z ≤ 1 / 16 := by
    simpa [z, x] using hroot_le
  have hz_sq_le : z ^ (2 : ℕ) ≤ (1 / 16 : ℝ) ^ (2 : ℕ) :=
    (sq_le_sq₀ hz_nonneg (by norm_num : 0 ≤ (1 / 16 : ℝ))).2 hz_le
  have hz_four_le :
      z ^ (4 : ℕ) ≤ (1 / 16 : ℝ) ^ (2 : ℕ) * z ^ (2 : ℕ) := by
    calc
      z ^ (4 : ℕ) = z ^ (2 : ℕ) * z ^ (2 : ℕ) := by ring
      _ ≤ (1 / 16 : ℝ) ^ (2 : ℕ) * z ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right hz_sq_le (sq_nonneg z)
  have hz_four_scaled :
      8 * z ^ (4 : ℕ) ≤ (64 * z) ^ (2 : ℕ) := by
    nlinarith [hz_four_le, sq_nonneg z]
  have hsquare :
      (2 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) * a)) ^ (2 : ℕ) ≤
        (64 * z) ^ (2 : ℕ) := by
    rw [mul_pow, Real.sq_sqrt harg_left_nonneg]
    nlinarith [hpred_mul, hz_pow, hz_four_scaled]
  exact (sq_le_sq₀ hleft_nonneg hright_nonneg).1 hsquare

/--
If `(k a)^(1/4) ≤ 1/4` and `a ≥ 0`, then `4 * sqrt(2 (k - 1) a) ≤ 16 * (k a)^(1/4)`.  This is the
comparison for the coefficient `16` of `θ_k`; squaring, `4·2(k-1)a ≤ 256 (k a)^(1/2)` needs only
`(k a)^(1/2) ≤ 32`.
-/
theorem four_mul_sqrt_two_pred_mul_le_sixteen_fourthRoot_of_le_quarter
    {a : ℝ} (ha_nonneg : 0 ≤ a) (k : ℕ) :
    mrFourthRoot ((k : ℝ) * a) ≤ 1 / 4 →
      4 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) * a) ≤
        16 * mrFourthRoot ((k : ℝ) * a) := by
  intro hroot_le
  let x : ℝ := (k : ℝ) * a
  let z : ℝ := mrFourthRoot x
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    positivity
  have hz_nonneg : 0 ≤ z := by
    dsimp [z]
    exact mrFourthRoot_nonneg
  have hz_pow : z ^ (4 : ℕ) = x := by
    dsimp [z]
    exact mrFourthRoot_pow_four hx_nonneg
  have hz_le : z ≤ 1 / 4 := by simpa [z, x] using hroot_le
  have hpred_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.sub_le k 1
  have hpred_mul : ((k - 1 : ℕ) : ℝ) * a ≤ x :=
    mul_le_mul_of_nonneg_right hpred_le ha_nonneg
  have harg_nonneg : 0 ≤ 2 * ((k - 1 : ℕ) : ℝ) * a := by positivity
  have hleft_nonneg : 0 ≤ 4 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) * a) := by positivity
  have hright_nonneg : 0 ≤ 16 * z := by positivity
  have hz_sq_le : z ^ (2 : ℕ) ≤ (1 / 4 : ℝ) ^ (2 : ℕ) :=
    (sq_le_sq₀ hz_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ))).2 hz_le
  have hsquare :
      (4 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) * a)) ^ (2 : ℕ) ≤ (16 * z) ^ (2 : ℕ) := by
    rw [mul_pow, Real.sq_sqrt harg_nonneg]
    nlinarith [hpred_mul, hz_pow, hz_sq_le, sq_nonneg z]
  exact (sq_le_sq₀ hleft_nonneg hright_nonneg).1 hsquare

/--
If `θ_k ≤ 4`, then `θ_k ≥ 4 * sqrt(2 (k - 1) d / |F|)`, four times the interpolation
(Schwartz–Zippel) loss.  Section 6 uses this form;
`two_mul_dimensionInductionEpsilon_le_mrDimensionTheta_of_le_four` is the factor-`2` corollary.
-/
theorem four_mul_dimensionInductionEpsilon_le_mrDimensionTheta_of_le_four
    (H F : Type*) [Fintype H] [Fintype F] (k d : ℕ) :
    mrDimensionTheta H F k d ≤ 4 →
    4 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) *
        ((d : ℝ) / (Fintype.card F : ℝ))) ≤
      mrDimensionTheta H F k d := by
  intro htheta_le_four
  let a : ℝ := (d : ℝ) / (Fintype.card F : ℝ)
  let x : ℝ := (k : ℝ) * a
  let z : ℝ := mrFourthRoot x
  let w : ℝ := mrEighthRoot (1 / (Fintype.card H : ℝ))
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    positivity
  have hz_nonneg : 0 ≤ z := by
    dsimp [z, x]
    exact mrFourthRoot_nonneg
  have hw_nonneg : 0 ≤ w := by
    dsimp [w]
    exact mrEighthRoot_nonneg
  have htheta_lower :
      16 * z ≤ mrDimensionTheta H F k d := by
    unfold mrDimensionTheta
    dsimp [z, w, x, a]
    nlinarith [hw_nonneg]
  have hz_le : z ≤ 1 / 4 := by
    have : 16 * z ≤ 4 := htheta_lower.trans htheta_le_four
    nlinarith
  have hmain :
      4 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) * a) ≤
        16 * z :=
    four_mul_sqrt_two_pred_mul_le_sixteen_fourthRoot_of_le_quarter
      ha_nonneg k (by simpa [z, x] using hz_le)
  exact hmain.trans htheta_lower

/--
The parameter condition of Lemma 9.1: if `θ_k ≤ 4`, then `θ_k ≥ 2 * sqrt(2 (k - 1) d / |F|)`.
-/
theorem two_mul_dimensionInductionEpsilon_le_mrDimensionTheta_of_le_four
    (H F : Type*) [Fintype H] [Fintype F] (k d : ℕ) :
    mrDimensionTheta H F k d ≤ 4 →
    2 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) *
        ((d : ℝ) / (Fintype.card F : ℝ))) ≤
      mrDimensionTheta H F k d := by
  intro htheta_le_four
  have hmain :=
    four_mul_dimensionInductionEpsilon_le_mrDimensionTheta_of_le_four
      H F k d htheta_le_four
  have hsqrt_nonneg :
      0 ≤ Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
    Real.sqrt_nonneg _
  linarith

/--
The gap inequality of the Claim 1-to-Claim 2 step of Lemma 9.1 for the scale `θ_k`: if `θ_k ≤ 4`
and `ε₀ = sqrt(2 (k - 1) d / |F|)`, then
`θ_k ≤ ((8k - 14)θ_k - ε₀) - (8k - 16)θ_k - ε₀`.
-/
theorem claimOne_to_claimTwo_mrTheta_gap_lower_bound_of_le_four
    (H F : Type*) [Fintype H] [Fintype F] (k d : ℕ) :
    mrDimensionTheta H F k d ≤ 4 →
    let theta := mrDimensionTheta H F k d
    let eps0 := Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) *
      ((d : ℝ) / (Fintype.card F : ℝ)))
    theta ≤ (((8 * (k : ℝ) - 14) * theta - eps0) -
        (8 * (k : ℝ) - 16) * theta) - eps0 := by
  intro htheta_le_four theta eps0
  exact claimOne_to_claimTwo_gap_lower_bound k
    (two_mul_dimensionInductionEpsilon_le_mrDimensionTheta_of_le_four
      H F k d htheta_le_four)

/--
The loss calculation of the Claim 2-to-next-Claim 1 step of Lemma 9.1 for the scale `θ_k`: for
`k ≥ 2`, `(8k - 10)θ_k + 2θ_(k+1) ≤ (8(k + 1) - 16)θ_(k+1)`.
-/
theorem claimTwo_to_next_claimOne_mrTheta_loss_bound
    (H F : Type*) [Fintype H] [Fintype F] {k d : ℕ} (hk : 2 ≤ k) :
    (8 * (k : ℝ) - 10) * mrDimensionTheta H F k d +
        2 * mrDimensionTheta H F (k + 1) d ≤
      (8 * ((k + 1 : ℕ) : ℝ) - 16) *
        mrDimensionTheta H F (k + 1) d := by
  exact claimTwo_to_next_claimOne_loss_bound hk
    (mrDimensionTheta_le_succ H F k d)

end

end
end PCP.MRLowDegree
