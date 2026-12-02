import UniqueGames.ConstantRegime.GrassmannAgreement.VertexwiseListDecode

/-!
# High-consistency Grassmann descent

This file starts the robust binary Grassmann decoding route.  The main theorem
here is the one-step high-consistency descent: if a `k`-patch family has pair
agreement at least `1 - ε`, then the plurality-descended `(k-1)`-patch family has lower pair
agreement at least `1 - 2ε / (1 - Δ)`, assuming the usual Grassmann incidence swap and
diagonal/off-diagonal decomposition.

The file also proves the binary diagonal estimate `Δ_j ≤ 1/3` for `j ≥ 2`, yielding the crude
one-step error update `ε ↦ 3ε` used for the iterated theorem.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement

/-- One-step high-consistency error update from the descent calculation. -/
def highConsistencyDescentError (diag ε : ℝ) : ℝ :=
  2 * ε / (1 - diag)

lemma one_sub_highConsistencyDescentError_le_zero_of_one_lt
    {diag ε : ℝ}
    (hdiag_nonneg : 0 ≤ diag)
    (hdiag_lt_one : diag < 1)
    (hε : 1 < ε) :
    1 - highConsistencyDescentError diag ε ≤ 0 := by
  unfold highConsistencyDescentError
  have hden_pos : 0 < 1 - diag := by linarith
  have hden_le_one : 1 - diag ≤ 1 := by linarith
  have hlarge : 1 ≤ 2 * ε / (1 - diag) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith
  nlinarith

/--
The clipped descent quantity `β(1 - ε)` dominates the displayed high-consistency lower bound.

When `ε ≤ 1`, this is the usual algebraic estimate.  When `ε > 1`, the displayed lower bound is
nonpositive and the clipped quantity is nonnegative.
-/
theorem one_sub_highConsistencyDescentError_le_grassmannBeta_one_sub
    {diag ε : ℝ}
    (hdiag_nonneg : 0 ≤ diag)
    (hdiag_lt_one : diag < 1) :
    1 - highConsistencyDescentError diag ε ≤ grassmannBeta diag (1 - ε) := by
  by_cases hε1 : ε ≤ 1
  · simpa [highConsistencyDescentError] using
      one_sub_two_mul_div_le_grassmannBeta_one_sub
        (diag := diag) (ξ := ε) hdiag_lt_one
  · have hε_gt : 1 < ε := lt_of_not_ge hε1
    exact le_trans
      (one_sub_highConsistencyDescentError_le_zero_of_one_lt
        hdiag_nonneg hdiag_lt_one hε_gt)
      (grassmannBeta_nonneg diag (1 - ε))

/--
One-step high-consistency descent for the concrete plurality decoder, modulo the same two
Grassmann counting facts used by the existing descent theorem.
-/
theorem pairAgreement_descend_high_of_concrete_plurality_geometry
    (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)] [Nonempty (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ W : GrassmannSubspace 𝔽 V k, Nonempty (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    [∀ W S,
      Decidable
        (grassmannGoodFace 𝔽 V (r := r) (k := k) f (grassmannPlurality 𝔽 V f) W S)]
    [∀ W S T,
      Decidable
        (grassmannFaceConsistent 𝔽 V (r := r) (k := k) (grassmannPlurality 𝔽 V f) W S T)]
    {ε diag lowerPairAgreement : ℝ}
    (hdiag_nonneg : 0 ≤ diag)
    (hdiag_lt_one : diag < 1)
    (hlower_nonneg : 0 ≤ lowerPairAgreement)
    (hpair : 1 - ε ≤ grassmannPairAgreement 𝔽 V (r := r) f)
    (hswap :
      grassmannIncidenceAgreement 𝔽 V (r := r) f (grassmannPlurality 𝔽 V f) =
        Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
          incidenceDensity
            (GrassmannFaceUnder 𝔽 V (r := r))
            (grassmannGoodFace 𝔽 V f (grassmannPlurality 𝔽 V f)) W))
    (hdecomp :
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W =>
          Probability.avg (fun T : GrassmannFaceUnder 𝔽 V (r := r) W =>
            if grassmannFaceConsistent 𝔽 V (r := r) (k := k)
                (grassmannPlurality 𝔽 V f) W S T then (1 : ℝ)
            else 0))) ≤
        diag + (1 - diag) * lowerPairAgreement) :
    1 - highConsistencyDescentError diag ε ≤ lowerPairAgreement := by
  by_cases hε1 : ε ≤ 1
  · have htheta0 : 0 ≤ 1 - ε := by linarith
    have hdesc :
        grassmannBeta diag (1 - ε) ≤ lowerPairAgreement := by
      simpa [grassmannBeta] using
        grassmann_descentAlpha_le_pairAgreement_of_concrete_plurality_geometry
          𝔽 V f hlower_nonneg htheta0 hdiag_lt_one hpair hswap hdecomp
    exact le_trans
      (one_sub_highConsistencyDescentError_le_grassmannBeta_one_sub
        hdiag_nonneg hdiag_lt_one)
      hdesc
  · have hε_gt : 1 < ε := lt_of_not_ge hε1
    exact le_trans
      (one_sub_highConsistencyDescentError_le_zero_of_one_lt
        hdiag_nonneg hdiag_lt_one hε_gt)
      hlower_nonneg

/-- If the diagonal mass is at most `1/3`, the high-consistency update loses at most `3ε`. -/
lemma highConsistencyDescentError_le_three_mul_of_diag_le_one_third
    {diag ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hdiag_le : diag ≤ (1 : ℝ) / 3) :
    highConsistencyDescentError diag ε ≤ 3 * ε := by
  unfold highConsistencyDescentError
  have hden_pos : 0 < 1 - diag := by nlinarith
  have hfactor : 2 / (1 - diag) ≤ 3 := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  calc
    2 * ε / (1 - diag) = (2 / (1 - diag)) * ε := by ring
    _ ≤ 3 * ε := mul_le_mul_of_nonneg_right hfactor hε0

/--
Crude one-step high-consistency descent with the binary-style diagonal bound `Δ ≤ 1/3`.
-/
theorem pairAgreement_descend_high_crude_of_concrete_plurality_geometry
    (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)] [Nonempty (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ W : GrassmannSubspace 𝔽 V k, Nonempty (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    [∀ W S,
      Decidable
        (grassmannGoodFace 𝔽 V (r := r) (k := k) f (grassmannPlurality 𝔽 V f) W S)]
    [∀ W S T,
      Decidable
        (grassmannFaceConsistent 𝔽 V (r := r) (k := k) (grassmannPlurality 𝔽 V f) W S T)]
    {ε diag lowerPairAgreement : ℝ}
    (hε0 : 0 ≤ ε)
    (hdiag_nonneg : 0 ≤ diag)
    (hdiag_lt_one : diag < 1)
    (hdiag_le : diag ≤ (1 : ℝ) / 3)
    (hlower_nonneg : 0 ≤ lowerPairAgreement)
    (hpair : 1 - ε ≤ grassmannPairAgreement 𝔽 V (r := r) f)
    (hswap :
      grassmannIncidenceAgreement 𝔽 V (r := r) f (grassmannPlurality 𝔽 V f) =
        Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
          incidenceDensity
            (GrassmannFaceUnder 𝔽 V (r := r))
            (grassmannGoodFace 𝔽 V f (grassmannPlurality 𝔽 V f)) W))
    (hdecomp :
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W =>
          Probability.avg (fun T : GrassmannFaceUnder 𝔽 V (r := r) W =>
            if grassmannFaceConsistent 𝔽 V (r := r) (k := k)
                (grassmannPlurality 𝔽 V f) W S T then (1 : ℝ)
            else 0))) ≤
        diag + (1 - diag) * lowerPairAgreement) :
    1 - 3 * ε ≤ lowerPairAgreement := by
  have hstep :
      1 - highConsistencyDescentError diag ε ≤ lowerPairAgreement :=
    pairAgreement_descend_high_of_concrete_plurality_geometry
      𝔽 V f hdiag_nonneg hdiag_lt_one hlower_nonneg hpair hswap hdecomp
  have herr : highConsistencyDescentError diag ε ≤ 3 * ε :=
    highConsistencyDescentError_le_three_mul_of_diag_le_one_third hε0 hdiag_le
  have hleft : 1 - 3 * ε ≤ 1 - highConsistencyDescentError diag ε := by
    linarith
  exact le_trans hleft hstep

/-- Over `F₂`, the hyperplane diagonal mass in a `j`-space is at most `1/3` for `j ≥ 2`. -/
theorem grassmannDiagonalMass_two_le_one_third {j : ℕ} (hj : 2 ≤ j) :
    grassmannDiagonalMass 2 j ≤ (1 : ℝ) / 3 := by
  unfold grassmannDiagonalMass
  norm_num
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ j := by
    have hbase : (1 : ℝ) ≤ 2 := by norm_num
    have h := pow_le_pow_right₀ hbase hj
    norm_num at h
    exact h
  have hden_pos : 0 < (2 : ℝ) ^ j - 1 := by nlinarith
  have hden_ge : (3 : ℝ) ≤ (2 : ℝ) ^ j - 1 := by nlinarith
  have hrecip := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hden_ge
  simpa [one_div] using hrecip

/-- The binary diagonal estimate gives the crude descent multiplier `2 / (1 - Δ_j) ≤ 3`. -/
theorem two_div_one_sub_grassmannDiagonalMass_two_le_three {j : ℕ} (hj : 2 ≤ j) :
    2 / (1 - grassmannDiagonalMass 2 j) ≤ (3 : ℝ) := by
  have hdiag_le := grassmannDiagonalMass_two_le_one_third hj
  have hden_pos : 0 < 1 - grassmannDiagonalMass 2 j := by nlinarith
  rw [div_le_iff₀ hden_pos]
  nlinarith

/-- Binary one-step error update is bounded by `3ε`. -/
theorem highConsistencyDescentError_F2_le_three_mul
    {j : ℕ} (hj : 2 ≤ j) {ε : ℝ} (hε0 : 0 ≤ ε) :
    highConsistencyDescentError (grassmannDiagonalMass 2 j) ε ≤ 3 * ε :=
  highConsistencyDescentError_le_three_mul_of_diag_le_one_third
    hε0 (grassmannDiagonalMass_two_le_one_third hj)

/-- One-step explained-mass lifting error from the note. -/
def highConsistencyLiftError (diag ε μ : ℝ) : ℝ :=
  2 * (ε + μ) / (1 - diag)

/--
If the diagonal mass is at most `1/3`, the lifting error is at most
`3 * (ε + μ)`.
-/
lemma highConsistencyLiftError_le_three_mul_add_of_diag_le_one_third
    {diag ε μ : ℝ}
    (hadd_nonneg : 0 ≤ ε + μ)
    (hdiag_le : diag ≤ (1 : ℝ) / 3) :
    highConsistencyLiftError diag ε μ ≤ 3 * (ε + μ) := by
  unfold highConsistencyLiftError
  have hden_pos : 0 < 1 - diag := by nlinarith
  have hfactor : 2 / (1 - diag) ≤ 3 := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  calc
    2 * (ε + μ) / (1 - diag) = (2 / (1 - diag)) * (ε + μ) := by ring
    _ ≤ 3 * (ε + μ) := mul_le_mul_of_nonneg_right hfactor hadd_nonneg

/-- Binary one-step lifting error is bounded by `3 * (ε + μ)`. -/
theorem highConsistencyLiftError_F2_le_three_mul_add
    {j : ℕ} (hj : 2 ≤ j) {ε μ : ℝ}
    (hadd_nonneg : 0 ≤ ε + μ) :
    highConsistencyLiftError (grassmannDiagonalMass 2 j) ε μ ≤ 3 * (ε + μ) :=
  highConsistencyLiftError_le_three_mul_add_of_diag_le_one_third
    hadd_nonneg (grassmannDiagonalMass_two_le_one_third hj)

/-- Generous closed-form error budget for the eventual binary robust Grassmann decoder. -/
def robustGrassmannErrorF2 (r : ℕ) (ξ : ℝ) : ℝ :=
  (100 : ℝ) * (9 : ℝ) ^ r * ξ

lemma robustGrassmannErrorF2_nonneg {r : ℕ} {ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    0 ≤ robustGrassmannErrorF2 r ξ := by
  unfold robustGrassmannErrorF2
  positivity

lemma descentPlaneError_le_robustGrassmannErrorF2
    {r : ℕ} {ξ ε₂ : ℝ}
    (hξ0 : 0 ≤ ξ)
    (hε₂ : ε₂ ≤ (3 : ℝ) ^ (r - 2) * ξ) :
    8 * ε₂ ≤ robustGrassmannErrorF2 r ξ := by
  have hε₂_bound : 8 * ε₂ ≤ 8 * ((3 : ℝ) ^ (r - 2) * ξ) := by
    nlinarith
  have hpow_nonneg : 0 ≤ (3 : ℝ) ^ (r - 2) := by positivity
  have hright_nonneg : 0 ≤ (3 : ℝ) ^ (r - 2) * ξ := mul_nonneg hpow_nonneg hξ0
  have hpow_le : (3 : ℝ) ^ (r - 2) ≤ (9 : ℝ) ^ r := by
    have h3pow_le : (3 : ℝ) ^ (r - 2) ≤ (3 : ℝ) ^ r := by
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le r 2)
    have h3pow_le_9pow : (3 : ℝ) ^ r ≤ (9 : ℝ) ^ r := by
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) r
    exact le_trans h3pow_le h3pow_le_9pow
  have hscaled : 8 * ((3 : ℝ) ^ (r - 2) * ξ) ≤
      100 * ((9 : ℝ) ^ r * ξ) := by
    have hmul := mul_le_mul_of_nonneg_right hpow_le hξ0
    nlinarith
  unfold robustGrassmannErrorF2
  nlinarith

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
