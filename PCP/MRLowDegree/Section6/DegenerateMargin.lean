import PCP.MRLowDegree.Section6.ModifiedClaim1

/-!
# Section 6: absorbing the degenerate-fiber loss

The Section 6 argument of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, works over nondegenerate fibers; the degenerate fibers contribute a loss
`plowDimSection6FixedCoreDegenerateLoss K F m = 2 / |K|^{m-1} + |F|² / |F|^m` per candidate.
This file shows that this loss, multiplied by the size of the canonical raw candidate list, fits
in the gap `θ - 2 · plowDimSection6SzipLoss F m d0` between the Lemma 9 scale
`θ = mrLemma9DimensionTheta K F m d0` and the Schwartz–Zippel loss, so the Lemma 9 constants are
unchanged.  The field-size condition needed (`plowDimSection6DegenerateMarginBudget`) holds
automatically for `m ≥ 3`.
-/

namespace PCP.MRLowDegree
section
open DHK


open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
If `θ = mrLemma9DimensionTheta K F m d0 ≤ 4`, then `4 · plowDimSection6SzipLoss F m d0 ≤ θ`.
-/
theorem four_mul_plowDimSection6SzipLoss_le_mrLemma9DimensionTheta_of_le_four
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4) :
    4 * plowDimSection6SzipLoss F m d0 ≤
      mrLemma9DimensionTheta K F m d0 := by
  let a : ℝ := (d0 : ℝ) / (Fintype.card F : ℝ)
  let x : ℝ := (m : ℝ) * a
  let z : ℝ := mrFourthRoot x
  let w : ℝ := mrEighthRoot (1 / (Fintype.card K : ℝ))
  have harg_left_nonneg : 0 ≤ 2 * ((m - 1 : ℕ) : ℝ) * a := by
    positivity
  have hx_nonneg : 0 ≤ x := by
    dsimp [x, a]
    positivity
  have hz_nonneg : 0 ≤ z := by
    dsimp [z]
    exact mrFourthRoot_nonneg
  have hw_nonneg : 0 ≤ w := by
    dsimp [w]
    exact mrEighthRoot_nonneg
  have hz_pow : z ^ (4 : ℕ) = x := by
    dsimp [z]
    exact mrFourthRoot_pow_four hx_nonneg
  have htheta_lower :
      16 * z ≤ mrLemma9DimensionTheta K F m d0 := by
    unfold mrLemma9DimensionTheta mrDimensionTheta
    dsimp [z, w, x, a]
    nlinarith [hw_nonneg]
  have hz_le : z ≤ 1 / 4 := by
    have : 16 * z ≤ 4 := htheta_lower.trans htheta_le_four
    nlinarith
  have hpred_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.sub_le m 1
  have hpred_mul :
      ((m - 1 : ℕ) : ℝ) * a ≤ x := by
    dsimp [x]
    exact mul_le_mul_of_nonneg_right hpred_le (by positivity)
  have hleft_nonneg :
      0 ≤ 4 * Real.sqrt (2 * ((m - 1 : ℕ) : ℝ) * a) := by
    positivity
  have hright_nonneg :
      0 ≤ 16 * z := by
    positivity
  have hmain :
      4 * Real.sqrt (2 * ((m - 1 : ℕ) : ℝ) * a) ≤
        16 * z := by
    have hz_sq_le : z ^ (2 : ℕ) ≤ (1 / 4 : ℝ) ^ (2 : ℕ) :=
      (sq_le_sq₀ hz_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ))).2 hz_le
    have hz_four_le :
        z ^ (4 : ℕ) ≤ (1 / 4 : ℝ) ^ (2 : ℕ) * z ^ (2 : ℕ) := by
      calc
        z ^ (4 : ℕ) = z ^ (2 : ℕ) * z ^ (2 : ℕ) := by ring
        _ ≤ (1 / 4 : ℝ) ^ (2 : ℕ) * z ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right hz_sq_le (sq_nonneg z)
    have hz_four_scaled :
        32 * z ^ (4 : ℕ) ≤ (16 * z) ^ (2 : ℕ) := by
      nlinarith [hz_four_le, sq_nonneg z]
    have hsquare :
        (4 * Real.sqrt (2 * ((m - 1 : ℕ) : ℝ) * a)) ^ (2 : ℕ) ≤
          (16 * z) ^ (2 : ℕ) := by
      rw [mul_pow, Real.sq_sqrt harg_left_nonneg]
      nlinarith [hpred_mul, hz_pow, hz_four_scaled]
    exact (sq_le_sq₀ hleft_nonneg hright_nonneg).1 hsquare
  unfold plowDimSection6SzipLoss
  dsimp [a] at hmain
  exact hmain.trans htheta_lower

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The field-size condition `4 · plowDimSection6FixedCoreDegenerateLoss K F m ≤ θ²`, with
`θ = mrLemma9DimensionTheta K F m d0`, under which the degenerate-fiber loss of the canonical raw
list is absorbed (`plowDimSection6CanonicalDegenerateListLoss_le_margin`).
-/
def plowDimSection6DegenerateMarginBudget
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) : Prop :=
  4 * plowDimSection6FixedCoreDegenerateLoss K F m ≤
    (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ)

omit [Algebra K F] [Fintype Fˣ] in
/--
Under `2(m-1)d0/|F| < 1`, `2(m-1)d0/|F| ≤ θ²/4`, `θ ≤ 4` and
`plowDimSection6DegenerateMarginBudget K F m d0`, the number of candidates of the canonical raw
list times the degenerate-fiber loss is at most `θ - 2 · plowDimSection6SzipLoss F m d0` (the
Claim 1 margin), where `θ = mrLemma9DimensionTheta K F m d0`.
-/
theorem plowDimSection6CanonicalDegenerateListLoss_le_margin
    (B : ManifoldAmbient F m → F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hplotkin_field :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) / 4)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hbudget : plowDimSection6DegenerateMarginBudget K F m d0) :
    (((plowDimSection6FixedCoreCanonicalRawList
        (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates.card : ℝ) *
        plowDimSection6FixedCoreDegenerateLoss K F m) ≤
      mrLemma9DimensionTheta K F m d0 -
        2 * plowDimSection6SzipLoss F m d0 := by
  classical
  let raw :=
    plowDimSection6FixedCoreCanonicalRawList
      (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one
  let theta : ℝ := mrLemma9DimensionTheta K F m d0
  let eps0 : ℝ := plowDimSection6SzipLoss F m d0
  let degLoss : ℝ := plowDimSection6FixedCoreDegenerateLoss K F m
  have htheta_pos : 0 < theta := by
    dsimp [theta]
    exact mrLemma9DimensionTheta_pos K F m d0
  have hcard :
      (raw.candidates.card : ℝ) ≤ 2 / theta := by
    dsimp [theta]
    exact
      LowDegreeHeavyList.card_le_two_div_tau
        (K := F) (n := m) (d := 2 * (m - 1) * d0) (B := B)
        (H := raw) (mrLemma9DimensionTheta_pos K F m d0) hplotkin_field
  have hdeg_nonneg : 0 ≤ degLoss := by
    dsimp [degLoss, plowDimSection6FixedCoreDegenerateLoss]
    positivity
  have hraw_le :
      (raw.candidates.card : ℝ) * degLoss ≤ (2 / theta) * degLoss :=
    mul_le_mul_of_nonneg_right hcard hdeg_nonneg
  have hdeg_le :
      degLoss ≤ theta ^ (2 : ℕ) / 4 := by
    dsimp [plowDimSection6DegenerateMarginBudget, theta, degLoss] at hbudget
    nlinarith
  have hscaled :
      (2 / theta) * degLoss ≤ theta / 2 := by
    calc
      (2 / theta) * degLoss = (2 * degLoss) / theta := by ring
      _ ≤ (theta ^ (2 : ℕ) / 2) / theta := by
        exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt htheta_pos)
      _ = theta / 2 := by
        field_simp [ne_of_gt htheta_pos]
  have hfour :
      4 * eps0 ≤ theta := by
    dsimp [theta, eps0]
    exact
      four_mul_plowDimSection6SzipLoss_le_mrLemma9DimensionTheta_of_le_four
        K F m d0 htheta_le_four
  have hhalf_margin :
      theta / 2 ≤ theta - 2 * eps0 := by
    nlinarith
  calc
    (((plowDimSection6FixedCoreCanonicalRawList
        (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates.card : ℝ) *
        plowDimSection6FixedCoreDegenerateLoss K F m)
        = (raw.candidates.card : ℝ) * degLoss := by
          rfl
    _ ≤ (2 / theta) * degLoss := hraw_le
    _ ≤ theta / 2 := hscaled
    _ ≤ theta - 2 * eps0 := hhalf_margin

omit [DecidableEq F] [Fintype Fˣ] in
/--
For `m ≥ 3`, `plowDimSection6DegenerateMarginBudget K F m d0` holds.  Since `K ⊆ F` gives
`|K| ≤ |F|`, the degenerate-fiber loss is `O(1 / |K|)`, while `θ²` contains a large constant
multiple of `1 / |K|`.
-/
theorem plowDimSection6DegenerateMarginBudget_of_three_le
    (hm : 3 ≤ m) :
    plowDimSection6DegenerateMarginBudget K F m d0 := by
  let Kcard : ℝ := Fintype.card K
  let Fcard : ℝ := Fintype.card F
  let degLoss : ℝ := plowDimSection6FixedCoreDegenerateLoss K F m
  let theta : ℝ := mrLemma9DimensionTheta K F m d0
  let s : ℝ := Real.sqrt (1 / Kcard)
  let v : ℝ := mrEighthRoot (1 / Kcard)
  have hK_pos : 0 < Kcard := by
    dsimp [Kcard]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hF_pos : 0 < Fcard := by
    dsimp [Fcard]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hK_ge_one : 1 ≤ Kcard := by
    dsimp [Kcard]
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card K))
  have hcard_nat : Fintype.card K ≤ Fintype.card F := by
    exact Fintype.card_le_of_injective
      (algebraMap K F) (RingHom.injective (algebraMap K F))
  have hcard : Kcard ≤ Fcard := by
    dsimp [Kcard, Fcard]
    exact_mod_cast hcard_nat
  have hpow_ge :
      Kcard ≤ Kcard ^ (m - 1) := by
    simpa using
      (pow_le_pow_right₀ hK_ge_one (by omega : 1 ≤ m - 1) :
        Kcard ^ (1 : ℕ) ≤ Kcard ^ (m - 1))
  have hfirst :
      2 / Kcard ^ (m - 1) ≤ 2 / Kcard := by
    exact div_le_div_of_nonneg_left (by norm_num) hK_pos hpow_ge
  have hsecond_F :
      Fcard ^ (2 : ℕ) / Fcard ^ m ≤ 1 / Fcard := by
    dsimp [Fcard]
    exact card_sq_div_card_pow_le_inv_card_of_three_le (F := F) (m := m) hm
  have hsecond_K :
      1 / Fcard ≤ 1 / Kcard :=
    one_div_le_one_div_of_le hK_pos hcard
  have hdegLoss :
      degLoss ≤ 3 * (1 / Kcard) := by
    calc
      degLoss =
          2 / Kcard ^ (m - 1) + Fcard ^ (2 : ℕ) / Fcard ^ m := by
            rfl
      _ ≤ 2 / Kcard + 1 / Kcard :=
            add_le_add hfirst (hsecond_F.trans hsecond_K)
      _ = 3 * (1 / Kcard) := by
            ring
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    positivity
  have hv_nonneg : 0 ≤ v := by
    dsimp [v]
    exact mrEighthRoot_nonneg
  have htheta_nonneg : 0 ≤ theta := by
    dsimp [theta]
    exact mrLemma9DimensionTheta_nonneg K F m d0
  have htheta_lower : 16 * s ≤ theta := by
    have hx_nonneg : 0 ≤ 1 / Kcard := by
      positivity
    have hx_le_one : 1 / Kcard ≤ 1 := by
      rw [div_le_iff₀ hK_pos]
      nlinarith [hK_ge_one]
    have hs_le_v : s ≤ v := by
      dsimp [s, v]
      exact (sqrt_le_mrFourthRoot_of_le_one hx_nonneg hx_le_one).trans
        (mrFourthRoot_le_mrEighthRoot_of_le_one hx_le_one)
    have hs_scaled : 16 * s ≤ 16 * v :=
      mul_le_mul_of_nonneg_left hs_le_v (by norm_num)
    have htheta_lower_v : 16 * v ≤ theta := by
      have hfield_root_nonneg :
          0 ≤
            mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) :=
        mrFourthRoot_nonneg
      dsimp [theta, mrLemma9DimensionTheta, mrDimensionTheta, v, Kcard]
      nlinarith [hfield_root_nonneg]
    exact hs_scaled.trans htheta_lower_v
  have hs_sq : s ^ (2 : ℕ) = 1 / Kcard := by
    dsimp [s]
    rw [Real.sq_sqrt]
    positivity
  have htheta_sq :
      256 * (1 / Kcard) ≤ theta ^ (2 : ℕ) := by
    have hsquare :
        (16 * s) ^ (2 : ℕ) ≤ theta ^ (2 : ℕ) :=
      (sq_le_sq₀ (by positivity) htheta_nonneg).2 htheta_lower
    have hleft :
        (16 * s) ^ (2 : ℕ) = 256 * (1 / Kcard) := by
      rw [mul_pow, hs_sq]
      norm_num
    simpa [hleft] using hsquare
  dsimp [plowDimSection6DegenerateMarginBudget, degLoss, theta]
  nlinarith

end

end
end PCP.MRLowDegree
