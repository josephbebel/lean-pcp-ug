import PCP.MRLowDegree.DimensionInduction.PaperTheta

/-!
# The scale `θ_k` of Lemma 9.1 with the paper's coefficients

Lemma 9.1 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
uses the scale

`θ_k = 2⁴ · (⁴√(k d / |𝔽|) + ⁸√(1 / |ℍ|))`,

where `𝔽` is the large field (`F` here) and `ℍ` the subfield (`K` here). This file defines it as
`mrLemma9DimensionThetaExact` and proves at this scale the numeric facts the dimension induction
uses. Its coefficients are those of `mrDimensionTheta` (module
`PCP.MRLowDegree.DimensionInduction.Theta`), and hence of `mrLemma9DimensionTheta`;
`mrLemma9DimensionThetaExact_le_mrLemma9DimensionTheta` records the comparison.

## Main results

* `lemma9_claimTwo_loss_le_planePointSoundnessScale_exact`: for every `m ≥ 2`,
  `(8m − 10) · θ_m ≤ 2⁷ · Δ_paper`, with slack `160 · (⁴√(m d/|F|) + ⁸√(1/|K|))`, where
  `Δ_paper = mrTheorem21DeltaLowerBoundPaper K F m d = m · (⁸√(1/|K|) + ⁴√(m d/|F|))`.
  Compare `lemma9_claimTwo_loss_le_planePointSoundnessScale`, stated against
  `mrTheorem21DeltaLowerBound K F m d = m · (8 · ⁸√(1/|K|) + 4 · ⁴√(m d/|F|))`.
  The outer constant `16` of `θ_m` exceeds the outer factor `m` of `Δ_paper` for `m < 16`, but
  the Claim 2 multiplier `8m − 10` supplies the factor `m`, so no case split on `m` is needed.
* The inequalities `X ≤ θ_k` used by the induction:
  `two_mul_dimensionInductionEpsilon_le_mrLemma9DimensionThetaExact_of_le_four` and
  `four_mul_dimensionInductionEpsilon_le_mrLemma9DimensionThetaExact_of_le_four`
  (the Schwartz–Zippel loss of Section 6), and
  `sqrt_two_mul_dim_le_mrLemma9DimensionThetaExact_succ` and
  `sqrt_fiftyOne_mul_eps_le_mrLemma9DimensionThetaExact_succ` (the going-up step of Section 8).
* The Claim 1 → Claim 2 and Claim 2 → Claim 1 inequalities of the induction at this scale.
-/

namespace PCP.MRLowDegree
section

noncomputable section

/-- The scale of Lemma 9.1 of MR with the paper's coefficients:
`θ_k = 2⁴ · (⁴√(k d / |F|) + ⁸√(1 / |K|))`. -/
def mrLemma9DimensionThetaExact
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) : ℝ :=
  16 *
    (mrFourthRoot ((k : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) +
      mrEighthRoot (1 / (Fintype.card K : ℝ)))

/-- `θ_k ≥ 0`. -/
theorem mrLemma9DimensionThetaExact_nonneg
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) :
    0 ≤ mrLemma9DimensionThetaExact K F k d := by
  unfold mrLemma9DimensionThetaExact
  have h1 : 0 ≤ mrFourthRoot ((k : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have h2 : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  nlinarith

/-- `θ_k > 0` over a finite field `K`. -/
theorem mrLemma9DimensionThetaExact_pos
    (K F : Type*) [Field K] [Fintype K] [Fintype F] (k d : ℕ) :
    0 < mrLemma9DimensionThetaExact K F k d := by
  have hcardK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : K)⟩
  have h2 : 0 < mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
    mrEighthRoot_pos (by positivity)
  have h1 : 0 ≤ mrFourthRoot ((k : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  unfold mrLemma9DimensionThetaExact
  nlinarith

/-- `θ_k ≤ θ_{k+1}`. -/
theorem mrLemma9DimensionThetaExact_le_succ
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) :
    mrLemma9DimensionThetaExact K F k d ≤
      mrLemma9DimensionThetaExact K F (k + 1) d := by
  let a : ℝ := (d : ℝ) / (Fintype.card F : ℝ)
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]; positivity
  have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ k
  have hmul : (k : ℝ) * a ≤ ((k + 1 : ℕ) : ℝ) * a :=
    mul_le_mul_of_nonneg_right hk ha_nonneg
  have hroot :
      mrFourthRoot ((k : ℝ) * a) ≤ mrFourthRoot (((k + 1 : ℕ) : ℝ) * a) :=
    mrFourthRoot_le hmul
  have h2 : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  unfold mrLemma9DimensionThetaExact
  dsimp [a] at hroot
  push_cast at hroot ⊢
  nlinarith

/--
`mrLemma9DimensionThetaExact ≤ mrLemma9DimensionTheta`; both are
`16 · (⁴√(k d/|F|) + ⁸√(1/|K|))`.
-/
theorem mrLemma9DimensionThetaExact_le_mrLemma9DimensionTheta
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) :
    mrLemma9DimensionThetaExact K F k d ≤ mrLemma9DimensionTheta K F k d := by
  have h1 : 0 ≤ mrFourthRoot ((k : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have h2 : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  unfold mrLemma9DimensionThetaExact mrLemma9DimensionTheta mrDimensionTheta
  nlinarith

/-!
### The Claim 2 loss against `Δ_paper`
-/

/--
The loss `(8m − 10) · θ_m` of Claim 2 in Lemma 9.1 is at most `2⁷ · Δ_paper`, the error
scale of the plane-vs-point theorem computed from `mrTheorem21DeltaLowerBoundPaper`
(coefficients `1` and `1`), for every `m ≥ 2`.

Writing `A = ⁴√(m d/|F|)` and `B = ⁸√(1/|K|)`:

```
(8m − 10) · θ_m = (8m − 10) · 16 · (A + B) = (128m − 160) · (A + B)
2⁷ · Δ_paper    = 128 · m · (A + B)
```

so the inequality holds with slack `160 · (A + B) ≥ 0`, uniformly in `m`, `d`, `K`, `F`. The
factor `m` needed to dominate the outer constant `16` of `θ` comes from the multiplier
`8m − 10`.

Compare `lemma9_claimTwo_loss_le_planePointSoundnessScale`, stated against
`mrTheorem21DeltaLowerBound` (coefficients `8` and `4`). -/
theorem lemma9_claimTwo_loss_le_planePointSoundnessScale_exact
    (K F : Type*) [Fintype K] [Fintype F] {m d : ℕ} (hm : 2 ≤ m) :
    (8 * (m : ℝ) - 10) * mrLemma9DimensionThetaExact K F m d ≤
      mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d := by
  have hA : 0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have hB : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hconst : mrPlanePointSoundnessConstant = (128 : ℝ) := rfl
  unfold mrLemma9DimensionThetaExact mrTheorem21DeltaLowerBoundPaper
  rw [hconst]
  nlinarith [hA, hB, hm_real]

/--
The same bound with an extra `+ θ_m`, the term `Claim1`/`Claim2` add for the degenerate-direction
probability (proof of Theorem 1 of the paper): `(8m − 10) · θ_m + θ_m ≤ 2⁷ · Δ_paper`. The
coefficient becomes `8m − 9`, and `(8m − 9) · 16 = 128m − 144 ≤ 128m` leaves slack
`144 · (A + B)`. -/
theorem lemma9_claimTwo_slack_loss_le_planePointSoundnessScale_exact
    (K F : Type*) [Fintype K] [Fintype F] {m d : ℕ} (hm : 2 ≤ m) :
    (8 * (m : ℝ) - 10) * mrLemma9DimensionThetaExact K F m d +
        mrLemma9DimensionThetaExact K F m d ≤
      mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d := by
  have hA : 0 ≤ mrFourthRoot ((m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have hB : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hconst : mrPlanePointSoundnessConstant = (128 : ℝ) := rfl
  unfold mrLemma9DimensionThetaExact mrTheorem21DeltaLowerBoundPaper
  rw [hconst]
  nlinarith [hA, hB, hm_real]

/-!
### The inequalities `X ≤ θ` used by the induction

The numeric facts that the formalized induction uses, at the scale `θ_k` above.
-/

/-- `mrFourthRoot` scales by a fourth power: `⁴√(c⁴ y) = c · ⁴√y`. -/
private theorem mrFourthRoot_pow_four_mul {c y : ℝ} (hc : 0 ≤ c) :
    mrFourthRoot (c ^ (4 : ℕ) * y) = c * mrFourthRoot y := by
  unfold mrFourthRoot
  rw [show c ^ (4 : ℕ) = (c ^ (2 : ℕ)) ^ (2 : ℕ) by ring]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc]

/--
If `x ≤ 16⁴ · y` then `⁴√x ≤ 16 · ⁴√y`. -/
theorem mrFourthRoot_le_sixteen_mul_mrFourthRoot
    {x y : ℝ} (hxy : x ≤ 65536 * y) :
    mrFourthRoot x ≤ 16 * mrFourthRoot y := by
  have h : mrFourthRoot x ≤ mrFourthRoot ((16 : ℝ) ^ (4 : ℕ) * y) := by
    refine mrFourthRoot_le ?_
    norm_num
    linarith [hxy]
  rw [mrFourthRoot_pow_four_mul (by norm_num : (0 : ℝ) ≤ 16)] at h
  exact h

/--
When `θ_k ≤ 4`, `θ_k` dominates twice the interpolation (Schwartz–Zippel) loss of Section 6:
`2 · √(2(k − 1) d/|F|) ≤ θ_k`.

With `z = ⁴√(k d/|F|)`, the hypothesis gives `16z ≤ 4`, that is `z ≤ 1/4`, while the inequality
only needs `z ≤ 2√2`. -/
theorem two_mul_dimensionInductionEpsilon_le_mrLemma9DimensionThetaExact_of_le_four
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ)
    (htheta_le_four : mrLemma9DimensionThetaExact K F k d ≤ 4) :
    2 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) *
        ((d : ℝ) / (Fintype.card F : ℝ))) ≤
      mrLemma9DimensionThetaExact K F k d := by
  let a : ℝ := (d : ℝ) / (Fintype.card F : ℝ)
  let x : ℝ := (k : ℝ) * a
  let z : ℝ := mrFourthRoot x
  let w : ℝ := mrEighthRoot (1 / (Fintype.card K : ℝ))
  have ha_nonneg : 0 ≤ a := by dsimp [a]; positivity
  have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
  have hz_nonneg : 0 ≤ z := by dsimp [z]; exact mrFourthRoot_nonneg
  have hw_nonneg : 0 ≤ w := by dsimp [w]; exact mrEighthRoot_nonneg
  have hz_pow : z ^ (4 : ℕ) = x := by
    dsimp [z]; exact mrFourthRoot_pow_four hx_nonneg
  have htheta_lower : 16 * z ≤ mrLemma9DimensionThetaExact K F k d := by
    unfold mrLemma9DimensionThetaExact
    dsimp [z, w, x, a]
    nlinarith [hw_nonneg]
  have hz_le : z ≤ 1 / 4 := by
    have : 16 * z ≤ 4 := htheta_lower.trans htheta_le_four
    nlinarith
  have hpred_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.sub_le k 1
  have hpred_mul : ((k - 1 : ℕ) : ℝ) * a ≤ x := by
    dsimp [x]
    exact mul_le_mul_of_nonneg_right hpred_le ha_nonneg
  have harg_nonneg : 0 ≤ 2 * ((k - 1 : ℕ) : ℝ) * a := by positivity
  have hleft_nonneg : 0 ≤ 2 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) * a) := by
    positivity
  have hright_nonneg : 0 ≤ 16 * z := by positivity
  have hsquare :
      (2 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) * a)) ^ (2 : ℕ) ≤ (16 * z) ^ (2 : ℕ) := by
    rw [mul_pow, Real.sq_sqrt harg_nonneg]
    have hz_sq_le : z ^ (2 : ℕ) ≤ (1 / 4 : ℝ) ^ (2 : ℕ) :=
      (sq_le_sq₀ hz_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ))).2 hz_le
    nlinarith [hpred_mul, hz_pow, hz_sq_le, sq_nonneg z]
  have hmain : 2 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) * a) ≤ 16 * z :=
    (sq_le_sq₀ hleft_nonneg hright_nonneg).1 hsquare
  exact hmain.trans htheta_lower

/--
When `θ_k ≤ 4`, `θ_k` dominates four times the Schwartz–Zippel loss of Section 6:
`4 · √(2(k − 1) d/|F|) ≤ θ_k` (compare
`four_mul_plowDimSection6SzipLoss_le_mrLemma9DimensionTheta_of_le_four`).

The inequality needs `z ≤ √2`; the hypothesis gives `z ≤ 1/4`. -/
theorem four_mul_dimensionInductionEpsilon_le_mrLemma9DimensionThetaExact_of_le_four
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ)
    (htheta_le_four : mrLemma9DimensionThetaExact K F k d ≤ 4) :
    4 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) *
        ((d : ℝ) / (Fintype.card F : ℝ))) ≤
      mrLemma9DimensionThetaExact K F k d := by
  let a : ℝ := (d : ℝ) / (Fintype.card F : ℝ)
  let x : ℝ := (k : ℝ) * a
  let z : ℝ := mrFourthRoot x
  let w : ℝ := mrEighthRoot (1 / (Fintype.card K : ℝ))
  have ha_nonneg : 0 ≤ a := by dsimp [a]; positivity
  have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
  have hz_nonneg : 0 ≤ z := by dsimp [z]; exact mrFourthRoot_nonneg
  have hw_nonneg : 0 ≤ w := by dsimp [w]; exact mrEighthRoot_nonneg
  have hz_pow : z ^ (4 : ℕ) = x := by
    dsimp [z]; exact mrFourthRoot_pow_four hx_nonneg
  have htheta_lower : 16 * z ≤ mrLemma9DimensionThetaExact K F k d := by
    unfold mrLemma9DimensionThetaExact
    dsimp [z, w, x, a]
    nlinarith [hw_nonneg]
  have hz_le : z ≤ 1 / 4 := by
    have : 16 * z ≤ 4 := htheta_lower.trans htheta_le_four
    nlinarith
  have hpred_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.sub_le k 1
  have hpred_mul : ((k - 1 : ℕ) : ℝ) * a ≤ x := by
    dsimp [x]
    exact mul_le_mul_of_nonneg_right hpred_le ha_nonneg
  have harg_nonneg : 0 ≤ 2 * ((k - 1 : ℕ) : ℝ) * a := by positivity
  have hleft_nonneg : 0 ≤ 4 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) * a) := by
    positivity
  have hright_nonneg : 0 ≤ 16 * z := by positivity
  have hsquare :
      (4 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) * a)) ^ (2 : ℕ) ≤ (16 * z) ^ (2 : ℕ) := by
    rw [mul_pow, Real.sq_sqrt harg_nonneg]
    have hz_sq_le : z ^ (2 : ℕ) ≤ (1 / 4 : ℝ) ^ (2 : ℕ) :=
      (sq_le_sq₀ hz_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ))).2 hz_le
    nlinarith [hpred_mul, hz_pow, hz_sq_le, sq_nonneg z]
  have hmain : 4 * Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) * a) ≤ 16 * z :=
    (sq_le_sq₀ hleft_nonneg hright_nonneg).1 hsquare
  exact hmain.trans htheta_lower

/--
The radius `ε₀ = √(2 k d₀ / |F|)` of the going-up step (Section 8) is at most `θ_{k+1}`,
provided `2 k d₀ / |F| ≤ 1`.

With `x = 2 k d₀ / |F|` and `y = (k + 1) d₀ / |F|`, it suffices that `x ≤ 16⁴ · y`, and in fact
`x ≤ 2y` since `x / y = 2k / (k + 1) ≤ 2`. -/
theorem sqrt_two_mul_dim_le_mrLemma9DimensionThetaExact_succ
    (K F : Type*) [Fintype K] [Field F] [Fintype F] {k d0 : ℕ}
    (hle1 : ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1) :
    Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      mrLemma9DimensionThetaExact K F (k + 1) d0 := by
  set x : ℝ := ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) with hx
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hsx : Real.sqrt x ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hle1
  have hx_le : x ≤ Real.sqrt x := by
    nlinarith [Real.sq_sqrt hx0, Real.sqrt_nonneg x, hsx]
  have hroot : Real.sqrt x ≤ mrFourthRoot x := by
    unfold mrFourthRoot; exact Real.sqrt_le_sqrt hx_le
  set y : ℝ := (((k + 1 : ℕ)) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ)) with hy
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hxy : x ≤ 65536 * y := by
    rw [hx, hy, div_le_iff₀ hF_pos]
    rw [show (65536 : ℝ) * ((((k + 1 : ℕ)) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) *
          (Fintype.card F : ℝ) = 65536 * (((k + 1 : ℕ)) : ℝ) * (d0 : ℝ) by field_simp]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hd0n : (0 : ℝ) ≤ (d0 : ℝ) := Nat.cast_nonneg d0
    push_cast
    nlinarith [hk0, hd0n]
  have hfr : mrFourthRoot x ≤ 16 * mrFourthRoot y :=
    mrFourthRoot_le_sixteen_mul_mrFourthRoot hxy
  have h8 : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hfry : 0 ≤ mrFourthRoot y := mrFourthRoot_nonneg
  unfold mrLemma9DimensionThetaExact
  calc Real.sqrt x ≤ mrFourthRoot x := hroot
    _ ≤ 16 * mrFourthRoot y := hfr
    _ ≤ 16 * (mrFourthRoot y + mrEighthRoot (1 / (Fintype.card K : ℝ))) := by
        nlinarith [hfry, h8]

/--
The decoding error term `√(51 ε₀)` of Section 8.3 is at most `θ_{k+1}`, with no hypothesis on
the field size: `√(51 ε₀) = √51 · ⁴√x`, and `51² · x = 2601 x ≤ 2601 · 2y ≤ 16⁴ y`. -/
theorem sqrt_fiftyOne_mul_eps_le_mrLemma9DimensionThetaExact_succ
    (K F : Type*) [Fintype K] [Field F] [Fintype F] {k d0 : ℕ} :
    Real.sqrt (51 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) ≤
      mrLemma9DimensionThetaExact K F (k + 1) d0 := by
  set x : ℝ := ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) with hx
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hsplit : Real.sqrt (51 * Real.sqrt x) = Real.sqrt 51 * mrFourthRoot x := by
    unfold mrFourthRoot; rw [Real.sqrt_mul (by norm_num)]
  set y : ℝ := (((k + 1 : ℕ)) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ)) with hy
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hfrx : 0 ≤ mrFourthRoot x := mrFourthRoot_nonneg
  have hfry : 0 ≤ mrFourthRoot y := mrFourthRoot_nonneg
  have hxy : 2601 * x ≤ 65536 * y := by
    rw [hx, hy]
    rw [show (2601 : ℝ) * (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) =
          (2601 * ((2 * k * d0 : ℕ) : ℝ)) / (Fintype.card F : ℝ) by ring]
    rw [show (65536 : ℝ) * (((k + 1 : ℕ) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) =
          ((65536 : ℝ) * ((k + 1 : ℕ) : ℝ) * (d0 : ℝ)) / (Fintype.card F : ℝ) by ring]
    rw [div_le_div_iff_of_pos_right hF_pos]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hd0n : (0 : ℝ) ≤ (d0 : ℝ) := Nat.cast_nonneg d0
    push_cast
    nlinarith [hk0, hd0n]
  have hLHS4 : (Real.sqrt 51 * mrFourthRoot x) ^ 4 = 2601 * x := by
    rw [mul_pow]
    rw [show (Real.sqrt 51) ^ 4 = ((Real.sqrt 51) ^ 2) ^ 2 by ring]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 51)]
    rw [mrFourthRoot_pow_four hx0]
    norm_num
  have hRHS4 : ((16 : ℝ) * mrFourthRoot y) ^ 4 = 65536 * y := by
    rw [mul_pow, mrFourthRoot_pow_four hy0]
    norm_num
  have hRHS_nn : (0 : ℝ) ≤ 16 * mrFourthRoot y := by positivity
  have hcmp : Real.sqrt 51 * mrFourthRoot x ≤ 16 * mrFourthRoot y := by
    have h4le : (Real.sqrt 51 * mrFourthRoot x) ^ 4 ≤ ((16 : ℝ) * mrFourthRoot y) ^ 4 := by
      rw [hLHS4, hRHS4]; exact hxy
    exact le_of_pow_le_pow_left₀ (by norm_num) hRHS_nn h4le
  have h8 : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  rw [hsplit]
  unfold mrLemma9DimensionThetaExact
  calc Real.sqrt 51 * mrFourthRoot x ≤ 16 * mrFourthRoot y := hcmp
    _ ≤ 16 * (mrFourthRoot y + mrEighthRoot (1 / (Fintype.card K : ℝ))) := by
        nlinarith [hfry, h8]

/-!
### Claim transitions

The Claim 1 → Claim 2 gap and the Claim 2 → Claim 1(k+1) loss inequalities are proved for a
general scale in `PCP.MRLowDegree.DimensionInduction.Parameters`
(`claimOne_to_claimTwo_gap_lower_bound`, `claimTwo_to_next_claimOne_loss_bound`); here they are
instantiated at `θ_k`.
-/

/-- The Claim 1(k) → Claim 2(k) gap at the scale `θ_k`: when `θ_k ≤ 4` and
`ε₀ = √(2(k − 1) d/|F|)`,
`θ_k ≤ ((8k − 14) θ_k − ε₀) − (8k − 16) θ_k − ε₀`. -/
theorem claimOne_to_claimTwo_mrLemma9ThetaExact_gap_lower_bound_of_le_four
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ)
    (htheta_le_four : mrLemma9DimensionThetaExact K F k d ≤ 4) :
    let theta := mrLemma9DimensionThetaExact K F k d
    let eps0 := Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) *
      ((d : ℝ) / (Fintype.card F : ℝ)))
    theta ≤ (((8 * (k : ℝ) - 14) * theta - eps0) -
        (8 * (k : ℝ) - 16) * theta) - eps0 := by
  intro theta eps0
  exact claimOne_to_claimTwo_gap_lower_bound k
    (two_mul_dimensionInductionEpsilon_le_mrLemma9DimensionThetaExact_of_le_four
      K F k d htheta_le_four)

/-- The Claim 2(k) → Claim 1(k+1) loss at the scale `θ`: for `k ≥ 2`,
`(8k − 10) θ_k + 2 θ_{k+1} ≤ (8(k + 1) − 16) θ_{k+1}`. -/
theorem claimTwo_to_next_claimOne_mrLemma9ThetaExact_loss_bound
    (K F : Type*) [Fintype K] [Fintype F] {k d : ℕ} (hk : 2 ≤ k) :
    (8 * (k : ℝ) - 10) * mrLemma9DimensionThetaExact K F k d +
        2 * mrLemma9DimensionThetaExact K F (k + 1) d ≤
      (8 * ((k + 1 : ℕ) : ℝ) - 16) *
        mrLemma9DimensionThetaExact K F (k + 1) d := by
  exact claimTwo_to_next_claimOne_loss_bound hk
    (mrLemma9DimensionThetaExact_le_succ K F k d)

/--
The hypothesis `θ ≤ 4` transfers from `mrLemma9DimensionTheta` to
`mrLemma9DimensionThetaExact`, so the field-size condition of
`mrLemma9DimensionTheta_le_four_of_card_ge` also gives it at this scale. -/
theorem mrLemma9DimensionThetaExact_le_four_of_mrLemma9DimensionTheta_le_four
    (K F : Type*) [Fintype K] [Fintype F] {k d : ℕ}
    (h : mrLemma9DimensionTheta K F k d ≤ 4) :
    mrLemma9DimensionThetaExact K F k d ≤ 4 :=
  (mrLemma9DimensionThetaExact_le_mrLemma9DimensionTheta K F k d).trans h

/--
In dimension two, the threshold `mrTheorem21DeltaLowerBound` of Theorems 1 and 2 (coefficients
`8` and `4`) is at most `θ₂`; compare `mrTheorem21DeltaLowerBound_two_le_mrLemma9DimensionTheta`.

With `A = ⁴√(2 d/|F|)` and `B = ⁸√(1/|K|)`:
`Δ(2) = 2 · (8B + 4A) = 16B + 8A ≤ 16A + 16B = θ₂`. -/
theorem mrTheorem21DeltaLowerBound_two_le_mrLemma9DimensionThetaExact
    (K F : Type*) [Fintype K] [Fintype F] (d : ℕ) :
    mrTheorem21DeltaLowerBound K F 2 d ≤ mrLemma9DimensionThetaExact K F 2 d := by
  have hA : 0 ≤ mrFourthRoot ((2 : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have hB : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  unfold mrTheorem21DeltaLowerBound mrLemma9DimensionThetaExact
  norm_num
  nlinarith [hA, hB]

end

end
end PCP.MRLowDegree
