import PCP.MRLowDegree.DimensionInduction.PaperTheta
import PCP.MRLowDegree.FourthRoot

/-!
# The `|F|`-independent going-up cover radius

Paper source: Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*,
Lemmas 8.2, 8.3 and 9.1.

The going-up step of the dimension induction in `PCP.MRLowDegree.Section9.Lemma91Boundaries`
uses, for its Lemma 7.1–7.4, equation (5) and Lemma 6.3 steps, a radius `ρ` satisfying the
cover condition `2 < |K|·ρ⁴` of Lemma 6.3/Corollary 5.6.  For the Schwartz–Zippel radius
`ε₀ := √(2·k·d₀/|F|)` alone, that condition forces an *upper* bound on `|F|` relative to `|K|`,
which fails in the inner `K = F` regime of the two-query PCP construction (Moshkovitz–Raz,
"Two Query PCP with Sub-Constant Error"), where `|F| → ∞` with `|K|` fixed.

The paper needs no such bound: its scale `θ` (`mrLemma9DimensionTheta`) contains an eighth-root
subfield term `(1/|H|)^{1/8}` with an `|F|`-independent floor.  This file introduces the cover
radius

```
ρ := goingUpCoverRadius K F k d0 := ε₀ + (4/3) · mrFourthRoot(1/|K|)
```

an additive scale built from the root terms in the paper's
`δ = 16·max{√(d/|F|), (1/|H|)^{1/4}}` (Lemma 8.2).  Because `mrFourthRoot(1/|K|)^4 = 1/|K|`
exactly (`mrFourthRoot_pow_four`), the cover condition `2 < |K|·ρ⁴` holds with no upper bound
on `|F|` (`goingUpCoverBudget_of_cardK`).

## Main results

* `goingUpCoverRadius`: the radius `ρ`.
* `goingUpCoverRadius_nonneg`, `goingUpCoverRadius_pos`: `0 ≤ ρ`, and `0 < ρ` for a field `K`.
* `goingUpCoverBudget_of_cardK`: `2 < |K|·ρ⁴`, with no condition on `|F|`.
* `goingUpCoverRadius_ge_eps0`: `ε₀ ≤ ρ`.
* `goingUpCoverRadius_le_one`: `ρ ≤ 1`, for `1048576·(k+1)·d₀ ≤ |F|` and `|K| ≥ 2⁴⁸`.
* `real_sqrt_add_le`: subadditivity of `√`.
* `goingUpCoverRadius_tau_le_two_theta`: `ρ + 3·√(51·ρ) ≤ 2·θ`.
* `goingUpCoverRadius_sqrt51_le_theta`: `√(51ρ) ≤ θ`.
* `goingUpCoverRadius_delta_le_two_theta_of_small`: `δ ≤ 2ρ + √(51ρ)` implies `δ ≤ 2θ`.
* `eq5_slack_le_sixteen_coverRadius`: the equation (5) slack is at most `16ρ`.
-/

noncomputable section

open scoped BigOperators

namespace PCP.MRLowDegree
section

open Real

/-! ### The radius itself -/

/-- The `|F|`-independent going-up cover radius.

`ρ := ε₀ + (4/3)·mrFourthRoot(1/|K|)`, where `ε₀ := √(2kd₀/|F|)` is the Schwartz–Zippel
radius.  The term `(4/3)·mrFourthRoot(1/|K|)` is an `|F|`-independent floor corresponding to the
paper's eighth-root subfield term; it makes the cover condition `2 < |K|·ρ⁴` of Lemma 6.3 and
Corollary 5.6 hold with no upper bound on `|F|` (`goingUpCoverBudget_of_cardK`). -/
def goingUpCoverRadius (K F : Type*) [Fintype K] [Fintype F] (k d0 : ℕ) : ℝ :=
  Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
    (4 / 3) * mrFourthRoot (1 / (Fintype.card K : ℝ))

/-- The cover radius is nonnegative. -/
theorem goingUpCoverRadius_nonneg (K F : Type*) [Fintype K] [Fintype F] (k d0 : ℕ) :
    0 ≤ goingUpCoverRadius K F k d0 := by
  unfold goingUpCoverRadius
  have h1 : (0 : ℝ) ≤ Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) :=
    Real.sqrt_nonneg _
  have h2 : (0 : ℝ) ≤ mrFourthRoot (1 / (Fintype.card K : ℝ)) := mrFourthRoot_nonneg
  linarith

/-- The cover radius is strictly positive, because the subfield term is positive for a finite
field `K`. -/
theorem goingUpCoverRadius_pos (K F : Type*) [Field K] [Fintype K] [Fintype F]
    (k d0 : ℕ) : 0 < goingUpCoverRadius K F k d0 := by
  unfold goingUpCoverRadius
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℝ) < mrFourthRoot (1 / (Fintype.card K : ℝ)) :=
    mrFourthRoot_pos (by positivity)
  have h1 : (0 : ℝ) ≤ Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) :=
    Real.sqrt_nonneg _
  linarith

/-- The Schwartz–Zippel radius `ε₀` is dominated by the cover radius `ρ`. -/
theorem goingUpCoverRadius_ge_eps0 (K F : Type*) [Fintype K] [Fintype F] (k d0 : ℕ) :
    Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      goingUpCoverRadius K F k d0 := by
  unfold goingUpCoverRadius
  have h2 : (0 : ℝ) ≤ (4 / 3) * mrFourthRoot (1 / (Fintype.card K : ℝ)) := by
    have := mrFourthRoot_nonneg (x := 1 / (Fintype.card K : ℝ))
    linarith
  linarith

/-- The cover condition `2 < |K|·ρ⁴` of Lemma 6.3/Corollary 5.6, with no upper bound on `|F|`
relative to `|K|`: the subfield term alone gives
`|K|·((4/3)·mrFourthRoot(1/|K|))⁴ = 256/81 > 2`, and `ρ` dominates that term. -/
theorem goingUpCoverBudget_of_cardK (K F : Type*) [Field K] [Fintype K] [Fintype F]
    (k d0 : ℕ) :
    (2 : ℝ) < (Fintype.card K : ℝ) * (goingUpCoverRadius K F k d0) ^ (4 : ℕ) := by
  set rhoK : ℝ := (4 / 3) * mrFourthRoot (1 / (Fintype.card K : ℝ)) with hrhoK
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have hKne : (Fintype.card K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hrhoK_nonneg : 0 ≤ rhoK := by
    have := mrFourthRoot_nonneg (x := 1 / (Fintype.card K : ℝ))
    rw [hrhoK]; linarith
  have hle : rhoK ≤ goingUpCoverRadius K F k d0 := by
    unfold goingUpCoverRadius
    have h1 : (0 : ℝ) ≤ Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) :=
      Real.sqrt_nonneg _
    rw [hrhoK]; linarith
  have hpow : rhoK ^ (4 : ℕ) = (256 / 81) * (1 / (Fintype.card K : ℝ)) := by
    have hfr : (mrFourthRoot (1 / (Fintype.card K : ℝ))) ^ (4 : ℕ) = 1 / (Fintype.card K : ℝ) :=
      mrFourthRoot_pow_four (by positivity)
    rw [hrhoK]
    have : ((4 / 3 : ℝ) * mrFourthRoot (1 / (Fintype.card K : ℝ))) ^ (4 : ℕ) =
        (256 / 81) * (mrFourthRoot (1 / (Fintype.card K : ℝ))) ^ (4 : ℕ) := by ring
    rw [this, hfr]
  have hρ4_nonneg : 0 ≤ (goingUpCoverRadius K F k d0) ^ (4 : ℕ) := by positivity
  have hρ4 : rhoK ^ (4 : ℕ) ≤ (goingUpCoverRadius K F k d0) ^ (4 : ℕ) :=
    pow_le_pow_left₀ hrhoK_nonneg hle 4
  have hKrhoK4 : (Fintype.card K : ℝ) * rhoK ^ (4 : ℕ) = 256 / 81 := by
    rw [hpow]; field_simp
  have hmono : (Fintype.card K : ℝ) * rhoK ^ (4 : ℕ) ≤
      (Fintype.card K : ℝ) * (goingUpCoverRadius K F k d0) ^ (4 : ℕ) :=
    mul_le_mul_of_nonneg_left hρ4 hKpos.le
  linarith [hKrhoK4, hmono]

/-- The Schwartz–Zippel radius `ε₀` is at most `1/16` when `1048576·(k+1)·d₀ ≤ |F|`. -/
theorem goingUpEps0_le_of_hFq (F : Type*) [Field F] [Fintype F] {k d0 : ℕ}
    (hFq : 1048576 * (k + 1) * d0 ≤ Fintype.card F) :
    Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤ 1 / 16 := by
  have hn : 512 * k * d0 ≤ Fintype.card F := by
    calc 512 * k * d0 ≤ 1048576 * (k + 1) * d0 := by nlinarith
      _ ≤ Fintype.card F := hFq
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  have hle : ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ (1 / 256 : ℝ) := by
    rw [div_le_div_iff₀ hFpos (by norm_num : (0 : ℝ) < 256)] at *
    have hcast : ((512 * k * d0 : ℕ) : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hn
    push_cast at hcast ⊢
    nlinarith [hcast]
  calc Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤ Real.sqrt (1 / 256) :=
        Real.sqrt_le_sqrt hle
    _ = 1 / 16 := by
        rw [show (1 / 256 : ℝ) = (1 / 16 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]

/-- The subfield term `(4/3)·mrFourthRoot(1/|K|)` is at most `1/32` when `|K| ≥ 2⁴⁸`. -/
theorem goingUpRhoK_le_of_cardK (K : Type*) [Field K] [Fintype K]
    (hK : 281474976710656 ≤ Fintype.card K) :
    (4 / 3) * mrFourthRoot (1 / (Fintype.card K : ℝ)) ≤ 1 / 32 := by
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have hK_le_one : (1 : ℝ) / (Fintype.card K : ℝ) ≤ 1 := by
    rw [div_le_one hKpos]
    have : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
    linarith
  have hK_le_pow : (1 : ℝ) / (Fintype.card K : ℝ) ≤ (1 / 64 : ℝ) ^ (8 : ℕ) := by
    have h8 : ((1 : ℝ) / 64) ^ (8 : ℕ) = 1 / 281474976710656 := by norm_num
    rw [h8, div_le_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 281474976710656)]
    have hcast : (281474976710656 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hK
    linarith
  have h1 : mrFourthRoot (1 / (Fintype.card K : ℝ)) ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
    mrFourthRoot_le_mrEighthRoot_of_le_one hK_le_one
  have h2 : mrEighthRoot (1 / (Fintype.card K : ℝ)) ≤ 1 / 64 :=
    mrEighthRoot_le_of_le_pow_eight (by positivity) (by norm_num) hK_le_pow
  linarith

/-- The cover radius is at most `1` when `1048576·(k+1)·d₀ ≤ |F|` and `|K| ≥ 2⁴⁸`. -/
theorem goingUpCoverRadius_le_one (K F : Type*) [Field K] [Fintype K] [Field F] [Fintype F]
    {k d0 : ℕ}
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFq : 1048576 * (k + 1) * d0 ≤ Fintype.card F) :
    goingUpCoverRadius K F k d0 ≤ 1 := by
  unfold goingUpCoverRadius
  have h1 := goingUpEps0_le_of_hFq F (k := k) (d0 := d0) hFq
  have h2 := goingUpRhoK_le_of_cardK K hK
  linarith

/-! ### `√` subadditivity -/

/-- `√(a+b) ≤ √a + √b` for nonnegative `a, b`. -/
theorem real_sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h1 : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  calc Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt a + Real.sqrt b :=
        Real.sqrt_sq (by positivity)

/-- `1/|K| ≤ 1` for a finite field `K`. -/
theorem inv_cardK_le_one (K : Type*) [Field K] [Fintype K] :
    (1 : ℝ) / (Fintype.card K : ℝ) ≤ 1 := by
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_one hKpos]
  have : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  linarith

/-- The subfield summand `ρ_K := (4/3)·mrFourthRoot(1/|K|)` is at most
`2·mrEighthRoot(1/|K|)`, since `mrFourthRoot ≤ mrEighthRoot` on `[0,1]`. -/
theorem goingUpRhoK_le_two_mrEighthRoot (K : Type*) [Field K] [Fintype K] :
    (4 / 3) * mrFourthRoot (1 / (Fintype.card K : ℝ)) ≤
      2 * mrEighthRoot (1 / (Fintype.card K : ℝ)) := by
  have h := mrFourthRoot_le_mrEighthRoot_of_le_one (x := 1 / (Fintype.card K : ℝ))
    (inv_cardK_le_one K)
  have hnn : (0 : ℝ) ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  linarith

/-- `√(51·ρ_K) ≤ 11·mrEighthRoot(1/|K|)`: the left side equals `√68·mrEighthRoot(1/|K|)`
(as `mrEighthRoot x = √(mrFourthRoot x)`), and `√68 ≤ 11`. -/
theorem goingUpSqrt51RhoK_le_eleven_mrEighthRoot (K : Type*) [Field K] [Fintype K] :
    Real.sqrt (51 * ((4 / 3) * mrFourthRoot (1 / (Fintype.card K : ℝ)))) ≤
      11 * mrEighthRoot (1 / (Fintype.card K : ℝ)) := by
  have heq : Real.sqrt (51 * ((4 / 3) * mrFourthRoot (1 / (Fintype.card K : ℝ)))) =
      Real.sqrt 68 * mrEighthRoot (1 / (Fintype.card K : ℝ)) := by
    unfold mrEighthRoot
    rw [show (51 : ℝ) * ((4 / 3) * mrFourthRoot (1 / (Fintype.card K : ℝ))) =
        68 * mrFourthRoot (1 / (Fintype.card K : ℝ)) by ring,
      Real.sqrt_mul (by norm_num)]
  rw [heq]
  have h102 : Real.sqrt 68 ≤ 11 := by
    rw [show (11 : ℝ) = Real.sqrt 121 by
      rw [show (121 : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hw : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  nlinarith [h102, hw]

/-- The eighth root squares to the fourth root. -/
theorem mrEighthRoot_sq (x : ℝ) : (mrEighthRoot x) ^ (2 : ℕ) = mrFourthRoot x := by
  unfold mrEighthRoot
  exact Real.sq_sqrt mrFourthRoot_nonneg

/-- Field half of the estimate: `√(51·ε₀) ≤ (17/2)·⁴√((k+1)d₀/|F|)`.

In fourth powers, with `x = 2kd₀/|F|` and `y = (k+1)d₀/|F|`:
`(√51·⁴√x)⁴ = 51²·x = 2601·x ≤ 2601·2y = 5202·y`, while `((17/2)·⁴√y)⁴ = 5220.0625·y`. -/
theorem sqrt_fiftyOne_mul_eps_le_fourthRoot_succ (F : Type*) [Field F] [Fintype F]
    {k d0 : ℕ} :
    Real.sqrt (51 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) ≤
      (17 / 2) * mrFourthRoot (((k + 1 : ℕ) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) := by
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  set x : ℝ := ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) with hx
  set y : ℝ := ((k + 1 : ℕ) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ)) with hy
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hsplit : Real.sqrt (51 * Real.sqrt x) = Real.sqrt 51 * mrFourthRoot x := by
    unfold mrFourthRoot; rw [Real.sqrt_mul (by norm_num)]
  have hxy : x ≤ 2 * y := by
    rw [hx, hy, div_le_iff₀ hF_pos]
    rw [show (2 : ℝ) * (((k + 1 : ℕ) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) *
          (Fintype.card F : ℝ) = 2 * (((k + 1 : ℕ) : ℝ) * (d0 : ℝ)) by field_simp]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) d0]
  have hLHS4 : (Real.sqrt 51 * mrFourthRoot x) ^ (4 : ℕ) = 2601 * x := by
    rw [mul_pow, mrFourthRoot_pow_four hx0,
      show (Real.sqrt 51) ^ (4 : ℕ) = ((Real.sqrt 51) ^ (2 : ℕ)) ^ (2 : ℕ) by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 51)]
    ring
  have hRHS4 : ((17 / 2 : ℝ) * mrFourthRoot y) ^ (4 : ℕ) = (83521 / 16) * y := by
    rw [mul_pow, mrFourthRoot_pow_four hy0]; ring
  have hRHS_nn : (0 : ℝ) ≤ (17 / 2 : ℝ) * mrFourthRoot y := by
    have := mrFourthRoot_nonneg (x := y); positivity
  have h4le : (Real.sqrt 51 * mrFourthRoot x) ^ (4 : ℕ) ≤
      ((17 / 2 : ℝ) * mrFourthRoot y) ^ (4 : ℕ) := by
    rw [hLHS4, hRHS4]; linarith [hxy]
  rw [hsplit]
  exact le_of_pow_le_pow_left₀ (by norm_num) hRHS_nn h4le

/-- Subfield half of the estimate: `√(51·(4/3)·⁴√(1/|K|)) = √68·⁸√(1/|K|) ≤
(33/4)·⁸√(1/|K|)`, since `√68 ≤ 8.25`. -/
theorem sqrt_fiftyOne_mul_rhoK_le_mrEighthRoot (K : Type*) [Field K] [Fintype K] :
    Real.sqrt (51 * ((4 / 3) * mrFourthRoot (1 / (Fintype.card K : ℝ)))) ≤
      (33 / 4) * mrEighthRoot (1 / (Fintype.card K : ℝ)) := by
  have heq : Real.sqrt (51 * ((4 / 3) * mrFourthRoot (1 / (Fintype.card K : ℝ)))) =
      Real.sqrt 68 * mrEighthRoot (1 / (Fintype.card K : ℝ)) := by
    unfold mrEighthRoot
    rw [show (51 : ℝ) * ((4 / 3) * mrFourthRoot (1 / (Fintype.card K : ℝ))) =
        68 * mrFourthRoot (1 / (Fintype.card K : ℝ)) by ring,
      Real.sqrt_mul (by norm_num)]
  rw [heq]
  have h52 : Real.sqrt 68 ≤ 33 / 4 := by
    rw [show (33 : ℝ) / 4 = Real.sqrt ((33 / 4) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hw : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  nlinarith [h52, hw]

/-- Termwise bound on the radius at the paper's scale: `ρ ≤ 2·u' + (4/3)·w`, where
`u' = ⁴√((k+1)d₀/|F|)` and `w = ⁸√(1/|K|)`, assuming `1048576·(k+1)·d₀ ≤ |F|`.

For the field summand, `ε₀² = x ≤ 2y ≤ 4·√y = (2u')²`, using `y ≤ 4`; for the subfield summand,
`w ≤ 1`, so `⁴√(1/|K|) = w² ≤ w`. -/
theorem goingUpCoverRadius_le_termwise (K F : Type*) [Field K] [Fintype K]
    [Field F] [Fintype F] {k d0 : ℕ}
    (hFq : 1048576 * (k + 1) * d0 ≤ Fintype.card F) :
    goingUpCoverRadius K F k d0 ≤
      2 * mrFourthRoot (((k + 1 : ℕ) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) +
        (4 / 3) * mrEighthRoot (1 / (Fintype.card K : ℝ)) := by
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  set x : ℝ := ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) with hx
  set y : ℝ := ((k + 1 : ℕ) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ)) with hy
  set u : ℝ := mrFourthRoot y with hu
  set w : ℝ := mrEighthRoot (1 / (Fintype.card K : ℝ)) with hw
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hu_nn : 0 ≤ u := by rw [hu]; exact mrFourthRoot_nonneg
  have hw_nn : 0 ≤ w := by rw [hw]; exact mrEighthRoot_nonneg
  have hxy : x ≤ 2 * y := by
    rw [hx, hy, div_le_iff₀ hF_pos]
    rw [show (2 : ℝ) * (((k + 1 : ℕ) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) *
          (Fintype.card F : ℝ) = 2 * (((k + 1 : ℕ) : ℝ) * (d0 : ℝ)) by field_simp]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) d0]
  have hy4 : y ≤ 4 := by
    have hnat : ((1048576 * (k + 1) * d0 : ℕ) : ℝ) ≤ (Fintype.card F : ℝ) := by
      exact_mod_cast hFq
    have hnat' : 1048576 * (((k + 1 : ℕ) : ℝ) * (d0 : ℝ)) ≤ (Fintype.card F : ℝ) := by
      push_cast at hnat ⊢; linarith
    rw [hy, ← mul_div_assoc, div_le_iff₀ hF_pos]
    nlinarith [hnat', hF_pos, Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) d0]
  have hu2 : u ^ (2 : ℕ) = Real.sqrt y := by
    rw [hu]; unfold mrFourthRoot; exact Real.sq_sqrt (Real.sqrt_nonneg y)
  have hsy_nn : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hsy_sq : (Real.sqrt y) ^ (2 : ℕ) = y := Real.sq_sqrt hy0
  have hsy_le : Real.sqrt y ≤ 2 := by nlinarith [hsy_sq, hsy_nn, hy4]
  have hε_sq : (Real.sqrt x) ^ (2 : ℕ) = x := Real.sq_sqrt hx0
  have hεu : Real.sqrt x ≤ 2 * u := by
    have hsq : (Real.sqrt x) ^ (2 : ℕ) ≤ (2 * u) ^ (2 : ℕ) := by
      rw [hε_sq, mul_pow, hu2]
      nlinarith [hxy, hsy_sq, hsy_nn, hsy_le]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith) hsq
  have hKle1 : (1 : ℝ) / (Fintype.card K : ℝ) ≤ 1 := inv_cardK_le_one K
  have hw_le1 : w ≤ 1 := by rw [hw]; exact mrEighthRoot_le_one hKle1
  have hfw : mrFourthRoot (1 / (Fintype.card K : ℝ)) = w ^ (2 : ℕ) := by
    rw [hw, mrEighthRoot_sq]
  have hρeq : goingUpCoverRadius K F k d0 = Real.sqrt x + (4 / 3) * w ^ (2 : ℕ) := by
    simp only [goingUpCoverRadius, ← hx, hfw]
  rw [hρeq]
  nlinarith [hεu, hw_nn, hw_le1]

/-- Bound at the paper's `θ` scale: `ρ + 3·√(51·ρ) ≤ 2·θ_{k+1}` when
`1048576·(k+1)·d₀ ≤ |F|`, where `θ = mrLemma9DimensionTheta` is the paper's
`16·(⁴√(k d/|F|) + ⁸√(1/|K|))`.

Termwise: `ρ ≤ 2u' + (4/3)w` (`goingUpCoverRadius_le_termwise`), `√(51ε₀) ≤ (17/2)u'` and
`√(51·(4/3)⁴√(1/|K|)) = √68·w ≤ (33/4)w`, so the left side is at most
`27.5·u' + 26.09·w ≤ 32·u' + 32·w = 2·θ`.

The factor 3 cannot be raised to 4: `ρ + 4·√(51ρ) ≤ 2θ` is false at this scale
(`4·√51·2^{1/4} ≈ 33.97 > 32`).  For this reason the case split in
`exists_planeOracleGoingUpLinearDatum_of_geometry`
(`PCP.MRLowDegree.Section9.Lemma91Boundaries`) is at `ρ + 2·√(51ρ) ≤ δ`. -/
theorem goingUpCoverRadius_tau_le_two_theta (K F : Type*) [Field K] [Fintype K] [Field F]
    [Fintype F] {k d0 : ℕ}
    (hFq : 1048576 * (k + 1) * d0 ≤ Fintype.card F) :
    goingUpCoverRadius K F k d0 +
        3 * Real.sqrt (51 * goingUpCoverRadius K F k d0) ≤
      2 * mrLemma9DimensionTheta K F (k + 1) d0 := by
  set ε₀ : ℝ := Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) with hε
  set rhoK : ℝ := (4 / 3) * mrFourthRoot (1 / (Fintype.card K : ℝ)) with hrhoK
  set u : ℝ := mrFourthRoot (((k + 1 : ℕ) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) with hu
  set w : ℝ := mrEighthRoot (1 / (Fintype.card K : ℝ)) with hw
  have hε_nn : 0 ≤ ε₀ := by rw [hε]; exact Real.sqrt_nonneg _
  have hu_nn : 0 ≤ u := by rw [hu]; exact mrFourthRoot_nonneg
  have hw_nn : 0 ≤ w := by rw [hw]; exact mrEighthRoot_nonneg
  have hrhoK_nn : 0 ≤ rhoK := by
    have := mrFourthRoot_nonneg (x := 1 / (Fintype.card K : ℝ)); rw [hrhoK]; linarith
  have hρeq : goingUpCoverRadius K F k d0 = ε₀ + rhoK := by
    simp only [goingUpCoverRadius, ← hε, ← hrhoK]
  have hθeq : mrLemma9DimensionTheta K F (k + 1) d0 = 16 * (u + w) := by
    simp only [mrLemma9DimensionTheta, mrDimensionTheta, ← hu, ← hw]
  have hterm := goingUpCoverRadius_le_termwise K F (k := k) (d0 := d0) hFq
  rw [hρeq, ← hu, ← hw] at hterm
  have hsub : Real.sqrt (51 * (ε₀ + rhoK)) ≤
      Real.sqrt (51 * ε₀) + Real.sqrt (51 * rhoK) := by
    rw [show (51 : ℝ) * (ε₀ + rhoK) = 51 * ε₀ + 51 * rhoK by ring]
    exact real_sqrt_add_le (by linarith) (by linarith)
  have hfield : Real.sqrt (51 * ε₀) ≤ (17 / 2) * u := by
    rw [hε, hu]; exact sqrt_fiftyOne_mul_eps_le_fourthRoot_succ F
  have hsubf : Real.sqrt (51 * rhoK) ≤ (33 / 4) * w := by
    rw [hrhoK, hw]; exact sqrt_fiftyOne_mul_rhoK_le_mrEighthRoot K
  rw [hρeq, hθeq]
  linarith [hsub, hfield, hsubf, hterm, hu_nn, hw_nn]

/-- `√(51ρ) ≤ θ_{k+1}` at the paper's `θ` scale, from
`(17/2)·u' + (33/4)·w ≤ 16·(u' + w)`. -/
theorem goingUpCoverRadius_sqrt51_le_theta (K F : Type*) [Field K] [Fintype K] [Field F]
    [Fintype F] {k d0 : ℕ} :
    Real.sqrt (51 * goingUpCoverRadius K F k d0) ≤ mrLemma9DimensionTheta K F (k + 1) d0 := by
  set ε₀ : ℝ := Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) with hε
  set rhoK : ℝ := (4 / 3) * mrFourthRoot (1 / (Fintype.card K : ℝ)) with hrhoK
  set u : ℝ := mrFourthRoot (((k + 1 : ℕ) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) with hu
  set w : ℝ := mrEighthRoot (1 / (Fintype.card K : ℝ)) with hw
  have hε_nn : 0 ≤ ε₀ := by rw [hε]; exact Real.sqrt_nonneg _
  have hu_nn : 0 ≤ u := by rw [hu]; exact mrFourthRoot_nonneg
  have hw_nn : 0 ≤ w := by rw [hw]; exact mrEighthRoot_nonneg
  have hrhoK_nn : 0 ≤ rhoK := by
    have := mrFourthRoot_nonneg (x := 1 / (Fintype.card K : ℝ)); rw [hrhoK]; linarith
  have hρeq : goingUpCoverRadius K F k d0 = ε₀ + rhoK := by
    simp only [goingUpCoverRadius, ← hε, ← hrhoK]
  have hθeq : mrLemma9DimensionTheta K F (k + 1) d0 = 16 * (u + w) := by
    simp only [mrLemma9DimensionTheta, mrDimensionTheta, ← hu, ← hw]
  have hsub : Real.sqrt (51 * (ε₀ + rhoK)) ≤
      Real.sqrt (51 * ε₀) + Real.sqrt (51 * rhoK) := by
    rw [show (51 : ℝ) * (ε₀ + rhoK) = 51 * ε₀ + 51 * rhoK by ring]
    exact real_sqrt_add_le (by linarith) (by linarith)
  have hfield : Real.sqrt (51 * ε₀) ≤ (17 / 2) * u := by
    rw [hε, hu]; exact sqrt_fiftyOne_mul_eps_le_fourthRoot_succ F
  have hsubf : Real.sqrt (51 * rhoK) ≤ (33 / 4) * w := by
    rw [hrhoK, hw]; exact sqrt_fiftyOne_mul_rhoK_le_mrEighthRoot K
  rw [hρeq, hθeq]
  linarith [hsub, hfield, hsubf, hu_nn, hw_nn]

/-- If `δ ≤ 2ρ + √(51ρ)` and `1048576·(k+1)·d₀ ≤ |F|`, then `δ ≤ 2θ_{k+1}`
(from `12.5·u' + 10.92·w ≤ 32(u'+w)`). -/
theorem goingUpCoverRadius_delta_le_two_theta_of_small (K F : Type*) [Field K] [Fintype K]
    [Field F] [Fintype F] {k d0 : ℕ} {δ : ℝ}
    (hFq : 1048576 * (k + 1) * d0 ≤ Fintype.card F)
    (hδ : δ ≤ 2 * goingUpCoverRadius K F k d0 + Real.sqrt (51 * goingUpCoverRadius K F k d0)) :
    δ ≤ 2 * mrLemma9DimensionTheta K F (k + 1) d0 := by
  have hterm := goingUpCoverRadius_le_termwise K F (k := k) (d0 := d0) hFq
  have hsingle := goingUpCoverRadius_sqrt51_le_theta K F (k := k) (d0 := d0)
  have hu_nn : (0 : ℝ) ≤
      mrFourthRoot (((k + 1 : ℕ) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have hw_nn : (0 : ℝ) ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hθeq : mrLemma9DimensionTheta K F (k + 1) d0 =
      16 * (mrFourthRoot (((k + 1 : ℕ) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) +
        mrEighthRoot (1 / (Fintype.card K : ℝ))) := rfl
  rw [hθeq] at hsingle ⊢
  linarith [hδ, hterm, hsingle, hu_nn, hw_nn]

/-- The equation (5)/Lemma 8.2 slack `2/|K| + 2kd₀/|F|` is at most `16ρ` when `|K| ≥ 2⁴⁸` and
`1048576·(k+1)·d₀ ≤ |F|`.  This is the cover-radius analogue of `eq5_slack_le_sixteen_sqrt`,
used by `lemma82Provider_goingUp` (`PCP.MRLowDegree.Section8.Lemma82.Provider`). -/
theorem eq5_slack_le_sixteen_coverRadius (K F : Type*) [Field K] [Fintype K] [Field F]
    [Fintype F] {k d0 : ℕ}
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFq : 1048576 * (k + 1) * d0 ≤ Fintype.card F) :
    2 * (1 / (Fintype.card K : ℝ)) + ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
      16 * goingUpCoverRadius K F k d0 := by
  have hρle1 := goingUpCoverRadius_le_one K F (k := k) (d0 := d0) hK hFq
  have hρnn := goingUpCoverRadius_nonneg K F k d0
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have hC := goingUpCoverBudget_of_cardK K F k d0
  have h2K : 2 * (1 / (Fintype.card K : ℝ)) < (goingUpCoverRadius K F k d0) ^ (4 : ℕ) := by
    rw [show (2 : ℝ) * (1 / (Fintype.card K : ℝ)) = 2 / (Fintype.card K : ℝ) by ring,
      div_lt_iff₀ hKpos]
    linarith [hC]
  have hρ4le2 : (goingUpCoverRadius K F k d0) ^ (4 : ℕ) ≤ (goingUpCoverRadius K F k d0) ^ (2 : ℕ) :=
    pow_le_pow_of_le_one hρnn hρle1 (by norm_num)
  have hε0_le_ρ := goingUpCoverRadius_ge_eps0 K F k d0
  have hε0_nn : (0 : ℝ) ≤ Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) :=
    Real.sqrt_nonneg _
  have hε0sq : (Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) ^ (2 : ℕ) =
      ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hε0sqle : ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
      (goingUpCoverRadius K F k d0) ^ (2 : ℕ) := by
    rw [← hε0sq]
    exact pow_le_pow_left₀ hε0_nn hε0_le_ρ 2
  have hρ2le1 : (goingUpCoverRadius K F k d0) ^ (2 : ℕ) ≤ goingUpCoverRadius K F k d0 := by
    have := pow_le_pow_of_le_one hρnn hρle1 (show 1 ≤ 2 by norm_num)
    simpa using this
  nlinarith [h2K, hρ4le2, hε0sqle, hρ2le1, hρnn]
