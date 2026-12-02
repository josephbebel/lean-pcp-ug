import PCP.MRLowDegree.DimensionInduction.PaperTheta
import PCP.MRLowDegree.DimensionInduction.GoingUp.Conversion

/-!
# Field-size and δ-window conditions for the plane-oracle going-up step

Numeric side conditions for Lemma 8.2 (hyperplane vs. point) and the §8.3 consolidation of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*.

The plane-oracle going-up statement (`PlaneOracleGoingUpBoundary`, in
`PCP.MRLowDegree.Section9.Claim91.Statements`) is proved through the §8.2/§8.3 consolidation
theorem `subspaceLDT_consolidation_of_sampler`. That theorem needs four numeric side conditions
on the parameters

* the *compression radius*  `ε₀ := √(2kd₀/|F|)`  (Schwartz–Zippel leak of Lemma 8.2);
* the going-up *locality window*  `δ := γ − (8k−10)·θ_k`  with
  `loss := mrLemma9GoingUpPreviousLoss = (8k−10)·θ_k`;
* the next-dimension *theta scale*  `θ_{k+1} := mrLemma9DimensionTheta K F (k+1) d₀`.

The four side conditions are

```
hFregime  : 2 * k * d0 + 3 ≤ |F|
hd1       : 1 ≤ 2 * k * d0
hδ_lo     : ε₀ < δ
hδ'_budget: 6 * ε₀ ≤ (δ - ε₀)^2
```

## The two cases

`γ` is bound inside the `GoingUpFor` predicate (`PCP.MRLowDegree.Section9.SurfaceInduction`),
with the only constraints `0 < γ` and `γ ≤ surfaceNext.consistency ≤ 1`. There is no lower bound
on `γ`: when `0 < γ − loss` the value `δ = γ − loss` can be an arbitrarily small positive number,
below the fixed positive compression radius `ε₀`. Hence

* `hFregime` and `hd1` are pure arithmetic in the field-size regime `1048576·q·d₀ ≤ |F|`
  (the paper's Theorems 1 and 2) at the going-up dimension `q = k+1`, together with `d₀ ≥ 1`;
* `hδ_lo` and `hδ'_budget` are false for `δ` close to `0`. They hold only after splitting the
  case `0 < δ` at the threshold `√(6ε₀) < δ − ε₀`. In the complementary (small-`δ`) case
  the going-up target `δ − 2θ_{k+1}` is `≤ 0` and the conclusion holds with the zero
  polynomial.

The small-`δ` case closes because of the paper's error scales: `θ` uses a *fourth* root while
`ε₀` uses a *square* root, so both `ε₀ ≤ θ_{k+1}` and `√(6ε₀) ≤ θ_{k+1}` hold under the field
regime (the latter unconditionally). Therefore `δ ≤ 2ε₀ + √(6ε₀) ≤ 2·θ_{k+1}`, i.e. the going-up
target is non-positive.

## Main results

* `goingUpRegime_card_bound`, `goingUpRegime_pos`: `hFregime` and `hd1`;
* `goingUpRegime_eps_le_theta_succ`: `ε₀ ≤ θ_{k+1}`;
* `goingUpRegime_sqrt6eps_le_theta_succ`: `√(6ε₀) ≤ θ_{k+1}`;
* `goingUpRegime_delta_le_two_theta_of_small`: the small-`δ` target is `≤ 0`;
* `goingUpRegime_hδ_lo_of_split`, `goingUpRegime_hδ'_budget_of_split`: `hδ_lo` and
  `hδ'_budget` in the large-`δ` case;
* the `51` variants of these, for the scale `δ = 16·ε₀`;
* `goingUpRegime_hregime_of_coverMassBudget`: the §6.3 Chebyshev cover-mass inequality.
-/

noncomputable section

open scoped BigOperators

namespace PCP.MRLowDegree
section

open Real

/-! ### The arithmetic conditions `hd1` and `hFregime` -/

/--
`hd1`: the going-up degree `2·k·d₀` is positive.

The degree bound is `≤ 2d` with `d = k·d₀`; this needs `k ≥ 2` (the going-up step) and
`d₀ ≥ 1`.
-/
theorem goingUpRegime_pos {k d0 : ℕ} (hk : 2 ≤ k) (hd0 : 1 ≤ d0) :
    1 ≤ 2 * k * d0 := by
  calc 1 ≤ 2 * 2 * 1 := by omega
    _ ≤ 2 * k * d0 := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hk) hd0

/--
`hFregime`: the going-up degree fits below the field, `2·k·d₀ + 3 ≤ |F|`, derived
from the paper's field-size regime `1048576·(k+1)·d₀ ≤ |F|` (Theorems 1 and 2, at the going-up
dimension `q = k+1`) together with `d₀ ≥ 1`.

The `+3` absorbs the Schwartz–Zippel leak constant and the degenerate-direction
charges of Lemma 8.2.
-/
theorem goingUpRegime_card_bound {F : Type*} [Fintype F] {k d0 : ℕ}
    (hd0 : 1 ≤ d0)
    (hF : 1048576 * (k + 1) * d0 ≤ Fintype.card F) :
    2 * k * d0 + 3 ≤ Fintype.card F := by
  have h : 2 * k * d0 + 3 ≤ 1048576 * (k + 1) * d0 := by nlinarith [hd0]
  omega

/--
The compression radius `ε₀ := √(2kd₀/|F|)` satisfies `2kd₀/|F| ≤ 1` once the
field regime `2kd₀ + 3 ≤ |F|` holds (so `ε₀ ≤ 1`).
-/
theorem goingUpRegime_ratio_le_one {F : Type*} [Field F] [Fintype F] {k d0 : ℕ}
    (hFregime : 2 * k * d0 + 3 ≤ Fintype.card F) :
    ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 := by
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_one hF_pos]
  have : (2 * k * d0 : ℕ) ≤ Fintype.card F := by omega
  exact_mod_cast this

/-! ### Comparing the error scales `ε₀` and `θ` -/

/--
**`ε₀ ≤ θ_{k+1}`.**  Because the paper's theta scale uses a
*fourth* root (`mrFourthRoot`) of `(k+1)d₀/|F|` while the compression radius
`ε₀ = √(2kd₀/|F|)` uses a *square* root of `2kd₀/|F|`, the square root is
dominated by the fourth root under the field regime `2kd₀/|F| ≤ 1`:

```
√(2kd₀/|F|) ≤ ⁴√(2kd₀/|F|) ≤ 16·⁴√((k+1)d₀/|F|) ≤ θ_{k+1}.
```

Paper source: the error scale `δ = 16·max{√(d/|F|), ⁴√(1/|H|)}` of Lemma 8.2; here
`θ_{k+1}` is the formalized (conservative) scale.
-/
theorem goingUpRegime_eps_le_theta_succ {K F : Type*} [Fintype K] [Field F]
    [Fintype F] {k d0 : ℕ}
    (hle1 : ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1) :
    Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      mrLemma9DimensionTheta K F (k + 1) d0 := by
  unfold mrLemma9DimensionTheta mrDimensionTheta
  set x : ℝ := ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) with hx
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hsx : Real.sqrt x ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hle1
  have hx_le : x ≤ Real.sqrt x := by
    nlinarith [Real.sq_sqrt hx0, Real.sqrt_nonneg x, hsx]
  have hroot : Real.sqrt x ≤ mrFourthRoot x := by
    unfold mrFourthRoot; exact Real.sqrt_le_sqrt hx_le
  set y : ℝ := (((k + 1 : ℕ)) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ)) with hy
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hxy : x ≤ (16 : ℝ) ^ 4 * y := by
    rw [hx, hy, div_le_iff₀ hF_pos]
    rw [show (16 : ℝ) ^ 4 * ((((k + 1 : ℕ)) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) *
          (Fintype.card F : ℝ) = (16 : ℝ) ^ 4 * (((k + 1 : ℕ)) : ℝ) * (d0 : ℝ) by field_simp]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hd0n : (0 : ℝ) ≤ (d0 : ℝ) := Nat.cast_nonneg d0
    push_cast
    nlinarith [hk0, hd0n]
  have hfr_eq : mrFourthRoot ((16 : ℝ) ^ 4 * y) = 16 * mrFourthRoot y := by
    unfold mrFourthRoot
    rw [show ((16 : ℝ) ^ 4 : ℝ) = ((16 : ℝ) ^ 2) ^ 2 by ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hfr : mrFourthRoot x ≤ 16 * mrFourthRoot y :=
    le_of_le_of_eq (mrFourthRoot_le hxy) hfr_eq
  have h8 : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  calc Real.sqrt x ≤ mrFourthRoot x := hroot
    _ ≤ 16 * mrFourthRoot y := hfr
    _ ≤ 16 * (mrFourthRoot y + mrEighthRoot (1 / (Fintype.card K : ℝ))) := by
        nlinarith [mrFourthRoot_nonneg (x := y), h8]

/--
**`√(6·ε₀) ≤ θ_{k+1}`.**  This is the part of the locality window coming from the
condition `hδ'_budget`: `√(6ε₀) = √6 · ⁴√(2kd₀/|F|)` is again dominated by the fourth
root in `θ_{k+1}`.  It holds *unconditionally* (no field-regime hypothesis):
`36·(2kd₀/|F|) ≤ 16⁴·((k+1)d₀/|F|)` is a fixed numeric inequality.

Paper source: the §8.3 decoder condition `(δ−ε₀)² ≥ 6ε₀`.
-/
theorem goingUpRegime_sqrt6eps_le_theta_succ {K F : Type*} [Fintype K] [Field F]
    [Fintype F] {k d0 : ℕ} :
    Real.sqrt (6 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) ≤
      mrLemma9DimensionTheta K F (k + 1) d0 := by
  unfold mrLemma9DimensionTheta mrDimensionTheta
  set x : ℝ := ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) with hx
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hsplit : Real.sqrt (6 * Real.sqrt x) = Real.sqrt 6 * mrFourthRoot x := by
    unfold mrFourthRoot; rw [Real.sqrt_mul (by norm_num)]
  set y : ℝ := (((k + 1 : ℕ)) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ)) with hy
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hfrx : 0 ≤ mrFourthRoot x := mrFourthRoot_nonneg
  have hfry : 0 ≤ mrFourthRoot y := mrFourthRoot_nonneg
  have hxy : 36 * x ≤ (16 : ℝ) ^ 4 * y := by
    rw [hx, hy]
    rw [show (36 : ℝ) * (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) =
          (36 * ((2 * k * d0 : ℕ) : ℝ)) / (Fintype.card F : ℝ) by ring]
    rw [show (16 : ℝ) ^ 4 * (((k + 1 : ℕ) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) =
          ((16 : ℝ) ^ 4 * ((k + 1 : ℕ) : ℝ) * (d0 : ℝ)) / (Fintype.card F : ℝ) by ring]
    rw [div_le_div_iff_of_pos_right hF_pos]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hd0n : (0 : ℝ) ≤ (d0 : ℝ) := Nat.cast_nonneg d0
    push_cast
    nlinarith [hk0, hd0n]
  have hRHS_nn : 0 ≤ (16 : ℝ) * mrFourthRoot y := by positivity
  have hLHS4 : (Real.sqrt 6 * mrFourthRoot x) ^ 4 = 36 * x := by
    rw [mul_pow, mrFourthRoot_pow_four hx0]
    rw [show (Real.sqrt 6) ^ 4 = ((Real.sqrt 6) ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    ring
  have hRHS4 : ((16 : ℝ) * mrFourthRoot y) ^ 4 = (16 : ℝ) ^ 4 * y := by
    rw [mul_pow, mrFourthRoot_pow_four hy0]
  have hcmp : Real.sqrt 6 * mrFourthRoot x ≤ 16 * mrFourthRoot y := by
    have h4le : (Real.sqrt 6 * mrFourthRoot x) ^ 4 ≤ ((16 : ℝ) * mrFourthRoot y) ^ 4 := by
      rw [hLHS4, hRHS4]; exact hxy
    exact le_of_pow_le_pow_left₀ (by norm_num) hRHS_nn h4le
  have h8 : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  rw [hsplit]
  calc Real.sqrt 6 * mrFourthRoot x ≤ 16 * mrFourthRoot y := hcmp
    _ ≤ 16 * (mrFourthRoot y + mrEighthRoot (1 / (Fintype.card K : ℝ))) := by
        nlinarith [hfry, h8]

/--
**`√(51·ε₀) ≤ θ_{k+1}`**, the variant of `goingUpRegime_sqrt6eps_le_theta_succ` for the
going-up datum scale `δ = 16·ε₀`. At that scale the §8.3 cover-loss margin is `√(51ε₀)` rather
than `√(6ε₀)` (solving `(δcov−ε₀)² = 3·16ε₀ + 2ε₀ + ε₀ = 51ε₀`).  As with the `6` variant, the
fourth-root θ-scale dominates unconditionally: `51²·(2kd₀/|F|) ≤ 16⁴·((k+1)d₀/|F|)` is a fixed
numeric inequality. -/
theorem goingUpRegime_sqrt51eps_le_theta_succ {K F : Type*} [Fintype K] [Field F]
    [Fintype F] {k d0 : ℕ} :
    Real.sqrt (51 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) ≤
      mrLemma9DimensionTheta K F (k + 1) d0 := by
  unfold mrLemma9DimensionTheta mrDimensionTheta
  set x : ℝ := ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) with hx
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hsplit : Real.sqrt (51 * Real.sqrt x) = Real.sqrt 51 * mrFourthRoot x := by
    unfold mrFourthRoot; rw [Real.sqrt_mul (by norm_num)]
  set y : ℝ := (((k + 1 : ℕ)) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ)) with hy
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hfrx : 0 ≤ mrFourthRoot x := mrFourthRoot_nonneg
  have hfry : 0 ≤ mrFourthRoot y := mrFourthRoot_nonneg
  have hxy : 2601 * x ≤ (16 : ℝ) ^ 4 * y := by
    rw [hx, hy]
    rw [show (2601 : ℝ) * (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) =
          (2601 * ((2 * k * d0 : ℕ) : ℝ)) / (Fintype.card F : ℝ) by ring]
    rw [show (16 : ℝ) ^ 4 * (((k + 1 : ℕ) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) =
          ((16 : ℝ) ^ 4 * ((k + 1 : ℕ) : ℝ) * (d0 : ℝ)) / (Fintype.card F : ℝ) by ring]
    rw [div_le_div_iff_of_pos_right hF_pos]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hd0n : (0 : ℝ) ≤ (d0 : ℝ) := Nat.cast_nonneg d0
    push_cast
    nlinarith [hk0, hd0n]
  have hRHS_nn : 0 ≤ (16 : ℝ) * mrFourthRoot y := by positivity
  have hLHS4 : (Real.sqrt 51 * mrFourthRoot x) ^ 4 = 2601 * x := by
    rw [mul_pow, mrFourthRoot_pow_four hx0]
    rw [show (Real.sqrt 51) ^ 4 = ((Real.sqrt 51) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 51)]
    ring
  have hRHS4 : ((16 : ℝ) * mrFourthRoot y) ^ 4 = (16 : ℝ) ^ 4 * y := by
    rw [mul_pow, mrFourthRoot_pow_four hy0]
  have hcmp : Real.sqrt 51 * mrFourthRoot x ≤ 16 * mrFourthRoot y := by
    have h4le : (Real.sqrt 51 * mrFourthRoot x) ^ 4 ≤ ((16 : ℝ) * mrFourthRoot y) ^ 4 := by
      rw [hLHS4, hRHS4]; exact hxy
    exact le_of_pow_le_pow_left₀ (by norm_num) hRHS_nn h4le
  have h8 : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  rw [hsplit]
  calc Real.sqrt 51 * mrFourthRoot x ≤ 16 * mrFourthRoot y := hcmp
    _ ≤ 16 * (mrFourthRoot y + mrEighthRoot (1 / (Fintype.card K : ℝ))) := by
        nlinarith [hfry, h8]

/-! ### Small-`δ` case: the going-up target is non-positive -/

/--
**Small-`δ` case.**  If the locality window `δ` does not exceed
`2ε₀ + √(6ε₀)`, then `δ ≤ 2·θ_{k+1}`, i.e. the going-up target
`δ − 2θ_{k+1}` is non-positive (so the conclusion holds with the zero
polynomial).  This replaces the side conditions `hδ_lo`/`hδ'_budget` for small `δ`,
where they are false.

Paper source: the Lemma 8.2 conclusion `γ² − 3δ` and the §8.3 threshold.
-/
theorem goingUpRegime_delta_le_two_theta_of_small {K F : Type*} [Fintype K]
    [Field F] [Fintype F] {k d0 : ℕ} {δ : ℝ}
    (hle1 : ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1)
    (hδ : δ ≤ 2 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        Real.sqrt (6 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))) :
    δ ≤ 2 * mrLemma9DimensionTheta K F (k + 1) d0 := by
  set ε₀ : ℝ := Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) with hε
  -- `ε₀ ≤ 1` from the field regime, hence `2ε₀ ≤ √(6ε₀)`.
  have hε_le1 : ε₀ ≤ 1 := by
    rw [hε, show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hle1
  have hε_nn : 0 ≤ ε₀ := by rw [hε]; exact Real.sqrt_nonneg _
  have h6 : (2 * ε₀) ^ 2 ≤ 6 * ε₀ := by nlinarith [hε_nn, hε_le1]
  have h2ε_le : 2 * ε₀ ≤ Real.sqrt (6 * ε₀) := by
    rw [show 2 * ε₀ = Real.sqrt ((2 * ε₀) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt h6
  have hse : Real.sqrt (6 * ε₀) ≤ mrLemma9DimensionTheta K F (k + 1) d0 := by
    rw [hε]; exact goingUpRegime_sqrt6eps_le_theta_succ
  -- `δ ≤ 2ε₀ + √(6ε₀) ≤ √(6ε₀) + √(6ε₀) ≤ 2θ`.
  linarith

/--
**Small-`δ` case, `51` variant** (scale `δ = 16·ε₀`).
If the locality window `δ` does not exceed
`2ε₀ + √(51ε₀)`, then `δ ≤ 2·θ_{k+1}`: `2ε₀ ≤ √(51ε₀)` (since
`(2ε₀)² = 4ε₀² ≤ 4ε₀ ≤ 51ε₀` for `ε₀ ≤ 1`), and `√(51ε₀) ≤ θ_{k+1}`
(`goingUpRegime_sqrt51eps_le_theta_succ`). -/
theorem goingUpRegime_delta_le_two_theta_of_small51 {K F : Type*} [Fintype K]
    [Field F] [Fintype F] {k d0 : ℕ} {δ : ℝ}
    (hle1 : ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1)
    (hδ : δ ≤ 2 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        Real.sqrt (51 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))) :
    δ ≤ 2 * mrLemma9DimensionTheta K F (k + 1) d0 := by
  set ε₀ : ℝ := Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) with hε
  have hε_le1 : ε₀ ≤ 1 := by
    rw [hε, show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hle1
  have hε_nn : 0 ≤ ε₀ := by rw [hε]; exact Real.sqrt_nonneg _
  have h51 : (2 * ε₀) ^ 2 ≤ 51 * ε₀ := by nlinarith [hε_nn, hε_le1]
  have h2ε_le : 2 * ε₀ ≤ Real.sqrt (51 * ε₀) := by
    rw [show 2 * ε₀ = Real.sqrt ((2 * ε₀) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt h51
  have hse : Real.sqrt (51 * ε₀) ≤ mrLemma9DimensionTheta K F (k + 1) d0 := by
    rw [hε]; exact goingUpRegime_sqrt51eps_le_theta_succ
  linarith

/--
**Large-`δ` case `hδ_lo`, `51` variant.**  When
`√(51ε₀) < δ − ε₀`, the locality lower bound `ε₀ < δ` follows since
`√(51ε₀) ≥ 0`. -/
theorem goingUpRegime_hδ_lo_of_split51 {k d0 : ℕ} {δ : ℝ} {F : Type*} [Fintype F]
    (hsplit : Real.sqrt (51 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) <
      δ - Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) :
    Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < δ := by
  have := Real.sqrt_nonneg (51 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
  linarith

/-! ### Large-`δ` case: `hδ_lo` and `hδ'_budget` from the threshold -/

/--
**Large-`δ` case `hδ_lo`.**  When `δ` exceeds the threshold
`ε₀ + √(6ε₀)` (equivalently `√(6ε₀) < δ − ε₀`), the locality lower bound
`ε₀ < δ` follows since `√(6ε₀) ≥ 0`.

Paper source: the Lemma 8.2 locality window.
-/
theorem goingUpRegime_hδ_lo_of_split {k d0 : ℕ} {δ : ℝ} {F : Type*} [Fintype F]
    (hsplit : Real.sqrt (6 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) <
      δ - Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) :
    Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < δ := by
  have := Real.sqrt_nonneg (6 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
  linarith

/--
**Large-`δ` case `hδ'_budget`.**  When `√(6ε₀) < δ − ε₀`, squaring both sides
of the (non-negative) inequality gives `6ε₀ ≤ (δ − ε₀)²`.

Paper source: the §8.3 Cauchy–Schwarz / Chebyshev estimate.
-/
theorem goingUpRegime_hδ'_budget_of_split {k d0 : ℕ} {δ : ℝ} {F : Type*} [Fintype F]
    (hsplit : Real.sqrt (6 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) <
      δ - Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) :
    6 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      (δ - Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) ^ (2 : ℕ) := by
  set ε : ℝ := Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) with hε
  have hεnn : 0 ≤ 6 * ε := by rw [hε]; positivity
  have h0 : 0 ≤ δ - ε := le_of_lt (lt_of_le_of_lt (Real.sqrt_nonneg _) hsplit)
  have hsq : (Real.sqrt (6 * ε)) ^ 2 = 6 * ε := Real.sq_sqrt hεnn
  nlinarith [Real.sqrt_nonneg (6 * ε), hsplit, hsq]

/-! ### §6.3 Chebyshev cover-mass field-size condition (`hregime`) -/

/--
**Cover-mass arithmetic of §6.3.**  For `0 < ε₀ ≤ 1`, `√(6ε₀) < δ − ε₀` and `2 < c·ε₀⁴`,
```
4 < (δ − 2ε₀) · (((δ − ε₀)² − 3ε₀ − ε₀) · (c · ε₀²)).
```
This is the real-number algebra behind the paper's degree-consolidation Chebyshev estimate,
with `γmass = δ − 2ε₀` and `δ' = (δ−ε₀)² − 4ε₀`:

* `√(6ε₀) ≥ 2ε₀` (since `6ε₀ ≥ 4ε₀²` for `ε₀ ≤ 1`), so `δ − ε₀ > 2ε₀`, hence
  `γmass = δ − 2ε₀ > ε₀`;
* `(δ−ε₀)² > 6ε₀`, hence `δ' = (δ−ε₀)² − 4ε₀ > 2ε₀`.

Therefore `γmass · δ' · (c·ε₀²) > ε₀ · 2ε₀ · (c·ε₀²) = 2·c·ε₀⁴ > 4`.

Paper source: the Corollary 5.6 sampling bound `Δ(ε) = 1/(ε²|H|)` and the hypothesis
`ε ≥ t·Δ(ε)` of Lemma 6.3, at the Schwartz–Zippel leak scale `ε = ε₀`, list length
`t ≤ 4/δ'`, subfield `|H| = c`.
-/
theorem goingUpRegime_hregime_arith
    (ε₀ δ c : ℝ) (hε_pos : 0 < ε₀) (hε_le1 : ε₀ ≤ 1)
    (hbud : Real.sqrt (6 * ε₀) < δ - ε₀)
    (hcrit : 2 < c * ε₀ ^ 4) :
    4 < (δ - 2 * ε₀) *
        (((δ - ε₀) ^ (2 : ℕ) - 3 * ε₀ - ε₀) * (c * ε₀ ^ (2 : ℕ))) := by
  set u : ℝ := δ - ε₀ with hu
  have h6 : (2 * ε₀) ^ 2 ≤ 6 * ε₀ := by nlinarith [hε_pos, hε_le1]
  have hsqge : 2 * ε₀ ≤ Real.sqrt (6 * ε₀) := by
    rw [show 2 * ε₀ = Real.sqrt ((2 * ε₀) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt h6
  have husq : 6 * ε₀ < u ^ 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 6 * ε₀ by positivity)
    nlinarith [Real.sqrt_nonneg (6 * ε₀), hbud, h]
  have hδ' : 2 * ε₀ < u ^ 2 - 4 * ε₀ := by linarith
  have hγ : ε₀ < u - ε₀ := by nlinarith [hsqge, hbud]
  have hM_pos : 0 < c * ε₀ ^ 2 := by nlinarith [hcrit, hε_pos]
  have hprod : 2 * ε₀ ^ 2 < (u - ε₀) * (u ^ 2 - 4 * ε₀) := by
    nlinarith [hγ, hδ', hε_pos]
  have hstep : 2 * ε₀ ^ 2 * (c * ε₀ ^ 2) < (u - ε₀) * (u ^ 2 - 4 * ε₀) * (c * ε₀ ^ 2) :=
    mul_lt_mul_of_pos_right hprod hM_pos
  have hgoal :
      (δ - 2 * ε₀) * (((δ - ε₀) ^ (2 : ℕ) - 3 * ε₀ - ε₀) * (c * ε₀ ^ (2 : ℕ)))
        = (u - ε₀) * (u ^ 2 - 4 * ε₀) * (c * ε₀ ^ 2) := by
    rw [hu]; ring
  rw [hgoal]
  nlinarith [hstep, hcrit]

/--
**§6.3 cover-mass field-size inequality.**  The going-up consolidation inequality
```
4 < (δ − 2ε₀) · (((δ − ε₀)² − 3ε₀ − ε₀) · (|K| · ε₀²))
```
with `ε₀ := √(2kd₀/|F|)`, from the hypotheses available in the large-`δ`
case of the going-up step:

* `hd1`, `hle1`: the field-size facts `1 ≤ 2kd₀` and `2kd₀/|F| ≤ 1`
  (`goingUpRegime_pos`, `goingUpRegime_ratio_le_one`);
* `hbud`: the large-`δ` split `√(6ε₀) < δ − ε₀`;
* `hcoverBudget`: the §6.3 Chebyshev cover-mass field-size condition
  `2 < |K| · (2kd₀/|F|)²` (i.e. `ε₀² · |K| · ε₀² = |K| · ε₀⁴ > 2`), with
  `|K|·ε₀² = 1/Δ(ε₀)` the sampler quality of Corollary 5.6.

In the going-up step `δ = γ − (8k−10)θ_k`; here `δ` is arbitrary.

`hcoverBudget` is an *upper* bound on `|F|` relative to `|K|·k·d₀`: `2|F|² < |K|·(2kd₀)²`.
It says that the cover scale `ε₀² = 2kd₀/|F|` is not swamped by the subfield slack
`1/|H| = 1/|K|`. It is an assumption on the parameters, of the kind the paper's introduction
has in mind (`m·d ≥ |F|^{1−o(1)}`, `|H| ≥ ω(m⁸)`), and is not implied by the field-size *lower*
bound `1048576·m·d₀ ≤ |F|`, which leaves `|F|` unbounded above.
-/
theorem goingUpRegime_hregime_of_coverMassBudget
    {K F : Type*} [Fintype K] [Field F] [Fintype F] {k d0 : ℕ} {δ : ℝ}
    (hd1 : 1 ≤ 2 * k * d0)
    (hle1 : ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1)
    (hbud : Real.sqrt (6 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) <
      δ - Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
    (hcoverBudget : 2 < (Fintype.card K : ℝ) *
      (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ (2 : ℕ)) :
    4 < (δ - 2 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) *
        (((δ - Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) ^ (2 : ℕ)
            - 3 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))
            - Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) *
          ((Fintype.card K : ℝ) *
            Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ (2 : ℕ))) := by
  set r : ℝ := ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) with hr
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd1R : (1 : ℝ) ≤ ((2 * k * d0 : ℕ) : ℝ) := by exact_mod_cast hd1
  have hr_pos : 0 < r := by rw [hr]; positivity
  set ε₀ : ℝ := Real.sqrt r with hε
  have hε_pos : 0 < ε₀ := by rw [hε]; exact Real.sqrt_pos.mpr hr_pos
  have hε_le1 : ε₀ ≤ 1 := by
    rw [hε, show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hle1
  have hε_sq : ε₀ ^ (2 : ℕ) = r := by rw [hε]; exact Real.sq_sqrt (le_of_lt hr_pos)
  have hε4 : ε₀ ^ 4 = r ^ (2 : ℕ) := by
    rw [show ε₀ ^ 4 = (ε₀ ^ (2 : ℕ)) ^ (2 : ℕ) by ring, hε_sq]
  have hcrit : 2 < (Fintype.card K : ℝ) * ε₀ ^ 4 := by rw [hε4]; exact hcoverBudget
  exact goingUpRegime_hregime_arith ε₀ δ (Fintype.card K : ℝ) hε_pos hε_le1 hbud hcrit

end
end PCP.MRLowDegree
