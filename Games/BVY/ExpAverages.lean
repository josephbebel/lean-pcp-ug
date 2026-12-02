import Games.BVY.Expander

/-!
# Expander averages against a bi-regular law

This file proves Claim 5.1 of Bavarian–Vidick–Yuen, *Parallel repetition via fortification: analytic
view and the quantum case* (arXiv:1603.05349), used in their proof of Theorem 1.2.

Let `μ` be a bi-regular law on `X × Y` (both marginals uniform), let `M = (W × X, E)` and
`P = (Z × Y, F)` be bi-regular bipartite `λ`-spectral expanders, and let `f : W → ℝ`,
`g : Z → ℝ`.  Write `F = pull HX f` and `G = pull HY g` for the induced functions on the inner
sides.  Then, with `F₂ = (E_{w} f(w)²)^{1/2}` and `G₂ = (E_z g(z)²)^{1/2}`,

* `abs_expect_prod_sub_mul_le`  (second inequality):
  `|E_{x} F(x) · E_{y} G(y) − E_{(x,y)∼μ} F(x)G(y)| ≤ λ² · F₂ · G₂`;
* `expect_abs_prod_sub_le` (first inequality):
  `E_{(x,y)∼μ} |F(x)G(y) − γ| ≤ 2λ·F₂G₂ + 2λ²·F₂G₂`, where `γ = E_μ F(x)G(y)`.

Both are proved by centring: write `F = a + F̃` with `a = E F = E_{w} f(w)` (that identity is
bi-regularity of the expander, `mean_pull`) and `E_μ F̃(x) = 0` (that is bi-regularity of `μ`,
`expect_left`).  The centred parts have `E_μ F̃(x)² = Var F`, which Proposition 2.13
(`var_pull_le`) contracts to `λ² Var f ≤ λ² E f²`.

The covariance coefficient `λ²` improves the paper's `2λ²`.  The absolute-deviation coefficient
`2λ + 2λ²` is at most the paper's `2√2 λ` exactly when `λ ≤ √2 - 1` (for `λ ≥ 0`), so it is not a
uniform improvement of the first inequality as printed.  In the proof of Theorem 1.2 the two terms
are bounded separately (`valSubE_game_le`), which does give a sharper constant there.

## References

* [BVY] M. Bavarian, T. Vidick, H. Yuen, *Parallel repetition via fortification: analytic view
  and the quantum case*, arXiv:1603.05349.
-/

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators
open Probability

noncomputable section

/-! ## Two pieces of expectation algebra -/

section Algebra

variable {Ω : Type*} [Fintype Ω]

theorem expect_congr (μ : FDist Ω) {u v : Ω → ℝ} (h : ∀ o, u o = v o) :
    expect μ u = expect μ v := by
  unfold expect
  exact Finset.sum_congr rfl fun o _ => by rw [h o]

end Algebra

section Split

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable (μ : FDist (X × Y))

/-- **Centring a product.**  If `u` and `v` have mean zero under `μ`, the expectation of the
product `(α + u)(β + v)` splits as `αβ` plus the correlation of the centred parts. -/
theorem expect_prod_centred (α β : ℝ) (u : X → ℝ) (v : Y → ℝ)
    (hu : expect μ (fun z => u z.1) = 0) (hv : expect μ (fun z => v z.2) = 0) :
    expect μ (fun z => (α + u z.1) * (β + v z.2)) =
      α * β + expect μ (fun z => u z.1 * v z.2) := by
  have hpt : ∀ z : X × Y, (α + u z.1) * (β + v z.2) =
      α * β + (α * v z.2 + (β * u z.1 + u z.1 * v z.2)) := by
    intro z; ring
  rw [expect_congr μ hpt]
  rw [expect_add μ (fun _ => α * β) (fun z => α * v z.2 + (β * u z.1 + u z.1 * v z.2))]
  rw [expect_add μ (fun z => α * v z.2) (fun z => β * u z.1 + u z.1 * v z.2)]
  rw [expect_add μ (fun z => β * u z.1) (fun z => u z.1 * v z.2)]
  rw [expect_const μ (α * β)]
  rw [expect_const_mul μ α (fun z => v z.2), expect_const_mul μ β (fun z => u z.1), hu, hv]
  ring

/-- **The deviation of a centred product**, bounded term by term. -/
theorem expect_abs_prod_centred_le (α β c : ℝ) (u : X → ℝ) (v : Y → ℝ) :
    expect μ (fun z => |(α + u z.1) * (β + v z.2) - (α * β + c)|) ≤
      |α| * expect μ (fun z => |v z.2|) + |β| * expect μ (fun z => |u z.1|) +
        expect μ (fun z => |u z.1 * v z.2|) + |c| := by
  have hpt : ∀ z : X × Y, |(α + u z.1) * (β + v z.2) - (α * β + c)| ≤
      |α| * |v z.2| + |β| * |u z.1| + |u z.1 * v z.2| + |c| := by
    intro z
    have hrw : (α + u z.1) * (β + v z.2) - (α * β + c) =
        α * v z.2 + β * u z.1 + u z.1 * v z.2 + (-c) := by ring
    rw [hrw]
    have t1 := abs_add_le (α * v z.2 + β * u z.1 + u z.1 * v z.2) (-c)
    have t2 := abs_add_le (α * v z.2 + β * u z.1) (u z.1 * v z.2)
    have t3 := abs_add_le (α * v z.2) (β * u z.1)
    have e1 : |α * v z.2| = |α| * |v z.2| := abs_mul _ _
    have e2 : |β * u z.1| = |β| * |u z.1| := abs_mul _ _
    have e3 : |(-c)| = |c| := abs_neg c
    linarith
  refine (expect_mono μ hpt).trans ?_
  rw [expect_add μ (fun z => |α| * |v z.2| + |β| * |u z.1| + |u z.1 * v z.2|) (fun _ => |c|)]
  rw [expect_add μ (fun z => |α| * |v z.2| + |β| * |u z.1|) (fun z => |u z.1 * v z.2|)]
  rw [expect_add μ (fun z => |α| * |v z.2|) (fun z => |β| * |u z.1|)]
  rw [expect_const μ |c|, expect_const_mul μ |α| (fun z => |v z.2|),
    expect_const_mul μ |β| (fun z => |u z.1|)]

end Split

/-! ## The claim -/

section ExpAverages

variable {X Y W Z : Type*}
variable [Fintype X] [Fintype Y] [Fintype W] [Fintype Z]
variable [Nonempty X] [Nonempty Y] [Nonempty W] [Nonempty Z]
variable {μ : FDist (X × Y)} {HX : WalkKernel X W} {HY : WalkKernel Y Z} {lam : ℝ}

/-- The standard deviation of an induced function, contracted by the expander. -/
theorem sqrt_var_pull_le (hlam : 0 ≤ lam) (hc : HasVarianceContraction HX lam) (f : W → ℝ) :
    Real.sqrt (var (pull HX f)) ≤ lam * Real.sqrt (mean (fun w => f w ^ 2)) := by
  have h1 : var (pull HX f) ≤ lam ^ 2 * mean (fun w => f w ^ 2) := by
    refine (var_pull_le hc f).trans ?_
    exact mul_le_mul_of_nonneg_left (var_le_mean_sq f) (sq_nonneg lam)
  refine (Real.sqrt_le_sqrt h1).trans ?_
  rw [Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam]

omit [Nonempty Y] in
/-- The centred induced function has mean zero under a bi-regular law. -/
theorem expect_centred_left (hμ : IsBiregular μ) (f : W → ℝ) :
    expect μ (fun z => pull HX f z.1 - mean f) = 0 := by
  rw [expect_left hμ (fun x => pull HX f x - mean f), mean_sub, mean_pull HX f, mean_const]
  ring

omit [Nonempty X] in
theorem expect_centred_right (hμ : IsBiregular μ) (g : Z → ℝ) :
    expect μ (fun z => pull HY g z.2 - mean g) = 0 := by
  rw [expect_right hμ (fun y => pull HY g y - mean g), mean_sub, mean_pull HY g, mean_const]
  ring

omit [Nonempty Y] in
/-- The second moment of the centred induced function is its variance. -/
theorem expect_centred_left_sq (hμ : IsBiregular μ) (f : W → ℝ) :
    expect μ (fun z => (pull HX f z.1 - mean f) ^ 2) = var (pull HX f) := by
  rw [expect_left hμ (fun x => (pull HX f x - mean f) ^ 2)]
  unfold var
  rw [mean_pull HX f]

omit [Nonempty X] in
theorem expect_centred_right_sq (hμ : IsBiregular μ) (g : Z → ℝ) :
    expect μ (fun z => (pull HY g z.2 - mean g) ^ 2) = var (pull HY g) := by
  rw [expect_right hμ (fun y => (pull HY g y - mean g) ^ 2)]
  unfold var
  rw [mean_pull HY g]

/-- The correlation of the two centred induced functions, bounded by the expanders. -/
theorem abs_expect_centred_prod_le (hμ : IsBiregular μ) (hlam : 0 ≤ lam)
    (hcX : HasVarianceContraction HX lam) (hcY : HasVarianceContraction HY lam)
    (f : W → ℝ) (g : Z → ℝ) :
    expect μ (fun z => |(pull HX f z.1 - mean f) * (pull HY g z.2 - mean g)|) ≤
      lam ^ 2 * (Real.sqrt (mean (fun w => f w ^ 2)) * Real.sqrt (mean (fun z => g z ^ 2))) := by
  have hcs := expect_abs_mul_le μ (fun z => pull HX f z.1 - mean f)
    (fun z => pull HY g z.2 - mean g)
  rw [expect_centred_left_sq hμ f, expect_centred_right_sq hμ g] at hcs
  refine hcs.trans ?_
  have h1 : Real.sqrt (var (pull HX f)) ≤ lam * Real.sqrt (mean (fun w => f w ^ 2)) :=
    sqrt_var_pull_le hlam hcX f
  have h2 : Real.sqrt (var (pull HY g)) ≤ lam * Real.sqrt (mean (fun z => g z ^ 2)) :=
    sqrt_var_pull_le hlam hcY g
  have hn1 : 0 ≤ Real.sqrt (var (pull HX f)) := Real.sqrt_nonneg _
  have hn2 : 0 ≤ Real.sqrt (var (pull HY g)) := Real.sqrt_nonneg _
  nlinarith [Real.sqrt_nonneg (mean (fun w => f w ^ 2)),
    Real.sqrt_nonneg (mean (fun z => g z ^ 2))]

/-- **Claim 5.1 of [BVY], second inequality.**

`|E_x F(x) · E_y G(y) − E_{(x,y)∼μ} F(x)G(y)| ≤ λ² (E f²)^{1/2} (E g²)^{1/2}`.

(The paper states this with `2λ²`; centring gives the sharper constant.) -/
theorem abs_expect_prod_sub_mul_le (hμ : IsBiregular μ) (hlam : 0 ≤ lam)
    (hcX : HasVarianceContraction HX lam) (hcY : HasVarianceContraction HY lam)
    (f : W → ℝ) (g : Z → ℝ) :
    |mean f * mean g - expect μ (fun z => pull HX f z.1 * pull HY g z.2)| ≤
      lam ^ 2 * (Real.sqrt (mean (fun w => f w ^ 2)) * Real.sqrt (mean (fun z => g z ^ 2))) := by
  have hsplit := expect_prod_centred μ (mean f) (mean g)
    (fun x => pull HX f x - mean f) (fun y => pull HY g y - mean g)
    (expect_centred_left hμ f) (expect_centred_right hμ g)
  have hpt : ∀ z : X × Y,
      (mean f + (pull HX f z.1 - mean f)) * (mean g + (pull HY g z.2 - mean g)) =
        pull HX f z.1 * pull HY g z.2 := by
    intro z; ring
  rw [expect_congr μ hpt] at hsplit
  rw [hsplit]
  have hkey := abs_expect_centred_prod_le hμ hlam hcX hcY f g
  have habs := abs_expect_le μ (fun z => (pull HX f z.1 - mean f) * (pull HY g z.2 - mean g))
  have habs' : |expect μ (fun z => (pull HX f z.1 - mean f) * (pull HY g z.2 - mean g))| ≤
      lam ^ 2 * (Real.sqrt (mean (fun w => f w ^ 2)) * Real.sqrt (mean (fun z => g z ^ 2))) :=
    habs.trans hkey
  rw [show mean f * mean g -
      (mean f * mean g +
        expect μ (fun z => (pull HX f z.1 - mean f) * (pull HY g z.2 - mean g))) =
      -expect μ (fun z => (pull HX f z.1 - mean f) * (pull HY g z.2 - mean g)) by ring,
    abs_neg]
  exact habs'

/-- **Claim 5.1 of [BVY], first inequality.**

`E_{(x,y)∼μ} |F(x)G(y) − γ| ≤ 2λ·F₂G₂ + 2λ²·F₂G₂`, where `γ = E_μ F(x)G(y)`,
`F₂ = (E f²)^{1/2}`, `G₂ = (E g²)^{1/2}`.

(The paper states this with the single constant `2√2 λ`; the two terms are kept separate here
because the proof of Theorem 1.2 (`valSubE_game_le`) bounds `F₂G₂` differently in each.) -/
theorem expect_abs_prod_sub_le (hμ : IsBiregular μ) (hlam : 0 ≤ lam)
    (hcX : HasVarianceContraction HX lam) (hcY : HasVarianceContraction HY lam)
    (f : W → ℝ) (g : Z → ℝ) :
    expect μ (fun z => |pull HX f z.1 * pull HY g z.2 -
        expect μ (fun z => pull HX f z.1 * pull HY g z.2)|) ≤
      2 * lam * (Real.sqrt (mean (fun w => f w ^ 2)) * Real.sqrt (mean (fun z => g z ^ 2))) +
        2 * lam ^ 2 *
          (Real.sqrt (mean (fun w => f w ^ 2)) * Real.sqrt (mean (fun z => g z ^ 2))) := by
  classical
  set F₂ := Real.sqrt (mean (fun w => f w ^ 2)) with hF₂
  set G₂ := Real.sqrt (mean (fun z => g z ^ 2)) with hG₂
  set u : X → ℝ := fun x => pull HX f x - mean f with hu
  set v : Y → ℝ := fun y => pull HY g y - mean g with hv
  set c := expect μ (fun z => u z.1 * v z.2) with hc
  -- The product, recentred.
  have hpt : ∀ z : X × Y, (mean f + u z.1) * (mean g + v z.2) =
      pull HX f z.1 * pull HY g z.2 := by
    intro z; simp only [hu, hv]; ring
  have hsplit : expect μ (fun z => pull HX f z.1 * pull HY g z.2) = mean f * mean g + c := by
    rw [← expect_congr μ hpt]
    exact expect_prod_centred μ (mean f) (mean g) u v
      (expect_centred_left hμ f) (expect_centred_right hμ g)
  rw [hsplit]
  have hgoal : expect μ (fun z => |pull HX f z.1 * pull HY g z.2 - (mean f * mean g + c)|) =
      expect μ (fun z => |(mean f + u z.1) * (mean g + v z.2) - (mean f * mean g + c)|) := by
    refine expect_congr μ ?_
    intro z
    rw [hpt z]
  rw [hgoal]
  refine (expect_abs_prod_centred_le μ (mean f) (mean g) c u v).trans ?_
  -- Bound the four terms.
  have hFnn : 0 ≤ F₂ := Real.sqrt_nonneg _
  have hGnn : 0 ≤ G₂ := Real.sqrt_nonneg _
  have hA : |mean f| ≤ F₂ := abs_mean_le_sqrt f
  have hB : |mean g| ≤ G₂ := abs_mean_le_sqrt g
  -- `E|ṽ| ≤ √(Var G) ≤ λ G₂`, and likewise on the other side.
  have hv1 : expect μ (fun z => |v z.2|) ≤ lam * G₂ := by
    refine (expect_abs_le_sqrt μ (fun z => v z.2)).trans ?_
    rw [show expect μ (fun z : X × Y => (v z.2) ^ 2) = var (pull HY g) from
      expect_centred_right_sq hμ g]
    exact sqrt_var_pull_le hlam hcY g
  have hu1 : expect μ (fun z => |u z.1|) ≤ lam * F₂ := by
    refine (expect_abs_le_sqrt μ (fun z => u z.1)).trans ?_
    rw [show expect μ (fun z : X × Y => (u z.1) ^ 2) = var (pull HX f) from
      expect_centred_left_sq hμ f]
    exact sqrt_var_pull_le hlam hcX f
  have huv : expect μ (fun z => |u z.1 * v z.2|) ≤ lam ^ 2 * (F₂ * G₂) :=
    abs_expect_centred_prod_le hμ hlam hcX hcY f g
  have hcabs : |c| ≤ lam ^ 2 * (F₂ * G₂) :=
    (abs_expect_le μ (fun z => u z.1 * v z.2)).trans
      (abs_expect_centred_prod_le hμ hlam hcX hcY f g)
  have hnnu : 0 ≤ expect μ (fun z => |u z.1|) := expect_nonneg μ fun _ => abs_nonneg _
  have hnnv : 0 ≤ expect μ (fun z => |v z.2|) := expect_nonneg μ fun _ => abs_nonneg _
  have h1 : |mean f| * expect μ (fun z => |v z.2|) ≤ F₂ * (lam * G₂) := by
    have := abs_nonneg (mean f)
    nlinarith
  have h2 : |mean g| * expect μ (fun z => |u z.1|) ≤ G₂ * (lam * F₂) := by
    have := abs_nonneg (mean g)
    nlinarith
  nlinarith [h1, h2, huv, hcabs]

end ExpAverages

end

end Games.BVY
