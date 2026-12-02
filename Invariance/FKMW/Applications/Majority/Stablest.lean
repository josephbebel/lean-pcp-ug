import Invariance.FKMW.Applications.Majority.Rate
import Gaussian.Borell.StabilityBound

/-!
# Majority is Stablest on the slice (Theorem 6.3)

Filmus, Kindler, Mossel and Wimmer, *Invariance principle on the slice*, Theorem 6.3:

> Let `f : ([n] choose pn) → [0,1]` have expectation `μ` and satisfy `Inf^s_i[f] ≤ τ` for all `i`.
> For any `0 < ρ < 1`,
> `stab^s_ρ[f] ≤ Γ_ρ(μ) + O_{p,ρ}(log log(1/α)/log(1/α)) + O_ρ(1/n)`, where `α = min(τ, 1/n)`.

Here `stab^s_ρ[f] = ∑_d ρ^{d(1-(d-1)/n)} ‖f^{=d}‖²` is `Slice.Fourier.sliceNoiseStability`,
`Γ_ρ(μ) = Pr[X ≤ Φ^{-1}(μ), Y ≤ Φ^{-1}(μ)]` for `ρ`-correlated standard Gaussians is
`borelGamma ρ μ`, and `Inf^s_i` is `sliceInfluence`.

## Formal statement and corrections

* **`α = max(τ, 1/n)`, not `min(τ, 1/n)`** (`ERRATA.md` E130).  With `α = min(τ, 1/n)` the
  statement is false: the dictator `f(S) = 1_{1 ∈ S}` at `p = 1/2` has `μ = 1/2`,
  `stab^s_ρ[f] = 1/4 + ρ/4` for every `n`, while `Γ_ρ(1/2) = 1/4 + arcsin(ρ)/(2π) < 1/4 + ρ/4`;
  its influences are `≈ 1/2`, but `min(τ, 1/n) = 1/n → 0`, so the right-hand side tends to
  `Γ_ρ(1/2)`.  The paper's proof needs both `τ` and `1/n` to be at most `ε^{Z/ε}`, i.e. it bounds
  `max(τ, 1/n)`.  The printed `min` form is refuted formally by `not_majorityMinForm`.
* The error `log log(1/α)/log(1/α)` is negative for `α > 1/e` and tends to `0` as `α → 1/e`, so the
  bound can only be asserted where it is positive; it is stated for `α ≤ 1/4` (any fixed threshold
  below `1/e` works the same way; above it the inequality fails for the dictator).
* The constants are quantified in the paper's order: `C'` depends only on `ρ`, `C` on `ρ` and `p`,
  and both are fixed before `n`, `f`, `τ`.  The `O_ρ(1/n)` term is not needed: since
  `α ≥ 1/n`, `1/n` is dominated by the main term; `majority_is_stablest_strong` drops it, and
  `majority_is_stablest` (the paper's shape) follows with `C' = 0`.
* The paper derives the bound from Corollary 5.12 applied to `H_{1-δ} f`, whose arbitrary-degree
  proof the paper does not justify (`ERRATA.md` E129).  The formal proof truncates the degree on
  the slice first and uses the low-degree invariance principle only (`stab_le_of_params`).  The
  averaging property of `H_ρ`, which the paper uses without proof beyond the random-transposition
  description, is `harmonicHeat_mem_Icc`.
* The second sentence of the theorem (`Inf^s_i ≤ τ` may be replaced by `Inf^c_i[f]_{μ_p} ≤ τ`) is
  `majority_is_stablest_cubeInfluence`, with the same shape and corrections.

## Proof outline

* `Invariance.FKMW.Applications.Majority.HeatPositive`: `H_ρ = ∑_k e^{-c} c^k/k! P^k` with `P` the
  Johnson walk, so `H_ρ` preserves `[0,1]`.
* `Invariance.FKMW.Applications.Majority.GaussianSide`: clamping and Borell's theorem on Gaussian
  space (the paper's (3), (4)).
* `Invariance.FKMW.Applications.Majority.Core`: noise regularization (the paper's (1)), slice
  truncation, and three applications of `thm_invariance` (the paper's (2)); `stab_le_of_params`.
* `Invariance.FKMW.Applications.Majority.Rate`: the paper's final form
  `τ, 1/n ≤ ε^{Z/ε} ⇒ stab ≤ Γ + Kε` (`stab_le_of_eps`).
* This file: the trivial bound `stab^s_ρ[f] - Γ_ρ(μ) ≤ 1/4` and the choice
  `ε = K₁ log log(1/α)/log(1/α)` (`le_add_majorityRate_of_eps`, shared with the cube-influence
  version).
-/

namespace Invariance.FKMW

section

namespace Applications

namespace Majority
open Gaussian Probability Slice

open Slice.Fourier
open Invariance.FKMW

noncomputable section

/-- The error rate `log log(1/α) / log(1/α)` of Theorem 6.3. -/
def majorityRate (α : ℝ) : ℝ := Real.log (Real.log (1 / α)) / Real.log (1 / α)

variable {n r : ℕ}

/-- Trivial bound: `stab^s_ρ[f] ≤ Γ_ρ(μ) + 1/4` for `f ∈ [0,1]`. -/
lemma stab_le_borelGamma_add_quarter (hr : 0 < r) (hrn : r < n) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (f : Slice n r → ℝ) (hf : ∀ S, 0 ≤ f S ∧ f S ≤ 1) :
    sliceNoiseStability (n := n) (m := r) ρ f ≤ borelGamma ρ (avg f) + 1 / 4 := by
  have hn : 0 < n := hr.trans hrn
  have := nonempty_slice hr hrn
  have h1 : sliceNoiseStability (n := n) (m := r) ρ f ≤ l2NormSq (n := n) (m := r) f := by
    rw [sliceNoiseStability_eq_sum, l2NormSq_eq_sum_degreeProj_l2NormSq hr hrn f]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs' : s ≤ maxDeg n r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have he := heatExp_nonneg hn (two_mul_le_of_le_maxDeg (r := r) hs')
    have hw : ρ ^ heatExp n s ≤ 1 := Real.rpow_le_one hρ0.le hρ1.le he
    have ha := l2NormSq_nonneg' (degreeProj s f)
    nlinarith
  have h2 : l2NormSq (n := n) (m := r) f ≤ avg f := by
    rw [l2NormSq_eq_avg_sq]
    unfold avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.sum_le_sum fun S _ => by nlinarith [hf S]
  have hμ : 0 ≤ avg f ∧ avg f ≤ 1 := by
    unfold avg
    have hc : (0 : ℝ) < Fintype.card (Slice n r) := by exact_mod_cast Fintype.card_pos
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun S _ => (hf S).1) hc.le
    · rw [div_le_one hc]
      calc ∑ S, f S ≤ ∑ _S : Slice n r, (1 : ℝ) := Finset.sum_le_sum fun S _ => (hf S).2
        _ = _ := by simp
  have h3 : avg f * avg f ≤ borelGamma ρ (avg f) :=
    Gaussian.mul_le_borellJ_of_Icc (avg f) (avg f) ρ hμ hμ ⟨hρ0, hρ1⟩
  nlinarith [sq_nonneg (avg f - 1 / 2)]

/-- Numerical facts about `y = log(1/α)` for `α ≤ 1/4`. -/
lemma log_inv_facts (α : ℝ) (hα0 : 0 < α) (hα : α ≤ 1 / 4) :
    (1.38 : ℝ) ≤ Real.log (1 / α) ∧ (0.27 : ℝ) ≤ Real.log (Real.log (1 / α)) := by
  have h4 : (4 : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
  have hlog4 : (1.38 : ℝ) ≤ Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; have := Real.log_two_gt_d9; linarith
  have hy : (1.38 : ℝ) ≤ Real.log (1 / α) := hlog4.trans (Real.log_le_log (by norm_num) h4)
  refine ⟨hy, ?_⟩
  have hy0 : (0 : ℝ) < Real.log (1 / α) := by linarith
  have := Real.one_sub_inv_le_log_of_pos hy0
  have hinv : (Real.log (1 / α))⁻¹ ≤ 1 / 1.38 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hy
  have : (1 : ℝ) - 1 / 1.38 ≥ 0.27 := by norm_num
  linarith

/-- The constant `C` of Theorem 6.3 obtained from the constants `Z, K` of `stab_le_of_eps`. -/
def majorityConst (Z K : ℝ) : ℝ := max (K * max Z 1) (max 4 (max Z 1 / 2))

lemma majorityConst_nonneg (Z K : ℝ) : 0 ≤ majorityConst Z K := by
  unfold majorityConst; positivity

/-- **The choice `ε = K₁ log log(1/α)/log(1/α)`** (the end of the paper's proof): a bound
`s ≤ G + K ε` valid whenever `τ, 1/n ≤ ε^{Z/ε}`, together with the trivial bound `s ≤ G + 1/4`,
gives `s ≤ G + majorityConst Z K · log log(1/α)/log(1/α)` for `α = max(τ, 1/n) ≤ 1/4`. -/
lemma le_add_majorityRate_of_eps (Z K : ℝ) {n : ℕ} (hn : 0 < n) (τ s G : ℝ)
    (hα : max τ (1 / (n : ℝ)) ≤ 1 / 4) (htriv : s ≤ G + 1 / 4)
    (hcore : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      τ ≤ Real.exp (-(Z * (Real.log (1 / ε) / ε))) →
      Real.exp (Z * (Real.log (1 / ε) / ε)) ≤ n → s ≤ G + K * ε) :
    s ≤ G + majorityConst Z K * majorityRate (max τ (1 / (n : ℝ))) := by
  set K₁ : ℝ := max Z 1 with hK₁
  have hK₁1 : 1 ≤ K₁ := le_max_right _ _
  have hZK₁ : Z ≤ K₁ := le_max_left _ _
  set α : ℝ := max τ (1 / (n : ℝ)) with hαdef
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨hy138, hly⟩ := log_inv_facts α hα0 hα
  set y : ℝ := Real.log (1 / α) with hy
  have hy0 : 0 < y := by linarith
  have hL0 : 0 < majorityRate α := div_pos (by linarith) hy0
  set Lr : ℝ := majorityRate α with hLr
  set C : ℝ := majorityConst Z K with hC
  have hCK : K * K₁ ≤ C := le_max_left _ _
  have hC4 : 4 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCK2 : K₁ / 2 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases hcase : Real.exp 1 ≤ y ∧ K₁ * Lr ≤ 1 / 2
  · obtain ⟨hye, hε12⟩ := hcase
    set ε : ℝ := K₁ * Lr with hε
    have hly1 : 1 ≤ Real.log y := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hye
    have hε0 : 0 < ε := mul_pos (by linarith) hL0
    have hεy : 1 / y ≤ ε := by
      rw [hε, hLr, majorityRate, ← hy, div_le_iff₀ hy0]
      field_simp
      nlinarith
    have hlogε : Real.log (1 / ε) ≤ Real.log y := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hε0]; rw [div_le_iff₀ hy0] at hεy; linarith
    have hu : Real.log (1 / ε) / ε ≤ y / K₁ := by
      rw [div_le_div_iff₀ hε0 (by linarith)]
      have : ε * y = K₁ * Real.log y := by
        rw [hε, hLr, majorityRate, ← hy]; field_simp
      nlinarith
    have hZu : Z * (Real.log (1 / ε) / ε) ≤ y := by
      have hu0 : 0 ≤ Real.log (1 / ε) / ε := by
        apply div_nonneg _ hε0.le
        apply Real.log_nonneg; rw [le_div_iff₀ hε0]; linarith
      calc Z * (Real.log (1 / ε) / ε) ≤ K₁ * (y / K₁) :=
            mul_le_mul hZK₁ hu hu0 (by linarith)
        _ = y := by field_simp
    have hexpy : Real.exp (-y) = α := by
      rw [hy, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    have hτZ : τ ≤ Real.exp (-(Z * (Real.log (1 / ε) / ε))) := by
      calc τ ≤ α := le_max_left _ _
        _ = Real.exp (-y) := hexpy.symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have hnZ : Real.exp (Z * (Real.log (1 / ε) / ε)) ≤ n := by
      have h1 : Real.exp (Z * (Real.log (1 / ε) / ε)) ≤ Real.exp y := Real.exp_le_exp.mpr hZu
      have h2 : Real.exp y = 1 / α := by rw [hy, Real.exp_log (by positivity)]
      have h3 : 1 / α ≤ n := by
        rw [div_le_iff₀ hα0]
        have : 1 / (n : ℝ) ≤ α := le_max_right _ _
        rw [div_le_iff₀ hn'] at this; linarith
      linarith
    have := hcore ε hε0 hε12 hτZ hnZ
    have hKε : K * ε ≤ C * Lr := by
      rw [hε, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hCK hL0.le
    linarith
  · -- outside the regime: the trivial bound
    have hCL : 1 / 4 ≤ C * Lr := by
      rcases not_and_or.mp hcase with h | h
      · push Not at h
        have hLr' : (0.27 : ℝ) / 3 ≤ Lr := by
          rw [hLr, majorityRate, ← hy, le_div_iff₀ hy0]
          have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          nlinarith
        nlinarith
      · push Not at h
        nlinarith
    linarith

/-- **Theorem 6.3, strong form** (no `O(1/n)` term): for `0 < ρ < 1` and `0 < p < 1` there is
`C ≥ 0`, depending only on `p` and `ρ`, such that every `f : ([n] choose pn) → [0,1]` with
`Inf^s_i[f] ≤ τ` for all `i` and `α = max(τ, 1/n) ≤ 1/4` satisfies
`stab^s_ρ[f] ≤ Γ_ρ(E f) + C · log log(1/α)/log(1/α)`. -/
theorem majority_is_stablest_strong (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
      ∀ (f : Slice n r → ℝ), (∀ S, 0 ≤ f S ∧ f S ≤ 1) →
      ∀ τ : ℝ, (∀ i, sliceInfluence f i ≤ τ) → max τ (1 / (n : ℝ)) ≤ 1 / 4 →
        sliceNoiseStability (n := n) (m := r) ρ f ≤
          borelGamma ρ (avg f) + C * majorityRate (max τ (1 / (n : ℝ))) := by
  obtain ⟨Z, K, -, -, hcore⟩ := stab_le_of_eps p hp0 hp1 ρ hρ0 hρ1
  refine ⟨majorityConst Z K, majorityConst_nonneg Z K, ?_⟩
  intro n r hrn hn hp f hf τ hτ hα
  obtain ⟨hr, hrn'⟩ := r_pos_lt_of_p hrn hn p hp0 hp1 hp
  exact le_add_majorityRate_of_eps Z K hn τ _ _ hα
    (stab_le_borelGamma_add_quarter hr hrn' ρ hρ0 hρ1 f hf)
    (fun ε hε0 hε12 hτZ hnZ => hcore ε hε0 hε12 hrn hn hp f hf τ hτ hτZ hnZ)

/-- **Theorem 6.3**, in the paper's shape, with `α = max(τ, 1/n)` (the paper's `min` makes the
statement false: see the module docstring and `ERRATA.md` E130) and `α ≤ 1/4`: for every
`0 < ρ < 1` there is `C'` (depending on `ρ` only) and for every `p ∈ (0,1)` a `C` (depending on
`p, ρ`) such that every `f : ([n] choose pn) → [0,1]` with `Inf^s_i[f] ≤ τ` satisfies
`stab^s_ρ[f] ≤ Γ_ρ(E f) + C · log log(1/α)/log(1/α) + C'/n`. -/
theorem majority_is_stablest (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ p : ℝ, 0 < p → p < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
      ∀ (f : Slice n r → ℝ), (∀ S, 0 ≤ f S ∧ f S ≤ 1) →
      ∀ τ : ℝ, (∀ i, sliceInfluence f i ≤ τ) → max τ (1 / (n : ℝ)) ≤ 1 / 4 →
        sliceNoiseStability (n := n) (m := r) ρ f ≤
          borelGamma ρ (avg f) + C * majorityRate (max τ (1 / (n : ℝ))) + C' / n := by
  refine ⟨0, le_rfl, fun p hp0 hp1 => ?_⟩
  obtain ⟨C, hC, h⟩ := majority_is_stablest_strong ρ hρ0 hρ1 p hp0 hp1
  refine ⟨C, hC, fun hrn hn hp f hf τ hτ hα => ?_⟩
  simpa using h hrn hn hp f hf τ hτ hα

end

end Majority

end Applications

end

end Invariance.FKMW
