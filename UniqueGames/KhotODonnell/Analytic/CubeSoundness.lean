import UniqueGames.KhotODonnell.Analytic.NegProbOperator
import Probability.Tails.Rademacher

/-!
# Soundness of the Khot–O'Donnell Long Code test on `{±1}ⁿ`

Reference: Khot–O'Donnell, *SDP gaps and UGC-hardness for Max-Cut-Gain*, §5 (the discrete-cube
SDP gap theorem) and §4 (the Long Code test theorem).

This file proves the soundness half of the discrete-cube theorem of §5, and with it the Long Code
test of §4, for the negative probability operator `A_ε`: a function all of whose level-1 Fourier
coefficients are small — i.e. a function *far from every dictator* — has gain only
`O(ε / log(1/ε))`, whereas the dictators achieve `ε` (`UniqueGames.KhotODonnell.koGain_dictator`).
The `log(1/ε)` gap between completeness and soundness is what makes the Max-Cut-Gain hardness
match the Charikar–Wirth `O(ε/log(1/ε))` rounding algorithm.

## The argument

Everything comes from the two-sided bound `UniqueGames.KhotODonnell.koGain_le`,

  `⟨f, A_ε f⟩ ≤ ε·L₁(f) - (1/4 - 3ε/4)·R(f)`,

where `L₁(f) = ∑ᵢ f̂(i)²` and `R(f) = ‖f - P₁f‖₂²`, together with a dichotomy on `L₁(f)`
at the threshold `Θ = 8C/log(1/ε)`:

* If `L₁(f) ≤ Θ`, the first term already gives `⟨f, A_ε f⟩ ≤ ε·Θ = 8Cε/log(1/ε)`.
* If `L₁(f) > Θ`, then `P₁f` is a Rademacher average with variance bounded below and all
  coefficients small, so by `exists_rademacher_lower_tail` it exceeds `2` with probability at
  least `exp(-log(1/ε)/2) = √ε`.  Wherever `P₁f ≥ 2` the value `f x ∈ [-1,1]` is off by at least
  `1`, so `R(f) ≥ √ε`, and the *penalty* term beats the gain outright: `⟨f, A_ε f⟩ < 0`.

The paper runs this with the Davie–Reeds operator `R_{1-ε}`, where the penalty constant is
`(1-ε)`; passing to the negative probability operator `A_ε` replaces it by
`(1/4 - 3ε/4)`, which only changes constants.

Statements are over `Ω (Fin n)` so that the universal constant of the tail bound can be quantified
once, outside the number of coordinates; see `Probability.exists_rademacher_lower_tail`.
-/

namespace UniqueGames.KhotODonnell

open Boolean.Cube

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Identifying `R(f)` with the squared distance to the level-1 part -/

/-- `R(f)`, defined as the Fourier mass off level 1, equals `‖f - P₁f‖₂²`. -/
lemma rest_eq_avg_sq (f : Ω ι → ℝ) :
    rest f = avg (fun x => (f x - P1 f x) * (f x - P1 f x)) := by
  have h1 : ipV (fun x => f x - P1 f x) (fun x => f x - P1 f x)
      = avg (fun x => (f x - P1 f x) * (f x - P1 f x)) := ipV_real _ _
  have h2 : ipV f f
      = ipV (P1 f) (P1 f) + ipV (fun x => f x - P1 f x) (fun x => f x - P1 f x) :=
    ipV_self_eq_add f
  have h3 : ipV (P1 f) (P1 f) = lvl1 f := by
    rw [ipV_P1_P1, ipV_P1_self]
    exact Finset.sum_congr rfl fun i _ => by
      rw [coeff1_real, Real.norm_eq_abs, sq_abs]
  have h4 : ipV f f = ip f f := ipV_real f f
  have h5 := lvl1_add_rest f
  rw [← h1]
  linarith

/-- Wherever `P₁f` overshoots `2`, a `[-1,1]`-valued `f` pays at least `1`.  Hence the
probability of that event is a lower bound for `R(f)`. -/
lemma tail_le_rest {f : Ω ι → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    avg (fun x => if (2 : ℝ) ≤ P1 f x then (1 : ℝ) else 0) ≤ rest f := by
  rw [rest_eq_avg_sq]
  refine avg_le_avg fun x => ?_
  split_ifs with h
  · have h1 : f x ≤ 1 := (abs_le.mp (hf x)).2
    nlinarith
  · exact mul_self_nonneg _

/-! ## The dichotomy -/

/-- Small level-1 weight bounds the gain directly. -/
lemma koGain_le_mul_of_lvl1_le {eps : ℝ} (heps : 0 ≤ eps) (heps' : eps ≤ 1 / 3)
    {Θ : ℝ} {f : Ω ι → ℝ} (h : lvl1 f ≤ Θ) : koGain eps f ≤ eps * Θ := by
  have hle := koGain_le eps heps f
  have hc : (0 : ℝ) ≤ 1 / 4 - 3 * eps / 4 := by linarith
  have h1 : (0 : ℝ) ≤ (1 / 4 - 3 * eps / 4) * rest f := mul_nonneg hc (rest_nonneg f)
  have h2 : eps * lvl1 f ≤ eps * Θ := mul_le_mul_of_nonneg_left h heps
  linarith

/-- The level-1 weight of a `[-1,1]`-valued function is at most `1`. -/
lemma lvl1_le_one {f : Ω ι → ℝ} (hf : ∀ x, |f x| ≤ 1) : lvl1 f ≤ 1 := by
  have h1 := lvl1_add_rest f
  have h2 := ip_self_le_one hf
  have h3 := rest_nonneg f
  linarith

/-- A large residual makes the penalty term dominate. -/
lemma koGain_le_sub_of_rest_ge {eps : ℝ} (heps : 0 ≤ eps) (heps' : eps ≤ 1 / 3)
    {β : ℝ} {f : Ω ι → ℝ} (hf : ∀ x, |f x| ≤ 1) (h : β ≤ rest f) :
    koGain eps f ≤ eps - (1 / 4 - 3 * eps / 4) * β := by
  have hle := koGain_le eps heps f
  have hlvl := lvl1_le_one hf
  have hc : (0 : ℝ) ≤ 1 / 4 - 3 * eps / 4 := by linarith
  have h1 : (1 / 4 - 3 * eps / 4) * β ≤ (1 / 4 - 3 * eps / 4) * rest f :=
    mul_le_mul_of_nonneg_left h hc
  have h2 : eps * lvl1 f ≤ eps * 1 := mul_le_mul_of_nonneg_left hlvl heps
  linarith

/-! ## `exp(-log(1/ε)/2)` is `√ε` -/

/-- The tail probability produced by the threshold `Θ = 8C/log(1/ε)` is `√ε`, recorded without
mentioning `Real.sqrt`: it is the unique positive `s` with `s² = ε`. -/
lemma exp_neg_log_half_sq {eps : ℝ} (heps : 0 < eps) :
    Real.exp (-Real.log (1 / eps) / 2) ^ 2 = eps := by
  have hlog : Real.log (1 / eps) = -Real.log eps := by
    rw [one_div, Real.log_inv]
  rw [hlog, sq, ← Real.exp_add]
  have : - -Real.log eps / 2 + - -Real.log eps / 2 = Real.log eps := by ring
  rw [this, Real.exp_log heps]

/-- For `ε ≤ 1/100` the tail probability `√ε` dwarfs `ε`. -/
lemma ten_mul_le_of_sq_eq {eps s : ℝ} (hs : 0 < s) (hsq : s ^ 2 = eps) (heps : eps ≤ 1 / 100) :
    10 * eps ≤ s := by
  have hs10 : s ≤ 1 / 10 := by nlinarith
  nlinarith

/-! ## The soundness theorem -/

/-- Soundness of the Long Code test (the bound for functions with small level-1 coefficients in
the discrete-cube theorem of §5 of Khot–O'Donnell, here for `A_ε`).

There is a universal constant `C` such that for `0 < ε ≤ 1/100`, every `f : {±1}ⁿ → [-1,1]` whose
level-1 Fourier coefficients all satisfy `|f̂(i)| ≤ 4/log(1/ε)` — i.e. every `f` far from every
dictator — has

  `⟨f, A_ε f⟩ ≤ C·ε / log(1/ε)`.

Compare `UniqueGames.KhotODonnell.koGain_dictator`: dictators achieve exactly `ε`.  The two
together are the Long Code test of §4, with completeness `ε` and soundness `O(ε/log(1/ε))`.

The proof uses `Probability.exists_rademacher_lower_tail`, the Rademacher lower tail bound of
Ledoux–Talagrand, p. 92. -/
theorem exists_koGain_le_of_fhat_small :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (eps : ℝ), 0 < eps → eps ≤ 1 / 100 →
      ∀ f : Ω (Fin n) → ℝ, (∀ x, |f x| ≤ 1) →
      (∀ i, |fhat f ({i} : Finset (Fin n))| ≤ 4 / Real.log (1 / eps)) →
      koGain eps f ≤ C * eps / Real.log (1 / eps) := by
  obtain ⟨C, hC1, htail⟩ := Probability.exists_rademacher_lower_tail
  have hC0 : (0 : ℝ) < C := by linarith
  refine ⟨8 * C, by linarith, ?_⟩
  intro n eps heps heps' f hf hsmall
  have hepsl : eps ≤ 1 / 3 := by linarith
  -- `L = log(1/ε) > 0`
  have hL0 : 0 < Real.log (1 / eps) := Real.log_pos ((one_lt_div heps).mpr (by linarith))
  set L : ℝ := Real.log (1 / eps) with hLdef
  have hLne : L ≠ 0 := ne_of_gt hL0
  have h2C : (0 : ℝ) < 2 * C := by linarith
  have h2Cne : (2 * C) ≠ 0 := ne_of_gt h2C
  have hgoal : 8 * C * eps / L = eps * (8 * C / L) := by ring
  rw [hgoal]
  by_cases hcase : lvl1 f ≤ 8 * C / L
  · exact koGain_le_mul_of_lvl1_le (le_of_lt heps) hepsl hcase
  -- the tail case: the gain is in fact negative
  replace hcase : 8 * C / L < lvl1 f := not_le.mp hcase
  -- clear the denominator once: `8C < L₁(f)·L`
  have h8 : 8 * C < lvl1 f * L := by
    have h1 : 8 * C / L * L < lvl1 f * L := mul_lt_mul_of_pos_right hcase hL0
    rwa [div_mul_cancel₀ _ hLne] at h1
  have hlvlpos : 0 < lvl1 f := lt_trans (by positivity) hcase
  have hlvlle : lvl1 f ≤ 1 := lvl1_le_one hf
  have hσpos : 0 < Real.sqrt (lvl1 f) := Real.sqrt_pos.mpr hlvlpos
  have hσsq : Real.sqrt (lvl1 f) ^ 2 = lvl1 f := Real.sq_sqrt (le_of_lt hlvlpos)
  set σ : ℝ := Real.sqrt (lvl1 f) with hσdef
  have hσle : σ ≤ 2 := by nlinarith
  have hσ2pos : (0 : ℝ) < σ ^ 2 := by positivity
  -- the coefficient hypothesis of the tail bound
  have hcoeff : ∀ i, |fhat f ({i} : Finset (Fin n))| ≤ σ ^ 2 / (2 * C) := by
    intro i
    refine le_trans (hsmall i) ?_
    have hdiff : σ ^ 2 / (2 * C) - 4 / L = (σ ^ 2 * L - 8 * C) / ((2 * C) * L) := by
      field_simp; ring
    have hnum : 0 ≤ σ ^ 2 * L - 8 * C := by rw [hσsq]; nlinarith
    have hnn : 0 ≤ σ ^ 2 / (2 * C) - 4 / L := by
      rw [hdiff]; exact div_nonneg hnum (by positivity)
    linarith
  have hvar : ∑ i, fhat f ({i} : Finset (Fin n)) ^ 2 = σ ^ 2 := by
    rw [hσsq]; rfl
  have htail' := htail n (fun i => fhat f ({i} : Finset (Fin n))) σ hσpos hσle hvar hcoeff
  -- rewrite the Rademacher average as `P₁f`
  have hP1 : (fun x : Ω (Fin n) =>
        if (2 : ℝ) ≤ ∑ i, fhat f ({i} : Finset (Fin n)) * sgn (x i) then (1 : ℝ) else 0)
      = (fun x : Ω (Fin n) => if (2 : ℝ) ≤ P1 f x then (1 : ℝ) else 0) := by
    funext x; rw [P1_real]
  rw [hP1] at htail'
  have hrest : Real.exp (-(4 * C) / σ ^ 2) ≤ rest f := le_trans htail' (tail_le_rest hf)
  -- `exp(-(4C)/σ²) ≥ exp(-L/2) = √ε`
  have hb : 4 * C / σ ^ 2 ≤ L / 2 := by
    have hdiff : L / 2 - 4 * C / σ ^ 2 = (L * σ ^ 2 - 8 * C) / (2 * σ ^ 2) := by
      field_simp; ring
    have hnum : 0 ≤ L * σ ^ 2 - 8 * C := by rw [hσsq]; nlinarith
    have hnn : 0 ≤ L / 2 - 4 * C / σ ^ 2 := by
      rw [hdiff]; exact div_nonneg hnum (by positivity)
    linarith
  have hexp : Real.exp (-L / 2) ≤ Real.exp (-(4 * C) / σ ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    simp only [neg_div]
    linarith
  have hspos : 0 < Real.exp (-L / 2) := Real.exp_pos _
  have hssq : Real.exp (-L / 2) ^ 2 = eps := by rw [hLdef]; exact exp_neg_log_half_sq heps
  have hs10 : 10 * eps ≤ Real.exp (-L / 2) := ten_mul_le_of_sq_eq hspos hssq heps'
  have hrest' : Real.exp (-L / 2) ≤ rest f := le_trans hexp hrest
  have hkey := koGain_le_sub_of_rest_ge (le_of_lt heps) hepsl hf hrest'
  have hpos : 0 ≤ eps * (8 * C / L) := by positivity
  have hc : (0 : ℝ) ≤ 1 / 4 - 3 * eps / 4 := by linarith
  have hprod : (1 / 4 - 3 * eps / 4) * (10 * eps)
      ≤ (1 / 4 - 3 * eps / 4) * Real.exp (-L / 2) := mul_le_mul_of_nonneg_left hs10 hc
  nlinarith

end

end UniqueGames.KhotODonnell
