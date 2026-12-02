import Games.MoshkovitzSSE.NoisyCube.SSE
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# No small set of the `(1−δ)`-noisy hypercube has relative boundary `O(δ)`

Supporting analysis for `Games.MoshkovitzSSE.CutoffObstruction`, in the formalization of the
withdrawn paper Moshkovitz, *Strong Parallel Repetition for Unique Games on Small Set Expanders*
(arXiv:2103.08743); see entry E14 of `Games/MoshkovitzSSE/ERRATA.md`.

`Games.MoshkovitzSSE.NoisyCube.stab_le_meas_rpow` (module `Games.MoshkovitzSSE.NoisyCube.SSE`)
proves the small-set expansion bound `Stab_{1−δ}(A) ≤ μ(A)^{1+δ/4}`.  This file turns it into the
statement the withdrawn paper's take-it-or-leave-it *completeness* lemma would need to contradict:

`Pr[1_A(X) ≠ 1_A(Y)] = 2·(μ(A) − Stab_{1−δ}(A)) ≥ 2·μ(A)·(1 − μ(A)^{δ/4})`,

so that whenever `μ(A)^{δ/4} ≤ δ` (e.g. `μ(A) ≤ 2^{−0.9 l}` with the manuscript's own
`l = ⌈10·log₂(1/δ)/δ⌉`) the relative boundary is `≥ 2(1−δ)·μ(A)`, not `O(δ)·μ(A)`.

The published claim is `Pr[1_A(X) ≠ 1_A(Y)] ≤ C·δ·μ(A)` for an absolute constant `C`.
`published_bound_forces_large_constant` says that any `C` for which that holds must satisfy
`C ≥ 2(1−δ)/δ`, which blows up as `δ → 0`; i.e. no absolute constant works.
`paper_parameters_refute_published_bound` is the same statement with the manuscript's own
parameters substituted, and `exists_small_set_of_card` and `exists_small_set_paper_parameters`
show that the hypotheses are satisfiable, so neither statement is vacuous.

## Scope of the claim

This file proves a statement about the noisy hypercube itself (the label graph of the
take-it-or-leave-it construction): its `(1−δ)`-noise edge measure gives every small set relative
boundary `≈ 2`.

Whether the paper's *game-level* disagreement event coincides with this quantity is settled in
`Games.MoshkovitzSSE.GameCubeBridge` (`game_expectation_eq_pairExp`, `disagreement_labelPullback`,
`ballTaken_eq_labelPullback`), which transports these statements to the `disagreement` and
`takenMeasure` of `Games.MoshkovitzSSE.TakeItOrLeaveIt`. The game-level conclusion is
`Games.MoshkovitzSSE.manuscript_strategy_completeness_false` (module
`Games.MoshkovitzSSE.BallVolume`): the published bound is false for every label-pullback strategy
of small measure, in particular for the one the manuscript exhibits. Entry E14 of
`Games/MoshkovitzSSE/ERRATA.md` explains what that does and does not settle about the lemma's
existential quantifier.

## The pair expectation is an expectation over correlated pairs

`Boolean.Cube.Tρ ρ` is by definition the composition over coordinates of the two-point averages
`(T_{ρ,i} f)(x) = ((1+ρ)/2)·f(x) + ((1−ρ)/2)·f(x ⊕ eᵢ)`.  Hence
`pairExp ρ F = 𝔼_x[(T_ρ (F x))(x)]` is the expectation of `F(X, Y)` where `X` is uniform and `Y`
is obtained from `X` by flipping each coordinate independently with probability `(1−ρ)/2`.
`pairExp_one` (total mass `1`) and `pairExp_nonneg` (positivity for `|ρ| ≤ 1`) together say that
`pairExp ρ` is integration against a probability distribution on pairs.
-/

namespace Games.MoshkovitzSSE.NoisyCube

open Boolean.Cube
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Elementary algebra of the noise operator

`Boolean.Fourier.NoiseDiagonalization` provides `Tρ_const_mul` and `Tρ_sum`; additivity for two
summands and the action on constants are derived here directly from the `foldl` definition.
-/

omit [Fintype ι] in
/-- The one-coordinate noise operator is additive. -/
lemma Tρ_coord_add (ρ : ℝ) (i : ι) (f g : Ω ι → ℝ) :
    Tρ_coord ρ i (fun x => f x + g x) = fun x => Tρ_coord ρ i f x + Tρ_coord ρ i g x := by
  funext x; unfold Tρ_coord; ring

omit [Fintype ι] in
/-- Additivity propagates through the fold over coordinates. -/
lemma foldl_Tρ_coord_add (ρ : ℝ) (L : List ι) (f g : Ω ι → ℝ) :
    L.foldl (fun h i => Tρ_coord ρ i h) (fun x => f x + g x)
      = fun x => L.foldl (fun h i => Tρ_coord ρ i h) f x
                 + L.foldl (fun h i => Tρ_coord ρ i h) g x := by
  induction L generalizing f g with
  | nil => rfl
  | cons i L ih =>
      simp only [List.foldl]
      rw [Tρ_coord_add, ih]

/-- **`T_ρ` is additive.** -/
lemma Tρ_add (ρ : ℝ) (f g : Ω ι → ℝ) :
    Tρ ρ (fun x => f x + g x) = fun x => Tρ ρ f x + Tρ ρ g x := by
  unfold Tρ
  exact foldl_Tρ_coord_add ρ Finset.univ.toList f g

omit [Fintype ι] in
/-- The one-coordinate noise operator fixes constants. -/
lemma Tρ_coord_const (ρ : ℝ) (i : ι) (c : ℝ) :
    Tρ_coord ρ i (fun _ : Ω ι => c) = fun _ => c := by
  funext x; unfold Tρ_coord; ring

omit [Fintype ι] in
lemma foldl_Tρ_coord_const (ρ : ℝ) (L : List ι) (c : ℝ) :
    L.foldl (fun h i => Tρ_coord ρ i h) (fun _ : Ω ι => c) = fun _ => c := by
  induction L with
  | nil => rfl
  | cons i L ih =>
      simp only [List.foldl]
      rw [Tρ_coord_const]
      exact ih

/-- **`T_ρ` fixes constants** (it is a Markov operator). -/
lemma Tρ_const (ρ : ℝ) (c : ℝ) : Tρ ρ (fun _ : Ω ι => c) = fun _ => c := by
  unfold Tρ
  exact foldl_Tρ_coord_const ρ Finset.univ.toList c

/-- **`T_ρ` preserves the mean.**  Immediate from `f̂(T_ρ f)(∅) = ρ^0 · f̂(f)(∅)`. -/
lemma avg_Tρ (ρ : ℝ) (f : Ω ι → ℝ) : avg (Tρ ρ f) = avg f := by
  have h := fhat_Tρ (ι := ι) ρ f (∅ : Finset ι)
  rw [fhat_empty, fhat_empty] at h
  simpa using h

/-! ## The correlated-pair expectation -/

/-- Expectation over a `ρ`-correlated pair `(X, Y)`: `X` is uniform on the cube and `Y` is
obtained from `X` by flipping each coordinate independently with probability `(1−ρ)/2`.

Since `Boolean.Cube.Tρ ρ` *is* (by definition) the coordinatewise two-point average, this is
literally `𝔼[F(X,Y)]`; `pairExp_one` and `pairExp_nonneg` certify that it is integration against a
probability distribution. -/
def pairExp (ρ : ℝ) (F : Ω ι → Ω ι → ℝ) : ℝ := avg (fun x => Tρ ρ (F x) x)

/-- Total mass `1`. -/
@[simp] lemma pairExp_one (ρ : ℝ) : pairExp (ι := ι) ρ (fun _ _ => 1) = 1 := by
  unfold pairExp
  rw [show (fun x : Ω ι => Tρ ρ (fun _ : Ω ι => (1 : ℝ)) x)
        = (fun _ : Ω ι => (1 : ℝ)) by rw [Tρ_const]]
  unfold avg
  have hcard : (0 : ℝ) < (Fintype.card (Ω ι) : ℝ) := card_pos_real (ι := ι)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

/-- Positivity. -/
lemma pairExp_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1) {F : Ω ι → Ω ι → ℝ} (hF : ∀ x y, 0 ≤ F x y) :
    0 ≤ pairExp (ι := ι) ρ F := by
  unfold pairExp
  have hpt : ∀ x : Ω ι, 0 ≤ Tρ ρ (F x) x := fun x =>
    Tρ_nonneg ρ hρ (fun y => hF x y) x
  unfold avg
  have : 0 ≤ ∑ x : Ω ι, Tρ ρ (F x) x := Finset.sum_nonneg fun x _ => hpt x
  have hcard : (0 : ℝ) < (Fintype.card (Ω ι) : ℝ) := card_pos_real (ι := ι)
  positivity

/-! ## The relative boundary of a set -/

/-- `Pr[1_A(X) ≠ 1_A(Y)]` for the `ρ`-correlated pair — the (unnormalized) *relative boundary*
of `A` in the `ρ`-noisy hypercube.  Since `1_A` is `0/1`-valued, `(1_A(x) − 1_A(y))²` is the
indicator of disagreement. -/
def disagree (ρ : ℝ) (A : Finset (Ω ι)) : ℝ :=
  pairExp ρ (fun x y => (ind A x - ind A y) ^ 2)

omit [DecidableEq ι] in
/-- Pointwise expansion of the disagreement indicator, using `1_A² = 1_A`. -/
lemma disagree_integrand (A : Finset (Ω ι)) (x y : Ω ι) :
    (ind A x - ind A y) ^ 2 = ind A x * 1 + (1 - 2 * ind A x) * ind A y := by
  have hx : ind A x * ind A x = ind A x := ind_sq A x
  have hy : ind A y * ind A y = ind A y := ind_sq A y
  nlinarith [hx, hy]

/-- **The relative boundary in terms of noise stability**:
`Pr[1_A(X) ≠ 1_A(Y)] = 2μ(A) − 2Stab_ρ(A)`. -/
theorem disagree_eq (ρ : ℝ) (A : Finset (Ω ι)) :
    disagree ρ A = 2 * meas (ι := ι) A - 2 * stab ρ A := by
  unfold disagree pairExp
  have hint : ∀ x : Ω ι,
      Tρ ρ (fun y => (ind A x - ind A y) ^ 2) x
        = ind A x + (1 - 2 * ind A x) * Tρ ρ (ind A) x := by
    intro x
    have hfun : (fun y => (ind A x - ind A y) ^ 2)
        = (fun y => ind A x * (1 : ℝ) + (1 - 2 * ind A x) * ind A y) := by
      funext y; exact disagree_integrand A x y
    rw [hfun]
    rw [show (fun y : Ω ι => ind A x * (1 : ℝ) + (1 - 2 * ind A x) * ind A y)
          = (fun y : Ω ι => (fun _ : Ω ι => ind A x * (1 : ℝ)) y
              + (fun y : Ω ι => (1 - 2 * ind A x) * ind A y) y) from rfl]
    rw [Tρ_add, Tρ_const, Tρ_const_mul]
    simp
  rw [show (fun x : Ω ι => Tρ ρ (fun y => (ind A x - ind A y) ^ 2) x)
        = (fun x : Ω ι => ind A x + (1 - 2 * ind A x) * Tρ ρ (ind A) x) by
      funext x; exact hint x]
  -- rewrite the integrand as `1·(1_A) + (T_ρ 1_A) + (−2)·(1_A · T_ρ 1_A)`
  have hsplit : (fun x : Ω ι => ind A x + (1 - 2 * ind A x) * Tρ ρ (ind A) x)
      = (fun x : Ω ι => ind A x
          + ((-2 : ℝ) * (ind A x * Tρ ρ (ind A) x) + Tρ ρ (ind A) x)) := by
    funext x; ring
  rw [hsplit]
  rw [show (fun x : Ω ι => ind A x
          + ((-2 : ℝ) * (ind A x * Tρ ρ (ind A) x) + Tρ ρ (ind A) x))
        = (fun x : Ω ι => (1 : ℝ) * ind A x
          + ((-2 : ℝ) * (ind A x * Tρ ρ (ind A) x) + Tρ ρ (ind A) x)) by
      funext x; ring]
  rw [avg_linear, avg_linear, avg_Tρ]
  unfold meas stab
  ring

/-! ## The quantitative consequence -/

/-- **A small set has relative boundary close to `2`.**

`Pr[1_A(X) ≠ 1_A(Y)] ≥ 2·μ(A)·(1 − δ)` whenever `μ(A)^{δ/4} ≤ δ`, i.e. whenever
`μ(A) ≤ δ^{4/δ}` — in particular whenever `μ(A) ≤ 2^{−l}` with `l = Θ(log(1/δ)/δ)`.

The published take-it-or-leave-it completeness claim asserts the *opposite*,
`Pr[1_A(X) ≠ 1_A(Y)] = O(δ·μ(A))`. -/
theorem disagree_ge_of_small {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (A : Finset (Ω ι))
    (hsmall : (meas (ι := ι) A) ^ (δ / 4) ≤ δ) :
    2 * meas (ι := ι) A * (1 - δ) ≤ disagree (1 - δ) A := by
  have hμ0 : 0 ≤ meas (ι := ι) A := meas_nonneg A
  have hstab := stab_le_meas_rpow (ι := ι) h0 h1 A
  have hne : (1 : ℝ) + δ / 4 ≠ 0 := by linarith
  have hsplit : (meas (ι := ι) A) ^ (1 + δ / 4)
      = meas (ι := ι) A * (meas (ι := ι) A) ^ (δ / 4) := by
    rw [Real.rpow_add' hμ0 hne, Real.rpow_one]
  rw [hsplit] at hstab
  have hprod : meas (ι := ι) A * (meas (ι := ι) A) ^ (δ / 4) ≤ meas (ι := ι) A * δ :=
    mul_le_mul_of_nonneg_left hsmall hμ0
  rw [disagree_eq]
  linarith

/-- **No absolute constant can make the published bound true.**

If the completeness claim `Pr[1_A(X) ≠ 1_A(Y)] ≤ C·δ·μ(A)` holds for a set `A` of positive
measure with `μ(A)^{δ/4} ≤ δ`, where `0 < δ < 1`, then `C ≥ 2(1 − δ)/δ`.  As `δ → 0` this forces
`C → ∞`, so no absolute constant `C` works: the published `O(γδ)` bound is false at the paper's
parameters.

`exists_small_set_of_card` shows that the hypotheses are satisfiable. -/
theorem published_bound_forces_large_constant {δ C : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (A : Finset (Ω ι)) (hpos : 0 < meas (ι := ι) A)
    (hsmall : (meas (ι := ι) A) ^ (δ / 4) ≤ δ)
    (hpub : disagree (1 - δ) A ≤ C * δ * meas (ι := ι) A) :
    2 * (1 - δ) ≤ C * δ := by
  have hlow := disagree_ge_of_small (ι := ι) (le_of_lt h0) h1 A hsmall
  have hchain : 2 * meas (ι := ι) A * (1 - δ) ≤ C * δ * meas (ι := ι) A := le_trans hlow hpub
  have h : (2 * (1 - δ)) * meas (ι := ι) A ≤ (C * δ) * meas (ι := ι) A := by nlinarith
  exact le_of_mul_le_mul_right (by linarith [h]) hpos

/-! ## Non-vacuity: sets that small really exist -/

lemma meas_singleton (x : Ω ι) :
    meas ({x} : Finset (Ω ι)) = 1 / (Fintype.card (Ω ι) : ℝ) := by
  classical
  unfold meas avg ind
  have : (∑ y : Ω ι, if y ∈ ({x} : Finset (Ω ι)) then (1 : ℝ) else 0) = 1 := by
    simp
  rw [this, mul_one]

lemma card_cube_eq : (Fintype.card (Ω ι) : ℝ) = 2 ^ (Fintype.card ι) := by
  have h : Fintype.card (Ω ι) = 2 ^ (Fintype.card ι) := by
    simp only [Fintype.card_fun, Fintype.card_bool]
  rw [h]
  push_cast
  ring

/-- **The hypotheses of `published_bound_forces_large_constant` are satisfiable.**

If the cube has `l = |ι|` coordinates with `4·ln(1/δ) ≤ δ·l·ln 2` — i.e. `l ≥ Θ(log(1/δ)/δ)`,
exactly the paper's regime — then a singleton has positive measure `2^{−l}` and satisfies
`μ^{δ/4} ≤ δ`. -/
theorem exists_small_set_of_card {δ : ℝ} (h0 : 0 < δ)
    (hl : 4 * Real.log (1 / δ) ≤ δ * (Fintype.card ι : ℝ) * Real.log 2) :
    ∃ A : Finset (Ω ι), 0 < meas (ι := ι) A ∧ (meas (ι := ι) A) ^ (δ / 4) ≤ δ := by
  classical
  obtain ⟨x⟩ : Nonempty (Ω ι) := inferInstance
  refine ⟨{x}, ?_, ?_⟩
  · rw [meas_singleton]
    have : (0 : ℝ) < (Fintype.card (Ω ι) : ℝ) := card_pos_real (ι := ι)
    positivity
  · rw [meas_singleton]
    have hN : (0 : ℝ) < (Fintype.card (Ω ι) : ℝ) := card_pos_real (ι := ι)
    have hinv : (0 : ℝ) < 1 / (Fintype.card (Ω ι) : ℝ) := by positivity
    -- take logs
    have hlogN : Real.log (Fintype.card (Ω ι) : ℝ) = (Fintype.card ι : ℝ) * Real.log 2 := by
      rw [card_cube_eq, Real.log_pow]
    have hlogInv : Real.log (1 / (Fintype.card (Ω ι) : ℝ))
        = -((Fintype.card ι : ℝ) * Real.log 2) := by
      rw [one_div, Real.log_inv, hlogN]
    have hkey : Real.log (1 / (Fintype.card (Ω ι) : ℝ)) * (δ / 4) ≤ Real.log δ := by
      rw [hlogInv]
      have hd : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
      rw [hd] at hl
      nlinarith [hl]
    calc (1 / (Fintype.card (Ω ι) : ℝ)) ^ (δ / 4)
        = Real.exp (Real.log (1 / (Fintype.card (Ω ι) : ℝ)) * (δ / 4)) :=
          Real.rpow_def_of_pos hinv _
      _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hkey
      _ = δ := Real.exp_log h0

/-! ## Instantiation at the withdrawn paper's own parameters

The manuscript (§"take-it-or-leave-it", Lemma "Completeness") sets

`l = ⌈10·log₂(1/δ)/δ⌉`,  `γ ≤ 2^{H(0.01)·l}/2^l = 2^{−(1−H(0.01))·l} ≤ 2^{−0.9·l}`,

`H(0.01) ≈ 0.0808`, and claims `Pr[one prover takes, the other does not] = O(γ·δ)`.

The Hamming-ball volume estimate `γ ≤ 2^{−0.9 l}` enters below as an explicit hypothesis on `A`.
It is proved for the balls the construction uses by `Games.MoshkovitzSSE.meas_hammingBall_le`
(module `Games.MoshkovitzSSE.BallVolume`), and `Games.MoshkovitzSSE.cube_ball_refute_published_bound`
is `paper_parameters_refute_published_bound` with that hypothesis discharged. -/

/-- At the paper's parameters `l ≥ 10·log₂(1/δ)/δ` and `μ(A) ≤ 2^{−0.9 l}`, the small-set
hypothesis `μ(A)^{δ/4} ≤ δ` of `disagree_ge_of_small` holds.

Indeed `μ(A)^{δ/4} ≤ 2^{−(9/40)·l·δ} ≤ 2^{−(9/4)·log₂(1/δ)} ≤ δ`. -/
theorem meas_rpow_le_of_paper_parameters {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (l : ℝ) (hl : 10 * Real.logb 2 (1 / δ) / δ ≤ l)
    (A : Finset (Ω ι)) (hA : meas (ι := ι) A ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) :
    (meas (ι := ι) A) ^ (δ / 4) ≤ δ := by
  have hμ0 : 0 ≤ meas (ι := ι) A := meas_nonneg A
  set L : ℝ := Real.logb 2 (1 / δ) with hL
  have hLpos : 0 < L := by
    rw [hL]
    refine Real.logb_pos (by norm_num) ?_
    rw [lt_div_iff₀ h0]; linarith
  have hlδ : 10 * L ≤ l * δ := by
    rw [div_le_iff₀ h0] at hl
    linarith
  have hlogδ : Real.logb 2 δ = -L := by
    rw [hL, one_div, Real.logb_inv, neg_neg]
  -- monotone in the base
  have step1 : (meas (ι := ι) A) ^ (δ / 4)
      ≤ ((2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) ^ (δ / 4) :=
    Real.rpow_le_rpow hμ0 hA (by positivity)
  have step2 : ((2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) ^ (δ / 4)
      = (2 : ℝ) ^ ((-(9 / 10 : ℝ) * l) * (δ / 4)) :=
    (Real.rpow_mul (by norm_num) _ _).symm
  have hexp : (-(9 / 10 : ℝ) * l) * (δ / 4) ≤ Real.logb 2 δ := by
    rw [hlogδ]
    nlinarith [hlδ, hLpos]
  have step3 : (2 : ℝ) ^ ((-(9 / 10 : ℝ) * l) * (δ / 4)) ≤ (2 : ℝ) ^ (Real.logb 2 δ) :=
    (Real.rpow_le_rpow_left_iff (by norm_num)).mpr hexp
  have step4 : (2 : ℝ) ^ (Real.logb 2 δ) = δ :=
    Real.rpow_logb (by norm_num) (by norm_num) h0
  calc (meas (ι := ι) A) ^ (δ / 4)
      ≤ ((2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) ^ (δ / 4) := step1
    _ = (2 : ℝ) ^ ((-(9 / 10 : ℝ) * l) * (δ / 4)) := step2
    _ ≤ (2 : ℝ) ^ (Real.logb 2 δ) := step3
    _ = δ := step4

/-- **The published completeness bound fails at the withdrawn paper's own parameters.**

Let `0 < δ < 1`, let `l ≥ 10·log₂(1/δ)/δ` (the manuscript's choice), and let `A` be any set of
labelings with `0 < μ(A) ≤ 2^{−0.9 l}` (the manuscript's `γ`).  If the claimed completeness bound
`Pr[1_A(X) ≠ 1_A(Y)] ≤ C·δ·μ(A)` holds for the `(1−δ)`-noisy label graph, then

`C ≥ 2(1 − δ)/δ`,

which diverges as `δ → 0`.  So no absolute constant `C` makes the published bound true: the
disagreement probability is in fact `≥ 2(1−δ)·μ(A)`, i.e. essentially every correlated pair with
one endpoint in `A` has its other endpoint outside `A`.

This is a statement about the label graph of the take-it-or-leave-it construction (the
`(1−δ)`-noisy hypercube on `l` bits) together with the manuscript's own bound on `γ`. Its
transport to the game is `Games.MoshkovitzSSE.manuscript_strategy_completeness_false`. -/
theorem paper_parameters_refute_published_bound {δ C : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (l : ℝ) (hl : 10 * Real.logb 2 (1 / δ) / δ ≤ l)
    (A : Finset (Ω ι)) (hpos : 0 < meas (ι := ι) A)
    (hA : meas (ι := ι) A ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ) * l))
    (hpub : disagree (1 - δ) A ≤ C * δ * meas (ι := ι) A) :
    2 * (1 - δ) ≤ C * δ :=
  published_bound_forces_large_constant h0 h1 A hpos
    (meas_rpow_le_of_paper_parameters h0 h1 l hl A hA) hpub

/-! ### Which logarithm does the manuscript's `l` use?

The manuscript writes `l = ⌈10·log(1/δ)/δ⌉` without fixing the base.  The hypothesis of
`meas_rpow_le_of_paper_parameters` uses `log₂`; since `log₂ x = ln x / ln 2` and `ln 2 < 1`,
that demands a *larger* `l` than a natural-log reading would, i.e. it is the stronger
hypothesis and hence the weaker theorem.

Both readings suffice, and this section proves it.  The proof needs only

`log₂(1/δ) ≤ (9/40)·l·δ`,  i.e.  `l ≥ (40/9)·log₂(1/δ)/δ ≈ 4.45·log₂(1/δ)/δ`,

isolated as `meas_rpow_le_of_exponent`.  The `log₂` reading gives `l ≥ 10·log₂(1/δ)/δ` and the
`ln` reading gives `l ≥ 10·ln(1/δ)/δ = 10·ln 2·log₂(1/δ)/δ ≈ 6.93·log₂(1/δ)/δ`; both exceed
`4.45·log₂(1/δ)/δ`.  `meas_rpow_le_of_paper_parameters_ln` is the natural-log reading. -/

/-- The exact requirement on `l` behind `meas_rpow_le_of_paper_parameters`: it is enough that
`log₂(1/δ) ≤ (9/40)·l·δ`.  Both readings of the manuscript's `l` imply this — see
`meas_rpow_le_of_paper_parameters` (`log₂`) and `meas_rpow_le_of_paper_parameters_ln` (`ln`). -/
theorem meas_rpow_le_of_exponent {δ : ℝ} (h0 : 0 < δ)
    (l : ℝ) (hl : Real.logb 2 (1 / δ) ≤ 9 / 40 * (l * δ))
    (A : Finset (Ω ι)) (hA : meas (ι := ι) A ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) :
    (meas (ι := ι) A) ^ (δ / 4) ≤ δ := by
  have hμ0 : 0 ≤ meas (ι := ι) A := meas_nonneg A
  have hlogδ : Real.logb 2 δ = -Real.logb 2 (1 / δ) := by
    rw [one_div, Real.logb_inv, neg_neg]
  have step1 : (meas (ι := ι) A) ^ (δ / 4)
      ≤ ((2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) ^ (δ / 4) :=
    Real.rpow_le_rpow hμ0 hA (by positivity)
  have step2 : ((2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) ^ (δ / 4)
      = (2 : ℝ) ^ ((-(9 / 10 : ℝ) * l) * (δ / 4)) :=
    (Real.rpow_mul (by norm_num) _ _).symm
  have hexp : (-(9 / 10 : ℝ) * l) * (δ / 4) ≤ Real.logb 2 δ := by
    rw [hlogδ]
    linarith [hl]
  have step3 : (2 : ℝ) ^ ((-(9 / 10 : ℝ) * l) * (δ / 4)) ≤ (2 : ℝ) ^ (Real.logb 2 δ) :=
    (Real.rpow_le_rpow_left_iff (by norm_num)).mpr hexp
  have step4 : (2 : ℝ) ^ (Real.logb 2 δ) = δ :=
    Real.rpow_logb (by norm_num) (by norm_num) h0
  calc (meas (ι := ι) A) ^ (δ / 4)
      ≤ ((2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) ^ (δ / 4) := step1
    _ = (2 : ℝ) ^ ((-(9 / 10 : ℝ) * l) * (δ / 4)) := step2
    _ ≤ (2 : ℝ) ^ (Real.logb 2 δ) := step3
    _ = δ := step4

/-- `ln 2 ≥ 1/2`, from `log x ≤ x − 1` at `x = 1/2`.  (Enough for the reading comparison below;
the true value is `0.693…`.) -/
lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h : Real.log (1 / 2) ≤ 1 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

/-- The arithmetic behind the natural-log reading: `log₂(1/δ) ≤ (9/40)·l·δ` follows from
`l ≥ 10·ln(1/δ)/δ`, because `(9/4)·ln 2 > 1`. -/
lemma logb_le_of_ln_paper_parameters {δ l : ℝ}
    (hu : 0 < Real.log (1 / δ)) (hl : 10 * Real.log (1 / δ) ≤ l * δ) :
    Real.logb 2 (1 / δ) ≤ 9 / 40 * (l * δ) := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := half_le_log_two
  have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith
  rw [Real.logb, div_le_iff₀ hlog2pos]
  nlinarith [hu, hl, hlog2]

/-- **The natural-log reading of the manuscript's `l`.**  Same conclusion as
`meas_rpow_le_of_paper_parameters` from the *weaker* hypothesis `l ≥ 10·ln(1/δ)/δ`, so the
conclusion does not depend on which logarithm the manuscript intended. -/
theorem meas_rpow_le_of_paper_parameters_ln {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (l : ℝ) (hl : 10 * Real.log (1 / δ) / δ ≤ l)
    (A : Finset (Ω ι)) (hA : meas (ι := ι) A ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) :
    (meas (ι := ι) A) ^ (δ / 4) ≤ δ := by
  have hu : 0 < Real.log (1 / δ) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ h0]; linarith
  have hl' : 10 * Real.log (1 / δ) ≤ l * δ := by
    rw [div_le_iff₀ h0] at hl
    linarith
  exact meas_rpow_le_of_exponent h0 l (logb_le_of_ln_paper_parameters hu hl') A hA

/-- **The published completeness bound fails at the manuscript's parameters, natural-log
reading.**  Identical to `paper_parameters_refute_published_bound` except that `l` is only
required to exceed `10·ln(1/δ)/δ`. -/
theorem paper_parameters_refute_published_bound_ln {δ C : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (l : ℝ) (hl : 10 * Real.log (1 / δ) / δ ≤ l)
    (A : Finset (Ω ι)) (hpos : 0 < meas (ι := ι) A)
    (hA : meas (ι := ι) A ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ) * l))
    (hpub : disagree (1 - δ) A ≤ C * δ * meas (ι := ι) A) :
    2 * (1 - δ) ≤ C * δ :=
  published_bound_forces_large_constant h0 h1 A hpos
    (meas_rpow_le_of_paper_parameters_ln h0 h1 l hl A hA) hpub

/-! ### Tying `l` to the dimension of the cube

In the manuscript `l` is the number of coordinates of the take-it-or-leave-it verifier, hence
the dimension of the label cube.  In the theorems above `l : ℝ` is a free variable, related to the
ambient cube only through `meas A ≤ 2^{−0.9 l}` (which, with `0 < meas A`, forces
`|ι| ≥ 0.9 l`).  The statements below fix `l = |ι|`, which is the manuscript's setting, and
show that their hypotheses are satisfiable. -/

lemma meas_singleton_eq_rpow (x : Ω ι) :
    meas ({x} : Finset (Ω ι)) = (2 : ℝ) ^ (-(Fintype.card ι : ℝ)) := by
  rw [meas_singleton, card_cube_eq]
  rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast (2 : ℝ) (Fintype.card ι)]
  rw [one_div]

/-- **Non-vacuity of `paper_parameters_refute_published_bound` at `l = |ι|`.**

A singleton has measure `2^{−|ι|} ≤ 2^{−0.9·|ι|}`, so the hypotheses `0 < meas A` and
`meas A ≤ 2^{−0.9 l}` of the headline theorem are simultaneously satisfiable when the cube
dimension is the manuscript's `l`. -/
theorem exists_small_set_paper_parameters :
    ∃ A : Finset (Ω ι), 0 < meas (ι := ι) A ∧
      meas (ι := ι) A ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ) * (Fintype.card ι : ℝ)) := by
  classical
  obtain ⟨x⟩ : Nonempty (Ω ι) := inferInstance
  refine ⟨{x}, ?_, ?_⟩
  · rw [meas_singleton]
    have : (0 : ℝ) < (Fintype.card (Ω ι) : ℝ) := card_pos_real (ι := ι)
    positivity
  · rw [meas_singleton_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := by positivity
    linarith

/-- **The published completeness bound fails at the manuscript's own parameters, with `l` tied to
the dimension of the label cube.**

This is `paper_parameters_refute_published_bound` with `l = |ι|`, which is what `l` denotes in the
manuscript: the number of coordinates of the take-it-or-leave-it verifier.  Its hypotheses are
satisfiable: `exists_small_set_paper_parameters` supplies `0 < meas A ≤ 2^{−0.9 l}`, and `hl`
holds for every `δ` that is not too small relative to the dimension.

This is a statement about the `(1−δ)`-noisy hypercube, the label graph of the construction.  Its
transport to the take-it-or-leave-it *game* is in `Games.MoshkovitzSSE.GameCubeBridge`, and the
game-level conclusion is `Games.MoshkovitzSSE.manuscript_strategy_completeness_false`. -/
theorem dim_paper_parameters_refute_published_bound {δ C : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (hl : 10 * Real.logb 2 (1 / δ) / δ ≤ (Fintype.card ι : ℝ))
    (A : Finset (Ω ι)) (hpos : 0 < meas (ι := ι) A)
    (hA : meas (ι := ι) A ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ) * (Fintype.card ι : ℝ)))
    (hpub : disagree (1 - δ) A ≤ C * δ * meas (ι := ι) A) :
    2 * (1 - δ) ≤ C * δ :=
  paper_parameters_refute_published_bound h0 h1 (Fintype.card ι : ℝ) hl A hpos hA hpub

end

end Games.MoshkovitzSSE.NoisyCube
