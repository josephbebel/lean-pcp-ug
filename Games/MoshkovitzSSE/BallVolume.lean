import Games.MoshkovitzSSE.GameCubeBridge
import Games.MoshkovitzSSE.RandomCutoff

/-!
# The volume of a Hamming ball, and the take-it-or-leave-it refutations it completes

Part of the formalization of Moshkovitz, *Strong Parallel Repetition for Unique Games on Small
Set Expanders* (arXiv:2103.08743 / ECCC TR21-042), a paper that has been withdrawn. The
refutation proved here is entry E14 of the component's `Games/MoshkovitzSSE/ERRATA.md`.

The manuscript's take-it-or-leave-it strategy takes iff the received tuple lies within Hamming
distance `αl` of a fixed labeling, with `α ≤ 0.01`, and uses

`γ ≤ 2^{H(0.01)·l}/2^l = 2^{−(1−H(0.01))·l} ≤ 2^{−0.9·l}`,   `H(0.01) ≈ 0.0808`.

This file proves that estimate (`meas_hammingBall_le`) and uses it to remove the ball-volume
hypothesis from the refutations of the manuscript's completeness bound.

## Main results

* `meas_hammingBall_le`: for `100·t ≤ l`, the radius-`t` Hamming ball in `{0,1}^l` has measure at
  most `2^{−0.9 l}`.
* `game_ball_refute_published_bound`, `game_ball_refute_published_bound_of_perfect`: the published
  bound `Pr[one takes, the other does not] ≤ C·δ·Pr[take]` for the ball strategy forces
  `C ≥ 2(1 − δ)/δ` at the manuscript's parameters.
* `manuscript_strategy_completeness_false` (and `_ln`, `_core`): the manuscript's completeness lemma,
  under its own hypothesis `value ≥ 1 − δ`, forces `C ≥ 2(1 − 3δ)/δ` for the strategy it exhibits.
* `game_random_cutoff_refutes_published_bound`, `manuscript_strategy_random_cutoff_completeness_false`:
  the same with the manuscript's shared random cutoff.
* `cube_ball_refute_published_bound`: the statement on the noisy cube.
* `exists_perfect_labeling`: the game hypothesis of the perfect-labeling version is satisfiable.

## The volume argument

The standard binomial-tail/entropy estimate, in a form that needs no binomial coefficients.
For `0 < x ≤ 1`, weighting each cube point by `x^{weight}` and factorizing over coordinates
gives the generating identity

`∑_{z ∈ {0,1}^l} x^{wt z} = (1 + x)^l`   (`sum_pow_wt`),

while every `z` in the ball has `x^{wt z} ≥ x^t`.  Hence `|B(t)|·x^t ≤ (1+x)^l`, i.e.

`μ(B(t)) ≤ (1+x)^l / (x^t·2^l)`.

Taking `100·t ≤ l` and raising to the `100`-th power turns this into the integer-exponent
inequality `μ^{100} ≤ ((1+x)^{100}/(x·2^{100}))^l`, so it suffices to exhibit a rational `x` with

`(1 + x)^{100} ≤ 2^{10}·x`   (`ninetynine_bound`, at `x = 1/99`),

which is a finite arithmetic check.  That gives `μ(B(t))^{100} ≤ 2^{−90 l}`, i.e.
`μ(B(t)) ≤ 2^{−0.9 l}`, which is the manuscript's own bound (the entropy bound
`2^{−(1−H(0.01))l}` is slightly stronger, `1 − H(0.01) ≈ 0.919`; `0.9` is all that is used).
-/

namespace Games.MoshkovitzSSE

open Games
open scoped BigOperators
open Probability

noncomputable section

/-! ## Weight of a cube point -/

/-- The Hamming weight of a cube point: the number of `true` coordinates. -/
def wt {l : ℕ} (z : Boolean.Cube.Ω (Fin l)) : ℕ :=
  (Finset.univ.filter (fun i => z i = true)).card

@[simp] lemma mem_hammingBall {l t : ℕ} (z : Boolean.Cube.Ω (Fin l)) :
    z ∈ hammingBall l t ↔ wt z ≤ t := by
  unfold hammingBall wt
  simp

/-! ## The generating identity -/

lemma prod_ite_eq_pow_wt {l : ℕ} (x : ℝ) (z : Boolean.Cube.Ω (Fin l)) :
    (∏ i : Fin l, (if z i = true then x else 1)) = x ^ wt z := by
  classical
  rw [Finset.prod_ite]
  rw [Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

/-- **The generating identity**: `∑_z x^{wt z} = (1 + x)^l`, by factorizing over coordinates. -/
lemma sum_pow_wt (l : ℕ) (x : ℝ) :
    ∑ z : Boolean.Cube.Ω (Fin l), x ^ wt z = (1 + x) ^ l := by
  classical
  have hfac := Finset.prod_univ_sum (fun _ : Fin l => (Finset.univ : Finset Bool))
    (fun _ : Fin l => fun b : Bool => if b = true then x else 1)
  have hpi : Fintype.piFinset (fun _ : Fin l => (Finset.univ : Finset Bool))
      = (Finset.univ : Finset (Fin l → Bool)) := by
    ext p; simp
  rw [hpi] at hfac
  have hone : ∀ _i : Fin l, (∑ b : Bool, if b = true then x else 1) = 1 + x := by
    intro _i
    rw [Fintype.sum_bool]
    norm_num
    ring
  rw [Finset.prod_congr rfl (fun i _ => hone i), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hfac
  rw [hfac]
  exact Finset.sum_congr rfl fun z _ => (prod_ite_eq_pow_wt x z).symm

/-! ## The counting bound -/

/-- **Ball-counting bound.**  `|B(t)|·x^t ≤ (1 + x)^l` for `0 < x ≤ 1`. -/
lemma card_hammingBall_mul_le (l t : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ((hammingBall l t).card : ℝ) * x ^ t ≤ (1 + x) ^ l := by
  classical
  have hstep : ((hammingBall l t).card : ℝ) * x ^ t
      = ∑ _z ∈ hammingBall l t, x ^ t := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hstep, ← sum_pow_wt l x]
  have h1 : ∑ _z ∈ hammingBall l t, x ^ t ≤ ∑ z ∈ hammingBall l t, x ^ wt z :=
    Finset.sum_le_sum fun z hz => pow_le_pow_of_le_one hx0.le hx1 ((mem_hammingBall z).mp hz)
  have h2 : ∑ z ∈ hammingBall l t, x ^ wt z ≤ ∑ z : Boolean.Cube.Ω (Fin l), x ^ wt z :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => by positivity)
  exact le_trans h1 h2

/-! ## From counting to measure -/

lemma meas_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset (Boolean.Cube.Ω ι)) :
    NoisyCube.meas A = (A.card : ℝ) / 2 ^ (Fintype.card ι) := by
  classical
  unfold NoisyCube.meas Boolean.Cube.avg NoisyCube.ind
  have hsum : (∑ x : Boolean.Cube.Ω ι, if x ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, NoisyCube.card_cube_eq]
  ring

/-! ## The arithmetic check -/

set_option maxRecDepth 10000 in
/-- The finite arithmetic behind the ball-volume bound: `x = 1/99` satisfies
`(1 + x)^{100} ≤ 2^{10}·x`. -/
lemma ninetynine_bound : ((1 : ℝ) + 1 / 99) ^ 100 ≤ 2 ^ 10 * (1 / 99) := by
  have h : ((1 : ℝ) + 1 / 99) = 100 / 99 := by norm_num
  rw [h, div_pow]
  rw [div_le_iff₀ (by positivity)]
  norm_num

lemma div_scaled_pow_le_reciprocal {t x b : ℝ} (hx : 0 < x) (hb : 0 < b)
    (k m : ℕ) (ht : t ≤ b ^ k * x) :
    t / (x * b ^ (k + m)) ≤ 1 / b ^ m := by
  rw [div_le_div_iff₀ (mul_pos hx (pow_pos hb _)) (pow_pos hb _), one_mul]
  calc
    t * b ^ m ≤ (b ^ k * x) * b ^ m := mul_le_mul_of_nonneg_right ht (pow_pos hb _).le
    _ = _ := by rw [mul_comm (b ^ k) x, mul_assoc, pow_add]

/-- The per-coordinate factor: `(1 + x)^{100} / (x·2^{100}) ≤ 2^{−90}` at `x = 1/99`. -/
lemma factor_bound :
    ((1 : ℝ) + 1 / 99) ^ 100 / ((1 / 99) * 2 ^ 100) ≤ 1 / 2 ^ 90 := by
  have htwo : (0 : ℝ) < 2 := two_pos
  have hfrac : (0 : ℝ) < 1 / 99 := one_div_pos.mpr (by norm_num)
  exact div_scaled_pow_le_reciprocal hfrac htwo 10 90 ninetynine_bound

/-! ## The volume bound -/

/-- The `100`-th power of `2^{−0.9 l}` in integer-exponent form. -/
lemma rpow_pow_hundred (l : ℕ) :
    ((2 : ℝ) ^ (-(9 / 10 : ℝ) * (l : ℝ))) ^ (100 : ℕ) = ((1 : ℝ) / 2 ^ 90) ^ l := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(9 / 10 : ℝ) * (l : ℝ))) 100,
    ← Real.rpow_mul h2.le]
  have hexp : (-(9 / 10 : ℝ) * (l : ℝ)) * ((100 : ℕ) : ℝ) = -((90 * l : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_neg h2.le, Real.rpow_natCast]
  rw [pow_mul, one_div, inv_pow]

/-- **The measure of the radius-`t` Hamming ball, raised to the 100th power.** -/
lemma meas_hammingBall_pow_le (l t : ℕ) (ht : 100 * t ≤ l) :
    (NoisyCube.meas (hammingBall l t)) ^ (100 : ℕ) ≤ ((1 : ℝ) / 2 ^ 90) ^ l := by
  classical
  set x : ℝ := 1 / 99 with hx
  have hx0 : (0 : ℝ) < x := by rw [hx]; norm_num
  have hx1 : x ≤ 1 := by rw [hx]; norm_num
  set N : ℝ := ((hammingBall l t).card : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  have hcount : N * x ^ t ≤ (1 + x) ^ l := card_hammingBall_mul_le l t hx0 hx1
  -- raise to the 100th power
  have hpow : (N * x ^ t) ^ (100 : ℕ) ≤ ((1 + x) ^ l) ^ (100 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hcount 100
  have hxl : x ^ l ≤ (x ^ t) ^ (100 : ℕ) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hx0.le hx1 (by omega)
  have hkey : N ^ (100 : ℕ) * x ^ l ≤ ((1 + x) ^ (100 : ℕ)) ^ l := by
    calc N ^ (100 : ℕ) * x ^ l
        ≤ N ^ (100 : ℕ) * (x ^ t) ^ (100 : ℕ) :=
          mul_le_mul_of_nonneg_left hxl (pow_nonneg hN0 100)
      _ = (N * x ^ t) ^ (100 : ℕ) := by rw [mul_pow]
      _ ≤ ((1 + x) ^ l) ^ (100 : ℕ) := hpow
      _ = ((1 + x) ^ (100 : ℕ)) ^ l := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hxlpos : (0 : ℝ) < x ^ l := by positivity
  have hNl : N ^ (100 : ℕ) ≤ ((1 + x) ^ (100 : ℕ)) ^ l / x ^ l :=
    (le_div_iff₀ hxlpos).mpr hkey
  -- convert the count into a measure
  have hmeas : NoisyCube.meas (hammingBall l t) = N / 2 ^ l := by
    rw [meas_eq_card, hN, Fintype.card_fin]
  rw [hmeas, div_pow]
  have hden : ((2 : ℝ) ^ l) ^ (100 : ℕ) = ((2 : ℝ) ^ (100 : ℕ)) ^ l := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hden]
  have hchain : N ^ (100 : ℕ) / ((2 : ℝ) ^ (100 : ℕ)) ^ l
      ≤ ((1 + x) ^ (100 : ℕ) / (x * 2 ^ (100 : ℕ))) ^ l := by
    rw [div_pow, mul_pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc N ^ (100 : ℕ) * (x ^ l * ((2 : ℝ) ^ (100 : ℕ)) ^ l)
        = (N ^ (100 : ℕ) * x ^ l) * ((2 : ℝ) ^ (100 : ℕ)) ^ l := by ring
      _ ≤ ((1 + x) ^ (100 : ℕ)) ^ l * ((2 : ℝ) ^ (100 : ℕ)) ^ l :=
          mul_le_mul_of_nonneg_right hkey (by positivity)
  refine le_trans hchain ?_
  refine pow_le_pow_left₀ (by positivity) ?_ l
  rw [hx]
  exact factor_bound

/-- **The Hamming-ball volume bound.**

For `100·t ≤ l` (radius `t ≤ 0.01·l`, the manuscript's regime), the radius-`t` Hamming ball in
`{0,1}^l` has measure at most `2^{−0.9 l}`.

This supplies the volume estimate assumed by `NoisyCube.paper_parameters_refute_published_bound`
and `game_ball_paper_parameters_refute_published_bound`, so the results below quantify over the
balls themselves. -/
theorem meas_hammingBall_le (l t : ℕ) (ht : 100 * t ≤ l) :
    NoisyCube.meas (hammingBall l t) ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ) * (l : ℝ)) := by
  have hpow := meas_hammingBall_pow_le l t ht
  rw [← rpow_pow_hundred l] at hpow
  refine le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (by positivity) hpow

/-! ## The refutation with *no* hypothesis on the taken set -/

section Game

variable {V : Type*} [Fintype V] (G : BoolUniqueGame V) (L : V → Bool)
variable (ε : NNReal) (hε : ε ≤ 1)

/-- **The published take-it-or-leave-it completeness bound is false, at the manuscript's own
parameters, for the manuscript's own strategy, with nothing assumed about the taken set.**

Hypotheses, and where each comes from:

* `2·flipProb G L ε = δ`: the definition of the effective noise `δ` of the induced label pair.
  For a perfect labeling this is `δ = 2ε`, the manuscript's `δ` (see
  `game_ball_refute_published_bound_of_perfect`).
* `0 < δ < 1`: the manuscript's regime.
* `l ≥ 10·log₂(1/δ)/δ`: the manuscript's choice of the number of coordinates.
* `100·t ≤ l`: the manuscript's Hamming radius `t ≤ 0.01·l`.

Conclusion: any `C` for which `Pr[one takes, the other does not] ≤ C·δ·Pr[take]` holds must
satisfy `C ≥ 2(1 − δ)/δ`, which diverges as `δ → 0`.  So no absolute constant `C` works.

This is the game-level statement: `disagreement` and `takenMeasure` are the take-it-or-leave-it
game's own quantities, and `ballTaken L t` is its threshold strategy. -/
theorem game_ball_refute_published_bound {δ C : ℝ}
    (hδ : 2 * flipProb G L ε = δ) (h0 : 0 < δ) (h1 : δ < 1)
    {l : ℕ} (t : ℕ) (hl : 10 * Real.logb 2 (1 / δ) / δ ≤ (l : ℝ)) (ht : 100 * t ≤ l)
    (hpub : disagreement G ε hε (ballTaken (l := l) L t)
      ≤ C * δ * takenMeasure G ε hε (ballTaken (l := l) L t)) :
    2 * (1 - δ) ≤ C * δ :=
  game_ball_paper_parameters_refute_published_bound G L ε hε hδ h0 h1 (l : ℝ) hl t
    (meas_hammingBall_le l t ht) hpub

/-- The same for a **perfect** labeling of the base unique game, where the effective noise is
exactly `δ = 2ε`, the manuscript's own parameterization (its noise resamples with probability
`δ`, which is the same joint law as flipping with probability `ε = δ/2`; see the module docstring
of `Games.MoshkovitzSSE.TakeItOrLeaveIt`).

`G.valueOf L = 1` is a hypothesis on the *input game*: it says the base unique game is perfectly
satisfiable, which is the completeness setting and the case most favourable to the manuscript. -/
theorem game_ball_refute_published_bound_of_perfect {δ C : ℝ}
    (hval : G.valueOf L = 1) (hδ : 2 * (ε : ℝ) = δ) (h0 : 0 < δ) (h1 : δ < 1)
    {l : ℕ} (t : ℕ) (hl : 10 * Real.logb 2 (1 / δ) / δ ≤ (l : ℝ)) (ht : 100 * t ≤ l)
    (hpub : disagreement G ε hε (ballTaken (l := l) L t)
      ≤ C * δ * takenMeasure G ε hε (ballTaken (l := l) L t)) :
    2 * (1 - δ) ≤ C * δ := by
  refine game_ball_refute_published_bound G L ε hε ?_ h0 h1 t hl ht hpub
  rw [flipProb_of_value_one G L ε hval]
  exact hδ

/-! ### The manuscript's completeness lemma, verbatim -/

/-- Arithmetic: the effective noise is at least `δ`. -/
lemma effective_noise_lower {δ val e : ℝ} (hδe : 2 * e = δ) (hval1 : val ≤ 1) (h1 : δ ≤ 1) :
    δ ≤ 2 * (val * e + (1 - val) * (1 - e)) := by
  nlinarith [hδe, hval1, h1]

/-- Arithmetic: the effective noise is at most `3δ` when the labeling has value `≥ 1 − δ`. -/
lemma effective_noise_upper {δ val e : ℝ} (hδe : 2 * e = δ) (hval : 1 - δ ≤ val)
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    2 * (val * e + (1 - val) * (1 - e)) ≤ 3 * δ := by
  nlinarith [hδe, hval, h0, h1]

/-- **The manuscript's take-it-or-leave-it completeness claim is false for the strategy the
manuscript exhibits.**

The manuscript (Lemma "Completeness") states: *if `value(𝒢) ≥ 1 − δ` then there is a strategy
taking a `γ`-fraction of the suggestions with `γ ≤ 2^{H(0.01)l}/2^l`, and the probability that one
prover accepts while the other rejects is `O(γ·δ)`.*  Its proof exhibits exactly one strategy,
`ballTaken L t` with `t = αl`, `α ∈ [0.001, 0.01]`, and its parameters are `Σ = {0,1}` (the
manuscript's own alphabet) and `l = ⌈10 log(1/δ)/δ⌉`.

Here `hval` is the manuscript's completeness hypothesis on the input game, `hδε` is the
translation of its noise model (resample with probability `δ` = flip with probability `ε = δ/2`),
and `hsmallδ : μ(B(t))^{δ/4} ≤ δ` is the consequence of its choice of `l` and `α` that the proof
needs (`manuscript_strategy_completeness_false` derives it from `l ≥ 10 log₂(1/δ)/δ` and
`α ≤ 0.01`).  For `0 < δ < 1/3`, the conclusion is that any `C` witnessing the `O(γ·δ)` claim
must satisfy

`C ≥ 2(1 − 3δ)/δ`,

which diverges as `δ → 0`.  So no absolute constant `C` works for that strategy.

## Scope of the refutation

The lemma is an *existential* over strategies.  What is refuted here is its claim about the
strategy it exhibits, and, via `game_published_bound_forces_large_constant`, about every
strategy of the form "take iff the pattern of disagreements with the fixed labeling lies in `A`",
for any `A` with `0 < μ(A)` and `μ(A)^{δ/4} ≤ δ`; at the manuscript's `l` this covers every
nonempty `A` of measure `≤ 2^{−0.9 l}`.  That class contains the manuscript's own strategy and is
where its entire proof lives.

It does not refute the bare existential over *all* strategies, and that is not a formality:
strategies whose decision depends on the received *vertex* tuple rather than on the label pattern
are not covered, and for a degenerate input graph (e.g. all edges self-loops `(u,u)`, so that both
provers see the same vertex tuple) such a strategy can have disagreement `0`.  Ruling those out
needs the manuscript's standing hypothesis that `G` is a small-set expander, hence small-set
expansion of `G^{⊗l}`; `BoolUniqueGame` (`Games.MoshkovitzSSE.TakeItOrLeaveIt`) does not carry
that hypothesis and it is not formalized here. -/
theorem manuscript_strategy_completeness_false_core {δ C : ℝ}
    (hδε : 2 * (ε : ℝ) = δ) (hval : 1 - δ ≤ G.valueOf L)
    (h0 : 0 < δ) (h1 : δ < 1 / 3)
    {l : ℕ} (t : ℕ)
    (hsmallδ : (NoisyCube.meas (hammingBall l t)) ^ (δ / 4) ≤ δ)
    (hpub : disagreement G ε hε (ballTaken (l := l) L t)
      ≤ C * δ * takenMeasure G ε hε (ballTaken (l := l) L t)) :
    2 * (1 - 3 * δ) ≤ C * δ := by
  classical
  set d : ℝ := 2 * flipProb G L ε with hd
  have hval1 : G.valueOf L ≤ 1 := G.valueOf_le_one L
  have hdl : δ ≤ d := by
    rw [hd]
    unfold flipProb
    exact effective_noise_lower hδε hval1 (by linarith)
  have hdu : d ≤ 3 * δ := by
    rw [hd]
    unfold flipProb
    exact effective_noise_upper hδε hval (le_of_lt h0) (by linarith)
  have hd0 : 0 ≤ d := le_trans (le_of_lt h0) hdl
  have hd1 : d < 1 := by linarith
  have hmpos : 0 < NoisyCube.meas (hammingBall l t) := meas_hammingBall_pos l t
  have hm1 : NoisyCube.meas (hammingBall l t) ≤ 1 := NoisyCube.meas_le_one _
  have hmono : (NoisyCube.meas (hammingBall l t)) ^ (d / 4)
      ≤ (NoisyCube.meas (hammingBall l t)) ^ (δ / 4) :=
    Real.rpow_le_rpow_of_exponent_ge hmpos hm1 (by linarith)
  have hsmall : (NoisyCube.meas (hammingBall l t)) ^ (d / 4) ≤ d := by
    linarith [hmono, hsmallδ, hdl]
  have hlow := game_ball_disagreement_ge_of_small G L ε hε hd.symm hd0 hd1 t hsmall
  have hγ : 0 < takenMeasure G ε hε (ballTaken (l := l) L t) := by
    rw [takenMeasure_ballTaken_eq_meas]
    exact hmpos
  have hchain : 2 * takenMeasure G ε hε (ballTaken (l := l) L t) * (1 - d)
      ≤ C * δ * takenMeasure G ε hε (ballTaken (l := l) L t) := le_trans hlow hpub
  have hmul : (2 * (1 - d)) * takenMeasure G ε hε (ballTaken (l := l) L t)
      ≤ (C * δ) * takenMeasure G ε hε (ballTaken (l := l) L t) := by
    calc (2 * (1 - d)) * takenMeasure G ε hε (ballTaken (l := l) L t)
        = 2 * takenMeasure G ε hε (ballTaken (l := l) L t) * (1 - d) := by ring
      _ ≤ C * δ * takenMeasure G ε hε (ballTaken (l := l) L t) := hchain
  have hkey : 2 * (1 - d) ≤ C * δ := le_of_mul_le_mul_right hmul hγ
  linarith

/-- **The manuscript's completeness claim is false for its own strategy**, with `l` read in
base `2`.

`hl` is the manuscript's `l = ⌈10 log(1/δ)/δ⌉` under the `log₂` reading, `ht` its `α ≤ 0.01`, and
the ball-volume estimate `γ ≤ 2^{−0.9 l}` is supplied by `meas_hammingBall_le`.  See
`manuscript_strategy_completeness_false_ln` for the natural-log reading; the conclusion
`C ≥ 2(1 − 3δ)/δ` is the same either way.  For the scope of the refutation (the manuscript's
strategy and every label-pullback strategy, but not the bare existential over all strategies) see
`manuscript_strategy_completeness_false_core`. -/
theorem manuscript_strategy_completeness_false {δ C : ℝ}
    (hδε : 2 * (ε : ℝ) = δ) (hval : 1 - δ ≤ G.valueOf L)
    (h0 : 0 < δ) (h1 : δ < 1 / 3)
    {l : ℕ} (t : ℕ) (hl : 10 * Real.logb 2 (1 / δ) / δ ≤ (l : ℝ)) (ht : 100 * t ≤ l)
    (hpub : disagreement G ε hε (ballTaken (l := l) L t)
      ≤ C * δ * takenMeasure G ε hε (ballTaken (l := l) L t)) :
    2 * (1 - 3 * δ) ≤ C * δ :=
  manuscript_strategy_completeness_false_core G L ε hε hδε hval h0 h1 t
    (NoisyCube.meas_rpow_le_of_paper_parameters h0 (by linarith) (l : ℝ) hl _
      (meas_hammingBall_le l t ht)) hpub

/-- **The manuscript's completeness claim is false for its own strategy**, with `l` read in
base `e`.

The manuscript writes `l = ⌈10 log(1/δ)/δ⌉` without fixing the base; this is the natural-log
reading, which demands a *smaller* `l` and is therefore the weaker hypothesis. -/
theorem manuscript_strategy_completeness_false_ln {δ C : ℝ}
    (hδε : 2 * (ε : ℝ) = δ) (hval : 1 - δ ≤ G.valueOf L)
    (h0 : 0 < δ) (h1 : δ < 1 / 3)
    {l : ℕ} (t : ℕ) (hl : 10 * Real.log (1 / δ) / δ ≤ (l : ℝ)) (ht : 100 * t ≤ l)
    (hpub : disagreement G ε hε (ballTaken (l := l) L t)
      ≤ C * δ * takenMeasure G ε hε (ballTaken (l := l) L t)) :
    2 * (1 - 3 * δ) ≤ C * δ :=
  manuscript_strategy_completeness_false_core G L ε hε hδε hval h0 h1 t
    (NoisyCube.meas_rpow_le_of_paper_parameters_ln h0 (by linarith) (l : ℝ) hl _
      (meas_hammingBall_le l t ht)) hpub

/-! ### The manuscript's *shared random* cutoff, at the level of the game -/

/-- **The published bound is false for the game, for the manuscript's shared random cutoff.**

The manuscript's strategy draws a shared cutoff `α` at random from `[0.001·l, 0.01·l]`.  Here `w`
is an arbitrary nonnegative weight on an arbitrary finite set `s` of cutoffs, all of which are at
radius at most `l/100` (the manuscript's window is inside that range); `w ≡ 1/(b−a)` on `[a,b)`
recovers the manuscript's uniform draw, and every statement is homogeneous in `w`.

If the randomized bound `Pr_{α,X,Y}[disagree] ≤ C·δ·Pr_{α,X}[take]` holds, then
`C ≥ 2(1 − δ)/δ`.  So no absolute constant works for the randomized strategy either.

The proof derandomizes with `exists_cutoff_of_random_disagreement_le` and applies the fixed-cutoff
game refutation at the resulting cutoff. -/
theorem game_random_cutoff_refutes_published_bound {δ C : ℝ}
    (hδ : 2 * flipProb G L ε = δ) (h0 : 0 < δ) (h1 : δ < 1)
    {l : ℕ} (w : ℕ → ℝ) (s : Finset ℕ)
    (hw : ∀ t ∈ s, 0 ≤ w t) (hne : ∃ t ∈ s, 0 < w t)
    (hs : ∀ t ∈ s, 100 * t ≤ l)
    (hl : 10 * Real.logb 2 (1 / δ) / δ ≤ (l : ℝ))
    (hpub : randDisagreement G L ε hε l w s
      ≤ (C * δ) * randTakenMeasure G L ε hε l w s) :
    2 * (1 - δ) ≤ C * δ := by
  obtain ⟨t, hts, _, ht⟩ :=
    exists_cutoff_of_random_disagreement_le G L ε hε l w s hw hne hpub
  exact game_ball_refute_published_bound G L ε hε hδ h0 h1 t hl (hs t hts) ht

/-- **The manuscript's completeness claim is false for its own strategy, shared random cutoff
included.**

Identical to `manuscript_strategy_completeness_false` except that the cutoff is drawn at random:
the manuscript's provers "pick a random `α ∈ [0.001, 0.01]`".  `w` is an arbitrary nonnegative
weight on an arbitrary finite set `s` of radii, all at most `l/100`.  Same scope caveat as
`manuscript_strategy_completeness_false_core`. -/
theorem manuscript_strategy_random_cutoff_completeness_false {δ C : ℝ}
    (hδε : 2 * (ε : ℝ) = δ) (hval : 1 - δ ≤ G.valueOf L)
    (h0 : 0 < δ) (h1 : δ < 1 / 3)
    {l : ℕ} (w : ℕ → ℝ) (s : Finset ℕ)
    (hw : ∀ t ∈ s, 0 ≤ w t) (hne : ∃ t ∈ s, 0 < w t)
    (hs : ∀ t ∈ s, 100 * t ≤ l)
    (hl : 10 * Real.logb 2 (1 / δ) / δ ≤ (l : ℝ))
    (hpub : randDisagreement G L ε hε l w s
      ≤ (C * δ) * randTakenMeasure G L ε hε l w s) :
    2 * (1 - 3 * δ) ≤ C * δ := by
  obtain ⟨t, hts, _, ht⟩ :=
    exists_cutoff_of_random_disagreement_le G L ε hε l w s hw hne hpub
  exact manuscript_strategy_completeness_false G L ε hε hδε hval h0 h1 t hl (hs t hts) ht

end Game

/-! ## The same, at the level of the label graph -/

/-- The cube-level `paper_parameters_refute_published_bound` with the ball-volume hypothesis
discharged: for the manuscript's own Hamming ball, `0 < μ ≤ 2^{−0.9 l}` is proved. -/
theorem cube_ball_refute_published_bound {δ C : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    {l : ℕ} (t : ℕ) (hl : 10 * Real.logb 2 (1 / δ) / δ ≤ (l : ℝ)) (ht : 100 * t ≤ l)
    (hpub : NoisyCube.disagree (1 - δ) (hammingBall l t)
      ≤ C * δ * NoisyCube.meas (hammingBall l t)) :
    2 * (1 - δ) ≤ C * δ :=
  NoisyCube.paper_parameters_refute_published_bound h0 h1 (l : ℝ) hl
    (hammingBall l t) (meas_hammingBall_pos l t) (meas_hammingBall_le l t ht) hpub

/-! ## Non-vacuity

The hypotheses of the game-level refutation are satisfiable.  The parameter hypotheses
(`0 < δ < 1`, `l ≥ 10·log₂(1/δ)/δ`, `100·t ≤ l`) are satisfied by any `δ ∈ (0,1)` together with a
large enough `l` and `t = ⌊l/100⌋`.  The hypothesis on the *input game* — that it has a perfect
labeling — is satisfied by, e.g., the uniform game on `Bool` with no twists. -/

/-- A Boolean unique game with a perfect labeling: uniform edge law, no twists. -/
def trivialGame : BoolUniqueGame Bool where
  edges := FDist.uniform (Bool × Bool)
  twist := fun _ => false

@[simp] theorem trivialGame_valueOf : trivialGame.valueOf (fun _ => false) = 1 := by
  classical
  unfold BoolUniqueGame.valueOf
  have hall : ∀ e : Bool × Bool, trivialGame.accepts (fun _ => false) e ↔ True := by
    intro e
    simp [BoolUniqueGame.accepts, BoolUniqueGame.pi, trivialGame]
  rw [prob_congr _ _ (fun _ => True) hall]
  exact FDist.prob_true _

/-- **Non-vacuity of the game hypothesis.**  There is a Boolean unique game with a labeling of
value `1`, so `game_ball_refute_published_bound_of_perfect` is not vacuous. -/
theorem exists_perfect_labeling :
    ∃ (G : BoolUniqueGame Bool) (L : Bool → Bool), G.valueOf L = 1 :=
  ⟨trivialGame, fun _ => false, trivialGame_valueOf⟩

end

end Games.MoshkovitzSSE
