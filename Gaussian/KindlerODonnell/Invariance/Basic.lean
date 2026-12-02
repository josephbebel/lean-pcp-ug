import Gaussian.KindlerODonnell.Cube.Defs
import Gaussian.KindlerODonnell.HermiteTail
import Gaussian.KindlerODonnell.Invariance.Tools
import Gaussian.KindlerODonnell.Invariance.Fourth
import Gaussian.KindlerODonnell.Invariance.Mollifier
import Boolean.Fourier.LowDegreeConsistency
import Boolean.Polynomial.Basic

/-!
# Kindler–O'Donnell §3.2: the optimal Fourier tail bound via Invariance (Theorem 3.2)

This file proves Theorem 3.2 of G. Kindler and R. O'Donnell, *Gaussian noise sensitivity and
Fourier tails*: a Boolean function whose low-degree influences are at most `Var[f]^5 · C^{-k}`
has Fourier weight `Ω(Var[f]/√k)` above degree `k`. The proof transfers the Gaussian tail bound
(Theorem 2.9) to the cube through the invariance principle of Mossel, O'Donnell and Oleszkiewicz
(MOO, *Noise stability of functions with low influences*), here in the form of Lindeberg
replacement with fixed smooth test functions.

## Main definitions and results

* `lowPoly k f`: the multilinear polynomial `g = f^{≤k}` (coefficients `f̂(S)` for `|S| ≤ k`), with
  `lowPoly_eval_cube` (`g(x) = ∑_{|S|≤k} f̂(S) χ_S(x)` on the cube, `x_i ↦ Boolean.Cube.sgn (x i)`).
* `xi t = ξ(t) = (t - sgn t)²` (with `sgn 0 := 1`, matching `h = sgn ∘ g`).
* Steps of the proof: `Wgt_ge_cube_xi` (`W^{>k}[f] = 𝔼[(f-g)²] ≥ 𝔼_x ξ(g(x))`),
  `gauss_xi_eq` (`𝔼_X ξ(g(X)) = 𝔼_X (h(X) - g(X))²`), `hermiteTail_le_gauss_dist`
  (`𝔼(h - g)² ≥ W^{>k}[h]` for `deg g ≤ k`), `gaussVar_sign_ge` (variance of `h` from two-sided
  mass bounds).
* Invariance inputs.  `threshold_sqrt`: fixed-shift threshold comparison at rate
  `M K^d √τ d` from third-order Lindeberg with a `C³` ramp.  `invariance_threshold_shift`
  (stated rate `C₀ (B^k τ)^{1/4}`) follows from it.  `invariance_abs` is MOO's (27) (absolute-value
  functional, rate `τ^{1/4}`), proved from fourth-order Lindeberg
  (`InvTools.smooth_invariance_fourth`) and the `C⁴` mollifier
  `InvTools.exists_abs_mollifier` at scale `l = (B^k τ)^{1/4}`; it is not used by Theorem 3.2
  (see below).
* Theorem 3.2: `Wgt_ge_of_InfLe`, with the paper's hypothesis `Var[f]^5 · C^{-k}` unchanged,
  from Theorem 2.9 (`Gaussian.KindlerODonnell.hermiteTail_ge`) and third-order Lindeberg.

## Proof (it differs from the paper's proof, not from its statement)

The paper compares `𝔼 ξ(g)` on cube and Gauss via MOO (27) (`ξ = 1 + t² - 2|t|`), at rate
`10^{k/4} κ^{1/4}`.  Third-order Lindeberg applied to a mollified `|·|` only gives `κ^{1/6}`, which
is not `O(Var)` for `κ = Var^5 C^{-k}`.  Instead we use the rational surrogate
`phi t = (t² - 1)²/(1 + t²) = t² - 3 + 4/(1 + t²)` (`InvTools.phi`), which satisfies
`ξ ≤ phi ≤ 2 (t - b)²` for `b = ±1`.  So `𝔼_x phi(g) ≤ 2 W^{>k}[f]` on the cube and
`𝔼_X (h - g)² ≤ 𝔼_X phi(g)` on Gauss, and the cube/Gauss difference of `phi` is
`4 (𝔼_X - 𝔼_x) 1/(1 + g²)` because the `g²` parts agree by Parseval.  `1/(1+t²)` is a fixed bounded
`C³` function, so Lindeberg gives rate `48 K^k √κ k` (`K` an absolute constant):
no smoothing parameter, no kink to resolve.
With `√κ ≤ Var · C^{-k/2}` this is `O(Var)·(K/√C)^k k`, absorbed by choosing `C` (`arith_choice`).
Likewise (28) is replaced by `threshold_sqrt` (fixed ramp, rate `√κ`).  Constants: with
`c₂.₉ = min(c, 1)` from Theorem 2.9, the proof gives `c = c₂.₉/80`.

## Notes and `Gaussian/KindlerODonnell/ERRATA.md`

* "To compare `Var[f]` with `Var[f]`" is a typo for "`Var[h]` with `Var[f]`".
* "`Pr[f(x) = ±1] ≥ Var[f]/2`" is false for small `Var` (`Var = 4p(1-p)`, so only `p ≥ Var/4`);
  harmless, we use `Var/4` (`var_div_four_le_prob`) and the cube side bound
  `Pr_x[±g ≥ 2/3] ≥ Var/4 - 9 W^{>k}[f]` (`side_bound`).
* The paper's use of (28) (Lévy distance, rate `O(d τ^{1/(8d)})`) does not by itself give
  `Pr[g(X) ≥ 1/3] ≥ Var[f]/8` when `Var[f]` is small: with `κ = Var^5 C^{-k}` one gets
  `κ^{1/(8k)} = Var^{5/(8k)} C^{-1/8}`, not `o(Var)`.  Only a fixed shift (`2/3` vs `1/3`) is needed,
  which a smooth test function gives with rate `√τ` (`threshold_sqrt`).
* Gaussian side: `hermiteTail_le_gauss_dist` is proved via `InvTools.gaussian_tail_lower'`, a
  restatement of `Invariance.FKMW.Applications.gaussian_tail_lower`.
-/

open scoped BigOperators
open Finset MeasureTheory

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube
open Boolean

open Gaussian.KindlerODonnell (hermiteTail gaussVar)

variable {n : ℕ}

/-- `g = f^{≤k}` as a multilinear polynomial in the `±1` coordinates. -/
def lowPoly (k : ℕ) (f : PM n → ℝ) : MultilinearPoly n :=
  ⟨fun S => if S.card ≤ k then Cube.fhat f S else 0⟩

/-- Point of `{-1,1}^n ⊆ ℝ^n` corresponding to `x : PM n`. -/
def toReal (x : PM n) : Fin n → ℝ := fun i => Cube.sgn (x i)

/-- `ξ(t) = (t - sgn t)²`, with `sgn t = 1` for `t ≥ 0` and `-1` otherwise. -/
def xi (t : ℝ) : ℝ := (t - if 0 ≤ t then 1 else -1) ^ 2

/-- Influence (`∑_{S ∋ i} coeff(S)²`) of a multilinear polynomial. -/
def polyInf (q : MultilinearPoly n) (i : Fin n) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∈ S), q.coeff S ^ 2

lemma lowPoly_eval_cube (k : ℕ) (f : PM n → ℝ) (x : PM n) :
    (lowPoly k f).eval (toReal x) =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≤ k), Cube.fhat f S * Cube.χ S x := by
  unfold MultilinearPoly.eval lowPoly toReal
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  show (if S.card ≤ k then Cube.fhat f S else 0) * _ = _
  by_cases h : S.card ≤ k <;> simp [h, Cube.χ]

/-! ### Cube-side bookkeeping -/

lemma avg_add' (F G : PM n → ℝ) :
    Cube.avg (fun x => F x + G x) = Cube.avg F + Cube.avg G := by
  simpa using Cube.avg_linear 1 F G

lemma avg_zero' : Cube.avg (fun _ : PM n => (0 : ℝ)) = 0 := by
  unfold Cube.avg; simp

lemma avg_const_mul' (a : ℝ) (F : PM n → ℝ) :
    Cube.avg (fun x => a * F x) = a * Cube.avg F := by
  simpa [avg_zero'] using Cube.avg_linear a F (fun _ => 0)

lemma avg_const' (c : ℝ) : Cube.avg (fun _ : PM n => c) = c := by
  unfold Cube.avg
  have : (Fintype.card (PM n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

lemma avg_sub' (F G : PM n → ℝ) :
    Cube.avg (fun x => F x - G x) = Cube.avg F - Cube.avg G := by
  have := avg_add' F (fun x => (-1) * G x)
  rw [avg_const_mul'] at this
  simp only [neg_one_mul, ← sub_eq_add_neg] at this
  linarith

lemma fhat_sub' (F G : PM n → ℝ) (S : Finset (Fin n)) :
    Cube.fhat (fun x => F x - G x) S = Cube.fhat F S - Cube.fhat G S := by
  unfold Cube.fhat Cube.ip
  rw [← avg_sub']
  congr 1; funext x; ring

lemma avg_sq_eq_sum_fhat_sq (F : PM n → ℝ) :
    Cube.avg (fun x => F x ^ 2) = ∑ S, Cube.fhat F S ^ 2 := by
  rw [Cube.parseval_coeffs]
  unfold Cube.ip
  congr 1; funext x; ring

lemma lowPoly_eval_eq_trunc (k : ℕ) (f : PM n → ℝ) (x : PM n) :
    (lowPoly k f).eval (toReal x) = Cube.lowDegreeTrunc k f x := by
  rw [lowPoly_eval_cube]; rfl

/-- `W^{>k}[f] = 𝔼[(f - f^{≤k})²]`. -/
lemma Wgt_eq_avg (k : ℕ) (f : PM n → ℝ) :
    Wgt k f = Cube.avg (fun x => (f x - (lowPoly k f).eval (toReal x)) ^ 2) := by
  simp_rw [lowPoly_eval_eq_trunc]
  rw [avg_sq_eq_sum_fhat_sq]
  simp_rw [fhat_sub', Cube.fhat_lowDegreeTrunc]
  unfold Wgt
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : S.card ≤ k
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

/-- Cube Parseval for `g = f^{≤k}`: `𝔼_x g(x)² = ∑ coeff²`. -/
lemma avg_lowPoly_sq (k : ℕ) (f : PM n → ℝ) :
    Cube.avg (fun x => (lowPoly k f).eval (toReal x) ^ 2) = ∑ S, (lowPoly k f).coeff S ^ 2 := by
  simp_rw [lowPoly_eval_eq_trunc]
  rw [avg_sq_eq_sum_fhat_sq]
  simp_rw [Cube.fhat_lowDegreeTrunc]
  rfl

lemma avg_sq_of_bool {f : PM n → ℝ} (hf : IsBooleanValued f) :
    Cube.avg (fun x => f x ^ 2) = 1 := by
  have : (fun x => f x ^ 2) = fun _ => (1 : ℝ) := by
    funext x; rcases hf x with h | h <;> simp [h]
  rw [this, avg_const']

lemma sum_coeff_sq_lowPoly_le {f : PM n → ℝ} (hf : IsBooleanValued f) (k : ℕ) :
    ∑ S, (lowPoly k f).coeff S ^ 2 ≤ 1 := by
  have h1 : ∑ S, Cube.fhat f S ^ 2 = 1 := by
    rw [← avg_sq_eq_sum_fhat_sq, avg_sq_of_bool hf]
  rw [← h1]
  refine Finset.sum_le_sum fun S _ => ?_
  show (if S.card ≤ k then Cube.fhat f S else 0) ^ 2 ≤ _
  split_ifs <;> nlinarith [sq_nonneg (Cube.fhat f S)]

lemma lowPoly_hasDegreeAtMost (k : ℕ) (f : PM n → ℝ) : (lowPoly k f).hasDegreeAtMost k := by
  intro S hS
  simp [lowPoly, not_le.mpr hS]

lemma polyInf_lowPoly (k : ℕ) (f : PM n → ℝ) (i : Fin n) :
    polyInf (lowPoly k f) i = InfLe k i f := by
  unfold polyInf InfLe lowPoly
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S <;> by_cases hk : S.card ≤ k <;> simp [hi, hk]

lemma derivEnergy_eq_polyInf (q : MultilinearPoly n) (i : Fin n) :
    Boolean.KindlerSafra.derivEnergy q i = polyInf q i := by
  rw [Boolean.KindlerSafra.derivEnergy_eq, polyInf, Finset.sum_filter]

/-- The negated polynomial `-q`. -/
def negPoly (q : MultilinearPoly n) : MultilinearPoly n := ⟨fun S => -q.coeff S⟩

lemma negPoly_eval (q : MultilinearPoly n) (z : Fin n → ℝ) : (negPoly q).eval z = -q.eval z := by
  unfold MultilinearPoly.eval negPoly
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

lemma negPoly_coeff_sq (q : MultilinearPoly n) (S : Finset (Fin n)) :
    (negPoly q).coeff S ^ 2 = q.coeff S ^ 2 := by
  simp [negPoly]

lemma negPoly_hasDegreeAtMost {q : MultilinearPoly n} {k : ℕ} (hq : q.hasDegreeAtMost k) :
    (negPoly q).hasDegreeAtMost k := by
  intro S hS; simp [negPoly, hq S hS]

lemma polyInf_negPoly (q : MultilinearPoly n) (i : Fin n) : polyInf (negPoly q) i = polyInf q i := by
  unfold polyInf; simp_rw [negPoly_coeff_sq]

/-- `W^{>k}[f] = 𝔼[(f - g)²] ≥ 𝔼_x ξ(g(x))` for Boolean-valued `f`, `g = f^{≤k}`. -/
theorem Wgt_ge_cube_xi (k : ℕ) (f : PM n → ℝ) (hf : IsBooleanValued f) :
    Cube.avg (fun x => xi ((lowPoly k f).eval (toReal x))) ≤ Wgt k f := by
  rw [Wgt_eq_avg]
  refine Cube.avg_le_avg fun x => ?_
  have hx := hf x
  set t := (lowPoly k f).eval (toReal x)
  unfold xi
  split_ifs with h
  · rcases hx with hx | hx <;> rw [hx] <;> nlinarith
  · rcases hx with hx | hx <;> rw [hx] <;> nlinarith

/-! ### Fixed-shape smooth invariance at rate `√τ` (in place of the cited MOO steps) -/

open InvTools in
/-- Fixed-shift threshold comparison at rate `√τ`: there is `M ≥ 0` such that
`Pr_X[q(X) ≥ 1/3] ≥ Pr_x[q(x) ≥ 2/3] - M K^d √τ d` for every multilinear `q` of degree `≤ d`
with `∑ coeff² ≤ 1` and all influences `≤ τ`, where `K = replaceOnK (1/2)` is an absolute
constant. The proof applies third-order Lindeberg to a `C³` ramp with
`1_{t ≥ 2/3} ≤ ramp ≤ 1_{t ≥ 1/3}`. -/
theorem threshold_sqrt :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n d : ℕ) (q : MultilinearPoly n) (τ : ℝ), q.hasDegreeAtMost d →
      ∑ S, q.coeff S ^ 2 ≤ 1 → (∀ i, polyInf q i ≤ τ) →
      Cube.avg (fun x : PM n => if 2 / 3 ≤ q.eval (toReal x) then (1 : ℝ) else 0) -
          M * (Invariance.FKMW.CubeGaussian.replaceOnK (1 / 2 : ℝ) ^ d * (Real.sqrt τ * d)) ≤
        (_root_.gaussianPi n).real {X | 1 / 3 ≤ q.eval X} := by
  obtain ⟨M, hM, h1, h2, h3⟩ := exists_ramp_bounds
  refine ⟨M, hM, fun n d q τ hq hc hτ => ?_⟩
  have hinv := smooth_invariance_half q hq hc τ
    (fun i => (derivEnergy_eq_polyInf q i).trans_le (hτ i)) contDiff_ramp 1 M M M abs_ramp_le
    h1 h2 h3
  have hcube : Cube.avg (fun x : PM n => if 2 / 3 ≤ q.eval (toReal x) then (1 : ℝ) else 0) ≤
      Cube.avg (fun x : PM n => ramp (q.eval (fun i => Cube.sgn (x i)))) :=
    Cube.avg_le_avg fun x => ind_le_ramp _
  have hmeasA : MeasurableSet {X : Fin n → ℝ | 1 / 3 ≤ q.eval X} :=
    measurableSet_le measurable_const q.measurable_eval
  have hgauss : ∫ X, ramp (q.eval X) ∂_root_.gaussianPi n ≤
      (_root_.gaussianPi n).real {X | 1 / 3 ≤ q.eval X} := by
    rw [← integral_indicator_one hmeasA]
    refine integral_mono ?_ ?_ fun X => ?_
    · exact Integrable.of_bound
        (contDiff_ramp.continuous.measurable.comp q.measurable_eval).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact abs_ramp_le _)
    · exact (integrable_const (1 : ℝ)).indicator hmeasA
    · have := ramp_le_ind (q.eval X)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      exact this
  have := (abs_le.mp hinv).1
  linarith

/-- **MOO, Theorem 3.19 (27)** (not used by Theorem 3.2). Invariance for the
absolute-value functional:
there are absolute `C₀, B > 0` such that for every multilinear `q` of degree `≤ k` with
`∑ coeff² ≤ 1` and all influences `≤ τ` (`τ ≥ 0`), `|𝔼_x|q(x)| - 𝔼_X|q(X)|| ≤ C₀ (B^k τ)^{1/4}`.
-/
theorem invariance_abs :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ B : ℝ, 0 < B ∧
      ∀ (n k : ℕ) (q : MultilinearPoly n) (τ : ℝ), q.hasDegreeAtMost k →
        ∑ S, q.coeff S ^ 2 ≤ 1 → 0 ≤ τ → (∀ i, polyInf q i ≤ τ) →
        |Cube.avg (fun x : PM n => |q.eval (toReal x)|) -
            ∫ X, |q.eval X| ∂_root_.gaussianPi n| ≤ C₀ * (B ^ k * τ) ^ (1 / 4 : ℝ) := by
  obtain ⟨Bm, hBm, hmol⟩ := InvTools.exists_abs_mollifier
  set K := Invariance.FKMW.CubeGaussian.replaceOnK (1 / 2 : ℝ) with hKdef
  have hK1 : 1 ≤ K := Invariance.FKMW.CubeGaussian.one_le_replaceOnK _
  refine ⟨2 + Bm, by linarith, 2 * K ^ 2, by positivity, fun n k q τ hq hc hτ0 hτ => ?_⟩
  have hτ' : ∀ i, Boolean.KindlerSafra.derivEnergy q i ≤ τ := fun i =>
    (derivEnergy_eq_polyInf q i).trans_le (hτ i)
  set u := (2 * K ^ 2) ^ k * τ with hu
  have hu0 : 0 ≤ u := by positivity
  set D := |Cube.avg (fun x : PM n => |q.eval (toReal x)|) - ∫ X, |q.eval X| ∂_root_.gaussianPi n|
    with hD
  -- the mollified bound at every scale `l ∈ (0, 1]`
  have hkey : ∀ l : ℝ, 0 < l → l ≤ 1 → D ≤ 2 * l + Bm / l ^ 3 * u := by
    intro l hl0 hl1
    obtain ⟨ψ, hψ, happ, h1, h2, h3, h4⟩ := hmol l hl0 hl1
    have h := InvTools.abs_invariance_mollified q hq hc τ hτ0 hτ' hψ happ h1 h2 h3 h4
    refine h.trans ?_
    have hk2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
    have hKu : (K ^ 2) ^ k * (τ * k) ≤ u := by
      have := mul_le_mul_of_nonneg_left hk2 (by positivity : (0 : ℝ) ≤ (K ^ 2) ^ k * τ)
      calc (K ^ 2) ^ k * (τ * k) = (K ^ 2) ^ k * τ * k := by ring
        _ ≤ (K ^ 2) ^ k * τ * 2 ^ k := this
        _ = u := by rw [hu, mul_pow]; ring
    have hB : 0 ≤ Bm / l ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left hKu hB
    linarith
  have htriv : D ≤ 2 := InvTools.abs_invariance_trivial q hc
  rcases le_or_gt 1 u with hu1 | hu1
  · -- large `u`: the trivial bound
    have h1 : 1 ≤ u ^ (1 / 4 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    nlinarith
  rcases eq_or_lt_of_le hu0 with hu00 | hupos
  · -- `u = 0`: `D ≤ 2 l` for every `l`, so `D ≤ 0`
    rw [← hu00, Real.zero_rpow (by norm_num), mul_zero]
    by_contra hneg'
    have hneg := lt_of_not_ge hneg'
    have := hkey (min 1 (D / 4)) (lt_min one_pos (by linarith)) (min_le_left _ _)
    rw [← hu00, mul_zero, add_zero] at this
    have := min_le_right 1 (D / 4)
    linarith
  · -- `0 < u < 1`: take `l = u^{1/4}`
    set l := u ^ (1 / 4 : ℝ) with hl
    have hl0 : 0 < l := Real.rpow_pos_of_pos hupos _
    have hl1 : l ≤ 1 := Real.rpow_le_one hu0 hu1.le (by norm_num)
    have hl4 : l ^ 4 = u := by
      rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul hu0]
      norm_num
    have h := hkey l hl0 hl1
    have hBl : Bm / l ^ 3 * u = Bm * l := by
      rw [← hl4]
      field_simp
    rw [hBl] at h
    linarith

/-- Fixed-shift threshold comparison (used in place of the paper's MOO (28), see the module
docstring): `Pr_X[q(X) ≥ 1/3] ≥ Pr_x[q(x) ≥ 2/3] - C₀ (B^k τ)^{1/4}`, and symmetrically for
`≤ -1/3` vs `≤ -2/3`. -/
theorem invariance_threshold_shift :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ B : ℝ, 0 < B ∧
      ∀ (n k : ℕ) (q : MultilinearPoly n) (τ : ℝ), q.hasDegreeAtMost k →
        ∑ S, q.coeff S ^ 2 ≤ 1 → 0 ≤ τ → (∀ i, polyInf q i ≤ τ) →
        Cube.avg (fun x : PM n => if 2 / 3 ≤ q.eval (toReal x) then (1 : ℝ) else 0) -
            C₀ * (B ^ k * τ) ^ (1 / 4 : ℝ) ≤ (_root_.gaussianPi n).real {X | 1 / 3 ≤ q.eval X} ∧
        Cube.avg (fun x : PM n => if q.eval (toReal x) ≤ -(2 / 3) then (1 : ℝ) else 0) -
            C₀ * (B ^ k * τ) ^ (1 / 4 : ℝ) ≤ (_root_.gaussianPi n).real {X | q.eval X ≤ -(1 / 3)} := by
  obtain ⟨Ms, hMs, hthr⟩ := threshold_sqrt
  set K := Invariance.FKMW.CubeGaussian.replaceOnK (1 / 2 : ℝ) with hKdef
  have hK1 : 1 ≤ K := Invariance.FKMW.CubeGaussian.one_le_replaceOnK _
  refine ⟨Ms + 1, by linarith, (4 * K) ^ 2, by positivity, fun n k q τ hq hc hτ0 hτ => ?_⟩
  set u := ((4 * K) ^ 2) ^ k * τ with hu
  have hu0 : 0 ≤ u := by positivity
  -- the `√τ` rate is dominated by the stated `(B^k τ)^{1/4}` rate, or the bound is trivial
  have hrate : 1 ≤ (Ms + 1) * u ^ (1 / 4 : ℝ) ∨
      Ms * (K ^ k * (Real.sqrt τ * k)) ≤ (Ms + 1) * u ^ (1 / 4 : ℝ) := by
    rcases le_total 1 u with h1 | h1
    · left
      have := Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      nlinarith
    · right
      have hsq : Real.sqrt u = (4 * K) ^ k * Real.sqrt τ := by
        rw [hu, Real.sqrt_mul (by positivity), ← pow_mul, mul_comm 2 k, pow_mul,
          Real.sqrt_sq (by positivity)]
      have hsu : Real.sqrt u ≤ u ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge' hu0 h1 (by norm_num) (by norm_num)
      have hk4 : (k : ℝ) ≤ 4 ^ k := by
        have : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
        exact this.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
      have hE : K ^ k * (Real.sqrt τ * k) ≤ Real.sqrt u := by
        rw [hsq, mul_pow]
        have := mul_le_mul_of_nonneg_left hk4 (by positivity : (0 : ℝ) ≤ K ^ k * Real.sqrt τ)
        nlinarith
      have hr0 : 0 ≤ u ^ (1 / 4 : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (hE.trans hsu) hMs]
  have hfin : ∀ (a P : ℝ), a ≤ 1 → 0 ≤ P → a - Ms * (K ^ k * (Real.sqrt τ * k)) ≤ P →
      a - (Ms + 1) * u ^ (1 / 4 : ℝ) ≤ P := by
    intro a P ha hP h
    rcases hrate with h1 | h1 <;> linarith
  constructor
  · refine hfin _ _ ?_ measureReal_nonneg (hthr n k q τ hq hc hτ)
    calc _ ≤ Cube.avg (fun _ : PM n => (1 : ℝ)) :=
          Cube.avg_le_avg fun x => by split_ifs <;> norm_num
      _ = 1 := avg_const' 1
  · have h := hthr n k (negPoly q) τ (negPoly_hasDegreeAtMost hq)
      (by simpa [negPoly_coeff_sq] using hc) (fun i => (polyInf_negPoly q i).trans_le (hτ i))
    have hset : {X : Fin n → ℝ | 1 / 3 ≤ (negPoly q).eval X} = {X | q.eval X ≤ -(1 / 3)} := by
      ext X; simp only [Set.mem_ofPred_eq, negPoly_eval]; constructor <;> intro h <;> linarith
    have havg : Cube.avg (fun x : PM n =>
        if 2 / 3 ≤ (negPoly q).eval (toReal x) then (1 : ℝ) else 0) =
        Cube.avg (fun x : PM n => if q.eval (toReal x) ≤ -(2 / 3) then (1 : ℝ) else 0) := by
      congr 1; funext x; rw [negPoly_eval]
      split_ifs <;> first | rfl | (exfalso; linarith)
    rw [hset, havg] at h
    refine hfin _ _ ?_ measureReal_nonneg h
    calc _ ≤ Cube.avg (fun _ : PM n => (1 : ℝ)) :=
          Cube.avg_le_avg fun x => by split_ifs <;> norm_num
      _ = 1 := avg_const' 1

/-- `𝔼_X ξ(g(X)) = 𝔼_X (h(X) - g(X))²` with `h = sgn ∘ g`. -/
theorem gauss_xi_eq (q : MultilinearPoly n) :
    ∫ X, xi (q.eval X) ∂_root_.gaussianPi n =
      ∫ X, ((if 0 ≤ q.eval X then (1 : ℝ) else -1) - q.eval X) ^ 2 ∂_root_.gaussianPi n := by
  congr 1; funext X; unfold xi; ring

/-- `𝔼(h - g)² ≥ W^{>k}[h]` for `deg g ≤ k` (Hermite tail is the best `L²` error of degree `≤ k`). -/
theorem hermiteTail_le_gauss_dist (k : ℕ) (q : MultilinearPoly n) (hq : q.hasDegreeAtMost k)
    (h : (Fin n → ℝ) → ℝ) (hmeas : Measurable h) (hb : ∀ X, h X = 1 ∨ h X = -1) :
    hermiteTail n h k ≤ ∫ X, (h X - q.eval X) ^ 2 ∂_root_.gaussianPi n := by
  exact InvTools.gaussian_tail_lower' q hq h hmeas hb

/-- If `Pr[g(X) ≥ 0] ≥ v` and `Pr[g(X) < 0] ≥ v` then `Var[sgn ∘ g] ≥ 2v` (`v ∈ [0, ½]`). -/
theorem gaussVar_sign_ge (q : MultilinearPoly n) (v : ℝ) (hv : 0 ≤ v)
    (hpos : v ≤ (_root_.gaussianPi n).real {X | 0 ≤ q.eval X})
    (hneg : v ≤ (_root_.gaussianPi n).real {X | q.eval X < 0}) :
    2 * v ≤ gaussVar n (fun X => if 0 ≤ q.eval X then 1 else -1) := by
  set A : Set (Fin n → ℝ) := {X | 0 ≤ q.eval X} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const q.measurable_eval
  set p := (_root_.gaussianPi n).real A with hp
  have hcompl : {X | q.eval X < 0} = Aᶜ := by ext X; simp [hA, not_le]
  rw [hcompl, measureReal_compl hAm, probReal_univ] at hneg
  have hfun : (fun X => if 0 ≤ q.eval X then (1 : ℝ) else -1) =
      fun X => 2 * A.indicator 1 X - 1 := by
    funext X; by_cases h : 0 ≤ q.eval X <;> norm_num [hA, h]
  have hsq : (fun X => (if 0 ≤ q.eval X then (1 : ℝ) else -1) ^ 2) = fun _ => (1 : ℝ) := by
    funext X; split_ifs <;> norm_num
  have hint : ∫ X, (if 0 ≤ q.eval X then (1 : ℝ) else -1) ∂_root_.gaussianPi n = 2 * p - 1 := by
    have hI : Integrable (fun X => A.indicator (1 : (Fin n → ℝ) → ℝ) X) (_root_.gaussianPi n) :=
      (integrable_const (1 : ℝ)).indicator hAm
    rw [hfun, integral_sub (hI.const_mul 2) (integrable_const _), integral_const_mul,
      integral_indicator_one hAm]
    simp [hp]
  unfold gaussVar
  rw [hsq, hint]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hp0 : v ≤ p := hpos
  rcases le_total p (1 / 2) with h | h <;> nlinarith

/-! ### Steps of the proof of Theorem 3.2 (via the smooth surrogate `phi`) -/

lemma Wgt_nonneg (k : ℕ) (f : PM n → ℝ) : 0 ≤ Wgt k f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma var_nonneg' (f : PM n → ℝ) : 0 ≤ Cube.var f := by
  rw [Cube.var_fourier]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- For `±1`-valued `f` and `b = ±1`: `Var[f]/4 ≤ Pr[f = b]`. -/
lemma var_div_four_le_prob {f : PM n → ℝ} (hf : IsBooleanValued f) {b : ℝ}
    (hb : b = 1 ∨ b = -1) :
    Cube.var f / 4 ≤ Cube.avg (fun x => if f x = b then (1 : ℝ) else 0) ∧ Cube.var f ≤ 1 := by
  have hb2 : b ^ 2 = 1 := by rcases hb with rfl | rfl <;> norm_num
  set p := Cube.avg (fun x => if f x = b then (1 : ℝ) else 0)
  have hpt : f = fun x => b * (2 * (if f x = b then (1 : ℝ) else 0) - 1) := by
    funext x
    by_cases h : f x = b
    · simp [h]; ring
    · simp only [h, ite_false]
      rcases hf x with h1 | h1 <;> rcases hb with rfl | rfl <;> simp_all
  have hmean : Cube.avg f = b * (2 * p - 1) := by
    conv_lhs => rw [hpt]
    rw [avg_const_mul']
    have := avg_sub' (fun x => 2 * (if f x = b then (1 : ℝ) else 0)) (fun _ => 1)
    rw [avg_const_mul', avg_const'] at this
    rw [this]
  have hip : Cube.ip f f = 1 := by
    unfold Cube.ip
    rw [← avg_sq_of_bool hf]
    congr 1; funext x; ring
  have hvar : Cube.var f = 1 - (2 * p - 1) ^ 2 := by
    unfold Cube.var
    rw [hip, hmean]
    nlinarith [hb2]
  constructor
  · rw [hvar]; nlinarith [sq_nonneg p]
  · rw [hvar]; nlinarith [sq_nonneg (2 * p - 1)]

/-- Cube side of the variance comparison: if `q'(x) = b · g(x)` (`b = ±1`, `g = f^{≤k}`), then
`Pr_x[q'(x) ≥ 2/3] ≥ Var[f]/4 - 9 W^{>k}[f]`. -/
lemma side_bound {f : PM n → ℝ} (hf : IsBooleanValued f) (k : ℕ) {b : ℝ}
    (hb : b = 1 ∨ b = -1) (q' : MultilinearPoly n)
    (hq' : ∀ x, q'.eval (toReal x) = b * (lowPoly k f).eval (toReal x)) :
    Cube.var f / 4 - 9 * Wgt k f ≤
      Cube.avg (fun x : PM n => if 2 / 3 ≤ q'.eval (toReal x) then (1 : ℝ) else 0) := by
  have hb2 : b ^ 2 = 1 := by rcases hb with rfl | rfl <;> norm_num
  have hp := (var_div_four_le_prob hf hb).1
  have hpt : ∀ x : PM n, (1 / 9 : ℝ) * ((if f x = b then (1 : ℝ) else 0) -
      (if 2 / 3 ≤ q'.eval (toReal x) then (1 : ℝ) else 0)) ≤
      (f x - (lowPoly k f).eval (toReal x)) ^ 2 := by
    intro x
    rw [hq' x]
    set t := (lowPoly k f).eval (toReal x)
    by_cases h1 : f x = b
    · by_cases h2 : 2 / 3 ≤ b * t
      · simp only [h1, h2, ite_true]; nlinarith [sq_nonneg (b - t)]
      · simp only [h1, h2, ite_true, ite_false]
        have : (b - t) ^ 2 = (1 - b * t) ^ 2 := by nlinarith [hb2]
        rw [this]; nlinarith
    · simp only [h1, ite_false]
      split_ifs <;> nlinarith [sq_nonneg (f x - t)]
  have hW := Cube.avg_le_avg hpt
  rw [← Wgt_eq_avg, avg_const_mul', avg_sub'] at hW
  linarith

open InvTools in
/-- Gaussian side: with `g = f^{≤k}`, `h = sgn ∘ g` and `rr t = 1/(1+t²)`,
`W^{>k}[h] ≤ 𝔼(h - g)² ≤ 𝔼 phi(g) ≤ 2 W^{>k}[f] + 4 |𝔼_X rr(g) - 𝔼_x rr(g)|`. -/
lemma hermiteTail_sign_le {f : PM n → ℝ} (hf : IsBooleanValued f) (k : ℕ) :
    hermiteTail n (fun X => if 0 ≤ (lowPoly k f).eval X then 1 else -1) k ≤
      2 * Wgt k f + 4 * |∫ X, rr ((lowPoly k f).eval X) ∂_root_.gaussianPi n -
        Cube.avg (fun x : PM n => rr ((lowPoly k f).eval (toReal x)))| := by
  set g := lowPoly k f
  have hmeas : Measurable (fun X => if 0 ≤ g.eval X then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_le measurable_const g.measurable_eval) measurable_const
      measurable_const
  have hb : ∀ X, (fun X => if 0 ≤ g.eval X then (1 : ℝ) else -1) X = 1 ∨
      (fun X => if 0 ≤ g.eval X then (1 : ℝ) else -1) X = -1 := fun X => by
    dsimp only; split_ifs <;> simp
  have h1 := hermiteTail_le_gauss_dist k g (lowPoly_hasDegreeAtMost k f) _ hmeas hb
  beta_reduce at h1
  have hrr : Integrable (fun X => rr (g.eval X)) (_root_.gaussianPi n) :=
    Integrable.of_bound (contDiff_rr.continuous.measurable.comp g.measurable_eval).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact abs_rr_le _)
  have hsq : Integrable (fun X => g.eval X ^ 2) (_root_.gaussianPi n) := by
    simpa [sq] using Gaussian.Multilinear.integrable_eval_mul_eval g g
  have hphi_int : Integrable (fun X => phi (g.eval X)) (_root_.gaussianPi n) := by
    unfold phi; exact (hsq.sub (integrable_const 3)).add (hrr.const_mul 4)
  have h2 : ∫ X, ((if 0 ≤ g.eval X then (1 : ℝ) else -1) - g.eval X) ^ 2 ∂_root_.gaussianPi n ≤
      ∫ X, phi (g.eval X) ∂_root_.gaussianPi n :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun X => sq_nonneg _) hphi_int
      (Filter.Eventually.of_forall fun X => sub_sgn_sq_le_phi _)
  have hval : ∫ X, g.eval X ^ 2 ∂_root_.gaussianPi n = ∑ S, g.coeff S ^ 2 := by
    have := Gaussian.Multilinear.gaussianMean_eval_sq g
    simpa [sq] using this
  have h3 : ∫ X, phi (g.eval X) ∂_root_.gaussianPi n =
      ∑ S, g.coeff S ^ 2 - 3 + 4 * ∫ X, rr (g.eval X) ∂_root_.gaussianPi n := by
    have hA3 : Integrable (fun X => g.eval X ^ 2 - 3) (_root_.gaussianPi n) :=
      hsq.sub (integrable_const 3)
    have hB4 : Integrable (fun X => 4 * rr (g.eval X)) (_root_.gaussianPi n) := hrr.const_mul 4
    unfold phi
    rw [integral_add hA3 hB4, integral_sub hsq (integrable_const 3), integral_const_mul, hval]
    simp
  have h4 : Cube.avg (fun x : PM n => phi (g.eval (toReal x))) =
      ∑ S, g.coeff S ^ 2 - 3 + 4 * Cube.avg (fun x : PM n => rr (g.eval (toReal x))) := by
    unfold phi
    rw [avg_add' (fun x => g.eval (toReal x) ^ 2 - 3) (fun x => 4 * rr (g.eval (toReal x))),
      avg_sub' (fun x => g.eval (toReal x) ^ 2) (fun _ => 3), avg_const', avg_const_mul',
      avg_lowPoly_sq]
  have h5 : Cube.avg (fun x : PM n => phi (g.eval (toReal x))) ≤ 2 * Wgt k f := by
    rw [Wgt_eq_avg, ← avg_const_mul']
    exact Cube.avg_le_avg fun x => phi_le_two_mul_sq_of_pm (hf x) _
  have h6 := le_abs_self (∫ X, rr (g.eval X) ∂_root_.gaussianPi n -
    Cube.avg (fun x : PM n => rr (g.eval (toReal x))))
  linarith

/-- The constant bookkeeping of Theorem 3.2: with `D = 4K·max(1, 4A/c)`,
`A · K^k · √(V⁵ D^{-2k}) · k ≤ c V / (4√k)` for `0 ≤ V ≤ 1`, `k ≥ 1`, `K ≥ 1`. -/
lemma arith_choice (A c K V : ℝ) (k : ℕ) (hk : 1 ≤ k) (hA : 0 ≤ A) (hc : 0 < c) (hK : 1 ≤ K)
    (hV0 : 0 ≤ V) (hV1 : V ≤ 1) :
    A * (K ^ k * (Real.sqrt (V ^ 5 * (((4 * K * max 1 (4 * A / c)) ^ 2) ^ k)⁻¹) * k)) ≤
      c * V / (4 * Real.sqrt k) := by
  set L := max 1 (4 * A / c) with hLdef
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLA : 4 * A ≤ c * L := by
    have := le_max_right 1 (4 * A / c)
    rw [div_le_iff₀ hc] at this; linarith
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < L := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs1 : 1 ≤ Real.sqrt k := by rw [Real.one_le_sqrt]; exact hk1
  -- `√(V⁵ D^{-2k}) ≤ V / D^k`
  have hD : 0 < 4 * K * L := by positivity
  have hsqrt : Real.sqrt (V ^ 5 * (((4 * K * L) ^ 2) ^ k)⁻¹) ≤ V * ((4 * K * L) ^ k)⁻¹ := by
    rw [Real.sqrt_mul (by positivity), ← pow_mul, mul_comm 2 k, pow_mul, Real.sqrt_inv,
      Real.sqrt_sq (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc Real.sqrt (V ^ 5) ≤ Real.sqrt (V ^ 2) :=
          Real.sqrt_le_sqrt (pow_le_pow_of_le_one hV0 hV1 (by norm_num))
      _ = V := Real.sqrt_sq hV0
  -- `k √k ≤ 4^k`
  have hkk : (k : ℝ) * Real.sqrt k ≤ 4 ^ k := by
    have h2k : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
    have hsk : Real.sqrt k ≤ k := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    calc (k : ℝ) * Real.sqrt k ≤ 2 ^ k * 2 ^ k :=
          mul_le_mul h2k (hsk.trans h2k) (Real.sqrt_nonneg _) (by positivity)
      _ = 4 ^ k := by rw [← mul_pow]; norm_num
  have hLk : L ≤ L ^ k := le_self_pow₀ hL1 (by omega)
  have hpow : (4 * K * L) ^ k = K ^ k * (4 * L) ^ k := by rw [← mul_pow]; ring_nf
  have hmain : 4 * A * (k * Real.sqrt k) ≤ c * (4 * L) ^ k := by
    calc 4 * A * (k * Real.sqrt k) ≤ c * L * 4 ^ k :=
          mul_le_mul hLA hkk (by positivity) (by positivity)
      _ ≤ c * (4 ^ k * L ^ k) := by nlinarith [mul_le_mul_of_nonneg_left hLk (by positivity :
          (0 : ℝ) ≤ c * 4 ^ k)]
      _ = c * (4 * L) ^ k := by rw [mul_pow]
  calc A * (K ^ k * (Real.sqrt (V ^ 5 * (((4 * K * L) ^ 2) ^ k)⁻¹) * k))
      ≤ A * (K ^ k * (V * ((4 * K * L) ^ k)⁻¹ * k)) := by gcongr
    _ = V * (A * k / (4 * L) ^ k) := by
        rw [hpow]; field_simp
    _ ≤ V * (c / (4 * Real.sqrt k)) := by
        refine mul_le_mul_of_nonneg_left ?_ hV0
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hmain]
    _ = c * V / (4 * Real.sqrt k) := by ring

/-- **Theorem 3.2.** There are universal `C, c > 0` such that for every integer `k ≥ 2` and
Boolean-valued `f` with `Inf_i^{≤k}[f] ≤ Var[f]^5 · C^{-k}` for all `i`,
`W^{>k}[f] ≥ c · Var[f] / √k`. -/
theorem Wgt_ge_of_InfLe :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n k : ℕ) (f : PM n → ℝ), 2 ≤ k → IsBooleanValued f →
        (∀ i, InfLe k i f ≤ Cube.var f ^ 5 * (C ^ k)⁻¹) →
        c * Cube.var f / Real.sqrt k ≤ Wgt k f := by
  obtain ⟨c0, hc0, h29⟩ := Gaussian.KindlerODonnell.hermiteTail_ge
  obtain ⟨Ms, hMs, hthr⟩ := threshold_sqrt
  set c29 := min c0 1 with hc29
  have hc29pos : 0 < c29 := lt_min hc0 one_pos
  have hc29le : c29 ≤ 1 := min_le_right _ _
  set K := Invariance.FKMW.CubeGaussian.replaceOnK (1 / 2 : ℝ) with hKdef
  have hK1 : 1 ≤ K := Invariance.FKMW.CubeGaussian.one_le_replaceOnK _
  set A := 2 * Ms + 192 with hAdef
  set D := 4 * K * max 1 (4 * A / c29) with hDdef
  have hD0 : 0 < D := by
    have : 1 ≤ max 1 (4 * A / c29) := le_max_left _ _
    positivity
  refine ⟨D ^ 2, by positivity, c29 / 80, by positivity, fun n k f hk hf hinf => ?_⟩
  set V := Cube.var f with hVdef
  set W := Wgt k f with hWdef
  set g := lowPoly k f with hgdef
  have hV0 : 0 ≤ V := var_nonneg' f
  have hV1 : V ≤ 1 := (var_div_four_le_prob hf (Or.inl rfl)).2
  have hW0 : 0 ≤ W := Wgt_nonneg k f
  set κ := V ^ 5 * ((D ^ 2) ^ k)⁻¹ with hκ
  set E := K ^ k * (Real.sqrt κ * k) with hE
  have hE0 : 0 ≤ E := by positivity
  have hdeg := lowPoly_hasDegreeAtMost k f
  have hc := sum_coeff_sq_lowPoly_le hf k
  have hτ : ∀ i, polyInf g i ≤ κ := fun i => (polyInf_lowPoly k f i).trans_le (hinf i)
  -- thresholds, both signs
  have hpos := hthr n k g κ hdeg hc hτ
  have hneg := hthr n k (negPoly g) κ (negPoly_hasDegreeAtMost hdeg)
    (by simpa [negPoly_coeff_sq] using hc) (fun i => (polyInf_negPoly g i).trans_le (hτ i))
  have hs1 := side_bound hf k (Or.inl rfl) g (fun x => by rw [one_mul])
  have hs2 := side_bound hf k (Or.inr rfl) (negPoly g) (fun x => by rw [negPoly_eval]; ring)
  set v := V / 4 - 9 * W - Ms * E with hv
  have hP1 : v ≤ (_root_.gaussianPi n).real {X | 0 ≤ g.eval X} := by
    refine le_trans (by linarith) (le_trans hpos (measureReal_mono ?_))
    intro X hX; simp only [Set.mem_ofPred_eq] at hX ⊢; linarith
  have hP2 : v ≤ (_root_.gaussianPi n).real {X | g.eval X < 0} := by
    refine le_trans (by linarith) (le_trans hneg (measureReal_mono ?_))
    intro X hX; simp only [Set.mem_ofPred_eq, negPoly_eval] at hX ⊢; linarith
  set h : (Fin n → ℝ) → ℝ := fun X => if 0 ≤ g.eval X then 1 else -1 with hh
  have hvar0 : 0 ≤ gaussVar n h := by
    have := gaussVar_sign_ge g 0 le_rfl measureReal_nonneg measureReal_nonneg
    linarith
  have hvar : 2 * v ≤ gaussVar n h := by
    rcases le_total 0 v with h0 | h0
    · exact gaussVar_sign_ge g v h0 hP1 hP2
    · linarith
  have hmeas : Measurable h :=
    Measurable.ite (measurableSet_le measurable_const g.measurable_eval) measurable_const
      measurable_const
  have hbool : Gaussian.KindlerODonnell.IsBooleanValued h := fun X => by
    simp only [hh]; split_ifs <;> simp
  have hH := h29 n k h hmeas hbool
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < k))
  have hH' : c29 * gaussVar n h / Real.sqrt k ≤ hermiteTail n h k := by
    refine le_trans ?_ hH
    gcongr
    exact min_le_left _ _
  have hup := hermiteTail_sign_le hf k
  have hΔ := InvTools.smooth_invariance_half g hdeg hc κ
    (fun i => (derivEnergy_eq_polyInf g i).trans_le (hτ i)) InvTools.contDiff_rr 1 2 8 48
    InvTools.abs_rr_le InvTools.abs_deriv_rr_le InvTools.abs_iteratedDeriv_two_rr_le
    InvTools.abs_iteratedDeriv_three_rr_le
  change |_ - Cube.avg (fun x : PM n => InvTools.rr (g.eval (toReal x)))| ≤ _ at hΔ
  have harith := arith_choice A c29 K V k (by omega) (by positivity) hc29pos hK1 hV0 hV1
  rw [← hDdef] at harith
  change A * E ≤ c29 * V / (4 * Real.sqrt k) at harith
  have hchain : c29 * (2 * v) / Real.sqrt k ≤ 2 * W + 4 * (48 * E) := by
    calc c29 * (2 * v) / Real.sqrt k ≤ c29 * gaussVar n h / Real.sqrt k := by gcongr
      _ ≤ hermiteTail n h k := hH'
      _ ≤ _ := hup
      _ ≤ 2 * W + 4 * (48 * E) := by gcongr
  set s := Real.sqrt k with hs
  have hs1 : 1 ≤ s := by rw [hs, Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ k)
  rw [div_le_iff₀ hsk] at hchain
  rw [le_div_iff₀ (by positivity)] at harith
  rw [div_le_iff₀ hsk]
  have hcW : c29 * W ≤ W * s := by
    have := mul_le_mul_of_nonneg_left (hc29le.trans hs1) hW0
    linarith
  have hcE : c29 * (Ms * E) ≤ Ms * E * s := by
    have := mul_le_mul_of_nonneg_left (hc29le.trans hs1) (mul_nonneg hMs hE0)
    linarith
  rw [hv] at hchain
  rw [hAdef] at harith
  linarith

end Cube
end Gaussian.KindlerODonnell
