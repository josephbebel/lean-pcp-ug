import Grassmann.NonExpanding.Level1.Moments
import Grassmann.NonExpanding.ApproxProjections
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Improved results for the first level (TR17-094 §6)

This file formalizes §6 of Dinur, Khot, Kindler, Minzer and Safra, *On Non-Optimally Expanding
Sets in Grassmann Graphs* (ECCC TR17-094), which upgrades Theorem 3.3's threshold
`η ≳ δ^{4/3}` to `η ≳ δ^{2-ε}` (Theorem 3.5); by Theorem 3.6 this is essentially optimal.

* §6.1 transfers the moment estimates from the exact `F_{=r}` to the approximate `F_{≈r}`
  (Claims 6.1, 6.2 and Lemmas 6.3, 6.4), at the price of the `O(2^{13ℓ⁴ - k/2})` error of
  Theorem 2.25;
* §6.2 proves the Fourier-analytic Lemma 6.5, a generalization of
  `|E_{x,y}[f(x)f(y)f(x+y)]| ≤ ‖f̂‖_∞ ‖f‖₂²`, bounding a `2m`-fold correlation along an
  arbitrary binary matrix `M` of rank `r` by `‖f‖_∞^{2m-s-r} ‖f̂‖_∞^{s-r} ‖f‖₂^{2r}`;
* §6.3 expands `E_L[F_{≈1}[L]^{2m}]` with `m = ⌈2/ε⌉` by the number `s` of linearly
  independent points, applies Lemma 6.5 to each shape, and compares with Lemma 6.4's lower
  bound.  The greedy pivot decomposition of a tuple and its coordinate matrix (the shape)
  make this expansion an exact partition.
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section Improved

variable [Fintype V] [DecidableEq V]

/-- The pointwise AM–GM behind the `L²` perturbation step in the proof of Lemma 6.3:
`(u + v)² ≤ (1+t)u² + (1+1/t)v²` for `t > 0`, since `t·((1+t)u² + (1+1/t)v² - (u+v)²)`
is `(t·u - v)²`. -/
theorem sq_add_le_amgm {u v t : ℝ} (ht : 0 < t) :
    (u + v) ^ 2 ≤ (1 + t) * u ^ 2 + (1 + 1 / t) * v ^ 2 := by
  have hid : t * ((1 + t) * u ^ 2 + (1 + 1 / t) * v ^ 2 - (u + v) ^ 2) = (t * u - v) ^ 2 := by
    field_simp
    ring
  nlinarith [sq_nonneg (t * u - v), ht, hid]

omit [DecidableEq V] in
/-- Averaging `sq_add_le_amgm`: `‖u + v‖₂² ≤ (1+t)‖u‖₂² + (1+1/t)‖v‖₂²`. -/
theorem grNormSq_add_le_amgm (u v : GrVertex ell V → ℝ) {t : ℝ} (ht : 0 < t) :
    grNormSq (fun L => u L + v L)
      ≤ (1 + t) * grNormSq u + (1 + 1 / t) * grNormSq v := by
  classical
  have hsum : ∑ L : GrVertex ell V, (u L + v L) * (u L + v L)
      ≤ ∑ L : GrVertex ell V, ((1 + t) * (u L * u L) + (1 + 1 / t) * (v L * v L)) := by
    refine Finset.sum_le_sum fun L _ => ?_
    have h := sq_add_le_amgm (u := u L) (v := v L) ht
    nlinarith [h]
  have hN : (0 : ℝ) ≤ (Fintype.card (GrVertex ell V) : ℝ) := Nat.cast_nonneg _
  unfold grNormSq grInner Probability.avg
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rcases eq_or_lt_of_le hN with h0 | hpos
  · rw [← h0]
    simp
  · rw [div_le_iff₀ hpos]
    have hrhs : ((1 + t) * ((∑ L : GrVertex ell V, u L * u L) / (Fintype.card (GrVertex ell V) : ℝ))
        + (1 + 1 / t) * ((∑ L : GrVertex ell V, v L * v L)
          / (Fintype.card (GrVertex ell V) : ℝ))) * (Fintype.card (GrVertex ell V) : ℝ)
        = (1 + t) * (∑ L : GrVertex ell V, u L * u L)
          + (1 + 1 / t) * (∑ L : GrVertex ell V, v L * v L) := by
      field_simp
    rw [hrhs]
    exact hsum

omit [DecidableEq V] in
/-- **TR17-094 Claim 6.1**.  For `r ≤ ℓ`, `1 ≤ ℓ`, `27ℓ⁴ ≤ k` and Boolean `F`,
`|E_L[F_{≈r}[L]²] - η| ≤ 3·2^{13ℓ⁴}/2^{⌊k/2⌋}`, where `η = W^{=r}[F]`.

The paper's `O(·)` is made explicit with the constant `3`; no constant smaller than `3`
follows from Theorem 2.25's `‖F_{=r} - F_{≈r}‖₂² ≤ 2^{26ℓ⁴-k}` alone (the cross term already
costs `2ε`).

Writing `ε = 2^{13ℓ⁴-⌊k/2⌋}`, Theorem 2.25 gives `‖F_{=r} - F_{≈r}‖₂² ≤ ε²` because
`2⌊k/2⌋ ≤ k`, and `27ℓ⁴ ≤ k` gives `ε ≤ 1`.  Both directions then come from the
square-root-free `grNormSq_add_le_amgm` at `t = ε`. -/
theorem claim61 {r : ℕ} (hr : r ≤ ell) (hell : 1 ≤ ell)
    (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta : ℝ} (heta : levelWeight Fc r = eta) :
    |Probability.avg (fun L => FApprox ell F r L ^ 2) - eta|
      ≤ 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by
  classical
  set k := Module.finrank F2 V with hkdef
  set eps : ℝ := (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (k / 2) with hepsdef
  have hepspos : (0 : ℝ) < eps := by rw [hepsdef]; positivity
  -- `13ℓ⁴ ≤ ⌊k/2⌋`, so `ε ≤ 1`.
  have hhalf : 13 * ell ^ 4 ≤ k / 2 := by
    have h : 27 * ell ^ 4 ≤ k := hk
    omega
  have heps1 : eps ≤ 1 := by
    rw [hepsdef, div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hhalf
  -- `‖F_{=r} - F_{≈r}‖₂² ≤ ε²`.
  have hbnd : ∀ L, |F L| ≤ 1 := fun L => by
    rcases hbool L with h | h <;> rw [h] <;> norm_num
  have hk13 : 13 * ell ^ 2 + 1 ≤ k := by
    have h1 : 1 ≤ ell ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h3 : ell ^ 2 ≤ ell ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h : 27 * ell ^ 4 ≤ k := hk
    linarith [h3, h1, h]
  have hD : grNormSq (fun L => Fc r L - FApprox ell F r L) ≤ eps ^ 2 := by
    have h := theorem225 (V := V) (ell := ell) (i := r) hr hell hk13 F 1 hbnd Fc hFc.1
    rw [one_pow, mul_one] at h
    refine le_trans h ?_
    have e1 : eps ^ 2 = (2 : ℝ) ^ (26 * ell ^ 4) / (2 : ℝ) ^ (2 * (k / 2)) := by
      rw [hepsdef, div_pow, ← pow_mul, ← pow_mul,
        show 13 * ell ^ 4 * 2 = 26 * ell ^ 4 from by ring,
        show k / 2 * 2 = 2 * (k / 2) from by ring]
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmono : (2 : ℝ) ^ (2 * (k / 2)) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [hmono, pow_pos (show (0 : ℝ) < 2 by norm_num) (26 * ell ^ 4)]
  -- `0 ≤ η ≤ 1`.
  have he0 : (0 : ℝ) ≤ eta := heta ▸ levelWeight_nonneg Fc r
  have he1 : eta ≤ 1 := by
    have hsum : levelWeight Fc r ≤ grNormSq F := by
      rw [← sum_levelWeight F Fc hFc]
      exact Finset.single_le_sum (fun i _ => levelWeight_nonneg Fc i)
        (Finset.mem_range.mpr (by omega))
    have hnorm : grNormSq F = grMu F := grNormSq_eq_grMu_of_bool hbool
    have hmu : |grMu F| ≤ 1 := abs_avg_le (by norm_num) hbnd
    rw [heta] at hsum
    rw [hnorm] at hsum
    linarith [(abs_le.mp hmu).2]
  -- Both directions of the comparison, from AM–GM at `t = ε`.
  have hA : grNormSq (Fc r) = eta := heta ▸ rfl
  have hB : Probability.avg (fun L => FApprox ell F r L ^ 2) = grNormSq (FApprox ell F r) := by
    unfold grNormSq grInner
    exact congrArg _ (funext fun L => sq (FApprox ell F r L))
  have hup : grNormSq (FApprox ell F r) ≤ eta + 3 * eps := by
    have h := grNormSq_add_le_amgm (V := V) (ell := ell) (Fc r)
      (fun L => FApprox ell F r L - Fc r L) hepspos
    have hrw : grNormSq (fun L => Fc r L + (FApprox ell F r L - Fc r L))
        = grNormSq (FApprox ell F r) := by
      unfold grNormSq grInner
      exact congrArg _ (funext fun L => by ring)
    have hDs : grNormSq (fun L => FApprox ell F r L - Fc r L) ≤ eps ^ 2 := by
      refine le_trans (le_of_eq ?_) hD
      unfold grNormSq grInner
      exact congrArg _ (funext fun L => by ring)
    rw [hrw, hA] at h
    have hinv : (1 + 1 / eps) * grNormSq (fun L => FApprox ell F r L - Fc r L)
        ≤ (1 + 1 / eps) * eps ^ 2 :=
      mul_le_mul_of_nonneg_left hDs (by positivity)
    have hval : (1 + 1 / eps) * eps ^ 2 = eps ^ 2 + eps := by field_simp
    nlinarith [h, hinv, hval ▸ hinv, he0, he1, hepspos, heps1]
  have hlow : eta ≤ grNormSq (FApprox ell F r) + 3 * eps := by
    have h := grNormSq_add_le_amgm (V := V) (ell := ell) (FApprox ell F r)
      (fun L => Fc r L - FApprox ell F r L) hepspos
    have hrw : grNormSq (fun L => FApprox ell F r L + (Fc r L - FApprox ell F r L))
        = grNormSq (Fc r) := by
      unfold grNormSq grInner
      exact congrArg _ (funext fun L => by ring)
    rw [hrw, hA] at h
    have hinv : (1 + 1 / eps) * grNormSq (fun L => Fc r L - FApprox ell F r L)
        ≤ (1 + 1 / eps) * eps ^ 2 :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    have hval : (1 + 1 / eps) * eps ^ 2 = eps ^ 2 + eps := by field_simp
    have hBnn : (0 : ℝ) ≤ grNormSq (FApprox ell F r) := grNormSq_nonneg _
    nlinarith [h, hinv, hval ▸ hinv, he0, he1, hepspos, heps1, hBnn]
  have h3e : 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (k / 2) = 3 * eps := by
    rw [hepsdef]; ring
  rw [hB, h3e, abs_le]
  exact ⟨by linarith [hlow], by linarith [hup]⟩

/-- The exponent arithmetic of Claim 6.2 with Lemma 5.1's constant:
`3ℓ² + 5ℓ + 3 + ℓ³ + 10ℓ⁴ ≤ 26ℓ⁴` for `ℓ ≥ 2`. -/
theorem claim62_exponent' {ell : ℕ} (hell : 2 ≤ ell) :
    3 * ell * ell + 5 * ell + 2 + (ell ^ 3 + 10 * ell ^ 4 + 1) ≤ 26 * ell ^ 4 := by
  have hsq : 3 * ell * ell = 3 * ell ^ 2 := by ring
  have h2 : ell ^ 2 ≤ ell ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : ell ^ 3 ≤ ell ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : ell ≤ ell ^ 4 := Nat.le_self_pow (by omega) ell
  have h0 : 1 ≤ ell ^ 4 := Nat.one_le_pow _ _ (by omega)
  omega

/-- The exponent arithmetic of Claim 6.2: `4ℓ² + 10ℓ⁴ + 1 ≤ 13ℓ⁴` for `ℓ ≥ 2`. -/
theorem claim62_exponent {ell : ℕ} (hell : 2 ≤ ell) :
    4 * ell ^ 2 + 10 * ell ^ 4 + 1 ≤ 13 * ell ^ 4 := by
  have h4 : 4 ≤ ell ^ 2 := by nlinarith [hell]
  have h44 : 4 * ell ^ 2 ≤ ell ^ 4 := by
    calc 4 * ell ^ 2 ≤ ell ^ 2 * ell ^ 2 := Nat.mul_le_mul_right _ h4
      _ = ell ^ 4 := by ring
  have h1 : 1 ≤ ell ^ 4 := Nat.one_le_pow _ _ (by omega)
  linarith

omit [DecidableEq V] in
/-- **TR17-094 Claim 6.2**.  For `1 ≤ r < ℓ`, `2 ≤ ℓ`, `27ℓ⁴ ≤ k` and Boolean `F`,
`|E_x[f_{≈r}²(x)] - η/[ℓ r]| ≤ 4·2^{13ℓ⁴}/2^{⌊k/2⌋}`, where `η = W^{=r}[F]`.

Lemma 5.1 at level `r`, with `‖f_{≈r}‖_∞ ≤ 2^{ℓ³}` from Claim A.1 and the zoom-in bound
`ε = 2^{10ℓ⁴-k}` from Lemma A.2, gives
`|‖F_{≈r}‖₂² - [ℓ r]·E_x[f_{≈r}²]| ≤ 2^{4rℓ}(ε + 2^{2ℓ³-k}) ≤ 2^{13ℓ⁴-k}`; Claim 6.1 says
`‖F_{≈r}‖₂²` is within `3·2^{13ℓ⁴-⌊k/2⌋}` of `η`; and `[ℓ r] ≥ 1` lets the two be divided.

**Erratum E63** (`Grassmann/NonExpanding/ERRATA.md`).  The printed statement has `[ℓ 1]` in the
denominator, but its own proof invokes Lemma 5.1, which produces `[ℓ r]`.  The two agree only
at `r = 1`.

**Explicit constant and added hypotheses.**  The `O(·)` is fixed at `4·2^{13ℓ⁴-⌊k/2⌋}` (Claim
6.1 alone accounts for `3` of that), and the hypotheses `2 ≤ ℓ` and `r < ℓ` are added: the
first is what makes `4ℓ² + 10ℓ⁴ + 1 ≤ 13ℓ⁴`, and at `r = ℓ` Definition 2.24 takes its
subtractive case, so `F_{≈ℓ}` is not the lift of `f_{≈ℓ}`. -/
theorem claim62 {r : ℕ} (hr : 1 ≤ r) (hrl : r < ell) (hell : 2 ≤ ell)
    (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta : ℝ} (heta : levelWeight Fc r = eta) :
    |Probability.avg (fun Lr : GrVertex r V => fApprox ell F r Lr ^ 2) - eta / (gauss2 ell r : ℝ)|
      ≤ 4 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by
  classical
  set g : GrVertex r V → ℝ := fApprox ell F r with hgdef
  set A : ℝ := Probability.avg (fun Lr : GrVertex r V => g Lr ^ 2) with hAdef
  have hbnd : ∀ L, |F L| ≤ 1 := fun L => by
    rcases hbool L with h | h <;> rw [h] <;> norm_num
  have hk5 : 5 * ell ^ 2 + 1 ≤ Module.finrank F2 V := by
    have h4 : 4 ≤ ell ^ 2 := by nlinarith [hell]
    have h44 : 4 * ell ^ 2 ≤ ell ^ 4 := by
      calc 4 * ell ^ 2 ≤ ell ^ 2 * ell ^ 2 := Nat.mul_le_mul_right _ h4
        _ = ell ^ 4 := by ring
    have h : 27 * ell ^ 4 ≤ Module.finrank F2 V := hk
    linarith
  -- The two inputs to Lemma 5.1.
  have hMg : ∀ Lr : GrVertex r V, |g Lr| ≤ (2 : ℝ) ^ (ell ^ 3) := by
    intro Lr
    refine le_trans (claimA1 F 1 zero_le_one hbnd r Lr) ?_
    rw [mul_one]
    exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 3)
  have hzoom : ∀ Lr1 : GrVertex (r - 1) V,
      |zoomIn r (Lr1 : Submodule F2 V) g| ≤ (2 : ℝ) ^ (10 * ell ^ 4) / (2 : ℝ) ^ Module.finrank F2 V := by
    intro Lr1
    have h := lemmaA2 hr (le_of_lt hrl) hk5 F 1 hbnd Lr1
    rwa [mul_one] at h
  have h51 := lemma51 (V := V) (ell := ell) hr (le_of_lt hrl)
    (by have h := Nat.le_self_pow (show (4 : ℕ) ≠ 0 by omega) ell; omega)
    ((2 : ℝ) ^ (10 * ell ^ 4) / (2 : ℝ) ^ Module.finrank F2 V) ((2 : ℝ) ^ (ell ^ 3))
    (by positivity) g hMg hzoom
  rw [← hAdef] at h51
  -- Claim 6.1, transported through `F_{≈r} = levelLift r ℓ f_{≈r}`.
  have hFA : ∀ L : GrVertex ell V, FApprox ell F r L = levelLift r ell g L := by
    intro L
    rw [FApprox, ite_eq_left hrl]
  have hnorm : Probability.avg (fun L : GrVertex ell V => FApprox ell F r L ^ 2)
      = grNormSq (levelLift r ell g) := by
    unfold grNormSq grInner
    exact congrArg _ (funext fun L => by rw [hFA L]; ring)
  have h61 := claim61 (V := V) (ell := ell) (r := r) (le_of_lt hrl) (by omega) hk hbool hFc heta
  rw [hnorm] at h61
  -- The exponent arithmetic.
  set E : ℝ := (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) with hEdef
  have hE1 : (2 : ℝ) ^ (3 * ell * ell + 5 * ell + 2)
      * ((2 : ℝ) ^ (ell ^ 3)
          * ((2 : ℝ) ^ (10 * ell ^ 4) / (2 : ℝ) ^ Module.finrank F2 V)
        + ((2 : ℝ) ^ (ell ^ 3)) ^ 2 / (2 : ℝ) ^ Module.finrank F2 V)
      ≤ E := by
    have hsq : ((2 : ℝ) ^ (ell ^ 3)) ^ 2 = (2 : ℝ) ^ (2 * ell ^ 3) := by
      rw [← pow_mul]
      congr 1
      ring
    have hA1 : (2 : ℝ) ^ (ell ^ 3)
        * ((2 : ℝ) ^ (10 * ell ^ 4) / (2 : ℝ) ^ Module.finrank F2 V)
        = (2 : ℝ) ^ (ell ^ 3 + 10 * ell ^ 4) / (2 : ℝ) ^ Module.finrank F2 V := by
      rw [pow_add]
      ring
    have hA2 : (2 : ℝ) ^ (2 * ell ^ 3) ≤ (2 : ℝ) ^ (ell ^ 3 + 10 * ell ^ 4) := by
      refine pow_le_pow_right₀ (by norm_num) ?_
      have h34 : ell ^ 3 ≤ ell ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hnum : (2 : ℝ) ^ (ell ^ 3)
          * ((2 : ℝ) ^ (10 * ell ^ 4) / (2 : ℝ) ^ Module.finrank F2 V)
        + ((2 : ℝ) ^ (ell ^ 3)) ^ 2 / (2 : ℝ) ^ Module.finrank F2 V
        ≤ (2 : ℝ) ^ (ell ^ 3 + 10 * ell ^ 4 + 1) / (2 : ℝ) ^ Module.finrank F2 V := by
      rw [hA1, hsq, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hps : (2 : ℝ) ^ (ell ^ 3 + 10 * ell ^ 4 + 1)
          = (2 : ℝ) ^ (ell ^ 3 + 10 * ell ^ 4) * 2 := pow_succ 2 (ell ^ 3 + 10 * ell ^ 4)
      linarith [hA2, hps]
    have hstep : (2 : ℝ) ^ (3 * ell * ell + 5 * ell + 2)
        * ((2 : ℝ) ^ (ell ^ 3)
            * ((2 : ℝ) ^ (10 * ell ^ 4) / (2 : ℝ) ^ Module.finrank F2 V)
          + ((2 : ℝ) ^ (ell ^ 3)) ^ 2 / (2 : ℝ) ^ Module.finrank F2 V)
        ≤ (2 : ℝ) ^ (3 * ell * ell + 5 * ell + 2)
            * ((2 : ℝ) ^ (ell ^ 3 + 10 * ell ^ 4 + 1)
                / (2 : ℝ) ^ Module.finrank F2 V) :=
      mul_le_mul_of_nonneg_left hnum (by positivity)
    refine le_trans hstep ?_
    have hcomb : (2 : ℝ) ^ (3 * ell * ell + 5 * ell + 2)
          * ((2 : ℝ) ^ (ell ^ 3 + 10 * ell ^ 4 + 1) / (2 : ℝ) ^ Module.finrank F2 V)
        = (2 : ℝ) ^ (3 * ell * ell + 5 * ell + 2 + (ell ^ 3 + 10 * ell ^ 4 + 1))
            / (2 : ℝ) ^ Module.finrank F2 V := by
      rw [pow_add]
      ring
    rw [hcomb, hEdef, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have hexp := claim62_exponent' (ell := ell) hell
    omega
  -- Combine: `|[ℓ r]·A - η| ≤ 4E`, then divide by `[ℓ r] ≥ 1`.
  have h3E : 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) = 3 * E := by
    rw [hEdef]
    ring
  rw [h3E] at h61
  have hg1 : (1 : ℝ) ≤ (gauss2 ell r : ℝ) := by
    have h : 1 ≤ gauss2 ell r := gauss2_pos (by omega)
    exact_mod_cast h
  have hcomb : |(gauss2 ell r : ℝ) * A - eta| ≤ 4 * E := by
    have h1 := abs_le.mp h51
    have h2 := abs_le.mp h61
    rw [abs_le]
    constructor <;> linarith [hE1, h1.1, h1.2, h2.1, h2.2]
  have hfinal : |A - eta / (gauss2 ell r : ℝ)| ≤ 4 * E := by
    have hgpos : (0 : ℝ) < (gauss2 ell r : ℝ) := by linarith
    have hrw : A - eta / (gauss2 ell r : ℝ)
        = ((gauss2 ell r : ℝ) * A - eta) / (gauss2 ell r : ℝ) := by
      field_simp
    rw [hrw, abs_div, abs_of_pos hgpos, div_le_iff₀ hgpos]
    nlinarith [hcomb, hg1, abs_nonneg ((gauss2 ell r : ℝ) * A - eta)]
  have h4E : 4 * E = 4 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by
    rw [hEdef]
    ring
  rw [← h4E]
  exact hfinal

/-- Lemma 6.3's dimension bound: `k ≥ 27ℓ⁴ + 2 log₂(1/η)` with `ℓ ≥ 2` gives
`72·2^{26ℓ⁴-k} ≤ η²`, which is what absorbs Theorem 2.25's error into `η/4`. -/
theorem lemma63_dimension {k ell : ℕ} (hell : 2 ≤ ell) {eta : ℝ} (hepos : 0 < eta)
    (hk : 27 * (ell : ℝ) ^ 4 + 2 * Real.logb 2 (1 / eta) ≤ (k : ℝ)) :
    72 * ((2 : ℝ) ^ (26 * ell ^ 4) / (2 : ℝ) ^ k) ≤ eta ^ 2 := by
  have hmono : (2 : ℝ) ^ (27 * (ell : ℝ) ^ 4 + 2 * Real.logb 2 (1 / eta))
      ≤ (2 : ℝ) ^ ((k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
  have h1 : (2 : ℝ) ^ (27 * (ell : ℝ) ^ 4) = (2 : ℝ) ^ (27 * ell ^ 4) := by
    rw [← Real.rpow_natCast (2 : ℝ) (27 * ell ^ 4)]
    congr 1
    push_cast
    ring
  have hL : (2 : ℝ) ^ (Real.logb 2 (1 / eta)) = 1 / eta :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have h2L : (2 : ℝ) ^ (2 * Real.logb 2 (1 / eta)) = (1 / eta) ^ 2 := by
    rw [show (2 : ℝ) * Real.logb 2 (1 / eta)
      = Real.logb 2 (1 / eta) + Real.logb 2 (1 / eta) from by ring,
      Real.rpow_add (by norm_num), hL]
    ring
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), h1, h2L, Real.rpow_natCast] at hmono
  have hkey : (2 : ℝ) ^ (27 * ell ^ 4) ≤ eta ^ 2 * (2 : ℝ) ^ k := by
    have h := mul_le_mul_of_nonneg_left hmono (sq_nonneg eta)
    rwa [show eta ^ 2 * ((2 : ℝ) ^ (27 * ell ^ 4) * (1 / eta) ^ 2)
      = (2 : ℝ) ^ (27 * ell ^ 4) from by field_simp] at h
  have hpow : (72 : ℝ) ≤ (2 : ℝ) ^ (ell ^ 4) := by
    calc (72 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
      _ ≤ (2 : ℝ) ^ (ell ^ 4) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          calc 7 ≤ 2 ^ 4 := by norm_num
            _ ≤ ell ^ 4 := Nat.pow_le_pow_left hell 4
  have h72 : (72 : ℝ) * (2 : ℝ) ^ (26 * ell ^ 4) ≤ (2 : ℝ) ^ (27 * ell ^ 4) := by
    rw [show 27 * ell ^ 4 = 26 * ell ^ 4 + ell ^ 4 from by ring, pow_add]
    have hp : (0 : ℝ) < (2 : ℝ) ^ (26 * ell ^ 4) := by positivity
    nlinarith [hpow, hp]
  rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
  linarith [h72, hkey]

omit [DecidableEq V] in
/-- **TR17-094 Lemma 6.3**.  For `1 ≤ r ≤ ℓ`, `2 ≤ ℓ`, `k ≥ 27ℓ⁴ + 2 log₂(1/η)` and Boolean
`F` of density `δ`, `Pr_L[F_{≈r}[L] ≥ η/(4δ)] ≥ η/4`, where `η = W^{=r}[F]`.

The paper's triangle inequality is used in the square-root-free AM–GM form
`‖u+v‖² ≤ (1+t)‖u‖² + (1+1/t)‖v‖²` at `t = η/8`: with `‖F - F_{=r}‖₂² = δ - η` and
Theorem 2.25's `‖F_{=r} - F_{≈r}‖₂² ≤ 2^{26ℓ⁴-k}`, the dimension hypothesis gives
`E[(F - F_{≈r})²] ≤ δ - (3/4)η`, and `markov_boolean_core` at `c = 3/4` finishes.

The hypothesis `2 ≤ ℓ` is the paper's `ℓ > ℓ₀` made explicit: it is what makes
`2^{ℓ⁴} ≥ 72`, hence what lets `k ≥ 27ℓ⁴ + 2log(1/η)` absorb the error. -/
theorem lemma63 {r : ℕ} (hr : 1 ≤ r) (hrl : r ≤ ell) (hell : 2 ≤ ell)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eta : ℝ} (hdelta : grMu F = delta) (heta : levelWeight Fc r = eta)
    (hdpos : 0 < delta) (hepos : 0 < eta)
    (hk : 27 * (ell : ℝ) ^ 4 + 2 * Real.logb 2 (1 / eta) ≤ (Module.finrank F2 V : ℝ)) :
    eta / 4 ≤ grDensity
      (Finset.univ.filter (fun L : GrVertex ell V => eta / (4 * delta) ≤ FApprox ell F r L)) := by
  classical
  set k := Module.finrank F2 V with hkdef
  -- Parseval and Booleanness: `δ² + η ≤ δ`, so `0 ≤ δ - η ≤ 1`.
  have hbnd : ∀ L, |F L| ≤ 1 := fun L => by
    rcases hbool L with h | h <;> rw [h] <;> norm_num
  have hnorm : grNormSq F = delta := by rw [grNormSq_eq_grMu_of_bool hbool, hdelta]
  have hpar : delta ^ 2 + eta ≤ delta := by
    have h := levelWeight_zero_add_le (V := V) (ell := ell) hr hrl hFc
    rwa [levelWeight_zero hFc, hdelta, heta, hnorm] at h
  have hd1 : delta ≤ 1 := by
    have h : |grMu F| ≤ 1 := abs_avg_le (by norm_num) hbnd
    rw [hdelta] at h
    exact (abs_le.mp h).2
  have hed : eta ≤ delta := by nlinarith [sq_nonneg delta]
  have he1 : eta ≤ 1 := le_trans hed hd1
  -- The two `L²` pieces.
  have hu : grNormSq (fun L => F L - Fc r L) = delta - eta := by
    have h := avg_sub_levelComp_sq (V := V) (ell := ell) hrl hbool hFc hdelta heta
    rw [← h]
    unfold grNormSq grInner
    exact congrArg _ (funext fun L => by ring)
  have hk13 : 13 * ell ^ 2 + 1 ≤ k := by
    have hlog0 : 0 ≤ Real.logb 2 (1 / eta) :=
      Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hepos]; linarith)
    have h27 : (27 * ell ^ 4 : ℕ) ≤ k := by
      have h : ((27 * ell ^ 4 : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
      exact_mod_cast h
    have h4 : 4 ≤ ell ^ 2 := by nlinarith [hell]
    have h44 : 4 * ell ^ 2 ≤ ell ^ 4 := by
      calc 4 * ell ^ 2 ≤ ell ^ 2 * ell ^ 2 := Nat.mul_le_mul_right _ h4
        _ = ell ^ 4 := by ring
    have hle : 13 * ell ^ 2 + 1 ≤ 27 * ell ^ 4 := by linarith [h4, h44]
    exact le_trans hle h27
  have hv : grNormSq (fun L => Fc r L - FApprox ell F r L)
      ≤ (2 : ℝ) ^ (26 * ell ^ 4) / (2 : ℝ) ^ k := by
    have h := theorem225 (V := V) (ell := ell) (i := r) hrl (by omega) hk13 F 1 hbnd Fc hFc.1
    rwa [one_pow, mul_one] at h
  -- AM–GM at `t = η/8`.
  have htpos : (0 : ℝ) < eta / 8 := by positivity
  have hvar : Probability.avg (fun L => (F L - FApprox ell F r L) ^ 2) ≤ delta - 3 / 4 * eta := by
    have hrw : Probability.avg (fun L => (F L - FApprox ell F r L) ^ 2)
        = grNormSq (fun L => (F L - Fc r L) + (Fc r L - FApprox ell F r L)) := by
      unfold grNormSq grInner
      exact congrArg _ (funext fun L => by ring)
    have hamgm := grNormSq_add_le_amgm (V := V) (ell := ell)
      (fun L => F L - Fc r L) (fun L => Fc r L - FApprox ell F r L) htpos
    rw [hu] at hamgm
    have hdim := lemma63_dimension (k := k) (ell := ell) hell hepos hk
    have hvnn : (0 : ℝ) ≤ grNormSq (fun L => Fc r L - FApprox ell F r L) :=
      grNormSq_nonneg _
    have hcoef : (1 + 1 / (eta / 8)) * grNormSq (fun L => Fc r L - FApprox ell F r L)
        ≤ (9 / eta) * ((2 : ℝ) ^ (26 * ell ^ 4) / (2 : ℝ) ^ k) := by
      have h8 : (1 : ℝ) / (eta / 8) = 8 / eta := by field_simp
      have h1 : (1 : ℝ) + 1 / (eta / 8) ≤ 9 / eta := by
        rw [h8, show (9 : ℝ) / eta = 8 / eta + 1 / eta from by ring]
        have hinv : (1 : ℝ) ≤ 1 / eta := by rw [le_div_iff₀ hepos]; linarith
        linarith
      exact mul_le_mul h1 hv hvnn (by positivity)
    have hsmall : (9 / eta) * ((2 : ℝ) ^ (26 * ell ^ 4) / (2 : ℝ) ^ k) ≤ eta / 8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hepos (by norm_num : (0 : ℝ) < 8)]
      nlinarith [hdim, hepos]
    rw [hrw]
    nlinarith [hamgm, hcoef, hsmall, hed, hd1, hepos, htpos]
  have hcore := markov_boolean_core (V := V) (ell := ell) hbool (FApprox ell F r)
    hdelta hdpos hpar (by norm_num : (1 : ℝ) / 2 ≤ 3 / 4) hvar
  have : (3 / 4 - 1 / 2 : ℝ) * eta = eta / 4 := by ring
  linarith [this ▸ hcore]

omit [DecidableEq V] in
/-- **TR17-094 Lemma 6.4**.  Under the hypotheses of Lemma 6.3 (`lemma63`), for every `m`,
`E_L[F_{≈r}[L]^{2m}] ≥ η^{2m+1} / (2^{4m+2} δ^{2m})`. -/
theorem lemma64 {r m : ℕ} (hr : 1 ≤ r) (hrl : r ≤ ell) (hell : 2 ≤ ell)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eta : ℝ} (hdelta : grMu F = delta) (heta : levelWeight Fc r = eta)
    (hdpos : 0 < delta) (hepos : 0 < eta)
    (hk : 27 * (ell : ℝ) ^ 4 + 2 * Real.logb 2 (1 / eta) ≤ (Module.finrank F2 V : ℝ)) :
    eta ^ (2 * m + 1) / ((2 : ℝ) ^ (4 * m + 2) * delta ^ (2 * m))
      ≤ Probability.avg (fun L => FApprox ell F r L ^ (2 * m)) := by
  classical
  set S := Finset.univ.filter
    (fun L : GrVertex ell V => eta / (4 * delta) ≤ FApprox ell F r L) with hS
  have hprob : eta / 4 ≤ grDensity S :=
    lemma63 hr hrl hell hbool hFc hdelta heta hdpos hepos hk
  have ht0 : (0 : ℝ) ≤ eta / (4 * delta) := by positivity
  have hmarkov : grDensity S * (eta / (4 * delta)) ^ (2 * m)
      ≤ Probability.avg (fun L => FApprox ell F r L ^ (2 * m)) := by
    refine grDensity_mul_le_avg (fun L => ?_) ?_
    · rw [show 2 * m = m * 2 from by ring, pow_mul]
      exact sq_nonneg _
    intro L hL
    have hLmem : eta / (4 * delta) ≤ FApprox ell F r L := by simpa [hS] using hL
    exact pow_le_pow_left₀ ht0 hLmem (2 * m)
  have hpow : (eta / 4) * (eta / (4 * delta)) ^ (2 * m)
      = eta ^ (2 * m + 1) / ((2 : ℝ) ^ (4 * m + 2) * delta ^ (2 * m)) := by
    have h4 : ((4 : ℝ) ^ (2 * m + 1)) = (2 : ℝ) ^ (4 * m + 2) := by
      rw [show (4 : ℝ) = 2 ^ 2 from by norm_num, ← pow_mul]
      congr 1
      ring
    rw [div_pow, mul_pow, ← h4]
    field_simp
    ring
  have hmono : (eta / 4) * (eta / (4 * delta)) ^ (2 * m)
      ≤ grDensity S * (eta / (4 * delta)) ^ (2 * m) :=
    mul_le_mul_of_nonneg_right hprob (by positivity)
  linarith [hpow ▸ hmono, hmarkov]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Claim 2.7 at `q' = 1`, `Q = ⊥`:** the lines' zoom-ins average to `μ`. -/
theorem sum_zoomIn_line (hell : 1 ≤ ell) (hk : ell ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) :
    ∑ L1 : GrVertex 1 V, zoomIn ell (L1 : Submodule F2 V) F
      = (Fintype.card (GrVertex 1 V) : ℝ) * grMu F := by
  classical
  have hN1pos : 0 < Fintype.card (GrVertex 1 V) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact gauss2_pos (by omega)
  have hN1R : (Fintype.card (GrVertex 1 V) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN1pos.ne'
  have h := claim27 (V := V) (ell := ell) 1 (⊥ : Submodule F2 V) F (by simp) hell
  rw [grSlice_bot_top, zoomIn_def, zoomAvg_bot_top, Probability.avgOn,
    dite_eq_right (by rw [Finset.card_univ]; exact hN1pos.ne'), Finset.card_univ,
    div_eq_iff hN1R] at h
  rw [h, mul_comm]

omit [DecidableEq V] in
/-- `f_{≈1}` has mean zero over the lines, because each line's zoom-in averages to `μ`.  This is
the approximate-projection analogue of `sum_fOne_eq_zero`. -/
theorem sum_fApprox_one_eq_zero (hell : 1 ≤ ell) (hk : ell ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) : ∑ L1 : GrVertex 1 V, fApprox ell F 1 L1 = 0 := by
  classical
  rw [Finset.sum_congr rfl (fun L1 _ => fApprox_one F L1), Finset.sum_sub_distrib,
    sum_zoomIn_line hell hk F, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_self]

/-- The point form: `∑_x f_{≈1}(x) = 0`, since `pointFun` kills `0` and re-indexes the
lines. -/
theorem sum_pointFun_fApprox_one_eq_zero (hell : 1 ≤ ell) (hk : ell ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) : ∑ x : V, pointFun (fApprox ell F 1) x = 0 := by
  rw [sum_pointFun, sum_fApprox_one_eq_zero hell hk F]

/-! ## §6.2: the Fourier-analytic lemma

The proof of Lemma 6.5 (given among the auxiliary lemmas at the end of §6) is Fourier analysis
on `V`, on the product `V^s` and on a product `V^r` of `r` of the `y`'s.
`Grassmann.NonExpanding.Hypercube` has the one-variable part (`fourierCoeff`,
`fourier_parseval`, `sum_f2Sign_apply_eq_zero`); the lemmas below are the rest, stated for a
general finite `F₂`-space so they apply to `Fin s → V` and `Fin r → V` as well as to `V` itself.
-/

section FourierGeneral

variable {E E' : Type u} [AddCommGroup E] [Module F2 E] [Fintype E] [DecidableEq E]
variable [AddCommGroup E'] [Module F2 E'] [Fintype E'] [DecidableEq E']

/-- **Fourier inversion.**  `f x = ∑_φ f̂(φ) χ_φ(x)`.

Expanding `f̂(φ)` and swapping the two sums, the character sum `∑_φ χ_φ(x + y)` is `|V|`
when `y = x` (every character is `+1` at `0`) and `0` otherwise
(`sum_f2Sign_apply_eq_zero`). -/
theorem fourier_inversion (f : E → ℝ) (x : E) :
    f x = ∑ φ : E →ₗ[F2] F2, fourierCoeff f φ * f2Sign (φ x) := by
  classical
  have hNpos : 0 < Fintype.card E := Fintype.card_pos
  have hNne : ((Fintype.card E : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hstep : ∀ φ : E →ₗ[F2] F2, fourierCoeff f φ * f2Sign (φ x)
      = (∑ y : E, f y * f2Sign (φ (y + x))) / (Fintype.card E : ℝ) := by
    intro φ
    rw [fourierCoeff, Probability.avg, div_mul_eq_mul_div]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by rw [map_add, f2Sign_add]; ring
  rw [Finset.sum_congr rfl fun φ _ => hstep φ, ← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ y : E, ∑ φ : E →ₗ[F2] F2, f y * f2Sign (φ (y + x))
      = f y * (if y = x then (Fintype.card E : ℝ) else 0) := by
    intro y
    rw [← Finset.mul_sum]
    congr 1
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl]
      have h1 : ∀ φ : E →ₗ[F2] F2, f2Sign (φ (y + y)) = 1 := fun φ => by
        rw [(add_eq_zero_iff_eq_f2 y y).mpr rfl, map_zero, f2Sign_zero]
      rw [Finset.sum_congr rfl fun φ _ => h1 φ, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ, card_dual_eq_card]
    · rw [ite_eq_right hyx]
      exact sum_f2Sign_apply_eq_zero
        (fun hcon => hyx ((add_eq_zero_iff_eq_f2 y x).mp hcon).symm)
  rw [Finset.sum_congr rfl fun y _ => hinner y,
    Finset.sum_eq_single x (fun y _ hy => by rw [ite_eq_right hy]; ring)
      (fun h => absurd (Finset.mem_univ x) h), ite_eq_left rfl]
  field_simp

/-- Fubini for sums of products on a product type. -/
theorem sum_pi_prod {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    (g : ι → Y → ℝ) : ∑ u : ι → Y, ∏ i, g i (u i) = ∏ i, ∑ v : Y, g i v := by
  classical
  rw [Finset.prod_univ_sum]
  exact Finset.sum_congr (by rw [Fintype.piFinset_univ]) fun u _ => rfl

omit [AddCommGroup E] [Module F2 E] [DecidableEq E] in
/-- **Fubini for averages of products on a product space.**
`E_{u ∈ E^ι}[∏_i g_i(u_i)] = ∏_i E_v[g_i(v)]`. -/
theorem avg_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → E → ℝ) :
    Probability.avg (fun u : ι → E => ∏ i, g i (u i)) = ∏ i, Probability.avg (g i) := by
  classical
  have hfub : ∑ u : ι → E, ∏ i, g i (u i) = ∏ i, ∑ v : E, g i v := by
    rw [Finset.prod_univ_sum]
    exact Finset.sum_congr (by rw [Fintype.piFinset_univ]) fun u _ => rfl
  have hcard : (Fintype.card (ι → E) : ℝ) = (Fintype.card E : ℝ) ^ (Fintype.card ι) := by
    rw [Fintype.card_fun]
    push_cast
    ring
  rw [Probability.avg, hfub, hcard,
    Finset.prod_congr rfl (fun i _ => by rw [Probability.avg] :
      ∀ i ∈ (Finset.univ : Finset ι),
        Probability.avg (g i) = (∑ v : E, g i v) / (Fintype.card E : ℝ)),
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

omit [Fintype E] [DecidableEq E] in
/-- Every `x` in a product space is the sum of its coordinate inclusions, so any functional
on the product splits as a sum of functionals on the factors. -/
theorem linearMap_pi_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ψ : (ι → E) →ₗ[F2] F2) (x : ι → E) :
    Ψ x = ∑ i, Ψ (LinearMap.single F2 (fun _ : ι => E) i (x i)) := by
  have hx : ∑ i, LinearMap.single F2 (fun _ : ι => E) i (x i) = x := by
    simpa using Finset.univ_sum_single x
  rw [← map_sum, hx]

omit [DecidableEq E] in
/-- **The Fourier coefficient of a product function on a product space.**
`(∏_i f_i)^(Ψ) = ∏_i f̂_i(Ψ ∘ ι_i)`, where `ι_i` is the `i`-th coordinate inclusion.

This is the Fubini step in the proof of Lemma 6.5: the character of the product splits along
the coordinates, so the expectation over `E^ι` factorizes. -/
theorem fourierCoeff_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → E → ℝ) (Ψ : (ι → E) →ₗ[F2] F2) :
    fourierCoeff (fun x : ι → E => ∏ i, f i (x i)) Ψ
      = ∏ i, fourierCoeff (f i) (Ψ ∘ₗ LinearMap.single F2 (fun _ : ι => E) i) := by
  classical
  have hpt : ∀ x : ι → E, (∏ i, f i (x i)) * f2Sign (Ψ x)
      = ∏ i, f i (x i) * f2Sign ((Ψ ∘ₗ LinearMap.single F2 (fun _ : ι => E) i) (x i)) := by
    intro x
    rw [Finset.prod_mul_distrib, linearMap_pi_decomp Ψ x, f2Sign_sum]
    rfl
  have hfub : ∑ x : ι → E,
        ∏ i, f i (x i) * f2Sign ((Ψ ∘ₗ LinearMap.single F2 (fun _ : ι => E) i) (x i))
      = ∏ i, ∑ v : E, f i v * f2Sign ((Ψ ∘ₗ LinearMap.single F2 (fun _ : ι => E) i) v) := by
    rw [Finset.prod_univ_sum]
    exact Finset.sum_congr (by rw [Fintype.piFinset_univ]) fun x _ => rfl
  have hcard : (Fintype.card (ι → E) : ℝ)
      = (Fintype.card E : ℝ) ^ (Fintype.card ι) := by
    rw [Fintype.card_fun]
    push_cast
    ring
  rw [fourierCoeff, Probability.avg, Finset.sum_congr rfl (fun x _ => hpt x), hfub, hcard]
  rw [Finset.prod_congr rfl (fun i _ => by rw [fourierCoeff, Probability.avg] :
    ∀ i ∈ (Finset.univ : Finset ι),
      fourierCoeff (f i) (Ψ ∘ₗ LinearMap.single F2 (fun _ : ι => E) i)
        = (∑ v : E, f i v * f2Sign ((Ψ ∘ₗ LinearMap.single F2 (fun _ : ι => E) i) v))
          / (Fintype.card E : ℝ))]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

omit [DecidableEq E] in
/-- **The correlation along a linear map, in the Fourier basis.**  For `y : E →ₗ E'`,

`E_x[P(x) h(y x)] = ∑_Θ ĥ(Θ) P̂(Θ ∘ y)`.

Expand `h` by `fourier_inversion` and swap the two sums; the character `χ_Θ(y x)` is
`χ_{Θ ∘ y}(x)`. -/
theorem avg_mul_comp_linear (y : E →ₗ[F2] E') (P : E → ℝ) (h : E' → ℝ) :
    Probability.avg (fun x : E => P x * h (y x))
      = ∑ Θ : E' →ₗ[F2] F2, fourierCoeff h Θ * fourierCoeff P (Θ ∘ₗ y) := by
  classical
  have hpt : ∀ x : E, P x * h (y x)
      = ∑ Θ : E' →ₗ[F2] F2, fourierCoeff h Θ * (P x * f2Sign ((Θ ∘ₗ y) x)) := by
    intro x
    rw [fourier_inversion h (y x), Finset.mul_sum]
    exact Finset.sum_congr rfl fun Θ _ => by rw [LinearMap.comp_apply]; ring
  rw [Probability.avg, Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun Θ _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]
  rfl

end FourierGeneral

/-! ### Pivots

Lemma 6.5's two estimates both need the same combinatorial input: from a family of
`F₂`-vectors that spans `F₂^κ`, select exactly `#κ` of them that still span, and then note
that the corresponding "change of coordinates" is a bijection of `W^κ` for every
`F₂`-module `W`.  These are `exists_pivot_index` and `bijective_rowMap`. -/

section Pivot

variable {W : Type*} [AddCommGroup W] [Module F2 W]

/-- If the rows of `P` span `F₂^κ`, the map `u ↦ (∑_a P b a • u a)_b` on `W^κ` has trivial
kernel: the coefficient vectors that annihilate `u` form a submodule containing every row,
hence everything, and in particular each `Pi.single a 1`. -/
theorem eq_zero_of_rows_span {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : κ → κ → F2) (hspan : Submodule.span F2 (Set.range P) = ⊤)
    {u : κ → W} (hu : ∀ b, ∑ a, P b a • u a = 0) : u = 0 := by
  classical
  have key : ∀ v : κ → F2, v ∈ Submodule.span F2 (Set.range P) → ∑ a, v a • u a = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨b, rfl⟩
      exact hu b
    · simp
    · intro x y _ _ hx hy
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro cc x _ hx
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hx, smul_zero]
  funext a0
  have h := key (Pi.single a0 1) (by rw [hspan]; trivial)
  rw [Finset.sum_eq_single a0
      (fun a _ ha => by rw [Pi.single_eq_of_ne ha, zero_smul])
      (fun hcon => absurd (Finset.mem_univ a0) hcon),
    Pi.single_eq_same, one_smul] at h
  exact h

/-- **The pivot change of coordinates is a bijection.** -/
theorem bijective_rowMap {κ : Type*} [Fintype κ] [DecidableEq κ] [Finite W]
    (P : κ → κ → F2) (hspan : Submodule.span F2 (Set.range P) = ⊤) :
    Function.Bijective (fun (u : κ → W) (b : κ) => ∑ a, P b a • u a) := by
  refine Finite.injective_iff_bijective.mp ?_
  intro u1 u2 h
  have hz : u1 - u2 = 0 := by
    refine eq_zero_of_rows_span P hspan ?_
    intro b
    have hb : ∑ a, P b a • u1 a = ∑ a, P b a • u2 a := congrFun h b
    simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
    rw [hb, sub_self]
  exact sub_eq_zero.mp hz

/-- **Selecting pivots** (the step "we can choose a subset of `r` of its rows that are
linearly independent" in the proof of Lemma 6.5).  From a family `D : Fin n → F₂^κ` spanning
`F₂^κ`, select exactly `#κ` members that still span; they form a basis, so the selection is
injective. -/
theorem exists_pivot_index {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (D : Fin n → (κ → F2)) (hspan : Submodule.span F2 (Set.range D) = ⊤) :
    ∃ J : κ → Fin n, Function.Injective J ∧
      Submodule.span F2 (Set.range (fun b => D (J b))) = ⊤ := by
  classical
  obtain ⟨κ0, a, hainj, hsp, hli⟩ := exists_linearIndependent' F2 D
  have hsp' : Submodule.span F2 (Set.range (D ∘ a)) = ⊤ := by rw [hsp, hspan]
  let bas : Module.Basis κ0 F2 (κ → F2) := Module.Basis.mk hli (by rw [hsp'])
  have hfin : Fintype κ0 := FiniteDimensional.fintypeBasisIndex bas
  have hcard : Fintype.card κ0 = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_fintype_fun_eq_card]
  have e : κ ≃ κ0 := (Fintype.equivOfCardEq hcard).symm
  refine ⟨a ∘ e, hainj.comp e.injective, ?_⟩
  have hrange : Set.range (fun b => D (a (e b))) = Set.range (D ∘ a) :=
    e.surjective.range_comp (D ∘ a)
  rw [show (fun b => D ((a ∘ e) b)) = fun b => D (a (e b)) from rfl, hrange, hsp']

/-- **Row rank equals column rank** ("since `M_sᵀ` has rank `r`" in the proof of Lemma 6.5).
If the `#κ` rows of `N` are linearly independent, its columns span `F₂^κ`. -/
theorem span_cols_eq_top {s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (N : κ → Fin s → F2) (hli : LinearIndependent F2 N) :
    Submodule.span F2 (Set.range (fun i : Fin s => fun b => N b i)) = ⊤ := by
  classical
  set A : Matrix κ (Fin s) F2 := N with hA
  have hDT : (fun i : Fin s => fun b => N b i) = A.col := rfl
  have hinj : Function.Injective (A.transpose.mulVecLin) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hzero : ∑ b, w b • N b = 0 := by
      funext i
      have hi := congrFun hw i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply] at hi
      simpa [mul_comm] using hi
    exact funext fun b => (Fintype.linearIndependent_iff.mp hli w hzero) b
  have hrankT : A.transpose.rank = Fintype.card κ := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  have hrank : Module.finrank F2 (LinearMap.range A.mulVecLin) = Fintype.card κ := by
    rw [Matrix.finrank_range_mulVecLin, ← Matrix.rank_transpose A, hrankT]
  rw [hDT, ← Matrix.range_mulVecLin]
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [hrank, Module.finrank_fintype_fun_eq_card]

/-- **The estimate both factors of Lemma 6.5's Cauchy–Schwarz reduce to.**  If `#κ` of the `n`
maps `Λ_j : Z → Y` (those indexed by an injective `J`) together form a bijection
`Z ≃ Y^κ`, and `0 ≤ g ≤ Mg`, then `∑_z ∏_j g(Λ_j z) ≤ Mg^{n-#κ}·(∑_y g y)^{#κ}`: the other
`n - #κ` factors cost at most `Mg` each and the rest is a product of `#κ` independent sums. -/
theorem sum_prod_le_of_pivot {κ Y Z : Type*} [Fintype κ] [DecidableEq κ] [Fintype Y]
    [Fintype Z] {n : ℕ}
    (Λ : Fin n → Z → Y) (J : κ → Fin n) (hJ : Function.Injective J)
    (hbij : Function.Bijective (fun z : Z => fun b => Λ (J b) z))
    (g : Y → ℝ) (Mg : ℝ) (hg0 : ∀ y, 0 ≤ g y) (hgM : ∀ y, g y ≤ Mg) :
    ∑ z : Z, ∏ j, g (Λ j z)
      ≤ Mg ^ (n - Fintype.card κ) * (∑ y : Y, g y) ^ Fintype.card κ := by
  classical
  have hcompl : ((Finset.univ.image J)ᶜ).card = n - Fintype.card κ := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hJ, Finset.card_univ,
      Fintype.card_fin]
  have hpt : ∀ z : Z, ∏ j, g (Λ j z)
      ≤ (∏ b : κ, g (Λ (J b) z)) * Mg ^ (n - Fintype.card κ) := by
    intro z
    rw [← Finset.prod_mul_prod_compl (Finset.univ.image J) (fun j => g (Λ j z)),
      Finset.prod_image (fun x _ y _ h => hJ h)]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun b _ => hg0 _)
    calc ∏ j ∈ (Finset.univ.image J)ᶜ, g (Λ j z)
        ≤ ∏ _j ∈ (Finset.univ.image J)ᶜ, Mg :=
          Finset.prod_le_prod₀ (fun j _ => hg0 _) (fun j _ => hgM _)
      _ = Mg ^ (n - Fintype.card κ) := by rw [Finset.prod_const, hcompl]
  calc ∑ z : Z, ∏ j, g (Λ j z)
      ≤ ∑ z : Z, (∏ b : κ, g (Λ (J b) z)) * Mg ^ (n - Fintype.card κ) :=
        Finset.sum_le_sum fun z _ => hpt z
    _ = Mg ^ (n - Fintype.card κ) * ∑ z : Z, ∏ b : κ, g (Λ (J b) z) := by
        rw [← Finset.sum_mul]; ring
    _ = Mg ^ (n - Fintype.card κ) * ∑ w : κ → Y, ∏ b : κ, g (w b) := by
        congr 1
        exact Fintype.sum_bijective _ hbij _ _ (fun z => rfl)
    _ = Mg ^ (n - Fintype.card κ) * (∑ y : Y, g y) ^ Fintype.card κ := by
        rw [sum_pi_prod (fun _ : κ => g), Finset.prod_const, Finset.card_univ]

end Pivot

/-! ### Lemma 6.5's two estimates

The Cauchy–Schwarz step in the proof of Lemma 6.5 splits the Fourier expansion into an `ĥ`
factor, bounded by `‖f²‖_∞^{2m-s-r}‖f‖₂^{2r}`, and an `f̂` factor, bounded by
`‖f̂²‖_∞^{s-r}‖f‖₂^{2r}`.  Both bounds follow from `sum_prod_le_of_pivot`. -/

section Estimates

omit [DecidableEq V] in
/-- **The `ĥ` factor of Lemma 6.5.**  If `#κ` of the `t` coefficient vectors `c j` are the
standard basis vectors (at the positions `ρ`), then
`E_{u ∈ V^κ}[(∏_j f(∑_b c j b • u b))²] ≤ Minf^{2(t-#κ)}·Mtwo^{2#κ}` for `|f| ≤ Minf` and
`E[f²] ≤ Mtwo²`. -/
theorem lemma65_h_bound {t : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : Fin t → κ → F2) (ρ : κ → Fin t) (hρ : Function.Injective ρ)
    (hcρ : ∀ b, c (ρ b) = Pi.single b 1)
    (f : V → ℝ) {Minf Mtwo : ℝ} (hinf : ∀ x, |f x| ≤ Minf)
    (htwo : Probability.avg (fun x : V => f x ^ 2) ≤ Mtwo ^ 2) :
    Probability.avg (fun u : κ → V => (∏ j : Fin t, f (∑ b, c j b • u b)) ^ 2)
      ≤ Minf ^ (2 * (t - Fintype.card κ)) * Mtwo ^ (2 * Fintype.card κ) := by
  classical
  set n : ℕ := Fintype.card κ with hn
  have hg0 : ∀ v : V, (0 : ℝ) ≤ f v ^ 2 := fun v => sq_nonneg _
  have hgM : ∀ v : V, f v ^ 2 ≤ Minf ^ 2 := fun v => by
    have h := hinf v
    nlinarith [abs_nonneg (f v), sq_abs (f v)]
  have hbij : Function.Bijective
      (fun (u : κ → V) => fun b : κ => ∑ b', c (ρ b) b' • u b') := by
    have hid : (fun (u : κ → V) => fun b : κ => ∑ b', c (ρ b) b' • u b') = id := by
      funext u b
      rw [hcρ b, Finset.sum_eq_single b
        (fun b' _ hb' => by rw [Pi.single_eq_of_ne hb', zero_smul])
        (fun hcon => absurd (Finset.mem_univ b) hcon), Pi.single_eq_same, one_smul]
      rfl
    rw [hid]
    exact Function.bijective_id
  have hsum := sum_prod_le_of_pivot (κ := κ) (Y := V) (Z := κ → V)
    (fun j u => ∑ b, c j b • u b) ρ hρ hbij (fun v => f v ^ 2) (Minf ^ 2) hg0 hgM
  -- Turn the sum bound into an average bound.
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (κ → V) : ℝ) = (Fintype.card V : ℝ) ^ n := by
    rw [Fintype.card_fun]
    push_cast
    ring
  have hprodsq : ∀ u : κ → V, (∏ j : Fin t, f (∑ b, c j b • u b)) ^ 2
      = ∏ j : Fin t, f (∑ b, c j b • u b) ^ 2 := fun u => by rw [← Finset.prod_pow]
  have havg : Probability.avg (fun u : κ → V => (∏ j : Fin t, f (∑ b, c j b • u b)) ^ 2)
      = (∑ u : κ → V, ∏ j : Fin t, f (∑ b, c j b • u b) ^ 2)
        / (Fintype.card V : ℝ) ^ n := by
    rw [Probability.avg, hcard, Finset.sum_congr rfl (fun u _ => hprodsq u)]
  rw [havg, div_le_iff₀ (by positivity)]
  have hstep : (∑ u : κ → V, ∏ j : Fin t, f (∑ b, c j b • u b) ^ 2)
      ≤ (Minf ^ 2) ^ (t - n) * (∑ v : V, f v ^ 2) ^ n := hsum
  have hAg : (∑ v : V, f v ^ 2) = Probability.avg (fun x : V => f x ^ 2) * (Fintype.card V : ℝ) := by
    rw [Probability.avg, div_mul_cancel₀ _ hVpos.ne']
  have hAg0 : (0 : ℝ) ≤ Probability.avg (fun x : V => f x ^ 2) :=
    div_nonneg (Finset.sum_nonneg fun v _ => sq_nonneg _) (le_of_lt hVpos)
  have hpow : (∑ v : V, f v ^ 2) ^ n
      ≤ (Mtwo ^ 2) ^ n * (Fintype.card V : ℝ) ^ n := by
    rw [hAg, mul_pow]
    gcongr
  have hMinf0 : (0 : ℝ) ≤ (Minf ^ 2) ^ (t - n) := by positivity
  calc (∑ u : κ → V, ∏ j : Fin t, f (∑ b, c j b • u b) ^ 2)
      ≤ (Minf ^ 2) ^ (t - n) * (∑ v : V, f v ^ 2) ^ n := hstep
    _ ≤ (Minf ^ 2) ^ (t - n) * ((Mtwo ^ 2) ^ n * (Fintype.card V : ℝ) ^ n) := by
        exact mul_le_mul_of_nonneg_left hpow hMinf0
    _ = Minf ^ (2 * (t - n)) * Mtwo ^ (2 * n) * (Fintype.card V : ℝ) ^ n := by
        rw [← pow_mul, ← pow_mul]
        ring

omit [DecidableEq V] in
/-- **The `f̂` factor of Lemma 6.5.**  For `N` with linearly independent rows,
`|f̂| ≤ Mfour` and `E[f²] ≤ Mtwo²`,
`∑_{Ξ : κ → V*} ∏_i f̂(∑_b N b i • Ξ b)² ≤ Mfour^{2(s-#κ)}·Mtwo^{2#κ}`: the `#κ` pivot columns
of `N` reparametrize the dual product, and Parseval turns the resulting `#κ` independent sums
into `‖f‖₂^{2#κ}`. -/
theorem lemma65_fourier_bound {s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (N : κ → Fin s → F2) (hli : LinearIndependent F2 N)
    (f : V → ℝ) {Mfour Mtwo : ℝ} (hfour : ∀ φ : V →ₗ[F2] F2, |fourierCoeff f φ| ≤ Mfour)
    (htwo : Probability.avg (fun x : V => f x ^ 2) ≤ Mtwo ^ 2) :
    ∑ Ξ : κ → (V →ₗ[F2] F2), ∏ i : Fin s, fourierCoeff f (∑ b, N b i • Ξ b) ^ 2
      ≤ Mfour ^ (2 * (s - Fintype.card κ)) * Mtwo ^ (2 * Fintype.card κ) := by
  classical
  set n : ℕ := Fintype.card κ with hn
  obtain ⟨I, hIinj, hIspan⟩ :=
    exists_pivot_index (fun i : Fin s => fun b => N b i) (span_cols_eq_top N hli)
  have hbij : Function.Bijective
      (fun (Ξ : κ → (V →ₗ[F2] F2)) => fun b : κ => ∑ b', N b' (I b) • Ξ b') :=
    bijective_rowMap (fun b b' => N b' (I b)) hIspan
  have hg0 : ∀ φ : V →ₗ[F2] F2, (0 : ℝ) ≤ fourierCoeff f φ ^ 2 := fun φ => sq_nonneg _
  have hgM : ∀ φ : V →ₗ[F2] F2, fourierCoeff f φ ^ 2 ≤ Mfour ^ 2 := fun φ => by
    have h := hfour φ
    nlinarith [abs_nonneg (fourierCoeff f φ), sq_abs (fourierCoeff f φ)]
  have hsum := sum_prod_le_of_pivot (κ := κ) (Y := V →ₗ[F2] F2) (Z := κ → (V →ₗ[F2] F2))
    (fun i Ξ => ∑ b, N b i • Ξ b) I hIinj hbij (fun φ => fourierCoeff f φ ^ 2)
    (Mfour ^ 2) hg0 hgM
  have hpars : ∑ φ : V →ₗ[F2] F2, fourierCoeff f φ ^ 2 = Probability.avg (fun x : V => f x ^ 2) :=
    (fourier_parseval f).symm
  have hAg0 : (0 : ℝ) ≤ Probability.avg (fun x : V => f x ^ 2) :=
    div_nonneg (Finset.sum_nonneg fun v _ => sq_nonneg _) (Nat.cast_nonneg _)
  have h1 : (∑ y : V →ₗ[F2] F2, fourierCoeff f y ^ 2) ^ Fintype.card κ
      ≤ Mtwo ^ (2 * Fintype.card κ) := by
    rw [hpars, pow_mul]
    exact pow_le_pow_left₀ hAg0 htwo _
  have hM0 : (0 : ℝ) ≤ (Mfour ^ 2) ^ (s - Fintype.card κ) := by positivity
  refine le_trans hsum (le_trans (mul_le_mul_of_nonneg_left h1 hM0) (le_of_eq ?_))
  rw [← pow_mul]

end Estimates

/-- **TR17-094 Lemma 6.5**.  For a binary `t × s` matrix `M` of rank `r` (the paper has
`t = 2m - s`), writing `y⃗ = M x⃗`,

`|E_{x⃗}[f(x₁)⋯f(x_s) f(y₁)⋯f(y_t)]| ≤ ‖f‖_∞^{t-r} ‖f̂‖_∞^{s-r} ‖f‖₂^{2r}`,

with the three norms replaced by the bounds `Minf`, `Mfour`, `Mtwo`.  `M` is represented as a
family of `F₂`-linear combinations `y j = ∑_i M j i • x i`.

The paper's hypothesis `s ≤ m` (i.e. `s ≤ t`) is not assumed.  The rank bound `r ≤ min s t`
is automatic (`ρ` is injective into `Fin t` and the rows live in `F₂^s`), so both truncated
exponents have their usual values and the estimate holds for every `s` and `t`.  This matters
because §6.3's expansion runs over `1 ≤ s ≤ 2m` with `t = 2m - s`, so `s ≤ t` fails for
`s > m`; the paper handles that range by a separate dual argument, and here the same lemma
covers it.

The proof follows the paper's, reorganized so that no "without loss of generality" step is
needed: `exists_linearIndependent'` selects `r` rows `ρ` spanning the row space,
`avg_mul_comp_linear` expands the correlation along `y = M_ρ x` in the Fourier basis of the
resulting `h`, and `lemma65_h_bound` / `lemma65_fourier_bound` bound the two Cauchy–Schwarz
factors. -/
theorem lemma65 {s t : ℕ} (M : Fin t → Fin s → F2) (r : ℕ)
    (hrank : r = Module.finrank F2 (Submodule.span F2 (Set.range fun j => M j)))
    (f : V → ℝ) (Minf Mfour Mtwo : ℝ)
    (hinf : ∀ x, |f x| ≤ Minf)
    (hfour : ∀ φ : V →ₗ[F2] F2, |fourierCoeff f φ| ≤ Mfour)
    (htwo : Probability.avg (fun x : V => f x ^ 2) ≤ Mtwo ^ 2) :
    |Probability.avg (fun x : Fin s → V =>
        (∏ i, f (x i)) * ∏ j, f (∑ i, (if M j i = 1 then x i else 0)))|
      ≤ Minf ^ (t - r) * Mfour ^ (s - r) * Mtwo ^ (2 * r) := by
  classical
  -- The `if` is the `F₂`-scalar action.
  have hite : ∀ (a : F2) (v : V), (if a = 1 then v else 0) = a • v := by
    intro a v
    rcases (by decide : ∀ a : F2, a = 0 ∨ a = 1) a with h | h
    · rw [h]; simp
    · rw [h]; simp
  -- `r` rows of `M` form a basis of its row space.
  obtain ⟨κ0, ρ, hρinj, hspρ, hliρ⟩ := exists_linearIndependent' F2 M
  let _ : Fintype κ0 := Fintype.ofInjective ρ hρinj
  let _ : DecidableEq κ0 := Classical.decEq _
  have hcard : Fintype.card κ0 = r := by
    rw [hrank, ← hspρ, ← finrank_span_eq_card hliρ]
  -- Every row is a combination of them.
  have hmem : ∀ j, M j ∈ Submodule.span F2 (Set.range (M ∘ ρ)) := by
    intro j
    rw [hspρ]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun F2).mp (hmem j)
  -- and the selected rows have the standard coefficient vectors.
  have hcρ : ∀ b, c (ρ b) = Pi.single b (1 : F2) := by
    intro b
    have hz : ∑ b', (c (ρ b) b' - (Pi.single b (1 : F2) : κ0 → F2) b') • (M ∘ ρ) b' = 0 := by
      rw [Finset.sum_congr rfl (fun b' _ => sub_smul _ _ _), Finset.sum_sub_distrib, hc (ρ b),
        Finset.sum_eq_single b
          (fun b' _ hb' => by rw [Pi.single_eq_of_ne hb', zero_smul])
          (fun hcon => absurd (Finset.mem_univ b) hcon),
        Pi.single_eq_same, one_smul]
      simp
    funext b'
    have := Fintype.linearIndependent_iff.mp hliρ _ hz b'
    linear_combination (norm := skip) this
    ring
  -- `y⃗ = M x⃗` restricted to the selected rows, and the function `h` of the paper's proof.
  let y : (Fin s → V) →ₗ[F2] (κ0 → V) :=
    { toFun := fun x b => ∑ i, M (ρ b) i • x i
      map_add' := by
        intro x1 x2
        funext b
        simp only [Pi.add_apply, smul_add]
        rw [Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        funext b
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _ }
  set hfun : (κ0 → V) → ℝ := fun u => ∏ j : Fin t, f (∑ b, c j b • u b) with hhdef
  have hcoef : ∀ j i, (∑ b, c j b * M (ρ b) i) = M j i := by
    intro j i
    have hji := congrFun (hc j) i
    simpa using hji
  have hy : ∀ x : Fin s → V, (∏ j : Fin t, f (∑ i, M j i • x i)) = hfun (y x) := by
    intro x
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    show ∑ i, M j i • x i = ∑ b, c j b • (∑ i, M (ρ b) i • x i)
    have e1 : ∀ b, c j b • (∑ i, M (ρ b) i • x i) = ∑ i, (c j b * M (ρ b) i) • x i := by
      intro b
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _
    rw [Finset.sum_congr rfl (fun b _ => e1 b), Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_smul, hcoef j i]
  -- Expand the correlation in the Fourier basis.
  have hrw : (fun x : Fin s → V =>
        (∏ i, f (x i)) * ∏ j, f (∑ i, (if M j i = 1 then x i else 0)))
      = fun x : Fin s → V => (∏ i, f (x i)) * hfun (y x) := by
    funext x
    rw [← hy x]
    congr 1
    exact Finset.prod_congr rfl fun j _ =>
      congrArg f (Finset.sum_congr rfl fun i _ => hite _ _)
  rw [hrw, avg_mul_comp_linear y (fun x : Fin s → V => ∏ i, f (x i)) hfun]
  -- The identification of `((κ₀ → V)*)` with `(V*)^{κ₀}`.
  set dual : ((κ0 → V) →ₗ[F2] F2) → (κ0 → (V →ₗ[F2] F2)) :=
    fun Θ b => Θ ∘ₗ LinearMap.single F2 (fun _ : κ0 => V) b with hdualdef
  have hdualinj : Function.Injective dual := by
    intro Θ1 Θ2 hΘ
    refine LinearMap.ext fun u => ?_
    rw [linearMap_pi_decomp Θ1 u, linearMap_pi_decomp Θ2 u]
    exact Finset.sum_congr rfl fun b _ => LinearMap.congr_fun (congrFun hΘ b) (u b)
  have hcardeq : Fintype.card ((κ0 → V) →ₗ[F2] F2) = Fintype.card (κ0 → (V →ₗ[F2] F2)) := by
    rw [card_dual_eq_card (V := κ0 → V), Fintype.card_fun, Fintype.card_fun,
      card_dual_eq_card (V := V)]
  have hdualbij : Function.Bijective dual :=
    (Fintype.bijective_iff_injective_and_card dual).mpr ⟨hdualinj, hcardeq⟩
  have hcoord : ∀ (Θ : (κ0 → V) →ₗ[F2] F2) (i : Fin s),
      (Θ ∘ₗ y) ∘ₗ LinearMap.single F2 (fun _ : Fin s => V) i
        = ∑ b, M (ρ b) i • dual Θ b := by
    intro Θ i
    ext v
    have hyi : y (LinearMap.single F2 (fun _ : Fin s => V) i v)
        = fun b => M (ρ b) i • v := by
      funext b
      show ∑ i', M (ρ b) i' • (LinearMap.single F2 (fun _ : Fin s => V) i v) i'
        = M (ρ b) i • v
      simp only [LinearMap.coe_single, Pi.single_apply]
      rw [Finset.sum_eq_single i (fun i' _ hi' => by rw [ite_eq_right hi', smul_zero])
        (fun hcon => absurd (Finset.mem_univ i) hcon), ite_eq_left rfl]
    show Θ (y (LinearMap.single F2 (fun _ : Fin s => V) i v)) = _
    rw [hyi, linearMap_pi_decomp Θ (fun b => M (ρ b) i • v), LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show LinearMap.single F2 (fun _ : κ0 => V) b (M (ρ b) i • v)
        = M (ρ b) i • LinearMap.single F2 (fun _ : κ0 => V) b v from by rw [map_smul],
      map_smul, LinearMap.smul_apply]
    rfl
  -- Cauchy–Schwarz, then the two estimates.
  have hcs : (∑ Θ : (κ0 → V) →ₗ[F2] F2,
        fourierCoeff hfun Θ * fourierCoeff (fun x : Fin s → V => ∏ i, f (x i)) (Θ ∘ₗ y)) ^ 2
      ≤ (∑ Θ : (κ0 → V) →ₗ[F2] F2, fourierCoeff hfun Θ ^ 2)
        * ∑ Θ : (κ0 → V) →ₗ[F2] F2,
            fourierCoeff (fun x : Fin s → V => ∏ i, f (x i)) (Θ ∘ₗ y) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hA : (∑ Θ : (κ0 → V) →ₗ[F2] F2, fourierCoeff hfun Θ ^ 2)
      ≤ Minf ^ (2 * (t - r)) * Mtwo ^ (2 * r) := by
    rw [← fourier_parseval hfun, hhdef]
    have hbound := lemma65_h_bound (V := V) c ρ hρinj hcρ f hinf htwo
    rwa [hcard] at hbound
  have hB : (∑ Θ : (κ0 → V) →ₗ[F2] F2,
        fourierCoeff (fun x : Fin s → V => ∏ i, f (x i)) (Θ ∘ₗ y) ^ 2)
      ≤ Mfour ^ (2 * (s - r)) * Mtwo ^ (2 * r) := by
    have hBval : ∀ Θ : (κ0 → V) →ₗ[F2] F2,
        fourierCoeff (fun x : Fin s → V => ∏ i, f (x i)) (Θ ∘ₗ y) ^ 2
          = ∏ i : Fin s, fourierCoeff f (∑ b, M (ρ b) i • dual Θ b) ^ 2 := by
      intro Θ
      rw [fourierCoeff_prod (fun _ : Fin s => f) (Θ ∘ₗ y), ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => by rw [hcoord Θ i]
    rw [Finset.sum_congr rfl (fun Θ _ => hBval Θ),
      Fintype.sum_bijective dual hdualbij _
        (fun Ξ : κ0 → (V →ₗ[F2] F2) => ∏ i : Fin s, fourierCoeff f (∑ b, M (ρ b) i • Ξ b) ^ 2)
        (fun Θ => rfl)]
    have hbound := lemma65_fourier_bound (V := V) (fun b => M (ρ b)) hliρ f hfour htwo
    rwa [hcard] at hbound
  have hMinf0 : (0 : ℝ) ≤ Minf := le_trans (abs_nonneg _) (hinf 0)
  have hMfour0 : (0 : ℝ) ≤ Mfour := le_trans (abs_nonneg _) (hfour 0)
  have hM2 : (0 : ℝ) ≤ Mtwo ^ (2 * r) := by rw [pow_mul]; positivity
  have hY0 : (0 : ℝ) ≤ Minf ^ (t - r) * Mfour ^ (s - r) * Mtwo ^ (2 * r) :=
    mul_nonneg (mul_nonneg (pow_nonneg hMinf0 _) (pow_nonneg hMfour0 _)) hM2
  have hsq1 : Minf ^ (2 * (t - r)) = (Minf ^ (t - r)) ^ 2 := by
    rw [show 2 * (t - r) = (t - r) * 2 from by ring, pow_mul]
  have hsq2 : Mfour ^ (2 * (s - r)) = (Mfour ^ (s - r)) ^ 2 := by
    rw [show 2 * (s - r) = (s - r) * 2 from by ring, pow_mul]
  have hprod : (∑ Θ : (κ0 → V) →ₗ[F2] F2, fourierCoeff hfun Θ ^ 2)
        * (∑ Θ : (κ0 → V) →ₗ[F2] F2,
            fourierCoeff (fun x : Fin s → V => ∏ i, f (x i)) (Θ ∘ₗ y) ^ 2)
      ≤ (Minf ^ (t - r) * Mfour ^ (s - r) * Mtwo ^ (2 * r)) ^ 2 := by
    refine le_trans (mul_le_mul hA hB (Finset.sum_nonneg fun Θ _ => sq_nonneg _)
      (by rw [hsq1]; positivity)) (le_of_eq ?_)
    rw [hsq1, hsq2]
    ring
  calc |∑ Θ : (κ0 → V) →ₗ[F2] F2,
          fourierCoeff hfun Θ * fourierCoeff (fun x : Fin s → V => ∏ i, f (x i)) (Θ ∘ₗ y)|
      = Real.sqrt ((∑ Θ : (κ0 → V) →ₗ[F2] F2,
          fourierCoeff hfun Θ
            * fourierCoeff (fun x : Fin s → V => ∏ i, f (x i)) (Θ ∘ₗ y)) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((Minf ^ (t - r) * Mfour ^ (s - r) * Mtwo ^ (2 * r)) ^ 2) :=
        Real.sqrt_le_sqrt (le_trans hcs hprod)
    _ = Minf ^ (t - r) * Mfour ^ (s - r) * Mtwo ^ (2 * r) := Real.sqrt_sq hY0

/-! ## §6.3: proof of Theorem 3.5

Three printed items have no declaration of their own, because the argument here is exact
where the paper approximates:

* the matrices `M` produced by the `s`-fold expansion, and the constant
  `α(s, m, ℓ) = (2^ℓ-1)⋯(2^ℓ-2^{s-1})(2^m-1)^{2m-s}`, which over-counts:
  `spanTupleSum_eq_sum_shapes` identifies the `n`-tuples of span dimension `s` with pairs
  (shape, independent `s`-tuple), a bijection rather than a bound;
* **Lemma 6.6**, the Fourier identity for a matrix `M`, which is subsumed by
  `sum_prod_le_of_pivot` and `abs_sum_shape_le`, both working directly with the pivot basis;
* **equation (7)**, the upper bound on `E_L[F_{≈1}[L]^{2m}]` obtained by summing the `lemma65`
  estimates over `s`; its content is `abs_spanTupleSum_le`, which `equation11` sums.

**From equation (11) to Theorem 3.5.**  `equation11` is the result of §6.3's expansion; from
there on §6 is arithmetic, and `prop67_log` (Proposition 6.7) and `section63_log` (the
two-case conclusion of §6.3) complete it.  Both are stated in logarithmic coordinates
`a = log₂ η`, `d = log₂ δ`, `ρ = log₂ R`, where equation (11) is linear and the argument is
real arithmetic.  Both differ from the printed version: see errata E68, E69 and E72, and the
docstrings below.
-/

section Section63

/-- **TR17-094 Proposition 6.7**, in logarithmic coordinates.

With `a = log₂ η` and `d = log₂ δ = -Λ`, equation (11) specialized to `r = m` says
`(m+1)a ≤ C + 2md` where `C = 4m²+11m+3` (`equation11`).  Together with `η ≥ δ^{2-ε}` this
gives

`(ε(m+1) - 2)·Λ ≤ C`,

and since `εm ≥ 2` the bracket is at least `ε`, while `ε²C < B` because `εm < 2 + ε`.  So
`ε³Λ < B`, contradicting the hypothesis.  The threshold `B` is a parameter because our
constant differs from the printed one: `B = 57` for `C = 4m²+5m+6`, `B = 72` for the
`C = 4m²+11m+3` that `equation11` delivers (errata E72).

**This is not the printed derivation** (errata E68).  The paper reaches `ε²Λ < 40` through
`δ^{2m/(m+1)} ≤ δ^{2-1/(m+1)}`, which is the wrong way round for `δ < 1`: `δ^a` decreases in
`a` and `2m/(m+1) = 2 - 2/(m+1) < 2 - 1/(m+1)`.  The factor of two in that exponent is
exactly what turns `ε³Λ` into `ε²Λ`, so Theorem 3.5's printed condition
`√(40/log₂(1/δ)) < ε` is too weak for this step. -/
theorem prop67_log {a d Lam eps C B : ℝ} {m : ℕ}
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hm : 2 / eps ≤ (m : ℝ)) (hm' : (m : ℝ) < 2 / eps + 1)
    (hB0 : 0 < B) (hCb : eps ^ 2 * C < B)
    (hd : d = -Lam) (hLam : B < eps ^ 3 * Lam)
    (hde : (2 - eps) * d ≤ a)
    (hb : ((m : ℝ) + 1) * a ≤ C + 2 * (m : ℝ) * d) : False := by
  have hem : 2 ≤ eps * (m : ℝ) := by
    rw [div_le_iff₀ heps0] at hm
    linarith
  have hem' : eps * (m : ℝ) < 2 + eps := by
    have h := (mul_lt_mul_of_pos_left hm' heps0)
    rw [mul_add, mul_div_cancel₀ _ heps0.ne', mul_one] at h
    linarith
  have hLam0 : 0 < Lam := by nlinarith [pow_pos heps0 3]
  have hm0 : (0 : ℝ) < (m : ℝ) := by nlinarith
  -- `(ε(m+1) - 2)·Λ ≤ C`.
  have hmul : ((m : ℝ) + 1) * ((2 - eps) * d) ≤ ((m : ℝ) + 1) * a :=
    mul_le_mul_of_nonneg_left hde (by linarith)
  have hkey : (eps * ((m : ℝ) + 1) - 2) * Lam ≤ C := by
    rw [hd] at hmul
    nlinarith [hmul, hb]
  -- `ε ≤ ε(m+1) - 2` and hence `ε·Λ ≤ C`.
  have hlow : eps ≤ eps * ((m : ℝ) + 1) - 2 := by nlinarith
  have hepsLam : eps * Lam ≤ C := by nlinarith [hkey, hlow, hLam0]
  nlinarith [hepsLam, hCb, pow_pos heps0 2,
    mul_le_mul_of_nonneg_left hepsLam (pow_pos heps0 2).le]

/-- The constant `C` of `equation11` satisfies the numeric hypothesis both cases need:
`ε²(4m²+11m+3) < 4(2+ε)² + 11ε(2+ε) + 3 = 19 + 38ε + 15ε² < 72`.

The printed constant in equation (11) is `4m²+5m+6`, for which the same computation gives
`22 + 26ε + 9ε² < 57`; our count loses `6m - 3` in the exponent, so the threshold at which both
`prop67_log` and `section63_log` are instantiated moves from `57` to `72`.  See errata E72. -/
theorem eps_sq_mul_C_lt {eps : ℝ} {m : ℕ} (heps0 : 0 < eps) (heps1 : eps < 1)
    (hm : 2 / eps ≤ (m : ℝ)) (hm' : (m : ℝ) < 2 / eps + 1) :
    eps ^ 2 * (4 * (m : ℝ) ^ 2 + 11 * (m : ℝ) + 3) < 72 := by
  have hem : 2 ≤ eps * (m : ℝ) := by
    rw [div_le_iff₀ heps0] at hm
    linarith
  have hem' : eps * (m : ℝ) < 2 + eps := by
    have h := mul_lt_mul_of_pos_left hm' heps0
    rw [mul_add, mul_div_cancel₀ _ heps0.ne', mul_one] at h
    linarith
  nlinarith [hem, hem', heps0, heps1, sq_nonneg (eps * (m : ℝ) - 2)]

/-- **The conclusion of TR17-094 §6.3**, in logarithmic coordinates: the two cases after
equation (11).

With `a = log₂ η`, `d = log₂ δ`, `ρ = log₂ R` and `C = 4m²+11m+3`, equation (11) reads
`(2m+1)a - C - 2md ≤ 2mρ + r(a - 2ρ)`.  Proposition 6.7 supplies `r ≤ m-1`, and then:

* if `η ≤ R²` (`a ≤ 2ρ`) the `r`-term is `≤ 0`, so `2mρ ≥ (2m+1)a - C - 2md`;
* if `η > R²` (`a > 2ρ`) it is `≤ (m-1)(a-2ρ)`, so `2ρ ≥ (m+2)a - C - 2md`.

Either way `ρ ≥ (1+ε/4)a - d - B/(2ε²)`, i.e. `R ≥ 2^{-B/(2ε²)}·η^{1+ε/4}/δ`.  Both
cases reduce to `C·ε² < B`, which follows from `εm < 2+ε`; the second also uses that
`2 - ε - εm + ε²/2 < 0` when `εm ≥ 2`, so the `d`-terms help rather than hurt.

The paper's constant is `2^{-80/ε²}`, obtained by bounding `C ≤ 16m²` and discarding the
`δ`-dependent gain `η^{m/2}/δ^{m-1} ≥ 1`; keeping `C` gives `B/(2ε²)` instead, which is
`29/ε²` for the printed `C` and `36/ε²` for the `C = 4m²+11m+3` of `equation11`.  All of these
refute `(1, 2^{-80/ε²}η^{1+ε/4}/δ)`-pseudorandomness; none reaches the printed `2^{-20/ε²}`
(see errata E69 and E72). -/
theorem section63_log {a d rho eps C B : ℝ} {m r : ℕ}
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hm : 2 / eps ≤ (m : ℝ)) (hm' : (m : ℝ) < 2 / eps + 1)
    (hB0 : 0 < B) (hCb : eps ^ 2 * C < B)
    (hd0 : d < 0) (ha0 : a < 0) (hde : (2 - eps) * d ≤ a)
    (hr0 : (0 : ℝ) ≤ (r : ℝ)) (hrm : (r : ℝ) ≤ (m : ℝ) - 1)
    (h11 : (2 * (m : ℝ) + 1) * a - C - 2 * (m : ℝ) * d
        ≤ 2 * (m : ℝ) * rho + (r : ℝ) * (a - 2 * rho)) :
    (1 + eps / 4) * a - d - B / (2 * eps ^ 2) ≤ rho := by
  have hem : 2 ≤ eps * (m : ℝ) := by
    rw [div_le_iff₀ heps0] at hm
    linarith
  have hem' : eps * (m : ℝ) < 2 + eps := by
    have h := mul_lt_mul_of_pos_left hm' heps0
    rw [mul_add, mul_div_cancel₀ _ heps0.ne', mul_one] at h
    linarith
  have hm2 : (2 : ℝ) < (m : ℝ) := by nlinarith
  have heps2 : (0 : ℝ) < eps ^ 2 := by positivity
  set K : ℝ := B / (2 * eps ^ 2) with hKdef
  have hK : K * eps ^ 2 = B / 2 := by
    rw [hKdef]
    field_simp
  -- `C·ε² < B`, the single numeric input to both cases.
  have hCe : C * eps ^ 2 < B := by linarith [hCb]
  have hK1 : C ≤ 2 * K := by nlinarith [hK, hCe, heps2]
  have hKm : C ≤ 2 * (m : ℝ) * K := by nlinarith [hK, hCe, heps2, hm2, hB0]
  rcases le_or_gt (a - 2 * rho) 0 with hcase | hcase
  · -- `η ≤ R²`.
    have hdrop : (r : ℝ) * (a - 2 * rho) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0 hcase
    have hA : (2 * (m : ℝ) + 1) * a - C - 2 * (m : ℝ) * d ≤ 2 * (m : ℝ) * rho := by
      linarith
    have hA1 : 0 ≤ a * (1 - eps * (m : ℝ) / 2) := by
      have h1 : (0 : ℝ) ≤ -a := by linarith
      have h2 : (0 : ℝ) ≤ -(1 - eps * (m : ℝ) / 2) := by linarith
      nlinarith [mul_nonneg h1 h2]
    nlinarith [hA, hA1, hKm, hm2]
  · -- `η > R²`.
    have hdrop : (r : ℝ) * (a - 2 * rho) ≤ ((m : ℝ) - 1) * (a - 2 * rho) :=
      mul_le_mul_of_nonneg_right hrm hcase.le
    have hB : (2 * (m : ℝ) + 1) * a - C - 2 * (m : ℝ) * d
        ≤ 2 * rho + ((m : ℝ) - 1) * a := by nlinarith [h11, hdrop]
    have hB1 : (2 - eps) * d * ((m : ℝ) - eps / 2) ≤ a * ((m : ℝ) - eps / 2) :=
      mul_le_mul_of_nonneg_right hde (by linarith)
    have hB2 : 0 ≤ d * (2 - eps - eps * (m : ℝ) + eps ^ 2 / 2) := by
      have h1 : (0 : ℝ) ≤ -d := by linarith
      have h2 : (0 : ℝ) ≤ -(2 - eps - eps * (m : ℝ) + eps ^ 2 / 2) := by nlinarith
      nlinarith [mul_nonneg h1 h2]
    nlinarith [hB, hB1, hB2, hK1]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The `n`-th moment of a level lift.**  `∑_L (∑_{L_i ⊆ L} g)^n` opens over `n`-tuples of
`i`-spaces, each weighted by the number of `ℓ`-spaces above their joint span:

`∑_L F[L]^n = ∑_{q : (Fin n) → [V choose i]} (∏_a g(q a))·#{L ⊇ ⨆_a q a}`.

This is `sum_levelLift_pow_four_level` for a general exponent: §5.2 and §7.5 need only
`n = 4`, but the expansion of §6.3 needs `n = 2m`. -/
theorem sum_levelLift_pow_level {i n : ℕ} (g : GrVertex i V → ℝ) :
    ∑ L : GrVertex ell V, levelLift i ell g L ^ n
      = ∑ q : Fin n → GrVertex i V, (∏ a, g (q a))
          * ((grSlice ell (⨆ a, ((q a : Submodule F2 V))) ⊤).card : ℝ) := by
  classical
  have hstep : ∀ L : GrVertex ell V, levelLift i ell g L ^ n
      = ∑ q ∈ Fintype.piFinset (fun _ : Fin n => subVertices i L), ∏ a, g (q a) := by
    intro L
    have h1 : (∑ Li ∈ subVertices i L, g Li) ^ n
        = ∏ _a : Fin n, ∑ Li ∈ subVertices i L, g Li := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [levelLift, h1, Finset.prod_univ_sum]
  rw [Finset.sum_congr rfl fun L _ => hstep L]
  rw [Finset.sum_comm' (s := (Finset.univ : Finset (GrVertex ell V)))
    (t := fun L : GrVertex ell V => Fintype.piFinset (fun _ : Fin n => subVertices i L))
    (t' := (Finset.univ : Finset (Fin n → GrVertex i V)))
    (s' := fun q : Fin n → GrVertex i V =>
      grSlice ell (⨆ a, ((q a : Submodule F2 V))) ⊤)
    (f := fun (_ : GrVertex ell V) (q : Fin n → GrVertex i V) => ∏ a, g (q a))
    (fun L q => by
      rw [Fintype.mem_piFinset, mem_grSlice]
      constructor
      · intro h
        exact ⟨⟨iSup_le fun a => mem_subVertices.mp (h.2 a), le_top⟩, Finset.mem_univ _⟩
      · intro h
        exact ⟨Finset.mem_univ _, fun a => mem_subVertices.mpr (le_trans (le_iSup
          (fun a : Fin n => ((q a : Submodule F2 V))) a) h.1.1)⟩)]
  exact Finset.sum_congr rfl fun q _ => by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

open Boolean
open Classical in
/-- **Level-one tuples are point tuples.**  Under the identification of lines with nonzero
vectors, an `n`-tuple sum over `[V choose 1]` weighted by any function of the joint span
becomes an `n`-tuple sum over `V` weighted by the span of the tuple: the terms with a zero
entry drop out because `pointFun g 0 = 0`.

This puts §6.3's moment expansion into the form to which `lemma65` applies. -/
theorem sum_tuple_pointFun {n : ℕ} (g : GrVertex 1 V → ℝ) (w : Submodule F2 V → ℝ) :
    ∑ v : Fin n → V, (∏ a, pointFun g (v a)) * w (Submodule.span F2 (Set.range v))
      = ∑ q : Fin n → GrVertex 1 V, (∏ a, g (q a))
          * w (⨆ a, ((q a : Submodule F2 V))) := by
  classical
  set e : { x : V // x ≠ 0 } ≃ GrVertex 1 V :=
    Equiv.ofBijective _ bijective_span_singleton with hedef
  set φ : (Fin n → GrVertex 1 V) → (Fin n → V) := fun q a => ((e.symm (q a) : V)) with hφdef
  have hne : ∀ (q : Fin n → GrVertex 1 V) (a : Fin n), φ q a ≠ 0 := fun q a => (e.symm (q a)).2
  have hpt : ∀ (q : Fin n → GrVertex 1 V) (a : Fin n),
      Submodule.span F2 ({φ q a} : Set V) = (q a : Submodule F2 V) := by
    intro q a
    have h := e.apply_symm_apply (q a)
    rw [hedef] at h
    exact congrArg Subtype.val h
  have hφinj : Function.Injective φ := by
    intro q1 q2 h
    funext a
    exact e.symm.injective (Subtype.ext (congrFun h a))
  have hspan : ∀ q : Fin n → GrVertex 1 V,
      Submodule.span F2 (Set.range (φ q)) = ⨆ a, ((q a : Submodule F2 V)) := by
    intro q
    rw [Submodule.span_range_eq_iSup]
    exact iSup_congr fun a => hpt q a
  have hprod : ∀ q : Fin n → GrVertex 1 V,
      (∏ a, pointFun g (φ q a)) = ∏ a, g (q a) := by
    intro q
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [pointFun, dite_eq_right (hne q a)]
    exact congrArg g (Subtype.ext (hpt q a))
  have hvanish : ∀ v : Fin n → V, v ∈ (Finset.univ : Finset (Fin n → V)) →
      v ∉ Finset.univ.image φ →
      (∏ a, pointFun g (v a)) * w (Submodule.span F2 (Set.range v)) = 0 := by
    intro v _ hv
    by_cases hall : ∀ a, v a ≠ 0
    · exfalso
      refine hv (Finset.mem_image.mpr ⟨fun a => e ⟨v a, hall a⟩, Finset.mem_univ _, ?_⟩)
      funext a
      rw [hφdef]
      simp only [Equiv.symm_apply_apply]
    · push Not at hall
      obtain ⟨a, ha⟩ := hall
      have : (∏ a, pointFun g (v a)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) (by rw [ha, pointFun_zero])
      rw [this, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ)) hvanish,
    Finset.sum_image (fun q1 _ q2 _ h => hφinj h)]
  exact Finset.sum_congr rfl fun q _ => by rw [hprod q, hspan q]

/-! ### Equation (8)'s `R` controls `f_{≈1}`

`R` is the largest level-one zoom deviation, i.e. the least `R` for which `F` is
`(1, R)`-pseudorandom.  §6.3 applies `lemma65` with three norms of `f_{≈1}`:
`‖f_{≈1}‖_∞ ≤ R` directly from the zoom-in half of `(1,R)`-pseudorandomness, and
`‖f̂_{≈1}‖_∞ ≤ R/[ℓ 1]` from Lemma 4.2 plus the zoom-out half.  (The `L²` norm comes from
Claim 6.2.) -/

omit [DecidableEq V] in
/-- `‖f_{≈1}‖_∞ ≤ R`: each `f_{≈1}(L₁) = μ_{L₁,in}(F) - μ(F)` is a level-one zoom-in
deviation. -/
theorem abs_fApprox_one_le (hell : 1 ≤ ell) (hkl : ell < Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {R : ℝ} (hpr : PseudorandomFun ell 1 R F) (L1 : GrVertex 1 V) :
    |fApprox ell F 1 L1| ≤ R := by
  rw [fApprox_one]
  have h := hpr (L1 : Submodule F2 V) ⊤ le_top (by rw [L1.2]; omega)
    (by rw [finrank_top]; omega) (by rw [L1.2]; simp)
  rwa [← zoomIn_def] at h

/-- The point form of `abs_fApprox_one_le`; at `0` the bound is `0 ≤ R`. -/
theorem abs_pointFun_fApprox_one_le (hell : 1 ≤ ell) (hkl : ell < Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {R : ℝ} (hR : 0 ≤ R) (hpr : PseudorandomFun ell 1 R F) (x : V) :
    |pointFun (fApprox ell F 1) x| ≤ R := by
  by_cases hx : x = 0
  · rw [hx, pointFun_zero, abs_zero]
    exact hR
  · rw [pointFun, dite_eq_right hx]
    exact abs_fApprox_one_le hell hkl hpr _

/-- `‖f̂_{≈1}‖_∞ ≤ R/[ℓ 1]`: Lemma 4.2 turns each Fourier coefficient into `c₁(k,ℓ)` times a
level-one zoom-out deviation, and `c₁ ≤ 1/[ℓ 1]` (`lemma42_coeff_le`).  At `φ = 0` the
coefficient is the mean, which vanishes (`sum_pointFun_fApprox_one_eq_zero`). -/
theorem abs_fourierCoeff_fApprox_one_le (hell : 1 ≤ ell) (hkl : ell < Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {R : ℝ} (hR : 0 ≤ R) (hpr : PseudorandomFun ell 1 R F)
    (φ : V →ₗ[F2] F2) :
    |fourierCoeff (pointFun (fApprox ell F 1)) φ| ≤ R / (gauss2 ell 1 : ℝ) := by
  classical
  have hg1 : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by
    exact_mod_cast gauss2_pos (by omega)
  by_cases hφ : φ = 0
  · have hzero : fourierCoeff (pointFun (fApprox ell F 1)) φ = 0 := by
      rw [hφ, fourierCoeff, Probability.avg]
      simp only [LinearMap.zero_apply, f2Sign_zero, mul_one]
      rw [sum_pointFun_fApprox_one_eq_zero hell (by omega) F, zero_div]
    rw [hzero, abs_zero]
    positivity
  · -- The zoom-out deviation at `ker φ`.
    have hcod : submoduleCodim (assocHyperplane φ) = 1 := submoduleCodim_assocHyperplane hφ
    have hrank : ell ≤ Module.finrank F2 (assocHyperplane φ) := by
      unfold submoduleCodim at hcod
      have h := Submodule.finrank_le (assocHyperplane φ)
      omega
    have hzo := hpr ⊥ (assocHyperplane φ) bot_le (by simp) hrank (by simp [hcod])
    rw [← zoomOut_def] at hzo
    rw [lemma42 hell hkl F hφ, abs_mul,
      abs_of_nonneg (lemma42_coeff_nonneg (V := V) (ell := ell) hell hkl)]
    calc (gauss2 (Module.finrank F2 V - 1) ell : ℝ)
            / ((gauss2 (Module.finrank F2 V) ell : ℝ)
              - (gauss2 (Module.finrank F2 V - 1) ell : ℝ))
          * |zoomOut ell (assocHyperplane φ) F - grMu F|
        ≤ (1 / (gauss2 ell 1 : ℝ)) * R := by
          exact mul_le_mul (lemma42_coeff_le hell hkl) hzo (abs_nonneg _) (by positivity)
      _ = R / (gauss2 ell 1 : ℝ) := by ring

open Boolean
open Classical in
/-- The sum `Σ_s` of §6.3: `∑ ∏_a g(v a)` over the `n`-tuples `v` of points whose span has
dimension exactly `s`. -/
def spanTupleSum (n : ℕ) (g : V → ℝ) (s : ℕ) : ℝ :=
  ∑ v ∈ Finset.univ.filter
      (fun v : Fin n → V => Module.finrank F2 (Submodule.span F2 (Set.range v)) = s),
    ∏ a, g (v a)

open Boolean
open Classical in
/-- **The `n`-th moment of a level-one lift, grouped by the span dimension.**

`∑_L F̃₁[L]^n = ∑_{s ≤ ℓ} [k-s, ℓ-s]·Σ_s`, because the number of `ℓ`-spaces above a fixed
`s`-space is `[k-s, ℓ-s]` (`card_grSlice_top`) and is zero once `s > ℓ`
(`card_grSlice_top_eq_zero`).  This is §6.3's starting point, with the paper's
over-counting replaced by an exact partition. -/
theorem sum_levelLift_one_pow_grouped (n : ℕ) (hell : ell ≤ Module.finrank F2 V)
    (g : GrVertex 1 V → ℝ) :
    ∑ L : GrVertex ell V, levelLift 1 ell g L ^ n
      = ∑ s ∈ Finset.range (ell + 1),
          (gauss2 (Module.finrank F2 V - s) (ell - s) : ℝ)
            * spanTupleSum n (pointFun g) s := by
  classical
  rw [sum_levelLift_pow_level,
    ← sum_tuple_pointFun (n := n) g (fun Q => ((grSlice ell Q ⊤).card : ℝ))]
  -- Partition the tuples by the dimension of their span.
  have hmaps : ∀ v ∈ (Finset.univ : Finset (Fin n → V)),
      Module.finrank F2 (Submodule.span F2 (Set.range v))
        ∈ Finset.range (Module.finrank F2 V + 1) := by
    intro v _
    exact Finset.mem_range.mpr (by
      have := Submodule.finrank_le (Submodule.span F2 (Set.range v))
      omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun v : Fin n → V => (∏ a, pointFun g (v a))
      * ((grSlice ell (Submodule.span F2 (Set.range v)) ⊤).card : ℝ))]
  -- Each fibre contributes its weight times `Σ_s`.
  have hfib : ∀ s ∈ Finset.range (Module.finrank F2 V + 1),
      (∑ v ∈ Finset.univ.filter
          (fun v : Fin n → V => Module.finrank F2 (Submodule.span F2 (Set.range v)) = s),
        (∏ a, pointFun g (v a))
          * ((grSlice ell (Submodule.span F2 (Set.range v)) ⊤).card : ℝ))
        = (if s ≤ ell then (gauss2 (Module.finrank F2 V - s) (ell - s) : ℝ) else 0)
            * spanTupleSum n (pointFun g) s := by
    intro s _
    rw [spanTupleSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hdim : Module.finrank F2 (Submodule.span F2 (Set.range v)) = s :=
      (Finset.mem_filter.mp hv).2
    by_cases hs : s ≤ ell
    · rw [ite_eq_left hs, card_grSlice_top ell _ (by omega), hdim]
      ring
    · rw [ite_eq_right hs, card_grSlice_top_eq_zero ell _ (by omega)]
      push_cast
      ring
  rw [Finset.sum_congr rfl hfib]
  -- Drop the dimensions above `ℓ`.
  have hdrop : ∑ x ∈ Finset.range (Module.finrank F2 V + 1),
        (if x ≤ ell then (gauss2 (Module.finrank F2 V - x) (ell - x) : ℝ) else 0)
          * spanTupleSum n (pointFun g) x
      = ∑ s ∈ Finset.range (ell + 1),
          (if s ≤ ell then (gauss2 (Module.finrank F2 V - s) (ell - s) : ℝ) else 0)
            * spanTupleSum n (pointFun g) s := by
    have hsub : Finset.range (ell + 1) ⊆ Finset.range (Module.finrank F2 V + 1) := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    refine (Finset.sum_subset hsub ?_).symm
    intro s _ hs
    simp only [Finset.mem_range, not_lt] at hs
    rw [ite_eq_right (by omega), zero_mul]
  rw [hdrop]
  exact Finset.sum_congr rfl fun s hs => by
    have h := Finset.mem_range.mp hs
    rw [ite_eq_left (by omega : s ≤ ell)]

/-! ### The greedy pivot positions of a tuple

§6.3 splits an `n`-tuple `v` of span dimension `s` into `s` "independent" entries and
`n - s` entries determined by them.  The canonical such split is the greedy one: a position
is a **pivot** when its entry is not already in the span of the earlier entries.  The number
of pivots is exactly the dimension of the span (`card_pivotSet`), the pivot entries are
linearly independent (`linearIndependent_pivotSet`), and every non-pivot entry lies in the
span of the earlier pivots (`mem_span_earlier_pivots`). -/

open Boolean
open Classical in
/-- The span of the entries of `v` strictly before position `j`. -/
def prefixSpan {n : ℕ} (v : Fin n → V) (j : ℕ) : Submodule F2 V :=
  Submodule.span F2 (v '' {b : Fin n | (b : ℕ) < j})

open Boolean
open Classical in
/-- The greedy pivot positions: those where a new dimension appears. -/
def pivotSet {n : ℕ} (v : Fin n → V) : Finset (Fin n) :=
  Finset.univ.filter (fun a => v a ∉ prefixSpan v (a : ℕ))

omit [Fintype V] [DecidableEq V] in
/-- The empty prefix spans `⊥`. -/
theorem prefixSpan_zero {n : ℕ} (v : Fin n → V) : prefixSpan v 0 = ⊥ := by
  rw [prefixSpan, show {b : Fin n | (b : ℕ) < 0} = ∅ from by ext b; simp,
    Set.image_empty, Submodule.span_empty]

omit [Fintype V] [DecidableEq V] in
/-- The full prefix spans the whole tuple. -/
theorem prefixSpan_len {n : ℕ} (v : Fin n → V) :
    prefixSpan v n = Submodule.span F2 (Set.range v) := by
  rw [prefixSpan, show {b : Fin n | (b : ℕ) < n} = Set.univ from by ext b; simp,
    Set.image_univ]

omit [Fintype V] [DecidableEq V] in
/-- Extending the prefix by one position adjoins that one vector.  This is the step that
makes `pivotSet` a greedy basis selection: `v j` is a pivot exactly when it escapes
`prefixSpan v j`. -/
theorem prefixSpan_succ {n : ℕ} (v : Fin n → V) {j : ℕ} (hj : j < n) :
    prefixSpan v (j + 1) = prefixSpan v j ⊔ Submodule.span F2 {v ⟨j, hj⟩} := by
  have hset : {b : Fin n | (b : ℕ) < j + 1}
      = {b : Fin n | (b : ℕ) < j} ∪ {(⟨j, hj⟩ : Fin n)} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Fin.ext h')
    · rintro (h | rfl)
      · omega
      · simp
  rw [prefixSpan, prefixSpan, hset, Set.image_union, Set.image_singleton,
    Submodule.span_union]

omit [Fintype V] [DecidableEq V] in
/-- Past the end of the tuple the prefix span stops growing. -/
theorem prefixSpan_of_len_le {n : ℕ} (v : Fin n → V) {j : ℕ} (hj : n ≤ j) :
    prefixSpan v (j + 1) = prefixSpan v j := by
  rw [prefixSpan, prefixSpan]
  congr 2
  ext b
  simp only [Set.mem_ofPred_eq]
  have := b.isLt
  omega

omit [DecidableEq V] in
/-- Adjoining a vector outside a subspace raises the dimension by exactly one. -/
theorem finrank_sup_span_singleton {A : Submodule F2 V} {x : V} (hx : x ∉ A) :
    Module.finrank F2 (A ⊔ Submodule.span F2 ({x} : Set V) : Submodule F2 V)
      = Module.finrank F2 A + 1 := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ A.zero_mem)
  have hinf : A ⊓ Submodule.span F2 ({x} : Set V) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro y ⟨hyA, hyS⟩
    rcases eq_zero_or_eq_of_mem_span_singleton hyS with h | h
    · exact h
    · exact absurd (h ▸ hyA) hx
  have h := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span F2 ({x} : Set V))
  rw [hinf, finrank_bot, finrank_span_singleton (K := F2) hx0] at h
  omega

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The greedy count.**  The dimension of the prefix span at `j` is the number of pivot
positions before `j`. -/
theorem finrank_prefixSpan {n : ℕ} (v : Fin n → V) (j : ℕ) :
    Module.finrank F2 (prefixSpan v j)
      = (Finset.univ.filter
          (fun a : Fin n => (a : ℕ) < j ∧ v a ∉ prefixSpan v (a : ℕ))).card := by
  classical
  induction j with
  | zero =>
      rw [prefixSpan_zero, finrank_bot]
      simp
  | succ j ih =>
      by_cases hj : j < n
      · by_cases hin : v ⟨j, hj⟩ ∈ prefixSpan v j
        · -- No new dimension: the filter is unchanged.
          have hfil : (Finset.univ.filter
                (fun a : Fin n => (a : ℕ) < j + 1 ∧ v a ∉ prefixSpan v (a : ℕ)))
              = Finset.univ.filter
                (fun a : Fin n => (a : ℕ) < j ∧ v a ∉ prefixSpan v (a : ℕ)) := by
            ext a
            rw [Finset.mem_filter, Finset.mem_filter]
            constructor
            · rintro ⟨-, h1, h2⟩
              refine ⟨Finset.mem_univ _, ?_, h2⟩
              by_cases hae : (a : ℕ) = j
              · exfalso
                have hae' : a = (⟨j, hj⟩ : Fin n) := Fin.ext hae
                rw [hae'] at h2
                exact h2 hin
              · omega
            · rintro ⟨-, h1, h2⟩
              exact ⟨Finset.mem_univ _, by omega, h2⟩
          rw [prefixSpan_succ v hj, hfil,
            sup_eq_left.mpr (Submodule.span_le.mpr (by simpa using hin)), ih]
        · -- A new dimension: the pivot `j` joins the filter.
          have hfil : (Finset.univ.filter
                (fun a : Fin n => (a : ℕ) < j + 1 ∧ v a ∉ prefixSpan v (a : ℕ)))
              = insert (⟨j, hj⟩ : Fin n) (Finset.univ.filter
                  (fun a : Fin n => (a : ℕ) < j ∧ v a ∉ prefixSpan v (a : ℕ))) := by
            ext a
            rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
            constructor
            · rintro ⟨-, h1, h2⟩
              by_cases hae : (a : ℕ) = j
              · exact Or.inl (Fin.ext hae)
              · exact Or.inr ⟨Finset.mem_univ _, by omega, h2⟩
            · rintro (rfl | ⟨-, h1, h2⟩)
              · exact ⟨Finset.mem_univ _, Nat.lt_succ_self j, hin⟩
              · exact ⟨Finset.mem_univ _, by omega, h2⟩
          have hnotmem : (⟨j, hj⟩ : Fin n) ∉ Finset.univ.filter
              (fun a : Fin n => (a : ℕ) < j ∧ v a ∉ prefixSpan v (a : ℕ)) := by
            rw [Finset.mem_filter]
            rintro ⟨-, h1, -⟩
            exact absurd h1 (lt_irrefl j)
          rw [prefixSpan_succ v hj, hfil, Finset.card_insert_of_notMem hnotmem, ← ih,
            finrank_sup_span_singleton hin]
      · rw [prefixSpan_of_len_le v (by omega), ih]
        congr 1
        ext a
        rw [Finset.mem_filter, Finset.mem_filter]
        have := a.isLt
        constructor
        · rintro ⟨-, -, h2⟩
          exact ⟨Finset.mem_univ _, by omega, h2⟩
        · rintro ⟨-, -, h2⟩
          exact ⟨Finset.mem_univ _, by omega, h2⟩

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The number of pivots is the dimension of the span.** -/
theorem card_pivotSet {n : ℕ} (v : Fin n → V) :
    (pivotSet v).card = Module.finrank F2 (Submodule.span F2 (Set.range v)) := by
  classical
  rw [← prefixSpan_len v, finrank_prefixSpan v n, pivotSet]
  congr 1
  ext a
  rw [Finset.mem_filter, Finset.mem_filter]
  have := a.isLt
  constructor
  · rintro ⟨-, h2⟩
    exact ⟨Finset.mem_univ _, by omega, h2⟩
  · rintro ⟨-, -, h2⟩
    exact ⟨Finset.mem_univ _, h2⟩

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- **The pivots span.**  Each prefix span is already spanned by the pivots below it, so at
`j = n` the pivot entries span the whole tuple's span. -/
theorem prefixSpan_eq_span_pivots {n : ℕ} (v : Fin n → V) (j : ℕ) :
    prefixSpan v j
      = Submodule.span F2 (v '' {a : Fin n | a ∈ pivotSet v ∧ (a : ℕ) < j}) := by
  classical
  induction j with
  | zero =>
      rw [prefixSpan_zero, show {a : Fin n | a ∈ pivotSet v ∧ (a : ℕ) < 0} = ∅ from by
        ext a; simp, Set.image_empty, Submodule.span_empty]
  | succ j ih =>
      by_cases hj : j < n
      · by_cases hin : v ⟨j, hj⟩ ∈ prefixSpan v j
        · -- Not a pivot: neither side changes.
          have hset : {a : Fin n | a ∈ pivotSet v ∧ (a : ℕ) < j + 1}
              = {a : Fin n | a ∈ pivotSet v ∧ (a : ℕ) < j} := by
            ext a
            simp only [Set.mem_ofPred_eq]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨h1, ?_⟩
              by_cases hae : (a : ℕ) = j
              · exfalso
                have hae' : a = (⟨j, hj⟩ : Fin n) := Fin.ext hae
                rw [pivotSet, Finset.mem_filter, hae'] at h1
                exact h1.2 hin
              · omega
            · rintro ⟨h1, h2⟩
              exact ⟨h1, by omega⟩
          rw [prefixSpan_succ v hj, hset, ← ih,
            sup_eq_left.mpr (Submodule.span_le.mpr (by simpa using hin))]
        · -- A pivot: both sides gain `v j`.
          have hmem : (⟨j, hj⟩ : Fin n) ∈ pivotSet v := by
            rw [pivotSet, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hin⟩
          have hset : {a : Fin n | a ∈ pivotSet v ∧ (a : ℕ) < j + 1}
              = {a : Fin n | a ∈ pivotSet v ∧ (a : ℕ) < j} ∪ {(⟨j, hj⟩ : Fin n)} := by
            ext a
            simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases hae : (a : ℕ) = j
              · exact Or.inr (Fin.ext hae)
              · exact Or.inl ⟨h1, by omega⟩
            · rintro (⟨h1, h2⟩ | rfl)
              · exact ⟨h1, by omega⟩
              · exact ⟨hmem, Nat.lt_succ_self j⟩
          rw [prefixSpan_succ v hj, hset, Set.image_union, Set.image_singleton,
            Submodule.span_union, ih]
      · rw [prefixSpan_of_len_le v (by omega), ih]
        congr 2
        ext a
        simp only [Set.mem_ofPred_eq]
        have := a.isLt
        constructor
        · rintro ⟨h1, -⟩
          exact ⟨h1, by omega⟩
        · rintro ⟨h1, -⟩
          exact ⟨h1, by omega⟩

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- The pivot entries span the whole tuple. -/
theorem span_range_eq_span_pivots {n : ℕ} (v : Fin n → V) :
    Submodule.span F2 (Set.range v)
      = Submodule.span F2 (v '' (pivotSet v : Set (Fin n))) := by
  classical
  rw [← prefixSpan_len v, prefixSpan_eq_span_pivots v n]
  congr 2
  ext a
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  exact ⟨fun h => h.1, fun h => ⟨h, a.isLt⟩⟩

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- **Every non-pivot entry is in the span of the strictly earlier pivots.**  This is what the
reconstruction of a tuple from its pivots uses. -/
theorem mem_span_earlier_pivots {n : ℕ} (v : Fin n → V) (b : Fin n)
    (hb : b ∉ pivotSet v) :
    v b ∈ Submodule.span F2
      (v '' {a : Fin n | a ∈ pivotSet v ∧ (a : ℕ) < (b : ℕ)}) := by
  classical
  rw [← prefixSpan_eq_span_pivots v (b : ℕ)]
  rw [pivotSet, Finset.mem_filter] at hb
  push Not at hb
  exact hb (Finset.mem_univ _)

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- **The pivot entries are linearly independent.**  In a nontrivial relation, the largest
pivot in the support would lie in the span of the strictly earlier pivots — contradicting
that it is a pivot.  (Over `F₂` its coefficient is `1`, and `-x = x`.) -/
theorem linearIndependent_pivotSet {n : ℕ} (v : Fin n → V) :
    LinearIndependent F2 (fun a : (pivotSet v : Finset (Fin n)) => v (a : Fin n)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc b0
  by_contra hne0
  set c' : Fin n → F2 := fun a => if h : a ∈ pivotSet v then c ⟨a, h⟩ else 0 with hc'def
  have hsum : ∑ a ∈ pivotSet v, c' a • v a = 0 := by
    rw [← Finset.sum_attach (pivotSet v) (fun a => c' a • v a), ← hc]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hc'def]
    simp only [dite_eq_left b.2]
  set T : Finset (Fin n) := (pivotSet v).filter (fun a => c' a ≠ 0) with hTdef
  have hb0T : (b0 : Fin n) ∈ T := by
    rw [hTdef, Finset.mem_filter]
    refine ⟨b0.2, ?_⟩
    rw [hc'def]
    simpa only [dite_eq_left b0.2] using hne0
  have hTne : T.Nonempty := ⟨_, hb0T⟩
  set a0 : Fin n := T.max' hTne with ha0def
  have ha0T : a0 ∈ T := T.max'_mem hTne
  have ha0piv : a0 ∈ pivotSet v := (Finset.mem_filter.mp ha0T).1
  have hca0 : c' a0 = 1 := by
    have h := (Finset.mem_filter.mp ha0T).2
    rcases (by decide : ∀ x : F2, x = 0 ∨ x = 1) (c' a0) with h0 | h1
    · exact absurd h0 h
    · exact h1
  have hsumT : ∑ a ∈ T, c' a • v a = 0 := by
    refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_) hsum
    intro x _ hx
    have : c' x = 0 := by
      by_contra hcx
      exact hx (by rw [hTdef, Finset.mem_filter]; exact ⟨‹x ∈ pivotSet v›, hcx⟩)
    rw [this, zero_smul]
  have hsplit := Finset.add_sum_erase T (fun a => c' a • v a) ha0T
  rw [hsumT, hca0, one_smul] at hsplit
  have hva0 : v a0 = ∑ a ∈ T.erase a0, c' a • v a :=
    ((add_eq_zero_iff_eq_f2 (v a0) _).mp hsplit).symm
  have hmem : v a0 ∈ Submodule.span F2
      (v '' {a : Fin n | a ∈ pivotSet v ∧ (a : ℕ) < (a0 : ℕ)}) := by
    rw [hva0]
    refine Submodule.sum_mem _ fun a ha => ?_
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ?_, rfl⟩)
    have ha1 : a ∈ T := Finset.mem_of_mem_erase ha
    have ha2 : a ≠ a0 := Finset.ne_of_mem_erase ha
    exact ⟨(Finset.mem_filter.mp ha1).1,
      lt_of_le_of_ne (Finset.le_max' T a ha1) (fun h => ha2 (Fin.ext h))⟩
  rw [← prefixSpan_eq_span_pivots v (a0 : ℕ)] at hmem
  rw [pivotSet, Finset.mem_filter] at ha0piv
  exact ha0piv.2 hmem

/-! ### Coordinates in the pivot basis

With the greedy basis in hand, a tuple of span dimension `s` is determined by its pivot
entries `x : Fin s → V` (listed in increasing order of position) together with the `n × s`
matrix of coordinates of all its entries in that basis.  The pivot rows of that matrix are
the standard basis vectors, so the matrix has rank `s`; conversely, for *independent* `x` the
matrix determines which positions are pivots.  This is the correspondence behind the
expansion of §6.3. -/

open Classical in
/-- The pivot entries of `v`, indexed by `Fin s` in increasing order of position. -/
noncomputable def pivotTuple {n s : ℕ} (v : Fin n → V)
    (hs : (pivotSet v).card = s) (a : Fin s) : V :=
  v (((pivotSet v).orderIsoOfFin hs a : Fin n))

omit [Fintype V] [DecidableEq V] in
open Classical in
/-- The pivot tuple enumerates exactly the pivot entries of `v`. -/
theorem range_pivotTuple {n s : ℕ} (v : Fin n → V) (hs : (pivotSet v).card = s) :
    Set.range (pivotTuple v hs) = v '' (pivotSet v : Set (Fin n)) := by
  classical
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, ((pivotSet v).orderIsoOfFin hs a).2, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := ((pivotSet v).orderIsoOfFin hs).surjective ⟨b, hb⟩
    exact ⟨a, by rw [pivotTuple, ha]⟩

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- The pivot entries span everything `v` spans. -/
theorem span_range_pivotTuple {n s : ℕ} (v : Fin n → V) (hs : (pivotSet v).card = s) :
    Submodule.span F2 (Set.range (pivotTuple v hs))
      = Submodule.span F2 (Set.range v) := by
  rw [range_pivotTuple v hs, span_range_eq_span_pivots v]

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- The pivot entries are linearly independent. -/
theorem linearIndependent_pivotTuple {n s : ℕ} (v : Fin n → V)
    (hs : (pivotSet v).card = s) : LinearIndependent F2 (pivotTuple v hs) := by
  classical
  have h := linearIndependent_pivotSet v
  have hcomp : pivotTuple v hs
      = (fun a : (pivotSet v : Finset (Fin n)) => v (a : Fin n))
        ∘ (fun a : Fin s => ((pivotSet v).orderIsoOfFin hs a)) := rfl
  rw [hcomp]
  exact h.comp _ ((pivotSet v).orderIsoOfFin hs).injective

open Boolean
open Classical in
/-- The coordinates of `v`'s entries in the pivot basis (the matrix `M` of §6.3). -/
noncomputable def coordMatrix {n s : ℕ} (v : Fin n → V)
    (hs : (pivotSet v).card = s) (b : Fin n) : Fin s → F2 :=
  Classical.choose ((Submodule.mem_span_range_iff_exists_fun F2).mp
    (by rw [span_range_pivotTuple v hs]; exact Submodule.subset_span ⟨b, rfl⟩))

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- **Every entry is its coordinate combination of the pivot entries.** -/
theorem coordMatrix_spec {n s : ℕ} (v : Fin n → V) (hs : (pivotSet v).card = s) (b : Fin n) :
    ∑ a, coordMatrix v hs b a • pivotTuple v hs a = v b :=
  Classical.choose_spec ((Submodule.mem_span_range_iff_exists_fun F2).mp
    (by rw [span_range_pivotTuple v hs]; exact Submodule.subset_span ⟨b, rfl⟩))

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- The coordinate matrix is unique, because the pivot entries are independent. -/
theorem coordMatrix_unique {n s : ℕ} (v : Fin n → V) (hs : (pivotSet v).card = s)
    (b : Fin n) (c : Fin s → F2) (hc : ∑ a, c a • pivotTuple v hs a = v b) :
    c = coordMatrix v hs b := by
  classical
  have hz : ∑ a, (c a - coordMatrix v hs b a) • pivotTuple v hs a = 0 := by
    rw [Finset.sum_congr rfl (fun a _ => sub_smul (c a) (coordMatrix v hs b a) _),
      Finset.sum_sub_distrib, hc, coordMatrix_spec v hs b, sub_self]
  funext a
  have h := Fintype.linearIndependent_iff.mp (linearIndependent_pivotTuple v hs) _ hz a
  linear_combination (norm := skip) h
  ring

/-! ### Relations transfer along an independent family

The pivot structure of a tuple `v = (∑_a M b a • x a)_b` built from an independent `x`
depends only on the matrix `M`, because the coordinate map `c ↦ ∑_a c a • x a` is injective.
That is what lets §6.3 enumerate the shapes by matrices rather than by tuples. -/

/-- The coordinate map of a family, as a linear map. -/
noncomputable abbrev coordMap {s : ℕ} (x : Fin s → V) : (Fin s → F2) →ₗ[F2] V :=
  Fintype.linearCombination F2 x

omit [Fintype V] [DecidableEq V] in
/-- `coordMap x c = ∑ c a • x a`: the unfolding of mathlib's `linearCombination`. -/
theorem coordMap_apply {s : ℕ} (x : Fin s → V) (c : Fin s → F2) :
    coordMap x c = ∑ a, c a • x a :=
  Fintype.linearCombination_apply _ _ _

omit [Fintype V] [DecidableEq V] in
/-- An independent family has injective coordinate map. -/
theorem injective_coordMap {s : ℕ} {x : Fin s → V} (hx : LinearIndependent F2 x) :
    Function.Injective (coordMap x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  rw [coordMap_apply] at hc
  exact funext fun a => Fintype.linearIndependent_iff.mp hx c hc a

omit [Fintype V] [DecidableEq V] in
/-- **Membership in a span transfers.**  For an independent `x`, a coordinate vector lies in
the span of a set of coordinate vectors exactly when its image does. -/
theorem mem_span_image_coordMap {s : ℕ} {x : Fin s → V} (hx : LinearIndependent F2 x)
    (S : Set (Fin s → F2)) (c : Fin s → F2) :
    coordMap x c ∈ Submodule.span F2 (coordMap x '' S) ↔ c ∈ Submodule.span F2 S := by
  rw [Submodule.span_image, Submodule.mem_map]
  constructor
  · rintro ⟨d, hd, hcd⟩
    rwa [injective_coordMap hx hcd] at hd
  · intro h
    exact ⟨c, h, rfl⟩

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- **The pivot set of a tuple built from an independent family is the pivot set of its
matrix.**  Both are computed by the same greedy test, and the coordinate map carries one to
the other. -/
theorem pivotSet_coordMap {n s : ℕ} {x : Fin s → V} (hx : LinearIndependent F2 x)
    (M : Fin n → Fin s → F2) :
    pivotSet (fun b => coordMap x (M b)) = pivotSet M := by
  classical
  have hpre : ∀ (b : Fin n) (j : ℕ),
      (coordMap x (M b) ∈ prefixSpan (fun b => coordMap x (M b)) j ↔ M b ∈ prefixSpan M j) := by
    intro b j
    rw [prefixSpan, prefixSpan,
      show (fun b => coordMap x (M b)) '' {c : Fin n | (c : ℕ) < j}
        = coordMap x '' (M '' {c : Fin n | (c : ℕ) < j}) from by
          rw [Set.image_image]]
    exact mem_span_image_coordMap hx _ _
  ext b
  rw [pivotSet, pivotSet, Finset.mem_filter, Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_univ _, fun hc => h.2 ((hpre b (b : ℕ)).mpr hc)⟩,
    fun h => ⟨Finset.mem_univ _, fun hc => h.2 ((hpre b (b : ℕ)).mp hc)⟩⟩

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The span dimension of a tuple built from an independent family is the rank of its
matrix. -/
theorem finrank_span_coordMap {n s : ℕ} {x : Fin s → V} (hx : LinearIndependent F2 x)
    (M : Fin n → Fin s → F2) :
    Module.finrank F2 (Submodule.span F2 (Set.range (fun b => coordMap x (M b))))
      = Module.finrank F2 (Submodule.span F2 (Set.range M)) := by
  rw [← card_pivotSet, ← card_pivotSet, pivotSet_coordMap hx M]

/-! ### Shapes

A tuple of span dimension `s` is exactly (its coordinate matrix, its pivot entries), and the
matrices that occur are the **shapes**: those whose own pivot rows are the standard basis
vectors.  For a shape `M` and *any* independent `x`, the tuple `(∑_a M b a • x a)_b` has
span dimension `s`, pivot matrix `M` and pivot entries `x`, so the shapes enumerate the
classes of tuples in §6.3's expansion, with the independent `s`-tuples as the free
parameter. -/

theorem orderIsoOfFin_congr {α : Type*} [LinearOrder α] {s t : Finset α} {k : ℕ}
    (hst : s = t) (hs : s.card = k) (ht : t.card = k) (a : Fin k) :
    ((s.orderIsoOfFin hs a : α)) = ((t.orderIsoOfFin ht a : α)) := by
  subst hst
  rfl

open Boolean
open Classical in
/-- A matrix is a **shape** when its own pivot rows are the standard basis vectors. -/
def IsShape {n s : ℕ} (M : Fin n → Fin s → F2) : Prop :=
  ∃ h : (pivotSet M).card = s,
    ∀ a, pivotTuple (V := Fin s → F2) M h a = Pi.single a 1

omit [Fintype V] [DecidableEq V] in
open Classical in
/-- Rewriting a tuple through its own coordinates. -/
theorem eq_coordMap_coordMatrix {n s : ℕ} (v : Fin n → V) (hs : (pivotSet v).card = s) :
    (fun b => coordMap (pivotTuple v hs) (coordMatrix v hs b)) = v := by
  funext b
  rw [coordMap_apply, coordMatrix_spec v hs b]

omit [Fintype V] [DecidableEq V] in
open Classical in
/-- The pivot set of a tuple is the pivot set of its coordinate matrix. -/
theorem pivotSet_coordMatrix {n s : ℕ} (v : Fin n → V) (hs : (pivotSet v).card = s) :
    pivotSet (coordMatrix v hs) = pivotSet v := by
  classical
  conv_rhs => rw [← eq_coordMap_coordMatrix v hs]
  exact (pivotSet_coordMap (linearIndependent_pivotTuple v hs) (coordMatrix v hs)).symm

omit [Fintype V] [DecidableEq V] in
open Classical in
/-- **Every coordinate matrix is a shape.** -/
theorem isShape_coordMatrix {n s : ℕ} (v : Fin n → V) (hs : (pivotSet v).card = s) :
    IsShape (coordMatrix v hs) := by
  classical
  have hp := pivotSet_coordMatrix v hs
  have hcard : (pivotSet (coordMatrix v hs)).card = s := by rw [hp, hs]
  refine ⟨hcard, fun a => ?_⟩
  rw [pivotTuple, orderIsoOfFin_congr hp hcard hs a]
  -- the `a`-th pivot row of `M` is the coordinate vector of `x a`, i.e. `Pi.single a 1`
  refine (coordMatrix_unique v hs _ (Pi.single a 1) ?_).symm
  rw [Finset.sum_eq_single a
      (fun a' _ ha' => by rw [Pi.single_eq_of_ne ha', zero_smul])
      (fun hcon => absurd (Finset.mem_univ a) hcon),
    Pi.single_eq_same, one_smul, pivotTuple]

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- **Reconstruction.**  For a shape `M` and an independent `x`, the tuple
`b ↦ ∑_a M b a • x a` has span dimension `s`, and its coordinate data is `(M, x)`. -/
theorem span_dim_coordMap_of_isShape {n s : ℕ} {M : Fin n → Fin s → F2} (hM : IsShape M)
    {x : Fin s → V} (hx : LinearIndependent F2 x) :
    (pivotSet (fun b => coordMap x (M b))).card = s := by
  classical
  obtain ⟨hcard, -⟩ := hM
  rw [pivotSet_coordMap hx M, hcard]

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- **The shape reconstruction, first half.**  Building a tuple from an independent `x` by a
shape matrix and then reading off its pivots returns `x` itself.  Together with
`coordMatrix_coordMap_of_isShape` this makes `(shape, independent tuple) ↦ tuple` injective,
which is what `spanTupleSum_eq_sum_shapes` counts with. -/
theorem pivotTuple_coordMap_of_isShape {n s : ℕ} {M : Fin n → Fin s → F2} (hM : IsShape M)
    {x : Fin s → V} (hx : LinearIndependent F2 x) :
    pivotTuple (fun b => coordMap x (M b)) (span_dim_coordMap_of_isShape hM hx) = x := by
  classical
  obtain ⟨hcard, hrows⟩ := id hM
  funext a
  rw [pivotTuple, orderIsoOfFin_congr (pivotSet_coordMap hx M)
    (span_dim_coordMap_of_isShape hM hx) hcard a]
  have hrow : M (((pivotSet M).orderIsoOfFin hcard a : Fin n)) = Pi.single a 1 := hrows a
  rw [hrow, coordMap_apply,
    Finset.sum_eq_single a
      (fun a' _ ha' => by rw [Pi.single_eq_of_ne ha', zero_smul])
      (fun hcon => absurd (Finset.mem_univ a) hcon),
    Pi.single_eq_same, one_smul]

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- **The shape reconstruction, second half.**  The coordinate matrix of a tuple built from
the shape `M` is `M` again. -/
theorem coordMatrix_coordMap_of_isShape {n s : ℕ} {M : Fin n → Fin s → F2} (hM : IsShape M)
    {x : Fin s → V} (hx : LinearIndependent F2 x) :
    coordMatrix (fun b => coordMap x (M b)) (span_dim_coordMap_of_isShape hM hx) = M := by
  classical
  funext b
  refine (coordMatrix_unique _ _ b (M b) ?_).symm
  rw [pivotTuple_coordMap_of_isShape hM hx, ← coordMap_apply]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The shape decomposition for an arbitrary weight.**  The bijection

`{v : Fin n → V // dim(span v) = s} ≃ {shapes M} × {independent s-tuples x}`,
`v ↦ (coordMatrix v, pivotTuple v)`, `(M, x) ↦ (b ↦ ∑_a M b a • x a)`,

does not depend on what is being summed, so it reindexes *any* weight `w`.  The expectations
of §7.3 are of this form with `n = 8` and a weight that pairs the coordinates up, which is
Definition 7.12's picture: eight formal vectors `y = Mx` in the span of `d` free ones. -/
theorem sum_span_dim_eq_sum_shapes {n s : ℕ} (w : (Fin n → V) → ℝ) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin n → V =>
        Module.finrank F2 (Submodule.span F2 (Set.range v)) = s), w v
      = ∑ p ∈ (Finset.univ.filter (fun M : Fin n → Fin s → F2 => IsShape M)) ×ˢ
            (Finset.univ.filter (fun x : Fin s → V => LinearIndependent F2 x)),
          w (fun b => coordMap p.2 (p.1 b)) := by
  classical
  have hcard : ∀ v : Fin n → V,
      v ∈ Finset.univ.filter (fun v : Fin n → V =>
        Module.finrank F2 (Submodule.span F2 (Set.range v)) = s) →
      (pivotSet v).card = s := by
    intro v hv
    rw [card_pivotSet v]
    exact (Finset.mem_filter.mp hv).2
  have hshape : ∀ p : (Fin n → Fin s → F2) × (Fin s → V),
      p ∈ (Finset.univ.filter (fun M : Fin n → Fin s → F2 => IsShape M)) ×ˢ
        (Finset.univ.filter (fun x : Fin s → V => LinearIndependent F2 x)) →
      IsShape p.1 ∧ LinearIndependent F2 p.2 := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    exact ⟨hp.1.2, hp.2.2⟩
  refine Finset.sum_bij'
    (fun v hv => ((coordMatrix v (hcard v hv), pivotTuple v (hcard v hv)) :
      (Fin n → Fin s → F2) × (Fin s → V)))
    (fun p _ => (fun b => coordMap p.2 (p.1 b)))
    (fun v hv => ?_) (fun p hp => ?_) (fun v hv => ?_) (fun p hp => ?_) (fun v hv => ?_)
  · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, isShape_coordMatrix v (hcard v hv)⟩,
      ⟨Finset.mem_univ _, linearIndependent_pivotTuple v (hcard v hv)⟩⟩
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← card_pivotSet]
    exact span_dim_coordMap_of_isShape (hshape p hp).1 (hshape p hp).2
  · exact eq_coordMap_coordMatrix v (hcard v hv)
  · refine Prod.ext ?_ ?_
    · exact coordMatrix_coordMap_of_isShape (hshape p hp).1 (hshape p hp).2
    · exact pivotTuple_coordMap_of_isShape (hshape p hp).1 (hshape p hp).2
  · exact congrArg w (eq_coordMap_coordMatrix v (hcard v hv)).symm

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The class decomposition of §6.3.**  The `n`-tuples of span dimension `s` are exactly
the pairs (shape, independent `s`-tuple), through `v ↦ (coordMatrix v, pivotTuple v)`.  So

`Σ_s = ∑_{M a shape} ∑_{x independent} ∏_b f(∑_a M b a • x a)`,

which has the form of `lemma65` once the pivot rows are split off.  The paper's `α(s,m,ℓ)`
over-count is replaced by this exact bijection. -/
theorem spanTupleSum_eq_sum_shapes {n : ℕ} (s : ℕ) (f : V → ℝ) :
    spanTupleSum n f s
      = ∑ p ∈ (Finset.univ.filter (fun M : Fin n → Fin s → F2 => IsShape M)) ×ˢ
            (Finset.univ.filter (fun x : Fin s → V => LinearIndependent F2 x)),
          ∏ b, f (coordMap p.2 (p.1 b)) := by
  classical
  have hcard : ∀ v : Fin n → V,
      v ∈ Finset.univ.filter (fun v : Fin n → V =>
        Module.finrank F2 (Submodule.span F2 (Set.range v)) = s) →
      (pivotSet v).card = s := by
    intro v hv
    rw [card_pivotSet v]
    exact (Finset.mem_filter.mp hv).2
  have hshape : ∀ p : (Fin n → Fin s → F2) × (Fin s → V),
      p ∈ (Finset.univ.filter (fun M : Fin n → Fin s → F2 => IsShape M)) ×ˢ
        (Finset.univ.filter (fun x : Fin s → V => LinearIndependent F2 x)) →
      IsShape p.1 ∧ LinearIndependent F2 p.2 := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    exact ⟨hp.1.2, hp.2.2⟩
  rw [spanTupleSum]
  refine Finset.sum_bij'
    (fun v hv => ((coordMatrix v (hcard v hv), pivotTuple v (hcard v hv)) :
      (Fin n → Fin s → F2) × (Fin s → V)))
    (fun p _ => (fun b => coordMap p.2 (p.1 b)))
    (fun v hv => ?_) (fun p hp => ?_) (fun v hv => ?_) (fun p hp => ?_) (fun v hv => ?_)
  · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, isShape_coordMatrix v (hcard v hv)⟩,
      ⟨Finset.mem_univ _, linearIndependent_pivotTuple v (hcard v hv)⟩⟩
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← card_pivotSet]
    exact span_dim_coordMap_of_isShape (hshape p hp).1 (hshape p hp).2
  · exact eq_coordMap_coordMatrix v (hcard v hv)
  · refine Prod.ext ?_ ?_
    · exact coordMatrix_coordMap_of_isShape (hshape p hp).1 (hshape p hp).2
    · exact pivotTuple_coordMap_of_isShape (hshape p hp).1 (hshape p hp).2
  · refine Finset.prod_congr rfl fun a _ => ?_
    show f (v a) = f (coordMap (pivotTuple v (hcard v hv)) (coordMatrix v (hcard v hv) a))
    rw [coordMap_apply, coordMatrix_spec v (hcard v hv) a]

/-! ### Splitting a shape's pivot rows

`lemma65` needs the free variables to appear as bare factors `∏_i f(x_i)`.  For a shape
that is automatic: its pivot rows are the standard basis vectors, so those factors are
`f(x_a)`, and the remaining rows form the matrix that `lemma65` calls `M`. -/

theorem prod_finset_eq_prod_fin {α : Type*} [LinearOrder α] {M : Type*} [CommMonoid M]
    (s : Finset α) {k : ℕ} (h : s.card = k) (g : α → M) :
    ∏ b ∈ s, g b = ∏ a : Fin k, g ((s.orderIsoOfFin h a : α)) := by
  rw [← Finset.prod_coe_sort s g]
  exact (Fintype.prod_equiv (s.orderIsoOfFin h).toEquiv
    (fun a => g ((s.orderIsoOfFin h a : α))) (fun b : s => g (b : α)) (fun _ => rfl)).symm

omit [Fintype V] [DecidableEq V] in
/-- Scalar multiplication over `F₂` is a choice between `v` and `0`. -/
theorem f2_smul_eq_ite (a : F2) (v : V) : a • v = if a = 1 then v else 0 := by
  rcases (by decide : ∀ a : F2, a = 0 ∨ a = 1) a with h | h
  · rw [h]; simp
  · rw [h]; simp

omit [DecidableEq V] [Fintype V] in
/-- `coordMap` as a sum of selected entries, the form in which `lemma65` is stated. -/
theorem coordMap_eq_ite {s : ℕ} (x : Fin s → V) (c : Fin s → F2) :
    coordMap x c = ∑ i, (if c i = 1 then x i else 0) := by
  rw [coordMap_apply]
  exact Finset.sum_congr rfl fun i _ => f2_smul_eq_ite _ _

open Boolean
open Classical in
/-- A shape has `s` pivot rows, hence `n - s` non-pivot rows. -/
theorem card_compl_pivotSet {n s : ℕ} {M : Fin n → Fin s → F2} (hM : IsShape M) :
    ((pivotSet M)ᶜ).card = n - s := by
  classical
  obtain ⟨hcard, -⟩ := id hM
  rw [Finset.card_compl, hcard, Fintype.card_fin]

open Boolean
open Classical in
/-- The non-pivot rows of a shape, indexed by `Fin (n - s)` in position order. -/
noncomputable def shapeRest {n s : ℕ} (M : Fin n → Fin s → F2) (hM : IsShape M) :
    Fin (n - s) → Fin s → F2 :=
  fun j => M ((((pivotSet M)ᶜ).orderIsoOfFin (card_compl_pivotSet hM) j : Fin n))

open Boolean
omit [DecidableEq V] [Fintype V] in
open Classical in
/-- **A shape's product splits into `lemma65`'s expression**: the pivot rows contribute
`∏_a f(x a)` and the non-pivot rows contribute `∏_j f(∑_i (shapeRest M j i) x_i)`. -/
theorem prod_coordMap_split {n s : ℕ} {M : Fin n → Fin s → F2} (hM : IsShape M)
    (x : Fin s → V) (f : V → ℝ) :
    (∏ b, f (coordMap x (M b)))
      = (∏ a, f (x a))
        * ∏ j : Fin (n - s), f (∑ i, (if shapeRest M hM j i = 1 then x i else 0)) := by
  classical
  obtain ⟨hcard, hrows⟩ := id hM
  rw [← Finset.prod_mul_prod_compl (pivotSet M) (fun b => f (coordMap x (M b)))]
  congr 1
  · -- the pivot rows give back `x`
    rw [prod_finset_eq_prod_fin (pivotSet M) hcard (fun b => f (coordMap x (M b)))]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hrow : M (((pivotSet M).orderIsoOfFin hcard a : Fin n)) = Pi.single a 1 := hrows a
    rw [hrow, coordMap_apply,
      Finset.sum_eq_single a (fun a' _ ha' => by rw [Pi.single_eq_of_ne ha', zero_smul])
        (fun hcon => absurd (Finset.mem_univ a) hcon),
      Pi.single_eq_same, one_smul]
  · -- the rest is `shapeRest`
    rw [prod_finset_eq_prod_fin ((pivotSet M)ᶜ) (card_compl_pivotSet hM)
      (fun b => f (coordMap x (M b)))]
    exact Finset.prod_congr rfl fun j _ => by rw [← coordMap_eq_ite]; rfl

/-! ### Independent tuples are almost all tuples

The inner sum of §6.3's expansion runs over *independent* `s`-tuples, while `lemma65` averages
over all of `V^s`.  The difference is the dependent tuples, of which there are at most
`2^s |V|^{s-1}`: each is killed by one of the `2^s` coefficient vectors, and a fixed nonzero
coefficient vector determines one coordinate from the others.  Divided by `|V|^s` that is
`2^s 2^{-k}`, the paper's `O(s 2^{-k})`. -/

open Boolean
open Classical in
/-- A fixed nonzero relation determines one coordinate, so it kills at most `|V|^{s-1}`
tuples. -/
theorem card_relation_le {s : ℕ} {c : Fin s → F2} (hc : c ≠ 0) :
    (Finset.univ.filter (fun x : Fin s → V => ∑ a, c a • x a = 0)).card
      ≤ Fintype.card V ^ (s - 1) := by
  classical
  obtain ⟨a0, ha0⟩ : ∃ a0, c a0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc (funext hcon)
  have ha1 : c a0 = 1 := by
    rcases (by decide : ∀ y : F2, y = 0 ∨ y = 1) (c a0) with h | h
    · exact absurd h ha0
    · exact h
  have hcard : Fintype.card { b : Fin s // b ≠ a0 } = s - 1 := by
    rw [Fintype.card_subtype_compl]
    simp
  have hdet : ∀ x ∈ Finset.univ.filter (fun x : Fin s → V => ∑ a, c a • x a = 0),
      x a0 = ∑ a ∈ Finset.univ.erase a0, c a • x a := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0), ha1, one_smul] at h
    exact ((add_eq_zero_iff_eq_f2 (x a0) _).mp h).symm
  refine le_trans (Finset.card_le_card_of_injOn
    (fun x => (fun b : { b : Fin s // b ≠ a0 } => x (b : Fin s)))
    (fun x _ => Finset.mem_univ _) ?_) (le_of_eq ?_)
  · intro x hx y hy hxy
    funext a
    by_cases ha : a = a0
    · subst ha
      rw [hdet x hx, hdet y hy]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbne : b ≠ a := Finset.ne_of_mem_erase hb
      exact congrArg _ (congrFun hxy ⟨b, hbne⟩)
    · exact congrFun hxy ⟨a, ha⟩
  · rw [Finset.card_univ, Fintype.card_fun, hcard]

open Boolean
open Classical in
/-- **At most `2^s |V|^{s-1}` tuples are dependent.** -/
theorem card_dependent_le {s : ℕ} :
    (Finset.univ.filter (fun x : Fin s → V => ¬ LinearIndependent F2 x)).card
      ≤ 2 ^ s * Fintype.card V ^ (s - 1) := by
  classical
  have hsub : Finset.univ.filter (fun x : Fin s → V => ¬ LinearIndependent F2 x)
      ⊆ (Finset.univ.filter (fun c : Fin s → F2 => c ≠ 0)).biUnion
        (fun c => Finset.univ.filter (fun x : Fin s → V => ∑ a, c a • x a = 0)) := by
    intro x hx
    have hnli := (Finset.mem_filter.mp hx).2
    rw [Fintype.linearIndependent_iff] at hnli
    push Not at hnli
    obtain ⟨c, hc0, a, hca⟩ := hnli
    refine Finset.mem_biUnion.mpr ⟨c, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun h => hca (by rw [h]; rfl)⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hc0⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_biUnion_le) ?_)
  refine le_trans (Finset.sum_le_sum (fun c hc =>
    card_relation_le (V := V) (Finset.mem_filter.mp hc).2)) ?_
  rw [Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ (le_trans (Finset.card_filter_le _ _) ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  simp

open Boolean
open Classical in
/-- **The cost of restricting to independent tuples** (the paper's `O(s 2^{-k})`): for
`|g| ≤ B`, the sum of `g` over independent `s`-tuples differs from the sum over all of `V^s`
by at most `2^s |V|^{s-1} B`. -/
theorem abs_sum_indep_sub_sum_all {s : ℕ} (g : (Fin s → V) → ℝ) {B : ℝ}
    (hg : ∀ x, |g x| ≤ B) :
    |(∑ x ∈ Finset.univ.filter (fun x : Fin s → V => LinearIndependent F2 x), g x)
        - ∑ x : Fin s → V, g x|
      ≤ (2 ^ s * Fintype.card V ^ (s - 1) : ℕ) * B := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin s → V)) (fun x => LinearIndependent F2 x) g
  have heq : (∑ x ∈ Finset.univ.filter (fun x : Fin s → V => LinearIndependent F2 x), g x)
        - ∑ x : Fin s → V, g x
      = -∑ x ∈ Finset.univ.filter (fun x : Fin s → V => ¬ LinearIndependent F2 x), g x := by
    rw [← hsplit]
    ring
  rw [heq, abs_neg]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ B (fun x _ => hg x)) ?_
  rw [nsmul_eq_mul]
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hg (fun _ => 0))
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_dependent_le (V := V) (s := s)) hB0

open Boolean
open Classical in
/-- **The per-shape bound** (a summand of equation (7)).  For a shape `M`, splitting off the
pivot rows puts the inner sum in `lemma65`'s form; the restriction to independent tuples costs
the `2^s |V|^{s-1}` correction. -/
theorem abs_sum_shape_le {n s : ℕ} {M : Fin n → Fin s → F2} (hM : IsShape M) (r : ℕ)
    (hrank : r = Module.finrank F2 (Submodule.span F2 (Set.range (shapeRest M hM))))
    (f : V → ℝ) {Minf Mfour Mtwo : ℝ} (hinf : ∀ x, |f x| ≤ Minf)
    (hfour : ∀ φ : V →ₗ[F2] F2, |fourierCoeff f φ| ≤ Mfour)
    (htwo : Probability.avg (fun x : V => f x ^ 2) ≤ Mtwo ^ 2) :
    |∑ x ∈ Finset.univ.filter (fun x : Fin s → V => LinearIndependent F2 x),
        ∏ b, f (coordMap x (M b))|
      ≤ (Fintype.card V : ℝ) ^ s
          * (Minf ^ (n - s - r) * Mfour ^ (s - r) * Mtwo ^ (2 * r))
        + (2 ^ s * Fintype.card V ^ (s - 1) : ℕ) * Minf ^ n := by
  classical
  have hMinf0 : (0 : ℝ) ≤ Minf := le_trans (abs_nonneg _) (hinf 0)
  have hbound : ∀ x : Fin s → V, |∏ b, f (coordMap x (M b))| ≤ Minf ^ n := by
    intro x
    rw [Finset.abs_prod]
    calc ∏ b, |f (coordMap x (M b))| ≤ ∏ _b : Fin n, Minf :=
          Finset.prod_le_prod₀ (fun b _ => abs_nonneg _) (fun b _ => hinf _)
      _ = Minf ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcardV : (Fintype.card (Fin s → V) : ℝ) = (Fintype.card V : ℝ) ^ s := by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ s := by positivity
  have h65 := lemma65 (V := V) (shapeRest M hM) r hrank f Minf Mfour Mtwo hinf hfour htwo
  have hsum : (∑ x : Fin s → V, ∏ b, f (coordMap x (M b)))
      = (Fintype.card V : ℝ) ^ s
        * Probability.avg (fun x : Fin s → V => (∏ a, f (x a))
            * ∏ j : Fin (n - s), f (∑ i, (if shapeRest M hM j i = 1 then x i else 0))) := by
    rw [Probability.avg, hcardV, Finset.sum_congr rfl (fun x _ => prod_coordMap_split hM x f)]
    field_simp
  have hall : |∑ x : Fin s → V, ∏ b, f (coordMap x (M b))|
      ≤ (Fintype.card V : ℝ) ^ s
          * (Minf ^ (n - s - r) * Mfour ^ (s - r) * Mtwo ^ (2 * r)) := by
    rw [hsum, abs_mul, abs_of_pos hVpos]
    exact mul_le_mul_of_nonneg_left h65 hVpos.le
  have hcorr := abs_sum_indep_sub_sum_all (V := V) (s := s)
    (fun x => ∏ b, f (coordMap x (M b))) hbound
  calc |∑ x ∈ Finset.univ.filter (fun x : Fin s → V => LinearIndependent F2 x),
          ∏ b, f (coordMap x (M b))|
      = |((∑ x ∈ Finset.univ.filter (fun x : Fin s → V => LinearIndependent F2 x),
            ∏ b, f (coordMap x (M b))) - ∑ x : Fin s → V, ∏ b, f (coordMap x (M b)))
          + ∑ x : Fin s → V, ∏ b, f (coordMap x (M b))| := by ring_nf
    _ ≤ |(∑ x ∈ Finset.univ.filter (fun x : Fin s → V => LinearIndependent F2 x),
            ∏ b, f (coordMap x (M b))) - ∑ x : Fin s → V, ∏ b, f (coordMap x (M b))|
          + |∑ x : Fin s → V, ∏ b, f (coordMap x (M b))| := abs_add_le _ _
    _ ≤ (2 ^ s * Fintype.card V ^ (s - 1) : ℕ) * Minf ^ n
          + (Fintype.card V : ℝ) ^ s
            * (Minf ^ (n - s - r) * Mfour ^ (s - r) * Mtwo ^ (2 * r)) := by
        exact add_le_add hcorr hall
    _ = (Fintype.card V : ℝ) ^ s
          * (Minf ^ (n - s - r) * Mfour ^ (s - r) * Mtwo ^ (2 * r))
        + (2 ^ s * Fintype.card V ^ (s - 1) : ℕ) * Minf ^ n := by ring

open Boolean
open Classical in
/-- The rank of a shape's non-pivot rows: `lemma65`'s `r`, as a function of the matrix
alone. -/
noncomputable def shapeRank {n s : ℕ} (M : Fin n → Fin s → F2) : ℕ :=
  Module.finrank F2 (Submodule.span F2 (M '' (((pivotSet M)ᶜ : Finset (Fin n)) : Set (Fin n))))

open Boolean
open Classical in
/-- `shapeRest` enumerates the non-pivot rows of the shape. -/
theorem range_shapeRest {n s : ℕ} (M : Fin n → Fin s → F2) (hM : IsShape M) :
    Set.range (shapeRest M hM)
      = M '' (((pivotSet M)ᶜ : Finset (Fin n)) : Set (Fin n)) := by
  classical
  ext y
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, ((((pivotSet M)ᶜ).orderIsoOfFin (card_compl_pivotSet hM)) j).2, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨j, hj⟩ :=
      ((((pivotSet M)ᶜ).orderIsoOfFin (card_compl_pivotSet hM))).surjective ⟨b, hb⟩
    exact ⟨j, by rw [shapeRest, hj]⟩

open Boolean
open Classical in
/-- `shapeRank` is the rank of the non-pivot block, stated via `shapeRest`'s range. -/
theorem shapeRank_eq {n s : ℕ} (M : Fin n → Fin s → F2) (hM : IsShape M) :
    shapeRank M = Module.finrank F2 (Submodule.span F2 (Set.range (shapeRest M hM))) := by
  rw [shapeRank, range_shapeRest M hM]

open Boolean
open Classical in
/-- **Equation (7)'s summand, per class.**  Summing the per-shape bound over the shapes
bounds `Σ_s`. -/
theorem abs_spanTupleSum_le {n s : ℕ} (f : V → ℝ) {Minf Mfour Mtwo : ℝ}
    (hinf : ∀ x, |f x| ≤ Minf)
    (hfour : ∀ φ : V →ₗ[F2] F2, |fourierCoeff f φ| ≤ Mfour)
    (htwo : Probability.avg (fun x : V => f x ^ 2) ≤ Mtwo ^ 2) :
    |spanTupleSum n f s|
      ≤ ∑ M ∈ Finset.univ.filter (fun M : Fin n → Fin s → F2 => IsShape M),
          ((Fintype.card V : ℝ) ^ s
              * (Minf ^ (n - s - shapeRank M) * Mfour ^ (s - shapeRank M)
                  * Mtwo ^ (2 * shapeRank M))
            + (2 ^ s * Fintype.card V ^ (s - 1) : ℕ) * Minf ^ n) := by
  classical
  rw [spanTupleSum_eq_sum_shapes, Finset.sum_product]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun M hM => ?_)
  have hMs : IsShape M := (Finset.mem_filter.mp hM).2
  exact abs_sum_shape_le hMs (shapeRank M) (shapeRank_eq M hMs) f hinf hfour htwo

/-! ### The `L²` input

`lemma65`'s third norm is `‖f‖₂²`.  Claim 5.5's exact form (`avg_sq_sub_normSq_div`) gives
`E_{L₁}[g²] = ‖G‖₂²·s/([ℓ 1](s-t))` with `s = [k-1, ℓ-1]`, `t = [k-2, ℓ-2]`, and
`2t ≤ s` because `s(2^{ℓ-1}-1) = (2^{k-1}-1)t` and `ℓ ≤ k-1`.  So the ratio is at most `2`. -/

omit [Fintype V] [DecidableEq V] in
theorem two_gauss2_pred_le (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V) :
    2 * (gauss2 (Module.finrank F2 V - 2) (ell - 2) : ℝ)
      ≤ (gauss2 (Module.finrank F2 V - 1) (ell - 1) : ℝ) := by
  obtain ⟨a, ha⟩ : ∃ a, Module.finrank F2 V = a + 2 := ⟨Module.finrank F2 V - 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, ell = b + 2 := ⟨ell - 2, by omega⟩
  rw [ha, hb]
  simp only [show a + 2 - 1 = a + 1 from by omega, show a + 2 - 2 = a from by omega,
    show b + 2 - 1 = b + 1 from by omega, show b + 2 - 2 = b from by omega]
  have hrec : (gauss2 (a + 1) (b + 1) : ℝ) * ((2 : ℝ) ^ (b + 1) - 1)
      = ((2 : ℝ) ^ (a + 1) - 1) * (gauss2 a b : ℝ) := by
    have h := gauss2_mul_pow_sub_one a b
    have h1 : (1 : ℕ) ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
    have h2 : (1 : ℕ) ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    have hc : ((gauss2 (a + 1) (b + 1) * (2 ^ (b + 1) - 1) : ℕ) : ℝ)
        = (((2 ^ (a + 1) - 1) * gauss2 a b : ℕ) : ℝ) := by rw [h]
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hc
    linarith
  have hb1 : (1 : ℝ) ≤ (2 : ℝ) ^ (b + 1) := one_le_pow₀ (by norm_num)
  have hpow : 2 * ((2 : ℝ) ^ (b + 1) - 1) ≤ (2 : ℝ) ^ (a + 1) - 1 := by
    have h : (2 : ℝ) ^ (b + 2) ≤ (2 : ℝ) ^ (a + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show (b : ℕ) + 2 = (b + 1) + 1 from rfl, pow_succ] at h
    linarith
  have ht0 : (0 : ℝ) ≤ (gauss2 a b : ℝ) := Nat.cast_nonneg _
  have hb2 : (2 : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hkey : (0 : ℝ) ≤ ((2 : ℝ) ^ (b + 1) - 1)
      * ((gauss2 (a + 1) (b + 1) : ℝ) - 2 * (gauss2 a b : ℝ)) := by
    nlinarith [hrec, mul_nonneg ht0 (sub_nonneg.2 hpow)]
  nlinarith [hkey, hb2]

/-- Summing `pointFun g` squared over `V` recovers `∑ g²` over the lines: each line contains
exactly one nonzero point, and `pointFun g 0 = 0`. -/
theorem sum_sq_pointFun (g : GrVertex 1 V → ℝ) :
    ∑ x : V, pointFun g x ^ 2 = ∑ L1 : GrVertex 1 V, g L1 ^ 2 := by
  classical
  have h : ∀ x : V, pointFun g x ^ 2 = pointFun (fun L1 => g L1 ^ 2) x := by
    intro x
    by_cases hx : x = 0
    · rw [hx, pointFun_zero, pointFun_zero]
      ring
    · rw [pointFun, pointFun, dite_eq_right hx, dite_eq_right hx]
  rw [Finset.sum_congr rfl (fun x _ => h x), sum_pointFun]

open Boolean
open Classical in
/-- **The `L²` input to `lemma65`**: for `2 ≤ ℓ < k` and `g` of mean zero over the lines,
`E_x[g̃(x)²] ≤ 2‖G‖₂²/[ℓ 1]`, where `g̃ = pointFun g` and `G` is the level lift of `g`. -/
theorem avg_sq_pointFun_le_two_normSq (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (g : GrVertex 1 V → ℝ) (hg : ∑ M : GrVertex 1 V, g M = 0) :
    Probability.avg (fun x : V => pointFun g x ^ 2)
      ≤ 2 * grNormSq (levelLift 1 ell g) / (gauss2 ell 1 : ℝ) := by
  classical
  set k := Module.finrank F2 V with hkdef
  set S : ℝ := ∑ L1 : GrVertex 1 V, g L1 ^ 2 with hSdef
  have hS0 : (0 : ℝ) ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN1le : (Fintype.card (GrVertex 1 V) : ℝ) ≤ (Fintype.card V : ℝ) := by
    have h : Fintype.card (GrVertex 1 V) + 1 = Fintype.card V := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_grVertex_one,
        ← card_eq_two_pow_finrank]
    have : (Fintype.card (GrVertex 1 V) : ℝ) + 1 = (Fintype.card V : ℝ) := by
      exact_mod_cast h
    linarith
  have hN1pos : (0 : ℝ) < (Fintype.card (GrVertex 1 V) : ℝ) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact_mod_cast gauss2_pos (by omega)
  -- The point average is at most the line average.
  have hstep1 : Probability.avg (fun x : V => pointFun g x ^ 2)
      ≤ Probability.avg (fun L1 : GrVertex 1 V => g L1 ^ 2) := by
    rw [Probability.avg, Probability.avg, sum_sq_pointFun g, ← hSdef]
    exact div_le_div_of_nonneg_left hS0 hN1pos hN1le
  refine le_trans hstep1 ?_
  -- Claim 5.5's exact form, with `s - t ≥ s/2`.
  set A : ℝ := Probability.avg (fun L1 : GrVertex 1 V => g L1 ^ 2) with hAdef
  set s : ℝ := (gauss2 (k - 1) (ell - 1) : ℝ) with hsdef
  set t : ℝ := (gauss2 (k - 2) (ell - 2) : ℝ) with htdef
  set c : ℝ := (gauss2 ell 1 : ℝ) with hcdef
  set Nrm : ℝ := grNormSq (levelLift 1 ell g) with hNrmdef
  have hA0 : (0 : ℝ) ≤ A := div_nonneg hS0 (Nat.cast_nonneg _)
  have hspos : (0 : ℝ) < s := by rw [hsdef]; exact_mod_cast gauss2_pos (by omega)
  have hcpos : (0 : ℝ) < c := by rw [hcdef]; exact_mod_cast gauss2_pos (by omega)
  have hNrm0 : (0 : ℝ) ≤ Nrm := grNormSq_nonneg _
  have hst : 2 * t ≤ s := two_gauss2_pred_le hell hk
  have hkey := avg_sq_sub_normSq_div (V := V) (ell := ell) hell hk g hg
  rw [← hAdef, ← hsdef, ← htdef, ← hcdef, ← hNrmdef] at hkey
  have hmul : A * (s - t) * c = s * Nrm := by
    field_simp at hkey
    nlinarith [hkey]
  rw [le_div_iff₀ hcpos]
  have h1 : A * (s / 2) * c ≤ A * (s - t) * c :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA0) hcpos.le
  rw [hmul] at h1
  have h2 : s * (A * c) ≤ s * (2 * Nrm) := by nlinarith [h1]
  exact le_of_mul_le_mul_left h2 hspos

/-! ### Towards equation (7)

Two computations: the moment of `F_{≈1}` opened by span dimension, and the Gaussian ratio
`[k-s, ℓ-s]·2^{s(k-ℓ)} ≤ [k, ℓ]` that turns the `|V|^s = 2^{ks}` from the per-shape bound into
the paper's `2^{sℓ}`. -/

/-- One step of the Gaussian ratio: `2^{a-b}[a-1, b-1] ≤ [a, b]`. -/
theorem two_pow_mul_gauss2_pred_le {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    2 ^ (a - b) * gauss2 (a - 1) (b - 1) ≤ gauss2 a b := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hrec := gauss2_mul_pow_sub_one a' b'
  have hbpos : 0 < 2 ^ (b' + 1) - 1 := by
    have : (1 : ℕ) < 2 ^ (b' + 1) := Nat.one_lt_two_pow (by omega)
    omega
  refine Nat.le_of_mul_le_mul_right ?_ hbpos
  calc 2 ^ (a' + 1 - (b' + 1)) * gauss2 a' b' * (2 ^ (b' + 1) - 1)
      = gauss2 a' b' * (2 ^ (a' + 1 - (b' + 1)) * (2 ^ (b' + 1) - 1)) := by ring
    _ ≤ gauss2 a' b' * (2 ^ (a' + 1) - 1) := by
        refine Nat.mul_le_mul_left _ ?_
        have hpow : 2 ^ (a' + 1 - (b' + 1)) * 2 ^ (b' + 1) = 2 ^ (a' + 1) := by
          rw [← pow_add]
          congr 1
          omega
        have h1 : (1 : ℕ) ≤ 2 ^ (a' + 1 - (b' + 1)) := Nat.one_le_two_pow
        have h2 : (1 : ℕ) ≤ 2 ^ (b' + 1) := Nat.one_le_two_pow
        have hy : 2 ^ (b' + 1) - 1 + 1 = 2 ^ (b' + 1) := by omega
        have hdist : 2 ^ (a' + 1 - (b' + 1)) * (2 ^ (b' + 1) - 1)
              + 2 ^ (a' + 1 - (b' + 1)) * 1 = 2 ^ (a' + 1) := by
          rw [← Nat.mul_add, hy, hpow]
        omega
    _ = gauss2 (a' + 1) (b' + 1) * (2 ^ (b' + 1) - 1) := by rw [hrec]; ring

/-- **The Gaussian ratio**: `[k-s, ℓ-s]·2^{s(k-ℓ)} ≤ [k, ℓ]` for `s ≤ ℓ ≤ k`. -/
theorem gauss2_sub_mul_pow_le {k ell : ℕ} (hlk : ell ≤ k) :
    ∀ s ≤ ell, gauss2 (k - s) (ell - s) * 2 ^ (s * (k - ell)) ≤ gauss2 k ell := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
      intro hs
      have hstep : 2 ^ (k - ell) * gauss2 (k - s - 1) (ell - s - 1)
          ≤ gauss2 (k - s) (ell - s) := by
        have h := two_pow_mul_gauss2_pred_le (a := k - s) (b := ell - s)
          (by omega) (by omega)
        rwa [show k - s - (ell - s) = k - ell from by omega] at h
      have hkey : gauss2 (k - (s + 1)) (ell - (s + 1)) * 2 ^ ((s + 1) * (k - ell))
          ≤ gauss2 (k - s) (ell - s) * 2 ^ (s * (k - ell)) := by
        rw [show (s + 1) * (k - ell) = s * (k - ell) + (k - ell) from by ring, pow_add,
          show k - (s + 1) = k - s - 1 from by omega,
          show ell - (s + 1) = ell - s - 1 from by omega]
        calc gauss2 (k - s - 1) (ell - s - 1) * (2 ^ (s * (k - ell)) * 2 ^ (k - ell))
            = (2 ^ (k - ell) * gauss2 (k - s - 1) (ell - s - 1)) * 2 ^ (s * (k - ell)) := by
              ring
          _ ≤ gauss2 (k - s) (ell - s) * 2 ^ (s * (k - ell)) :=
              Nat.mul_le_mul_right _ hstep
      exact le_trans hkey (ih (by omega))

open Boolean
open Classical in
/-- **The shape count** (the paper's `2^{2ms}`): there are at most `2^{ns}` shapes. -/
theorem card_shapes_le {n s : ℕ} :
    (Finset.univ.filter (fun M : Fin n → Fin s → F2 => IsShape M)).card ≤ 2 ^ (n * s) := by
  classical
  refine le_trans (Finset.card_filter_le _ _) (le_of_eq ?_)
  have hF2 : Fintype.card F2 = 2 := by
    show Fintype.card (ZMod 2) = 2
    simp
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, hF2, ← pow_mul]
  congr 1
  ring

open Boolean
open Classical in
/-- **Equation (7)'s starting point.**  `E_L[F_{≈1}[L]^n]` opened by the span dimension of
the `n`-tuple. -/
theorem avg_FApprox_one_pow_eq (hell : 1 < ell) (hk : ell ≤ Module.finrank F2 V) (n : ℕ)
    (F : GrVertex ell V → ℝ) :
    Probability.avg (fun L : GrVertex ell V => FApprox ell F 1 L ^ n)
      = (∑ s ∈ Finset.range (ell + 1),
          (gauss2 (Module.finrank F2 V - s) (ell - s) : ℝ)
            * spanTupleSum n (pointFun (fApprox ell F 1)) s)
        / (Fintype.card (GrVertex ell V) : ℝ) := by
  classical
  have hFA : ∀ L ∈ (Finset.univ : Finset (GrVertex ell V)),
      FApprox ell F 1 L ^ n = levelLift 1 ell (fApprox ell F 1) L ^ n := by
    intro L _
    rw [FApprox, ite_eq_left hell]
  rw [Probability.avg, Finset.sum_congr rfl hFA,
    sum_levelLift_one_pow_grouped n hk (fApprox ell F 1)]

open Boolean
open Classical in
/-- The non-pivot block has rank at most `s`, being spanned by vectors of `F₂^s`. -/
theorem shapeRank_le {n s : ℕ} (M : Fin n → Fin s → F2) : shapeRank M ≤ s := by
  classical
  have h : Module.finrank F2
      (Submodule.span F2 (M '' (((pivotSet M)ᶜ : Finset (Fin n)) : Set (Fin n))))
      ≤ Module.finrank F2 (Fin s → F2) := Submodule.finrank_le _
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  exact h

open Boolean
open Classical in
/-- A shape's rank is also at most the number of non-pivot rows, so neither of `lemma65`'s
truncated exponents truncates. -/
theorem shapeRank_le_compl {n s : ℕ} {M : Fin n → Fin s → F2} (hM : IsShape M) :
    shapeRank M ≤ n - s := by
  classical
  rw [shapeRank_eq M hM, ← card_pivotSet]
  exact le_trans (Finset.card_le_univ _) (by simp)

open Boolean
open Classical in
/-- **Equation (7) for one class**, with the rank summed out and the shape count `2^{ns}`
factored off.  Each shape's rank lies in `[0, s]`, so its term is at most the sum over all
`r`; the paper's `∑_{r=1}^{min{s,2m-s}}` is this sum, with `r = 0` restored (errata E70). -/
theorem abs_spanTupleSum_le_sum_rank {n s : ℕ} (f : V → ℝ) {Minf Mfour Mtwo : ℝ}
    (hinf : ∀ x, |f x| ≤ Minf)
    (hfour : ∀ φ : V →ₗ[F2] F2, |fourierCoeff f φ| ≤ Mfour)
    (htwo : Probability.avg (fun x : V => f x ^ 2) ≤ Mtwo ^ 2) :
    |spanTupleSum n f s|
      ≤ (2 ^ (n * s) : ℝ) *
          ((∑ r ∈ Finset.range (min s (n - s) + 1),
              (Fintype.card V : ℝ) ^ s
                * (Minf ^ (n - s - r) * Mfour ^ (s - r) * Mtwo ^ (2 * r)))
            + (2 ^ s * Fintype.card V ^ (s - 1) : ℕ) * Minf ^ n) := by
  classical
  have hMinf0 : (0 : ℝ) ≤ Minf := le_trans (abs_nonneg _) (hinf 0)
  have hMfour0 : (0 : ℝ) ≤ Mfour := le_trans (abs_nonneg _) (hfour 0)
  have hA0 : ∀ r : ℕ, (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ s
      * (Minf ^ (n - s - r) * Mfour ^ (s - r) * Mtwo ^ (2 * r)) := by
    intro r
    have h2 : (0 : ℝ) ≤ Mtwo ^ (2 * r) := by rw [pow_mul]; positivity
    have : (0 : ℝ) ≤ Minf ^ (n - s - r) * Mfour ^ (s - r) :=
      mul_nonneg (pow_nonneg hMinf0 _) (pow_nonneg hMfour0 _)
    positivity
  set A : ℝ := ∑ r ∈ Finset.range (min s (n - s) + 1),
    (Fintype.card V : ℝ) ^ s * (Minf ^ (n - s - r) * Mfour ^ (s - r) * Mtwo ^ (2 * r))
    with hAdef
  set B : ℝ := (2 ^ s * Fintype.card V ^ (s - 1) : ℕ) * Minf ^ n with hBdef
  have hB0 : (0 : ℝ) ≤ B := by
    rw [hBdef]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hMinf0 _)
  have hAB0 : (0 : ℝ) ≤ A + B :=
    add_nonneg (Finset.sum_nonneg fun r _ => hA0 r) hB0
  refine le_trans (abs_spanTupleSum_le f hinf hfour htwo) ?_
  have hterm : ∀ M ∈ Finset.univ.filter (fun M : Fin n → Fin s → F2 => IsShape M),
      (Fintype.card V : ℝ) ^ s
          * (Minf ^ (n - s - shapeRank M) * Mfour ^ (s - shapeRank M)
              * Mtwo ^ (2 * shapeRank M))
        + (2 ^ s * Fintype.card V ^ (s - 1) : ℕ) * Minf ^ n ≤ A + B := by
    intro M _
    refine add_le_add ?_ (le_of_eq rfl)
    have hMs : IsShape M := (Finset.mem_filter.mp ‹_›).2
    exact Finset.single_le_sum (fun r _ => hA0 r)
      (Finset.mem_range.mpr (by
        have h1 := shapeRank_le M
        have h2 := shapeRank_le_compl hMs
        omega))
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_shapes_le (n := n) (s := s)) hAB0

/-- **The class term in closed form.**  With `Minf = R`, `Mfour = R/c` and `Mtwo² = Y`,
`lemma65`'s bound collapses to `R^{n-2r}·Y^r/c^{s-r}`, the paper's `R^{2m-2r}η^r` up to the
`[ℓ 1]` powers. -/
theorem class_term_eq {n s r : ℕ} (hrs : r ≤ s) (hrn : r ≤ n - s) (hsn : s ≤ n)
    (Vc R c Y : ℝ) :
    Vc ^ s * (R ^ (n - s - r) * (R / c) ^ (s - r) * Y ^ r)
      = Vc ^ s * R ^ (n - 2 * r) * Y ^ r / c ^ (s - r) := by
  have he1 : (n - s - r) + (s - r) = n - 2 * r := by omega
  rw [div_pow, ← he1, pow_add]
  ring

/-- The Gaussian ratio in the form used for equation (7): it converts the `|V|^s = 2^{ks}` of
the per-shape bound into the paper's `2^{sℓ}`. -/
theorem gauss2_ratio_mul_pow_le {k ell s : ℕ} (hs : s ≤ ell) (hlk : ell ≤ k) :
    (gauss2 (k - s) (ell - s) : ℝ) * (2 : ℝ) ^ (k * s)
      ≤ (gauss2 k ell : ℝ) * (2 : ℝ) ^ (ell * s) := by
  have hnat := gauss2_sub_mul_pow_le (k := k) (ell := ell) hlk s hs
  have hcast : (gauss2 (k - s) (ell - s) : ℝ) * (2 : ℝ) ^ (s * (k - ell))
      ≤ (gauss2 k ell : ℝ) := by exact_mod_cast hnat
  have hpow : (2 : ℝ) ^ (s * (k - ell)) * (2 : ℝ) ^ (ell * s) = (2 : ℝ) ^ (k * s) := by
    rw [← pow_add]
    congr 1
    have : (k - ell) + ell = k := by omega
    calc s * (k - ell) + ell * s = s * ((k - ell) + ell) := by ring
      _ = k * s := by rw [this]; ring
  calc (gauss2 (k - s) (ell - s) : ℝ) * (2 : ℝ) ^ (k * s)
      = ((gauss2 (k - s) (ell - s) : ℝ) * (2 : ℝ) ^ (s * (k - ell))) * (2 : ℝ) ^ (ell * s) := by
        rw [mul_assoc, hpow]
    _ ≤ (gauss2 k ell : ℝ) * (2 : ℝ) ^ (ell * s) :=
        mul_le_mul_of_nonneg_right hcast (by positivity)

/-- `2^ℓ ≤ 2·[ℓ 1]`, i.e. the factor `2^{sℓ}/[ℓ 1]^s` in equation (7) is at most `2^s`. -/
theorem two_pow_le_two_mul_gauss2_one {ell : ℕ} (hell : 1 ≤ ell) :
    (2 : ℝ) ^ ell ≤ 2 * (gauss2 ell 1 : ℝ) := by
  rw [gauss2_one_real]
  have h : (2 : ℝ) ≤ (2 : ℝ) ^ ell := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hell
  linarith

open Boolean
omit [DecidableEq V] in
open Classical in
/-- An `n`-tuple spans at most `n` dimensions. -/
theorem finrank_span_range_le {n : ℕ} (v : Fin n → V) :
    Module.finrank F2 (Submodule.span F2 (Set.range v)) ≤ n := by
  classical
  rw [← card_pivotSet v]
  exact le_trans (Finset.card_le_univ _) (by simp)

omit [DecidableEq V] in
open Classical in
/-- Classes above the tuple length are empty. -/
theorem spanTupleSum_eq_zero {n s : ℕ} (hns : n < s) (g : V → ℝ) :
    spanTupleSum n g s = 0 := by
  classical
  rw [spanTupleSum, Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
  intro v _
  have := finrank_span_range_le v
  omega

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The `s = 0` class vanishes: its only tuple is the zero tuple, and `f_{≈1}(0) = 0`. -/
theorem spanTupleSum_zero_class {n : ℕ} (hn : 1 ≤ n) (g : V → ℝ) (hg0 : g 0 = 0) :
    spanTupleSum n g 0 = 0 := by
  classical
  rw [spanTupleSum]
  refine Finset.sum_eq_zero fun v hv => ?_
  have hdim : Module.finrank F2 (Submodule.span F2 (Set.range v)) = 0 :=
    (Finset.mem_filter.mp hv).2
  have hbot : Submodule.span F2 (Set.range v) = ⊥ := Submodule.finrank_eq_zero.mp hdim
  have hzero : ∀ a : Fin n, v a = 0 := by
    intro a
    have hmem : v a ∈ Submodule.span F2 (Set.range v) := Submodule.subset_span ⟨a, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin n)) ?_
  rw [hzero, hg0]

omit [DecidableEq V] in
/-- **The normalization of one class**: `[k-s, ℓ-s]·|V|^s ≤ [k, ℓ]·2^s·[ℓ 1]^s`, combining the
Gaussian ratio with `2^ℓ ≤ 2[ℓ 1]`.  The `[ℓ 1]^s` cancels the one the three norms of
`f_{≈1}` contribute, leaving the paper's `2^{sℓ}2^{-sℓ} = 1`. -/
theorem class_ratio_le {s : ℕ} (hs : s ≤ ell) (hell : 1 ≤ ell)
    (hlk : ell ≤ Module.finrank F2 V) :
    (gauss2 (Module.finrank F2 V - s) (ell - s) : ℝ) * (Fintype.card V : ℝ) ^ s
      ≤ (gauss2 (Module.finrank F2 V) ell : ℝ) * (2 : ℝ) ^ s * (gauss2 ell 1 : ℝ) ^ s := by
  have hcardV : (Fintype.card V : ℝ) ^ s = (2 : ℝ) ^ (Module.finrank F2 V * s) := by
    have h : Fintype.card V = 2 ^ Module.finrank F2 V := by
      rw [← Nat.card_eq_fintype_card]
      exact card_eq_two_pow_finrank
    rw [h]
    push_cast
    rw [← pow_mul]
  have hratio := gauss2_ratio_mul_pow_le (k := Module.finrank F2 V) (ell := ell) (s := s)
    hs hlk
  have hc0 : (0 : ℝ) ≤ (gauss2 ell 1 : ℝ) := Nat.cast_nonneg _
  have hpow : (2 : ℝ) ^ (ell * s) ≤ (2 : ℝ) ^ s * (gauss2 ell 1 : ℝ) ^ s := by
    have h : ((2 : ℝ) ^ ell) ^ s ≤ (2 * (gauss2 ell 1 : ℝ)) ^ s :=
      pow_le_pow_left₀ (by positivity) (two_pow_le_two_mul_gauss2_one hell) s
    rw [← pow_mul, mul_pow] at h
    exact h
  rw [hcardV]
  refine le_trans hratio ?_
  have hN0 : (0 : ℝ) ≤ (gauss2 (Module.finrank F2 V) ell : ℝ) := Nat.cast_nonneg _
  calc (gauss2 (Module.finrank F2 V) ell : ℝ) * (2 : ℝ) ^ (ell * s)
      ≤ (gauss2 (Module.finrank F2 V) ell : ℝ) * ((2 : ℝ) ^ s * (gauss2 ell 1 : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_left hpow hN0
    _ = (gauss2 (Module.finrank F2 V) ell : ℝ) * (2 : ℝ) ^ s * (gauss2 ell 1 : ℝ) ^ s := by
        ring

open Boolean
open Classical in
/-- **Equation (7) for one class, normalized.**  Substituting the three norms of `f_{≈1}` and
cancelling `[ℓ 1]^s` against the class normalization leaves

`[k-s, ℓ-s]·|Σ_s| ≤ [k, ℓ]·(2^{(n+1)s}·∑_r R^{n-2r}(2‖F_{≈1}‖₂²)^r + 2^{(n+2)s+ℓs}R^n/2^k)`,

the paper's `2^{sℓ}2^{2ms}(2·2^{-sℓ}R^{2m-2r}η^r) + O(2^{2mℓ}2^{-k})` with the constants
made explicit. -/
theorem class_bound_normalized {n s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ ell) (hsn : s ≤ n)
    (hell : 1 ≤ ell) (hlk : ell ≤ Module.finrank F2 V)
    (f : V → ℝ) {R Nrm : ℝ} (hNrm0 : 0 ≤ Nrm)
    (hinf : ∀ x, |f x| ≤ R)
    (hfour : ∀ φ : V →ₗ[F2] F2, |fourierCoeff f φ| ≤ R / (gauss2 ell 1 : ℝ))
    (htwo : Probability.avg (fun x : V => f x ^ 2) ≤ 2 * Nrm / (gauss2 ell 1 : ℝ)) :
    (gauss2 (Module.finrank F2 V - s) (ell - s) : ℝ) * |spanTupleSum n f s|
      ≤ (gauss2 (Module.finrank F2 V) ell : ℝ)
        * ((2 : ℝ) ^ ((n + 1) * s)
            * (∑ r ∈ Finset.range (min s (n - s) + 1), R ^ (n - 2 * r) * (2 * Nrm) ^ r)
          + (2 : ℝ) ^ ((n + 2) * s + ell * s) * R ^ n
              / (2 : ℝ) ^ (Module.finrank F2 V)) := by
  classical
  set k := Module.finrank F2 V with hkdef
  set c : ℝ := (gauss2 ell 1 : ℝ) with hcdef
  have hcpos : (0 : ℝ) < c := by rw [hcdef]; exact_mod_cast gauss2_pos (by omega)
  have hR0 : (0 : ℝ) ≤ R := le_trans (abs_nonneg _) (hinf 0)
  set Mtwo : ℝ := Real.sqrt (2 * Nrm / c) with hMtwodef
  have hMtwosq : Mtwo ^ 2 = 2 * Nrm / c := Real.sq_sqrt (by positivity)
  have hbase := abs_spanTupleSum_le_sum_rank (V := V) (n := n) (s := s) f hinf hfour
    (by rw [hMtwosq]; exact htwo)
  set S : ℝ := ∑ r ∈ Finset.range (min s (n - s) + 1), R ^ (n - 2 * r) * (2 * Nrm) ^ r
    with hSdef
  have hS0 : (0 : ℝ) ≤ S :=
    Finset.sum_nonneg fun r _ => mul_nonneg (pow_nonneg hR0 _) (by positivity)
  -- The class sum in closed form.
  have hAterm : ∀ r ∈ Finset.range (min s (n - s) + 1),
      (Fintype.card V : ℝ) ^ s * (R ^ (n - s - r) * (R / c) ^ (s - r) * Mtwo ^ (2 * r))
        = ((Fintype.card V : ℝ) ^ s / c ^ s) * (R ^ (n - 2 * r) * (2 * Nrm) ^ r) := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have hrs : r ≤ s := by omega
    have hrn : r ≤ n - s := by omega
    have hcc : c ^ (s - r) * c ^ r = c ^ s := by
      rw [← pow_add]
      congr 1
      omega
    rw [pow_mul, hMtwosq, class_term_eq hrs hrn hsn, div_pow, ← hcc]
    field_simp
  have hA : (∑ r ∈ Finset.range (min s (n - s) + 1),
        (Fintype.card V : ℝ) ^ s * (R ^ (n - s - r) * (R / c) ^ (s - r) * Mtwo ^ (2 * r)))
      = ((Fintype.card V : ℝ) ^ s / c ^ s) * S := by
    rw [hSdef, Finset.mul_sum]
    exact Finset.sum_congr rfl hAterm
  rw [hA] at hbase
  -- Multiply by the class weight.
  set g' : ℝ := (gauss2 (k - s) (ell - s) : ℝ) with hg'def
  set N : ℝ := (gauss2 k ell : ℝ) with hNdef
  have hg'0 : (0 : ℝ) ≤ g' := Nat.cast_nonneg _
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hVeq : (Fintype.card V : ℝ) = (2 : ℝ) ^ k := by
    have h : Fintype.card V = 2 ^ k := by
      rw [hkdef, ← Nat.card_eq_fintype_card]
      exact card_eq_two_pow_finrank
    rw [h]
    push_cast
    ring
  have hcls := class_ratio_le (V := V) (ell := ell) (s := s) hs hell hlk
  rw [← hg'def, ← hNdef, ← hcdef] at hcls
  have hratio : g' * ((Fintype.card V : ℝ) ^ s / c ^ s) ≤ N * (2 : ℝ) ^ s := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < c ^ s)]
    exact hcls
  have hcle : c ^ s ≤ (2 : ℝ) ^ (ell * s) := by
    have h1 : c ≤ (2 : ℝ) ^ ell := by
      rw [hcdef, gauss2_one_real]
      linarith
    calc c ^ s ≤ ((2 : ℝ) ^ ell) ^ s := pow_le_pow_left₀ hcpos.le h1 s
      _ = (2 : ℝ) ^ (ell * s) := by rw [← pow_mul]
  have herr : g' * ((2 ^ s * Fintype.card V ^ (s - 1) : ℕ) : ℝ) * R ^ n
      ≤ N * ((2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (ell * s) / (2 : ℝ) ^ k) * R ^ n := by
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR0 _)
    have hcast : ((2 ^ s * Fintype.card V ^ (s - 1) : ℕ) : ℝ)
        = (2 : ℝ) ^ s * (Fintype.card V : ℝ) ^ (s - 1) := by push_cast; ring
    rw [hcast, mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
    have hcv : (Fintype.card V : ℝ) ^ (s - 1) * (2 : ℝ) ^ k = (Fintype.card V : ℝ) ^ s := by
      rw [← hVeq, ← pow_succ]
      congr 1
      omega
    calc g' * ((2 : ℝ) ^ s * (Fintype.card V : ℝ) ^ (s - 1)) * (2 : ℝ) ^ k
        = (2 : ℝ) ^ s * (g' * ((Fintype.card V : ℝ) ^ (s - 1) * (2 : ℝ) ^ k)) := by ring
      _ = (2 : ℝ) ^ s * (g' * (Fintype.card V : ℝ) ^ s) := by rw [hcv]
      _ ≤ (2 : ℝ) ^ s * (N * (2 : ℝ) ^ s * c ^ s) :=
          mul_le_mul_of_nonneg_left hcls (by positivity)
      _ ≤ (2 : ℝ) ^ s * (N * (2 : ℝ) ^ s * (2 : ℝ) ^ (ell * s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcle (by positivity))
            (by positivity)
      _ = N * ((2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (ell * s)) := by
          rw [show 2 * s = s + s from by ring, pow_add]
          ring
  have hmul := mul_le_mul_of_nonneg_left hbase hg'0
  refine le_trans hmul ?_
  have hexp1 : (2 : ℝ) ^ (n * s) * ((2 : ℝ) ^ s) = (2 : ℝ) ^ ((n + 1) * s) := by
    rw [← pow_add]
    congr 1
    ring
  have hexp2 : (2 : ℝ) ^ (n * s) * ((2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (ell * s))
      = (2 : ℝ) ^ ((n + 2) * s + ell * s) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  calc g' * ((2 ^ (n * s) : ℝ) * (((Fintype.card V : ℝ) ^ s / c ^ s) * S
        + ((2 ^ s * Fintype.card V ^ (s - 1) : ℕ) : ℝ) * R ^ n))
      = (2 : ℝ) ^ (n * s) * ((g' * ((Fintype.card V : ℝ) ^ s / c ^ s)) * S
          + g' * ((2 ^ s * Fintype.card V ^ (s - 1) : ℕ) : ℝ) * R ^ n) := by ring
    _ ≤ (2 : ℝ) ^ (n * s) * ((N * (2 : ℝ) ^ s) * S
          + N * ((2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (ell * s) / (2 : ℝ) ^ k) * R ^ n) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ herr) (by positivity)
        exact mul_le_mul_of_nonneg_right hratio hS0
    _ = N * ((2 : ℝ) ^ (n * s) * (2 : ℝ) ^ s * S
          + (2 : ℝ) ^ (n * s) * ((2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (ell * s)) * R ^ n
              / (2 : ℝ) ^ k) := by ring
    _ = N * ((2 : ℝ) ^ ((n + 1) * s) * S
          + (2 : ℝ) ^ ((n + 2) * s + ell * s) * R ^ n / (2 : ℝ) ^ k) := by
        rw [hexp1, hexp2]

open Boolean
open Classical in
/-- **Equation (7) for one class, uniformly in `s`.**  The `s = 0` and `s > n` classes are
empty, and for `1 ≤ s ≤ n` the exponents are monotone, so every class obeys the same bound. -/
theorem class_term_le_uniform {n s : ℕ} (hs : s ≤ ell) (hell : 1 < ell)
    (hlk : ell ≤ Module.finrank F2 V) (hn : 1 ≤ n)
    (f : V → ℝ) (hf0 : f 0 = 0) {R Nrm : ℝ} (hNrm0 : 0 ≤ Nrm)
    (hinf : ∀ x, |f x| ≤ R)
    (hfour : ∀ φ : V →ₗ[F2] F2, |fourierCoeff f φ| ≤ R / (gauss2 ell 1 : ℝ))
    (htwo : Probability.avg (fun x : V => f x ^ 2) ≤ 2 * Nrm / (gauss2 ell 1 : ℝ)) :
    (gauss2 (Module.finrank F2 V - s) (ell - s) : ℝ) * |spanTupleSum n f s|
      ≤ (gauss2 (Module.finrank F2 V) ell : ℝ)
        * ((2 : ℝ) ^ ((n + 1) * n)
            * (∑ r ∈ Finset.range (n / 2 + 1), R ^ (n - 2 * r) * (2 * Nrm) ^ r)
          + (2 : ℝ) ^ ((n + 2) * n + ell * n) * R ^ n
              / (2 : ℝ) ^ (Module.finrank F2 V)) := by
  classical
  have hR0 : (0 : ℝ) ≤ R := le_trans (abs_nonneg _) (hinf 0)
  have hSstar0 : (0 : ℝ) ≤ ∑ r ∈ Finset.range (n / 2 + 1), R ^ (n - 2 * r) * (2 * Nrm) ^ r :=
    Finset.sum_nonneg fun r _ => mul_nonneg (pow_nonneg hR0 _) (by positivity)
  have hRHS0 : (0 : ℝ) ≤ (gauss2 (Module.finrank F2 V) ell : ℝ)
      * ((2 : ℝ) ^ ((n + 1) * n)
          * (∑ r ∈ Finset.range (n / 2 + 1), R ^ (n - 2 * r) * (2 * Nrm) ^ r)
        + (2 : ℝ) ^ ((n + 2) * n + ell * n) * R ^ n
            / (2 : ℝ) ^ (Module.finrank F2 V)) := by
    refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) (by positivity))
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · rw [spanTupleSum_zero_class hn f hf0, abs_zero, mul_zero]
    exact hRHS0
  rcases le_or_gt s n with hsn | hsn
  · -- the case `1 ≤ s ≤ n`
    refine le_trans (class_bound_normalized hs1 hs hsn (by omega) hlk f hNrm0 hinf hfour htwo)
      ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
    · refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun r _ =>
        mul_nonneg (pow_nonneg hR0 _) (by positivity)) (by positivity)
      · exact pow_le_pow_right₀ (by norm_num) (by nlinarith [hsn])
      · have hmin : min s (n - s) ≤ n / 2 := by
          rcases le_total s (n - s) with h | h
          · rw [min_eq_left h]; omega
          · rw [min_eq_right h]; omega
        have hsub : Finset.range (min s (n - s) + 1) ⊆ Finset.range (n / 2 + 1) := by
          intro x hx
          simp only [Finset.mem_range] at hx ⊢
          omega
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        exact fun r _ _ => mul_nonneg (pow_nonneg hR0 _) (by positivity)
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR0 _)
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith [hsn])
  · rw [spanTupleSum_eq_zero hsn f, abs_zero, mul_zero]
    exact hRHS0

open Boolean
open Classical in
/-- **TR17-094 equation (7)**, with every constant explicit.  Given the three norm bounds
`‖f_{≈1}‖_∞ ≤ R`, `‖f̂_{≈1}‖_∞ ≤ R/[ℓ 1]` and `E_x[f_{≈1}²] ≤ 2N/[ℓ 1]`,
`E_L[F_{≈1}[L]^n] ≤ (n+1)·(2^{(n+1)n}·∑_{r ≤ n/2} R^{n-2r}(2N)^r + 2^{(n+2)n+ℓn}R^n/2^k)`.
The proof sums `class_term_le_uniform` over the `ℓ+1` classes and divides by `[k, ℓ]`. -/
theorem avg_FApprox_one_pow_le (hell : 1 < ell) (hlk : ell ≤ Module.finrank F2 V) {n : ℕ}
    (hn : 1 ≤ n) (F : GrVertex ell V → ℝ) {R Nrm : ℝ} (hNrm0 : 0 ≤ Nrm)
    (hinf : ∀ x, |pointFun (fApprox ell F 1) x| ≤ R)
    (hfour : ∀ φ : V →ₗ[F2] F2,
      |fourierCoeff (pointFun (fApprox ell F 1)) φ| ≤ R / (gauss2 ell 1 : ℝ))
    (htwo : Probability.avg (fun x : V => pointFun (fApprox ell F 1) x ^ 2)
      ≤ 2 * Nrm / (gauss2 ell 1 : ℝ)) :
    Probability.avg (fun L : GrVertex ell V => FApprox ell F 1 L ^ n)
      ≤ ((n : ℝ) + 1)
        * ((2 : ℝ) ^ ((n + 1) * n)
            * (∑ r ∈ Finset.range (n / 2 + 1), R ^ (n - 2 * r) * (2 * Nrm) ^ r)
          + (2 : ℝ) ^ ((n + 2) * n + ell * n) * R ^ n
              / (2 : ℝ) ^ (Module.finrank F2 V)) := by
  classical
  set k := Module.finrank F2 V with hkdef
  set f : V → ℝ := pointFun (fApprox ell F 1) with hfdef
  have hf0 : f 0 = 0 := by rw [hfdef]; exact pointFun_zero _
  set N : ℝ := (gauss2 k ell : ℝ) with hNdef
  have hNpos : (0 : ℝ) < N := by rw [hNdef]; exact_mod_cast gauss2_pos (by omega)
  have hcard : (Fintype.card (GrVertex ell V) : ℝ) = N := by
    rw [hNdef]
    norm_cast
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  set T : ℝ := (2 : ℝ) ^ ((n + 1) * n)
      * (∑ r ∈ Finset.range (n / 2 + 1), R ^ (n - 2 * r) * (2 * Nrm) ^ r)
    + (2 : ℝ) ^ ((n + 2) * n + ell * n) * R ^ n / (2 : ℝ) ^ k with hTdef
  rw [avg_FApprox_one_pow_eq hell hlk n F, hcard, div_le_iff₀ hNpos]
  calc (∑ s ∈ Finset.range (ell + 1), (gauss2 (k - s) (ell - s) : ℝ) * spanTupleSum n f s)
      ≤ ∑ s ∈ Finset.range (ell + 1),
          (gauss2 (k - s) (ell - s) : ℝ) * |spanTupleSum n f s| :=
        Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
    _ = ∑ s ∈ Finset.range (min ell n + 1),
          (gauss2 (k - s) (ell - s) : ℝ) * |spanTupleSum n f s| := by
        refine (Finset.sum_subset ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_range] at hx ⊢
          omega
        · intro s hsm hsn
          simp only [Finset.mem_range, not_lt] at hsn
          have hsle : s ≤ ell := by have := Finset.mem_range.mp hsm; omega
          rw [spanTupleSum_eq_zero (by omega) f, abs_zero, mul_zero]
    _ ≤ ∑ _s ∈ Finset.range (min ell n + 1), N * T := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hsle : s ≤ ell := by have := Finset.mem_range.mp hs; omega
        exact class_term_le_uniform hsle hell hlk hn f hf0 hNrm0 hinf hfour htwo
    _ ≤ ((n : ℝ) + 1) * T * N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hR0 : (0 : ℝ) ≤ R := le_trans (abs_nonneg _) (hinf 0)
        have hT0 : (0 : ℝ) ≤ T := by
          rw [hTdef]
          refine add_nonneg (mul_nonneg (by positivity) ?_)
            (div_nonneg (mul_nonneg (by positivity) (pow_nonneg hR0 _)) (by positivity))
          exact Finset.sum_nonneg fun r _ =>
            mul_nonneg (pow_nonneg hR0 _) (by positivity)
        have hmn : ((min ell n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
          have h : min ell n + 1 ≤ n + 1 := by omega
          exact_mod_cast h
        calc ((min ell n + 1 : ℕ) : ℝ) * (N * T)
            ≤ ((n : ℝ) + 1) * (N * T) :=
              mul_le_mul_of_nonneg_right hmn (mul_nonneg hNpos.le hT0)
          _ = ((n : ℝ) + 1) * T * N := by ring

/-! ### The pigeonhole step of §6.3

"Therefore, there are `s, r` such that …": one of the `m+1` terms of equation (7)'s inner
sum carries a `1/(m+1)` share of the lower bound. -/

/-- **The pigeonhole.**  If `X` is at most a sum of `m+1` nonnegative terms, one of them is
at least `X/(m+1)`. -/
theorem exists_max_term {m : ℕ} (g : ℕ → ℝ) {X : ℝ}
    (hX : X ≤ ∑ r ∈ Finset.range (m + 1), g r) :
    ∃ r ≤ m, X / ((m : ℝ) + 1) ≤ g r := by
  by_contra hcon
  push Not at hcon
  have hlt : ∀ r ∈ Finset.range (m + 1), g r < X / ((m : ℝ) + 1) := by
    intro r hr
    exact hcon r (by have := Finset.mem_range.mp hr; omega)
  have hne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hsum : (∑ r ∈ Finset.range (m + 1), g r)
      < ∑ _r ∈ Finset.range (m + 1), X / ((m : ℝ) + 1) :=
    Finset.sum_lt_sum_of_nonempty hne hlt
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast, mul_div_cancel₀ _ hmpos.ne'] at hsum
  linarith

/-- Splitting off an error term that is at most half the main quantity. -/
theorem half_le_of_le_add {A B C : ℝ} (h : A ≤ B + C) (hC : C ≤ A / 2) : A / 2 ≤ B := by
  linarith

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Claim 6.1 in the form used for equation (11).**  Once the error `3·2^{13ℓ⁴-⌊k/2⌋}` is at
most `η`, the level-one approximate component has `‖F_{≈1}‖₂² ≤ 2η`, so equation (7)'s
`(2‖F_{≈1}‖₂²)^r` is at most `(4η)^r`. -/
theorem normSq_FApprox_one_le (hell : 1 < ell)
    (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta : ℝ} (heta : levelWeight Fc 1 = eta)
    (herr : 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) ≤ eta) :
    grNormSq (levelLift 1 ell (fApprox ell F 1)) ≤ 2 * eta := by
  have hc61 := claim61 (V := V) (ell := ell) (r := 1) (by omega) (by omega) hk hbool hFc heta
  have hnorm : grNormSq (levelLift 1 ell (fApprox ell F 1))
      = Probability.avg (fun L : GrVertex ell V => FApprox ell F 1 L ^ 2) := by
    unfold grNormSq grInner
    refine congrArg _ (funext fun L => ?_)
    rw [FApprox, ite_eq_left hell]
    ring
  rw [hnorm]
  have h := (abs_le.mp hc61).2
  linarith

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Claim 6.1 with the error kept additive.**  `‖F_{≈1}‖₂² ≤ η + 3·2^{13ℓ⁴-⌊k/2⌋}`.  Unlike
`normSq_FApprox_one_le` this needs no lower bound on `η`, which §7.3.4 cannot supply: the
zoomed function's level-one weight can be arbitrarily small. -/
theorem normSq_FApprox_one_le' (hell : 1 < ell)
    (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta : ℝ} (heta : levelWeight Fc 1 = eta) :
    grNormSq (levelLift 1 ell (fApprox ell F 1))
      ≤ eta + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by
  have hc61 := claim61 (V := V) (ell := ell) (r := 1) (by omega) (by omega) hk hbool hFc heta
  have hnorm : grNormSq (levelLift 1 ell (fApprox ell F 1))
      = Probability.avg (fun L : GrVertex ell V => FApprox ell F 1 L ^ 2) := by
    unfold grNormSq grInner
    refine congrArg _ (funext fun L => ?_)
    rw [FApprox, ite_eq_left hell]
    ring
  rw [hnorm]
  have h := (abs_le.mp hc61).2
  linarith

open Boolean
open Classical in
/-- **The level-one point mass with the error kept additive**:
`E_x[f_{≈1}(x)²] ≤ 2(η + 3·2^{13ℓ⁴-⌊k/2⌋})/[ℓ 1]`. -/
theorem avg_sq_pointFun_fApprox_one_le' (hell : 1 < ell)
    (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta : ℝ} (heta : levelWeight Fc 1 = eta) :
    Probability.avg (fun x : V => pointFun (fApprox ell F 1) x ^ 2)
      ≤ 2 * (eta + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2))
          / (gauss2 ell 1 : ℝ) := by
  classical
  have hlt4 : ell < ell ^ 4 := by
    have h := Nat.pow_lt_pow_right (show 1 < ell by omega) (show 1 < 4 by omega)
    simpa using h
  have hkl : ell < Module.finrank F2 V :=
    lt_of_lt_of_le hlt4 (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hk)
  have h1 := avg_sq_pointFun_le_two_normSq (by omega) hkl (fApprox ell F 1)
    (sum_fApprox_one_eq_zero (by omega) hkl.le F)
  have h2 := normSq_FApprox_one_le' hell hk hbool hFc heta
  have hg1 : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by exact_mod_cast gauss2_pos (by omega)
  refine le_trans h1 ?_
  rw [div_le_div_iff₀ hg1 hg1]
  nlinarith [h2, hg1]

open Boolean
open Classical in
/-- **The level-one point mass.**  `E_x[f_{≈1}(x)²] ≤ 4η/[ℓ 1]`, from Claim 5.5's
`avg_sq_pointFun_le_two_normSq` and Claim 6.1's `normSq_FApprox_one_le`.  §7.3.4 uses this
twice: once for `F` on `V`, once for the zoom-in restriction `F_x` on `V ⧸ ⟨x⟩`. -/
theorem avg_sq_pointFun_fApprox_one_le (hell : 1 < ell)
    (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta : ℝ} (heta : levelWeight Fc 1 = eta)
    (herr : 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) ≤ eta) :
    Probability.avg (fun x : V => pointFun (fApprox ell F 1) x ^ 2)
      ≤ 4 * eta / (gauss2 ell 1 : ℝ) := by
  classical
  have hlt4 : ell < ell ^ 4 := by
    have h := Nat.pow_lt_pow_right (show 1 < ell by omega) (show 1 < 4 by omega)
    simpa using h
  have hkl : ell < Module.finrank F2 V :=
    lt_of_lt_of_le hlt4 (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hk)
  have h1 := avg_sq_pointFun_le_two_normSq (by omega) hkl (fApprox ell F 1)
    (sum_fApprox_one_eq_zero (by omega) hkl.le F)
  have h2 := normSq_FApprox_one_le hell hk hbool hFc heta herr
  have hg1 : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by exact_mod_cast gauss2_pos (by omega)
  refine le_trans h1 ?_
  rw [div_le_div_iff₀ hg1 hg1]
  nlinarith [h2, hg1]

/-- Replacing `‖F_{≈1}‖₂²` by `η` in equation (7)'s inner sum, at the cost of `4^{n/2}`. -/
theorem sum_term_mono {n : ℕ} {R Nrm eta : ℝ} (hR0 : 0 ≤ R) (hNrm0 : 0 ≤ Nrm)
    (heta0 : 0 ≤ eta) (h : Nrm ≤ 2 * eta) :
    (∑ r ∈ Finset.range (n / 2 + 1), R ^ (n - 2 * r) * (2 * Nrm) ^ r)
      ≤ (4 : ℝ) ^ (n / 2)
        * ∑ r ∈ Finset.range (n / 2 + 1), R ^ (n - 2 * r) * eta ^ r := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have hrm : r ≤ n / 2 := by have := Finset.mem_range.mp hr; omega
  have h1 : (2 * Nrm) ^ r ≤ (4 : ℝ) ^ (n / 2) * eta ^ r := by
    calc (2 * Nrm) ^ r ≤ (4 * eta) ^ r :=
          pow_le_pow_left₀ (by positivity) (by linarith) r
      _ = (4 : ℝ) ^ r * eta ^ r := by rw [mul_pow]
      _ ≤ (4 : ℝ) ^ (n / 2) * eta ^ r :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hrm) (by positivity)
  calc R ^ (n - 2 * r) * (2 * Nrm) ^ r
      ≤ R ^ (n - 2 * r) * ((4 : ℝ) ^ (n / 2) * eta ^ r) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hR0 _)
    _ = (4 : ℝ) ^ (n / 2) * (R ^ (n - 2 * r) * eta ^ r) := by ring

/-! ### Turning the dimension hypothesis into powers of two

Every error term of §6.3 is of the shape `2^E/2^k`, and every quantity it must be absorbed
into carries a factor `δ^2 ≤ η`.  So all of them reduce to one inequality between exponents,
`E + 2log₂(1/δ) ≤ k`, which `hdim` supplies. -/

/-- `2^E ≤ δ²·2^K` whenever `E + 2log₂(1/δ) ≤ K`. -/
theorem two_pow_le_sq_mul_two_pow {E K : ℕ} {delta : ℝ} (hd : 0 < delta)
    (h : (E : ℝ) + 2 * Real.logb 2 (1 / delta) ≤ (K : ℝ)) :
    (2 : ℝ) ^ E ≤ delta ^ 2 * (2 : ℝ) ^ K := by
  have hmono : (2 : ℝ) ^ ((E : ℝ) + 2 * Real.logb 2 (1 / delta)) ≤ (2 : ℝ) ^ ((K : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  have hL : (2 : ℝ) ^ (Real.logb 2 (1 / delta)) = 1 / delta :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have h2L : (2 : ℝ) ^ (2 * Real.logb 2 (1 / delta)) = (1 / delta) ^ 2 := by
    rw [show (2 : ℝ) * Real.logb 2 (1 / delta)
      = Real.logb 2 (1 / delta) + Real.logb 2 (1 / delta) from by ring,
      Real.rpow_add (by norm_num), hL]
    ring
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2L, Real.rpow_natCast,
    Real.rpow_natCast] at hmono
  have h := mul_le_mul_of_nonneg_left hmono (sq_nonneg delta)
  rwa [show delta ^ 2 * ((2 : ℝ) ^ E * (1 / delta) ^ 2) = (2 : ℝ) ^ E from by
    field_simp] at h

/-- `δ² ≤ η`: the hypothesis `δ^{2-ε} ≤ η` of Theorem 3.5 with `δ ≤ 1` and `ε > 0`. -/
theorem sq_le_of_rpow_le {delta eta eps : ℝ} (hdpos : 0 < delta) (hd1 : delta ≤ 1)
    (heps0 : 0 < eps) (hde : delta ^ (2 - eps) ≤ eta) : delta ^ 2 ≤ eta := by
  have h := Real.rpow_le_rpow_of_exponent_ge hdpos hd1 (show 2 - eps ≤ (2 : ℝ) by linarith)
  have h2 : delta ^ (2 : ℝ) = delta ^ (2 : ℕ) := by
    rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
  rw [h2] at h
  exact le_trans h hde

/-- `log₂(1/η) ≤ 2log₂(1/δ)`, the reduction of Lemma 6.4's dimension hypothesis to Theorem
3.5's — see errata E71. -/
theorem logb_eta_le_two_logb_delta {delta eta eps : ℝ} (hdpos : 0 < delta) (hd1 : delta ≤ 1)
    (heps0 : 0 < eps) (hde : delta ^ (2 - eps) ≤ eta) :
    Real.logb 2 (1 / eta) ≤ 2 * Real.logb 2 (1 / delta) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hpos : (0 : ℝ) < delta ^ (2 - eps) := Real.rpow_pos_of_pos hdpos _
  have h1 : Real.logb 2 (delta ^ (2 - eps)) ≤ Real.logb 2 eta :=
    Real.logb_le_logb_of_le hb hpos hde
  rw [Real.logb_rpow_eq_mul_logb_of_pos hdpos] at h1
  have hlogd : Real.logb 2 delta ≤ 0 := Real.logb_nonpos hb hdpos.le hd1
  rw [show (1 : ℝ) / eta = eta⁻¹ from one_div eta, Real.logb_inv,
    show (1 : ℝ) / delta = delta⁻¹ from one_div delta, Real.logb_inv]
  nlinarith [h1, hlogd, heps0, mul_nonneg heps0.le (neg_nonneg.mpr hlogd)]

/-- The numeric content of the error absorption: with `u = 1/ε > 1`, `m ≤ 2u+1` and `ℓ ≥ 1`,
the exponent `4m²+10m+2mℓ+3` fits inside `30ℓ⁴ + 100u³`. -/
theorem dim_absorb_num {u mR ellR : ℝ} (hu : 1 < u) (hm : 0 ≤ mR) (hm' : mR ≤ 2 * u + 1)
    (hell : 1 ≤ ellR) :
    4 * mR ^ 2 + 10 * mR + 2 * mR * ellR + 3 ≤ 30 * ellR ^ 4 + 100 * u ^ 3 := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hell0 : (0 : ℝ) ≤ ellR := by linarith
  have hsq : 4 * mR ^ 2 ≤ 16 * u ^ 2 + 16 * u + 4 := by nlinarith
  have hml : 2 * mR * ellR ≤ 4 * u * ellR + 2 * ellR := by nlinarith
  have hcross : 4 * u * ellR ≤ 2 * u ^ 2 + 2 * ellR ^ 2 := by nlinarith [sq_nonneg (u - ellR)]
  have hu2 : u ^ 2 ≤ u ^ 3 := by nlinarith
  have hu1 : u ≤ u ^ 3 := by nlinarith
  have hu13 : (1 : ℝ) ≤ u ^ 3 := by nlinarith
  have hl2 : ellR ^ 2 ≤ ellR ^ 4 := pow_le_pow_right₀ hell (by norm_num)
  have hl1 : ellR ≤ ellR ^ 4 := by
    have h := pow_le_pow_right₀ hell (show 1 ≤ 4 by norm_num)
    rwa [pow_one] at h
  linarith

/-- Claim 6.1's error term is below `η` once `13ℓ⁴ + 2 + 2log₂(1/δ) ≤ ⌊k/2⌋`. -/
theorem normSq_err_le {ell K : ℕ} {delta eta : ℝ} (hdpos : 0 < delta)
    (hsq : delta ^ 2 ≤ eta)
    (hdim : ((13 * ell ^ 4 + 2 : ℕ) : ℝ) + 2 * Real.logb 2 (1 / delta) ≤ (K : ℝ)) :
    3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ K ≤ eta := by
  have h := two_pow_le_sq_mul_two_pow (E := 13 * ell ^ 4 + 2) (K := K) hdpos hdim
  have hp : (0 : ℝ) < (2 : ℝ) ^ (13 * ell ^ 4) := by positivity
  have h3 : (3 : ℝ) * (2 : ℝ) ^ (13 * ell ^ 4) ≤ (2 : ℝ) ^ (13 * ell ^ 4 + 2) := by
    rw [pow_add]
    nlinarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
  nlinarith [h, h3, hsq, pow_pos (show (0 : ℝ) < 2 by norm_num) K]

/-- Equation (7)'s `O(2^{2mℓ-k})` error is at most half of Lemma 6.4's lower bound. -/
theorem absorb_error {m : ℕ} {R eta delta c Q W : ℝ}
    (hR0 : 0 ≤ R) (hdpos : 0 < delta) (hQ0 : 0 < Q) (hW0 : 0 < W)
    (hRle : R ≤ eta / delta) (hcle : c ≤ (2 : ℝ) ^ (2 * m))
    (hmain : (2 : ℝ) ^ (2 * m) * Q * (2 : ℝ) ^ (4 * m + 3) ≤ eta * W) :
    c * Q * R ^ (2 * m) / W
      ≤ eta ^ (2 * m + 1) / ((2 : ℝ) ^ (4 * m + 3) * delta ^ (2 * m)) := by
  have hRp : R ^ (2 * m) ≤ eta ^ (2 * m) / delta ^ (2 * m) := by
    have h := pow_le_pow_left₀ hR0 hRle (2 * m)
    rwa [div_pow] at h
  have hd2m : (0 : ℝ) < delta ^ (2 * m) := by positivity
  have he2m : (0 : ℝ) ≤ eta ^ (2 * m) := by
    rw [show 2 * m = m * 2 from by ring, pow_mul]
    positivity
  have hprod : c * Q * R ^ (2 * m)
      ≤ (2 : ℝ) ^ (2 * m) * Q * (eta ^ (2 * m) / delta ^ (2 * m)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hcle hQ0.le) hRp (pow_nonneg hR0 _) (by positivity)
  rw [div_le_div_iff₀ hW0 (by positivity)]
  calc c * Q * R ^ (2 * m) * ((2 : ℝ) ^ (4 * m + 3) * delta ^ (2 * m))
      ≤ (2 : ℝ) ^ (2 * m) * Q * (eta ^ (2 * m) / delta ^ (2 * m))
          * ((2 : ℝ) ^ (4 * m + 3) * delta ^ (2 * m)) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = ((2 : ℝ) ^ (2 * m) * Q * (2 : ℝ) ^ (4 * m + 3)) * eta ^ (2 * m) := by
        field_simp
    _ ≤ (eta * W) * eta ^ (2 * m) := mul_le_mul_of_nonneg_right hmain he2m
    _ = eta ^ (2 * m + 1) * W := by rw [pow_succ]; ring

/-- `2m+1 ≤ 2^{2m}`, the bound used for equation (7)'s `ℓ+1 ≤ 2m+1` class count. -/
theorem two_mul_add_one_le_two_pow {m : ℕ} :
    ((2 * m : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * m) := by
  have h : 2 * m + 1 ≤ 2 ^ (2 * m) := Nat.lt_two_pow_self
  have hc : ((2 * m + 1 : ℕ) : ℝ) ≤ ((2 ^ (2 * m) : ℕ) : ℝ) := Nat.cast_le.mpr h
  push_cast at hc ⊢
  linarith

/-- The constant `2^{4m²+11m+3}` of `equation11`, assembled from the five factors the chain
picks up: `2^{4m+2}` (Lemma 6.4), the halving of the error absorption, `2^{(2m+1)2m}`
(equation (7)), `4^m` (Claim 6.1's `‖F_{≈1}‖₂² ≤ 2η`), and `(2m+1)(m+1) ≤ 2^{3m}` (the
`ℓ+1` classes of equation (7) and the `m+1` terms of the pigeonhole). -/
theorem final_denominator_le {m : ℕ} :
    (2 : ℝ) ^ (4 * m + 3) * (((2 * m : ℕ) : ℝ) + 1) * (2 : ℝ) ^ ((2 * m + 1) * (2 * m))
        * (4 : ℝ) ^ m * ((m : ℝ) + 1)
      ≤ (2 : ℝ) ^ (4 * m ^ 2 + 11 * m + 3) := by
  have h1 : ((2 * m : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * m) := two_mul_add_one_le_two_pow
  have h2 : ((m : ℝ) + 1) ≤ (2 : ℝ) ^ m := by
    have h : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have hc : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := Nat.cast_le.mpr h
    push_cast at hc
    linarith
  have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 from by norm_num, ← pow_mul, mul_comm]
  calc (2 : ℝ) ^ (4 * m + 3) * (((2 * m : ℕ) : ℝ) + 1) * (2 : ℝ) ^ ((2 * m + 1) * (2 * m))
          * (4 : ℝ) ^ m * ((m : ℝ) + 1)
      ≤ (2 : ℝ) ^ (4 * m + 3) * (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ ((2 * m + 1) * (2 * m))
          * (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ m := by
        rw [h4]
        gcongr
    _ = (2 : ℝ) ^ (4 * m ^ 2 + 11 * m + 3) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        ring

/-- `R^{2m-2r}·η^r = R^{2m}·(η/R²)^r` for `r ≤ m` — the shape equation (11) is stated in. -/
theorem pow_sub_mul_eq {R eta : ℝ} (hR : 0 < R) {m r : ℕ} (hrm : r ≤ m) :
    R ^ (2 * m - 2 * r) * eta ^ r = R ^ (2 * m) * (eta / R ^ 2) ^ r := by
  rw [div_pow, ← pow_mul, pow_sub₀ R hR.ne' (by omega : 2 * r ≤ 2 * m)]
  field_simp

/-- **TR17-094 equation (11).**  The result of §6.3's expansion.  Let `ℓ > 10`, `F` Boolean of
density `δ` with level-one weight `η ≥ δ^{2-ε}` for some `0 < ε < 1`, let
`k ≥ 30ℓ⁴ + 100/ε³ + 4log₂(1/δ)`, and let `2/ε ≤ m < 2/ε + 1`.  If `0 < R ≤ η/δ` and `F` is
`(1, R)`-pseudorandom, then for some `0 ≤ r ≤ m`

`η^{2m+1} / (2^{4m²+11m+3} δ^{2m}) ≤ R^{2m}·(η/R²)^r`.

Equation (8)'s `R`, the least `R` for which `F` is `(1, R)`-pseudorandom, is one such `R`.

**The constant is `4m²+11m+3`, not the printed `4m²+5m+6`** (errata E72).  The chain picks
up exactly five powers of two: `2^{4m+2}` from `lemma64`, one from halving off the error,
`2^{(2m+1)2m}` from `avg_FApprox_one_pow_le` (equation (7)), `4^m` from Claim 6.1's
`‖F_{≈1}‖₂² ≤ 2η`, and `(2m+1)(m+1) ≤ 2^{3m}` from the class count and the pigeonhole
(see `final_denominator_le`).  Downstream this moves `ε²C < 57` to `ε²C < 72`, which is why
`prop67_log` and `section63_log` take that threshold as a parameter `B`.

The dimension hypothesis includes `4log₂(1/δ)`, which the printed one omits: `lemma64`,
the lower bound this chain is compared against, needs `27ℓ⁴ + 2log₂(1/η) ≤ k` (errata E71).

`R ≤ η/δ` is what makes equation (7)'s `O(2^{2mℓ-k})` error absorbable.  Bounding it by
`R ≤ 1` instead would demand `(2m+1)log₂(1/η)` of the dimension, i.e. `Θ(ε^{-1}log(1/δ))`;
with `R ≤ η/δ` the `R^{2m}` supplies `η^{2m}/δ^{2m}`, which cancels all but one factor of `η`
against the `η^{2m+1}/δ^{2m}` of `lemma64`.  The threshold Theorem 3.5 refutes,
`2^{-80/ε²}η^{1+ε/4}/δ`, satisfies it because `2^{-80/ε²}η^{ε/4} ≤ 1`.

`r` ranges from `0`, not from `1` as printed in equation (7) (errata E70).  At `s = 2m` there
is no dependent block, so `r = 0`, and the printed range `1 ≤ r ≤ min{s, 2m-s}` is empty
there, dropping a class of the expansion, in general the largest one.  Nothing
later needs `r ≥ 1`.

**The proof** follows §6.3.  `avg_FApprox_one_pow_le` is equation (7): the expansion of
`E_L[F_{≈1}[L]^{2m}]` by the dimension `s` of the span of `2m` points of `L`
(`avg_FApprox_one_pow_eq`), the exact decomposition into at most `2^{2ms}` shapes
(`spanTupleSum_eq_sum_shapes`, `card_shapes_le`), the comparison of independent `s`-tuples with
all of `V^s` (`abs_sum_indep_sub_sum_all`), and `lemma65` applied to each shape.  Its three norm
inputs are `‖f_{≈1}‖_∞ ≤ R` (`abs_pointFun_fApprox_one_le`), `‖f̂_{≈1}‖_∞ ≤ R/[ℓ 1]`
(`abs_fourierCoeff_fApprox_one_le`, i.e. Lemma 4.2) and `E_x[f_{≈1}²] ≤ 2‖F_{≈1}‖₂²/[ℓ 1]`
(`avg_sq_pointFun_le_two_normSq`).  `lemma64` supplies the lower bound
`η^{2m+1}/(2^{4m+2}δ^{2m}) ≤ E_L[F_{≈1}[L]^{2m}]`; `absorb_error` puts equation (7)'s
`O(2^{2mℓ-k})` term below half of it; `sum_term_mono` and `normSq_FApprox_one_le` (Claim 6.1)
replace `‖F_{≈1}‖₂²` by `η`; and `exists_max_term` is the pigeonhole. -/
theorem equation11 {ell : ℕ} (hell : 10 < ell)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eta eps R : ℝ} (hmu : grMu F = delta) (heta : levelWeight Fc 1 = eta)
    (hdpos : 0 < delta) (hepos : 0 < eta) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hdim : 30 * (ell : ℝ) ^ 4 + 100 / eps ^ 3 + 4 * Real.logb 2 (1 / delta)
      ≤ (Module.finrank F2 V : ℝ))
    (hde : delta ^ (2 - eps) ≤ eta)
    (hR : 0 < R) (hRle : R ≤ eta / delta) (hpr : PseudorandomFun ell 1 R F)
    {m : ℕ} (hm : 2 / eps ≤ (m : ℝ)) (hm' : (m : ℝ) < 2 / eps + 1) :
    ∃ r : ℕ, r ≤ m ∧
      eta ^ (2 * m + 1) / ((2 : ℝ) ^ (4 * m ^ 2 + 11 * m + 3) * delta ^ (2 * m))
        ≤ R ^ (2 * m) * (eta / R ^ 2) ^ r := by
  classical
  set k := Module.finrank F2 V with hkdef
  have hell1 : 1 ≤ ell := by omega
  have hell2 : 2 ≤ ell := by omega
  -- `δ ≤ 1`, `δ² ≤ η`, and the two logarithm facts.
  have hbnd : ∀ L, |F L| ≤ 1 := fun L => by
    rcases hbool L with h | h <;> rw [h] <;> norm_num
  have hd1 : delta ≤ 1 := by
    have h : |grMu F| ≤ 1 := abs_avg_le (by norm_num) hbnd
    rw [hmu] at h
    exact (abs_le.mp h).2
  have hL0 : 0 ≤ Real.logb 2 (1 / delta) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hdpos]; linarith)
  have hsq : delta ^ 2 ≤ eta := sq_le_of_rpow_le hdpos hd1 heps0 hde
  have hlog := logb_eta_le_two_logb_delta hdpos hd1 heps0 hde
  have hell4R : (2 : ℝ) ≤ (ell : ℝ) ^ 4 := by
    have h11 : (11 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast (by omega : 11 ≤ ell)
    have h : (11 : ℝ) ^ 4 ≤ (ell : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) h11 4
    norm_num at h
    linarith
  have h100 : (0 : ℝ) < 100 / eps ^ 3 := by positivity
  -- `m ≥ 3` and `u = 1/ε > 1`.
  have hu : (1 : ℝ) < 1 / eps := by rw [lt_div_iff₀ heps0]; linarith
  have hmR3 : (2 : ℝ) < (m : ℝ) := by
    have h2 : (2 : ℝ) < 2 / eps := by rw [lt_div_iff₀ heps0]; nlinarith
    linarith
  have hm3 : 3 ≤ m := by
    have h : (2 : ℕ) < m := by exact_mod_cast hmR3
    omega
  have hmu' : (m : ℝ) ≤ 2 * (1 / eps) + 1 := by
    rw [show 2 * (1 / eps) = 2 / eps from by ring]
    linarith
  -- Consequences of the dimension hypothesis.
  have hklb : 27 * ell ^ 4 ≤ k := by
    have h : ((27 * ell ^ 4 : ℕ) : ℝ) ≤ (k : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  have hlt4 : ell < ell ^ 4 := by
    have h := Nat.pow_lt_pow_right (show 1 < ell by omega) (show 1 < 4 by omega)
    simpa using h
  have hellk : ell < k :=
    lt_of_lt_of_le hlt4 (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hklb)
  have hk64 : 27 * (ell : ℝ) ^ 4 + 2 * Real.logb 2 (1 / eta) ≤ (k : ℝ) := by linarith
  -- Claim 6.1's error term, and hence `‖F_{≈1}‖₂² ≤ 2η`.
  have hkhalf : ((13 * ell ^ 4 + 2 : ℕ) : ℝ) + 2 * Real.logb 2 (1 / delta)
      ≤ ((k / 2 : ℕ) : ℝ) := by
    have hnat : k ≤ 2 * (k / 2) + 1 := by omega
    have hcast : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    push_cast
    linarith
  have herr : 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (k / 2) ≤ eta :=
    normSq_err_le hdpos hsq hkhalf
  have hNrmle : grNormSq (levelLift 1 ell (fApprox ell F 1)) ≤ 2 * eta :=
    normSq_FApprox_one_le (by omega) hklb hbool hFc heta herr
  -- The three norm inputs to equation (7).
  have hR0 : (0 : ℝ) ≤ R := hR.le
  have hinf := abs_pointFun_fApprox_one_le (V := V) (ell := ell) hell1 hellk hR0 hpr
  have hfour := abs_fourierCoeff_fApprox_one_le (V := V) (ell := ell) hell1 hellk hR0 hpr
  have hz := sum_fApprox_one_eq_zero (V := V) (ell := ell) hell1 hellk.le F
  have htwo := avg_sq_pointFun_le_two_normSq (V := V) (ell := ell) hell2 hellk
      (fApprox ell F 1) hz
  -- Equation (7) at `n = 2m`, and Lemma 6.4's lower bound.
  have hkey := avg_FApprox_one_pow_le (V := V) (ell := ell) (by omega) hellk.le
      (n := 2 * m) (by omega) F (Nrm := grNormSq (levelLift 1 ell (fApprox ell F 1)))
      (grNormSq_nonneg _) hinf hfour htwo
  rw [show 2 * m / 2 = m from Nat.mul_div_cancel_left m (by norm_num), mul_add] at hkey
  have hlow := lemma64 (V := V) (ell := ell) (r := 1) (m := m) le_rfl (by omega) hell2
      hbool hFc hmu heta hdpos hepos hk64
  have hcomb := le_trans hlow hkey
  -- The error term is at most half of Lemma 6.4's bound.
  have hmain : (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (4 * m ^ 2 + 4 * m + 2 * ell * m)
      * (2 : ℝ) ^ (4 * m + 3) ≤ eta * (2 : ℝ) ^ k := by
    have hE : (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (4 * m ^ 2 + 4 * m + 2 * ell * m)
        * (2 : ℝ) ^ (4 * m + 3) = (2 : ℝ) ^ (4 * m ^ 2 + 10 * m + 2 * ell * m + 3) := by
      rw [← pow_add, ← pow_add]
      congr 1
      ring
    rw [hE]
    have hnum : ((4 * m ^ 2 + 10 * m + 2 * ell * m + 3 : ℕ) : ℝ)
        + 2 * Real.logb 2 (1 / delta) ≤ (k : ℝ) := by
      have habs := dim_absorb_num (u := 1 / eps) (mR := (m : ℝ)) (ellR := (ell : ℝ))
        hu (by positivity) hmu' (by exact_mod_cast (by omega : 1 ≤ ell))
      rw [show (100 : ℝ) * (1 / eps) ^ 3 = 100 / eps ^ 3 from by rw [div_pow]; ring] at habs
      push_cast
      linarith
    have h2 := two_pow_le_sq_mul_two_pow
      (E := 4 * m ^ 2 + 10 * m + 2 * ell * m + 3) (K := k) hdpos hnum
    exact le_trans h2 (mul_le_mul_of_nonneg_right hsq (by positivity))
  have habsorb : (((2 * m : ℕ) : ℝ) + 1)
      * ((2 : ℝ) ^ ((2 * m + 2) * (2 * m) + ell * (2 * m)) * R ^ (2 * m) / (2 : ℝ) ^ k)
      ≤ eta ^ (2 * m + 1) / ((2 : ℝ) ^ (4 * m + 3) * delta ^ (2 * m)) := by
    rw [show (2 * m + 2) * (2 * m) + ell * (2 * m) = 4 * m ^ 2 + 4 * m + 2 * ell * m from
        by ring,
      show (((2 * m : ℕ) : ℝ) + 1)
          * ((2 : ℝ) ^ (4 * m ^ 2 + 4 * m + 2 * ell * m) * R ^ (2 * m) / (2 : ℝ) ^ k)
        = (((2 * m : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (4 * m ^ 2 + 4 * m + 2 * ell * m)
            * R ^ (2 * m) / (2 : ℝ) ^ k from by ring]
    exact absorb_error hR0 hdpos (by positivity) (by positivity)
      hRle two_mul_add_one_le_two_pow hmain
  have hhalf : eta ^ (2 * m + 1) / ((2 : ℝ) ^ (4 * m + 3) * delta ^ (2 * m))
      = (eta ^ (2 * m + 1) / ((2 : ℝ) ^ (4 * m + 2) * delta ^ (2 * m))) / 2 := by
    rw [show 4 * m + 3 = (4 * m + 2) + 1 from by ring, pow_succ]
    field_simp
    ring
  have hhalfle := half_le_of_le_add hcomb (by rw [← hhalf]; exact habsorb)
  rw [← hhalf] at hhalfle
  -- Claim 6.1 replaces `‖F_{≈1}‖₂²` by `η`, at the cost of `4^m`.
  have hSig : (∑ r ∈ Finset.range (m + 1),
        R ^ (2 * m - 2 * r) * (2 * grNormSq (levelLift 1 ell (fApprox ell F 1))) ^ r)
      ≤ (4 : ℝ) ^ m * ∑ r ∈ Finset.range (m + 1), R ^ (2 * m - 2 * r) * eta ^ r := by
    have h := sum_term_mono (n := 2 * m) hR0 (grNormSq_nonneg _) hepos.le hNrmle
    rwa [show 2 * m / 2 = m from Nat.mul_div_cancel_left m (by norm_num)] at h
  have hchain : eta ^ (2 * m + 1) / ((2 : ℝ) ^ (4 * m + 3) * delta ^ (2 * m))
      ≤ (((2 * m : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ ((2 * m + 1) * (2 * m))
          * ((4 : ℝ) ^ m * ∑ r ∈ Finset.range (m + 1), R ^ (2 * m - 2 * r) * eta ^ r)) := by
    refine le_trans hhalfle ?_
    have h1 := mul_le_mul_of_nonneg_left hSig
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 * m + 1) * (2 * m)))
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  -- The pigeonhole step.
  have hD0 : (0 : ℝ) < (((2 * m : ℕ) : ℝ) + 1) * (2 : ℝ) ^ ((2 * m + 1) * (2 * m))
      * (4 : ℝ) ^ m := by positivity
  have hXS : eta ^ (2 * m + 1) / ((2 : ℝ) ^ (4 * m + 3) * delta ^ (2 * m))
        / ((((2 * m : ℕ) : ℝ) + 1) * (2 : ℝ) ^ ((2 * m + 1) * (2 * m)) * (4 : ℝ) ^ m)
      ≤ ∑ r ∈ Finset.range (m + 1), R ^ (2 * m - 2 * r) * eta ^ r := by
    rw [div_le_iff₀ hD0]
    exact le_trans hchain (le_of_eq (by ring))
  obtain ⟨r, hrle, hr⟩ := exists_max_term (m := m)
    (g := fun r => R ^ (2 * m - 2 * r) * eta ^ r) hXS
  refine ⟨r, hrle, ?_⟩
  rw [← pow_sub_mul_eq hR hrle]
  refine le_trans ?_ hr
  rw [div_div, div_div]
  have hd2m : (0 : ℝ) ≤ delta ^ (2 * m) := by positivity
  have hden : ((2 : ℝ) ^ (4 * m + 3) * delta ^ (2 * m))
      * ((((2 * m : ℕ) : ℝ) + 1) * (2 : ℝ) ^ ((2 * m + 1) * (2 * m)) * (4 : ℝ) ^ m
        * ((m : ℝ) + 1))
      ≤ (2 : ℝ) ^ (4 * m ^ 2 + 11 * m + 3) * delta ^ (2 * m) := by
    have h := mul_le_mul_of_nonneg_left (final_denominator_le (m := m)) hd2m
    calc ((2 : ℝ) ^ (4 * m + 3) * delta ^ (2 * m))
          * ((((2 * m : ℕ) : ℝ) + 1) * (2 : ℝ) ^ ((2 * m + 1) * (2 * m)) * (4 : ℝ) ^ m
            * ((m : ℝ) + 1))
        = delta ^ (2 * m) * ((2 : ℝ) ^ (4 * m + 3) * (((2 * m : ℕ) : ℝ) + 1)
            * (2 : ℝ) ^ ((2 * m + 1) * (2 * m)) * (4 : ℝ) ^ m * ((m : ℝ) + 1)) := by ring
      _ ≤ delta ^ (2 * m) * (2 : ℝ) ^ (4 * m ^ 2 + 11 * m + 3) := h
      _ = (2 : ℝ) ^ (4 * m ^ 2 + 11 * m + 3) * delta ^ (2 * m) := by ring
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

end Section63

end Improved

end Grassmann.NonExpanding
