import Boolean.KindlerSafra.InvLindeberg
import Boolean.KindlerSafra.InvMollify
import Gaussian.Anticoncentration.CarberyWright.Basic
import Boolean.Cube.Influence

/-!
# Small-ball bound for low-influence low-degree functions on the `p`-biased cube

This is the anticoncentration consequence of the invariance principle (Lemma 3.4 of Yuval Filmus's
note *A simple proof of the Kindler–Safra theorem*, 2022), stated for cube points
`x : Fin n → Bool`:

for `d ≥ 1` and `0 < a ≤ b < 1` there are `C, c > 0` such that for every `p ∈ [a, b]` and every
`g` of cube-Fourier degree `≤ d`, mean `0`, `‖g‖₂ = 1`, and all cube influences `≤ τ`,

  `μ_p {x | |g x - u| ≤ γ} ≤ C (τ^c + γ^{1/d})`.

Proof: expand `g = q(stdBool ∘ x)` with `q` the multilinear polynomial of Fourier coefficients;
sandwich the indicator between a trapezoid and its mollification; transfer to the Gaussian by the
Lindeberg bound of `Boolean.KindlerSafra.InvLindeberg` (error `≲ (k+1)³ √τ d`); apply Gaussian
Carbery–Wright; balance with `k + 1 ≈ τ^{-1/8}`, trapezoid width `w = (k+1)^{-1/2}`.
-/

namespace Boolean.KindlerSafra
section

open Gaussian Invariance.FKMW.CubeGaussian MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-! ### Elementary mean inequalities -/

lemma cubeMeanP_mono {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f g : (Fin n → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : cubeMeanP n p f ≤ cubeMeanP n p g := by
  unfold cubeMeanP
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (h x) (Boolean.cubeWeight_nonneg n p hp0 hp1 x)

lemma cubeMeanP_add_const {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → ℝ) (c : ℝ) :
    cubeMeanP n p (fun x => f x + c) = cubeMeanP n p f + c := by
  unfold cubeMeanP
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Boolean.cubeWeight_sum_eq_one]
  simp

lemma cubeMeanP_le_add {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f g : (Fin n → Bool) → ℝ} {c : ℝ} (h : ∀ x, f x ≤ g x + c) :
    cubeMeanP n p f ≤ cubeMeanP n p g + c := by
  rw [← cubeMeanP_add_const]; exact cubeMeanP_mono hp0 hp1 h

lemma integrable_of_bdd {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ z, |F z| ≤ B) : Integrable F (_root_.gaussianPi n) :=
  Integrable.of_bound hF.aestronglyMeasurable B (Filter.Eventually.of_forall fun z => by
    simpa [Real.norm_eq_abs] using hB z)

lemma gaussianMean_le_add {n : ℕ} {F G : (Fin n → ℝ) → ℝ} (hF : Measurable F)
    (hG : Measurable G) {BF BG : ℝ} (hBF : ∀ z, |F z| ≤ BF) (hBG : ∀ z, |G z| ≤ BG) {c : ℝ}
    (h : ∀ z, F z ≤ G z + c) : Gaussian.gaussianMean n F ≤ Gaussian.gaussianMean n G + c := by
  have hFi := integrable_of_bdd hF hBF
  have hGi := integrable_of_bdd hG hBG
  have hGc : Integrable (fun z => G z + c) (_root_.gaussianPi n) := hGi.add (integrable_const c)
  have := integral_mono hFi hGc h
  change ∫ z, F z ∂_root_.gaussianPi n ≤ ∫ z, G z ∂_root_.gaussianPi n + c
  rw [integral_add hGi (integrable_const c)] at this
  simpa using this

/-! ### Polynomial-level small-ball bound -/

/-- For a unit-norm degree-`≤ d` polynomial `q` with all derivative energies `≤ τ`, the `μ_p` mean
of the mollified trapezoid `bumpψ k u γ w ∘ q` exceeds its Gaussian mean by at most
`(1/6) (k+1)³ I₃ (1/√(p(1-p)) + 3) · (replaceOnK p)^d √τ d`. -/
lemma cubeMeanP_bump_le_gaussianMean_add (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {n : ℕ}
    (q : MultilinearPoly n) (hq : q.hasDegreeAtMost d)
    (hsum : ∑ S : Finset (Fin n), (q.coeff S) ^ 2 = 1)
    (τ : ℝ) (hτ : ∀ k, derivEnergy q k ≤ τ) (k : ℕ) (u γ w : ℝ) (hw : 0 < w) :
    cubeMeanP n p (fun x => bumpψ k u γ w (q.eval (fun i => stdBool p (x i))))
      ≤ Gaussian.gaussianMean n (fun z => bumpψ k u γ w (q.eval z)) +
        (1 / 6 : ℝ) * ((((k : ℝ) + 1) ^ 3 * kernelI3) * ((1 / Real.sqrt (p * (1 - p))) + 3)) *
          ((replaceOnK p) ^ d * Real.sqrt τ * d) := by
  set M : ℝ := ((k : ℝ) + 1) ^ 3 * kernelI3
  have hM : 0 ≤ M := mul_nonneg (by positivity) kernelI3_nonneg
  have h := abs_gaussianMean_sub_cubeMeanP_le p hp0 hp1 d q hq (bumpψ_contDiff k u γ w hw)
    1 _ _ M (abs_bumpψ_le_one k u γ w hw) (abs_deriv_bumpψ_le k u γ w hw)
    (abs_iteratedDeriv_two_bumpψ_le k u γ w hw) (abs_iteratedDeriv_three_bumpψ_le k u γ w hw)
  have hK : 0 ≤ ((replaceOnK p) ^ (2 : ℕ)) ^ d := by positivity
  have hS := sum_sqrt_mul_pow_three_le _ τ hK (derivEnergy q) (derivEnergy_nonneg q) hτ
  have hsqrtK : Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) = (replaceOnK p) ^ d := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sqrt_sq (pow_nonneg (le_trans zero_le_one
      (one_le_replaceOnK p)) d)]
  rw [hsqrtK] at hS
  have hE := sum_derivEnergy_le q d hq
  rw [hsum, mul_one] at hE
  have hKd : 0 ≤ (replaceOnK p) ^ d := pow_nonneg (le_trans zero_le_one (one_le_replaceOnK p)) d
  have hS2 : ∑ k : Fin n, Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * (derivEnergy q k) ^ 3)
      ≤ (replaceOnK p) ^ d * Real.sqrt τ * d :=
    le_trans hS (mul_le_mul_of_nonneg_left hE (mul_nonneg hKd (Real.sqrt_nonneg _)))
  have hc : 0 ≤ (1 / 6 : ℝ) * (M * ((1 / Real.sqrt (p * (1 - p))) + 3)) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hS2 hc
  have h3 := (abs_le.mp (le_trans h h2)).1
  linarith


/-- Polynomial-level small-ball bound with free smoothing parameters `k` (mollifier radius
`1/(k+1)`) and `w` (trapezoid width): for a mean-zero, unit-norm, degree-`≤ d` polynomial `q`
with all derivative energies `≤ τ`, the `μ_p`-probability that `|q - u| ≤ γ` is at most the
Carbery–Wright term `C_CW d (γ + w)^{1/d}`, plus the smoothing error `2/(w(k+1))`, plus the
Lindeberg error of `cubeMeanP_bump_le_gaussianMean_add`. -/
theorem poly_smallBall (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (hd : 0 < d) {n : ℕ}
    (q : MultilinearPoly n) (hq : q.hasDegreeAtMost d)
    (hsum : ∑ S : Finset (Fin n), (q.coeff S) ^ 2 = 1) (hc0 : q.coeff ∅ = 0)
    (τ : ℝ) (hτ : ∀ k, derivEnergy q k ≤ τ) (k : ℕ) (u γ w : ℝ) (hγ : 0 < γ) (hw : 0 < w) :
    cubeMeanP n p (fun x => if |q.eval (fun i => stdBool p (x i)) - u| ≤ γ then 1 else 0)
      ≤ Gaussian.CarberyWright.cwConst * d * (γ + w) ^ (1 / (d : ℝ)) +
        2 * ((1 / w) * (1 / ((k : ℝ) + 1))) +
        (1 / 6 : ℝ) * ((((k : ℝ) + 1) ^ 3 * kernelI3) * ((1 / Real.sqrt (p * (1 - p))) + 3)) *
          ((replaceOnK p) ^ d * Real.sqrt τ * d) := by
  classical
  set ε : ℝ := (1 / w) * (1 / ((k : ℝ) + 1)) with hε
  set F : (Fin n → Bool) → ℝ := fun x => q.eval (fun i => stdBool p (x i)) with hF
  -- cube side: indicator ≤ trapezoid ≤ bump + ε
  have h1 : cubeMeanP n p (fun x => if |F x - u| ≤ γ then 1 else 0)
      ≤ cubeMeanP n p (fun x => bumpψ k u γ w (F x)) + ε := by
    refine cubeMeanP_le_add hp0 hp1 fun x => ?_
    have := ind_le_trap u γ w (F x) hw
    have h2 := (abs_le.mp (abs_bumpψ_sub_trap_le k u γ w hw (F x))).1
    linarith
  have h2 := cubeMeanP_bump_le_gaussianMean_add p hp0 hp1 d q hq hsum τ hτ k u γ w hw
  -- Gaussian side: bump ≤ trapezoid + ε ≤ indicator(γ + w) + ε
  have hqm : Measurable (fun z : Fin n → ℝ => q.eval z) := MultilinearPoly.measurable_eval q
  have hψm : Measurable (fun z => bumpψ k u γ w (q.eval z)) :=
    ((bumpψ_contDiff k u γ w hw).continuous.measurable).comp hqm
  set A : Set (Fin n → ℝ) := {z | |q.eval z - u| ≤ γ + w} with hA
  have hAm : MeasurableSet A :=
    measurableSet_le ((hqm.sub measurable_const).abs) measurable_const
  have h3 : Gaussian.gaussianMean n (fun z => bumpψ k u γ w (q.eval z))
      ≤ Gaussian.gaussianMean n (A.indicator fun _ => (1 : ℝ)) + ε := by
    refine gaussianMean_le_add hψm (measurable_const.indicator hAm)
      (fun z => abs_bumpψ_le_one k u γ w hw (q.eval z)) (BG := 1) (fun z => ?_) fun z => ?_
    · by_cases hz : z ∈ A <;> simp [hz]
    · have h4 := trap_le_ind u γ w (q.eval z) hw
      have h5 := (abs_le.mp (abs_bumpψ_sub_trap_le k u γ w hw (q.eval z))).2
      by_cases hz : z ∈ A
      · simp only [Set.indicator_of_mem hz]
        have : |q.eval z - u| ≤ γ + w := hz
        simp only [this, ite_true] at h4
        linarith
      · simp only [Set.indicator_of_notMem hz]
        have : ¬ |q.eval z - u| ≤ γ + w := hz
        simp only [this, ite_false] at h4
        linarith
  have hind : Gaussian.gaussianMean n (A.indicator fun _ => (1 : ℝ)) = (_root_.gaussianPi n).real A := by
    change ∫ z, A.indicator (fun _ => (1 : ℝ)) z ∂_root_.gaussianPi n = _
    exact integral_indicator_one hAm
  -- Carbery–Wright
  have hvar : Gaussian.gaussianMean n (fun z => (q.eval z) ^ 2) -
      (Gaussian.gaussianMean n (fun z => q.eval z)) ^ 2 = 1 := by
    rw [Slice.gaussianMean_eval_sq_eq_sum_coeff_sq,
      Gaussian.SmallBall.gaussianMean_eval_eq_coeff_empty,
      hsum, hc0]
    ring
  have hCW := Gaussian.CarberyWright.gaussianPi_real_abs_sub_eval_le q d hd hq hvar u (γ + w)
    (by linarith)
  rw [hind] at h3
  have h6 : cubeMeanP n p (fun x => if |F x - u| ≤ γ then 1 else 0) ≤
      (_root_.gaussianPi n).real A + 2 * ε +
        (1 / 6 : ℝ) * ((((k : ℝ) + 1) ^ 3 * kernelI3) * ((1 / Real.sqrt (p * (1 - p))) + 3)) *
          ((replaceOnK p) ^ d * Real.sqrt τ * d) := by linarith
  have hCW' : (_root_.gaussianPi n).real A ≤
      Gaussian.CarberyWright.cwConst * d * (γ + w) ^ (1 / (d : ℝ)) := hCW
  linarith


/-! ### From `g` to its Fourier polynomial -/

/-- The multilinear polynomial whose coefficients are the `p`-biased Fourier coefficients of `g`. -/
def fourierPoly (n : ℕ) (p : ℝ) (g : (Fin n → Bool) → ℝ) : MultilinearPoly n :=
  ⟨fun S => MultilinearPoly.cubeFourierCoeff n p g S⟩

lemma fourierPoly_eval (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (g : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : (fourierPoly n p g).eval (fun i => stdBool p (x i)) = g x := by
  conv_rhs => rw [Boolean.cubeFourierInversion n p hp0 hp1 g x]
  simp [fourierPoly, MultilinearPoly.eval, MultilinearPoly.cubeCharacter, stdBool]

lemma fourierPoly_coeff_empty (n : ℕ) (p : ℝ) (g : (Fin n → Bool) → ℝ) :
    (fourierPoly n p g).coeff ∅ = cubeMeanP n p g := by
  simp [fourierPoly, MultilinearPoly.cubeFourierCoeff, MultilinearPoly.cubeInner,
    MultilinearPoly.cubeCharacter, MultilinearPoly.cubeWeight, cubeMeanP]

lemma derivEnergy_fourierPoly (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin n → Bool) → ℝ) (k : Fin n) :
    derivEnergy (fourierPoly n p g) k =
      (p * (1 - p)) * MultilinearPoly.cubeInfluenceBool n p g k := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  rw [derivEnergy_eq, MultilinearPoly.cubeInfluenceBool, ← mul_assoc, mul_one_div_cancel hpq.ne',
    one_mul]
  rfl

lemma cubeInfluenceBool_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin n → Bool) → ℝ) (k : Fin n) : 0 ≤ MultilinearPoly.cubeInfluenceBool n p g k := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  unfold MultilinearPoly.cubeInfluenceBool
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ => by split_ifs <;> positivity)

lemma pq_le_one {p : ℝ} : p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (p - 1 / 2)]

/-- A degree-`≤ d`, unit-norm, mean-zero `q` has some positive derivative energy, so the
influence bound `τ` is positive. -/
lemma pos_of_derivEnergy_le {n : ℕ} (q : MultilinearPoly n)
    (hsum : ∑ S : Finset (Fin n), (q.coeff S) ^ 2 = 1) (hc0 : q.coeff ∅ = 0)
    (τ : ℝ) (hτ : ∀ k, derivEnergy q k ≤ τ) : 0 < τ := by
  classical
  by_contra hneg
  push Not at hneg
  have hzero : ∀ S : Finset (Fin n), (q.coeff S) ^ 2 = 0 := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · simp [hc0]
    · have hle : (q.coeff S) ^ 2 ≤ derivEnergy q k := by
        rw [derivEnergy_eq]
        have := Finset.single_le_sum (f := fun T : Finset (Fin n) =>
          if k ∈ T then (q.coeff T) ^ 2 else 0) (fun T _ => by split_ifs <;> positivity)
          (Finset.mem_univ S)
        simpa [hk] using this
      exact le_antisymm (by linarith [hτ k]) (sq_nonneg _)
  simp [hzero] at hsum


/-! ### Uniform constants on `p ∈ [a, b]` -/

lemma replaceOnK_le {p m : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : 0 < m) (hpm : m ≤ p * (1 - p)) :
    replaceOnK p ≤ 4 + 2 / m := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hinv : 1 / (p * (1 - p)) ≤ 1 / m := one_div_le_one_div_of_le hm hpm
  have hT : (replaceOnThirdMomentBound p) ^ 2 ≤ 1 / m := by
    unfold replaceOnThirdMomentBound stdBoolThirdMoment
    rw [sq_abs, div_pow, Real.sq_sqrt hpq.le]
    refine le_trans ?_ hinv
    exact div_le_div_of_nonneg_right (by nlinarith) hpq.le
  have hF : replaceOnFourthMomentBound p ≤ 3 + 1 / m := by
    unfold replaceOnFourthMomentBound stdBoolFourthMoment
    refine max_le (by linarith [one_div_pos.mpr hm]) ?_
    have : ((1 - p) ^ 3 + p ^ 3) / (p * (1 - p)) ≤ 1 / (p * (1 - p)) :=
      div_le_div_of_nonneg_right (by nlinarith [mul_pos hp0 hpq]) hpq.le
    linarith
  have h2m : 2 / m = 2 * (1 / m) := by ring
  unfold replaceOnK
  refine max_le (by linarith) ?_
  have hx : 1 ≤ replaceOnFourthMomentBound p + 1 := by
    have : (3 : ℝ) ≤ replaceOnFourthMomentBound p := le_max_left _ _
    linarith
  calc Real.sqrt (replaceOnFourthMomentBound p + 1) ≤ replaceOnFourthMomentBound p + 1 := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
    _ ≤ 4 + 2 / m := by linarith [one_div_pos.mpr hm, show 1 / m = 2 / m - 1 / m by ring]


/-! ### Parameter balancing -/

/-- Parameter choice for `poly_smallBall`: for `0 < τ < 1` there are `k` and `w > 0` (namely
`k = ⌊τ^{-1/8}⌋` and `w = (k+1)^{-1/2}`) making the three error terms at most
`(B0 + 2 + 8 B1) τ^{1/(16d)} + B0 γ^{1/d}`. -/
lemma balance (d : ℕ) (hd : 0 < d) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (γ : ℝ) (hγ : 0 < γ)
    (B0 B1 : ℝ) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) :
    ∃ k : ℕ, ∃ w : ℝ, 0 < w ∧
      B0 * (γ + w) ^ (1 / (d : ℝ)) + 2 * ((1 / w) * (1 / ((k : ℝ) + 1))) +
          B1 * (((k : ℝ) + 1) ^ 3 * Real.sqrt τ)
        ≤ (B0 + 2 + 8 * B1) * τ ^ (1 / (16 * (d : ℝ))) + B0 * γ ^ (1 / (d : ℝ)) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set t : ℝ := τ ^ ((1 : ℝ) / 8) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hτ0 _
  have ht1 : t < 1 := Real.rpow_lt_one hτ0.le hτ1 (by norm_num)
  have hτt : τ = t ^ (8 : ℕ) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]; norm_num
  have hsqτ : Real.sqrt τ = t ^ (4 : ℕ) := by
    rw [hτt, show t ^ (8 : ℕ) = (t ^ (4 : ℕ)) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  set k : ℕ := ⌊1 / t⌋₊ with hk
  set K1 : ℝ := (k : ℝ) + 1 with hK1
  have hK1pos : 0 < K1 := by positivity
  have hK1a : 1 / t < K1 := Nat.lt_floor_add_one _
  have hK1b : K1 ≤ 2 / t := by
    have h1 : (k : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
    have h2 : 1 ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
    have : 2 / t = 1 / t + 1 / t := by ring
    linarith
  have h1K : 1 / K1 < t := by
    rw [div_lt_iff₀ hK1pos]
    rw [div_lt_iff₀ ht0] at hK1a
    linarith
  set w : ℝ := Real.sqrt (1 / K1) with hw
  have hwpos : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hw2 : w ^ 2 = 1 / K1 := Real.sq_sqrt (by positivity)
  have hε : (1 / w) * (1 / K1) = w := by
    rw [← hw2]; field_simp
  have hwle : w ≤ Real.sqrt t := Real.sqrt_le_sqrt h1K.le
  set T : ℝ := t ^ (1 / (2 * (d : ℝ))) with hT
  have hTτ : τ ^ (1 / (16 * (d : ℝ))) = T := by
    rw [hτt, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    congr 1; push_cast; field_simp; ring
  have hsqrtT : Real.sqrt t ≤ T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have htsqrt : t ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    have := Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    simpa using this
  have hsub : (γ + w) ^ (1 / (d : ℝ)) ≤ γ ^ (1 / (d : ℝ)) + w ^ (1 / (d : ℝ)) :=
    Real.rpow_add_le_add_rpow hγ.le hwpos.le (by positivity)
      (by rw [div_le_one (by positivity)]; exact hdR)
  have hwT : w ^ (1 / (d : ℝ)) ≤ T := by
    calc w ^ (1 / (d : ℝ)) ≤ (Real.sqrt t) ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow hwpos.le hwle (by positivity)
      _ = T := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le, hT]; congr 1; field_simp
  have hcube : K1 ^ 3 * Real.sqrt τ ≤ 8 * t := by
    rw [hsqτ]
    have h3 : K1 ^ 3 ≤ (2 / t) ^ 3 := pow_le_pow_left₀ hK1pos.le hK1b 3
    calc K1 ^ 3 * t ^ (4 : ℕ) ≤ (2 / t) ^ 3 * t ^ (4 : ℕ) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 8 * t := by field_simp; ring
  refine ⟨k, w, hwpos, ?_⟩
  rw [hTτ, hε]
  have e1 : B0 * (γ + w) ^ (1 / (d : ℝ)) ≤ B0 * γ ^ (1 / (d : ℝ)) + B0 * T := by
    have := mul_le_mul_of_nonneg_left (le_trans hsub (add_le_add (le_refl _) hwT)) hB0
    linarith
  have e2 : B1 * (K1 ^ 3 * Real.sqrt τ) ≤ 8 * B1 * T := by
    have := mul_le_mul_of_nonneg_left (le_trans hcube
      (mul_le_mul_of_nonneg_left (le_trans htsqrt hsqrtT) (by norm_num))) hB1
    linarith
  have e3 : w ≤ T := le_trans hwle hsqrtT
  nlinarith


/-! ### Main theorem -/

/-- The Lindeberg error term is bounded uniformly on `p ∈ [a, b]` (through `m ≤ p(1-p)`). -/
lemma lindebergErr_le {p m : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : 0 < m) (hpm : m ≤ p * (1 - p))
    (d : ℕ) (K1 τ : ℝ) (hK1 : 0 ≤ K1) :
    (1 / 6 : ℝ) * ((K1 ^ 3 * kernelI3) * ((1 / Real.sqrt (p * (1 - p))) + 3)) *
        ((replaceOnK p) ^ d * Real.sqrt τ * d)
      ≤ ((1 / 6 : ℝ) * kernelI3 * ((1 / Real.sqrt m) + 3) * (4 + 2 / m) ^ d * d) *
          (K1 ^ 3 * Real.sqrt τ) := by
  have hA : 0 ≤ (1 / 6 : ℝ) * kernelI3 := mul_nonneg (by norm_num) kernelI3_nonneg
  have hX : 1 / Real.sqrt (p * (1 - p)) ≤ 1 / Real.sqrt m :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hm) (Real.sqrt_le_sqrt hpm)
  have hKp : 0 ≤ (replaceOnK p) ^ d := pow_nonneg (le_trans zero_le_one (one_le_replaceOnK p)) d
  have hK : (replaceOnK p) ^ d ≤ (4 + 2 / m) ^ d :=
    pow_le_pow_left₀ (le_trans zero_le_one (one_le_replaceOnK p)) (replaceOnK_le hp0 hp1 hm hpm) d
  have hXm : 0 ≤ 1 / Real.sqrt m + 3 := by positivity
  have hmain : (1 / 6 : ℝ) * kernelI3 * ((1 / Real.sqrt (p * (1 - p))) + 3) * (replaceOnK p) ^ d * d
      ≤ (1 / 6 : ℝ) * kernelI3 * ((1 / Real.sqrt m) + 3) * (4 + 2 / m) ^ d * d :=
    mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hA) hK hKp
      (mul_nonneg hA hXm)) (Nat.cast_nonneg d)
  have hR : 0 ≤ K1 ^ 3 * Real.sqrt τ := mul_nonneg (pow_nonneg hK1 3) (Real.sqrt_nonneg τ)
  calc _ = ((1 / 6 : ℝ) * kernelI3 * ((1 / Real.sqrt (p * (1 - p))) + 3) * (replaceOnK p) ^ d * d)
        * (K1 ^ 3 * Real.sqrt τ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmain hR

/-- **Small-ball bound for low-influence low-degree functions on the `p`-biased cube**
(anticoncentration form of the invariance principle, Lemma 3.4 of the Kindler–Safra note): there
are `C, c > 0` such that for every `p ∈ [a, b]` and every `g` of degree `≤ d`, mean `0`,
`‖g‖₂ = 1` and all influences `≤ τ`, `μ_p {|g - u| ≤ γ} ≤ C (τ^c + γ^{1/d})` for all `u` and
`γ > 0`.

Constants `C, c` depend only on `d, a, b`; here `c = 1/(16 d)`. -/
theorem smallBall_lowInfluence (d : ℕ) (hd : 1 ≤ d) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ p : ℝ, a ≤ p → p ≤ b → ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ),
        (∀ S : Finset (Fin n), d < S.card → MultilinearPoly.cubeFourierCoeff n p g S = 0) →
        cubeMeanP n p g = 0 → cubeL2Sq n p g = 1 →
        ∀ τ : ℝ, (∀ i, MultilinearPoly.cubeInfluenceBool n p g i ≤ τ) →
        ∀ u γ : ℝ, 0 < γ →
          cubeMeanP n p (fun x => if |g x - u| ≤ γ then 1 else 0)
            ≤ C * (τ ^ c + γ ^ (1 / (d : ℝ))) := by
  classical
  have hd0 : 0 < d := hd
  set m : ℝ := a * (1 - b) with hmdef
  have hm : 0 < m := mul_pos ha (by linarith)
  set B0 : ℝ := Gaussian.CarberyWright.cwConst * d with hB0def
  set B1 : ℝ := (1 / 6 : ℝ) * kernelI3 * ((1 / Real.sqrt m) + 3) * (4 + 2 / m) ^ d * d
    with hB1def
  have hB0 : 0 ≤ B0 := mul_nonneg Gaussian.CarberyWright.cwConst_nonneg (Nat.cast_nonneg d)
  have hB1 : 0 ≤ B1 := by
    have := kernelI3_nonneg
    positivity
  refine ⟨B0 + 2 + 8 * B1 + 1, 1 / (16 * (d : ℝ)), by linarith, by positivity, ?_⟩
  intro p hap hpb n g hdeg hmean hL2 τ hinf u γ hγ
  have hp0 : 0 < p := lt_of_lt_of_le ha hap
  have hp1 : p < 1 := lt_of_le_of_lt hpb hb
  have hpm : m ≤ p * (1 - p) := mul_le_mul hap (by linarith) (by linarith) hp0.le
  set q := fourierPoly n p g with hqdef
  have hq : q.hasDegreeAtMost d := fun S hS => hdeg S hS
  have hsum : ∑ S : Finset (Fin n), (q.coeff S) ^ 2 = 1 := by
    rw [← hL2, Boolean.cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp0 hp1 g]; rfl
  have hc0 : q.coeff ∅ = 0 := by rw [fourierPoly_coeff_empty, hmean]
  have hτq : ∀ k, derivEnergy q k ≤ τ := by
    intro k
    rw [derivEnergy_fourierPoly n hp0 hp1 g k]
    have hI := cubeInfluenceBool_nonneg n hp0 hp1 g k
    have := mul_le_mul_of_nonneg_right (pq_le_one (p := p)) hI
    linarith [hinf k]
  have hτpos : 0 < τ := pos_of_derivEnergy_le q hsum hc0 τ hτq
  have hLHS : (fun x => if |g x - u| ≤ γ then (1 : ℝ) else 0) =
      fun x => if |q.eval (fun i => stdBool p (x i)) - u| ≤ γ then 1 else 0 := by
    funext x; rw [fourierPoly_eval n hp0 hp1 g x]
  rw [hLHS]
  have hτc : 0 ≤ τ ^ (1 / (16 * (d : ℝ))) := Real.rpow_nonneg hτpos.le _
  have hγc : 0 ≤ γ ^ (1 / (d : ℝ)) := Real.rpow_nonneg hγ.le _
  rcases le_or_gt 1 τ with hτ1 | hτ1
  · -- trivial regime
    have hle1 : cubeMeanP n p
        (fun x => if |q.eval (fun i => stdBool p (x i)) - u| ≤ γ then (1 : ℝ) else 0) ≤ 1 := by
      refine le_trans (cubeMeanP_mono (g := fun _ => (1 : ℝ)) hp0 hp1 fun x => ?_)
        (le_of_eq (Boolean.cubeMeanP_const_one n p))
      split_ifs <;> norm_num
    have h1c : 1 ≤ τ ^ (1 / (16 * (d : ℝ))) := Real.one_le_rpow hτ1 (by positivity)
    nlinarith
  · obtain ⟨k, w, hw, hbal⟩ := balance d hd0 τ hτpos hτ1 γ hγ B0 B1 hB0 hB1
    have hpoly := poly_smallBall p hp0 hp1 d hd0 q hq hsum hc0 τ hτq k u γ w hγ hw
    have herr := lindebergErr_le hp0 hp1 hm hpm d ((k : ℝ) + 1) τ (by positivity)
    rw [← hB1def] at herr
    nlinarith

end

end
end Boolean.KindlerSafra
