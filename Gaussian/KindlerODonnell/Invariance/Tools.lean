import Boolean.KindlerSafra.InvLindeberg
import Invariance.FKMW.SimilarSlices.Cube.MeanHalf
import Invariance.FKMW.Applications.Bourgain.GaussianTail
import Gaussian.Linear.MultilinearParseval
import ForMathlib.Analysis.SmoothTransitionDerivBounds

/-!
# Kindler–O'Donnell §3.2: tools for the invariance step of Theorem 3.2

The proof of Theorem 3.2 in Kindler–O'Donnell, *Gaussian noise sensitivity and Fourier tails*,
cites the invariance principle of Mossel–O'Donnell–Oleszkiewicz (MOO) [19, Thm 3.19] twice: (27)
(absolute-value functional, rate `τ^{1/4}`) and (28) (Lévy distance). Neither is needed at
that strength: both uses only compare *fixed-shape* smooth functionals, for which the
third-order Lindeberg bound (`Boolean.KindlerSafra.abs_gaussianMean_sub_cubeMeanP_le`) gives the
better rate `B^d √τ`.

* `smooth_invariance_half`: the Lindeberg bound at `p = ½`, restated on `Boolean.Cube.avg` with
  the `Boolean.Cube.sgn` encoding, error `M · K^d · √τ · d` (`K = replaceOnK ½`,
  `M = ‖ψ'''‖_∞`).
* `phi t = t² - 3 + 4/(1 + t²) = (t² - 1)²/(1 + t²)`: a smooth surrogate for
  `ξ(t) = (t - sgn t)²` with `ξ ≤ phi ≤ 2 (t ∓ 1)²` (`sub_sgn_sq_le_phi`,
  `phi_le_two_mul_sq_of_pm`). Its non-polynomial part `rr t = 1/(1 + t²)` is bounded with bounded
  derivatives, and the `t²` part has identical cube and Gaussian means (Parseval), so no unbounded
  test function and no smoothing parameter is needed: the kink of `ξ` at `0` never has to be
  resolved.
* `ramp t = smoothTransition (3t - 1)`: `1_{t ≥ 2/3} ≤ ramp ≤ 1_{t ≥ 1/3}` (fixed shift).
* `gaussian_tail_lower'`: `W^{>k}[h] ≤ 𝔼(h - Q)²` for `deg Q ≤ k`, a restatement of
  `Invariance.FKMW.Applications.gaussian_tail_lower` with its own proof in this file, stated with
  `Gaussian.Hermite.highDegreeCoeffMass`.
-/

open scoped BigOperators
open Finset MeasureTheory

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube
namespace InvTools
open Boolean

/-! ### The rational surrogate `phi` -/

/-- `rr t = 1 / (1 + t²)`. -/
def rr (t : ℝ) : ℝ := (1 + t ^ 2)⁻¹

lemma one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

/-- The derivative `rr' t = -2t / (1 + t²)²` (`hasDerivAt_rr`). -/
def rr1 (t : ℝ) : ℝ := -(2 * t) / (1 + t ^ 2) ^ 2
/-- The second derivative `rr'' t = (6t² - 2) / (1 + t²)³` (`hasDerivAt_rr1`). -/
def rr2 (t : ℝ) : ℝ := (6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3
/-- The third derivative `rr''' t = (24t - 24t³) / (1 + t²)⁴` (`hasDerivAt_rr2`). -/
def rr3 (t : ℝ) : ℝ := (24 * t - 24 * t ^ 3) / (1 + t ^ 2) ^ 4

lemma hasDerivAt_rr (t : ℝ) : HasDerivAt rr (rr1 t) t := by
  have h := ((hasDerivAt_id t).pow 2).const_add 1
  have h2 := h.inv (one_add_sq_pos t).ne'
  convert h2 using 1
  · funext x; simp [rr]
  · simp [rr1]

lemma hasDerivAt_rr1 (t : ℝ) : HasDerivAt rr1 (rr2 t) t := by
  have hp := (one_add_sq_pos t).ne'
  have h := (((hasDerivAt_id t).const_mul 2).neg).div
    (((hasDerivAt_id t).pow 2).const_add 1 |>.pow 2) (pow_ne_zero 2 hp)
  convert h using 1
  · funext x; simp [rr1]
  · simp [rr2]; field_simp; ring

lemma hasDerivAt_rr2 (t : ℝ) : HasDerivAt rr2 (rr3 t) t := by
  have hp := (one_add_sq_pos t).ne'
  have h := ((((hasDerivAt_id t).pow 2).const_mul 6).sub_const 2).div
    (((hasDerivAt_id t).pow 2).const_add 1 |>.pow 3) (pow_ne_zero 3 hp)
  convert h using 1
  · funext x; simp [rr2]
  · simp [rr3]; field_simp; ring

lemma deriv_rr : deriv rr = rr1 := funext fun t => (hasDerivAt_rr t).deriv

lemma iteratedDeriv_two_rr : iteratedDeriv 2 rr = rr2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_rr]
  exact funext fun t => (hasDerivAt_rr1 t).deriv

lemma iteratedDeriv_three_rr : iteratedDeriv 3 rr = rr3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_rr]
  exact funext fun t => (hasDerivAt_rr2 t).deriv

lemma contDiff_rr : ContDiff ℝ 3 rr :=
  (contDiff_const.add (contDiff_id.pow 2)).inv fun t => (one_add_sq_pos t).ne'

lemma abs_rr_le (t : ℝ) : |rr t| ≤ 1 := by
  unfold rr
  rw [abs_of_pos (inv_pos.2 (one_add_sq_pos t))]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])

lemma abs_deriv_rr_le (t : ℝ) : |deriv rr t| ≤ 2 := by
  rw [deriv_rr]
  unfold rr1
  have hp := one_add_sq_pos t
  have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]
  have h1 : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hq : (1 + t ^ 2) ≤ (1 + t ^ 2) ^ 2 := by nlinarith
  rw [abs_div, abs_of_pos (pow_pos hp 2), div_le_iff₀ (pow_pos hp 2), abs_neg, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith

lemma abs_iteratedDeriv_two_rr_le (t : ℝ) : |iteratedDeriv 2 rr t| ≤ 8 := by
  rw [iteratedDeriv_two_rr]
  unfold rr2
  have hp := one_add_sq_pos t
  have h1 : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hq : (1 + t ^ 2) ≤ (1 + t ^ 2) ^ 3 := by
    calc (1 + t ^ 2) = (1 + t ^ 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)
  rw [abs_div, abs_of_pos (pow_pos hp 3), div_le_iff₀ (pow_pos hp 3), abs_le]
  constructor <;> nlinarith [sq_nonneg t]

lemma abs_iteratedDeriv_three_rr_le (t : ℝ) : |iteratedDeriv 3 rr t| ≤ 48 := by
  rw [iteratedDeriv_three_rr]
  unfold rr3
  have hp := one_add_sq_pos t
  have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]
  have ht2 : |1 - t ^ 2| ≤ 1 + t ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  have h1 : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hq : (1 + t ^ 2) ^ 2 ≤ (1 + t ^ 2) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have hm := mul_le_mul ht ht2 (abs_nonneg _) hp.le
  have hnum : |24 * t - 24 * t ^ 3| ≤ 24 * (1 + t ^ 2) ^ 2 := by
    have : 24 * t - 24 * t ^ 3 = 24 * (t * (1 - t ^ 2)) := by ring
    rw [this, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    nlinarith
  rw [abs_div, abs_of_pos (pow_pos hp 4), div_le_iff₀ (pow_pos hp 4)]
  nlinarith

/-- The smooth surrogate `phi t = t² - 3 + 4/(1+t²) = (t² - 1)²/(1 + t²)` for
`ξ(t) = (t - sgn t)²`. -/
def phi (t : ℝ) : ℝ := t ^ 2 - 3 + 4 * rr t

lemma phi_eq (t : ℝ) : phi t = (t - 1) ^ 2 * (t + 1) ^ 2 / (1 + t ^ 2) := by
  have hp := (one_add_sq_pos t).ne'
  unfold phi rr
  field_simp
  ring

/-- `phi t ≤ 2 (t - 1)²`. -/
lemma phi_le_two_mul_sq_sub_one (t : ℝ) : phi t ≤ 2 * (t - 1) ^ 2 := by
  rw [phi_eq, div_le_iff₀ (one_add_sq_pos t)]
  have : (t + 1) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (t - 1)]
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (t - 1))]

/-- `phi t ≤ 2 (t + 1)²`. -/
lemma phi_le_two_mul_sq_add_one (t : ℝ) : phi t ≤ 2 * (t + 1) ^ 2 := by
  rw [phi_eq, div_le_iff₀ (one_add_sq_pos t)]
  have : (t - 1) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (t + 1)]
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (t + 1))]

/-- For `b = ±1`, `phi t ≤ 2 (b - t)²`. -/
lemma phi_le_two_mul_sq_of_pm {b : ℝ} (hb : b = 1 ∨ b = -1) (t : ℝ) :
    phi t ≤ 2 * (b - t) ^ 2 := by
  rcases hb with rfl | rfl
  · have := phi_le_two_mul_sq_sub_one t; nlinarith
  · have := phi_le_two_mul_sq_add_one t; nlinarith

/-- `ξ(t) = (sgn t - t)² ≤ phi t`. -/
lemma sub_sgn_sq_le_phi (t : ℝ) : ((if 0 ≤ t then (1 : ℝ) else -1) - t) ^ 2 ≤ phi t := by
  rw [phi_eq, le_div_iff₀ (one_add_sq_pos t)]
  split_ifs with h
  · have : 1 + t ^ 2 ≤ (t + 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (t - 1))]
  · have : 1 + t ^ 2 ≤ (t - 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (t + 1))]

/-! ### The fixed-shift ramp -/

/-- `ramp t = smoothTransition (3t - 1)`: `0` for `t ≤ 1/3`, `1` for `t ≥ 2/3`. -/
def ramp (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)

lemma contDiff_ramp : ContDiff ℝ 3 ramp :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma ramp_nonneg (t : ℝ) : 0 ≤ ramp t := Real.smoothTransition.nonneg _

lemma ramp_le_one (t : ℝ) : ramp t ≤ 1 := Real.smoothTransition.le_one _

lemma abs_ramp_le (t : ℝ) : |ramp t| ≤ 1 := by
  rw [abs_of_nonneg (ramp_nonneg t)]; exact ramp_le_one t

lemma ramp_eq_zero {t : ℝ} (ht : t ≤ 1 / 3) : ramp t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma ramp_eq_one {t : ℝ} (ht : 2 / 3 ≤ t) : ramp t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `1_{t ≥ 2/3} ≤ ramp t`. -/
lemma ind_le_ramp (t : ℝ) : (if 2 / 3 ≤ t then (1 : ℝ) else 0) ≤ ramp t := by
  split_ifs with h
  · rw [ramp_eq_one h]
  · exact ramp_nonneg t

/-- `ramp t ≤ 1_{t ≥ 1/3}`. -/
lemma ramp_le_ind (t : ℝ) : ramp t ≤ (if 1 / 3 ≤ t then (1 : ℝ) else 0) := by
  split_ifs with h
  · exact ramp_le_one t
  · rw [ramp_eq_zero (by linarith)]

/-- A `C³` function that is constant on `(-∞, a)` and on `(b, ∞)` has bounded derivatives of
orders `1, 2, 3`. -/
lemma exists_abs_iteratedDeriv_le_of_eqOn {F : ℝ → ℝ} (hF : ContDiff ℝ 3 F) {a b c₁ c₂ : ℝ}
    (h₁ : Set.EqOn F (fun _ => c₁) (Set.Iio a)) (h₂ : Set.EqOn F (fun _ => c₂) (Set.Ioi b))
    (r : ℕ) (hr : 1 ≤ r) (hr3 : r ≤ 3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv r F x| ≤ M := by
  have hcont : Continuous (iteratedDeriv r F) :=
    hF.continuous_iteratedDeriv r (by exact_mod_cast hr3)
  rcases (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hcont.continuousOn with
    ⟨C, hC⟩
  refine ⟨max C 0, le_max_right C 0, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc a b
  · exact (by simpa [Real.norm_eq_abs] using hC x hx : |iteratedDeriv r F x| ≤ C).trans
      (le_max_left C 0)
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨s, rfl⟩
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [Set.EqOn.iteratedDeriv_of_isOpen h₁ isOpen_Iio (s + 1) hx, iteratedDeriv_const]
      simp
    · rw [Set.EqOn.iteratedDeriv_of_isOpen h₂ isOpen_Ioi (s + 1) hx, iteratedDeriv_const]
      simp

lemma exists_ramp_bounds : ∃ M : ℝ, 0 ≤ M ∧ (∀ t, |deriv ramp t| ≤ M) ∧
    (∀ t, |iteratedDeriv 2 ramp t| ≤ M) ∧ (∀ t, |iteratedDeriv 3 ramp t| ≤ M) := by
  have h₁ : Set.EqOn ramp (fun _ => (0 : ℝ)) (Set.Iio (1 / 3)) :=
    fun t ht => ramp_eq_zero (le_of_lt ht)
  have h₂ : Set.EqOn ramp (fun _ => (1 : ℝ)) (Set.Ioi (2 / 3)) :=
    fun t ht => ramp_eq_one (le_of_lt ht)
  obtain ⟨M1, hM1, hb1⟩ := exists_abs_iteratedDeriv_le_of_eqOn contDiff_ramp h₁ h₂ 1 le_rfl
    (by norm_num)
  obtain ⟨M2, hM2, hb2⟩ := exists_abs_iteratedDeriv_le_of_eqOn contDiff_ramp h₁ h₂ 2
    (by norm_num) (by norm_num)
  obtain ⟨M3, hM3, hb3⟩ := exists_abs_iteratedDeriv_le_of_eqOn contDiff_ramp h₁ h₂ 3
    (by norm_num) le_rfl
  refine ⟨max M1 (max M2 M3), by positivity, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have := hb1 t; rw [iteratedDeriv_one] at this
    exact this.trans (le_max_left _ _)
  · exact (hb2 t).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hb3 t).trans ((le_max_right _ _).trans (le_max_right _ _))

/-! ### Lindeberg at `p = ½` in the `Boolean.Cube.sgn` encoding -/

open Gaussian Invariance.FKMW.CubeGaussian in
lemma stdBool_half_not (b : Bool) : stdBool (1 / 2 : ℝ) (!b) = Cube.sgn b := by
  have hs : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  cases b <;> (unfold stdBool; rw [hs]; norm_num)

open Boolean Invariance.FKMW.CubeGaussian Boolean in
lemma cubeMeanP_half_stdBool_eq {n : ℕ} (F : (Fin n → ℝ) → ℝ) :
    cubeMeanP n (1 / 2 : ℝ) (fun x => F (fun i => stdBool (1 / 2 : ℝ) (x i))) =
      Cube.avg (fun x : Cube.Ω (Fin n) => F (fun i => Cube.sgn (x i))) := by
  rw [Invariance.FKMW.SimilarSlices.cubeMeanP_half_eq_Cube_avg]
  unfold Cube.avg
  congr 1
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x i => !x i, invFun := fun x i => !x i
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  congr 1
  funext i
  show stdBool (1 / 2 : ℝ) (x i) = Cube.sgn (!x i)
  rw [← stdBool_half_not (!x i), Bool.not_not]

/-- **Lindeberg at `p = ½`.**  For a multilinear `q` of degree `≤ d` with `∑ coeff² ≤ 1` and all
derivative energies (influences) `≤ τ`, and a `C³` test function `ψ` with `|ψ'''| ≤ M` (and
`ψ, ψ', ψ''` bounded),
`|𝔼_X ψ(q(X)) - 𝔼_x ψ(q(x))| ≤ M · K^d · √τ · d`, `K = replaceOnK ½`. -/
theorem smooth_invariance_half {n d : ℕ} (q : MultilinearPoly n) (hq : q.hasDegreeAtMost d)
    (hc : ∑ S, q.coeff S ^ 2 ≤ 1) (τ : ℝ) (hτ : ∀ i, Boolean.KindlerSafra.derivEnergy q i ≤ τ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (A0 A1 A2 M : ℝ)
    (hψ0 : ∀ t, |ψ t| ≤ A0) (hψ1 : ∀ t, |deriv ψ t| ≤ A1)
    (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ A2) (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ M) :
    |∫ X, ψ (q.eval X) ∂_root_.gaussianPi n -
        Cube.avg (fun x : Cube.Ω (Fin n) => ψ (q.eval (fun i => Cube.sgn (x i))))| ≤
      M * (Invariance.FKMW.CubeGaussian.replaceOnK (1 / 2 : ℝ) ^ d * (Real.sqrt τ * d)) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hψ3 0)
  have h := Boolean.KindlerSafra.abs_gaussianMean_sub_cubeMeanP_le (1 / 2 : ℝ) (by norm_num)
    (by norm_num) d q hq hψ A0 A1 A2 M hψ0 hψ1 hψ2 hψ3
  rw [cubeMeanP_half_stdBool_eq (fun z => ψ (q.eval z))] at h
  have hs : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hs] at h
  set K := Invariance.FKMW.CubeGaussian.replaceOnK (1 / 2 : ℝ)
  have hK : 0 ≤ K := le_trans zero_le_one (Invariance.FKMW.CubeGaussian.one_le_replaceOnK _)
  have hsum := Boolean.KindlerSafra.sum_sqrt_mul_pow_three_le ((K ^ 2) ^ d) τ (by positivity)
    (Boolean.KindlerSafra.derivEnergy q) (Boolean.KindlerSafra.derivEnergy_nonneg q) hτ
  have hE := Boolean.KindlerSafra.sum_derivEnergy_le q d hq
  have hsqA : Real.sqrt ((K ^ 2) ^ d) = K ^ d := by
    rw [← pow_mul, mul_comm, pow_mul]; exact Real.sqrt_sq (by positivity)
  rw [hsqA] at hsum
  have hE' : ∑ k : Fin n, Boolean.KindlerSafra.derivEnergy q k ≤ d := by
    calc _ ≤ (d : ℝ) * ∑ S : Finset (Fin n), (q.coeff S) ^ 2 := hE
      _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = d := mul_one _
  have hsum' : ∑ k : Fin n, Real.sqrt ((K ^ 2) ^ d * Boolean.KindlerSafra.derivEnergy q k ^ 3) ≤
      K ^ d * (Real.sqrt τ * d) := by
    refine hsum.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE' (Real.sqrt_nonneg _))
      (by positivity)
  have hS0 : 0 ≤ ∑ k : Fin n, Real.sqrt ((K ^ 2) ^ d * Boolean.KindlerSafra.derivEnergy q k ^ 3) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hconst : (1 / 6 : ℝ) * (M * (1 / (1 / 2) + 3)) ≤ M := by nlinarith
  calc _ ≤ _ := h
    _ ≤ M * ∑ k : Fin n, Real.sqrt ((K ^ 2) ^ d * Boolean.KindlerSafra.derivEnergy q k ^ 3) :=
        mul_le_mul_of_nonneg_right hconst hS0
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum' hM

/-! ### Gaussian side: `W^{>k}[h] ≤ 𝔼(h - Q)²` (restating `gaussian_tail_lower`) -/

open Gaussian in
lemma hermiteCoeff_setIndex' {n : ℕ} (g : (Fin n → ℝ) → ℝ) (S : Finset (Fin n)) :
    hermiteCoeff g (setIndex (n := n) S) = ∫ z, g z * ∏ i ∈ S, z i ∂(_root_.gaussianPi n) := by
  classical
  unfold hermiteCoeff
  have hden : (∏ i : Fin n, Real.sqrt (((setIndex (n := n) S) i).factorial : ℝ)) = 1 := by
    refine Finset.prod_eq_one ?_
    intro i _
    by_cases hi : i ∈ S <;> simp [setIndex, hi]
  rw [hden, div_one]
  simp [hermiteMulti_setIndex]

open Gaussian in
lemma integrable_g_mul_monomial' {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hgm : Measurable g)
    (hg1 : ∀ x, g x = 1 ∨ g x = -1) (S : Finset (Fin n)) :
    Integrable (fun z => g z * ∏ i ∈ S, z i) (_root_.gaussianPi n) := by
  refine (Gaussian.Multilinear.integrable_monomial (n := n) S).bdd_mul (c := 1)
    hgm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun x => by rcases hg1 x with h | h <;> simp [h])

lemma eval_mul_g_eq_sum {n : ℕ} (Q : MultilinearPoly n) (g : (Fin n → ℝ) → ℝ) :
    (fun z => Q.eval z * g z) =
      fun z => ∑ S : Finset (Fin n), Q.coeff S * (g z * ∏ i ∈ S, z i) := by
  funext z
  unfold MultilinearPoly.eval
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro S _
  ring

lemma integral_eval_mul_g' {n : ℕ} (Q : MultilinearPoly n) (g : (Fin n → ℝ) → ℝ)
    (hgm : Measurable g) (hg1 : ∀ x, g x = 1 ∨ g x = -1) :
    ∫ z, Q.eval z * g z ∂(_root_.gaussianPi n) =
      ∑ S : Finset (Fin n), Q.coeff S * ∫ z, g z * ∏ i ∈ S, z i ∂(_root_.gaussianPi n) := by
  rw [eval_mul_g_eq_sum, integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro S _
    rw [integral_const_mul]
  · intro S _
    exact (integrable_g_mul_monomial' g hgm hg1 S).const_mul _

lemma integrable_eval_mul_g' {n : ℕ} (Q : MultilinearPoly n) (g : (Fin n → ℝ) → ℝ)
    (hgm : Measurable g) (hg1 : ∀ x, g x = 1 ∨ g x = -1) :
    Integrable (fun z => Q.eval z * g z) (_root_.gaussianPi n) := by
  rw [eval_mul_g_eq_sum]
  exact integrable_finsetSum _ fun S _ => (integrable_g_mul_monomial' g hgm hg1 S).const_mul _

open Gaussian in
/-- `‖Q - g‖² ≥ W^{>k}[g]` for `deg Q ≤ k`, `g = ±1` (a restatement of
`Invariance.FKMW.Applications.gaussian_tail_lower`, with `highDegreeCoeffMass`). -/
theorem gaussian_tail_lower' {n k : ℕ} (Q : MultilinearPoly n) (hQ : Q.hasDegreeAtMost k)
    (g : (Fin n → ℝ) → ℝ) (hgm : Measurable g) (hg1 : ∀ x, g x = 1 ∨ g x = -1) :
    Hermite.highDegreeCoeffMass (n := n) k g ≤ ∫ z, (g z - Q.eval z) ^ 2 ∂(_root_.gaussianPi n) := by
  classical
  rw [← Invariance.FKMW.Applications.one_sub_low_sum_eq_highDegreeCoeffMass k g hgm hg1]
  set b : Finset (Fin n) → ℝ := fun S => ∫ z, g z * ∏ i ∈ S, z i ∂(_root_.gaussianPi n) with hb
  have hg2 : ∀ z, g z ^ 2 = 1 := fun z => by rcases hg1 z with h | h <;> simp [h]
  have hQQ : Integrable (fun z => Q.eval z * Q.eval z) (_root_.gaussianPi n) :=
    Gaussian.Multilinear.integrable_eval_mul_eval Q Q
  have hQg := integrable_eval_mul_g' Q g hgm hg1
  have hmain : ∫ z, (g z - Q.eval z) ^ 2 ∂(_root_.gaussianPi n) =
      (∑ S : Finset (Fin n), Q.coeff S * Q.coeff S) -
        2 * ∑ S : Finset (Fin n), Q.coeff S * b S + 1 := by
    have hpt : (fun z => (g z - Q.eval z) ^ 2) =
        fun z => (Q.eval z * Q.eval z - 2 * (Q.eval z * g z)) + 1 := by
      funext z; have := hg2 z; nlinarith
    have h12 : Integrable (fun z => Q.eval z * Q.eval z - 2 * (Q.eval z * g z))
        (_root_.gaussianPi n) := hQQ.sub (hQg.const_mul 2)
    have hsq := Gaussian.Multilinear.gaussianMean_eval_sq (n := n) Q
    unfold Gaussian.gaussianMean _root_.gaussianMean at hsq
    rw [hpt, integral_add h12 (integrable_const _), integral_sub hQQ (hQg.const_mul 2),
      integral_const_mul, integral_eval_mul_g' Q g hgm hg1, hsq]
    simp [hb]
  rw [hmain]
  have hterm : ∀ S : Finset (Fin n),
      -(if S.card ≤ k then b S ^ 2 else 0) ≤ Q.coeff S * Q.coeff S - 2 * (Q.coeff S * b S) := by
    intro S
    by_cases hS : S.card ≤ k
    · simp only [hS, ite_true]; nlinarith [sq_nonneg (Q.coeff S - b S)]
    · have : Q.coeff S = 0 := hQ S (not_le.mp hS)
      simp [hS, this]
  have hsum : -(∑ S : Finset (Fin n), (if S.card ≤ k then b S ^ 2 else 0)) ≤
      (∑ S : Finset (Fin n), Q.coeff S * Q.coeff S) -
        2 * ∑ S : Finset (Fin n), Q.coeff S * b S := by
    have := Finset.sum_le_sum (fun S (_ : S ∈ (Finset.univ : Finset (Finset (Fin n)))) => hterm S)
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    linarith
  have hlow : ∑ S : Finset (Fin n), (if S.card ≤ k then b S ^ 2 else 0) ≤
      ∑ α ∈ Hermite.lowDegreeMultiIndexFinset n k, hermiteCoeff g α ^ 2 := by
    rw [← Finset.sum_filter]
    have himg : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ k),
        b S ^ 2 =
        ∑ α ∈ ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ k)).image
            (setIndex (n := n)), hermiteCoeff g α ^ 2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl ?_
        intro S _
        rw [hermiteCoeff_setIndex']
      · intro S _ T _ h
        exact Gaussian.Multilinear.setIndex_inj.1 h
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro α hα
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hα
    apply Hermite.mem_lowDegreeMultiIndexFinset_of_multiDegree_le
    have : multiDegree (n := n) (setIndex (n := n) S) = S.card := by
      simp [multiDegree, setIndex]
    rw [this]
    exact (Finset.mem_filter.1 hS).2
  linarith

end InvTools
end Cube
end Gaussian.KindlerODonnell
