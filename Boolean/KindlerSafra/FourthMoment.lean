import Boolean.KindlerSafra.Transfer
import Boolean.PBiased.CubeTensorization

/-!
# Degree-`d` fourth-moment bound for the `p`-biased cube

For `f` of Fourier degree at most `d` under `μ_p`, `E f⁴ ≤ K(p,d) (E f²)²` with
`K(p,d) = ρ⁻⁴ᵈ` and `ρ = √(p(1-p))/(2√3)` (`fourth_moment`). The proof writes `f = T_ρ g` for the
`p`-biased noise operator and applies `(2,4)`-hypercontractivity of the `p`-biased cube. The
file also gives the constant `Kab a b d ≥ K(p,d)`, uniform for `p ∈ [a, b]`.
-/

open Finset

namespace Boolean.KindlerSafra
section
open Boolean.Friedgut

noncomputable section

open Boolean.MultilinearPoly Boolean.MultilinearPoly

/-- The noise rate `ρ = √(p(1-p)) / (2√3)`. -/
def rho (p : ℝ) : ℝ := Real.sqrt (p * (1 - p)) / (2 * Real.sqrt 3)

/-- The fourth-moment constant `ρ⁻¹ ^ (4 d)`. -/
def K (p : ℝ) (d : ℕ) : ℝ := (rho p)⁻¹ ^ (4 * d)

theorem rho_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < rho p := by
  unfold rho
  have : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  positivity

theorem rho_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : rho p ≤ 1 := by
  unfold rho
  have h1 : p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (p - 1/2)]
  have h2 : Real.sqrt (p * (1 - p)) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact h1
  have h3 : 1 ≤ Real.sqrt 3 := by
    rw [Real.one_le_sqrt]; norm_num
  rw [div_le_one (by positivity)]
  linarith

theorem rho_eq_eta (p : ℝ) :
    rho p = Boolean.PBiasedHypercontractivity.pBiasedHypercontractiveEta p 4 := by
  unfold rho Boolean.PBiasedHypercontractivity.pBiasedHypercontractiveEta
  norm_num

/-- Fourth moment bound for functions on `Fin n → Bool`: `E h⁴ ≤ K(p,d) (E h²)²` when `h` has
`μ_p`-Fourier degree at most `d`. -/
theorem fourth_moment_bool (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {n : ℕ}
    (h : (Fin n → Bool) → ℝ)
    (hh : ∀ S : Finset (Fin n), d < S.card → cubeFourierCoeff n p h S = 0) :
    cubeMeanP n p (fun x => h x ^ 4) ≤ K p d * (cubeL2Sq n p h) ^ 2 := by
  classical
  have hρ := rho_pos hp0 hp1
  have hρ1 := rho_le_one hp0 hp1
  set ρ := rho p with hρdef
  let c : Finset (Fin n) → ℝ := cubeFourierCoeff n p h
  let a : Finset (Fin n) → ℝ := fun S => if S.card ≤ d then ρ⁻¹ ^ S.card * c S else 0
  let g : (Fin n → Bool) → ℝ := fun x => ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))),
    a S * cubeCharacter n p S x
  have hg : ∀ S, cubeFourierCoeff n p g S = a S := by
    intro S; simp only [g]
    rw [cubeFourierCoeff_sum_cubeCharacter n p hp0 hp1]; simp
  have hT : Boolean.FriedgutApproximation.biasedNoiseOperator n p ρ g = h := by
    funext x
    unfold Boolean.FriedgutApproximation.biasedNoiseOperator
    rw [cubeFourierInversion n p hp0 hp1 h x]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hg S]
    congr 1
    by_cases hS : S.card ≤ d
    · simp only [a, hS, ite_true]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ.ne']; simp [c]
    · have := hh S (not_le.mp hS)
      simp [a, hS, this]
  have hL2 : cubeL2Sq n p g ≤ (ρ⁻¹) ^ (2 * d) * cubeL2Sq n p h := by
    rw [cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp0 hp1,
      cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp0 hp1 h, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [hg S]
    by_cases hS : S.card ≤ d
    · simp only [a, hS, ite_true]
      have h1 : 1 ≤ ρ⁻¹ := one_le_inv₀ hρ |>.mpr hρ1
      have : ρ⁻¹ ^ S.card ≤ ρ⁻¹ ^ d := pow_le_pow_right₀ h1 hS
      calc (ρ⁻¹ ^ S.card * c S) ^ 2 = (ρ⁻¹ ^ S.card) ^ 2 * c S ^ 2 := by ring
        _ ≤ (ρ⁻¹ ^ d) ^ 2 * c S ^ 2 := by gcongr
        _ = ρ⁻¹ ^ (2 * d) * c S ^ 2 := by rw [← pow_mul, mul_comm d 2]
    · have := hh S (not_le.mp hS)
      simp [a, hS, this, c]
  -- hypercontractivity
  have hhc := Boolean.PBiasedCubeTensorization.pBiasedCube_hypercontractive (n := n) p hp0 hp1
    (r := 4) (by norm_num) g
  rw [← rho_eq_eta, hT] at hhc
  have hM : Invariance.MOO.lpMomentReal
      (Boolean.PBiasedCubeTensorization.pBiasedCubeMass n p hp0.le hp1.le) 4 h
      = cubeMeanP n p (fun x => h x ^ 4) := by
    unfold Invariance.MOO.lpMomentReal Probability.FiniteProbabilityMass.avg cubeMeanP
    refine Finset.sum_congr rfl fun x _ => ?_
    have : |h x| ^ (4 : ℝ) = h x ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact Even.pow_abs (by decide : Even 4) (h x)
    beta_reduce
    rw [this, mul_comm]
    rfl
  have hG : Invariance.MOO.l2Norm
      (Boolean.PBiasedCubeTensorization.pBiasedCubeMass n p hp0.le hp1.le) g
      = Real.sqrt (cubeL2Sq n p g) := by
    unfold Invariance.MOO.l2Norm Probability.FiniteProbabilityMass.secondMoment
      Probability.FiniteProbabilityMass.avg cubeL2Sq
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm]
    rfl
  unfold Invariance.MOO.lpNormReal at hhc
  rw [hM, hG] at hhc
  have hM0 : 0 ≤ cubeMeanP n p (fun x => h x ^ 4) := by
    rw [← hM]; exact Invariance.MOO.lpMomentReal_nonneg _ _ _
  have hL0 : 0 ≤ cubeL2Sq n p g := by
    rw [cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp0 hp1]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : cubeMeanP n p (fun x => h x ^ 4) ≤ (cubeL2Sq n p g) ^ 2 := by
    have := pow_le_pow_left₀ (Real.rpow_nonneg hM0 _) hhc 4
    have e1 : (cubeMeanP n p (fun x => h x ^ 4) ^ ((4 : ℝ)⁻¹)) ^ 4
        = cubeMeanP n p (fun x => h x ^ 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0]; norm_num
    have e2 : (Real.sqrt (cubeL2Sq n p g)) ^ 4 = (cubeL2Sq n p g) ^ 2 := by
      rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hL0]
    rwa [e1, e2] at this
  have hL2h : 0 ≤ cubeL2Sq n p h := by
    rw [cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp0 hp1]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc cubeMeanP n p (fun x => h x ^ 4) ≤ (cubeL2Sq n p g) ^ 2 := h4
    _ ≤ (ρ⁻¹ ^ (2 * d) * cubeL2Sq n p h) ^ 2 := pow_le_pow_left₀ hL0 hL2 2
    _ = K p d * cubeL2Sq n p h ^ 2 := by
      rw [mul_pow, ← pow_mul, K, hρdef]; ring_nf

/-- Fourth moment bound in the `Finset (Fin n)` representation:
`E f⁴ ≤ ρ⁻¹^(4d) (E f²)²` for `f` of Fourier degree at most `d`. -/
theorem fourth_moment (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) {n : ℕ}
    (f : Finset (Fin n) → ℝ) (hf : ∀ S : Finset (Fin n), d < S.card → fhat p f S = 0) :
    Boolean.Friedgut.expect p (fun x => f x ^ 4) ≤ K p d * (Boolean.Friedgut.expect p (fun x => f x ^ 2)) ^ 2 := by
  have h := fourth_moment_bool p hp0 hp1 d (n := n) (f ∘ ofBool) (by
    intro S hS
    have h1 := fhat_eq p hp0 hp1 f S
    rw [hf S hS] at h1
    have h2 : ((-1 : ℝ) ^ S.card) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp h1.symm).resolve_left h2)
  rw [expect_eq p (fun x => f x ^ 4), expect_sq_eq]
  exact h

/-- The constant `(2√3 / √(min (a(1-a)) (b(1-b))))^(4d)`, an upper bound for `K p d` on
`p ∈ [a, b]` (`K_le_Kab`). -/
def Kab (a b : ℝ) (d : ℕ) : ℝ :=
  (2 * Real.sqrt 3 / Real.sqrt (min (a * (1 - a)) (b * (1 - b)))) ^ (4 * d)

theorem le_mul_one_sub_min {a b p : ℝ} (hap : a ≤ p) (hpb : p ≤ b) :
    min (a * (1 - a)) (b * (1 - b)) ≤ p * (1 - p) := by
  by_cases h : p + a ≤ 1
  · refine (min_le_left _ _).trans ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr hap) (sub_nonneg.mpr h)]
  · refine (min_le_right _ _).trans ?_
    rw [not_le] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr hpb) (show 0 ≤ p + b - 1 by linarith)]

theorem K_le_Kab {a b p : ℝ} (ha : 0 < a) (hb : b < 1) (hap : a ≤ p) (hpb : p ≤ b) (d : ℕ) :
    K p d ≤ Kab a b d := by
  have hp0 : 0 < p := ha.trans_le hap
  have hp1 : p < 1 := hpb.trans_lt hb
  have hab : a ≤ b := hap.trans hpb
  have hm : 0 < min (a * (1 - a)) (b * (1 - b)) :=
    lt_min (mul_pos ha (by linarith)) (mul_pos (ha.trans_le hab) (by linarith))
  have hle := le_mul_one_sub_min hap hpb
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hs : Real.sqrt (min (a * (1 - a)) (b * (1 - b))) ≤ Real.sqrt (p * (1 - p)) :=
    Real.sqrt_le_sqrt hle
  have hspos : 0 < Real.sqrt (min (a * (1 - a)) (b * (1 - b))) := Real.sqrt_pos.mpr hm
  unfold K Kab
  gcongr
  · exact (rho_pos hp0 hp1).le.trans_eq' rfl |>.trans' (by positivity) |> fun _ => by positivity
  · rw [rho, inv_div]
    gcongr

end

end
end Boolean.KindlerSafra
