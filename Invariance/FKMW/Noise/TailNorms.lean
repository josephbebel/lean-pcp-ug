import Invariance.FKMW.Noise.Damping
import Slice.Harmonic.NormComparison
import Invariance.FKMW.Projection.Numeric
open Finset Invariance.FKMW Slice.Fourier

/-!
# Norms of the damped tail

The tail `heatOp ρ f - regularize ρ d f` is the damping of `f` with coefficients `ρ^s 1_{s > d}`.
Its squared slice norm is at most `ρ^{2(d+1)} Var f` (`tail_l2_le`), and for `f` of degree at most
`D` with `D² ≤ p(1-p) n` the second moment of its harmonic extension under `𝒢_p` is at most
`4 ρ^{2(d+1)} Var f` (`tail_gaussian_le`), because `degreeDiagConst ≤ 4` on degrees `≤ D`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

section Aux

variable {n r : ℕ}

/-- The damped tail has coefficients `0` up to degree `d` and `ρ^s` above. -/
def tailCoeff (ρ : ℝ) (d : ℕ) : ℕ → ℝ := fun s => if s ≤ d then 0 else ρ ^ s

lemma dampOp_eq_sum_smul (c : ℕ → ℝ) (f : Slice n r → ℝ) :
    dampOp c f = ∑ t ∈ Finset.range (maxDeg n r + 1), c t • degreeProj t f := by
  funext S
  simp [dampOp, Finset.sum_apply]

/-- Degree projections of a damped function. -/
lemma degreeProj_dampOp_apply (hr : 0 < r) (hrn : r < n) (c : ℕ → ℝ) (s : ℕ)
    (hs : s ≤ maxDeg n r) (f : Slice n r → ℝ) :
    degreeProj s (dampOp c f) = fun S => c s * degreeProj s f S := by
  classical
  have hlin : degreeProj (m := n) (k := r) s (dampOp c f) =
      ∑ t ∈ Finset.range (maxDeg n r + 1), c t • degreeProj s (degreeProj t f) := by
    have h := map_sum (SnCommutant.degreeProjOp (n := n) (r := r) s)
      (fun t => c t • degreeProj (m := n) (k := r) t f) (Finset.range (maxDeg n r + 1))
    simp only [map_smul, SnCommutant.degreeProjOp_apply] at h
    rw [dampOp_eq_sum_smul]
    exact h
  rw [hlin, Finset.sum_eq_single s]
  · funext S
    rw [degreeProj_idempotent hr hrn s hs f]
    simp
  · intro t ht hts
    have htm : t ≤ maxDeg n r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [degreeProj_orthog hr hrn s t (Ne.symm hts) hs htm f]
    funext S
    simp
  · intro hs'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) hs'

/-- `‖degreeProj s (damped)‖² = c_s² ‖degreeProj s f‖²`. -/
lemma l2NormSq_degreeProj_dampOp (hr : 0 < r) (hrn : r < n) (c : ℕ → ℝ) (s : ℕ)
    (hs : s ≤ maxDeg n r) (f : Slice n r → ℝ) :
    l2NormSq (degreeProj s (dampOp c f)) = c s ^ 2 * l2NormSq (degreeProj s f) := by
  rw [degreeProj_dampOp_apply hr hrn c s hs f]
  exact SpectralUtils.l2NormSq_smul (c s) (degreeProj s f)

lemma l2NormSq_eq_avg_sq (f : Slice n r → ℝ) :
    l2NormSq f = avg (fun S => f S ^ 2) := by
  unfold l2NormSq l2Inner
  congr 1
  funext S
  ring

/-- `∑_s tailCoeff ρ d s² ‖f^{=s}‖² ≤ ρ^{2(d+1)} Var f` for `0 < ρ < 1`. -/
lemma tail_coeff_sum_le (hr : 0 < r) (hrn : r < n) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (d : ℕ) (f : Slice n r → ℝ) :
    ∑ s ∈ Finset.range (maxDeg n r + 1), tailCoeff ρ d s ^ 2 * l2NormSq (degreeProj s f) ≤
      ρ ^ (2 * (d + 1)) * (avg (fun S => f S ^ 2) - (avg f) ^ 2) := by
  classical
  have := nonempty_slice hr hrn
  have hpars := l2NormSq_eq_sum_degreeProj_l2NormSq hr hrn f
  have hL0 : l2NormSq (degreeProj 0 f) = (avg f) ^ 2 := by
    rw [SpectralUtils.degreeProj_zero_eq_avg hr hrn f]
    unfold l2NormSq l2Inner
    rw [avg_const]
    ring
  have hrange : 0 ∈ Finset.range (maxDeg n r + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hsum0 : ∑ s ∈ Finset.range (maxDeg n r + 1), l2NormSq (degreeProj s f) =
      l2NormSq (degreeProj 0 f) +
        ∑ s ∈ (Finset.range (maxDeg n r + 1)).erase 0, l2NormSq (degreeProj s f) :=
    (Finset.add_sum_erase _ _ hrange).symm
  have hvar : ∑ s ∈ (Finset.range (maxDeg n r + 1)).erase 0, l2NormSq (degreeProj s f) =
      avg (fun S => f S ^ 2) - (avg f) ^ 2 := by
    rw [l2NormSq_eq_avg_sq] at hpars
    linarith
  have hterm0 : tailCoeff ρ d 0 ^ 2 * l2NormSq (degreeProj 0 f) = 0 := by
    simp [tailCoeff]
  have hsplit :
      ∑ s ∈ Finset.range (maxDeg n r + 1), tailCoeff ρ d s ^ 2 * l2NormSq (degreeProj s f) =
        ∑ s ∈ (Finset.range (maxDeg n r + 1)).erase 0,
          tailCoeff ρ d s ^ 2 * l2NormSq (degreeProj s f) := by
    rw [← Finset.add_sum_erase _ _ hrange, hterm0, zero_add]
  rw [hsplit, ← hvar, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  have hL := SpectralUtils.l2NormSq_nonneg (degreeProj s f)
  by_cases hsd : s ≤ d
  · simp only [tailCoeff, hsd, ite_true]
    have : 0 ≤ ρ ^ (2 * (d + 1)) * l2NormSq (degreeProj s f) := by positivity
    simpa using this
  · have hds : d + 1 ≤ s := by omega
    simp only [tailCoeff, hsd, ite_false]
    have hpow : (ρ ^ s) ^ 2 ≤ ρ ^ (2 * (d + 1)) := by
      rw [← pow_mul, mul_comm]
      exact pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    exact mul_le_mul_of_nonneg_right hpow hL

end Aux

/-- The squared slice norm of the damped tail is at most `ρ^{2(d+1)} Var f`. -/
theorem tail_l2_le {n r : ℕ} (hr : 0 < r) (hrn : r < n) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (d : ℕ) (f : Slice n r → ℝ) :
    l2NormSq (fun S => heatOp ρ f S - regularize ρ d f S) ≤
      ρ ^ (2 * (d + 1)) * (avg (fun S => f S ^ 2) - (avg f) ^ 2) := by
  classical
  have := nonempty_slice hr hrn
  rw [heatOp_sub_regularize ρ d f, l2NormSq_eq_sum_degreeProj_l2NormSq hr hrn]
  have h : ∀ s ∈ Finset.range (maxDeg n r + 1),
      l2NormSq (degreeProj s (dampOp (fun s => if s ≤ d then 0 else ρ ^ s) f)) =
        tailCoeff ρ d s ^ 2 * l2NormSq (degreeProj s f) := fun s hs =>
    l2NormSq_degreeProj_dampOp hr hrn _ s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) f
  rw [Finset.sum_congr rfl h]
  exact tail_coeff_sum_le hr hrn ρ hρ0 hρ1 d f

section DiagConst

variable {n r : ℕ}

/-- `degreeDiagConst n r p s ≤ 4` (with `p = r/n`) on degrees `s` with `s² ≤ min r (n-r)`. -/
lemma degreeDiagConst_le_four (hn_pos : 0 < n) (hrn : r ≤ n) (hr_pos : 0 < r)
    (hnr_pos : 0 < n - r) (p : ℝ) (hp : p = (r : ℝ) / n) (s : ℕ)
    (hs_sq_r : s ^ 2 ≤ r) (hs_sq_nr : s ^ 2 ≤ n - r) :
    degreeDiagConst n r p s ≤ 4 := by
  have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hnr_posR : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast hnr_pos
  have hnr_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn
  have hnr_posR' : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by simpa [hnr_cast] using hnr_posR
  have hs_le_r : s ≤ r := by
    by_cases hs0 : s = 0
    · subst hs0; exact Nat.zero_le _
    have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
    have hs_le_sq : s ≤ s ^ 2 := by
      have h1 : 1 ≤ s := Nat.succ_le_iff.2 hs_pos
      simpa [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        (Nat.mul_le_mul_left s h1)
    exact le_trans hs_le_sq hs_sq_r
  have hs_le_nr : s ≤ n - r := by
    by_cases hs0 : s = 0
    · subst hs0; exact Nat.zero_le _
    have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
    have hs_le_sq : s ≤ s ^ 2 := by
      have h1 : 1 ≤ s := Nat.succ_le_iff.2 hs_pos
      simpa [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        (Nat.mul_le_mul_left s h1)
    exact le_trans hs_le_sq hs_sq_nr
  have hcoef_le :
      degreeDiagConst n r p s ≤ (1 + (s : ℝ) ^ 2 / r) * (1 + (s : ℝ) ^ 2 / (n - r)) := by
    simpa [hp] using
      (degreeDiagConst_le_mul_one_add_sq_div_mul_one_add_sq_div (n := n) (r := r) (s := s)
        (hn_pos := hn_pos) (hrn := hrn) (hr_pos := hr_pos) (hnr_pos := hnr_pos)
        (hs_le_r := hs_le_r) (hs_le_nr := hs_le_nr) (hs_sq_r := hs_sq_r)
        (hs_sq_nr := hs_sq_nr) (p := p) (hp := hp))
  have hcoef_le' :
      degreeDiagConst n r p s ≤
        (1 + (s : ℝ) ^ 2 / r) * (1 + (s : ℝ) ^ 2 / ((n : ℝ) - (r : ℝ))) := by
    simpa [hnr_cast] using hcoef_le
  have hs_sq_rR : (s : ℝ) ^ 2 ≤ (r : ℝ) := by
    have : ((s ^ 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hs_sq_r
    simpa [Nat.cast_pow] using this
  have hs_sq_nrR : (s : ℝ) ^ 2 ≤ ((n - r : ℕ) : ℝ) := by
    have : ((s ^ 2 : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ) := by exact_mod_cast hs_sq_nr
    simpa [Nat.cast_pow] using this
  have hs_sq_nrR' : (s : ℝ) ^ 2 ≤ (n : ℝ) - (r : ℝ) := by simpa [hnr_cast] using hs_sq_nrR
  have hfac1 : 1 + (s : ℝ) ^ 2 / r ≤ (2 : ℝ) := by
    have hdiv : (s : ℝ) ^ 2 / r ≤ (1 : ℝ) := (div_le_one hr_posR).2 hs_sq_rR
    linarith
  have hfac2 : 1 + (s : ℝ) ^ 2 / ((n : ℝ) - (r : ℝ)) ≤ (2 : ℝ) := by
    have hdiv : (s : ℝ) ^ 2 / ((n : ℝ) - (r : ℝ)) ≤ (1 : ℝ) := (div_le_one hnr_posR').2 hs_sq_nrR'
    linarith
  have hnonneg2 : 0 ≤ 1 + (s : ℝ) ^ 2 / ((n : ℝ) - (r : ℝ)) :=
    add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hnr_posR'.le)
  have hprod : (1 + (s : ℝ) ^ 2 / r) * (1 + (s : ℝ) ^ 2 / ((n : ℝ) - (r : ℝ))) ≤ (4 : ℝ) := by
    have := mul_le_mul hfac1 hfac2 hnonneg2 (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  exact le_trans hcoef_le' hprod

end DiagConst

/-- For `f` of degree at most `D` with `D² ≤ p(1-p) n` (`p = r/n`), the harmonic extension of the
damped tail has `𝒢_p` second moment at most `4 ρ^{2(d+1)} Var f`. -/
theorem tail_gaussian_le {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : Slice n r → ℝ) (D : ℕ) (hdeg : ∀ s : ℕ, D < s → degreeProj s f = 0)
    (hD : (D : ℝ) ^ 2 ≤ p * (1 - p) * n)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (d : ℕ) :
    gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r)
        (fun S => heatOp ρ f S - regularize ρ d f S) x) ^ 2) ≤
      4 * ρ ^ (2 * (d + 1)) * (avg (fun S => f S ^ 2) - (avg f) ^ 2) := by
  classical
  have hne := nonempty_slice hr hrn
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hr hrn.le)
  have hq : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  have hn_large : (n : ℝ) ≥ (D : ℝ) ^ 2 / (p * (1 - p)) := by
    rw [ge_iff_le, div_le_iff₀ hq]
    linarith
  have hD_r : D ^ 2 ≤ r :=
    hd_sq_le_r_of_hn_large' (n := n) (r := r) (d := D) (p := p) hn_pos hp hp_pos hp_lt_one
      hn_large
  have hD_nr : D ^ 2 ≤ n - r :=
    hd_sq_le_n_sub_r_of_hn_large' (n := n) (r := r) (d := D) (p := p) hn_pos hp hp_pos
      hp_lt_one hn_large
  have hnr_pos : 0 < n - r := Nat.sub_pos_of_lt hrn
  rw [heatOp_sub_regularize ρ d f,
    gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul_degreeDiagConst
      (n := n) (r := r) hr hrn p hp_pos hp_lt_one]
  have h : ∀ s ∈ Finset.range (maxDeg n r + 1),
      degreeDiagConst n r p s *
          l2NormSq (degreeProj s (dampOp (fun s => if s ≤ d then 0 else ρ ^ s) f)) ≤
        4 * (tailCoeff ρ d s ^ 2 * l2NormSq (degreeProj s f)) := by
    intro s hs
    have hsm : s ≤ maxDeg n r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [l2NormSq_degreeProj_dampOp hr hrn _ s hsm f]
    have hnn : 0 ≤ tailCoeff ρ d s ^ 2 * l2NormSq (degreeProj s f) :=
      mul_nonneg (sq_nonneg _) (SpectralUtils.l2NormSq_nonneg _)
    by_cases hsD : D < s
    · have h0 : degreeProj s f = fun _ => 0 := hdeg s hsD
      have : l2NormSq (degreeProj s f) = 0 := by rw [h0]; exact SpectralUtils.l2NormSq_zero
      simp [tailCoeff, this]
    · have hsD' : s ≤ D := not_lt.mp hsD
      have hs_sq_r : s ^ 2 ≤ r := le_trans (Nat.pow_le_pow_left hsD' 2) hD_r
      have hs_sq_nr : s ^ 2 ≤ n - r := le_trans (Nat.pow_le_pow_left hsD' 2) hD_nr
      have h4 := degreeDiagConst_le_four hn_pos hrn.le hr hnr_pos p hp s hs_sq_r hs_sq_nr
      have : degreeDiagConst n r p s * (tailCoeff ρ d s ^ 2 * l2NormSq (degreeProj s f)) ≤
          4 * (tailCoeff ρ d s ^ 2 * l2NormSq (degreeProj s f)) :=
        mul_le_mul_of_nonneg_right h4 hnn
      simpa [tailCoeff] using this
  calc _ ≤ ∑ s ∈ Finset.range (maxDeg n r + 1),
        4 * (tailCoeff ρ d s ^ 2 * l2NormSq (degreeProj s f)) := Finset.sum_le_sum h
    _ = 4 * ∑ s ∈ Finset.range (maxDeg n r + 1),
        tailCoeff ρ d s ^ 2 * l2NormSq (degreeProj s f) := by rw [Finset.mul_sum]
    _ ≤ 4 * (ρ ^ (2 * (d + 1)) * (avg (fun S => f S ^ 2) - (avg f) ^ 2)) :=
        mul_le_mul_of_nonneg_left (tail_coeff_sum_le hr hrn ρ hρ0 hρ1 d f) (by norm_num)
    _ = _ := by ring

end

end

end

end Invariance.FKMW
