import Invariance.FKMW.Sigma.SqrtTermBound
import Invariance.FKMW.L2Invariance.Main
import Invariance.FKMW.Regime.PLikeBounds
import Slice.Harmonic.Gaussian.Measure
open Finset

/-!
# Second-moment bounds for the harmonic extension

In the invariance principle on the slice (Filmus–Kindler–Mossel–Wimmer, CCC 2016), optimizing the
truncation height `M` produces a term `√(a·b)` with `b = C² · (E2g + E2c)`, where

* `E2g` is the Gaussian second moment of the harmonic extension at the scaled standard Gaussian, and
* `E2c` is the `μ_p` second moment of its restriction to the cube.

This file shows that, when `f` has degree at most `d`, variance at most `1` on the slice, and
`n ≥ d²/(p(1-p))`, these second moments are bounded by `4` and `5`, so `E2g + E2c ≤ 9`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability Boolean

open CubeGaussian

/-- For `f` of degree at most `d` on the slice with variance at most `1`, `p = r/n` and
`n ≥ d²/(p(1-p))`, the Gaussian second moment `E_z[(H(f - avg f))(√(p(1-p)) z)²]` is at most `4`. -/
lemma gaussianMean_scaled_harmonicExtension_sub_avg_sq_le_four
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1) :
    Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
        (harmonicExtension (n := n) (r := r) (fun S => f S - avg f)
            (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ 2) ≤ (4 : ℝ) := by
  classical
  have hcard_pos : 0 < Fintype.card (Slice n r) := card_slice_pos (n := n) (m := r) hrn
  have : Nonempty (Slice n r) := Fintype.card_pos_iff.1 hcard_pos
  let f0 : Slice n r → ℝ := CenteredSlice.centered f
  have hsqrt_le :
      Real.sqrt (gaussianMeanP n p (fun x =>
          (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ))) ≤ (2 : ℝ) :=
    sqrt_gaussianMeanP_harmonicExtension_sub_avg_sq_le_two
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f) (d := d) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (hn_large := hn_large) (hVar := hVar)
  have hgaussP_le_four :
      gaussianMeanP n p (fun x =>
          (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)) ≤ (4 : ℝ) := by
    -- square both sides of `hsqrt_le`
    have : gaussianMeanP n p (fun x =>
        (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)) ≤ (2 : ℝ) ^ 2 := by
      have h2 : 0 ≤ (2 : ℝ) := by norm_num
      exact (Real.sqrt_le_left h2).1 hsqrt_le
    simpa [show (2 : ℝ) ^ 2 = (4 : ℝ) by norm_num] using this
  -- Convert the integrand to `harmonicExtension (f - avg f)` and remove the mean shift in `gaussianMeanP`.
  have hshift :
      gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f0 x) ^ 2) ≤ (4 : ℝ) := by
    have :
        gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f0 x) ^ 2) =
          gaussianMeanP n p (fun x =>
            (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)) := by
      simpa [f0] using
        (CenteredSlice.gaussianCenteredSecondMoment_eq (hrn := hrn) (p := p) (f := f))
    simpa [this] using hgaussP_le_four
  -- Now remove the mean shift `p` using shift invariance of `harmonicExtension`.
  have hscaled :
      gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f0 x) ^ 2) =
        Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          (harmonicExtension (n := n) (r := r) f0
            (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ 2) := by
    simpa using
      (gaussianMeanP_harmonicExtension_sq_eq_gaussianMean_scaled_sq
        (n := n) (r := r) (f := f0) (p := p))
  calc
    Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
        (harmonicExtension (n := n) (r := r) (fun S => f S - avg f)
          (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ 2)
      = Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          (harmonicExtension (n := n) (r := r) f0
            (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ 2) := by
            simp [f0, CenteredSlice.centered_def]
    _ = gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f0 x) ^ 2) := by
          symm
          exact hscaled
    _ ≤ (4 : ℝ) := hshift

/-- For `f` of degree at most `d` on the slice with variance at most `1`, `p = r/n ≤ 1/2` and
`n ≥ d²/(p(1-p))`, the `μ_p` second moment of the harmonic extension of `f - avg f` on the cube is
at most `5`. -/
lemma cubeMeanP_harmonicExtensionBool_sub_avg_sq_le_five
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1) :
    cubeMeanP n p (fun x : Fin n → Bool =>
        (harmonicExtensionBool (n := n) (r := r) (fun S => f S - avg f) x) ^ 2) ≤ (5 : ℝ) := by
  classical
  -- Provide `Nonempty (Slice n r)` for `avg` lemmas.
  have hcard_pos : 0 < Fintype.card (Slice n r) := card_slice_pos (n := n) (m := r) hrn
  have : Nonempty (Slice n r) := Fintype.card_pos_iff.1 hcard_pos
  -- Normalize `DecidableEq` instances to match degree-projection lemmas.
  let : DecidableEq (Fin n) := instDecidableEqFin n

  have hbracket_le :
      (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) ≤ (5 : ℝ) := by
    exact one_add_four_mul_d_sq_div_mul_le_five (n := n) (d := d) (p := p) hn_pos
      (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one) hn_large

  -- L2 (slice) bound for the centered function.
  have hslice_sq_le_one :
      avg (fun S : Slice n r => (CenteredSlice.centered f S) ^ 2) ≤ (1 : ℝ) := by
    have hVar0 :
        avg (fun S : Slice n r => (CenteredSlice.centered f S) ^ 2) -
            (avg (CenteredSlice.centered f)) ^ 2 ≤ 1 := by
      simpa using (CenteredSlice.var_centered_le_one_of_var_le_one (f := f) hVar)
    have havg0 : avg (CenteredSlice.centered f) = 0 := CenteredSlice.avg_centered_eq_zero (f := f)
    simpa [havg0] using hVar0
  -- Use `l2_invariance_plike` on the centered function `f0`.
  let f0 : Slice n r → ℝ := CenteredSlice.centered f
  have hdeg0 : ∀ s : ℕ, d < s → degreeProj s f0 = 0 := by
    have hr_pos : 0 < r := by
      exact Invariance.FKMW.CenteredSlice.r_pos_of_prob_ratio (n := n) (r := r) hn_pos hp hp_pos
    have hr_lt_n : r < n := by
      exact Invariance.FKMW.CenteredSlice.r_lt_n_of_prob_ratio (n := n) (r := r) hn_pos hp hp_lt_one
    simpa [f0] using
      (CenteredSlice.degreeProj_vanish_of_centered (f := f) (d := d)
        (hr := hr_pos) (hrn := hr_lt_n) hdeg)
  have hd0 : d ≤ harmonicExtensionDegree f0 := by
    simpa [f0, harmonicExtensionDegree] using hd
  have hl2 :=
    l2_invariance_plike (n := n) (r := r) (f := f0)
      (d := d) (hd := hd0) (hdeg := hdeg0)
      (p := p) (hp := by simpa using hp) (hp_pos := hp_pos) (hp_lt_half := hp_le_half)
      (hn_large := by
        -- `l2_invariance_plike` expects `n ≥ d^2/(p(1-p))` in the same `ℝ` form.
        simpa [mul_assoc, mul_left_comm, mul_comm] using hn_large)
  -- `hl2` states `|sliceL2sq - cubeL2sq| ≤ 4*(d^2/(p(1-p)n)) * sliceL2sq`.
  -- Use `cubeL2sq ≤ sliceL2sq + RHS`.
  have hslice_nonneg : 0 ≤ avg (fun S : Slice n r => f0 S ^ 2) := by
    exact avg_nonneg (fun _S => sq_nonneg _)
  have hcube_le :
      cubeL2Sq n p (fun x => harmonicExtension f0 (fun i => if x i then 1 else 0))
        ≤ (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * avg (fun S : Slice n r => f0 S ^ 2) := by
    -- from `|A - B| ≤ eps*A` infer `B ≤ (1+eps)*A`
    set A : ℝ := avg (fun S : Slice n r => f0 S ^ 2)
    set B : ℝ := cubeL2Sq n p (fun x => harmonicExtension f0 (fun i => if x i then 1 else 0))
    have hAB : |A - B| ≤ (4 * ((d ^ 2 : ℝ) / (p * (1 - p) * n))) * A := by
      simpa [A, B] using hl2
    have hAB' : |A - B| ≤ (4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * A := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hAB
    have hB_le : B ≤ A + (4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * A := by
      -- `B = A - (A - B) ≤ A + |A - B| ≤ A + eps*A`.
      have htri : B ≤ A + |A - B| := by
        have hneg : -(A - B) ≤ |A - B| := neg_le_abs (A - B)
        have hrew : B = A + (-(A - B)) := by ring
        rw [hrew]
        simpa [add_comm] using add_le_add_left hneg A
      have hstep : A + |A - B| ≤ A + (4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * A := by
        simpa [add_comm] using add_le_add_left hAB' A
      exact le_trans htri hstep
    -- Rewrite the RHS as `(1+eps)*A`.
    simpa [A, B, add_mul, one_mul, add_assoc, mul_assoc, mul_left_comm, mul_comm, left_distrib,
      right_distrib] using hB_le
  have hslice_le_one : avg (fun S : Slice n r => f0 S ^ 2) ≤ 1 := by
    simpa [f0, pow_two] using hslice_sq_le_one
  have hcube_le_five :
      cubeL2Sq n p (fun x => harmonicExtension f0 (fun i => if x i then 1 else 0)) ≤ (5 : ℝ) := by
    have : cubeL2Sq n p (fun x => harmonicExtension f0 (fun i => if x i then 1 else 0)) ≤
        (5 : ℝ) * avg (fun S : Slice n r => f0 S ^ 2) := by
      have := le_trans hcube_le (mul_le_mul_of_nonneg_right hbracket_le hslice_nonneg)
      simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using this
    have h5_nonneg : 0 ≤ (5 : ℝ) := by norm_num
    exact le_trans this (by
      simpa using (mul_le_of_le_one_right h5_nonneg hslice_le_one))
  -- Finally, rewrite `cubeL2Sq` to `cubeMeanP` with `harmonicExtensionBool`.
  -- `simp [boolToReal]` only rewrites applied occurrences, and `centered` needs its
  -- unapplied form as well; supply both explicitly.
  have hbtr : (boolToReal (n := n)) =
      fun (x : Fin n → Bool) (i : Fin n) => if x i then (1 : ℝ) else 0 := rfl
  simpa [cubeL2Sq, cubeMeanP, harmonicExtensionBool, hbtr, CenteredSlice.centered_def, f0]
    using hcube_le_five

end

end

end

end Invariance.FKMW
