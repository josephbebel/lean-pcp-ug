import Invariance.FKMW.Applications.HarmonicProjection.Levels
import Slice.Harmonic.NormComparison
import Invariance.FKMW.L2Invariance.PLike
import Slice.Fourier.Parseval

/-!
# Analytic bounds for Corollary 4.4 (harmonic projection)

Auxiliary estimates for the proof of Corollary 4.4 of Filmus–Kindler–Mossel–Wimmer.

* `half_le_degreeDiagConst`: for `p = r/n` and `8 s² ≤ n`, the Gaussian/slice diagonal constant of
  degree `s` is at least `1/2` (its falling-factorial form is `≥ n^{(2s)}/n^{2s} ≥ 1 - 4s²/n`).
* `sliceNormSq_le_two_mul_gaussianMeanP`: hence a slice function of degree `≤ d` with `8d² ≤ n`
  has `‖f‖²_ν ≤ 2 ‖f̃‖²_{𝒢_p}`.
* `sliceNormSq_dampOp`: Parseval for spectral damping, `‖∑ c_s f^{=s}‖²_ν = ∑ c_s² ‖f^{=s}‖²_ν`.
* `sqrt_wsum_le_add`, `abs_sqrt_wsum_sub_le`: the triangle inequality for weighted `ℓ²` sums
  (weights in `[0,1]`), used on `μ_p` Fourier coefficients.
* `abs_sqrt_sub_sqrt_le_of_abs_sub_le`: `|a - b| ≤ ε a` gives `|√a - √b| ≤ ε √a`.
-/

open Finset

namespace Invariance.FKMW

section

namespace Applications
open Slice Probability

open scoped BigOperators

noncomputable section

/-! ### Real-number helpers -/

lemma abs_sqrt_sub_sqrt_le_of_abs_sub_le {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : |a - b| ≤ ε * a) : |Real.sqrt a - Real.sqrt b| ≤ ε * Real.sqrt a := by
  rcases ha.lt_or_eq with ha' | ha'
  · have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha'
    have hsb : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
    have hprod : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b), ← abs_mul]
      congr 1
      have h1 := Real.mul_self_sqrt ha
      have h2 := Real.mul_self_sqrt hb
      nlinarith
    have hsq : ε * a = (ε * Real.sqrt a) * Real.sqrt a := by
      rw [mul_assoc, Real.mul_self_sqrt ha]
    have h3 : |Real.sqrt a - Real.sqrt b| * Real.sqrt a ≤ (ε * Real.sqrt a) * Real.sqrt a := by
      calc |Real.sqrt a - Real.sqrt b| * Real.sqrt a
          ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = |a - b| := hprod
        _ ≤ ε * a := h
        _ = (ε * Real.sqrt a) * Real.sqrt a := hsq
    exact le_of_mul_le_mul_right h3 hsa
  · subst ha'
    have hb0 : b = 0 := by
      have : |0 - b| ≤ 0 := by simpa using h
      have := abs_nonpos_iff.mp this
      linarith
    simp [hb0]

section Weighted

variable {ι : Type*}

lemma wsum_mul_le_sqrt_mul_sqrt (s : Finset ι) (w y z : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * y i * z i ≤
      Real.sqrt (∑ i ∈ s, w i * y i ^ 2) * Real.sqrt (∑ i ∈ s, w i * z i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i) * y i)
    (fun i => Real.sqrt (w i) * z i)
  have e1 : ∑ i ∈ s, Real.sqrt (w i) * y i * (Real.sqrt (w i) * z i) = ∑ i ∈ s, w i * y i * z i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Real.mul_self_sqrt (hw i hi)
    linear_combination y i * z i * this
  have e2 : ∀ u : ι → ℝ, ∑ i ∈ s, (Real.sqrt (w i) * u i) ^ 2 = ∑ i ∈ s, w i * u i ^ 2 := by
    intro u
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [e1, e2, e2] at hcs
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt hcs)

/-- Triangle inequality for a weighted `ℓ²` sum. -/
lemma sqrt_wsum_le_add (s : Finset ι) (w x y : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    Real.sqrt (∑ i ∈ s, w i * x i ^ 2) ≤
      Real.sqrt (∑ i ∈ s, w i * y i ^ 2) + Real.sqrt (∑ i ∈ s, w i * (x i - y i) ^ 2) := by
  set B := ∑ i ∈ s, w i * y i ^ 2
  set E := ∑ i ∈ s, w i * (x i - y i) ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hE : 0 ≤ E := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hX : ∑ i ∈ s, w i * x i ^ 2 = B + 2 * ∑ i ∈ s, w i * y i * (x i - y i) + E := by
    simp only [B, E, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hcs := wsum_mul_le_sqrt_mul_sqrt s w y (fun i => x i - y i) hw
  have hsq : ∑ i ∈ s, w i * x i ^ 2 ≤ (Real.sqrt B + Real.sqrt E) ^ 2 := by
    rw [hX, add_sq, Real.sq_sqrt hB, Real.sq_sqrt hE]
    nlinarith
  calc Real.sqrt (∑ i ∈ s, w i * x i ^ 2) ≤ Real.sqrt ((Real.sqrt B + Real.sqrt E) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt B + Real.sqrt E := Real.sqrt_sq (by positivity)

/-- `|‖x‖_w - ‖y‖_w| ≤ ‖x - y‖` for weights in `[0,1]`. -/
lemma abs_sqrt_wsum_sub_le (s : Finset ι) (w x y : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∀ i ∈ s, w i ≤ 1) :
    |Real.sqrt (∑ i ∈ s, w i * x i ^ 2) - Real.sqrt (∑ i ∈ s, w i * y i ^ 2)| ≤
      Real.sqrt (∑ i ∈ s, (x i - y i) ^ 2) := by
  have hEw : Real.sqrt (∑ i ∈ s, w i * (x i - y i) ^ 2) ≤ Real.sqrt (∑ i ∈ s, (x i - y i) ^ 2) := by
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun i hi => ?_
    have := sq_nonneg (x i - y i)
    nlinarith [hw1 i hi]
  have hsym : ∑ i ∈ s, w i * (y i - x i) ^ 2 = ∑ i ∈ s, w i * (x i - y i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h1 := sqrt_wsum_le_add s w x y hw0
  have h2 := sqrt_wsum_le_add s w y x hw0
  rw [hsym] at h2
  rw [abs_le]
  constructor <;> linarith

end Weighted

/-! ### Lower bound on the Gaussian/slice diagonal constant -/

section Diag

variable {n r : ℕ}

/-- The Gaussian/slice diagonal constant satisfies `degreeDiagConst n r p s ≥ 1/2` when
`p = r/n`, `s ≤ min(r, n - r)` and `8 s² ≤ n`. -/
lemma half_le_degreeDiagConst (hr : 0 < r) (hrn : r < n) (p : ℝ) (hp : p = (r : ℝ) / n)
    (s : ℕ) (hsr : s ≤ r) (hsnr : s ≤ n - r) (hn : 8 * s ^ 2 ≤ n) :
    1 / 2 ≤ degreeDiagConst n r p s := by
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le r) hrn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have h2s : 2 * s ≤ n := by nlinarith
  rw [degreeDiagConst_eq_pMulOneSub_mul_inv_sliceChooseRatio,
    sliceChooseRatio_eq_descFactorial_ratio hrn.le hsr hsnr]
  have hq := q_mul_one_sub_q_pow_eq_chooseForm (n := n) (ℓ := r) (d := s) hnR.ne' hrn.le
  simp only at hq
  rw [hp, hq]
  set a : ℝ := (r.descFactorial s : ℝ) with ha_def
  set b : ℝ := ((n - r).descFactorial s : ℝ) with hb_def
  set D : ℝ := (n.descFactorial (2 * s) : ℝ) with hD_def
  set N : ℝ := (n : ℝ) ^ (2 * s) with hN_def
  have ha : 0 < a := by
    have : 0 < r.descFactorial s := Nat.descFactorial_pos.mpr hsr
    rw [ha_def]; exact_mod_cast this
  have hb : 0 < b := by
    have : 0 < (n - r).descFactorial s := Nat.descFactorial_pos.mpr hsnr
    rw [hb_def]; exact_mod_cast this
  have hN : 0 < N := by positivity
  have haA : a ≤ (r : ℝ) ^ s := by rw [ha_def]; exact_mod_cast Nat.descFactorial_le_pow r s
  have hbB : b ≤ ((n - r : ℕ) : ℝ) ^ s := by
    rw [hb_def]; exact_mod_cast Nat.descFactorial_le_pow (n - r) s
  -- `D/N ≥ 1/2`
  have hD : ((n : ℝ) - 2 * s) ^ (2 * s) ≤ D := by
    have h1 : (n + 1 - 2 * s) ^ (2 * s) ≤ n.descFactorial (2 * s) := Nat.pow_sub_le_descFactorial n _
    have h2 : ((n : ℝ) - 2 * s) ≤ ((n + 1 - 2 * s : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have h3 : (0 : ℝ) ≤ (n : ℝ) - 2 * s := by
      have : ((2 * s : ℕ) : ℝ) ≤ n := by exact_mod_cast h2s
      push_cast at this; linarith
    calc ((n : ℝ) - 2 * s) ^ (2 * s) ≤ ((n + 1 - 2 * s : ℕ) : ℝ) ^ (2 * s) :=
          pow_le_pow_left₀ h3 h2 _
      _ ≤ D := by rw [hD_def]; exact_mod_cast h1
  have hbern : (1 : ℝ) / 2 * N ≤ ((n : ℝ) - 2 * s) ^ (2 * s) := by
    have hge : (-2 : ℝ) ≤ -(2 * s / n) := by
      have : (2 * s : ℝ) ≤ n := by exact_mod_cast h2s
      have : (2 * s : ℝ) / n ≤ 1 := by rw [div_le_one hnR]; exact this
      linarith
    have hB := one_add_mul_le_pow hge (2 * s)
    have e : (1 + -(2 * (s : ℝ) / n)) ^ (2 * s) * N = ((n : ℝ) - 2 * s) ^ (2 * s) := by
      rw [← mul_pow]; congr 1; field_simp; ring
    have h8 : (8 : ℝ) * s ^ 2 ≤ n := by exact_mod_cast hn
    have h4 : (1 : ℝ) / 2 ≤ 1 + ((2 * s : ℕ) : ℝ) * -(2 * s / n) := by
      push_cast
      have : (2 * (s : ℝ)) * (2 * s / n) = 4 * s ^ 2 / n := by ring
      have h5 : 4 * (s : ℝ) ^ 2 / n ≤ 1 / 2 := by
        rw [div_le_iff₀ hnR]; linarith
      nlinarith
    calc (1 : ℝ) / 2 * N ≤ (1 + ((2 * s : ℕ) : ℝ) * -(2 * s / n)) * N :=
          mul_le_mul_of_nonneg_right h4 hN.le
      _ ≤ (1 + -(2 * (s : ℝ) / n)) ^ (2 * s) * N := mul_le_mul_of_nonneg_right hB hN.le
      _ = _ := e
  have hDN : (1 : ℝ) / 2 ≤ D / N := by rw [le_div_iff₀ hN]; linarith
  have hfinal : D / N ≤ (r : ℝ) ^ s * ((n - r : ℕ) : ℝ) ^ s / N * (a * b / D)⁻¹ := by
    have hDpos : 0 < D := lt_of_lt_of_le (by nlinarith) hD
    rw [inv_div, div_mul_div_comm, div_le_div_iff₀ hN (by positivity)]
    have hab : a * b ≤ (r : ℝ) ^ s * ((n - r : ℕ) : ℝ) ^ s :=
      mul_le_mul haA hbB hb.le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hab (le_of_lt (mul_pos hDpos hN))]
  linarith

/-- A slice function of degree `≤ d` with `8 d² ≤ n` has `‖f‖²_ν ≤ 2 ‖f̃‖²_{𝒢_p}`. -/
lemma sliceNormSq_le_two_mul_gaussianMeanP (hr : 0 < r) (hrn : r < n) (p : ℝ)
    (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (d : ℕ)
    (hdr : d ≤ r) (hdnr : d ≤ n - r) (hn : 8 * d ^ 2 ≤ n)
    (f : Slice n r → ℝ) (hf : HasDegreeAtMost d f) :
    sliceNormSq f ≤ 2 * gaussianMeanP n p (fun x => (harmonicExtension f x) ^ 2) := by
  classical
  rw [gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul_degreeDiagConst hr hrn p
    hp_pos hp_lt_one f]
  have hsn : sliceNormSq f = l2NormSq f := by
    unfold sliceNormSq l2NormSq l2Inner; simp only [sq]
  rw [hsn, _root_.Slice.Fourier.parseval_slice hr hrn f, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hsd : s ≤ d
  · have hκ := half_le_degreeDiagConst hr hrn p hp s (le_trans hsd hdr) (le_trans hsd hdnr)
      (le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hsd 2)) hn)
    have h0 : 0 ≤ l2NormSq (n := n) (m := r) (degreeProj s f) := by
      unfold l2NormSq l2Inner avg
      exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  · rw [hf s (not_le.mp hsd)]
    simp [l2NormSq, l2Inner, avg]

/-- Parseval for spectral damping: `‖∑_s c_s f^{=s}‖²_ν = ∑_s c_s² ‖f^{=s}‖²_ν`. -/
lemma sliceNormSq_dampOp (hr : 0 < r) (hrn : r < n) (c : ℕ → ℝ) (f : Slice n r → ℝ) :
    sliceNormSq (Invariance.FKMW.dampOp c f) =
      ∑ s ∈ Finset.range (maxDeg n r + 1), c s ^ 2 * sliceNormSq (degreeProj s f) := by
  have hsn : ∀ g : Slice n r → ℝ, sliceNormSq g = l2NormSq g := by
    intro g; unfold sliceNormSq l2NormSq l2Inner; simp only [sq]
  rw [hsn, _root_.Slice.Fourier.parseval_slice hr hrn]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [degreeProj_dampOp_all hr hrn, hsn]
  unfold l2NormSq l2Inner avg
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

end Diag

end

end Applications

end

end Invariance.FKMW
