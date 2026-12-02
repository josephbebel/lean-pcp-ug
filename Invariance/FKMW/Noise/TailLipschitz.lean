import Invariance.FKMW.Theorem.Tex
import Slice.Fourier.Noise.HeatRegularization
import Invariance.FKMW.Lipschitz.ToSmooth
open Finset Invariance.FKMW Slice.Fourier

/-!
# Lipschitz test functions and `L²` distance on both endpoints

For a `C`-Lipschitz `ψ` and slice functions `u, v`, by Cauchy–Schwarz:
`|E_ν ψ(u) - E_ν ψ(v)| ≤ C ‖u - v‖_ν` and `|E_π ψ(ũ) - E_π ψ(ṽ)| ≤ C ‖(u - v)~‖_{𝒢_p}`
for `π ∈ {𝒢_p, μ_p}`, where `~` is the harmonic extension. Together with the tail norm bounds of
`Invariance.FKMW.Noise.TailNorms` this controls the effect of the degree truncation in
Corollary 5.12 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Probability Slice Boolean

/-- A `LipschitzWith ⟨C, hC⟩` function satisfies the real-valued Lipschitz inequality. -/
lemma lipschitz_abs_le {ψ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hψ : LipschitzWith ⟨C, hC⟩ ψ) :
    ∀ x y, |ψ x - ψ y| ≤ C * |x - y| := by
  intro x y
  have h := hψ.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at h
  exact h

/-- On the slice, `|E_ν ψ(u) - E_ν ψ(v)| ≤ C ‖u - v‖₂` for `C`-Lipschitz `ψ`. -/
theorem abs_avg_comp_sub_le {n r : ℕ} (hr : 0 < r) (hrn : r < n) (u v : Slice n r → ℝ)
    (ψ : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hψ : LipschitzWith ⟨C, hC⟩ ψ) :
    |avg (fun S => ψ (u S)) - avg (fun S => ψ (v S))| ≤
      C * Real.sqrt (l2NormSq (fun S => u S - v S)) := by
  classical
  have : Nonempty (Slice n r) := ⟨⟨baseSet n r, _root_.Slice.Fourier.baseSet_card n r hr hrn⟩⟩
  have hLip : ∀ x y, |ψ x - ψ y| ≤ C * |x - y| := lipschitz_abs_le hC hψ
  have h := lipschitz_cs ψ C hC hLip u v
  have hl : l2NormSq (fun S => u S - v S) = avg (fun S => (u S - v S) ^ 2) := by
    unfold l2NormSq l2Inner
    congr 1
    ext S
    ring
  rw [hl]
  exact h

/-- `E|Z| ≤ √(E Z²)` on a probability space, for square-integrable `Z`. -/
lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hZ : Integrable Z μ) (hZ2 : Integrable (fun ω => Z ω ^ 2) μ) :
    ∫ ω, |Z ω| ∂μ ≤ Real.sqrt (∫ ω, Z ω ^ 2 ∂μ) := by
  set m : ℝ := ∫ ω, Z ω ^ 2 ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg (fun ω => sq_nonneg _)
  set t : ℝ := Real.sqrt m with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = m := Real.sq_sqrt hm0
  have habs : Integrable (fun ω => |Z ω|) μ := hZ.abs
  by_cases ht_pos : 0 < t
  · have hpt : ∀ ω, |Z ω| ≤ (Z ω ^ 2) / (2 * t) + t / 2 := by
      intro ω
      have h2 : 0 ≤ (|Z ω| - t) ^ 2 := sq_nonneg _
      have : (|Z ω|) ^ 2 = Z ω ^ 2 := sq_abs _
      rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
      nlinarith
    have hint : Integrable (fun ω => (Z ω ^ 2) / (2 * t) + t / 2) μ :=
      (hZ2.div_const _).add (integrable_const _)
    calc ∫ ω, |Z ω| ∂μ ≤ ∫ ω, ((Z ω ^ 2) / (2 * t) + t / 2) ∂μ :=
          integral_mono habs hint hpt
      _ = m / (2 * t) + t / 2 := by
          rw [integral_add (hZ2.div_const _) (integrable_const _), integral_div]
          simp [← hm]
      _ = t := by
          rw [← htsq]
          field_simp
          ring
  · have ht00 : t = 0 := le_antisymm (not_lt.mp ht_pos) ht0
    have hm00 : m = 0 := by rw [← htsq, ht00]; norm_num
    have hae : (fun ω => Z ω ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hZ2).mp hm00
    have hae' : (fun ω => |Z ω|) =ᵐ[μ] 0 := by
      filter_upwards [hae] with ω hω
      have : Z ω ^ 2 = 0 := hω
      simpa using pow_eq_zero_iff (two_ne_zero) |>.mp this
    have : ∫ ω, |Z ω| ∂μ = 0 := by
      rw [integral_congr_ae hae']
      simp
    rw [this]
    exact ht0

/-- The harmonic extension of a difference is the difference of the harmonic extensions. -/
lemma harmonicExtension_sub_fun {n r : ℕ} (hrn : r ≤ n) (u v : Slice n r → ℝ) :
    harmonicExtension (n := n) (r := r) (fun S => u S - v S) =
      fun x => harmonicExtension (n := n) (r := r) u x - harmonicExtension (n := n) (r := r) v x := by
  have h1 : (fun S => u S - v S) = u + (-1 : ℝ) • v := by
    funext S
    simp [sub_eq_add_neg]
  rw [h1, harmonicExtension_add hrn, harmonicExtension_smul hrn]
  funext x
  simp [sub_eq_add_neg]

/-- Under `𝒢_p`, `|E ψ(ũ) - E ψ(ṽ)| ≤ C √(E (u - v)~²)` for `C`-Lipschitz `ψ`, where `~` is the
harmonic extension. -/
lemma abs_gaussianMeanP_comp_sub_le {n r : ℕ} (hrn : r ≤ n) (p : ℝ) (u v : Slice n r → ℝ)
    (ψ : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hψ : LipschitzWith ⟨C, hC⟩ ψ) :
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) u x)) -
        gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) v x))| ≤
      C * Real.sqrt (gaussianMeanP n p
        (fun x => (harmonicExtension (n := n) (r := r) (fun S => u S - v S) x) ^ 2)) := by
  classical
  let μ := Gaussian.gaussianPi n
  let aff : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => p + Real.sqrt (p * (1 - p)) * x i
  let X : (Fin n → ℝ) → ℝ := fun x => harmonicExtension (n := n) (r := r) u (aff x)
  let Y : (Fin n → ℝ) → ℝ := fun x => harmonicExtension (n := n) (r := r) v (aff x)
  have hXψ : Integrable (fun x => ψ (X x)) μ :=
    GaussianIntegrability.integrable_psi_harmonicExtension_affine_gaussianPi_of_lipschitz
      (n := n) (r := r) u p ψ ⟨C, hC⟩ hψ
  have hYψ : Integrable (fun x => ψ (Y x)) μ :=
    GaussianIntegrability.integrable_psi_harmonicExtension_affine_gaussianPi_of_lipschitz
      (n := n) (r := r) v p ψ ⟨C, hC⟩ hψ
  have hsub := harmonicExtension_sub_fun hrn u v
  have hZ : Integrable (fun x => X x - Y x) μ := by
    have := GaussianIntegrability.integrable_harmonicExtension_affine_gaussianPi
      (n := n) (r := r) (fun S => u S - v S) p
    simpa [hsub, X, Y, aff] using this
  have hZ2 : Integrable (fun x => (X x - Y x) ^ 2) μ := by
    have := GaussianIntegrability.integrable_harmonicExtension_sq_affine_gaussianPi
      (n := n) (r := r) (fun S => u S - v S) p
    simpa [hsub, X, Y, aff] using this
  have hLip : ∀ x y, |ψ x - ψ y| ≤ C * |x - y| := lipschitz_abs_le hC hψ
  have hdiffint : Integrable (fun x => |ψ (X x) - ψ (Y x)|) μ := (hXψ.sub hYψ).abs
  have hrhs : Integrable (fun x => C * |X x - Y x|) μ := hZ.abs.const_mul C
  have hsq := integral_abs_le_sqrt_integral_sq μ (fun x => X x - Y x) hZ hZ2
  have hgm : gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) u x)) =
      ∫ x, ψ (X x) ∂μ := rfl
  have hgm' : gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) v x)) =
      ∫ x, ψ (Y x) ∂μ := rfl
  have hsec : gaussianMeanP n p
      (fun x => (harmonicExtension (n := n) (r := r) (fun S => u S - v S) x) ^ 2) =
      ∫ x, (X x - Y x) ^ 2 ∂μ := by
    show ∫ x, (harmonicExtension (n := n) (r := r) (fun S => u S - v S) (aff x)) ^ 2 ∂μ = _
    simp [hsub, X, Y]
  rw [hgm, hgm', hsec, ← integral_sub hXψ hYψ]
  calc |∫ x, (ψ (X x) - ψ (Y x)) ∂μ|
      ≤ ∫ x, |ψ (X x) - ψ (Y x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, C * |X x - Y x| ∂μ :=
        integral_mono hdiffint hrhs (fun x => hLip _ _)
    _ = C * ∫ x, |X x - Y x| ∂μ := integral_const_mul _ _
    _ ≤ C * Real.sqrt (∫ x, (X x - Y x) ^ 2 ∂μ) := mul_le_mul_of_nonneg_left hsq hC

/-- At either endpoint `π ∈ {𝒢_p, μ_p}`, `|E_π ψ(ũ) - E_π ψ(ṽ)| ≤ C √(E_{𝒢_p} (u - v)~²)` for
`C`-Lipschitz `ψ`; at the cube endpoint the cube second moment equals the Gaussian one. -/
theorem abs_endpointMean_sub_le {n r : ℕ} (hrn : r < n)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (u v : Slice n r → ℝ) (ψ : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hψ : LipschitzWith ⟨C, hC⟩ ψ)
    (ep : Endpoint) :
    |endpointMean (n := n) (r := r) ep p u ψ - endpointMean (n := n) (r := r) ep p v ψ| ≤
      C * Real.sqrt (gaussianMeanP n p
        (fun x => (harmonicExtension (n := n) (r := r) (fun S => u S - v S) x) ^ 2)) := by
  classical
  have hrn' : r ≤ n := le_of_lt hrn
  cases ep with
  | gaussian =>
      exact abs_gaussianMeanP_comp_sub_le hrn' p u v ψ C hC hψ
  | cube =>
      have hLip : ∀ x y, |ψ x - ψ y| ≤ C * |x - y| := lipschitz_abs_le hC hψ
      have h := lipschitz_cs_cube n p hp_pos hp_lt_one ψ C hC hLip
        (fun x => harmonicExtensionBool (n := n) (r := r) u x)
        (fun x => harmonicExtensionBool (n := n) (r := r) v x)
      have hsub := harmonicExtension_sub_fun hrn' u v
      have hL2 : cubeL2Sq n p (fun x => harmonicExtensionBool (n := n) (r := r) u x -
            harmonicExtensionBool (n := n) (r := r) v x) =
          gaussianMeanP n p
            (fun x => (harmonicExtension (n := n) (r := r) (fun S => u S - v S) x) ^ 2) := by
        rw [← cubeL2Sq_harmonicExtension_sq_eq_gaussianMeanP (n := n) (r := r)
          (fun S => u S - v S) p hp_pos hp_lt_one]
        unfold harmonicExtensionBool boolToReal
        simp [hsub]
      rw [hL2] at h
      exact h

end

end

end

end Invariance.FKMW
