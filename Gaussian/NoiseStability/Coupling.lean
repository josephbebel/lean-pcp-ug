import Gaussian.NoiseStability.Clamp
import Probability.Average.Basic
import Gaussian.Measure.Mean
import Gaussian.CDF.Basic
import Gaussian.CDF.Interval
import Gaussian.Linear.Form

/-!
# Halfspace measures, distance to `[0, 1]`, and Lipschitz functionals

The Gaussian measure of a halfspace `{∑ aᵢ xᵢ ≥ b}` is `1 - Φ(b/σ)` with `σ² = ∑ aᵢ²`. The file
also defines the distance `distToUnitInterval` to `[0, 1]`, relates it to clamping, and proves the
bound `|E ψ(f) - E ψ(g)| ≤ C ‖f - g‖₂` for a `C`-Lipschitz `ψ`, following
Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*.
-/

open Finset
namespace Gaussian
open Probability

open BigOperators Real MeasureTheory

variable {n r : ℕ}

/-- **Gaussian measure of a halfspace.** If `σ² = ∑ᵢ aᵢ² > 0`, then the standard Gaussian
measure of `{x | ∑ᵢ aᵢ xᵢ ≥ b}` is `1 - Φ(b/σ)`. -/
lemma gaussianMeasure_halfspace_linearForm (n : ℕ) (a : Fin n → ℝ) (b : ℝ)
    (hσ_pos : 0 < ∑ i, (a i)^2) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let σ := Real.sqrt (∑ i, (a i)^2)
    (γn {x | ∑ i, a i * x i ≥ b}).toReal = 1 - stdNormalCDF (b / σ) := by
  intro γn σ
  -- `L(X) = ∑ aᵢ Xᵢ` has law `N(0, σ²)` (`gaussianReal_map_linearForm`); rescale by `1/σ`.
  have hσ_sqrt_pos : 0 < σ := Real.sqrt_pos_of_pos hσ_pos
  have hσ_ne_zero : σ ≠ 0 := ne_of_gt hσ_sqrt_pos

  -- The linear form L
  let L : (Fin n → ℝ) → ℝ := fun x => ∑ i, a i * x i
  have hL_meas : Measurable L := by
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.mul (measurable_pi_apply i)

  -- Rewrite as pushforward measure
  have h_push : γn {x | ∑ i, a i * x i ≥ b} = (γn.map L) (Set.Ici b) := by
    rw [Measure.map_apply hL_meas measurableSet_Ici]
    rfl

  rw [h_push]

  let σ_sq : NNReal := ⟨∑ i, (a i)^2, Finset.sum_nonneg (fun i _ => sq_nonneg (a i))⟩
  have h_law : γn.map L = ProbabilityTheory.gaussianReal 0 σ_sq := gaussianReal_map_linearForm n a
  rw [h_law]

  -- `P(X ≥ b) = P(X/σ ≥ b/σ) = 1 - Φ(b/σ)` for `X ~ N(0, σ²)`, since `X/σ ~ N(0, 1)`.

  have hσ_sq : σ^2 = σ_sq := Real.sq_sqrt (le_of_lt hσ_pos)
  have hσ_sq_nnreal : (σ_sq : ℝ) = σ^2 := hσ_sq.symm

  -- (σ⁻¹)² * σ_sq = 1
  let inv_sq : NNReal := ⟨σ⁻¹^2, sq_nonneg σ⁻¹⟩
  have h_scale_one : inv_sq * σ_sq = 1 := by
    ext
    change ((σ⁻¹) ^ 2 * (σ_sq : ℝ) : ℝ) = 1
    rw [hσ_sq_nnreal, inv_pow]
    field_simp [hσ_ne_zero]

  -- The scaling law: (gaussianReal 0 σ_sq).map (·/σ) = gaussianReal 0 1
  have h_scale_law : (ProbabilityTheory.gaussianReal 0 σ_sq).map (· / σ) =
      ProbabilityTheory.gaussianReal 0 1 := by
    have h := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := σ_sq) σ⁻¹
    simp only [mul_zero] at h
    -- Convert (·/σ) to (σ⁻¹ * ·)
    have h_eq : (· / σ) = (σ⁻¹ * ·) := by ext x; ring
    rw [h_eq, h]
    exact congrArg (ProbabilityTheory.gaussianReal 0) h_scale_one

  -- (gaussianReal 0 σ_sq)(Ici b) = (gaussianReal 0 1)(Ici (b/σ))
  have h_cov : (ProbabilityTheory.gaussianReal 0 σ_sq) (Set.Ici b) =
      (ProbabilityTheory.gaussianReal 0 1) (Set.Ici (b / σ)) := by
    -- The preimage of (·/σ)⁻¹(Ici (b/σ)) = {x | x/σ ≥ b/σ} = {x | x ≥ b} = Ici b
    have h_preimg : (· / σ) ⁻¹' (Set.Ici (b / σ)) = Set.Ici b := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ici]
      constructor
      · intro h
        have : x / σ * σ ≥ b / σ * σ := mul_le_mul_of_nonneg_right h (le_of_lt hσ_sqrt_pos)
        simp only [div_mul_cancel₀ _ hσ_ne_zero] at this
        exact this
      · intro h
        exact div_le_div_of_nonneg_right h (le_of_lt hσ_sqrt_pos)
    calc (ProbabilityTheory.gaussianReal 0 σ_sq) (Set.Ici b)
        = (ProbabilityTheory.gaussianReal 0 σ_sq) ((· / σ) ⁻¹' (Set.Ici (b / σ))) := by
            rw [h_preimg]
      _ = ((ProbabilityTheory.gaussianReal 0 σ_sq).map (· / σ)) (Set.Ici (b / σ)) := by
            rw [Measure.map_apply (measurable_id'.div_const σ) measurableSet_Ici]
      _ = (ProbabilityTheory.gaussianReal 0 1) (Set.Ici (b / σ)) := by rw [h_scale_law]

  rw [congrArg ENNReal.toReal h_cov]
  -- P(X ≥ t) = 1 - Φ(t) for X ~ N(0,1)
  have : MeasureTheory.NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : NNReal) ≠ 0)
  show (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici (b / σ)) = 1 - stdNormalCDF (b / σ)
  have h_Ici_eq_Ioi : (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici (b / σ)) =
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi (b / σ)) := by
    rw [MeasureTheory.measureReal_congr (MeasureTheory.Ioi_ae_eq_Ici.symm)]
  rw [h_Ici_eq_Ioi, stdNormalCDF_Ioi]



/-- The distance from `x` to the unit interval `[0, 1]`, the function `dist_{[0,1]}` of
Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*. It equals `|x - clamp01 x|`
(`distToUnitInterval_eq_abs_sub_clamp`). -/
noncomputable def distToUnitInterval (x : ℝ) : ℝ :=
  if x < 0 then -x
  else if x > 1 then x - 1
  else 0

/-- `distToUnitInterval` is nonnegative. -/
lemma distToUnitInterval_nonneg (x : ℝ) : 0 ≤ distToUnitInterval x := by
  unfold distToUnitInterval
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

/-- `distToUnitInterval x = |x - clamp01 x|`. -/
lemma distToUnitInterval_eq_abs_sub_clamp (x : ℝ) :
    distToUnitInterval x = |x - clamp01 x| := by
  unfold distToUnitInterval clamp01
  split_ifs with h1 h2
  · -- x < 0: dist = -x, clamp = max 0 (min x 1) = 0
    have hmin : min x 1 ≤ 0 := le_trans (min_le_left x 1) (le_of_lt h1)
    simp only [max_eq_left hmin, sub_zero, abs_of_neg h1]
  · -- x ≥ 0, x > 1: dist = x - 1, clamp = max 0 (min x 1) = 1
    push Not at h1
    have hmin : min x 1 = 1 := min_eq_right (le_of_lt h2)
    simp only [hmin, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    rw [abs_of_pos (by linarith)]
  · -- 0 ≤ x ≤ 1: dist = 0, clamp = x
    push Not at h1 h2
    have hmin : min x 1 = x := min_eq_left h2
    simp only [hmin, max_eq_right h1, sub_self, abs_zero]

/-- `distToUnitInterval` is `1`-Lipschitz.

Proof: `clamp01 x` is the point of `[0, 1]` nearest to `x`, so for every `y`,
`d(x) ≤ |x - clamp01 y| ≤ |x - y| + d(y)`. -/
lemma distToUnitInterval_lipschitz : LipschitzWith 1 distToUnitInterval := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rw [distToUnitInterval_eq_abs_sub_clamp, distToUnitInterval_eq_abs_sub_clamp]
  -- `clamp01 w` is the point of `[0, 1]` nearest to `w`.
  have nearest : ∀ w z, 0 ≤ z → z ≤ 1 → |w - clamp01 w| ≤ |w - z| := by
    intro w z hz0 hz1
    unfold clamp01
    by_cases hw0 : w < 0
    · -- w < 0: clamp01 w = 0
      have hmin : min w 1 ≤ 0 := le_trans (min_le_left w 1) (le_of_lt hw0)
      simp only [max_eq_left hmin, sub_zero]
      have hwz : w - z ≤ w := by linarith
      have h1 : |w| = -w := abs_of_neg hw0
      have h2 : -w ≤ z - w := by linarith
      have h3 : z - w ≤ |z - w| := le_abs_self _
      have h4 : |z - w| = |w - z| := abs_sub_comm _ _
      linarith
    · push Not at hw0
      by_cases hw1 : w > 1
      · -- w > 1: clamp01 w = 1
        have hmin : min w 1 = 1 := min_eq_right (le_of_lt hw1)
        simp only [hmin, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
        have hwz : w - z ≥ w - 1 := by linarith
        have h1 : |w - 1| = w - 1 := abs_of_pos (by linarith)
        have h2 : w - 1 ≤ w - z := by linarith
        have h3 : w - z ≤ |w - z| := le_abs_self _
        linarith
      · -- 0 ≤ w ≤ 1: clamp01 w = w
        push Not at hw1
        have hmin : min w 1 = w := min_eq_left hw1
        simp only [hmin, max_eq_right hw0, sub_self, abs_zero, abs_nonneg]
  have hxy : |x - clamp01 x| - |y - clamp01 y| ≤ |x - y| := by
    have h1 : |x - clamp01 x| ≤ |x - clamp01 y| :=
      nearest x (clamp01 y) (clamp01_bounded y).1 (clamp01_bounded y).2
    have h2 : |x - clamp01 y| ≤ |x - y| + |y - clamp01 y| := by
      have : x - clamp01 y = (x - y) + (y - clamp01 y) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith
  have hyx : |y - clamp01 y| - |x - clamp01 x| ≤ |x - y| := by
    have h1 : |y - clamp01 y| ≤ |y - clamp01 x| :=
      nearest y (clamp01 x) (clamp01_bounded x).1 (clamp01_bounded x).2
    have h2 : |y - clamp01 x| ≤ |y - x| + |x - clamp01 x| := by
      have : y - clamp01 x = (y - x) + (x - clamp01 x) := by ring
      rw [this]
      exact abs_add_le _ _
    have h3 : |y - x| = |x - y| := abs_sub_comm _ _
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hxy, hyx⟩

/-- The Gaussian `L¹` distance between `f` and its clamp equals the expected distance of `f` to
`[0, 1]`: `E[|f - clamp f|] = E[dist_{[0,1]}(f)]`. This is the identity used just before
equation (3) in the proof of Majority is Stablest of Filmus–Kindler–Mossel–Wimmer
(*Invariance principle on the slice*). -/
lemma clamp_l1_diff_eq_distToInterval {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    gaussianMean n (fun x => |f x - clampFunction f x|) =
    gaussianMean n (fun x => distToUnitInterval (f x)) := by
  congr 1
  ext x
  unfold clampFunction
  rw [distToUnitInterval_eq_abs_sub_clamp]

/-- **Lipschitz functional bound** (Section 3 of Filmus–Kindler–Mossel–Wimmer, *Invariance
principle on the slice*). For a `C`-Lipschitz `ψ : ℝ → ℝ` and functions `f`, `g` on a finite
nonempty type with the uniform measure, `|E[ψ(f)] - E[ψ(g)]| ≤ C ‖f - g‖₂`.

Proof: `|E ψ(f) - E ψ(g)| ≤ E|ψ(f) - ψ(g)| ≤ C E|f - g| ≤ C ‖f - g‖₂`, the last step by
Cauchy–Schwarz. -/
lemma lipschitz_expectation_bound {α : Type*} [Fintype α] [Nonempty α]
    (ψ : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hψ : LipschitzWith ⟨C, hC⟩ ψ)
    (f g : α → ℝ) :
    |avg (ψ ∘ f) - avg (ψ ∘ g)| ≤ C * Real.sqrt (avg (fun x => (f x - g x)^2)) := by
  unfold avg
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_nonneg : (0 : ℝ) ≤ Fintype.card α := le_of_lt hcard_pos
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hcard_pos
  -- Step 1: |E[ψ(f)] - E[ψ(g)]| ≤ E[|ψ(f) - ψ(g)|] by triangle inequality
  have h1 : |(∑ x : α, (ψ ∘ f) x) / Fintype.card α - (∑ x : α, (ψ ∘ g) x) / Fintype.card α|
          ≤ (∑ x : α, |ψ (f x) - ψ (g x)|) / Fintype.card α := by
    rw [← sub_div, abs_div, abs_of_pos hcard_pos]
    apply div_le_div_of_nonneg_right _ hcard_nonneg
    rw [← Finset.sum_sub_distrib]
    simp only [Function.comp_apply]
    exact Finset.abs_sum_le_sum_abs (fun x => ψ (f x) - ψ (g x)) Finset.univ
  -- Step 2: E[|ψ(f) - ψ(g)|] ≤ C · E[|f - g|] by Lipschitz
  have h2 : (∑ x : α, |ψ (f x) - ψ (g x)|) / Fintype.card α
          ≤ C * ((∑ x : α, |f x - g x|) / Fintype.card α) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hcard_nonneg
    calc ∑ x : α, |ψ (f x) - ψ (g x)|
        ≤ ∑ x : α, C * |f x - g x| := by
          apply Finset.sum_le_sum
          intro x _
          have := hψ.dist_le_mul (f x) (g x)
          simp only [Real.dist_eq] at this
          exact this
      _ = C * ∑ x : α, |f x - g x| := by rw [← Finset.mul_sum]
  -- Step 3: E[|f - g|] ≤ √E[(f - g)²] by Cauchy-Schwarz
  have h3 : (∑ x : α, |f x - g x|) / Fintype.card α
          ≤ Real.sqrt ((∑ x : α, (f x - g x)^2) / Fintype.card α) := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (Fintype.card α) := Real.sqrt_nonneg _
    have hsqrt_ne : Real.sqrt (Fintype.card α) ≠ 0 := Real.sqrt_ne_zero'.mpr hcard_pos
    rw [Real.sqrt_div' _ hcard_nonneg, div_le_div_iff₀ hcard_pos (Real.sqrt_pos.mpr hcard_pos)]
    -- Cauchy-Schwarz: (∑ 1·|f-g|)² ≤ (∑ 1²)(∑ |f-g|²) = n · ∑|f-g|²
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : α => (1 : ℝ)) (fun x => |f x - g x|)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, one_mul, sq_abs] at cs
    have cs_clean : (∑ x : α, |f x - g x|)^2 ≤ (Fintype.card α : ℝ) * ∑ x : α, (f x - g x)^2 := by
      simp only [nsmul_eq_mul, mul_one] at cs; exact cs
    have cs' : ∑ x : α, |f x - g x| ≤ Real.sqrt (Fintype.card α) * Real.sqrt (∑ x : α, (f x - g x)^2) := by
      have h2 : Real.sqrt ((∑ x : α, |f x - g x|)^2) ≤
                Real.sqrt ((Fintype.card α : ℝ) * ∑ x : α, (f x - g x)^2) :=
        Real.sqrt_le_sqrt cs_clean
      rw [Real.sqrt_sq (Finset.sum_nonneg (fun x _ => abs_nonneg _)),
          Real.sqrt_mul hcard_nonneg] at h2
      exact h2
    calc (∑ x : α, |f x - g x|) * Real.sqrt ↑(Fintype.card α)
        ≤ Real.sqrt ↑(Fintype.card α) * Real.sqrt (∑ x : α, (f x - g x)^2) *
          Real.sqrt ↑(Fintype.card α) := by
          apply mul_le_mul_of_nonneg_right cs' hsqrt_nonneg
      _ = Real.sqrt (∑ x : α, (f x - g x)^2) * (Real.sqrt ↑(Fintype.card α) * Real.sqrt ↑(Fintype.card α)) := by ring
      _ = Real.sqrt (∑ x : α, (f x - g x)^2) * ↑(Fintype.card α) := by
          congr 1; exact Real.mul_self_sqrt hcard_nonneg
  calc |(∑ x : α, (ψ ∘ f) x) / ↑(Fintype.card α) - (∑ x : α, (ψ ∘ g) x) / ↑(Fintype.card α)|
      ≤ (∑ x : α, |ψ (f x) - ψ (g x)|) / Fintype.card α := h1
    _ ≤ C * ((∑ x : α, |f x - g x|) / Fintype.card α) := h2
    _ ≤ C * Real.sqrt ((∑ x : α, (f x - g x)^2) / Fintype.card α) := by
        apply mul_le_mul_of_nonneg_left h3 hC


end Gaussian
