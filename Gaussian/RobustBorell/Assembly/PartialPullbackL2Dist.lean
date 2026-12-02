import Gaussian.RobustBorell.Section6.PartialPullback
import Gaussian.NoiseOp.Semigroup
import Gaussian.NoiseOp.Linear
import Gaussian.NoiseOp.StronglyMeasurable
import Gaussian.OU.Range
import Gaussian.RobustBorell.NearOpt.Defs
import Gaussian.OU.Measurable
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds

/-!
# Partial pull-back for `l2Dist` with a fixed time shift

This module states the partial pull-back lemma (Lemma 4.6) of Mossel–Neeman, *Robust
optimality of Gaussian noise stability*, in the form used in the last step of the proof for sets:

If `tBase < t₀ ≤ (1+α) tBase`, `s ≥ 0` and `f, g` take values in `[0,1]`, then the base-time
distance `‖P_{tBase} f - P_{tBase+s} g‖₂` is at most the `1/(1+α)`-th power of the shifted
distance `‖P_{t₀} f - P_{t₀+s} g‖₂`.

The proof applies `Section6.ornsteinUhlenbeck'_partial_pullback_l2sq` to the difference
`h = f - P_s g` and uses the Ornstein–Uhlenbeck semigroup identity `P_t (P_s g) = P_{t+s} g`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace BorellTex
open ForMathlib

/-- `P_0 f = f`. -/
lemma ornsteinUhlenbeck'_at_zero
    (f : (Fin n → ℝ) → ℝ) :
    ornsteinUhlenbeck' n 0 f = f := by
  funext x
  unfold ornsteinUhlenbeck' gaussianNoiseOp
  simp only [neg_zero, Real.exp_zero, one_pow, sub_self, Real.sqrt_zero]
  have h_simp : ∀ z : Fin n → ℝ, (fun i => 1 * x i + 0 * z i) = x := fun z => by
    ext i
    ring
  simp_rw [h_simp]
  have : MeasureTheory.IsProbabilityMeasure (gaussianPi n) := by infer_instance
  simp [MeasureTheory.integral_const]

lemma integrable_affine_comp_of_measurable_bdd
    (ρ : ℝ) (x : Fin n → ℝ) (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u) (hu_bdd : ∃ M : ℝ, ∀ y, |u y| ≤ M) :
    MeasureTheory.Integrable
        (fun z : Fin n → ℝ => u (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i))
        (gaussianPi n) := by
  rcases hu_bdd with ⟨M, hM⟩
  have haff :
      Measurable (fun z : Fin n → ℝ => fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) := by
    classical
    refine (measurable_pi_iff.2 ?_)
    intro i
    have hz : Measurable fun z : Fin n → ℝ => z i := measurable_pi_apply i
    have hmul : Measurable fun z : Fin n → ℝ => Real.sqrt (1 - ρ ^ 2) * z i :=
      measurable_const.mul hz
    exact measurable_const.add hmul
  have hcomp :
      Measurable
        (fun z : Fin n → ℝ => u (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)) :=
    hu_meas.comp haff
  refine MeasureTheory.Integrable.of_bound hcomp.aestronglyMeasurable (C := M) ?_
  refine ae_of_all _ ?_
  intro z
  have : |u (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)| ≤ M := hM _
  simpa [Real.norm_eq_abs] using this

/-- `P_t` is linear on bounded measurable functions: `P_t (f₁ - f₂) = P_t f₁ - P_t f₂`. -/
lemma ornsteinUhlenbeck'_sub_of_measurable_bdd
    (t : ℝ)
    (f₁ f₂ : (Fin n → ℝ) → ℝ)
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hf₁_bdd : ∃ M : ℝ, ∀ x, |f₁ x| ≤ M) (hf₂_bdd : ∃ M : ℝ, ∀ x, |f₂ x| ≤ M) :
    ornsteinUhlenbeck' n t (fun x => f₁ x - f₂ x) =
      fun x => ornsteinUhlenbeck' n t f₁ x - ornsteinUhlenbeck' n t f₂ x := by
  funext x
  unfold ornsteinUhlenbeck'
  have hf₁_int :=
    integrable_affine_comp_of_measurable_bdd (n := n) (ρ := Real.exp (-t)) (x := x)
      (u := f₁) hf₁_meas hf₁_bdd
  have hf₂_int :=
    integrable_affine_comp_of_measurable_bdd (n := n) (ρ := Real.exp (-t)) (x := x)
      (u := f₂) hf₂_meas hf₂_bdd
  have hlin :=
    gaussianNoiseOp_linear n (Real.exp (-t)) (1 : ℝ) (-1 : ℝ)
      (f₁ := f₁) (f₂ := f₂) (x := x) hf₁_int hf₂_int
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using hlin

/-- The Ornstein–Uhlenbeck semigroup property `P_t (P_s f) = P_{t+s} f` for `t, s > 0` and
bounded measurable `f`. -/
lemma ornsteinUhlenbeck'_semigroup_of_sq_lt_one
    (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    ornsteinUhlenbeck' n t (ornsteinUhlenbeck' n s f) =
      ornsteinUhlenbeck' n (t + s) f := by
  have hρ₁ : (Real.exp (-t)) ^ 2 < 1 := by
    have h1 : Real.exp (-t) < 1 := by
      have : (-t) < 0 := by linarith
      exact Real.exp_lt_one_iff.2 this
    have hle : Real.exp (-t) ≤ 1 := le_of_lt h1
    have hnonneg : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have hsq_le : (Real.exp (-t)) ^ 2 ≤ Real.exp (-t) := by
      have := mul_le_mul_of_nonneg_left hle hnonneg
      simpa [pow_two, mul_assoc] using this
    exact lt_of_le_of_lt hsq_le h1
  have hρ₂ : (Real.exp (-s)) ^ 2 < 1 := by
    have h1 : Real.exp (-s) < 1 := by
      have : (-s) < 0 := by linarith
      exact Real.exp_lt_one_iff.2 this
    have hle : Real.exp (-s) ≤ 1 := le_of_lt h1
    have hnonneg : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
    have hsq_le : (Real.exp (-s)) ^ 2 ≤ Real.exp (-s) := by
      have := mul_le_mul_of_nonneg_left hle hnonneg
      simpa [pow_two, mul_assoc] using this
    exact lt_of_le_of_lt hsq_le h1
  have hsg :=
    Gaussian.gaussianNoiseOp_semigroup_of_sq_lt_one (n := n)
      (ρ₁ := Real.exp (-t)) (ρ₂ := Real.exp (-s)) hρ₁ hρ₂
      (f := f) hf_meas hf_bdd
  -- Rewrite `exp (-(t+s))` as `exp(-t) * exp(-s)`.
  have hcoef : Real.exp (-t) * Real.exp (-s) = Real.exp (-(t + s)) := by
    calc
      Real.exp (-t) * Real.exp (-s) = Real.exp (-t + -s) := (Real.exp_add (-t) (-s)).symm
      _ = Real.exp (-(t + s)) := by ring_nf
  funext x
  -- Unfold O-U and apply the `ρ`-semigroup.
  change
    gaussianNoiseOp n (Real.exp (-t)) (gaussianNoiseOp n (Real.exp (-s)) f) x =
      gaussianNoiseOp n (Real.exp (-(t + s))) f x
  simpa [hcoef] using congrArg (fun F => F x) hsg

/-- The squared Gaussian `L²` distance is the Gaussian mean of `(f - g)²`. -/
lemma l2Dist_sq_eq_gaussianMean_sub_sq
    (f g : (Fin n → ℝ) → ℝ) :
    (l2Dist (n := n) f g) ^ 2 = gaussianMean n (fun x => (f x - g x) ^ 2) := by
  have h :
      l2Dist (n := n) f g =
        Real.sqrt (gaussianMean n (fun x => (f x - g x) ^ 2)) := by
    unfold l2Dist gaussianL2Distance' gaussianMean _root_.gaussianMean
    rfl
  have hnonneg :
      0 ≤ gaussianMean n (fun x => (f x - g x) ^ 2) := by
    unfold gaussianMean
    refine MeasureTheory.integral_nonneg ?_
    intro x
    exact sq_nonneg _
  calc
    (l2Dist (n := n) f g) ^ 2 =
        (Real.sqrt (gaussianMean n (fun x => (f x - g x) ^ 2))) ^ 2 := by
          simp [h]
    _ = gaussianMean n (fun x => (f x - g x) ^ 2) := by
          simpa using Real.sq_sqrt hnonneg

/-- Partial pull-back with a time shift: for `[0,1]`-valued measurable `f, g`, `s ≥ 0` and
`0 < tBase < t₀ ≤ (1+α) tBase` with `α > 0`,
`‖P_{tBase} f - P_{tBase+s} g‖₂ ≤ ‖P_{t₀} f - P_{t₀+s} g‖₂ ^ (1/(1+α))`. -/
lemma l2Dist_partial_pullback_shift_of_range01
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    {tBase t₀ s α : ℝ} (hs : 0 ≤ s)
    (htBase : 0 < tBase) (ht0 : 0 < t₀) (htBt0 : tBase < t₀)
    (hα : 0 < α) (ht0_le : t₀ ≤ (1 + α) * tBase) :
    l2Dist (ornsteinUhlenbeck' n tBase f) (ornsteinUhlenbeck' n (tBase + s) g) ≤
        (l2Dist (ornsteinUhlenbeck' n t₀ f) (ornsteinUhlenbeck' n (t₀ + s) g)) ^ (1 / (1 + α)) := by
  -- Define `h = f - P_s g`, so `P_t h = P_t f - P_{t+s} g`.
  let hfun : (Fin n → ℝ) → ℝ := fun x => f x - ornsteinUhlenbeck' n s g x
  have hh_meas : Measurable hfun :=
    hf_meas.sub (measurable_ornsteinUhlenbeck' (n := n) (t := s) (f := g) hg_meas)
  have hh_bdd1 : ∀ x, |hfun x| ≤ 1 := by
    intro x
    have hPs01 : ∀ y, 0 ≤ ornsteinUhlenbeck' n s g y ∧ ornsteinUhlenbeck' n s g y ≤ 1 :=
      fun y => ornsteinUhlenbeck'_range_01 (n := n) (f := g) (t := s) (hf := hg01) y
    simpa [hfun] using
      abs_sub_le_one_of_zero_le_le_one
        (hf01 x).1 (hf01 x).2 (hPs01 x).1 (hPs01 x).2
  have hh_bdd : ∃ M : ℝ, ∀ x, |hfun x| ≤ M := ⟨1, hh_bdd1⟩
  have hh_L2 : MeasureTheory.MemLp hfun 2 (gaussianPi n) :=
    MeasureTheory.MemLp.of_bound hh_meas.aestronglyMeasurable (C := (1 : ℝ)) (by
      refine ae_of_all _ ?_
      intro x
      simpa [Real.norm_eq_abs] using hh_bdd1 x)

  have hsemBase :
      ornsteinUhlenbeck' n tBase (ornsteinUhlenbeck' n s g) =
        ornsteinUhlenbeck' n (tBase + s) g := by
    by_cases hs0 : s = 0
    · subst hs0
      -- `P_0 g = g`.
      have h0 : ornsteinUhlenbeck' n 0 g = g := ornsteinUhlenbeck'_at_zero (n := n) g
      simp [h0, add_zero]
    · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M := by
        refine ⟨1, ?_⟩
        intro x
        have hx := hg01 x
        refine abs_le.2 ?_
        exact ⟨by linarith [hx.1], hx.2⟩
      exact ornsteinUhlenbeck'_semigroup_of_sq_lt_one (n := n)
        (t := tBase) (s := s) htBase hspos g hg_meas hg_bdd
  have hsem0 :
      ornsteinUhlenbeck' n t₀ (ornsteinUhlenbeck' n s g) =
        ornsteinUhlenbeck' n (t₀ + s) g := by
    by_cases hs0 : s = 0
    · subst hs0
      have h0 : ornsteinUhlenbeck' n 0 g = g := ornsteinUhlenbeck'_at_zero (n := n) g
      simp [h0, add_zero]
    · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M := by
        refine ⟨1, ?_⟩
        intro x
        have hx := hg01 x
        refine abs_le.2 ?_
        exact ⟨by linarith [hx.1], hx.2⟩
      exact ornsteinUhlenbeck'_semigroup_of_sq_lt_one (n := n)
        (t := t₀) (s := s) ht0 hspos g hg_meas hg_bdd

  -- Apply partial pull-back to the squared norms.
  have hpull :=
    Section6.ornsteinUhlenbeck'_partial_pullback_l2sq (n := n)
      (h := hfun) hh_meas hh_bdd hh_L2 (ht := htBase) (hts := htBt0)
  -- Bound `E[h^2] ≤ 1` from `|h| ≤ 1`.
  have hEh_le : gaussianMean n (fun x => (hfun x) ^ 2) ≤ 1 := by
    have hmeas_sq : Measurable fun x => (hfun x) ^ 2 := hh_meas.pow_const 2
    have hsq_int : MeasureTheory.Integrable (fun x => (hfun x) ^ 2) (gaussianPi n) := by
      refine MeasureTheory.Integrable.of_bound hmeas_sq.aestronglyMeasurable (C := (1 : ℝ)) ?_
      refine ae_of_all _ ?_
      intro x
      have hx : |hfun x| ≤ 1 := hh_bdd1 x
      have hx' : |(hfun x) ^ 2| ≤ (1 : ℝ) := by
        have hx2 : |hfun x| * |hfun x| ≤ (1 : ℝ) * 1 := by
          exact mul_le_mul hx hx (abs_nonneg _) (by positivity)
        have hx2' : |hfun x| ^ 2 ≤ (1 : ℝ) ^ 2 := by
          simpa [pow_two] using hx2
        simpa [abs_pow] using hx2'
      simpa [Real.norm_eq_abs] using hx'
    have hle_ae : (fun x => (hfun x) ^ 2) ≤ᵐ[gaussianPi n] fun _ => (1 : ℝ) := by
      refine ae_of_all _ ?_
      intro x
      have hx : |hfun x| ≤ 1 := hh_bdd1 x
      have hx2 : |(hfun x) ^ 2| ≤ (1 : ℝ) := by
        have hx2' : |hfun x| * |hfun x| ≤ (1 : ℝ) * 1 := by
          exact mul_le_mul hx hx (abs_nonneg _) (by positivity)
        have hx2'' : |hfun x| ^ 2 ≤ (1 : ℝ) ^ 2 := by
          simpa [pow_two] using hx2'
        simpa [abs_pow] using hx2''
      have hx2'' : (hfun x) ^ 2 ≤ (1 : ℝ) := by
        simpa [abs_of_nonneg (sq_nonneg (hfun x))] using hx2
      simpa using hx2''
    have hone_int : MeasureTheory.Integrable (fun _x => (1 : ℝ)) (gaussianPi n) := integrable_const _
    have hmean_le : gaussianMean n (fun x => (hfun x) ^ 2) ≤ gaussianMean n (fun _x => (1 : ℝ)) := by
      unfold gaussianMean
      exact MeasureTheory.integral_mono_ae hsq_int hone_int hle_ae
    have : MeasureTheory.IsProbabilityMeasure (gaussianPi n) := by infer_instance
    have hone : gaussianMean n (fun _x => (1 : ℝ)) = 1 := by
      simp
    exact hmean_le.trans_eq hone

  -- Rewrite the squared norms as `l2Dist^2` and finish.
  have hbase_sq :
      gaussianMean n (fun x => (ornsteinUhlenbeck' n tBase hfun x) ^ 2) =
        (l2Dist (n := n)
          (ornsteinUhlenbeck' n tBase f)
          (ornsteinUhlenbeck' n (tBase + s) g)) ^ 2 := by
    -- Expand `P_t h = P_t f - P_{t+s} g`.
    have : (fun x => ornsteinUhlenbeck' n tBase hfun x) =
        fun x => ornsteinUhlenbeck' n tBase f x - ornsteinUhlenbeck' n (tBase + s) g x := by
      funext x
      have hf_bdd : ∃ M : ℝ, ∀ y, |f y| ≤ M := by
        refine ⟨1, ?_⟩
        intro y
        have hy := hf01 y
        exact abs_le.2 ⟨by linarith [hy.1], hy.2⟩
      have hPs_meas : Measurable (ornsteinUhlenbeck' n s g) :=
        measurable_ornsteinUhlenbeck' (n := n) (t := s) (f := g) hg_meas
      have hPs_bdd : ∃ M : ℝ, ∀ y, |ornsteinUhlenbeck' n s g y| ≤ M := by
        refine ⟨1, ?_⟩
        intro y
        have hy := ornsteinUhlenbeck'_range_01 (n := n) (f := g) (t := s) (hf := hg01) y
        exact abs_le.2 ⟨by linarith [hy.1], hy.2⟩
      have hsub :=
        congrArg (fun F => F x)
          (ornsteinUhlenbeck'_sub_of_measurable_bdd (n := n) (t := tBase)
            (f₁ := f) (f₂ := ornsteinUhlenbeck' n s g)
            hf_meas hPs_meas hf_bdd hPs_bdd)
      have hsem_x : ornsteinUhlenbeck' n tBase (ornsteinUhlenbeck' n s g) x =
          ornsteinUhlenbeck' n (tBase + s) g x := by
        simpa using congrArg (fun F => F x) hsemBase
      simpa [hfun, hsem_x] using hsub
    have hsq := (l2Dist_sq_eq_gaussianMean_sub_sq (n := n)
      (f := ornsteinUhlenbeck' n tBase f) (g := ornsteinUhlenbeck' n (tBase + s) g)).symm
    simpa [this] using hsq

  have ht0_sq :
      gaussianMean n (fun x => (ornsteinUhlenbeck' n t₀ hfun x) ^ 2) =
        (l2Dist (n := n)
          (ornsteinUhlenbeck' n t₀ f)
          (ornsteinUhlenbeck' n (t₀ + s) g)) ^ 2 := by
    have : (fun x => ornsteinUhlenbeck' n t₀ hfun x) =
        fun x => ornsteinUhlenbeck' n t₀ f x - ornsteinUhlenbeck' n (t₀ + s) g x := by
      funext x
      have hf_bdd : ∃ M : ℝ, ∀ y, |f y| ≤ M := by
        refine ⟨1, ?_⟩
        intro y
        have hy := hf01 y
        exact abs_le.2 ⟨by linarith [hy.1], hy.2⟩
      have hPs_meas : Measurable (ornsteinUhlenbeck' n s g) :=
        measurable_ornsteinUhlenbeck' (n := n) (t := s) (f := g) hg_meas
      have hPs_bdd : ∃ M : ℝ, ∀ y, |ornsteinUhlenbeck' n s g y| ≤ M := by
        refine ⟨1, ?_⟩
        intro y
        have hy := ornsteinUhlenbeck'_range_01 (n := n) (f := g) (t := s) (hf := hg01) y
        exact abs_le.2 ⟨by linarith [hy.1], hy.2⟩
      have hsub :=
        congrArg (fun F => F x)
          (ornsteinUhlenbeck'_sub_of_measurable_bdd (n := n) (t := t₀)
            (f₁ := f) (f₂ := ornsteinUhlenbeck' n s g)
            hf_meas hPs_meas hf_bdd hPs_bdd)
      have hsem_x : ornsteinUhlenbeck' n t₀ (ornsteinUhlenbeck' n s g) x =
          ornsteinUhlenbeck' n (t₀ + s) g x := by
        simpa using congrArg (fun F => F x) hsem0
      simpa [hfun, hsem_x] using hsub
    have hsq := (l2Dist_sq_eq_gaussianMean_sub_sq (n := n)
      (f := ornsteinUhlenbeck' n t₀ f) (g := ornsteinUhlenbeck' n (t₀ + s) g)).symm
    simpa [this] using hsq

  -- Replace the `E[h^2]` factor by `≤ 1`.
  have hpull' :
      gaussianMean n (fun x => (ornsteinUhlenbeck' n tBase hfun x) ^ 2) ≤
        (gaussianMean n (fun x => (ornsteinUhlenbeck' n t₀ hfun x) ^ 2)) ^ (tBase / t₀) := by
    have hEh_nonneg : 0 ≤ gaussianMean n (fun x => (hfun x) ^ 2) := by
      unfold gaussianMean
      refine MeasureTheory.integral_nonneg ?_
      intro x
      exact sq_nonneg _
    have hpow_nonneg : 0 ≤ (1 - tBase / t₀ : ℝ) := by
      have : tBase / t₀ ≤ 1 := by
        have ht0_pos : 0 < t₀ := ht0
        exact (div_le_one ht0_pos).2 (le_of_lt htBt0)
      linarith
    have hfactor_le :
        (gaussianMean n (fun x => (hfun x) ^ 2)) ^ (1 - tBase / t₀) ≤ 1 := by
      -- `E[h^2] ≤ 1` and exponent `≥ 0`.
      exact (Real.rpow_le_one (by linarith) (by linarith [hEh_le]) hpow_nonneg)
    -- Multiply by the bound.
    have := le_trans hpull (by
      have h := mul_le_mul_of_nonneg_left hfactor_le (by
        have : 0 ≤ (gaussianMean n (fun x => (ornsteinUhlenbeck' n t₀ hfun x) ^ 2)) ^ (tBase / t₀) :=
          Real.rpow_nonneg (by
            unfold gaussianMean
            refine MeasureTheory.integral_nonneg ?_
            intro x
            exact sq_nonneg _) _
        exact this)
      simpa [mul_assoc, mul_left_comm, mul_comm] using h)
    -- `x * y ≤ x` when `y ≤ 1` and `x ≥ 0`.
    simpa [mul_assoc] using this

  -- Take square roots and compare exponents.
  have hbase_le_rpow :
      l2Dist (n := n) (ornsteinUhlenbeck' n tBase f) (ornsteinUhlenbeck' n (tBase + s) g) ≤
        (l2Dist (n := n) (ornsteinUhlenbeck' n t₀ f) (ornsteinUhlenbeck' n (t₀ + s) g)) ^ (tBase / t₀) := by
    -- `sqrt` both sides of the squared inequality, then simplify the RHS via `rpow_mul`.
    have hsq :
        (l2Dist (n := n) (ornsteinUhlenbeck' n tBase f) (ornsteinUhlenbeck' n (tBase + s) g)) ^ 2 ≤
          ((l2Dist (n := n) (ornsteinUhlenbeck' n t₀ f) (ornsteinUhlenbeck' n (t₀ + s) g)) ^ 2) ^ (tBase / t₀) := by
      simpa [hbase_sq, ht0_sq] using hpull'
    set a : ℝ :=
      l2Dist (n := n) (ornsteinUhlenbeck' n tBase f) (ornsteinUhlenbeck' n (tBase + s) g)
    set b : ℝ :=
      l2Dist (n := n) (ornsteinUhlenbeck' n t₀ f) (ornsteinUhlenbeck' n (t₀ + s) g)
    have ha : 0 ≤ a := by
      simpa [a] using gaussianL2Distance'_nonneg (n := n)
        (f := ornsteinUhlenbeck' n tBase f) (g := ornsteinUhlenbeck' n (tBase + s) g)
    have hb : 0 ≤ b := by
      simpa [b] using gaussianL2Distance'_nonneg (n := n)
        (f := ornsteinUhlenbeck' n t₀ f) (g := ornsteinUhlenbeck' n (t₀ + s) g)
    have hsqrt := Real.sqrt_le_sqrt hsq
    -- Rewrite `√(a^2) = a`.
    have hleft : Real.sqrt (a ^ 2) = a := by
      simp [Real.sqrt_sq_eq_abs, abs_of_nonneg ha]
    -- Rewrite `√((b^2)^r) = b^r` for `r = tBase/t₀`.
    have hright :
        Real.sqrt ((b ^ 2) ^ (tBase / t₀)) = b ^ (tBase / t₀) := by
      have hb2 : 0 ≤ (b ^ 2 : ℝ) := sq_nonneg b
      -- `√x = x^(1/2)` and `(x^y)^(1/2) = x^(y*(1/2))`.
      calc
        Real.sqrt ((b ^ 2) ^ (tBase / t₀)) = ((b ^ 2) ^ (tBase / t₀)) ^ (1 / 2 : ℝ) := by
          simp [Real.sqrt_eq_rpow]
        _ = (b ^ 2) ^ ((tBase / t₀) * (1 / 2 : ℝ)) := by
          simpa [mul_assoc] using (Real.rpow_mul hb2 (tBase / t₀) (1 / 2 : ℝ)).symm
        _ = (b ^ (2 : ℝ)) ^ ((tBase / t₀) * (1 / 2 : ℝ)) := by
          simp
        _ = b ^ ((2 : ℝ) * ((tBase / t₀) * (1 / 2 : ℝ))) := by
          simpa [mul_assoc] using (Real.rpow_mul hb (2 : ℝ) ((tBase / t₀) * (1 / 2 : ℝ))).symm
        _ = b ^ (tBase / t₀) := by
          have hexp : (2 : ℝ) * ((tBase / t₀) * (1 / 2 : ℝ)) = tBase / t₀ := by
            calc
              (2 : ℝ) * ((tBase / t₀) * (1 / 2 : ℝ)) =
                  (tBase / t₀) * ((2 : ℝ) * (1 / 2 : ℝ)) := by ring
              _ = tBase / t₀ := by simp
          rw [hexp]
    -- Conclude from `√(a^2) ≤ √((b^2)^r)`.
    have : a ≤ b ^ (tBase / t₀) := by
      simpa [a, b, hleft, hright] using hsqrt
    simpa [a, b] using this

  -- Compare `tBase/t₀` with `1/(1+α)` on `[0,1]` via monotonicity in the exponent.
  have hExp_le : (1 / (1 + α) : ℝ) ≤ tBase / t₀ := by
    -- From `t₀ ≤ (1+α) tBase`.
    have ht0_pos : 0 < t₀ := ht0
    have htBase_pos : 0 < tBase := htBase
    have h : t₀ / tBase ≤ 1 + α := by
      have := (div_le_iff₀ htBase_pos).2 ht0_le
      simpa [div_eq_mul_inv, mul_assoc] using this
    have ht0tBase_pos : 0 < (t₀ / tBase : ℝ) := div_pos ht0_pos htBase_pos
    -- `a ≤ b` implies `1/b ≤ 1/a` for `0 < a`.
    have hinv : (1 / (1 + α) : ℝ) ≤ 1 / (t₀ / tBase) := by
      have : 0 < (1 + α : ℝ) := by linarith
      simpa [one_div] using (one_div_le_one_div_of_le ht0tBase_pos h)
    have : (1 / (t₀ / tBase) : ℝ) = tBase / t₀ := by
      field_simp [ne_of_gt ht0_pos, ne_of_gt htBase_pos]
    simpa [this] using hinv

  have hL2_nonneg :
      0 ≤ l2Dist (n := n) (ornsteinUhlenbeck' n t₀ f) (ornsteinUhlenbeck' n (t₀ + s) g) :=
    gaussianL2Distance'_nonneg _ _ _
  have hL2_le_one :
      l2Dist (n := n) (ornsteinUhlenbeck' n t₀ f) (ornsteinUhlenbeck' n (t₀ + s) g) ≤ 1 := by
    have hPt01_f : ∀ x,
        0 ≤ ornsteinUhlenbeck' n t₀ f x ∧ ornsteinUhlenbeck' n t₀ f x ≤ 1 :=
      fun x => ornsteinUhlenbeck'_range_01 (n := n) (f := f) (t := t₀) (hf := hf01) x
    have hPt01_g : ∀ x,
        0 ≤ ornsteinUhlenbeck' n (t₀ + s) g x ∧ ornsteinUhlenbeck' n (t₀ + s) g x ≤ 1 :=
      fun x => ornsteinUhlenbeck'_range_01 (n := n) (f := g) (t := t₀ + s) (hf := hg01) x
    have hmeas_f : Measurable (ornsteinUhlenbeck' n t₀ f) :=
      measurable_ornsteinUhlenbeck' (n := n) (t := t₀) (f := f) hf_meas
    have hmeas_g : Measurable (ornsteinUhlenbeck' n (t₀ + s) g) :=
      measurable_ornsteinUhlenbeck' (n := n) (t := t₀ + s) (f := g) hg_meas
    simpa [l2Dist] using
      gaussianL2Distance'_le_one_of_range01 (n := n)
        (g := ornsteinUhlenbeck' n t₀ f) (h := ornsteinUhlenbeck' n (t₀ + s) g)
        (hg01 := hPt01_f) (hh01 := hPt01_g) hmeas_f hmeas_g

  have hpow_le :
      (l2Dist (n := n) (ornsteinUhlenbeck' n t₀ f) (ornsteinUhlenbeck' n (t₀ + s) g)) ^ (tBase / t₀) ≤
        (l2Dist (n := n) (ornsteinUhlenbeck' n t₀ f) (ornsteinUhlenbeck' n (t₀ + s) g)) ^ (1 / (1 + α)) := by
    -- On `[0,1]`, `x^a` is antitone in `a`.
    have hExp_nonneg : (0 : ℝ) ≤ (1 / (1 + α) : ℝ) := by
      have : 0 < (1 + α : ℝ) := by linarith
      exact (one_div_pos.2 this).le
    exact Real.rpow_le_rpow_of_exponent_ge' hL2_nonneg hL2_le_one hExp_nonneg hExp_le

  exact le_trans hbase_le_rpow hpow_le

end BorellTex

end

end Gaussian.RobustBorell
