import Slice.Harmonic.Gaussian.Measure
import Probability.Average.Basic
open Finset

namespace Invariance.FKMW
open Probability Slice

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

/-!
# Reduction from a Lipschitz test function to a smooth one

If a test function `ψs` approximates `ψ` in expectation on the slice and under the Gaussian
measure, and `ψs` satisfies an invariance bound `B`, then `ψ` satisfies `B` up to the two
approximation errors (`invariance_lipschitz_from_smooth_approx`); pointwise approximation gives
those errors (`smoothApprox_errors_of_pointwise`). The file starts with integrability facts for
the harmonic extension under the affine Gaussian change of variables `x ↦ p + √(p(1-p)) x`.
-/

/-! ### Gaussian integrability helpers -/

namespace GaussianIntegrability
open Boolean

open Gaussian.Multilinear

/-- `x ↦ harmonicExtension f (p + √(p(1-p)) x)` is integrable under the standard Gaussian product
measure. -/
lemma integrable_harmonicExtension_affine_gaussianPi
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ) :
    Integrable
        (fun x : Fin n → ℝ =>
          harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))
        (Gaussian.gaussianPi n) := by
  classical
  -- Remove the mean shift `p` using harmonicity.
  have hshift :
      (fun x : Fin n → ℝ =>
          harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) =
        fun x : Fin n → ℝ =>
          harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * x i) := by
    funext x
    have h :=
      MultilinearPoly.harmonicExtension_shift_invariant (f := f)
        (x := fun i => Real.sqrt (p * (1 - p)) * x i) (c := p)
    simpa [add_comm, add_left_comm, add_assoc] using h
  -- Rewrite `harmonicExtension` as evaluation of its multilinear polynomial.
  have hf_multi : IsMultilinearFn (harmonicExtension f) := (harmonicExtension_spec f).multilinear
  let q : MultilinearPoly n := toMultilinearPoly (harmonicExtension f)
  have heval : ∀ x, q.eval x = harmonicExtension f x :=
    fun x => toMultilinearPoly_eval_eq_of_multilinear (n := n) hf_multi x
  -- Turn scaled inputs into coefficient scaling, then use Gaussian integrability of evaluation.
  have hscaled :
      Integrable
          (fun x : Fin n → ℝ =>
            harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * x i))
          (Gaussian.gaussianPi n) := by
    have hq :
        (fun x : Fin n → ℝ =>
            harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * x i)) =
          fun x : Fin n → ℝ =>
            (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p))) q).eval x := by
      funext x
      have : q.eval (fun i => Real.sqrt (p * (1 - p)) * x i) =
          (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p))) q).eval x := by
        simpa using (MultilinearPoly.eval_scaleByCard (n := n)
          (c := Real.sqrt (p * (1 - p))) (p := q) (x := x)).symm
      simpa [heval, this]
    simpa [hq] using (Gaussian.Multilinear.integrable_eval (n := n)
      (p := MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p))) q))
  simpa [hshift] using hscaled

/-- The square of `x ↦ harmonicExtension f (p + √(p(1-p)) x)` is integrable under the standard
Gaussian product measure. -/
lemma integrable_harmonicExtension_sq_affine_gaussianPi
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ) :
    Integrable
        (fun x : Fin n → ℝ =>
          (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ^ (2 : ℕ))
        (Gaussian.gaussianPi n) := by
  classical
  -- Remove the mean shift `p` using harmonicity.
  have hshift :
      (fun x : Fin n → ℝ =>
          harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) =
        fun x : Fin n → ℝ =>
          harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * x i) := by
    funext x
    have h :=
      MultilinearPoly.harmonicExtension_shift_invariant (f := f)
        (x := fun i => Real.sqrt (p * (1 - p)) * x i) (c := p)
    simpa [add_comm, add_left_comm, add_assoc] using h
  -- Rewrite `harmonicExtension` as evaluation of its multilinear polynomial.
  have hf_multi : IsMultilinearFn (harmonicExtension f) := (harmonicExtension_spec f).multilinear
  let q : MultilinearPoly n := toMultilinearPoly (harmonicExtension f)
  have heval : ∀ x, q.eval x = harmonicExtension f x :=
    fun x => toMultilinearPoly_eval_eq_of_multilinear (n := n) hf_multi x
  -- Turn scaled inputs into coefficient scaling.
  let qs : MultilinearPoly n := MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p))) q
  have hq :
      (fun x : Fin n → ℝ =>
          harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * x i)) =
        fun x : Fin n → ℝ => qs.eval x := by
    funext x
    have : q.eval (fun i => Real.sqrt (p * (1 - p)) * x i) = qs.eval x := by
      simpa [qs] using
        (MultilinearPoly.eval_scaleByCard (n := n)
          (c := Real.sqrt (p * (1 - p))) (p := q) (x := x)).symm
    simpa [heval, qs, this]
  have hint :
      Integrable (fun x : Fin n → ℝ => (qs.eval x) * (qs.eval x)) (Gaussian.gaussianPi n) :=
    Gaussian.Multilinear.integrable_eval_mul_eval (n := n) qs qs
  have hfun :
      (fun x : Fin n → ℝ =>
          (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ^ (2 : ℕ)) =
        fun x : Fin n → ℝ => (qs.eval x) * (qs.eval x) := by
    funext x
    have hshiftx := congrArg (fun g : (Fin n → ℝ) → ℝ => g x) hshift
    have hqx := congrArg (fun g : (Fin n → ℝ) → ℝ => g x) hq
    calc
      (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) ^ (2 : ℕ)
          = (harmonicExtension f (fun i => Real.sqrt (p * (1 - p)) * x i)) ^ (2 : ℕ) := by
              simpa using congrArg (fun t => t ^ (2 : ℕ)) hshiftx
      _ = (qs.eval x) ^ (2 : ℕ) := by
              simpa using congrArg (fun t => t ^ (2 : ℕ)) hqx
      _ = (qs.eval x) * (qs.eval x) := by simp [pow_two]
  simpa [hfun] using hint

/-- For Lipschitz `ψ`, `ψ ∘ harmonicExtension f` under the affine Gaussian change of variables is
integrable. -/
lemma integrable_psi_harmonicExtension_affine_gaussianPi_of_lipschitz
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ) (ψ : ℝ → ℝ) (K : NNReal) (hψ : LipschitzWith K ψ) :
    Integrable
        (fun x : Fin n → ℝ =>
          ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (Gaussian.gaussianPi n) := by
  -- Base integrability of the polynomial input.
  have h_int_g :
      Integrable
          (fun x : Fin n → ℝ =>
            harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))
          (Gaussian.gaussianPi n) :=
    integrable_harmonicExtension_affine_gaussianPi (n := n) (r := r) f p
  -- Measurability of the composed integrand.
  have hmeas :
      AEStronglyMeasurable
          (fun x : Fin n → ℝ =>
            ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
          (Gaussian.gaussianPi n) :=
    (hψ.continuous.comp_aestronglyMeasurable h_int_g.aestronglyMeasurable)
  -- Use `integrable_of_norm_sub_le` with the constant function `ψ 0`.
  have h0 :
      Integrable (fun _ : Fin n → ℝ => (ψ 0)) (Gaussian.gaussianPi n) := by
    simp
  have hK :
      Integrable
          (fun x : Fin n → ℝ =>
            (K : ℝ) * ‖harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)‖)
          (Gaussian.gaussianPi n) := by
    simpa [mul_assoc] using (h_int_g.norm.const_mul (K : ℝ))
  refine MeasureTheory.integrable_of_norm_sub_le (μ := Gaussian.gaussianPi n) hmeas h0 hK ?_
  filter_upwards with x
  -- Lipschitz control of the difference to the constant `ψ 0`.
  have hLip :=
    hψ.norm_sub_le 0 (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))
  simpa using hLip

/-- If `ψ ∘ harmonicExtension f` is integrable under the affine Gaussian change of variables, and
`ψs` is continuous and uniformly within `δ` of `ψ` on the values of the harmonic extension, then
`ψs ∘ harmonicExtension f` is integrable too. -/
lemma integrable_psi_harmonicExtension_affine_gaussianPi_of_pointwise_close
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ)
    (ψ ψs : ℝ → ℝ) (δ : ℝ)
    (hψs_cont : Continuous ψs)
    (h_int_ψ :
      Integrable
        (fun x : Fin n → ℝ =>
          ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (Gaussian.gaussianPi n))
    (hclose :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δ) :
    Integrable
        (fun x : Fin n → ℝ =>
          ψs (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (Gaussian.gaussianPi n) := by
  -- Base integrability of the polynomial input gives the needed measurability.
  have h_int_g :
      Integrable
          (fun x : Fin n → ℝ =>
            harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))
          (Gaussian.gaussianPi n) :=
    integrable_harmonicExtension_affine_gaussianPi (n := n) (r := r) f p
  have hmeas :
      AEStronglyMeasurable
          (fun x : Fin n → ℝ =>
            ψs (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
          (Gaussian.gaussianPi n) :=
    (hψs_cont.comp_aestronglyMeasurable h_int_g.aestronglyMeasurable)
  have hδ_int : Integrable (fun _ : Fin n → ℝ => δ) (Gaussian.gaussianPi n) := by
    simp only [ne_eq, enorm_ne_top, not_false_eq_true, integrable_const_enorm]
  refine MeasureTheory.integrable_of_norm_sub_le (μ := Gaussian.gaussianPi n) hmeas h_int_ψ hδ_int ?_
  filter_upwards with x
  have hx :
      |ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) -
          ψs (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))| ≤ δ := by
    simpa using hclose (fun i => p + Real.sqrt (p * (1 - p)) * x i)
  simpa [Real.norm_eq_abs, abs_sub_comm] using hx

end GaussianIntegrability

/-- Averages of functions within `δ ≥ 0` of each other pointwise differ by at most `δ`. -/
lemma abs_avg_sub_le_of_pointwise_sub_le {α : Type*} [Fintype α]
    (f g : α → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hfg : ∀ a, |f a - g a| ≤ δ) :
    |avg f - avg g| ≤ δ := by
  classical
  by_cases hcard0 : Fintype.card α = 0
  · have hsumf : (∑ a, f a) = 0 := by simp [Fintype.card_eq_zero_iff] at hcard0; simp
    have hsumg : (∑ a, g a) = 0 := by simp [Fintype.card_eq_zero_iff] at hcard0; simp
    simp [avg, hcard0, hsumf, hsumg, hδ]
  · have hcardRpos : (0 : ℝ) < (Fintype.card α : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard0)
    have hsum :
        |(∑ a, (f a - g a))| ≤ (∑ a, |f a - g a|) := Finset.abs_sum_le_sum_abs _ _
    have hsum_le : (∑ a, |f a - g a|) ≤ (∑ a : α, δ) := by
      refine Finset.sum_le_sum ?_
      intro a ha
      simpa using hfg a
    have hrewrite :
        avg f - avg g = (∑ a, (f a - g a)) / (Fintype.card α : ℝ) := by
      unfold avg
      field_simp [hcardRpos.ne']
      simp [Finset.sum_sub_distrib]
    rw [hrewrite]
    calc
      |(∑ a, (f a - g a)) / (Fintype.card α : ℝ)|
          = |(∑ a, (f a - g a))| / (Fintype.card α : ℝ) := by
              rw [abs_div, abs_of_pos hcardRpos]
      _ ≤ (∑ a, |f a - g a|) / (Fintype.card α : ℝ) := by
            exact div_le_div_of_nonneg_right hsum (le_of_lt hcardRpos)
      _ ≤ (∑ a : α, δ) / (Fintype.card α : ℝ) := by
            exact div_le_div_of_nonneg_right hsum_le (le_of_lt hcardRpos)
      _ = δ := by
            simp [Finset.sum_const, nsmul_eq_mul, hcardRpos.ne']

/-- Gaussian means `gaussianMeanP n p` of integrable functions within `δ` of each other
pointwise differ by at most `δ`. -/
lemma abs_gaussianMeanP_sub_le_of_pointwise_sub_le
    {n : ℕ} (p : ℝ) (f g : (Fin n → ℝ) → ℝ) (δ : ℝ)
    (hf :
      Integrable (fun x : Fin n → ℝ =>
        f (fun i => p + Real.sqrt (p * (1 - p)) * x i))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hg :
      Integrable (fun x : Fin n → ℝ =>
        g (fun i => p + Real.sqrt (p * (1 - p)) * x i))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hfg : ∀ x : Fin n → ℝ, |f x - g x| ≤ δ) :
    |gaussianMeanP n p f - gaussianMeanP n p g| ≤ δ := by
  let μ : Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let F : (Fin n → ℝ) → ℝ := fun x =>
    f (fun i => p + Real.sqrt (p * (1 - p)) * x i)
  let G : (Fin n → ℝ) → ℝ := fun x =>
    g (fun i => p + Real.sqrt (p * (1 - p)) * x i)
  have hdiff_int : Integrable (fun x => |F x - G x|) μ := (hf.sub hg).norm
  calc
    |gaussianMeanP n p f - gaussianMeanP n p g|
      = |∫ x, F x ∂μ - ∫ x, G x ∂μ| := by
          simp [gaussianMeanP, Gaussian.gaussianMean, _root_.gaussianMean, μ, F, G]
    _ = |∫ x, (F x - G x) ∂μ| := by
          rw [← MeasureTheory.integral_sub hf hg]
    _ ≤ ∫ x, |F x - G x| ∂μ := by
          exact MeasureTheory.abs_integral_le_integral_abs
    _ ≤
      ∫ _x : Fin n → ℝ, δ ∂μ := by
          refine MeasureTheory.integral_mono hdiff_int ?_ ?_
          · simp [μ]
          · intro x
            exact hfg (fun i => p + Real.sqrt (p * (1 - p)) * x i)
    _ = δ := by
      simp [μ]

/-- If `ψs` is within `δs` of `ψ` in slice expectation, within `δg` in Gaussian expectation, and
`|E_ν[ψs ∘ f] - E_{G_p}[ψs ∘ f̃]| ≤ B`, then `|E_ν[ψ ∘ f] - E_{G_p}[ψ ∘ f̃]| ≤ B + δs + δg`
(triangle inequality). -/
theorem invariance_lipschitz_from_smooth_approx
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ)
    (ψ ψs : ℝ → ℝ)
    (B δs δg : ℝ)
    (hslice :
      |avg (fun S : Slice n r => ψ (f S)) -
          avg (fun S : Slice n r => ψs (f S))| ≤ δs)
    (hsmooth :
      |avg (fun S : Slice n r => ψs (f S)) -
          gaussianMeanP n p (fun x => ψs (harmonicExtension f x))| ≤ B)
    (hgauss :
      |gaussianMeanP n p (fun x => ψs (harmonicExtension f x)) -
          gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤ δg) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤ B + δs + δg := by
  have htri :=
    abs_sub_le
      (avg (fun S : Slice n r => ψ (f S)))
      (avg (fun S : Slice n r => ψs (f S)))
      (gaussianMeanP n p (fun x => ψ (harmonicExtension f x)))
  have htri' :
      |avg (fun S : Slice n r => ψ (f S)) -
          gaussianMeanP n p (fun x => ψ (harmonicExtension f x))|
        ≤
      |avg (fun S : Slice n r => ψ (f S)) -
          avg (fun S : Slice n r => ψs (f S))|
      +
      |avg (fun S : Slice n r => ψs (f S)) -
          gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using htri
  have htri2 :=
    abs_sub_le
      (avg (fun S : Slice n r => ψs (f S)))
      (gaussianMeanP n p (fun x => ψs (harmonicExtension f x)))
      (gaussianMeanP n p (fun x => ψ (harmonicExtension f x)))
  have htri2' :
      |avg (fun S : Slice n r => ψs (f S)) -
          gaussianMeanP n p (fun x => ψ (harmonicExtension f x))|
        ≤
      |avg (fun S : Slice n r => ψs (f S)) -
          gaussianMeanP n p (fun x => ψs (harmonicExtension f x))|
      +
      |gaussianMeanP n p (fun x => ψs (harmonicExtension f x)) -
          gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using htri2
  calc
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n p (fun x => ψ (harmonicExtension f x))|
      ≤
        |avg (fun S : Slice n r => ψ (f S)) -
            avg (fun S : Slice n r => ψs (f S))|
        +
        |avg (fun S : Slice n r => ψs (f S)) -
            gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| := htri'
    _ ≤
        |avg (fun S : Slice n r => ψ (f S)) -
            avg (fun S : Slice n r => ψs (f S))|
        +
        (|avg (fun S : Slice n r => ψs (f S)) -
            gaussianMeanP n p (fun x => ψs (harmonicExtension f x))|
        +
        |gaussianMeanP n p (fun x => ψs (harmonicExtension f x)) -
            gaussianMeanP n p (fun x => ψ (harmonicExtension f x))|) := by
          gcongr
    _ ≤ δs + (B + δg) := by gcongr
    _ = B + δs + δg := by ring

/-- Pointwise approximation gives the two expectation errors: if `|ψ - ψs| ≤ δs` on the values of
`f` and `|ψ - ψs| ≤ δg` on the values of the harmonic extension (and both compositions are
integrable under the Gaussian measure), then the slice averages differ by at most `δs` and the
Gaussian means by at most `δg`. -/
theorem smoothApprox_errors_of_pointwise
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ)
    (ψ ψs : ℝ → ℝ)
    (δs δg : ℝ) (hδs : 0 ≤ δs) (_hδg : 0 ≤ δg)
    (hslice_pointwise : ∀ S : Slice n r, |ψ (f S) - ψs (f S)| ≤ δs)
    (hgauss_pointwise :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δg)
    (h_int_ψ :
      Integrable (fun x : Fin n → ℝ => ψ (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (h_int_ψs :
      Integrable (fun x : Fin n → ℝ => ψs (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    |avg (fun S : Slice n r => ψ (f S)) - avg (fun S : Slice n r => ψs (f S))| ≤ δs
      ∧
    |gaussianMeanP n p (fun x => ψ (harmonicExtension f x)) -
        gaussianMeanP n p (fun x => ψs (harmonicExtension f x))| ≤ δg := by
  constructor
  · exact abs_avg_sub_le_of_pointwise_sub_le
      (f := fun S : Slice n r => ψ (f S))
      (g := fun S : Slice n r => ψs (f S))
      (δ := δs) hδs hslice_pointwise
  · exact abs_gaussianMeanP_sub_le_of_pointwise_sub_le
      (n := n) (p := p)
      (f := fun x => ψ (harmonicExtension f x))
      (g := fun x => ψs (harmonicExtension f x))
      (δ := δg)
      (hf := h_int_ψ) (hg := h_int_ψs) hgauss_pointwise

end Invariance.FKMW
