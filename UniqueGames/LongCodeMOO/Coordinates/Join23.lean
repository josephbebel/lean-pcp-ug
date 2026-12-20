import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Gaussian.Linear.Moment
import Probability.Average.Basic
import Gaussian.Measure.Basic
import Gaussian.Measure.Mean

/-!
# Mixed-norm inequalities for the `(2,3,η)` join step

The tensorization of `(2,3,η)`-hypercontractivity over a product of a finite uniform space and a
Gaussian space rests on a mixed-norm swap. With the outer variable a finite uniform average and
the inner variable Gaussian, the main estimate
(`avg_rpow_threeHalves_gaussianMean_sq_le_gaussianMean_rpow_twoThird_avg_cube`) is

`L^3_x(L^2_y) ≤ L^2_y(L^3_x)`,

an instance of Minkowski's integral inequality in `L^{3/2}`. The file also proves the Hölder
bounds with exponents `(3, 3/2)` used alongside it, and a Gaussian/Gaussian version of the swap.
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

lemma measurable_lintegral_gaussian_sq_left
    (m n : ℕ)
    (g : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable (Function.uncurry g)) :
    Measurable (fun y : Fin n → ℝ =>
      ∫⁻ x : Fin m → ℝ,
        ENNReal.ofReal ((g x y) ^ (2 : ℕ))
          ∂(MeasureTheory.Measure.pi
            (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1))) := by
  let F : (Fin m → ℝ) × (Fin n → ℝ) → ENNReal :=
    fun z => ENNReal.ofReal ((g z.1 z.2) ^ (2 : ℕ))
  have hF : Measurable F := by
    change Measurable (ENNReal.ofReal ∘
      fun z : (Fin m → ℝ) × (Fin n → ℝ) => (g z.1 z.2) ^ (2 : ℕ))
    exact ENNReal.measurable_ofReal.comp (hg_meas.pow_const (2 : ℕ))
  simpa [F] using hF.lintegral_prod_left

lemma measurable_lintegral_gaussian_cube_right
    (m n : ℕ)
    (g : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable (Function.uncurry g)) :
    Measurable (fun x : Fin m → ℝ =>
      ∫⁻ y : Fin n → ℝ,
        ENNReal.ofReal ((g x y) ^ (3 : ℕ))
          ∂(MeasureTheory.Measure.pi
            (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) := by
  let F : (Fin m → ℝ) × (Fin n → ℝ) → ENNReal :=
    fun z => ENNReal.ofReal ((g z.1 z.2) ^ (3 : ℕ))
  have hF : Measurable F := by
    change Measurable (ENNReal.ofReal ∘
      fun z : (Fin m → ℝ) × (Fin n → ℝ) => (g z.1 z.2) ^ (3 : ℕ))
    exact ENNReal.measurable_ofReal.comp (hg_meas.pow_const (3 : ℕ))
  simpa [F] using hF.lintegral_prod_right

/-- Hölder's inequality with exponents `(3, 3/2)` for a finite uniform average:
`E[f g] ≤ (E f³)^{1/3} (E g^{3/2})^{2/3}` for `f, g ≥ 0`. -/
lemma avg_mul_le_rpow_oneThird_twoThird
    {α : Type*} [Fintype α] [Nonempty α]
    (f g : α → ℝ)
    (hf : ∀ a, 0 ≤ f a)
    (hg : ∀ a, 0 ≤ g a) :
    Probability.avg (fun a => f a * g a)
      ≤
    (Probability.avg (fun a => f a ^ (3 : ℕ))) ^ (1 / 3 : ℝ) *
      (Probability.avg (fun a => g a ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ) := by
  classical
  let N : ℝ := Fintype.card α
  have hNpos : 0 < N := by
    have hNnat : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ‹Nonempty α›
    change 0 < (Fintype.card α : ℝ)
    exact_mod_cast hNnat
  have hN0 : 0 ≤ N := le_of_lt hNpos
  have hholder :=
    Real.inner_le_Lp_mul_Lq_of_nonneg
      (s := (Finset.univ : Finset α)) (p := (3 : ℝ)) (q := (3 / 2 : ℝ))
      (by
        constructor <;> norm_num)
      (by
        intro a ha
        exact hf a)
      (by
        intro a ha
        exact hg a)
  unfold Probability.avg
  calc
    (∑ a : α, f a * g a) / N
      ≤
    ((∑ a : α, f a ^ (3 : ℕ)) ^ (1 / 3 : ℝ) *
      (∑ a : α, g a ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)) / N := by
        have hholder' :
            ∑ i : α, f i * g i
              ≤
            (∑ i : α, f i ^ (3 : ℕ)) ^ (1 / 3 : ℝ) *
              (∑ i : α, g i ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
          simpa [show (1 / (3 / 2 : ℝ)) = (2 / 3 : ℝ) by norm_num] using hholder
        exact div_le_div_of_nonneg_right hholder' hN0
    _ =
    (((∑ a : α, f a ^ (3 : ℕ)) / N) ^ (1 / 3 : ℝ) *
      (((∑ a : α, g a ^ (3 / 2 : ℝ)) / N) ^ (2 / 3 : ℝ))) := by
        have hsumf0 : 0 ≤ ∑ a : α, f a ^ (3 : ℕ) := by
          exact Finset.sum_nonneg (by intro a ha; exact pow_nonneg (hf a) _)
        have hsumg0 : 0 ≤ ∑ a : α, g a ^ (3 / 2 : ℝ) := by
          exact Finset.sum_nonneg (by intro a ha; exact Real.rpow_nonneg (hg a) _)
        rw [Real.div_rpow hsumf0 hN0, Real.div_rpow hsumg0 hN0]
        · have hNsplit : N ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) = N := by
            calc
              N ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ)
                  = N ^ ((1 / 3 : ℝ) + (2 / 3 : ℝ)) := by
                      rw [← Real.rpow_add hNpos]
              _ = N ^ (1 : ℝ) := by
                    congr 1
                    norm_num
              _ = N := by simp
          field_simp [hNpos.ne']
          calc
            (∑ x, f x ^ 3) ^ (1 / 3 : ℝ) * (∑ x, g x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
                N ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ)
                =
            (∑ x, f x ^ 3) ^ (1 / 3 : ℝ) * (∑ x, g x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
                (N ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ)) := by ring
            _ =
            (∑ x, f x ^ 3) ^ (1 / 3 : ℝ) * (∑ x, g x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) * N := by
                rw [hNsplit]
            _ = _ := by ring
    _ =
    (Probability.avg (fun a => f a ^ (3 : ℕ))) ^ (1 / 3 : ℝ) *
      (Probability.avg (fun a => g a ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ) := by
        simp [Probability.avg, N]

lemma memLp_threeHalves_of_integrable_norm_threeHalves
    {α : Type*} [MeasurableSpace α]
    {E : Type*} [NormedAddCommGroup E]
    (μ : Measure α) (f : α → E)
    (hf : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x : α => ‖f x‖ ^ (3 / 2 : ℝ)) μ) :
    MeasureTheory.MemLp f (ENNReal.ofReal (3 / 2 : ℝ)) μ := by
  have hq_ne_zero : ENNReal.ofReal (3 / 2 : ℝ) ≠ 0 := by
    exact ENNReal.ofReal_ne_zero_iff.2 (by positivity : 0 < (3 / 2 : ℝ))
  have hq_ne_top : ENNReal.ofReal (3 / 2 : ℝ) ≠ ⊤ := by
    exact ENNReal.ofReal_ne_top
  have hq_toReal : (ENNReal.ofReal (3 / 2 : ℝ)).toReal = (3 / 2 : ℝ) := by
    exact ENNReal.toReal_ofReal (by positivity : 0 ≤ (3 / 2 : ℝ))
  have hint' :
      Integrable (fun x : α => ‖f x‖ ^ (ENNReal.ofReal (3 / 2 : ℝ)).toReal) μ := by
    rw [hq_toReal]
    exact hint
  exact
    (MeasureTheory.integrable_norm_rpow_iff
      (f := f) (μ := μ) hf hq_ne_zero hq_ne_top).1 hint'

lemma integral_mul_rpow_oneThird_twoThird_le
    {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    (I V : α → ℝ)
    (hI_nonneg : 0 ≤ᵐ[μ] I)
    (hV_nonneg : 0 ≤ᵐ[μ] V)
    (hI_mem : MeasureTheory.MemLp I (ENNReal.ofReal (3 : ℝ)) μ)
    (hV_mem : MeasureTheory.MemLp V (ENNReal.ofReal (3 / 2 : ℝ)) μ)
    (hI_cube_le : ∀ x : α, I x ^ (3 : ℝ) ≤ I x) :
    ∫ x : α, I x * V x ∂μ
      ≤
    (∫ x : α, I x ∂μ) ^ (1 / 3 : ℝ) *
      (∫ x : α, V x ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ) := by
  have hholder :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := μ) (p := (3 : ℝ)) (q := (3 / 2 : ℝ))
      (by constructor <;> norm_num)
      hI_nonneg hV_nonneg hI_mem hV_mem
  have hI_int :
      Integrable I μ := by
    exact
      MeasureTheory.MemLp.integrable
        (μ := μ) (q := (ENNReal.ofReal (3 : ℝ))) (by norm_num) hI_mem
  have hI_cube_nonneg :
      0 ≤ᵐ[μ] fun x : α => I x ^ (3 : ℝ) := by
    filter_upwards [hI_nonneg] with x hx
    exact Real.rpow_nonneg hx _
  have hI_cube_int_nonneg :
      0 ≤ ∫ x : α, I x ^ (3 : ℝ) ∂μ := by
    exact MeasureTheory.integral_nonneg_of_ae hI_cube_nonneg
  have hI_cube_int_le :
      ∫ x : α, I x ^ (3 : ℝ) ∂μ
        ≤
      ∫ x : α, I x ∂μ := by
    exact
      MeasureTheory.integral_mono_of_nonneg
        hI_cube_nonneg hI_int (Filter.Eventually.of_forall hI_cube_le)
  have hI_rpow_le :
      (∫ x : α, I x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ)
        ≤
      (∫ x : α, I x ∂μ) ^ (1 / 3 : ℝ) := by
    exact Real.rpow_le_rpow hI_cube_int_nonneg hI_cube_int_le (by positivity)
  have hV_rpow_nonneg :
      0 ≤ (∫ x : α, V x ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2 : ℝ)) := by
    have hV_int_nonneg :
        0 ≤ ∫ x : α, V x ^ (3 / 2 : ℝ) ∂μ := by
      refine MeasureTheory.integral_nonneg_of_ae ?_
      filter_upwards [hV_nonneg] with x hx
      exact Real.rpow_nonneg hx _
    exact Real.rpow_nonneg hV_int_nonneg _
  calc
    ∫ x : α, I x * V x ∂μ
        ≤
      (∫ x : α, I x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) *
        (∫ x : α, V x ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2 : ℝ)) := hholder
    _ ≤
      (∫ x : α, I x ∂μ) ^ (1 / 3 : ℝ) *
        (∫ x : α, V x ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_right hI_rpow_le hV_rpow_nonneg
    _ =
      (∫ x : α, I x ∂μ) ^ (1 / 3 : ℝ) *
        (∫ x : α, V x ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ) := by
      norm_num

/-- Hölder's inequality with exponents `(3, 3/2)` applied to `p^{1/3}` and `v^{2/3}`:
`E[p^{1/3} v^{2/3}] ≤ (E p)^{1/3} (E v)^{2/3}` for `p, v ≥ 0`. -/
lemma avg_mul_rpow_oneThird_twoThird_le
    {α : Type*} [Fintype α] [Nonempty α]
    (pMass vMoment : α → ℝ)
    (hp_nonneg : ∀ x : α, 0 ≤ pMass x)
    (hv_nonneg : ∀ x : α, 0 ≤ vMoment x) :
    Probability.avg (fun x : α => (pMass x) ^ (1 / 3 : ℝ) * (vMoment x) ^ (2 / 3 : ℝ))
      ≤
    (Probability.avg pMass) ^ (1 / 3 : ℝ) * (Probability.avg vMoment) ^ (2 / 3 : ℝ) := by
  have hpow_point :
      ∀ x : α, ((pMass x) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = pMass x := by
    intro x
    simpa [one_div] using
      (Real.rpow_inv_natCast_pow (hp_nonneg x) (show (3 : ℕ) ≠ 0 by norm_num))
  have hvpow_point :
      ∀ x : α, ((vMoment x) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = vMoment x := by
    intro x
    calc
      ((vMoment x) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
          = (vMoment x) ^ ((2 / 3 : ℝ) * (3 / 2 : ℝ)) := by
              rw [Real.rpow_mul (hv_nonneg x)]
      _ = (vMoment x) ^ (1 : ℝ) := by
            congr 1
            norm_num
      _ = vMoment x := by rw [Real.rpow_one]
  have h :=
    avg_mul_le_rpow_oneThird_twoThird
      (f := fun x : α => (pMass x) ^ (1 / 3 : ℝ))
      (g := fun x : α => (vMoment x) ^ (2 / 3 : ℝ))
      (hf := fun x => Real.rpow_nonneg (hp_nonneg x) _)
      (hg := fun x => Real.rpow_nonneg (hv_nonneg x) _)
  have hpow_avg :
      Probability.avg (fun x : α => ((pMass x) ^ (1 / 3 : ℝ)) ^ (3 : ℕ))
        = Probability.avg pMass := by
    refine Probability.avg_eq_of_const ?_
    intro x
    exact hpow_point x
  have hvpow_avg :
      Probability.avg (fun x : α => ((vMoment x) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ))
        = Probability.avg vMoment := by
    refine Probability.avg_eq_of_const ?_
    intro x
    exact hvpow_point x
  calc
    Probability.avg (fun x : α => (pMass x) ^ (1 / 3 : ℝ) * (vMoment x) ^ (2 / 3 : ℝ))
        ≤
      (Probability.avg (fun x : α => ((pMass x) ^ (1 / 3 : ℝ)) ^ (3 : ℕ))) ^ (1 / 3 : ℝ) *
        (Probability.avg (fun x : α => ((vMoment x) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ))) ^
          (2 / 3 : ℝ) := h
    _ = (Probability.avg pMass) ^ (1 / 3 : ℝ) * (Probability.avg vMoment) ^ (2 / 3 : ℝ) := by
          rw [hpow_avg, hvpow_avg]

lemma avg_rpow_oneThird_twoThird_le_of_avg_bounds
    {α : Type*} [Fintype α] [Nonempty α]
    (pMass vMoment : α → ℝ) (D s : ℝ)
    (hp_nonneg : ∀ x : α, 0 ≤ pMass x)
    (hv_nonneg : ∀ x : α, 0 ≤ vMoment x)
    (hD_nonneg : 0 ≤ D)
    (hs_pos : 0 < s)
    (hprob :
      Probability.avg pMass ≤ (((1 : ℝ) / 6) ^ (3 : ℕ)) * s ^ (2 : ℕ) * D)
    (hA :
      Probability.avg vMoment ≤ (1 / s) * D) :
    (Probability.avg pMass) ^ (1 / 3 : ℝ) * (Probability.avg vMoment) ^ (2 / 3 : ℝ)
      ≤
    ((1 : ℝ) / 6) * D := by
  have hpavg_nonneg : 0 ≤ Probability.avg pMass := Probability.avg_nonneg hp_nonneg
  have hvavg_nonneg : 0 ≤ Probability.avg vMoment := Probability.avg_nonneg hv_nonneg
  have hu_cube :
      ((Probability.avg pMass) ^ (1 / 3 : ℝ)) ^ (3 : ℕ)
        ≤
      (((1 : ℝ) / 6) ^ (3 : ℕ)) * s ^ (2 : ℕ) * D := by
    have hPu :
        ((Probability.avg pMass) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = Probability.avg pMass := by
      simpa [one_div] using
        (Real.rpow_inv_natCast_pow hpavg_nonneg
          (show (3 : ℕ) ≠ 0 by norm_num))
    rw [hPu]
    exact hprob
  have hv_cube :
      ((Probability.avg vMoment) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) ≤ ((1 / s) * D) ^ (2 : ℕ) := by
    have hv_eq :
        ((Probability.avg vMoment) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (Probability.avg vMoment) ^ (2 : ℕ) := by
      calc
        ((Probability.avg vMoment) ^ (2 / 3 : ℝ)) ^ (3 : ℕ)
            = (((Probability.avg vMoment) ^ (2 / 3 : ℝ)) ^ (3 : ℝ)) := by
                simp
        _ = (Probability.avg vMoment) ^ ((2 / 3 : ℝ) * (3 : ℝ)) := by
              rw [Real.rpow_mul hvavg_nonneg]
        _ = (Probability.avg vMoment) ^ (2 : ℝ) := by
              congr 1
              norm_num
        _ = (Probability.avg vMoment) ^ (2 : ℕ) := by
              norm_num [Real.rpow_natCast]
    rw [hv_eq]
    exact pow_le_pow_left₀ hvavg_nonneg hA 2
  have huv_cube :
      (((Probability.avg pMass) ^ (1 / 3 : ℝ)) * ((Probability.avg vMoment) ^ (2 / 3 : ℝ))) ^
          (3 : ℕ)
        ≤
      (((1 : ℝ) / 6) * D) ^ (3 : ℕ) := by
    calc
      (((Probability.avg pMass) ^ (1 / 3 : ℝ)) * ((Probability.avg vMoment) ^ (2 / 3 : ℝ))) ^
          (3 : ℕ)
          =
        (((Probability.avg pMass) ^ (1 / 3 : ℝ)) ^ (3 : ℕ)) *
          (((Probability.avg vMoment) ^ (2 / 3 : ℝ)) ^ (3 : ℕ)) := by
              ring
      _ ≤ ((((1 : ℝ) / 6) ^ (3 : ℕ)) * s ^ (2 : ℕ) * D) *
            (((1 / s) * D) ^ (2 : ℕ)) := by
            gcongr
      _ = (((1 : ℝ) / 6) * D) ^ (3 : ℕ) := by
            field_simp [pow_two, hs_pos.ne']
  have htarget_nonneg : 0 ≤ ((1 : ℝ) / 6) * D := by
    exact mul_nonneg (by positivity) hD_nonneg
  simpa using
    le_of_pow_le_pow_left₀ (show (3 : ℕ) ≠ 0 by norm_num) htarget_nonneg huv_cube

/--
Exchanging a finite average with a Gaussian integral. This needs Gaussian integrability of each
`g a`, which is assumed; without it the identity fails in general.
-/
lemma avg_gaussianMean_comm
    {α : Type*} [Fintype α]
    (n : ℕ)
    (g : α → (Fin n → ℝ) → ℝ)
    (hg_int : ∀ a, Integrable (g a) (Gaussian.gaussianPi n)) :
    Probability.avg (fun a : α => Gaussian.gaussianMean n (g a))
      =
    Gaussian.gaussianMean n (fun y => Probability.avg (fun a : α => g a y)) := by
  classical
  unfold Probability.avg Gaussian.gaussianMean gaussianMean
  simp_rw [div_eq_mul_inv]
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_finsetSum]
  · intro a _
    exact hg_int a

lemma gaussianMean_gaussianMean_comm_of_integrable
    (m n : ℕ)
    (g : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (hg :
      MeasureTheory.Integrable (Function.uncurry g)
        ((MeasureTheory.Measure.pi (fun _ : Fin m => gaussianReal 0 1)).prod
          (MeasureTheory.Measure.pi (fun _ : Fin n => gaussianReal 0 1)))) :
    Gaussian.gaussianMean n (fun y => Gaussian.gaussianMean m (fun x => g x y))
      =
    Gaussian.gaussianMean m (fun x => Gaussian.gaussianMean n (fun y => g x y)) := by
  unfold Gaussian.gaussianMean gaussianMean
  simpa [Function.uncurry] using
    (MeasureTheory.integral_integral_swap hg).symm

lemma gaussianMean_mono_of_integrable
    (n : ℕ)
    {f g : (Fin n → ℝ) → ℝ}
    (hf_int : Integrable f (Gaussian.gaussianPi n))
    (hg_int : Integrable g (Gaussian.gaussianPi n))
    (hfg : ∀ y, f y ≤ g y) :
    Gaussian.gaussianMean n f ≤ Gaussian.gaussianMean n g := by
  unfold Gaussian.gaussianMean gaussianMean
  exact MeasureTheory.integral_mono_ae hf_int hg_int (Filter.Eventually.of_forall hfg)

/--
Jensen-type bound `(E f^{2/3})^{3/2} ≤ E f` under the standard Gaussian measure, for an integrable
nonnegative `f`.
-/
lemma gaussianMean_rpow_threeHalves_gaussianMean_rpow_twoThird_le_gaussianMean
    (n : ℕ)
    (f : (Fin n → ℝ) → ℝ)
    (hf_int : Integrable f (Gaussian.gaussianPi n))
    (hf_nonneg : ∀ y, 0 ≤ f y) :
    (Gaussian.gaussianMean n (fun y => (f y) ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ)
      ≤
    Gaussian.gaussianMean n f := by
  let μ : MeasureTheory.Measure (Fin n → ℝ) := Gaussian.gaussianPi n
  have hf_memLp : MeasureTheory.MemLp f 1 μ := by
    exact MeasureTheory.memLp_one_iff_integrable.mpr hf_int
  have hf23_memLp :
      MeasureTheory.MemLp (fun y : Fin n → ℝ => (f y) ^ (2 / 3 : ℝ))
        (ENNReal.ofReal (3 / 2 : ℝ)) μ := by
    have h_inv : ((2 / 3 : ℝ))⁻¹ = (3 / 2 : ℝ) := by
      norm_num
    convert (hf_memLp.norm_rpow_div (q := ENNReal.ofReal (2 / 3 : ℝ))
      (Or.inr (by simp)) ENNReal.ofReal_ne_top) using 1
    · ext y
      rw [ENNReal.toReal_ofReal]
      · simp [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg y)]
      · positivity
    · have h_div :
          (1 : ENNReal) / ENNReal.ofReal (2 / 3 : ℝ) = ENNReal.ofReal (3 / 2 : ℝ) := by
          rw [div_eq_mul_inv, one_mul, ← ENNReal.ofReal_inv_of_pos]
          · rw [h_inv]
          · norm_num
      simpa [div_eq_mul_inv] using h_div.symm
  have h1_memLp :
      MeasureTheory.MemLp (fun _ : Fin n → ℝ => (1 : ℝ))
        (ENNReal.ofReal (3 : ℝ)) μ := by
    simpa using
      (MeasureTheory.memLp_const (μ := μ) (p := ENNReal.ofReal (3 : ℝ)) (c := (1 : ℝ)))
  have hHolder :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := μ) (p := (3 / 2 : ℝ)) (q := (3 : ℝ))
      (by
        constructor <;> norm_num)
      (Filter.Eventually.of_forall (fun y => Real.rpow_nonneg (hf_nonneg y) _))
      (Filter.Eventually.of_forall (fun _ => by positivity))
      hf23_memLp h1_memLp
  have hbase' :
      (∫ y : Fin n → ℝ, (f y) ^ (2 / 3 : ℝ) ∂μ)
        ≤
      (∫ y : Fin n → ℝ, (f y ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ) := by
    simpa [one_mul] using hHolder
  have hnonneg :
      0 ≤ Gaussian.gaussianMean n (fun y => (f y) ^ (2 / 3 : ℝ)) := by
    unfold Gaussian.gaussianMean gaussianMean
    exact MeasureTheory.integral_nonneg_of_ae
      (Filter.Eventually.of_forall (fun y => Real.rpow_nonneg (hf_nonneg y) _))
  have hbase :
      Gaussian.gaussianMean n (fun y => (f y) ^ (2 / 3 : ℝ))
        ≤
      (Gaussian.gaussianMean n f) ^ (2 / 3 : ℝ) := by
    have hpow_integrand : ∀ y, (f y ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = f y := by
      intro y
      calc
        (f y ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = f y ^ ((2 / 3 : ℝ) * (3 / 2 : ℝ)) := by
          rw [Real.rpow_mul (hf_nonneg y)]
        _ = f y ^ (1 : ℝ) := by congr 1; norm_num
        _ = f y := by rw [Real.rpow_one]
    change (∫ y : Fin n → ℝ, (f y) ^ (2 / 3 : ℝ) ∂μ) ≤
      (∫ y : Fin n → ℝ, f y ∂μ) ^ (2 / 3 : ℝ)
    simpa [hpow_integrand] using hbase'
  have hfmean_nonneg : 0 ≤ Gaussian.gaussianMean n f := by
    unfold Gaussian.gaussianMean gaussianMean
    exact MeasureTheory.integral_nonneg_of_ae (Filter.Eventually.of_forall hf_nonneg)
  calc
    (Gaussian.gaussianMean n (fun y => (f y) ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ)
        ≤
      ((Gaussian.gaussianMean n f) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
      exact Real.rpow_le_rpow hnonneg hbase (by positivity)
    _ = Gaussian.gaussianMean n f := by
      calc
        ((Gaussian.gaussianMean n f) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
            = (Gaussian.gaussianMean n f) ^ ((2 / 3 : ℝ) * (3 / 2 : ℝ)) := by
                rw [Real.rpow_mul hfmean_nonneg]
        _ = (Gaussian.gaussianMean n f) ^ (1 : ℝ) := by congr 1; norm_num
        _ = Gaussian.gaussianMean n f := by rw [Real.rpow_one]

/-- The mixed-norm swap `L^3_a(L^2_y) ≤ L^2_y(L^3_a)` for a finite uniform outer variable `a` and
a standard Gaussian inner variable `y`:
`E_a (E_y g²)^{3/2} ≤ (E_y (E_a g³)^{2/3})^{3/2}` for measurable `g ≥ 0` with `g²` and `g³`
integrable. -/
lemma avg_rpow_threeHalves_gaussianMean_sq_le_gaussianMean_rpow_twoThird_avg_cube
    {α : Type*} [Fintype α] [Nonempty α]
    (n : ℕ)
    (g : α → (Fin n → ℝ) → ℝ)
    (hg_meas : ∀ a, Measurable (g a))
    (hg : ∀ a y, 0 ≤ g a y)
    (hg_sq_int : ∀ a, Integrable (fun y => (g a y) ^ (2 : ℕ)) (Gaussian.gaussianPi n))
    (hg_cube_int : ∀ a, Integrable (fun y => (g a y) ^ (3 : ℕ)) (Gaussian.gaussianPi n)) :
    Probability.avg (fun a =>
      (Gaussian.gaussianMean n (fun y => (g a y) ^ (2 : ℕ))) ^ (3 / 2 : ℝ))
      ≤
    (Gaussian.gaussianMean n (fun y =>
      (Probability.avg (fun a => (g a y) ^ (3 : ℕ))) ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ) := by
  classical
  let μ : MeasureTheory.Measure (Fin n → ℝ) := Gaussian.gaussianPi n
  let A : α → ℝ := fun a => Gaussian.gaussianMean n (fun y => (g a y) ^ (2 : ℕ))
  let φ : α → ℝ := fun a => (A a) ^ (1 / 2 : ℝ)
  let F : (Fin n → ℝ) → ℝ := fun y => Probability.avg (fun a => (g a y) ^ (3 : ℕ))
  let C : ℝ := (Probability.avg (fun a => φ a ^ (3 : ℕ))) ^ (1 / 3 : ℝ)
  let T : ℝ := Gaussian.gaussianMean n (fun y => (F y) ^ (2 / 3 : ℝ))
  change Probability.avg (fun a => (A a) ^ (3 / 2 : ℝ)) ≤ T ^ (3 / 2 : ℝ)
  have hA0 : ∀ a, 0 ≤ A a := by
    intro a
    unfold A Gaussian.gaussianMean
    exact MeasureTheory.integral_nonneg_of_ae (Filter.Eventually.of_forall (fun y => sq_nonneg _))
  have hφ0 : ∀ a, 0 ≤ φ a := by
    intro a
    unfold φ
    exact Real.rpow_nonneg (hA0 a) _
  have hF_nonneg : ∀ y, 0 ≤ F y := by
    intro y
    unfold F
    refine Probability.avg_nonneg ?_
    intro a
    exact pow_nonneg (hg a y) _
  have hF_meas : Measurable F := by
    unfold F Probability.avg
    simpa [div_eq_mul_inv, mul_comm] using
      (Finset.measurable_fun_sum (Finset.univ : Finset α)
        (fun a _ => (hg_meas a).pow_const (3 : ℕ))).const_mul ((Fintype.card α : ℝ)⁻¹)
  have hF_int : Integrable F μ := by
    unfold F Probability.avg μ
    simpa [div_eq_mul_inv, mul_comm] using
      (MeasureTheory.integrable_finsetSum (Finset.univ : Finset α)
        (fun a _ => hg_cube_int a)).const_mul ((Fintype.card α : ℝ)⁻¹)
  have hF23_int : Integrable (fun y => (F y) ^ (2 / 3 : ℝ)) μ := by
    have hnorm1 : Integrable (fun y => ‖F y‖ ^ (1 : ℝ)) μ := by
      simpa [Real.rpow_one] using hF_int.norm
    have hnorm23 :
        Integrable (fun y => ‖F y‖ ^ (2 / 3 : ℝ)) μ := by
      exact MeasureTheory.integrable_norm_rpow_of_le
        hF_int.aestronglyMeasurable (by norm_num) (by norm_num) (by norm_num) hnorm1
    simpa [Real.norm_eq_abs, abs_of_nonneg, hF_nonneg] using hnorm23
  have hT_nonneg : 0 ≤ T := by
    unfold T Gaussian.gaussianMean gaussianMean
    exact MeasureTheory.integral_nonneg_of_ae
      (Filter.Eventually.of_forall (fun y => Real.rpow_nonneg (hF_nonneg y) _))
  have hleft_nonneg :
      0 ≤ᵐ[μ] fun y => Probability.avg (fun a => ((g a y) ^ (2 : ℕ)) * φ a) := by
    exact Filter.Eventually.of_forall (fun y =>
      Probability.avg_nonneg (fun a => mul_nonneg (pow_nonneg (hg a y) _) (hφ0 a)))
  have hpoint :
      ∀ y,
        Probability.avg (fun a => ((g a y) ^ (2 : ℕ)) * φ a)
          ≤
        (F y) ^ (2 / 3 : ℝ) * C := by
    intro y
    have hpow :
        ∀ a : α, (((g a y) ^ (2 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) = (g a y) ^ (3 : ℕ) := by
      intro a
      have hgay : 0 ≤ g a y := hg a y
      calc
        (((g a y) ^ (2 : ℕ) : ℝ)) ^ (3 / 2 : ℝ)
            = (((g a y : ℝ) ^ (2 : ℝ))) ^ (3 / 2 : ℝ) := by
                congr 1
                symm
                exact Real.rpow_natCast (g a y) 2
        _ = (g a y) ^ ((2 : ℝ) * (3 / 2 : ℝ)) := by
              rw [Real.rpow_mul hgay]
        _ = (g a y) ^ (3 : ℝ) := by congr 1; norm_num
        _ = (g a y) ^ (3 : ℕ) := by
              norm_num [Real.rpow_natCast]
    simpa [F, C, hpow, mul_comm, mul_left_comm, mul_assoc] using
      avg_mul_le_rpow_oneThird_twoThird
        (f := φ) (g := fun a => (g a y) ^ (2 : ℕ))
        hφ0
        (by
          intro a
          positivity)
  have hstep :
      Probability.avg (fun a => A a * φ a) ≤ T * C := by
    calc
      Probability.avg (fun a => A a * φ a)
          =
      Probability.avg (fun a =>
        (Gaussian.gaussianMean n (fun y => ((g a y) ^ (2 : ℕ)) * φ a))) := by
            refine Probability.avg_eq_of_const ?_
            intro a
            unfold A Gaussian.gaussianMean gaussianMean
            rw [MeasureTheory.integral_mul_const]
      _ =
      Gaussian.gaussianMean n (fun y =>
        Probability.avg (fun a => ((g a y) ^ (2 : ℕ)) * φ a)) := by
            rw [avg_gaussianMean_comm
              (n := n)
              (g := fun a y => ((g a y) ^ (2 : ℕ)) * φ a)
              (hg_int := fun a => (hg_sq_int a).mul_const (φ a))]
      _ ≤
      Gaussian.gaussianMean n (fun y =>
        (F y) ^ (2 / 3 : ℝ) * C) := by
            unfold Gaussian.gaussianMean
            exact MeasureTheory.integral_mono_of_nonneg hleft_nonneg (hF23_int.mul_const C)
              (Filter.Eventually.of_forall hpoint)
      _ =
      T * C := by
            unfold T C Gaussian.gaussianMean gaussianMean
            rw [MeasureTheory.integral_mul_const]
  have hAphi : ∀ a, (A a) ^ (3 / 2 : ℝ) = A a * φ a := by
    intro a
    unfold φ
    have hA0a := hA0 a
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hA0a (by norm_num)]
    rw [Real.rpow_one]
  have hφcube_point : ∀ a, φ a ^ (3 : ℕ) = A a * φ a := by
    intro a
    unfold φ
    have hA0a := hA0 a
    calc
      (A a ^ (1 / 2 : ℝ)) ^ (3 : ℕ)
          = (A a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) * (A a ^ (1 / 2 : ℝ)) := by
              simp [pow_succ, mul_assoc]
      _ = A a * (A a ^ (1 / 2 : ℝ)) := by
            congr 1
            calc
              (A a ^ (1 / 2 : ℝ)) ^ (2 : ℕ)
                  = A a ^ ((1 / 2 : ℝ) + 1 / 2 : ℝ) := by
                      rw [pow_two, ← Real.rpow_add' hA0a (by norm_num)]
              _ = A a := by
                    rw [show ((1 / 2 : ℝ) + 1 / 2 : ℝ) = (1 : ℝ) by norm_num, Real.rpow_one]
      _ = A a * φ a := by
            rfl
  have hφcube :
      Probability.avg (fun a => φ a ^ (3 : ℕ)) = Probability.avg (fun a => A a * φ a) := by
    refine Probability.avg_eq_of_const ?_
    exact hφcube_point
  have hlhs : Probability.avg (fun a => (A a) ^ (3 / 2 : ℝ)) = Probability.avg (fun a => A a * φ a) := by
    refine Probability.avg_eq_of_const ?_
    exact hAphi
  let S : ℝ := Probability.avg (fun a => A a * φ a)
  have hS : Probability.avg (fun a => A a * φ a) = S := by
    rfl
  have hmain :
      S ≤ T * S ^ (1 / 3 : ℝ) := by
    unfold C at hstep
    rw [hφcube] at hstep
    simpa [S, C] using hstep
  by_cases hzero : S = 0
  · rw [hlhs]
    simp [S, hzero]
    exact Real.rpow_nonneg hT_nonneg _
  · have hnonnegS : 0 ≤ S := by
      refine Probability.avg_nonneg ?_
      intro a
      exact mul_nonneg (hA0 a) (hφ0 a)
    have hposS : 0 < S := lt_of_le_of_ne hnonnegS (Ne.symm hzero)
    have hS13pos : 0 < S ^ (1 / 3 : ℝ) := by
      exact Real.rpow_pos_of_pos hposS _
    have hdiv :
        S / S ^ (1 / 3 : ℝ) ≤ T := by
      rw [div_le_iff₀ hS13pos]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmain
    have hpow :
        S ^ (2 / 3 : ℝ) ≤ T := by
      calc
        S ^ (2 / 3 : ℝ) = S / S ^ (1 / 3 : ℝ) := by
              calc
                S ^ (2 / 3 : ℝ) = S ^ ((1 : ℝ) + -(1 / 3 : ℝ)) := by
                    congr 1
                    norm_num
                _ = S ^ (1 : ℝ) * S ^ (-(1 / 3 : ℝ)) := by
                    rw [Real.rpow_add hposS (1 : ℝ) (-(1 / 3 : ℝ))]
                _ = S * S ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_one]
                _ = S * (S ^ (1 / 3 : ℝ))⁻¹ := by
                    rw [Real.rpow_neg (le_of_lt hposS)]
                _ = S / S ^ (1 / 3 : ℝ) := by
                    simp [div_eq_mul_inv]
        _ ≤ T := hdiv
    have hexp :
        (S ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = S := by
      calc
        (S ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = S ^ ((2 / 3 : ℝ) * (3 / 2 : ℝ)) := by
            rw [Real.rpow_mul hnonnegS]
        _ = S := by
            rw [show ((2 / 3 : ℝ) * (3 / 2 : ℝ)) = (1 : ℝ) by norm_num, Real.rpow_one]
    rw [hlhs, hS]
    calc
      Probability.avg (fun a => A a * φ a) = (S ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
              rw [hexp]
      _ ≤ T ^ (3 / 2 : ℝ) := by
            exact Real.rpow_le_rpow (by positivity) hpow (by positivity)

/-- Minkowski's integral inequality in `L^{3/2}` for two independent standard Gaussian vectors:
`(E_y (E_x g)^{3/2})^{2/3} ≤ E_x (E_y g^{3/2})^{2/3}` for measurable `g ≥ 0`, provided the left-hand
integral is finite. In mixed-norm notation this is `L^{3/2}_y(L^1_x) ≤ L^1_x(L^{3/2}_y)`. -/
lemma gaussianMean_rpow_threeHalves_gaussianMean_sq_le_gaussianMean_rpow_twoThird_gaussianMean_cube
    (m n : ℕ)
    (g : (Fin m → ℝ) → (Fin n → ℝ) → ENNReal)
    (hg_meas : Measurable (Function.uncurry g))
    (hS_top :
      (∫⁻ y : Fin n → ℝ,
        (∫⁻ x : Fin m → ℝ,
          g x y
            ∂(MeasureTheory.Measure.pi
              (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1))) ^ (3 / 2 : ℝ)
          ∂(MeasureTheory.Measure.pi
            (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) ≠ ⊤) :
    (∫⁻ y : Fin n → ℝ,
      (∫⁻ x : Fin m → ℝ,
        g x y
          ∂(MeasureTheory.Measure.pi
            (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1))) ^ (3 / 2 : ℝ)
        ∂(MeasureTheory.Measure.pi
          (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) ^ (2 / 3 : ℝ)
      ≤
    ∫⁻ x : Fin m → ℝ,
      (∫⁻ y : Fin n → ℝ,
        (g x y) ^ (3 / 2 : ℝ)
          ∂(MeasureTheory.Measure.pi
            (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) ^ (2 / 3 : ℝ)
        ∂(MeasureTheory.Measure.pi
          (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1)) := by
  let μm : MeasureTheory.Measure (Fin m → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1)
  let μn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let A : (Fin n → ℝ) → ENNReal := fun y => ∫⁻ x : Fin m → ℝ, g x y ∂μm
  let B : (Fin m → ℝ) → ENNReal := fun x => (∫⁻ y : Fin n → ℝ, (g x y) ^ (3 / 2 : ℝ) ∂μn) ^ (2 / 3 : ℝ)
  let S : ENNReal := ∫⁻ y : Fin n → ℝ, (A y) ^ (3 / 2 : ℝ) ∂μn
  have hlhs :
      (∫⁻ y : Fin n → ℝ,
        (∫⁻ x : Fin m → ℝ, g x y ∂μm) ^ (3 / 2 : ℝ) ∂μn) ^ (2 / 3 : ℝ)
        = S ^ (2 / 3 : ℝ) := by
    rfl
  have hrhs :
      ∫⁻ x : Fin m → ℝ, (∫⁻ y : Fin n → ℝ, (g x y) ^ (3 / 2 : ℝ) ∂μn) ^ (2 / 3 : ℝ) ∂μm
        = ∫⁻ x : Fin m → ℝ, B x ∂μm := by
    rfl
  have hA_meas : Measurable A := by
    simpa [A, μm, μn, Function.uncurry] using hg_meas.lintegral_prod_left
  have hB_meas : Measurable B := by
    have hpow : Measurable (fun z : (Fin m → ℝ) × (Fin n → ℝ) => (g z.1 z.2) ^ (3 / 2 : ℝ)) := by
      simpa [Function.uncurry] using hg_meas.pow_const (3 / 2 : ℝ)
    simpa [B, μm, μn, Function.uncurry] using hpow.lintegral_prod_right.pow_const (2 / 3 : ℝ)
  have hg_left_meas : ∀ y, AEMeasurable (fun x : Fin m → ℝ => g x y) μm := by
    intro y
    exact (hg_meas.comp measurable_prodMk_right).aemeasurable
  have hg_right_meas : ∀ x, AEMeasurable (fun y : Fin n → ℝ => g x y) μn := by
    intro x
    exact (hg_meas.comp measurable_prodMk_left).aemeasurable
  have hS_eq :
      S = ∫⁻ y : Fin n → ℝ, ∫⁻ x : Fin m → ℝ, g x y * (A y) ^ (1 / 2 : ℝ) ∂μm ∂μn := by
    unfold S A
    refine lintegral_congr_ae (Filter.Eventually.of_forall ?_)
    intro y
    calc
      (∫⁻ x : Fin m → ℝ, g x y ∂μm) ^ (3 / 2 : ℝ)
          = (∫⁻ x : Fin m → ℝ, g x y ∂μm) * (∫⁻ x : Fin m → ℝ, g x y ∂μm) ^ (1 / 2 : ℝ) := by
              rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
              rw [ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), ENNReal.rpow_one]
      _ = ∫⁻ x : Fin m → ℝ, g x y * (∫⁻ x : Fin m → ℝ, g x y ∂μm) ^ (1 / 2 : ℝ) ∂μm := by
            rw [lintegral_mul_const'' ((∫⁻ x : Fin m → ℝ, g x y ∂μm) ^ (1 / 2 : ℝ)) (hg_left_meas y)]
  have hprod_meas :
      Measurable (fun z : (Fin m → ℝ) × (Fin n → ℝ) => g z.1 z.2 * (A z.2) ^ (1 / 2 : ℝ)) := by
    exact hg_meas.mul (((hA_meas.pow_const (1 / 2 : ℝ)).comp measurable_snd))
  have hpoint :
      ∀ x : Fin m → ℝ,
        ∫⁻ y : Fin n → ℝ, g x y * (A y) ^ (1 / 2 : ℝ) ∂μn
          ≤ B x * S ^ (1 / 3 : ℝ) := by
    intro x
    have hfg :
        ∀ y : Fin n → ℝ,
          (g x y ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) * (A y ^ (3 / 2 : ℝ)) ^ ((3 : ℝ)⁻¹)
            =
          g x y * A y ^ (1 / 2 : ℝ) := by
      intro y
      calc
        (g x y ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) * (A y ^ (3 / 2 : ℝ)) ^ ((3 : ℝ)⁻¹)
            = g x y ^ ((3 / 2 : ℝ) * (2 / 3 : ℝ)) * A y ^ ((3 / 2 : ℝ) * ((3 : ℝ)⁻¹)) := by
                rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        _ = g x y ^ (1 : ℝ) * A y ^ (1 / 2 : ℝ) := by
              rw [show (3 / 2 : ℝ) * (2 / 3 : ℝ) = (1 : ℝ) by norm_num]
              rw [show (3 / 2 : ℝ) * ((3 : ℝ)⁻¹) = (1 / 2 : ℝ) by norm_num]
        _ = g x y * A y ^ (1 / 2 : ℝ) := by
              rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, pow_one]
    have hleft_eq :
        ∫⁻ y : Fin n → ℝ, g x y * (A y) ^ (1 / 2 : ℝ) ∂μn
          =
        ∫⁻ y : Fin n → ℝ,
          (g x y ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) * (A y ^ (3 / 2 : ℝ)) ^ ((3 : ℝ)⁻¹) ∂μn := by
      refine lintegral_congr_ae (Filter.Eventually.of_forall ?_)
      intro y
      symm
      exact hfg y
    have hh :=
      (ENNReal.lintegral_mul_norm_pow_le
        (μ := μn)
        (f := fun y : Fin n → ℝ => (g x y) ^ (3 / 2 : ℝ))
        (g := fun y : Fin n → ℝ => (A y) ^ (3 / 2 : ℝ))
        (p := (2 / 3 : ℝ))
        (q := ((3 : ℝ)⁻¹))
        ((hg_right_meas x).pow_const (3 / 2 : ℝ))
        (hA_meas.aemeasurable.pow_const (3 / 2 : ℝ))
        (by norm_num)
        (by norm_num)
        (by norm_num))
    calc
      ∫⁻ y : Fin n → ℝ, g x y * (A y) ^ (1 / 2 : ℝ) ∂μn
          =
        ∫⁻ y : Fin n → ℝ,
          (g x y ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) * (A y ^ (3 / 2 : ℝ)) ^ ((3 : ℝ)⁻¹) ∂μn := hleft_eq
      _ ≤
        (∫⁻ y : Fin n → ℝ, (g x y) ^ (3 / 2 : ℝ) ∂μn) ^ (2 / 3 : ℝ) *
          (∫⁻ y : Fin n → ℝ, (A y) ^ (3 / 2 : ℝ) ∂μn) ^ ((3 : ℝ)⁻¹) := hh
      _ = B x * S ^ (1 / 3 : ℝ) := by
        simp [B, S]
  have hstep :
      S ≤ (∫⁻ x : Fin m → ℝ, B x ∂μm) * S ^ (1 / 3 : ℝ) := by
    calc
      S = ∫⁻ y : Fin n → ℝ, ∫⁻ x : Fin m → ℝ, g x y * (A y) ^ (1 / 2 : ℝ) ∂μm ∂μn := hS_eq
      _ = ∫⁻ x : Fin m → ℝ, ∫⁻ y : Fin n → ℝ, g x y * (A y) ^ (1 / 2 : ℝ) ∂μn ∂μm := by
            simpa [Function.uncurry, mul_comm, mul_left_comm, mul_assoc] using
              (MeasureTheory.lintegral_lintegral_swap
                (μ := μn) (ν := μm)
                (f := fun y x => g x y * (A y) ^ (1 / 2 : ℝ))
                ((hprod_meas.comp measurable_swap).aemeasurable))
      _ ≤ ∫⁻ x : Fin m → ℝ, B x * S ^ (1 / 3 : ℝ) ∂μm := by
            refine lintegral_mono ?_
            intro x
            exact hpoint x
      _ = (∫⁻ x : Fin m → ℝ, B x ∂μm) * S ^ (1 / 3 : ℝ) := by
            rw [lintegral_mul_const'' (S ^ (1 / 3 : ℝ)) hB_meas.aemeasurable]
  by_cases hS_zero : S = 0
  · have hfinal : S ^ (2 / 3 : ℝ) ≤ ∫⁻ x : Fin m → ℝ, B x ∂μm := by
      simp [hS_zero]
    simpa [hlhs, hrhs] using hfinal
  · have hS_third_ne_zero : S ^ (1 / 3 : ℝ) ≠ 0 := by
      intro h
      rcases ENNReal.rpow_eq_zero_iff.mp h with hzero | htop
      · exact hS_zero hzero.1
      · linarith
    have hS_third_ne_top : S ^ (1 / 3 : ℝ) ≠ ⊤ := by
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hS_top
    have hmul :
        S ^ (2 / 3 : ℝ) * S ^ (1 / 3 : ℝ) = S := by
      rw [← ENNReal.rpow_add _ _ hS_zero hS_top]
      rw [show (2 / 3 : ℝ) + 1 / 3 = (1 : ℝ) by norm_num, ENNReal.rpow_one]
    have hstep' :
        S ^ (2 / 3 : ℝ) * S ^ (1 / 3 : ℝ)
          ≤
        (∫⁻ x : Fin m → ℝ, B x ∂μm) * S ^ (1 / 3 : ℝ) := by
      calc
        S ^ (2 / 3 : ℝ) * S ^ (1 / 3 : ℝ) = S := hmul
        _ ≤ (∫⁻ x : Fin m → ℝ, B x ∂μm) * S ^ (1 / 3 : ℝ) := hstep
    have hstep'' :
        S ^ (1 / 3 : ℝ) * S ^ (2 / 3 : ℝ)
          ≤
        S ^ (1 / 3 : ℝ) * ∫⁻ x : Fin m → ℝ, B x ∂μm := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hstep'
    have hfinal :
        S ^ (2 / 3 : ℝ) ≤ ∫⁻ x : Fin m → ℝ, B x ∂μm := by
      exact (ENNReal.mul_le_mul_iff_right hS_third_ne_zero hS_third_ne_top).mp hstep''
    simpa [hlhs, hrhs] using hfinal

end

end
end UniqueGames
