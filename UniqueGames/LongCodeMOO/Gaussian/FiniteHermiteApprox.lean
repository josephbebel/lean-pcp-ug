import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Gaussian.Hypercontractivity.OU.Concrete
import UniqueGames.LongCodeMOO.Gaussian.Witness
import Gaussian.Hermite.ComposedIntegrable
import Gaussian.Hermite.Multi.Normalized
import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.NoiseOpReduction

/-!
# Bounded cutoffs of finite Hermite sums

The truncations `mooCutoff m g` of a finite Hermite sum `g` (set to `0` where `|g| > m`) converge
to `g` as `m → ∞`:
- pointwise;
- in `L²` of the standard Gaussian measure;
- after applying the Gaussian noise operator, pointwise.

These limits extend the Gaussian estimate `E|U_{1/√2} f|³ ≤ (E f²)^{3/2}` from bounded `f`
(`Gaussian.Hypercontractivity.OU.Concrete`) to finite Hermite sums.
-/

namespace UniqueGames
section

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- Bounded cutoff of a real-valued function. -/
def mooCutoff {α : Type*} (M : ℝ) (f : α → ℝ) : α → ℝ :=
  fun x => if |f x| ≤ M then f x else 0

lemma measurable_mooCutoff {α : Type*} [MeasurableSpace α]
    {M : ℝ} {f : α → ℝ} (hf : Measurable f) :
    Measurable (mooCutoff M f) := by
  classical
  unfold mooCutoff
  change Measurable ({x | |f x| ≤ M}.piecewise f fun _ => 0)
  refine Measurable.piecewise (s := {x | |f x| ≤ M}) ?_ hf measurable_const
  exact measurableSet_le hf.abs measurable_const

lemma abs_mooCutoff_le {α : Type*} {M : ℝ} {f : α → ℝ}
    (hM : 0 ≤ M) (x : α) :
    |mooCutoff M f x| ≤ M := by
  unfold mooCutoff
  by_cases hx : |f x| ≤ M
  · simp [hx]
  · simp [hx, hM]

lemma abs_mooCutoff_le_abs {α : Type*} {M : ℝ} {f : α → ℝ} (x : α) :
    |mooCutoff M f x| ≤ |f x| := by
  unfold mooCutoff
  by_cases hx : |f x| ≤ M
  · simp [hx]
  · simp [hx]

lemma tendsto_mooCutoff_atTop {α : Type*} (f : α → ℝ) (x : α) :
    Filter.Tendsto (fun m : ℕ => mooCutoff (m : ℝ) f x) Filter.atTop (nhds (f x)) := by
  have hevent :
      ∀ᶠ m : ℕ in Filter.atTop, mooCutoff (m : ℝ) f x = f x := by
    refine Filter.eventually_atTop.2 ?_
    refine ⟨⌈|f x|⌉₊, ?_⟩
    intro m hm
    have hm' : |f x| ≤ (m : ℝ) := by
      calc
        |f x| ≤ (⌈|f x|⌉₊ : ℝ) := by exact Nat.le_ceil _
        _ ≤ (m : ℝ) := by exact_mod_cast hm
    unfold mooCutoff
    simp [hm']
  have hevent' :
      (fun m : ℕ => mooCutoff (m : ℝ) f x) =ᶠ[Filter.atTop] fun _ => f x := by
    filter_upwards [hevent] with m hm
    simp [hm]
  exact Filter.Tendsto.congr' hevent'.symm tendsto_const_nhds

lemma integrable_hermiteNormalizedMulti_affine_gaussianPi_local
    {n : ℕ} (α : Fin n → ℕ) (ρ σ : ℝ) (x : Fin n → ℝ) :
    Integrable
      (fun z : Fin n → ℝ =>
        hermiteNormalizedMulti (n := n) α
          (fun i => ρ * x i + σ * z i))
      (Gaussian.gaussianPi n) := by
  exact integrable_hermiteNormalizedMulti_affine_gaussianPi (n := n) α ρ σ x

lemma integrable_mooFiniteHermiteSum_affine_gaussianPi
    {n : ℕ} {ι : Type*} [Fintype ι]
    (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ)
    (ρ σ : ℝ) (x : Fin n → ℝ) :
    Integrable
      (fun z : Fin n → ℝ =>
        mooFiniteHermiteSum (n := n) s α c
          (fun i => ρ * x i + σ * z i))
      (Gaussian.gaussianPi n) := by
  unfold mooFiniteHermiteSum
  refine MeasureTheory.integrable_finsetSum s ?_
  intro i hi
  exact
    (integrable_hermiteNormalizedMulti_affine_gaussianPi (n := n) (α i) ρ σ x).const_mul (c i)

/-- For a finite Hermite sum `g`, `U_ρ (mooCutoff m g) x → U_ρ g x` as `m → ∞`, by dominated
convergence. -/
lemma tendsto_gaussianNoiseOp_mooCutoff_mooFiniteHermiteSum
    {n : ℕ} {ι : Type*} [Fintype ι]
    (ρ : ℝ) (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ) (x : Fin n → ℝ) :
    Filter.Tendsto
      (fun m : ℕ =>
        gaussianNoiseOp n ρ
          (mooCutoff (m : ℝ) (mooFiniteHermiteSum (n := n) s α c)) x)
      Filter.atTop
      (nhds (gaussianNoiseOp n ρ (mooFiniteHermiteSum (n := n) s α c) x)) := by
  let μ := Gaussian.gaussianPi n
  let g := mooFiniteHermiteSum (n := n) s α c
  let affine : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun z i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i
  have h_meas :
      ∀ m : ℕ,
        AEStronglyMeasurable (fun z : Fin n → ℝ => mooCutoff (m : ℝ) g (affine z)) μ := by
    intro m
    exact ((measurable_mooCutoff (measurable_mooFiniteHermiteSum (n := n) s α c)).comp
      (Measurable.of_eval (fun i =>
        (measurable_const.mul (measurable_const)).add
      (measurable_const.mul (measurable_pi_apply i))))).aestronglyMeasurable
  have h_bound_int :
      Integrable (fun z : Fin n → ℝ => g (affine z)) μ :=
    integrable_mooFiniteHermiteSum_affine_gaussianPi (n := n) s α c ρ (Real.sqrt (1 - ρ ^ 2)) x
  have h_bound :
      ∀ m : ℕ, ∀ᵐ z ∂μ, ‖mooCutoff (m : ℝ) g (affine z)‖ ≤ ‖g (affine z)‖ := by
    intro m
    filter_upwards with z
    simpa [Real.norm_eq_abs] using abs_mooCutoff_le_abs (M := (m : ℝ)) (f := g) (affine z)
  have h_lim :
      ∀ᵐ z ∂μ,
        Filter.Tendsto (fun m : ℕ => mooCutoff (m : ℝ) g (affine z))
          Filter.atTop (nhds (g (affine z))) := by
    refine Filter.Eventually.of_forall ?_
    intro z
    simpa [g] using tendsto_mooCutoff_atTop g (affine z)
  unfold gaussianNoiseOp
  simpa [μ, g, affine] using
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := μ)
      (F := fun m z => mooCutoff (m : ℝ) g (affine z))
      (f := fun z => g (affine z))
      (bound := fun z => ‖g (affine z)‖)
      h_meas
      h_bound_int.norm
      h_bound
      h_lim

/-- For a finite Hermite sum `g`, `E[(mooCutoff m g)²] → E[g²]` as `m → ∞`. -/
lemma tendsto_gaussianMean_sq_mooCutoff_mooFiniteHermiteSum
    {n : ℕ} {ι : Type*} [Fintype ι]
    (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ) :
    Filter.Tendsto
      (fun m : ℕ =>
        Gaussian.gaussianMean n
          (fun z => (mooCutoff (m : ℝ) (mooFiniteHermiteSum (n := n) s α c) z) ^ (2 : ℕ)))
      Filter.atTop
      (nhds (Gaussian.gaussianMean n
        (fun z => (mooFiniteHermiteSum (n := n) s α c z) ^ (2 : ℕ)))) := by
  let μ := Gaussian.gaussianPi n
  let g := mooFiniteHermiteSum (n := n) s α c
  have h_meas :
      ∀ m : ℕ,
        AEStronglyMeasurable (fun z : Fin n → ℝ => (mooCutoff (m : ℝ) g z) ^ (2 : ℕ)) μ := by
    intro m
    exact ((measurable_mooCutoff (measurable_mooFiniteHermiteSum (n := n) s α c)).pow_const 2).aestronglyMeasurable
  have h_bound_int :
      Integrable (fun z : Fin n → ℝ => (g z) ^ (2 : ℕ)) μ :=
    integrable_sq_mooFiniteHermiteSum (n := n) s α c
  have h_bound :
      ∀ m : ℕ, ∀ᵐ z ∂μ,
        ‖(mooCutoff (m : ℝ) g z) ^ (2 : ℕ)‖ ≤ ‖(g z) ^ (2 : ℕ)‖ := by
    intro m
    filter_upwards with z
    have h1 : |mooCutoff (m : ℝ) g z| ≤ |g z| := abs_mooCutoff_le_abs (M := (m : ℝ)) (f := g) z
    have hsq : (mooCutoff (m : ℝ) g z) ^ (2 : ℕ) ≤ (g z) ^ (2 : ℕ) := by
      simpa [pow_two, sq] using sq_le_sq.mpr h1
    have hcut_sq_nonneg : 0 ≤ (mooCutoff (m : ℝ) g z) ^ (2 : ℕ) := by positivity
    have hg_sq_nonneg : 0 ≤ (g z) ^ (2 : ℕ) := by positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg hcut_sq_nonneg, abs_of_nonneg hg_sq_nonneg] using hsq
  have h_lim :
      ∀ᵐ z ∂μ,
        Filter.Tendsto
          (fun m : ℕ => (mooCutoff (m : ℝ) g z) ^ (2 : ℕ))
          Filter.atTop
          (nhds ((g z) ^ (2 : ℕ))) := by
    refine Filter.Eventually.of_forall ?_
    intro z
    exact (tendsto_mooCutoff_atTop g z).pow 2
  unfold Gaussian.gaussianMean _root_.gaussianMean
  simpa [μ, g] using
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := μ)
      (F := fun m z => (mooCutoff (m : ℝ) g z) ^ (2 : ℕ))
      (f := fun z => (g z) ^ (2 : ℕ))
      (bound := fun z => ‖(g z) ^ (2 : ℕ)‖)
      h_meas
      h_bound_int.norm
      h_bound
      h_lim

end

end
end UniqueGames
