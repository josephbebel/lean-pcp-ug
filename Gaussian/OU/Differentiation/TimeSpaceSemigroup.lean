import Gaussian.OU.Differentiation.TimeSpace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Order.Filter.Basic

/-!
# Spacetime differentiability of the Ornstein–Uhlenbeck semigroup

For a `C²` function `g` on `Fin n → ℝ` such that `g` and its gradient grow at most polynomially,
the map `(t, x) ↦ P_t g(x)` (with `P_t = ornsteinUhlenbeck' n t`) is Fréchet differentiable at
every point with `t > 0` (`differentiableAt_ornsteinUhlenbeck'_timeSpace`). The proof
differentiates `P_t g(x) = E[g(ouPath t x Z)]` under the Gaussian integral, using
`hasFDerivAt_integral_of_dominated_of_fderiv_le` with a polynomial dominating function.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped BigOperators
open Classical

noncomputable section

namespace OrnsteinUhlenbeck

variable {n : ℕ}

/-- The standard Gaussian measure on `Space n = Fin n → ℝ`. -/
private def γn (n : ℕ) : Measure (Space n) :=
  Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

/-!
## Bounds on Fréchet derivatives in the coordinate model `Fin n → ℝ`

These bounds give the dominating function needed to apply
`hasFDerivAt_integral_of_dominated_of_fderiv_le` to the Ornstein–Uhlenbeck semigroup in
spacetime.
-/

lemma norm_fderiv_le_sum_norm_gradient' (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) (x : Space n) :
    ‖fderiv ℝ g x‖ ≤ ∑ i : Fin n, ‖gradient' g x i‖ := by
  classical
  have h_nonneg : 0 ≤ ∑ i : Fin n, ‖gradient' g x i‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [ContinuousLinearMap.opNorm_le_iff h_nonneg]
  intro v
  -- Use the gradient' characterization of `fderiv`, then triangle inequality and `‖v i‖ ≤ ‖v‖`.
  have hinner :
      fderiv ℝ g x v = ∑ i : Fin n, gradient' g x i * v i := by
    simp [inner_gradient'_eq_fderiv (n := n) (f := g) (hf := hg) (x := x) (v := v)]
  rw [hinner]
  have hsum :
      ‖∑ i : Fin n, gradient' g x i * v i‖ ≤ ∑ i : Fin n, ‖gradient' g x i * v i‖ := by
    classical
    simpa using
      (norm_sum_le (s := (Finset.univ : Finset (Fin n)))
        (f := fun i : Fin n => gradient' g x i * v i))
  refine hsum.trans ?_
  have hterm :
      ∀ i : Fin n, ‖gradient' g x i * v i‖ ≤ ‖gradient' g x i‖ * ‖v‖ := by
    intro i
    have hv : ‖v i‖ ≤ ‖v‖ := norm_le_pi_norm v i
    calc
      ‖gradient' g x i * v i‖ = ‖gradient' g x i‖ * ‖v i‖ := by simp [norm_mul, mul_comm]
      _ ≤ ‖gradient' g x i‖ * ‖v‖ := by
            exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  calc
    (∑ i : Fin n, ‖gradient' g x i * v i‖)
        ≤ ∑ i : Fin n, (‖gradient' g x i‖ * ‖v‖) := by
              refine Finset.sum_le_sum ?_
              intro i _; exact hterm i
    _ = (∑ i : Fin n, ‖gradient' g x i‖) * ‖v‖ := by
          classical
          simpa using (Finset.sum_mul (s := (Finset.univ : Finset (Fin n)))
            (f := fun i : Fin n => ‖gradient' g x i‖) (a := ‖v‖)).symm

lemma norm_fderiv_le_of_forall_norm_gradient_le {g : Space n → ℝ} (hg : ContDiff ℝ 1 g)
    {C m : ℝ} (hgrad : ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖ ^ m)) :
    ∀ y, ‖fderiv ℝ g y‖ ≤ (n : ℝ) * C * (1 + ‖y‖ ^ m) := by
  intro y
  have hsum :
      ‖fderiv ℝ g y‖ ≤ ∑ i : Fin n, ‖gradient' g y i‖ :=
    norm_fderiv_le_sum_norm_gradient' (n := n) g hg y
  have hsum' :
      (∑ i : Fin n, ‖gradient' g y i‖) ≤ (n : ℝ) * C * (1 + ‖y‖ ^ m) := by
    calc
      (∑ i : Fin n, ‖gradient' g y i‖)
          ≤ ∑ _i : Fin n, (C * (1 + ‖y‖ ^ m)) := by
                refine Finset.sum_le_sum ?_
                intro i _; exact hgrad i y
      _ = (n : ℝ) * C * (1 + ‖y‖ ^ m) := by simp [Finset.sum_const, mul_assoc, mul_left_comm, mul_comm]
  exact hsum.trans hsum'

lemma norm_ouPathFDeriv_le (t : ℝ) (x z : Space n) :
    ‖ouPathFDeriv (n := n) t x z‖ ≤ ‖ouPathDeriv (n := n) t x z‖ + |ouRho t| := by
  classical
  -- `‖L‖ ≤ c` if `‖L p‖ ≤ c * ‖p‖` for all `p`.
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro p
  have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have hρ : ‖ouRho t‖ = |ouRho t| := by simp [Real.norm_eq_abs]
  -- Expand `ouPathFDeriv` on `p` and bound by triangle inequality.
  have happly :
      ouPathFDeriv (n := n) t x z p = p.1 • ouPathDeriv (n := n) t x z + ouRho t • p.2 := by
    simpa using ouPathFDeriv_apply (n := n) t x z p
  calc
    ‖ouPathFDeriv (n := n) t x z p‖
        = ‖p.1 • ouPathDeriv (n := n) t x z + ouRho t • p.2‖ := by simp [happly]
    _ ≤ ‖p.1 • ouPathDeriv (n := n) t x z‖ + ‖ouRho t • p.2‖ := norm_add_le _ _
    _ = ‖p.1‖ * ‖ouPathDeriv (n := n) t x z‖ + ‖ouRho t‖ * ‖p.2‖ := by
          simp [norm_smul]
    _ ≤ ‖p‖ * ‖ouPathDeriv (n := n) t x z‖ + ‖ouRho t‖ * ‖p‖ := by
          gcongr
    _ = (‖ouPathDeriv (n := n) t x z‖ + ‖ouRho t‖) * ‖p‖ := by ring
    _ = (‖ouPathDeriv (n := n) t x z‖ + |ouRho t|) * ‖p‖ := by simp [hρ]

private lemma one_add_rpow_le_two_mul_one_add_rpow_succ {r m : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) :
    1 + r ^ m ≤ 2 * (1 + r ^ (m + 1)) := by
  by_cases h : r ≤ 1
  · have hrpow : r ^ m ≤ 1 := by simpa using Real.rpow_le_one hr h hm
    have hrpow' : 0 ≤ r ^ (m + 1) := Real.rpow_nonneg hr _
    nlinarith
  · have hr1 : 1 ≤ r := le_of_not_ge h
    have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr1
    have hmono : r ^ m ≤ r ^ (m + 1) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith : m ≤ m + 1)
    have hrpow' : 0 ≤ r ^ (m + 1) := Real.rpow_nonneg hr _
    nlinarith [hmono, hrpow']

private lemma mul_one_add_rpow_le_two_mul_one_add_rpow_succ {r m A B : ℝ}
    (hr : 0 ≤ r) (hm : 0 ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (A + B * r) * (1 + r ^ m) ≤ (2 * (A + B)) * (1 + r ^ (m + 1)) := by
  have hA1 : A * (1 + r ^ m) ≤ (2 * A) * (1 + r ^ (m + 1)) := by
    have h1 : (1 + r ^ m) ≤ 2 * (1 + r ^ (m + 1)) :=
      one_add_rpow_le_two_mul_one_add_rpow_succ (r := r) hr hm
    have hA' : 0 ≤ A := hA
    have := mul_le_mul_of_nonneg_left h1 hA'
    simpa [mul_assoc, mul_left_comm, mul_comm, two_mul] using this
  have hBr :
      (B * r) * (1 + r ^ m) ≤ (2 * B) * (1 + r ^ (m + 1)) := by
    have hmul :=
      mul_one_add_rpow_le_two_mul_one_add_rpow_add_one (r := r) (m := m) hr hm
    have hB' : 0 ≤ B := hB
    have := mul_le_mul_of_nonneg_left hmul hB'
    simpa [mul_assoc, mul_left_comm, mul_comm, two_mul, add_assoc] using this
  calc
    (A + B * r) * (1 + r ^ m) = A * (1 + r ^ m) + (B * r) * (1 + r ^ m) := by ring
    _ ≤ (2 * A) * (1 + r ^ (m + 1)) + (2 * B) * (1 + r ^ (m + 1)) := by gcongr
    _ = (2 * (A + B)) * (1 + r ^ (m + 1)) := by ring

/-!
## Spacetime differentiability of the Ornstein–Uhlenbeck semigroup
-/

set_option maxHeartbeats 800000 in
/-- For `t₀ > 0` and a `C²` function `g` such that `|g(y)| ≤ C₀(1 + ‖y‖^{m₀})` and every partial
derivative satisfies `|∂ᵢg(y)| ≤ C₁(1 + ‖y‖^{m₁})`, the map `(t, x) ↦ P_t g(x)` is differentiable
at `(t₀, x₀)`. -/
theorem differentiableAt_ornsteinUhlenbeck'_timeSpace
    (g : Space n → ℝ) (t₀ : ℝ) (x₀ : Space n) (ht₀ : 0 < t₀)
    (hg2 : ContDiff ℝ 2 g)
    {C0 m0 : ℝ} (hC0 : 0 < C0) (hm0 : 0 ≤ m0)
    (hg0 : ∀ y, ‖g y‖ ≤ C0 * (1 + ‖y‖ ^ m0))
    {C1 m1 : ℝ} (hC1 : 0 < C1) (hm1 : 0 ≤ m1)
    (hg1 : ∀ i y, ‖gradient' g y i‖ ≤ C1 * (1 + ‖y‖ ^ m1)) :
    DifferentiableAt ℝ (fun p : TimeSpace n => ornsteinUhlenbeck' n p.1 g p.2) (t₀, x₀) := by
  classical
  -- Choose a small time radius where `ouSigma` stays bounded below.
  rcases exists_ouSigma_half_le_on_ball (s := t₀) ht₀ with ⟨εσ, hεσ_pos, hσ_half⟩
  -- cap the radius by 1, so that t₀ + ε ≤ t₀ + 1
  set ε : ℝ := min (t₀ / 2) (min εσ 1)
  have hε_pos : 0 < ε := by
    have ht2 : 0 < t₀ / 2 := by linarith
    exact lt_min ht2 (lt_min hεσ_pos (by norm_num))
  have hε_le : ε ≤ εσ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le_t2 : ε ≤ t₀ / 2 := min_le_left _ _
  have hε_le_one : ε ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)

  -- Set up `F(p,z) = g(ouPath p z)` and its candidate derivative.
  let F : TimeSpace n → Space n → ℝ := fun p z => g (ouPath (n := n) p.1 p.2 z)
  let F' : TimeSpace n → Space n → TimeSpace n →L[ℝ] ℝ := fun p z =>
    (fderiv ℝ g (ouPath (n := n) p.1 p.2 z)).comp (ouPathFDeriv (n := n) p.1 p.2 z)

  have hF_repr :
      (fun p : TimeSpace n => ornsteinUhlenbeck' n p.1 g p.2) =
        fun p => ∫ z : Space n, F p z ∂γn n := by
    funext p
    simpa [F, γn] using (ornsteinUhlenbeck'_eq_integral_ouPath (n := n) (t := p.1) (f := g) (x := p.2))

  -- measurability holds for every parameter, by continuity
  have hF_meas : ∀ᶠ p in nhds (t₀, x₀), AEStronglyMeasurable (F p) (γn n) := by
    have hall : ∀ p : TimeSpace n, AEStronglyMeasurable (F p) (γn n) := by
      intro p
      have hcont : Continuous fun z : Space n => F p z :=
        (hg2.continuous.comp (continuous_ouPath_z (n := n) p.1 p.2))
      exact hcont.aestronglyMeasurable
    refine Filter.mem_of_superset (Filter.univ_mem) ?_
    intro p _hp
    exact hall p

  -- Integrability at the base point from polynomial growth of `g`.
  have hF_int : Integrable (F (t₀, x₀)) (γn n) := by
    simpa [F, γn] using
      (integrable_comp_ouPath_of_polynomial_growth (n := n) (s := t₀) (hs := (le_of_lt ht₀))
        (x := x₀) (g := g) (hg_cont := hg2.continuous) (C := C0) (m := m0) hC0 hm0 hg0)

  -- Continuity (hence a.e. strong measurability) of the derivative integrand at the base point.
  have hF'_meas : AEStronglyMeasurable (F' (t₀, x₀)) (γn n) := by
    -- `z ↦ fderiv g (ouPath t₀ x₀ z)` is continuous since `g ∈ C²` and `ouPath` is continuous in `z`.
    have hfderiv_cont : Continuous (fderiv ℝ g) :=
      (hg2.fderiv_right (m := (0 : ℕ∞))
        (by
          simp)).continuous
    have hA : Continuous fun z : Space n => fderiv ℝ g (ouPath (n := n) t₀ x₀ z) :=
      hfderiv_cont.comp (continuous_ouPath_z (n := n) t₀ x₀)
    -- `z ↦ ouPathFDeriv t₀ x₀ z` is continuous (affine in `z`).
    have hderivZ : Continuous fun z : Space n => ouPathDeriv (n := n) t₀ x₀ z := by
      -- `ouPathDeriv = (-ouRho t₀) • x₀ + (e^{-2t₀} / ouSigma t₀) • z`
      have h1 : Continuous fun z : Space n => (-ouRho t₀) • x₀ := by
        simpa using (continuous_const : Continuous fun _ : Space n => (-ouRho t₀) • x₀)
      have h2 : Continuous fun z : Space n => (Real.exp (-2 * t₀) / ouSigma t₀) • z := by
        change Continuous
          ((fun _ : Space n => (Real.exp (-2 * t₀) / ouSigma t₀)) • fun z : Space n => z)
        exact (continuous_const.smul (continuous_id : Continuous fun z : Space n => z))
      exact (h1.add h2).congr (by
        intro z
        simp [ouPathDeriv_eq, add_comm])
    have hB : Continuous fun z : Space n => ouPathFDeriv (n := n) t₀ x₀ z := by
      -- `ouPathFDeriv = fst.smulRight (ouPathDeriv) + ouRho t₀ • snd`.
      have hfst : Continuous fun z : Space n =>
          (ContinuousLinearMap.fst ℝ ℝ (Space n)).smulRight (ouPathDeriv (n := n) t₀ x₀ z) := by
        have hlin :
            Continuous fun w : Space n =>
              (ContinuousLinearMap.fst ℝ ℝ (Space n)).smulRight w := by
          change Continuous
            (((ContinuousLinearMap.smulRightL ℝ (TimeSpace n) (Space n))
              (ContinuousLinearMap.fst ℝ ℝ (Space n))) :
                Space n → TimeSpace n →L[ℝ] Space n)
          exact
            ContinuousLinearMap.continuous
              (ContinuousLinearMap.smulRightL ℝ (TimeSpace n) (Space n)
                (ContinuousLinearMap.fst ℝ ℝ (Space n)))
        exact hlin.comp hderivZ
      have hsnd : Continuous fun _z : Space n =>
          (ouRho t₀) • (ContinuousLinearMap.snd ℝ ℝ (Space n)) := by
        simpa using (continuous_const : Continuous fun _ : Space n =>
          (ouRho t₀) • (ContinuousLinearMap.snd ℝ ℝ (Space n)))
      exact (hfst.add hsnd).congr (by
        intro z
        simp [ouPathFDeriv])
    have hC :
        Continuous fun z : Space n =>
          (ContinuousLinearMap.compL ℝ (TimeSpace n) (Space n) ℝ)
            (fderiv ℝ g (ouPath (n := n) t₀ x₀ z)) :=
      (ContinuousLinearMap.continuous _).comp hA
    have hcomp : Continuous fun z : Space n =>
        (ContinuousLinearMap.compL ℝ (TimeSpace n) (Space n) ℝ)
          (fderiv ℝ g (ouPath (n := n) t₀ x₀ z)) (ouPathFDeriv (n := n) t₀ x₀ z) :=
      (Continuous.clm_apply hC hB)
    exact hcomp.aestronglyMeasurable

  -- Uniform domination on the parameter ball.
  let A : ℝ := ‖x₀‖ + ε
  let K : ℝ := 1 + (2 : ℝ) ^ m1 * A ^ m1 + (2 : ℝ) ^ m1
  let B : ℝ := 2 / ouSigma t₀
  let Ctot : ℝ := (n : ℝ) * C1 * K * (2 * (A + 1 + B))
  let bound : Space n → ℝ := fun z => Ctot * (1 + ‖z‖ ^ (m1 + 1))

  have h_bound : ∀ᵐ z ∂(γn n), ∀ p ∈ Metric.ball (t₀, x₀) ε, ‖F' p z‖ ≤ bound z := by
    refine ae_of_all _ ?_
    intro z p hp
    have ht_mem : p.1 ∈ Metric.ball t₀ ε := by
      have : dist p.1 t₀ < ε := by
        have hle : dist p.1 t₀ ≤ dist p (t₀, x₀) := by
          simpa [dist_eq_norm] using (norm_fst_le (p - (t₀, x₀)))
        have hdist : dist p (t₀, x₀) < ε := by simpa [Metric.mem_ball] using hp
        exact lt_of_le_of_lt hle hdist
      simpa [Metric.mem_ball] using this
    have ht_pos : 0 < p.1 := by
      have hdist : dist p.1 t₀ < ε := by simpa [Metric.mem_ball] using ht_mem
      have habs : |p.1 - t₀| < ε := by simpa [Real.dist_eq] using hdist
      have habs' : -ε < p.1 - t₀ ∧ p.1 - t₀ < ε := abs_lt.mp habs
      have hlower : t₀ - ε < p.1 := by linarith [habs'.1]
      have : t₀ / 2 < p.1 := by linarith [hlower, hε_le_t2]
      linarith
    have hx_le : ‖p.2‖ ≤ A := by
      have hx_dist : dist p.2 x₀ < ε := by
        have hle : dist p.2 x₀ ≤ dist p (t₀, x₀) := by
          simpa [dist_eq_norm] using (norm_snd_le (p - (t₀, x₀)))
        have hdist : dist p (t₀, x₀) < ε := by simpa [Metric.mem_ball] using hp
        exact lt_of_le_of_lt hle hdist
      have : ‖p.2 - x₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hx_dist
      have htri : ‖p.2‖ ≤ ‖x₀‖ + ‖p.2 - x₀‖ := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
          (norm_add_le x₀ (p.2 - x₀))
      have hx : ‖x₀‖ + ‖p.2 - x₀‖ ≤ ‖x₀‖ + ε := by
        simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left (le_of_lt this) ‖x₀‖
      exact le_trans htri (by simpa [A] using hx)

    -- Bound `‖fderiv g (ouPath p z)‖` by polynomial growth.
    have hg1' : ∀ y, ‖fderiv ℝ g y‖ ≤ (n : ℝ) * C1 * (1 + ‖y‖ ^ m1) :=
      norm_fderiv_le_of_forall_norm_gradient_le (n := n) (g := g)
        (hg := hg2.of_le (by simp)) hg1
    have hfderiv_ou :
        ‖fderiv ℝ g (ouPath (n := n) p.1 p.2 z)‖ ≤ (n : ℝ) * C1 * (K * (1 + ‖z‖ ^ m1)) := by
      have hpath0 : 0 ≤ p.1 := le_of_lt ht_pos
      have hpath : ‖ouPath (n := n) p.1 p.2 z‖ ≤ A + ‖z‖ := by
        have h0 : ‖ouPath (n := n) p.1 p.2 z‖ ≤ ‖p.2‖ + ‖z‖ :=
          ouPath_norm_le_of_nonneg (n := n) hpath0 p.2 z
        exact le_trans h0 (by gcongr)
      have hpoly :
          1 + ‖ouPath (n := n) p.1 p.2 z‖ ^ m1 ≤ K * (1 + ‖z‖ ^ m1) := by
        have hA : 0 ≤ A := by positivity
        simpa [K] using
          (one_add_rpow_norm_le_of_norm_le_const_add (n := n)
            (y := ouPath (n := n) p.1 p.2 z) (z := z) (A := A) (m := m1) hA hm1 hpath)
      calc
        ‖fderiv ℝ g (ouPath (n := n) p.1 p.2 z)‖
            ≤ (n : ℝ) * C1 * (1 + ‖ouPath (n := n) p.1 p.2 z‖ ^ m1) := hg1' _
        _ ≤ (n : ℝ) * C1 * (K * (1 + ‖z‖ ^ m1)) := by gcongr

    -- Bound `‖ouPathFDeriv‖` using the time-ball bound on `ouPathDeriv`.
    have ht_big : p.1 ∈ Set.Ioo (0 : ℝ) (t₀ + 1) := by
      have ht1 : p.1 < t₀ + 1 := by
        have hdist : dist p.1 t₀ < ε := by simpa [Metric.mem_ball] using ht_mem
        have habs : |p.1 - t₀| < ε := by simpa [Real.dist_eq] using hdist
        have habs' : -ε < p.1 - t₀ ∧ p.1 - t₀ < ε := abs_lt.mp habs
        have : p.1 < t₀ + ε := by linarith [habs'.2]
        have : t₀ + ε ≤ t₀ + 1 := by
          linarith [hε_le_one]
        linarith
      exact ⟨ht_pos, ht1⟩
    have hs : t₀ ∈ Set.Ioo (0 : ℝ) (t₀ + 1) := by constructor <;> linarith
    have hball_time : Metric.ball t₀ ε ⊆ Set.Ioo (0 : ℝ) (t₀ + 1) := by
      intro r hr
      have hrpos : 0 < r := by
        have hdist : dist r t₀ < ε := by simpa [Metric.mem_ball] using hr
        have habs : |r - t₀| < ε := by simpa [Real.dist_eq] using hdist
        have habs' : -ε < r - t₀ ∧ r - t₀ < ε := abs_lt.mp habs
        have : t₀ - ε < r := by linarith [habs'.1]
        have : t₀ / 2 < r := by linarith [this, hε_le_t2]
        linarith
      have hrlt : r < t₀ + 1 := by
        have hdist : dist r t₀ < ε := by simpa [Metric.mem_ball] using hr
        have habs : |r - t₀| < ε := by simpa [Real.dist_eq] using hdist
        have habs' : -ε < r - t₀ ∧ r - t₀ < ε := abs_lt.mp habs
        have : r < t₀ + ε := by linarith [habs'.2]
        have : t₀ + ε ≤ t₀ + 1 := by
          linarith [hε_le_one]
        linarith
      exact ⟨hrpos, hrlt⟩
    have hσ : ∀ r ∈ Metric.ball t₀ ε, ouSigma t₀ / 2 ≤ ouSigma r := by
      intro r hr
      exact hσ_half r (by
        have : dist r t₀ < ε := by simpa [Metric.mem_ball] using hr
        have hle' : dist r t₀ < εσ := lt_of_lt_of_le this hε_le
        simpa [Metric.mem_ball] using hle')
    have hderiv_bound :
        ‖ouPathDeriv (n := n) p.1 p.2 z‖ ≤ ‖p.2‖ + B * ‖z‖ := by
      have := norm_ouPathDeriv_le_of_mem_ball (n := n) (t := t₀ + 1) (s := t₀) hs
        (ε := ε) hball_time hσ (x := p.2) (z := z) p.1 ht_mem
      simpa [B, mul_assoc, mul_left_comm, mul_comm] using this
    have hρabs : |ouRho p.1| ≤ 1 := by
      have hp1_nonneg : 0 ≤ p.1 := le_of_lt ht_pos
      have hpos : 0 < ouRho p.1 := ouRho_pos (t := p.1)
      have hle : ouRho p.1 ≤ 1 := by
        have : -p.1 ≤ 0 := by linarith
        simpa [ouRho] using (Real.exp_le_one_iff.mpr this)
      simpa [abs_of_pos hpos] using hle
    have houPathF :
        ‖ouPathFDeriv (n := n) p.1 p.2 z‖ ≤ (A + 1) + B * ‖z‖ := by
      calc
        ‖ouPathFDeriv (n := n) p.1 p.2 z‖
            ≤ ‖ouPathDeriv (n := n) p.1 p.2 z‖ + |ouRho p.1| := norm_ouPathFDeriv_le (n := n) p.1 p.2 z
        _ ≤ (‖p.2‖ + B * ‖z‖) + 1 := by gcongr
        _ ≤ (A + B * ‖z‖) + 1 := by gcongr
        _ = (A + 1) + B * ‖z‖ := by ring

    -- ‖L ∘ M‖ ≤ ‖L‖ ‖M‖
    have hcomp_norm :
        ‖F' p z‖ ≤ ‖fderiv ℝ g (ouPath (n := n) p.1 p.2 z)‖ * ‖ouPathFDeriv (n := n) p.1 p.2 z‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hB0 : 0 ≤ B := by
      have htσ : 0 < ouSigma t₀ := ouSigma_pos (t := t₀) ht₀
      have : 0 ≤ (2 : ℝ) / ouSigma t₀ := by positivity
      simpa [B] using this
    have hA0 : 0 ≤ A + 1 := by positivity
    have hmul_poly :
        ‖ouPathFDeriv (n := n) p.1 p.2 z‖ * (1 + ‖z‖ ^ m1) ≤ (2 * (A + 1 + B)) * (1 + ‖z‖ ^ (m1 + 1)) := by
      have hm' : (A + 1 + B * ‖z‖) * (1 + ‖z‖ ^ m1) ≤ (2 * (A + 1 + B)) * (1 + ‖z‖ ^ (m1 + 1)) := by
        have := mul_one_add_rpow_le_two_mul_one_add_rpow_succ (r := ‖z‖) (m := m1)
          (A := A + 1) (B := B) hr0 hm1 hA0 hB0
        simpa [mul_assoc, add_assoc, add_left_comm, add_comm] using this
      have := mul_le_mul_of_nonneg_right houPathF (by positivity : 0 ≤ (1 + ‖z‖ ^ m1))
      exact le_trans this hm'
    calc
      ‖F' p z‖
          ≤ ‖fderiv ℝ g (ouPath (n := n) p.1 p.2 z)‖ * ‖ouPathFDeriv (n := n) p.1 p.2 z‖ := hcomp_norm
      _ ≤ ((n : ℝ) * C1 * (K * (1 + ‖z‖ ^ m1))) * ‖ouPathFDeriv (n := n) p.1 p.2 z‖ := by
            exact mul_le_mul_of_nonneg_right hfderiv_ou (norm_nonneg _)
      _ = ((n : ℝ) * C1 * K) * (‖ouPathFDeriv (n := n) p.1 p.2 z‖ * (1 + ‖z‖ ^ m1)) := by ring
      _ ≤ ((n : ℝ) * C1 * K) * ((2 * (A + 1 + B)) * (1 + ‖z‖ ^ (m1 + 1))) := by
            exact mul_le_mul_of_nonneg_left hmul_poly (by positivity)
      _ = Ctot * (1 + ‖z‖ ^ (m1 + 1)) := by
            simp [Ctot]
            ring

  have bound_integrable : Integrable bound (γn n) := by
    have hm_succ : 0 ≤ m1 + 1 := by linarith
    dsimp [bound]
    dsimp [γn]
    exact
      (polynomial_times_gaussian_integrable (n := n) (C := Ctot) (m := (m1 + 1)) hm_succ)

  have h_diff : ∀ᵐ z ∂(γn n), ∀ p ∈ Metric.ball (t₀, x₀) ε,
      HasFDerivAt (fun p : TimeSpace n => F p z) (F' p z) p := by
    refine ae_of_all _ ?_
    intro z p hp
    have ht_mem : p.1 ∈ Metric.ball t₀ ε := by
      have : dist p.1 t₀ < ε := by
        have hle : dist p.1 t₀ ≤ dist p (t₀, x₀) := by
          simpa [dist_eq_norm] using (norm_fst_le (p - (t₀, x₀)))
        have hdist : dist p (t₀, x₀) < ε := by simpa [Metric.mem_ball] using hp
        exact lt_of_le_of_lt hle hdist
      simpa [Metric.mem_ball] using this
    have ht_pos : 0 < p.1 := by
      have hdist : dist p.1 t₀ < ε := by simpa [Metric.mem_ball] using ht_mem
      have habs : |p.1 - t₀| < ε := by simpa [Real.dist_eq] using hdist
      have : t₀ - ε < p.1 := by
        have : -ε < p.1 - t₀ := (abs_lt.mp habs).1
        linarith
      have : t₀ / 2 < p.1 := by linarith [this, hε_le_t2]
      have ht2 : 0 < t₀ / 2 := by linarith [ht₀]
      exact lt_trans ht2 this
    -- Chain rule: `g ∘ ouPath`.
    have h_ou :
        HasFDerivAt (fun q : TimeSpace n => ouPath (n := n) q.1 q.2 z)
          (ouPathFDeriv (n := n) p.1 p.2 z) p := by
      simpa using (hasFDerivAt_ouPath_timeSpace (n := n) (t := p.1) (x := p.2) (z := z) ht_pos)
    have hg_diff : DifferentiableAt ℝ g (ouPath (n := n) p.1 p.2 z) :=
      (hg2.differentiable (by decide)).differentiableAt
    have hg_hasF : HasFDerivAt g (fderiv ℝ g (ouPath (n := n) p.1 p.2 z))
        (ouPath (n := n) p.1 p.2 z) := hg_diff.hasFDerivAt
    change HasFDerivAt
      (g ∘ fun q : TimeSpace n => ouPath (n := n) q.1 q.2 z)
      ((fderiv ℝ g (ouPath (n := n) p.1 p.2 z)).comp
        (ouPathFDeriv (n := n) p.1 p.2 z)) p
    exact hg_hasF.comp p h_ou

  -- differentiation under the integral sign
  have h_main :
      HasFDerivAt (fun p : TimeSpace n => ∫ z : Space n, F p z ∂γn n)
        (∫ z : Space n, F' (t₀, x₀) z ∂γn n) (t₀, x₀) :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := γn n) (s := Metric.ball (t₀, x₀) ε)
      (hs := Metric.ball_mem_nhds (t₀, x₀) hε_pos) (F := F) (F' := F')
      (bound := bound) hF_meas hF_int hF'_meas h_bound bound_integrable h_diff
  have h' : HasFDerivAt (fun p : TimeSpace n => ornsteinUhlenbeck' n p.1 g p.2)
      (∫ z : Space n, F' (t₀, x₀) z ∂γn n) (t₀, x₀) := by
    simpa [hF_repr] using h_main
  exact h'.differentiableAt

end OrnsteinUhlenbeck

end

end Gaussian
