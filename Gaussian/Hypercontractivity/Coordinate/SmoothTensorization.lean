import Gaussian.Hypercontractivity.OU.RealLogSobolev
import Gaussian.Hypercontractivity.OU.ProductTransport
import Gaussian.Hypercontractivity.Coordinate.Induction
import Gaussian.Hypercontractivity.OU.EntropyTensorization
import Gaussian.Entropy.BoundedChainRule
import Gaussian.Entropy.PointwiseBaseIntegrability
import Gaussian.Calculus.Gradient.Bridge
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Tensorization of the log-Sobolev inequality for smooth inputs

This file proves the Gaussian log-Sobolev inequality `Ent_γ(g) ≤ ½ ∫ |∇g|²/g dγ` on `Fin n → ℝ`
for every smooth input `g` (`MooGaussianAεSmoothInput`) bounded below by a positive constant, in
every dimension (`mooGaussianCoordinateSmoothLogSobolevAt_all`). The induction on `n` writes
`Fin (n + 1) → ℝ` as `ℝ × (Fin n → ℝ)`, splits the entropy by the chain rule into the integrated
entropy of the `n`-dimensional sections plus the entropy of the marginal, bounds the marginal
term by the integrated entropy of the one-dimensional sections, and applies the one-dimensional
inequality (`gaussianReal_logSobolev_of_smoothInput`) and the induction hypothesis to the
sections, which are again smooth inputs.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- The vector `(x, y₀, …, y_{n-1})` in `Fin (n + 1) → ℝ`, built with `Fin.cases`. -/
def finCasesVec {n : ℕ} (x : ℝ) (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  fun i => Fin.cases x y i

lemma contDiff_finCasesVec_left {n : ℕ} {k : WithTop ℕ∞} (y : Fin n → ℝ) :
    ContDiff ℝ k (fun x : ℝ => finCasesVec x y) := by
  refine contDiff_pi.2 ?_
  intro i
  refine Fin.cases ?_ ?_ i
  · change ContDiff ℝ k (fun x : ℝ => x)
    exact contDiff_id
  · intro j
    change ContDiff ℝ k (fun _ : ℝ => y j)
    exact contDiff_const

lemma contDiff_finCasesVec_right {n : ℕ} {k : WithTop ℕ∞} (x : ℝ) :
    ContDiff ℝ k (fun y : Fin n → ℝ => finCasesVec x y) := by
  refine contDiff_pi.2 ?_
  intro i
  refine Fin.cases ?_ ?_ i
  · change ContDiff ℝ k (fun _ : Fin n → ℝ => x)
    exact contDiff_const
  · intro j
    change ContDiff ℝ k (fun y : Fin n → ℝ => y j)
    exact
      (contDiff_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (ι := Fin n) (n := k) j :
        ContDiff ℝ k fun y : Fin n → ℝ => y j)

lemma contDiff_finCasesVec_prod {n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : ℝ × (Fin n → ℝ) => finCasesVec p.1 p.2) := by
  refine contDiff_pi.2 ?_
  intro i
  refine Fin.cases ?_ ?_ i
  · change ContDiff ℝ k (fun p : ℝ × (Fin n → ℝ) => p.1)
    exact contDiff_fst
  · intro j
    change ContDiff ℝ k (fun p : ℝ × (Fin n → ℝ) => p.2 j)
    exact
      ((contDiff_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (ι := Fin n) (n := k) j).comp
        contDiff_snd :
          ContDiff ℝ k fun p : ℝ × (Fin n → ℝ) => p.2 j)

/-- The Gaussian log-Sobolev inequality in dimension `n` for smooth inputs: for every smooth input
`g` on `Fin n → ℝ` with `g ≥ c` for some `c > 0`, `Ent_γ(g) ≤ ½ ∫ |∇g|²/g dγ`. -/
def MooGaussianCoordinateSmoothLogSobolevAt (n : ℕ) : Prop :=
  ∀ (g : (Fin n → ℝ) → ℝ),
    MooGaussianAεSmoothInput n g →
    ∀ {c : ℝ}, 0 < c →
      (∀ x, c ≤ g x) →
      gaussianEntropyCoord n g ≤
        ∫ x, (1 / 2 : ℝ) *
          ((∑ i : Fin n, (gradient' g x i) ^ (2 : ℕ)) / g x) ∂Gaussian.coordinateGaussian n

lemma finCases_norm_le_add {n : ℕ} (x0 : ℝ) (y : Fin n → ℝ) :
    ‖finCasesVec x0 y‖ ≤ |x0| + ‖y‖ := by
  have hpoint : ∀ i : Fin (n + 1), ‖(finCasesVec x0 y : Fin (n + 1) → ℝ) i‖ ≤ |x0| + ‖y‖ := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp [finCasesVec]
    · have hj : ‖y j‖ ≤ ‖y‖ := norm_le_pi_norm y j
      simpa [finCasesVec] using le_trans hj (le_add_of_nonneg_left (abs_nonneg x0))
  let f : Fin (n + 1) → ℝ := finCasesVec x0 y
  have hf : ∀ i : Fin (n + 1), ‖f i‖ ≤ |x0| + ‖y‖ := by
    intro i
    simpa [f] using hpoint i
  change ‖f‖ ≤ |x0| + ‖y‖
  exact ((pi_norm_le_iff_of_nonneg (x := f) (r := |x0| + ‖y‖) (by positivity)).2 hf)

lemma finCases_poly_bound {n : ℕ} {x0 m : ℝ} (hm : 0 ≤ m) :
    ∀ y : Fin n → ℝ,
      1 + ‖finCasesVec x0 y‖ ^ m ≤
        ((2 : ℝ) * (4 : ℝ) ^ m * (1 + |x0| ^ m)) * (1 + ‖y‖ ^ m) := by
  intro y
  have hnorm :
      ‖finCasesVec x0 y‖ ≤ (|x0| + 1) * (1 + ‖y‖) := by
    have h0 := finCases_norm_le_add x0 y
    have h1 : |x0| + ‖y‖ ≤ (|x0| + 1) * (1 + ‖y‖) := by
      nlinarith [abs_nonneg x0, norm_nonneg y]
    exact le_trans h0 h1
  calc
    1 + ‖finCasesVec x0 y‖ ^ m
        ≤ 1 + ((|x0| + 1) * (1 + ‖y‖)) ^ m := by
          gcongr
    _ = 1 + (|x0| + 1) ^ m * (1 + ‖y‖) ^ m := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ ((2 : ℝ) * (4 : ℝ) ^ m * (1 + |x0| ^ m)) * (1 + ‖y‖ ^ m) := by
          have hx : (|x0| + 1) ^ m ≤ (2 : ℝ) ^ m * (1 + |x0| ^ m) := by
            simpa [add_comm] using Gaussian.one_add_rpow_le_two_rpow_mul' hm (abs_nonneg x0)
          have hy : (1 + ‖y‖) ^ m ≤ (2 : ℝ) ^ m * (1 + ‖y‖ ^ m) := by
            simpa using Gaussian.one_add_rpow_le_two_rpow_mul' hm (norm_nonneg y)
          have hA :
              (|x0| + 1) ^ m * (1 + ‖y‖) ^ m ≤
                ((4 : ℝ) ^ m * (1 + |x0| ^ m)) * (1 + ‖y‖ ^ m) := by
            have h4 : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by
              rw [← Real.mul_rpow (by positivity) (by positivity)]
              norm_num
            calc
              (|x0| + 1) ^ m * (1 + ‖y‖) ^ m
                  ≤ ((2 : ℝ) ^ m * (1 + |x0| ^ m)) * ((2 : ℝ) ^ m * (1 + ‖y‖ ^ m)) := by
                    gcongr
              _ = ((4 : ℝ) ^ m * (1 + |x0| ^ m)) * (1 + ‖y‖ ^ m) := by
                    rw [show (2 : ℝ) ^ m * (1 + |x0| ^ m) * ((2 : ℝ) ^ m * (1 + ‖y‖ ^ m)) =
                      ((2 : ℝ) ^ m * (2 : ℝ) ^ m) * (1 + |x0| ^ m) * (1 + ‖y‖ ^ m) by ring]
                    rw [h4]
          have hB : 1 ≤ ((4 : ℝ) ^ m * (1 + |x0| ^ m)) * (1 + ‖y‖ ^ m) := by
            have h4 : 1 ≤ (4 : ℝ) ^ m := by
              simpa using Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by positivity) (by norm_num : (1 : ℝ) ≤ 4) hm
            have hx0 : 0 ≤ |x0| ^ m := by positivity
            have hy0 : 0 ≤ ‖y‖ ^ m := by positivity
            have hxy : 1 ≤ (1 + |x0| ^ m) * (1 + ‖y‖ ^ m) := by
              nlinarith
            nlinarith
          nlinarith

lemma one_add_rpow_four_le_eight {r m : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) :
    (1 + r ^ m) ^ (4 : ℕ) ≤ 8 * (1 + r ^ (4 * m)) := by
  have hpow2 : (1 + r ^ m) ^ (2 : ℕ) ≤ 2 * (1 + r ^ (2 * m)) := by
    have hsq := sq_one_add_rpow_le_two_add_two_rpow (x := r) (m := m)
    rw [abs_of_nonneg hr] at hsq
    nlinarith
  have hm2 : 0 ≤ 2 * m := by nlinarith
  have hpow2' : (1 + r ^ (2 * m)) ^ (2 : ℕ) ≤ 2 * (1 + r ^ (4 * m)) := by
    have hsq := sq_one_add_rpow_le_two_add_two_rpow (x := r) (m := 2 * m)
    rw [abs_of_nonneg hr] at hsq
    ring_nf at hsq ⊢
    nlinarith
  calc
    (1 + r ^ m) ^ (4 : ℕ) = ((1 + r ^ m) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
    _ ≤ (2 * (1 + r ^ (2 * m))) ^ (2 : ℕ) := by
          nlinarith [hpow2]
    _ = 4 * (1 + r ^ (2 * m)) ^ (2 : ℕ) := by ring
    _ ≤ 4 * (2 * (1 + r ^ (4 * m))) := by
          gcongr
    _ = 8 * (1 + r ^ (4 * m)) := by ring

lemma entropyFunctionalGeneric_nonneg_of_bounds_prob
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hf : ∀ x, c ≤ f x ∧ f x ≤ C)
    (hf_meas : Measurable f) :
    0 ≤ entropyFunctionalGeneric μ f := by
  have hfi : Integrable f μ := by
    have hC_nonneg : 0 ≤ C := by
      by_cases hα : IsEmpty α
      · have := hα
        exfalso
        let this : Nonempty α := MeasureTheory.nonempty_of_isProbabilityMeasure μ
        exact hα.false this.some
      · obtain ⟨x0⟩ := not_isEmpty_iff.mp hα
        exact (lt_of_lt_of_le (lt_of_lt_of_le hc (hf x0).1) (hf x0).2).le
    exact integrable_of_bounded_prob hf_meas (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hc.le (hf x).1)]
      exact (hf x).2)
  have hflog : Integrable (fun x => f x * Real.log (f x)) μ := by
    exact integrable_mul_log_of_bounds_prob hc hf hf_meas
  have hmem : ∀ᵐ x ∂μ, f x ∈ Set.Ici (0 : ℝ) := by
    filter_upwards with x
    exact le_trans hc.le (hf x).1
  have hjensen :
      (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ) ≤ ∫ x, f x * Real.log (f x) ∂μ := by
    simpa using
      (ConvexOn.map_integral_le
        (μ := μ)
        (f := f)
        (g := fun x : ℝ => x * Real.log x)
        Real.convexOn_mul_log
        Real.continuous_mul_log.continuousOn
        isClosed_Ici hmem hfi hflog)
  dsimp [entropyFunctionalGeneric]
  linarith

lemma gradient_finCases_zero
    {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (x : ℝ) (y : Fin n → ℝ) :
    deriv (fun z : ℝ => g (finCasesVec z y)) x =
      gradient' g (finCasesVec x y) 0 := by
  have hupdate :
      (fun t : ℝ => Function.update (finCasesVec x y) 0 t) =
        (fun t i => Fin.cases t y i) := by
    funext t i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [finCasesVec, Function.update, Fin.succ_ne_zero]
  rw [gradient', hupdate, deriv]
  rfl

lemma gradient_finCases_succ
    {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (x : ℝ) (y : Fin n → ℝ) (j : Fin n) :
    gradient' (fun z : Fin n → ℝ => g (finCasesVec x z)) y j =
      gradient' g (finCasesVec x y) (Fin.succ j) := by
  change deriv
      (fun t : ℝ =>
        g (fun i : Fin (n + 1) => Fin.cases x (Function.update y j t) i))
      (y j) =
    gradient' g (finCasesVec x y) (Fin.succ j)
  have hupdate :
      (fun t : ℝ =>
        g (fun i : Fin (n + 1) => Fin.cases x (Function.update y j t) i)) =
      fun t : ℝ => g (Function.update (finCasesVec x y) (Fin.succ j) t) := by
    funext t
    congr
    funext i
    refine Fin.cases ?_ ?_ i
    · have hneq : (0 : Fin (n + 1)) ≠ Fin.succ j := by
        intro h
        exact Fin.succ_ne_zero j h.symm
      rw [Function.update_of_ne hneq]
      simp [finCasesVec]
    · intro k
      by_cases hk : k = j
      · subst hk
        simp [Function.update]
      · simp [finCasesVec, Function.update, hk]
  rw [hupdate, gradient', deriv]
  rfl

lemma mooGaussianRealSmoothInput_of_finCases
    {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    (hg : MooGaussianAεSmoothInput (n + 1) g) (y : Fin n → ℝ) :
    MooGaussianRealSmoothInput (fun z : ℝ => g (fun i : Fin (n + 1) => Fin.cases z y i)) := by
  refine
    { range := ?_
      smooth := ?_
      deriv_growth := ?_
      deriv2_growth := ?_
      deriv3_growth := ?_ }
  · intro z
    exact hg.range (fun i : Fin (n + 1) => Fin.cases z y i)
  · change ContDiff ℝ 3 (fun z : ℝ => g (finCasesVec z y))
    exact hg.smooth.comp (contDiff_finCasesVec_left (k := 3) y)
  · rcases hg.grad_growth with ⟨C, m, hC, hm, hbound⟩
    refine ⟨C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖y‖ ^ m)), m, by positivity, hm, ?_⟩
    intro z
    have hz := hbound 0 (finCasesVec z y)
    have hgrad0 :
        deriv (fun z : ℝ => g (fun i : Fin (n + 1) => Fin.cases z y i)) z =
          gradient' g (finCasesVec z y) 0 := by
      change deriv (fun z : ℝ => g (finCasesVec z y)) z =
        gradient' g (finCasesVec z y) 0
      exact gradient_finCases_zero g z y
    calc
      ‖deriv (fun z : ℝ => g (fun i : Fin (n + 1) => Fin.cases z y i)) z‖
          = ‖gradient' g (finCasesVec z y) 0‖ := by rw [hgrad0]
      _ ≤ C * (1 + ‖finCasesVec z y‖ ^ m) := hz
      _ ≤ C * (((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖y‖ ^ m)) * (1 + |z| ^ m)) := by
            gcongr
            simpa [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using
              finCases_poly_bound (x0 := z) (m := m) hm y
      _ = (C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖y‖ ^ m))) * (1 + ‖z‖ ^ m) := by
            simp [Real.norm_eq_abs]
            ring
  · rcases hg.hess_growth with ⟨C, m, hC, hm, hbound⟩
    refine ⟨C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖y‖ ^ m)), m, by positivity, hm, ?_⟩
    intro z
    have hz := hbound 0 0 (finCasesVec z y)
    have hgrad0 :=
      (by
        change
          deriv (fun z : ℝ => gradient' g (finCasesVec z y) 0) z =
            gradient' (fun w => gradient' g w 0) (finCasesVec z y) 0
        exact gradient_finCases_zero (fun w => gradient' g w 0) z y :
        deriv (fun z : ℝ => gradient' g (fun i : Fin (n + 1) => Fin.cases z y i) 0) z =
          gradient' (fun w => gradient' g w 0) (finCasesVec z y) 0)
    have hderiv1 :
        deriv (fun z : ℝ => g (fun i : Fin (n + 1) => Fin.cases z y i)) =
          fun z : ℝ => gradient' g (fun i : Fin (n + 1) => Fin.cases z y i) 0 := by
      funext t
      change deriv (fun z : ℝ => g (finCasesVec z y)) t =
        gradient' g (finCasesVec t y) 0
      exact gradient_finCases_zero g t y
    calc
      ‖deriv (deriv (fun z : ℝ => g (fun i : Fin (n + 1) => Fin.cases z y i))) z‖
          =
            ‖deriv (fun z : ℝ => gradient' g (fun i : Fin (n + 1) => Fin.cases z y i) 0) z‖ := by
            rw [hderiv1]
      _
          = ‖gradient' (fun w => gradient' g w 0) (finCasesVec z y) 0‖ := by
            rw [hgrad0]
      _ ≤ C * (1 + ‖finCasesVec z y‖ ^ m) := hz
      _ ≤ C * (((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖y‖ ^ m)) * (1 + |z| ^ m)) := by
            gcongr
            simpa [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using
              finCases_poly_bound (x0 := z) (m := m) hm y
      _ = (C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖y‖ ^ m))) * (1 + ‖z‖ ^ m) := by
            simp [Real.norm_eq_abs]
            ring
  · rcases hg.third_growth with ⟨C, m, hC, hm, hbound⟩
    refine ⟨C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖y‖ ^ m)), m, by positivity, hm, ?_⟩
    intro z
    have hz := hbound 0 0 0 (fun i : Fin (n + 1) => Fin.cases z y i)
    have hgrad0 :=
      (by
        change
          deriv
              (fun z : ℝ =>
                gradient' (fun u => gradient' g u 0) (finCasesVec z y) 0) z =
            gradient' (fun w => gradient' (fun u => gradient' g u 0) w 0)
              (finCasesVec z y) 0
        exact gradient_finCases_zero (fun w => gradient' (fun u => gradient' g u 0) w 0) z y :
        deriv
            (fun z : ℝ =>
              gradient' (fun u => gradient' g u 0) (fun i : Fin (n + 1) => Fin.cases z y i) 0) z =
          gradient' (fun w => gradient' (fun u => gradient' g u 0) w 0) (finCasesVec z y) 0)
    have hderiv1 :
        deriv (fun z : ℝ => g (fun i : Fin (n + 1) => Fin.cases z y i)) =
          fun z : ℝ => gradient' g (fun i : Fin (n + 1) => Fin.cases z y i) 0 := by
      funext t
      change deriv (fun z : ℝ => g (finCasesVec z y)) t =
        gradient' g (finCasesVec t y) 0
      exact gradient_finCases_zero g t y
    have hderiv2 :
        deriv (deriv (fun z : ℝ => g (fun i : Fin (n + 1) => Fin.cases z y i))) =
          fun z : ℝ =>
            gradient' (fun u => gradient' g u 0) (fun i : Fin (n + 1) => Fin.cases z y i) 0 := by
      funext t
      rw [hderiv1]
      change deriv (fun z : ℝ => gradient' g (finCasesVec z y) 0) t =
        gradient' (fun w => gradient' g w 0) (finCasesVec t y) 0
      exact gradient_finCases_zero (fun w => gradient' g w 0) t y
    calc
      ‖deriv (deriv (deriv (fun z : ℝ => g (fun i : Fin (n + 1) => Fin.cases z y i)))) z‖
          =
            ‖deriv
              (fun z : ℝ =>
                gradient' (fun u => gradient' g u 0) (fun i : Fin (n + 1) => Fin.cases z y i) 0) z‖ := by
            rw [hderiv2]
      _
          = ‖gradient' (fun w => gradient' (fun u => gradient' g u 0) w 0) (finCasesVec z y) 0‖ := by
            rw [hgrad0]
      _ ≤ C * (1 + ‖finCasesVec z y‖ ^ m) := hz
      _ ≤ C * (((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖y‖ ^ m)) * (1 + |z| ^ m)) := by
            gcongr
            simpa [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using
              finCases_poly_bound (x0 := z) (m := m) hm y
      _ = (C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖y‖ ^ m))) * (1 + ‖z‖ ^ m) := by
            simp [Real.norm_eq_abs]
            ring

lemma mooGaussianAεSmoothInput_rightSection
    {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    (hg : MooGaussianAεSmoothInput (n + 1) g) (x : ℝ) :
    MooGaussianAεSmoothInput n (fun y : Fin n → ℝ => g (fun i : Fin (n + 1) => Fin.cases x y i)) := by
  refine
    { range := ?_
      smooth := ?_
      grad_growth := ?_
      hess_growth := ?_
      third_growth := ?_ }
  · intro y
    exact hg.range (fun i : Fin (n + 1) => Fin.cases x y i)
  · change ContDiff ℝ 3 (fun y : Fin n → ℝ => g (finCasesVec x y))
    exact hg.smooth.comp (contDiff_finCasesVec_right (k := 3) x)
  · rcases hg.grad_growth with ⟨C, m, hC, hm, hbound⟩
    refine ⟨C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + |x| ^ m)), m, by positivity, hm, ?_⟩
    intro j y
    have hy := hbound (Fin.succ j) (finCasesVec x y)
    have hgradsucc :
        gradient' (fun y : Fin n → ℝ => g (fun i : Fin (n + 1) => Fin.cases x y i)) y j =
          gradient' g (finCasesVec x y) (Fin.succ j) := by
      change gradient' (fun y : Fin n → ℝ => g (finCasesVec x y)) y j =
        gradient' g (finCasesVec x y) (Fin.succ j)
      exact gradient_finCases_succ g x y j
    calc
      ‖gradient' (fun y : Fin n → ℝ => g (fun i : Fin (n + 1) => Fin.cases x y i)) y j‖
          = ‖gradient' g (finCasesVec x y) (Fin.succ j)‖ := by rw [hgradsucc]
      _ ≤ C * (1 + ‖finCasesVec x y‖ ^ m) := hy
      _ ≤ C * (((2 : ℝ) * (4 : ℝ) ^ m * (1 + |x| ^ m)) * (1 + ‖y‖ ^ m)) := by
            gcongr
            exact finCases_poly_bound (x0 := x) (m := m) hm y
      _ = (C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + |x| ^ m))) * (1 + ‖y‖ ^ m) := by ring
  · rcases hg.hess_growth with ⟨C, m, hC, hm, hbound⟩
    refine ⟨C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + |x| ^ m)), m, by positivity, hm, ?_⟩
    intro j k y
    have hy := hbound (Fin.succ j) (Fin.succ k) (finCasesVec x y)
    have hsec_fun :
        (fun y : Fin n → ℝ =>
          gradient' (fun z : Fin n → ℝ => g (fun i : Fin (n + 1) => Fin.cases x z i)) y j) =
          fun y : Fin n → ℝ => gradient' g (finCasesVec x y) (Fin.succ j) := by
      funext t
      change gradient' (fun y : Fin n → ℝ => g (finCasesVec x y)) t j =
        gradient' g (finCasesVec x t) (Fin.succ j)
      exact gradient_finCases_succ g x t j
    have hsucc :
        gradient'
            (fun y : Fin n → ℝ =>
              gradient' (fun z : Fin n → ℝ => g (fun i : Fin (n + 1) => Fin.cases x z i)) y j)
            y k =
          gradient' (fun w : Fin (n + 1) → ℝ => gradient' g w (Fin.succ j))
            (finCasesVec x y) (Fin.succ k) := by
      rw [hsec_fun]
      exact gradient_finCases_succ
        (fun w : Fin (n + 1) → ℝ => gradient' g w (Fin.succ j)) x y k
    calc
      ‖gradient'
          (fun y : Fin n → ℝ =>
            gradient' (fun z : Fin n → ℝ => g (fun i : Fin (n + 1) => Fin.cases x z i)) y j) y k‖
          =
            ‖gradient' (fun w : Fin (n + 1) → ℝ => gradient' g w (Fin.succ j))
              (finCasesVec x y) (Fin.succ k)‖ := by
            rw [hsucc]
      _ ≤ C * (1 + ‖finCasesVec x y‖ ^ m) := hy
      _ ≤ C * (((2 : ℝ) * (4 : ℝ) ^ m * (1 + |x| ^ m)) * (1 + ‖y‖ ^ m)) := by
            gcongr
            exact finCases_poly_bound (x0 := x) (m := m) hm y
      _ = (C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + |x| ^ m))) * (1 + ‖y‖ ^ m) := by ring
  · rcases hg.third_growth with ⟨C, m, hC, hm, hbound⟩
    refine ⟨C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + |x| ^ m)), m, by positivity, hm, ?_⟩
    intro j k l y
    have hy := hbound (Fin.succ j) (Fin.succ k) (Fin.succ l) (finCasesVec x y)
    have hy' :
        ‖gradient'
            (fun w : Fin (n + 1) → ℝ =>
              gradient' (fun u : Fin (n + 1) → ℝ => gradient' g u (Fin.succ j))
                w (Fin.succ k))
            (finCasesVec x y) (Fin.succ l)‖ ≤
          C * (1 + ‖finCasesVec x y‖ ^ m) := by
      simpa [finCasesVec] using hy
    have hj_fun :
        (fun z : Fin n → ℝ =>
          gradient' (fun u : Fin n → ℝ => g (fun i : Fin (n + 1) => Fin.cases x u i)) z j) =
          fun z : Fin n → ℝ => gradient' g (finCasesVec x z) (Fin.succ j) := by
      funext t
      change gradient' (fun y : Fin n → ℝ => g (finCasesVec x y)) t j =
        gradient' g (finCasesVec x t) (Fin.succ j)
      exact gradient_finCases_succ g x t j
    have hk_fun :
        (fun y : Fin n → ℝ =>
          gradient'
            (fun z : Fin n → ℝ =>
              gradient' (fun u : Fin n → ℝ => g (fun i : Fin (n + 1) => Fin.cases x u i)) z j)
            y k) =
          fun y : Fin n → ℝ =>
            gradient'
              (fun w : Fin (n + 1) → ℝ => gradient' g w (Fin.succ j))
              (finCasesVec x y) (Fin.succ k) := by
      funext t
      calc
        gradient'
            (fun z : Fin n → ℝ =>
              gradient' (fun u : Fin n → ℝ => g (fun i : Fin (n + 1) => Fin.cases x u i)) z j)
            t k
            =
          gradient' (fun z : Fin n → ℝ => gradient' g (finCasesVec x z) (Fin.succ j)) t k := by
            rw [hj_fun]
        _ =
          gradient'
            (fun w : Fin (n + 1) → ℝ => gradient' g w (Fin.succ j))
            (finCasesVec x t) (Fin.succ k) := by
            exact gradient_finCases_succ
              (fun w : Fin (n + 1) → ℝ => gradient' g w (Fin.succ j)) x t k
    have hsucc :
        gradient'
            (fun y : Fin n → ℝ =>
              gradient'
                (fun z : Fin n → ℝ =>
                  gradient' (fun u : Fin n → ℝ => g (fun i : Fin (n + 1) => Fin.cases x u i)) z j)
                y k)
            y l =
          gradient'
            (fun w : Fin (n + 1) → ℝ =>
              gradient' (fun u : Fin (n + 1) → ℝ => gradient' g u (Fin.succ j))
                w (Fin.succ k))
            (finCasesVec x y) (Fin.succ l) := by
      have hsucc' :
          gradient'
            (fun y : Fin n → ℝ =>
              gradient'
                (fun u : Fin (n + 1) → ℝ => gradient' g u (Fin.succ j))
                (finCasesVec x y) (Fin.succ k))
            y l =
            gradient'
              (fun w : Fin (n + 1) → ℝ =>
                gradient' (fun u : Fin (n + 1) → ℝ => gradient' g u (Fin.succ j))
                  w (Fin.succ k))
              (finCasesVec x y) (Fin.succ l) := by
        exact
          gradient_finCases_succ
            (fun w : Fin (n + 1) → ℝ =>
              gradient' (fun u : Fin (n + 1) → ℝ => gradient' g u (Fin.succ j))
                w (Fin.succ k)) x y l
      calc
        gradient'
            (fun y : Fin n → ℝ =>
              gradient'
                (fun z : Fin n → ℝ =>
                  gradient' (fun u : Fin n → ℝ => g (fun i : Fin (n + 1) => Fin.cases x u i)) z j)
                y k)
            y l
            =
          gradient'
            (fun y : Fin n → ℝ =>
              gradient'
                (fun u : Fin (n + 1) → ℝ => gradient' g u (Fin.succ j))
                (finCasesVec x y) (Fin.succ k))
            y l := by rw [hk_fun]
        _ =
          gradient'
            (fun w : Fin (n + 1) → ℝ =>
              gradient' (fun u : Fin (n + 1) → ℝ => gradient' g u (Fin.succ j))
                w (Fin.succ k))
            (finCasesVec x y) (Fin.succ l) := hsucc'
    calc
      ‖gradient'
          (gradient'
            (gradient' (fun y : Fin n → ℝ => g (fun i : Fin (n + 1) => Fin.cases x y i)) · j) · k) y l‖
          =
            ‖gradient'
              (fun w : Fin (n + 1) → ℝ =>
                gradient' (fun u : Fin (n + 1) → ℝ => gradient' g u (Fin.succ j))
                  w (Fin.succ k))
              (finCasesVec x y) (Fin.succ l)‖ := by
            rw [hsucc]
      _ ≤ C * (1 + ‖finCasesVec x y‖ ^ m) := hy'
      _ ≤ C * (((2 : ℝ) * (4 : ℝ) ^ m * (1 + |x| ^ m)) * (1 + ‖y‖ ^ m)) := by
            gcongr
            exact finCases_poly_bound (x0 := x) (m := m) hm y
      _ = (C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + |x| ^ m))) * (1 + ‖y‖ ^ m) := by ring

theorem mooGaussianCoordinateSmoothLogSobolevAt_zero :
    MooGaussianCoordinateSmoothLogSobolevAt 0 := by
  intro g hg c hc hlower
  exact
    mooGaussianCoordinateLogSobolevEntropyFormAt_zero g
      (fun x => lt_of_lt_of_le hc (hlower x))
      (hg.smooth.of_le (by norm_num))

lemma relativeEntropyPointwiseAverage_of_base_local
    {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    {f g : β → ℝ}
    (hf_pos : ∀ y, 0 < f y)
    (hg_pos : ∀ y, 0 < g y)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g)
    (hf_int : Integrable f ν)
    (hg_int : Integrable g ν)
    (hkl_int : Integrable (fun y => f y * Real.log (f y / g y)) ν) :
    (∫ y, f y ∂ν) * Real.log ((∫ y, f y ∂ν) / (∫ y, g y ∂ν)) ≤
      ∫ y, f y * Real.log (f y / g y) ∂ν := by
  let hint : RelativeEntropyPointwiseWithDensityIntegrabilityGeneric ν := by
    intro f g hf_pos hg_pos hf_meas hg_meas hf_int hg_int hkl_int
    refine ⟨?_, ?_⟩
    · exact integrable_ratio_withDensity_of_base hf_int hg_meas hg_pos
    · exact integrable_ratio_mul_log_withDensity_of_base hkl_int hg_meas hg_pos
  exact
    relativeEntropyPointwiseAverageGeneric_of_withDensityIntegrability hint
      f g hf_pos hg_pos hf_meas hg_meas hf_int hg_int hkl_int

theorem productMarginalEntropyRight_le_integral_gaussianEntropyProdLeftSection_of_bounds
    {n : ℕ} {G : ℝ × (Fin n → ℝ) → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hbounds : ∀ p, c ≤ G p ∧ G p ≤ 1)
    (hG_meas : Measurable G) :
    productMarginalEntropyRightGeneric (ProbabilityTheory.gaussianReal 0 1)
        (Gaussian.coordinateGaussian n) G ≤
      ∫ y, gaussianEntropyProdLeftSection n G y ∂Gaussian.coordinateGaussian n := by
  let m : (Fin n → ℝ) → ℝ := fun y => ∫ z, G (z, y) ∂ProbabilityTheory.gaussianReal 0 1
  have hG_int :
      Integrable G ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
    exact
      integrable_prod_of_bounds_prob
        (μ := ProbabilityTheory.gaussianReal 0 1)
        (ν := Gaussian.coordinateGaussian n)
        hc hbounds hG_meas
  have hm_meas : Measurable m := by
    exact
      (MeasureTheory.StronglyMeasurable.integral_prod_left'
        hG_meas.stronglyMeasurable).measurable
  have hm_bounds : ∀ y, c ≤ m y ∧ m y ≤ 1 := by
    intro y
    constructor
    · have hsec_int :
          Integrable (fun z : ℝ => G (z, y)) (ProbabilityTheory.gaussianReal 0 1) := by
        exact
          integrable_leftSection_of_bounds_prob
            (μ := ProbabilityTheory.gaussianReal 0 1)
            (ν := Gaussian.coordinateGaussian n)
            hc hbounds hG_meas y
      have hconst_int : Integrable (fun _ : ℝ => c) (ProbabilityTheory.gaussianReal 0 1) :=
        integrable_const c
      simpa [m] using integral_mono hconst_int hsec_int (fun z => (hbounds (z, y)).1)
    · have hsec_int :
          Integrable (fun z : ℝ => G (z, y)) (ProbabilityTheory.gaussianReal 0 1) := by
        exact
          integrable_leftSection_of_bounds_prob
            (μ := ProbabilityTheory.gaussianReal 0 1)
            (ν := Gaussian.coordinateGaussian n)
            hc hbounds hG_meas y
      have hconst_int : Integrable (fun _ : ℝ => (1 : ℝ)) (ProbabilityTheory.gaussianReal 0 1) :=
        integrable_const 1
      simpa [m] using integral_mono hsec_int hconst_int (fun z => (hbounds (z, y)).2)
  have hm_int : Integrable m (Gaussian.coordinateGaussian n) := by
    exact integrable_of_bounded_prob (M := 1) hm_meas (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hc.le (hm_bounds y).1)]
      exact (hm_bounds y).2)
  have hm_log_int :
      Integrable (fun y => m y * Real.log (m y)) (Gaussian.coordinateGaussian n) := by
    exact integrable_mul_log_of_bounds_prob hc hm_bounds hm_meas
  have hMarg_meas :
      Measurable (productMarginalRightGeneric (Gaussian.coordinateGaussian n) G) := by
    exact
      (MeasureTheory.StronglyMeasurable.integral_prod_right'
        hG_meas.stronglyMeasurable).measurable
  have hMarg_pos : ∀ x, 0 < productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x := by
    intro x
    exact
      integral_pos_of_forall_pos_prob
        (fun y => lt_of_lt_of_le hc (hbounds (x, y)).1)
        (integrable_section_of_bounds_prob
          (ν := Gaussian.coordinateGaussian n) hc hbounds hG_meas x)
  have hMarg_int :
      Integrable (productMarginalRightGeneric (Gaussian.coordinateGaussian n) G)
        (ProbabilityTheory.gaussianReal 0 1) := by
    exact
      integrable_productMarginalRight_of_bounds_prob
        (μ := ProbabilityTheory.gaussianReal 0 1)
        (ν := Gaussian.coordinateGaussian n)
        hc hbounds hG_meas
  have hMarg_log_int :
      Integrable
        (fun x =>
          productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x *
            Real.log (productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x))
        (ProbabilityTheory.gaussianReal 0 1) := by
    exact
      integrable_productMarginalRight_mul_log_of_bounds_prob
        (μ := ProbabilityTheory.gaussianReal 0 1)
        (ν := Gaussian.coordinateGaussian n)
        hc hbounds hG_meas
  have hM_bounds :
      c ≤ ∫ y, m y ∂Gaussian.coordinateGaussian n ∧
        ∫ y, m y ∂Gaussian.coordinateGaussian n ≤ 1 := by
    constructor
    · have hconst_int : Integrable (fun _ : Fin n → ℝ => c) (Gaussian.coordinateGaussian n) :=
        integrable_const c
      simpa using integral_mono hconst_int hm_int (fun y => (hm_bounds y).1)
    · have hconst_int : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) (Gaussian.coordinateGaussian n) :=
        integrable_const 1
      simpa using integral_mono hm_int hconst_int (fun y => (hm_bounds y).2)
  have hM_eq :
      ∫ y, m y ∂Gaussian.coordinateGaussian n =
        ∫ x, productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x
          ∂ProbabilityTheory.gaussianReal 0 1 := by
    dsimp [m, productMarginalRightGeneric]
    calc
      ∫ y, ∫ z, G (z, y) ∂ProbabilityTheory.gaussianReal 0 1 ∂Gaussian.coordinateGaussian n
          = ∫ p, G p ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
              simpa [MeasureTheory.integral_prod] using
                (MeasureTheory.integral_prod_symm
                  (μ := ProbabilityTheory.gaussianReal 0 1)
                  (ν := Gaussian.coordinateGaussian n)
                  (f := G) hG_int).symm
      _ = ∫ x, ∫ y, G (x, y) ∂Gaussian.coordinateGaussian n ∂ProbabilityTheory.gaussianReal 0 1 := by
            simpa [MeasureTheory.integral_prod] using
              (MeasureTheory.integral_prod
                (μ := ProbabilityTheory.gaussianReal 0 1)
                (ν := Gaussian.coordinateGaussian n)
                (f := G) hG_int)
  have hleft_int :
      Integrable
        (fun x =>
          productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x *
            Real.log
              (productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x /
                (∫ y, m y ∂Gaussian.coordinateGaussian n)))
        (ProbabilityTheory.gaussianReal 0 1) := by
    exact
      integrable_mul_log_ratio_of_bounds_prob
        (ν := ProbabilityTheory.gaussianReal 0 1)
        hc
        (productMarginalRight_bounds_prob
          (ν := Gaussian.coordinateGaussian n) hc hbounds hG_meas)
        (fun _ => hM_bounds)
        hMarg_meas measurable_const
  have hright_prod_int :
      Integrable
        (fun p : ℝ × (Fin n → ℝ) => G p * Real.log (G p / m p.2))
        ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
    exact
      integrable_mul_log_ratio_of_bounds_prob
        (ν := (ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n))
        hc
        hbounds
        (fun p => hm_bounds p.2)
        hG_meas
        (hm_meas.comp measurable_snd)
  have hright_int :
      Integrable
        (fun x => ∫ y, G (x, y) * Real.log (G (x, y) / m y) ∂Gaussian.coordinateGaussian n)
        (ProbabilityTheory.gaussianReal 0 1) := by
    simpa using hright_prod_int.integral_prod_left
  have hpoint :
      ∀ x : ℝ,
        productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x *
            Real.log
              (productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x /
                (∫ y, m y ∂Gaussian.coordinateGaussian n)) ≤
          ∫ y, G (x, y) * Real.log (G (x, y) / m y) ∂Gaussian.coordinateGaussian n := by
    intro x
    have hsec_meas : Measurable (fun y : Fin n → ℝ => G (x, y)) := by
      fun_prop
    have hsec_int :
        Integrable (fun y : Fin n → ℝ => G (x, y)) (Gaussian.coordinateGaussian n) := by
      exact
        integrable_section_of_bounds_prob
          (ν := Gaussian.coordinateGaussian n) hc hbounds hG_meas x
    have hkl_int :
        Integrable (fun y : Fin n → ℝ => G (x, y) * Real.log (G (x, y) / m y))
          (Gaussian.coordinateGaussian n) := by
      exact
        integrable_mul_log_ratio_of_bounds_prob
          (ν := Gaussian.coordinateGaussian n)
          hc
          (fun y => hbounds (x, y))
          hm_bounds
          hsec_meas
          hm_meas
    simpa [productMarginalRightGeneric, m, hM_eq] using
      relativeEntropyPointwiseAverage_of_base_local
        (f := fun y : Fin n → ℝ => G (x, y))
        (g := m)
        (fun y => lt_of_lt_of_le hc (hbounds (x, y)).1)
        (fun y => lt_of_lt_of_le hc (hm_bounds y).1)
        hsec_meas hm_meas
        hsec_int hm_int
        hkl_int
  have hleft_eq :
      productMarginalEntropyRightGeneric (ProbabilityTheory.gaussianReal 0 1)
          (Gaussian.coordinateGaussian n) G =
        ∫ x,
          productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x *
            Real.log
              (productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x /
                (∫ y, m y ∂Gaussian.coordinateGaussian n))
            ∂ProbabilityTheory.gaussianReal 0 1 := by
    have href :
        entropyReferenceGeneric (ProbabilityTheory.gaussianReal 0 1)
            (productMarginalRightGeneric (Gaussian.coordinateGaussian n) G) =
          fun _ => ∫ y, m y ∂Gaussian.coordinateGaussian n := by
      funext x
      simp [entropyReferenceGeneric, hM_eq]
    calc
      productMarginalEntropyRightGeneric (ProbabilityTheory.gaussianReal 0 1)
          (Gaussian.coordinateGaussian n) G
          =
        entropyFunctionalGeneric (ProbabilityTheory.gaussianReal 0 1)
          (productMarginalRightGeneric (Gaussian.coordinateGaussian n) G) := by
            rw [productMarginalEntropyRight_eq_entropyFunctional]
      _ =
        relativeEntropyGeneric (ProbabilityTheory.gaussianReal 0 1)
          (productMarginalRightGeneric (Gaussian.coordinateGaussian n) G)
          (entropyReferenceGeneric (ProbabilityTheory.gaussianReal 0 1)
            (productMarginalRightGeneric (Gaussian.coordinateGaussian n) G)) := by
              simpa using
                entropyFunctionalGeneric_eq_relativeEntropy_of_pos_integrable
                  hMarg_pos hMarg_int hMarg_log_int
      _ =
        relativeEntropyGeneric (ProbabilityTheory.gaussianReal 0 1)
          (productMarginalRightGeneric (Gaussian.coordinateGaussian n) G)
          (fun _ => ∫ y, m y ∂Gaussian.coordinateGaussian n) := by
              rw [href]
      _ =
        ∫ x,
          productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x *
            Real.log
              (productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x /
                (∫ y, m y ∂Gaussian.coordinateGaussian n))
            ∂ProbabilityTheory.gaussianReal 0 1 := by
              simp [relativeEntropyGeneric]
  have hright_eq :
      ∫ x, ∫ y, G (x, y) * Real.log (G (x, y) / m y) ∂Gaussian.coordinateGaussian n
          ∂ProbabilityTheory.gaussianReal 0 1 =
        ∫ y, gaussianEntropyProdLeftSection n G y ∂Gaussian.coordinateGaussian n := by
    calc
      ∫ x, ∫ y, G (x, y) * Real.log (G (x, y) / m y) ∂Gaussian.coordinateGaussian n
          ∂ProbabilityTheory.gaussianReal 0 1
          = ∫ p : ℝ × (Fin n → ℝ), G p * Real.log (G p / m p.2)
              ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
                symm
                simpa [MeasureTheory.integral_prod] using
                  (MeasureTheory.integral_prod
                    (μ := ProbabilityTheory.gaussianReal 0 1)
                    (ν := Gaussian.coordinateGaussian n)
                    (f := fun p : ℝ × (Fin n → ℝ) => G p * Real.log (G p / m p.2))
                    hright_prod_int)
      _ = ∫ y, ∫ x, G (x, y) * Real.log (G (x, y) / m y) ∂ProbabilityTheory.gaussianReal 0 1
            ∂Gaussian.coordinateGaussian n := by
              simpa [MeasureTheory.integral_prod] using
                (MeasureTheory.integral_prod_symm
                  (μ := ProbabilityTheory.gaussianReal 0 1)
                  (ν := Gaussian.coordinateGaussian n)
                  (f := fun p : ℝ × (Fin n → ℝ) => G p * Real.log (G p / m p.2))
                  hright_prod_int)
      _ = ∫ y, gaussianEntropyProdLeftSection n G y ∂Gaussian.coordinateGaussian n := by
            apply integral_congr_ae
            filter_upwards with y
            have hsec_pos : ∀ z : ℝ, 0 < G (z, y) := by
              intro z
              exact lt_of_lt_of_le hc (hbounds (z, y)).1
            have hsec_int : Integrable (fun z : ℝ => G (z, y)) (ProbabilityTheory.gaussianReal 0 1) := by
              exact
                integrable_leftSection_of_bounds_prob
                  (μ := ProbabilityTheory.gaussianReal 0 1)
                  (ν := Gaussian.coordinateGaussian n)
                  hc hbounds hG_meas y
            have hsec_log_int :
                Integrable (fun z : ℝ => G (z, y) * Real.log (G (z, y)))
                  (ProbabilityTheory.gaussianReal 0 1) := by
              exact
                integrable_mul_log_of_bounds_prob
                  hc
                  (fun z => hbounds (z, y))
                  (by
                    have hsec_meas : Measurable (fun z : ℝ => G (z, y)) := by
                      fun_prop
                    exact hsec_meas)
            have href :
                entropyReferenceGeneric (ProbabilityTheory.gaussianReal 0 1)
                    (fun z : ℝ => G (z, y)) =
                  fun _ => m y := by
              funext z
              simp [entropyReferenceGeneric, m]
            calc
              ∫ x, G (x, y) * Real.log (G (x, y) / m y) ∂ProbabilityTheory.gaussianReal 0 1
                  =
                relativeEntropyGeneric (ProbabilityTheory.gaussianReal 0 1)
                  (fun x => G (x, y))
                  (fun _ => m y) := by
                    simp [relativeEntropyGeneric]
              _ =
                relativeEntropyGeneric (ProbabilityTheory.gaussianReal 0 1)
                  (fun x => G (x, y))
                  (entropyReferenceGeneric (ProbabilityTheory.gaussianReal 0 1)
                    (fun z : ℝ => G (z, y))) := by
                      rw [href]
              _ =
                entropyFunctionalGeneric (ProbabilityTheory.gaussianReal 0 1)
                  (fun z : ℝ => G (z, y)) := by
                    symm
                    simpa using
                      entropyFunctionalGeneric_eq_relativeEntropy_of_pos_integrable
                        hsec_pos hsec_int hsec_log_int
              _ = gaussianEntropyProdLeftSection n G y := by
                    rfl
  have hmono := integral_mono hleft_int hright_int hpoint
  calc
    productMarginalEntropyRightGeneric (ProbabilityTheory.gaussianReal 0 1)
        (Gaussian.coordinateGaussian n) G
        = ∫ x,
            productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x *
              Real.log
                (productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x /
                  (∫ y, m y ∂Gaussian.coordinateGaussian n))
              ∂ProbabilityTheory.gaussianReal 0 1 := hleft_eq
    _ ≤ ∫ x, ∫ y, G (x, y) * Real.log (G (x, y) / m y) ∂Gaussian.coordinateGaussian n
          ∂ProbabilityTheory.gaussianReal 0 1 := hmono
    _ = ∫ y, gaussianEntropyProdLeftSection n G y ∂Gaussian.coordinateGaussian n := hright_eq

/-- The entropy chain rule on `ℝ × ℝⁿ` for `c ≤ G ≤ C` with `c > 0`: the entropy of `G` is the
integrated entropy of the sections `w ↦ G (x, w)` plus the entropy, for the Gaussian on `ℝ`, of the
marginal `x ↦ ∫ G (x, y) dγₙ(y)` (`productMarginalEntropyRightGeneric`). -/
theorem gaussianEntropyProd_chainRule_of_bounds
    {n : ℕ} {G : ℝ × (Fin n → ℝ) → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hG : ∀ p, c ≤ G p ∧ G p ≤ C)
    (hG_smooth : ContDiff ℝ 1 G) :
    gaussianEntropyProd n G =
      ∫ x, gaussianEntropyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1 +
      productMarginalEntropyRightGeneric (ProbabilityTheory.gaussianReal 0 1)
        (Gaussian.coordinateGaussian n) G := by
  simpa [gaussianEntropyProd_eq_generic, gaussianEntropyProdRightSection_eq_generic] using
    productEntropyChainRuleRight_of_bounds_prob
      (μ := ProbabilityTheory.gaussianReal 0 1)
      (ν := Gaussian.coordinateGaussian n)
      hc hG hG_smooth.continuous.measurable

/-- The induction step: the smooth-input log-Sobolev inequality in dimension `n` implies it in
dimension `n + 1`. -/
theorem mooGaussianCoordinateSmoothLogSobolev_step
    {n : ℕ}
    (hn : MooGaussianCoordinateSmoothLogSobolevAt n) :
    MooGaussianCoordinateSmoothLogSobolevAt (n + 1) := by
  intro g hg c hc hlower
  let G : ℝ × (Fin n → ℝ) → ℝ := fun p => g (fun i : Fin (n + 1) => Fin.cases p.1 p.2 i)
  have hbounds : ∀ p, c ≤ G p ∧ G p ≤ 1 := by
    intro p
    constructor
    · exact hlower _
    · exact (hg.range _).2
  have hG_smooth : ContDiff ℝ 1 G := by
    change ContDiff ℝ 1 (fun p : ℝ × (Fin n → ℝ) => g (finCasesVec p.1 p.2))
    exact (hg.smooth.of_le (by norm_num)).comp (contDiff_finCasesVec_prod (k := 1))
  have hs_cont : Continuous fun p : ℝ × (Fin n → ℝ) => finCasesVec p.1 p.2 := by
    exact (contDiff_finCasesVec_prod (n := n) (k := 1)).continuous
  have hleft_meas : Measurable (gaussianEnergyProdLeftIntegrand n G) := by
    have hg1 : ContDiff ℝ 1 g := hg.smooth.of_le (by norm_num)
    have hgrad0_cont : Continuous fun p : ℝ × (Fin n → ℝ) =>
        gradient' g (finCasesVec p.1 p.2) 0 :=
      (Gaussian.continuous_gradient'_one g hg1 0).comp hs_cont
    have hleft_eq :
        gaussianEnergyProdLeftIntegrand n G =
          fun p : ℝ × (Fin n → ℝ) =>
            (1 / 2 : ℝ) * ((gradient' g (finCasesVec p.1 p.2) 0) ^ (2 : ℕ) / G p) := by
      funext p
      simp only [gaussianEnergyProdLeftIntegrand, G]
      change
        (1 / 2 : ℝ) *
            ((deriv (fun z : ℝ => g (finCasesVec z p.2)) p.1) ^ (2 : ℕ) /
              g (finCasesVec p.1 p.2)) =
          (1 / 2 : ℝ) *
            ((gradient' g (finCasesVec p.1 p.2) 0) ^ (2 : ℕ) /
              g (finCasesVec p.1 p.2))
      exact congrArg (fun t => (1 / 2 : ℝ) * (t ^ (2 : ℕ) / g (finCasesVec p.1 p.2)))
        (gradient_finCases_zero g p.1 p.2)
    rw [hleft_eq]
    exact
      (continuous_const.mul
        ((hgrad0_cont.pow 2).div hG_smooth.continuous
          (fun p => ne_of_gt (lt_of_lt_of_le hc (hbounds p).1)))).measurable
  have hright_meas : Measurable (gaussianEnergyProdRightIntegrand n G) := by
    have hg1 : ContDiff ℝ 1 g := hg.smooth.of_le (by norm_num)
    have hgrad_succ_cont :
        ∀ j : Fin n, Continuous fun p : ℝ × (Fin n → ℝ) =>
          gradient' g (finCasesVec p.1 p.2) (Fin.succ j) := by
      intro j
      exact (Gaussian.continuous_gradient'_one g hg1 (Fin.succ j)).comp hs_cont
    have hright_eq :
        gaussianEnergyProdRightIntegrand n G =
          fun p : ℝ × (Fin n → ℝ) =>
            (1 / 2 : ℝ) *
              ((∑ j : Fin n, (gradient' g (finCasesVec p.1 p.2) (Fin.succ j)) ^ (2 : ℕ)) / G p) := by
      funext p
      simp only [gaussianEnergyProdRightIntegrand, G]
      have hsum :
          (∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) =
            ∑ j : Fin n, (gradient' g (finCasesVec p.1 p.2) (Fin.succ j)) ^ (2 : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro j _hj
        change
          (gradient' (fun y : Fin n → ℝ => g (finCasesVec p.1 y)) p.2 j) ^ (2 : ℕ) =
            (gradient' g (finCasesVec p.1 p.2) (Fin.succ j)) ^ (2 : ℕ)
        exact congrArg (fun t => t ^ (2 : ℕ)) (gradient_finCases_succ g p.1 p.2 j)
      rw [hsum]
    rw [hright_eq]
    have hsum_cont :
        Continuous fun p : ℝ × (Fin n → ℝ) =>
          ∑ j : Fin n, (gradient' g (finCasesVec p.1 p.2) (Fin.succ j)) ^ (2 : ℕ) := by
      refine continuous_finsetSum Finset.univ ?_
      intro j _hj
      exact (hgrad_succ_cont j).pow 2
    exact
      (continuous_const.mul
        (hsum_cont.div hG_smooth.continuous
          (fun p => ne_of_gt (lt_of_lt_of_le hc (hbounds p).1)))).measurable
  rcases hg.grad_growth with ⟨C, m, hC, hm, hgrad⟩
  have hleft_num :
      ∀ p : ℝ × (Fin n → ℝ),
        (deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) ≤
          (8 * ((n : ℝ) + 1) * C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) *
            (1 + ‖p‖ ^ (4 * m)) := by
    intro p
    have hp0 := hgrad 0 (finCasesVec p.1 p.2)
    have hfst : |p.1| ≤ ‖p‖ := by
      simpa [Real.norm_eq_abs] using (norm_fst_le p)
    have hsnd : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
    have hA :
        1 + |p.1| ^ m ≤ 1 + ‖p‖ ^ m := by
      gcongr
    have hB :
        1 + ‖p.2‖ ^ m ≤ 1 + ‖p‖ ^ m := by
      gcongr
    have hp :
        ‖deriv (fun z : ℝ => G (z, p.2)) p.1‖ ≤
          C * (((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m)) := by
      have hpoly :=
        finCases_poly_bound (x0 := p.1) (m := m) hm p.2
      rw [show deriv (fun z : ℝ => G (z, p.2)) p.1 =
        gradient' g (finCasesVec p.1 p.2) 0 by
          change deriv (fun z : ℝ => g (finCasesVec z p.2)) p.1 =
            gradient' g (finCasesVec p.1 p.2) 0
          exact gradient_finCases_zero g p.1 p.2]
      calc
        ‖gradient' g (finCasesVec p.1 p.2) 0‖
            ≤ C * (1 + ‖finCasesVec p.1 p.2‖ ^ m) := hp0
        _ ≤ C * (((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p.2‖ ^ m)) * (1 + |p.1| ^ m)) := by
              nlinarith [hp0, hpoly, hC.le]
        _ ≤ C * (((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m)) := by
              gcongr
    have hsq0 :
        (deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) ≤
          (C * (((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m))) ^ (2 : ℕ) := by
      have habs :
          |deriv (fun z : ℝ => G (z, p.2)) p.1| ≤
            C * (((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m)) := by
        simpa [Real.norm_eq_abs] using hp
      have hBnonneg :
          0 ≤ C * (((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m)) := by
        positivity
      have hneg :
          -(C * (((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m))) ≤
            deriv (fun z : ℝ => G (z, p.2)) p.1 := by
        exact (abs_le.mp habs).1
      have hpos :
          deriv (fun z : ℝ => G (z, p.2)) p.1 ≤
            C * (((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m)) := by
        exact (abs_le.mp habs).2
      nlinarith
    have hsq1 :
        (deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) ≤
          (C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) * (1 + ‖p‖ ^ m) ^ (4 : ℕ) := by
      calc
        (deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ)
            ≤ (C * (((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m))) ^ (2 : ℕ) := hsq0
        _ = (C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) * (1 + ‖p‖ ^ m) ^ (4 : ℕ) := by
              ring_nf
    have hpow4 :
        (1 + ‖p‖ ^ m) ^ (4 : ℕ) ≤ 8 * (1 + ‖p‖ ^ (4 * m)) := by
      exact one_add_rpow_four_le_eight (norm_nonneg p) hm
    calc
        (deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ)
          ≤ (C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) * (1 + ‖p‖ ^ m) ^ (4 : ℕ) := hsq1
      _ ≤ (C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) * (8 * (1 + ‖p‖ ^ (4 * m))) := by
            gcongr
      _ ≤
          (8 * ((n : ℝ) + 1) * C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) *
            (1 + ‖p‖ ^ (4 * m)) := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
              have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
              nlinarith
            have hcoef :
                C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ) ≤
                  ((n : ℝ) + 1) * (C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) := by
              have hnonneg : 0 ≤ C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ) := by
                positivity
              simpa [one_mul] using mul_le_mul_of_nonneg_right hn1 hnonneg
            have hnonneg : 0 ≤ 8 * (1 + ‖p‖ ^ (4 * m)) := by
              positivity
            have hmul :=
              mul_le_mul_of_nonneg_left hcoef hnonneg
            calc
              (C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) * (8 * (1 + ‖p‖ ^ (4 * m)))
                  = 8 * (C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) * (1 + ‖p‖ ^ (4 * m)) := by
                    ring
              _ ≤ 8 * (((n : ℝ) + 1) * (C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ))) *
                    (1 + ‖p‖ ^ (4 * m)) := by
                    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
              _ = (8 * ((n : ℝ) + 1) * C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) *
                    (1 + ‖p‖ ^ (4 * m)) := by ring
  have hright_num :
      ∀ p : ℝ × (Fin n → ℝ),
        (∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) ≤
          (8 * ((n : ℝ) + 1) * C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) *
            (1 + ‖p‖ ^ (4 * m)) := by
    intro p
    have hA :
        1 + |p.1| ^ m ≤ 1 + ‖p‖ ^ m := by
      have hfst : |p.1| ≤ ‖p‖ := by
        simpa [Real.norm_eq_abs] using (norm_fst_le p)
      gcongr
    have hB :
        1 + ‖p.2‖ ^ m ≤ 1 + ‖p‖ ^ m := by
      have hsnd : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
      gcongr
    have hterm :
        ∀ j : Fin n,
          (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ) ≤
            (C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m)) ^ (2 : ℕ) := by
      intro j
      have hp0 := hgrad (Fin.succ j) (finCasesVec p.1 p.2)
      have hp :
          ‖gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j‖ ≤
            C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m) := by
        have hpoly :=
          finCases_poly_bound (x0 := p.1) (m := m) hm p.2
        rw [show gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j =
          gradient' g (finCasesVec p.1 p.2) (Fin.succ j) by
            change gradient' (fun y : Fin n → ℝ => g (finCasesVec p.1 y)) p.2 j =
              gradient' g (finCasesVec p.1 p.2) (Fin.succ j)
            exact gradient_finCases_succ g p.1 p.2 j]
        calc
          ‖gradient' g (finCasesVec p.1 p.2) (Fin.succ j)‖
              ≤ C * (1 + ‖finCasesVec p.1 p.2‖ ^ m) := hp0
          _ ≤ C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + |p.1| ^ m)) * (1 + ‖p.2‖ ^ m) := by
                nlinarith [hp0, hpoly, hC.le]
          _ ≤ C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m) := by
                gcongr
      have hsq :
          (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ) ≤
            (C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m)) ^ (2 : ℕ) := by
        have habs :
            |gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j| ≤
              C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m) := by
          simpa [Real.norm_eq_abs] using hp
        have hBnonneg :
            0 ≤ C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m) := by
          positivity
        have hneg :
            -(C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m)) ≤
              gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j := by
          exact (abs_le.mp habs).1
        have hpos :
            gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j ≤
              C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m) := by
          exact (abs_le.mp habs).2
        nlinarith
      simpa using hsq
    have hpow4 :
        (1 + ‖p‖ ^ m) ^ (4 : ℕ) ≤ 8 * (1 + ‖p‖ ^ (4 * m)) := by
      exact one_add_rpow_four_le_eight (norm_nonneg p) hm
    calc
      (∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ))
          ≤ ∑ _j : Fin n,
              (C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m)) ^ (2 : ℕ) := by
              exact Finset.sum_le_sum (fun j _ => hterm j)
      _ = n * (C * ((2 : ℝ) * (4 : ℝ) ^ m * (1 + ‖p‖ ^ m)) * (1 + ‖p‖ ^ m)) ^ (2 : ℕ) := by
            simp
      _ =
          (n * (C ^ (2 : ℕ)) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) *
            (1 + ‖p‖ ^ m) ^ (4 : ℕ) := by
            ring_nf
      _ ≤
          (n * (C ^ (2 : ℕ)) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) *
            (8 * (1 + ‖p‖ ^ (4 * m))) := by
            gcongr
      _ ≤
          (8 * ((n : ℝ) + 1) * C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) *
            (1 + ‖p‖ ^ (4 * m)) := by
            have hnle : (n : ℝ) ≤ (n : ℝ) + 1 := by
              have hn0 : (0 : ℝ) ≤ 1 := by positivity
              nlinarith
            have hcoef :
                (n : ℝ) * (C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) ≤
                  ((n : ℝ) + 1) * (C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) := by
              have hnonneg : 0 ≤ C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ) := by
                positivity
              exact mul_le_mul_of_nonneg_right hnle hnonneg
            have hnonneg : 0 ≤ 8 * (1 + ‖p‖ ^ (4 * m)) := by
              positivity
            have hmul := mul_le_mul_of_nonneg_left hcoef hnonneg
            calc
              (n * (C ^ (2 : ℕ)) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) * (8 * (1 + ‖p‖ ^ (4 * m)))
                  = 8 * (n * (C ^ (2 : ℕ)) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) *
                    (1 + ‖p‖ ^ (4 * m)) := by ring
              _ ≤ 8 * (((n : ℝ) + 1) * (C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ))) *
                    (1 + ‖p‖ ^ (4 * m)) := by
                    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
              _ = (8 * ((n : ℝ) + 1) * C ^ (2 : ℕ) * ((2 : ℝ) * (4 : ℝ) ^ m) ^ (2 : ℕ)) *
                    (1 + ‖p‖ ^ (4 * m)) := by ring
  have hG_meas : Measurable G := hG_smooth.continuous.measurable
  have hGlog_int :
      Integrable (fun p : ℝ × (Fin n → ℝ) => G p * Real.log (G p))
        ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
    exact
      integrable_prod_mul_log_of_bounds_prob
        (μ := ProbabilityTheory.gaussianReal 0 1)
        (ν := Gaussian.coordinateGaussian n)
        hc hbounds hG_meas
  have hleft_entropy_int :
      Integrable (gaussianEntropyProdLeftSection n G) (Gaussian.coordinateGaussian n) := by
    have hA :
        Integrable
          (fun y : Fin n → ℝ => ∫ z, G (z, y) * Real.log (G (z, y)) ∂ProbabilityTheory.gaussianReal 0 1)
          (Gaussian.coordinateGaussian n) := by
      simpa using hGlog_int.integral_prod_right
    have hmean_meas :
        Measurable (fun y : Fin n → ℝ => ∫ z, G (z, y) ∂ProbabilityTheory.gaussianReal 0 1) := by
      exact
        (MeasureTheory.StronglyMeasurable.integral_prod_left'
          hG_meas.stronglyMeasurable).measurable
    have hmean_bounds :
        ∀ y : Fin n → ℝ,
          c ≤ ∫ z, G (z, y) ∂ProbabilityTheory.gaussianReal 0 1 ∧
            ∫ z, G (z, y) ∂ProbabilityTheory.gaussianReal 0 1 ≤ 1 := by
      intro y
      constructor
      · have hsec_int :
            Integrable (fun z : ℝ => G (z, y)) (ProbabilityTheory.gaussianReal 0 1) := by
          exact
            integrable_leftSection_of_bounds_prob
              (μ := ProbabilityTheory.gaussianReal 0 1)
              (ν := Gaussian.coordinateGaussian n)
              hc hbounds hG_meas y
        have hconst_int : Integrable (fun _ : ℝ => c) (ProbabilityTheory.gaussianReal 0 1) :=
          integrable_const c
        simpa using integral_mono hconst_int hsec_int (fun z => (hbounds (z, y)).1)
      · have hsec_int :
            Integrable (fun z : ℝ => G (z, y)) (ProbabilityTheory.gaussianReal 0 1) := by
          exact
            integrable_leftSection_of_bounds_prob
              (μ := ProbabilityTheory.gaussianReal 0 1)
              (ν := Gaussian.coordinateGaussian n)
              hc hbounds hG_meas y
        have hconst_int : Integrable (fun _ : ℝ => (1 : ℝ)) (ProbabilityTheory.gaussianReal 0 1) :=
          integrable_const 1
        simpa using integral_mono hsec_int hconst_int (fun z => (hbounds (z, y)).2)
    have hB :
        Integrable
          (fun y : Fin n → ℝ =>
            (∫ z, G (z, y) ∂ProbabilityTheory.gaussianReal 0 1) *
              Real.log (∫ z, G (z, y) ∂ProbabilityTheory.gaussianReal 0 1))
          (Gaussian.coordinateGaussian n) := by
      exact integrable_mul_log_of_bounds_prob hc hmean_bounds hmean_meas
    change
      Integrable
        ((fun y : Fin n → ℝ =>
            ∫ z, G (z, y) * Real.log (G (z, y)) ∂ProbabilityTheory.gaussianReal 0 1) -
          fun y : Fin n → ℝ =>
            (∫ z, G (z, y) ∂ProbabilityTheory.gaussianReal 0 1) *
              Real.log (∫ z, G (z, y) ∂ProbabilityTheory.gaussianReal 0 1))
        (Gaussian.coordinateGaussian n)
    exact hA.sub hB
  have hright_entropy_int :
      Integrable (gaussianEntropyProdRightSection n G) (ProbabilityTheory.gaussianReal 0 1) := by
    have hA :
        Integrable
          (fun x : ℝ => ∫ y, G (x, y) * Real.log (G (x, y)) ∂Gaussian.coordinateGaussian n)
          (ProbabilityTheory.gaussianReal 0 1) := by
      simpa using hGlog_int.integral_prod_left
    have hB :
        Integrable
          (fun x : ℝ =>
            productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x *
              Real.log (productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x))
          (ProbabilityTheory.gaussianReal 0 1) := by
      exact
        integrable_productMarginalRight_mul_log_of_bounds_prob
          (μ := ProbabilityTheory.gaussianReal 0 1)
          (ν := Gaussian.coordinateGaussian n)
          hc hbounds hG_meas
    change
      Integrable
        ((fun x : ℝ =>
            ∫ y, G (x, y) * Real.log (G (x, y)) ∂Gaussian.coordinateGaussian n) -
          fun x : ℝ =>
            productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x *
              Real.log (productMarginalRightGeneric (Gaussian.coordinateGaussian n) G x))
        (ProbabilityTheory.gaussianReal 0 1)
    exact hA.sub hB
  have hprod :
      gaussianEntropyProd n G ≤
        ∫ p, (1 / 2 : ℝ) *
          (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) +
            ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) /
            G p) ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
    have hchain := gaussianEntropyProd_chainRule_of_bounds hc hbounds hG_smooth
    have hmarg :=
      productMarginalEntropyRight_le_integral_gaussianEntropyProdLeftSection_of_bounds
        hc hbounds hG_meas
    have hleft :
        ∫ y, gaussianEntropyProdLeftSection n G y ∂Gaussian.coordinateGaussian n ≤
          ∫ y, gaussianEnergyProdLeftSection n G y ∂Gaussian.coordinateGaussian n := by
      have hint :=
        mooGaussianCoordinateEnergyProdIntegrable_of_polyBounds
          hleft_meas hright_meas hc (by positivity) (show 0 ≤ 4 * m by nlinarith)
          (fun p => (hbounds p).1) hleft_num hright_num
      have hleft_energy_int :
          Integrable (gaussianEnergyProdLeftSection n G) (Gaussian.coordinateGaussian n) := by
        show
          Integrable
            (fun y : Fin n → ℝ =>
              ∫ z, (1 / 2 : ℝ) * ((deriv (fun t : ℝ => G (t, y)) z) ^ (2 : ℕ) / G (z, y))
                ∂ProbabilityTheory.gaussianReal 0 1)
            (Gaussian.coordinateGaussian n)
        simpa [gaussianEnergyProdLeftIntegrand] using hint.1.integral_prod_right
      apply integral_mono hleft_entropy_int hleft_energy_int
      intro y
      have hreal :=
        gaussianReal_logSobolev_of_smoothInput
          (mooGaussianRealSmoothInput_of_finCases hg y) hc
          (fun z => hlower (fun i : Fin (n + 1) => Fin.cases z y i))
      simpa [gaussianEntropyProdLeftSection, gaussianEnergyProdLeftSection, gaussianFisherReal, G,
        integral_const_mul] using hreal
    have hright :
        ∫ x, gaussianEntropyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1 ≤
          ∫ x, gaussianEnergyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1 := by
      have hint :=
        mooGaussianCoordinateEnergyProdIntegrable_of_polyBounds
          hleft_meas hright_meas hc (by positivity) (show 0 ≤ 4 * m by nlinarith)
          (fun p => (hbounds p).1) hleft_num hright_num
      have hright_energy_int :
          Integrable (gaussianEnergyProdRightSection n G) (ProbabilityTheory.gaussianReal 0 1) := by
        show
          Integrable
            (fun x : ℝ =>
              ∫ y, (1 / 2 : ℝ) *
                ((∑ j : Fin n, (gradient' (fun w : Fin n → ℝ => G (x, w)) y j) ^ (2 : ℕ)) / G (x, y))
                ∂Gaussian.coordinateGaussian n)
            (ProbabilityTheory.gaussianReal 0 1)
        simpa [gaussianEnergyProdRightIntegrand] using hint.2.integral_prod_left
      apply integral_mono hright_entropy_int hright_energy_int
      intro x
      simpa [gaussianEntropyProdRightSection, gaussianEnergyProdRightSection, G] using
        hn _ (mooGaussianAεSmoothInput_rightSection hg x) hc
          (fun y => hlower (fun i : Fin (n + 1) => Fin.cases x y i))
    have henergy_eq :=
      gaussianEnergyProdDecomposition_of_polyBounds
        hleft_meas hright_meas hc (by positivity) (show 0 ≤ 4 * m by nlinarith)
        (fun p => (hbounds p).1)
        hleft_num hright_num
    calc
      gaussianEntropyProd n G
        =
          ∫ x, gaussianEntropyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1 +
            productMarginalEntropyRightGeneric (ProbabilityTheory.gaussianReal 0 1)
              (Gaussian.coordinateGaussian n) G := hchain
      _ ≤
          ∫ x, gaussianEntropyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1 +
            ∫ y, gaussianEntropyProdLeftSection n G y ∂Gaussian.coordinateGaussian n := by
              exact add_le_add le_rfl hmarg
      _ ≤
          ∫ x, gaussianEnergyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1 +
            ∫ y, gaussianEnergyProdLeftSection n G y ∂Gaussian.coordinateGaussian n := by
              gcongr
      _ =
          (∫ y, gaussianEnergyProdLeftSection n G y ∂Gaussian.coordinateGaussian n) +
            (∫ x, gaussianEnergyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1) := by
              ring
      _ = _ := henergy_eq
  have hEqg : g = fun x : Fin (n + 1) → ℝ => G (x 0, fun j : Fin n => x (Fin.succ j)) := by
    funext x
    have hx :
        (fun i : Fin (n + 1) => Fin.cases (x 0) (fun j : Fin n => x (Fin.succ j)) i) = x := by
      ext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        rfl
    simpa [G] using (congrArg g hx).symm
  have hent :
      gaussianEntropyCoord (n + 1) g = gaussianEntropyProd n G := by
    rw [hEqg]
    simpa using gaussianEntropyCoord_succ_eq_prod G
  have henergy :
      ∫ x, (1 / 2 : ℝ) *
          ((∑ i : Fin (n + 1), (gradient' g x i) ^ (2 : ℕ)) / g x) ∂Gaussian.coordinateGaussian (n + 1) =
        ∫ p, (1 / 2 : ℝ) *
          (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) +
            ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) /
            G p) ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
    rw [hEqg]
    simpa using coordinateGaussian_succ_energy_eq_prod G
  rw [hent]
  exact hprod.trans_eq henergy.symm

/-- The Gaussian log-Sobolev inequality for smooth inputs bounded below by a positive constant, in
every dimension. -/
theorem mooGaussianCoordinateSmoothLogSobolevAt_all :
    ∀ n, MooGaussianCoordinateSmoothLogSobolevAt n := by
  intro n
  induction n with
  | zero =>
      exact mooGaussianCoordinateSmoothLogSobolevAt_zero
  | succ n ih =>
      exact mooGaussianCoordinateSmoothLogSobolev_step ih
