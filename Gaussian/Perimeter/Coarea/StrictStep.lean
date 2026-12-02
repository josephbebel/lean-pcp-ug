import Gaussian.Perimeter.SmoothStep
import Gaussian.Perimeter.Basic
import Gaussian.BakryLedoux.ChainRule
import Gaussian.Calculus.Gradient.Bridge
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Smooth-step lemmas for the strict-superlevel coarea inequality

This file collects the one-dimensional and chain-rule facts used to approximate the indicator of
a strict superlevel set `{u > t}` by `x ↦ oneSidedSmoothStep ε (u x - t)`: the scale sequence
`ε_k = 1/(k+1)`, pointwise convergence of the one-sided smooth step to the strict Heaviside
function `1_{0 < s}`, the gradient formula `∇(σ_ε(u - t)) = K_ε(u - t) ∇u` with `K_ε` the
one-sided kernel, and the integral identities `∫ K_ε(y - t) dt = 1` and
`∫_{(0,1]} K_ε(y - t) dt ≤ 1`.
-/

namespace Gaussian

open scoped BigOperators
open Filter Real _root_.MeasureTheory

noncomputable section

namespace BV

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-- Scale sequence `ε_k = 1/(k+1)`. -/
def epsSeq (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)

lemma epsSeq_pos (k : ℕ) : 0 < epsSeq k := by
  have hk : 0 < (k + 1 : ℝ) := by
    exact_mod_cast Nat.succ_pos k
  simpa [epsSeq] using (one_div_pos.2 hk)

lemma epsSeq_antitone : Antitone (epsSeq) := by
  intro a b hab
  have ha : 0 < (a + 1 : ℝ) := by exact_mod_cast Nat.succ_pos a
  have hab' : (a + 1 : ℝ) ≤ (b + 1 : ℝ) := by
    exact_mod_cast Nat.succ_le_succ hab
  -- `one_div` is antitone on `Ioi (0,∞)`.
  simpa [epsSeq] using (one_div_le_one_div_of_le ha hab')

/--
Pointwise limit of the one-sided smooth step at the shrinking scale `ε_k = 1/(k+1)`:
it converges to the strict Heaviside `1_{0 < s}`.
-/
lemma tendsto_oneSidedSmoothStep_epsSeq (s : ℝ) :
    Tendsto
      (fun k : ℕ => oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k) s)
      atTop
      (nhds (if 0 < s then (1 : ℝ) else 0)) := by
  by_cases hs : 0 < s
  · rcases exists_nat_one_div_lt hs with ⟨N, hNlt⟩
    have hEventually : ∀ᶠ k : ℕ in atTop, epsSeq k ≤ s := by
      refine Filter.eventually_atTop.2 ⟨N, ?_⟩
      intro k hk
      have hk_le : epsSeq k ≤ epsSeq N := epsSeq_antitone (a := N) (b := k) hk
      have hNs : epsSeq N ≤ s := le_of_lt hNlt
      exact le_trans hk_le hNs
    have hEvEq : ∀ᶠ k : ℕ in atTop, oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k) s = (1 : ℝ) := by
      filter_upwards [hEventually] with k hk
      exact oneSidedSmoothStep_eq_one_of_le (ε := epsSeq k) (epsSeq_pos k) hk
    have hEq' :
        (fun _k : ℕ => (1 : ℝ)) =ᶠ[atTop]
          (fun k : ℕ => oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k) s) := by
      filter_upwards [hEvEq] with k hk
      exact hk.symm
    have : Tendsto (fun k : ℕ => oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k) s) atTop (nhds (1 : ℝ)) :=
      (tendsto_const_nhds.congr' hEq')
    simpa [hs] using this
  · have hsle : s ≤ 0 := le_of_not_gt hs
    have hEq : ∀ k : ℕ, oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k) s = 0 := by
      intro k
      exact oneSidedSmoothStep_eq_zero_of_le_zero (ε := epsSeq k) (epsSeq_pos k) hsle
    have : Tendsto (fun k : ℕ => oneSidedSmoothStep (ε := epsSeq k) (epsSeq_pos k) s) atTop (nhds (0 : ℝ)) := by
      simp [hEq]
    simpa [hs] using this

lemma oneSidedSmoothStep_nonneg (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    0 ≤ oneSidedSmoothStep (ε := ε) hε s := by
  by_cases hs0 : s ≤ 0
  · simp [oneSidedSmoothStep_eq_zero_of_le_zero (ε := ε) hε hs0]
  · have hs0' : 0 < s := lt_of_not_ge hs0
    have hk_nn : 0 ≤ᵐ[(volume : Measure ℝ)] (oneSidedKernel (ε := ε) hε) := by
      refine Filter.Eventually.of_forall ?_
      intro x
      exact oneSidedKernel_nonneg (ε := ε) hε x
    have hab : (-1 : ℝ) ≤ s := by linarith
    have : 0 ≤ ∫ x in (-1 : ℝ)..s, oneSidedKernel (ε := ε) hε x ∂(volume : Measure ℝ) := by
      simpa using (intervalIntegral.integral_nonneg_of_ae (μ := (volume : Measure ℝ)) hab hk_nn)
    simpa [oneSidedSmoothStep] using this

lemma oneSidedSmoothStep_le_one (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    oneSidedSmoothStep (ε := ε) hε s ≤ 1 := by
  by_cases hs0 : s ≤ 0
  · simp [oneSidedSmoothStep_eq_zero_of_le_zero (ε := ε) hε hs0]
  by_cases hεs : ε ≤ s
  · simp [oneSidedSmoothStep_eq_one_of_le (ε := ε) hε hεs]
  have hsle : s ≤ ε := le_of_not_ge hεs
  have hk_nn :
      0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioc (-1 : ℝ) ε)]
        (oneSidedKernel (ε := ε) hε) := by
    refine (Filter.Eventually.of_forall ?_)
    intro x
    exact oneSidedKernel_nonneg (ε := ε) hε x
  have hk_int :
      IntervalIntegrable (oneSidedKernel (ε := ε) hε) volume (-1 : ℝ) ε := by
    have hint : Integrable (oneSidedKernel (ε := ε) hε) (volume : Measure ℝ) :=
      integrable_oneSidedKernel (ε := ε) hε
    simpa using hint.intervalIntegrable
  have hmono :
      (∫ x in (-1 : ℝ)..s, oneSidedKernel (ε := ε) hε x) ≤
        ∫ x in (-1 : ℝ)..ε, oneSidedKernel (ε := ε) hε x := by
    have hca : (-1 : ℝ) ≤ (-1 : ℝ) := le_rfl
    have hab : (-1 : ℝ) ≤ s := by linarith
    have hbd : s ≤ ε := hsle
    simpa using
      (intervalIntegral.integral_mono_interval (μ := (volume : Measure ℝ))
        (f := oneSidedKernel (ε := ε) hε)
        (a := (-1 : ℝ)) (b := s) (c := (-1 : ℝ)) (d := ε)
        hca hab hbd hk_nn hk_int)
  have hfull : (∫ x in (-1 : ℝ)..ε, oneSidedKernel (ε := ε) hε x) = 1 := by
    simpa [oneSidedSmoothStep] using
      oneSidedSmoothStep_eq_one_of_le (ε := ε) hε (s := ε) le_rfl
  simpa [oneSidedSmoothStep, hfull] using hmono

lemma abs_oneSidedSmoothStep_le_one (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    |oneSidedSmoothStep (ε := ε) hε s| ≤ 1 := by
  have h0 : 0 ≤ oneSidedSmoothStep (ε := ε) hε s :=
    oneSidedSmoothStep_nonneg (ε := ε) hε s
  have h1 : oneSidedSmoothStep (ε := ε) hε s ≤ 1 :=
    oneSidedSmoothStep_le_one (ε := ε) hε s
  simpa [abs_of_nonneg h0] using h1

lemma gradient'_sub_const (u : Rn(n) → ℝ) (t : ℝ) (x : Rn(n)) (i : Fin n)
    (hu_diff : DifferentiableAt ℝ u x) :
    gradient' (fun x => u x - t) x i = gradient' u x i := by
  -- `u - t = u + (-t)`.
  have : (fun x => u x - t) = fun x => u x + (-t) := by
    funext x; ring
  -- `(-t)` is constant, so its gradient is `0`.
  have hconst : DifferentiableAt ℝ (fun _ : Rn(n) => (-t : ℝ)) x := differentiableAt_const _
  rw [this]
  change gradient' (u + fun _ : Rn(n) => (-t : ℝ)) x i = gradient' u x i
  simpa [gradient'_const] using
    (gradient'_add (f := u) (g := fun _ : Rn(n) => (-t : ℝ)) (x := x) hu_diff hconst i)

/--
Chain rule for the smooth approximation: for `C¹` `u`, the `i`-th gradient component of
`x ↦ oneSidedSmoothStep ε (u x - t)` is `oneSidedKernel ε (u x - t) * ∂ᵢu(x)`.
-/
lemma gradient'_oneSidedSmoothStep_sub
    (u : Rn(n) → ℝ) (t : ℝ) (ε : ℝ) (hε : 0 < ε)
    (hu_smooth : ContDiff ℝ 1 u)
    (x : Rn(n)) (i : Fin n) :
    gradient' (fun x => oneSidedSmoothStep (ε := ε) hε (u x - t)) x i =
      oneSidedKernel (ε := ε) hε (u x - t) * gradient' u x i := by
  -- Apply the scalar chain rule, then simplify the inner gradient.
  have hΦ : ContDiff ℝ 1 (oneSidedSmoothStep (ε := ε) hε) :=
    contDiff_oneSidedSmoothStep (ε := ε) hε
  have hΦ_diff : Differentiable ℝ (oneSidedSmoothStep (ε := ε) hε) :=
    hΦ.differentiable (by norm_num)
  have hv : ContDiff ℝ 1 (fun x => u x - t) := hu_smooth.sub contDiff_const
  -- Chain rule: `deriv σ = kernel`.
  have hderiv :
      deriv (oneSidedSmoothStep (ε := ε) hε) (u x - t) =
        oneSidedKernel (ε := ε) hε (u x - t) := by
    exact (oneSidedSmoothStep_hasDerivAt (ε := ε) hε (u x - t)).deriv
  calc
    gradient' (fun x => oneSidedSmoothStep (ε := ε) hε (u x - t)) x i
        = gradient' ((oneSidedSmoothStep (ε := ε) hε) ∘ (fun x => u x - t)) x i := by
            rfl
    _ = deriv (oneSidedSmoothStep (ε := ε) hε) ((fun x => u x - t) x) *
          gradient' (fun x => u x - t) x i := by
            simpa using gradient_comp_scalar (n := n)
              (φ := oneSidedSmoothStep (ε := ε) hε) (g := fun x => u x - t)
              hΦ_diff hv x i
    _ = oneSidedKernel (ε := ε) hε (u x - t) * gradient' (fun x => u x - t) x i := by
          simp [hderiv]
    _ = oneSidedKernel (ε := ε) hε (u x - t) * gradient' u x i := by
          simp [gradient'_sub_const (n := n) (u := u) (t := t) (x := x) (i := i)
            (hu_diff := (hu_smooth.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt)]

/-- The gradient norm of `x ↦ oneSidedSmoothStep ε (u x - t)` is
`|oneSidedKernel ε (u x - t)| · ‖∇u(x)‖`. -/
lemma l2Norm_grad_oneSidedSmoothStep_sub
    (u : Rn(n) → ℝ) (t : ℝ) (ε : ℝ) (hε : 0 < ε)
    (hu_smooth : ContDiff ℝ 1 u)
    (x : Rn(n)) :
    l2Norm (n := n) (fun i => gradient' (fun x => oneSidedSmoothStep (ε := ε) hε (u x - t)) x i) =
      |oneSidedKernel (ε := ε) hε (u x - t)| *
        l2Norm (n := n) (fun i => gradient' u x i) := by
  classical
  have hcomp :
      (fun i => gradient' (fun x => oneSidedSmoothStep (ε := ε) hε (u x - t)) x i) =
        (oneSidedKernel (ε := ε) hε (u x - t)) • (fun i => gradient' u x i) := by
    ext i
    simpa [Pi.smul_apply, smul_eq_mul] using
      gradient'_oneSidedSmoothStep_sub (n := n) (u := u) (t := t) (ε := ε) (hε := hε) hu_smooth x i
  rw [hcomp]
  simpa using
    (l2Norm_smul (n := n) (c := oneSidedKernel (ε := ε) hε (u x - t)) (v := fun i => gradient' u x i))

/-- Reflection and translation invariance: `∫ K_ε(y - t) dt = ∫ K_ε(t) dt` for the one-sided
kernel `K_ε`. -/
lemma integral_oneSidedKernel_sub_eq (ε : ℝ) (hε : 0 < ε) (y : ℝ) :
    (∫ t : ℝ, oneSidedKernel (ε := ε) hε (y - t)) =
      ∫ t : ℝ, oneSidedKernel (ε := ε) hε t := by
  -- Make the implicit integral on `ℝ` use Lebesgue measure, so rewriting mapped measures to
  -- `volume` does not leave an `∂volume` vs implicit-measure mismatch.
  let : MeasureSpace ℝ := ⟨(volume : Measure ℝ)⟩
  -- Combine invariance under negation and translation.
  have hmapNeg : Measure.map (fun t : ℝ => -t) (volume : Measure ℝ) = volume := by
    simp
  have hmapAdd : Measure.map (fun t : ℝ => t + y) (volume : Measure ℝ) = volume := by
    simpa using (MeasureTheory.map_add_right_eq_self (μ := (volume : Measure ℝ)) y)
  have hneg :
      (∫ t : ℝ, oneSidedKernel (ε := ε) hε (-t)) =
        ∫ t : ℝ, oneSidedKernel (ε := ε) hε t := by
    have h1 :
        (∫ t : ℝ, oneSidedKernel (ε := ε) hε t ∂(Measure.map (fun t : ℝ => -t) volume)) =
          ∫ t : ℝ, oneSidedKernel (ε := ε) hε (-t) := by
      simpa using
        (integral_map_equiv (e := MeasurableEquiv.neg (G := ℝ)) (μ := (volume : Measure ℝ))
          (f := fun t : ℝ => oneSidedKernel (ε := ε) hε t))
    have h1' :
        (∫ t : ℝ, oneSidedKernel (ε := ε) hε t ∂(Measure.map (fun t : ℝ => -t) volume)) =
          ∫ t : ℝ, oneSidedKernel (ε := ε) hε t := by
      simp [hmapNeg]
    simpa [h1'] using h1.symm
  have hadd :
      (∫ t : ℝ, oneSidedKernel (ε := ε) hε (t + y)) =
        ∫ t : ℝ, oneSidedKernel (ε := ε) hε t := by
    have h1 :
        (∫ t : ℝ, oneSidedKernel (ε := ε) hε t ∂(Measure.map (fun t : ℝ => t + y) volume)) =
          ∫ t : ℝ, oneSidedKernel (ε := ε) hε (t + y) := by
      simpa using
        (integral_map_equiv (e := (MeasurableEquiv.addRight y)) (μ := (volume : Measure ℝ))
          (f := fun t : ℝ => oneSidedKernel (ε := ε) hε t))
    have h1' :
        (∫ t : ℝ, oneSidedKernel (ε := ε) hε t ∂(Measure.map (fun t : ℝ => t + y) volume)) =
          ∫ t : ℝ, oneSidedKernel (ε := ε) hε t := by
      simp [hmapAdd]
    simpa [h1'] using h1.symm
  calc
    (∫ t : ℝ, oneSidedKernel (ε := ε) hε (y - t))
        = ∫ t : ℝ, oneSidedKernel (ε := ε) hε ((-t) + y) := by
              simp [sub_eq_add_neg, add_comm]
    _ = ∫ t : ℝ, oneSidedKernel (ε := ε) hε (t + y) := by
          -- apply negation invariance to the function `t ↦ kernel(t + y)`
          have h2 :
              (∫ t : ℝ, oneSidedKernel (ε := ε) hε (t + y)) =
                ∫ t : ℝ, oneSidedKernel (ε := ε) hε ((-t) + y) := by
            have h1 :
                (∫ t : ℝ, oneSidedKernel (ε := ε) hε (t + y) ∂(Measure.map (fun t : ℝ => -t) volume)) =
                  ∫ t : ℝ, oneSidedKernel (ε := ε) hε ((-t) + y) := by
              simpa using
                (integral_map_equiv (e := MeasurableEquiv.neg (G := ℝ)) (μ := (volume : Measure ℝ))
                  (f := fun t : ℝ => oneSidedKernel (ε := ε) hε (t + y)))
            simp [hmapNeg] at h1
            simpa using h1
          exact h2.symm
    _ = ∫ t : ℝ, oneSidedKernel (ε := ε) hε t := hadd

lemma integral_oneSidedKernel_sub (ε : ℝ) (hε : 0 < ε) (y : ℝ) :
    (∫ t : ℝ, oneSidedKernel (ε := ε) hε (y - t)) = 1 := by
  simpa using (integral_oneSidedKernel_sub_eq (ε := ε) hε y).trans (integral_oneSidedKernel (ε := ε) hε)

lemma lintegral_ofReal_oneSidedKernel_sub_eq (ε : ℝ) (hε : 0 < ε) (y : ℝ) :
    (∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε (y - t)) ∂(volume : Measure ℝ)) =
      ∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε t) ∂(volume : Measure ℝ) := by
  have hmapNeg : Measure.map (fun t : ℝ => -t) (volume : Measure ℝ) = volume := by
    simp
  have hmapAdd : Measure.map (fun t : ℝ => t + y) (volume : Measure ℝ) = volume := by
    simpa using (MeasureTheory.map_add_right_eq_self (μ := (volume : Measure ℝ)) y)
  have hadd :
      (∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε (t + y)) ∂(volume : Measure ℝ)) =
        ∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε t) ∂(volume : Measure ℝ) := by
    have h1 :
        ∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε t) ∂(Measure.map (fun t : ℝ => t + y) volume) =
          ∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε (t + y)) ∂(volume : Measure ℝ) := by
      simpa using
        (MeasureTheory.lintegral_map_equiv (μ := (volume : Measure ℝ))
          (f := fun t : ℝ => ENNReal.ofReal (oneSidedKernel (ε := ε) hε t))
          (g := MeasurableEquiv.addRight y))
    simp [hmapAdd] at h1
    simpa using h1.symm
  have hneg :
      (∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε ((-t) + y)) ∂(volume : Measure ℝ)) =
        ∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε (t + y)) ∂(volume : Measure ℝ) := by
    have h1 :
        ∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε (t + y)) ∂(Measure.map (fun t : ℝ => -t) volume) =
          ∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε ((-t) + y)) ∂(volume : Measure ℝ) := by
      simpa using
        (MeasureTheory.lintegral_map_equiv (μ := (volume : Measure ℝ))
          (f := fun t : ℝ => ENNReal.ofReal (oneSidedKernel (ε := ε) hε (t + y)))
          (g := MeasurableEquiv.neg (G := ℝ)))
    simp [hmapNeg] at h1
    simpa using h1.symm
  calc
    (∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε (y - t)) ∂(volume : Measure ℝ))
        = ∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε ((-t) + y)) ∂(volume : Measure ℝ) := by
              refine MeasureTheory.lintegral_congr fun t => ?_
              simp [sub_eq_add_neg, add_comm]
    _ = ∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε (t + y)) ∂(volume : Measure ℝ) := hneg
    _ = ∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε t) ∂(volume : Measure ℝ) := hadd

/-- The kernel mass over the window `t ∈ (0,1]` is at most one:
`∫⁻_{(0,1]} K_ε(y - t) dt ≤ 1`. -/
lemma lintegral_Ioc_ofReal_oneSidedKernel_sub_le_one (ε : ℝ) (hε : 0 < ε) (y : ℝ) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (oneSidedKernel (ε := ε) hε (y - t))) ≤ 1 := by
  -- bound by the full `lintegral` over `ℝ`
  have hle_univ :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (oneSidedKernel (ε := ε) hε (y - t))) ≤
        ∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε (y - t)) := by
    have hrepr :
        (∫⁻ t in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal (oneSidedKernel (ε := ε) hε (y - t))) =
          ∫⁻ t : ℝ,
            (Set.Ioc (0 : ℝ) 1).indicator
              (fun t : ℝ => ENNReal.ofReal (oneSidedKernel (ε := ε) hε (y - t))) t := by
      -- `lintegral` on a restricted measure is `lintegral` of an `indicator`.
      exact (MeasureTheory.lintegral_indicator (μ := (volume : Measure ℝ))
        (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc
        (f := fun t : ℝ => ENNReal.ofReal (oneSidedKernel (ε := ε) hε (y - t)))).symm
    -- `indicator ≤` and monotonicity of `lintegral`
    have hmono :
        (∫⁻ t : ℝ,
            (Set.Ioc (0 : ℝ) 1).indicator
              (fun t : ℝ => ENNReal.ofReal (oneSidedKernel (ε := ε) hε (y - t))) t) ≤
          ∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε (y - t)) := by
      refine MeasureTheory.lintegral_mono ?_
      intro t
      exact Set.indicator_le_self (Set.Ioc (0 : ℝ) 1)
        (fun t : ℝ => ENNReal.ofReal (oneSidedKernel (ε := ε) hε (y - t))) t
    calc
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (oneSidedKernel (ε := ε) hε (y - t)))
          =
        ∫⁻ t : ℝ,
          (Set.Ioc (0 : ℝ) 1).indicator
            (fun t : ℝ => ENNReal.ofReal (oneSidedKernel (ε := ε) hε (y - t))) t := hrepr
      _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε (y - t)) := hmono
  -- compute the full `lintegral` as `1`
  have hk_int :
      Integrable (oneSidedKernel (ε := ε) hε) (volume : Measure ℝ) :=
    integrable_oneSidedKernel (ε := ε) hε
  have hk_nn :
      0 ≤ᵐ[(volume : Measure ℝ)] (fun t : ℝ => oneSidedKernel (ε := ε) hε t) := by
    refine Filter.Eventually.of_forall ?_
    intro t
    exact oneSidedKernel_nonneg (ε := ε) hε t
  have hfull :
      (∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε t) ∂(volume : Measure ℝ)) = 1 := by
    -- `ENNReal.ofReal (∫ kernel) = lintegral (ofReal kernel)`
    have hEq :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (μ := (volume : Measure ℝ))
        (f := fun t : ℝ => oneSidedKernel (ε := ε) hε t) hk_int hk_nn)
    -- `∫ kernel = 1`
    simpa [integral_oneSidedKernel (ε := ε) hε] using hEq.symm
  have hsub :
      (∫⁻ t : ℝ, ENNReal.ofReal (oneSidedKernel (ε := ε) hε (y - t)) ∂(volume : Measure ℝ)) = 1 := by
    simpa [lintegral_ofReal_oneSidedKernel_sub_eq (ε := ε) hε y] using hfull
  exact le_trans hle_univ (by simp [hsub])

end BV

end
end Gaussian
