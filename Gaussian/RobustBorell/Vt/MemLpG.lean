import Gaussian.RobustBorell.Vt.SharpLipschitz
import Gaussian.RobustBorell.FirstMoment.Sharp
import Gaussian.RobustBorell.Vt.Median
import Gaussian.RobustBorell.DerivativeBound.WeightMomentBound
import Gaussian.RobustBorell.Vt.MemLp
open Finset

namespace Gaussian.RobustBorell

open Classical
open scoped BigOperators
open BigOperators Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

/-!
# `MemLp` lemma for the reverse-Hölder `g`-integrand (one-function case)

In the one-function reverse-Hölder step, the second `MemLp` hypothesis is

`h_memlp_g : (exp(-Q))^{-r} ∈ L^{1/(1-r)}`.

Unfolding definitions, this is integrability of
`exp((r/(1-r)) * Q(v(X), v(Y), ρ))` under the correlated Gaussian measure.

We obtain this from the Lipschitz and median dominated-convergence argument of
`Gaussian.RobustBorell.weight_moment_bound_reduction`, through
`Gaussian.RobustBorell.integrable_exp_mul_quadraticFormQ`.
-/

section

variable {n : ℕ}

/-- The product over `n` coordinates of the bivariate Gaussian with correlation `ρ`: the law of a
`ρ`-correlated pair `(X, Y)` of standard Gaussian vectors in `ℝⁿ`. -/
private abbrev μbiv (n : ℕ) (ρ : ℝ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin n => bivariateGaussian ρ)

private lemma exp_rpow_neg_eq_exp_mul (Q a : ℝ) :
    (Real.exp (-Q)) ^ (-a) = Real.exp (a * Q) := by
  have hexp_pos : 0 < Real.exp (-Q) := Real.exp_pos _
  simp [Real.rpow_def_of_pos hexp_pos, Real.log_exp, mul_comm]

private lemma abs_rpow_eq_rpow_of_nonneg {x p : ℝ} (hx : 0 ≤ x) :
    |x ^ p| = x ^ p := by
  have : 0 ≤ x ^ p := Real.rpow_nonneg hx p
  simp [abs_of_nonneg this]

/-- The `MemLp` hypothesis `h_memlp_g` for `v_t`, assuming integrability of the equivalent
`exp(β * Q)` form (with `β = r/(1-r)`). -/
lemma memLp_reverseHolder_g_of_v_t_of_integrable_exp_mul_quadraticFormQ
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ)
    (ρ : ℝ)
    (r : ℝ) (_hr0 : 0 < r) (hr1 : r < 1)
    (hf_meas : Measurable f)
    (hExp_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp ((r / (1 - r)) *
            quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ))
        (μbiv n ρ)) :
    MemLp
      (fun xy : Fin n → ℝ × ℝ =>
        (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r))
      (ENNReal.ofReal (1 / (1 - r)))
      (μbiv n ρ) := by
  classical
  cases n with
  | zero =>
      -- In dimension 0, the domain is a singleton, so the integrand is constant.
      have hconst :
          (fun xy : Fin 0 → ℝ × ℝ =>
              (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                    (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r)) =
            (fun _xy : Fin 0 → ℝ × ℝ =>
              (Real.exp (-quadraticFormQ (v_t t f finZeroElim) (v_t t f finZeroElim) ρ)) ^ (-r)) := by
        funext xy
        have hx : (fun i : Fin 0 => (xy i).1) = finZeroElim := Subsingleton.elim _ _
        have hy : (fun i : Fin 0 => (xy i).2) = finZeroElim := Subsingleton.elim _ _
        simp [hx, hy]
      simp [hconst, μbiv]
  | succ n =>
      set β : ℝ := r / (1 - r)
      let p : ENNReal := ENNReal.ofReal (1 / (1 - r))
      have hp_ne0 : p ≠ 0 := by
        have : 0 < (1 / (1 - r) : ℝ) := by
          have : 0 < 1 - r := sub_pos.2 hr1
          exact one_div_pos.2 this
        exact (ENNReal.ofReal_ne_zero_iff).2 this
      have hp_neTop : p ≠ (⊤ : ENNReal) := by simp [p]

      have hAesm :
          AEStronglyMeasurable
            (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
              (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                    (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r))
            (μbiv (Nat.succ n) ρ) := by
        have hv_meas : Measurable (v_t t f) :=
          DerivativeLowerBound.measurable_v_t (n := Nat.succ n) t f hf_meas
        have hvX : Measurable fun xy : Fin (Nat.succ n) → ℝ × ℝ => v_t t f (fun i => (xy i).1) :=
          hv_meas.comp (measurable_fst_pi (n := Nat.succ n))
        have hvY : Measurable fun xy : Fin (Nat.succ n) → ℝ × ℝ => v_t t f (fun i => (xy i).2) :=
          hv_meas.comp (measurable_snd_pi (n := Nat.succ n))
        have hQmeas :
            Measurable fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
              quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ := by
          unfold quadraticFormQ
          fun_prop
        have hmeasExp :
            Measurable fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
              Real.exp (r * quadraticFormQ (v_t t f (fun i => (xy i).1))
                (v_t t f (fun i => (xy i).2)) ρ) := by
          have hmul : Measurable fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
              r * quadraticFormQ (v_t t f (fun i => (xy i).1))
                (v_t t f (fun i => (xy i).2)) ρ := by
            fun_prop
          exact (Real.measurable_exp.comp hmul)
        have hEq :
            (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
                (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                      (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r)) =
              (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
                Real.exp (r * quadraticFormQ (v_t t f (fun i => (xy i).1))
                  (v_t t f (fun i => (xy i).2)) ρ)) := by
          funext xy
          simpa using (exp_rpow_neg_eq_exp_mul
            (Q := quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ)
            (a := r))
        exact (Measurable.aestronglyMeasurable (by simpa [hEq] using hmeasExp))

      have hIntPow :
          Integrable
            (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
              ‖(Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                    (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r)‖ ^ p.toReal)
            (μbiv (Nat.succ n) ρ) := by
        have hp_toReal : p.toReal = 1 / (1 - r) := by
          have hx : 0 ≤ (1 / (1 - r) : ℝ) := by
            have : 0 < 1 - r := sub_pos.2 hr1
            exact one_div_nonneg.2 this.le
          simpa [p] using (ENNReal.toReal_ofReal hx)
        have hEq_abs :
            (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
                |(Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                      (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r)| ^ p.toReal) =
              (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
                Real.exp (β * quadraticFormQ (v_t t f (fun i => (xy i).1))
                  (v_t t f (fun i => (xy i).2)) ρ)) := by
          funext xy
          set Q : ℝ :=
            quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ
          have hpos : 0 ≤ Real.exp (r * Q) := Real.exp_nonneg _
          have habs :
              |(Real.exp (-Q)) ^ (-r)| = Real.exp (r * Q) := by
            have hbase : (Real.exp (-Q)) ^ (-r) = Real.exp (r * Q) :=
              exp_rpow_neg_eq_exp_mul (Q := Q) (a := r)
            simp [hbase, abs_of_nonneg hpos]
          calc
            |(Real.exp (-Q)) ^ (-r)| ^ p.toReal
                = (Real.exp (r * Q)) ^ (1 / (1 - r)) := by simp [habs, hp_toReal]
            _ = Real.exp ((r * Q) * (1 / (1 - r))) := by
                  simpa using (Real.exp_mul (r * Q) (1 / (1 - r))).symm
            _ = Real.exp (β * Q) := by
                  simp [β, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
        have hEq :
            (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
                ‖(Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                      (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r)‖ ^ p.toReal) =
              (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
                Real.exp (β * quadraticFormQ (v_t t f (fun i => (xy i).1))
                  (v_t t f (fun i => (xy i).2)) ρ)) := by
          simpa [Real.norm_eq_abs] using hEq_abs
        have hIntAbs :
            Integrable
              (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
                |(Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                      (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r)| ^ p.toReal)
              (μbiv (Nat.succ n) ρ) := by
          simpa [hEq_abs, β, μbiv] using hExp_int
        simpa [Real.norm_eq_abs] using hIntAbs

      have hMem :
          MemLp
            (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
              (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                    (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r))
            p (μbiv (Nat.succ n) ρ) :=
        (MeasureTheory.integrable_norm_rpow_iff
            (μ := μbiv (Nat.succ n) ρ)
            (f := fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
              (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                    (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r)))
          hAesm hp_ne0 hp_neTop |>.1 hIntPow

      simpa [p, μbiv] using hMem

/-- The `MemLp` hypothesis `h_memlp_g` for `v_t`: for `t > 0`, `0 < ρ < 1`, `0 < r < 1`, a `C²`
function `f` with values in `[0,1]`, polynomially growing gradient and `P_t f ∈ (0,1)`, and under
the smallness condition `(2β/(1-ρ)) k_t(t)² < 1` with `β = r/(1-r)`,
`(exp(-Q))^{-r} ∈ L^{1/(1-r)}`. The proof uses the `k_t(t)`-Lipschitz bound on `v_t` and a
median of `v_t`. -/
lemma memLp_reverseHolder_g_of_v_t
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ht : 0 < t)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_bound : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1)
    (hlam : (2 * (r / (1 - r)) / (1 - ρ)) * (k_t t) ^ 2 < 1) :
    MemLp
      (fun xy : Fin n → ℝ × ℝ =>
        (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r))
      (ENNReal.ofReal (1 / (1 - r)))
      (μbiv n ρ) := by
  classical
  cases n with
  | zero =>
      -- In dimension 0, the domain is a singleton, so the integrand is constant.
      have hconst :
          (fun xy : Fin 0 → ℝ × ℝ =>
              (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                    (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r)) =
            (fun _xy : Fin 0 → ℝ × ℝ =>
              (Real.exp (-quadraticFormQ (v_t t f finZeroElim) (v_t t f finZeroElim) ρ)) ^ (-r)) := by
        funext xy
        have hx : (fun i : Fin 0 => (xy i).1) = finZeroElim := Subsingleton.elim _ _
        have hy : (fun i : Fin 0 => (xy i).2) = finZeroElim := Subsingleton.elim _ _
        simp [hx, hy]
      -- Rewrite the goal to a constant `MemLp` statement.
      simp [hconst, μbiv]
  | succ n =>
      -- Euclidean/L2 Lipschitz for `v_t`.
      have hv_lip_euc_sharp :
          LipschitzWith ⟨k_t t, (k_t_pos t ht).le⟩
            (fun x : GaussianSpaceEuc (Nat.succ n) => v_t t f x.ofLp) :=
        HalfspaceFirstMoment.lipschitzWith_v_t_smooth_sharp_euc (n := Nat.succ n) (t := t) ht
          (f := f)
          (hf_smooth := hf_smooth.of_le (by norm_num))
          (hf_bound := hf_bound)
          (hf_grad_growth := hf_grad_growth)
          (hf_interior := by simpa using hf_interior)
      obtain ⟨M, hMle, hMge⟩ :=
        DerivativeLowerBound.exists_median_half_v_t_gaussianPi (n := Nat.succ n)
          (t := t) (f := f) hf_meas

      -- Integrability of `exp((r/(1-r)) * Q)`.
      set β : ℝ := r / (1 - r)
      have hβ0 : 0 ≤ β := by
        have : 0 < 1 - r := sub_pos.2 hr1
        exact div_nonneg hr0.le this.le
      have hExp_int :
          Integrable
            (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
              Real.exp (β * quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ))
            (μbiv (Nat.succ n) ρ) := by
        simpa [μbiv, β] using
          (integrable_exp_mul_quadraticFormQ (n := Nat.succ n) (ρ := ρ) (β := β)
            hρ hβ0 (v := v_t t f) (k_t t) (k_t_pos t ht) hv_lip_euc_sharp M
            (by simpa [γn] using hMle) (by simpa [γn] using hMge)
            (by
              simpa [β, mul_assoc, mul_left_comm, mul_comm] using hlam))

      -- Convert integrability to `MemLp`.
      let p : ENNReal := ENNReal.ofReal (1 / (1 - r))
      have hp_ne0 : p ≠ 0 := by
        have : 0 < (1 / (1 - r) : ℝ) := by
          have : 0 < 1 - r := sub_pos.2 hr1
          exact one_div_pos.2 this
        exact (ENNReal.ofReal_ne_zero_iff).2 this
      have hp_neTop : p ≠ (⊤ : ENNReal) := by simp [p]

      have hAesm :
          AEStronglyMeasurable
            (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
              (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                    (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r))
            (μbiv (Nat.succ n) ρ) := by
        -- Use the identity `(exp(-Q))^(-r) = exp(r*Q)` for measurability.
        have hv_meas : Measurable (v_t t f) :=
          DerivativeLowerBound.measurable_v_t (n := Nat.succ n) t f hf_meas
        have hvX : Measurable fun xy : Fin (Nat.succ n) → ℝ × ℝ => v_t t f (fun i => (xy i).1) :=
          hv_meas.comp (measurable_fst_pi (n := Nat.succ n))
        have hvY : Measurable fun xy : Fin (Nat.succ n) → ℝ × ℝ => v_t t f (fun i => (xy i).2) :=
          hv_meas.comp (measurable_snd_pi (n := Nat.succ n))
        have hQmeas :
            Measurable fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
              quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ := by
          unfold quadraticFormQ
          fun_prop
        have hmeasExp :
            Measurable fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
              Real.exp (r * quadraticFormQ (v_t t f (fun i => (xy i).1))
                (v_t t f (fun i => (xy i).2)) ρ) := by
          have hmul : Measurable fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
              r * quadraticFormQ (v_t t f (fun i => (xy i).1))
                (v_t t f (fun i => (xy i).2)) ρ := by
            fun_prop
          exact (Real.measurable_exp.comp hmul)
        have hEq :
            (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
                (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                      (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r)) =
              (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
                Real.exp (r * quadraticFormQ (v_t t f (fun i => (xy i).1))
                  (v_t t f (fun i => (xy i).2)) ρ)) := by
          funext xy
          simpa using (exp_rpow_neg_eq_exp_mul
            (Q := quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ)
            (a := r))
        exact (Measurable.aestronglyMeasurable (by simpa [hEq] using hmeasExp))

      have hIntPow :
          Integrable
            (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
              ‖(Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                    (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r)‖ ^ p.toReal)
            (μbiv (Nat.succ n) ρ) := by
        have hp_toReal : p.toReal = 1 / (1 - r) := by
          have hx : 0 ≤ (1 / (1 - r) : ℝ) := by
            have : 0 < 1 - r := sub_pos.2 hr1
            exact one_div_nonneg.2 this.le
          simpa [p] using (ENNReal.toReal_ofReal hx)
        -- Work with `abs` to match simp-normal form for `‖·‖` on `ℝ`.
        have hEq_abs :
            (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
                |(Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                      (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r)| ^ p.toReal) =
              (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
                Real.exp (β * quadraticFormQ (v_t t f (fun i => (xy i).1))
                  (v_t t f (fun i => (xy i).2)) ρ)) := by
          funext xy
          set Q : ℝ :=
            quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ
          have hpos : 0 ≤ Real.exp (r * Q) := Real.exp_nonneg _
          have habs :
              |(Real.exp (-Q)) ^ (-r)| = Real.exp (r * Q) := by
            have hbase : (Real.exp (-Q)) ^ (-r) = Real.exp (r * Q) :=
              exp_rpow_neg_eq_exp_mul (Q := Q) (a := r)
            simp [hbase, abs_of_nonneg hpos]
          calc
            |(Real.exp (-Q)) ^ (-r)| ^ p.toReal
                = (Real.exp (r * Q)) ^ (1 / (1 - r)) := by simp [habs, hp_toReal]
            _ = Real.exp ((r * Q) * (1 / (1 - r))) := by
                  simpa using (Real.exp_mul (r * Q) (1 / (1 - r))).symm
            _ = Real.exp (β * Q) := by
                  simp [β, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
        -- Rewrite back from `abs` to `‖·‖`.
        have hEq :
            (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
                ‖(Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                      (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r)‖ ^ p.toReal) =
              (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
                Real.exp (β * quadraticFormQ (v_t t f (fun i => (xy i).1))
                  (v_t t f (fun i => (xy i).2)) ρ)) := by
          simpa [Real.norm_eq_abs] using hEq_abs
        -- Prove integrability in the simp-normal form (`abs`), then rewrite back to `‖·‖`.
        have hIntAbs :
            Integrable
              (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
                |(Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                      (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r)| ^ p.toReal)
              (μbiv (Nat.succ n) ρ) := by
          simpa [hEq_abs, β] using hExp_int
        simpa [Real.norm_eq_abs] using hIntAbs

      have hMem :
          MemLp
            (fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
              (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                    (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r))
            p (μbiv (Nat.succ n) ρ) :=
        (MeasureTheory.integrable_norm_rpow_iff
            (μ := μbiv (Nat.succ n) ρ)
            (f := fun xy : Fin (Nat.succ n) → ℝ × ℝ =>
              (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
                    (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r)))
          hAesm hp_ne0 hp_neTop |>.1 hIntPow

      simpa [p, μbiv] using hMem

end

end

end Gaussian.RobustBorell
