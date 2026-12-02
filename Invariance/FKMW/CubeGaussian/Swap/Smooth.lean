import Invariance.FKMW.CubeGaussian.Swap.Basic
import Invariance.FKMW.CubeGaussian.Moments.ReplaceOn
import Invariance.FKMW.CubeGaussian.IntegrabilityCore
open Finset

/-!
# The single-swap bound on the common cube/Gaussian product space

This file specializes the Lindeberg single-swap bound `Lindeberg.singleSwap_bound_poly` to the
hybrids of the cube-to-Gaussian invariance principle: in `replaceOn (X n p0) (Y n) s` the
coordinates in `s` are Gaussian and the others are standardized Bernoulli, and passing to
`insert k s` swaps coordinate `k ∉ s` to Gaussian.

* `singleSwap_bound_poly_replaceOn`: the bound, with the moment and integrability conditions as
  hypotheses; the independence of the swapped coordinate from `(polySplitA, polySplitB)` comes from
  `indep_replaceOn_coord_polySplits` and `indep_gaussCoord_polySplits`.
* `singleSwap_bound_poly_replaceOn_moments`: for `0 < p0 < 1` and `ψ`, `ψ'`, `ψ''` bounded,
  the same bound with all those hypotheses proved.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean

variable {n : ℕ}

/-- The Lindeberg single-swap bound for the hybrids: for `k ∉ s`, a `C³` function `ψ` with
`|ψ'''| ≤ M`, mean-zero unit-variance swapped coordinates and the listed integrability
conditions, replacing coordinate `k` of `Z_s = replaceOn (X n p0) (Y n) s` by the Gaussian changes
`E[ψ(poly(Z_s))]` by at most
`(M/6) · E[|polySplitB poly k (Z_s)|³ · (|Z_s(k)|³ + |Z_{insert k s}(k)|³)]`. -/
theorem singleSwap_bound_poly_replaceOn
    (p0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (poly : MultilinearPoly n) (k : Fin n) (s : Finset (Fin n)) (hk : k ∉ s)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    -- Moment hypotheses for the swapped coordinate:
    (hx1 : ∫ ω, (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ∂(μΩ (n := n) p0) = 0)
    (hy1 : ∫ ω, (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ∂(μΩ (n := n) p0) = 0)
    (hx2 : ∫ ω, (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2 ∂(μΩ (n := n) p0) = 1)
    (hy2 : ∫ ω, (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ 2 ∂(μΩ (n := n) p0) = 1)
    -- Integrability hypotheses required by `singleSwap_bound_poly`:
    (h_int_x :
      Integrable (fun ω => ψ (poly.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
        (μΩ (n := n) p0))
    (h_int_y :
      Integrable (fun ω => ψ (poly.eval (fun i =>
        (fun j => if j = k then LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
          else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i)))
        (μΩ (n := n) p0))
    (h_int_rhs :
      Integrable (fun ω =>
        (|Lindeberg.polySplitB poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ 3) *
          ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ 3) +
            (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ 3)))
        (μΩ (n := n) p0))
    (h_int_ψA :
      Integrable (fun ω =>
        ψ (Lindeberg.polySplitA poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
        (μΩ (n := n) p0))
    (h_int_linX :
      Integrable (fun ω =>
        deriv ψ (Lindeberg.polySplitA poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
          (Lindeberg.polySplitB poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω))
        (μΩ (n := n) p0))
    (h_int_linY :
      Integrable (fun ω =>
        deriv ψ (Lindeberg.polySplitA poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
          (Lindeberg.polySplitB poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω))
        (μΩ (n := n) p0))
    (h_int_quadX :
      Integrable (fun ω =>
        iteratedDeriv 2 ψ (Lindeberg.polySplitA poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
          (Lindeberg.polySplitB poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2) / 2)
        (μΩ (n := n) p0))
    (h_int_quadY :
      Integrable (fun ω =>
        iteratedDeriv 2 ψ (Lindeberg.polySplitA poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
          (Lindeberg.polySplitB poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ 2) / 2)
        (μΩ (n := n) p0)) :
    |∫ ω, ψ (poly.eval (fun i =>
          (fun j => if j = k then LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
            else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i))
        ∂(μΩ (n := n) p0)
      - ∫ ω, ψ (poly.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
        ∂(μΩ (n := n) p0)|
      ≤ M / 6 *
          ∫ ω,
            (|Lindeberg.polySplitB poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ 3) *
              ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ 3) +
                (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ 3))
            ∂(μΩ (n := n) p0) := by
  classical
  -- Probability measure on the common space.
  have : IsProbabilityMeasure (μΩ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0 hp1
  -- Off `k`, the hybrids for `s` and `insert k s` agree.
  have hxy : ∀ i, i ≠ k →
      (fun j ω => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i =
        (fun j ω => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω) i := by
    intro i hik
    funext ω
    -- Since `k ∉ s`, membership in `insert k s` agrees with membership in `s` away from `k`.
    have : (i ∈ insert k s) = (i ∈ s) := by
      by_cases his : i ∈ s
      · simp [his]
      · simp [his, hik]
    simp [LindebergTelescope.replaceOn, this]
  -- Independence: for the Bernoulli coordinate.
  have h_indep_x :
      IndepFun
        (fun ω : Ω n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω)
        (fun ω : Ω n =>
          (Lindeberg.polySplitA poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
           Lindeberg.polySplitB poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
        (μΩ (n := n) p0) :=
    indep_replaceOn_coord_polySplits (n := n) (p0 := p0) hp0 hp1 (p := poly) (k := k) (s := s) hk
  -- Independence: for the Gaussian coordinate (the new value at `k`).
  have h_indep_y :
      IndepFun
        (fun ω : Ω n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω)
        (fun ω : Ω n =>
          (Lindeberg.polySplitA poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
           Lindeberg.polySplitB poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
        (μΩ (n := n) p0) := by
    -- Since `k ∉ s`, `replaceOn (insert k s)` at `k` is just the Gaussian coordinate `(ω k).2`.
    have hk_mem : k ∈ insert k s := by simp
    have hy_eq :
        (fun ω : Ω n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) =
          fun ω : Ω n => (ω k).2 := by
      funext ω
      simp [LindebergTelescope.replaceOn, hk_mem, Y]
    -- Use the Gaussian-coordinate independence lemma.
    simpa [hy_eq] using
      (indep_gaussCoord_polySplits (n := n) (p0 := p0) hp0 hp1 (p := poly) (k := k) (s := s))
  -- Measurability of the coordinates.
  have hx_meas :
      ∀ i : Fin n,
        AEStronglyMeasurable (fun ω : Ω n =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) (μΩ (n := n) p0) := by
    intro i
    by_cases hi : i ∈ s
    · have hm : Measurable (fun ω : Ω n => (ω i).2) := measurable_snd.comp (measurable_pi_apply i)
      simpa [LindebergTelescope.replaceOn, hi, Y] using hm.aestronglyMeasurable
    · have hstd : Measurable (stdBool p0) := by
        classical
        exact measurable_of_finite (stdBool p0)
      have hm : Measurable (fun ω : Ω n => stdBool p0 (ω i).1) :=
        hstd.comp (measurable_fst.comp (measurable_pi_apply i))
      simpa [LindebergTelescope.replaceOn, hi, X] using hm.aestronglyMeasurable
  have hy_meas :
      AEStronglyMeasurable
        (fun ω : Ω n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω)
        (μΩ (n := n) p0) := by
    have hk_mem : k ∈ insert k s := by simp
    have hm : Measurable (fun ω : Ω n => (ω k).2) := measurable_snd.comp (measurable_pi_apply k)
    simpa [LindebergTelescope.replaceOn, hk_mem, Y] using hm.aestronglyMeasurable
  -- Apply the main single-swap lemma.
  have hswap :=
    (Lindeberg.singleSwap_bound_poly (μ := μΩ (n := n) p0) (p := poly) (k := k)
      (x := fun i ω => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
      (y := fun i ω => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) i ω)
      ( _hxy := by
        intro i hik
        simpa using hxy i hik)
      (h_indep_x := h_indep_x) (h_indep_y := h_indep_y)
      (hx_meas := fun i => hx_meas i) (hy_meas := hy_meas)
      (hx1 := hx1) (hy1 := hy1) (hx2 := hx2) (hy2 := hy2)
      (ψ := ψ) (hψ := hψ) (M := M) (hM := hM)
      (h_int_x := h_int_x) (h_int_y := h_int_y) (h_int_rhs := h_int_rhs)
      (h_int_ψA := h_int_ψA) (h_int_linX := h_int_linX) (h_int_linY := h_int_linY)
      (h_int_quadX := h_int_quadX) (h_int_quadY := h_int_quadY))
  simpa using hswap

/-! ### The single-swap bound with moments and integrability proved -/

/-- The single-swap bound of `singleSwap_bound_poly_replaceOn` for `0 < p0 < 1` and a `C³`
function `ψ` with `|ψ'''| ≤ M` and `ψ`, `ψ'`, `ψ''` bounded; the moment and integrability
hypotheses are proved. -/
theorem singleSwap_bound_poly_replaceOn_moments
    (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (poly : MultilinearPoly n) (k : Fin n) (s : Finset (Fin n)) (hk : k ∉ s)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (A0 A1 A2 : ℝ)
    (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ A0)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2) :
    ‖(∫ ω, ψ (poly.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
        ∂(μΩ (n := n) p0)) -
      ∫ ω, ψ (poly.eval (fun i =>
        (fun j => if j = k then LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
          else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i)) ∂(μΩ (n := n) p0)‖ ≤
      (M / 6) *
        ∫ ω,
            (|Lindeberg.polySplitB poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ 3) *
              ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ 3) +
                (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ 3))
            ∂(μΩ (n := n) p0) := by
  classical
  -- Derive the integrability hypotheses from the bounds on `ψ`, `ψ'` and `ψ''`.
  have hψ_meas : Measurable ψ := hψ.continuous.measurable
  have hderiv_meas : Measurable (deriv ψ) := by
    have hcont : Continuous (deriv ψ) := hψ.continuous_deriv (by norm_num)
    exact hcont.measurable
  have hderiv2_meas : Measurable (iteratedDeriv 2 ψ) := by
    have hcont : Continuous (iteratedDeriv 2 ψ) :=
      hψ.continuous_iteratedDeriv 2 (by norm_num)
    exact hcont.measurable
  have h_int_x :
      Integrable (fun ω =>
        ψ (poly.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_psi_poly_eval_replaceOn_of_forall_abs_le (n := n) (poly := poly)
        (p0 := p0) hp0 hp1 (ψ := ψ) (hψ_meas := hψ_meas) (A0 := A0) (hψ_bdd := hψ_bdd) (s := s))
  have h_int_y :
      Integrable (fun ω =>
        ψ (poly.eval (fun i =>
          (fun j =>
            if j = k then LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
            else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i)))
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_psi_poly_eval_replaceOn_singleSwap_of_forall_abs_le (n := n) (poly := poly)
        (p0 := p0) hp0 hp1 (ψ := ψ) (hψ_meas := hψ_meas) (A0 := A0) (hψ_bdd := hψ_bdd) (s := s) (k := k))
  have h_int_rhs :
      Integrable (fun ω =>
        (|Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ 3) *
          ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ 3) +
            (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ 3)))
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_polySplitB_pow_three_mul_abs_coord_add_replaceOn (n := n) (poly := poly)
        (p0 := p0) hp0 hp1 (k := k) (s := s))
  have h_int_ψA :
      Integrable (fun ω =>
        ψ (Lindeberg.polySplitA poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_psi_polySplitA_replaceOn_of_forall_abs_le (n := n) (poly := poly)
        (p0 := p0) hp0 hp1 (ψ := ψ) (hψ_meas := hψ_meas) (A0 := A0) (hψ_bdd := hψ_bdd) (s := s) (k := k))
  have h_int_linX :
      Integrable (fun ω =>
        deriv ψ (Lindeberg.polySplitA poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
          (Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω))
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_linTerm_replaceOn_of_forall_abs_le_deriv (n := n) (poly := poly)
        (p0 := p0) hp0 hp1 (ψ := ψ) (hderiv_meas := hderiv_meas) (A1 := A1) (hderiv_bdd := hderiv_bdd)
        (sB := s) (sX := s) (k := k))
  have h_int_linY :
      Integrable (fun ω =>
        deriv ψ (Lindeberg.polySplitA poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
          (Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω))
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_linTerm_replaceOn_of_forall_abs_le_deriv (n := n) (poly := poly)
        (p0 := p0) hp0 hp1 (ψ := ψ) (hderiv_meas := hderiv_meas) (A1 := A1) (hderiv_bdd := hderiv_bdd)
        (sB := s) (sX := insert k s) (k := k))
  have h_int_quadX :
      Integrable (fun ω =>
        iteratedDeriv 2 ψ (Lindeberg.polySplitA poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
          (Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2) / 2)
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_quadTerm_replaceOn_of_forall_abs_le_iteratedDeriv2 (n := n) (poly := poly)
        (p0 := p0) hp0 hp1 (ψ := ψ) (hderiv2_meas := hderiv2_meas) (A2 := A2) (hderiv2_bdd := hderiv2_bdd)
        (sB := s) (sX := s) (k := k))
  have h_int_quadY :
      Integrable (fun ω =>
        iteratedDeriv 2 ψ (Lindeberg.polySplitA poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
          (Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ 2) / 2)
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_quadTerm_replaceOn_of_forall_abs_le_iteratedDeriv2 (n := n) (poly := poly)
        (p0 := p0) hp0 hp1 (ψ := ψ) (hderiv2_meas := hderiv2_meas) (A2 := A2) (hderiv2_bdd := hderiv2_bdd)
        (sB := s) (sX := insert k s) (k := k))
  have hx1 :=
    integral_replaceOn_eq_zero_of_not_mem (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k) hk
  have hy1 := integral_replaceOn_insert_eq_zero (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k)
  have hx2 :=
    integral_replaceOn_sq_eq_one_of_not_mem (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k) hk
  have hy2 := integral_replaceOn_insert_sq_eq_one (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k)
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    (singleSwap_bound_poly_replaceOn (n := n) (p0 := p0) (hp0 := hp0.le) (hp1 := hp1.le) (poly := poly)
      (k := k) (s := s) (hk := hk) (hψ := hψ) (M := M) (hM := hM) (hx1 := hx1) (hy1 := hy1) (hx2 := hx2)
      (hy2 := hy2) (h_int_x := h_int_x) (h_int_y := h_int_y) (h_int_rhs := h_int_rhs) (h_int_ψA := h_int_ψA)
      (h_int_linX := h_int_linX) (h_int_linY := h_int_linY) (h_int_quadX := h_int_quadX)
      (h_int_quadY := h_int_quadY))

end CubeGaussian

end
