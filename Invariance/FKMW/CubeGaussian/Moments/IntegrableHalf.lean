import Invariance.FKMW.CubeGaussian.Telescoped
import Gaussian.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
open Finset

/-!
# Integrability on the replacement space at `p = 1/2`

Integrability lemmas on the hybrid space at `p = 1/2`, used by the stage recursion for fourth
moments in `Invariance.FKMW.PolySplit.Fourth.BoundHalfSupport`.

That recursion uses `integral_add` and independence factorization lemmas that require `Integrable`
hypotheses for various polynomial expressions. These cannot be derived from bounds on Bochner
integrals (the Bochner integral of a non-integrable function is `0`), so they are proved directly.

This file provides `Integrable` hypotheses for:
* coordinate `replaceOn` powers at `p = 1/2`,
* monomials built from `replaceOn`,
* fourth powers of multilinear polynomial evaluations (via a crude domination bound).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Gaussian Boolean

variable {n : ℕ}

/-- The density `p = 1/2`, written `2⁻¹`. -/
abbrev half : ℝ := (2⁻¹ : ℝ)

lemma integrable_abs_pow_gaussianReal_nat (m : ℕ) :
    Integrable (fun z : ℝ => |z| ^ m) (ProbabilityTheory.gaussianReal 0 1) := by
  -- Use the general `rpow` integrability lemma and rewrite `Nat.pow` as `rpow`.
  have h :
      Integrable (fun z : ℝ => |z| ^ (m : ℝ)) (ProbabilityTheory.gaussianReal 0 1) :=
    integrable_abs_rpow_gaussianReal (m := (m : ℝ)) (by positivity)
  simpa [Real.rpow_natCast] using h

lemma integrable_abs_pow_snd_on_μCoord_half (m : ℕ) :
    Integrable (fun c : Coord => |c.2| ^ m) (μCoord half) := by
  classical
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool half) := by
    simpa [half] using (CubeMeasure.bernoulliBool_isProbabilityMeasure (p := (1 / 2 : ℝ))
      (by norm_num) (by norm_num))
  have : IsFiniteMeasure (CubeMeasure.bernoulliBool half) := by infer_instance
  -- Lift integrability on the Gaussian factor to the product measure.
  have hGauss : Integrable (fun z : ℝ => |z| ^ m) (ProbabilityTheory.gaussianReal 0 1) :=
    integrable_abs_pow_gaussianReal_nat (m := m)
  simpa [μCoord, half] using (Integrable.comp_snd (μ := (CubeMeasure.bernoulliBool half)) hGauss)

lemma integrable_abs_pow_stdBool_half_on_bernoulli (m : ℕ) :
    Integrable (fun b : Bool => |stdBool half b| ^ m) (CubeMeasure.bernoulliBool half) := by
  classical
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool half) := by
    simpa [half] using (CubeMeasure.bernoulliBool_isProbabilityMeasure (p := (1 / 2 : ℝ))
      (by norm_num) (by norm_num))
  have : IsFiniteMeasure (CubeMeasure.bernoulliBool half) := by infer_instance
  -- Any function on a finite type is integrable under a finite measure.
  let sf : MeasureTheory.SimpleFunc Bool ℝ :=
    MeasureTheory.SimpleFunc.ofFinite (fun b : Bool => |stdBool half b| ^ m)
  have : Integrable (sf : Bool → ℝ) (CubeMeasure.bernoulliBool half) :=
    MeasureTheory.SimpleFunc.integrable_of_isFiniteMeasure (μ := CubeMeasure.bernoulliBool half) sf
  simp

lemma integrable_abs_pow_stdBool_half_on_μCoord (m : ℕ) :
    Integrable (fun c : Coord => |stdBool half c.1| ^ m) (μCoord half) := by
  classical
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
  have : IsFiniteMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
  have hBool : Integrable (fun b : Bool => |stdBool half b| ^ m) (CubeMeasure.bernoulliBool half) :=
    integrable_abs_pow_stdBool_half_on_bernoulli (m := m)
  simpa [μCoord] using (Integrable.comp_fst (ν := ProbabilityTheory.gaussianReal 0 1) hBool)

lemma integrable_abs_pow_replaceOn_coord_half (s : Finset (Fin n)) (k : Fin n) (m : ℕ) :
    Integrable
      (fun ω : Ω n =>
        |LindebergTelescope.replaceOn (n := n) (X n half) (Y n) s k ω| ^ m)
      (μ (n := n) half) := by
  classical
  have : IsProbabilityMeasure (μ (n := n) half) :=
    μ_isProbabilityMeasure (n := n) (p := half) (by norm_num) (by norm_num)
  have : IsFiniteMeasure (μ (n := n) half) := by infer_instance
  have : IsProbabilityMeasure (μCoord half) :=
    μCoord_isProbabilityMeasure (p := half) (by norm_num) (by norm_num)
  have : IsFiniteMeasure (μCoord half) := by
    infer_instance
  have : ∀ i : Fin n, IsFiniteMeasure ((fun _ : Fin n => μCoord half) i) := fun _ => by
    dsimp; infer_instance
  by_cases hk : k ∈ s
  ·
    -- Gaussian coordinate: `replaceOn` is the second coordinate.
    have hIntCoord : Integrable (fun c : Coord => |c.2| ^ m) (μCoord half) :=
      integrable_abs_pow_snd_on_μCoord_half (m := m)
    have hIntEval :
        Integrable (fun ω : Ω n => (fun c : Coord => |c.2| ^ m) (ω k)) (μ (n := n) half) := by
      simpa [μ] using
        (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => μCoord half) (i := k)
          (f := fun c : Coord => |c.2| ^ m) hIntCoord)
    simpa [LindebergTelescope.replaceOn, hk, Y, half] using hIntEval
  ·
    -- StdBool coordinate: depends only on the Bool component, integrable on `μCoord half`,
    -- and hence integrable on `Ω n` via `integrable_comp_eval`.
    have hIntCoord : Integrable (fun c : Coord => |stdBool half c.1| ^ m) (μCoord half) :=
      integrable_abs_pow_stdBool_half_on_μCoord (m := m)
    have hIntEval :
        Integrable (fun ω : Ω n => (fun c : Coord => |stdBool half c.1| ^ m) (ω k))
          (μ (n := n) half) := by
      simpa [μ] using
        (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => μCoord half) (i := k)
          (f := fun c : Coord => |stdBool half c.1| ^ m) hIntCoord)
    simpa [LindebergTelescope.replaceOn, hk, X] using hIntEval

lemma integrable_monomial_abs_pow_replaceOn_coord_half
    (s : Finset (Fin n)) (S : Finset (Fin n)) (m : ℕ) :
    Integrable
      (fun ω : Ω n =>
        (∏ i ∈ S, |LindebergTelescope.replaceOn (n := n) (X n half) (Y n) s i ω|) ^ m)
      (μ (n := n) half) := by
  classical
  have : IsProbabilityMeasure (μ (n := n) half) :=
    μ_isProbabilityMeasure (n := n) (p := half) (by norm_num) (by norm_num)
  have : IsProbabilityMeasure (μCoord half) :=
    μCoord_isProbabilityMeasure (p := half) (by norm_num) (by norm_num)
  have : IsFiniteMeasure (μCoord half) := by infer_instance
  have : ∀ i : Fin n, SigmaFinite (μCoord half) := fun _ => by infer_instance

  -- Coordinate-level version of `replaceOn`.
  let r : Fin n → Coord → ℝ :=
    fun i c => if i ∈ s then c.2 else stdBool half c.1
  have hr :
      ∀ i (ω : Ω n),
        r i (ω i) = LindebergTelescope.replaceOn (n := n) (X n half) (Y n) s i ω := by
    intro i ω
    by_cases hi : i ∈ s
    · simp [r, LindebergTelescope.replaceOn, hi, Y]
    · simp [r, LindebergTelescope.replaceOn, hi, X]

  -- Integrability on a single coordinate of `if i ∈ S then |r i c|^m else 1`.
  have hIntCoord :
      ∀ i : Fin n,
        Integrable (fun c : Coord => if i ∈ S then |r i c| ^ m else (1 : ℝ)) (μCoord half) := by
    intro i
    by_cases hiS : i ∈ S
    · by_cases hi : i ∈ s
      ·
        have hGauss : Integrable (fun c : Coord => |c.2| ^ m) (μCoord half) := by
          simpa using (integrable_abs_pow_snd_on_μCoord_half (m := m))
        simpa [hiS, r, hi] using hGauss
      ·
        have hBool : Integrable (fun c : Coord => |stdBool half c.1| ^ m) (μCoord half) :=
          integrable_abs_pow_stdBool_half_on_μCoord (m := m)
        simpa [hiS, r, hi] using hBool
    ·
      simp [hiS]

  -- Product of the coordinate factors is integrable on `Ω n` under `μ`.
  have hProd :
      Integrable
        (fun ω : Ω n =>
          ∏ i : Fin n, (if i ∈ S then |r i (ω i)| ^ m else (1 : ℝ)))
        (μ (n := n) half) := by
    have hBase :
        Integrable
          (fun ω : Ω n =>
            ∏ i : Fin n, (fun c : Coord => if i ∈ S then |r i c| ^ m else (1 : ℝ)) (ω i))
          (Measure.pi (fun _ : Fin n => μCoord half)) :=
      MeasureTheory.Integrable.fintype_prod (ι := Fin n) (μ := fun _ : Fin n => μCoord half)
        (f := fun i c => if i ∈ S then |r i c| ^ m else (1 : ℝ)) hIntCoord
    simpa [CubeGaussian.μ, half] using hBase

  -- Collapse the `Fintype` product to a `Finset` product over `S`.
  have hProdS :
      Integrable (fun ω : Ω n => ∏ i ∈ S, |r i (ω i)| ^ m) (μ (n := n) half) := by
    have hEq : (fun ω : Ω n =>
        ∏ i : Fin n, (if i ∈ S then |r i (ω i)| ^ m else (1 : ℝ)))
        =
        fun ω : Ω n => ∏ i ∈ S, |r i (ω i)| ^ m := by
      funext ω
      simp
    simpa [hEq] using hProd
  -- Rewrite `r i (ω i)` back to `replaceOn`.
  have hEqMon :
      (fun ω : Ω n =>
          (∏ i ∈ S, |LindebergTelescope.replaceOn (n := n) (X n half) (Y n) s i ω|) ^ m)
        =
      (fun ω : Ω n => ∏ i ∈ S, |r i (ω i)| ^ m) := by
    funext ω
    simp [Finset.prod_pow, hr]
  simpa [hEqMon] using hProdS

lemma integrable_monomial_abs_pow_four_replaceOn_coord_half
    (s : Finset (Fin n)) (S : Finset (Fin n)) :
    Integrable
      (fun ω : Ω n =>
        (∏ i ∈ S, |LindebergTelescope.replaceOn (n := n) (X n half) (Y n) s i ω|) ^ (4 : ℕ))
      (μ (n := n) half) := by
  simpa using (integrable_monomial_abs_pow_replaceOn_coord_half (n := n) (s := s) (S := S) (m := 4))

/-- At `p = 1/2`, the fourth power of a multilinear polynomial evaluated at any hybrid assignment
`replaceOn s` is integrable. By the triangle and power-mean inequalities it is dominated by
`N³ ∑_S (|c_S| ∏_{i ∈ S} |Z_i|)^4`, with `N = 2^n` the number of subsets `S`, and each
term is integrable. -/
lemma integrable_eval_replaceOn_pow_four_half (s : Finset (Fin n)) (q : MultilinearPoly n) :
    Integrable
      (fun ω : Ω n =>
        (q.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n half) (Y n) s i ω)) ^ (4 : ℕ))
      (μ (n := n) half) := by
  classical
  have : IsProbabilityMeasure (μ (n := n) half) :=
    μ_isProbabilityMeasure (n := n) (p := half) (by norm_num) (by norm_num)
  have : IsFiniteMeasure (μ (n := n) half) := by infer_instance

  let Z : Fin n → Ω n → ℝ :=
    fun i ω => LindebergTelescope.replaceOn (n := n) (X n half) (Y n) s i ω
  let termAbs : Finset (Fin n) → Ω n → ℝ :=
    fun S ω => |q.coeff S| * |∏ i ∈ S, Z i ω|
  let major : Ω n → ℝ :=
    fun ω => ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))), termAbs S ω

  have hZ_meas : ∀ i : Fin n, Measurable (Z i) := by
    intro i
    by_cases hi : i ∈ s
    ·
      have : Measurable fun ω : Ω n => (ω i).2 :=
        measurable_snd.comp (measurable_pi_apply i)
      simpa [Z, LindebergTelescope.replaceOn, hi, Y, half] using this
    ·
      have hstd : Measurable (stdBool half) := by
        classical
        exact measurable_of_finite (stdBool half)
      have hfst : Measurable fun ω : Ω n => (ω i).1 :=
        measurable_fst.comp (measurable_pi_apply i)
      simpa [Function.comp_def, Z, LindebergTelescope.replaceOn, hi, X, half] using (hstd.comp hfst)

  have h_meas_eval :
      Measurable (fun ω : Ω n => q.eval (fun i => Z i ω)) := by
    unfold MultilinearPoly.eval
    have hsummand :
        ∀ S : Finset (Fin n),
          Measurable (fun ω : Ω n => q.coeff S * ∏ i ∈ S, Z i ω) := by
      intro S
      have hprod : Measurable (fun ω : Ω n => ∏ i ∈ S, Z i ω) := by
        classical
        -- Avoid `Finset.measurable_prod` since it can get stuck on `MeasurableMul₂` metavariables.
        induction S using Finset.induction_on with
        | empty =>
            simp
        | @insert a S haS hIH =>
            have ha : Measurable (fun ω : Ω n => Z a ω) := hZ_meas a
            have hrest : Measurable (fun ω : Ω n => ∏ i ∈ S, Z i ω) := hIH
            have hmul :
                Measurable (fun ω : Ω n => (Z a ω) * (∏ i ∈ S, Z i ω)) :=
              ha.mul hrest
            simpa [Finset.prod_insert, haS, mul_assoc] using hmul
      simpa [Pi.mul_def] using (measurable_const.mul hprod)
    change Measurable
      (fun ω : Ω n =>
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))),
          q.coeff S * ∏ i ∈ S, Z i ω)
    exact
      (Finset.measurable_sum (s := (Finset.univ : Finset (Finset (Fin n))))
        (f := fun S : Finset (Fin n) => fun ω : Ω n => q.coeff S * ∏ i ∈ S, Z i ω)
        (by
          intro S hS
          simpa using hsummand S))

  have h_eval_le : ∀ ω : Ω n, |q.eval (fun i => Z i ω)| ≤ major ω := by
    intro ω
    have h1 :
        |q.eval (fun i => Z i ω)|
          ≤
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))),
          |q.coeff S * ∏ i ∈ S, Z i ω| := by
      -- Triangle inequality on the finite sum defining `eval`.
      unfold MultilinearPoly.eval
      simpa using
        (Finset.abs_sum_le_sum_abs
          (ι := Finset (Fin n))
          (f := fun S : Finset (Fin n) => q.coeff S * ∏ i ∈ S, Z i ω)
          (s := (Finset.univ : Finset (Finset (Fin n)))))
    have h2 :
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))),
            |q.coeff S * ∏ i ∈ S, Z i ω|)
          =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))), termAbs S ω := by
      refine Finset.sum_congr rfl ?_
      intro S _
      simp [termAbs, abs_mul]
    simpa [major, h2] using h1

  have h_major_pow : ∀ ω : Ω n,
      major ω ^ (4 : ℕ)
        ≤
      (Fintype.card (Finset (Fin n)) : ℝ) ^ (3 : ℕ) *
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))), (termAbs S ω) ^ (4 : ℕ) := by
    intro ω
    have hnonneg : ∀ S : Finset (Fin n), 0 ≤ termAbs S ω := by
      intro S
      have hcoeff : 0 ≤ |q.coeff S| := abs_nonneg _
      have hprod : 0 ≤ |∏ i ∈ S, Z i ω| := abs_nonneg _
      exact mul_nonneg hcoeff hprod
    have hpow :=
      (pow_sum_le_card_mul_sum_pow
        (s := (Finset.univ : Finset (Finset (Fin n))))
        (f := fun S : Finset (Fin n) => termAbs S ω)
        (hf := by
          intro S hS
          simpa using hnonneg S)
        3)
    simpa [major, pow_succ, pow_two, mul_assoc, mul_left_comm, mul_comm] using hpow

  have hTermInt :
      ∀ S : Finset (Fin n),
        Integrable (fun ω : Ω n => (termAbs S ω) ^ (4 : ℕ)) (μ (n := n) half) := by
    intro S
    have hEq :
        (fun ω : Ω n => (termAbs S ω) ^ (4 : ℕ))
          =
        fun ω : Ω n =>
          (|q.coeff S|) ^ (4 : ℕ) * |∏ i ∈ S, Z i ω| ^ (4 : ℕ) := by
      funext ω
      simp [termAbs, mul_pow]
    -- Reduce `|∏ Z|^4` to the monomial lemma `(∏ |Z|)^4`.
    have hMon :
        Integrable (fun ω : Ω n => |∏ i ∈ S, Z i ω| ^ (4 : ℕ)) (μ (n := n) half) := by
      have hMon' :
          Integrable (fun ω : Ω n => (∏ i ∈ S, |Z i ω|) ^ (4 : ℕ)) (μ (n := n) half) := by
        simpa [Z] using
          (integrable_monomial_abs_pow_four_replaceOn_coord_half (n := n) (s := s) (S := S))
      have hEqMon : (fun ω : Ω n => |∏ i ∈ S, Z i ω| ^ (4 : ℕ))
          = fun ω : Ω n => (∏ i ∈ S, |Z i ω|) ^ (4 : ℕ) := by
        funext ω
        simp [Finset.abs_prod]
      simpa [hEqMon] using hMon'
    simpa [hEq, mul_assoc] using (hMon.const_mul ((|q.coeff S|) ^ (4 : ℕ)))

  have hSumInt :
      Integrable
        (fun ω : Ω n => ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))), (termAbs S ω) ^ (4 : ℕ))
        (μ (n := n) half) := by
    simpa using
      (integrable_finsetSum
        (s := (Finset.univ : Finset (Finset (Fin n))))
        (f := fun S : Finset (Fin n) => fun ω : Ω n => (termAbs S ω) ^ (4 : ℕ))
        (by
          intro S hS
          simpa using hTermInt S))

  have hDomInt :
      Integrable
        (fun ω : Ω n =>
          (Fintype.card (Finset (Fin n)) : ℝ) ^ (3 : ℕ) *
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))), (termAbs S ω) ^ (4 : ℕ))
        (μ (n := n) half) := by
    simpa using (hSumInt.const_mul ((Fintype.card (Finset (Fin n)) : ℝ) ^ (3 : ℕ)))

  have h_meas :
      AEStronglyMeasurable
        (fun ω : Ω n => (q.eval (fun i => Z i ω)) ^ (4 : ℕ))
        (μ (n := n) half) :=
    (h_meas_eval.pow_const 4).aestronglyMeasurable

  have h_bound :
      ∀ ω : Ω n,
        ‖(q.eval (fun i => Z i ω)) ^ (4 : ℕ)‖
          ≤
        (Fintype.card (Finset (Fin n)) : ℝ) ^ (3 : ℕ) *
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))), (termAbs S ω) ^ (4 : ℕ) := by
    intro ω
    have h1 : |q.eval (fun i => Z i ω)| ^ (4 : ℕ) ≤ (major ω) ^ (4 : ℕ) := by
      have := pow_le_pow_left₀ (abs_nonneg (q.eval (fun i => Z i ω))) (h_eval_le ω) (4 : ℕ)
      simpa using this
    have h2 : (major ω) ^ (4 : ℕ)
        ≤ (Fintype.card (Finset (Fin n)) : ℝ) ^ (3 : ℕ) *
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))), (termAbs S ω) ^ (4 : ℕ) := h_major_pow ω
    have hle : |q.eval (fun i => Z i ω)| ^ (4 : ℕ)
        ≤ (Fintype.card (Finset (Fin n)) : ℝ) ^ (3 : ℕ) *
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))), (termAbs S ω) ^ (4 : ℕ) := le_trans h1 h2
    simpa [Real.norm_eq_abs, abs_pow] using hle

  refine Integrable.mono' hDomInt h_meas ?_
  filter_upwards with ω
  simpa using (h_bound ω)
end CubeGaussian

end

end Invariance.FKMW
