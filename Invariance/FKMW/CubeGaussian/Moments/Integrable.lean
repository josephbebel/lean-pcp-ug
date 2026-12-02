import Invariance.FKMW.CubeGaussian.Telescoped
import Gaussian.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
open Finset

/-!
# Integrability on the cube/Gaussian product space for general `p`

For `0 < p0 < 1`, the following are integrable under `CubeGaussian.μ n p0`: every power
`|Z_s(i)|^m` of a coordinate of the hybrid `Z_s = replaceOn (X n p0) (Y n) s`, every power of a
monomial `∏ i ∈ S, |Z_s(i)|`, and the fourth power of every multilinear polynomial evaluated at
`Z_s`. This is the general-`p` counterpart of `Invariance.FKMW.CubeGaussian.Moments.IntegrableHalf`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Gaussian Boolean

variable {n : ℕ}

lemma integrable_abs_pow_gaussianReal_nat (m : ℕ) :
    Integrable (fun z : ℝ => |z| ^ m) (ProbabilityTheory.gaussianReal 0 1) := by
  -- Use the general `rpow` integrability lemma and rewrite `Nat.pow` as `rpow`.
  have h :
      Integrable (fun z : ℝ => |z| ^ (m : ℝ)) (ProbabilityTheory.gaussianReal 0 1) :=
    integrable_abs_rpow_gaussianReal (m := (m : ℝ)) (by positivity)
  simpa [Real.rpow_natCast] using h

lemma integrable_abs_pow_snd_on_μCoord (p0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (m : ℕ) :
    Integrable (fun c : Coord => |c.2| ^ m) (μCoord p0) := by
  classical
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) hp0 hp1
  have : IsFiniteMeasure (CubeMeasure.bernoulliBool p0) := by infer_instance
  -- Lift integrability on the Gaussian factor to the product measure.
  have hGauss : Integrable (fun z : ℝ => |z| ^ m) (ProbabilityTheory.gaussianReal 0 1) :=
    integrable_abs_pow_gaussianReal_nat (m := m)
  simpa [μCoord] using (Integrable.comp_snd (μ := (CubeMeasure.bernoulliBool p0)) hGauss)

lemma integrable_abs_pow_stdBool_on_bernoulli (p0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (m : ℕ) :
    Integrable (fun b : Bool => |stdBool p0 b| ^ m) (CubeMeasure.bernoulliBool p0) := by
  classical
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) hp0 hp1
  have : IsFiniteMeasure (CubeMeasure.bernoulliBool p0) := by infer_instance
  -- Any function on a finite type is integrable under a finite measure.
  simp

lemma integrable_abs_pow_stdBool_on_μCoord (p0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (m : ℕ) :
    Integrable (fun c : Coord => |stdBool p0 c.1| ^ m) (μCoord p0) := by
  classical
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
  have : IsFiniteMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
  have hBool :
      Integrable (fun b : Bool => |stdBool p0 b| ^ m) (CubeMeasure.bernoulliBool p0) :=
    integrable_abs_pow_stdBool_on_bernoulli (p0 := p0) hp0 hp1 m
  simpa [μCoord] using (Integrable.comp_fst (ν := ProbabilityTheory.gaussianReal 0 1) hBool)

lemma measurable_replaceOn (p0 : ℝ) (s : Finset (Fin n)) (i : Fin n) :
    Measurable (fun ω : Ω n =>
      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) := by
  classical
  -- `replaceOn` is `if i ∈ s then` Gaussian coordinate `snd` else `stdBool` of the `fst`.
  by_cases hi : i ∈ s
  ·
    have : (fun ω : Ω n =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) =
        fun ω : Ω n => (ω i).2 := by
      funext ω
      simp [LindebergTelescope.replaceOn, hi, Y]
    -- Coordinate projection is measurable.
    have h : Measurable (fun ω : Ω n => (ω i).2) :=
      measurable_snd.comp (measurable_pi_apply i)
    simpa [this] using h
  ·
    have : (fun ω : Ω n =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) =
        fun ω : Ω n => stdBool p0 (ω i).1 := by
      funext ω
      simp [LindebergTelescope.replaceOn, hi, X]
    -- Measurability: coordinate projection and a function on a finite type.
    have hstd : Measurable (fun b : Bool => stdBool p0 b) := by
      exact measurable_of_finite (stdBool p0)
    have hfst : Measurable (fun ω : Ω n => (ω i).1) :=
      measurable_fst.comp (measurable_pi_apply i)
    simpa [Function.comp_def, this] using (hstd.comp hfst)

lemma integrable_abs_pow_replaceOn_coord (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (k : Fin n) (m : ℕ) :
    Integrable
      (fun ω : Ω n =>
        |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ m)
      (μ (n := n) p0) := by
  classical
  have : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  have : IsFiniteMeasure (μ (n := n) p0) := by infer_instance
  have : IsProbabilityMeasure (μCoord p0) :=
    μCoord_isProbabilityMeasure (p := p0) hp0.le hp1.le
  have : IsFiniteMeasure (μCoord p0) := by infer_instance
  have : ∀ i : Fin n, IsFiniteMeasure ((fun _ : Fin n => μCoord p0) i) := fun _ => by
    dsimp; infer_instance
  by_cases hk : k ∈ s
  ·
    -- Gaussian coordinate.
    have hIntCoord : Integrable (fun c : Coord => |c.2| ^ m) (μCoord p0) :=
      integrable_abs_pow_snd_on_μCoord (p0 := p0) hp0.le hp1.le m
    have hIntEval :
        Integrable (fun ω : Ω n => (fun c : Coord => |c.2| ^ m) (ω k)) (μ (n := n) p0) := by
      simpa [μ] using
        (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => μCoord p0) (i := k)
          (f := fun c : Coord => |c.2| ^ m) hIntCoord)
    simpa [LindebergTelescope.replaceOn, hk, Y] using hIntEval
  ·
    -- StdBool coordinate.
    have hIntCoord : Integrable (fun c : Coord => |stdBool p0 c.1| ^ m) (μCoord p0) :=
      integrable_abs_pow_stdBool_on_μCoord (p0 := p0) hp0.le hp1.le m
    have hIntEval :
        Integrable (fun ω : Ω n => (fun c : Coord => |stdBool p0 c.1| ^ m) (ω k))
          (μ (n := n) p0) := by
      simpa [μ] using
        (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => μCoord p0) (i := k)
          (f := fun c : Coord => |stdBool p0 c.1| ^ m) hIntCoord)
    simpa [LindebergTelescope.replaceOn, hk, X] using hIntEval

lemma integrable_monomial_abs_pow_replaceOn_coord
    (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (S : Finset (Fin n)) (m : ℕ) :
    Integrable
      (fun ω : Ω n =>
        (∏ i ∈ S, |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω|) ^ m)
      (μ (n := n) p0) := by
  classical
  have : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  have : IsProbabilityMeasure (μCoord p0) :=
    μCoord_isProbabilityMeasure (p := p0) hp0.le hp1.le
  have : IsFiniteMeasure (μCoord p0) := by infer_instance
  have : ∀ i : Fin n, SigmaFinite (μCoord p0) := fun _ => by infer_instance

  -- Coordinate-level view of `replaceOn`.
  let r : Fin n → Coord → ℝ :=
    fun i c => if i ∈ s then c.2 else stdBool p0 c.1
  have hr :
      ∀ i (ω : Ω n),
        r i (ω i) = LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω := by
    intro i ω
    by_cases hi : i ∈ s
    · simp [r, LindebergTelescope.replaceOn, hi, Y]
    · simp [r, LindebergTelescope.replaceOn, hi, X]

  -- Integrability on a single coordinate of `if i ∈ S then |r i c|^m else 1`.
  have hIntCoord :
      ∀ i : Fin n,
        Integrable (fun c : Coord => if i ∈ S then |r i c| ^ m else (1 : ℝ)) (μCoord p0) := by
    intro i
    by_cases hiS : i ∈ S
    · by_cases hi : i ∈ s
      ·
        have hGauss : Integrable (fun c : Coord => |c.2| ^ m) (μCoord p0) := by
          simpa using integrable_abs_pow_snd_on_μCoord (p0 := p0) hp0.le hp1.le m
        simpa [hiS, r, hi] using hGauss
      ·
        have hBool : Integrable (fun c : Coord => |stdBool p0 c.1| ^ m) (μCoord p0) :=
          integrable_abs_pow_stdBool_on_μCoord (p0 := p0) hp0.le hp1.le m
        simpa [hiS, r, hi] using hBool
    · simp [hiS]

  -- Product of the coordinate factors is integrable on `Ω n` under `μ`.
  have hProd :
      Integrable
        (fun ω : Ω n =>
          ∏ i : Fin n, (if i ∈ S then |r i (ω i)| ^ m else (1 : ℝ)))
        (μ (n := n) p0) := by
    have hBase :
        Integrable
          (fun ω : Ω n =>
            ∏ i : Fin n, (fun c : Coord => if i ∈ S then |r i c| ^ m else (1 : ℝ)) (ω i))
          (Measure.pi (fun _ : Fin n => μCoord p0)) :=
      MeasureTheory.Integrable.fintype_prod (ι := Fin n) (μ := fun _ : Fin n => μCoord p0)
        (f := fun i c => if i ∈ S then |r i c| ^ m else (1 : ℝ)) hIntCoord
    simpa [CubeGaussian.μ] using hBase

  -- Collapse the `Fintype` product to the restricted product over `S`.
  have hProdS :
      Integrable (fun ω : Ω n => ∏ i ∈ S, |r i (ω i)| ^ m) (μ (n := n) p0) := by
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
          (∏ i ∈ S, |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω|) ^ m)
        =
      (fun ω : Ω n => ∏ i ∈ S, |r i (ω i)| ^ m) := by
    funext ω
    simp [Finset.prod_pow, hr]
  simpa [hEqMon] using hProdS

lemma integrable_eval_replaceOn_pow_four (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (q : MultilinearPoly n) :
    Integrable
      (fun ω : Ω n =>
        (q.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ (4 : ℕ))
      (μ (n := n) p0) := by
  classical
  have : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  have : IsFiniteMeasure (μ (n := n) p0) := by infer_instance

  let Z : Fin n → Ω n → ℝ :=
    fun i ω => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω
  let termAbs : Finset (Fin n) → Ω n → ℝ :=
    fun S ω => |q.coeff S| * |∏ i ∈ S, Z i ω|
  let major : Ω n → ℝ :=
    fun ω => ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))), termAbs S ω

  have hZ_meas : ∀ i : Fin n, Measurable (Z i) := by
    intro i
    simpa [Z] using measurable_replaceOn (n := n) (p0 := p0) (s := s) (i := i)

  have h_meas_eval :
      Measurable (fun ω : Ω n => q.eval (fun i => Z i ω)) := by
    -- Unfold `eval` and use measurability of each summand.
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
        Integrable (fun ω : Ω n => (termAbs S ω) ^ (4 : ℕ)) (μ (n := n) p0) := by
    intro S
    have hEq :
        (fun ω : Ω n => (termAbs S ω) ^ (4 : ℕ))
          =
        fun ω : Ω n =>
          (|q.coeff S|) ^ (4 : ℕ) * |∏ i ∈ S, Z i ω| ^ (4 : ℕ) := by
      funext ω
      simp [termAbs, mul_pow]
    have hMon :
        Integrable (fun ω : Ω n => |∏ i ∈ S, Z i ω| ^ (4 : ℕ)) (μ (n := n) p0) := by
      have hMon' :
          Integrable (fun ω : Ω n => (∏ i ∈ S, |Z i ω|) ^ (4 : ℕ)) (μ (n := n) p0) := by
        simpa [Z] using
          (integrable_monomial_abs_pow_replaceOn_coord (n := n) (p0 := p0) hp0 hp1
            (s := s) (S := S) (m := 4))
      have hEqMon : (fun ω : Ω n => |∏ i ∈ S, Z i ω| ^ (4 : ℕ))
          = fun ω : Ω n => (∏ i ∈ S, |Z i ω|) ^ (4 : ℕ) := by
        funext ω
        simp [Finset.abs_prod]
      simpa [hEqMon] using hMon'
    simpa [hEq, mul_assoc] using (hMon.const_mul ((|q.coeff S|) ^ (4 : ℕ)))

  have hSumInt :
      Integrable
        (fun ω : Ω n => ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))), (termAbs S ω) ^ (4 : ℕ))
        (μ (n := n) p0) := by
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
        (μ (n := n) p0) := by
    simpa using (hSumInt.const_mul ((Fintype.card (Finset (Fin n)) : ℝ) ^ (3 : ℕ)))

  have h_meas :
      AEStronglyMeasurable
        (fun ω : Ω n => (q.eval (fun i => Z i ω)) ^ (4 : ℕ))
        (μ (n := n) p0) :=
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
