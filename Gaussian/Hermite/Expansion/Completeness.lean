import Gaussian.Hermite.Multi.Normalized
import Gaussian.Hermite.Multi.L2
import Gaussian.Hermite.Multi.Index
import Gaussian.Hermite.Multi
import Gaussian.Integrability.ExpAbs
import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
open Finset

/-!
# Completeness of multivariate Hermites in Gaussian L2

This file proves that the normalized multivariate Hermite polynomials form a complete orthonormal
system in `L²(gaussianPi n)`.

The proof is via the orthogonal complement: if an `L²` function is orthogonal to all Hermites,
then it is zero. We avoid topological tail-control arguments by using characteristic functions
and Gaussian exponential integrability.
-/

namespace Gaussian
namespace Hermite

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate Topology

noncomputable section

variable {n : ℕ}

/-! ## Monomials lie in the Hermite span -/

/-- Multivariate monomial `x ↦ ∏ i, (x i)^(α i)`. -/
def monomialMulti (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, (x i) ^ (α i)

lemma monomialMulti_zero : monomialMulti (n := n) (0 : Fin n → ℕ) = fun _ => (1 : ℝ) := by
  funext x
  simp [monomialMulti]

lemma monomialMulti_integrable_gaussianPi (α : Fin n → ℕ) :
    Integrable (monomialMulti (n := n) α) (gaussianPi n) := by
  -- A product of coordinate powers, each integrable against `N(0,1)`.
  unfold monomialMulti gaussianPi
  refine Integrable.fintype_prod (fun i => ?_)
  -- Dominated by an integrable function `(1+|x|)^(α i)`.
  have hbig : Integrable (fun x : ℝ => (1 + |x|) ^ (α i)) (gaussianReal 0 1) :=
    gaussianReal_integrable_pow_one_add_abs (k := α i)
  have hle : ∀ x : ℝ, ‖(x : ℝ) ^ (α i)‖ ≤ (1 + |x|) ^ (α i) := by
    intro x
    have h0 : |x| ≤ 1 + |x| := by linarith [abs_nonneg x]
    have hpow : |x| ^ (α i) ≤ (1 + |x|) ^ (α i) := pow_le_pow_left₀ (abs_nonneg x) h0 _
    simpa [Real.norm_eq_abs, abs_pow] using hpow
  refine hbig.mono' ?_ ?_
  · -- measurability
    have hmeas : Measurable (fun x : ℝ => (x : ℝ) ^ (α i)) := by
      simpa using (Measurable.pow measurable_id (measurable_const : Measurable (fun _ : ℝ => α i)))
    exact hmeas.aestronglyMeasurable
  · exact ae_of_all _ hle

/-- Every monomial `monomialMulti α` is in `L²(γⁿ)`. -/
lemma monomialMulti_memLp_two_gaussianPi (α : Fin n → ℕ) :
    MeasureTheory.MemLp (monomialMulti (n := n) α) 2 (gaussianPi n) := by
  have hAe : AEStronglyMeasurable (monomialMulti (n := n) α) (gaussianPi n) :=
    (monomialMulti_integrable_gaussianPi (n := n) α).aestronglyMeasurable
  refine (MeasureTheory.memLp_two_iff_integrable_sq hAe).2 ?_
  -- square integrability from integrability of the doubled multiindex.
  have hsq :
      Integrable (fun x => (monomialMulti (n := n) α x) ^ 2) (gaussianPi n) := by
    have hpow :
        (fun x => (monomialMulti (n := n) α x) ^ 2) =
          monomialMulti (n := n) (fun i => 2 * α i) := by
      funext x
      -- `(∏ a_i)^2 = ∏ (a_i^2)` and `(x^k)^2 = x^(2*k)`.
      simp [monomialMulti, pow_two, Finset.prod_mul_distrib, pow_mul, Nat.mul_comm]
    simpa [hpow] using monomialMulti_integrable_gaussianPi (n := n) (fun i => 2 * α i)
  simpa using hsq

/-- The `L²(γⁿ)` element represented by `monomialMulti α`. -/
def monomialL2 (α : Fin n → ℕ) : (Fin n → ℝ) →₂[gaussianPi n] ℝ :=
  (monomialMulti_memLp_two_gaussianPi (n := n) α).toLp (monomialMulti (n := n) α)

/-!
We show `monomialL2 α` belongs to the span of the normalized Hermite family `hermiteL2`.

The proof uses the explicit coefficient expansion for each coordinate:
`aeval x (hermite k) = ∑_{j ≤ k} c_{k,j} x^j` with top coefficient `1`.
Taking products yields that `hermiteMulti α` is a linear combination of coordinate-wise monomials
`monomialMulti β` for `β ≤ α` pointwise, with coefficient of `β = α` equal to `1`.
We solve for `monomialMulti α` by induction on `multiDegree α`.
-/

/-- `hermiteMulti α` is a linear combination of the monomials `monomialMulti β` with `β ≤ α`
coordinatewise, and the coefficient of `monomialMulti α` is `1`. -/
lemma hermiteMulti_eq_sum_monomialMulti (α : Fin n → ℕ) :
    ∃ (c : (∀ i : Fin n, i ∈ (Finset.univ : Finset (Fin n)) → ℕ) → ℝ),
      (∀ β, c β = 0 ∨ (∀ i, β i (Finset.mem_univ i) ≤ α i)) ∧
      (c (fun i _ => α i) = 1) ∧
      hermiteMulti (n := n) α = fun x =>
        ∑ β ∈ ((Finset.univ : Finset (Fin n)).pi (fun i : Fin n => Finset.range (α i + 1))),
          c β * monomialMulti (n := n) (fun i => β i (Finset.mem_univ i)) x := by
  classical
  -- Pick coefficients as products of univariate coefficients.
  let c : (∀ i : Fin n, i ∈ (Finset.univ : Finset (Fin n)) → ℕ) → ℝ := fun β =>
    ∏ i : Fin n, ((Polynomial.hermite (α i)).coeff (β i (Finset.mem_univ i)) : ℝ)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro β
    by_cases hβ : ∀ i, β i (Finset.mem_univ i) ≤ α i
    · right; exact hβ
    · left
      -- If some coordinate exceeds, the corresponding coefficient is 0.
      have : ∃ i, α i < β i (Finset.mem_univ i) := by
        by_contra h
        push Not at h
        exact hβ h
      rcases this with ⟨i, hi⟩
      have hcoeff : (Polynomial.hermite (α i)).coeff (β i (Finset.mem_univ i)) = 0 :=
        Polynomial.coeff_hermite_of_lt hi
      have hcoeff' :
          ((Polynomial.hermite (α i)).coeff (β i (Finset.mem_univ i)) : ℝ) = 0 := by
        exact_mod_cast hcoeff
      have : c β = 0 := by
        have : (∏ j : Fin n,
            ((Polynomial.hermite (α j)).coeff (β j (Finset.mem_univ j)) : ℝ)) = 0 := by
          classical
          apply (Finset.prod_eq_zero_iff).2
          refine ⟨i, Finset.mem_univ i, ?_⟩
          simpa using hcoeff'
        simpa [c] using this
      exact this
  · -- Top coefficient: coeff of degree `α i` is 1, so product is 1.
    have : c (fun i _ => α i) = ∏ i : Fin n, (1 : ℝ) := by
      simp [c, Polynomial.coeff_hermite_self]
    simp [this]
  · -- Expand `hermiteMulti` as product of sums of monomials.
    funext x
    unfold hermiteMulti monomialMulti
    -- Rewrite each `aeval` as a finite sum over powers.
    have hcoord (i : Fin n) :
        Polynomial.aeval (x i) (Polynomial.hermite (α i)) =
          ∑ j ∈ Finset.range (α i + 1), ((Polynomial.hermite (α i)).coeff j : ℝ) * (x i) ^ j := by
      have hdeg : (Polynomial.hermite (α i)).natDegree = α i := Polynomial.natDegree_hermite
      simp [Polynomial.aeval_eq_sum_range, hdeg, Algebra.smul_def]
    simp [hcoord]
    -- Distribute the product over sums using `Finset.prod_sum`.
    have hps :
        (∏ i : Fin n, ∑ j ∈ Finset.range (α i + 1),
            ((Polynomial.hermite (α i)).coeff j : ℝ) * (x i) ^ j) =
          ∑ β ∈ ((Finset.univ : Finset (Fin n)).pi (fun i : Fin n => Finset.range (α i + 1))),
            ∏ i : Fin n,
              ((Polynomial.hermite (α i)).coeff (β i (Finset.mem_univ i)) : ℝ) * (x i) ^ (β i (Finset.mem_univ i)) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (Finset.prod_sum
          (s := (Finset.univ : Finset (Fin n)))
          (t := fun i : Fin n => Finset.range (α i + 1))
          (f := fun i j => ((Polynomial.hermite (α i)).coeff j : ℝ) * (x i) ^ j))

    -- Replace the RHS summand by `c β * monomialMulti (β ·) x`.
    have hsum :
        (∑ β ∈ ((Finset.univ : Finset (Fin n)).pi (fun i : Fin n => Finset.range (α i + 1))),
            ∏ i : Fin n,
              ((Polynomial.hermite (α i)).coeff (β i (Finset.mem_univ i)) : ℝ) * (x i) ^ (β i (Finset.mem_univ i))) =
          ∑ β ∈ ((Finset.univ : Finset (Fin n)).pi (fun i : Fin n => Finset.range (α i + 1))),
            c β * monomialMulti (n := n) (fun i => β i (Finset.mem_univ i)) x := by
      refine Finset.sum_congr rfl ?_
      intro β hβ
      have hsplit :
          (∏ i : Fin n,
              ((Polynomial.hermite (α i)).coeff (β i (Finset.mem_univ i)) : ℝ) * (x i) ^ (β i (Finset.mem_univ i))) =
            (∏ i : Fin n, (x i) ^ (β i (Finset.mem_univ i))) *
              ∏ i : Fin n, ((Polynomial.hermite (α i)).coeff (β i (Finset.mem_univ i)) : ℝ) := by
        calc
          (∏ i : Fin n,
                ((Polynomial.hermite (α i)).coeff (β i (Finset.mem_univ i)) : ℝ) *
                  (x i) ^ (β i (Finset.mem_univ i)))
              =
              ∏ i : Fin n, (x i) ^ (β i (Finset.mem_univ i)) *
                ((Polynomial.hermite (α i)).coeff (β i (Finset.mem_univ i)) : ℝ) := by
                refine Finset.prod_congr rfl (fun i _ => by ring)
            _ = (∏ i : Fin n, (x i) ^ (β i (Finset.mem_univ i))) *
                  ∏ i : Fin n, ((Polynomial.hermite (α i)).coeff (β i (Finset.mem_univ i)) : ℝ) := by
                simp [Finset.prod_mul_distrib]
      simp [c, monomialMulti, mul_comm]
      grind

    exact hps.trans hsum

/-! ### Converting the monomial expansion to `L²` -/

/-- The normalizing denominator `∏ᵢ √(αᵢ!)`. -/
def hermiteDenom (α : Fin n → ℕ) : ℝ :=
  ∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ)

lemma hermiteDenom_pos (α : Fin n → ℕ) : 0 < hermiteDenom (n := n) α := by
  classical
  unfold hermiteDenom
  refine Finset.prod_pos (fun i _ => ?_)
  exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (α i)))

lemma hermiteDenom_ne_zero (α : Fin n → ℕ) : hermiteDenom (n := n) α ≠ 0 :=
  (hermiteDenom_pos (n := n) α).ne'

lemma hermiteMulti_eq_denom_smul_hermiteNormalizedMulti (α : Fin n → ℕ) :
    hermiteMulti (n := n) α = fun x => hermiteDenom (n := n) α • hermiteNormalizedMulti (n := n) α x := by
  funext x
  have hne : hermiteDenom (n := n) α ≠ 0 := hermiteDenom_ne_zero (n := n) α
  -- `hermiteNormalizedMulti = hermiteMulti / denom` and `c * (a / c) = a`.
  have : hermiteDenom (n := n) α * (hermiteMulti (n := n) α x / hermiteDenom (n := n) α) =
      hermiteMulti (n := n) α x := by
    field_simp [hne]
  simpa [hermiteNormalizedMulti, hermiteDenom, smul_eq_mul] using this.symm

lemma hermiteMulti_memLp_two_gaussianPi (α : Fin n → ℕ) :
    MeasureTheory.MemLp (hermiteMulti (n := n) α) 2 (gaussianPi n) := by
  -- Reduce to the normalized version, which is already in `L²`, and scale.
  have hnorm : MeasureTheory.MemLp (hermiteNormalizedMulti (n := n) α) 2 (gaussianPi n) :=
    hermiteNormalizedMulti_memLp_two_gaussianPi (n := n) α
  have hEq :
      hermiteMulti (n := n) α =
        fun x => hermiteDenom (n := n) α • hermiteNormalizedMulti (n := n) α x :=
    hermiteMulti_eq_denom_smul_hermiteNormalizedMulti (n := n) α
  simpa [hEq, Pi.smul_def] using hnorm.const_smul (hermiteDenom (n := n) α)

lemma hermiteDenom_smul_hermiteL2_eq_sum_monomialL2 (α : Fin n → ℕ) :
    ∃ (c : (∀ i : Fin n, i ∈ (Finset.univ : Finset (Fin n)) → ℕ) → ℝ),
      (∀ β, c β = 0 ∨ (∀ i, β i (Finset.mem_univ i) ≤ α i)) ∧
      (c (fun i _ => α i) = 1) ∧
      hermiteDenom (n := n) α • hermiteL2 (n := n) α =
        ∑ β ∈ ((Finset.univ : Finset (Fin n)).pi (fun i : Fin n => Finset.range (α i + 1))),
          c β • monomialL2 (n := n) (fun i => β i (Finset.mem_univ i)) := by
  classical
  rcases hermiteMulti_eq_sum_monomialMulti (n := n) α with ⟨c, hc, hcTop, hsum⟩
  refine ⟨c, hc, hcTop, ?_⟩
  refine MeasureTheory.Lp.ext (μ := gaussianPi n) ?_
  -- Left side: `denom • hermiteL2` is a.e. `hermiteMulti`.
  have hherm :
      (hermiteL2 (n := n) α : (Fin n → ℝ) → ℝ) =ᵐ[gaussianPi n]
        hermiteNormalizedMulti (n := n) α :=
    MeasureTheory.MemLp.coeFn_toLp (hermiteNormalizedMulti_memLp_two_gaussianPi (n := n) α)
  have hL :
      (hermiteDenom (n := n) α • hermiteL2 (n := n) α : (Fin n → ℝ) →₂[gaussianPi n] ℝ) =ᵐ[gaussianPi n]
        hermiteMulti (n := n) α := by
    have hne : hermiteDenom (n := n) α ≠ 0 := hermiteDenom_ne_zero (n := n) α
    have hcoe :=
      (MeasureTheory.Lp.coeFn_smul (μ := gaussianPi n)
        (c := hermiteDenom (n := n) α) (f := hermiteL2 (n := n) α))
    filter_upwards [hcoe, hherm] with x hx1 hx2
    have : hermiteDenom (n := n) α * hermiteNormalizedMulti (n := n) α x = hermiteMulti (n := n) α x := by
      have : hermiteDenom (n := n) α * (hermiteMulti (n := n) α x / hermiteDenom (n := n) α) =
          hermiteMulti (n := n) α x := by
        field_simp [hne]
      simpa [hermiteNormalizedMulti, hermiteDenom] using this
    have hx' :
        ((hermiteDenom (n := n) α • hermiteL2 (n := n) α : (Fin n → ℝ) →₂[gaussianPi n] ℝ) : (Fin n → ℝ) → ℝ) x =
          hermiteDenom (n := n) α * hermiteNormalizedMulti (n := n) α x := by
      simpa [smul_eq_mul, hx2] using hx1
    simpa [hx'] using this

  -- Right side: the `L²` sum is a.e. the corresponding pointwise sum.
  have hR :
      (∑ β ∈ ((Finset.univ : Finset (Fin n)).pi (fun i : Fin n => Finset.range (α i + 1))),
            c β • monomialL2 (n := n) (fun i => β i (Finset.mem_univ i))
          : (Fin n → ℝ) →₂[gaussianPi n] ℝ) =ᵐ[gaussianPi n]
        fun x =>
          ∑ β ∈ ((Finset.univ : Finset (Fin n)).pi (fun i : Fin n => Finset.range (α i + 1))),
            c β * monomialMulti (n := n) (fun i => β i (Finset.mem_univ i)) x := by
    classical
    let s₀ :
        Finset (∀ i : Fin n, i ∈ (Finset.univ : Finset (Fin n)) → ℕ) :=
      ((Finset.univ : Finset (Fin n)).pi (fun i : Fin n => Finset.range (α i + 1)))
    have hterm (β :
        (∀ i : Fin n, i ∈ (Finset.univ : Finset (Fin n)) → ℕ)) :
        (c β • monomialL2 (n := n) (fun i => β i (Finset.mem_univ i))
            : (Fin n → ℝ) →₂[gaussianPi n] ℝ) =ᵐ[gaussianPi n]
          fun x => c β * monomialMulti (n := n) (fun i => β i (Finset.mem_univ i)) x := by
      have hmon :
          (monomialL2 (n := n) (fun i => β i (Finset.mem_univ i)) : (Fin n → ℝ) → ℝ) =ᵐ[gaussianPi n]
            monomialMulti (n := n) (fun i => β i (Finset.mem_univ i)) :=
        MeasureTheory.MemLp.coeFn_toLp
          (monomialMulti_memLp_two_gaussianPi (n := n) (fun i => β i (Finset.mem_univ i)))
      have hcoe :=
        (MeasureTheory.Lp.coeFn_smul (μ := gaussianPi n)
          (c := c β) (f := monomialL2 (n := n) (fun i => β i (Finset.mem_univ i))))
      filter_upwards [hcoe, hmon] with x hx1 hx2
      simpa [smul_eq_mul, hx2] using hx1
    -- Sum the `ae` equalities over `s₀`.
    have :
        (∑ β ∈ s₀, c β • monomialL2 (n := n) (fun i => β i (Finset.mem_univ i))
          : (Fin n → ℝ) →₂[gaussianPi n] ℝ) =ᵐ[gaussianPi n]
          fun x =>
            ∑ β ∈ s₀, c β * monomialMulti (n := n) (fun i => β i (Finset.mem_univ i)) x := by
      refine Finset.induction_on s₀ ?_ ?_
      · filter_upwards
          [MeasureTheory.Lp.coeFn_zero (E := ℝ) (p := (2 : ℝ≥0∞)) (μ := gaussianPi n)]
          with x hx
        simp
      · intro a s ha hs
        have ha' := hterm a
        have hcoe :=
          (MeasureTheory.Lp.coeFn_add (μ := gaussianPi n)
            (f := c a • monomialL2 (n := n) (fun i => a i (Finset.mem_univ i)))
            (g := ∑ β ∈ s, c β • monomialL2 (n := n) (fun i => β i (Finset.mem_univ i))))
        filter_upwards [hcoe, ha', hs] with x hxAdd hxA hxS
        have hxAdd' :
            ((c a • monomialL2 (n := n) (fun i => a i (Finset.mem_univ i)) +
                  ∑ β ∈ s, c β • monomialL2 (n := n) (fun i => β i (Finset.mem_univ i))
                : (Fin n → ℝ) →₂[gaussianPi n] ℝ) : (Fin n → ℝ) → ℝ) x =
              ((c a • monomialL2 (n := n) (fun i => a i (Finset.mem_univ i)) : (Fin n → ℝ) →₂[gaussianPi n] ℝ) : (Fin n → ℝ) → ℝ) x +
                ((∑ β ∈ s, c β • monomialL2 (n := n) (fun i => β i (Finset.mem_univ i))
                    : (Fin n → ℝ) →₂[gaussianPi n] ℝ) : (Fin n → ℝ) → ℝ) x := by
          simpa [Pi.add_apply] using hxAdd
        calc
          ((∑ β ∈ insert a s,
                c β • monomialL2 (n := n) (fun i => β i (Finset.mem_univ i))
              : (Fin n → ℝ) →₂[gaussianPi n] ℝ) : (Fin n → ℝ) → ℝ) x
              =
              ((c a • monomialL2 (n := n) (fun i => a i (Finset.mem_univ i)) +
                    ∑ β ∈ s, c β • monomialL2 (n := n) (fun i => β i (Finset.mem_univ i))
                  : (Fin n → ℝ) →₂[gaussianPi n] ℝ) : (Fin n → ℝ) → ℝ) x := by
                simp [Finset.sum_insert, ha]
          _ =
              ((c a • monomialL2 (n := n) (fun i => a i (Finset.mem_univ i))
                  : (Fin n → ℝ) →₂[gaussianPi n] ℝ) : (Fin n → ℝ) → ℝ) x +
                ((∑ β ∈ s, c β • monomialL2 (n := n) (fun i => β i (Finset.mem_univ i))
                    : (Fin n → ℝ) →₂[gaussianPi n] ℝ) : (Fin n → ℝ) → ℝ) x := by
                simpa using hxAdd'
          _ = c a * monomialMulti (n := n) (fun i => a i (Finset.mem_univ i)) x +
                ∑ β ∈ s, c β * monomialMulti (n := n) (fun i => β i (Finset.mem_univ i)) x := by
                rw [hxA, hxS]
          _ =
              ∑ β ∈ insert a s, c β * monomialMulti (n := n) (fun i => β i (Finset.mem_univ i)) x := by
                symm
                simp [Finset.sum_insert, ha]
    simpa [s₀] using this

  filter_upwards [hL, hR] with x hxL hxR
  have hxSum : hermiteMulti (n := n) α x =
      ∑ β ∈ ((Finset.univ : Finset (Fin n)).pi (fun i : Fin n => Finset.range (α i + 1))),
        c β * monomialMulti (n := n) (fun i => β i (Finset.mem_univ i)) x := by
    simpa using congrArg (fun f => f x) hsum
  simpa [hxSum] using hxL.trans (hxSum.trans hxR.symm)

/-! ### Induction on the degree -/

lemma multiDegree_lt_of_le_of_ne {α β : Fin n → ℕ} (hle : ∀ i, β i ≤ α i) (hne : β ≠ α) :
    multiDegree (n := n) β < multiDegree (n := n) α := by
  classical
  have hleSum : multiDegree (n := n) β ≤ multiDegree (n := n) α := by
    simp [multiDegree]
    exact Finset.sum_le_sum (fun i _ => hle i)
  have hex : ∃ i, β i < α i := by
    by_contra h
    push Not at h
    apply hne
    funext i
    exact le_antisymm (hle i) (h i)
  rcases hex with ⟨i, hi⟩
  have hltSum :
      (∑ j : Fin n, β j) < ∑ j : Fin n, α j := by
    refine Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin n))) (fun j hj => hle j) ?_
    refine ⟨i, Finset.mem_univ i, hi⟩
  simpa [multiDegree] using hltSum

/-- Every monomial `monomialL2 α` lies in the span of the normalized Hermite family. -/
theorem monomialL2_mem_span_hermiteL2 (α : Fin n → ℕ) :
    monomialL2 (n := n) α ∈ Submodule.span ℝ (Set.range (hermiteL2 (n := n))) := by
  classical
  -- Strong induction on `multiDegree α`.
  let S : Submodule ℝ ((Fin n → ℝ) →₂[gaussianPi n] ℝ) :=
    Submodule.span ℝ (Set.range (hermiteL2 (n := n)))
  let Q : ℕ → Prop :=
    fun d => ∀ α : Fin n → ℕ, multiDegree (n := n) α = d → monomialL2 (n := n) α ∈ S
  have hQ : ∀ d, (∀ k < d, Q k) → Q d := by
    intro d ih α hdeg
    -- Use the `L²` monomial expansion of `H_α` and solve for the top monomial.
    rcases hermiteDenom_smul_hermiteL2_eq_sum_monomialL2 (n := n) α with ⟨c, hc, hcTop, hL2⟩
    let s :=
      ((Finset.univ : Finset (Fin n)).pi (fun i : Fin n => Finset.range (α i + 1)))
    let β0 : (∀ i : Fin n, i ∈ (Finset.univ : Finset (Fin n)) → ℕ) := fun i _ => α i
    have hβ0 : β0 ∈ s := by
      refine Finset.mem_pi.2 (fun i hi => ?_)
      have : α i < α i + 1 := Nat.lt_succ_self (α i)
      simp [β0]
    -- Split off the `β0` term.
    let f :
        (∀ i : Fin n, i ∈ (Finset.univ : Finset (Fin n)) → ℕ) →
          ((Fin n → ℝ) →₂[gaussianPi n] ℝ) := fun β =>
        c β • monomialL2 (n := n) (fun i => β i (Finset.mem_univ i))
    have hsplit : f β0 + (s.erase β0).sum f = s.sum f := by
      simpa [f] using (Finset.add_sum_erase s f hβ0)
    have hsolve :
        f β0 =
          hermiteDenom (n := n) α • hermiteL2 (n := n) α - (s.erase β0).sum f := by
      have : f β0 + (s.erase β0).sum f = hermiteDenom (n := n) α • hermiteL2 (n := n) α := by
        simpa [hL2] using (hsplit.trans hL2.symm)
      rw [eq_sub_iff_add_eq]
      exact this
    -- Replace `f β0` by `monomialL2 α` using `c β0 = 1`.
    have hfβ0 : f β0 = monomialL2 (n := n) α := by
      have : c β0 = 1 := by simpa [β0] using hcTop
      simp [f, β0, this]
    -- Now close under the span using the induction hypothesis for lower-degree terms.
    have hHerm : hermiteDenom (n := n) α • hermiteL2 (n := n) α ∈ S :=
      S.smul_mem (hermiteDenom (n := n) α) (Submodule.subset_span ⟨α, rfl⟩)
    have hLower : (s.erase β0).sum f ∈ S := by
      refine S.sum_mem (fun β hβ => ?_)
      -- Either `c β = 0` (trivial), or the associated multi-index has strictly smaller degree.
      by_cases hcz : c β = 0
      · simp [hcz]
      · have hle : ∀ i, (fun j => β j (Finset.mem_univ j)) i ≤ α i := by
          have h' : c β = 0 ∨ (∀ i, β i (Finset.mem_univ i) ≤ α i) := hc β
          cases h' with
          | inl h0 => exact (False.elim (hcz h0))
          | inr hle => exact hle
        have hβne : β ≠ β0 := (Finset.mem_erase.1 hβ).1
        have hne : (fun i => β i (Finset.mem_univ i)) ≠ α := by
          intro hEq
          have hEqβ : β = β0 := by
            funext i hi
            have hEq' : β i (Finset.mem_univ i) = α i := congrArg (fun f => f i) hEq
            have hhi : hi = Finset.mem_univ i := Subsingleton.elim hi (Finset.mem_univ i)
            simpa [β0, hhi] using hEq'
          exact hβne hEqβ
        have hlt :
            multiDegree (n := n) (fun i => β i (Finset.mem_univ i)) < multiDegree (n := n) α :=
          multiDegree_lt_of_le_of_ne (n := n) hle hne
        have hind : monomialL2 (n := n) (fun i => β i (Finset.mem_univ i)) ∈ S :=
          (ih _ (by simpa [hdeg] using hlt)) _ rfl
        exact S.smul_mem (c β) hind
    -- Final step: `monomialL2 α = hermite - lower`.
    have : monomialL2 (n := n) α =
        hermiteDenom (n := n) α • hermiteL2 (n := n) α - (s.erase β0).sum f := by
      simpa [hfβ0] using congrArg id hsolve
    simpa [this] using S.sub_mem hHerm hLower
  have : Q (multiDegree (n := n) α) := Nat.strong_induction_on (multiDegree (n := n) α) hQ
  exact this α rfl

theorem span_monomialL2_le_span_hermiteL2 :
    Submodule.span ℝ (Set.range (monomialL2 (n := n))) ≤
      Submodule.span ℝ (Set.range (hermiteL2 (n := n))) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨α, rfl⟩
  exact monomialL2_mem_span_hermiteL2 (n := n) α

/-- If the monomials span a dense subspace of `L²(γⁿ)`, so do the normalized Hermites. -/
theorem hermiteL2_dense_span_of_monomialL2_dense_span
    (hmono :
      (Submodule.span ℝ (Set.range (monomialL2 (n := n)))).topologicalClosure = ⊤) :
    (Submodule.span ℝ (Set.range (hermiteL2 (n := n)))).topologicalClosure = ⊤ := by
  have hle :
      Submodule.span ℝ (Set.range (monomialL2 (n := n))) ≤
        Submodule.span ℝ (Set.range (hermiteL2 (n := n))) :=
    span_monomialL2_le_span_hermiteL2 (n := n)
  have hle' := Submodule.topologicalClosure_mono hle
  rw [hmono] at hle'
  exact top_le_iff.1 hle'

/-! ## Completeness in `L²(gaussianPi n)` -/

/-!
### Density of the Hermite span

We prove density of the Hermite span by the orthogonal-complement method. The analytic step
uses characteristic functions: if an `L²(μ)` function is orthogonal to all Hermites, then it is
orthogonal to all monomials (by `monomialL2_mem_span_hermiteL2`), hence to all multivariate
polynomials; this shows that its Fourier transform against `μ` is `0`, so its positive and
negative parts define the same finite measure, and the function vanishes almost everywhere.
-/

section Completeness

open Complex MvPolynomial

variable {n : ℕ}

  local notation3 "μg" => (gaussianPi n)

/-! #### Exponential integrability helpers -/

  lemma memLp_two_exp_abs_linForm (t : Fin n → ℝ) :
      MeasureTheory.MemLp (fun x : Fin n → ℝ => Real.exp |∑ i : Fin n, t i * x i|) 2 μg := by
    classical
    have hmeas_sum : Measurable (fun x : Fin n → ℝ => ∑ i : Fin n, t i * x i) := by
      refine Finset.induction_on (s := (Finset.univ : Finset (Fin n))) ?_ ?_
      · simp
      · intro a s ha hs
        have hterm : Measurable (fun x : Fin n → ℝ => t a * x a) := by
          change Measurable ((fun _ : Fin n → ℝ => t a) * fun x => x a)
          exact measurable_const.mul (measurable_pi_apply a)
        convert hterm.add hs using 1
        funext x
        rw [Finset.sum_insert ha]
        rfl
    have hmeas_abs : Measurable (fun x : Fin n → ℝ => |∑ i : Fin n, t i * x i|) := by
      simpa [Real.norm_eq_abs, Function.comp_def] using (measurable_norm.comp hmeas_sum)
    have hmeas :
        Measurable (fun x : Fin n → ℝ => Real.exp |∑ i : Fin n, t i * x i|) := by
      exact (measurable_exp.comp hmeas_abs)
    have h_ae :
        AEStronglyMeasurable (fun x : Fin n → ℝ => Real.exp |∑ i : Fin n, t i * x i|) μg :=
      hmeas.aestronglyMeasurable

    refine (MeasureTheory.memLp_two_iff_integrable_sq h_ae).2 ?_
    -- Dominate by a product of 1D exponentials.
    have hsimp :
        (fun x : Fin n → ℝ => (Real.exp |∑ i : Fin n, t i * x i|) ^ 2) =
          fun x : Fin n → ℝ => Real.exp ((2 : ℝ) * |∑ i : Fin n, t i * x i|) := by
      funext x
      -- `(exp u)^2 = exp (u+u) = exp (2*u)`.
      have : (|∑ i : Fin n, t i * x i|) + |∑ i : Fin n, t i * x i| = (2 : ℝ) * |∑ i : Fin n, t i * x i| := by
        ring
      calc
        (Real.exp |∑ i : Fin n, t i * x i|) ^ 2
            = Real.exp |∑ i : Fin n, t i * x i| * Real.exp |∑ i : Fin n, t i * x i| := by
                simp [pow_two]
        _ = Real.exp (|∑ i : Fin n, t i * x i| + |∑ i : Fin n, t i * x i|) := by
                simp [Real.exp_add]
        _ = Real.exp ((2 : ℝ) * |∑ i : Fin n, t i * x i|) := by
                simp [this]
    have hle :
        ∀ x : Fin n → ℝ,
          Real.exp ((2 : ℝ) * |∑ i : Fin n, t i * x i|) ≤
            ∏ i : Fin n, Real.exp ((2 : ℝ) * |t i| * |x i|) := by
      intro x
      have habs :
          |∑ i : Fin n, t i * x i| ≤ ∑ i : Fin n, |t i * x i| := by
        simpa using
          (Finset.abs_sum_le_sum_abs (f := fun i : Fin n => t i * x i) (s := Finset.univ))
      have hsum :
          (2 : ℝ) * |∑ i : Fin n, t i * x i| ≤ (2 : ℝ) * ∑ i : Fin n, |t i * x i| := by
        gcongr
      have hprod :
          Real.exp ((2 : ℝ) * ∑ i : Fin n, |t i * x i|) =
            ∏ i : Fin n, Real.exp ((2 : ℝ) * |t i| * |x i|) := by
        have hsum_abs :
            (2 : ℝ) * ∑ i : Fin n, |t i * x i| = (2 : ℝ) * ∑ i : Fin n, |t i| * |x i| := by
          simp [abs_mul]
        have hsum_mul :
            (2 : ℝ) * ∑ i : Fin n, |t i| * |x i| = ∑ i : Fin n, (2 : ℝ) * |t i| * |x i| := by
          simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
        have hExpSum :
            Real.exp (∑ i : Fin n, (2 : ℝ) * |t i| * |x i|) =
              ∏ i : Fin n, Real.exp ((2 : ℝ) * |t i| * |x i|) := by
          simpa using
            (Real.exp_sum (s := (Finset.univ : Finset (Fin n)))
              (f := fun i : Fin n => (2 : ℝ) * |t i| * |x i|))
        simpa [hsum_abs, hsum_mul] using hExpSum
      have := Real.exp_le_exp.mpr hsum
      refine le_trans this ?_
      exact le_of_eq (by
        simpa [abs_mul, mul_assoc, mul_left_comm, mul_comm] using hprod)

    have hint_dom :
        Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, Real.exp ((2 : ℝ) * |t i| * |x i|)) μg := by
      unfold gaussianPi
      have h :
          Integrable
            (fun x : Fin n → ℝ => ∏ i : Fin n, Real.exp ((2 : ℝ) * |t i| * |x i|))
            (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
        refine (MeasureTheory.Integrable.fintype_prod
          (ι := Fin n) (E := ℝ) (𝕜 := ℝ)
          (μ := fun _ : Fin n => gaussianReal 0 1)
          (f := fun i z => Real.exp ((2 : ℝ) * |t i| * |z|)) ?_)
        intro i
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          integrable_exp_mul_abs_gaussianReal (c := (2 : ℝ) * |t i|)
      change Integrable
        (fun x : Fin n → ℝ => ∏ i : Fin n, Real.exp ((2 : ℝ) * |t i| * |x i|))
        (Measure.pi fun _ : Fin n => gaussianReal 0 1)
      simpa [mul_assoc, mul_left_comm, mul_comm] using h

    have hmeas2 :
        AEStronglyMeasurable (fun x : Fin n → ℝ => Real.exp ((2 : ℝ) * |∑ i : Fin n, t i * x i|)) μg := by
      have hmeas_abs2 : Measurable (fun x : Fin n → ℝ => (2 : ℝ) * |∑ i : Fin n, t i * x i|) := by
        change Measurable
          ((fun _ : Fin n → ℝ => (2 : ℝ)) * fun x => |∑ i : Fin n, t i * x i|)
        exact measurable_const.mul hmeas_abs
      exact (measurable_exp.comp hmeas_abs2).aestronglyMeasurable
    have h2 :
        Integrable (fun x : Fin n → ℝ => Real.exp ((2 : ℝ) * |∑ i : Fin n, t i * x i|)) μg := by
      refine hint_dom.mono' hmeas2 ?_
      refine (ae_of_all _ (fun x => ?_))
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le] using (hle x)
    rw [hsimp]
    exact h2

  lemma integrable_abs_mul_exp_abs_linForm (f : (Fin n → ℝ) →₂[μg] ℝ) (t : Fin n → ℝ) :
      Integrable (fun x : Fin n → ℝ => ‖(f x : ℂ)‖ * Real.exp |∑ i : Fin n, t i * x i|) μg := by
    -- Cauchy-Schwarz in `L²(μ)`.
    have hf2 : MeasureTheory.MemLp (fun x : Fin n → ℝ => ‖(f x : ℂ)‖) 2 μg := by
      simpa using (Lp.memLp (f := (f : (Fin n → ℝ) →₂[μg] ℝ))).norm
    have hExp2 :
        MeasureTheory.MemLp (fun x : Fin n → ℝ => Real.exp |∑ i : Fin n, t i * x i|) 2 μg :=
      memLp_two_exp_abs_linForm (n := n) t
    have hmul : MeasureTheory.MemLp
        (fun x : Fin n → ℝ => ‖(f x : ℂ)‖ * Real.exp |∑ i : Fin n, t i * x i|) 1 μg := by
      simpa [Pi.mul_apply, mul_comm] using
        (hExp2.fun_mul (p := 2) (q := 2) (r := 1) hf2)
    simpa [MeasureTheory.memLp_one_iff_integrable] using (MeasureTheory.memLp_one_iff_integrable.1 hmul)

/-! #### From vanishing monomials to vanishing polynomials -/

/-- The linear polynomial `∑ i, t i * X i`. -/
def linMvPoly (t : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, (MvPolynomial.C (t i)) * MvPolynomial.X i

lemma eval_linMvPoly (t : Fin n → ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (linMvPoly (n := n) t) = ∑ i : Fin n, t i * x i := by
  classical
  simp [linMvPoly, mul_comm]

  lemma finsupp_prod_pow_eq_monomialMulti (u : Fin n →₀ ℕ) (x : Fin n → ℝ) :
      (u.prod fun i k => (x i) ^ k) = monomialMulti (n := n) (fun i => u i) x := by
    classical
    -- `Finsupp.prod` is a product over `u.support`; outside support the exponent is `0`, so the
    -- missing factors are `1`.
    unfold monomialMulti
    have hs : u.support ⊆ (Finset.univ : Finset (Fin n)) := by
      intro i hi
      simp
    have h1 :
        ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ u.support → (x i) ^ (u i) = 1 := by
      intro i _ hiu
      have : u i = 0 := Finsupp.notMem_support_iff.mp hiu
      simp [this]
    have hprod :
        (∏ i ∈ u.support, (x i) ^ (u i)) = ∏ i : Fin n, (x i) ^ (u i) := by
      have := Finset.prod_subset hs h1
      simpa using this
    simp [Finsupp.prod, hprod]

  lemma memLp_two_eval_mvPolynomial_gaussianPi (p : MvPolynomial (Fin n) ℝ) :
      MeasureTheory.MemLp (fun x : Fin n → ℝ => MvPolynomial.eval x p) 2 μg := by
    classical
    refine MvPolynomial.induction_on' p ?_ ?_
    · intro u a
      have hmono :
          MeasureTheory.MemLp (monomialMulti (n := n) (fun i => u i)) 2 μg :=
        monomialMulti_memLp_two_gaussianPi (n := n) (fun i => u i)
      have heq :
          (fun x : Fin n → ℝ => MvPolynomial.eval x (MvPolynomial.monomial u a)) =
            fun x : Fin n → ℝ => a * monomialMulti (n := n) (fun i => u i) x := by
        funext x
        simp [MvPolynomial.eval, MvPolynomial.eval₂Hom_monomial, monomialMulti]
      simpa [heq] using hmono.const_mul a
    · intro p q hp hq
      have hEq :
          (fun x : Fin n → ℝ => MvPolynomial.eval x (p + q)) =
            fun x : Fin n → ℝ => MvPolynomial.eval x p + MvPolynomial.eval x q := by
        funext x
        simp
      simpa [hEq, Pi.add_def] using hp.add hq

  lemma integrable_eval_mul_L2 (f : (Fin n → ℝ) →₂[μg] ℝ) (p : MvPolynomial (Fin n) ℝ) :
      Integrable (fun x : Fin n → ℝ => (MvPolynomial.eval x p) * f x) μg := by
    have hp2 : MeasureTheory.MemLp (fun x : Fin n → ℝ => MvPolynomial.eval x p) 2 μg :=
      memLp_two_eval_mvPolynomial_gaussianPi (n := n) p
    have hf2 : MeasureTheory.MemLp (fun x : Fin n → ℝ => f x) 2 μg := Lp.memLp f
    have hmul :
        MeasureTheory.MemLp (fun x : Fin n → ℝ => (MvPolynomial.eval x p) * f x) 1 μg := by
      simpa [mul_comm] using (hf2.fun_mul hp2)
    exact (MeasureTheory.memLp_one_iff_integrable.1 hmul)

  lemma integral_mul_eval_mvPolynomial_eq_zero
      (f : (Fin n → ℝ) →₂[μg] ℝ)
      (hmono : ∀ α : Fin n → ℕ, (∫ x, monomialMulti (n := n) α x * f x ∂μg) = 0) :
      ∀ p : MvPolynomial (Fin n) ℝ, (∫ x, (MvPolynomial.eval x p) * f x ∂μg) = 0 := by
    classical
    intro p
    refine MvPolynomial.induction_on' p ?_ ?_
    · intro u a
      have heval : ∀ x : Fin n → ℝ,
          MvPolynomial.eval x (MvPolynomial.monomial u a) =
            a * monomialMulti (n := n) (fun i => u i) x := by
        intro x
        simp [MvPolynomial.eval, MvPolynomial.eval₂Hom_monomial, monomialMulti]
      have :
          (∫ x, (MvPolynomial.eval x (MvPolynomial.monomial u a)) * f x ∂μg) =
            a * (∫ x, monomialMulti (n := n) (fun i => u i) x * f x ∂μg) := by
        calc
          (∫ x, (MvPolynomial.eval x (MvPolynomial.monomial u a)) * f x ∂μg)
              = ∫ x, (a * (monomialMulti (n := n) (fun i => u i) x * f x)) ∂μg := by
                  simp [heval, mul_assoc]
          _ = a * (∫ x, monomialMulti (n := n) (fun i => u i) x * f x ∂μg) := by
                  simpa [mul_assoc] using (MeasureTheory.integral_const_mul a
                    (fun x : Fin n → ℝ => monomialMulti (n := n) (fun i => u i) x * f x) (μ := μg))
      simp [this, hmono (fun i => u i)]
    · intro p q hp hq
      have hInt_p :
          Integrable (fun x : Fin n → ℝ => (MvPolynomial.eval x p) * f x) μg :=
        integrable_eval_mul_L2 (n := n) (f := f) p
      have hInt_q :
          Integrable (fun x : Fin n → ℝ => (MvPolynomial.eval x q) * f x) μg :=
        integrable_eval_mul_L2 (n := n) (f := f) q
      have hEval : ∀ x : Fin n → ℝ,
          MvPolynomial.eval x (p + q) = MvPolynomial.eval x p + MvPolynomial.eval x q := by
        intro x
        simp
      calc
        (∫ x, (MvPolynomial.eval x (p + q)) * f x ∂μg)
            = ∫ x, ((MvPolynomial.eval x p) * f x + (MvPolynomial.eval x q) * f x) ∂μg := by
                simp [hEval, add_mul]
        _ = (∫ x, (MvPolynomial.eval x p) * f x ∂μg) +
              ∫ x, (MvPolynomial.eval x q) * f x ∂μg := by
                simpa using (MeasureTheory.integral_add hInt_p hInt_q)
        _ = 0 := by simp [hp, hq]

/-! #### Orthogonal complement is trivial -/

/-- The norm of the complex linear form `z x = (∑ i, x i * t i) * I` equals `|∑ i, t i * x i|`. -/
lemma norm_complex_linForm_eq_abs (t : Fin n → ℝ) (x : Fin n → ℝ) :
    ‖((∑ i : Fin n, (x i : ℂ) * (t i : ℂ)) * I : ℂ)‖ = |∑ i : Fin n, t i * x i| := by
  have h1 : (∑ i : Fin n, (x i : ℂ) * (t i : ℂ)) = (∑ i : Fin n, t i * x i : ℝ) := by
    simp [mul_comm]
  rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Integrability of `g x * cexp(i * linForm)` where `g` is integrable. -/
lemma integrable_mul_cexp_linForm (t : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ) (hg_int : Integrable g μg) :
    Integrable (fun x : Fin n → ℝ =>
        ((g x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I)) μg := by
  have hmeas :
      AEStronglyMeasurable (fun x : Fin n → ℝ =>
        ((g x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I)) μg := by
    refine AEStronglyMeasurable.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable hg_int.aestronglyMeasurable
    · refine (Measurable.aestronglyMeasurable ?_)
      refine Measurable.cexp ?_
      refine Measurable.mul ?_ measurable_const
      refine Complex.measurable_ofReal.comp ?_
      refine Finset.measurable_sum _ (fun i _ => ?_)
      exact (measurable_pi_apply i).mul measurable_const
  have hbound :
      ∀ᵐ x ∂μg,
        ‖((g x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I)‖ ≤ ‖g x‖ := by
    refine ae_of_all _ (fun x => ?_)
    have hE' : ‖cexp ((∑ i : Fin n, (x i : ℂ) * (t i : ℂ)) * I)‖ = 1 := by
      simpa [mul_assoc] using (Complex.norm_exp_ofReal_mul_I (∑ i : Fin n, x i * t i))
    calc
      ‖((g x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I)‖
          = ‖((g x : ℝ) : ℂ)‖ * ‖cexp ((∑ i : Fin n, x i * t i) * I)‖ := norm_mul _ _
      _ = ‖g x‖ * 1 := by simp [hE']
      _ ≤ ‖g x‖ := by simp
  exact MeasureTheory.Integrable.mono' hg_int.norm hmeas hbound

/-- `withDensity` of a nonnegative integrable function yields a finite measure. -/
lemma isFiniteMeasure_withDensity_nonneg_integrable
    (g : (Fin n → ℝ) → ℝ) (hg_int : Integrable g μg)
    (hg_nn : ∀ x, 0 ≤ g x) :
    IsFiniteMeasure ((μg).withDensity (fun x => ENNReal.ofReal (g x))) := by
  have hlin : (∫⁻ x, ENNReal.ofReal (g x) ∂μg) ≠ ∞ := by
    have h0 : (0 : (Fin n → ℝ) → ℝ) ≤ᵐ[μg] g := ae_of_all _ (fun x => hg_nn x)
    simpa using
      (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hg_int.1 h0).2 hg_int
  exact MeasureTheory.isFiniteMeasure_withDensity (μ := μg) hlin

/-- The normalized multivariate Hermite polynomials span a dense subspace of `L²(γⁿ)`. -/
theorem hermiteL2_dense_span :
    (Submodule.span ℝ (Set.range (hermiteL2 (n := n)))).topologicalClosure = ⊤ := by
  classical
  let K : Submodule ℝ ((Fin n → ℝ) →₂[μg] ℝ) :=
    Submodule.span ℝ (Set.range (hermiteL2 (n := n)))

  have hbot : Kᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff (p := Kᗮ)).2 ?_
    intro f hf

    have hf' : ∀ g ∈ K, ⟪g, f⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal (K := K) (v := f)).1 hf

    -- Monomial inner products vanish because monomials are in the Hermite span.
    have hmonoInner (α : Fin n → ℕ) : ⟪monomialL2 (n := n) α, f⟫_ℝ = 0 :=
      hf' _ (by
        simpa [K] using (monomialL2_mem_span_hermiteL2 (n := n) α))

    have hmono :
        ∀ α : Fin n → ℕ, (∫ x, monomialMulti (n := n) α x * f x ∂μg) = 0 := by
      intro α
      have hmon_ae :
          (monomialL2 (n := n) α : (Fin n → ℝ) → ℝ) =ᵐ[μg] monomialMulti (n := n) α :=
        MeasureTheory.MemLp.coeFn_toLp (monomialMulti_memLp_two_gaussianPi (n := n) α)
      have hInt :
          (∫ x, (monomialL2 (n := n) α x) * f x ∂μg) = 0 := by
        have h' : (∫ x, f x * (monomialL2 (n := n) α x) ∂μg) = 0 := by
          simpa [MeasureTheory.L2.inner_def] using hmonoInner α
        simpa [mul_comm, mul_left_comm, mul_assoc] using h'
      have :
          (∫ x, monomialMulti (n := n) α x * f x ∂μg) =
            ∫ x, (monomialL2 (n := n) α x) * f x ∂μg := by
        refine (MeasureTheory.integral_congr_ae ?_).symm
        filter_upwards [hmon_ae] with x hx
        simp [hx]
      simpa [this] using hInt

    have hpoly :
        ∀ p : MvPolynomial (Fin n) ℝ, (∫ x, (MvPolynomial.eval x p) * f x ∂μg) = 0 :=
      integral_mul_eval_mvPolynomial_eq_zero (n := n) (f := f) hmono

    -- Show `∫ (f:ℂ) * exp(i⟨t,x⟩) = 0` for all `t` by dominated convergence from polynomial truncations.
    have hFourier :
        ∀ t : Fin n → ℝ,
          (∫ x, (f x : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I) ∂μg) = 0 := by
      intro t
      let z : (Fin n → ℝ) → ℂ := fun x => ((∑ i : Fin n, x i * t i) : ℂ) * I
      let F : ℕ → (Fin n → ℝ) → ℂ := fun N x =>
        (f x : ℂ) * ∑ m ∈ Finset.range N, (z x) ^ m / m.factorial
      let f_lim : (Fin n → ℝ) → ℂ := fun x => (f x : ℂ) * cexp (z x)
      have hF_meas : ∀ N, AEStronglyMeasurable (F N) μg := by
        intro N
        fun_prop
      have hbound_integrable :
          Integrable (fun x : Fin n → ℝ => ‖(f x : ℂ)‖ * Real.exp |∑ i : Fin n, t i * x i|) μg :=
        integrable_abs_mul_exp_abs_linForm (n := n) f t
      have h_bound :
          ∀ N, ∀ᵐ x ∂μg, ‖F N x‖ ≤ ‖(f x : ℂ)‖ * Real.exp |∑ i : Fin n, t i * x i| := by
        intro N
        refine ae_of_all _ (fun x => ?_)
        have hsum :
            ‖∑ m ∈ Finset.range N, (z x) ^ m / m.factorial‖ ≤ Real.exp ‖z x‖ := by
          have h1 :
              ‖∑ m ∈ Finset.range N, (z x) ^ m / m.factorial‖ ≤
                ∑ m ∈ Finset.range N, ‖(z x) ^ m / m.factorial‖ := by
            simpa using
              (norm_sum_le (s := Finset.range N) (f := fun m => (z x) ^ m / m.factorial))
          have h2 :
              (∑ m ∈ Finset.range N, ‖(z x) ^ m / m.factorial‖) ≤
                ∑ m ∈ Finset.range N, ‖z x‖ ^ m / m.factorial := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            simp
          have h3 :
              (∑ m ∈ Finset.range N, ‖z x‖ ^ m / m.factorial) ≤ Real.exp ‖z x‖ :=
            Real.sum_le_exp_of_nonneg (by exact norm_nonneg _) _
          exact le_trans h1 (le_trans h2 h3)
        calc
          ‖F N x‖ = ‖(f x : ℂ)‖ * ‖∑ m ∈ Finset.range N, (z x) ^ m / m.factorial‖ := by
            simp [F]
          _ ≤ ‖(f x : ℂ)‖ * Real.exp ‖z x‖ := by
              exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
          _ = ‖(f x : ℂ)‖ * Real.exp |∑ i : Fin n, t i * x i| := by
              have hz_norm : ‖z x‖ = |∑ i : Fin n, t i * x i| := by
                simp only [z]
                exact norm_complex_linForm_eq_abs (n := n) t x
              simp [hz_norm]
      have h_lim :
          ∀ᵐ x ∂μg, Filter.Tendsto (fun N => F N x) Filter.atTop (𝓝 (f_lim x)) := by
        refine ae_of_all _ (fun x => ?_)
        have hz :
            Filter.Tendsto (fun N => ∑ m ∈ Finset.range N, (z x) ^ m / m.factorial) Filter.atTop
              (𝓝 (cexp (z x))) := by
          exact (CauSeq.tendsto_limit (f := Complex.exp' (z x))).congr (fun _ => rfl)
        simpa [F, f_lim, mul_assoc] using hz.const_mul (f x : ℂ)
      have h_tendsto :
          Filter.Tendsto (fun N => ∫ x, F N x ∂μg) Filter.atTop (𝓝 (∫ x, f_lim x ∂μg)) :=
        MeasureTheory.tendsto_integral_of_dominated_convergence
          (μ := μg) (F := F) (f := f_lim)
          (bound := fun x => ‖(f x : ℂ)‖ * Real.exp |∑ i : Fin n, t i * x i|)
          hF_meas hbound_integrable h_bound h_lim

      -- Each truncated integral is `0` since it is a finite linear combination of polynomial moments.
      have hF_zero : ∀ N, (∫ x, F N x ∂μg) = 0 := by
        intro N
        have hpow : ∀ m : ℕ, (∫ x, ((∑ i : Fin n, t i * x i) ^ m) * f x ∂μg) = 0 := by
          intro m
          have := hpoly ((linMvPoly (n := n) t) ^ m)
          simpa [eval_linMvPoly, MvPolynomial.eval_pow, mul_assoc, mul_left_comm, mul_comm] using this
        have hterm_int :
            ∀ m : ℕ, Integrable (fun x : Fin n → ℝ => (f x : ℂ) * (z x) ^ m / m.factorial) μg := by
          intro m
          have hdom :
              ∀ᵐ x ∂μg, ‖(f x : ℂ) * (z x) ^ m / m.factorial‖ ≤
                (‖(f x : ℂ)‖ * Real.exp |∑ i : Fin n, t i * x i|) := by
            refine ae_of_all _ (fun x => ?_)
            have hterm :
                ‖(z x) ^ m / m.factorial‖ ≤ Real.exp ‖z x‖ := by
              have : ‖(z x) ^ m / m.factorial‖ = ‖z x‖ ^ m / m.factorial := by
                simp
              have hle : ‖z x‖ ^ m / m.factorial ≤ Real.exp ‖z x‖ :=
                Real.pow_div_factorial_le_exp (‖z x‖) (norm_nonneg _) m
              simpa [this] using hle
            calc
              ‖(f x : ℂ) * (z x) ^ m / m.factorial‖
                  = ‖(f x : ℂ)‖ * ‖(z x) ^ m / m.factorial‖ := by
                      simp [mul_assoc, div_eq_mul_inv]
              _ ≤ ‖(f x : ℂ)‖ * Real.exp ‖z x‖ := by gcongr
              _ = ‖(f x : ℂ)‖ * Real.exp |∑ i : Fin n, t i * x i| := by
                  have hz_norm : ‖z x‖ = |∑ i : Fin n, t i * x i| := by
                    simp only [z]
                    exact norm_complex_linForm_eq_abs (n := n) t x
                  simp [hz_norm]
          have hmeas :
              AEStronglyMeasurable (fun x : Fin n → ℝ => (f x : ℂ) * (z x) ^ m / m.factorial) μg := by
            fun_prop
          refine (integrable_abs_mul_exp_abs_linForm (n := n) f t).mono' hmeas hdom

        have hterm_zero :
            ∀ m : ℕ, (∫ x, (f x : ℂ) * (z x) ^ m / m.factorial ∂μg) = 0 := by
          intro m
          let s : (Fin n → ℝ) → ℝ := fun x => ∑ i : Fin n, t i * x i
          have hs_comm : ∀ x, (∑ i : Fin n, (x i) * t i) = s x := by
            intro x
            simp [s, mul_comm]
          have hrewrite :
              (fun x : Fin n → ℝ => (f x : ℂ) * (z x) ^ m / m.factorial) =
                fun x : Fin n → ℝ =>
                  ((I : ℂ) ^ m / (m.factorial : ℂ)) * ((s x ^ m * f x : ℝ) : ℂ) := by
            funext x
            simp [z, s, mul_pow, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv]
          have hreal : (∫ x, (s x ^ m) * f x ∂μg) = 0 := by
            simpa [s] using hpow m
          have hcast :
              (∫ x, ((s x ^ m * f x : ℝ) : ℂ) ∂μg) =
                ((∫ x, (s x ^ m) * f x ∂μg : ℝ) : ℂ) := by
            simpa [mul_assoc] using
              (integral_complex_ofReal (μ := μg) (f := fun x => (s x ^ m) * f x))
          have hcast0 : (∫ x, ((s x ^ m * f x : ℝ) : ℂ) ∂μg) = 0 := by
            -- Avoid `simp` turning a product-equals-zero into a disjunction.
            calc
              (∫ x, ((s x ^ m * f x : ℝ) : ℂ) ∂μg) =
                  ((∫ x, (s x ^ m) * f x ∂μg : ℝ) : ℂ) := by
                simpa using hcast
              _ = 0 := by
                simpa using congrArg (fun r : ℝ => (r : ℂ)) hreal
          calc
            (∫ x, (f x : ℂ) * (z x) ^ m / m.factorial ∂μg) =
                ∫ x, ((I : ℂ) ^ m / (m.factorial : ℂ)) * ((s x ^ m * f x : ℝ) : ℂ) ∂μg := by
              simpa using congrArg (fun g => ∫ x, g x ∂μg) hrewrite
            _ = ((I : ℂ) ^ m / (m.factorial : ℂ)) *
                  ∫ x, ((s x ^ m * f x : ℝ) : ℂ) ∂μg := by
              simpa using
                (integral_const_mul (μ := μg) ((I : ℂ) ^ m / (m.factorial : ℂ))
                  (fun x => ((s x ^ m * f x : ℝ) : ℂ)))
            _ = 0 := by
              -- `simp` can rewrite `c * t = 0` into a disjunction; avoid that.
              rw [hcast0]
              simp

        have hsumInt :=
          MeasureTheory.integral_finsetSum (μ := μg) (s := Finset.range N)
            (f := fun m x => (f x : ℂ) * (z x) ^ m / m.factorial)
            (by
              intro m hm
              exact hterm_int m)
        have hF_as_sum :
            (fun x : Fin n → ℝ => F N x) =
              fun x : Fin n → ℝ =>
                ∑ m ∈ Finset.range N, (f x : ℂ) * (z x) ^ m / m.factorial := by
          funext x
          simp [F, Finset.mul_sum, mul_assoc, div_eq_mul_inv]
        simp [hF_as_sum, hsumInt, hterm_zero]

      have : (∫ x, f_lim x ∂μg) = 0 := by
        have h0t :
            Filter.Tendsto (fun N => ∫ x, F N x ∂μg) Filter.atTop (𝓝 (0 : ℂ)) := by
          have hEq : (fun N => ∫ x, F N x ∂μg) = fun _ : ℕ => (0 : ℂ) := by
            funext N
            exact hF_zero N
          simp [hEq]
        have hab := tendsto_nhds_unique h_tendsto h0t
        simpa using hab
      simpa [f_lim, z, mul_assoc, mul_left_comm, mul_comm] using this

    -- Equality of characteristic functions for positive/negative parts.
    let fFun : (Fin n → ℝ) → ℝ := fun x => f x
    let fpos : (Fin n → ℝ) → ℝ := fun x => max (fFun x) 0
    let fneg : (Fin n → ℝ) → ℝ := fun x => max (-fFun x) 0
    let μpos : Measure (Fin n → ℝ) := (μg).withDensity (fun x => ENNReal.ofReal (fpos x))
    let μneg : Measure (Fin n → ℝ) := (μg).withDensity (fun x => ENNReal.ofReal (fneg x))

    have hsplit : ∀ x : Fin n → ℝ, (fpos x : ℝ) - fneg x = fFun x := by
      intro x
      by_cases hx : 0 ≤ fFun x
      · simp [fpos, fneg, hx, neg_nonpos.mpr hx]
      · have hx' : fFun x ≤ 0 := le_of_not_ge hx
        simp [fpos, fneg, hx', neg_nonneg.mpr hx']

    have hIntFun : Integrable fFun μg := by
      have : MeasureTheory.MemLp fFun 2 μg := Lp.memLp f
      exact MeasureTheory.MemLp.integrable (μ := μg) (q := (2 : ℝ≥0∞)) (by norm_num) this
    have hfposInt : Integrable fpos μg := hIntFun.pos_part
    have hfnegInt : Integrable fneg μg := (hIntFun.neg).pos_part

    have hμpos : IsFiniteMeasure μpos :=
      isFiniteMeasure_withDensity_nonneg_integrable (n := n) fpos hfposInt (fun x => by simp [fpos])

    have hμneg : IsFiniteMeasure μneg :=
      isFiniteMeasure_withDensity_nonneg_integrable (n := n) fneg hfnegInt (fun x => by simp [fneg])

    have hchar : MeasureTheory.charFunDual μpos = MeasureTheory.charFunDual μneg := by
      funext L
      have hpos_lt : ∀ᵐ x ∂μg, (ENNReal.ofReal (fpos x)) < ∞ := ae_of_all _ (fun _ => by simp)
      have hneg_lt : ∀ᵐ x ∂μg, (ENNReal.ofReal (fneg x)) < ∞ := ae_of_all _ (fun _ => by simp)
      -- The linear functional `L` is determined by its coefficients on the standard basis.
      let t : Fin n → ℝ := fun i => L (fun j : Fin n => if i = j then (1 : ℝ) else 0)
      have hL : ∀ x : Fin n → ℝ, L x = ∑ i : Fin n, x i * t i := by
        intro x
        simpa [t, mul_comm, mul_left_comm, mul_assoc] using
          (LinearMap.pi_apply_eq_sum_univ (ι := Fin n) (R := ℝ) (M₂ := ℝ)
            (f := L.toLinearMap) x)
      rw [MeasureTheory.charFunDual_apply, MeasureTheory.charFunDual_apply]
      simp [μpos, μneg,
        integral_withDensity_eq_integral_toReal_smul₀
          (f_meas := (by fun_prop : AEMeasurable (fun x => ENNReal.ofReal (fpos x)) μg))
          (hf_lt_top := hpos_lt),
        integral_withDensity_eq_integral_toReal_smul₀
          (f_meas := (by fun_prop : AEMeasurable (fun x => ENNReal.ofReal (fneg x)) μg))
          (hf_lt_top := hneg_lt),
        hL]
      try simp [mul_assoc]

      have htoReal_fpos : ∀ x, (ENNReal.ofReal (fpos x)).toReal = fpos x := by
        intro x
        have hfpos0 : 0 ≤ fpos x := by
          simp [fpos]
        simpa using (ENNReal.toReal_ofReal hfpos0)
      have htoReal_fneg : ∀ x, (ENNReal.ofReal (fneg x)).toReal = fneg x := by
        intro x
        have hfneg0 : 0 ≤ fneg x := by
          simp [fneg]
        simpa using (ENNReal.toReal_ofReal hfneg0)

      have hpos_congr :
          (fun x : Fin n → ℝ =>
              (↑(ENNReal.ofReal (fpos x)).toReal : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I)) =ᵐ[μg]
            fun x : Fin n → ℝ => ((fpos x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I) := by
        refine ae_of_all _ (fun x => ?_)
        simp [htoReal_fpos x]
      have hneg_congr :
          (fun x : Fin n → ℝ =>
              (↑(ENNReal.ofReal (fneg x)).toReal : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I)) =ᵐ[μg]
            fun x : Fin n → ℝ => ((fneg x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I) := by
        refine ae_of_all _ (fun x => ?_)
        simp [htoReal_fneg x]

      -- Reduce to the vanishing Fourier integral for `fFun`.
      have h0 : (∫ x, ((fFun x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I) ∂μg) = 0 := by
        simpa using (hFourier t)
      have hcongr :
          (fun x : Fin n → ℝ =>
              (((fpos x : ℝ) : ℂ) - ((fneg x : ℝ) : ℂ)) *
                cexp ((∑ i : Fin n, x i * t i) * I)) =ᵐ[μg]
            fun x : Fin n → ℝ =>
              ((fFun x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I) := by
        refine ae_of_all _ (fun x => ?_)
        have hsplitC :
            (((fpos x : ℝ) : ℂ) - ((fneg x : ℝ) : ℂ)) = ((fFun x : ℝ) : ℂ) := by
          simpa using congrArg (fun r : ℝ => (r : ℂ)) (hsplit x)
        simp [hsplitC]
      have hdiff :
          (∫ x, (((fpos x : ℝ) : ℂ) - ((fneg x : ℝ) : ℂ)) *
                cexp ((∑ i : Fin n, x i * t i) * I) ∂μg) = 0 := by
        calc
          (∫ x, (((fpos x : ℝ) : ℂ) - ((fneg x : ℝ) : ℂ)) *
              cexp ((∑ i : Fin n, x i * t i) * I) ∂μg)
              =
              (∫ x, ((fFun x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I) ∂μg) :=
            (integral_congr_ae hcongr)
          _ = 0 := h0

      have hInt_pos :
          Integrable (fun x : Fin n → ℝ =>
              ((fpos x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I)) μg :=
        integrable_mul_cexp_linForm (n := n) t fpos hfposInt

      have hInt_neg :
          Integrable (fun x : Fin n → ℝ =>
              ((fneg x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I)) μg :=
        integrable_mul_cexp_linForm (n := n) t fneg hfnegInt

      have hdiff' :
          (∫ x,
              ((fpos x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I) -
                ((fneg x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I) ∂μg) = 0 := by
        simpa [sub_mul] using hdiff
      have hEq0 :
          (∫ x, ((fpos x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I) ∂μg) -
              (∫ x, ((fneg x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I) ∂μg) = 0 := by
        have h' := hdiff'
        rw [MeasureTheory.integral_sub hInt_pos hInt_neg] at h'
        exact h'
      have hEq :
          (∫ x, ((fpos x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I) ∂μg) =
            ∫ x, ((fneg x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I) ∂μg :=
        sub_eq_zero.mp hEq0

      let E2 : (Fin n → ℝ) → ℂ := fun x =>
        cexp ((∑ i : Fin n, (x i : ℂ) * (t i : ℂ)) * I)
      have hposE2 :
          (fun x : Fin n → ℝ => ((fpos x : ℝ) : ℂ) * E2 x) =ᵐ[μg]
            fun x : Fin n → ℝ => ((fpos x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I) := by
        refine ae_of_all _ (fun x => ?_)
        simp [E2]
      have hnegE2 :
          (fun x : Fin n → ℝ => ((fneg x : ℝ) : ℂ) * E2 x) =ᵐ[μg]
            fun x : Fin n → ℝ => ((fneg x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I) := by
        refine ae_of_all _ (fun x => ?_)
        simp [E2]
      have hEqE2 :
          (∫ x, ((fpos x : ℝ) : ℂ) * E2 x ∂μg) = ∫ x, ((fneg x : ℝ) : ℂ) * E2 x ∂μg := by
        calc
          (∫ x, ((fpos x : ℝ) : ℂ) * E2 x ∂μg) =
              (∫ x, ((fpos x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I) ∂μg) := by
            simpa using (integral_congr_ae hposE2)
          _ =
              (∫ x, ((fneg x : ℝ) : ℂ) * cexp ((∑ i : Fin n, x i * t i) * I) ∂μg) := hEq
          _ = (∫ x, ((fneg x : ℝ) : ℂ) * E2 x ∂μg) := by
            simpa using (integral_congr_ae hnegE2).symm

      have hpos_congr2 :
          (fun x : Fin n → ℝ => (↑(ENNReal.ofReal (fpos x)).toReal : ℂ) * E2 x) =ᵐ[μg]
            fun x : Fin n → ℝ => ((fpos x : ℝ) : ℂ) * E2 x := by
        refine ae_of_all _ (fun x => ?_)
        simp [E2, htoReal_fpos x]
      have hneg_congr2 :
          (fun x : Fin n → ℝ => (↑(ENNReal.ofReal (fneg x)).toReal : ℂ) * E2 x) =ᵐ[μg]
            fun x : Fin n → ℝ => ((fneg x : ℝ) : ℂ) * E2 x := by
        refine ae_of_all _ (fun x => ?_)
        simp [E2, htoReal_fneg x]

      have hGoalE2 :
          (∫ x, (↑(ENNReal.ofReal (fpos x)).toReal : ℂ) * E2 x ∂μg) =
            ∫ x, (↑(ENNReal.ofReal (fneg x)).toReal : ℂ) * E2 x ∂μg := by
        calc
          (∫ x, (↑(ENNReal.ofReal (fpos x)).toReal : ℂ) * E2 x ∂μg) =
              (∫ x, ((fpos x : ℝ) : ℂ) * E2 x ∂μg) := (integral_congr_ae hpos_congr2)
          _ = (∫ x, ((fneg x : ℝ) : ℂ) * E2 x ∂μg) := hEqE2
          _ = (∫ x, (↑(ENNReal.ofReal (fneg x)).toReal : ℂ) * E2 x ∂μg) := by
            simpa using (integral_congr_ae hneg_congr2).symm

      simpa [E2] using hGoalE2

    have : IsFiniteMeasure μpos := hμpos
    have : IsFiniteMeasure μneg := hμneg
    have hmeas : μpos = μneg :=
      MeasureTheory.Measure.ext_of_charFunDual (μ := μpos) (ν := μneg) hchar

    have hden :
        (fun x => ENNReal.ofReal (fpos x)) =ᵐ[μg] fun x => ENNReal.ofReal (fneg x) := by
      have hAePos : AEMeasurable (fun x => ENNReal.ofReal (fpos x)) μg := by fun_prop
      have hAeNeg : AEMeasurable (fun x => ENNReal.ofReal (fneg x)) μg := by fun_prop
      have := (MeasureTheory.withDensity_eq_iff_of_sigmaFinite (μ := μg) (f := fun x => ENNReal.ofReal (fpos x))
        (g := fun x => ENNReal.ofReal (fneg x)) hAePos hAeNeg).1
      simpa [μpos, μneg] using this hmeas

    have hposneg : fpos =ᵐ[μg] fneg := by
      have hpos0 : (0 : (Fin n → ℝ) → ℝ) ≤ᵐ[μg] fpos := by
        refine ae_of_all _ (fun x => ?_)
        simp [fpos]
      have hneg0 : (0 : (Fin n → ℝ) → ℝ) ≤ᵐ[μg] fneg := by
        refine ae_of_all _ (fun x => ?_)
        simp [fneg]
      filter_upwards [hden, hpos0, hneg0] with x hx hx0 hy0
      exact (ENNReal.ofReal_eq_ofReal_iff hx0 hy0).1 hx

    have hf0 : f = 0 := by
      have hzero : fFun =ᵐ[μg] (fun _ => (0 : ℝ)) := by
        filter_upwards [hposneg] with x hx
        have : (fpos x : ℝ) - fneg x = 0 := by simp [hx]
        simpa [hsplit x] using this
      refine MeasureTheory.Lp.ext (μ := μg) ?_
      filter_upwards [hzero] with x hx
      simpa [fFun] using hx

    simpa using hf0

  -- Conclude density from `Kᗮ = ⊥`.
  have hK : K.topologicalClosure = ⊤ :=
    (Submodule.topologicalClosure_eq_top_iff (K := K)).2 hbot
  exact hK

/-- Parseval's identity for the Hermite basis: `∑' α, ⟪H_α, f⟫² = ‖f‖²` for every `f ∈ L²(γⁿ)`. -/
theorem hermiteL2_parseval_unconditional (f : (Fin n → ℝ) →₂[μg] ℝ) :
    (∑' α : Fin n → ℕ, ‖⟪hermiteL2 (n := n) α, f⟫_ℝ‖ ^ 2) = ‖f‖ ^ 2 := by
  have h_dense : ⊤ ≤ (Submodule.span ℝ (Set.range (hermiteL2 (n := n)))).topologicalClosure := by
    have htop :
        (Submodule.span ℝ (Set.range (hermiteL2 (n := n)))).topologicalClosure = ⊤ :=
      hermiteL2_dense_span (n := n)
    rw [htop]
  exact hermiteL2_parseval (n := n) f h_dense

end Completeness
end
end Hermite
end Gaussian
