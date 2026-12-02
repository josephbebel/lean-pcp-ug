import Gaussian.Hermite.Multi.MulIntegrable
import Gaussian.Hermite.Multi.Integrable
import Gaussian.Hermite.Multi.Index
import Gaussian.Hermite.Multi.Orthogonal
import Boolean.Polynomial.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
open Finset

/-!
# Gaussian Parseval identity for multilinear polynomials

For the standard Gaussian measure `γⁿ`, the multilinear monomials
`x ↦ ∏ i∈S, x i` form an orthonormal family (because each coordinate has mean `0` and
variance `1`, and coordinates are independent). Consequently, the Gaussian `L²` norm
of a multilinear polynomial `p.eval` is exactly the sum of squares of its coefficients.

The orthogonality statement is derived from the orthogonality of multivariate Hermite
polynomials (`Gaussian.Hermite.Multi.Orthogonal`): the monomial `∏ i∈S, x i` is the Hermite
polynomial with the `0/1` multi-index of `S`.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

namespace Multilinear
open Boolean

open scoped BigOperators
open _root_.MeasureTheory

variable {n : ℕ}

/-! ### Basic integrability lemmas -/

lemma integrable_monomial (S : Finset (Fin n)) :
    Integrable (fun x : Fin n → ℝ => ∏ i ∈ S, x i) (gaussianPi n) := by
  -- A multilinear monomial is a multivariate Hermite polynomial with a 0/1 multi-index.
  have hfun :
      (fun x : Fin n → ℝ => ∏ i ∈ S, x i) =
        fun x : Fin n → ℝ => hermiteMulti (n := n) (setIndex (n := n) S) x := by
    funext x
    simp [hermiteMulti_setIndex]
  simpa [hfun] using
    (hermiteMulti_integrable_gaussianPi (n := n) (setIndex (n := n) S))

lemma integrable_eval (p : MultilinearPoly n) :
    Integrable (fun x : Fin n → ℝ => p.eval x) (gaussianPi n) := by
  classical
  unfold MultilinearPoly.eval
  simpa using (MeasureTheory.integrable_finsetSum
    (s := (Finset.univ : Finset (Finset (Fin n))))
    (f := fun (S : Finset (Fin n)) (x : Fin n → ℝ) => p.coeff S * ∏ i ∈ S, x i)
    (fun S hS =>
      by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (integrable_monomial (n := n) S).const_mul (p.coeff S)))

lemma integrable_monomial_mul_monomial (S T : Finset (Fin n)) :
    Integrable (fun x : Fin n → ℝ => (∏ i ∈ S, x i) * (∏ i ∈ T, x i)) (gaussianPi n) := by
  -- A product of monomials is a product of Hermite polynomials with 0/1 multi-indices.
  have hInt0 :
      Integrable
          (fun x : Fin n → ℝ =>
            hermiteMulti (n := n) (setIndex (n := n) S) x *
              hermiteMulti (n := n) (setIndex (n := n) T) x)
          (gaussianPi n) := by
    simpa [gaussianPi] using
      (hermiteMulti_mul_integrable_gaussianPi (n := n)
        (setIndex (n := n) S) (setIndex (n := n) T))
  simpa [hermiteMulti_setIndex, mul_assoc, mul_left_comm, mul_comm] using hInt0

lemma integrable_eval_mul_eval (p q : MultilinearPoly n) :
    Integrable (fun x : Fin n → ℝ => p.eval x * q.eval x) (gaussianPi n) := by
  classical
  -- Expand `eval` into a finite sum of monomials and use termwise integrability.
  unfold MultilinearPoly.eval
  set s : Finset (Finset (Fin n)) := Finset.univ
  have h_expand :
      (fun x : Fin n → ℝ =>
          (∑ S ∈ s, p.coeff S * ∏ i ∈ S, x i) *
            (∑ T ∈ s, q.coeff T * ∏ i ∈ T, x i)) =
        fun x : Fin n → ℝ =>
          ∑ S ∈ s, ∑ T ∈ s,
            (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i) := by
    funext x
    simpa [s, mul_assoc, mul_left_comm, mul_comm] using
      (Finset.sum_mul_sum s s
        (fun S : Finset (Fin n) => p.coeff S * ∏ i ∈ S, x i)
        (fun T : Finset (Fin n) => q.coeff T * ∏ i ∈ T, x i))
  -- Reduce to integrability of the double sum.
  have hRHS :
      Integrable
          (fun x : Fin n → ℝ =>
            ∑ S ∈ s, ∑ T ∈ s,
              (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i))
          (gaussianPi n) := by
    -- Outer sum over `S`.
    refine MeasureTheory.integrable_finsetSum (μ := gaussianPi n) (s := s) (f := fun S x =>
      ∑ T ∈ s, (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i)) ?_
    intro S hS
    -- Inner sum over `T`.
    refine MeasureTheory.integrable_finsetSum (μ := gaussianPi n) (s := s) (f := fun T x =>
      (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i)) ?_
    intro T hT
    -- Each term is a constant multiple of a product of monomials.
    have hmono : Integrable (fun x : Fin n → ℝ =>
        (∏ i ∈ S, x i) * (∏ i ∈ T, x i)) (gaussianPi n) :=
      integrable_monomial_mul_monomial (n := n) S T
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      hmono.const_mul (p.coeff S * q.coeff T)
  simpa [h_expand] using hRHS


lemma prod_factorial_setIndex (S : Finset (Fin n)) :
    (∏ i : Fin n, (((setIndex (n := n) S) i).factorial : ℝ)) = 1 := by
  classical
  refine Finset.prod_eq_one ?_
  intro i _
  by_cases hi : i ∈ S <;> simp [setIndex, hi]

lemma setIndex_inj {S T : Finset (Fin n)} :
    setIndex (n := n) S = setIndex (n := n) T ↔ S = T := by
  classical
  constructor
  · intro h
    ext i
    have := congrArg (fun f => f i) h
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [setIndex, hiS, hiT] at this ⊢
  · intro h
    simp [h]

/-- Orthonormality of multilinear monomials under `γⁿ`:
`E[x^S x^T] = 1` if `S = T` and `0` otherwise. -/
lemma gaussianMean_monomial_mul_monomial (S T : Finset (Fin n)) :
    gaussianMean n (fun x => (∏ i ∈ S, x i) * (∏ i ∈ T, x i)) = if S = T then 1 else 0 := by
  classical
  -- Rewrite both monomials as Hermite polynomials with 0/1 multi-indices.
  have h_ortho :=
    hermiteMulti_orthogonal (n := n) (setIndex (n := n) S) (setIndex (n := n) T)
  -- Convert the orthogonality statement to the `Measure.pi` form used by `gaussianMean`.
  have h_ortho' :
    (∫ x : Fin n → ℝ,
        hermiteMulti (n := n) (setIndex (n := n) S) x *
          hermiteMulti (n := n) (setIndex (n := n) T) x ∂
            (Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) =
        if setIndex (n := n) S = setIndex (n := n) T then
          ∏ i : Fin n, (((setIndex (n := n) S) i).factorial : ℝ) else 0 := by
    change (∫ x : Fin n → ℝ,
        hermiteMulti (n := n) (setIndex (n := n) S) x *
          hermiteMulti (n := n) (setIndex (n := n) T) x ∂gaussianPi n) =
      if setIndex (n := n) S = setIndex (n := n) T then
        ∏ i : Fin n, (((setIndex (n := n) S) i).factorial : ℝ) else 0
    exact h_ortho
  -- Rewrite the integrand and finish by cases on `S = T`.
  unfold gaussianMean
  have hL :
      (fun x : Fin n → ℝ => (∏ i ∈ S, x i) * (∏ i ∈ T, x i)) =
        fun x => hermiteMulti (n := n) (setIndex (n := n) S) x *
          hermiteMulti (n := n) (setIndex (n := n) T) x := by
    funext x
    simp [hermiteMulti_setIndex]
  rw [hL]
  by_cases hST : S = T
  · subst hST
    -- Diagonal: integral equals the factorial product, which is `1` for 0/1 indices.
    have : setIndex (n := n) S = setIndex (n := n) S := rfl
    have h1 : (∏ i : Fin n, (((setIndex (n := n) S) i).factorial : ℝ)) = 1 :=
      prod_factorial_setIndex (n := n) S
    simp only [ite_true]
    change (∫ x : Fin n → ℝ,
      hermiteMulti (n := n) (setIndex (n := n) S) x *
        hermiteMulti (n := n) (setIndex (n := n) S) x ∂
          (Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) = 1
    simpa [this, h1]
      using (h_ortho' : _)
  · -- Off-diagonal: integral is `0`.
    have hneq : setIndex (n := n) S ≠ setIndex (n := n) T := by
      intro h
      exact hST ((setIndex_inj (n := n)).1 h)
    simp only [ite_eq_right hST]
    change (∫ x : Fin n → ℝ,
      hermiteMulti (n := n) (setIndex (n := n) S) x *
        hermiteMulti (n := n) (setIndex (n := n) T) x ∂
          (Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) = 0
    simpa [hST, hneq] using (h_ortho' : _)

/-- Gaussian Parseval identity: `E[p(X)²] = ∑_S p̂(S)²` for a multilinear polynomial `p`. -/
lemma gaussianMean_eval_sq (p : MultilinearPoly n) :
    gaussianMean n (fun x => (p.eval x) * (p.eval x)) =
      ∑ S : Finset (Fin n), (p.coeff S) * (p.coeff S) := by
  classical
  let μ : Measure (Fin n → ℝ) := gaussianPi n
  unfold Gaussian.gaussianMean _root_.gaussianMean
  simp only
  unfold MultilinearPoly.eval
  change
    (∫ x : Fin n → ℝ,
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))), p.coeff S * ∏ i ∈ S, x i) *
          (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))), p.coeff T * ∏ i ∈ T, x i) ∂μ) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))), p.coeff S * p.coeff S
  -- Expand the product of sums inside the integrand.
  set s : Finset (Finset (Fin n)) := Finset.univ
  have h_expand :
      (fun x : Fin n → ℝ =>
          (∑ S ∈ s, p.coeff S * ∏ i ∈ S, x i) *
            (∑ T ∈ s, p.coeff T * ∏ i ∈ T, x i)) =
        fun x : Fin n → ℝ =>
          ∑ S ∈ s, ∑ T ∈ s,
            (p.coeff S * ∏ i ∈ S, x i) * (p.coeff T * ∏ i ∈ T, x i) := by
    funext x
    simpa [s, mul_assoc, mul_left_comm, mul_comm] using
      (Finset.sum_mul_sum s s
        (fun S : Finset (Fin n) => p.coeff S * ∏ i ∈ S, x i)
        (fun T : Finset (Fin n) => p.coeff T * ∏ i ∈ T, x i))
  have h_expand_int :
      (∫ x : Fin n → ℝ,
          (∑ S ∈ s, p.coeff S * ∏ i ∈ S, x i) *
            (∑ T ∈ s, p.coeff T * ∏ i ∈ T, x i) ∂μ) =
        ∫ x : Fin n → ℝ,
          (∑ S ∈ s, ∑ T ∈ s,
            (p.coeff S * ∏ i ∈ S, x i) * (p.coeff T * ∏ i ∈ T, x i)) ∂μ := by
    simpa using congrArg (fun f => ∫ x : Fin n → ℝ, f x ∂μ) h_expand
  rw [h_expand_int]
  -- Push the integral through the outer sum.
  rw [MeasureTheory.integral_finsetSum (G := ℝ) (μ := μ) (s := s)]
  · -- Expand each remaining integral into a sum of integrals over `T`.
    have h_term_integrable (S T : Finset (Fin n)) :
        Integrable
            (fun x : Fin n → ℝ =>
              (p.coeff S * ∏ i ∈ S, x i) * (p.coeff T * ∏ i ∈ T, x i)) μ := by
      have hInt0 :
          Integrable
              (fun x : Fin n → ℝ =>
                hermiteMulti (n := n) (setIndex (n := n) S) x *
                  hermiteMulti (n := n) (setIndex (n := n) T) x) μ := by
        simpa [μ] using
          (hermiteMulti_mul_integrable_gaussianPi (n := n)
            (setIndex (n := n) S) (setIndex (n := n) T))
      have hInt1 :
          Integrable
              (fun x : Fin n → ℝ => (∏ i ∈ S, x i) * (∏ i ∈ T, x i)) μ := by
        simpa [hermiteMulti_setIndex, mul_assoc, mul_left_comm, mul_comm] using hInt0
      have : (fun x : Fin n → ℝ =>
          (p.coeff S * ∏ i ∈ S, x i) * (p.coeff T * ∏ i ∈ T, x i)) =
          fun x : Fin n → ℝ => (p.coeff S * p.coeff T) * ((∏ i ∈ S, x i) * (∏ i ∈ T, x i)) := by
        funext x
        ring
      simpa [this, mul_assoc, mul_left_comm, mul_comm] using
        (hInt1.const_mul (p.coeff S * p.coeff T))
    -- Push the inner integral through the inner sum for each outer index.
    have h_inner (S : Finset (Fin n)) :
        (∫ x : Fin n → ℝ,
            ∑ T ∈ s,
              (p.coeff S * ∏ i ∈ S, x i) * (p.coeff T * ∏ i ∈ T, x i) ∂μ) =
          ∑ T ∈ s,
            ∫ x : Fin n → ℝ,
              (p.coeff S * ∏ i ∈ S, x i) * (p.coeff T * ∏ i ∈ T, x i) ∂μ := by
      simpa using
        (MeasureTheory.integral_finsetSum (G := ℝ) (μ := μ) (s := s)
          (f := fun T (x : Fin n → ℝ) =>
            (p.coeff S * ∏ i ∈ S, x i) * (p.coeff T * ∏ i ∈ T, x i))
          (hf := by
            intro T _
            exact h_term_integrable S T))
    have h_double :
        (∑ S ∈ s,
            ∫ x : Fin n → ℝ,
              ∑ T ∈ s,
                (p.coeff S * ∏ i ∈ S, x i) * (p.coeff T * ∏ i ∈ T, x i) ∂μ) =
          ∑ S ∈ s, ∑ T ∈ s,
            ∫ x : Fin n → ℝ,
              (p.coeff S * ∏ i ∈ S, x i) * (p.coeff T * ∏ i ∈ T, x i) ∂μ := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      simp [h_inner S]
    rw [h_double]
    -- Evaluate the integral of monomial products and collapse to the diagonal.
    have h_monomInt (S T : Finset (Fin n)) :
        (∫ x : Fin n → ℝ, (∏ i ∈ S, x i) * (∏ i ∈ T, x i) ∂μ) =
          if S = T then 1 else 0 := by
      change gaussianMean n (fun x : Fin n → ℝ => (∏ i ∈ S, x i) * (∏ i ∈ T, x i)) =
        if S = T then 1 else 0
      exact gaussianMean_monomial_mul_monomial (n := n) S T
    have h_integral (S T : Finset (Fin n)) :
        (∫ x : Fin n → ℝ,
            (p.coeff S * ∏ i ∈ S, x i) * (p.coeff T * ∏ i ∈ T, x i) ∂μ) =
          if S = T then p.coeff S * p.coeff T else 0 := by
      have hrewrite :
          (fun x : Fin n → ℝ =>
              (p.coeff S * ∏ i ∈ S, x i) * (p.coeff T * ∏ i ∈ T, x i)) =
            fun x : Fin n → ℝ =>
              (∏ i ∈ S, x i) * ((∏ i ∈ T, x i) * (p.coeff S * p.coeff T)) := by
        funext x
        ring
      rw [hrewrite]
      have hrewrite' :
          (fun x : Fin n → ℝ => (∏ i ∈ S, x i) * ((∏ i ∈ T, x i) * (p.coeff S * p.coeff T))) =
            fun x : Fin n → ℝ => ((∏ i ∈ S, x i) * (∏ i ∈ T, x i)) * (p.coeff S * p.coeff T) := by
        funext x
        ring
      rw [hrewrite']
      rw [MeasureTheory.integral_mul_const (μ := μ) (r := p.coeff S * p.coeff T)
            (f := fun x : Fin n → ℝ => (∏ i ∈ S, x i) * (∏ i ∈ T, x i))]
      -- Use monomial orthogonality and simplify.
      by_cases hST : S = T <;> simp [h_monomInt, hST]
    -- Rewrite the double sum of integrals using `h_integral`, then collapse to the diagonal.
    have h_rewrite :
        (∑ S ∈ s, ∑ T ∈ s,
            ∫ x : Fin n → ℝ,
              (p.coeff S * ∏ i ∈ S, x i) * (p.coeff T * ∏ i ∈ T, x i) ∂μ) =
          ∑ S ∈ s, ∑ T ∈ s, (if S = T then p.coeff S * p.coeff T else 0) := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      refine Finset.sum_congr rfl ?_
      intro T hT
      simp [h_integral S T]
    rw [h_rewrite]
    -- Inner sum: only the `T = S` term survives.
    have h_inner_diag (S : Finset (Fin n)) :
        (∑ T ∈ s, (if S = T then p.coeff S * p.coeff T else 0)) = p.coeff S * p.coeff S := by
      have hSmem : S ∈ s := by simp [s]
      have :
          (∑ T ∈ s, (if S = T then p.coeff S * p.coeff T else 0)) =
            ∑ T ∈ s, (if T = S then p.coeff S * p.coeff T else 0) := by
        refine Finset.sum_congr rfl ?_
        intro T hT
        by_cases hTS : T = S
        · subst hTS; simp
        · have hST : S ≠ T := by simpa [eq_comm] using hTS
          simp [hTS, hST]
      rw [this]
      classical
      refine (Finset.sum_eq_single_of_mem S hSmem ?_).trans ?_
      · intro T hT hTS
        simp [hTS]
      · simp
    refine Finset.sum_congr rfl ?_
    intro S hS
    simp [h_inner_diag S]
  · -- Integrability of each inner sum over `T`.
    intro S _
    refine MeasureTheory.integrable_finsetSum (s := s) ?_
    intro T _
    have hInt0 :
        Integrable
            (fun x : Fin n → ℝ =>
              hermiteMulti (n := n) (setIndex (n := n) S) x *
                hermiteMulti (n := n) (setIndex (n := n) T) x) μ := by
      simpa [μ] using
        (hermiteMulti_mul_integrable_gaussianPi (n := n)
          (setIndex (n := n) S) (setIndex (n := n) T))
    have hInt1 :
        Integrable
            (fun x : Fin n → ℝ => (∏ i ∈ S, x i) * (∏ i ∈ T, x i)) μ := by
      simpa [hermiteMulti_setIndex, mul_assoc, mul_left_comm, mul_comm] using hInt0
    have : (fun x : Fin n → ℝ =>
        (p.coeff S * ∏ i ∈ S, x i) * (p.coeff T * ∏ i ∈ T, x i)) =
        fun x : Fin n → ℝ => (p.coeff S * p.coeff T) * ((∏ i ∈ S, x i) * (∏ i ∈ T, x i)) := by
      funext x
      ring
    simpa [this, mul_assoc, mul_left_comm, mul_comm] using
      (hInt1.const_mul (p.coeff S * p.coeff T))

/-- Gaussian Parseval identity, bilinear form: `E[p(X) q(X)] = ∑_S p̂(S) q̂(S)` for multilinear
polynomials `p, q`. -/
lemma gaussianMean_eval_mul (p q : MultilinearPoly n) :
    gaussianMean n (fun x => (p.eval x) * (q.eval x)) =
      ∑ S : Finset (Fin n), (p.coeff S) * (q.coeff S) := by
  classical
  let μ : Measure (Fin n → ℝ) := gaussianPi n
  unfold Gaussian.gaussianMean _root_.gaussianMean
  simp only
  unfold MultilinearPoly.eval
  change
    (∫ x : Fin n → ℝ,
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))), p.coeff S * ∏ i ∈ S, x i) *
          (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))), q.coeff T * ∏ i ∈ T, x i) ∂μ) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))), p.coeff S * q.coeff S
  set s : Finset (Finset (Fin n)) := Finset.univ
  have h_expand :
      (fun x : Fin n → ℝ =>
          (∑ S ∈ s, p.coeff S * ∏ i ∈ S, x i) *
            (∑ T ∈ s, q.coeff T * ∏ i ∈ T, x i)) =
        fun x : Fin n → ℝ =>
          ∑ S ∈ s, ∑ T ∈ s,
            (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i) := by
    funext x
    simpa [s, mul_assoc, mul_left_comm, mul_comm] using
      (Finset.sum_mul_sum s s
        (fun S : Finset (Fin n) => p.coeff S * ∏ i ∈ S, x i)
        (fun T : Finset (Fin n) => q.coeff T * ∏ i ∈ T, x i))
  have h_expand_int :
      (∫ x : Fin n → ℝ,
          (∑ S ∈ s, p.coeff S * ∏ i ∈ S, x i) *
            (∑ T ∈ s, q.coeff T * ∏ i ∈ T, x i) ∂μ) =
        ∫ x : Fin n → ℝ,
          (∑ S ∈ s, ∑ T ∈ s,
            (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i)) ∂μ := by
    simpa using congrArg (fun f => ∫ x : Fin n → ℝ, f x ∂μ) h_expand
  rw [h_expand_int]
  rw [MeasureTheory.integral_finsetSum (G := ℝ) (μ := μ) (s := s)]
  · -- Push the integral through the inner sum.
    have h_term_integrable (S T : Finset (Fin n)) :
        Integrable
            (fun x : Fin n → ℝ =>
              (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i)) μ := by
      have hInt0 :
          Integrable
              (fun x : Fin n → ℝ =>
                hermiteMulti (n := n) (setIndex (n := n) S) x *
                  hermiteMulti (n := n) (setIndex (n := n) T) x) μ := by
        simpa [μ] using
          (hermiteMulti_mul_integrable_gaussianPi (n := n)
            (setIndex (n := n) S) (setIndex (n := n) T))
      have hInt1 :
          Integrable
              (fun x : Fin n → ℝ => (∏ i ∈ S, x i) * (∏ i ∈ T, x i)) μ := by
        simpa [hermiteMulti_setIndex, mul_assoc, mul_left_comm, mul_comm] using hInt0
      have : (fun x : Fin n → ℝ =>
          (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i)) =
          fun x : Fin n → ℝ => (p.coeff S * q.coeff T) * ((∏ i ∈ S, x i) * (∏ i ∈ T, x i)) := by
        funext x
        ring
      simpa [this, mul_assoc, mul_left_comm, mul_comm] using
        (hInt1.const_mul (p.coeff S * q.coeff T))
    have h_inner (S : Finset (Fin n)) :
        (∫ x : Fin n → ℝ,
            ∑ T ∈ s,
              (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i) ∂μ) =
          ∑ T ∈ s,
            ∫ x : Fin n → ℝ,
              (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i) ∂μ := by
      simpa using
        (MeasureTheory.integral_finsetSum (G := ℝ) (μ := μ) (s := s)
          (f := fun T (x : Fin n → ℝ) =>
            (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i))
          (hf := by
            intro T _
            exact h_term_integrable S T))
    have h_double :
        (∑ S ∈ s,
            ∫ x : Fin n → ℝ,
              ∑ T ∈ s,
                (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i) ∂μ) =
          ∑ S ∈ s, ∑ T ∈ s,
            ∫ x : Fin n → ℝ,
              (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i) ∂μ := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      simp [h_inner S]
    rw [h_double]
    have h_monomInt (S T : Finset (Fin n)) :
        (∫ x : Fin n → ℝ, (∏ i ∈ S, x i) * (∏ i ∈ T, x i) ∂μ) =
          if S = T then 1 else 0 := by
      change gaussianMean n (fun x : Fin n → ℝ => (∏ i ∈ S, x i) * (∏ i ∈ T, x i)) =
        if S = T then 1 else 0
      exact gaussianMean_monomial_mul_monomial (n := n) S T
    have h_integral (S T : Finset (Fin n)) :
        (∫ x : Fin n → ℝ,
            (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i) ∂μ) =
          if S = T then p.coeff S * q.coeff T else 0 := by
      have hrewrite :
          (fun x : Fin n → ℝ =>
              (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i)) =
            fun x : Fin n → ℝ =>
              ((∏ i ∈ S, x i) * (∏ i ∈ T, x i)) * (p.coeff S * q.coeff T) := by
        funext x
        ring
      rw [hrewrite]
      rw [MeasureTheory.integral_mul_const (μ := μ) (r := p.coeff S * q.coeff T)
            (f := fun x : Fin n → ℝ => (∏ i ∈ S, x i) * (∏ i ∈ T, x i))]
      by_cases hST : S = T <;> simp [h_monomInt, hST]
    have h_rewrite :
        (∑ S ∈ s, ∑ T ∈ s,
            ∫ x : Fin n → ℝ,
              (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i) ∂μ) =
          ∑ S ∈ s, ∑ T ∈ s, (if S = T then p.coeff S * q.coeff T else 0) := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      refine Finset.sum_congr rfl ?_
      intro T hT
      simp [h_integral S T]
    rw [h_rewrite]
    have h_inner_diag (S : Finset (Fin n)) :
        (∑ T ∈ s, (if S = T then p.coeff S * q.coeff T else 0)) = p.coeff S * q.coeff S := by
      have hSmem : S ∈ s := by simp [s]
      have :
          (∑ T ∈ s, (if S = T then p.coeff S * q.coeff T else 0)) =
            ∑ T ∈ s, (if T = S then p.coeff S * q.coeff T else 0) := by
        refine Finset.sum_congr rfl ?_
        intro T hT
        by_cases hTS : T = S
        · subst hTS; simp
        · have hST : S ≠ T := by simpa [eq_comm] using hTS
          simp [hTS, hST]
      rw [this]
      classical
      refine (Finset.sum_eq_single_of_mem S hSmem ?_).trans ?_
      · intro T hT hTS
        simp [hTS]
      · simp
    refine Finset.sum_congr rfl ?_
    intro S hS
    simp [h_inner_diag S]
  · -- Integrability for the outer sum: each inner sum is integrable.
    intro S _
    refine MeasureTheory.integrable_finsetSum (s := s) ?_
    intro T _
    have hInt0 :
        Integrable
            (fun x : Fin n → ℝ =>
              hermiteMulti (n := n) (setIndex (n := n) S) x *
                hermiteMulti (n := n) (setIndex (n := n) T) x) μ := by
      simpa [μ] using
        (hermiteMulti_mul_integrable_gaussianPi (n := n)
          (setIndex (n := n) S) (setIndex (n := n) T))
    have hInt1 :
        Integrable
            (fun x : Fin n → ℝ => (∏ i ∈ S, x i) * (∏ i ∈ T, x i)) μ := by
      simpa [hermiteMulti_setIndex, mul_assoc, mul_left_comm, mul_comm] using hInt0
    have : (fun x : Fin n → ℝ =>
        (p.coeff S * ∏ i ∈ S, x i) * (q.coeff T * ∏ i ∈ T, x i)) =
        fun x : Fin n → ℝ => (p.coeff S * q.coeff T) * ((∏ i ∈ S, x i) * (∏ i ∈ T, x i)) := by
      funext x
      ring
    simpa [this, mul_assoc, mul_left_comm, mul_comm] using
      (hInt1.const_mul (p.coeff S * q.coeff T))

end Multilinear

end Gaussian
