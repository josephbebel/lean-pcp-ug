import Mathlib

/-!
# Friedgut: the `p`-biased cube and intersecting families

Definitions for the formalization of Friedgut, *On the measure of intersecting families, uniqueness
and stability* (Combinatorica 2008): the product measure `μ_p`, its expectation and inner product,
the skewed characters `χ_S` and Fourier coefficients, and `t`-intersecting families, up-sets and
`t`-umvirates. Points of `{0,1}^n` are subsets `x : Finset (Fin n)` (characteristic vectors);
functions on the cube are `f : Finset (Fin n) → ℝ`; families are `Finset (Finset (Fin n))`. `p` is
the bias and `q = 1 - p`.
-/

open Finset

namespace Boolean.Friedgut

noncomputable section

variable {n : ℕ}

/-- The `μ_p` mass `p^{|x|} q^{n-|x|}` of a point. -/
def pointMass (p : ℝ) (x : Finset (Fin n)) : ℝ := p ^ x.card * (1 - p) ^ (n - x.card)

/-- Expectation under `μ_p`. -/
def expect (p : ℝ) (f : Finset (Fin n) → ℝ) : ℝ := ∑ x, pointMass p x * f x

/-- The `μ_p` inner product. -/
def inner' (p : ℝ) (f g : Finset (Fin n) → ℝ) : ℝ := expect p (fun x => f x * g x)

/-- The measure `μ_p` of a family. -/
def muP (p : ℝ) (F : Finset (Finset (Fin n))) : ℝ := ∑ x ∈ F, pointMass p x

/-- Characteristic function of a family. -/
def indicator' (F : Finset (Finset (Fin n))) : Finset (Fin n) → ℝ :=
  fun x => if x ∈ F then 1 else 0

/-- The skewed character `χ_S` (orthonormal for `μ_p`): `√(p/q)` at `x_i = 0`, `-√(q/p)` at
`x_i = 1`. -/
def chi (p : ℝ) (S : Finset (Fin n)) (x : Finset (Fin n)) : ℝ :=
  ∏ i ∈ S, (if i ∈ x then -Real.sqrt ((1 - p) / p) else Real.sqrt (p / (1 - p)))

/-- Fourier coefficient `f̂(S) = ⟨f, χ_S⟩`. -/
def fhat (p : ℝ) (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : ℝ :=
  inner' p f (chi p S)

/-- Every two members of `F` share at least `t` elements. -/
def IsTIntersecting (t : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, t ≤ (A ∩ B).card

/-- `F` is an up-set. -/
def IsUpset (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F

/-- A `t`-umvirate: all sets containing a fixed `t`-set. -/
def IsUmvirate (t : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∃ T : Finset (Fin n), T.card = t ∧ F = univ.filter (fun x => T ⊆ x)

end

end Boolean.Friedgut
