import PCP.Sumcheck.Basic

/-!
# Algebra of the Reed–Muller construction

This file proves algebraic identities used in the Reed–Muller decodable-PCP construction of
Dinur–Harsha–Kindler (DHK), *Polynomially low error PCPs with polyloglog n queries via modular
composition*, Section 6.3: the product lift `g₃(x,y) = g₂(x)g₂(y)` of a function `g₂`, its
behaviour at an anchor point `z₀` with `g₂(z₀) = 1`, and the identity expressing a quadratic
polynomial in the proof coordinates as a sum of the table `hat p` against `g₃`. The low-degree
test and the interpolation are not formalized here.
-/

namespace Codes
namespace ReedMuller

open scoped BigOperators

noncomputable section

variable {I K : Type*}

/--
The product lift `g₃(x,y)=g₂(x)g₂(y)` of a function `g₂`, as in item 4 of DHK's
Reed–Muller construction.
-/
def productLift [Mul K] (g : I → K) : I × I → K :=
  fun xy => g xy.1 * g xy.2

/--
Anchored product-lift identity (used in DHK Claim 6.13): if `g z₀=1`,
then `g₃(z₀,x)=g₂(x)`.
-/
theorem productLift_anchor_left [MulOneClass K]
    (g : I → K) {z0 : I} (h0 : g z0 = 1) (x : I) :
    productLift g (z0, x) = g x := by
  simp [productLift, h0]

/--
Completeness of the multiplication check of the Reed–Muller verifier for an honest product lift:
if `g z₀ = 1`, then `g₃(z₀,x) g₃(z₀,y) = g₃(x,y)`.
-/
theorem productLift_anchor_mul [CommSemiring K]
    (g : I → K) {z0 : I} (h0 : g z0 = 1) (x y : I) :
    productLift g (z0, x) * productLift g (z0, y) = productLift g (x, y) := by
  simp [productLift, h0, mul_comm]

/--
The finite table `hat p` of item 5 of DHK's Reed–Muller construction, restricted to the support
where it is nonzero.  `none` represents the anchor point `z₀`, while `some i`
represents the grid point carrying the `i`th proof coordinate.
-/
def anchoredQuadraticTable [Zero K]
    (constant : K) (lin : I → K) (quad : I × I → K) : Option I × Option I → K
  | (none, none) => constant
  | (none, some i) => lin i
  | (some _, none) => 0
  | (some i, some j) => quad (i, j)

/-- The quadratic polynomial value represented by the anchored table. -/
def anchoredQuadraticEval [Fintype I] [Semiring K]
    (constant : K) (lin : I → K) (quad : I × I → K) (sigma : I → K) : K :=
  constant + (∑ i : I, lin i * sigma i) +
    ∑ ij : I × I, quad ij * (sigma ij.1 * sigma ij.2)

/--
Algebraic core of DHK equation (6.1): summing the anchored table
`hat p` against the honest product lift `g₃(x,y)=g₂(x)g₂(y)` gives the
quadratic polynomial value on `σ`, provided the anchor evaluates to `1` and the
coordinate points evaluate to the entries of `σ`.
-/
theorem anchoredQuadraticTable_sum_productLift [Fintype I] [CommSemiring K]
    (constant : K) (lin : I → K) (quad : I × I → K)
    (g : Option I → K) (sigma : I → K)
    (h0 : g none = 1) (hsigma : ∀ i, g (some i) = sigma i) :
    (∑ xy : Option I × Option I,
      anchoredQuadraticTable constant lin quad xy * productLift g xy) =
        anchoredQuadraticEval constant lin quad sigma := by
  unfold anchoredQuadraticEval productLift
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_option]
  simp [anchoredQuadraticTable, h0, hsigma]
  rw [Fintype.sum_prod_type]

end

end ReedMuller
end Codes
