import Boolean.Polynomial.Basic
import Slice.Fourier.ParsevalVariance
open Finset

namespace Slice

open BigOperators Real MeasureTheory Slice.Fourier

/-!
# The harmonic extension predicate

`IsHarmonicExtension f F` says that `F : (Fin n → ℝ) → ℝ` is a harmonic multilinear extension of
`f : Slice n r → ℝ` of degree at most `min r (n-r)`, in the sense of Filmus, Kindler, Mossel and
Wimmer (FKMW), *Invariance principle on the slice* (CCC 2016), Section 3.
-/


/-- **Predicate: F is a harmonic multilinear extension of f**

This structure encodes the defining properties of a harmonic extension:
1. **Agreement on slice**: F(1_S) = f(S) for all S ∈ Slice(n,r)
2. **Multilinearity**: F is affine (degree ≤ 1) in each coordinate
3. **Harmonicity**: ∑ᵢ ∂F/∂xᵢ = 0 (sum of partial derivatives vanishes)
4. **Degree bound**: F is a polynomial of degree ≤ min(r, n-r)

**Mathematical context** (FKMW Section 3):
A multilinear polynomial F : ℝⁿ → ℝ is *harmonic* if it satisfies the differential
equation ∑ᵢ ∂F/∂xᵢ = 0. Equivalently, F can be written as a polynomial in the
differences xᵢ - xⱼ only.

The harmonicity condition is needed for the invariance principle because:
- Non-harmonic functions like x₁ + ⋯ + xₙ - r vanish on the slice but not elsewhere
- Harmonic functions have the same distribution on the Gaussian slice γ_{p,q}
  as on all of Gaussian space (FKMW Lemma 3.3)

**Reference**: FKMW Definition 3.1 and Lemma 3.1. -/
structure IsHarmonicExtension {n r : ℕ} (f : Slice n r → ℝ)
    (F : (Fin n → ℝ) → ℝ) : Prop where
  /-- F agrees with f on the slice: F(indicator_S) = f(S) for all S ∈ Slice(n,r) -/
  agree_on_slice : ∀ S : Slice n r, F (fun i => if i ∈ S.1 then 1 else 0) = f S
  /-- F is multilinear: affine in each coordinate (degree ≤ 1 in each xᵢ).
      Expressed as: F(x with xᵢ = t) = (1-t)·F(x with xᵢ = 0) + t·F(x with xᵢ = 1) -/
  multilinear : ∀ (i : Fin n) (x : Fin n → ℝ) (t : ℝ),
    F (Function.update x i t) =
    (1 - t) * F (Function.update x i 0) + t * F (Function.update x i 1)
  /-- F is harmonic: sum of partial derivatives vanishes.
      For multilinear F, ∂F/∂xᵢ = F(x with xᵢ=1) - F(x with xᵢ=0), so this says
      ∑ᵢ [F(x with xᵢ=1) - F(x with xᵢ=0)] = 0 for all x. -/
  harmonic : ∀ (x : Fin n → ℝ),
    ∑ i : Fin n, (F (Function.update x i 1) - F (Function.update x i 0)) = 0
  /-- Degree bound: F is represented by a multilinear polynomial of degree ≤ min(r, n-r).

  The bound is needed for uniqueness: even for `0 < r < n` there are nonzero harmonic
  multilinear polynomials vanishing on the slice (e.g. for `n = 6, r = 2`). Dunkl's theorem
  (FKMW Lemma 3.1) gives existence and uniqueness with this degree bound. -/
  degree_le : ∃ p : Boolean.MultilinearPoly n,
    Boolean.MultilinearPoly.hasDegreeAtMost p (min r (n - r)) ∧ ∀ x, p.eval x = F x

/-- **Degree bound for harmonic extension**: the number `min(r, n-r)`, which bounds the degree of
the harmonic extension of any `f : Slice(n,r) → ℝ` (FKMW Lemma 3.1). It does not depend on `f`. -/
noncomputable def harmonicExtensionDegree {n r : ℕ} (_f : Slice n r → ℝ) : ℕ :=
  min r (n - r)

end Slice
