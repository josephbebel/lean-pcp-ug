import Grassmann.BilinearForms.Phase.Polynomial

/-!
# Iterated multiplicative derivatives as affine-cube products

An iterated multiplicative derivative `Δ_{h_1} ⋯ Δ_{h_m} ψ (x)` equals the alternating
product of `ψ` (conjugated at the odd vertices) over the affine cube
`x + ω_1 h_1 + ⋯ + ω_m h_m`, `ω ∈ {0,1}^m`. The cube product `affineCubeProduct` is defined
by recursion on the list of directions. Consequently a phase has degree at most `d` if and only
if its alternating product over every cube of dimension `d + 1` is one.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Multiplicative derivatives commute on an additive commutative domain. -/
theorem multiplicativeDerivative_comm {G : Type*} [AddCommSemigroup G]
    (h k : G) (ψ : G → Circle) :
    multiplicativeDerivative h (multiplicativeDerivative k ψ) =
      multiplicativeDerivative k (multiplicativeDerivative h ψ) := by
  funext x
  simp [multiplicativeDerivative, add_assoc, add_left_comm]
  have harg : h + (x + k) = k + (x + h) := by ac_rfl
  rw [harg]
  simp only [mul_assoc]
  rw [mul_left_comm (ψ (x + h))⁻¹ (ψ x) (ψ (x + k))⁻¹]
  rw [mul_left_comm (ψ (x + k))⁻¹ (ψ x) (ψ (x + h))⁻¹]
  rw [mul_comm (ψ (x + h))⁻¹ (ψ (x + k))⁻¹]

/-- The first derivative direction can be moved outside all later derivatives. -/
theorem iteratedMultiplicativeDerivative_cons {G : Type*} [AddCommSemigroup G]
    (h : G) (hs : List G) (ψ : G → Circle) :
    iteratedMultiplicativeDerivative (h :: hs) ψ =
      multiplicativeDerivative h (iteratedMultiplicativeDerivative hs ψ) := by
  induction hs generalizing ψ with
  | nil => rfl
  | cons k ks ih =>
      simp only [iteratedMultiplicativeDerivative]
      rw [multiplicativeDerivative_comm k h]
      exact ih (multiplicativeDerivative k ψ)

/-- The alternating multiplicative product of `ψ` over the affine cube spanned at `x` by a list
of directions, defined recursively: for `h :: hs` it is the product for `hs` at `x + h` times
the inverse of the product for `hs` at `x`. -/
def affineCubeProduct {G : Type*} [Add G] : List G → (G → Circle) → G → Circle
  | [], ψ => ψ
  | h :: hs, ψ => fun x =>
      affineCubeProduct hs ψ (x + h) * (affineCubeProduct hs ψ x)⁻¹

/-- Exact affine-cube factorization of an iterated multiplicative derivative. -/
theorem iteratedMultiplicativeDerivative_eq_affineCubeProduct
    {G : Type*} [AddCommSemigroup G] (hs : List G) (ψ : G → Circle) (x : G) :
    iteratedMultiplicativeDerivative hs ψ x = affineCubeProduct hs ψ x := by
  induction hs generalizing ψ x with
  | nil => rfl
  | cons h hs ih =>
      rw [iteratedMultiplicativeDerivative_cons]
      unfold multiplicativeDerivative affineCubeProduct
      rw [ih ψ (x + h), ih ψ x]

/-- Phase degree can equivalently be stated by exact affine-cube products. -/
theorem phaseDegreeAtMost_iff_affineCubeProduct {G : Type*} [AddCommSemigroup G]
    (d : ℕ) (ψ : G → Circle) :
    PhaseDegreeAtMost d ψ ↔
      ∀ hs : List G, hs.length = d + 1 → ∀ x, affineCubeProduct hs ψ x = 1 := by
  constructor
  · intro hphase hs hlen x
    rw [← iteratedMultiplicativeDerivative_eq_affineCubeProduct]
    exact hphase hs hlen x
  · intro hcube hs hlen x
    rw [iteratedMultiplicativeDerivative_eq_affineCubeProduct]
    exact hcube hs hlen x

/-- A bounded-degree phase has trivial alternating product on every cube of dimension `d+1`. -/
theorem PhaseDegreeAtMost.affineCubeProduct_eq_one {G : Type*} [AddCommSemigroup G]
    {d : ℕ} {ψ : G → Circle} (hψ : PhaseDegreeAtMost d ψ)
    (hs : List G) (hlen : hs.length = d + 1) (x : G) :
    affineCubeProduct hs ψ x = 1 := by
  exact (phaseDegreeAtMost_iff_affineCubeProduct d ψ).mp hψ hs hlen x

end
end Grassmann.BilinearForms
