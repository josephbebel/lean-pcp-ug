import PCP.BGHSV04.Structured.Neighbor
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# §6.2: the assignment-validity polynomial

The paper identifies `{0,1}⁴` with the span of the first four basis vectors of the
characteristic-two field `F`. This file defines the product `ψ₀(z) = ∏_v (z - v)` over that
embedded set (not over the scalars `{0,1}`), and proves that its roots are exactly the embedded
assignments and that its degree is `2⁴`. It is the first component of `ψ'`.
-/

namespace PCP.BGHSV04
section

open scoped BigOperators

noncomputable section

/-- The embedded assignment set: the `2⁴` elements of `F` spanned over `𝔽₂` by the first four
basis vectors of `b`. -/
def structuredAssignmentCarrier
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : 4 ≤ f) : Set F :=
  Set.range (fun v : Fin 4 → ZMod 2 =>
    structuredBinaryBlockEmbedding b hh (m := 1) v 0)

/-- The assignment-validity polynomial `ψ₀(z) = ∏_v (z - v)`, the product over the embedded
assignment set `structuredAssignmentCarrier`. -/
def structuredAssignmentPolynomial
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : 4 ≤ f) : Polynomial F :=
  ∏ v : Fin 4 → ZMod 2,
    (Polynomial.X - Polynomial.C
      (structuredBinaryBlockEmbedding b hh (m := 1) v 0))

/-- The assignment-validity polynomial has degree `2⁴`, the number of embedded assignments: it is
a product of one degree-one factor for each of them. This is the degree of `ψ₀` in §6.2. -/
theorem natDegree_structuredAssignmentPolynomial_eq_card
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : 4 ≤ f) :
    (structuredAssignmentPolynomial b hh).natDegree = Fintype.card (Fin 4 → ZMod 2) := by
  classical
  rw [structuredAssignmentPolynomial, Polynomial.natDegree_prod]
  · simp
  · intro v hv
    exact Polynomial.X_sub_C_ne_zero _

/-- The roots of the assignment-validity polynomial are exactly the embedded assignments. -/
theorem eval_structuredAssignmentPolynomial
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : 4 ≤ f) (z : F) :
    (structuredAssignmentPolynomial b hh).eval z = 0 ↔
      z ∈ structuredAssignmentCarrier b hh := by
  classical
  rw [structuredAssignmentPolynomial, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨v, _, hv⟩
    exact ⟨v, (sub_eq_zero.mp hv).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, Finset.mem_univ _, sub_self _⟩

end

end
end PCP.BGHSV04
