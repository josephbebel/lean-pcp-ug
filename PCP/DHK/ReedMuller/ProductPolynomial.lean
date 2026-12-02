import PCP.DHK.ReedMuller.GridInterpolation

/-!
# The product lift `g₃` in the Reed–Muller decoder

This file formalizes the polynomial-level content of the definition of `g₃` in the Reed–Muller
based decoder of Dinur–Harsha–Kindler (arXiv:1505.06362, Section 6.3, item 4 of the
construction).  If `g₂` is represented by a polynomial `P`, then `g₃(x,y) = g₂(x) g₂(y)` is
represented by the product of two renamed copies of `P`; its total degree is at most twice the
degree of `P`.  The file also proves the anchored restriction of Claim 6.13 and the
multiplication check of the verification protocol.
-/

namespace PCP.DHK
namespace ReedMuller
namespace LDE

open scoped BigOperators

noncomputable section

variable {K σ : Type*} [CommSemiring K]

/-- Polynomial representative of the product lift `g₃(x,y)=g₂(x)g₂(y)`. -/
def productPolynomial (P : MvPolynomial σ K) : MvPolynomial (σ ⊕ σ) K :=
  MvPolynomial.rename Sum.inl P * MvPolynomial.rename Sum.inr P

/-- Evaluation of the product polynomial is the product of the two evaluations. -/
theorem eval_productPolynomial (P : MvPolynomial σ K) (x y : σ → K) :
    MvPolynomial.eval (Sum.elim x y) (productPolynomial P) =
      MvPolynomial.eval x P * MvPolynomial.eval y P := by
  simp [productPolynomial, MvPolynomial.eval_rename]

/--
The product lift has total degree at most twice the degree of its source
polynomial.
-/
theorem totalDegree_productPolynomial_le (P : MvPolynomial σ K) {d : ℕ}
    (hdeg : P.totalDegree ≤ d) :
    (productPolynomial P).totalDegree ≤ 2 * d := by
  unfold productPolynomial
  calc
    (MvPolynomial.rename Sum.inl P * MvPolynomial.rename Sum.inr P).totalDegree
        ≤ (MvPolynomial.rename Sum.inl P).totalDegree +
            (MvPolynomial.rename Sum.inr P).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ d + d := by
          exact Nat.add_le_add
            ((MvPolynomial.totalDegree_rename_le Sum.inl P).trans hdeg)
            ((MvPolynomial.totalDegree_rename_le Sum.inr P).trans hdeg)
    _ = 2 * d := by ring

/--
The anchored restriction of Claim 6.13 of Dinur–Harsha–Kindler: if `P(z₀) = 1`, the product
polynomial restricts to `P` on the slice `(z₀,x)`.
-/
theorem eval_productPolynomial_anchor_left (P : MvPolynomial σ K)
    {z₀ : σ → K} (hz₀ : MvPolynomial.eval z₀ P = 1) (x : σ → K) :
    MvPolynomial.eval (Sum.elim z₀ x) (productPolynomial P) =
      MvPolynomial.eval x P := by
  rw [eval_productPolynomial, hz₀, one_mul]

/--
If `P(z₀) = 1`, the product polynomial passes the multiplication check
`g₃(z₀,x) · g₃(z₀,y) = g₃(x,y)` of the Reed–Muller verification protocol.
-/
theorem eval_productPolynomial_anchor_mul (P : MvPolynomial σ K)
    {z₀ : σ → K} (hz₀ : MvPolynomial.eval z₀ P = 1) (x y : σ → K) :
    MvPolynomial.eval (Sum.elim z₀ x) (productPolynomial P) *
        MvPolynomial.eval (Sum.elim z₀ y) (productPolynomial P) =
      MvPolynomial.eval (Sum.elim x y) (productPolynomial P) := by
  rw [eval_productPolynomial_anchor_left P hz₀ x,
    eval_productPolynomial_anchor_left P hz₀ y,
    eval_productPolynomial]

end

end LDE
end ReedMuller
end PCP.DHK
