import PCP.DHK.ReedMuller.ProductPolynomial
import Codes.ReedMuller.ConstructionAlgebra
import PCP.DHK.ExternalIngredients

/-!
# Anchored quadratic checks in the Reed–Muller decoder

This file formalizes the polynomial-level content of the table `p̂` in the Reed–Muller based
decoder of Dinur–Harsha–Kindler (arXiv:1505.06362, Section 6.3, item 5 of the construction).
For a quadratic `p` produced by the initial verifier, `p̂` is a sparse table on the product
domain of `g₃` such that `∑ₓ p̂(x) g₃(x)` equals `p(σ)`.  Here `g₃` is represented by the product
polynomial of the polynomial for `g₂`, and the file proves the identity together with its zero
and nonzero consequences.
-/

namespace PCP.DHK
namespace ReedMuller
namespace LDE
open Codes.ReedMuller

open scoped BigOperators

noncomputable section

variable {K I σ : Type*} [CommSemiring K]

/-- The points indexing the table `p̂`: `none` goes to the anchor `z₀` and `some i` to the point
of proof coordinate `i`. -/
def anchoredOptionPoint (z₀ : σ → K) (point : I → σ → K) :
    Option I → σ → K
  | none => z₀
  | some i => point i

/--
The identity `∑ₓ p̂(x) g₃(x) = p(σ)` of Dinur–Harsha–Kindler, Section 6.3, in polynomial form.

If `P(z₀) = 1` and `P` takes the value `σval i` at the point of proof coordinate `i`, then the
anchored quadratic table summed against the product polynomial of `P` equals the quadratic
`constant + ∑ lin i σᵢ + ∑ quad (i,j) σᵢ σⱼ` evaluated at `σval`.
-/
theorem anchoredQuadraticTable_sum_productPolynomial [Fintype I]
    (constant : K) (lin : I → K) (quad : I × I → K)
    (P : MvPolynomial σ K)
    (z₀ : σ → K) (point : I → σ → K) (σval : I → K)
    (hz₀ : MvPolynomial.eval z₀ P = 1)
    (hσ : ∀ i : I, MvPolynomial.eval (point i) P = σval i) :
    (∑ xy : Option I × Option I,
      anchoredQuadraticTable constant lin quad xy *
        MvPolynomial.eval
          (Sum.elim
            (anchoredOptionPoint z₀ point xy.1)
            (anchoredOptionPoint z₀ point xy.2))
          (productPolynomial P)) =
      anchoredQuadraticEval constant lin quad σval := by
  classical
  let g : Option I → K :=
    fun o => MvPolynomial.eval (anchoredOptionPoint z₀ point o) P
  have hterm :
      ∀ xy : Option I × Option I,
        MvPolynomial.eval
            (Sum.elim
              (anchoredOptionPoint z₀ point xy.1)
              (anchoredOptionPoint z₀ point xy.2))
            (productPolynomial P) =
          productLift g xy := by
    intro xy
    cases xy with
    | mk x y =>
        rw [eval_productPolynomial]
        rfl
  calc
    (∑ xy : Option I × Option I,
      anchoredQuadraticTable constant lin quad xy *
        MvPolynomial.eval
          (Sum.elim
            (anchoredOptionPoint z₀ point xy.1)
            (anchoredOptionPoint z₀ point xy.2))
          (productPolynomial P))
        =
      ∑ xy : Option I × Option I,
        anchoredQuadraticTable constant lin quad xy * productLift g xy := by
          apply Finset.sum_congr rfl
          intro xy _hxy
          rw [hterm xy]
    _ = anchoredQuadraticEval constant lin quad σval := by
          exact anchoredQuadraticTable_sum_productLift
            constant lin quad g σval
            (by simpa [g, anchoredOptionPoint] using hz₀)
            (by intro i; simpa [g, anchoredOptionPoint] using hσ i)

/--
Under the hypotheses of `anchoredQuadraticTable_sum_productPolynomial`, if the quadratic vanishes
on `σval`, then `∑ₓ p̂(x) g₃(x) = 0` (the full sum checked at the end of the sumcheck).
-/
theorem anchoredQuadraticTable_sum_productPolynomial_eq_zero [Fintype I]
    (constant : K) (lin : I → K) (quad : I × I → K)
    (P : MvPolynomial σ K)
    (z₀ : σ → K) (point : I → σ → K) (σval : I → K)
    (hz₀ : MvPolynomial.eval z₀ P = 1)
    (hσ : ∀ i : I, MvPolynomial.eval (point i) P = σval i)
    (hquad : anchoredQuadraticEval constant lin quad σval = 0) :
    (∑ xy : Option I × Option I,
      anchoredQuadraticTable constant lin quad xy *
        MvPolynomial.eval
          (Sum.elim
            (anchoredOptionPoint z₀ point xy.1)
            (anchoredOptionPoint z₀ point xy.2))
          (productPolynomial P)) = 0 := by
  rw [anchoredQuadraticTable_sum_productPolynomial
    constant lin quad P z₀ point σval hz₀ hσ]
  exact hquad

/--
`anchoredQuadraticTable_sum_productPolynomial` for a quadratic given as
`ExternalIngredients.QuadraticPolynomialData`, the form produced by the initial verifier.
-/
theorem quadraticPolynomialData_sum_productPolynomial [Fintype I]
    (Q : ExternalIngredients.QuadraticPolynomialData I K)
    (P : MvPolynomial σ K)
    (z₀ : σ → K) (point : I → σ → K) (σval : I → K)
    (hz₀ : MvPolynomial.eval z₀ P = 1)
    (hσ : ∀ i : I, MvPolynomial.eval (point i) P = σval i) :
    (∑ xy : Option I × Option I,
      anchoredQuadraticTable Q.constant Q.linear Q.quadratic xy *
        MvPolynomial.eval
          (Sum.elim
            (anchoredOptionPoint z₀ point xy.1)
            (anchoredOptionPoint z₀ point xy.2))
          (productPolynomial P)) =
      Q.eval σval := by
  rw [anchoredQuadraticTable_sum_productPolynomial
    Q.constant Q.linear Q.quadratic P z₀ point σval hz₀ hσ]
  rfl

/--
If the verifier quadratic `Q` does not vanish on `σval`, then `∑ₓ p̂(x) g₃(x) ≠ 0`.  This is
the case of a quadratic violated by the proof vector in Lemma 6.16 of Dinur–Harsha–Kindler.
-/
theorem quadraticPolynomialData_sum_productPolynomial_ne_zero [Fintype I]
    (Q : ExternalIngredients.QuadraticPolynomialData I K)
    (P : MvPolynomial σ K)
    (z₀ : σ → K) (point : I → σ → K) (σval : I → K)
    (hz₀ : MvPolynomial.eval z₀ P = 1)
    (hσ : ∀ i : I, MvPolynomial.eval (point i) P = σval i)
    (hQ : Q.eval σval ≠ 0) :
    (∑ xy : Option I × Option I,
      anchoredQuadraticTable Q.constant Q.linear Q.quadratic xy *
        MvPolynomial.eval
          (Sum.elim
            (anchoredOptionPoint z₀ point xy.1)
            (anchoredOptionPoint z₀ point xy.2))
          (productPolynomial P)) ≠ 0 := by
  rw [quadraticPolynomialData_sum_productPolynomial Q P z₀ point σval hz₀ hσ]
  exact hQ

end

end LDE
end ReedMuller
end PCP.DHK
