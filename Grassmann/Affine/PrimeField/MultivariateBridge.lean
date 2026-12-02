import Grassmann.Affine.FiniteDifference.PolynomialBridge
import Grassmann.Affine.PrimeField.NewtonExpansion

/-!
# Polynomial representation of finite-difference degree over prime fields

Over `ZMod p` with `d < p`, every function on `(ZMod p)ⁿ` of finite-difference degree `≤ d` is
the evaluation of a multivariate polynomial of total degree at most `d`
(`exists_zmod_mvPolynomial_of_degreeLE`). Hence `DegreeLEPolynomialBridge (ZMod p) n d` holds
(`zmodPrimeDegreeLEPolynomialBridge`).

The proof is by induction on the number of variables, using the Gregory–Newton expansion in the
first coordinate from `Grassmann.Affine.PrimeField.NewtonExpansion`.
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace FiniteDifference

/--
Over `ZMod p` with `d < p`, every function of finite-difference degree `≤ d` on `(ZMod p)^n` is
the evaluation of a multivariate polynomial of total degree `≤ d`.
-/
theorem exists_zmod_mvPolynomial_of_degreeLE
    {p n d : ℕ} [Fact p.Prime] (hd : d < p)
    (f : (Fin n → ZMod p) → ZMod p) (hdeg : DegreeLE d f) :
    ∃ P : MvPolynomial (Fin n) (ZMod p),
      P.totalDegree ≤ d ∧
        ∀ x : Fin n → ZMod p, f x = MvPolynomial.eval x P := by
  classical
  induction n generalizing d with
  | zero =>
      let x₀ : Fin 0 → ZMod p := fun i => Fin.elim0 i
      refine ⟨MvPolynomial.C (f x₀), ?_, ?_⟩
      · simp
      · intro x
        have hx : x = x₀ := by
          funext i
          exact Fin.elim0 i
        simp [hx, x₀]
  | succ n ih =>
      let coeff : ℕ → (Fin n → ZMod p) → ZMod p :=
        fun k => firstCoordDiffCoeff p n k f
      have hcoeff_exists :
          ∀ k : ℕ, k ≤ d →
            ∃ Q : MvPolynomial (Fin n) (ZMod p),
              Q.totalDegree ≤ d - k ∧
                ∀ y : Fin n → ZMod p, coeff k y = MvPolynomial.eval y Q := by
        intro k hk
        exact ih
          (d := d - k)
          (hd := (Nat.sub_le d k).trans_lt hd)
          (f := coeff k)
          (degreeLE_firstCoordDiffCoeff_of_degreeLE
            (p := p) (n := n) (d := d) (k := k) hk hdeg)
      let Q : ℕ → MvPolynomial (Fin n) (ZMod p) :=
        fun k => if hk : k ≤ d then Classical.choose (hcoeff_exists k hk) else 0
      have hQ_spec :
          ∀ k (hk : k ≤ d),
            (Q k).totalDegree ≤ d - k ∧
              ∀ y : Fin n → ZMod p, coeff k y = MvPolynomial.eval y (Q k) := by
        intro k hk
        dsimp [Q]
        rw [dite_eq_left hk]
        exact Classical.choose_spec (hcoeff_exists k hk)
      let P : MvPolynomial (Fin (n + 1)) (ZMod p) :=
        ∑ k ∈ Finset.range p,
          Polynomial.toMvPolynomial (0 : Fin (n + 1)) (zmodNewtonBasis p k) *
            MvPolynomial.rename Fin.succ (Q k)
      refine ⟨P, ?_, ?_⟩
      · dsimp [P]
        apply MvPolynomial.totalDegree_finsetSum_le
        intro k hkmem
        by_cases hk : k ≤ d
        · have hbasis :
              (Polynomial.toMvPolynomial (0 : Fin (n + 1))
                (zmodNewtonBasis p k)).totalDegree ≤ k :=
            (totalDegree_toMvPolynomial_le_natDegree
              (0 : Fin (n + 1)) (zmodNewtonBasis p k)).trans
              (zmodNewtonBasis_natDegree_le p k)
          have htail :
              (MvPolynomial.rename Fin.succ (Q k)).totalDegree ≤ d - k :=
            (MvPolynomial.totalDegree_rename_le Fin.succ (Q k)).trans
              (hQ_spec k hk).1
          calc
            (Polynomial.toMvPolynomial (0 : Fin (n + 1)) (zmodNewtonBasis p k) *
                MvPolynomial.rename Fin.succ (Q k)).totalDegree ≤
                k + (d - k) := by
                  exact (MvPolynomial.totalDegree_mul _ _).trans
                    (Nat.add_le_add hbasis htail)
            _ = d := Nat.add_sub_of_le hk
        · have hQzero : Q k = 0 := by
            dsimp [Q]
            rw [dite_eq_right hk]
          simp [hQzero]
      · intro x
        let a : ZMod p := x 0
        let y : Fin n → ZMod p := Fin.tail x
        have hx : Fin.cons a y = x := by
          simp [a, y]
        calc
          f x = f (Fin.cons a y) := by rw [hx]
          _ =
              ∑ k ∈ Finset.range p,
                Polynomial.eval a (zmodNewtonBasis p k) * coeff k y := by
              exact firstCoord_newton_sum_fullRange f a y
          _ = MvPolynomial.eval x P := by
              dsimp [P]
              rw [map_sum]
              apply Finset.sum_congr rfl
              intro k hkmem
              rw [map_mul, MvPolynomial.eval_toMvPolynomial, MvPolynomial.eval_rename]
              by_cases hk : k ≤ d
              · have hQeval := (hQ_spec k hk).2 y
                rw [hQeval]
                change
                  Polynomial.eval (x 0) (zmodNewtonBasis p k) *
                      MvPolynomial.eval (Fin.tail x) (Q k) =
                    Polynomial.eval (x 0) (zmodNewtonBasis p k) *
                      MvPolynomial.eval (x ∘ Fin.succ) (Q k)
                congr 1
              · have hQzero : Q k = 0 := by
                  dsimp [Q]
                  rw [dite_eq_right hk]
                have hcoeff_zero : coeff k = 0 := by
                  exact firstCoordDiffCoeff_eq_zero_of_degreeLE_lt
                    (p := p) (n := n) (d := d) (k := k)
                    hdeg (Nat.lt_of_not_ge hk)
                simp [hQzero, hcoeff_zero, coeff]

/-- The prime-field instance of `DegreeLEPolynomialBridge`, for `d < p`. -/
theorem zmodPrimeDegreeLEPolynomialBridge
    (p n d : ℕ) [Fact p.Prime] (hd : d < p) :
    DegreeLEPolynomialBridge (ZMod p) n d where
  represent := by
    intro f hdeg
    exact exists_zmod_mvPolynomial_of_degreeLE (p := p) (n := n) (d := d) hd f hdeg

end FiniteDifference

end

end Grassmann.Affine
