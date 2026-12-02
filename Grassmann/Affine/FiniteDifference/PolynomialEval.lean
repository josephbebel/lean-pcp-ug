import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic
import Grassmann.Affine.Cocycle.Integration
import Grassmann.Affine.FiniteDifference.DegreeCode

/-!
# Polynomial evaluations have finite-difference degree

Over any commutative ring `K`, evaluating a polynomial in `n` variables of total degree `≤ d` gives
a function `Kⁿ → K` of finite-difference degree `≤ d` (`degreeLE_eval_of_totalDegree_le`). It is the
converse of the polynomial representation `DegreeLEPolynomialBridge`.

The main ingredient is the product rule for finite-difference degree, `deg (f g) ≤ deg f + deg g`
(`degreeLE_mul`); coordinates have degree `1`, so a monomial has degree at most its total degree.
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace FiniteDifference

variable {V K : Type*}
variable {r : ℕ}

/-- Alternating cube sums commute with multiplication by a scalar. -/
theorem alternatingCubeSum_const_mul
    [AddCommMonoid V] [CommRing K]
    (c : K) (f : V → K) (x : V) (dirs : Fin r → V) :
    alternatingCubeSum (fun y : V => c * f y) x dirs =
      c * alternatingCubeSum f x dirs := by
  classical
  unfold alternatingCubeSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro bits _hbits
  ring

/-- Finite-difference degree is closed under multiplication by constants. -/
theorem degreeLE_const_mul
    [AddCommMonoid V] [CommRing K]
    {d : ℕ} (c : K) {f : V → K} (hf : DegreeLE d f) :
    DegreeLE d (fun x : V => c * f x) := by
  intro x dirs
  rw [alternatingCubeSum_const_mul]
  rw [hf x dirs]
  simp

/-- Finite-difference degree is closed under right multiplication by constants. -/
theorem degreeLE_mul_const
    [AddCommMonoid V] [CommRing K]
    {d : ℕ} {f : V → K} (hf : DegreeLE d f) (c : K) :
    DegreeLE d (fun x : V => f x * c) := by
  apply degreeLE_of_eq (g := fun x : V => c * f x)
  · intro x
    ring
  · exact degreeLE_const_mul c hf

/-- Finite-difference degree is monotone in the degree index, one step at a time. -/
theorem degreeLE_succ_of_degreeLE
    [AddCommGroup V] [Ring K]
    {d : ℕ} {f : V → K} (hf : DegreeLE d f) :
    DegreeLE (d + 1) f := by
  apply degreeLE_succ_of_forall_additiveDerivative_degreeLE
  intro h
  exact degreeLE_additiveDerivative_of_degreeLE h hf

/-- Finite-difference degree is monotone in the degree index. -/
theorem degreeLE_mono
    [AddCommGroup V] [Ring K]
    {a b : ℕ} {f : V → K} (hab : a ≤ b) (hf : DegreeLE a f) :
    DegreeLE b f := by
  exact Nat.le_induction hf
    (fun _m _hm hdeg => degreeLE_succ_of_degreeLE hdeg) b hab

/-- Product rule for additive derivatives. -/
theorem additiveDerivative_mul
    [AddCommGroup V] [CommRing K]
    (f g : V → K) (h x : V) :
    additiveDerivative (fun y : V => f y * g y) h x =
      additiveDerivative f h x * g (x + h) + f x * additiveDerivative g h x := by
  unfold additiveDerivative
  ring

/--
Product rule for finite-difference degree: if `f` has degree `≤ a` and `g` has degree `≤ b`, then
`f * g` has degree `≤ a + b`. The proof is by induction on `a + b`, using the product rule
`D_h (f g) x = D_h f x * g (x + h) + f x * D_h g x` for additive derivatives.
-/
theorem degreeLE_mul
    [AddCommGroup V] [CommRing K] [Nonempty V]
    {a b : ℕ} {f g : V → K}
    (hf : DegreeLE a f) (hg : DegreeLE b g) :
    DegreeLE (a + b) (fun x : V => f x * g x) := by
  classical
  suffices hmain :
      ∀ N : ℕ,
        ∀ (a b : ℕ) (f g : V → K),
          a + b ≤ N →
            DegreeLE a f → DegreeLE b g →
              DegreeLE (a + b) (fun x : V => f x * g x) by
    exact hmain (a + b) a b f g (le_rfl) hf hg
  intro N
  induction N with
  | zero =>
      intro a b f g hsum hf hg
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha
      subst hb
      rcases exists_constant_of_degreeLE_zero hf with ⟨c, hc⟩
      apply degreeLE_of_eq (g := fun x : V => c * g x)
      · intro x
        rw [hc x]
      · exact degreeLE_const_mul c hg
  | succ N ih =>
      intro a b f g hsum hf hg
      cases a with
      | zero =>
          rcases exists_constant_of_degreeLE_zero hf with ⟨c, hc⟩
          apply degreeLE_of_eq (g := fun x : V => c * g x)
          · intro x
            rw [hc x]
          · simpa using degreeLE_const_mul c hg
      | succ a =>
          cases b with
          | zero =>
              rcases exists_constant_of_degreeLE_zero hg with ⟨c, hc⟩
              apply degreeLE_of_eq (g := fun x : V => f x * c)
              · intro x
                rw [hc x]
              · exact degreeLE_mul_const hf c
          | succ b =>
              have hleftSum : a + (b + 1) ≤ N := by omega
              have hrightSum : (a + 1) + b ≤ N := by omega
              apply degreeLE_succ_of_forall_additiveDerivative_degreeLE
              intro h
              apply degreeLE_of_eq
                (g := fun x : V =>
                  additiveDerivative f h x * g (x + h) +
                    f x * additiveDerivative g h x)
              · intro x
                rw [additiveDerivative_mul]
              · apply degreeLE_add
                · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                    ih a (b + 1)
                      (additiveDerivative f h) (fun x : V => g (x + h))
                      hleftSum
                      (degreeLE_additiveDerivative_of_degreeLE_succ h hf)
                      (degreeLE_translate hg h)
                · exact ih (a + 1) b
                    f (additiveDerivative g h)
                    hrightSum
                    hf
                    (degreeLE_additiveDerivative_of_degreeLE_succ h hg)

/-- Coordinate projections have finite-difference degree at most one. -/
theorem degreeLE_coordinate
    {n : ℕ} [CommRing K] (i : Fin n) :
    DegreeLE (V := Fin n → K) (K := K) 1 (fun x => x i) := by
  apply degreeLE_succ_of_forall_additiveDerivative_degreeLE
  intro h
  apply degreeLE_of_eq (g := fun _x : Fin n → K => h i)
  · intro x
    simp [additiveDerivative]
  · exact degreeLE_zero_const (V := Fin n → K) (h i)

/-- Finite sums of functions with degree `≤ d` still have degree `≤ d`. -/
theorem degreeLE_finset_sum
    [AddCommMonoid V] [Ring K]
    {ι : Type*} (s : Finset ι) (F : ι → V → K) {d : ℕ}
    (hF : ∀ i ∈ s, DegreeLE d (F i)) :
    DegreeLE d (fun x : V => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
      exact degreeLE_zero
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      apply degreeLE_add
      · exact hF a (Finset.mem_insert_self a s)
      · exact ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))

/--
Finite products have finite-difference degree bounded by the sum of the
degree bounds of their factors.
-/
theorem degreeLE_finset_prod
    [AddCommGroup V] [CommRing K] [Nonempty V]
    {ι : Type*} (s : Finset ι) (F : ι → V → K) (deg : ι → ℕ)
    (hF : ∀ i ∈ s, DegreeLE (deg i) (F i)) :
    DegreeLE (∑ i ∈ s, deg i) (fun x : V => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
      exact degreeLE_zero_const (V := V) (1 : K)
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha, Finset.prod_insert ha]
      exact degreeLE_mul
        (hF a (Finset.mem_insert_self a s))
        (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

/-- Powers of coordinate projections have finite-difference degree bounded by the exponent. -/
theorem degreeLE_coordinate_pow
    {n e : ℕ} [CommRing K] (i : Fin n) :
    DegreeLE (V := Fin n → K) (K := K) e (fun x => x i ^ e) := by
  induction e with
  | zero =>
      simpa using degreeLE_zero_const (V := Fin n → K) (1 : K)
  | succ e ih =>
      apply degreeLE_of_eq (g := fun x : Fin n → K => x i * x i ^ e)
      · intro x
        simp [pow_succ, mul_comm]
      · simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using
          degreeLE_mul (degreeLE_coordinate (K := K) i) ih

/--
The evaluation of a monomial `c xᵐ` has finite-difference degree at most the total degree of `m`.
-/
theorem degreeLE_eval_monomial
    {n : ℕ} [CommRing K] (m : Fin n →₀ ℕ) (c : K) :
    DegreeLE (V := Fin n → K) (K := K) (m.sum fun _ e => e)
      (fun x => MvPolynomial.eval x (MvPolynomial.monomial m c)) := by
  classical
  have hprod :
      DegreeLE (V := Fin n → K) (K := K)
        (∑ i ∈ m.support, m i)
        (fun x : Fin n → K => ∏ i ∈ m.support, x i ^ m i) := by
    exact degreeLE_finset_prod m.support
      (fun i (x : Fin n → K) => x i ^ m i) (fun i => m i)
      (fun i _hi => degreeLE_coordinate_pow (K := K) i)
  apply degreeLE_of_eq
    (g := fun x : Fin n → K => c * ∏ i ∈ m.support, x i ^ m i)
  · intro x
    rw [MvPolynomial.eval_monomial, Finsupp.prod]
  · simpa [Finsupp.sum] using degreeLE_const_mul c hprod

/--
Evaluating a polynomial of total degree `≤ d` gives a function of finite-difference degree `≤ d`.
-/
theorem degreeLE_eval_of_totalDegree_le
    {n d : ℕ} [CommRing K] (P : MvPolynomial (Fin n) K)
    (hP : P.totalDegree ≤ d) :
    DegreeLE (V := Fin n → K) (K := K) d (fun x => MvPolynomial.eval x P) := by
  classical
  apply degreeLE_of_eq
    (g := fun x : Fin n → K =>
      ∑ m ∈ P.support, MvPolynomial.eval x (MvPolynomial.monomial m ((P).coeff (m))))
  · intro x
    calc
      MvPolynomial.eval x P =
          MvPolynomial.eval x
            (∑ m ∈ P.support, MvPolynomial.monomial m ((P).coeff (m))) := by
            exact congrArg (MvPolynomial.eval x) (MvPolynomial.as_sum P)
      _ = ∑ m ∈ P.support,
            MvPolynomial.eval x (MvPolynomial.monomial m ((P).coeff (m))) := by
            rw [MvPolynomial.eval_sum]
  · apply degreeLE_finset_sum
    intro m hm
    exact degreeLE_mono ((MvPolynomial.le_totalDegree hm).trans hP)
      (degreeLE_eval_monomial (K := K) m ((P).coeff (m)))

end FiniteDifference

end

end Grassmann.Affine
