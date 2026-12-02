import PCP.BGHSV05.Arithmetization

namespace PCP.BGHSV05
section

noncomputable section

/-!
# A direct compiler from polynomials to algebraic circuits

Compiles a multivariate polynomial `p : MvPolynomial (Fin n) R` into an algebraic circuit:
`polynomialCircuit p` is the sum, over the support of `p`, of monomial circuits built from
repeated multiplication (`powerCircuit`). The circuit evaluates to `p` (`eval_polynomialCircuit`)
and its associated polynomial is `p` itself (`poly_polynomialCircuit`). The compiler is used in
the arithmetization of the coloring constraints (Section 6.1 of Ben-Sasson, Goldreich, Harsha,
Sudan and Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*).
-/

namespace PolynomialCircuit

variable {R : Type*} [CommRing R]

/-- The circuit computing `c ^ k` as a left-nested product of `k` copies of `c`. -/
def powerCircuit {n : ℕ} (c : AlgCircuit R n) : ℕ → AlgCircuit R n
  | 0 => .const 1
  | k + 1 => .mul (powerCircuit c k) c

/-- The circuit computing the product of a list of circuits (`1` for the empty list). -/
def listProduct {n : ℕ} : List (AlgCircuit R n) → AlgCircuit R n
  | [] => .const 1
  | c :: cs => .mul c (listProduct cs)

/-- The circuit computing the sum of a list of circuits (`0` for the empty list). -/
def listSum {n : ℕ} : List (AlgCircuit R n) → AlgCircuit R n
  | [] => .const 0
  | c :: cs => .add c (listSum cs)

/-- The circuit computing the monomial `c * ∏ i, X i ^ m i`. -/
def monomialCircuit {n : ℕ} (m : Fin n →₀ ℕ) (c : R) : AlgCircuit R n :=
  .mul (.const c)
    (listProduct (List.ofFn fun i : Fin n => powerCircuit (.var i) (m i)))

/-- The circuit computing `p`: the sum of the monomial circuits of the terms of `p`, taken over
`p.support` in the order of `Finset.toList`. -/
def polynomialCircuit {n : ℕ} (p : MvPolynomial (Fin n) R) : AlgCircuit R n :=
  listSum (p.support.toList.map (fun m => monomialCircuit m (p.coeff m)))

@[simp] theorem eval_powerCircuit {n : ℕ} (c : AlgCircuit R n) (k : ℕ)
    (x : Fin n → R) : (powerCircuit c k).eval x = c.eval x ^ k := by
  induction k with
  | zero => simp [powerCircuit, AlgCircuit.eval]
  | succ k ih => simp [powerCircuit, AlgCircuit.eval, ih, pow_succ]

@[simp] theorem eval_listProduct {n : ℕ} (cs : List (AlgCircuit R n))
    (x : Fin n → R) :
    (listProduct cs).eval x = (cs.map fun c => c.eval x).prod := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [listProduct, AlgCircuit.eval, ih]

@[simp] theorem eval_listSum {n : ℕ} (cs : List (AlgCircuit R n))
    (x : Fin n → R) :
    (listSum cs).eval x = (cs.map fun c => c.eval x).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [listSum, AlgCircuit.eval, ih]

theorem eval_monomialCircuit {n : ℕ} (m : Fin n →₀ ℕ) (c : R)
    (x : Fin n → R) :
    (monomialCircuit m c).eval x = c * m.prod (fun i k => x i ^ k) := by
  simp [monomialCircuit, AlgCircuit.eval, eval_listProduct, Fin.prod_ofFn]

/-- `polynomialCircuit p` evaluates to `p` at every point. -/
theorem eval_polynomialCircuit {n : ℕ} (p : MvPolynomial (Fin n) R)
    (x : Fin n → R) :
    (polynomialCircuit p).eval x = MvPolynomial.eval x p := by
  classical
  rw [polynomialCircuit, eval_listSum]
  simp only [List.map_map]
  rw [MvPolynomial.eval_eq']
  simp [eval_monomialCircuit]

/-- The polynomial computed by `polynomialCircuit p` is `p` itself. -/
theorem poly_polynomialCircuit {n : ℕ} (p : MvPolynomial (Fin n) R) :
    (polynomialCircuit p).poly = p := by
  classical
  have hpower : ∀ (i : Fin n) (k : ℕ),
      (powerCircuit (AlgCircuit.var i) k).poly =
        ((MvPolynomial.X i : MvPolynomial (Fin n) R) ^ k) := by
    intro i k
    induction k with
    | zero =>
        simp [powerCircuit, AlgCircuit.poly, AlgCircuit.toPoly]
    | succ k ih =>
        change (powerCircuit (AlgCircuit.var i) k).poly *
            MvPolynomial.X i = _
        rw [ih, pow_succ]
  have hproduct : ∀ (cs : List (AlgCircuit R n)),
      (listProduct cs).poly = (cs.map (fun c => c.poly)).prod := by
    intro cs
    induction cs with
    | nil => simp [listProduct, AlgCircuit.poly, AlgCircuit.toPoly]
    | cons c cs ih =>
        change c.poly * (listProduct cs).poly = _
        simp [ih]
  have hmonomial : ∀ (m : Fin n →₀ ℕ) (c : R),
      (monomialCircuit m c).poly = MvPolynomial.monomial m c := by
    intro m c
    change (AlgCircuit.const c).poly *
        (listProduct
          (List.ofFn fun i : Fin n => powerCircuit
            (AlgCircuit.var i) (m i))).poly = _
    rw [hproduct]
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    have hprod :
        (∏ x : Fin n, (powerCircuit (AlgCircuit.var x) (m x)).poly) =
          ∏ x : Fin n, (MvPolynomial.X x : MvPolynomial (Fin n) R) ^ m x := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hpower i (m i)
    rw [hprod]
    have hmprod :
        m.prod (fun i k => (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ k) =
          ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ m i := by
      rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support)
        (fun i k => (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ k)]
      simp
    rw [← hmprod, MvPolynomial.monomial_eq]
    simp [AlgCircuit.poly, AlgCircuit.toPoly]
  have hsum : ∀ (cs : List (AlgCircuit R n)),
      (listSum cs).poly = (cs.map (fun c => c.poly)).sum := by
    intro cs
    induction cs with
    | nil => simp [listSum, AlgCircuit.poly, AlgCircuit.toPoly]
    | cons c cs ih =>
        change c.poly + (listSum cs).poly = _
        simp [ih]
  have hlist_sum_map_toList :
      (p.support.toList.map (fun m =>
        MvPolynomial.monomial m (p.coeff m))).sum =
        ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) := by
    classical
    induction p.support using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp [ha]
  change (listSum
      (p.support.toList.map (fun m => monomialCircuit m (p.coeff m)))).poly = p
  rw [hsum]
  have hmap :
      (p.support.toList.map (fun m =>
        monomialCircuit m (p.coeff m))).map (fun c => c.poly) =
        p.support.toList.map (fun m => MvPolynomial.monomial m (p.coeff m)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro m hm
    simp [Function.comp_apply, hmonomial]
  rw [hmap]
  calc
    (p.support.toList.map (fun m => MvPolynomial.monomial m (p.coeff m))).sum =
        ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) :=
      hlist_sum_map_toList
    _ = p := (MvPolynomial.as_sum p).symm

end PolynomialCircuit

end
end
end PCP.BGHSV05
