import PCP.Sumcheck.Completeness
import PCP.MRLowDegree.Degree.LinearSubstitution

/-!
# The partial-sum operator on sumcheck polynomials

This file formalizes the polynomial operation behind the sumcheck polynomials `s^p_i` in the
Reed–Muller construction of Dinur–Harsha–Kindler (Section 6.3): given a polynomial in `n + 1`
variables, substitute each element of the grid `H` for its last variable and sum. The result is
the previous sumcheck table, as a polynomial in `n` variables, of total degree no larger than the
original.

Iterating the operator from a terminal polynomial gives the honest chain of sumcheck
polynomials (`PolynomialHonestChain`, `exists_polynomial_honest_chain`); evaluated on grid points
it is a `PCP.Sumcheck.HonestChain`, whose arity-zero value is the full grid sum of the terminal
polynomial.
-/

namespace PCP.DHK
namespace Sumcheck

open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K]

/--
The substitution sending a point `x : K^n` to `(x, a) : K^{n+1}` at the
polynomial level.
-/
def snocSubst {n : ℕ} (a : K) : Fin (n + 1) → MvPolynomial (Fin n) K :=
  Fin.snoc (fun i : Fin n => MvPolynomial.X i) (MvPolynomial.C a)

@[simp]
theorem eval_snocSubst {n : ℕ} (x : Fin n → K) (a : K) (i : Fin (n + 1)) :
    MvPolynomial.eval x (snocSubst (n := n) a i) =
      (Fin.snoc x a : Fin (n + 1) → K) i := by
  refine Fin.lastCases ?last ?cast i
  · simp [snocSubst]
  · intro j
    simp [snocSubst]

/-- Substituting the last coordinate by a constant is a degree-one substitution. -/
theorem totalDegree_snocSubst_le_one {n : ℕ} (a : K) (i : Fin (n + 1)) :
    (snocSubst (n := n) a i).totalDegree ≤ 1 := by
  refine Fin.lastCases ?last ?cast i
  · simp [snocSubst]
  · intro j
    simp [snocSubst]

/--
Evaluating `P` after the substitution `snocSubst a` at `x` is evaluating `P` at `(x, a)`.

This lets the sumcheck identities in the prefix variables be stated as polynomial identities.
-/
theorem eval_aeval_snocSubst {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) K) (x : Fin n → K) (a : K) :
    MvPolynomial.eval x (MvPolynomial.aeval (snocSubst (n := n) a) P) =
      MvPolynomial.eval (Fin.snoc x a) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP =>
      simp [hP]

/--
One partial-sum step of the sumcheck: `P ↦ ∑_{a ∈ grid} P(·, a)`, summing over the last variable
restricted to the grid.
-/
def partialSumPolynomial {n : ℕ} (grid : Finset K)
    (P : MvPolynomial (Fin (n + 1)) K) : MvPolynomial (Fin n) K :=
  ∑ a ∈ grid, MvPolynomial.aeval (snocSubst (n := n) a) P

/-- At a point `x`, the partial-sum polynomial evaluates to `∑_{a ∈ grid} P(x, a)`. -/
theorem eval_partialSumPolynomial {n : ℕ} (grid : Finset K)
    (P : MvPolynomial (Fin (n + 1)) K) (x : Fin n → K) :
    MvPolynomial.eval x (partialSumPolynomial grid P) =
      ∑ a ∈ grid, MvPolynomial.eval (Fin.snoc x a) P := by
  classical
  unfold partialSumPolynomial
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _ha
  exact eval_aeval_snocSubst P x a

/--
The partial-sum step does not increase total degree. This is the degree part of the recurrence
defining the sumcheck polynomials `s^p_i`.
-/
theorem totalDegree_partialSumPolynomial_le {n d : ℕ} (grid : Finset K)
    (P : MvPolynomial (Fin (n + 1)) K) (hdeg : P.totalDegree ≤ d) :
    (partialSumPolynomial grid P).totalDegree ≤ d := by
  classical
  unfold partialSumPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a _ha
  exact
    (PCP.MRLowDegree.totalDegree_aeval_le_of_totalDegree_le_one
      (snocSubst (n := n) a)
      (totalDegree_snocSubst_le_one (n := n) a)
      P).trans hdeg

/-- Sum over a finite set is the same as sum over its attached subtype. -/
theorem sum_subtype_finset (grid : Finset K) (f : K → K) :
    (∑ a : grid, f a.1) = ∑ a ∈ grid, f a := by
  rw [← Finset.sum_attach grid f]
  rw [← Finset.univ_eq_attach grid]

omit [Field K] in
/-- Coercing a `grid`-valued snoc point agrees with snoc after coercion. -/
theorem coe_snoc_gridPoint {n : ℕ} (grid : Finset K)
    (x : Fin n → grid) (a : grid) :
    (fun i : Fin (n + 1) => ((Fin.snoc x a : Fin (n + 1) → grid) i : K)) =
      (Fin.snoc (fun i : Fin n => (x i : K)) (a : K) : Fin (n + 1) → K) := by
  funext i
  refine Fin.lastCases ?last ?cast i
  · simp
  · intro j
    simp

/--
Iterate the polynomial partial-sum operation down to arity zero.

For a terminal polynomial `P` in `m` variables, this is the polynomial
representing the full grid sum of `P` over `grid^m`.
-/
def fullSumPolynomial (grid : Finset K) :
    (m : ℕ) → MvPolynomial (Fin m) K → MvPolynomial (Fin 0) K
  | 0, P => P
  | n + 1, P => fullSumPolynomial grid n (partialSumPolynomial grid P)

/-- Iterated polynomial partial sums preserve the terminal total-degree bound. -/
theorem totalDegree_fullSumPolynomial_le (grid : Finset K) :
    ∀ {m d : ℕ} (P : MvPolynomial (Fin m) K),
      P.totalDegree ≤ d → (fullSumPolynomial grid m P).totalDegree ≤ d
  | 0, _d, _P, hdeg => hdeg
  | _n + 1, _d, P, hdeg =>
      totalDegree_fullSumPolynomial_le grid
        (partialSumPolynomial grid P)
        (totalDegree_partialSumPolynomial_le grid P hdeg)

/--
The arity-zero iterated partial-sum polynomial evaluates to the full grid-cube
sum of the terminal polynomial.
-/
theorem eval_fullSumPolynomial (grid : Finset K) :
    ∀ {m : ℕ} (P : MvPolynomial (Fin m) K),
      MvPolynomial.eval Fin.elim0 (fullSumPolynomial grid m P) =
        ∑ x : Fin m → grid,
          MvPolynomial.eval (fun i : Fin m => (x i : K)) P
  | 0, P => by
      simp [fullSumPolynomial]
      congr
      funext i
      exact Fin.elim0 i
  | n + 1, P => by
      calc
        MvPolynomial.eval Fin.elim0 (fullSumPolynomial grid (n + 1) P)
            = MvPolynomial.eval Fin.elim0
                (fullSumPolynomial grid n (partialSumPolynomial grid P)) := rfl
        _ = ∑ x : Fin n → grid,
              MvPolynomial.eval (fun i : Fin n => (x i : K))
                (partialSumPolynomial grid P) :=
              eval_fullSumPolynomial grid (partialSumPolynomial grid P)
        _ = ∑ x : Fin n → grid,
              ∑ a ∈ grid,
                MvPolynomial.eval
                  (Fin.snoc (fun i : Fin n => (x i : K)) a) P := by
              apply Finset.sum_congr rfl
              intro x _hx
              exact eval_partialSumPolynomial grid P (fun i : Fin n => (x i : K))
        _ = ∑ x : Fin n → grid,
              ∑ a : grid,
                MvPolynomial.eval
                  (Fin.snoc (fun i : Fin n => (x i : K)) (a : K)) P := by
              apply Finset.sum_congr rfl
              intro x _hx
              rw [← sum_subtype_finset]
        _ = ∑ y : Fin (n + 1) → grid,
              MvPolynomial.eval (fun i : Fin (n + 1) => (y i : K)) P := by
              rw [PCP.sum_snoc]
              apply Finset.sum_congr rfl
              intro x _hx
              apply Finset.sum_congr rfl
              intro a _ha
              rw [coe_snoc_gridPoint grid x a]

/--
If the terminal polynomial has zero sum over `grid^m`, the arity-zero iterated partial-sum
polynomial evaluates to zero.
-/
theorem eval_fullSumPolynomial_eq_zero_of_grid_sum_zero {m : ℕ}
    (grid : Finset K) (P : MvPolynomial (Fin m) K)
    (hzero :
      (∑ x : Fin m → grid,
        MvPolynomial.eval (fun i : Fin m => (x i : K)) P) = 0) :
    MvPolynomial.eval Fin.elim0 (fullSumPolynomial grid m P) = 0 := by
  rw [eval_fullSumPolynomial grid P, hzero]

/-- Transport a polynomial across an equality `m = n` of the numbers of variables. -/
def castPolynomial {m n : ℕ} (h : m = n)
    (P : MvPolynomial (Fin m) K) : MvPolynomial (Fin n) K :=
  h ▸ P

@[simp]
theorem castPolynomial_rfl {m : ℕ} (P : MvPolynomial (Fin m) K) :
    castPolynomial (K := K) (rfl : m = m) P = P := rfl

/--
The honest chain of sumcheck polynomials attached to a terminal polynomial: polynomials
`poly n` in `n` variables with `poly m = terminal` and `poly n = partialSumPolynomial grid
(poly (n + 1))` for `n < m` (the recurrence for the `s^p_i` of Section 6.3 of
Dinur–Harsha–Kindler). The field `zero_eval` identifies `poly 0` with the full grid sum of
`terminal`, and `degree_le` says no `poly n` has larger total degree than `terminal`.
-/
structure PolynomialHonestChain (grid : Finset K) (m : ℕ)
    (terminal : MvPolynomial (Fin m) K) where
  poly : (n : ℕ) → MvPolynomial (Fin n) K
  terminal_eq : poly m = terminal
  step : ∀ ⦃n : ℕ⦄, n < m → poly n = partialSumPolynomial grid (poly (n + 1))
  zero_eval :
    MvPolynomial.eval Fin.elim0 (poly 0) =
      ∑ x : Fin m → grid,
        MvPolynomial.eval (fun i : Fin m => (x i : K)) terminal
  degree_le : ∀ {d : ℕ} (n : ℕ),
    terminal.totalDegree ≤ d → (poly n).totalDegree ≤ d

/--
Every terminal polynomial has an honest polynomial sumcheck chain: starting from
`s_m = terminal`, set `s_n = ∑_{h ∈ H} s_{n+1}(·, h)` recursively.
-/
theorem exists_polynomial_honest_chain (grid : Finset K)
    (m : ℕ) (terminal : MvPolynomial (Fin m) K) :
    Nonempty (PolynomialHonestChain (K := K) grid m terminal) := by
  classical
  induction m with
  | zero =>
      let poly : (n : ℕ) → MvPolynomial (Fin n) K :=
        fun n => if h : n = 0 then castPolynomial (K := K) h.symm terminal else 0
      refine ⟨{
        poly := poly
        terminal_eq := ?_
        step := ?_
        zero_eval := ?_
        degree_le := ?_
      }⟩
      · simp [poly]
      · intro n hn
        exact (Nat.not_lt_zero n hn).elim
      · simp [poly]
        congr
        funext i
        exact Fin.elim0 i
      · intro d n hdeg
        by_cases hn : n = 0
        · subst n
          simpa [poly] using hdeg
        · simp [poly, hn]
  | succ m ih =>
      let partialPoly : MvPolynomial (Fin m) K :=
        partialSumPolynomial grid terminal
      rcases ih partialPoly with ⟨G⟩
      let poly : (n : ℕ) → MvPolynomial (Fin n) K :=
        fun n =>
          if h : n = m + 1 then
            castPolynomial (K := K) h.symm terminal
          else
            G.poly n
      refine ⟨{
        poly := poly
        terminal_eq := ?_
        step := ?_
        zero_eval := ?_
        degree_le := ?_
      }⟩
      · simp [poly]
      · intro n hn
        have hn_le : n ≤ m := Nat.lt_succ_iff.mp hn
        rcases Nat.lt_or_eq_of_le hn_le with hnlt | hneq
        · have hn_ne : n ≠ m + 1 :=
            Nat.ne_of_lt (Nat.lt_trans hnlt (Nat.lt_succ_self m))
          have hn_ne_m : n ≠ m := Nat.ne_of_lt hnlt
          calc
            poly n = G.poly n := by
              simp [poly, hn_ne]
            _ = partialSumPolynomial grid (G.poly (n + 1)) := G.step hnlt
            _ = partialSumPolynomial grid (poly (n + 1)) := by
              simp [poly, hn_ne_m]
        · subst n
          calc
            poly m = G.poly m := by
              simp [poly]
            _ = partialPoly := G.terminal_eq
            _ = partialSumPolynomial grid terminal := rfl
            _ = partialSumPolynomial grid (poly (m + 1)) := by
              simp [poly]
      · have hzeroG := G.zero_eval
        have hzero_ne : 0 ≠ m + 1 := Nat.zero_ne_add_one m
        calc
          MvPolynomial.eval Fin.elim0 (poly 0)
              = MvPolynomial.eval Fin.elim0 (G.poly 0) := by
                simp [poly]
          _ = ∑ x : Fin m → grid,
                MvPolynomial.eval (fun i : Fin m => (x i : K)) partialPoly := hzeroG
          _ = ∑ x : Fin m → grid,
                ∑ a ∈ grid,
                  MvPolynomial.eval
                    (Fin.snoc (fun i : Fin m => (x i : K)) a) terminal := by
                apply Finset.sum_congr rfl
                intro x _hx
                exact eval_partialSumPolynomial grid terminal (fun i : Fin m => (x i : K))
          _ = ∑ x : Fin m → grid,
                ∑ a : grid,
                  MvPolynomial.eval
                    (Fin.snoc (fun i : Fin m => (x i : K)) (a : K)) terminal := by
                apply Finset.sum_congr rfl
                intro x _hx
                rw [← sum_subtype_finset]
          _ = ∑ y : Fin (m + 1) → grid,
                MvPolynomial.eval (fun i : Fin (m + 1) => (y i : K)) terminal := by
                rw [PCP.sum_snoc]
                apply Finset.sum_congr rfl
                intro x _hx
                apply Finset.sum_congr rfl
                intro a _ha
                rw [coe_snoc_gridPoint grid x a]
      · intro d n hdeg
        by_cases hn : n = m + 1
        · subst n
          simpa [poly] using hdeg
        · have hpartial : partialPoly.totalDegree ≤ d :=
            totalDegree_partialSumPolynomial_le grid terminal hdeg
          simpa [poly, hn] using G.degree_le n hpartial

namespace PolynomialHonestChain
open PCP.Sumcheck

/-- Evaluate a polynomial at a point of the interpolation grid. -/
def gridEval {grid : Finset K} {n : ℕ}
    (P : MvPolynomial (Fin n) K) (x : Fin n → grid) : K :=
  MvPolynomial.eval (fun i : Fin n => (x i : K)) P

/-- At a grid point `x`, the partial-sum polynomial evaluates to the sum over `a ∈ grid` of `P`
at the grid point `(x, a)`. -/
theorem gridEval_partialSumPolynomial {grid : Finset K} {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) K) (x : Fin n → grid) :
    gridEval (K := K) (partialSumPolynomial grid P) x =
      ∑ a : grid, gridEval (K := K) P (Fin.snoc x a) := by
  calc
    gridEval (K := K) (partialSumPolynomial grid P) x
        = ∑ a ∈ grid,
            MvPolynomial.eval
              (Fin.snoc (fun i : Fin n => (x i : K)) a) P := by
          exact eval_partialSumPolynomial grid P (fun i : Fin n => (x i : K))
    _ = ∑ a : grid,
            MvPolynomial.eval
              (Fin.snoc (fun i : Fin n => (x i : K)) (a : K)) P := by
          rw [← sum_subtype_finset]
    _ = ∑ a : grid, gridEval (K := K) P (Fin.snoc x a) := by
          apply Finset.sum_congr rfl
          intro a _ha
          unfold gridEval
          rw [coe_snoc_gridPoint grid x a]

/--
Evaluating an honest polynomial sumcheck chain on grid points gives the honest chain
`PCP.Sumcheck.HonestChain` used in the telescoping sumcheck proof.
-/
def toHonestChain {grid : Finset K} {m : ℕ}
    {terminal : MvPolynomial (Fin m) K}
    (chain : PolynomialHonestChain (K := K) grid m terminal) :
    HonestChain (H := grid) (K := K) m
      (fun x : Fin m → grid =>
        MvPolynomial.eval (fun i : Fin m => (x i : K)) terminal) where
  Fseq := fun n x =>
    gridEval (K := K) (chain.poly n) x
  terminal_eq := by
    intro x
    unfold gridEval
    rw [chain.terminal_eq]
  step := by
    intro n hn x
    rw [chain.step hn]
    exact gridEval_partialSumPolynomial (K := K) (chain.poly (n + 1)) x
  zero_eq_sum := by
    unfold gridEval
    calc
      MvPolynomial.eval (fun i : Fin 0 => ((Fin.elim0 : Fin 0 → grid) i : K))
          (chain.poly 0)
          = MvPolynomial.eval Fin.elim0 (chain.poly 0) := by
            congr
            funext i
            exact Fin.elim0 i
      _ = ∑ x : Fin m → grid,
            MvPolynomial.eval (fun i : Fin m => (x i : K)) terminal :=
            chain.zero_eval

/--
If the terminal polynomial has zero sum over `grid^m`, there is an honest chain of grid tables
for it whose arity-zero value is `0`.
-/
theorem exists_honest_chain_from_terminal_polynomial_grid_sum_zero {grid : Finset K}
    {m : ℕ} (terminal : MvPolynomial (Fin m) K)
    (hzero :
      (∑ x : Fin m → grid,
        MvPolynomial.eval (fun i : Fin m => (x i : K)) terminal) = 0) :
    ∃ chain : HonestChain (H := grid) (K := K) m
        (fun x : Fin m → grid =>
          MvPolynomial.eval (fun i : Fin m => (x i : K)) terminal),
      chain.Fseq 0 Fin.elim0 = 0 := by
  rcases exists_polynomial_honest_chain (K := K) grid m terminal with ⟨polyChain⟩
  exact ⟨toHonestChain polyChain, by rw [(toHonestChain polyChain).zero_eq_sum, hzero]⟩

end PolynomialHonestChain

end

end Sumcheck
end PCP.DHK
