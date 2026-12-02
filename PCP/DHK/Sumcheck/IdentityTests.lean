import Mathlib.Algebra.MvPolynomial.CommRing
import PCP.Sumcheck.GridSoundness
import PCP.DHK.Sumcheck.Polynomials

/-!
# Polynomial identity tests for the sumcheck verifier

This file states Lemma 6.16 of Dinur–Harsha–Kindler (soundness of the sumcheck against a
low-degree prover) for the verifier that checks the partial-sum recurrence directly. The
claimed sumcheck polynomials `poly ρ n` (in `n` variables) and the terminal polynomial determine
the identities to be tested: the terminal check `poly ρ m = terminal ρ`, and for each `i < m`
the step check `poly ρ i (x) = ∑_{a ∈ grid} poly ρ (i + 1) (x, a)`. Each identity is tested at a
random point of `K^m`, so the checks need not be supplied as arbitrary
`checkLeft`/`checkRight` polynomials.
-/

namespace PCP.DHK
namespace Sumcheck
open Probability PCP.Sumcheck

open scoped BigOperators

noncomputable section

variable {K Rand : Type*}

/-- Restrict an ambient challenge point to its first `n` coordinates. -/
def prefixPoint {n m : ℕ} (h : n ≤ m) (z : Fin m → K) : Fin n → K :=
  fun i => z (Fin.castLE h i)

/--
Lift a polynomial in the first `n` coordinates to a polynomial in `m`
coordinates.
-/
def liftPrefixPolynomial [CommSemiring K] {n m : ℕ} (h : n ≤ m)
    (P : MvPolynomial (Fin n) K) : MvPolynomial (Fin m) K :=
  MvPolynomial.rename (Fin.castLE h) P

/-- Evaluation of a lifted prefix polynomial only depends on the prefix. -/
theorem eval_liftPrefixPolynomial [CommSemiring K] {n m : ℕ} (h : n ≤ m)
    (P : MvPolynomial (Fin n) K) (z : Fin m → K) :
    MvPolynomial.eval z (liftPrefixPolynomial (K := K) h P) =
      MvPolynomial.eval (prefixPoint h z) P := by
  unfold liftPrefixPolynomial prefixPoint MvPolynomial.eval
  rw [MvPolynomial.eval₂Hom_rename]
  rfl

/-- Lifting to ambient prefix coordinates does not increase total degree. -/
theorem totalDegree_liftPrefixPolynomial_le [CommSemiring K] {n m : ℕ}
    (h : n ≤ m) (P : MvPolynomial (Fin n) K) :
    (liftPrefixPolynomial (K := K) h P).totalDegree ≤ P.totalDegree := by
  unfold liftPrefixPolynomial
  exact MvPolynomial.totalDegree_rename_le _ _

/-- Left side of a sumcheck identity: for the terminal check (`none`) the claimed polynomial
`poly ρ m`; for the step check `some i` the polynomial `poly ρ i`, lifted to `m` variables. -/
def polynomialIdentityCheckLeft [Field K] {m : ℕ}
    (poly : Rand → (n : ℕ) → MvPolynomial (Fin n) K)
    (_terminal : Rand → MvPolynomial (Fin m) K)
    (check : Option (Fin m)) (ρ : Rand) : MvPolynomial (Fin m) K :=
  match check with
  | none => poly ρ m
  | some i => liftPrefixPolynomial (K := K) (Nat.le_of_lt i.2) (poly ρ i.1)

/-- Right side of a sumcheck identity: for the terminal check (`none`) the terminal polynomial
`terminal ρ`; for the step check `some i` the partial sum `∑_{a ∈ grid} poly ρ (i + 1) (·, a)`,
lifted to `m` variables. -/
def polynomialIdentityCheckRight [Field K] {m : ℕ}
    (grid : Finset K)
    (poly : Rand → (n : ℕ) → MvPolynomial (Fin n) K)
    (terminal : Rand → MvPolynomial (Fin m) K)
    (check : Option (Fin m)) (ρ : Rand) : MvPolynomial (Fin m) K :=
  match check with
  | none => terminal ρ
  | some i =>
      liftPrefixPolynomial (K := K) (Nat.le_of_lt i.2)
        (partialSumPolynomial (K := K) (n := i.1) grid (poly ρ (i.1 + 1)))

/-- The sumcheck identity `check` holds at the point `z : K^m`: its two sides have the same
value there. -/
def polynomialIdentityCheck [Field K] {m : ℕ}
    (grid : Finset K)
    (poly : Rand → (n : ℕ) → MvPolynomial (Fin n) K)
    (terminal : Rand → MvPolynomial (Fin m) K)
    (check : Option (Fin m)) (ρ : Rand) (z : Fin m → K) : Prop :=
  MvPolynomial.eval z (polynomialIdentityCheckLeft poly terminal check ρ) =
    MvPolynomial.eval z (polynomialIdentityCheckRight grid poly terminal check ρ)

/--
The two sides of the terminal check are distinct polynomials whenever `poly ρ m` and
`terminal ρ` differ at some point of the grid `grid^m`.
-/
theorem terminal_polynomialIdentityCheck_ne [Field K] {m : ℕ}
    (grid : Finset K)
    (poly : Rand → (n : ℕ) → MvPolynomial (Fin n) K)
    (terminal : Rand → MvPolynomial (Fin m) K)
    (ρ : Rand)
    (hwrong :
      ¬ ∀ x : Fin m → grid,
        MvPolynomial.eval (fun i : Fin m => (x i : K)) (poly ρ m) =
          MvPolynomial.eval (fun i : Fin m => (x i : K)) (terminal ρ)) :
    polynomialIdentityCheckLeft poly terminal none ρ ≠
      polynomialIdentityCheckRight grid poly terminal none ρ := by
  intro heq
  apply hwrong
  intro x
  have hpoly : poly ρ m = terminal ρ := by
    simpa [polynomialIdentityCheckLeft, polynomialIdentityCheckRight] using heq
  rw [hpoly]

/--
The two sides of the step check `i` are distinct polynomials whenever the partial-sum identity
`poly ρ i (x) = ∑_{a ∈ grid} poly ρ (i + 1) (x, a)` fails at some grid point `x`.
-/
theorem step_polynomialIdentityCheck_ne [Field K] {m : ℕ}
    (grid : Finset K)
    (poly : Rand → (n : ℕ) → MvPolynomial (Fin n) K)
    (terminal : Rand → MvPolynomial (Fin m) K)
    (i : Fin m) (ρ : Rand)
    (hwrong :
      ¬ ∀ x : Fin i.1 → grid,
        MvPolynomial.eval (fun j : Fin i.1 => (x j : K)) (poly ρ i.1) =
          ∑ a : grid,
            MvPolynomial.eval
              (fun j : Fin (i.1 + 1) =>
                ((Fin.snoc x a : Fin (i.1 + 1) → grid) j : K))
              (poly ρ (i.1 + 1))) :
    polynomialIdentityCheckLeft poly terminal (some i) ρ ≠
      polynomialIdentityCheckRight grid poly terminal (some i) ρ := by
  intro heq
  apply hwrong
  intro x
  let z : Fin m → K := fun j =>
    if hlt : j.1 < i.1 then (x ⟨j.1, hlt⟩ : K) else 0
  have hprefix :
      prefixPoint (K := K) (Nat.le_of_lt i.2) z =
        fun j : Fin i.1 => (x j : K) := by
    funext j
    change
      (if hlt : (Fin.castLE (Nat.le_of_lt i.2) j).1 < i.1 then
          (x ⟨(Fin.castLE (Nat.le_of_lt i.2) j).1, hlt⟩ : K)
        else 0) = (x j : K)
    have hj : (Fin.castLE (Nat.le_of_lt i.2) j).1 < i.1 := j.2
    rw [dite_eq_left hj]
    rfl
  have heval := congrArg (MvPolynomial.eval z) heq
  rw [polynomialIdentityCheckLeft, polynomialIdentityCheckRight,
    eval_liftPrefixPolynomial, eval_liftPrefixPolynomial, hprefix] at heval
  calc
    MvPolynomial.eval (fun j : Fin i.1 => (x j : K)) (poly ρ i.1)
        =
          MvPolynomial.eval (fun j : Fin i.1 => (x j : K))
            (partialSumPolynomial grid (poly ρ (i.1 + 1))) := heval
    _ = ∑ a : grid,
          MvPolynomial.eval
            (fun j : Fin (i.1 + 1) =>
              ((Fin.snoc x a : Fin (i.1 + 1) → grid) j : K))
            (poly ρ (i.1 + 1)) := by
          exact PolynomialHonestChain.gridEval_partialSumPolynomial
            (K := K) (grid := grid) (P := poly ρ (i.1 + 1)) x

/-- If `poly ρ m` and `terminal ρ` have total degree at most `d`, so does the difference of the
two sides of the terminal check. -/
theorem totalDegree_terminal_polynomialIdentityCheck_sub_le [Field K] {m d : ℕ}
    (grid : Finset K)
    (poly : Rand → (n : ℕ) → MvPolynomial (Fin n) K)
    (terminal : Rand → MvPolynomial (Fin m) K)
    (ρ : Rand)
    (hpoly_degree : (poly ρ m).totalDegree ≤ d)
    (hterminal_degree : (terminal ρ).totalDegree ≤ d) :
    (polynomialIdentityCheckLeft poly terminal none ρ -
        polynomialIdentityCheckRight grid poly terminal none ρ).totalDegree ≤ d := by
  have hsub :=
    MvPolynomial.totalDegree_sub
      (polynomialIdentityCheckLeft poly terminal none ρ)
      (polynomialIdentityCheckRight grid poly terminal none ρ)
  exact hsub.trans (max_le (by simpa [polynomialIdentityCheckLeft] using hpoly_degree)
    (by simpa [polynomialIdentityCheckRight] using hterminal_degree))

/-- If every `poly ρ n` has total degree at most `d`, so does the difference of the two sides
of each step check. -/
theorem totalDegree_step_polynomialIdentityCheck_sub_le [Field K] {m d : ℕ}
    (grid : Finset K)
    (poly : Rand → (n : ℕ) → MvPolynomial (Fin n) K)
    (terminal : Rand → MvPolynomial (Fin m) K)
    (i : Fin m) (ρ : Rand)
    (hpoly_degree : ∀ n : ℕ, (poly ρ n).totalDegree ≤ d) :
    (polynomialIdentityCheckLeft poly terminal (some i) ρ -
        polynomialIdentityCheckRight grid poly terminal (some i) ρ).totalDegree ≤ d := by
  have hleft :
      (polynomialIdentityCheckLeft poly terminal (some i) ρ).totalDegree ≤ d := by
    exact (totalDegree_liftPrefixPolynomial_le
      (K := K) (Nat.le_of_lt i.2) (poly ρ i.1)).trans (hpoly_degree i.1)
  have hpartial :
      (partialSumPolynomial grid (poly ρ (i.1 + 1))).totalDegree ≤ d :=
    totalDegree_partialSumPolynomial_le grid (poly ρ (i.1 + 1)) (hpoly_degree (i.1 + 1))
  have hright :
      (polynomialIdentityCheckRight grid poly terminal (some i) ρ).totalDegree ≤ d := by
    simpa [polynomialIdentityCheckRight] using
      (totalDegree_liftPrefixPolynomial_le
      (K := K) (Nat.le_of_lt i.2)
      (partialSumPolynomial (K := K) (n := i.1) grid (poly ρ (i.1 + 1)))).trans hpartial
  exact (MvPolynomial.totalDegree_sub
    (polynomialIdentityCheckLeft poly terminal (some i) ρ)
    (polynomialIdentityCheckRight grid poly terminal (some i) ρ)).trans
      (max_le hleft hright)

/--
Lemma 6.16 of Dinur–Harsha–Kindler for the polynomial partial-sum verifier. Assume every
accepting run satisfies `poly ρ 0 = 0` and passes the terminal and all step identity checks at
its random point, the terminal polynomial has nonzero sum over `grid^m` outside an event
`InitialBad` of probability at most `δInitial`, and all polynomials have total degree at most
`d`. Then the acceptance probability is at most `δInitial + (m + 1) · d / |K|`.

This is a specialization of
`PCP.Sumcheck.accept_prob_le_initialBad_add_polynomialIdentityChecksOnGrid`, which applies
Schwartz–Zippel to each of the `m + 1` identities.
-/
theorem accept_prob_le_initialBad_add_partialSumPolynomialChecksOnGrid
    [Field K] [Fintype K] [DecidableEq K]
    [Fintype Rand] [Nonempty Rand]
    (grid : Finset K)
    (poly : Rand → (n : ℕ) → MvPolynomial (Fin n) K)
    {m d : ℕ}
    (terminal : Rand → MvPolynomial (Fin m) K)
    (Accept : Rand × (Fin m → K) → Prop)
    (InitialBad : Rand → Prop)
    {δInitial : ℝ}
    (haccept_checks :
      ∀ (ρ : Rand) (z : Fin m → K), Accept (ρ, z) →
        MvPolynomial.eval Fin.elim0 (poly ρ 0) = 0 ∧
          polynomialIdentityCheck grid poly terminal none ρ z ∧
            ∀ i : Fin m, polynomialIdentityCheck grid poly terminal (some i) ρ z)
    (hterminal_grid_sum_ne :
      ∀ ρ : Rand, ¬ InitialBad ρ →
        (∑ x : Fin m → grid,
          MvPolynomial.eval (fun i : Fin m => (x i : K)) (terminal ρ)) ≠ 0)
    (hInitial : eventProb InitialBad ≤ δInitial)
    (hpoly_degree : ∀ (ρ : Rand) (n : ℕ), (poly ρ n).totalDegree ≤ d)
    (hterminal_degree : ∀ ρ : Rand, (terminal ρ).totalDegree ≤ d) :
    eventProb Accept ≤
      δInitial +
        (Fintype.card (Option (Fin m)) : ℝ) *
          ((d : ℝ) / (Fintype.card K : ℝ)) := by
  exact
    accept_prob_le_initialBad_add_polynomialIdentityChecksOnGrid
      (H := grid)
      (𝔽 := K)
      (Rand := Rand)
      (embed := fun x : grid => (x : K))
      (Fseq := fun ρ n x => MvPolynomial.eval x (poly ρ n))
      (m := m)
      (d := d)
      (terminal := fun ρ x => MvPolynomial.eval x (terminal ρ))
      (Accept := Accept)
      (InitialBad := InitialBad)
      (TerminalCheck := fun ρ z => polynomialIdentityCheck grid poly terminal none ρ z)
      (StepCheck := fun i ρ z => polynomialIdentityCheck grid poly terminal (some i) ρ z)
      (checkLeft := polynomialIdentityCheckLeft poly terminal)
      (checkRight := polynomialIdentityCheckRight grid poly terminal)
      (δInitial := δInitial)
      (haccept_checks := by
        intro ρ z haccept
        exact haccept_checks ρ z haccept)
      (hterminal_grid_sum_ne := by
        intro ρ hρ
        exact hterminal_grid_sum_ne ρ hρ)
      (hInitial := hInitial)
      (hTerminalCheck_eval := by
        intro ρ z hcheck
        exact hcheck)
      (hTerminal_poly_ne := by
        intro ρ hwrong
        exact terminal_polynomialIdentityCheck_ne grid poly terminal ρ hwrong)
      (hTerminal_degree := by
        intro ρ _hwrong
        exact totalDegree_terminal_polynomialIdentityCheck_sub_le
          grid poly terminal ρ (hpoly_degree ρ m) (hterminal_degree ρ))
      (hStepCheck_eval := by
        intro i ρ z hcheck
        exact hcheck)
      (hStep_poly_ne := by
        intro i ρ hwrong
        exact step_polynomialIdentityCheck_ne grid poly terminal i ρ hwrong)
      (hStep_degree := by
        intro i ρ _hwrong
        exact totalDegree_step_polynomialIdentityCheck_sub_le
          grid poly terminal i ρ (hpoly_degree ρ))

end

end Sumcheck
end PCP.DHK
