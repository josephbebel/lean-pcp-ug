import PCP.DHK.ExternalIngredients

/-!
# Quadratic-constraint verifier for the initial Hadamard verifier

The finite-field core of the arithmetic verifier in DHK Lemma 6.8 (Dinur–Harsha–Kindler, the
initial verifier).

Given a finite family of quadratic constraints `Q_t(z) = 0`, the verifier samples random
coefficients `λ_t` and checks the random linear combination

`∑ t, λ_t Q_t(z) = 0`.

Completeness is immediate. If some constraint is violated, the sampled combination is a nonzero
linear form in `λ`, so it vanishes with probability exactly `1 / |K|`. The file packages this as
an `InitialVerifierCertificate` (`toInitialVerifierCertificate`).
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace ExternalIngredients

variable {Constraint Coord K Instance Proof : Type*}

/-- A finite quadratic constraint system over coordinates `Coord`. -/
structure QuadraticConstraintSystem (Constraint Coord K : Type*) where
  constraint : Constraint → QuadraticPolynomialData Coord K

namespace QuadraticConstraintSystem
open Codes Probability

variable [Fintype Constraint] [Fintype Coord]
variable [Field K]

variable (Q : QuadraticConstraintSystem Constraint Coord K)

/-- A vector satisfies every quadratic constraint. -/
def validVector (x : Coord → K) : Prop :=
  ∀ t : Constraint, (Q.constraint t).eval x = 0

/-- Random linear combination of all constraints. -/
def linearCombination (coeff : Constraint → K) : QuadraticPolynomialData Coord K where
  constant := ∑ t : Constraint, coeff t * (Q.constraint t).constant
  linear := fun i => ∑ t : Constraint, coeff t * (Q.constraint t).linear i
  quadratic := fun ij => ∑ t : Constraint, coeff t * (Q.constraint t).quadratic ij

/--
Evaluation of the sampled constraint is the corresponding linear combination
of individual constraint evaluations.
-/
theorem linearCombination_eval
    (coeff : Constraint → K) (x : Coord → K) :
    (Q.linearCombination coeff).eval x =
      ∑ t : Constraint, coeff t * (Q.constraint t).eval x := by
  unfold linearCombination QuadraticPolynomialData.eval Hadamard.quadraticPolynomialEval
  have hlinear :
      (∑ i : Coord, (∑ t : Constraint, coeff t * (Q.constraint t).linear i) * x i) =
        ∑ t : Constraint, coeff t * ∑ i : Coord, (Q.constraint t).linear i * x i := by
    calc
      (∑ i : Coord, (∑ t : Constraint, coeff t * (Q.constraint t).linear i) * x i)
          = ∑ i : Coord, ∑ t : Constraint,
              (coeff t * (Q.constraint t).linear i) * x i := by
            apply Finset.sum_congr rfl
            intro i _hi
            rw [Finset.sum_mul]
      _ = ∑ t : Constraint, ∑ i : Coord,
              (coeff t * (Q.constraint t).linear i) * x i := by
            rw [Finset.sum_comm]
      _ = ∑ t : Constraint, coeff t * ∑ i : Coord,
              (Q.constraint t).linear i * x i := by
            apply Finset.sum_congr rfl
            intro t _ht
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _hi
            ring
  have hquadratic :
      (∑ ij : Coord × Coord,
          (∑ t : Constraint, coeff t * (Q.constraint t).quadratic ij) *
            (x ij.1 * x ij.2)) =
        ∑ t : Constraint, coeff t *
          ∑ ij : Coord × Coord, (Q.constraint t).quadratic ij * (x ij.1 * x ij.2) := by
    calc
      (∑ ij : Coord × Coord,
          (∑ t : Constraint, coeff t * (Q.constraint t).quadratic ij) *
            (x ij.1 * x ij.2))
          = ∑ ij : Coord × Coord, ∑ t : Constraint,
              (coeff t * (Q.constraint t).quadratic ij) * (x ij.1 * x ij.2) := by
            apply Finset.sum_congr rfl
            intro ij _hij
            rw [Finset.sum_mul]
      _ = ∑ t : Constraint, ∑ ij : Coord × Coord,
              (coeff t * (Q.constraint t).quadratic ij) * (x ij.1 * x ij.2) := by
            rw [Finset.sum_comm]
      _ = ∑ t : Constraint, coeff t *
            ∑ ij : Coord × Coord, (Q.constraint t).quadratic ij * (x ij.1 * x ij.2) := by
            apply Finset.sum_congr rfl
            intro t _ht
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ij _hij
            ring
  rw [hlinear, hquadratic]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _ht
  ring

/-- Valid vectors pass every sampled random linear combination. -/
theorem linearCombination_eval_eq_zero_of_validVector
    {x : Coord → K} (hvalid : Q.validVector x) (coeff : Constraint → K) :
    (Q.linearCombination coeff).eval x = 0 := by
  rw [Q.linearCombination_eval]
  apply Finset.sum_eq_zero
  intro t _ht
  rw [hvalid t]
  simp

variable [Fintype K] [DecidableEq K] [DecidableEq Constraint]

set_option linter.unusedSectionVars false in
/--
If one constraint is violated at `x`, a random linear combination vanishes at `x` with
probability exactly `1 / |K|`.
-/
theorem linearCombination_zero_eventProb_of_constraint_ne_zero
    {x : Coord → K} {t₀ : Constraint}
    (ht₀ : (Q.constraint t₀).eval x ≠ 0) :
    eventProb (fun coeff : Constraint → K => (Q.linearCombination coeff).eval x = 0) =
      1 / (Fintype.card K : ℝ) := by
  have hevent :
      (fun coeff : Constraint → K => (Q.linearCombination coeff).eval x = 0) =
        (fun coeff : Constraint → K =>
          Hadamard.hadamard (fun t : Constraint => (Q.constraint t).eval x) coeff = 0) := by
    funext coeff
    apply propext
    constructor
    · intro h
      simpa [Q.linearCombination_eval, Hadamard.hadamard] using h
    · intro h
      simpa [Q.linearCombination_eval, Hadamard.hadamard] using h
  rw [hevent]
  exact Hadamard.linearFiber_eventProb
    (c := fun t : Constraint => (Q.constraint t).eval x) (i := t₀) ht₀ 0

set_option linter.unusedSectionVars false in
/--
Soundness of the random-linear-combination verifier for an invalid vector:
the acceptance probability is at most `1 / |K|`.
-/
theorem linearCombination_zero_eventProb_le_one_div_card_of_not_validVector
    {x : Coord → K} (hinvalid : ¬ Q.validVector x) :
    eventProb (fun coeff : Constraint → K => (Q.linearCombination coeff).eval x = 0) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  have hviolated : ∃ t : Constraint, (Q.constraint t).eval x ≠ 0 := by
    by_contra hnone
    apply hinvalid
    intro t
    by_contra ht
    exact hnone ⟨t, fun hzero => ht hzero⟩
  rcases hviolated with ⟨t₀, ht₀⟩
  rw [Q.linearCombination_zero_eventProb_of_constraint_ne_zero ht₀]

set_option linter.unusedSectionVars false in
/--
The same soundness with the weaker bound `2 / |K|`, the error of the initial verifier certificate.
-/
theorem linearCombination_zero_eventProb_le_two_div_card_of_not_validVector
    {x : Coord → K} (hinvalid : ¬ Q.validVector x) :
    eventProb (fun coeff : Constraint → K => (Q.linearCombination coeff).eval x = 0) ≤
      2 / (Fintype.card K : ℝ) := by
  have hone :=
    Q.linearCombination_zero_eventProb_le_one_div_card_of_not_validVector hinvalid
  have h12 :
      1 / (Fintype.card K : ℝ) ≤ 2 / (Fintype.card K : ℝ) := by
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  exact hone.trans h12

/--
The `InitialVerifierCertificate` of an instance-indexed quadratic constraint system.

The proof predicate `validProof` and the map `proofVector` from proofs to coordinate vectors are
parameters, with `hvalid_iff` saying that a proof is valid exactly when its vector satisfies all
constraints; the verifier checks random linear combinations of the constraints.
-/
def toInitialVerifierCertificate
    (system : Instance → QuadraticConstraintSystem Constraint Coord K)
    (validProof : Instance → Proof → Prop)
    (proofVector : Proof → Coord → K)
    (hvalid_iff :
      ∀ {inst : Instance} {π : Proof},
        validProof inst π ↔ (system inst).validVector (proofVector π)) :
    InitialVerifierCertificate Coord K (Constraint → K) Instance Proof where
  poly := fun inst coeff => (system inst).linearCombination coeff
  validProof := validProof
  proofVector := proofVector
  completeness := by
    intro inst π hvalid coeff
    exact (system inst).linearCombination_eval_eq_zero_of_validVector
      ((hvalid_iff (inst := inst) (π := π)).1 hvalid) coeff
  soundness := by
    intro inst π hinvalid
    apply (system inst).linearCombination_zero_eventProb_le_two_div_card_of_not_validVector
    intro hvalid
    exact hinvalid ((hvalid_iff (inst := inst) (π := π)).2 hvalid)

end QuadraticConstraintSystem

end ExternalIngredients

end

end PCP.DHK
