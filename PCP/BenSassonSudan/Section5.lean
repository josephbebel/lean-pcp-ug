import PCP.BenSassonSudan.FinalAssembly
import PCP.Composition.PaperSoundness

/-!
# Section 5: the three-test verifier and its soundness combination

Section 5 of Ben-Sasson–Sudan, *Simple PCPs with Poly-log Rate and Query Complexity*, builds the
main verifier out of three tests run on a shared random string:

1. the Reed–Solomon proximity test of Corollary 6 on `(p_A, π_A)`;
2. the vanishing Reed–Solomon proximity test of Corollary 8 on `(p_B, π_B)`;
3. the consistency test `p_B(β) = C(β, p_A(Aff₁ β), …, p_A(Aff_k β))` at a
   random field point `β`.

The verifier accepts iff all three accept, and the soundness argument splits on which of three
cases holds: `p_A` far, `p_B` far, or both close. In the last case
`section5Consistency_eventProb_le` (in `PCP.BenSassonSudan.FinalAssembly`) bounds the acceptance
probability of the third test.

This file proves the combination step: if the first two tests reject far oracles with
probability at least one half, the composite verifier rejects an unsatisfiable instance with
probability at least one half (`half_le_eventProb_reject_section5`), and, in the proximity
version, rejects an input far from every satisfying assignment with probability at least one half
(`half_le_eventProb_reject_section5_of_far`). The two proximity tests are hypotheses here; they
are supplied by Corollaries 6 and 8. The file also proves completeness of the third test and the
numerical condition for the paper's parameters.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

open scoped BigOperators

/-! ## Rejection of a conjunction of tests -/

/-- A verifier that accepts only when all three of its tests accept rejects at
least as often as any single test. -/
theorem le_eventProb_reject_of_three_tests {R : Type*} [Fintype R]
    (t₁ t₂ t₃ : R → Prop) {c : ℝ}
    (h : c ≤ Probability.eventProb (fun r => ¬ t₁ r) ∨
      c ≤ Probability.eventProb (fun r => ¬ t₂ r) ∨
      c ≤ Probability.eventProb (fun r => ¬ t₃ r)) :
    c ≤ Probability.eventProb (fun r => ¬ (t₁ r ∧ t₂ r ∧ t₃ r)) := by
  rcases h with h | h | h
  · exact h.trans (Probability.eventProb_mono (by tauto))
  · exact h.trans (Probability.eventProb_mono (by tauto))
  · exact h.trans (Probability.eventProb_mono (by tauto))

namespace UnivariateAlgebraicCSP

attribute [instance] UnivariateAlgebraicCSP.fieldF
  UnivariateAlgebraicCSP.fintypeF UnivariateAlgebraicCSP.decidableEqF

variable {k : ℕ} (P : UnivariateAlgebraicCSP k)

/-! ## The close case of Section 5 -/

/-- If `p_A` and `p_B` are `δ`-close to polynomials `A` and `B` with `B ≠ C(A)`, where `B` and
`C(A)` have degree at most `D`, every affine map has nonzero slope, and `(k + 1) δ + D / |F| ≤ 1/2`,
then the third test rejects a uniform field point with probability at least one half. In the
paper `k = 10` and `D = 4|H|`. -/
theorem half_le_eventProb_not_section5Consistency
    (A B : Polynomial P.F) (pA pB : P.F → P.F) (δ : ℝ) (D : ℕ)
    (hAclose : relativeDistance pA (fun x => A.eval x) ≤ δ)
    (hBclose : relativeDistance pB (fun x => B.eval x) ≤ δ)
    (haff : ∀ i : Fin k, (P.affine i).slope ≠ 0)
    (hBdeg : B.natDegree ≤ D)
    (hCdeg : (P.constraintPolynomial A).natDegree ≤ D)
    (hneq : B ≠ P.constraintPolynomial A)
    (hsmall : ((k + 1 : ℕ) : ℝ) * δ + (D : ℝ) / (Fintype.card P.F : ℝ) ≤ 1 / 2) :
    (1 : ℝ) / 2 ≤
      Probability.eventProb (fun x : P.F => ¬ P.section5Consistency pA pB x) := by
  have : Nonempty P.F := ⟨0⟩
  have h := P.section5Consistency_eventProb_le A B pA pB δ D hAclose hBclose
    haff hBdeg hCdeg hneq
  rw [Probability.eventProb_not_eq_one_sub]
  linarith

/-! ## Completeness of the third test -/

/-- **Section 5 completeness for the third test.** For every polynomial `A`, the oracles given by
the evaluation tables of `A` and of its constraint polynomial `C(A)` pass the consistency test at
every field point, so the third test accepts with probability one. No satisfiability hypothesis is
needed; satisfiability enters through `honest_constraintOracle_admissible`. -/
theorem section5Consistency_of_satisfies (A : Polynomial P.F) (x : P.F) :
    P.section5Consistency (fun y => A.eval y)
      (fun y => (P.constraintPolynomial A).eval y) x := by
  change (P.constraintPolynomial A).eval x =
    P.constraintOracleValue (fun y => A.eval y) x
  rw [P.constraintOracleValue_eq_constraintPolynomial_eval A
    (fun y => A.eval y) x (fun _ => rfl)]

/-- The honest constraint oracle `C(A)` of a satisfying assignment `A` has degree at most `4|H|`
and vanishes on `H`: it lies in the vanishing Reed–Solomon code that the second test of Section 5
checks. -/
theorem honest_constraintOracle_admissible (A : Polynomial P.F)
    (hA : P.Satisfies A) :
    (P.constraintPolynomial A).natDegree ≤ 4 * P.H.card ∧
      ∀ x ∈ P.H, (P.constraintPolynomial A).eval x = 0 :=
  ⟨P.natDegree_constraintPolynomial_le_four_mul_card A hA.1,
    fun x hx => P.constraintPolynomial_eval_eq_zero_of_satisfies A x hx hA⟩

/-! ## The Section 5 soundness combination -/

/-- **Section 5 soundness.** Let `P` be an unsatisfiable instance, let `pA` and `pB` be the two
claimed codewords, and let `testA`, `testB` be tests on a shared random string that reject with
probability at least one half when `pA` is `δ`-far from all polynomials of degree `≤ |H|`, resp.
`pB` is `δ`-far from the vanishing code of degree `4|H|`. Assume the constraint polynomial of every
assignment of degree `≤ |H|` has degree `≤ D`, `4|H| ≤ D`, and `(k + 1) δ + D / |F| ≤ 1/2`. If
the consistency point `point r` is at most as likely to hit any event as a uniform field element,
then the composite verifier rejects with probability at least one half.

`testA` and `testB` are the proximity tests of Corollaries 6 and 8. -/
theorem half_le_eventProb_reject_section5
    {Rand : Type*} [Fintype Rand] [Nonempty Rand]
    (pA pB : P.F → P.F) (testA testB : Rand → Prop) (point : Rand → P.F)
    (δ : ℝ) (D : ℕ)
    (haff : ∀ i : Fin k, (P.affine i).slope ≠ 0)
    (hDB : 4 * P.H.card ≤ D)
    (hDC : ∀ A : Polynomial P.F, A.natDegree ≤ P.H.card →
      (P.constraintPolynomial A).natDegree ≤ D)
    (hsmall : ((k + 1 : ℕ) : ℝ) * δ + (D : ℝ) / (Fintype.card P.F : ℝ) ≤ 1 / 2)
    (hpoint : ∀ E : P.F → Prop,
      Probability.eventProb (fun r => E (point r)) ≤ Probability.eventProb E)
    (hunsat : ¬ P.Accepts)
    (hA : (¬ ∃ A : Polynomial P.F, A.natDegree ≤ P.H.card ∧
        relativeDistance pA (fun x => A.eval x) ≤ δ) →
      (1 : ℝ) / 2 ≤ Probability.eventProb (fun r => ¬ testA r))
    (hB : (¬ ∃ B : Polynomial P.F, B.natDegree ≤ 4 * P.H.card ∧
        (∀ x ∈ P.H, B.eval x = 0) ∧
        relativeDistance pB (fun x => B.eval x) ≤ δ) →
      (1 : ℝ) / 2 ≤ Probability.eventProb (fun r => ¬ testB r)) :
    (1 : ℝ) / 2 ≤ Probability.eventProb (fun r : Rand =>
      ¬ (testA r ∧ testB r ∧ P.section5Consistency pA pB (point r))) := by
  classical
  by_cases hAfar : ¬ ∃ A : Polynomial P.F, A.natDegree ≤ P.H.card ∧
      relativeDistance pA (fun x => A.eval x) ≤ δ
  · exact le_eventProb_reject_of_three_tests _ _ _ (Or.inl (hA hAfar))
  by_cases hBfar : ¬ ∃ B : Polynomial P.F, B.natDegree ≤ 4 * P.H.card ∧
      (∀ x ∈ P.H, B.eval x = 0) ∧
      relativeDistance pB (fun x => B.eval x) ≤ δ
  · exact le_eventProb_reject_of_three_tests _ _ _ (Or.inr (Or.inl (hB hBfar)))
  obtain ⟨A, hAdeg, hAclose⟩ := not_not.mp hAfar
  obtain ⟨B, hBdeg, hBvanish, hBclose⟩ := not_not.mp hBfar
  refine le_eventProb_reject_of_three_tests _ _ _ (Or.inr (Or.inr ?_))
  have hthird := P.half_le_eventProb_not_section5Consistency A B pA pB δ D
    hAclose hBclose haff (hBdeg.trans hDB) (hDC A hAdeg)
    (P.constraintPolynomial_ne_of_not_accepts A B hunsat hAdeg hBvanish) hsmall
  have : Nonempty P.F := ⟨0⟩
  have hcons :
      Probability.eventProb (fun r : Rand => P.section5Consistency pA pB (point r)) ≤
        Probability.eventProb (fun x : P.F => P.section5Consistency pA pB x) :=
    hpoint _
  have hcons' :
      Probability.eventProb (fun x : P.F => P.section5Consistency pA pB x) ≤ 1 / 2 := by
    have := Probability.eventProb_not_eq_one_sub
      (fun x : P.F => P.section5Consistency pA pB x)
    linarith
  rw [Probability.eventProb_not_eq_one_sub]
  linarith

/-! ## The close case for the PCPP -/

/-- **Section 5 soundness for proximity to satisfying assignments.** The PCP form above uses
global unsatisfiability to obtain `B ≠ C(A)`. For a PCPP, the input may be far from the set of
satisfying assignments even when the instance itself is satisfiable. Here `hfar` says that `pA`
has distance at least `δ` from every satisfying assignment of degree `≤ |H|`, and the tests reject
at the smaller radius `η < δ`. A polynomial `A` within distance `η` of `pA` is then not
satisfying, which gives the same inequality `B ≠ C(A)`. The strict inequality `η < δ` is needed
because farness (as in `IsFarFromLanguage`) means distance `≥ δ` and closeness means distance
`≤ η`. Under the same degree and numeric hypotheses as `half_le_eventProb_reject_section5` (with
`η` in place of `δ`), the composite verifier rejects with probability at least one half. -/
theorem half_le_eventProb_reject_section5_of_far
    {Rand : Type*} [Fintype Rand] [Nonempty Rand]
    (pA pB : P.F → P.F) (testA testB : Rand → Prop)
    (point : Rand → P.F) (η δ : ℝ) (D : ℕ)
    (haff : ∀ i : Fin k, (P.affine i).slope ≠ 0)
    (hDB : 4 * P.H.card ≤ D)
    (hDC : ∀ A : Polynomial P.F, A.natDegree ≤ P.H.card →
      (P.constraintPolynomial A).natDegree ≤ D)
    (hsmall : ((k + 1 : ℕ) : ℝ) * η + (D : ℝ) / (Fintype.card P.F : ℝ) ≤ 1 / 2)
    (hpoint : ∀ E : P.F → Prop,
      Probability.eventProb (fun r => E (point r)) ≤ Probability.eventProb E)
    (hfar : ∀ A : Polynomial P.F, A.natDegree ≤ P.H.card → P.Satisfies A →
      δ ≤ relativeDistance pA (fun x => A.eval x))
    (hηδ : η < δ)
    (hA : (¬ ∃ A : Polynomial P.F, A.natDegree ≤ P.H.card ∧
        relativeDistance pA (fun x => A.eval x) ≤ η) →
      (1 : ℝ) / 2 ≤ Probability.eventProb (fun r => ¬ testA r))
    (hB : (¬ ∃ B : Polynomial P.F, B.natDegree ≤ 4 * P.H.card ∧
        (∀ x ∈ P.H, B.eval x = 0) ∧
        relativeDistance pB (fun x => B.eval x) ≤ η) →
      (1 : ℝ) / 2 ≤ Probability.eventProb (fun r => ¬ testB r)) :
    (1 : ℝ) / 2 ≤ Probability.eventProb (fun r : Rand =>
      ¬ (testA r ∧ testB r ∧ P.section5Consistency pA pB (point r))) := by
  classical
  by_cases hAfar : ¬ ∃ A : Polynomial P.F, A.natDegree ≤ P.H.card ∧
      relativeDistance pA (fun x => A.eval x) ≤ η
  · exact le_eventProb_reject_of_three_tests _ _ _ (Or.inl (hA hAfar))
  by_cases hBfar : ¬ ∃ B : Polynomial P.F, B.natDegree ≤ 4 * P.H.card ∧
      (∀ x ∈ P.H, B.eval x = 0) ∧
      relativeDistance pB (fun x => B.eval x) ≤ η
  · exact le_eventProb_reject_of_three_tests _ _ _ (Or.inr (Or.inl (hB hBfar)))
  obtain ⟨A, hAdeg, hAclose⟩ := not_not.mp hAfar
  obtain ⟨B, hBdeg, hBvanish, hBclose⟩ := not_not.mp hBfar
  refine le_eventProb_reject_of_three_tests _ _ _ (Or.inr (Or.inr ?_))
  have hneq : B ≠ P.constraintPolynomial A := by
    by_cases hAsat : P.Satisfies A
    · have hdist := hfar A hAdeg hAsat
      have hle : δ ≤ η := hdist.trans hAclose
      exfalso
      linarith
    · intro hEq
      apply hAsat
      refine ⟨hAdeg, ?_⟩
      intro x hx
      rw [← P.eval_constraintPolynomial A x, ← hEq]
      exact hBvanish x hx
  have hthird := P.half_le_eventProb_not_section5Consistency A B pA pB η D
    hAclose hBclose haff (hBdeg.trans hDB) (hDC A hAdeg) hneq hsmall
  have : Nonempty P.F := ⟨0⟩
  have hcons :
      Probability.eventProb (fun r : Rand => P.section5Consistency pA pB (point r)) ≤
        Probability.eventProb (fun x : P.F => P.section5Consistency pA pB x) :=
    hpoint _
  have hcons' :
      Probability.eventProb (fun x : P.F => P.section5Consistency pA pB x) ≤ 1 / 2 := by
    have := Probability.eventProb_not_eq_one_sub
      (fun x : P.F => P.section5Consistency pA pB x)
    linarith
  rw [Probability.eventProb_not_eq_one_sub]
  linarith

/-- For an assignment `A` of degree `≤ |H|`, the constraint polynomial has degree at most `4|H|`;
this is the hypothesis `hDC` of the soundness theorems with `D = 4|H|`. -/
theorem natDegree_constraintPolynomial_le_of_le
    (A : Polynomial P.F) (hA : A.natDegree ≤ P.H.card) :
    (P.constraintPolynomial A).natDegree ≤ 4 * P.H.card :=
  P.natDegree_constraintPolynomial_le_four_mul_card A hA

/-- The paper's arithmetic for an instance with ten affine maps (such as `deBruijnColoringCSP`),
`δ = 1/100` and `|H|/|F| ≤ 1/100`: `11 · (1/100) + 4|H|/|F| ≤ 15/100 ≤ 1/2`. -/
theorem section5_numeric_bound (P : UnivariateAlgebraicCSP 10)
    (hcard : (P.H.card : ℝ) / (Fintype.card P.F : ℝ) ≤ 1 / 100) :
    ((10 + 1 : ℕ) : ℝ) * (1 / 100) +
        ((4 * P.H.card : ℕ) : ℝ) / (Fintype.card P.F : ℝ) ≤ 1 / 2 := by
  have hcast : ((4 * P.H.card : ℕ) : ℝ) / (Fintype.card P.F : ℝ) =
      4 * ((P.H.card : ℝ) / (Fintype.card P.F : ℝ)) := by
    push_cast
    ring
  rw [hcast]
  norm_num
  linarith

end UnivariateAlgebraicCSP

end

end
end PCP.BenSassonSudan
