import PCP.BenSassonSudan.AlgebraicCSP
import PCP.BenSassonSudan.Composition
import PCP.Polynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Algebraic final assembly

This file formalizes the algebraic part of Section 5 of Ben-Sasson and Sudan. Given a univariate
algebraic CSP `P` and a candidate assignment polynomial `A`, it constructs the univariate
constraint polynomial `P_C` (`constraintPolynomial`), bounds its degree, and shows that it
vanishes on `H` when `A` satisfies `P`. It then bounds the acceptance probability of the final
consistency test, which compares an oracle `pB` with the constraint value computed from an
oracle `pA`, when both oracles are close to polynomials `A`, `B` with `B ≠ P_C(A)`
(`section5Consistency_eventProb_le`). The construction of a concrete univariate algebraic CSP
instance from a source problem is not part of this file.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

open scoped BigOperators

namespace AffineMap

variable {F : Type*} [Field F]

/-- The polynomial representing an affine map. -/
def polynomial (a : AffineMap F) : Polynomial F :=
  Polynomial.C a.slope * Polynomial.X + Polynomial.C a.offset

@[simp]
theorem eval_polynomial (a : AffineMap F) (x : F) :
    (a.polynomial).eval x = a.eval x := by
  simp [polynomial, AffineMap.eval]

theorem natDegree_polynomial_le (a : AffineMap F) :
    a.polynomial.natDegree ≤ 1 := by
  unfold polynomial
  calc
    (Polynomial.C a.slope * Polynomial.X + Polynomial.C a.offset).natDegree ≤
        max (Polynomial.C a.slope * Polynomial.X).natDegree
          (Polynomial.C a.offset).natDegree := Polynomial.natDegree_add_le _ _
    _ ≤ 1 := by
      apply max_le
      · simpa [pow_one] using
          (Polynomial.natDegree_C_mul_X_pow_le a.slope 1)
      · simp

theorem bijective_eval_of_slope_ne_zero (a : AffineMap F)
    (ha : a.slope ≠ 0) : Function.Bijective a.eval := by
  constructor
  · intro x y hxy
    apply mul_left_cancel₀ ha
    calc
      a.slope * x = a.eval x - a.offset := by simp [AffineMap.eval]
      _ = a.eval y - a.offset := by rw [hxy]
      _ = a.slope * y := by simp [AffineMap.eval]
  · intro y
    refine ⟨a.slope⁻¹ * (y - a.offset), ?_⟩
    simp only [AffineMap.eval]
    field_simp [ha]
    simp

/-- Precomposing with an affine map of nonzero slope does not change the probability, over a
uniform point, that two functions disagree. -/
theorem eventProb_affine_mismatch_eq
    [Fintype F] [DecidableEq F]
    (a : AffineMap F) (ha : a.slope ≠ 0) (p q : F → F) :
    Probability.eventProb (fun x => p (a.eval x) ≠ q (a.eval x)) =
      Probability.eventProb (fun x => p x ≠ q x) := by
  let e : F ≃ F := Equiv.ofBijective a.eval (a.bijective_eval_of_slope_ne_zero ha)
  change Probability.eventProb (fun x => (fun y : F => p y ≠ q y) (e x)) =
    Probability.eventProb (fun x => p x ≠ q x)
  exact Probability.eventProb_equiv e
    (fun x : F => p (a.eval x) ≠ q (a.eval x))
    (fun x : F => p x ≠ q x) (fun _ => Iff.rfl)

end AffineMap

namespace UnivariateAlgebraicCSP

attribute [instance] UnivariateAlgebraicCSP.fieldF
  UnivariateAlgebraicCSP.fintypeF UnivariateAlgebraicCSP.decidableEqF

variable {k : ℕ} (P : UnivariateAlgebraicCSP k)

/-- Degree bound for substituting univariate polynomials `f i` into a multivariate polynomial
`p`: if every monomial `m` of `p` has weighted degree `∑ m i * deg (f i) ≤ D`, the result has
degree at most `D`. -/
theorem natDegree_eval₂_le_of_weighted
    {σ R : Type*} [Field R] [DecidableEq σ]
    (p : MvPolynomial σ R) (f : σ → Polynomial R) (D : ℕ)
    (h : ∀ m ∈ p.support,
      ∑ i ∈ m.support, m i * (f i).natDegree ≤ D) :
    (MvPolynomial.eval₂ (Polynomial.C : R →+* Polynomial R) f p).natDegree ≤ D := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [MvPolynomial.eval₂_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.eval₂_monomial]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  calc
    (m.prod (fun i e => f i ^ e)).natDegree ≤
        ∑ i ∈ m.support, (f i ^ m i).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ m.support, m i * (f i).natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      exact Polynomial.natDegree_pow_le
    _ ≤ D := h m hm

/-- The polynomial substituted for coordinate `i` of the constraint. -/
def assignmentSubstitution (A : Polynomial P.F) (i : Fin (k + 1)) : Polynomial P.F :=
  Fin.cases Polynomial.X
    (fun j => A.comp ((P.affine j).polynomial)) i

@[simp]
theorem assignmentSubstitution_zero (A : Polynomial P.F) :
    P.assignmentSubstitution A 0 = Polynomial.X := by
  rfl

@[simp]
theorem assignmentSubstitution_succ (A : Polynomial P.F) (i : Fin k) :
    P.assignmentSubstitution A i.succ = A.comp ((P.affine i).polynomial) := by
  rfl

theorem eval_assignmentSubstitution_zero (A : Polynomial P.F) (x : P.F) :
    (P.assignmentSubstitution A 0).eval x = x := by
  simp

theorem eval_assignmentSubstitution_succ (A : Polynomial P.F) (i : Fin k) (x : P.F) :
    (P.assignmentSubstitution A i.succ).eval x =
      A.eval ((P.affine i).eval x) := by
  rw [assignmentSubstitution_succ, Polynomial.eval_comp,
    AffineMap.eval_polynomial]

theorem natDegree_assignmentSubstitution_zero_le (A : Polynomial P.F) :
    (P.assignmentSubstitution A 0).natDegree ≤ 1 := by
  simp

theorem natDegree_assignmentSubstitution_succ_le
    (A : Polynomial P.F) (i : Fin k) :
    (P.assignmentSubstitution A i.succ).natDegree ≤ A.natDegree := by
  rw [assignmentSubstitution_succ]
  calc
    (A.comp ((P.affine i).polynomial)).natDegree ≤
        A.natDegree * ((P.affine i).polynomial).natDegree :=
      Polynomial.natDegree_comp_le
    _ ≤ A.natDegree * 1 :=
      Nat.mul_le_mul_left _ (AffineMap.natDegree_polynomial_le _)
    _ = A.natDegree := Nat.mul_one _

theorem weighted_substitution_degree_le
    (A : Polynomial P.F) (m : (Fin (k + 1)) →₀ ℕ)
    (hm : m ∈ P.C.support) :
    ∑ i ∈ m.support, m i * (P.assignmentSubstitution A i).natDegree ≤
      P.H.card + 3 * A.natDegree := by
  have hm0 : m 0 ≤ P.H.card := by
    have hdeg : m 0 ≤ P.C.degreeOf 0 :=
      MvPolynomial.le_degreeOf_of_mem_support 0 hm
    exact hdeg.trans (by exact_mod_cast P.firstDegree)
  have hsum :
      (∑ i ∈ m.support,
        m i * (P.assignmentSubstitution A i).natDegree) ≤
        ∑ i ∈ m.support,
          m i * (if i = 0 then 1 else A.natDegree) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hi0 : i = 0
    · subst i
      exact Nat.mul_le_mul_left _ (P.natDegree_assignmentSubstitution_zero_le A)
    · have hi' : ∃ j : Fin k, i = j.succ := by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact False.elim (hi0 rfl)
        · exact ⟨j, rfl⟩
      rcases hi' with ⟨j, rfl⟩
      simp only [Fin.succ_ne_zero, ↓reduceIte]
      exact Nat.mul_le_mul_left _ (P.natDegree_assignmentSubstitution_succ_le A j)
  calc
    ∑ i ∈ m.support, m i * (P.assignmentSubstitution A i).natDegree ≤
        ∑ i ∈ m.support, m i * (if i = 0 then 1 else A.natDegree) := hsum
    _ = ∑ i : Fin (k + 1), m i * (if i = 0 then 1 else A.natDegree) := by
      apply Finset.sum_subset (Finset.subset_univ m.support)
      intro i hi hi'
      have hmi : m i = 0 := by
        by_contra hmi
        exact hi' (Finsupp.mem_support_iff.mpr hmi)
      simp [hmi]
    _ = m 0 + A.natDegree * ∑ i : Fin k, m i.succ := by
      rw [Fin.sum_univ_succ]
      simp [Nat.mul_comm]
      rw [Finset.mul_sum]
    _ ≤ P.H.card + 3 * A.natDegree := by
      apply Nat.add_le_add hm0
      simpa [Nat.mul_comm] using
        (Nat.mul_le_mul_left A.natDegree (P.remainingTotalDegree m hm))

/-- Section 5's univariate polynomial obtained by substituting the assignment
polynomial into every non-first coordinate of the constraint. -/
def constraintPolynomial (A : Polynomial P.F) : Polynomial P.F :=
  MvPolynomial.eval₂ (Polynomial.C : P.F →+* Polynomial P.F)
    (P.assignmentSubstitution A) P.C

/-- The pointwise constraint value used by the final Section 5 consistency
test when its assignment oracle is an arbitrary function rather than a
polynomial table. -/
def constraintOracleValue (p : P.F → P.F) (x : P.F) : P.F :=
  MvPolynomial.eval
    (Fin.cons x (fun i => p ((P.affine i).eval x))) P.C

/-- The final Section 5 consistency test at the point `x`: the oracle `pB` equals the constraint
value computed from the oracle `pA`. -/
def section5Consistency (pA pB : P.F → P.F) (x : P.F) : Prop :=
  pB x = P.constraintOracleValue pA x

theorem eval_constraintPolynomial (A : Polynomial P.F) (x : P.F) :
    (P.constraintPolynomial A).eval x =
      MvPolynomial.eval (P.evalArgs A x) P.C := by
  rw [constraintPolynomial, MvPolynomial.polynomial_eval_eval₂]
  have hC : (Polynomial.evalRingHom x).comp
      (Polynomial.C : P.F →+* Polynomial P.F) = (RingHom.id P.F) := by
    ext a
    simp
  have hsub :
      (fun i : Fin (k + 1) =>
        Polynomial.eval x (P.assignmentSubstitution A i)) =
        P.evalArgs A x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [UnivariateAlgebraicCSP.evalArgs]
    · simp [UnivariateAlgebraicCSP.evalArgs, AffineMap.eval_polynomial]
  rw [hC, hsub]
  rfl

theorem constraintPolynomial_eval_eq_zero_of_satisfies
    (A : Polynomial P.F) (x : P.F) (hx : x ∈ P.H)
    (hA : P.Satisfies A) :
    (P.constraintPolynomial A).eval x = 0 := by
  rw [P.eval_constraintPolynomial]
  exact hA.2 x hx

theorem constraintOracleValue_eq_constraintPolynomial_eval
    (A : Polynomial P.F) (pA : P.F → P.F) (x : P.F)
    (hA : ∀ i : Fin k, pA ((P.affine i).eval x) = A.eval ((P.affine i).eval x)) :
    P.constraintOracleValue pA x = (P.constraintPolynomial A).eval x := by
  rw [P.eval_constraintPolynomial]
  apply congrArg (fun v : (Fin (k + 1) → P.F) => MvPolynomial.eval v P.C)
  funext i
  refine Fin.cases rfl (fun j => hA j) i

/-- `deg P_C(A) ≤ |H| + 3 · deg A`. -/
theorem natDegree_constraintPolynomial_le (A : Polynomial P.F) :
    (P.constraintPolynomial A).natDegree ≤ P.H.card + 3 * A.natDegree := by
  unfold constraintPolynomial
  apply natDegree_eval₂_le_of_weighted
  intro m hm
  exact P.weighted_substitution_degree_le A m hm

theorem natDegree_constraintPolynomial_le_four_mul_card
    (A : Polynomial P.F) (hA : A.natDegree ≤ P.H.card) :
    (P.constraintPolynomial A).natDegree ≤ 4 * P.H.card := by
  calc
    (P.constraintPolynomial A).natDegree ≤
        P.H.card + 3 * A.natDegree := P.natDegree_constraintPolynomial_le A
    _ ≤ P.H.card + 3 * P.H.card := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 hA) _
    _ = 4 * P.H.card := by omega

/-- If `A` satisfies `P`, the table of `P_C(A)` on `S` is a codeword of the Reed–Solomon code of
degree below `|H| + 3 · deg A + 1` that vanishes on `H`. -/
theorem constraintPolynomial_mem_vanishingReedSolomonCode
    (S : Finset P.F) (A : Polynomial P.F) (hA : P.Satisfies A) :
    evaluationTable S (P.constraintPolynomial A) ∈
      vanishingReedSolomonCode S P.H
        (P.H.card + 3 * A.natDegree + 1) := by
  refine ⟨P.constraintPolynomial A, ?_, ?_, rfl⟩
  · unfold DegreeLessThan
    by_cases hzero : P.constraintPolynomial A = 0
    · rw [hzero]
      exact WithBot.bot_lt_coe _
    · apply (Polynomial.natDegree_lt_iff_degree_lt hzero).mp
      exact Nat.lt_succ_of_le (P.natDegree_constraintPolynomial_le A)
  · intro x hx
    exact P.constraintPolynomial_eval_eq_zero_of_satisfies A x hx hA

/-- If `P` has no satisfying assignment, no polynomial `B` vanishing on `H` equals `P_C(A)` for an
`A` of degree at most `|H|`. -/
theorem constraintPolynomial_ne_of_not_accepts
    (A B : Polynomial P.F) (hunsat : ¬ P.Accepts)
    (hAdeg : A.natDegree ≤ P.H.card)
    (hBvanish : ∀ x ∈ P.H, B.eval x = 0) :
    B ≠ P.constraintPolynomial A := by
  intro hEq
  apply hunsat
  refine ⟨A, hAdeg, ?_⟩
  intro x hx
  rw [← P.eval_constraintPolynomial A x, ← hEq]
  exact hBvanish x hx

/-- Soundness of the Section 5 consistency test. If `pA` and `pB` are `δ`-close to the polynomials
`A` and `B`, all affine maps of `P` have nonzero slope, `B` and `P_C(A)` have degree at most `D`,
and `B ≠ P_C(A)`, then the test accepts a uniform point with probability at most
`(k + 1) δ + D / |F|`. -/
theorem section5Consistency_eventProb_le
    (A B : Polynomial P.F) (pA pB : P.F → P.F) (δ : ℝ) (D : ℕ)
    (hAclose : relativeDistance pA (fun x => A.eval x) ≤ δ)
    (hBclose : relativeDistance pB (fun x => B.eval x) ≤ δ)
    (haff : ∀ i : Fin k, (P.affine i).slope ≠ 0)
    (hBdeg : B.natDegree ≤ D)
    (hCdeg : (P.constraintPolynomial A).natDegree ≤ D)
    (hneq : B ≠ P.constraintPolynomial A) :
    Probability.eventProb (fun x => P.section5Consistency pA pB x) ≤
      ((k + 1 : ℕ) : ℝ) * δ + (D : ℝ) / (Fintype.card P.F : ℝ) := by
  classical
  let badB : P.F → Prop := fun x => pB x ≠ B.eval x
  let badA : Fin k → P.F → Prop := fun i x =>
    pA ((P.affine i).eval x) ≠ A.eval ((P.affine i).eval x)
  let badRoot : P.F → Prop := fun x =>
    B.eval x = (P.constraintPolynomial A).eval x
  have hbadB : Probability.eventProb badB ≤ δ := by
    calc
      Probability.eventProb badB = relativeDistance pB (fun x => B.eval x) := by
        simpa [badB] using
          (eventProb_mismatch_eq_relativeDistance pB (fun x => B.eval x))
      _ ≤ δ := hBclose
  have hbadA : ∀ i : Fin k, Probability.eventProb (badA i) ≤ δ := by
    intro i
    calc
      Probability.eventProb (badA i) =
          Probability.eventProb (fun x : P.F => pA x ≠ A.eval x) := by
        simpa [badA] using
          (AffineMap.eventProb_affine_mismatch_eq
            (P.affine i) (haff i) pA (fun x => A.eval x))
      _ = relativeDistance pA (fun x => A.eval x) := by
        exact eventProb_mismatch_eq_relativeDistance pA (fun x => A.eval x)
      _ ≤ δ := hAclose
  have hbadA_union :
      Probability.eventProb (fun x : P.F => ∃ i : Fin k, badA i x) ≤
        (k : ℝ) * δ := by
    calc
      Probability.eventProb (fun x : P.F => ∃ i : Fin k, badA i x) ≤
          ∑ i : Fin k, Probability.eventProb (badA i) :=
        Probability.eventProb_exists_le_sum badA
      _ ≤ ∑ _i : Fin k, δ := by
        exact Finset.sum_le_sum (fun i _hi => hbadA i)
      _ = (k : ℝ) * δ := by simp
  have hdiff : B - P.constraintPolynomial A ≠ 0 :=
    sub_ne_zero.mpr hneq
  have hdiffdeg : (B - P.constraintPolynomial A).natDegree ≤ D := by
    simpa using (Polynomial.natDegree_sub_le_of_le hBdeg hCdeg)
  have hroot : Probability.eventProb badRoot ≤
      (D : ℝ) / (Fintype.card P.F : ℝ) := by
    have hroot0 :=
      PCP.polynomial_zero_eventProb_le_natDegree_div_card
        (B - P.constraintPolynomial A) hdiff
    have hrootdegree :
        ((B - P.constraintPolynomial A).natDegree : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast hdiffdeg
    calc
      Probability.eventProb badRoot =
          Probability.eventProb (fun x : P.F =>
            (B - P.constraintPolynomial A).eval x = 0) := by
        apply congrArg (fun E : P.F → Prop => Probability.eventProb E)
        funext x
        apply propext
        simp [badRoot, Polynomial.eval_sub, sub_eq_zero]
      _ ≤ ((B - P.constraintPolynomial A).natDegree : ℝ) /
          (Fintype.card P.F : ℝ) := hroot0
      _ ≤ (D : ℝ) / (Fintype.card P.F : ℝ) := by
        exact div_le_div_of_nonneg_right hrootdegree (Nat.cast_nonneg _)
  have hsplit : ∀ x : P.F,
      P.section5Consistency pA pB x →
        badB x ∨ (∃ i : Fin k, badA i x) ∨ badRoot x := by
    intro x hx
    by_cases hBbad : badB x
    · exact Or.inl hBbad
    · by_cases hAgood : ∀ i : Fin k, ¬ badA i x
      · have hBval : pB x = B.eval x := by
          by_contra h
          exact hBbad (by simpa [badB] using h)
        have hAvals : ∀ i : Fin k,
            pA ((P.affine i).eval x) = A.eval ((P.affine i).eval x) := by
          intro i
          by_contra h
          exact hAgood i (by simpa [badA] using h)
        have hcons : pB x = (P.constraintPolynomial A).eval x := by
          calc
            pB x = P.constraintOracleValue pA x := by
              simpa [section5Consistency] using hx
            _ = (P.constraintPolynomial A).eval x :=
              P.constraintOracleValue_eq_constraintPolynomial_eval A pA x hAvals
        exact Or.inr (Or.inr (by simpa [badRoot] using hBval.symm.trans hcons))
      · have hAbad : ∃ i : Fin k, badA i x := by
          by_contra hnone
          apply hAgood
          intro i hi
          exact hnone ⟨i, hi⟩
        exact Or.inr (Or.inl hAbad)
  have hunion := Probability.eventProb_union3_le
    (Bad := fun x : P.F => P.section5Consistency pA pB x)
    (A := badB)
    (B := fun x : P.F => ∃ i : Fin k, badA i x)
    (C := badRoot) hsplit
  calc
    Probability.eventProb (fun x => P.section5Consistency pA pB x) ≤
        Probability.eventProb badB +
          Probability.eventProb (fun x : P.F => ∃ i : Fin k, badA i x) +
            Probability.eventProb badRoot := hunion
    _ ≤ δ + (k : ℝ) * δ + (D : ℝ) / (Fintype.card P.F : ℝ) := by
      linarith
    _ = ((k + 1 : ℕ) : ℝ) * δ +
        (D : ℝ) / (Fintype.card P.F : ℝ) := by
      norm_num
      ring

/-- The case `k = 9` of `section5Consistency_eventProb_le`: acceptance probability at most
`10 δ + D / |F|`. -/
theorem section5Consistency_eventProb_le_nine
    (P : UnivariateAlgebraicCSP 9) (A B : Polynomial P.F)
    (pA pB : P.F → P.F) (δ : ℝ) (D : ℕ)
    (hAclose : relativeDistance pA (fun x => A.eval x) ≤ δ)
    (hBclose : relativeDistance pB (fun x => B.eval x) ≤ δ)
    (haff : ∀ i : Fin 9, (P.affine i).slope ≠ 0)
    (hBdeg : B.natDegree ≤ D)
    (hCdeg : (P.constraintPolynomial A).natDegree ≤ D)
    (hneq : B ≠ P.constraintPolynomial A) :
    Probability.eventProb (fun x => P.section5Consistency pA pB x) ≤
      10 * δ + (D : ℝ) / (Fintype.card P.F : ℝ) := by
  simpa using
    (P.section5Consistency_eventProb_le A B pA pB δ D hAclose hBclose
      haff hBdeg hCdeg hneq)

/-- The case `k = 9` with `deg A ≤ |H|` and `D = 4 |H|`: acceptance probability at most
`10 δ + 4 |H| / |F|`. -/
theorem section5Consistency_eventProb_le_nine_four_mul_card
    (P : UnivariateAlgebraicCSP 9) (A B : Polynomial P.F)
    (pA pB : P.F → P.F) (δ : ℝ)
    (hAclose : relativeDistance pA (fun x => A.eval x) ≤ δ)
    (hBclose : relativeDistance pB (fun x => B.eval x) ≤ δ)
    (haff : ∀ i : Fin 9, (P.affine i).slope ≠ 0)
    (hAdeg : A.natDegree ≤ P.H.card)
    (hBdeg : B.natDegree ≤ 4 * P.H.card)
    (hneq : B ≠ P.constraintPolynomial A) :
    Probability.eventProb (fun x => P.section5Consistency pA pB x) ≤
      10 * δ + ((4 * P.H.card : ℕ) : ℝ) / (Fintype.card P.F : ℝ) := by
  exact P.section5Consistency_eventProb_le_nine A B pA pB δ
    (4 * P.H.card) hAclose hBclose haff hBdeg
    (P.natDegree_constraintPolynomial_le_four_mul_card A hAdeg) hneq

end UnivariateAlgebraicCSP

end
end
end PCP.BenSassonSudan
