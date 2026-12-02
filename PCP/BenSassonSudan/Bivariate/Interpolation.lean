import PCP.BenSassonSudan.Bivariate.Testing
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.LinearAlgebra.Lagrange

/-!
# Finite interpolation for the Polishchuk–Spielman product codes

This file formalizes the interpolation step preceding the bivariate distance estimate in
Ben-Sasson–Sudan, *Simple PCPs with Poly-log Rate and Query Complexity*. A closest univariate
polynomial on every row is interpolated over the second-coordinate nodes (`psRowInterpolate`),
producing a single bivariate polynomial with the required partial-degree bounds; the column
construction `psColumnInterpolate` is the symmetric step used for the second one-sided distance.
The file ends with the comparisons of the two one-sided product distances with averages of row
and column distances (`psFirstDegreeDistance_le_restricted_row_average`,
`psSecondDegreeDistance_le_full_column_average`).
-/

namespace PCP.BenSassonSudan
section

noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Embed a univariate polynomial into one chosen variable of a bivariate
polynomial. -/
def psLiftPolynomial (i : Fin 2) (p : Polynomial F) : MvPolynomial (Fin 2) F :=
  Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F)
    (MvPolynomial.X i) p

omit [Fintype F] [DecidableEq F] in
theorem psLiftPolynomial_eval (i : Fin 2) (p : Polynomial F) (v : Fin 2 → F) :
    MvPolynomial.eval v (psLiftPolynomial i p) = p.eval (v i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      change MvPolynomial.eval v
          (Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F)
            (MvPolynomial.X i) (p + q)) = _
      rw [Polynomial.eval₂_add, map_add]
      have hp' : MvPolynomial.eval v
          (Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F)
            (MvPolynomial.X i) p) = Polynomial.eval (v i) p := by
        simpa [psLiftPolynomial] using hp
      have hq' : MvPolynomial.eval v
          (Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F)
            (MvPolynomial.X i) q) = Polynomial.eval (v i) q := by
        simpa [psLiftPolynomial] using hq
      rw [hp', hq', Polynomial.eval_add]
  | monomial n a =>
      change MvPolynomial.eval v
          (Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F)
            (MvPolynomial.X i) (Polynomial.monomial n a)) = _
      rw [Polynomial.eval₂_monomial, map_mul, map_pow]
      simp [Polynomial.eval]

omit [Fintype F] [DecidableEq F] in
theorem psLiftPolynomial_as_sum (i : Fin 2) (p : Polynomial F) :
    psLiftPolynomial i p = ∑ n ∈ p.support,
      MvPolynomial.C (p.coeff n) * MvPolynomial.X i ^ n := by
  conv_lhs =>
    rw [psLiftPolynomial, p.as_sum_support_C_mul_X_pow]
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X_pow]

omit [Fintype F] [DecidableEq F] in
theorem psLiftPolynomial_degreeOf_le (i j : Fin 2) (p : Polynomial F) :
    MvPolynomial.degreeOf i (psLiftPolynomial j p) ≤
      if i = j then p.natDegree else 0 := by
  rw [psLiftPolynomial_as_sum]
  apply (MvPolynomial.degreeOf_sum_le i (p.support) (fun n =>
    MvPolynomial.C (p.coeff n) * MvPolynomial.X j ^ n)).trans
  apply Finset.sup_le
  intro n hn
  by_cases hij : i = j
  · simp only [ite_eq_left hij]
    subst j
    calc
      MvPolynomial.degreeOf i
          (MvPolynomial.C (p.coeff n) * MvPolynomial.X i ^ n) ≤
          MvPolynomial.degreeOf i (MvPolynomial.X i ^ n) :=
        MvPolynomial.degreeOf_C_mul_le _ _ _
      _ = n := MvPolynomial.degreeOf_X_self_pow _ _
      _ ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp n hn
  · simp only [ite_eq_right hij]
    calc
      MvPolynomial.degreeOf i
          (MvPolynomial.C (p.coeff n) * MvPolynomial.X j ^ n) ≤
          MvPolynomial.degreeOf i (MvPolynomial.X j ^ n) :=
        MvPolynomial.degreeOf_C_mul_le _ _ _
      _ = 0 := MvPolynomial.degreeOf_X_pow_of_ne n hij
      _ ≤ 0 := le_rfl

/-- Extend a row-indexed polynomial family by zero outside its finite node set, so that the
interpolation sum can be written over `F`-valued nodes. -/
def psRowExtend (B : Finset F) (row : B → Polynomial F) (b : F) : Polynomial F := by
  classical
  exact if hb : b ∈ B then row ⟨b, hb⟩ else 0

/-- The bivariate polynomial obtained by interpolating a polynomial on every
second-coordinate row. -/
def psRowInterpolate (B : Finset F) (row : B → Polynomial F) :
    MvPolynomial (Fin 2) F :=
  ∑ b ∈ B, psLiftPolynomial 0 (psRowExtend B row b) *
    psLiftPolynomial 1 (Lagrange.basis B id b)

omit [Fintype F] in
theorem psRowInterpolate_degreeOf_zero_le (B : Finset F) (row : B → Polynomial F)
    (d : ℕ) (hrow : ∀ b, (row b).natDegree ≤ d) :
    MvPolynomial.degreeOf 0 (psRowInterpolate B row) ≤ d := by
  rw [psRowInterpolate]
  apply (MvPolynomial.degreeOf_sum_le 0 B (fun b =>
    psLiftPolynomial 0 (psRowExtend B row b) *
      psLiftPolynomial 1 (Lagrange.basis B id b))).trans
  apply Finset.sup_le
  intro b hb
  have hrowb : (psRowExtend B row b).natDegree ≤ d := by
    simpa [psRowExtend, hb] using hrow ⟨b, hb⟩
  have hmul := MvPolynomial.degreeOf_mul_le 0
    (psLiftPolynomial 0 (psRowExtend B row b))
    (psLiftPolynomial 1 (Lagrange.basis B id b))
  have hleft := psLiftPolynomial_degreeOf_le 0 0 (psRowExtend B row b)
  have hright := psLiftPolynomial_degreeOf_le 0 1 (Lagrange.basis B id b)
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hright' : MvPolynomial.degreeOf 0
      (psLiftPolynomial 1 (Lagrange.basis B id b)) = 0 := by
    exact le_antisymm (by simpa [hne] using hright) (Nat.zero_le _)
  calc
    MvPolynomial.degreeOf 0
        (psLiftPolynomial 0 (psRowExtend B row b) *
          psLiftPolynomial 1 (Lagrange.basis B id b)) ≤
        MvPolynomial.degreeOf 0 (psLiftPolynomial 0 (psRowExtend B row b)) +
          MvPolynomial.degreeOf 0 (psLiftPolynomial 1 (Lagrange.basis B id b)) := hmul
    _ ≤ (psRowExtend B row b).natDegree + 0 :=
      Nat.add_le_add hleft (le_of_eq hright')
    _ ≤ d := by simpa using hrowb

omit [Fintype F] in
theorem psLagrangeBasis_natDegree_le (B : Finset F) (b : F) (hb : b ∈ B) :
    (Lagrange.basis B id b).natDegree ≤ B.card - 1 := by
  have hinj : Set.InjOn (id : F → F) (B : Set F) := by
    intro x hx y hy hxy
    exact hxy
  apply (Polynomial.natDegree_le_iff_degree_le).2
  rw [Lagrange.degree_basis hinj hb]

omit [Fintype F] in
theorem psRowInterpolate_degreeOf_one_le (B : Finset F) (row : B → Polynomial F) :
    MvPolynomial.degreeOf 1 (psRowInterpolate B row) ≤ B.card - 1 := by
  rw [psRowInterpolate]
  apply (MvPolynomial.degreeOf_sum_le 1 B (fun b =>
    psLiftPolynomial 0 (psRowExtend B row b) *
      psLiftPolynomial 1 (Lagrange.basis B id b))).trans
  apply Finset.sup_le
  intro b hb
  have hmul := MvPolynomial.degreeOf_mul_le 1
    (psLiftPolynomial 0 (psRowExtend B row b))
    (psLiftPolynomial 1 (Lagrange.basis B id b))
  have hleft := psLiftPolynomial_degreeOf_le 1 0 (psRowExtend B row b)
  have hright := psLiftPolynomial_degreeOf_le 1 1 (Lagrange.basis B id b)
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hleft' : MvPolynomial.degreeOf 1
      (psLiftPolynomial 0 (psRowExtend B row b)) = 0 := by
    exact le_antisymm (by simpa [hne] using hleft) (Nat.zero_le _)
  have hright' : MvPolynomial.degreeOf 1
      (psLiftPolynomial 1 (Lagrange.basis B id b)) ≤ B.card - 1 := by
    have hright'' : MvPolynomial.degreeOf 1
        (psLiftPolynomial 1 (Lagrange.basis B id b)) ≤
          (Lagrange.basis B id b).natDegree := by
      simpa using hright
    exact hright''.trans (psLagrangeBasis_natDegree_le B b hb)
  calc
    MvPolynomial.degreeOf 1
        (psLiftPolynomial 0 (psRowExtend B row b) *
          psLiftPolynomial 1 (Lagrange.basis B id b)) ≤
        MvPolynomial.degreeOf 1 (psLiftPolynomial 0 (psRowExtend B row b)) +
          MvPolynomial.degreeOf 1 (psLiftPolynomial 1 (Lagrange.basis B id b)) := hmul
    _ ≤ 0 + (B.card - 1) := Nat.add_le_add hleft'.le hright'
    _ = B.card - 1 := Nat.zero_add _

omit [Fintype F] in
theorem psRowInterpolate_eval (B : Finset F) (row : B → Polynomial F)
    (b : B) (x : F) :
    MvPolynomial.eval ![x, (b : F)] (psRowInterpolate B row) =
      (row b).eval x := by
  let vals : F → F := fun c => (psRowExtend B row c).eval x
  have hinj : Set.InjOn (id : F → F) (B : Set F) := by
    intro a ha c hc hac
    exact hac
  have hinterp := Lagrange.eval_interpolate_at_node vals hinj b.property
  rw [psRowInterpolate, MvPolynomial.eval_sum]
  simp only [MvPolynomial.eval_mul, psLiftPolynomial_eval]
  have hext : vals (b : F) = (row b).eval x := by
    simp [vals, psRowExtend, b.property]
  rw [← hext]
  simpa [vals, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, psRowExtend] using hinterp

omit [Fintype F] in
theorem psRowInterpolate_mem_firstDegreeCode
    (A B : Finset F) (d : ℕ) (row : B → Polynomial F)
    (hrow : ∀ b, (row b).natDegree ≤ d) :
    psBivariateEval A B (psRowInterpolate B row) ∈ psFirstDegreeCode A B d := by
  change psBivariateEval A B (psRowInterpolate B row) ∈
    psBivariateCode A B d (B.card - 1)
  exact ⟨psRowInterpolate B row,
    psRowInterpolate_degreeOf_zero_le B row d hrow,
    psRowInterpolate_degreeOf_one_le B row,
    rfl⟩

/-- Extend a column-indexed polynomial family by zero outside its finite node
set. -/
def psColumnExtend (A : Finset F) (column : A → Polynomial F) (a : F) :
    Polynomial F := by
  classical
  exact if ha : a ∈ A then column ⟨a, ha⟩ else 0

/-- The bivariate polynomial obtained by interpolating a polynomial on every
first-coordinate column. -/
def psColumnInterpolate (A : Finset F) (column : A → Polynomial F) :
    MvPolynomial (Fin 2) F :=
  ∑ a ∈ A, psLiftPolynomial 0 (Lagrange.basis A id a) *
    psLiftPolynomial 1 (psColumnExtend A column a)

omit [Fintype F] in
theorem psColumnInterpolate_degreeOf_zero_le (A : Finset F)
    (column : A → Polynomial F) :
    MvPolynomial.degreeOf 0 (psColumnInterpolate A column) ≤ A.card - 1 := by
  rw [psColumnInterpolate]
  apply (MvPolynomial.degreeOf_sum_le 0 A (fun a =>
    psLiftPolynomial 0 (Lagrange.basis A id a) *
      psLiftPolynomial 1 (psColumnExtend A column a))).trans
  apply Finset.sup_le
  intro a ha
  have hmul := MvPolynomial.degreeOf_mul_le 0
    (psLiftPolynomial 0 (Lagrange.basis A id a))
    (psLiftPolynomial 1 (psColumnExtend A column a))
  have hleft := psLiftPolynomial_degreeOf_le 0 0 (Lagrange.basis A id a)
  have hright := psLiftPolynomial_degreeOf_le 0 1 (psColumnExtend A column a)
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hleft' : MvPolynomial.degreeOf 0
      (psLiftPolynomial 0 (Lagrange.basis A id a)) ≤ A.card - 1 := by
    have hleft'' : MvPolynomial.degreeOf 0
        (psLiftPolynomial 0 (Lagrange.basis A id a)) ≤
        (Lagrange.basis A id a).natDegree := by
      simpa using hleft
    exact hleft''.trans (psLagrangeBasis_natDegree_le A a ha)
  have hright' : MvPolynomial.degreeOf 0
      (psLiftPolynomial 1 (psColumnExtend A column a)) = 0 := by
    exact le_antisymm (by simpa [hne] using hright) (Nat.zero_le _)
  calc
    MvPolynomial.degreeOf 0
        (psLiftPolynomial 0 (Lagrange.basis A id a) *
          psLiftPolynomial 1 (psColumnExtend A column a)) ≤
        MvPolynomial.degreeOf 0 (psLiftPolynomial 0 (Lagrange.basis A id a)) +
          MvPolynomial.degreeOf 0 (psLiftPolynomial 1 (psColumnExtend A column a)) := hmul
    _ ≤ (A.card - 1) + 0 := Nat.add_le_add hleft' (le_of_eq hright')
    _ = A.card - 1 := Nat.add_zero _

omit [Fintype F] in
theorem psColumnInterpolate_degreeOf_one_le (A : Finset F)
    (column : A → Polynomial F) (d : ℕ)
    (hcolumn : ∀ a, (column a).natDegree ≤ d) :
    MvPolynomial.degreeOf 1 (psColumnInterpolate A column) ≤ d := by
  rw [psColumnInterpolate]
  apply (MvPolynomial.degreeOf_sum_le 1 A (fun a =>
    psLiftPolynomial 0 (Lagrange.basis A id a) *
      psLiftPolynomial 1 (psColumnExtend A column a))).trans
  apply Finset.sup_le
  intro a ha
  have hcolumna : (psColumnExtend A column a).natDegree ≤ d := by
    simpa [psColumnExtend, ha] using hcolumn ⟨a, ha⟩
  have hmul := MvPolynomial.degreeOf_mul_le 1
    (psLiftPolynomial 0 (Lagrange.basis A id a))
    (psLiftPolynomial 1 (psColumnExtend A column a))
  have hleft := psLiftPolynomial_degreeOf_le 1 0 (Lagrange.basis A id a)
  have hright := psLiftPolynomial_degreeOf_le 1 1 (psColumnExtend A column a)
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hleft' : MvPolynomial.degreeOf 1
      (psLiftPolynomial 0 (Lagrange.basis A id a)) = 0 := by
    exact le_antisymm (by simpa [hne] using hleft) (Nat.zero_le _)
  have hright' : MvPolynomial.degreeOf 1
      (psLiftPolynomial 1 (psColumnExtend A column a)) ≤ d := by
    simpa [psColumnExtend, ha] using hright.trans hcolumna
  calc
    MvPolynomial.degreeOf 1
        (psLiftPolynomial 0 (Lagrange.basis A id a) *
          psLiftPolynomial 1 (psColumnExtend A column a)) ≤
        MvPolynomial.degreeOf 1 (psLiftPolynomial 0 (Lagrange.basis A id a)) +
          MvPolynomial.degreeOf 1 (psLiftPolynomial 1 (psColumnExtend A column a)) := hmul
    _ ≤ 0 + d := Nat.add_le_add hleft'.le hright'
    _ = d := Nat.zero_add _

omit [Fintype F] in
theorem psColumnInterpolate_eval (A : Finset F) (column : A → Polynomial F)
    (a : A) (y : F) :
    MvPolynomial.eval ![(a : F), y] (psColumnInterpolate A column) =
      (column a).eval y := by
  let vals : F → F := fun c => (psColumnExtend A column c).eval y
  have hinj : Set.InjOn (id : F → F) (A : Set F) := by
    intro x hx c hc hxc
    exact hxc
  have hinterp := Lagrange.eval_interpolate_at_node vals hinj a.property
  rw [psColumnInterpolate, MvPolynomial.eval_sum]
  simp only [MvPolynomial.eval_mul, psLiftPolynomial_eval]
  have hext : vals (a : F) = (column a).eval y := by
    simp [vals, psColumnExtend, a.property]
  rw [← hext]
  simpa [vals, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, psColumnExtend, mul_comm] using hinterp

omit [Fintype F] in
theorem psColumnInterpolate_mem_secondDegreeCode
    (A B : Finset F) (d : ℕ) (column : A → Polynomial F)
    (hcolumn : ∀ a, (column a).natDegree ≤ d) :
    psBivariateEval A B (psColumnInterpolate A column) ∈
      psSecondDegreeCode A B d := by
  change psBivariateEval A B (psColumnInterpolate A column) ∈
    psBivariateCode A B (A.card - 1) d
  exact ⟨psColumnInterpolate A column,
    psColumnInterpolate_degreeOf_zero_le A column,
    psColumnInterpolate_degreeOf_one_le A column d hcolumn,
    rfl⟩

omit [Field F] [Fintype F] in
/-- For words `x, y` indexed by `C` and a nonempty `A ⊆ C`, the relative distance of their
restrictions to `A` is at most `|C| / |A|` times their relative distance. This counting step
supplies the factor `|Lβ| / |L₀''|` for the row distance. -/
theorem psRelativeDistance_restrict_le
    {A C : Finset F} (hA : A.Nonempty) (hAC : A ⊆ C)
    (x y : Word C F) :
    relativeDistance
        (fun a : A => x ⟨(a : F), hAC a.property⟩)
        (fun a : A => y ⟨(a : F), hAC a.property⟩)
      ≤ ((C.card : ℝ) / (A.card : ℝ)) * relativeDistance x y := by
  classical
  let f : A → C := fun a => ⟨(a : F), hAC a.property⟩
  let badA : Finset A := Finset.univ.filter (fun a => x (f a) ≠ y (f a))
  let badC : Finset C := Finset.univ.filter (fun c => x c ≠ y c)
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun z : C => (z : F)) hab
  have himage : badA.image f ⊆ badC := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
    have ha' : x (f a) ≠ y (f a) := by
      simpa [badA] using ha
    simpa [badC] using ha'
  have hcard : badA.card ≤ badC.card := by
    calc
      badA.card = (badA.image f).card := by
        symm
        exact Finset.card_image_of_injective badA hf
      _ ≤ badC.card := Finset.card_le_card himage
  have hAcard : (0 : ℝ) < A.card := by
    exact_mod_cast hA.card_pos
  have hC : C.Nonempty := hA.mono hAC
  have hCcard : (0 : ℝ) < C.card := by
    exact_mod_cast hC.card_pos
  have hdistA :
      relativeDistance
          (fun a : A => x (f a))
          (fun a : A => y (f a)) =
        (badA.card : ℝ) / (A.card : ℝ) := by
    simp [relativeDistance, PCP.RobustLTC.relativeDistance,
      PCP.RobustLTC.hammingDistance, badA, f]
  have hdistC :
      relativeDistance x y = (badC.card : ℝ) / (C.card : ℝ) := by
    simp [relativeDistance, PCP.RobustLTC.relativeDistance,
      PCP.RobustLTC.hammingDistance, badC]
  rw [show (fun a : A => x ⟨(a : F), hAC a.property⟩) = fun a => x (f a) by rfl,
    show (fun a : A => y ⟨(a : F), hAC a.property⟩) = fun a => y (f a) by rfl,
    hdistA, hdistC]
  calc
    (badA.card : ℝ) / (A.card : ℝ) ≤
        (badC.card : ℝ) / (A.card : ℝ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hAcard.le
    _ = ((C.card : ℝ) / (A.card : ℝ)) *
        ((badC.card : ℝ) / (C.card : ℝ)) := by
      field_simp [ne_of_gt hAcard, ne_of_gt hCcard]

theorem psFirstDegreeDistance_le_avg_row_distance
    (A B : Finset F) (d : ℕ)
    (f : Word (A × B) F) (row : B → Polynomial F)
    (hrow : ∀ b, (row b).natDegree ≤ d) :
    psFirstDegreeDistance A B d f ≤
      Probability.avg (fun b : B =>
        relativeDistance
          (fun a : A => f (a, b))
          (evaluationTable A (row b))) := by
  have hcode := psRowInterpolate_mem_firstDegreeCode A B d row hrow
  have hdist : psFirstDegreeDistance A B d f ≤
      relativeDistance f (psBivariateEval A B (psRowInterpolate B row)) :=
    distanceFromCode_le (C := psFirstDegreeCode A B d) (x := f) hcode
  calc
    psFirstDegreeDistance A B d f ≤
        relativeDistance f (psBivariateEval A B (psRowInterpolate B row)) := hdist
    _ = Probability.eventProb (fun p : A × B =>
        f p ≠ psBivariateEval A B (psRowInterpolate B row) p) := by
      exact (eventProb_mismatch_eq_relativeDistance _ _).symm
    _ = Probability.avg (fun b : B => Probability.eventProb (fun a : A =>
        f (a, b) ≠ psBivariateEval A B (psRowInterpolate B row) (a, b))) := by
      exact Probability.eventProb_prod_eq_avg_left _
    _ = Probability.avg (fun b : B =>
        relativeDistance
          (fun a : A => f (a, b))
          (evaluationTable A (row b))) := by
      apply Probability.avg_eq_of_const
      intro b
      rw [eventProb_mismatch_eq_relativeDistance]
      congr 1
      funext a
      simp [psBivariateEval, psRowInterpolate_eval B row b a.1,
        evaluationTable]

/-- The first one-sided product distance of `f` is at most `κ` times the average, over rows `b`,
of the relative distance of the full row word on `C b` from the degree-`d` polynomial `row b`,
when `f` restricts each full row word and `|C b| / |A| = κ` for every `b`. The proof applies
`psRelativeDistance_restrict_le` row by row and averages. -/
theorem psFirstDegreeDistance_le_restricted_row_average
    (A B : Finset F) (hA : A.Nonempty)
    (C : B → Finset F) (hAC : ∀ b : B, A ⊆ C b) (d : ℕ)
    (f : Word (A × B) F)
    (fullRow : ∀ b : B, Word (C b) F)
    (row : B → Polynomial F)
    (hrow : ∀ b, (row b).natDegree ≤ d)
    (hrestriction : ∀ (a : A) (b : B),
      f (a, b) = fullRow b ⟨(a : F), hAC b a.property⟩)
    (κ : ℝ)
    (hfactor : ∀ b : B, ((C b).card : ℝ) / (A.card : ℝ) = κ) :
    psFirstDegreeDistance A B d f ≤
      κ * Probability.avg (fun b : B =>
        relativeDistance (fullRow b) (evaluationTable (C b) (row b))) := by
  have hpoint : ∀ b : B,
      relativeDistance
          (fun a : A => f (a, b))
          (evaluationTable A (row b)) ≤
        κ * relativeDistance (fullRow b) (evaluationTable (C b) (row b)) := by
    intro b
    have hrestrict := psRelativeDistance_restrict_le hA (hAC b)
      (fullRow b) (evaluationTable (C b) (row b))
    have hleft :
        (fun a : A => f (a, b)) =
          (fun a : A => (fullRow b) ⟨(a : F), hAC b a.property⟩) := by
      funext a
      exact hrestriction a b
    have hright :
        (evaluationTable A (row b)) =
          (fun a : A =>
            evaluationTable (C b) (row b) ⟨(a : F), hAC b a.property⟩) := by
      funext a
      rfl
    rw [hleft, hright]
    calc
      relativeDistance
          (fun a : A => (fullRow b) ⟨(a : F), hAC b a.property⟩)
          (fun a : A =>
            evaluationTable (C b) (row b) ⟨(a : F), hAC b a.property⟩) ≤
          ((C b).card : ℝ) / (A.card : ℝ) *
            relativeDistance (fullRow b) (evaluationTable (C b) (row b)) :=
        hrestrict
      _ = κ * relativeDistance (fullRow b) (evaluationTable (C b) (row b)) := by
        rw [hfactor b]
  calc
    psFirstDegreeDistance A B d f ≤
        Probability.avg (fun b : B =>
          relativeDistance (fun a : A => f (a, b))
            (evaluationTable A (row b))) :=
      psFirstDegreeDistance_le_avg_row_distance A B d f row hrow
    _ ≤ Probability.avg (fun b : B =>
        κ * relativeDistance (fullRow b) (evaluationTable (C b) (row b))) :=
      Probability.avg_le_avg hpoint
    _ = κ * Probability.avg (fun b : B =>
        relativeDistance (fullRow b) (evaluationTable (C b) (row b))) := by
      exact Probability.avg_mul_left _ _

theorem psSecondDegreeDistance_le_avg_column_distance
    (A B : Finset F) (d : ℕ)
    (f : Word (A × B) F) (column : A → Polynomial F)
    (hcolumn : ∀ a, (column a).natDegree ≤ d) :
    psSecondDegreeDistance A B d f ≤
      Probability.avg (fun a : A =>
        relativeDistance
          (fun b : B => f (a, b))
          (evaluationTable B (column a))) := by
  have hcode := psColumnInterpolate_mem_secondDegreeCode A B d column hcolumn
  have hdist : psSecondDegreeDistance A B d f ≤
      relativeDistance f (psBivariateEval A B (psColumnInterpolate A column)) :=
    distanceFromCode_le (C := psSecondDegreeCode A B d) (x := f) hcode
  calc
    psSecondDegreeDistance A B d f ≤
        relativeDistance f (psBivariateEval A B (psColumnInterpolate A column)) := hdist
    _ = Probability.eventProb (fun p : A × B =>
        f p ≠ psBivariateEval A B (psColumnInterpolate A column) p) := by
      exact (eventProb_mismatch_eq_relativeDistance _ _).symm
    _ = Probability.avg (fun a : A => Probability.eventProb (fun b : B =>
        f (a, b) ≠ psBivariateEval A B (psColumnInterpolate A column) (a, b))) := by
      exact Probability.eventProb_prod_eq_avg_right _
    _ = Probability.avg (fun a : A =>
        relativeDistance
          (fun b : B => f (a, b))
          (evaluationTable B (column a))) := by
      apply Probability.avg_eq_of_const
      intro a
      rw [eventProb_mismatch_eq_relativeDistance]
      congr 1
      funext b
      simp [psBivariateEval, psColumnInterpolate_eval A column a b.1,
        evaluationTable]

/-- The second one-sided product distance of `f` is at most the average, over columns `a`, of
the relative distance of the column word from the degree-`d` polynomial `column a`, when `f`
agrees with the column words pointwise. Unlike the row case, the product and the columns have the
same index set `B`, so no cardinality factor appears. -/
theorem psSecondDegreeDistance_le_full_column_average
    (A B : Finset F) (d : ℕ)
    (f : Word (A × B) F)
    (fullColumn : A → Word B F)
    (column : A → Polynomial F)
    (hcolumn : ∀ a, (column a).natDegree ≤ d)
    (hrestriction : ∀ (a : A) (b : B), f (a, b) = fullColumn a b) :
    psSecondDegreeDistance A B d f ≤
      Probability.avg (fun a : A =>
        relativeDistance (fullColumn a) (evaluationTable B (column a))) := by
  have hpoint : ∀ a : A,
      relativeDistance (fun b : B => f (a, b))
          (evaluationTable B (column a)) ≤
        relativeDistance (fullColumn a) (evaluationTable B (column a)) := by
    intro a
    have hword : (fun b : B => f (a, b)) = fullColumn a := by
      funext b
      exact hrestriction a b
    rw [hword]
  calc
    psSecondDegreeDistance A B d f ≤
        Probability.avg (fun a : A =>
          relativeDistance (fun b : B => f (a, b))
            (evaluationTable B (column a))) :=
      psSecondDegreeDistance_le_avg_column_distance A B d f column hcolumn
    _ ≤ Probability.avg (fun a : A =>
        relativeDistance (fullColumn a) (evaluationTable B (column a))) :=
      Probability.avg_le_avg hpoint

end
end
end PCP.BenSassonSudan
