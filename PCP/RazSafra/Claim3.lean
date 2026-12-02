import PCP.Polynomial.SchwartzZippel
import PCP.RazSafra.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Raz–Safra, Claim 3: the β-bound from plane geometry

This module proves the algebraic estimate and the conditional-probability reduction behind Claim 3
of Raz–Safra (RS97), *A Sub-Constant Error-Probability Low-Degree Test, and a Sub-Constant
Error-Probability PCP Characterization of NP*.  For the plane-vs-plane consistency graph over
`F^d`, Claim 3 states

  `β(G_T) ≤ α + 1/|F|`,   where `α = r / |F|`.

The argument has two parts:

* **Algebraic part** (Schwartz–Zippel): two distinct univariate polynomials of degree `≤ r`
  agree on at most an `r/|F|` fraction of `F` (`distinct_lowdeg_agree_prob_le`).  The
  restrictions of two disagreeing plane polynomials to their common line are two such
  polynomials, so the point where a random third plane meets the line lands in their agreement
  set with probability `≤ α`.

* **Incidence counting**: a random third plane misses the common line with probability
  `≤ 1/|F|`; otherwise it meets it in a point, and consistency with both endpoints forces that
  point into the agreement set.  Summing gives `β ≤ α + 1/|F|`.

The reduction `rs97_claim3_betaBound` takes the agreement and miss bounds as hypotheses.  The
theorems for the sampling model `Option F × Aux` take an `IsClaim3Witness`, which identifies the
agreement and miss events with events of the model.  This file does not construct that witness,
nor prove the incidence bounds for actual plane sampling in `F^d`.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)

noncomputable section

/-! ### Distinct low-degree univariate polynomials rarely agree -/

variable {F : Type*} [Field F]

/--
**Pointwise agreement = vanishing of the difference.**  Two univariate
polynomials agree at `x` iff their difference vanishes at `x`.
-/
lemma eval_eq_iff_sub_eval_zero (f g : Polynomial F) (x : F) :
    f.eval x = g.eval x ↔ (f - g).eval x = 0 := by
  rw [Polynomial.eval_sub, sub_eq_zero]

variable [Fintype F] [DecidableEq F]

/--
**Schwartz–Zippel agreement bound.**

Two distinct univariate polynomials `f ≠ g`, each of degree `≤ r`, agree on
at most an `r/|F|` fraction of the field: the probability that a uniformly
random `x : F` satisfies `f.eval x = g.eval x` is at most `r / |F|`.

In RS97 Claim 3 the restrictions of two disagreeing plane polynomials to their common line are
such a pair.
-/
theorem distinct_lowdeg_agree_prob_le
    (f g : Polynomial F) (r : ℕ)
    (hf : f.natDegree ≤ r) (hg : g.natDegree ≤ r) (hne : f ≠ g) :
    eventProb (fun x : F => f.eval x = g.eval x) ≤ (r : ℝ) / (Fintype.card F : ℝ) := by
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  -- Rewrite the agreement event as the root event of the difference.
  have hev : (fun x : F => f.eval x = g.eval x)
      = (fun x : F => (f - g).eval x = 0) := by
    funext x; exact propext (eval_eq_iff_sub_eval_zero f g x)
  rw [hev]
  -- Apply the Schwartz–Zippel root bound, then bound the degree by `r`.
  have hroot := PCP.polynomial_zero_eventProb_le_natDegree_div_card (f - g) hsub_ne
  have hdeg : ((f - g).natDegree : ℝ) ≤ (r : ℝ) := by
    have : (f - g).natDegree ≤ r := by
      refine le_trans (Polynomial.natDegree_sub_le f g) ?_
      exact max_le hf hg
    exact_mod_cast this
  refine le_trans hroot ?_
  exact div_le_div_of_nonneg_right hdeg (Nat.cast_nonneg _)

end

/-! ### Affine lines and restriction of `MvPolynomial`s

A line in `F^d` is an affine line `t ↦ base + t · dir`, and the restriction of a `d`-variate
polynomial `P` to such a line is the univariate polynomial obtained by substituting each
coordinate `Xᵢ ↦ C (base i) + C (dir i)·X`.  The two facts used below are:

* the restriction has degree `≤ P.totalDegree` (`restrictToLine_natDegree_le`);
* evaluating the restriction at `t` gives `P` at the line point (`restrictToLine_eval`).
-/

section Geometry

variable {F : Type*} [CommRing F]
variable {d : ℕ}

open Polynomial (C X)

/--
**Affine line** in `F^d = Fin d → F`: the point set `{ base + t · dir : t ∈ F }`.
The direction `dir` may be zero; nondegeneracy (`dir ≠ 0`) is assumed where it is needed.
-/
structure AffLine (F : Type*) (d : ℕ) where
  /-- Base point of the line. -/
  base : Fin d → F
  /-- Direction vector of the line. -/
  dir : Fin d → F

/-- The point of the line at parameter `t`. -/
def AffLine.pointAt (ℓ : AffLine F d) (t : F) : Fin d → F :=
  fun i => ℓ.base i + t * ℓ.dir i

/-- Membership in an affine line. -/
def AffLine.mem (ℓ : AffLine F d) (x : Fin d → F) : Prop :=
  ∃ t : F, ℓ.pointAt t = x

/-- Nondegeneracy of an affine line: its direction vector is nonzero. -/
def AffLine.Nondegenerate (ℓ : AffLine F d) : Prop :=
  ∃ i : Fin d, ℓ.dir i ≠ 0

/-- The univariate "substitution polynomial" `C (base i) + C (dir i) · X` for a
coordinate `i`: the `i`-th coordinate of the line, viewed as a polynomial in the
line parameter. -/
noncomputable def AffLine.coordPoly (ℓ : AffLine F d) (i : Fin d) : Polynomial F :=
  C (ℓ.base i) + C (ℓ.dir i) * X

/--
**Restriction of a multivariate polynomial to an affine line.**  The univariate
polynomial in the line parameter obtained by substituting `Xᵢ ↦ coordPoly ℓ i`.
-/
noncomputable def restrictToLine (P : MvPolynomial (Fin d) F) (ℓ : AffLine F d) :
    Polynomial F :=
  MvPolynomial.aeval ℓ.coordPoly P

/-- Each coordinate substitution polynomial has degree `≤ 1`. -/
lemma AffLine.coordPoly_natDegree_le (ℓ : AffLine F d) (i : Fin d) :
    (ℓ.coordPoly i).natDegree ≤ 1 := by
  refine le_trans (Polynomial.natDegree_add_le _ _) ?_
  refine max_le ?_ ?_
  · rw [Polynomial.natDegree_C]; exact Nat.zero_le 1
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le

/--
**Degree bound for line restriction.**  The restriction of `P` to a line has
degree at most `P.totalDegree`.  (Each variable is replaced by a degree-`≤1`
polynomial, so total degree `m` becomes univariate degree `≤ m·1 = m`.)
-/
lemma restrictToLine_natDegree_le (P : MvPolynomial (Fin d) F) (ℓ : AffLine F d) :
    (restrictToLine P ℓ).natDegree ≤ P.totalDegree := by
  have h := MvPolynomial.aeval_natDegree_le (m := P.totalDegree) (n := 1) P le_rfl
    ℓ.coordPoly ℓ.coordPoly_natDegree_le
  simpa [restrictToLine, mul_one] using h

/--
**Evaluation compatibility for line restriction.**  Evaluating the restricted
polynomial at parameter `t` reproduces `P` evaluated at the line point.
-/
lemma restrictToLine_eval (P : MvPolynomial (Fin d) F) (ℓ : AffLine F d) (t : F) :
    (restrictToLine P ℓ).eval t = MvPolynomial.eval (ℓ.pointAt t) P := by
  rw [← Polynomial.coe_aeval_eq_eval]
  have hcomp := MvPolynomial.comp_aeval (R := F) ℓ.coordPoly (Polynomial.aeval t)
  have : (Polynomial.aeval t) (restrictToLine P ℓ)
      = MvPolynomial.aeval (fun i => (Polynomial.aeval t) (ℓ.coordPoly i)) P := by
    rw [restrictToLine, ← AlgHom.comp_apply, hcomp]
  rw [this]
  have hpt : (fun i => (Polynomial.aeval t) (ℓ.coordPoly i)) = ℓ.pointAt t := by
    funext i
    rw [Polynomial.coe_aeval_eq_eval]
    simp only [AffLine.coordPoly, AffLine.pointAt, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  rw [hpt, MvPolynomial.aeval_eq_eval]

end Geometry

/-! ### Nondegenerate affine lines -/

section AffLineNondegenerate

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}

omit [Fintype F] [DecidableEq F] in
/-- A nondegenerate affine line has injective coordinates. -/
theorem AffLine.pointAt_injective_of_nondegenerate
    (ℓ : AffLine F d) (hℓ : ℓ.Nondegenerate) :
    Function.Injective ℓ.pointAt := by
  intro s t hst
  obtain ⟨i, hi⟩ := hℓ
  have hcoord := congrFun hst i
  simp [AffLine.pointAt] at hcoord
  rcases hcoord with hst | hzero
  · exact hst
  · exact False.elim (hi hzero)

/-- The point set of an affine line. -/
def AffLine.points [DecidableEq (Fin d → F)] (ℓ : AffLine F d) :
    Finset (Fin d → F) :=
  Finset.univ.image ℓ.pointAt

omit [DecidableEq F] in
/-- A nondegenerate affine line has exactly `|F|` points. -/
theorem AffLine.points_card_eq_of_nondegenerate [DecidableEq (Fin d → F)]
    (ℓ : AffLine F d) (hℓ : ℓ.Nondegenerate) :
    ℓ.points.card = Fintype.card F := by
  classical
  unfold AffLine.points
  rw [Finset.card_image_of_injective _ (ℓ.pointAt_injective_of_nondegenerate hℓ)]
  rw [Finset.card_univ]

end AffLineNondegenerate

/-! ### Line-agreement probability and the α-fraction bound

Two low-degree polynomials whose line restrictions differ agree on at most an `α = r/|F|`
fraction of the points of the line.  In Claim 3 this bounds the probability that the
intersection point of a random third plane with the common line falls into the agreement set
of two disagreeing endpoint polynomials.
-/

section LineAgreement

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}

open Probability
open Classical in
/--
**Line-agreement probability.**  The fraction of points of the line `ℓ` at which
the two `d`-variate polynomials `P` and `Q` take equal values.
-/
noncomputable def lineAgreementProb (P Q : MvPolynomial (Fin d) F) (ℓ : AffLine F d) : ℝ :=
  eventProb (fun t : F =>
    MvPolynomial.eval (ℓ.pointAt t) P = MvPolynomial.eval (ℓ.pointAt t) Q)

/--
**Distinct line restrictions agree on at most an `r/|F|` fraction.**

If two `d`-variate polynomials of total degree `≤ r` have different restrictions to the line
`ℓ`, then they agree on at most an `r/|F|` fraction of the line's parameters.  This is
`distinct_lowdeg_agree_prob_le` applied to the restrictions, via `restrictToLine_eval`.
-/
theorem lineAgreementProb_le_of_restrict_ne
    (P Q : MvPolynomial (Fin d) F) (ℓ : AffLine F d) (r : ℕ)
    (hP : P.totalDegree ≤ r) (hQ : Q.totalDegree ≤ r)
    (hne : restrictToLine P ℓ ≠ restrictToLine Q ℓ) :
    lineAgreementProb P Q ℓ ≤ (r : ℝ) / (Fintype.card F : ℝ) := by
  unfold lineAgreementProb
  have hev : (fun t : F =>
        MvPolynomial.eval (ℓ.pointAt t) P = MvPolynomial.eval (ℓ.pointAt t) Q)
      = (fun t : F => (restrictToLine P ℓ).eval t = (restrictToLine Q ℓ).eval t) := by
    funext t; rw [restrictToLine_eval, restrictToLine_eval]
  rw [hev]
  have hPdeg : (restrictToLine P ℓ).natDegree ≤ r := (restrictToLine_natDegree_le P ℓ).trans hP
  have hQdeg : (restrictToLine Q ℓ).natDegree ≤ r := (restrictToLine_natDegree_le Q ℓ).trans hQ
  exact distinct_lowdeg_agree_prob_le _ _ r hPdeg hQdeg hne

open Probability
open Classical in
/--
**Two-parameter line-agreement probability.**  The fraction of parameters `t`
where `P` at `ℓP.pointAt t` agrees with `Q` at `ℓQ.pointAt t`.

This is the form needed for plane-vs-plane reasoning: the same intersection line can be
parameterized by different affine coordinate lines in the two plane charts.
-/
noncomputable def twoLineAgreementProb
    (P Q : MvPolynomial (Fin d) F) (ℓP ℓQ : AffLine F d) : ℝ :=
  eventProb (fun t : F =>
    MvPolynomial.eval (ℓP.pointAt t) P = MvPolynomial.eval (ℓQ.pointAt t) Q)

open Classical in
/--
**Two-chart agreement set.**  The parameters where `P` along `ℓP` and `Q`
along `ℓQ` take the same value.  This is the finite-set form of the paper's
"they may agree on at most an `α` fraction of the intersection line" sentence.
-/
noncomputable def twoLineAgreeSet
    (P Q : MvPolynomial (Fin d) F) (ℓP ℓQ : AffLine F d) : Finset F :=
  Finset.univ.filter (fun t : F =>
    MvPolynomial.eval (ℓP.pointAt t) P = MvPolynomial.eval (ℓQ.pointAt t) Q)

open Classical in
/--
**Two-chart disagreement set.**  The paper's set `ℓ'`: parameters on the common
intersection line where the two endpoint plane polynomials disagree.
-/
noncomputable def twoLineDisagreeSet
    (P Q : MvPolynomial (Fin d) F) (ℓP ℓQ : AffLine F d) : Finset F :=
  Finset.univ.filter (fun t : F =>
    MvPolynomial.eval (ℓP.pointAt t) P ≠ MvPolynomial.eval (ℓQ.pointAt t) Q)

open Classical in
/-- `twoLineAgreementProb` is the normalized cardinality of `twoLineAgreeSet`. -/
lemma twoLineAgreementProb_eq_card
    (P Q : MvPolynomial (Fin d) F) (ℓP ℓQ : AffLine F d) :
    twoLineAgreementProb P Q ℓP ℓQ =
      ((twoLineAgreeSet P Q ℓP ℓQ).card : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hmem := Probability.eventProb_mem_finset (Ω := F) (twoLineAgreeSet P Q ℓP ℓQ)
  unfold twoLineAgreementProb
  rw [show (fun t : F =>
        MvPolynomial.eval (ℓP.pointAt t) P = MvPolynomial.eval (ℓQ.pointAt t) Q)
      = (fun t : F => t ∈ twoLineAgreeSet P Q ℓP ℓQ) from ?_]
  · exact hmem
  · funext t
    simp only [twoLineAgreeSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Agreement and disagreement parameters partition the field. -/
lemma twoLineAgreeSet_card_add_disagreeSet_card
    (P Q : MvPolynomial (Fin d) F) (ℓP ℓQ : AffLine F d) :
    (twoLineAgreeSet P Q ℓP ℓQ).card + (twoLineDisagreeSet P Q ℓP ℓQ).card =
      Fintype.card F := by
  classical
  have hdisj : Disjoint (twoLineAgreeSet P Q ℓP ℓQ) (twoLineDisagreeSet P Q ℓP ℓQ) := by
    rw [Finset.disjoint_left]
    intro t ht htd
    simp only [twoLineAgreeSet, twoLineDisagreeSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at ht htd
    exact htd ht
  have hunion :
      twoLineAgreeSet P Q ℓP ℓQ ∪ twoLineDisagreeSet P Q ℓP ℓQ = Finset.univ := by
    ext t
    by_cases h :
        MvPolynomial.eval (ℓP.pointAt t) P = MvPolynomial.eval (ℓQ.pointAt t) Q
    · simp [twoLineAgreeSet, twoLineDisagreeSet, h]
    · simp [twoLineAgreeSet, twoLineDisagreeSet, h]
  have hcard := Finset.card_union_eq_card_add_card.mpr hdisj
  rw [hunion, Finset.card_univ] at hcard
  exact hcard.symm

/--
**Distinct two-line restrictions agree on at most an `r/|F|` fraction.**

If the univariate restrictions of two total-degree-`≤ r` polynomials along
possibly different affine coordinate lines are distinct, then their evaluations
can agree for at most an `r/|F|` fraction of parameters.
-/
theorem twoLineAgreementProb_le_of_restrict_ne
    (P Q : MvPolynomial (Fin d) F) (ℓP ℓQ : AffLine F d) (r : ℕ)
    (hP : P.totalDegree ≤ r) (hQ : Q.totalDegree ≤ r)
    (hne : restrictToLine P ℓP ≠ restrictToLine Q ℓQ) :
    twoLineAgreementProb P Q ℓP ℓQ ≤ (r : ℝ) / (Fintype.card F : ℝ) := by
  unfold twoLineAgreementProb
  have hev : (fun t : F =>
        MvPolynomial.eval (ℓP.pointAt t) P = MvPolynomial.eval (ℓQ.pointAt t) Q)
      = (fun t : F => (restrictToLine P ℓP).eval t = (restrictToLine Q ℓQ).eval t) := by
    funext t
    rw [restrictToLine_eval, restrictToLine_eval]
  rw [hev]
  have hPdeg : (restrictToLine P ℓP).natDegree ≤ r :=
    (restrictToLine_natDegree_le P ℓP).trans hP
  have hQdeg : (restrictToLine Q ℓQ).natDegree ≤ r :=
    (restrictToLine_natDegree_le Q ℓQ).trans hQ
  exact distinct_lowdeg_agree_prob_le _ _ r hPdeg hQdeg hne

omit [Fintype F] [DecidableEq F] in
/--
**Two-line functional disagreement forces distinct restrictions.**  If `P`
restricted along `ℓP` and `Q` restricted along `ℓQ` differ at some common
parameter, then the two univariate restrictions are distinct.
-/
lemma two_restrict_ne_of_exists_disagree
    (P Q : MvPolynomial (Fin d) F) (ℓP ℓQ : AffLine F d)
    (h : ∃ t : F,
      MvPolynomial.eval (ℓP.pointAt t) P ≠ MvPolynomial.eval (ℓQ.pointAt t) Q) :
    restrictToLine P ℓP ≠ restrictToLine Q ℓQ := by
  obtain ⟨t, ht⟩ := h
  intro heq
  apply ht
  rw [← restrictToLine_eval, ← restrictToLine_eval, heq]

/--
**Two-line agreement bound from an explicit disagreement point.**

For two low-degree polynomials, once their restrictions along the two affine
coordinate lines disagree somewhere, equality along a random common parameter
has probability at most `r / |F|`.
-/
theorem twoLineAgreementProb_le_of_exists_disagree
    (P Q : MvPolynomial (Fin d) F) (ℓP ℓQ : AffLine F d) (r : ℕ)
    (hP : P.totalDegree ≤ r) (hQ : Q.totalDegree ≤ r)
    (hdis : ∃ t : F,
      MvPolynomial.eval (ℓP.pointAt t) P ≠ MvPolynomial.eval (ℓQ.pointAt t) Q) :
    twoLineAgreementProb P Q ℓP ℓQ ≤ (r : ℝ) / (Fintype.card F : ℝ) :=
  twoLineAgreementProb_le_of_restrict_ne P Q ℓP ℓQ r hP hQ
    (two_restrict_ne_of_exists_disagree P Q ℓP ℓQ hdis)

/--
**Two-chart agreement-set size bound.**  Distinct low-degree restrictions along
possibly different coordinate charts agree at at most `r` parameters.
-/
theorem twoLineAgreeSet_card_le_of_restrict_ne
    (P Q : MvPolynomial (Fin d) F) (ℓP ℓQ : AffLine F d) (r : ℕ)
    (hP : P.totalDegree ≤ r) (hQ : Q.totalDegree ≤ r)
    (hne : restrictToLine P ℓP ≠ restrictToLine Q ℓQ) :
    (twoLineAgreeSet P Q ℓP ℓQ).card ≤ r := by
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have := Fintype.card_pos (α := F)
    exact_mod_cast this
  have hprob := twoLineAgreementProb_le_of_restrict_ne P Q ℓP ℓQ r hP hQ hne
  rw [twoLineAgreementProb_eq_card] at hprob
  have hcard : ((twoLineAgreeSet P Q ℓP ℓQ).card : ℝ) ≤ (r : ℝ) := by
    exact (div_le_div_iff_of_pos_right hFpos).mp hprob
  exact_mod_cast hcard

/--
**Two-chart agreement-set size bound from an explicit disagreement.**  This is
the cardinality form used by Claim 3 after a bad plane pair is parameterized by
two coordinate lines on its common intersection.
-/
theorem twoLineAgreeSet_card_le_of_exists_disagree
    (P Q : MvPolynomial (Fin d) F) (ℓP ℓQ : AffLine F d) (r : ℕ)
    (hP : P.totalDegree ≤ r) (hQ : Q.totalDegree ≤ r)
    (hdis : ∃ t : F,
      MvPolynomial.eval (ℓP.pointAt t) P ≠ MvPolynomial.eval (ℓQ.pointAt t) Q) :
    (twoLineAgreeSet P Q ℓP ℓQ).card ≤ r :=
  twoLineAgreeSet_card_le_of_restrict_ne P Q ℓP ℓQ r hP hQ
    (two_restrict_ne_of_exists_disagree P Q ℓP ℓQ hdis)

/--
**Claim 3 disagreement-set lower bound.**  If the two chart restrictions are
distinct, then the disagreement set has at least `|F| - r` parameters.
-/
theorem twoLineDisagreeSet_card_ge_of_restrict_ne
    (P Q : MvPolynomial (Fin d) F) (ℓP ℓQ : AffLine F d) (r : ℕ)
    (hP : P.totalDegree ≤ r) (hQ : Q.totalDegree ≤ r)
    (hne : restrictToLine P ℓP ≠ restrictToLine Q ℓQ) :
    Fintype.card F - r ≤ (twoLineDisagreeSet P Q ℓP ℓQ).card := by
  have hagree := twoLineAgreeSet_card_le_of_restrict_ne P Q ℓP ℓQ r hP hQ hne
  have hsum := twoLineAgreeSet_card_add_disagreeSet_card P Q ℓP ℓQ
  omega

/--
**Claim 3 disagreement-set lower bound from an explicit disagreement.**  This is
the paper's "`ℓ'` is a `> 1 - α` fraction of the line" step in cardinal form.
-/
theorem twoLineDisagreeSet_card_ge_of_exists_disagree
    (P Q : MvPolynomial (Fin d) F) (ℓP ℓQ : AffLine F d) (r : ℕ)
    (hP : P.totalDegree ≤ r) (hQ : Q.totalDegree ≤ r)
    (hdis : ∃ t : F,
      MvPolynomial.eval (ℓP.pointAt t) P ≠ MvPolynomial.eval (ℓQ.pointAt t) Q) :
    Fintype.card F - r ≤ (twoLineDisagreeSet P Q ℓP ℓQ).card :=
  twoLineDisagreeSet_card_ge_of_restrict_ne P Q ℓP ℓQ r hP hQ
    (two_restrict_ne_of_exists_disagree P Q ℓP ℓQ hdis)

omit [Fintype F] [DecidableEq F] in
/--
**Functional disagreement forces distinct restrictions.**  If `P` and `Q`
differ at some point of the line `ℓ`, their line restrictions are distinct
polynomials.  (Contrapositive: equal restriction polynomials evaluate equally
at every parameter.)
-/
lemma restrict_ne_of_exists_disagree
    (P Q : MvPolynomial (Fin d) F) (ℓ : AffLine F d)
    (h : ∃ t : F, MvPolynomial.eval (ℓ.pointAt t) P ≠ MvPolynomial.eval (ℓ.pointAt t) Q) :
    restrictToLine P ℓ ≠ restrictToLine Q ℓ := by
  obtain ⟨t, ht⟩ := h
  intro heq
  apply ht
  rw [← restrictToLine_eval, ← restrictToLine_eval, heq]

end LineAgreement

/-! ### Plane consistency and the Claim 3 reduction

The common-neighbour probability of a non-edge `(p₁, p₂)` of the plane-vs-plane consistency
graph is bounded by the sum of

* the probability that a random third plane `p₃` shares a point with the
  intersection `p₁ ∩ p₂` at which `p₁, p₂` agree (the "agreement" event), and
* the probability that `p₃` misses `p₁ ∩ p₂` entirely (the "miss" event).

The reduction (a common neighbour either meets `p₁ ∩ p₂` at an agreement point or misses it)
is logical and proved here (`commonNeighborProb_le_agree_add_miss`).  The two probabilities are
the geometric inputs, which Claim 3 bounds by `α` and `1/|F|`; they are hypotheses of the
reduction.
-/

section PlaneConsistency

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ} {Plane : Type*} [Fintype Plane]

/--
**Plane consistency relation.**  Two planes are consistent (for the membership
relation `mem` and the table `T`) if the polynomials `T p`, `T q` agree at every
shared point.  When the planes share no point this is vacuously true (matching
"parallel/disjoint planes carry no test").  This is the edge relation of the
RS97 consistency graph.
-/
def planeConsistent (mem : Plane → (Fin d → F) → Prop)
    (T : Plane → MvPolynomial (Fin d) F) (p q : Plane) : Prop :=
  ∀ x, mem p x → mem q x → MvPolynomial.eval x (T p) = MvPolynomial.eval x (T q)

omit [Fintype F] [DecidableEq F] [Fintype Plane] in
/--
**Consistency forces agreement at a shared point.**  If `p₃` is a common
neighbour of `p₁` and `p₂`, then at any point shared by all three planes the
endpoint polynomials `T p₁` and `T p₂` agree.  This is the main observation of RS97 Claim 3:
a third plane consistent with both endpoints cannot see a point where they disagree.
-/
lemma planeConsistent_shared_agree
    {mem : Plane → (Fin d → F) → Prop} {T : Plane → MvPolynomial (Fin d) F}
    {p₁ p₂ p₃ : Plane} {x : Fin d → F}
    (h₁ : planeConsistent mem T p₁ p₃) (h₂ : planeConsistent mem T p₃ p₂)
    (hx₁ : mem p₁ x) (hx₂ : mem p₂ x) (hx₃ : mem p₃ x) :
    MvPolynomial.eval x (T p₁) = MvPolynomial.eval x (T p₂) := by
  have a := h₁ x hx₁ hx₃
  have b := h₂ x hx₃ hx₂
  rw [a, b]

open Probability
open Classical in
/-- `commonNeighborProb` (the counting form, `PCP.RazSafra.commonNeighborProb`) equals the
`eventProb` of "`p₃` is a common neighbour". -/
lemma commonNeighborProb_eq_eventProb (E : Plane → Plane → Prop) (p₁ p₂ : Plane) :
    commonNeighborProb E p₁ p₂ = eventProb (fun p₃ : Plane => E p₁ p₃ ∧ E p₃ p₂) := by
  unfold commonNeighborProb eventProb Probability.avg
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun w _ => by by_cases h : E p₁ w ∧ E w p₂ <;> simp [h])

omit [DecidableEq F] in
/--
**Claim 3 reduction.**

For a non-edge `(p₁, p₂)` of the plane-consistency graph, the common-neighbour
probability is at most the sum of the agreement probability (a random third
plane meets `p₁ ∩ p₂` at a point where `p₁, p₂` agree) and the miss
probability (a random third plane shares no point with `p₁ ∩ p₂`).

The two summands are the geometric inputs of RS97 Claim 3, bounded there
by `α = r/|F|` and `1/|F|`.
-/
theorem commonNeighborProb_le_agree_add_miss
    (mem : Plane → (Fin d → F) → Prop) (T : Plane → MvPolynomial (Fin d) F)
    (p₁ p₂ : Plane) {agreeBound missBound : ℝ}
    (hAgree : eventProb (fun p₃ : Plane =>
        ∃ x, mem p₁ x ∧ mem p₂ x ∧
          MvPolynomial.eval x (T p₁) = MvPolynomial.eval x (T p₂) ∧ mem p₃ x)
        ≤ agreeBound)
    (hMiss : eventProb (fun p₃ : Plane =>
        ¬ ∃ x, mem p₁ x ∧ mem p₂ x ∧ mem p₃ x) ≤ missBound) :
    commonNeighborProb (planeConsistent mem T) p₁ p₂ ≤ agreeBound + missBound := by
  classical
  rw [commonNeighborProb_eq_eventProb]
  -- Set up the two cover events.
  set A : Plane → Prop := fun p₃ =>
    ∃ x, mem p₁ x ∧ mem p₂ x ∧
      MvPolynomial.eval x (T p₁) = MvPolynomial.eval x (T p₂) ∧ mem p₃ x with hA
  set B : Plane → Prop := fun p₃ => ¬ ∃ x, mem p₁ x ∧ mem p₂ x ∧ mem p₃ x with hB
  -- A common neighbour is covered by `A ∪ B`.
  have hcover : ∀ p₃ : Plane,
      (planeConsistent mem T p₁ p₃ ∧ planeConsistent mem T p₃ p₂) →
      A p₃ ∨ B p₃ ∨ False := by
    rintro p₃ ⟨h₁, h₂⟩
    by_cases hmeet : ∃ x, mem p₁ x ∧ mem p₂ x ∧ mem p₃ x
    · obtain ⟨x, hx₁, hx₂, hx₃⟩ := hmeet
      exact Or.inl ⟨x, hx₁, hx₂, planeConsistent_shared_agree h₁ h₂ hx₁ hx₂ hx₃, hx₃⟩
    · exact Or.inr (Or.inl hmeet)
  have hunion := Probability.eventProb_union3_le (Ω := Plane)
    (Bad := fun p₃ => planeConsistent mem T p₁ p₃ ∧ planeConsistent mem T p₃ p₂)
    (A := A) (B := B) (C := fun _ => False) hcover
  rw [Probability.eventProb_false] at hunion
  have : eventProb A + eventProb B + 0 ≤ agreeBound + missBound := by
    rw [add_zero]; exact add_le_add hAgree hMiss
  linarith

omit [DecidableEq F] in
/--
**RS97 Claim 3 (β-bound, conditional form).**

If, for every non-edge `(p₁, p₂)` of the plane-consistency graph, the agreement
probability is `≤ α` and the miss probability is `≤ missConst`, then
`BetaBoundLe (planeConsistent mem T) (α + missConst)`: every non-edge has common-neighbour
probability at most `α + missConst`.

With `α = r/|F|` (the agreement bound, cf. `lineAgreementProb_le_of_restrict_ne`) and
`missConst = 1/|F|` (incidence), this is RS97 Claim 3, `β(G_T) ≤ α + 1/|F|`.  Both
per-non-edge bounds are hypotheses here; they are incidence facts about `F^d`.
-/
theorem rs97_claim3_betaBound
    (mem : Plane → (Fin d → F) → Prop) (T : Plane → MvPolynomial (Fin d) F)
    {α missConst : ℝ}
    (hAgree : ∀ p₁ p₂ : Plane, ¬ planeConsistent mem T p₁ p₂ →
      eventProb (fun p₃ : Plane =>
        ∃ x, mem p₁ x ∧ mem p₂ x ∧
          MvPolynomial.eval x (T p₁) = MvPolynomial.eval x (T p₂) ∧ mem p₃ x) ≤ α)
    (hMiss : ∀ p₁ p₂ : Plane, ¬ planeConsistent mem T p₁ p₂ →
      eventProb (fun p₃ : Plane =>
        ¬ ∃ x, mem p₁ x ∧ mem p₂ x ∧ mem p₃ x) ≤ missConst) :
    BetaBoundLe (planeConsistent mem T) (α + missConst) := by
  intro p₁ p₂ hne
  exact commonNeighborProb_le_agree_add_miss mem T p₁ p₂ (hAgree p₁ p₂ hne) (hMiss p₁ p₂ hne)

end PlaneConsistency

/-! ### A fiber-uniform sampling model

The two incidence probabilities of Claim 3 become elementary counts in the sampling model

  `Plane := Option F × Aux`

whose first coordinate is the meet parameter of the plane with a fixed common line
`ℓ = p₁ ∩ p₂`: a value `some t` means "this plane meets `ℓ` at the point `ℓ.pointAt t`", and
`none` means "this plane misses `ℓ`".  The factor `Aux` (any nonempty finite type) stands for
the remaining degrees of freedom.  Because the meet parameter is the first coordinate of a
product, every value of it is equally likely (the model is fiber-uniform), so

* a uniform plane has meet parameter `none` with probability `1/(|F|+1) ≤ 1/|F|`
  (the miss bound), and
* its meet parameter lands in a fixed set `S ⊆ F` with `|S| ≤ r` (the agreement set of two
  disagreeing endpoint polynomials, of size `≤ r` by Schwartz–Zippel) with probability
  `|S|/(|F|+1) ≤ r/|F|` (the agreement bound).
-/

section ConcreteModel

variable {F : Type*} [Fintype F] [DecidableEq F]
variable {Aux : Type*} [Fintype Aux] [Nonempty Aux]

open Probability
open Classical in
/--
**Fiber-uniform agreement count.**  For the sampler `Option F × Aux`
the probability that the meet parameter (first coordinate) is `some t` for some
`t` in a fixed set `S ⊆ F` is exactly `|S| / (|F| + 1)`.
-/
theorem eventProb_meet_mem_eq (S : Finset F) :
    eventProb (fun p : Option F × Aux => ∃ t ∈ S, p.1 = some t)
      = (S.card : ℝ) / ((Fintype.card F : ℝ) + 1) := by
  classical
  -- The event is membership in `(S.image some) ×ˢ univ`.
  have hev : (fun p : Option F × Aux => ∃ t ∈ S, p.1 = some t)
      = (fun p : Option F × Aux => p ∈ (S.image some) ×ˢ (Finset.univ : Finset Aux)) := by
    funext p
    apply propext
    constructor
    · rintro ⟨t, htS, ht⟩
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      rw [ht]; exact Finset.mem_image.mpr ⟨t, htS, rfl⟩
    · intro hp
      rw [Finset.mem_product] at hp
      obtain ⟨t, htS, ht⟩ := Finset.mem_image.mp hp.1
      exact ⟨t, htS, ht.symm⟩
  rw [hev, Probability.eventProb_mem_finset]
  -- Card of the product finset.
  have hcard : ((S.image some) ×ˢ (Finset.univ : Finset Aux)).card
      = S.card * Fintype.card Aux := by
    rw [Finset.card_product, Finset.card_image_of_injective _ (Option.some_injective F),
      Finset.card_univ]
  -- Card of the whole space.
  have hspace : (Fintype.card (Option F × Aux) : ℝ)
      = ((Fintype.card F : ℝ) + 1) * Fintype.card Aux := by
    rw [Fintype.card_prod, Fintype.card_option]
    push_cast; ring
  rw [hcard, hspace]
  -- Cancel the auxiliary factor (nonempty `Aux` ⇒ card ≠ 0).
  have hauxpos : (0 : ℝ) < (Fintype.card Aux : ℝ) := by
    have := Fintype.card_pos (α := Aux); exact_mod_cast this
  rw [Nat.cast_mul]
  field_simp

open Probability
omit [DecidableEq F] in
open Classical in
/--
**Fiber-uniform miss count.**  For the sampler `Option F × Aux` the probability that the
meet parameter is `none` (the plane misses the line) is exactly `1/(|F|+1)`.
-/
theorem eventProb_meet_none_eq :
    eventProb (fun p : Option F × Aux => p.1 = none)
      = 1 / ((Fintype.card F : ℝ) + 1) := by
  classical
  have hev : (fun p : Option F × Aux => p.1 = none)
      = (fun p : Option F × Aux => p ∈ ({none} ×ˢ (Finset.univ : Finset Aux))) := by
    funext p
    apply propext
    constructor
    · intro hp
      exact Finset.mem_product.mpr ⟨by rw [hp]; exact Finset.mem_singleton_self _,
        Finset.mem_univ _⟩
    · intro hp
      rw [Finset.mem_product] at hp
      exact Finset.mem_singleton.mp hp.1
  rw [hev, Probability.eventProb_mem_finset]
  have hcard : (({none} : Finset (Option F)) ×ˢ (Finset.univ : Finset Aux)).card
      = Fintype.card Aux := by
    rw [Finset.card_product, Finset.card_singleton, Finset.card_univ, one_mul]
  have hspace : (Fintype.card (Option F × Aux) : ℝ)
      = ((Fintype.card F : ℝ) + 1) * Fintype.card Aux := by
    rw [Fintype.card_prod, Fintype.card_option]
    push_cast; ring
  rw [hcard, hspace]
  have hauxpos : (0 : ℝ) < (Fintype.card Aux : ℝ) := by
    have := Fintype.card_pos (α := Aux); exact_mod_cast this
  field_simp

omit [DecidableEq F] in
/-- The miss probability of the sampler `Option F × Aux` is `≤ 1/|F|`. -/
theorem eventProb_meet_none_le [Nonempty F] :
    eventProb (fun p : Option F × Aux => p.1 = none)
      ≤ 1 / (Fintype.card F : ℝ) := by
  rw [eventProb_meet_none_eq]
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have := Fintype.card_pos (α := F)
    exact_mod_cast this
  apply div_le_div_of_nonneg_left (by norm_num) hFpos
  linarith

/-- The agreement probability of the sampler `Option F × Aux` over a set `S` of size
`≤ r` is `≤ r/|F|`. -/
theorem eventProb_meet_mem_le [Nonempty F] {S : Finset F} {r : ℕ} (hS : S.card ≤ r) :
    eventProb (fun p : Option F × Aux => ∃ t ∈ S, p.1 = some t)
      ≤ (r : ℝ) / (Fintype.card F : ℝ) := by
  rw [eventProb_meet_mem_eq]
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have := Fintype.card_pos (α := F)
    exact_mod_cast this
  have h1 : (S.card : ℝ) / ((Fintype.card F : ℝ) + 1)
      ≤ (S.card : ℝ) / (Fintype.card F : ℝ) := by
    apply div_le_div_of_nonneg_left (by positivity) hFpos
    linarith
  refine h1.trans ?_
  gcongr

end ConcreteModel

/-! ### Agreement-set cardinality from Schwartz–Zippel

The agreement set of two disagreeing endpoint polynomials on the common line has size `≤ r`
(from `lineAgreementProb_le_of_restrict_ne`).  This supplies the hypothesis `S.card ≤ r` of
the fiber-uniform agreement count above.
-/

section AgreementSet

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}

open Classical in
/-- The **agreement set** of two `d`-variate polynomials along the line `ℓ`: the
parameters `t` at which `P` and `Q` evaluate equally on `ℓ`. -/
noncomputable def lineAgreeSet (P Q : MvPolynomial (Fin d) F) (ℓ : AffLine F d) :
    Finset F :=
  Finset.univ.filter
    (fun t : F => MvPolynomial.eval (ℓ.pointAt t) P = MvPolynomial.eval (ℓ.pointAt t) Q)

open Classical in
/-- `lineAgreementProb` is exactly the normalized cardinality of the agreement
set. -/
lemma lineAgreementProb_eq_card (P Q : MvPolynomial (Fin d) F) (ℓ : AffLine F d) :
    lineAgreementProb P Q ℓ
      = ((lineAgreeSet P Q ℓ).card : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hmem := Probability.eventProb_mem_finset (Ω := F) (lineAgreeSet P Q ℓ)
  rw [lineAgreementProb]
  rw [show (fun t : F =>
        MvPolynomial.eval (ℓ.pointAt t) P = MvPolynomial.eval (ℓ.pointAt t) Q)
      = (fun t : F => t ∈ lineAgreeSet P Q ℓ) from ?_]
  · exact hmem
  · funext t
    simp only [lineAgreeSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Agreement-set size bound** (Schwartz–Zippel).  If two total-degree-`≤r`
polynomials have distinct restrictions to the line `ℓ`, their agreement set on
`ℓ` has at most `r` elements. -/
theorem lineAgreeSet_card_le
    (P Q : MvPolynomial (Fin d) F) (ℓ : AffLine F d) (r : ℕ)
    (hP : P.totalDegree ≤ r) (hQ : Q.totalDegree ≤ r)
    (hne : restrictToLine P ℓ ≠ restrictToLine Q ℓ) :
    (lineAgreeSet P Q ℓ).card ≤ r := by
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have := Fintype.card_pos (α := F); exact_mod_cast this
  have hprob := lineAgreementProb_le_of_restrict_ne P Q ℓ r hP hQ hne
  rw [lineAgreementProb_eq_card] at hprob
  -- `card/|F| ≤ r/|F|` ⇒ `card ≤ r`.
  have hcard : ((lineAgreeSet P Q ℓ).card : ℝ) ≤ (r : ℝ) := by
    have := (div_le_div_iff_of_pos_right hFpos).mp hprob
    exact this
  exact_mod_cast hcard

end AgreementSet

/-! ### Claim 3 for the fiber-uniform model

The predicate `IsClaim3Witness` says that, for a pair `(p₁, p₂)`, the agreement and miss
events of `commonNeighborProb_le_agree_add_miss` coincide with the meet-parameter events
`∃ t ∈ S, p₃.1 = some t` and `p₃.1 = none` of the fiber-uniform sampler.  Given such a witness,
the bound `r/|F| + 1/|F|` follows from the counting and Schwartz–Zippel lemmas above.
-/

section Claim3Assembly

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}
variable {Aux : Type*} [Fintype Aux] [Nonempty Aux]

/--
**Claim 3 witness** for a pair `(p₁, p₂)` in the fiber-uniform plane model
`Plane = Option F × Aux`: the agreement event over the third plane equals "the meet parameter
lands in `S`", and the miss event equals "the meet parameter is `none`".  It is a hypothesis of
the theorems below; this file does not construct one.
-/
structure IsClaim3Witness
    (mem : (Option F × Aux) → (Fin d → F) → Prop)
    (T : (Option F × Aux) → MvPolynomial (Fin d) F)
    (p₁ p₂ : Option F × Aux) (S : Finset F) : Prop where
  /-- The agreement event coincides with the meet-in-`S` event. -/
  agree_eq : (fun p₃ : Option F × Aux =>
      ∃ x, mem p₁ x ∧ mem p₂ x ∧
        MvPolynomial.eval x (T p₁) = MvPolynomial.eval x (T p₂) ∧ mem p₃ x)
      = (fun p₃ : Option F × Aux => ∃ t ∈ S, p₃.1 = some t)
  /-- The miss event coincides with the meet-`none` event. -/
  miss_eq : (fun p₃ : Option F × Aux => ¬ ∃ x, mem p₁ x ∧ mem p₂ x ∧ mem p₃ x)
      = (fun p₃ : Option F × Aux => p₃.1 = none)

/--
**RS97 Claim 3, fiber-uniform model.**

For the plane sampler `Plane = Option F × Aux`, any pair `(p₁, p₂)` with an
`IsClaim3Witness` for a set `S` of size `≤ r` has common-neighbour probability
`≤ r/|F| + 1/|F|`.  Via the witness, the proof reduces to the counting lemmas
`eventProb_meet_mem_le` (agreement) and `eventProb_meet_none_le` (miss).
-/
theorem rs97_claim3_fiberModel
    (mem : (Option F × Aux) → (Fin d → F) → Prop)
    (T : (Option F × Aux) → MvPolynomial (Fin d) F)
    (p₁ p₂ : Option F × Aux) {S : Finset F} {r : ℕ}
    (hS : S.card ≤ r)
    (hw : IsClaim3Witness mem T p₁ p₂ S) :
    commonNeighborProb (planeConsistent mem T) p₁ p₂
      ≤ (r : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) := by
  have : Nonempty F := by
    rcases hS.lt_or_eq with _ | _ <;> exact Fintype.card_pos_iff.mp (by
      have := Fintype.card_pos (α := F); omega)
  refine commonNeighborProb_le_agree_add_miss mem T p₁ p₂ ?_ ?_
  · rw [hw.agree_eq]; exact eventProb_meet_mem_le hS
  · rw [hw.miss_eq]; exact eventProb_meet_none_le

/--
**Claim 3 in the fiber-uniform model, agreement set from Schwartz–Zippel.**

The case `S = lineAgreeSet P₁ P₂ ℓ` of `rs97_claim3_fiberModel`: if the endpoint polynomials
have total degree `≤ r` and distinct restrictions to `ℓ`, then `S.card ≤ r` by
`lineAgreeSet_card_le`, so an `IsClaim3Witness` for this `S` gives the bound
`r/|F| + 1/|F|`.
-/
theorem rs97_claim3_fiberModel_schwartzZippel
    (mem : (Option F × Aux) → (Fin d → F) → Prop)
    (T : (Option F × Aux) → MvPolynomial (Fin d) F)
    (p₁ p₂ : Option F × Aux)
    (ℓ : AffLine F d) (P₁ P₂ : MvPolynomial (Fin d) F) (r : ℕ)
    (hP : P₁.totalDegree ≤ r) (hQ : P₂.totalDegree ≤ r)
    (hne : restrictToLine P₁ ℓ ≠ restrictToLine P₂ ℓ)
    (hw : IsClaim3Witness mem T p₁ p₂ (lineAgreeSet P₁ P₂ ℓ)) :
    commonNeighborProb (planeConsistent mem T) p₁ p₂
      ≤ (r : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) :=
  rs97_claim3_fiberModel mem T p₁ p₂ (lineAgreeSet_card_le P₁ P₂ ℓ r hP hQ hne) hw

/--
**Claim 3 in the fiber-uniform model, two coordinate charts.**

The version of `rs97_claim3_fiberModel_schwartzZippel` in which the intersection line is
parameterized by different affine lines `ℓ₁`, `ℓ₂` in the two plane charts.  If the
restrictions are distinct and the witness identifies the agreement event with
`twoLineAgreeSet P₁ P₂ ℓ₁ ℓ₂`, the bound `r/|F| + 1/|F|` follows from the two-chart
Schwartz–Zippel cardinality bound.
-/
theorem rs97_claim3_fiberModel_twoLine_schwartzZippel
    (mem : (Option F × Aux) → (Fin d → F) → Prop)
    (T : (Option F × Aux) → MvPolynomial (Fin d) F)
    (p₁ p₂ : Option F × Aux)
    (ℓ₁ ℓ₂ : AffLine F d) (P₁ P₂ : MvPolynomial (Fin d) F) (r : ℕ)
    (hP : P₁.totalDegree ≤ r) (hQ : P₂.totalDegree ≤ r)
    (hne : restrictToLine P₁ ℓ₁ ≠ restrictToLine P₂ ℓ₂)
    (hw : IsClaim3Witness mem T p₁ p₂ (twoLineAgreeSet P₁ P₂ ℓ₁ ℓ₂)) :
    commonNeighborProb (planeConsistent mem T) p₁ p₂
      ≤ (r : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) :=
  rs97_claim3_fiberModel mem T p₁ p₂
    (twoLineAgreeSet_card_le_of_restrict_ne P₁ P₂ ℓ₁ ℓ₂ r hP hQ hne) hw

/--
**Claim 3 in the fiber-uniform model, from an explicit disagreement.**

The form closest to the paper's proof: if the two endpoint polynomials disagree at some
parameter of the two parameterizations of the common line, their agreement set has size
`≤ r`, and the witness gives the bound `r/|F| + 1/|F|`.
-/
theorem rs97_claim3_fiberModel_twoLine_of_exists_disagree
    (mem : (Option F × Aux) → (Fin d → F) → Prop)
    (T : (Option F × Aux) → MvPolynomial (Fin d) F)
    (p₁ p₂ : Option F × Aux)
    (ℓ₁ ℓ₂ : AffLine F d) (P₁ P₂ : MvPolynomial (Fin d) F) (r : ℕ)
    (hP : P₁.totalDegree ≤ r) (hQ : P₂.totalDegree ≤ r)
    (hdis : ∃ t : F,
      MvPolynomial.eval (ℓ₁.pointAt t) P₁ ≠ MvPolynomial.eval (ℓ₂.pointAt t) P₂)
    (hw : IsClaim3Witness mem T p₁ p₂ (twoLineAgreeSet P₁ P₂ ℓ₁ ℓ₂)) :
    commonNeighborProb (planeConsistent mem T) p₁ p₂
      ≤ (r : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) :=
  rs97_claim3_fiberModel mem T p₁ p₂
    (twoLineAgreeSet_card_le_of_exists_disagree P₁ P₂ ℓ₁ ℓ₂ r hP hQ hdis) hw

end Claim3Assembly

end
end PCP.RazSafra
