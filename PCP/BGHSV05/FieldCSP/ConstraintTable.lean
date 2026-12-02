import PCP.BGHSV05.CSP.Basic
import PCP.BenSassonSudan.FinalAssembly
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# §6.1 constraint-table polynomial

This file records the first algebraic step of the Ben-Sasson–Sudan verifier for the univariate
algebraic CSP `UniAlgCSP` of [BGHSV05] (Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short
PCPs Verifiable in Polylogarithmic Time*, §6.1): an assignment polynomial `A` is substituted into
the circuit polynomial `C_t`, producing the univariate table `B`. The verifier checks this table for
low degree, vanishing on `H`, and consistency with the locally evaluated constraint. The
definitions keep the circuit of `UniAlgCSP` rather than translating it to the separate structure
`PCP.BenSassonSudan.UnivariateAlgebraicCSP`. The file also proves the field-size facts and the
input-sampling bounds used by the soundness analysis of the §6.1 verifier.
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace UniAlgCSP

variable {t d : ℕ} (P : UniAlgCSP t d)

/-- The univariate polynomial substituted for one coordinate of the §6.1
constraint circuit. Coordinate `0` is the sampled vertex `x`; coordinate
`i.succ` is the assignment evaluated at the affine neighborhood `ℓᵢ(x)`.
-/
def assignmentSubstitution (A : Polynomial P.𝔽) (i : Fin (d + 1)) : Polynomial P.𝔽 :=
  Fin.cases Polynomial.X
    (fun j => A.comp (Polynomial.C (P.slope j) * Polynomial.X +
      Polynomial.C (P.offset j))) i

@[simp]
theorem assignmentSubstitution_zero (A : Polynomial P.𝔽) :
    P.assignmentSubstitution A 0 = Polynomial.X := by
  rfl

@[simp]
theorem assignmentSubstitution_succ (A : Polynomial P.𝔽) (i : Fin d) :
    P.assignmentSubstitution A i.succ =
      A.comp (Polynomial.C (P.slope i) * Polynomial.X +
        Polynomial.C (P.offset i)) := by
  rfl

/-- The §6.1 constraint table `B(x) = C(x, A(ℓ₁(x)), …, A(ℓ_d(x)))`.
-/
def constraintPolynomial (A : Polynomial P.𝔽) : Polynomial P.𝔽 :=
  MvPolynomial.eval₂ (Polynomial.C : P.𝔽 →+* Polynomial P.𝔽)
    (P.assignmentSubstitution A) P.C.poly

@[simp]
theorem eval_assignmentSubstitution_zero (A : Polynomial P.𝔽) (x : P.𝔽) :
    (P.assignmentSubstitution A 0).eval x = x := by
  simp

theorem eval_assignmentSubstitution_succ (A : Polynomial P.𝔽)
    (i : Fin d) (x : P.𝔽) :
    (P.assignmentSubstitution A i.succ).eval x =
      A.eval (P.neighborhood i x) := by
  rw [assignmentSubstitution_succ, Polynomial.eval_comp]
  simp [UniAlgCSP.neighborhood]

theorem natDegree_affinePolynomial_le (a b : P.𝔽) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
  calc
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤
        max (Polynomial.C a * Polynomial.X).natDegree (Polynomial.C b).natDegree :=
      Polynomial.natDegree_add_le _ _
    _ ≤ 1 := by
      apply max_le
      · simpa [pow_one] using (Polynomial.natDegree_C_mul_X_pow_le a 1)
      · simp

theorem natDegree_assignmentSubstitution_le (A : Polynomial P.𝔽)
    (i : Fin (d + 1)) :
    (P.assignmentSubstitution A i).natDegree ≤ max 1 A.natDegree := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · rw [assignmentSubstitution_succ]
    calc
      (A.comp (Polynomial.C (P.slope j) * Polynomial.X +
        Polynomial.C (P.offset j))).natDegree ≤
          A.natDegree *
            (Polynomial.C (P.slope j) * Polynomial.X +
              Polynomial.C (P.offset j)).natDegree :=
        Polynomial.natDegree_comp_le
      _ ≤ A.natDegree * 1 :=
        Nat.mul_le_mul_left _ (P.natDegree_affinePolynomial_le _ _)
      _ = A.natDegree := Nat.mul_one _
      _ ≤ max 1 A.natDegree := le_max_right _ _

/-- Evaluating the substituted polynomial at `x` is exactly evaluating the
original circuit polynomial on the §6.1 argument vector. -/
theorem eval_constraintPolynomial (A : Polynomial P.𝔽) (x : P.𝔽) :
    (P.constraintPolynomial A).eval x =
      MvPolynomial.eval (P.evalArgs A x) P.C.poly := by
  rw [constraintPolynomial, MvPolynomial.polynomial_eval_eval₂]
  have hC : (Polynomial.evalRingHom x).comp
      (Polynomial.C : P.𝔽 →+* Polynomial P.𝔽) = RingHom.id P.𝔽 := by
    ext a
    simp
  have hsub :
      (fun i : Fin (d + 1) =>
        Polynomial.eval x (P.assignmentSubstitution A i)) =
        P.evalArgs A x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [UniAlgCSP.evalArgs]
    · rw [eval_assignmentSubstitution_succ]
      rfl
  rw [hC, hsub]
  rfl

/-! ### The sampled consistency equation -/

/-- The value obtained by evaluating the constraint circuit of `P` against an
arbitrary assignment oracle at a sampled field point. -/
def constraintOracleValue (pA : P.𝔽 → P.𝔽) (x : P.𝔽) : P.𝔽 :=
  MvPolynomial.eval (Fin.cons x (fun i => pA (P.neighborhood i x))) P.C.poly

/-- The local equality tested between an assignment oracle and a constraint
oracle at a sampled field point. -/
def constraintConsistency (pA pB : P.𝔽 → P.𝔽) (x : P.𝔽) : Prop :=
  pB x = P.constraintOracleValue pA x

/-- The corrected input/extraction condition for an arbitrary field-valued
assignment oracle.  The second conjunct is the suffix guard of
ERRATA.md E7: input locations after the explicit word must extract to `none`. -/
def inputConsistency (K : ℕ) (hK : K ≤ 2 ^ t) (y : Fin K → Bool)
    (pA : P.𝔽 → P.𝔽) : Prop :=
  (∀ k : Fin K,
    P.extract (pA (P.I ⟨k.1, lt_of_lt_of_le k.isLt hK⟩).1) = some (y k)) ∧
  (∀ k : Fin (2 ^ t), K ≤ (k : ℕ) →
    P.extract (pA (P.I k).1) = none)

/-- Honest assignment and constraint tables satisfy the sampled consistency
equality at every field point. -/
theorem honest_constraintConsistency (A : Polynomial P.𝔽) (x : P.𝔽) :
    P.constraintConsistency
      (fun y => A.eval y)
      (fun y => (P.constraintPolynomial A).eval y) x := by
  change (P.constraintPolynomial A).eval x =
    MvPolynomial.eval (Fin.cons x
      (fun i => A.eval (P.neighborhood i x))) P.C.poly
  simpa [UniAlgCSP.evalArgs] using P.eval_constraintPolynomial A x

/-- A satisfying assignment produces a constraint table that vanishes on the
whole affine subspace `H`. -/
theorem constraintPolynomial_eval_eq_zero_of_satisfiesConstraint
    (A : Polynomial P.𝔽) (x : P.𝔽) (hx : x ∈ P.H)
    (hA : P.SatisfiesConstraint A) :
    (P.constraintPolynomial A).eval x = 0 := by
  rw [P.eval_constraintPolynomial]
  exact (P.satisfiesConstraint_iff_poly A).mp hA x hx

/-- The degree bound for `B` in the exact weighted form used by the
low-degree test of the Ben-Sasson–Sudan verifier.  Keeping the weighted hypothesis explicit matches
the paper's distinction between the first coordinate and the affine
neighborhood coordinates; a total-degree estimate can be supplied separately
for a concrete arithmetized circuit. -/
theorem natDegree_constraintPolynomial_le_of_weighted
    (A : Polynomial P.𝔽) (D : ℕ)
    (hD : ∀ m ∈ P.C.poly.support,
      ∑ i ∈ m.support, m i *
        (P.assignmentSubstitution A i).natDegree ≤ D) :
    (P.constraintPolynomial A).natDegree ≤ D := by
  simpa [constraintPolynomial] using
    (PCP.BenSassonSudan.UnivariateAlgebraicCSP.natDegree_eval₂_le_of_weighted
      P.C.poly (P.assignmentSubstitution A) D hD)

/-- A total-degree bound on the circuit polynomial gives a concrete weighted
degree bound for `B`.  This is the form used by the arithmetization of [BGHSV05],
whose `AlgCircuit` interface exposes total degree rather than the separate
coordinate bounds of the paper's prose definition. -/
theorem natDegree_constraintPolynomial_le_of_totalDegree
    (A : Polynomial P.𝔽) :
    (P.constraintPolynomial A).natDegree ≤
      P.C.poly.totalDegree * max 1 A.natDegree := by
  apply P.natDegree_constraintPolynomial_le_of_weighted A
    (P.C.poly.totalDegree * max 1 A.natDegree)
  intro m hm
  have hsubst : ∀ i : Fin (d + 1),
      (P.assignmentSubstitution A i).natDegree ≤ max 1 A.natDegree :=
    fun i => P.natDegree_assignmentSubstitution_le A i
  calc
    ∑ i ∈ m.support, m i *
        (P.assignmentSubstitution A i).natDegree ≤
        ∑ i ∈ m.support, m i * max 1 A.natDegree := by
          apply Finset.sum_le_sum
          intro i hi
          exact Nat.mul_le_mul_left _ (hsubst i)
    _ = (∑ i ∈ m.support, m i) * max 1 A.natDegree := by
          rw [Finset.sum_mul]
    _ = (m.sum fun _ e => e) * max 1 A.natDegree := by
          simp [Finsupp.sum]
    _ ≤ P.C.poly.totalDegree * max 1 A.natDegree := by
          exact Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hm)

/-- The full field carrier on which the assignment and constraint tables are evaluated. -/
def fieldCarrier : Finset P.𝔽 := Finset.univ

@[simp]
theorem mem_fieldCarrier (z : P.𝔽) :
    z ∈ P.fieldCarrier := by
  simp [fieldCarrier]

theorem fieldCarrier_card : P.fieldCarrier.card = Fintype.card P.𝔽 := by
  simp [fieldCarrier]

/-- The finite zero set `H` used by the vanishing Reed--Solomon code. -/
noncomputable def vanishingCarrier : Finset P.𝔽 := by
  letI : Finite P.H := Finite.of_injective (fun z : P.H => (z : P.𝔽))
    Subtype.val_injective
  letI : Fintype P.H := Fintype.ofFinite _
  exact (P.H : Set P.𝔽).toFinset

@[simp]
theorem mem_vanishingCarrier (z : P.𝔽) :
    z ∈ P.vanishingCarrier ↔ z ∈ P.H := by
  classical
  let : Finite P.H := Finite.of_injective (fun z : P.H => (z : P.𝔽))
    Subtype.val_injective
  let : Fintype P.H := Fintype.ofFinite _
  simp [vanishingCarrier]

theorem vanishingCarrier_card : P.vanishingCarrier.card = Nat.card P.H := by
  classical
  let : Finite P.H := Finite.of_injective (fun z : P.H => (z : P.𝔽))
    Subtype.val_injective
  let : Fintype P.H := Fintype.ofFinite _
  let e : P.H ≃ P.vanishingCarrier :=
    { toFun := fun z =>
        ⟨(z : P.𝔽), (P.mem_vanishingCarrier (z : P.𝔽)).mpr z.property⟩
      invFun := fun z =>
        ⟨(z : P.𝔽), (P.mem_vanishingCarrier (z : P.𝔽)).mp z.property⟩
      left_inv := by
        intro z
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  rw [← Fintype.card_coe P.vanishingCarrier, Nat.card_eq_fintype_card]
  exact (Fintype.card_congr e).symm

/-- A low-degree assignment gives the honest Reed--Solomon word used by the
§6.1 verifier.  This is the assignment half of the two-table honest
proof; the constraint-table half is recorded below. -/
theorem assignmentPolynomial_mem_reedSolomonCode
    (A : Polynomial P.𝔽) (D : ℕ)
    (hA : A.natDegree ≤ D) :
    PCP.BenSassonSudan.evaluationTable P.fieldCarrier A ∈
      PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (D + 1) := by
  apply PCP.BenSassonSudan.evaluationTable_mem_reedSolomonCode
  unfold PCP.BenSassonSudan.DegreeLessThan
  by_cases hzero : A = 0
  · rw [hzero]
    exact WithBot.bot_lt_coe _
  · exact (Polynomial.natDegree_lt_iff_degree_lt hzero).mp
      (Nat.lt_succ_of_le hA)

/-- The honest constraint table is a vanishing Reed--Solomon word on the
`H`-coordinates: the codeword hypothesis of the completeness of the
vanishing test in the Ben-Sasson–Sudan verifier. -/
theorem constraintPolynomial_mem_vanishingReedSolomonCode
    (A : Polynomial P.𝔽) (D : ℕ)
    (hD : (P.constraintPolynomial A).natDegree ≤ D)
    (hA : P.SatisfiesConstraint A) :
    PCP.BenSassonSudan.evaluationTable P.fieldCarrier (P.constraintPolynomial A) ∈
      PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier (D + 1) := by
  classical
  refine ⟨P.constraintPolynomial A, ?_, ?_, rfl⟩
  · unfold PCP.BenSassonSudan.DegreeLessThan
    by_cases hzero : P.constraintPolynomial A = 0
    · rw [hzero]
      exact WithBot.bot_lt_coe _
    · exact (Polynomial.natDegree_lt_iff_degree_lt hzero).mp
        (Nat.lt_succ_of_le hD)
  · intro z hz
    have hzH : (z : P.𝔽) ∈ P.H := (P.mem_vanishingCarrier z).mp hz
    exact P.constraintPolynomial_eval_eq_zero_of_satisfiesConstraint A z hzH hA

/-! ### Field parameters recovered from the `UniAlgCSP` data

The verifier construction needs the base field to be `GF(2)` and the extension
field cardinality in the form `2^f`.  These facts are not extra fields of the
CSP: for a positive-size instance they follow from the affine bijection `I`
and the displayed basis of `Slin`, followed by the finite-dimensional
cardinality formula. -/

theorem card_base_eq_two_of_pos (ht : 0 < t) : Fintype.card P.𝔹 = 2 := by
  let : Fintype P.Slin := Fintype.ofFinite P.Slin
  let : Fintype {x : P.𝔽 // x - P.Soffset ∈ P.Slin} := Fintype.ofFinite _
  let affineToLinear :
      {x : P.𝔽 // x - P.Soffset ∈ P.Slin} ≃ P.Slin :=
    { toFun := fun x => ⟨x.1 - P.Soffset, x.2⟩
      invFun := fun x =>
        ⟨x.1 + P.Soffset, by simpa only [add_sub_cancel_right] using x.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        simp
      right_inv := by
        intro x
        apply Subtype.ext
        simp }
  have hcardAffine :
      Fintype.card {x : P.𝔽 // x - P.Soffset ∈ P.Slin} =
        Fintype.card P.Slin :=
    Fintype.card_congr affineToLinear
  have hcardInput :
      2 ^ t = Fintype.card {x : P.𝔽 // x - P.Soffset ∈ P.Slin} := by
    simpa using Fintype.card_congr P.I
  have hcardSlin : Fintype.card P.Slin = 2 ^ t :=
    hcardAffine.symm.trans hcardInput.symm
  have hmodule : Fintype.card P.Slin = Fintype.card P.𝔹 ^ t := by
    simpa using Module.card_fintype P.Sbasis
  apply Nat.pow_left_injective (Nat.ne_of_gt ht)
  exact hmodule.symm.trans hcardSlin

theorem card_field_eq_pow_finrank :
    Fintype.card P.𝔽 =
      Fintype.card P.𝔹 ^ Module.finrank P.𝔹 P.𝔽 := by
  exact Module.card_eq_pow_finrank

theorem charP_field_of_pos (ht : 0 < t) : CharP P.𝔽 2 := by
  have hcharB : CharP P.𝔹 2 :=
    charP_of_card_eq_prime (P.card_base_eq_two_of_pos ht)
  exact (Algebra.charP_iff P.𝔹 P.𝔽 2).mp hcharB

/-! ### Exact carrier sizes for the §6.1 tests

The RS tests use the whole field as their evaluation carrier, while the
vanishing test uses the low-power subspace as its root set.  The two displayed
bases in `UniAlgCSP` therefore give the exact finite sizes needed by the paper's
degree ratios; keeping these equalities explicit avoids silently identifying
the root set with the evaluation carrier. -/

theorem vanishingCarrier_card_eq_pow_h_of_pos (ht : 0 < t) :
    P.vanishingCarrier.card = 2 ^ P.h := by
  let : Fintype P.H := Fintype.ofFinite P.H
  rw [P.vanishingCarrier_card, Nat.card_eq_fintype_card]
  calc
    Fintype.card P.H = Fintype.card P.𝔹 ^ P.h := by
      simpa using Module.card_fintype P.basis
    _ = 2 ^ P.h := by rw [P.card_base_eq_two_of_pos ht]

theorem fieldCarrier_card_eq_pow_finrank_of_pos (ht : 0 < t) :
    P.fieldCarrier.card = 2 ^ Module.finrank P.𝔹 P.𝔽 := by
  rw [P.fieldCarrier_card, P.card_field_eq_pow_finrank,
    P.card_base_eq_two_of_pos ht]

/-! ### Degree bounds for the Reed–Solomon and vanishing codes

The §6.1 CSP instance reserves nine field-dimension bits beyond `h` and the
color-code bits.  This is exactly the slack needed to use the full-field RS
carrier at degree `|𝔽| / 8`, while retaining the vanishing-root budget. -/

theorem fieldVerifier_degree_endpoints_of_pos
    (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) :
    2 ^ P.h + 1 ≤ P.fieldCarrier.card / 8 ∧
      2 ^ (P.h + cBits + 6) ≤ P.fieldCarrier.card / 8 ∧
      4 * P.vanishingCarrier.card ≤
        P.vanishingCarrier.card + P.fieldCarrier.card / 8 - 1 := by
  have hfield : P.fieldCarrier.card =
      2 ^ Module.finrank P.𝔹 P.𝔽 :=
    P.fieldCarrier_card_eq_pow_finrank_of_pos ht
  have hvan : P.vanishingCarrier.card = 2 ^ P.h :=
    P.vanishingCarrier_card_eq_pow_h_of_pos ht
  have hpow : 2 ^ (P.h + cBits + 9) ≤ P.fieldCarrier.card := by
    rw [hfield]
    exact pow_le_pow_right' (by norm_num) hslack
  have hpowh : 1 ≤ 2 ^ P.h := Nat.one_le_pow P.h 2 (by norm_num)
  have hsmall1 : 8 * (2 ^ P.h + 1) ≤ 2 ^ (P.h + cBits + 9) := by
    have hplus : 2 ^ P.h + 1 ≤ 2 ^ (P.h + 1) := by
      calc
        2 ^ P.h + 1 ≤ 2 ^ P.h + 2 ^ P.h := by omega
        _ = 2 ^ (P.h + 1) := by rw [pow_succ]; ring
    calc
      8 * (2 ^ P.h + 1) ≤ 8 * 2 ^ (P.h + 1) :=
        Nat.mul_le_mul_left 8 hplus
      _ = 2 ^ (P.h + 4) := by
        calc
          8 * 2 ^ (P.h + 1) = 2 ^ 3 * 2 ^ (P.h + 1) := by norm_num
          _ = 2 ^ (3 + (P.h + 1)) := by rw [← pow_add]
          _ = 2 ^ (P.h + 4) := by congr 1; omega
      _ ≤ 2 ^ (P.h + cBits + 9) := by
        exact pow_le_pow_right' (by norm_num) (by omega)
  have hsmall2 : 8 * 2 ^ (P.h + cBits + 6) ≤
      2 ^ (P.h + cBits + 9) := by
    calc
      8 * 2 ^ (P.h + cBits + 6) =
          2 ^ 3 * 2 ^ (P.h + cBits + 6) := by norm_num
      _ = 2 ^ (3 + (P.h + cBits + 6)) := by rw [← pow_add]
      _ = 2 ^ (P.h + cBits + 9) := by congr 1; omega
      _ ≤ 2 ^ (P.h + cBits + 9) := le_rfl
  have hsmall3 : 8 * (3 * 2 ^ P.h + 1) ≤
      2 ^ (P.h + cBits + 9) := by
    have hcoeff : 3 * 2 ^ P.h + 1 ≤ 4 * 2 ^ P.h := by omega
    calc
      8 * (3 * 2 ^ P.h + 1) ≤ 8 * (4 * 2 ^ P.h) :=
        Nat.mul_le_mul_left 8 hcoeff
      _ = 2 ^ (P.h + 5) := by
        calc
          8 * (4 * 2 ^ P.h) = 32 * 2 ^ P.h := by ring
          _ = 2 ^ 5 * 2 ^ P.h := by norm_num
          _ = 2 ^ (5 + P.h) := by rw [← pow_add]
          _ = 2 ^ (P.h + 5) := by congr 1; omega
      _ ≤ 2 ^ (P.h + cBits + 9) := by
        exact pow_le_pow_right' (by norm_num) (by omega)
  have hdiv1 : 2 ^ P.h + 1 ≤ P.fieldCarrier.card / 8 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).2
    calc
      (2 ^ P.h + 1) * 8 = 8 * (2 ^ P.h + 1) := by ring
      _ ≤ 2 ^ (P.h + cBits + 9) := hsmall1
      _ ≤ P.fieldCarrier.card := hpow
  have hdiv2 : 2 ^ (P.h + cBits + 6) ≤ P.fieldCarrier.card / 8 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).2
    calc
      2 ^ (P.h + cBits + 6) * 8 =
          8 * 2 ^ (P.h + cBits + 6) := by ring
      _ ≤ 2 ^ (P.h + cBits + 9) := hsmall2
      _ ≤ P.fieldCarrier.card := hpow
  have hdiv3 : 3 * 2 ^ P.h + 1 ≤ P.fieldCarrier.card / 8 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).2
    calc
      (3 * 2 ^ P.h + 1) * 8 = 8 * (3 * 2 ^ P.h + 1) := by ring
      _ ≤ 2 ^ (P.h + cBits + 9) := hsmall3
      _ ≤ P.fieldCarrier.card := hpow
  refine ⟨hdiv1, hdiv2, ?_⟩
  rw [hvan]
  omega

/-! ### Honest fixed-degree field tables

The degree bounds above give codeword membership of the honest tables. Both
tables are evaluated on the full field; the root set `H` enters only through the
vanishing-code predicate. -/

theorem honest_field_tables_mem_fixed_codes_of_pos
    (cBits : ℕ) (hcBits : 0 < cBits)
    (hslack : P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽)
    (ht : 0 < t) (A : Polynomial P.𝔽)
    (hAdeg : A.natDegree ≤ 2 ^ P.h)
    (hBdeg : (P.constraintPolynomial A).natDegree ≤
      2 ^ (P.h + cBits + 6))
    (hAsat : P.SatisfiesConstraint A) :
      PCP.BenSassonSudan.evaluationTable P.fieldCarrier A ∈
        PCP.BenSassonSudan.reedSolomonCode P.fieldCarrier (P.fieldCarrier.card / 8) ∧
      PCP.BenSassonSudan.evaluationTable P.fieldCarrier (P.constraintPolynomial A) ∈
        PCP.BenSassonSudan.vanishingReedSolomonCode P.fieldCarrier P.vanishingCarrier
          (P.vanishingCarrier.card + P.fieldCarrier.card / 8) := by
  have hend := P.fieldVerifier_degree_endpoints_of_pos cBits hcBits hslack ht
  have hcard1 : 1 ≤ P.fieldCarrier.card / 8 := by
    omega
  have hvan := P.vanishingCarrier_card_eq_pow_h_of_pos ht
  have hHpos : 1 ≤ P.vanishingCarrier.card := by
    rw [hvan]
    exact Nat.one_le_pow P.h 2 (by norm_num)
  have hD1 : 1 ≤ P.vanishingCarrier.card + P.fieldCarrier.card / 8 := by
    omega
  have hAdeg' : A.natDegree ≤ P.fieldCarrier.card / 8 - 1 := by
    omega
  have hBdeg' : (P.constraintPolynomial A).natDegree ≤
      P.vanishingCarrier.card + P.fieldCarrier.card / 8 - 1 := by
    omega
  have hAcode := P.assignmentPolynomial_mem_reedSolomonCode A
    (P.fieldCarrier.card / 8 - 1) hAdeg'
  have hBcode := P.constraintPolynomial_mem_vanishingReedSolomonCode A
    (P.vanishingCarrier.card + P.fieldCarrier.card / 8 - 1) hBdeg' hAsat
  rw [Nat.sub_add_cancel hcard1] at hAcode
  rw [Nat.sub_add_cancel hD1] at hBcode
  exact ⟨hAcode, hBcode⟩

end UniAlgCSP

/-! ### Uniform input-coordinate sampling

The input test of the PCPP samples a Boolean coordinate and compares the
implicit word with the extracted value of the assignment table.  This
identity is the exact finite averaging step that turns input farness into a
local rejection probability; it is kept separate from the field-table and
extraction definitions so no verifier hypothesis is hidden in it.
-/

theorem inputMismatch_eventProb_eq_relativeDistance
    {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
    [DecidableEq Index] [DecidableEq Alphabet]
    (y z : RobustLTC.Word Index Alphabet) :
    Probability.eventProb (fun i : Index => y i ≠ z i) =
      RobustLTC.relativeDistance y z := by
  classical
  unfold Probability.eventProb Probability.avg
  calc
    (∑ ω : Index,
      @ite ℝ ((fun i : Index => y i ≠ z i) ω)
        (Classical.propDecidable ((fun i : Index => y i ≠ z i) ω)) 1 0) /
        (Fintype.card Index : ℝ) =
        (∑ i : Index, if y i ≠ z i then (1 : ℝ) else 0) /
          (Fintype.card Index : ℝ) := by
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            by_cases h : y i ≠ z i <;> simp [h]
    _ = ((Finset.univ.filter (fun i : Index => y i ≠ z i)).card : ℝ) /
          (Fintype.card Index : ℝ) := by
            rw [← Finset.sum_filter]
            simp
    _ = RobustLTC.relativeDistance y z := by
      rfl

/-! ### Input-farness projection to the field carrier

The corrected input test samples the affine input locations inside the full
field carrier.  The events below keep the input position `i` with
`point i = x` as an explicit witness, so the density bounds that follow apply directly to the local
query predicate of the verifier.
-/

/-- At the sampled point `x`, some input position `i` located at `x` (`point i = x`) has
`y i ≠ z i`. -/
def sampledMismatchEvent
    {K : ℕ} {Ω : Type*} (point : Fin K → Ω)
    (y z : Fin K → Bool) (x : Ω) : Prop :=
  ∃ i, point i = x ∧ y i ≠ z i

/-- At the sampled point `x`, some input position `i` located at `x` has an assignment value
`pA x` that does not extract to the input bit `y i`: the input test fails there. -/
def sampledInputFailure
    {K : ℕ} {Ω F : Type*} (point : Fin K → Ω)
    (extract : F → Option Bool) (pA : Ω → F)
    (y : Fin K → Bool) (x : Ω) : Prop :=
  ∃ i, point i = x ∧ extract (pA x) ≠ some (y i)

theorem eventProb_sampledMismatch_eq_card_div
    {K : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (point : Fin K → Ω) (hinj : Function.Injective point)
    (y z : Fin K → Bool) :
    Probability.eventProb (sampledMismatchEvent point y z) =
      ((Finset.univ.filter (fun i : Fin K => y i ≠ z i)).card : ℝ) /
        (Fintype.card Ω : ℝ) := by
  classical
  rw [Probability.eventProb_eq_filter_card_div]
  have hfilter :
      (@Finset.filter Ω (sampledMismatchEvent point y z)
        (Classical.decPred (sampledMismatchEvent point y z)) Finset.univ) =
        (Finset.univ.filter (fun i : Fin K => y i ≠ z i)).image point := by
    ext x
    constructor
    · intro hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨i, hi, hne⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hne⟩, hi⟩
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hix,
        (Finset.mem_filter.mp hi).2⟩
  rw [hfilter, Finset.card_image_of_injective _ hinj]

theorem sampledMismatch_lower
    {K : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (point : Fin K → Ω) (hinj : Function.Injective point)
    (y z : Fin K → Bool) {δ : ℝ}
    (hδ : δ ≤ RobustLTC.relativeDistance y z) :
    ((K : ℝ) / (Fintype.card Ω : ℝ)) * δ ≤
      Probability.eventProb (sampledMismatchEvent point y z) := by
  classical
  have hprob := eventProb_sampledMismatch_eq_card_div point hinj y z
  have hrel := inputMismatch_eventProb_eq_relativeDistance y z
  have hnonneg : 0 ≤ (K : ℝ) / (Fintype.card Ω : ℝ) := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · subst K
    simpa using (Probability.eventProb_nonneg (sampledMismatchEvent point y z))
  · have hKreal : (K : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hKpos)
    have hcardFin : Fintype.card (Fin K) = K := Fintype.card_fin K
    have hcardrel :
        RobustLTC.relativeDistance y z =
          ((Finset.univ.filter (fun i : Fin K => y i ≠ z i)).card : ℝ) /
            (K : ℝ) := by
      calc
        RobustLTC.relativeDistance y z =
            Probability.eventProb (fun i => y i ≠ z i) := hrel.symm
        _ = ((Finset.univ.filter (fun i : Fin K => y i ≠ z i)).card : ℝ) /
            (K : ℝ) := by
          rw [Probability.eventProb_eq_filter_card_div, hcardFin]
          simp
    have hmul :
        (K : ℝ) / (Fintype.card Ω : ℝ) * δ ≤
          (K : ℝ) / (Fintype.card Ω : ℝ) *
            RobustLTC.relativeDistance y z :=
      mul_le_mul_of_nonneg_left hδ hnonneg
    rw [hcardrel] at hmul
    calc
      (K : ℝ) / (Fintype.card Ω : ℝ) * δ ≤
          (K : ℝ) / (Fintype.card Ω : ℝ) *
            (((Finset.univ.filter (fun i : Fin K => y i ≠ z i)).card : ℝ) /
              (K : ℝ)) := hmul
      _ = ((Finset.univ.filter (fun i : Fin K => y i ≠ z i)).card : ℝ) /
            (Fintype.card Ω : ℝ) := by
        field_simp [hKreal]
      _ = Probability.eventProb (sampledMismatchEvent point y z) := hprob.symm

theorem eventProb_lower_of_subset_union
    {Ω : Type*} [Fintype Ω]
    (good actual error : Ω → Prop) {γ η : ℝ}
    (hsubset : ∀ ω, good ω → actual ω ∨ error ω)
    (hgood : γ ≤ Probability.eventProb good)
    (herror : Probability.eventProb error ≤ η) :
    γ - η ≤ Probability.eventProb actual := by
  have hunion : Probability.eventProb good ≤
      Probability.eventProb actual + Probability.eventProb error +
        Probability.eventProb (fun _ : Ω => False) := by
    apply Probability.eventProb_union3_le
    intro ω hω
    rcases hsubset ω hω with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hfalse : Probability.eventProb (fun _ : Ω => False) = 0 :=
    Probability.eventProb_false
  linarith

theorem subset_good_actual_or_error
    {K : ℕ} {Ω F : Type*}
    (point : Fin K → Ω) (extract : F → Option Bool)
    (pA A : Ω → F) (y z : Fin K → Bool)
    (hconsistent : ∀ i : Fin K,
      extract (A (point i)) = some (z i)) :
    ∀ x : Ω, sampledMismatchEvent point y z x →
      sampledInputFailure point extract pA y x ∨ pA x ≠ A x := by
  intro x hx
  rcases hx with ⟨i, hix, hdiff⟩
  by_cases hfield : pA x = A x
  · left
    refine ⟨i, hix, ?_⟩
    intro hactual
    have hp : pA x = A (point i) :=
      hfield.trans (congrArg A hix.symm)
    have hactual' : extract (A (point i)) = some (y i) := by
      rw [← hp]
      exact hactual
    apply hdiff
    exact Option.some.inj ((hconsistent i).symm.trans hactual').symm
  · right
    exact hfield

/-- **Input farness gives input-test rejection.** If `y` is `δ`-far from `z` and the table `pA` is
`η`-close to a table `A` that extracts to `z` at the injective input locations, then a uniformly
random point fails the input test with probability at least `(K / |Ω|) δ - η`. -/
theorem sampledInputFailure_lower_of_far_close
    {K : ℕ} {Ω F : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype F] [DecidableEq F]
    (point : Fin K → Ω) (hinj : Function.Injective point)
    (extract : F → Option Bool) (pA A : Ω → F)
    (y z : Fin K → Bool) {δ η : ℝ}
    (hfar : δ ≤ RobustLTC.relativeDistance y z)
    (hclose : RobustLTC.relativeDistance pA A ≤ η)
    (hconsistent : ∀ i : Fin K,
      extract (A (point i)) = some (z i)) :
    ((K : ℝ) / (Fintype.card Ω : ℝ)) * δ - η ≤
      Probability.eventProb (sampledInputFailure point extract pA y) := by
  have hgood := sampledMismatch_lower point hinj y z hfar
  have herror :
      Probability.eventProb (fun x : Ω => pA x ≠ A x) ≤ η := by
    have heq :
        Probability.eventProb (fun x : Ω => pA x ≠ A x) =
          RobustLTC.relativeDistance pA A :=
      inputMismatch_eventProb_eq_relativeDistance pA A
    exact heq.trans_le hclose
  apply eventProb_lower_of_subset_union
    (sampledMismatchEvent point y z)
    (sampledInputFailure point extract pA y)
    (fun x : Ω => pA x ≠ A x)
    (subset_good_actual_or_error point extract pA A y z hconsistent)
    hgood herror

end
end
end PCP.BGHSV05
