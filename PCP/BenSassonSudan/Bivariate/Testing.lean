import PCP.BenSassonSudan.Basic
import PCP.BenSassonSudan.Composition
import PCP.ALMSS.PolyMatrixKernel
import Probability.Events.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.LinearAlgebra.Lagrange
import PCP.Polynomial.RootUniqueness

/-!
# The Polishchuk--Spielman bivariate testing theorem

This file proves the product-set theorem used in the soundness proof of
Ben-Sasson--Sudan, Theorem 6.15 of the full version (the conference version
refers to the same result as the black-box bivariate low-degree test), and from it Lemma 6.13:
the distance of a word on `A × B` from bidegree-`(d₁, d₂)` polynomials is at most `128` times the
sum of its distances from the codes with only one degree bounded
(`psBivariateDistance_le_128_mul`).

The coordinate sets are finite subtypes of explicit `Finset`s.  Thus the
partial-degree distances in Definition 6.12 can be expressed using the same
finite-word distance `distanceFromCode` used for the Reed--Solomon PCPPs.  The proof of
Theorem 6.15 is the resultant argument of Polishchuk--Spielman; Lemma 10.4 of the full version
needs an extra hypothesis (`ERRATA.md` E148).
-/

namespace PCP.BenSassonSudan
section

noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Evaluation of a bivariate polynomial on a finite product carrier. -/
def psBivariateEval (A B : Finset F) (P : MvPolynomial (Fin 2) F) :
    Word (A × B) F :=
  fun p => MvPolynomial.eval ![(p.1 : F), (p.2 : F)] P

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem psBivariateEval_apply (A B : Finset F) (P : MvPolynomial (Fin 2) F)
    (p : A × B) :
    psBivariateEval A B P p = MvPolynomial.eval ![(p.1 : F), (p.2 : F)] P := rfl

/-- Product Reed--Muller words with separate degree bounds in the two variables.

The bounds are individual-variable bounds, not a total-degree bound. -/
def psBivariateCode (A B : Finset F) (d₁ d₂ : ℕ) :
    Set (Word (A × B) F) :=
  {w | ∃ P : MvPolynomial (Fin 2) F,
      MvPolynomial.degreeOf 0 P ≤ d₁ ∧
      MvPolynomial.degreeOf 1 P ≤ d₂ ∧
      w = psBivariateEval A B P}

/-- The code in which only the first-variable degree is bounded. -/
def psFirstDegreeCode (A B : Finset F) (d : ℕ) :
    Set (Word (A × B) F) :=
  psBivariateCode A B d (B.card - 1)

/-- The code in which only the second-variable degree is bounded. -/
def psSecondDegreeCode (A B : Finset F) (d : ℕ) :
    Set (Word (A × B) F) :=
  psBivariateCode A B (A.card - 1) d

/-- Definition 6.12's product distance from a bidegree-bounded polynomial. -/
noncomputable def psBivariateDistance (A B : Finset F) (d₁ d₂ : ℕ)
    (f : Word (A × B) F) : ℝ :=
  distanceFromCode (psBivariateCode A B d₁ d₂) f

/-- Definition 6.12's distance when only the first-variable degree is bounded. -/
noncomputable def psFirstDegreeDistance (A B : Finset F) (d : ℕ)
    (f : Word (A × B) F) : ℝ :=
  distanceFromCode (psFirstDegreeCode A B d) f

/-- Definition 6.12's distance when only the second-variable degree is bounded. -/
noncomputable def psSecondDegreeDistance (A B : Finset F) (d : ℕ)
    (f : Word (A × B) F) : ℝ :=
  distanceFromCode (psSecondDegreeCode A B d) f

omit [Fintype F] [DecidableEq F] in
theorem psBivariateCode_zero_mem (A B : Finset F) (d₁ d₂ : ℕ) :
    psBivariateEval A B 0 ∈ psBivariateCode A B d₁ d₂ := by
  refine ⟨0, ?_, ?_, rfl⟩
  · simp
  · simp

omit [Fintype F] [DecidableEq F] in
theorem psFirstDegreeCode_nonempty (A B : Finset F) (d : ℕ) :
    (psFirstDegreeCode A B d).Nonempty :=
  ⟨psBivariateEval A B 0, by
    exact psBivariateCode_zero_mem A B d (B.card - 1)⟩

omit [Fintype F] [DecidableEq F] in
theorem psSecondDegreeCode_nonempty (A B : Finset F) (d : ℕ) :
    (psSecondDegreeCode A B d).Nonempty :=
  ⟨psBivariateEval A B 0, by
    exact psBivariateCode_zero_mem A B (A.card - 1) d⟩

theorem ps_relativeDistance_symm
    {Index Alphabet : Type*} [Fintype Index] [DecidableEq Index]
    [Fintype Alphabet] [DecidableEq Alphabet]
    (x y : Word Index Alphabet) :
    relativeDistance x y = relativeDistance y x := by
  unfold relativeDistance PCP.RobustLTC.relativeDistance
  have hham : PCP.RobustLTC.hammingDistance x y =
      PCP.RobustLTC.hammingDistance y x := by
    unfold PCP.RobustLTC.hammingDistance
    congr 1
    ext i
    simp [ne_comm]
  rw [hham]

theorem ps_relativeDistance_le_one
    {Index Alphabet : Type*} [Fintype Index] [DecidableEq Index]
    [Fintype Alphabet] [DecidableEq Alphabet]
    (hIndex : 0 < Fintype.card Index)
    (x y : Word Index Alphabet) :
    relativeDistance x y ≤ 1 := by
  unfold relativeDistance PCP.RobustLTC.relativeDistance
  apply (div_le_iff₀ (by exact_mod_cast hIndex :
    (0 : ℝ) < Fintype.card Index)).2
  have hcard : PCP.RobustLTC.hammingDistance x y ≤ Fintype.card Index := by
    unfold PCP.RobustLTC.hammingDistance
    exact Finset.card_filter_le _ _
  simpa using (show (PCP.RobustLTC.hammingDistance x y : ℝ) ≤
      (Fintype.card Index : ℝ) by exact_mod_cast hcard)

theorem psBivariateDistance_le_one
    (A B : Finset F) (hA : A.Nonempty) (hB : B.Nonempty)
    (d₁ d₂ : ℕ) (f : Word (A × B) F) :
    psBivariateDistance A B d₁ d₂ f ≤ 1 := by
  apply (distanceFromCode_le
    (C := psBivariateCode A B d₁ d₂) (x := f)
    (psBivariateCode_zero_mem A B d₁ d₂)).trans
  apply ps_relativeDistance_le_one
  rw [Fintype.card_prod]
  simp only [Fintype.card_coe]
  exact Nat.mul_pos (Finset.card_pos.mpr hA) (Finset.card_pos.mpr hB)

/-- A nonempty finite code has a closest codeword to every word: the distance to the code is
attained. -/
theorem ps_exists_closest_word
    {Index Alphabet : Type*} [Fintype Index] [DecidableEq Index]
    [Fintype Alphabet] [DecidableEq Alphabet]
    {C : Set (Word Index Alphabet)} (hC : C.Nonempty)
    (x : Word Index Alphabet) :
    ∃ c : Word Index Alphabet, c ∈ C ∧
      distanceFromCode C x = relativeDistance x c := by
  classical
  let candidates :=
    (Finset.univ : Finset (Word Index Alphabet)).filter (fun c => c ∈ C)
  have hcandidates : candidates.Nonempty := by
    rcases hC with ⟨c, hc⟩
    exact ⟨c, by simp [candidates, hc]⟩
  unfold distanceFromCode
  dsimp
  rw [dite_eq_left hcandidates]
  obtain ⟨c, hc, hmin⟩ := Finset.exists_mem_eq_inf' hcandidates
    (fun c : Word Index Alphabet => relativeDistance x c)
  exact ⟨c, (Finset.mem_filter.mp hc).2, hmin⟩

/-- The exponent vector `X₀^i X₁^j` of the monomial indexed by `(i, j)`. -/
def psBivariateLocatorExponent (ij : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2

theorem psBivariateLocatorExponent_injective :
    Function.Injective (psBivariateLocatorExponent : ℕ × ℕ → Fin 2 →₀ ℕ) := by
  intro ij kl h
  have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
  have h1 := congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
  simp [psBivariateLocatorExponent] at h0 h1
  exact Prod.ext h0 h1

omit [Fintype F] [DecidableEq F] in
theorem ps_degreeOf_X_pow_le (i : Fin 2) (n : ℕ) :
    MvPolynomial.degreeOf i
        ((MvPolynomial.X i : MvPolynomial (Fin 2) F) ^ n) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      calc
        MvPolynomial.degreeOf i
            ((MvPolynomial.X i : MvPolynomial (Fin 2) F) ^ n * MvPolynomial.X i) ≤
            MvPolynomial.degreeOf i
                ((MvPolynomial.X i : MvPolynomial (Fin 2) F) ^ n) +
              MvPolynomial.degreeOf i (MvPolynomial.X i) :=
          MvPolynomial.degreeOf_mul_le i _ _
        _ ≤ n + 1 := by simp

omit [Fintype F] [DecidableEq F] in
theorem psBivariateLocatorExponent_degree_zero (ij : ℕ × ℕ) :
    MvPolynomial.degreeOf 0
        (MvPolynomial.monomial (psBivariateLocatorExponent ij) (1 : F) :
          MvPolynomial (Fin 2) F) ≤ ij.1 := by
  change MvPolynomial.degreeOf 0
      (MvPolynomial.monomial
        (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2) 1) ≤ _
  rw [MvPolynomial.monomial_add_single]
  rw [← MvPolynomial.X_pow_eq_monomial]
  have hmul := MvPolynomial.degreeOf_mul_le (R := F) (σ := Fin 2) 0
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ ij.1)
    ((MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ^ ij.2)
  have hcross := MvPolynomial.degreeOf_X_pow_of_ne (R := F) (σ := Fin 2)
    ij.2 (by decide : (0 : Fin 2) ≠ 1)
  calc
    MvPolynomial.degreeOf 0 (MvPolynomial.X 0 ^ ij.1 *
        MvPolynomial.X 1 ^ ij.2) ≤
        MvPolynomial.degreeOf 0 (MvPolynomial.X 0 ^ ij.1) +
          MvPolynomial.degreeOf 0 (MvPolynomial.X 1 ^ ij.2) :=
      hmul
    _ ≤ ij.1 + 0 := by
      exact Nat.add_le_add (ps_degreeOf_X_pow_le 0 _) (le_of_eq hcross)
    _ = ij.1 := Nat.add_zero _

omit [Fintype F] [DecidableEq F] in
theorem psBivariateLocatorExponent_degree_one (ij : ℕ × ℕ) :
    MvPolynomial.degreeOf 1
        (MvPolynomial.monomial (psBivariateLocatorExponent ij) (1 : F) :
          MvPolynomial (Fin 2) F) ≤ ij.2 := by
  change MvPolynomial.degreeOf 1
      (MvPolynomial.monomial
        (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2) 1) ≤ _
  rw [MvPolynomial.monomial_add_single]
  rw [← MvPolynomial.X_pow_eq_monomial]
  have hmul := MvPolynomial.degreeOf_mul_le (R := F) (σ := Fin 2) 1
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ ij.1)
    ((MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ^ ij.2)
  have hcross := MvPolynomial.degreeOf_X_pow_of_ne (R := F) (σ := Fin 2)
    ij.1 (by decide : (1 : Fin 2) ≠ 0)
  calc
    MvPolynomial.degreeOf 1 (MvPolynomial.X 0 ^ ij.1 *
        MvPolynomial.X 1 ^ ij.2) ≤
        MvPolynomial.degreeOf 1 (MvPolynomial.X 0 ^ ij.1) +
          MvPolynomial.degreeOf 1 (MvPolynomial.X 1 ^ ij.2) :=
      hmul
    _ ≤ 0 + ij.2 := by
      exact Nat.add_le_add (le_of_eq hcross) (ps_degreeOf_X_pow_le 1 _)
    _ = ij.2 := Nat.zero_add _

omit [Fintype F] [DecidableEq F] in
theorem ps_nonzero_monomial_sum_of_injective
    {ι σ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq σ]
    (e : ι → σ →₀ ℕ) (he : Function.Injective e) (v : ι → F) (hv : v ≠ 0) :
    (∑ j, MvPolynomial.monomial (e j) (v j) : MvPolynomial σ F) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  intro hzero
  have hcoeff := congrArg (fun P : MvPolynomial σ F => P.coeff (e i)) hzero
  rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
  simp only [MvPolynomial.coeff_monomial] at hcoeff
  simp [he.eq_iff] at hcoeff
  exact hi hcoeff

omit [Fintype F] in
/-- The error-locator polynomial from Polishchuk--Spielman Lemma 10.2.

The inequality gives one more bidegree-bounded monomial than interpolation
constraints.  The wide-matrix kernel supplies a nonzero coefficient vector;
the resulting polynomial vanishes on the prescribed finite set. -/
theorem ps_exists_bivariate_error_locator
    {A B : Finset F} (S : Finset (A × B)) (u v : ℕ)
    (hS : S.card < (u + 1) * (v + 1)) :
    ∃ E : MvPolynomial (Fin 2) F,
      E ≠ 0 ∧
      MvPolynomial.degreeOf 0 E ≤ u ∧
      MvPolynomial.degreeOf 1 E ≤ v ∧
      ∀ p ∈ S, MvPolynomial.eval ![(p.1 : F), (p.2 : F)] E = 0 := by
  let n := (u + 1) * (v + 1)
  have hdim : S.card + 1 ≤ n := by
    dsimp [n]
    omega
  let colToN : Fin (S.card + 1) → Fin n := Fin.castLE hdim
  let pairOf (j : Fin (S.card + 1)) : Fin (u + 1) × Fin (v + 1) :=
    finProdFinEquiv.symm (colToN j)
  let expOf (j : Fin (S.card + 1)) : Fin 2 →₀ ℕ :=
    psBivariateLocatorExponent ((pairOf j).1, (pairOf j).2)
  have hpair : Function.Injective pairOf := by
    intro j k hjk
    have hcol : colToN j = colToN k := finProdFinEquiv.symm.injective hjk
    exact Fin.castLE_injective hdim hcol
  have hexp : Function.Injective expOf := by
    intro j k hjk
    apply hpair
    have hnat :
        (((pairOf j).1 : ℕ), ((pairOf j).2 : ℕ)) =
          (((pairOf k).1 : ℕ), ((pairOf k).2 : ℕ)) :=
      psBivariateLocatorExponent_injective hjk
    exact Prod.ext (Fin.ext (congrArg Prod.fst hnat))
      (Fin.ext (congrArg Prod.snd hnat))
  let M : Matrix (Fin S.card) (Fin (S.card + 1)) F :=
    fun i j =>
      MvPolynomial.eval
        ![((S.equivFin.symm i).1.1 : F), ((S.equivFin.symm i).1.2 : F)]
        (MvPolynomial.monomial (expOf j) (1 : F))
  obtain ⟨vcoef, hvcoef, hvM⟩ := PCP.ALMSS.exists_nonzero_mulVec_eq_zero M
  let E : MvPolynomial (Fin 2) F :=
    ∑ j, MvPolynomial.monomial (expOf j) (vcoef j)
  have hEzero : E ≠ 0 := by
    dsimp [E]
    exact ps_nonzero_monomial_sum_of_injective expOf hexp vcoef hvcoef
  have hterm0 : ∀ j : Fin (S.card + 1),
      MvPolynomial.degreeOf 0
          (MvPolynomial.monomial (expOf j) (vcoef j)) ≤ u := by
    intro j
    by_cases hvj : vcoef j = 0
    · simp [hvj]
    · rw [MvPolynomial.degreeOf_monomial_eq _ _ hvj]
      have hbase := psBivariateLocatorExponent_degree_zero (F := F)
        (((pairOf j).1 : ℕ), ((pairOf j).2 : ℕ))
      rw [MvPolynomial.degreeOf_monomial_eq _ _ (one_ne_zero : (1 : F) ≠ 0)] at hbase
      change psBivariateLocatorExponent
          (((pairOf j).1 : ℕ), ((pairOf j).2 : ℕ)) 0 ≤ u
      exact hbase.trans (by omega)
  have hterm1 : ∀ j : Fin (S.card + 1),
      MvPolynomial.degreeOf 1
          (MvPolynomial.monomial (expOf j) (vcoef j)) ≤ v := by
    intro j
    by_cases hvj : vcoef j = 0
    · simp [hvj]
    · rw [MvPolynomial.degreeOf_monomial_eq _ _ hvj]
      have hbase := psBivariateLocatorExponent_degree_one (F := F)
        (((pairOf j).1 : ℕ), ((pairOf j).2 : ℕ))
      rw [MvPolynomial.degreeOf_monomial_eq _ _ (one_ne_zero : (1 : F) ≠ 0)] at hbase
      change psBivariateLocatorExponent
          (((pairOf j).1 : ℕ), ((pairOf j).2 : ℕ)) 1 ≤ v
      exact hbase.trans (by omega)
  have hEdeg0 : MvPolynomial.degreeOf 0 E ≤ u := by
    dsimp [E]
    refine (MvPolynomial.degreeOf_sum_le 0
      (Finset.univ : Finset (Fin (S.card + 1)))
      (fun j => MvPolynomial.monomial (expOf j) (vcoef j))).trans ?_
    exact Finset.sup_le (fun j _ => hterm0 j)
  have hEdeg1 : MvPolynomial.degreeOf 1 E ≤ v := by
    dsimp [E]
    refine (MvPolynomial.degreeOf_sum_le 1
      (Finset.univ : Finset (Fin (S.card + 1)))
      (fun j => MvPolynomial.monomial (expOf j) (vcoef j))).trans ?_
    exact Finset.sup_le (fun j _ => hterm1 j)
  refine ⟨E, hEzero, hEdeg0, hEdeg1, ?_⟩
  intro p hp
  let psub : S := ⟨p, hp⟩
  let i : Fin S.card := S.equivFin psub
  have hpi : S.equivFin.symm i = psub := by
    dsimp [i]
    exact Equiv.symm_apply_apply _ _
  have hpoint :
      ![((S.equivFin.symm i).1.1 : F), ((S.equivFin.symm i).1.2 : F)] =
        ![(p.1 : F), (p.2 : F)] := by
    rw [hpi]
  have hrow : ∑ j : Fin (S.card + 1), M i j * vcoef j = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hvM i
  calc
    MvPolynomial.eval ![(p.1 : F), (p.2 : F)] E =
        ∑ j : Fin (S.card + 1), M i j * vcoef j := by
      dsimp [E]
      rw [MvPolynomial.eval_sum]
      apply Finset.sum_congr rfl
      intro j hj
      calc
        MvPolynomial.eval ![(p.1 : F), (p.2 : F)]
            (MvPolynomial.monomial (expOf j) (vcoef j)) =
            MvPolynomial.eval ![(p.1 : F), (p.2 : F)]
              (MvPolynomial.C (vcoef j) *
                MvPolynomial.monomial (expOf j) (1 : F)) := by
          simp [MvPolynomial.C_mul_monomial]
        _ = vcoef j * M i j := by
          rw [MvPolynomial.eval_mul]
          simp only [MvPolynomial.eval_C]
          dsimp [M]
          rw [hpoint]
        _ = M i j * vcoef j := by ring
    _ = 0 := hrow

/-- The mismatch set used in the Polishchuk--Spielman proof: the points of `A × B` where `R` and
`C` disagree. -/
def psBivariateMismatchSet (A B : Finset F)
    (R C : MvPolynomial (Fin 2) F) : Finset (A × B) :=
  @Finset.filter (A × B) (fun p : A × B =>
    psBivariateEval A B R p ≠ psBivariateEval A B C p)
    (Classical.decPred _) Finset.univ

omit [Fintype F] in
/-- Lemma 10.2 specialized to the mismatch set of Theorem 6.15.

The floor choices are made after converting the strict probability bound to
the exact cardinality inequality.  The resulting locator retains the two
individual degree bounds needed by the later product identities. -/
theorem ps_exists_bivariate_mismatch_locator
    (A B : Finset F) (hA : A.Nonempty) (hB : B.Nonempty)
    (γ : ℝ) (R C : MvPolynomial (Fin 2) F)
    (hγ : 0 < γ)
    (hdis : Probability.eventProb (fun p : A × B =>
      psBivariateEval A B R p ≠ psBivariateEval A B C p) < γ ^ 2) :
    ∃ E : MvPolynomial (Fin 2) F,
      E ≠ 0 ∧
      MvPolynomial.degreeOf 0 E ≤ Nat.floor (γ * (A.card : ℝ)) ∧
      MvPolynomial.degreeOf 1 E ≤ Nat.floor (γ * (B.card : ℝ)) ∧
      ∀ p ∈ psBivariateMismatchSet A B R C,
        MvPolynomial.eval ![(p.1 : F), (p.2 : F)] E = 0 := by
  let S := psBivariateMismatchSet A B R C
  let u := Nat.floor (γ * (A.card : ℝ))
  let v := Nat.floor (γ * (B.card : ℝ))
  have hAd : 0 < A.card := Finset.card_pos.mpr hA
  have hBd : 0 < B.card := Finset.card_pos.mpr hB
  have hden : 0 < (A.card : ℝ) * (B.card : ℝ) := by
    positivity
  have hprob : (S.card : ℝ) / ((A.card : ℝ) * (B.card : ℝ)) < γ ^ 2 := by
    have h := hdis
    rw [Probability.eventProb_eq_filter_card_div] at h
    simpa only [S, psBivariateMismatchSet, Fintype.card_coe,
      Fintype.card_prod, Nat.cast_mul] using h
  have hu_lt : γ * (A.card : ℝ) < (u : ℝ) + 1 := by
    dsimp [u]
    exact Nat.lt_floor_add_one _
  have hv_lt : γ * (B.card : ℝ) < (v : ℝ) + 1 := by
    dsimp [v]
    exact Nat.lt_floor_add_one _
  have hprod :
      (γ * (A.card : ℝ)) * (γ * (B.card : ℝ)) <
        ((u : ℝ) + 1) * ((v : ℝ) + 1) := by
    exact mul_lt_mul hu_lt hv_lt.le (by positivity) (by positivity)
  have hprod' : γ ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) <
      ((u : ℝ) + 1) * ((v : ℝ) + 1) := by
    convert hprod using 1
    ring
  have hcardreal : (S.card : ℝ) <
      ((u + 1) * (v + 1) : ℕ) := by
    have hcard := (div_lt_iff₀ hden).mp hprob
    have hlt := hcard.trans hprod'
    exact_mod_cast hlt
  have hcard : S.card < (u + 1) * (v + 1) := by
    exact_mod_cast hcardreal
  obtain ⟨E, hE, hE0, hE1, hEvanish⟩ :=
    ps_exists_bivariate_error_locator S u v hcard
  refine ⟨E, hE, ?_, ?_, ?_⟩
  · simpa [u] using hE0
  · simpa [v] using hE1
  · simpa [S] using hEvanish

/-- Multiply a locator `E` by `X₀^(u - deg₀ E) X₁^(v - deg₁ E)`.  For nonzero `E` with
`deg₀ E ≤ u` and `deg₁ E ≤ v` the individual degrees become exactly `u` and `v`
(`psNormalizeBivariateLocator_properties`), and every zero of `E` remains a zero. -/
def psNormalizeBivariateLocator (E : MvPolynomial (Fin 2) F) (u v : ℕ) :
    MvPolynomial (Fin 2) F :=
  E * (MvPolynomial.X 0) ^ (u - MvPolynomial.degreeOf 0 E) *
    (MvPolynomial.X 1) ^ (v - MvPolynomial.degreeOf 1 E)

set_option maxHeartbeats 4000000 in
omit [Fintype F] [DecidableEq F] in
theorem psNormalizeBivariateLocator_properties
    (E : MvPolynomial (Fin 2) F) (u v : ℕ)
    (hE : E ≠ 0) (hE₀ : MvPolynomial.degreeOf 0 E ≤ u)
    (hE₁ : MvPolynomial.degreeOf 1 E ≤ v) :
    psNormalizeBivariateLocator E u v ≠ 0 ∧
      MvPolynomial.degreeOf 0 (psNormalizeBivariateLocator E u v) = u ∧
      MvPolynomial.degreeOf 1 (psNormalizeBivariateLocator E u v) = v := by
  have hX₀ : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have hX₁ : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have hshift₀ : ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) ^
      (u - MvPolynomial.degreeOf 0 E)) ≠ 0 :=
    pow_ne_zero _ hX₀
  have hshift₁ : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) ^
      (v - MvPolynomial.degreeOf 1 E)) ≠ 0 :=
    pow_ne_zero _ hX₁
  have hprod : E * (MvPolynomial.X 0) ^ (u - MvPolynomial.degreeOf 0 E) ≠ 0 :=
    mul_ne_zero hE hshift₀
  have hzero : psNormalizeBivariateLocator E u v ≠ 0 := by
    exact mul_ne_zero hprod hshift₁
  have h00 : MvPolynomial.degreeOf (0 : Fin 2)
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) ^
      (u - MvPolynomial.degreeOf 0 E)) = u - MvPolynomial.degreeOf 0 E :=
    MvPolynomial.degreeOf_X_self_pow (R := F) (σ := Fin 2) (0 : Fin 2) _
  have h01 : MvPolynomial.degreeOf (0 : Fin 2)
      ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) ^
      (v - MvPolynomial.degreeOf 1 E)) = 0 :=
    MvPolynomial.degreeOf_X_pow_of_ne (R := F) (σ := Fin 2) _ (by decide)
  have h10 : MvPolynomial.degreeOf (1 : Fin 2)
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) ^
      (u - MvPolynomial.degreeOf 0 E)) = 0 :=
    MvPolynomial.degreeOf_X_pow_of_ne (R := F) (σ := Fin 2) _ (by decide)
  have h11 : MvPolynomial.degreeOf (1 : Fin 2)
      ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) ^
      (v - MvPolynomial.degreeOf 1 E)) = v - MvPolynomial.degreeOf 1 E :=
    MvPolynomial.degreeOf_X_self_pow (R := F) (σ := Fin 2) (1 : Fin 2) _
  have hdegree₀ : MvPolynomial.degreeOf 0
      (psNormalizeBivariateLocator E u v) = u := by
    calc
      MvPolynomial.degreeOf 0 (psNormalizeBivariateLocator E u v) =
          (MvPolynomial.degreeOf 0 E +
            MvPolynomial.degreeOf 0
              ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) ^
              (u - MvPolynomial.degreeOf 0 E))) +
            MvPolynomial.degreeOf 0
              ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) ^
              (v - MvPolynomial.degreeOf 1 E)) := by
        rw [psNormalizeBivariateLocator,
          MvPolynomial.degreeOf_mul_eq (n := 0) hprod hshift₁,
          MvPolynomial.degreeOf_mul_eq (n := 0) hE hshift₀]
      _ = (MvPolynomial.degreeOf 0 E +
          (u - MvPolynomial.degreeOf 0 E)) + 0 := by rw [h00, h01]
      _ = u := by rw [Nat.add_sub_of_le hE₀, Nat.add_zero]
  have hdegree₁ : MvPolynomial.degreeOf 1
      (psNormalizeBivariateLocator E u v) = v := by
    calc
      MvPolynomial.degreeOf 1 (psNormalizeBivariateLocator E u v) =
          (MvPolynomial.degreeOf 1 E +
            MvPolynomial.degreeOf 1
              ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) ^
              (u - MvPolynomial.degreeOf 0 E))) +
            MvPolynomial.degreeOf 1
              ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) ^
              (v - MvPolynomial.degreeOf 1 E)) := by
        rw [psNormalizeBivariateLocator,
          MvPolynomial.degreeOf_mul_eq (n := 1) hprod hshift₁,
          MvPolynomial.degreeOf_mul_eq (n := 1) hE hshift₀]
      _ = (MvPolynomial.degreeOf 1 E + 0) +
          (v - MvPolynomial.degreeOf 1 E) := by rw [h10, h11]
      _ = v := by rw [Nat.add_zero, Nat.add_sub_of_le hE₁]
  exact ⟨hzero, hdegree₀, hdegree₁⟩

omit [Fintype F] in
theorem ps_exists_bivariate_mismatch_locator_exact
    (A B : Finset F) (hA : A.Nonempty) (hB : B.Nonempty)
    (γ : ℝ) (R C : MvPolynomial (Fin 2) F)
    (hγ : 0 < γ)
    (hdis : Probability.eventProb (fun p : A × B =>
      psBivariateEval A B R p ≠ psBivariateEval A B C p) < γ ^ 2) :
    ∃ E : MvPolynomial (Fin 2) F,
      E ≠ 0 ∧
      MvPolynomial.degreeOf 0 E = Nat.floor (γ * (A.card : ℝ)) ∧
      MvPolynomial.degreeOf 1 E = Nat.floor (γ * (B.card : ℝ)) ∧
      ∀ p ∈ psBivariateMismatchSet A B R C,
        MvPolynomial.eval ![(p.1 : F), (p.2 : F)] E = 0 := by
  let u := Nat.floor (γ * (A.card : ℝ))
  let v := Nat.floor (γ * (B.card : ℝ))
  obtain ⟨E, hE, hE₀, hE₁, hEvanish⟩ :=
    ps_exists_bivariate_mismatch_locator A B hA hB γ R C hγ hdis
  let E' := psNormalizeBivariateLocator E u v
  have hprops := psNormalizeBivariateLocator_properties E u v hE hE₀ hE₁
  refine ⟨E', hprops.1, ?_, ?_, ?_⟩
  · simpa [E', u] using hprops.2.1
  · simpa [E', v] using hprops.2.2
  · intro p hp
    simp [E', psNormalizeBivariateLocator, hEvanish p hp]

/-- A univariate polynomial as a polynomial in the variable `X_i` of `F[X₀, X₁]`. -/
def psAgreementLift (i : Fin 2) (p : Polynomial F) :
    MvPolynomial (Fin 2) F :=
  Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F)
    (MvPolynomial.X i) p

omit [Fintype F] [DecidableEq F] in
theorem psAgreementLift_eval (i : Fin 2) (p : Polynomial F) (v : Fin 2 → F) :
    MvPolynomial.eval v (psAgreementLift i p) = p.eval (v i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      change MvPolynomial.eval v
          (Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F)
            (MvPolynomial.X i) (p + q)) = _
      rw [Polynomial.eval₂_add, map_add]
      have hp' : MvPolynomial.eval v
          (Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F)
            (MvPolynomial.X i) p) = Polynomial.eval (v i) p := by
        simpa [psAgreementLift] using hp
      have hq' : MvPolynomial.eval v
          (Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F)
            (MvPolynomial.X i) q) = Polynomial.eval (v i) q := by
        simpa [psAgreementLift] using hq
      rw [hp', hq', Polynomial.eval_add]
  | monomial n a =>
      change MvPolynomial.eval v
          (Polynomial.eval₂ (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F)
            (MvPolynomial.X i) (Polynomial.monomial n a)) = _
      rw [Polynomial.eval₂_monomial, map_mul, map_pow]
      simp [Polynomial.eval]

/-- Lagrange interpolation in the first variable: `∑_{a ∈ T} row(a)(X₁) · L_a(X₀)`, where `L_a`
is the Lagrange basis polynomial of `T` at `a`. -/
def psAgreementInterpolate (T : Finset F) (row : T → Polynomial F) :
    MvPolynomial (Fin 2) F :=
  ∑ a : T, psAgreementLift 1 (row a) *
    psAgreementLift 0 (Lagrange.basis T id (a : F))

omit [Fintype F] [DecidableEq F] in
theorem psAgreementLift_as_sum (i : Fin 2) (p : Polynomial F) :
    psAgreementLift i p = ∑ n ∈ p.support,
      MvPolynomial.C (p.coeff n) * MvPolynomial.X i ^ n := by
  unfold psAgreementLift
  conv_lhs =>
    rw [p.as_sum_support_C_mul_X_pow]
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X_pow]

omit [Fintype F] [DecidableEq F] in
theorem psAgreementLift_degreeOf_le (i j : Fin 2) (p : Polynomial F) :
    MvPolynomial.degreeOf i (psAgreementLift j p) ≤
      if i = j then p.natDegree else 0 := by
  rw [psAgreementLift_as_sum]
  apply (MvPolynomial.degreeOf_sum_le i p.support (fun n =>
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

omit [Fintype F] in
theorem psAgreementLagrange_natDegree_le (T : Finset F) (a : F) (ha : a ∈ T) :
    (Lagrange.basis T id a).natDegree ≤ T.card - 1 := by
  have hinj : Set.InjOn (id : F → F) (T : Set F) := by
    intro x hx y hy hxy
    exact hxy
  apply (Polynomial.natDegree_le_iff_degree_le).2
  rw [Lagrange.degree_basis hinj ha]

omit [Fintype F] in
theorem psAgreementInterpolate_degree_zero (T : Finset F) (row : T → Polynomial F) :
    MvPolynomial.degreeOf 0 (psAgreementInterpolate T row) ≤ T.card - 1 := by
  rw [psAgreementInterpolate]
  apply (MvPolynomial.degreeOf_sum_le 0 Finset.univ (fun a : T =>
    psAgreementLift 1 (row a) *
      psAgreementLift 0 (Lagrange.basis T id (a : F)))).trans
  apply Finset.sup_le
  intro a ha
  have hmul := MvPolynomial.degreeOf_mul_le 0
    (psAgreementLift 1 (row a))
    (psAgreementLift 0 (Lagrange.basis T id (a : F)))
  have hleft := psAgreementLift_degreeOf_le 0 1 (row a)
  have hright := psAgreementLift_degreeOf_le 0 0
    (Lagrange.basis T id (a : F))
  have hleft' : MvPolynomial.degreeOf 0 (psAgreementLift 1 (row a)) = 0 := by
    exact le_antisymm (by simpa using hleft) (Nat.zero_le _)
  have hright' : MvPolynomial.degreeOf 0
      (psAgreementLift 0 (Lagrange.basis T id (a : F))) ≤ T.card - 1 := by
    have hright0 : MvPolynomial.degreeOf 0
        (psAgreementLift 0 (Lagrange.basis T id (a : F))) ≤
        (Lagrange.basis T id (a : F)).natDegree := by
      simpa using hright
    exact hright0.trans
      (psAgreementLagrange_natDegree_le T (a : F) a.property)
  calc
    MvPolynomial.degreeOf 0
        (psAgreementLift 1 (row a) *
          psAgreementLift 0 (Lagrange.basis T id (a : F))) ≤
        MvPolynomial.degreeOf 0 (psAgreementLift 1 (row a)) +
          MvPolynomial.degreeOf 0
            (psAgreementLift 0 (Lagrange.basis T id (a : F))) := hmul
    _ ≤ 0 + (T.card - 1) := Nat.add_le_add (le_of_eq hleft') hright'
    _ = T.card - 1 := Nat.zero_add _

omit [Fintype F] in
theorem psAgreementInterpolate_degree_one (T : Finset F) (row : T → Polynomial F)
    (e : ℕ) (hrow : ∀ a, (row a).natDegree ≤ e) :
    MvPolynomial.degreeOf 1 (psAgreementInterpolate T row) ≤ e := by
  rw [psAgreementInterpolate]
  apply (MvPolynomial.degreeOf_sum_le 1 Finset.univ (fun a : T =>
    psAgreementLift 1 (row a) *
      psAgreementLift 0 (Lagrange.basis T id (a : F)))).trans
  apply Finset.sup_le
  intro a ha
  have hmul := MvPolynomial.degreeOf_mul_le 1
    (psAgreementLift 1 (row a))
    (psAgreementLift 0 (Lagrange.basis T id (a : F)))
  have hleft := psAgreementLift_degreeOf_le 1 1 (row a)
  have hright := psAgreementLift_degreeOf_le 1 0
    (Lagrange.basis T id (a : F))
  have hleft' : MvPolynomial.degreeOf 1 (psAgreementLift 1 (row a)) ≤ e := by
    have hleft0 : MvPolynomial.degreeOf 1 (psAgreementLift 1 (row a)) ≤
        (row a).natDegree := by
      simpa using hleft
    exact hleft0.trans (hrow a)
  have hright' : MvPolynomial.degreeOf 1
      (psAgreementLift 0 (Lagrange.basis T id (a : F))) = 0 := by
    exact le_antisymm (by simpa using hright) (Nat.zero_le _)
  calc
    MvPolynomial.degreeOf 1
        (psAgreementLift 1 (row a) *
          psAgreementLift 0 (Lagrange.basis T id (a : F))) ≤
        MvPolynomial.degreeOf 1 (psAgreementLift 1 (row a)) +
          MvPolynomial.degreeOf 1
            (psAgreementLift 0 (Lagrange.basis T id (a : F))) := hmul
    _ ≤ e + 0 := Nat.add_le_add hleft' (le_of_eq hright')
    _ = e := Nat.add_zero _

omit [Fintype F] in
theorem psAgreementInterpolate_eval (T : Finset F) (row : T → Polynomial F)
    (a : T) (y : F) :
    MvPolynomial.eval ![(a : F), y] (psAgreementInterpolate T row) =
      (row a).eval y := by
  let vals : F → F := fun c =>
    if hc : c ∈ T then (row ⟨c, hc⟩).eval y else 0
  have hinj : Set.InjOn (id : F → F) (T : Set F) := by
    intro x hx c hc hxc
    exact hxc
  have hinterp := Lagrange.eval_interpolate_at_node vals hinj a.property
  have hsum :
      (∑ a : T, psAgreementLift 1 (row a) *
          psAgreementLift 0 (Lagrange.basis T id (a : F))) =
        ∑ c ∈ T, psAgreementLift 1
            (if hc : c ∈ T then row ⟨c, hc⟩ else 0) *
          psAgreementLift 0 (Lagrange.basis T id c) := by
    rw [← Finset.sum_coe_sort T]
    apply Finset.sum_congr rfl
    intro a ha
    simp
  rw [psAgreementInterpolate, hsum, MvPolynomial.eval_sum]
  simp only [MvPolynomial.eval_mul, psAgreementLift_eval]
  have hext : vals (a : F) = (row a).eval y := by
    simp [vals, a.property]
  rw [← hext]
  calc
    (∑ c ∈ T, Polynomial.eval y
        (if hc : c ∈ T then row ⟨c, hc⟩ else 0) *
        Polynomial.eval (a : F) (Lagrange.basis T id c)) =
        (Lagrange.interpolate T id vals).eval (a : F) := by
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      apply Finset.sum_congr rfl
      intro c hc
      rw [dite_eq_left hc]
      simp [vals, hc, mul_comm]
    _ = vals (a : F) := hinterp

/-- The row slice `P(X, b)` of a bivariate polynomial, as a univariate polynomial. -/
def psAgreementSliceX (b : F) (P : MvPolynomial (Fin 2) F) : Polynomial F :=
  MvPolynomial.eval₂ (Polynomial.C : F →+* Polynomial F)
    (fun i => if i = 0 then Polynomial.X else Polynomial.C b) P

omit [Fintype F] [DecidableEq F] in
theorem psAgreementSliceX_mul (b : F) (P Q : MvPolynomial (Fin 2) F) :
    psAgreementSliceX b (P * Q) =
      psAgreementSliceX b P * psAgreementSliceX b Q := by
  unfold psAgreementSliceX
  rw [MvPolynomial.eval₂_mul]

omit [Fintype F] [DecidableEq F] in
theorem psAgreementSliceX_eval (b x : F) (P : MvPolynomial (Fin 2) F) :
    (psAgreementSliceX b P).eval x =
      MvPolynomial.eval ![x, b] P := by
  rw [psAgreementSliceX, MvPolynomial.polynomial_eval_eval₂]
  have hC : (Polynomial.evalRingHom x).comp
      (Polynomial.C : F →+* Polynomial F) = (RingHom.id F) := by
    ext a
    simp
  have hX : (fun s : Fin 2 =>
      Polynomial.eval x (if s = 0 then Polynomial.X else Polynomial.C b)) =
      ![x, b] := by
    funext i
    fin_cases i
    all_goals simp
  rw [hC, hX]
  rfl

omit [Fintype F] [DecidableEq F] in
theorem psAgreementSliceX_natDegree_le (b : F) (P : MvPolynomial (Fin 2) F) :
    (psAgreementSliceX b P).natDegree ≤ MvPolynomial.degreeOf 0 P := by
  unfold psAgreementSliceX
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [MvPolynomial.eval₂_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [MvPolynomial.eval₂_monomial]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  calc
    (s.prod (fun n e =>
        (if n = 0 then Polynomial.X else Polynomial.C b) ^ e)).natDegree ≤
        ∑ n ∈ s.support,
          ((if n = 0 then Polynomial.X else Polynomial.C b) ^ s n).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ s 0 := by
      have hsum : ∑ n ∈ s.support,
          (if n = 0 then s n else 0) ≤ s 0 := by
        by_cases h0 : 0 ∈ s.support
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro n hn hne
            fin_cases n <;> simp_all
          · simp
        · have hs0 : s 0 = 0 := by
            by_contra hs0
            exact h0 (Finsupp.mem_support_iff.mpr hs0)
          rw [hs0]
          have hsumzero : ∑ n ∈ s.support,
              (if n = 0 then s n else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro n hn
            fin_cases n
            · exact False.elim (h0 hn)
            · simp
          exact hsumzero.le
      apply le_trans ?_ hsum
      apply Finset.sum_le_sum
      intro n hn
      by_cases hn0 : n = 0
      · subst n
        simp
      · fin_cases n <;> simp_all
    _ ≤ MvPolynomial.degreeOf 0 P :=
      MvPolynomial.le_degreeOf_of_mem_support 0 hs

/-- The column slice `P(a, Y)` of a bivariate polynomial, as a univariate polynomial. -/
def psAgreementSliceY (a : F) (P : MvPolynomial (Fin 2) F) : Polynomial F :=
  MvPolynomial.eval₂ (Polynomial.C : F →+* Polynomial F)
    (fun i => if i = 1 then Polynomial.X else Polynomial.C a) P

omit [Fintype F] [DecidableEq F] in
theorem psAgreementSliceY_eval (a y : F) (P : MvPolynomial (Fin 2) F) :
    (psAgreementSliceY a P).eval y =
      MvPolynomial.eval ![a, y] P := by
  rw [psAgreementSliceY, MvPolynomial.polynomial_eval_eval₂]
  have hC : (Polynomial.evalRingHom y).comp
      (Polynomial.C : F →+* Polynomial F) = (RingHom.id F) := by
    ext c
    simp
  have hX : (fun s : Fin 2 =>
      Polynomial.eval y (if s = 1 then Polynomial.X else Polynomial.C a)) =
      ![a, y] := by
    funext i
    fin_cases i
    all_goals simp
  rw [hC, hX]
  rfl

omit [Fintype F] [DecidableEq F] in
theorem psAgreementSliceY_natDegree_le (a : F) (P : MvPolynomial (Fin 2) F) :
    (psAgreementSliceY a P).natDegree ≤ MvPolynomial.degreeOf 1 P := by
  unfold psAgreementSliceY
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [MvPolynomial.eval₂_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [MvPolynomial.eval₂_monomial]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  calc
    (s.prod (fun n e =>
        (if n = 1 then Polynomial.X else Polynomial.C a) ^ e)).natDegree ≤
        ∑ n ∈ s.support,
          ((if n = 1 then Polynomial.X else Polynomial.C a) ^ s n).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ s 1 := by
      have hsum : ∑ n ∈ s.support,
          (if n = 1 then s n else 0) ≤ s 1 := by
        by_cases h1 : 1 ∈ s.support
        · rw [Finset.sum_eq_single 1]
          · simp
          · intro n hn hne
            fin_cases n <;> simp_all
          · simp
        · have hs1 : s 1 = 0 := by
            by_contra hs1
            exact h1 (Finsupp.mem_support_iff.mpr hs1)
          rw [hs1]
          have hsumzero : ∑ n ∈ s.support,
              (if n = 1 then s n else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro n hn
            fin_cases n
            · simp
            · exact False.elim (h1 hn)
          exact hsumzero.le
      apply le_trans ?_ hsum
      apply Finset.sum_le_sum
      intro n hn
      by_cases hn1 : n = 1
      · subst n
        simp
      · fin_cases n <;> simp_all
    _ ≤ MvPolynomial.degreeOf 1 P :=
      MvPolynomial.le_degreeOf_of_mem_support 1 hs

omit [Fintype F] [DecidableEq F] in
theorem psAgreementSliceY_mul (a : F) (P Q : MvPolynomial (Fin 2) F) :
    psAgreementSliceY a (P * Q) =
      psAgreementSliceY a P * psAgreementSliceY a Q := by
  unfold psAgreementSliceY
  rw [MvPolynomial.eval₂_mul]

theorem ps_bivariate_product_interpolation
    (A B : Finset F) (d e : ℕ) (hd : d < A.card)
    (f : A × B → F) (row : A → Polynomial F) (column : B → Polynomial F)
    (hrowdeg : ∀ a, (row a).natDegree ≤ e)
    (hcoldeg : ∀ b, (column b).natDegree ≤ d)
    (hroweval : ∀ (a : A) (b : B), (row a).eval (b : F) = f (a, b))
    (hcoleval : ∀ (a : A) (b : B), (column b).eval (a : F) = f (a, b)) :
    ∃ P : MvPolynomial (Fin 2) F,
      MvPolynomial.degreeOf 0 P ≤ d ∧
      MvPolynomial.degreeOf 1 P ≤ e ∧
      ∀ p, MvPolynomial.eval ![(p.1 : F), (p.2 : F)] P = f p := by
  obtain ⟨T, hTA, hTcard⟩ := Finset.exists_subset_card_eq
    (Nat.succ_le_of_lt hd)
  let rowT : T → Polynomial F := fun a => row ⟨a, hTA a.property⟩
  let P := psAgreementInterpolate T rowT
  have hP0 : MvPolynomial.degreeOf 0 P ≤ d := by
    have h := psAgreementInterpolate_degree_zero T rowT
    dsimp [P] at h ⊢
    rw [hTcard] at h
    omega
  have hP1 : MvPolynomial.degreeOf 1 P ≤ e := by
    exact psAgreementInterpolate_degree_one T rowT e
      (fun a => hrowdeg ⟨a, hTA a.property⟩)
  refine ⟨P, hP0, hP1, ?_⟩
  intro p
  let b : B := p.2
  let slice := psAgreementSliceX (b : F) P
  have hslice_deg : slice.natDegree ≤ d := by
    exact (psAgreementSliceX_natDegree_le (b : F) P).trans hP0
  have heq_on_T : ∀ a : F, a ∈ T →
      slice.eval a = (column b).eval a := by
    intro a ha
    let aT : T := ⟨a, ha⟩
    have hinterp := psAgreementInterpolate_eval T rowT aT (b : F)
    have hrow : (rowT aT).eval (b : F) = f (⟨a, hTA ha⟩, b) := by
      dsimp [rowT]
      exact hroweval ⟨a, hTA ha⟩ b
    calc
      slice.eval a = MvPolynomial.eval ![a, (b : F)] P :=
        psAgreementSliceX_eval (b : F) a P
      _ = (rowT aT).eval (b : F) := by
        exact hinterp
      _ = f (⟨a, hTA ha⟩, b) := hrow
      _ = (column b).eval a := (hcoleval ⟨a, hTA ha⟩ b).symm
  have hslice_eq : slice = column b := by
    exact PCP.polynomial_eq_of_natDegree_le_of_eq_on_finset
      hslice_deg (hcoldeg b) (by simp [hTcard])
      heq_on_T
  calc
    MvPolynomial.eval ![(p.1 : F), (p.2 : F)] P = slice.eval (p.1 : F) := by
      symm
      exact psAgreementSliceX_eval (p.2 : F) (p.1 : F) P
    _ = (column b).eval (p.1 : F) := by rw [hslice_eq]
    _ = f p := hcoleval p.1 p.2

omit [Fintype F] in
theorem ps_product_agreement
    (A B : Finset F) (R C E : MvPolynomial (Fin 2) F)
    (hEvanish : ∀ p ∈ psBivariateMismatchSet A B R C,
      MvPolynomial.eval ![(p.1 : F), (p.2 : F)] E = 0) :
    ∀ p : A × B,
      MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (C * E) =
        MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (R * E) := by
  intro p
  by_cases hp : psBivariateEval A B R p = psBivariateEval A B C p
  · rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul]
    rw [← psBivariateEval_apply A B R p,
      ← psBivariateEval_apply A B C p, hp]
  · have hmem : p ∈ psBivariateMismatchSet A B R C := by
      simpa only [psBivariateMismatchSet, Finset.mem_filter,
        Finset.mem_univ, true_and] using hp
    have hzero := hEvanish p hmem
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, hzero]
    simp

theorem ps_exists_common_product
    (A B : Finset F) (d e u v : ℕ)
    (hdu : d + u < A.card)
    (R C E : MvPolynomial (Fin 2) F)
    (hR₀ : MvPolynomial.degreeOf 0 R ≤ d)
    (hC₁ : MvPolynomial.degreeOf 1 C ≤ e)
    (hE₀ : MvPolynomial.degreeOf 0 E ≤ u)
    (hE₁ : MvPolynomial.degreeOf 1 E ≤ v)
    (hEvanish : ∀ p ∈ psBivariateMismatchSet A B R C,
      MvPolynomial.eval ![(p.1 : F), (p.2 : F)] E = 0) :
    ∃ P : MvPolynomial (Fin 2) F,
      MvPolynomial.degreeOf 0 P ≤ d + u ∧
      MvPolynomial.degreeOf 1 P ≤ e + v ∧
      (∀ p : A × B,
        MvPolynomial.eval ![(p.1 : F), (p.2 : F)] P =
          MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (R * E)) ∧
      (∀ p : A × B,
        MvPolynomial.eval ![(p.1 : F), (p.2 : F)] P =
          MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (C * E)) := by
  let f : A × B → F := fun p =>
    MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (R * E)
  let row : A → Polynomial F := fun a =>
    psAgreementSliceY (a : F) (C * E)
  let column : B → Polynomial F := fun b =>
    psAgreementSliceX (b : F) (R * E)
  have hrowdeg : ∀ a, (row a).natDegree ≤ e + v := by
    intro a
    dsimp [row]
    rw [psAgreementSliceY_mul]
    calc
      (psAgreementSliceY (a : F) C * psAgreementSliceY (a : F) E).natDegree ≤
          (psAgreementSliceY (a : F) C).natDegree +
            (psAgreementSliceY (a : F) E).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ e + v := Nat.add_le_add
        ((psAgreementSliceY_natDegree_le _ _).trans hC₁)
        ((psAgreementSliceY_natDegree_le _ _).trans hE₁)
  have hcoldeg : ∀ b, (column b).natDegree ≤ d + u := by
    intro b
    dsimp [column]
    rw [psAgreementSliceX_mul]
    calc
      (psAgreementSliceX (b : F) R * psAgreementSliceX (b : F) E).natDegree ≤
          (psAgreementSliceX (b : F) R).natDegree +
            (psAgreementSliceX (b : F) E).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ d + u := Nat.add_le_add
        ((psAgreementSliceX_natDegree_le _ _).trans hR₀)
        ((psAgreementSliceX_natDegree_le _ _).trans hE₀)
  have hroweval : ∀ (a : A) (b : B),
      (row a).eval (b : F) = f (a, b) := by
    intro a b
    dsimp [row, f]
    rw [psAgreementSliceY_eval, MvPolynomial.eval_mul]
    have hagree := ps_product_agreement A B R C E hEvanish (a, b)
    rw [MvPolynomial.eval_mul] at hagree
    exact hagree
  have hcoleval : ∀ (a : A) (b : B),
      (column b).eval (a : F) = f (a, b) := by
    intro a b
    dsimp [column, f]
    rw [psAgreementSliceX_eval, MvPolynomial.eval_mul]
  obtain ⟨P, hP₀, hP₁, hP⟩ :=
    ps_bivariate_product_interpolation A B (d + u) (e + v)
      hdu f row column hrowdeg hcoldeg hroweval hcoleval
  refine ⟨P, hP₀, hP₁, hP, ?_⟩
  intro p
  exact (ps_product_agreement A B R C E hEvanish p).symm ▸ hP p

omit [Fintype F] [DecidableEq F] in
theorem ps_finset_X_sub_C_dvd_of_roots (S : Finset F) (p : Polynomial F)
    (hroot : ∀ a ∈ S, p.IsRoot a) :
    (∏ a ∈ S, (Polynomial.X - Polynomial.C a)) ∣ p := by
  classical
  apply Finset.prod_dvd_of_coprime
  · have hpair := Polynomial.pairwise_coprime_X_sub_C
      (s := (id : F → F)) Function.injective_id
    simpa only [Function.onFun_apply, id_eq] using hpair.set_pairwise (↑S : Set F)
  · intro a ha
    exact Polynomial.dvd_iff_isRoot.mpr (hroot a ha)

theorem ps_common_product_slice_equalities
    (A B : Finset F) (d e u v : ℕ)
    (hdu : d + u < A.card) (hev : e + v < B.card)
    (P R C E : MvPolynomial (Fin 2) F)
    (hR₀ : MvPolynomial.degreeOf 0 R ≤ d)
    (hC₁ : MvPolynomial.degreeOf 1 C ≤ e)
    (hE₀ : MvPolynomial.degreeOf 0 E ≤ u)
    (hE₁ : MvPolynomial.degreeOf 1 E ≤ v)
    (hP₀ : MvPolynomial.degreeOf 0 P ≤ d + u)
    (hP₁ : MvPolynomial.degreeOf 1 P ≤ e + v)
    (hPRE : ∀ p : A × B,
      MvPolynomial.eval ![(p.1 : F), (p.2 : F)] P =
        MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (R * E))
    (hPCE : ∀ p : A × B,
      MvPolynomial.eval ![(p.1 : F), (p.2 : F)] P =
        MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (C * E)) :
    (∀ b : B, psAgreementSliceX (b : F) P =
      psAgreementSliceX (b : F) (R * E)) ∧
    (∀ a : A, psAgreementSliceY (a : F) P =
      psAgreementSliceY (a : F) (C * E)) := by
  have hRE₀ : MvPolynomial.degreeOf 0 (R * E) ≤ d + u := by
    exact (MvPolynomial.degreeOf_mul_le 0 R E).trans
      (Nat.add_le_add hR₀ hE₀)
  have hCE₁ : MvPolynomial.degreeOf 1 (C * E) ≤ e + v := by
    exact (MvPolynomial.degreeOf_mul_le 1 C E).trans
      (Nat.add_le_add hC₁ hE₁)
  constructor
  · intro b
    apply PCP.polynomial_eq_of_natDegree_le_of_eq_on_finset
      ((psAgreementSliceX_natDegree_le (b : F) P).trans hP₀)
      ((psAgreementSliceX_natDegree_le (b : F) (R * E)).trans hRE₀)
      hdu
    intro a ha
    rw [psAgreementSliceX_eval, psAgreementSliceX_eval]
    exact hPRE (⟨a, ha⟩, b)
  · intro a
    apply PCP.polynomial_eq_of_natDegree_le_of_eq_on_finset
      ((psAgreementSliceY_natDegree_le (a : F) P).trans hP₁)
      ((psAgreementSliceY_natDegree_le (a : F) (C * E)).trans hCE₁)
      hev
    intro b hb
    rw [psAgreementSliceY_eval, psAgreementSliceY_eval]
    exact hPCE (a, ⟨b, hb⟩)

theorem ps_common_product_slice_divisibility
    (A B : Finset F) (d e u v : ℕ)
    (hdu : d + u < A.card) (hev : e + v < B.card)
    (P R C E : MvPolynomial (Fin 2) F)
    (hR₀ : MvPolynomial.degreeOf 0 R ≤ d)
    (hC₁ : MvPolynomial.degreeOf 1 C ≤ e)
    (hE₀ : MvPolynomial.degreeOf 0 E ≤ u)
    (hE₁ : MvPolynomial.degreeOf 1 E ≤ v)
    (hP₀ : MvPolynomial.degreeOf 0 P ≤ d + u)
    (hP₁ : MvPolynomial.degreeOf 1 P ≤ e + v)
    (hPRE : ∀ p : A × B,
      MvPolynomial.eval ![(p.1 : F), (p.2 : F)] P =
        MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (R * E))
    (hPCE : ∀ p : A × B,
      MvPolynomial.eval ![(p.1 : F), (p.2 : F)] P =
        MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (C * E)) :
    (∀ x : F,
      (∏ b ∈ B, (Polynomial.X - Polynomial.C b)) ∣
        (psAgreementSliceY x P - psAgreementSliceY x (R * E))) ∧
    (∀ y : F,
      (∏ a ∈ A, (Polynomial.X - Polynomial.C a)) ∣
        (psAgreementSliceX y P - psAgreementSliceX y (C * E))) := by
  obtain ⟨hX, hY⟩ := ps_common_product_slice_equalities A B d e u v
    hdu hev P R C E hR₀ hC₁ hE₀ hE₁ hP₀ hP₁ hPRE hPCE
  constructor
  · intro x
    apply ps_finset_X_sub_C_dvd_of_roots B
    intro b hb
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub,
      psAgreementSliceY_eval, psAgreementSliceY_eval]
    have hs := congrArg (fun q : Polynomial F => q.eval x) (hX ⟨b, hb⟩)
    rw [psAgreementSliceX_eval, psAgreementSliceX_eval] at hs
    exact sub_eq_zero.mpr hs
  · intro y
    apply ps_finset_X_sub_C_dvd_of_roots A
    intro a ha
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub,
      psAgreementSliceX_eval, psAgreementSliceX_eval]
    have hs := congrArg (fun q : Polynomial F => q.eval y) (hY ⟨a, ha⟩)
    rw [psAgreementSliceY_eval, psAgreementSliceY_eval] at hs
    exact sub_eq_zero.mpr hs

theorem ps_common_product_locator_divisibility
    (A B : Finset F) (d e u v : ℕ)
    (hdu : d + u < A.card) (hev : e + v < B.card)
    (P R C E : MvPolynomial (Fin 2) F)
    (hR₀ : MvPolynomial.degreeOf 0 R ≤ d)
    (hC₁ : MvPolynomial.degreeOf 1 C ≤ e)
    (hE₀ : MvPolynomial.degreeOf 0 E ≤ u)
    (hE₁ : MvPolynomial.degreeOf 1 E ≤ v)
    (hP₀ : MvPolynomial.degreeOf 0 P ≤ d + u)
    (hP₁ : MvPolynomial.degreeOf 1 P ≤ e + v)
    (hPRE : ∀ p : A × B,
      MvPolynomial.eval ![(p.1 : F), (p.2 : F)] P =
        MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (R * E))
    (hPCE : ∀ p : A × B,
      MvPolynomial.eval ![(p.1 : F), (p.2 : F)] P =
        MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (C * E)) :
    (∀ a : A, ∃ q : Polynomial F,
      q.natDegree ≤ e ∧
        psAgreementSliceY (a : F) P = q * psAgreementSliceY (a : F) E) ∧
    (∀ b : B, ∃ q : Polynomial F,
      q.natDegree ≤ d ∧
        psAgreementSliceX (b : F) P = q * psAgreementSliceX (b : F) E) := by
  obtain ⟨hX, hY⟩ := ps_common_product_slice_equalities A B d e u v
    hdu hev P R C E hR₀ hC₁ hE₀ hE₁ hP₀ hP₁ hPRE hPCE
  constructor
  · intro a
    refine ⟨psAgreementSliceY (a : F) C, ?_, ?_⟩
    · exact (psAgreementSliceY_natDegree_le (a : F) C).trans hC₁
    rw [hY a, psAgreementSliceY_mul]
  · intro b
    refine ⟨psAgreementSliceX (b : F) R, ?_, ?_⟩
    · exact (psAgreementSliceX_natDegree_le (b : F) R).trans hR₀
    rw [hX b, psAgreementSliceX_mul]

/-- `E` as a polynomial in `X₁` with coefficients in `F[X₀]` (written `MvPolynomial (Fin 1) F`). -/
def psYPoly (E : MvPolynomial (Fin 2) F) : Polynomial (MvPolynomial (Fin 1) F) :=
  MvPolynomial.finSuccEquiv F 1
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E)

/-- `E` as a polynomial in `X₀` with coefficients in `F[X₁]` (written `MvPolynomial (Fin 1) F`). -/
def psXPoly (E : MvPolynomial (Fin 2) F) : Polynomial (MvPolynomial (Fin 1) F) :=
  MvPolynomial.finSuccEquiv F 1 E

omit [Fintype F] [DecidableEq F] in
theorem psAgreementSliceX_eq_map (b : F) (E : MvPolynomial (Fin 2) F) :
    psAgreementSliceX b E =
      Polynomial.map (MvPolynomial.eval ![b]) (psXPoly E) := by
  let f : MvPolynomial (Fin 2) F →+* Polynomial F :=
    MvPolynomial.eval₂Hom (Polynomial.C : F →+* Polynomial F)
      (fun i => if i = 0 then Polynomial.X else Polynomial.C b)
  let g : MvPolynomial (Fin 2) F →+* Polynomial F :=
    (Polynomial.mapRingHom (MvPolynomial.eval ![b])).comp
      (MvPolynomial.finSuccEquiv F 1).toRingEquiv.toRingHom
  have hfg : f = g := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      dsimp [f, g]
      simp [MvPolynomial.finSuccEquiv_apply, Polynomial.map_C]
    · intro i
      fin_cases i
      · dsimp [f, g]
        rw [MvPolynomial.finSuccEquiv_X_zero]
        simp [Polynomial.map_X]
      · dsimp [f, g]
        have hone : (1 : Fin 2) = Fin.succ (0 : Fin 1) := by decide
        rw [hone, MvPolynomial.finSuccEquiv_X_succ]
        simp [Polynomial.map_C]
  change f E = g E
  rw [hfg]

omit [Fintype F] [DecidableEq F] in
theorem psAgreementSliceY_swap_eq_sliceX
    (b : F) (E : MvPolynomial (Fin 2) F) :
    psAgreementSliceY b (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E) =
      psAgreementSliceX b E := by
  let f : MvPolynomial (Fin 2) F →+* Polynomial F :=
    (MvPolynomial.eval₂Hom (Polynomial.C : F →+* Polynomial F)
      (fun i => if i = 1 then Polynomial.X else Polynomial.C b)).comp
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom
  let g : MvPolynomial (Fin 2) F →+* Polynomial F :=
    MvPolynomial.eval₂Hom (Polynomial.C : F →+* Polynomial F)
      (fun i => if i = 0 then Polynomial.X else Polynomial.C b)
  have hfg : f = g := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      dsimp [f, g]
      simp
    · intro i
      fin_cases i
      · dsimp [f, g]
        rw [MvPolynomial.rename_X, Equiv.swap_apply_left]
        simp
      · dsimp [f, g]
        rw [MvPolynomial.rename_X, Equiv.swap_apply_right]
        simp
  change f E = g E
  rw [hfg]

omit [Fintype F] [DecidableEq F] in
theorem psAgreementSliceY_eq_map (a : F) (E : MvPolynomial (Fin 2) F) :
    psAgreementSliceY a E =
      Polynomial.map (MvPolynomial.eval ![a]) (psYPoly E) := by
  let f : MvPolynomial (Fin 2) F →+* Polynomial F :=
    MvPolynomial.eval₂Hom (Polynomial.C : F →+* Polynomial F)
      (fun i => if i = 1 then Polynomial.X else Polynomial.C a)
  let g : MvPolynomial (Fin 2) F →+* Polynomial F :=
    (Polynomial.mapRingHom (MvPolynomial.eval ![a])).comp
      ((MvPolynomial.finSuccEquiv F 1).toRingEquiv.toRingHom.comp
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom)
  have hfg : f = g := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      dsimp [f, g]
      simp [MvPolynomial.finSuccEquiv_apply,
        Polynomial.map_C]
    · intro i
      fin_cases i
      · dsimp [f, g]
        rw [MvPolynomial.rename_X]
        rw [Equiv.swap_apply_left]
        have hone : (1 : Fin 2) = Fin.succ (0 : Fin 1) := by decide
        rw [hone]
        rw [MvPolynomial.finSuccEquiv_X_succ]
        simp [Polynomial.map_C]
      · dsimp [f, g]
        rw [MvPolynomial.rename_X]
        rw [Equiv.swap_apply_right]
        rw [MvPolynomial.finSuccEquiv_X_zero]
        simp [Polynomial.map_X]
  change f E = g E
  rw [hfg]

omit [Fintype F] [DecidableEq F] in
theorem ps_unique_eval (a : F) (L : MvPolynomial (Fin 1) F) :
    (MvPolynomial.uniqueAlgEquiv F (Fin 1) L).eval a =
      MvPolynomial.eval ![a] L := by
  change
    ((MvPolynomial.uniqueAlgEquiv F (Fin 1) L).eval₂ (RingHom.id F) a) =
      MvPolynomial.eval₂ (RingHom.id F) ![a] L
  have hv : (fun _ : Fin 1 => a) = ![a] := by
    funext i
    fin_cases i
    all_goals simp
  rw [← hv]
  exact MvPolynomial.eval₂_const_uniqueAlgEquiv

omit [Fintype F] in
theorem ps_unique_natDegree_le (L : MvPolynomial (Fin 1) F) (u : ℕ)
    (hL : MvPolynomial.degreeOf 0 L ≤ u) :
    (MvPolynomial.uniqueAlgEquiv F (Fin 1) L).natDegree ≤ u := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  by_contra hne
  have hmem : Finsupp.single (0 : Fin 1) n ∈ L.support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hdeg := (MvPolynomial.degreeOf_le_iff.mp hL)
    (Finsupp.single (0 : Fin 1) n) hmem
  have hdeg' : n ≤ u := by simpa using hdeg
  omega

/-- The coefficient of `X₁^v` in `E`, as a univariate polynomial in `X₀`. -/
def psYLeadingPolynomial (E : MvPolynomial (Fin 2) F) (v : ℕ) : Polynomial F :=
  MvPolynomial.uniqueAlgEquiv F (Fin 1) ((psYPoly E).coeff v)

omit [Fintype F] in
theorem ps_sliceY_degree_drop_card_le
    (S : Finset F) (E : MvPolynomial (Fin 2) F) (u v : ℕ)
    (hE : E ≠ 0)
    (hE₀ : MvPolynomial.degreeOf 0 E ≤ u)
    (hE₁ : MvPolynomial.degreeOf 1 E = v) :
    (S.filter (fun a => (psAgreementSliceY a E).natDegree < v)).card ≤ u := by
  let L : MvPolynomial (Fin 1) F := (psYPoly E).coeff v
  let p : Polynomial F := psYLeadingPolynomial E v
  have hswap₀ : MvPolynomial.degreeOf 1
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E) =
      MvPolynomial.degreeOf 0 E := by
    exact MvPolynomial.degreeOf_rename_of_injective
      (Equiv.swap (0 : Fin 2) 1).injective 0
  have hLdeg : MvPolynomial.degreeOf 0 L ≤ u := by
    dsimp [L, psYPoly]
    calc
      MvPolynomial.degreeOf 0
          ((MvPolynomial.finSuccEquiv F 1
            (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E)).coeff v) ≤
          MvPolynomial.degreeOf 1
            (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E) :=
        MvPolynomial.degreeOf_coeff_finSuccEquiv
          (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E) 0 v
      _ = MvPolynomial.degreeOf 0 E := hswap₀
      _ ≤ u := hE₀
  have hYpoly : psYPoly E ≠ 0 := by
    intro hzero
    apply hE
    apply (MvPolynomial.rename_injective (Equiv.swap (0 : Fin 2) 1)
      (Equiv.swap (0 : Fin 2) 1).injective)
    apply (MvPolynomial.finSuccEquiv F 1).injective
    exact hzero
  have hYnat : (psYPoly E).natDegree = v := by
    dsimp [psYPoly]
    rw [MvPolynomial.natDegree_finSuccEquiv]
    have hswap₁ : MvPolynomial.degreeOf 0
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E) =
        MvPolynomial.degreeOf 1 E := by
      exact MvPolynomial.degreeOf_rename_of_injective
        (Equiv.swap (0 : Fin 2) 1).injective 1
    exact hswap₁.trans hE₁
  have hLne : L ≠ 0 := by
    intro hzero
    have hlead : (psYPoly E).coeff (psYPoly E).natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hYpoly
    rw [hYnat] at hlead
    exact hlead hzero
  have hp : p ≠ 0 := by
    intro hzero
    apply hLne
    exact (MvPolynomial.uniqueAlgEquiv F (Fin 1)).injective hzero
  have hpdeg : p.natDegree ≤ u := by
    exact ps_unique_natDegree_le L u hLdeg
  let Z : Finset F := S.filter (fun a =>
    (psAgreementSliceY a E).natDegree < v)
  have hroots : Z.val ⊆ p.roots := by
    intro a ha
    have haZ : a ∈ Z := by simpa using ha
    have hdrop : (psAgreementSliceY a E).natDegree < v :=
      (Finset.mem_filter.mp haZ).2
    have hcoeff : (psAgreementSliceY a E).coeff v = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hdrop
    have hmap := congrArg (fun q : Polynomial F => q.coeff v)
      (psAgreementSliceY_eq_map a E)
    rw [Polynomial.coeff_map] at hmap
    have hLeval : MvPolynomial.eval ![a] L = 0 := by
      rw [← hmap]
      exact hcoeff
    apply (Polynomial.mem_roots hp).2
    change p.eval a = 0
    change (MvPolynomial.uniqueAlgEquiv F (Fin 1) L).eval a = 0
    rw [ps_unique_eval]
    exact hLeval
  have hcard := Polynomial.card_le_degree_of_subset_roots hroots
  simpa [Z] using hcard.trans hpdeg

/-! Coefficient-polynomial resultant degree bounds used by the
Polishchuk–Spielman testing theorem below. -/

omit [Fintype F] [DecidableEq F] in
theorem ps_degreeOf_resultant_le_of_coeff_degree
    (f g : Polynomial (MvPolynomial (Fin 1) F)) (m n t s : ℕ)
    (hf : ∀ i : ℕ, MvPolynomial.degreeOf 0 (f.coeff i) ≤ t)
    (hg : ∀ i : ℕ, MvPolynomial.degreeOf 0 (g.coeff i) ≤ s) :
    MvPolynomial.degreeOf 0 (Polynomial.resultant f g m n) ≤ m * s + n * t := by
  classical
  rw [Polynomial.resultant, Matrix.det_apply]
  refine (MvPolynomial.degreeOf_sum_le 0 (Finset.univ : Finset (Equiv.Perm (Fin (m + n)))) _).trans ?_
  refine Finset.sup_le fun σ _ => ?_
  calc
    MvPolynomial.degreeOf 0
        (Equiv.Perm.sign σ • ∏ i : Fin (m + n),
          (Polynomial.sylvester f g m n) (σ i) i) ≤
        MvPolynomial.degreeOf 0
          (∏ i : Fin (m + n), (Polynomial.sylvester f g m n) (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
      · rw [hsign, one_smul]
      · simp [hsign, Units.neg_smul]
    _ ≤ ∑ i : Fin (m + n), MvPolynomial.degreeOf 0
          ((Polynomial.sylvester f g m n) (σ i) i) := by
      simpa using MvPolynomial.degreeOf_prod_le 0
        (Finset.univ : Finset (Fin (m + n)))
        (fun i : Fin (m + n) => (Polynomial.sylvester f g m n) (σ i) i)
    _ ≤ m * s + n * t := by
      rw [Fin.sum_univ_add]
      refine Nat.add_le_add ?_ ?_
      · calc
          (∑ i : Fin m, MvPolynomial.degreeOf 0
              ((Polynomial.sylvester f g m n) (σ (Fin.castAdd n i))
                (Fin.castAdd n i))) ≤ ∑ _i : Fin m, s := by
            exact Finset.sum_le_sum fun i _ => by
              simp [Polynomial.sylvester, Matrix.of_apply, Fin.addCases]
              split_ifs
              · exact hg _
              · simp
          _ = m * s := by simp
      · calc
          (∑ i : Fin n, MvPolynomial.degreeOf 0
              ((Polynomial.sylvester f g m n) (σ (Fin.natAdd m i))
                (Fin.natAdd m i))) ≤ ∑ _i : Fin n, t := by
            exact Finset.sum_le_sum fun i _ => by
              simp [Polynomial.sylvester, Matrix.of_apply, Fin.addCases]
              split_ifs
              · exact hf _
              · simp
          _ = n * t := by simp

omit [Fintype F] [DecidableEq F] in
theorem ps_resultant_bounded_slice_factor
    (b : F) (E P : MvPolynomial (Fin 2) F) (d u : ℕ)
    (hE : (psXPoly E).natDegree ≤ u)
    (q : Polynomial F) (hq : q.natDegree ≤ d)
    (hslice : psAgreementSliceX b P = q * psAgreementSliceX b E) :
    (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) ^ u ∣
      Polynomial.resultant (psXPoly E) (psXPoly P) u (d + u) := by
  let φ : MvPolynomial (Fin 1) F →+* F := MvPolynomial.eval ![b]
  let Q : Polynomial (MvPolynomial (Fin 1) F) :=
    q.map (MvPolynomial.C : F →+* MvPolynomial (Fin 1) F)
  let H : Polynomial (MvPolynomial (Fin 1) F) :=
    psXPoly P - psXPoly E * Q
  have hQmap : Polynomial.map φ Q = q := by
    ext i
    simp [Q, φ]
  have hmapH : Polynomial.map φ H = 0 := by
    calc
      Polynomial.map φ H = Polynomial.map φ (psXPoly P) -
          Polynomial.map φ (psXPoly E) * Polynomial.map φ Q := by
        simp [H, Polynomial.map_sub, Polynomial.map_mul]
      _ = psAgreementSliceX b P - psAgreementSliceX b E * q := by
        rw [psAgreementSliceX_eq_map, psAgreementSliceX_eq_map, hQmap]
      _ = 0 := by rw [hslice]; ring
  have hcoeff_dvd : ∀ i : ℕ,
      (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) ∣ H.coeff i := by
    intro i
    let ρ : MvPolynomial (Fin 1) F ≃ₐ[F] Polynomial F :=
      MvPolynomial.uniqueAlgEquiv F (Fin 1)
    let r : MvPolynomial (Fin 1) F :=
      MvPolynomial.X 0 - MvPolynomial.C b
    have hrho : ρ r = Polynomial.X - Polynomial.C b := by
      simp [ρ, r]
    have hcoeff_eval : MvPolynomial.eval ![b] (H.coeff i) = 0 := by
      have hi := congrArg (fun p : Polynomial F => p.coeff i) hmapH
      simpa [φ] using hi
    have hroot : (ρ (H.coeff i)).eval b = 0 := by
      rw [ps_unique_eval]
      exact hcoeff_eval
    obtain ⟨k, hk⟩ := Polynomial.dvd_iff_isRoot.mpr (by
      change (ρ (H.coeff i)).eval b = 0
      exact hroot)
    refine ⟨ρ.symm k, ?_⟩
    apply ρ.injective
    rw [map_mul, hrho, ρ.apply_symm_apply]
    exact hk
  have hHdvd :
      Polynomial.C (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) ∣ H := by
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).2 hcoeff_dvd
  obtain ⟨S, hS⟩ := hHdvd
  have hdecomp : psXPoly P =
      Polynomial.C (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) * S +
        psXPoly E * Q := by
    calc
      psXPoly P = H + psXPoly E * Q := by simp [H]
      _ = Polynomial.C (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) * S +
          psXPoly E * Q := by rw [hS]
  have hQdeg : Q.natDegree ≤ d := by
    simpa [Q] using hq
  have hres : Polynomial.resultant (psXPoly E) (psXPoly P) u (d + u) =
      Polynomial.resultant (psXPoly E)
        (Polynomial.C (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) * S)
        u (d + u) := by
    rw [hdecomp, Polynomial.resultant_add_mul_right]
    · omega
    · exact hE
  refine ⟨Polynomial.resultant (psXPoly E) S u (d + u), ?_⟩
  calc
    Polynomial.resultant (psXPoly E) (psXPoly P) u (d + u) =
        Polynomial.resultant (psXPoly E)
          (Polynomial.C (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) * S)
          u (d + u) := hres
    _ = (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) ^ u *
        Polynomial.resultant (psXPoly E) S u (d + u) := by
      rw [Polynomial.resultant_C_mul_right]

omit [Fintype F] [DecidableEq F] in
theorem ps_isCoprime_linear_monomials (a b : F) (hab : a ≠ b) :
    IsCoprime (MvPolynomial.X 0 - MvPolynomial.C a : MvPolynomial (Fin 1) F)
      (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) := by
  let ρ : MvPolynomial (Fin 1) F ≃ₐ[F] Polynomial F :=
    MvPolynomial.uniqueAlgEquiv F (Fin 1)
  have ha : ρ (MvPolynomial.X 0 - MvPolynomial.C a) =
      Polynomial.X - Polynomial.C a := by simp [ρ]
  have hb : ρ (MvPolynomial.X 0 - MvPolynomial.C b) =
      Polynomial.X - Polynomial.C b := by simp [ρ]
  have hpoly : IsCoprime (Polynomial.X - Polynomial.C a)
      (Polynomial.X - Polynomial.C b) := by
    exact (Polynomial.pairwise_coprime_X_sub_C (s := id) Function.injective_id) hab
  rcases hpoly with ⟨x, y, hxy⟩
  refine ⟨ρ.symm x, ρ.symm y, ?_⟩
  apply ρ.injective
  simpa [ha, hb] using hxy

omit [Fintype F] [DecidableEq F] in
theorem ps_resultant_product_bounded_slice_factors
    (S : Finset F) (E P : MvPolynomial (Fin 2) F) (d u : ℕ)
    (hE : (psXPoly E).natDegree ≤ u)
    (hcol : ∀ b : S, ∃ q : Polynomial F,
      q.natDegree ≤ d ∧ psAgreementSliceX (b : F) P =
        q * psAgreementSliceX (b : F) E) :
    (∏ b ∈ S,
      (MvPolynomial.X 0 - MvPolynomial.C (b : F) : MvPolynomial (Fin 1) F) ^ u) ∣
        Polynomial.resultant (psXPoly E) (psXPoly P) u (d + u) := by
  classical
  apply Finset.prod_dvd_of_coprime
  · intro a ha b hb hab
    exact (ps_isCoprime_linear_monomials (a : F) (b : F)
      (by simpa using hab)).pow
  · intro b hb
    obtain ⟨q, hq, hslice⟩ := hcol ⟨b, hb⟩
    exact ps_resultant_bounded_slice_factor (b : F) E P d u hE q hq hslice

omit [Fintype F] [DecidableEq F] in
theorem ps_resultant_product_factor_degree
    (S : Finset F) (u : ℕ) :
    MvPolynomial.degreeOf 0
        (∏ b ∈ S,
          (MvPolynomial.X 0 - MvPolynomial.C (b : F) : MvPolynomial (Fin 1) F) ^ u) =
      S.card * u := by
  classical
  let r : F → MvPolynomial (Fin 1) F := fun b =>
    MvPolynomial.X 0 - MvPolynomial.C b
  have hrdeg : ∀ b : F, MvPolynomial.degreeOf 0 (r b) = 1 := by
    intro b
    dsimp [r]
    rw [sub_eq_add_neg, MvPolynomial.degreeOf_add_eq_of_degreeOf_lt]
    · simp
    · simp
  have hrne : ∀ b : F, r b ≠ 0 := by
    intro b hzero
    have := hrdeg b
    rw [hzero] at this
    simp at this
  change MvPolynomial.degreeOf 0 (∏ b ∈ S, (r b) ^ u) = _
  rw [MvPolynomial.degreeOf_prod_eq S]
  · simp [MvPolynomial.degreeOf_pow_eq, hrdeg, hrne]
  · intro b hb
    exact pow_ne_zero _ (hrne b)

omit [Fintype F] [DecidableEq F] in
theorem ps_linear_factor_ne_zero (b : F) :
    (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) ≠ 0 := by
  intro hzero
  have hdeg : MvPolynomial.degreeOf 0
      (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) F) = 1 := by
    rw [sub_eq_add_neg, MvPolynomial.degreeOf_add_eq_of_degreeOf_lt]
    · simp
    · simp
  rw [hzero] at hdeg
  simp at hdeg

omit [Fintype F] [DecidableEq F] in
theorem ps_resultantY_product_bounded_slice_factors
    (S : Finset F) (E P : MvPolynomial (Fin 2) F) (e v : ℕ)
    (hE : (psYPoly E).natDegree ≤ v)
    (hrow : ∀ a : S, ∃ q : Polynomial F,
      q.natDegree ≤ e ∧ psAgreementSliceY (a : F) P =
        q * psAgreementSliceY (a : F) E) :
    (∏ a ∈ S,
      (MvPolynomial.X 0 - MvPolynomial.C (a : F) : MvPolynomial (Fin 1) F) ^ v) ∣
        Polynomial.resultant (psYPoly E) (psYPoly P) v (e + v) := by
  let swap : Fin 2 → Fin 2 := Equiv.swap (0 : Fin 2) 1
  have hcomp : swap ∘ swap = id := by
    funext i
    fin_cases i <;> rfl
  have hswap : ∀ G : MvPolynomial (Fin 2) F,
      MvPolynomial.rename swap (MvPolynomial.rename swap G) = G := by
    intro G
    rw [MvPolynomial.rename_rename, hcomp, MvPolynomial.rename_id]
    rfl
  have hcol : ∀ a : S, ∃ q : Polynomial F,
      q.natDegree ≤ e ∧ psAgreementSliceX (a : F)
        (MvPolynomial.rename swap P) =
        q * psAgreementSliceX (a : F) (MvPolynomial.rename swap E) := by
    intro a
    obtain ⟨q, hq, hslice⟩ := hrow a
    refine ⟨q, hq, ?_⟩
    have hP' := psAgreementSliceY_swap_eq_sliceX (a : F)
      (MvPolynomial.rename swap P)
    have hE' := psAgreementSliceY_swap_eq_sliceX (a : F)
      (MvPolynomial.rename swap E)
    have hP'' : psAgreementSliceY (a : F) P =
        psAgreementSliceX (a : F) (MvPolynomial.rename swap P) := by
      calc
        psAgreementSliceY (a : F) P =
            psAgreementSliceY (a : F)
              (MvPolynomial.rename swap (MvPolynomial.rename swap P)) := by
          rw [hswap]
        _ = psAgreementSliceX (a : F) (MvPolynomial.rename swap P) := hP'
    have hE'' : psAgreementSliceY (a : F) E =
        psAgreementSliceX (a : F) (MvPolynomial.rename swap E) := by
      calc
        psAgreementSliceY (a : F) E =
            psAgreementSliceY (a : F)
              (MvPolynomial.rename swap (MvPolynomial.rename swap E)) := by
          rw [hswap]
        _ = psAgreementSliceX (a : F) (MvPolynomial.rename swap E) := hE'
    calc
      psAgreementSliceX (a : F) (MvPolynomial.rename swap P) =
          psAgreementSliceY (a : F) P := hP''.symm
      _ = q * psAgreementSliceY (a : F) E := hslice
      _ = q * psAgreementSliceX (a : F) (MvPolynomial.rename swap E) := by
        rw [hE''.symm]
  change (∏ a ∈ S,
      (MvPolynomial.X 0 - MvPolynomial.C (a : F) : MvPolynomial (Fin 1) F) ^ v) ∣
        Polynomial.resultant (psXPoly (MvPolynomial.rename swap E))
          (psXPoly (MvPolynomial.rename swap P)) v (e + v)
  exact ps_resultant_product_bounded_slice_factors S
    (MvPolynomial.rename swap E) (MvPolynomial.rename swap P) e v hE hcol

omit [Fintype F] [DecidableEq F] in
theorem ps_resultant_nonzero_divisibility
    (A B : Finset F) (hA : A.Nonempty) (hB : B.Nonempty)
    (d e u v : ℕ) (P E : MvPolynomial (Fin 2) F)
    (hE : E ≠ 0)
    (hE₀ : MvPolynomial.degreeOf 0 E = u)
    (hE₁ : MvPolynomial.degreeOf 1 E = v)
    (hP₀ : MvPolynomial.degreeOf 0 P ≤ d + u)
    (hP₁ : MvPolynomial.degreeOf 1 P ≤ e + v)
    (hrow : ∀ a : A, ∃ q : Polynomial F,
      q.natDegree ≤ e ∧ psAgreementSliceY (a : F) P =
        q * psAgreementSliceY (a : F) E)
    (hcol : ∀ b : B, ∃ q : Polynomial F,
      q.natDegree ≤ d ∧ psAgreementSliceX (b : F) P =
        q * psAgreementSliceX (b : F) E)
    (hresXne : Polynomial.resultant (psXPoly E) (psXPoly P) u (d + u) ≠ 0)
    (hresYne : Polynomial.resultant (psYPoly E) (psYPoly P) v (e + v) ≠ 0)
    (hglobal : (d : ℝ) / (A.card : ℝ) + (e : ℝ) / (B.card : ℝ) +
      (u : ℝ) / (A.card : ℝ) + (v : ℝ) / (B.card : ℝ) < 1) :
    E ∣ P := by
  have hEX : (psXPoly E).natDegree = u := by
    dsimp [psXPoly]
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact hE₀
  have hEY : (psYPoly E).natDegree = v := by
    dsimp [psYPoly]
    rw [MvPolynomial.natDegree_finSuccEquiv]
    have hswap := MvPolynomial.degreeOf_rename_of_injective
      (Equiv.swap (0 : Fin 2) 1).injective 1 (p := E)
    calc
      MvPolynomial.degreeOf 0
          (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E) =
          MvPolynomial.degreeOf 1 E := by simpa using hswap
      _ = v := hE₁
  have hEXle : (psXPoly E).natDegree ≤ u := hEX.le
  have hEYle : (psYPoly E).natDegree ≤ v := hEY.le
  have hprodX := ps_resultant_product_bounded_slice_factors B E P d u hEXle hcol
  have hprodY := ps_resultantY_product_bounded_slice_factors A E P e v hEYle hrow
  have hprodXdeg : MvPolynomial.degreeOf 0
      (∏ b ∈ B,
        (MvPolynomial.X 0 - MvPolynomial.C (b : F) : MvPolynomial (Fin 1) F) ^ u) =
      B.card * u := ps_resultant_product_factor_degree B u
  have hprodYdeg : MvPolynomial.degreeOf 0
      (∏ a ∈ A,
        (MvPolynomial.X 0 - MvPolynomial.C (a : F) : MvPolynomial (Fin 1) F) ^ v) =
      A.card * v := ps_resultant_product_factor_degree A v
  have hresXdeg : MvPolynomial.degreeOf 0
      (Polynomial.resultant (psXPoly E) (psXPoly P) u (d + u)) ≤
      u * (e + v) + (d + u) * v := by
    apply ps_degreeOf_resultant_le_of_coeff_degree
    · intro i
      exact (MvPolynomial.degreeOf_coeff_finSuccEquiv E 0 i).trans_eq hE₁
    · intro i
      exact ((MvPolynomial.degreeOf_coeff_finSuccEquiv P 0 i).trans hP₁)
  have hresYdeg : MvPolynomial.degreeOf 0
      (Polynomial.resultant (psYPoly E) (psYPoly P) v (e + v)) ≤
      v * (d + u) + (e + v) * u := by
    apply ps_degreeOf_resultant_le_of_coeff_degree
    · intro i
      have hcoeff := MvPolynomial.degreeOf_coeff_finSuccEquiv
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E) 0 i
      have hswap := MvPolynomial.degreeOf_rename_of_injective
        (Equiv.swap (0 : Fin 2) 1).injective 0 (p := E)
      exact (hcoeff.trans_eq (by simpa using hswap)).trans_eq hE₀
    · intro i
      have hcoeff := MvPolynomial.degreeOf_coeff_finSuccEquiv
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P) 0 i
      have hswap := MvPolynomial.degreeOf_rename_of_injective
        (Equiv.swap (0 : Fin 2) 1).injective 0 (p := P)
      exact (hcoeff.trans_eq (by simpa using hswap)).trans hP₀
  have hrootX : B.card * u ≤ u * (e + v) + (d + u) * v := by
    rcases hprodX with ⟨Q, hQ⟩
    have hQne : Q ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hQ
      exact hresXne hQ
    have hfactorXne : (∏ b ∈ B,
        (MvPolynomial.X 0 - MvPolynomial.C (b : F) : MvPolynomial (Fin 1) F) ^ u) ≠ 0 := by
      apply (Finset.prod_ne_zero_iff).2
      intro b hb
      exact pow_ne_zero _ (ps_linear_factor_ne_zero (b : F))
    have hdeg := MvPolynomial.degreeOf_mul_eq
      (n := 0) hfactorXne hQne
    rw [← hQ, hprodXdeg] at hdeg
    calc
      B.card * u ≤ B.card * u + MvPolynomial.degreeOf 0 Q := by omega
      _ = MvPolynomial.degreeOf 0
          (Polynomial.resultant (psXPoly E) (psXPoly P) u (d + u)) := hdeg.symm
      _ ≤ u * (e + v) + (d + u) * v := hresXdeg
  have hrootY : A.card * v ≤ v * (d + u) + (e + v) * u := by
    rcases hprodY with ⟨Q, hQ⟩
    have hQne : Q ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hQ
      exact hresYne hQ
    have hfactorYne : (∏ a ∈ A,
        (MvPolynomial.X 0 - MvPolynomial.C (a : F) : MvPolynomial (Fin 1) F) ^ v) ≠ 0 := by
      apply (Finset.prod_ne_zero_iff).2
      intro a ha
      exact pow_ne_zero _ (ps_linear_factor_ne_zero (a : F))
    have hdeg := MvPolynomial.degreeOf_mul_eq
      (n := 0) hfactorYne hQne
    rw [← hQ, hprodYdeg] at hdeg
    calc
      A.card * v ≤ A.card * v + MvPolynomial.degreeOf 0 Q := by omega
      _ = MvPolynomial.degreeOf 0
          (Polynomial.resultant (psYPoly E) (psYPoly P) v (e + v)) := hdeg.symm
      _ ≤ v * (d + u) + (e + v) * u := hresYdeg
  let D : ℕ := u * (e + v) + (d + u) * v
  have hDzero : D = 0 := by
    by_contra hD
    have hDpos : 0 < D := Nat.pos_of_ne_zero hD
    have hAd : 0 < A.card := Finset.card_pos.mpr hA
    have hBd : 0 < B.card := Finset.card_pos.mpr hB
    have hAreal : (0 : ℝ) < A.card := by exact_mod_cast hAd
    have hBreal : (0 : ℝ) < B.card := by exact_mod_cast hBd
    have hDreal : (0 : ℝ) < D := by exact_mod_cast hDpos
    have hrootXreal : (u : ℝ) * (B.card : ℝ) ≤ D := by
      dsimp [D]
      exact_mod_cast (by simpa [Nat.mul_comm] using hrootX)
    have hrootYreal : (v : ℝ) * (A.card : ℝ) ≤ D := by
      dsimp [D]
      exact_mod_cast (by simpa [Nat.mul_comm, Nat.add_comm] using hrootY)
    have hu_le : (u : ℝ) ≤ (D : ℝ) / (B.card : ℝ) := by
      apply (le_div_iff₀ hBreal).2
      nlinarith [hrootXreal]
    have hv_le : (v : ℝ) ≤ (D : ℝ) / (A.card : ℝ) := by
      apply (le_div_iff₀ hAreal).2
      nlinarith [hrootYreal]
    have hthreshold : ((d + u : ℕ) : ℝ) / (A.card : ℝ) +
        ((e + v : ℕ) : ℝ) / (B.card : ℝ) < 1 := by
      calc
        ((d + u : ℕ) : ℝ) / (A.card : ℝ) +
              ((e + v : ℕ) : ℝ) / (B.card : ℝ) =
            (d : ℝ) / (A.card : ℝ) + (e : ℝ) / (B.card : ℝ) +
              (u : ℝ) / (A.card : ℝ) + (v : ℝ) / (B.card : ℝ) := by
          norm_num [Nat.cast_add]
          ring
        _ < 1 := hglobal
    have hDupper : (D : ℝ) ≤
        ((d + u : ℕ) : ℝ) * ((D : ℝ) / (A.card : ℝ)) +
          ((e + v : ℕ) : ℝ) * ((D : ℝ) / (B.card : ℝ)) := by
      calc
        (D : ℝ) = ((d + u : ℕ) : ℝ) * (v : ℝ) +
            ((e + v : ℕ) : ℝ) * (u : ℝ) := by
          dsimp [D]
          norm_num [Nat.cast_add, Nat.cast_mul]
          ring
        _ ≤ ((d + u : ℕ) : ℝ) * ((D : ℝ) / (A.card : ℝ)) +
            ((e + v : ℕ) : ℝ) * ((D : ℝ) / (B.card : ℝ)) := by
          gcongr
    have hDstrict :
        ((d + u : ℕ) : ℝ) * ((D : ℝ) / (A.card : ℝ)) +
          ((e + v : ℕ) : ℝ) * ((D : ℝ) / (B.card : ℝ)) < D := by
      have hmul := mul_lt_mul_of_pos_right hthreshold hDreal
      calc
        ((d + u : ℕ) : ℝ) * ((D : ℝ) / (A.card : ℝ)) +
              ((e + v : ℕ) : ℝ) * ((D : ℝ) / (B.card : ℝ)) =
            (((d + u : ℕ) : ℝ) / (A.card : ℝ) +
              ((e + v : ℕ) : ℝ) / (B.card : ℝ)) * (D : ℝ) := by
          ring
        _ < (1 : ℝ) * (D : ℝ) := hmul
        _ = D := by ring
    linarith
  have hu0 : u = 0 := by
    have h' : B.card * u ≤ D := by
      change B.card * u ≤ u * (e + v) + (d + u) * v
      exact hrootX
    rw [hDzero] at h'
    have hBcard : 0 < B.card := Finset.card_pos.mpr hB
    have hprod : B.card * u = 0 := Nat.eq_zero_of_le_zero h'
    rcases Nat.mul_eq_zero.mp hprod with hBzero | hu
    · exact False.elim (Nat.ne_of_gt hBcard hBzero)
    · exact hu
  have hv0 : v = 0 := by
    have h' : A.card * v ≤ D := by
      change A.card * v ≤ u * (e + v) + (d + u) * v
      simpa [Nat.mul_comm, Nat.add_comm] using hrootY
    rw [hDzero] at h'
    have hAcard : 0 < A.card := Finset.card_pos.mpr hA
    have hprod : A.card * v = 0 := Nat.eq_zero_of_le_zero h'
    rcases Nat.mul_eq_zero.mp hprod with hAzero | hv
    · exact False.elim (Nat.ne_of_gt hAcard hAzero)
    · exact hv
  have hEvars : E.vars = ∅ := by
    ext i
    fin_cases i
    · simp [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, hE₀, hu0]
    · simp [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, hE₁, hv0]
  have hEc : E = MvPolynomial.C (E.coeff 0) :=
    MvPolynomial.vars_eq_empty_iff_eq_C.mp hEvars
  have hc : E.coeff 0 ≠ 0 := by
    intro hc
    apply hE
    rw [hEc, hc]
    simp
  let c : F := E.coeff 0
  have hEc' : E = MvPolynomial.C c := by simpa [c] using hEc
  have hc' : c ≠ 0 := by simpa [c] using hc
  refine ⟨MvPolynomial.C c⁻¹ * P, ?_⟩
  rw [hEc']
  simp only [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc',
    MvPolynomial.C_1, one_mul]


set_option maxHeartbeats 2000000 in
theorem ps_isRelPrime_map_fraction
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [NormalizedGCDMonoid R]
    (f g : Polynomial R) (hf : f ≠ 0) (hg : g ≠ 0)
    (hrel : IsRelPrime f g) :
    IsRelPrime (f.map (algebraMap R (FractionRing R)))
      (g.map (algebraMap R (FractionRing R))) := by
  let K := FractionRing R
  intro q hqf hqg
  by_contra hqunit
  have hfmap : f.map (algebraMap R K) ≠ 0 := by
    intro h
    apply hf
    apply (Polynomial.map_injective (algebraMap R K)
      (IsFractionRing.injective R K))
    simpa using h
  have hgmap : g.map (algebraMap R K) ≠ 0 := by
    intro h
    apply hg
    apply (Polynomial.map_injective (algebraMap R K)
      (IsFractionRing.injective R K))
    simpa using h
  have hqne : q ≠ 0 := ne_zero_of_dvd_ne_zero hfmap hqf
  have hqdegpos : 0 < q.natDegree := by
    by_contra hqdeg
    have hqdeg0 : q.natDegree = 0 := Nat.eq_zero_of_not_pos hqdeg
    have hqcoeff : q.coeff 0 ≠ 0 := by
      intro hqcoeff
      apply hqne
      rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg0, hqcoeff]
      simp
    apply hqunit
    rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg0]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hqcoeff)
  let q0 : Polynomial R := IsLocalization.integerNormalization
    (nonZeroDivisors R) q
  have hq0ne : q0 ≠ 0 := by
    intro hzero
    have : q = 0 :=
      (IsLocalization.integerNormalization_eq_zero_iff
        (show nonZeroDivisors R ≤ nonZeroDivisors R from le_rfl) q).mp hzero
    exact hqne this
  obtain ⟨c, hc, hq0map⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors R) q
  let h : Polynomial R := q0.primPart
  have hne : h ≠ 0 := by simpa [h] using q0.primPart_ne_zero
  have hprim : h.IsPrimitive := by simpa [h] using q0.isPrimitive_primPart
  have hdvdq0 : h ∣ q0 := by simpa [h] using q0.primPart_dvd
  have hmapdvd_cq : h.map (algebraMap R K) ∣ (c : R) • q := by
    rw [← hq0map]
    exact Polynomial.map_dvd (algebraMap R K) hdvdq0
  have hmapdvd_cfm : h.map (algebraMap R K) ∣
      (c : R) • f.map (algebraMap R K) := by
    apply dvd_trans hmapdvd_cq
    obtain ⟨r, hr⟩ := hqf
    refine ⟨r, ?_⟩
    calc
      (c : R) • f.map (algebraMap R K) =
          (c : R) • (q * r) := congrArg (fun z => (c : R) • z) hr
      _ = ((c : R) • q) * r := by rw [smul_mul_assoc]
  have hc0 : (c : R) ≠ 0 := nonZeroDivisors.ne_zero hc
  have hcK : algebraMap R K (c : R) ≠ 0 := by
    intro hzero
    apply hc0
    apply (IsFractionRing.injective R K)
    simpa using hzero
  have hmapdvd_fm : h.map (algebraMap R K) ∣ f.map (algebraMap R K) := by
    rcases hmapdvd_cfm with ⟨r, hr⟩
    refine ⟨(algebraMap R K (c : R))⁻¹ • r, ?_⟩
    calc
      f.map (algebraMap R K) =
          (algebraMap R K (c : R))⁻¹ •
            ((c : R) • f.map (algebraMap R K)) := by
        have hscalar : (c : R) • f.map (algebraMap R K) =
            (algebraMap R K (c : R)) • f.map (algebraMap R K) := by
          rw [Algebra.smul_def, Algebra.smul_def,
            IsScalarTower.algebraMap_eq R K (Polynomial K)]
          simp [RingHom.comp_apply]
        rw [hscalar]
        exact (inv_smul_smul₀ hcK _).symm
      _ = (algebraMap R K (c : R))⁻¹ •
          (h.map (algebraMap R K) * r) := by rw [hr]
      _ = h.map (algebraMap R K) *
          ((algebraMap R K (c : R))⁻¹ • r) := by
        rw [Algebra.smul_def, Algebra.smul_def]
        ring
  have hdvdf : h ∣ f := hprim.dvd_of_fraction_map_dvd_fraction_map hmapdvd_fm
  have hmapdvd_cgm : h.map (algebraMap R K) ∣
      (c : R) • g.map (algebraMap R K) := by
    apply dvd_trans hmapdvd_cq
    obtain ⟨r, hr⟩ := hqg
    refine ⟨r, ?_⟩
    calc
      (c : R) • g.map (algebraMap R K) =
          (c : R) • (q * r) := congrArg (fun z => (c : R) • z) hr
      _ = ((c : R) • q) * r := by rw [smul_mul_assoc]
  have hmapdvd_gm : h.map (algebraMap R K) ∣ g.map (algebraMap R K) := by
    rcases hmapdvd_cgm with ⟨r, hr⟩
    refine ⟨(algebraMap R K (c : R))⁻¹ • r, ?_⟩
    calc
      g.map (algebraMap R K) =
          (algebraMap R K (c : R))⁻¹ •
            ((c : R) • g.map (algebraMap R K)) := by
        have hscalar : (c : R) • g.map (algebraMap R K) =
            (algebraMap R K (c : R)) • g.map (algebraMap R K) := by
          rw [Algebra.smul_def, Algebra.smul_def,
            IsScalarTower.algebraMap_eq R K (Polynomial K)]
          simp [RingHom.comp_apply]
        rw [hscalar]
        exact (inv_smul_smul₀ hcK _).symm
      _ = (algebraMap R K (c : R))⁻¹ •
          (h.map (algebraMap R K) * r) := by rw [hr]
      _ = h.map (algebraMap R K) *
          ((algebraMap R K (c : R))⁻¹ • r) := by
        rw [Algebra.smul_def, Algebra.smul_def]
        ring
  have hdvdg : h ∣ g := hprim.dvd_of_fraction_map_dvd_fraction_map hmapdvd_gm
  have hnonunit : ¬ IsUnit h := by
    intro hhunit
    have hhdeg : h.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hhunit
    have hq0content : q0.content ≠ 0 := by
      intro hzero
      apply hq0ne
      rw [q0.eq_C_content_mul_primPart, hzero]
      simp
    have hq0deg : q0.natDegree = 0 := by
      rw [q0.eq_C_content_mul_primPart]
      rw [Polynomial.natDegree_mul (by simp [hq0content]) hne]
      simp [hhdeg]
    have hq0mapdeg := Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective R K) q0
    rw [hq0map, Polynomial.natDegree_smul q hc0] at hq0mapdeg
    have : q.natDegree = 0 := hq0mapdeg.trans hq0deg
    exact hqdegpos.ne' this
  exact hnonunit (hrel hdvdf hdvdg)


set_option maxHeartbeats 2000000 in
theorem ps_resultant_ne_zero_of_isRelPrime
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [NormalizedGCDMonoid R]
    (f g : Polynomial R) (m n : ℕ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hm : f.natDegree = m)
    (hn : g.natDegree ≤ n) (hrel : IsRelPrime f g) :
    Polynomial.resultant f g m n ≠ 0 := by
  let K := FractionRing R
  have hrelK : IsRelPrime (f.map (algebraMap R K)) (g.map (algebraMap R K)) :=
    ps_isRelPrime_map_fraction f g hf hg hrel
  have hfK : f.map (algebraMap R K) ≠ 0 := by
    intro h
    apply hf
    apply (Polynomial.map_injective (algebraMap R K)
      (IsFractionRing.injective R K))
    simpa using h
  have hgK : g.map (algebraMap R K) ≠ 0 := by
    intro h
    apply hg
    apply (Polynomial.map_injective (algebraMap R K)
      (IsFractionRing.injective R K))
    simpa using h
  have hcK : IsCoprime (f.map (algebraMap R K)) (g.map (algebraMap R K)) :=
    (isRelPrime_iff_isCoprime.mp hrelK)
  have hresK : Polynomial.resultant
      (f.map (algebraMap R K)) (g.map (algebraMap R K)) ≠ 0 :=
    Polynomial.resultant_ne_zero _ _ hcK
  have hres : Polynomial.resultant f g ≠ 0 := by
    intro hzero
    apply hresK
    have hmapzero :
        Polynomial.resultant (f.map (algebraMap R K))
          (g.map (algebraMap R K)) f.natDegree g.natDegree = 0 := by
      rw [Polynomial.resultant_map_map]
      simpa using congrArg (algebraMap R K)
        (show Polynomial.resultant f g f.natDegree g.natDegree = 0 by
          simpa using hzero)
    simpa only [Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective R K)] using hmapzero
  have hm' : f.coeff m ≠ 0 := by
    rw [← hm, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  have hbasic : Polynomial.resultant f g m g.natDegree ≠ 0 := by
    simpa [hm] using hres
  rw [show n = g.natDegree + (n - g.natDegree) by omega,
    Polynomial.resultant_add_right_deg f g m g.natDegree (n - g.natDegree) le_rfl]
  exact mul_ne_zero (pow_ne_zero _ hm') hbasic


omit [Fintype F] in
/-- The global resultant/divisibility step of the Polishchuk--Spielman argument (Lemma 10.4 of
the full version), in corrected form (`ERRATA.md` E148): let `E ≠ 0` have individual degrees
exactly `u` and `v`, and `P` individual degrees at most `d + u` and `e + v`.  If every column
slice `P(a, ·)` is a degree-`≤ e` multiple of `E(a, ·)`, every row slice `P(·, b)` is a
degree-`≤ d` multiple of `E(·, b)`, and `d/|A| + e/|B| + u/|A| + v/|B| < 1`, then `E ∣ P`.  The quotient degree bounds are explicit
because slice divisibility alone is insufficient when a locator slice loses degree. -/
theorem ps_global_resultant_divisibility
    (A B : Finset F) (hA : A.Nonempty) (hB : B.Nonempty)
    (d e u v : ℕ) (P E : MvPolynomial (Fin 2) F)
    (hE : E ≠ 0)
    (hP₀ : MvPolynomial.degreeOf 0 P ≤ d + u)
    (hP₁ : MvPolynomial.degreeOf 1 P ≤ e + v)
    (hE₀ : MvPolynomial.degreeOf 0 E = u)
    (hE₁ : MvPolynomial.degreeOf 1 E = v)
    (hrow : ∀ a : A, ∃ q : Polynomial F,
      q.natDegree ≤ e ∧
        psAgreementSliceY (a : F) P = q * psAgreementSliceY (a : F) E)
    (hcol : ∀ b : B, ∃ q : Polynomial F,
      q.natDegree ≤ d ∧
        psAgreementSliceX (b : F) P = q * psAgreementSliceX (b : F) E)
    (hglobal : (d : ℝ) / (A.card : ℝ) + (e : ℝ) / (B.card : ℝ) +
      (u : ℝ) / (A.card : ℝ) + (v : ℝ) / (B.card : ℝ) < 1) :
    E ∣ P := by
  obtain ⟨E', P', G, hrel, hGE, hGP⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors E hE P
  by_cases hP' : P' = 0
  · have hPzero : P = 0 := by
      rw [← hGP, hP']
      simp
    exact hPzero ▸ dvd_zero E
  have hG : G ≠ 0 := by
    intro hG
    apply hE
    rw [← hGE, hG]
    simp
  have hE' : E' ≠ 0 := by
    intro hE'
    apply hE
    rw [← hGE, hE']
    simp
  let g₀ : ℕ := MvPolynomial.degreeOf 0 G
  let g₁ : ℕ := MvPolynomial.degreeOf 1 G
  let u' : ℕ := MvPolynomial.degreeOf 0 E'
  let v' : ℕ := MvPolynomial.degreeOf 1 E'
  have hEdeg₀ : MvPolynomial.degreeOf 0 E = g₀ + u' := by
    rw [← hGE]
    simpa [g₀, u'] using
      (MvPolynomial.degreeOf_mul_eq (n := 0) hG hE')
  have hEdeg₁ : MvPolynomial.degreeOf 1 E = g₁ + v' := by
    rw [← hGE]
    simpa [g₁, v'] using
      (MvPolynomial.degreeOf_mul_eq (n := 1) hG hE')
  have hPdeg₀ : MvPolynomial.degreeOf 0 P =
      g₀ + MvPolynomial.degreeOf 0 P' := by
    rw [← hGP]
    simpa [g₀] using
      (MvPolynomial.degreeOf_mul_eq (n := 0) hG hP')
  have hPdeg₁ : MvPolynomial.degreeOf 1 P =
      g₁ + MvPolynomial.degreeOf 1 P' := by
    rw [← hGP]
    simpa [g₁] using
      (MvPolynomial.degreeOf_mul_eq (n := 1) hG hP')
  have hsum₀ : g₀ + u' = u := hEdeg₀.symm.trans hE₀
  have hsum₁ : g₁ + v' = v := hEdeg₁.symm.trans hE₁
  have hP'₀ : MvPolynomial.degreeOf 0 P' ≤ d + u' := by
    omega
  have hP'₁ : MvPolynomial.degreeOf 1 P' ≤ e + v' := by
    omega
  have hg₀le : g₀ ≤ u := by omega
  have hg₁le : g₁ ≤ v := by omega
  let A' : Finset F := A.filter (fun a =>
    psAgreementSliceY a G ≠ 0)
  let B' : Finset F := B.filter (fun b =>
    psAgreementSliceX b G ≠ 0)
  have hzeroY : ∀ (S : Finset F) (H : MvPolynomial (Fin 2) F),
      H ≠ 0 →
        (∀ a : F, a ∈ S → psAgreementSliceY a H = 0) →
          S.card ≤ MvPolynomial.degreeOf 0 H := by
    intro S H hH hzero
    by_cases hv : MvPolynomial.degreeOf 1 H = 0
    · let H1 := MvPolynomial.X (1 : Fin 2) * H
      have hH1 : H1 ≠ 0 := by
        dsimp [H1]
        exact mul_ne_zero (MvPolynomial.X_ne_zero 1) hH
      have hH10 : MvPolynomial.degreeOf 0 H1 ≤
          MvPolynomial.degreeOf 0 H := by
        dsimp [H1]
        rw [MvPolynomial.degreeOf_mul_eq (n := 0)
          (MvPolynomial.X_ne_zero 1) hH]
        have hX0 : MvPolynomial.degreeOf 0
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) = 0 :=
          MvPolynomial.degreeOf_X_of_ne (by decide)
        simp [hX0]
      have hH11 : MvPolynomial.degreeOf 1 H1 = 1 := by
        dsimp [H1]
        rw [MvPolynomial.degreeOf_mul_eq (n := 1)
          (MvPolynomial.X_ne_zero 1) hH]
        simp [hv]
      have hzero1 : ∀ a : F, a ∈ S →
          psAgreementSliceY a H1 = 0 := by
        intro a ha
        dsimp [H1]
        rw [psAgreementSliceY_mul]
        simp [hzero a ha]
      have hdrop := ps_sliceY_degree_drop_card_le S H1
        (MvPolynomial.degreeOf 0 H) 1 hH1 hH10 hH11
      have hfilter : S.filter (fun a =>
          (psAgreementSliceY a H1).natDegree < 1) = S := by
        apply Finset.filter_eq_self.mpr
        intro a ha
        rw [hzero1 a ha]
        simp
      rw [hfilter] at hdrop
      exact hdrop
    · have hvpos : 0 < MvPolynomial.degreeOf 1 H :=
        Nat.pos_of_ne_zero hv
      have hdrop := ps_sliceY_degree_drop_card_le S H
        (MvPolynomial.degreeOf 0 H) (MvPolynomial.degreeOf 1 H)
        hH le_rfl rfl
      have hfilter : S.filter (fun a =>
          (psAgreementSliceY a H).natDegree <
            MvPolynomial.degreeOf 1 H) = S := by
        apply Finset.filter_eq_self.mpr
        intro a ha
        rw [hzero a ha]
        simpa using hvpos
      rw [hfilter] at hdrop
      exact hdrop
  have hzeroX : ∀ (S : Finset F) (H : MvPolynomial (Fin 2) F),
      H ≠ 0 →
        (∀ b : F, b ∈ S → psAgreementSliceX b H = 0) →
          S.card ≤ MvPolynomial.degreeOf 1 H := by
    intro S H hH hzero
    have hswapH : MvPolynomial.rename
        (Equiv.swap (0 : Fin 2) 1) H ≠ 0 := by
      intro hzeroH
      apply hH
      apply (MvPolynomial.rename_injective (Equiv.swap (0 : Fin 2) 1)
        (Equiv.swap (0 : Fin 2) 1).injective)
      exact hzeroH
    have hzero' : ∀ b : F, b ∈ S →
        psAgreementSliceY b
          (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) H) = 0 := by
      intro b hb
      rw [psAgreementSliceY_swap_eq_sliceX]
      exact hzero b hb
    have hcard := hzeroY S
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) H) hswapH hzero'
    have hswapdeg : MvPolynomial.degreeOf 0
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) H) =
        MvPolynomial.degreeOf 1 H := by
      exact MvPolynomial.degreeOf_rename_of_injective
        (Equiv.swap (0 : Fin 2) 1).injective 1
    exact hcard.trans_eq hswapdeg
  have hAzero : (A.filter (fun a : F =>
      psAgreementSliceY a G = 0)).card ≤ g₀ := by
    have h := hzeroY (A.filter (fun a : F =>
        psAgreementSliceY a G = 0)) G hG (by
      intro a ha
      exact (Finset.mem_filter.mp ha).2)
    simpa [g₀] using h
  have hBzero : (B.filter (fun b : F =>
      psAgreementSliceX b G = 0)).card ≤ g₁ := by
    have h := hzeroX (B.filter (fun b : F =>
        psAgreementSliceX b G = 0)) G hG (by
      intro b hb
      exact (Finset.mem_filter.mp hb).2)
    simpa [g₁] using h
  have hAcardSplit : A'.card +
      (A.filter (fun a : F => psAgreementSliceY a G = 0)).card = A.card := by
    simpa [A'] using (Finset.card_filter_add_card_filter_not
      (s := A) (p := fun a : F => psAgreementSliceY a G ≠ 0))
  have hBcardSplit : B'.card +
      (B.filter (fun b : F => psAgreementSliceX b G = 0)).card = B.card := by
    simpa [B'] using (Finset.card_filter_add_card_filter_not
      (s := B) (p := fun b : F => psAgreementSliceX b G ≠ 0))
  have hAcard : A.card ≤ A'.card + g₀ := by omega
  have hBcard : B.card ≤ B'.card + g₁ := by omega
  have hsumReal : ((d + u : ℕ) : ℝ) / (A.card : ℝ) +
      ((e + v : ℕ) : ℝ) / (B.card : ℝ) < 1 := by
    calc
      ((d + u : ℕ) : ℝ) / (A.card : ℝ) +
          ((e + v : ℕ) : ℝ) / (B.card : ℝ) =
          (d : ℝ) / (A.card : ℝ) + (e : ℝ) / (B.card : ℝ) +
            (u : ℝ) / (A.card : ℝ) + (v : ℝ) / (B.card : ℝ) := by
        norm_num [Nat.cast_add]
        ring
      _ < 1 := hglobal
  have hApos : 0 < (A.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hA)
  have hBpos : 0 < (B.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hB)
  have hduReal : ((d + u : ℕ) : ℝ) < (A.card : ℝ) := by
    have hnonneg : 0 ≤ ((e + v : ℕ) : ℝ) / (B.card : ℝ) :=
      div_nonneg (by positivity) hBpos.le
    have hfrac : ((d + u : ℕ) : ℝ) / (A.card : ℝ) < 1 := by
      linarith
    simpa using (div_lt_iff₀ hApos).mp hfrac
  have hevReal : ((e + v : ℕ) : ℝ) < (B.card : ℝ) := by
    have hnonneg : 0 ≤ ((d + u : ℕ) : ℝ) / (A.card : ℝ) :=
      div_nonneg (by positivity) hApos.le
    have hfrac : ((e + v : ℕ) : ℝ) / (B.card : ℝ) < 1 := by
      linarith
    simpa using (div_lt_iff₀ hBpos).mp hfrac
  have hdu : d + u < A.card := by exact_mod_cast hduReal
  have hev : e + v < B.card := by exact_mod_cast hevReal
  have hdu' : d + u' < A'.card := by omega
  have hev' : e + v' < B'.card := by omega
  have hA' : A'.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hdu')
  have hB' : B'.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hev')
  have hA'pos : 0 < (A'.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hA')
  have hB'pos : 0 < (B'.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hB')
  have hAcardReal : (A.card : ℝ) ≤ A'.card + g₀ := by
    exact_mod_cast hAcard
  have hBcardReal : (B.card : ℝ) ≤ B'.card + g₁ := by
    exact_mod_cast hBcard
  have hsumAReal : (g₀ : ℝ) + (u' : ℝ) = (u : ℝ) := by
    exact_mod_cast hsum₀
  have hsumBReal : (g₁ : ℝ) + (v' : ℝ) = (v : ℝ) := by
    exact_mod_cast hsum₁
  have hratioA : ((d + u' : ℕ) : ℝ) / (A'.card : ℝ) ≤
      ((d + u : ℕ) : ℝ) / (A.card : ℝ) := by
    apply (div_le_div_iff₀ hA'pos hApos).2
    have hxle : ((d + u : ℕ) : ℝ) ≤ (A.card : ℝ) := hduReal.le
    have hg0nonneg : 0 ≤ (g₀ : ℝ) := by positivity
    have hleft : ((d + u' : ℕ) : ℝ) =
        ((d + u : ℕ) : ℝ) - (g₀ : ℝ) := by
      norm_num [Nat.cast_add]
      linarith
    have hcardLower : (A.card : ℝ) - (g₀ : ℝ) ≤ (A'.card : ℝ) := by
      linarith
    rw [hleft]
    nlinarith [mul_le_mul_of_nonneg_left hxle hg0nonneg,
      mul_le_mul_of_nonneg_left hcardLower
        (show 0 ≤ ((d + u : ℕ) : ℝ) by positivity)]
  have hratioB : ((e + v' : ℕ) : ℝ) / (B'.card : ℝ) ≤
      ((e + v : ℕ) : ℝ) / (B.card : ℝ) := by
    apply (div_le_div_iff₀ hB'pos hBpos).2
    have hxle : ((e + v : ℕ) : ℝ) ≤ (B.card : ℝ) := hevReal.le
    have hg1nonneg : 0 ≤ (g₁ : ℝ) := by positivity
    have hleft : ((e + v' : ℕ) : ℝ) =
        ((e + v : ℕ) : ℝ) - (g₁ : ℝ) := by
      norm_num [Nat.cast_add]
      linarith
    have hcardLower : (B.card : ℝ) - (g₁ : ℝ) ≤ (B'.card : ℝ) := by
      linarith
    rw [hleft]
    nlinarith [mul_le_mul_of_nonneg_left hxle hg1nonneg,
      mul_le_mul_of_nonneg_left hcardLower
        (show 0 ≤ ((e + v : ℕ) : ℝ) by positivity)]
  have hglobal' : (d : ℝ) / (A'.card : ℝ) +
      (e : ℝ) / (B'.card : ℝ) +
      (u' : ℝ) / (A'.card : ℝ) +
      (v' : ℝ) / (B'.card : ℝ) < 1 := by
    calc
      (d : ℝ) / (A'.card : ℝ) + (e : ℝ) / (B'.card : ℝ) +
          (u' : ℝ) / (A'.card : ℝ) + (v' : ℝ) / (B'.card : ℝ) =
          ((d + u' : ℕ) : ℝ) / (A'.card : ℝ) +
            ((e + v' : ℕ) : ℝ) / (B'.card : ℝ) := by
        norm_num [Nat.cast_add]
        ring
      _ ≤ ((d + u : ℕ) : ℝ) / (A.card : ℝ) +
          ((e + v : ℕ) : ℝ) / (B.card : ℝ) :=
        add_le_add hratioA hratioB
      _ < 1 := hsumReal
  have hrow' : ∀ a : A', ∃ q : Polynomial F,
      q.natDegree ≤ e ∧
        psAgreementSliceY (a : F) P' = q * psAgreementSliceY (a : F) E' := by
    intro a
    have haA : (a : F) ∈ A := (Finset.mem_filter.mp a.property).1
    obtain ⟨q, hq, hslice⟩ := hrow ⟨a, haA⟩
    have hslice' : psAgreementSliceY (a : F) G *
          psAgreementSliceY (a : F) P' =
        psAgreementSliceY (a : F) G *
          (q * psAgreementSliceY (a : F) E') := by
      calc
        psAgreementSliceY (a : F) G * psAgreementSliceY (a : F) P' =
            psAgreementSliceY (a : F) P := by
          rw [← psAgreementSliceY_mul, hGP]
        _ = q * psAgreementSliceY (a : F) E := hslice
        _ = q * (psAgreementSliceY (a : F) G *
            psAgreementSliceY (a : F) E') := by
          rw [← psAgreementSliceY_mul, hGE]
        _ = psAgreementSliceY (a : F) G *
            (q * psAgreementSliceY (a : F) E') := by ring
    refine ⟨q, hq, ?_⟩
    exact mul_left_cancel₀ (Finset.mem_filter.mp a.property).2 hslice'
  have hcol' : ∀ b : B', ∃ q : Polynomial F,
      q.natDegree ≤ d ∧
        psAgreementSliceX (b : F) P' = q * psAgreementSliceX (b : F) E' := by
    intro b
    have hbB : (b : F) ∈ B := (Finset.mem_filter.mp b.property).1
    obtain ⟨q, hq, hslice⟩ := hcol ⟨b, hbB⟩
    have hslice' : psAgreementSliceX (b : F) G *
          psAgreementSliceX (b : F) P' =
        psAgreementSliceX (b : F) G *
          (q * psAgreementSliceX (b : F) E') := by
      calc
        psAgreementSliceX (b : F) G * psAgreementSliceX (b : F) P' =
            psAgreementSliceX (b : F) P := by
          rw [← psAgreementSliceX_mul, hGP]
        _ = q * psAgreementSliceX (b : F) E := hslice
        _ = q * (psAgreementSliceX (b : F) G *
            psAgreementSliceX (b : F) E') := by
          rw [← psAgreementSliceX_mul, hGE]
        _ = psAgreementSliceX (b : F) G *
            (q * psAgreementSliceX (b : F) E') := by ring
    refine ⟨q, hq, ?_⟩
    exact mul_left_cancel₀ (Finset.mem_filter.mp b.property).2 hslice'
  have hrelX : IsRelPrime (psXPoly E') (psXPoly P') := by
    apply IsRelPrime.of_map (MvPolynomial.finSuccEquiv F 1).symm
    simpa [psXPoly] using hrel
  let swapEquiv := MvPolynomial.renameEquiv F
    (Equiv.swap (0 : Fin 2) 1)
  have hrelSwap : IsRelPrime (swapEquiv E') (swapEquiv P') := by
    apply IsRelPrime.of_map swapEquiv.symm
    simpa using hrel
  have hrelY : IsRelPrime (psYPoly E') (psYPoly P') := by
    apply IsRelPrime.of_map (MvPolynomial.finSuccEquiv F 1).symm
    simpa [psYPoly, swapEquiv] using hrelSwap
  have hEX' : (psXPoly E').natDegree = u' := by
    dsimp [psXPoly, u']
    rw [MvPolynomial.natDegree_finSuccEquiv]
  have hPX' : (psXPoly P').natDegree ≤ d + u' := by
    dsimp [psXPoly, u']
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact hP'₀
  have hEY' : (psYPoly E').natDegree = v' := by
    dsimp [psYPoly, v']
    rw [MvPolynomial.natDegree_finSuccEquiv]
    simpa using MvPolynomial.degreeOf_rename_of_injective
      (Equiv.swap (0 : Fin 2) 1).injective 1 (p := E')
  have hPY' : (psYPoly P').natDegree ≤ e + v' := by
    dsimp [psYPoly, v']
    rw [MvPolynomial.natDegree_finSuccEquiv]
    calc
      MvPolynomial.degreeOf 0
          (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P') =
          MvPolynomial.degreeOf 1 P' := by
        simpa using MvPolynomial.degreeOf_rename_of_injective
          (Equiv.swap (0 : Fin 2) 1).injective 1 (p := P')
      _ ≤ e + v' := hP'₁
  have hEXne : psXPoly E' ≠ 0 := by
    intro hzero
    apply hE'
    exact (MvPolynomial.finSuccEquiv F 1).injective hzero
  have hEYne : psYPoly E' ≠ 0 := by
    intro hzero
    apply hE'
    apply (MvPolynomial.rename_injective (Equiv.swap (0 : Fin 2) 1)
      (Equiv.swap (0 : Fin 2) 1).injective)
    exact (MvPolynomial.finSuccEquiv F 1).injective hzero
  have hPXne : psXPoly P' ≠ 0 := by
    intro hzero
    apply hP'
    exact (MvPolynomial.finSuccEquiv F 1).injective hzero
  have hPYne : psYPoly P' ≠ 0 := by
    intro hzero
    apply hP'
    apply (MvPolynomial.rename_injective (Equiv.swap (0 : Fin 2) 1)
      (Equiv.swap (0 : Fin 2) 1).injective)
    exact (MvPolynomial.finSuccEquiv F 1).injective hzero
  let : StrongNormalizationMonoid (MvPolynomial (Fin 1) F) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid (MvPolynomial (Fin 1) F) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  have hresXne : Polynomial.resultant (psXPoly E') (psXPoly P')
      u' (d + u') ≠ 0 :=
    ps_resultant_ne_zero_of_isRelPrime (R := MvPolynomial (Fin 1) F)
      (psXPoly E') (psXPoly P') u' (d + u') hEXne
      hPXne hEX' hPX' hrelX
  have hresYne : Polynomial.resultant (psYPoly E') (psYPoly P')
      v' (e + v') ≠ 0 :=
    ps_resultant_ne_zero_of_isRelPrime (R := MvPolynomial (Fin 1) F)
      (psYPoly E') (psYPoly P') v' (e + v') hEYne
      hPYne hEY' hPY' hrelY
  have hdiv : E' ∣ P' := ps_resultant_nonzero_divisibility
    A' B' hA' hB' d e u' v' P' E' hE'
    (by simp [u']) (by simp [v'])
    hP'₀ hP'₁ hrow' hcol' hresXne hresYne hglobal'
  rcases hdiv with ⟨Q, hPQ⟩
  refine ⟨Q, ?_⟩
  calc
    P = G * P' := hGP.symm
    _ = G * (E' * Q) := by rw [hPQ]
    _ = (G * E') * Q := by ring
    _ = E * Q := by rw [hGE]

omit [Fintype F] in
theorem ps_quotient_degree_bounds
    (d e u v : ℕ) (P E : MvPolynomial (Fin 2) F)
    (hE : E ≠ 0)
    (hE₀ : MvPolynomial.degreeOf 0 E = u)
    (hE₁ : MvPolynomial.degreeOf 1 E = v)
    (hP₀ : MvPolynomial.degreeOf 0 P ≤ d + u)
    (hP₁ : MvPolynomial.degreeOf 1 P ≤ e + v)
    (hEP : E ∣ P) :
    ∃ Q : MvPolynomial (Fin 2) F,
      P = E * Q ∧
      MvPolynomial.degreeOf 0 Q ≤ d ∧
      MvPolynomial.degreeOf 1 Q ≤ e := by
  rcases hEP with ⟨Q, hPQ⟩
  by_cases hQ : Q = 0
  · subst Q
    exact ⟨0, hPQ, by simp, by simp⟩
  have hmul₀ := MvPolynomial.degreeOf_mul_eq (n := 0) hE hQ
  have hmul₁ := MvPolynomial.degreeOf_mul_eq (n := 1) hE hQ
  have hQ₀ : MvPolynomial.degreeOf 0 Q ≤ d := by
    have hmul₀' : MvPolynomial.degreeOf 0 P = u +
        MvPolynomial.degreeOf 0 Q := by
      calc
        MvPolynomial.degreeOf 0 P = MvPolynomial.degreeOf 0 (E * Q) := by
          rw [hPQ]
        _ = MvPolynomial.degreeOf 0 E + MvPolynomial.degreeOf 0 Q := hmul₀
        _ = u + MvPolynomial.degreeOf 0 Q := by rw [hE₀]
    omega
  have hQ₁ : MvPolynomial.degreeOf 1 Q ≤ e := by
    have hmul₁' : MvPolynomial.degreeOf 1 P = v +
        MvPolynomial.degreeOf 1 Q := by
      calc
        MvPolynomial.degreeOf 1 P = MvPolynomial.degreeOf 1 (E * Q) := by
          rw [hPQ]
        _ = MvPolynomial.degreeOf 1 E + MvPolynomial.degreeOf 1 Q := hmul₁
        _ = v + MvPolynomial.degreeOf 1 Q := by rw [hE₁]
    omega
  exact ⟨Q, hPQ, hQ₀, hQ₁⟩

/-- The exceptional set of the final counting step: points where `R` and `C` agree but `R`
disagrees with `Q`. -/
def psBivariateExceptionalSet (A B : Finset F)
    (R C Q : MvPolynomial (Fin 2) F) : Finset (A × B) :=
  @Finset.filter (A × B) (fun p : A × B =>
    psBivariateEval A B R p = psBivariateEval A B C p ∧
      psBivariateEval A B R p ≠ psBivariateEval A B Q p)
    (Classical.decPred _) Finset.univ

omit [Fintype F] [DecidableEq F] in
theorem ps_bivariate_finSucc_eval_C
    (a : F) (E : MvPolynomial (Fin 2) F) :
    Polynomial.eval (MvPolynomial.C a) (MvPolynomial.finSuccEquiv F 1 E) =
      (MvPolynomial.uniqueAlgEquiv F (Fin 1)).symm (psAgreementSliceY a E) := by
  apply (MvPolynomial.uniqueAlgEquiv F (Fin 1)).injective
  simp only [AlgEquiv.apply_symm_apply]
  let φ : MvPolynomial (Fin 1) F →+* Polynomial F :=
    (MvPolynomial.uniqueAlgEquiv F (Fin 1)).toRingEquiv.toRingHom
  have h := Polynomial.hom_eval₂
    (f := RingHom.id (MvPolynomial (Fin 1) F)) (g := φ)
    (p := MvPolynomial.finSuccEquiv F 1 E) (x := MvPolynomial.C a)
  change MvPolynomial.eval₂ (Polynomial.C : F →+* Polynomial F)
      (fun _ : Fin 1 => Polynomial.X)
      (Polynomial.eval (MvPolynomial.C a) (MvPolynomial.finSuccEquiv F 1 E)) =
    MvPolynomial.eval₂ (Polynomial.C : F →+* Polynomial F)
      (fun i => if i = 1 then Polynomial.X else Polynomial.C a) E
  let ψ : Polynomial (MvPolynomial (Fin 1) F) →+* Polynomial F :=
    Polynomial.eval₂RingHom φ (Polynomial.C a)
  let g : Fin 2 → Polynomial (MvPolynomial (Fin 1) F) := fun i =>
    Fin.cases Polynomial.X (fun k => Polynomial.C (MvPolynomial.X k)) i
  have hmap := MvPolynomial.map_eval₂Hom
    (f := Polynomial.C.comp (MvPolynomial.C : F →+* MvPolynomial (Fin 1) F))
    (g := g) (φ := ψ) E
  have hcomp : ψ.comp
      (Polynomial.C.comp (MvPolynomial.C : F →+* MvPolynomial (Fin 1) F)) =
      (Polynomial.C : F →+* Polynomial F) := by
    ext r
    simp [ψ, φ, Polynomial.eval₂RingHom]
  have hvars : (fun i : Fin 2 => ψ (g i)) =
      (fun i => if i = 1 then Polynomial.X else Polynomial.C a) := by
    funext i
    fin_cases i
    · simp [ψ, φ, g, Polynomial.eval₂RingHom, MvPolynomial.uniqueAlgEquiv]
    · dsimp [ψ, g]
      change Polynomial.eval₂ φ
          (Polynomial.C a) (Polynomial.C (MvPolynomial.X (0 : Fin 1))) =
        Polynomial.X
      rw [Polynomial.eval₂_C]
      change (MvPolynomial.uniqueAlgEquiv F (Fin 1))
          (MvPolynomial.X (0 : Fin 1)) = Polynomial.X
      simp [MvPolynomial.uniqueAlgEquiv]
  calc
    MvPolynomial.eval₂ (Polynomial.C : F →+* Polynomial F)
        (fun _ : Fin 1 => Polynomial.X)
        (Polynomial.eval (MvPolynomial.C a) (MvPolynomial.finSuccEquiv F 1 E)) =
        Polynomial.eval₂ (↑(MvPolynomial.uniqueAlgEquiv F (Fin 1)))
          (Polynomial.C a) (MvPolynomial.finSuccEquiv F 1 E) := by
      simpa [φ, MvPolynomial.uniqueAlgEquiv_apply] using h
    _ = ψ (MvPolynomial.eval₂Hom
        (Polynomial.C.comp (MvPolynomial.C : F →+* MvPolynomial (Fin 1) F)) g E) := by
      rw [MvPolynomial.finSuccEquiv_apply]
      change (Polynomial.eval₂RingHom φ (Polynomial.C a))
          (MvPolynomial.eval₂Hom
            (Polynomial.C.comp (MvPolynomial.C : F →+* MvPolynomial (Fin 1) F)) g E) =
        ψ (MvPolynomial.eval₂Hom
          (Polynomial.C.comp (MvPolynomial.C : F →+* MvPolynomial (Fin 1) F)) g E)
      rfl
    _ = MvPolynomial.eval₂ (Polynomial.C : F →+* Polynomial F)
        (fun i => if i = 1 then Polynomial.X else Polynomial.C a) E := by
      rw [hmap, hcomp, hvars]
      rfl

omit [Fintype F] [DecidableEq F] in
theorem ps_bivariate_finSucc_eval_C_swap
    (b : F) (E : MvPolynomial (Fin 2) F) :
    Polynomial.eval (MvPolynomial.C b)
        (MvPolynomial.finSuccEquiv F 1
          (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E)) =
      (MvPolynomial.uniqueAlgEquiv F (Fin 1)).symm (psAgreementSliceX b E) := by
  calc
    Polynomial.eval (MvPolynomial.C b)
        (MvPolynomial.finSuccEquiv F 1
          (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E)) =
        (MvPolynomial.uniqueAlgEquiv F (Fin 1)).symm
          (psAgreementSliceY b
            (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E)) :=
      ps_bivariate_finSucc_eval_C b
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E)
    _ = (MvPolynomial.uniqueAlgEquiv F (Fin 1)).symm
          (psAgreementSliceX b E) := by
      rw [psAgreementSliceY_swap_eq_sliceX]

omit [Fintype F] in
theorem ps_sliceY_zero_card_le_degree
    (S : Finset F) (E : MvPolynomial (Fin 2) F) (hE : E ≠ 0)
    (hzero : ∀ a : F, a ∈ S → psAgreementSliceY a E = 0) :
    S.card ≤ MvPolynomial.degreeOf 0 E := by
  let p : Polynomial (MvPolynomial (Fin 1) F) :=
    MvPolynomial.finSuccEquiv F 1 E
  let c : F → MvPolynomial (Fin 1) F := MvPolynomial.C
  have hp : p ≠ 0 := by
    intro hp
    apply hE
    apply (MvPolynomial.finSuccEquiv F 1).injective
    exact hp
  have hroots : (S.image c).val ⊆ p.roots := by
    intro z hz
    rcases Finset.mem_image.mp (show z ∈ S.image c from hz) with ⟨a, ha, rfl⟩
    rw [Polynomial.mem_roots hp]
    change Polynomial.eval (MvPolynomial.C a)
      (MvPolynomial.finSuccEquiv F 1 E) = 0
    rw [ps_bivariate_finSucc_eval_C, hzero a ha]
    simp
  have hcard := Polynomial.card_le_degree_of_subset_roots hroots
  have himage : (S.image c).card = S.card := by
    exact Finset.card_image_iff.mpr (MvPolynomial.C_injective (Fin 1) F).injOn
  rw [himage] at hcard
  simpa [p, MvPolynomial.natDegree_finSuccEquiv] using hcard

omit [Fintype F] in
theorem ps_sliceX_zero_card_le_degree
    (S : Finset F) (E : MvPolynomial (Fin 2) F) (hE : E ≠ 0)
    (hzero : ∀ b : F, b ∈ S → psAgreementSliceX b E = 0) :
    S.card ≤ MvPolynomial.degreeOf 1 E := by
  let p : Polynomial (MvPolynomial (Fin 1) F) :=
    MvPolynomial.finSuccEquiv F 1
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E)
  let c : F → MvPolynomial (Fin 1) F := MvPolynomial.C
  have hp : p ≠ 0 := by
    intro hp
    apply hE
    apply (MvPolynomial.rename_injective (Equiv.swap (0 : Fin 2) 1)
      (Equiv.swap (0 : Fin 2) 1).injective)
    apply (MvPolynomial.finSuccEquiv F 1).injective
    exact hp
  have hroots : (S.image c).val ⊆ p.roots := by
    intro z hz
    rcases Finset.mem_image.mp (show z ∈ S.image c from hz) with ⟨b, hb, rfl⟩
    rw [Polynomial.mem_roots hp]
    change Polynomial.eval (MvPolynomial.C b)
      (MvPolynomial.finSuccEquiv F 1
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E)) = 0
    rw [ps_bivariate_finSucc_eval_C_swap, hzero b hb]
    simp
  have hcard := Polynomial.card_le_degree_of_subset_roots hroots
  have himage : (S.image c).card = S.card := by
    exact Finset.card_image_iff.mpr (MvPolynomial.C_injective (Fin 1) F).injOn
  rw [himage] at hcard
  have hswap : MvPolynomial.degreeOf 0
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) E) =
      MvPolynomial.degreeOf 1 E := by
    exact MvPolynomial.degreeOf_rename_of_injective
      (Equiv.swap (0 : Fin 2) 1).injective 1
  simpa [p, MvPolynomial.natDegree_finSuccEquiv, hswap] using hcard

/-- The final row/column projection argument of Polishchuk--Spielman Theorem
6.15: let `E ≠ 0` have individual degrees exactly `u` and `v`, with `d + u < |A|` and
`e + v < |B|` and the stated degree bounds on `R`, `C`, `Q`.  If `Q E` agrees with both `C E`
and `R E` on `A × B`, the exceptional set has at most `u * v` points.  The two product identities are separate hypotheses because the first is
used to control bad first coordinates through the `C`-slice, while the second
controls bad second coordinates through the `R`-slice. -/
theorem ps_exceptional_agreement_card_le
    (A B : Finset F) (d e u v : ℕ)
    (R C E Q : MvPolynomial (Fin 2) F)
    (hE : E ≠ 0)
    (hE₀ : MvPolynomial.degreeOf 0 E = u)
    (hE₁ : MvPolynomial.degreeOf 1 E = v)
    (hR₀ : MvPolynomial.degreeOf 0 R ≤ d)
    (hC₁ : MvPolynomial.degreeOf 1 C ≤ e)
    (hQ₀ : MvPolynomial.degreeOf 0 Q ≤ d)
    (hQ₁ : MvPolynomial.degreeOf 1 Q ≤ e)
    (hdu : d + u < A.card)
    (hev : e + v < B.card)
    (hQCE : ∀ p : A × B,
      MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (Q * E) =
        MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (C * E))
    (hQRE : ∀ p : A × B,
      MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (Q * E) =
        MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (R * E)) :
    (psBivariateExceptionalSet A B R C Q).card ≤ u * v := by
  let T := psBivariateExceptionalSet A B R C Q
  have hTmem : ∀ p : A × B, p ∈ T →
      psBivariateEval A B R p = psBivariateEval A B C p ∧
        psBivariateEval A B R p ≠ psBivariateEval A B Q p := by
    intro p hp
    have hp' := hp
    simp only [T, psBivariateExceptionalSet, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp'
    exact hp'
  let Aproj : Finset F := T.image (fun p : A × B => (p.1 : F))
  let Bproj : Finset F := T.image (fun p : A × B => (p.2 : F))
  have hAproj_zero : ∀ a : F, a ∈ Aproj → psAgreementSliceY a E = 0 := by
    intro a ha
    obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp (show a ∈ T.image
      (fun p : A × B => (p.1 : F)) from ha)
    have hpaA : a ∈ A := by
      rw [← hpa]
      exact p.1.property
    have hslice : psAgreementSliceY a (Q * E) =
        psAgreementSliceY a (C * E) := by
      apply PCP.polynomial_eq_of_natDegree_le_of_eq_on_finset (d := e + v)
      · exact (psAgreementSliceY_natDegree_le a (Q * E)).trans
          ((MvPolynomial.degreeOf_mul_le 1 Q E).trans
            (Nat.add_le_add hQ₁ hE₁.le))
      · exact (psAgreementSliceY_natDegree_le a (C * E)).trans
          ((MvPolynomial.degreeOf_mul_le 1 C E).trans
            (Nat.add_le_add hC₁ hE₁.le))
      · exact hev
      · intro b hb
        rw [psAgreementSliceY_eval, psAgreementSliceY_eval]
        exact hQCE ⟨⟨a, hpaA⟩, ⟨b, hb⟩⟩
    have hQCne : psAgreementSliceY a Q ≠ psAgreementSliceY a C := by
      intro hQC
      have heval := congrArg (fun z : Polynomial F => z.eval (p.2 : F)) hQC
      rw [psAgreementSliceY_eval, psAgreementSliceY_eval] at heval
      have hpdata := hTmem p hp
      apply hpdata.2
      calc
        psBivariateEval A B R p = psBivariateEval A B C p := hpdata.1
        _ = psBivariateEval A B Q p := by
          simp only [psBivariateEval_apply]
          rw [hpa]
          exact heval.symm
    have hprod : psAgreementSliceY a Q * psAgreementSliceY a E =
        psAgreementSliceY a C * psAgreementSliceY a E := by
      simpa [psAgreementSliceY_mul] using hslice
    by_contra hEnzero
    have hzero : (psAgreementSliceY a Q - psAgreementSliceY a C) *
        psAgreementSliceY a E = 0 := by
      calc
        (psAgreementSliceY a Q - psAgreementSliceY a C) *
            psAgreementSliceY a E =
            psAgreementSliceY a Q * psAgreementSliceY a E -
              psAgreementSliceY a C * psAgreementSliceY a E := by ring
        _ = 0 := sub_eq_zero.mpr hprod
    rcases mul_eq_zero.mp hzero with hdiff | hEzero
    · exact hQCne (sub_eq_zero.mp hdiff)
    · exact hEnzero hEzero
  have hBproj_zero : ∀ b : F, b ∈ Bproj → psAgreementSliceX b E = 0 := by
    intro b hb
    obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp (show b ∈ T.image
      (fun p : A × B => (p.2 : F)) from hb)
    have hpbB : b ∈ B := by
      rw [← hpb]
      exact p.2.property
    have hslice : psAgreementSliceX b (Q * E) =
        psAgreementSliceX b (R * E) := by
      apply PCP.polynomial_eq_of_natDegree_le_of_eq_on_finset (d := d + u)
      · exact (psAgreementSliceX_natDegree_le b (Q * E)).trans
          ((MvPolynomial.degreeOf_mul_le 0 Q E).trans
            (Nat.add_le_add hQ₀ hE₀.le))
      · exact (psAgreementSliceX_natDegree_le b (R * E)).trans
          ((MvPolynomial.degreeOf_mul_le 0 R E).trans
            (Nat.add_le_add hR₀ hE₀.le))
      · exact hdu
      · intro a ha
        rw [psAgreementSliceX_eval, psAgreementSliceX_eval]
        exact hQRE ⟨⟨a, ha⟩, ⟨b, hpbB⟩⟩
    have hQRne : psAgreementSliceX b Q ≠ psAgreementSliceX b R := by
      intro hQR
      have heval := congrArg (fun z : Polynomial F => z.eval (p.1 : F)) hQR
      rw [psAgreementSliceX_eval, psAgreementSliceX_eval] at heval
      have hpdata := hTmem p hp
      apply hpdata.2
      calc
        psBivariateEval A B R p = psBivariateEval A B C p := hpdata.1
        _ = psBivariateEval A B Q p := by
          have heval' : psBivariateEval A B Q p =
              psBivariateEval A B R p := by
            simpa only [psBivariateEval_apply, hpb] using heval
          exact hpdata.1.symm.trans heval'.symm
    have hprod : psAgreementSliceX b Q * psAgreementSliceX b E =
        psAgreementSliceX b R * psAgreementSliceX b E := by
      simpa [psAgreementSliceX_mul] using hslice
    by_contra hEnzero
    have hzero : (psAgreementSliceX b Q - psAgreementSliceX b R) *
        psAgreementSliceX b E = 0 := by
      calc
        (psAgreementSliceX b Q - psAgreementSliceX b R) *
            psAgreementSliceX b E =
            psAgreementSliceX b Q * psAgreementSliceX b E -
              psAgreementSliceX b R * psAgreementSliceX b E := by ring
        _ = 0 := sub_eq_zero.mpr hprod
    rcases mul_eq_zero.mp hzero with hdiff | hEzero
    · exact hQRne (sub_eq_zero.mp hdiff)
    · exact hEnzero hEzero
  have hAproj_card : Aproj.card ≤ u := by
    dsimp [Aproj]
    exact ps_sliceY_zero_card_le_degree _ E hE hAproj_zero |>.trans_eq hE₀
  have hBproj_card : Bproj.card ≤ v := by
    dsimp [Bproj]
    exact ps_sliceX_zero_card_le_degree _ E hE hBproj_zero |>.trans_eq hE₁
  let pairMap : (A × B) → F × F := fun p => (p.1, p.2)
  have hpair_inj : Set.InjOn pairMap (T : Set (A × B)) := by
    intro p hp q hq heq
    have hfirst := congrArg Prod.fst heq
    have hsecond := congrArg Prod.snd heq
    apply Prod.ext
    · exact Subtype.ext hfirst
    · exact Subtype.ext hsecond
  have hpair_subset : T.image pairMap ⊆ Aproj.product Bproj := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    · exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hTprod : T.card ≤ Aproj.card * Bproj.card := by
    calc
      T.card = (T.image pairMap).card :=
        (Finset.card_image_iff.mpr hpair_inj).symm
      _ ≤ (Aproj.product Bproj).card := Finset.card_le_card hpair_subset
      _ = Aproj.card * Bproj.card := Finset.card_product _ _
  have hTuv : T.card ≤ u * v := by
    exact hTprod.trans (Nat.mul_le_mul hAproj_card hBproj_card)
  exact hTuv

omit [Field F] [Fintype F] [DecidableEq F] in
theorem ps_floor_degree_bounds
    (A B : Finset F) (hA : A.Nonempty) (hB : B.Nonempty)
    (d e : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (hthreshold :
      2 * ((d : ℝ) / (A.card : ℝ) + (e : ℝ) / (B.card : ℝ) + γ) < 1) :
    d + Nat.floor (γ * (A.card : ℝ)) < A.card ∧
      e + Nat.floor (γ * (B.card : ℝ)) < B.card := by
  have hAd : 0 < A.card := Finset.card_pos.mpr hA
  have hBd : 0 < B.card := Finset.card_pos.mpr hB
  have hAreal : (0 : ℝ) < A.card := by exact_mod_cast hAd
  have hBreal : (0 : ℝ) < B.card := by exact_mod_cast hBd
  have hsum_lt : (d : ℝ) / (A.card : ℝ) + γ < 1 / 2 := by
    have hnonneg : 0 ≤ (e : ℝ) / (B.card : ℝ) := by positivity
    nlinarith [hthreshold]
  have hu : (Nat.floor (γ * (A.card : ℝ)) : ℝ) ≤
      γ * (A.card : ℝ) := by
    exact Nat.floor_le (by positivity)
  have hv : (Nat.floor (γ * (B.card : ℝ)) : ℝ) ≤
      γ * (B.card : ℝ) := by
    exact Nat.floor_le (by positivity)
  have hu_div : (Nat.floor (γ * (A.card : ℝ)) : ℝ) /
      (A.card : ℝ) ≤ γ := by
    apply (div_le_iff₀ hAreal).2
    exact hu
  have hv_div : (Nat.floor (γ * (B.card : ℝ)) : ℝ) /
      (B.card : ℝ) ≤ γ := by
    apply (div_le_iff₀ hBreal).2
    exact hv
  have hdu_half : (d : ℝ) / (A.card : ℝ) +
      (Nat.floor (γ * (A.card : ℝ)) : ℝ) / (A.card : ℝ) < 1 / 2 :=
    lt_of_le_of_lt (add_le_add_right hu_div _) hsum_lt
  have hev_half : (e : ℝ) / (B.card : ℝ) +
      (Nat.floor (γ * (B.card : ℝ)) : ℝ) / (B.card : ℝ) < 1 / 2 := by
    have hsum_lt' : (e : ℝ) / (B.card : ℝ) + γ < 1 / 2 := by
      have hnonneg : 0 ≤ (d : ℝ) / (A.card : ℝ) := by positivity
      nlinarith [hthreshold]
    exact lt_of_le_of_lt (add_le_add_right hv_div _) hsum_lt'
  have hdu_real : ((d + Nat.floor (γ * (A.card : ℝ)) : ℕ) : ℝ) <
      (A.card : ℝ) := by
    have hquot : ((d + Nat.floor (γ * (A.card : ℝ)) : ℕ) : ℝ) /
        (A.card : ℝ) < 1 := by
      rw [Nat.cast_add]
      calc
        ((d : ℝ) + (Nat.floor (γ * (A.card : ℝ)) : ℝ)) /
            (A.card : ℝ) =
            (d : ℝ) / (A.card : ℝ) +
              (Nat.floor (γ * (A.card : ℝ)) : ℝ) /
                (A.card : ℝ) := by ring
        _ < 1 / 2 := hdu_half
        _ < 1 := by norm_num
    have hlt := (div_lt_iff₀ hAreal).mp hquot
    simpa using hlt
  have hev_real : ((e + Nat.floor (γ * (B.card : ℝ)) : ℕ) : ℝ) <
      (B.card : ℝ) := by
    have hquot : ((e + Nat.floor (γ * (B.card : ℝ)) : ℕ) : ℝ) /
        (B.card : ℝ) < 1 := by
      rw [Nat.cast_add]
      calc
        ((e : ℝ) + (Nat.floor (γ * (B.card : ℝ)) : ℝ)) /
            (B.card : ℝ) =
            (e : ℝ) / (B.card : ℝ) +
              (Nat.floor (γ * (B.card : ℝ)) : ℝ) /
                (B.card : ℝ) := by ring
        _ < 1 / 2 := hev_half
        _ < 1 := by norm_num
    have hlt := (div_lt_iff₀ hBreal).mp hquot
    simpa using hlt
  exact ⟨by exact_mod_cast hdu_real, by exact_mod_cast hev_real⟩

/-- The finite-field form of Polishchuk--Spielman Theorem 6.15.

`R` has first-variable degree at most `d` and `C` has second-variable degree at most `e`.  When
they disagree on less than a `γ²` fraction of `A × B` and
`2 (d/|A| + e/|B| + γ) < 1`, there is a polynomial `Q` of bidegree at most `(d, e)` such that
the points where `Q` disagrees with `R` or with `C` form less than a `2γ²` fraction.

The proof follows the resultant argument of Polishchuk--Spielman. -/
theorem polishchukSpielman_bivariateTheorem
    (A B : Finset F) (hA : A.Nonempty) (hB : B.Nonempty)
    (d e : ℕ) (γ : ℝ)
    (R C : MvPolynomial (Fin 2) F)
    (hR₀ : MvPolynomial.degreeOf 0 R ≤ d)
    (hC₁ : MvPolynomial.degreeOf 1 C ≤ e)
    (hγ : 0 < γ)
    (hdis : Probability.eventProb (fun p : A × B =>
      psBivariateEval A B R p ≠ psBivariateEval A B C p) < γ ^ 2)
    (hthreshold :
      2 * ((d : ℝ) / (A.card : ℝ) + (e : ℝ) / (B.card : ℝ) + γ) < 1) :
    ∃ Q : MvPolynomial (Fin 2) F,
      MvPolynomial.degreeOf 0 Q ≤ d ∧
      MvPolynomial.degreeOf 1 Q ≤ e ∧
      Probability.eventProb (fun p : A × B =>
        psBivariateEval A B R p ≠ psBivariateEval A B Q p ∨
          psBivariateEval A B C p ≠ psBivariateEval A B Q p) < 2 * γ ^ 2 := by
  let u := Nat.floor (γ * (A.card : ℝ))
  let v := Nat.floor (γ * (B.card : ℝ))
  obtain ⟨E, hE, hE₀eq, hE₁eq, hEvanish⟩ :=
    ps_exists_bivariate_mismatch_locator_exact A B hA hB γ R C hγ hdis
  have hE₀' : MvPolynomial.degreeOf 0 E ≤ u := by
    simpa [u] using hE₀eq.le
  have hE₁' : MvPolynomial.degreeOf 1 E ≤ v := by
    simpa [v] using hE₁eq.le
  have hdegree := ps_floor_degree_bounds A B hA hB d e γ hγ hthreshold
  obtain ⟨P, hP₀, hP₁, hPRE, hPCE⟩ :=
    ps_exists_common_product A B d e u v hdegree.1 R C E
      hR₀ hC₁ hE₀' hE₁' hEvanish
  obtain ⟨hrow, hcol⟩ := ps_common_product_locator_divisibility
    A B d e u v hdegree.1 hdegree.2 P R C E hR₀ hC₁ hE₀' hE₁'
      hP₀ hP₁ hPRE hPCE
  have hAd : 0 < A.card := Finset.card_pos.mpr hA
  have hBd : 0 < B.card := Finset.card_pos.mpr hB
  have hAreal : (0 : ℝ) < A.card := by exact_mod_cast hAd
  have hBreal : (0 : ℝ) < B.card := by exact_mod_cast hBd
  have hu : (u : ℝ) ≤ γ * (A.card : ℝ) := by
    dsimp [u]
    exact Nat.floor_le (by positivity)
  have hv : (v : ℝ) ≤ γ * (B.card : ℝ) := by
    dsimp [v]
    exact Nat.floor_le (by positivity)
  have hu_div : (u : ℝ) / (A.card : ℝ) ≤ γ := by
    apply (div_le_iff₀ hAreal).2
    exact hu
  have hv_div : (v : ℝ) / (B.card : ℝ) ≤ γ := by
    apply (div_le_iff₀ hBreal).2
    exact hv
  have hglobal : (d : ℝ) / (A.card : ℝ) + (e : ℝ) / (B.card : ℝ) +
      (u : ℝ) / (A.card : ℝ) + (v : ℝ) / (B.card : ℝ) < 1 := by
    have hde_nonneg : 0 ≤ (d : ℝ) / (A.card : ℝ) +
        (e : ℝ) / (B.card : ℝ) := by positivity
    calc
      (d : ℝ) / (A.card : ℝ) + (e : ℝ) / (B.card : ℝ) +
          (u : ℝ) / (A.card : ℝ) + (v : ℝ) / (B.card : ℝ) ≤
          (d : ℝ) / (A.card : ℝ) + (e : ℝ) / (B.card : ℝ) + γ + γ := by
            linarith [hu_div, hv_div]
      _ < 1 := by linarith [hthreshold, hde_nonneg]
  have hEP := ps_global_resultant_divisibility A B hA hB d e u v P E
    hE hP₀ hP₁ hE₀eq hE₁eq hrow hcol hglobal
  obtain ⟨Q, hPQ, hQ₀, hQ₁⟩ := ps_quotient_degree_bounds d e u v P E hE
    hE₀eq hE₁eq hP₀ hP₁ hEP
  have hQCE : ∀ p : A × B,
      MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (Q * E) =
        MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (C * E) := by
    intro p
    calc
      MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (Q * E) =
          MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (E * Q) := by
        rw [mul_comm]
      _ = MvPolynomial.eval ![(p.1 : F), (p.2 : F)] P := by rw [← hPQ]
      _ = MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (C * E) := hPCE p
  have hQRE : ∀ p : A × B,
      MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (Q * E) =
        MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (R * E) := by
    intro p
    calc
      MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (Q * E) =
          MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (E * Q) := by
        rw [mul_comm]
      _ = MvPolynomial.eval ![(p.1 : F), (p.2 : F)] P := by rw [← hPQ]
      _ = MvPolynomial.eval ![(p.1 : F), (p.2 : F)] (R * E) := hPRE p
  have hTcard := ps_exceptional_agreement_card_le A B d e u v R C E Q
    hE hE₀eq hE₁eq hR₀ hC₁ hQ₀ hQ₁ hdegree.1 hdegree.2 hQCE hQRE
  let T := psBivariateExceptionalSet A B R C Q
  have hTprob : Probability.eventProb (fun p : A × B => p ∈ T) ≤ γ ^ 2 := by
    rw [Probability.eventProb_eq_filter_card_div]
    rw [Finset.filter_congr_decidable (Finset.univ : Finset (A × B))
      (fun p : A × B => p ∈ T) (Classical.decPred _)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter,
      Fintype.card_coe, Fintype.card_prod, Nat.cast_mul]
    have hden : 0 < (A.card : ℝ) * (B.card : ℝ) := by positivity
    have hTreal : (T.card : ℝ) ≤
        γ ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) := by
      have hucast : (u : ℝ) ≤ γ * (A.card : ℝ) := hu
      have hvcas : (v : ℝ) ≤ γ * (B.card : ℝ) := hv
      have hprod : (u : ℝ) * (v : ℝ) ≤
          (γ * (A.card : ℝ)) * (γ * (B.card : ℝ)) := by
        exact mul_le_mul hucast hvcas (by positivity) (by positivity)
      have hcardreal : (T.card : ℝ) ≤ (u : ℝ) * (v : ℝ) := by
        exact_mod_cast hTcard
      calc
        (T.card : ℝ) ≤ (u : ℝ) * (v : ℝ) := hcardreal
        _ ≤ (γ * (A.card : ℝ)) * (γ * (B.card : ℝ)) := hprod
        _ = γ ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) := by ring
    apply (div_le_iff₀ hden).2
    exact hTreal
  have hUcover : ∀ p : A × B,
      (psBivariateEval A B R p ≠ psBivariateEval A B Q p ∨
        psBivariateEval A B C p ≠ psBivariateEval A B Q p) →
        psBivariateEval A B R p ≠ psBivariateEval A B C p ∨
          p ∈ T ∨ False := by
    intro p hp
    by_cases hRC : psBivariateEval A B R p = psBivariateEval A B C p
    · right
      left
      have hRQ : psBivariateEval A B R p ≠ psBivariateEval A B Q p := by
        rcases hp with hpR | hpC
        · exact hpR
        · intro hRQ
          apply hpC
          rw [← hRC]
          exact hRQ
      simp only [T, psBivariateExceptionalSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨hRC, hRQ⟩
    · exact Or.inl hRC
  have hUle := Probability.eventProb_union3_le (Ω := A × B)
    (Bad := fun p : A × B =>
      psBivariateEval A B R p ≠ psBivariateEval A B Q p ∨
        psBivariateEval A B C p ≠ psBivariateEval A B Q p)
    (A := fun p : A × B =>
      psBivariateEval A B R p ≠ psBivariateEval A B C p)
    (B := fun p : A × B => p ∈ T) (C := fun _ : A × B => False) hUcover
  have hUevent : Probability.eventProb (fun p : A × B =>
      psBivariateEval A B R p ≠ psBivariateEval A B Q p ∨
        psBivariateEval A B C p ≠ psBivariateEval A B Q p) < 2 * γ ^ 2 := by
    calc
      Probability.eventProb (fun p : A × B =>
          psBivariateEval A B R p ≠ psBivariateEval A B Q p ∨
            psBivariateEval A B C p ≠ psBivariateEval A B Q p) ≤
          Probability.eventProb (fun p : A × B =>
            psBivariateEval A B R p ≠ psBivariateEval A B C p) +
            Probability.eventProb (fun p : A × B => p ∈ T) +
            Probability.eventProb (fun _ : A × B => False) := hUle
      _ < γ ^ 2 + γ ^ 2 + 0 := by
        have hfalse : Probability.eventProb (fun _ : A × B => False) = 0 :=
          Probability.eventProb_false
        rw [hfalse]
        nlinarith [hdis, hTprob]
      _ = 2 * γ ^ 2 := by ring
  exact ⟨Q, hQ₀, hQ₁, hUevent⟩

/-- The distance consequence of Theorem 6.15 used in Lemma 6.13: under the hypotheses of
`polishchukSpielman_bivariateTheorem`, the distance of `f` from bidegree-`(d, e)` polynomials is at
most `δ(f, R) + 2γ²`.  The term `δ(f, R)` is left as is so that the proof of Lemma 6.13 can take
`R` to be the closest first-degree word. -/
theorem psBivariateDistance_le_of_psTheorem
    (A B : Finset F) (hA : A.Nonempty) (hB : B.Nonempty)
    (d e : ℕ) (γ : ℝ) (f : Word (A × B) F)
    (R C : MvPolynomial (Fin 2) F)
    (hR₀ : MvPolynomial.degreeOf 0 R ≤ d)
    (hC₁ : MvPolynomial.degreeOf 1 C ≤ e)
    (hγ : 0 < γ)
    (hdis : Probability.eventProb (fun p : A × B =>
      psBivariateEval A B R p ≠ psBivariateEval A B C p) < γ ^ 2)
    (hthreshold :
      2 * ((d : ℝ) / (A.card : ℝ) + (e : ℝ) / (B.card : ℝ) + γ) < 1) :
    psBivariateDistance A B d e f ≤
      relativeDistance f (psBivariateEval A B R) + 2 * γ ^ 2 := by
  obtain ⟨Q, hQ₀, hQ₁, hQevent⟩ :=
    polishchukSpielman_bivariateTheorem A B hA hB d e γ R C
      hR₀ hC₁ hγ hdis hthreshold
  have hQmem : psBivariateEval A B Q ∈ psBivariateCode A B d e :=
    ⟨Q, hQ₀, hQ₁, rfl⟩
  have hdistQ : psBivariateDistance A B d e f ≤
      relativeDistance f (psBivariateEval A B Q) :=
    distanceFromCode_le (C := psBivariateCode A B d e) (x := f) hQmem
  have hRQ : relativeDistance (psBivariateEval A B R)
      (psBivariateEval A B Q) ≤
      Probability.eventProb (fun p : A × B =>
        psBivariateEval A B R p ≠ psBivariateEval A B Q p ∨
          psBivariateEval A B C p ≠ psBivariateEval A B Q p) := by
    calc
      relativeDistance (psBivariateEval A B R) (psBivariateEval A B Q) =
          Probability.eventProb (fun p : A × B =>
            psBivariateEval A B R p ≠ psBivariateEval A B Q p) :=
        (eventProb_mismatch_eq_relativeDistance _ _).symm
      _ ≤ Probability.eventProb (fun p : A × B =>
          psBivariateEval A B R p ≠ psBivariateEval A B Q p ∨
            psBivariateEval A B C p ≠ psBivariateEval A B Q p) :=
        Probability.eventProb_mono (fun p hp => Or.inl hp)
  have htriangle := relativeDistance_triangle f
    (psBivariateEval A B R) (psBivariateEval A B Q)
  have hrel : relativeDistance f (psBivariateEval A B Q) ≤
      relativeDistance f (psBivariateEval A B R) + 2 * γ ^ 2 := by
    linarith [hRQ, hQevent]
  exact hdistQ.trans hrel

/-- The positive-distance case of Lemma 6.13.  The small-error case uses
`γ² = 2(δ_(d₁,*) + δ_(*,d₂))`, so the strict hypothesis in Theorem 6.15 is
available without changing the paper's final constant. -/
theorem psBivariateDistance_le_128_mul_of_pos
    (A B : Finset F) (hA : A.Nonempty) (hB : B.Nonempty)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ A.card / 4) (hd₂ : d₂ ≤ B.card / 8)
    (f : Word (A × B) F)
    (hpos : 0 < psFirstDegreeDistance A B d₁ f +
      psSecondDegreeDistance A B d₂ f) :
    psBivariateDistance A B d₁ d₂ f ≤
      128 * (psFirstDegreeDistance A B d₁ f +
        psSecondDegreeDistance A B d₂ f) := by
  let δ₁ := psFirstDegreeDistance A B d₁ f
  let δ₂ := psSecondDegreeDistance A B d₂ f
  have hδ₁ : 0 ≤ δ₁ := by
    dsimp [δ₁, psFirstDegreeDistance]
    exact distanceFromCode_nonneg _ _
  have hδ₂ : 0 ≤ δ₂ := by
    dsimp [δ₂, psSecondDegreeDistance]
    exact distanceFromCode_nonneg _ _
  have hsum_pos : 0 < δ₁ + δ₂ := by simpa [δ₁, δ₂] using hpos
  by_cases hlarge : 1 / 128 ≤ δ₁ + δ₂
  · have hleone := psBivariateDistance_le_one A B hA hB d₁ d₂ f
    dsimp [δ₁, δ₂] at hlarge ⊢
    nlinarith
  · have hsmall : δ₁ + δ₂ < 1 / 128 := lt_of_not_ge hlarge
    obtain ⟨rword, hrmem, hrmin⟩ := ps_exists_closest_word
      (psFirstDegreeCode_nonempty A B d₁) f
    obtain ⟨cword, hcmem, hcmin⟩ := ps_exists_closest_word
      (psSecondDegreeCode_nonempty A B d₂) f
    rcases hrmem with ⟨R, hR₀, hR₁, hRword⟩
    rcases hcmem with ⟨C, hC₀, hC₁, hCword⟩
    have hRdist : relativeDistance f rword = δ₁ := by
      simpa [δ₁, psFirstDegreeDistance] using hrmin.symm
    have hCdist : relativeDistance f cword = δ₂ := by
      simpa [δ₂, psSecondDegreeDistance] using hcmin.symm
    have hRC : relativeDistance rword cword ≤ δ₁ + δ₂ := by
      have htriangle := relativeDistance_triangle rword f cword
      have hsym₁ := ps_relativeDistance_symm rword f
      have hsym₂ := ps_relativeDistance_symm cword f
      linarith only [htriangle, hsym₁, hsym₂, hRdist, hCdist]
    let γ : ℝ := Real.sqrt (2 * (δ₁ + δ₂))
    have hγsq : γ ^ 2 = 2 * (δ₁ + δ₂) := by
      exact Real.sq_sqrt (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hsum_pos.le)
    have hγnonneg : 0 ≤ γ := Real.sqrt_nonneg _
    have hγpos : 0 < γ := by
      exact Real.sqrt_pos.2 (mul_pos (by norm_num : 0 < (2 : ℝ)) hsum_pos)
    have hγlt : γ < 1 / 8 := by
      by_contra! h
      have hsquare := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 8 : ℝ)) h 2
      norm_num at hsquare
      linarith only [hsquare, hγsq, hsmall]
    have hAd : 0 < A.card := Finset.card_pos.mpr hA
    have hBd : 0 < B.card := Finset.card_pos.mpr hB
    have hratio₁ : (d₁ : ℝ) / (A.card : ℝ) ≤ 1 / 4 := by
      have hnat : 4 * d₁ ≤ A.card := by omega
      apply (div_le_iff₀ (Nat.cast_pos.mpr hAd : (0 : ℝ) < A.card)).2
      have hcast : (4 * (d₁ : ℝ)) ≤ (A.card : ℝ) := by exact_mod_cast hnat
      linarith only [hcast]
    have hratio₂ : (d₂ : ℝ) / (B.card : ℝ) ≤ 1 / 8 := by
      have hnat : 8 * d₂ ≤ B.card := by omega
      apply (div_le_iff₀ (Nat.cast_pos.mpr hBd : (0 : ℝ) < B.card)).2
      have hcast : (8 * (d₂ : ℝ)) ≤ (B.card : ℝ) := by exact_mod_cast hnat
      linarith only [hcast]
    have hthreshold :
        2 * ((d₁ : ℝ) / (A.card : ℝ) +
          (d₂ : ℝ) / (B.card : ℝ) + γ) < 1 := by
      linarith only [hratio₁, hratio₂, hγlt]
    have hdis : Probability.eventProb (fun p : A × B =>
        psBivariateEval A B R p ≠ psBivariateEval A B C p) < γ ^ 2 := by
      calc
        Probability.eventProb (fun p : A × B =>
            psBivariateEval A B R p ≠ psBivariateEval A B C p) =
            relativeDistance rword cword := by
          rw [← hRword, ← hCword, eventProb_mismatch_eq_relativeDistance]
        _ ≤ δ₁ + δ₂ := hRC
        _ < γ ^ 2 := by rw [hγsq]; linarith only [hsum_pos]
    have hbound := psBivariateDistance_le_of_psTheorem A B hA hB d₁ d₂ γ f
      R C hR₀ hC₁ hγpos hdis hthreshold
    have hRdist' : relativeDistance f (psBivariateEval A B R) = δ₁ := by
      rw [← hRword]
      exact hRdist
    change psBivariateDistance A B d₁ d₂ f ≤ 128 * (δ₁ + δ₂)
    rw [hRdist', hγsq] at hbound
    linarith only [hδ₁, hδ₂, hbound]

/-- Lemma 6.13: for `d₁ ≤ |A|/4` and `d₂ ≤ |B|/8`, the distance of `f` from bidegree-`(d₁, d₂)`
polynomials is at most `128 (δ_(d₁,*)(f) + δ_(*,d₂)(f))`.  The zero-distance case is handled
by the finite minimum and an epsilon argument, outside the
Polishchuk--Spielman theorem. -/
theorem psBivariateDistance_le_128_mul
    (A B : Finset F) (hA : A.Nonempty) (hB : B.Nonempty)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ A.card / 4) (hd₂ : d₂ ≤ B.card / 8)
    (f : Word (A × B) F) :
    psBivariateDistance A B d₁ d₂ f ≤
      128 * (psFirstDegreeDistance A B d₁ f +
        psSecondDegreeDistance A B d₂ f) := by
  let δ₁ := psFirstDegreeDistance A B d₁ f
  let δ₂ := psSecondDegreeDistance A B d₂ f
  have hδ₁ : 0 ≤ δ₁ := by
    dsimp [δ₁, psFirstDegreeDistance]
    exact distanceFromCode_nonneg _ _
  have hδ₂ : 0 ≤ δ₂ := by
    dsimp [δ₂, psSecondDegreeDistance]
    exact distanceFromCode_nonneg _ _
  by_cases hpos : 0 < δ₁ + δ₂
  · exact psBivariateDistance_le_128_mul_of_pos A B hA hB d₁ d₂ hd₁ hd₂ f
      (by simpa [δ₁, δ₂] using hpos)
  · have hzero : δ₁ + δ₂ = 0 := le_antisymm (le_of_not_gt hpos) (add_nonneg hδ₁ hδ₂)
    have hδ₁zero : δ₁ = 0 := by linarith only [hzero, hδ₁, hδ₂]
    have hδ₂zero : δ₂ = 0 := by linarith only [hzero, hδ₁, hδ₂]
    obtain ⟨rword, hrmem, hrmin⟩ := ps_exists_closest_word
      (psFirstDegreeCode_nonempty A B d₁) f
    obtain ⟨cword, hcmem, hcmin⟩ := ps_exists_closest_word
      (psSecondDegreeCode_nonempty A B d₂) f
    rcases hrmem with ⟨R, hR₀, hR₁, hRword⟩
    rcases hcmem with ⟨C, hC₀, hC₁, hCword⟩
    have hRdist : relativeDistance f rword = 0 := by
      calc
        relativeDistance f rword = δ₁ := by
          simpa [δ₁, psFirstDegreeDistance] using hrmin.symm
        _ = 0 := hδ₁zero
    have hCdist : relativeDistance f cword = 0 := by
      calc
        relativeDistance f cword = δ₂ := by
          simpa [δ₂, psSecondDegreeDistance] using hcmin.symm
        _ = 0 := hδ₂zero
    have hRC : relativeDistance rword cword = 0 := by
      have htriangle := relativeDistance_triangle rword f cword
      have hrf : relativeDistance rword f = 0 := by
        rw [ps_relativeDistance_symm]
        exact hRdist
      have hfc : relativeDistance f cword = 0 := hCdist
      have hle : relativeDistance rword cword ≤ 0 := by
        calc
          relativeDistance rword cword ≤
              relativeDistance rword f + relativeDistance f cword := htriangle
          _ = 0 := by rw [hrf, hfc]; norm_num
      exact le_antisymm hle (relativeDistance_nonneg _ _)
    have hdiszero : Probability.eventProb (fun p : A × B =>
        psBivariateEval A B R p ≠ psBivariateEval A B C p) = 0 := by
      calc
        Probability.eventProb (fun p : A × B =>
            psBivariateEval A B R p ≠ psBivariateEval A B C p) =
            relativeDistance rword cword := by
          rw [← hRword, ← hCword, eventProb_mismatch_eq_relativeDistance]
        _ = 0 := hRC
    have hAd : 0 < A.card := Finset.card_pos.mpr hA
    have hBd : 0 < B.card := Finset.card_pos.mpr hB
    have hratio₁ : (d₁ : ℝ) / (A.card : ℝ) ≤ 1 / 4 := by
      have hnat : 4 * d₁ ≤ A.card := by omega
      apply (div_le_iff₀ (Nat.cast_pos.mpr hAd : (0 : ℝ) < A.card)).2
      have hcast : (4 * (d₁ : ℝ)) ≤ (A.card : ℝ) := by exact_mod_cast hnat
      linarith only [hcast]
    have hratio₂ : (d₂ : ℝ) / (B.card : ℝ) ≤ 1 / 8 := by
      have hnat : 8 * d₂ ≤ B.card := by omega
      apply (div_le_iff₀ (Nat.cast_pos.mpr hBd : (0 : ℝ) < B.card)).2
      have hcast : (8 * (d₂ : ℝ)) ≤ (B.card : ℝ) := by exact_mod_cast hnat
      linarith only [hcast]
    have hleft_zero : psBivariateDistance A B d₁ d₂ f ≤ 0 := by
      apply le_of_forall_pos_le_add
      intro ε hε
      by_cases hεsmall : ε ≤ 1 / 128
      · let γ : ℝ := Real.sqrt (ε / 4)
        have hεdiv_pos : 0 < ε / 4 := div_pos hε (by norm_num)
        have hγsq : γ ^ 2 = ε / 4 := by
          dsimp [γ]
          rw [Real.sq_sqrt hεdiv_pos.le]
        have hγpos : 0 < γ := by
          dsimp [γ]
          exact Real.sqrt_pos.2 hεdiv_pos
        have hγlt : γ < 1 / 16 := by
          have hγnonneg : 0 ≤ γ := Real.sqrt_nonneg _
          have hγsq_le : γ ^ 2 ≤ (1 / 512 : ℝ) := by
            rw [hγsq]
            linarith only [hεsmall]
          nlinarith only [hγnonneg, hγsq_le]
        have hthreshold :
            2 * ((d₁ : ℝ) / (A.card : ℝ) +
              (d₂ : ℝ) / (B.card : ℝ) + γ) < 1 := by
          nlinarith only [hratio₁, hratio₂, hγlt]
        have hdis : Probability.eventProb (fun p : A × B =>
            psBivariateEval A B R p ≠ psBivariateEval A B C p) < γ ^ 2 := by
          rw [hdiszero]
          nlinarith only [hγsq, hεdiv_pos]
        have hbound := psBivariateDistance_le_of_psTheorem A B hA hB d₁ d₂ γ f
          R C hR₀ hC₁ hγpos hdis hthreshold
        have hRdist' : relativeDistance f (psBivariateEval A B R) = 0 := by
          rw [← hRword]
          exact hRdist
        rw [hRdist', hγsq] at hbound
        calc
          psBivariateDistance A B d₁ d₂ f ≤ 0 + 2 * (ε / 4) := hbound
          _ ≤ 0 + ε := by linarith only [hε]
      · have hεlarge : 1 / 128 < ε := lt_of_not_ge hεsmall
        let γ : ℝ := 1 / 32
        have hγpos : 0 < γ := by norm_num [γ]
        have hγsq : γ ^ 2 = 1 / 1024 := by norm_num [γ]
        have hthreshold :
            2 * ((d₁ : ℝ) / (A.card : ℝ) +
              (d₂ : ℝ) / (B.card : ℝ) + γ) < 1 := by
          norm_num [γ]
          nlinarith only [hratio₁, hratio₂]
        have hdis : Probability.eventProb (fun p : A × B =>
            psBivariateEval A B R p ≠ psBivariateEval A B C p) < γ ^ 2 := by
          rw [hdiszero]
          norm_num [hγsq]
        have hbound := psBivariateDistance_le_of_psTheorem A B hA hB d₁ d₂ γ f
          R C hR₀ hC₁ hγpos hdis hthreshold
        have hRdist' : relativeDistance f (psBivariateEval A B R) = 0 := by
          rw [← hRword]
          exact hRdist
        rw [hRdist', hγsq] at hbound
        calc
          psBivariateDistance A B d₁ d₂ f ≤ 0 + 2 * (1 / 1024) := hbound
          _ ≤ 0 + (1 / 128) := by norm_num
          _ ≤ 0 + ε := by linarith
    have hleft_nonneg : 0 ≤ psBivariateDistance A B d₁ d₂ f := by
      dsimp [psBivariateDistance]
      exact distanceFromCode_nonneg _ _
    have hleft_eq : psBivariateDistance A B d₁ d₂ f = 0 :=
      le_antisymm hleft_zero hleft_nonneg
    change psBivariateDistance A B d₁ d₂ f ≤ 128 * (δ₁ + δ₂)
    rw [hleft_eq, hzero]
    norm_num

end

end
end PCP.BenSassonSudan
