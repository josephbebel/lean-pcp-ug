import PCP.RobustLTC.Basic
import Probability.Events.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Simple PCPs: finite-alphabet PCPPs and Reed--Solomon codes

This file formalizes the foundations of Ben-Sasson--Sudan,
*Simple PCPs with Poly-log Rate and Query Complexity*: relative distance, probabilistically
checkable proofs of proximity (PCPPs, Definition 1), Reed--Solomon codes and the vanishing
Reed--Solomon codes of Section 3.

The paper's PCPP is alphabet-polymorphic: the oracle and proof symbols are
elements of a finite alphabet `Σ`, not necessarily binary strings.  It is
therefore kept separate from `PCP.BGHSV04.PCPPVerifier`, whose API is
specialized to `Fin (2 ^ answerBits)` answers.

The Reed--Solomon code is represented over the finite subtype of a `Finset` of
field coordinates.  This retains the paper's evaluation-table semantics while
giving Lean a canonical finite index type.  The degree predicate uses the
polynomial's `WithBot ℕ` degree, so the zero polynomial is included even when
the degree bound is zero, exactly as the coefficient-sum definition requires.
-/

namespace PCP.BenSassonSudan
section

open scoped BigOperators

noncomputable section

/-- Words over `Alphabet` indexed by `Index`, i.e. functions `Index → Alphabet`. -/
abbrev Word (Index Alphabet : Type*) := RobustLTC.Word Index Alphabet

variable {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
  [DecidableEq Index] [DecidableEq Alphabet]

/-- Normalized Hamming distance on finite words, matching §2 of the paper. -/
def relativeDistance (x y : Word Index Alphabet) : ℝ :=
  PCP.RobustLTC.relativeDistance x y

omit [Fintype Alphabet] [DecidableEq Index] in
@[simp]
theorem relativeDistance_self (x : Word Index Alphabet) :
    relativeDistance x x = 0 := by
  simp [relativeDistance, PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance]

omit [Fintype Alphabet] [DecidableEq Index] in
theorem relativeDistance_nonneg (x y : Word Index Alphabet) :
    0 ≤ relativeDistance x y := by
  exact PCP.RobustLTC.relativeDistance_nonneg x y

/-- Distance from a word to a finite code: the minimum relative distance to a codeword.  The
empty-code convention is the paper's value `1`, rather than the zero convention used by
`PCP.RobustLTC.distanceToCode`. -/
noncomputable def distanceFromCode (C : Set (Word Index Alphabet))
    (x : Word Index Alphabet) : ℝ := by
  classical
  exact
    let candidates :=
      (Finset.univ : Finset (Word Index Alphabet)).filter (fun c => c ∈ C)
    if h : candidates.Nonempty then
      candidates.inf' h (fun c => relativeDistance x c)
    else 1

theorem distanceFromCode_le {C : Set (Word Index Alphabet)}
    {x c : Word Index Alphabet} (hc : c ∈ C) :
    distanceFromCode C x ≤ relativeDistance x c := by
  classical
  unfold distanceFromCode
  dsimp
  have hmem :
      c ∈ (Finset.univ : Finset (Word Index Alphabet)).filter (fun c => c ∈ C) := by
    simp [hc]
  split
  · next h => exact Finset.inf'_le _ hmem
  · next h => exact False.elim (h ⟨c, hmem⟩)

theorem distanceFromCode_nonneg (C : Set (Word Index Alphabet))
    (x : Word Index Alphabet) :
    0 ≤ distanceFromCode C x := by
  classical
  unfold distanceFromCode
  dsimp
  split
  · next h =>
      apply Finset.le_inf' h
      intro c hc
      exact relativeDistance_nonneg _ _
  · next h => norm_num

/-- The evaluation table of a univariate polynomial on a finite coordinate set. -/
def evaluationTable {F : Type*} [Field F] (S : Finset F) (P : Polynomial F) : Word S F :=
  fun s => P.eval (s : F)

@[simp]
theorem evaluationTable_apply {F : Type*} [Field F]
    (S : Finset F) (P : Polynomial F) (s : S) :
    evaluationTable S P s = P.eval (s : F) := rfl

/-- The degree condition used in the paper's coefficient sum
`∑ i < d, a_i X^i`. -/
def DegreeLessThan {F : Type*} [Semiring F] (d : ℕ) (P : Polynomial F) : Prop :=
  P.degree < (d : WithBot ℕ)

/-- The Reed--Solomon code of degree `< d`, evaluated on `S`. -/
def reedSolomonCode {F : Type*} [Field F] (S : Finset F) (d : ℕ) :
    Set (Word S F) :=
  {w | ∃ P : Polynomial F, DegreeLessThan d P ∧ w = evaluationTable S P}

theorem evaluationTable_mem_reedSolomonCode {F : Type*} [Field F]
    (S : Finset F) (d : ℕ) (P : Polynomial F) (hP : DegreeLessThan d P) :
    evaluationTable S P ∈ reedSolomonCode S d :=
  ⟨P, hP, rfl⟩

theorem mem_reedSolomonCode_iff {F : Type*} [Field F]
    (S : Finset F) (d : ℕ) (w : Word S F) :
    w ∈ reedSolomonCode S d ↔
      ∃ P : Polynomial F, DegreeLessThan d P ∧ w = evaluationTable S P :=
  Iff.rfl

theorem zero_mem_reedSolomonCode {F : Type*} [Field F]
    (S : Finset F) (d : ℕ) :
    (fun _ : S => (0 : F)) ∈ reedSolomonCode S d := by
  refine ⟨0, ?_, ?_⟩
  · change (⊥ : WithBot ℕ) < (d : WithBot ℕ)
    exact WithBot.bot_lt_coe _
  · funext s
    simp [evaluationTable]

/-- The polynomial whose roots are exactly the elements of a finite set `H`.
The set `H` is independent of the evaluation coordinates, as required by the
vanishing Reed--Solomon code in Section 3 of the paper. -/
def vanishingPolynomial {F : Type*} [Field F] (H : Finset F) : Polynomial F :=
  ∏ h ∈ H, (Polynomial.X - Polynomial.C h)

@[simp]
theorem vanishingPolynomial_monic {F : Type*} [Field F] (H : Finset F) :
    (vanishingPolynomial H).Monic := by
  rw [vanishingPolynomial]
  exact Polynomial.monic_prod_of_monic H (fun h : F => Polynomial.X - Polynomial.C h)
    (fun h _ => Polynomial.monic_X_sub_C h)

@[simp]
theorem vanishingPolynomial_natDegree {F : Type*} [Field F] (H : Finset F) :
    (vanishingPolynomial H).natDegree = H.card := by
  simp [vanishingPolynomial]

@[simp]
theorem vanishingPolynomial_empty {F : Type*} [Field F] :
    vanishingPolynomial (∅ : Finset F) = 1 := by
  simp [vanishingPolynomial]

/-- The root conditions in Lemma 7 combine into divisibility by `g_H`. -/
theorem vanishingPolynomial_dvd_of_eval_eq_zero {F : Type*} [Field F]
    (H : Finset F) (P : Polynomial F)
    (hP : ∀ h ∈ H, P.eval h = 0) :
    vanishingPolynomial H ∣ P := by
  classical
  rw [vanishingPolynomial]
  apply Finset.prod_dvd_of_coprime
  · intro a ha b hb hab
    exact
      (Polynomial.pairwise_coprime_X_sub_C (s := fun x : F => x) Function.injective_id) hab
  · intro a ha
    rw [Polynomial.dvd_iff_isRoot]
    exact hP a ha

theorem vanishingPolynomial_eval_eq_zero {F : Type*} [Field F]
    (H : Finset F) {h : F} (hh : h ∈ H) :
    (vanishingPolynomial H).eval h = 0 := by
  rw [vanishingPolynomial, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hh (by simp)

theorem exists_vanishing_factor_degreeLessThan {F : Type*} [Field F]
    (H : Finset F) (d : ℕ) (hHd : H.card < d) (P : Polynomial F)
    (hPdeg : DegreeLessThan d P) (hP : ∀ h ∈ H, P.eval h = 0) :
    ∃ Q : Polynomial F, P = vanishingPolynomial H * Q ∧
      DegreeLessThan (d - H.card) Q := by
  classical
  by_cases hPzero : P = 0
  · refine ⟨0, ?_, ?_⟩
    · simp [hPzero]
    · change (⊥ : WithBot ℕ) < ((d - H.card : ℕ) : WithBot ℕ)
      exact WithBot.bot_lt_coe _
  · obtain ⟨Q, hPQ⟩ := vanishingPolynomial_dvd_of_eval_eq_zero H P hP
    have hQzero : Q ≠ 0 := by
      intro hQ
      apply hPzero
      rw [hPQ, hQ, mul_zero]
    have hPnat : P.natDegree < d :=
      (Polynomial.natDegree_lt_iff_degree_lt hPzero).mpr hPdeg
    have hPQnat : P.natDegree = H.card + Q.natDegree := by
      rw [hPQ, (vanishingPolynomial_monic H).natDegree_mul',
        vanishingPolynomial_natDegree]
      exact (by assumption)
    have hQnat : Q.natDegree < d - H.card := by
      omega
    refine ⟨Q, hPQ, ?_⟩
    exact (Polynomial.natDegree_lt_iff_degree_lt hQzero).mp hQnat

/-- The code from Section 3: the table of a degree-`< d` polynomial vanishing
on every element of `H`.  No inclusion relation between `H` and `S` is used. -/
def vanishingReedSolomonCode {F : Type*} [Field F]
    (S H : Finset F) (d : ℕ) : Set (Word S F) :=
  {w | ∃ P : Polynomial F, DegreeLessThan d P ∧
      (∀ h ∈ H, P.eval h = 0) ∧ w = evaluationTable S P}

theorem mem_vanishingReedSolomonCode_iff {F : Type*} [Field F]
    (S H : Finset F) (d : ℕ) (w : Word S F) :
    w ∈ vanishingReedSolomonCode S H d ↔
      ∃ P : Polynomial F, DegreeLessThan d P ∧
      (∀ h ∈ H, P.eval h = 0) ∧ w = evaluationTable S P :=
  Iff.rfl

theorem mem_vanishingReedSolomonCode_iff_factorized {F : Type*} [Field F]
    (S H : Finset F) (d : ℕ) (hHd : H.card < d) (w : Word S F) :
    w ∈ vanishingReedSolomonCode S H d ↔
      ∃ Q : Polynomial F, DegreeLessThan (d - H.card) Q ∧
        w = evaluationTable S (vanishingPolynomial H * Q) := by
  constructor
  · rintro ⟨P, hPdeg, hPzero, rfl⟩
    obtain ⟨Q, hPQ, hQdeg⟩ :=
      exists_vanishing_factor_degreeLessThan H d hHd P hPdeg hPzero
    refine ⟨Q, hQdeg, ?_⟩
    rw [← hPQ]
  · rintro ⟨Q, hQdeg, rfl⟩
    refine ⟨vanishingPolynomial H * Q, ?_, ?_, rfl⟩
    · by_cases hQzero : Q = 0
      · simp [hQzero, DegreeLessThan]
      · have hQnat : Q.natDegree < d - H.card :=
          (Polynomial.natDegree_lt_iff_degree_lt hQzero).mpr hQdeg
        have hprodne : vanishingPolynomial H * Q ≠ 0 :=
          mul_ne_zero (vanishingPolynomial_monic H).ne_zero hQzero
        have hprodnat : (vanishingPolynomial H * Q).natDegree < d := by
          rw [(vanishingPolynomial_monic H).natDegree_mul' hQzero,
            vanishingPolynomial_natDegree]
          omega
        exact (Polynomial.natDegree_lt_iff_degree_lt hprodne).mp hprodnat
    · intro h hh
      rw [Polynomial.eval_mul, vanishingPolynomial_eval_eq_zero H hh, zero_mul]

/-- The fractional degree parameter appearing after Definition 2. -/
def fractionalDegree {F : Type*} [Field F] (S : Finset F) (d : ℕ) : ℝ :=
  (d : ℝ) / (S.card : ℝ)

/-- Definition 1: a finite PCPP verifier with `queryCount` queries over an arbitrary finite
alphabet, for the code `C`, with soundness function `soundness`.  On random string `R` it
reads the positions `query R` of the combined input/proof word and applies the predicate
`accept R`.  Completeness: every `x ∈ C` has a proof accepted on every random string.
Soundness: if `x` is at distance at least `δ` from `C`, every proof is rejected with
probability at least `soundness δ`. -/
structure PCPPVerifier {Index ProofIndex Alphabet : Type*}
    [Fintype Index] [DecidableEq Index] [Fintype ProofIndex]
    [Fintype Alphabet] [DecidableEq Alphabet]
    (queryCount : ℕ) (Rand : Type*) [Fintype Rand]
    (C : Set (Word Index Alphabet)) (soundness : ℝ → ℝ) where
  query : Rand → Fin queryCount → Index ⊕ ProofIndex
  accept : Rand → (Fin queryCount → Alphabet) → Prop
  completeness : ∀ x, x ∈ C → ∃ π : ProofIndex → Alphabet, ∀ R,
    accept R (fun i => Sum.elim x π (query R i))
  soundness : ∀ δ x, δ ≤ distanceFromCode C x →
    ∀ π : ProofIndex → Alphabet,
      soundness δ ≤ Probability.eventProb (fun R =>
        ¬ accept R (fun i => Sum.elim x π (query R i)))

namespace PCPPVerifier

variable {Index ProofIndex Alphabet : Type*} [Fintype Index] [DecidableEq Index]
  [Fintype ProofIndex] [Fintype Alphabet] [DecidableEq Alphabet]
  {queryCount : ℕ} {Rand : Type*} [Fintype Rand]
  {C : Set (Word Index Alphabet)} {s : ℝ → ℝ}

/-- The local answer table read by a PCPP verifier. -/
def localView (V : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
    queryCount Rand C s)
    (x : Word Index Alphabet) (π : ProofIndex → Alphabet) (R : Rand) :
    Fin queryCount → Alphabet :=
  fun i => Sum.elim x π (V.query R i)

theorem completeness_localView
    (V : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
      queryCount Rand C s)
    (x : Word Index Alphabet) (hx : x ∈ C) :
    ∃ π : ProofIndex → Alphabet, ∀ R, V.accept R (V.localView x π R) := by
  rcases V.completeness x hx with ⟨π, hπ⟩
  refine ⟨π, ?_⟩
  intro R
  exact hπ R

theorem soundness_rejectionProb
    (V : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
      queryCount Rand C s)
    {δ : ℝ} {x : Word Index Alphabet} (hx : δ ≤ distanceFromCode C x)
    (π : ProofIndex → Alphabet) :
    s δ ≤ Probability.eventProb (fun R => ¬ V.accept R (V.localView x π R)) := by
  change s δ ≤ Probability.eventProb (fun R =>
    ¬ V.accept R (fun i => Sum.elim x π (V.query R i)))
  exact V.soundness δ x hx π

end PCPPVerifier

end

end
end PCP.BenSassonSudan
