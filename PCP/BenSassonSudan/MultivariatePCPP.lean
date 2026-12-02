import PCP.BenSassonSudan.MultivariateZeroTesting
import PCP.BenSassonSudan.Composition
import PCP.Polynomial.SchwartzZippel
import PCP.Composition.PaperSoundness

/-!
# The multivariate zero-testing PCPP constructor

This file formalizes the construction in Lemma 13 of Ben-Sasson and Sudan: from a PCPP
(probabilistically checkable proof of proximity) verifier for the Reed–Muller code it builds one
for the subcode of Reed–Muller words vanishing on `H^m`. The proof oracle contains the `m`
factorization tables of Lemma 14 and one base proof oracle for each of the `m + 1` Reed–Muller
words (the input word and the `m` factorization tables). The verifier
`multivariateVanishingPCPPVerifier` has the paper's query schedule and perfect completeness. Its
soundness error has the sum form `(m + 1) δ + m (d + |H|) / |S|` rather than the paper's product
form: the paper's `(2d)^m` agreement count for polynomials of individual degree `2d` is false, and
the argument uses the Schwartz–Zippel bound for total degree instead
(`PCP/BenSassonSudan/ERRATA.md` E146).
-/

namespace PCP.BenSassonSudan
section

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ProofIndex Rand : Type*} [Fintype ProofIndex] [DecidableEq ProofIndex]
  [Fintype Rand]
variable {s : ℝ → ℝ}

/-- The grid `S^m`, as functions from coordinates to elements of `S`. -/
abbrev RMGrid (S : Finset F) (m : ℕ) := Fin m → S

/-- Evaluation of an `m`-variate polynomial on the finite grid `S^m`. -/
def reedMullerEvaluationTable {S : Finset F} {m : ℕ}
    (Q : MvPolynomial (Fin m) F) : Word (RMGrid S m) F :=
  fun x => MvPolynomial.eval (fun i => (x i : F)) Q

/-- The `m`-variate Reed--Muller code with individual degree bound `d`. -/
def reedMullerCode (S : Finset F) (d m : ℕ) : Set (Word (RMGrid S m) F) :=
  {w | ∃ Q : MvPolynomial (Fin m) F,
      (∀ i, MvPolynomial.degreeOf i Q ≤ d) ∧
        w = reedMullerEvaluationTable Q}

/-- The subcode of Reed--Muller words whose polynomial vanishes on `H^m`. -/
def vanishingReedMullerCode (S H : Finset F) (d m : ℕ) :
    Set (Word (RMGrid S m) F) :=
  {w | ∃ Q : MvPolynomial (Fin m) F,
      (∀ i, MvPolynomial.degreeOf i Q ≤ d) ∧
        (∀ x : Fin m → F, (∀ i, x i ∈ H) →
          MvPolynomial.eval x Q = 0) ∧
        w = reedMullerEvaluationTable Q}

/-- The grid `S^m` as a subtype of `Fin m → F`. -/
private abbrev rmGridPointSet (S : Finset F) (m : ℕ) :=
  {x : Fin m → F // x ∈ Fintype.piFinset (fun _ : Fin m => S)}

/-- The identification of `RMGrid S m` with the points of `F^m` having all coordinates in `S`. -/
private def rmGridEquiv (S : Finset F) (m : ℕ) :
    RMGrid S m ≃ rmGridPointSet S m where
  toFun x := ⟨fun i => (x i : F), by
    rw [Fintype.mem_piFinset]
    intro i
    exact (x i).property⟩
  invFun x := fun i => ⟨x.1 i, Fintype.mem_piFinset.mp x.2 i⟩
  left_inv x := by
    funext i
    simp
  right_inv x := by
    apply Subtype.ext
    rfl

/-- Schwartz–Zippel on the grid: a nonzero polynomial vanishes on at most a
`totalDegree / |S|` fraction of `S^m`. -/
theorem rmGrid_zero_eventProb_le_totalDegree_div_card
    (S : Finset F) (m : ℕ) (P : MvPolynomial (Fin m) F)
    (hP : P ≠ 0) :
    Probability.eventProb (fun x : RMGrid S m =>
      MvPolynomial.eval (fun i => (x i : F)) P = 0) ≤
      (P.totalDegree : ℝ) / (S.card : ℝ) := by
  let T : Finset (Fin m → F) := Fintype.piFinset (fun _ : Fin m => S)
  have hnum :
      (Finset.univ.filter (fun x : rmGridPointSet S m =>
        MvPolynomial.eval x.1 P = 0)).card =
        (T.filter (fun x : Fin m → F => MvPolynomial.eval x P = 0)).card := by
    rw [← Fintype.card_subtype]
    let e :
        {x : rmGridPointSet S m // MvPolynomial.eval x.1 P = 0} ≃
          {x : Fin m → F // x ∈ T ∧ MvPolynomial.eval x P = 0} :=
      { toFun := fun x => ⟨x.1, ⟨x.1.property, x.2⟩⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
    rw [Fintype.card_congr e, Fintype.card_subtype]
    congr 1
    ext x
    simp
  have hcard : Fintype.card (rmGridPointSet S m) = S.card ^ m := by
    calc
      Fintype.card (rmGridPointSet S m) = Fintype.card (RMGrid S m) :=
        Fintype.card_congr (rmGridEquiv S m).symm
      _ = S.card ^ m := by simp
  have hsz := MvPolynomial.schwartz_zippel_totalDegree (p := P) hP S
  have hsz' :
      (((T.filter (fun x : Fin m → F => MvPolynomial.eval x P = 0)).card : ℚ≥0) /
          (S.card ^ m : ℚ≥0)) ≤
        (P.totalDegree : ℚ≥0) / (S.card : ℚ≥0) := by
    simpa [T] using hsz
  have hszR' :
      (((((T.filter (fun x : Fin m → F => MvPolynomial.eval x P = 0)).card : ℚ≥0) /
          (S.card ^ m : ℚ≥0)) : ℚ≥0) : ℝ) ≤
        ((((P.totalDegree : ℚ≥0) / (S.card : ℚ≥0)) : ℚ≥0) : ℝ) := by
    exact_mod_cast hsz'
  have hszR :
      ((T.filter (fun x : Fin m → F => MvPolynomial.eval x P = 0)).card : ℝ) /
          (S.card : ℝ) ^ m ≤
        (P.totalDegree : ℝ) / (S.card : ℝ) := by
    norm_num at hszR'
    simpa [Nat.cast_pow] using hszR'
  rw [Probability.eventProb_equiv (rmGridEquiv S m)
    (fun x : RMGrid S m =>
      MvPolynomial.eval (fun i => (x i : F)) P = 0)
    (fun x : rmGridPointSet S m => MvPolynomial.eval x.1 P = 0)
    (fun x => Iff.rfl)]
  rw [Probability.eventProb_eq_filter_card_div]
  rw [Finset.filter_congr_decidable]
  have hnumR := congrArg (fun n : ℕ => (n : ℝ)) hnum
  rw [hnumR, hcard]
  simpa [T] using hszR

theorem rmTotalDegree_le_sum_degreeOf
    {σ R : Type*} [Fintype σ] [CommSemiring R]
    (P : MvPolynomial σ R) :
    P.totalDegree ≤ ∑ i : σ, P.degreeOf i := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro monomial hmonomial
  calc
    monomial.sum (fun _ exponent => exponent)
        ≤ ∑ i : σ, monomial i := by
          rw [Finsupp.sum_fintype]
          intros
          rfl
    _ ≤ ∑ i : σ, P.degreeOf i := by
          exact Finset.sum_le_sum fun i _hi =>
            MvPolynomial.le_degreeOf_of_mem_support i hmonomial

/-- Schwartz–Zippel for individual degree: a nonzero `m`-variate polynomial of individual degree
at most `D` vanishes on at most an `m D / |S|` fraction of `S^m`. -/
theorem rmGrid_zero_eventProb_le_of_degreeOf_le
    (S : Finset F) (m D : ℕ) (P : MvPolynomial (Fin m) F)
    (hP : P ≠ 0) (hdeg : ∀ i, MvPolynomial.degreeOf i P ≤ D) :
    Probability.eventProb (fun x : RMGrid S m =>
      MvPolynomial.eval (fun i => (x i : F)) P = 0) ≤
      ((m * D : ℕ) : ℝ) / (S.card : ℝ) := by
  have htotal : P.totalDegree ≤ m * D := by
    calc
      P.totalDegree ≤ ∑ i : Fin m, P.degreeOf i :=
        rmTotalDegree_le_sum_degreeOf P
      _ ≤ ∑ _i : Fin m, D :=
        Finset.sum_le_sum fun i _hi => hdeg i
      _ = m * D := by simp
  have htotalR : (P.totalDegree : ℝ) ≤ ((m * D : ℕ) : ℝ) := by
    exact_mod_cast htotal
  calc
    Probability.eventProb (fun x : RMGrid S m =>
        MvPolynomial.eval (fun i => (x i : F)) P = 0) ≤
        (P.totalDegree : ℝ) / (S.card : ℝ) :=
      rmGrid_zero_eventProb_le_totalDegree_div_card S m P hP
    _ ≤ ((m * D : ℕ) : ℝ) / (S.card : ℝ) :=
      div_le_div_of_nonneg_right htotalR (Nat.cast_nonneg _)

omit [Fintype F] [DecidableEq F] in
theorem coordinateVanishingPolynomial_degreeOf_le
    {n : ℕ} (i j : Fin (n + 1)) (H : Finset F) :
    MvPolynomial.degreeOf j (coordinateVanishingPolynomial i H) ≤ H.card := by
  classical
  calc
    MvPolynomial.degreeOf j (coordinateVanishingPolynomial i H) ≤
        ∑ h ∈ H, MvPolynomial.degreeOf j (coordinateRootFactor i h) := by
      simpa [coordinateVanishingPolynomial] using
        (MvPolynomial.degreeOf_prod_le j H (fun h => coordinateRootFactor i h))
    _ ≤ ∑ _h ∈ H, 1 := by
      apply Finset.sum_le_sum
      intro h hh
      have hroot := MvPolynomial.degreeOf_sub_le j
        (MvPolynomial.X i) (MvPolynomial.C h)
      calc
        MvPolynomial.degreeOf j (coordinateRootFactor i h) ≤
            max (MvPolynomial.degreeOf j (MvPolynomial.X i))
              (MvPolynomial.degreeOf j (MvPolynomial.C h)) := by
                simpa [coordinateRootFactor] using hroot
        _ ≤ 1 := by
          simp only [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C,
            Nat.max_eq_left, Nat.zero_le]
          split_ifs <;> simp
    _ = H.card := by simp

omit [Fintype F] [DecidableEq F] in
theorem coordinateVanishingPolynomial_eval_eq_vanishingPolynomial_eval
    {n : ℕ} (i : Fin (n + 1)) (H : Finset F) (x : Fin (n + 1) → F) :
    MvPolynomial.eval x (coordinateVanishingPolynomial i H) =
      (vanishingPolynomial H).eval (x i) := by
  simp [coordinateVanishingPolynomial, coordinateRootFactor, vanishingPolynomial,
    Polynomial.eval_prod]

/-- The polynomial `∏_{h ∈ H} (X_i - h)`, the vanishing polynomial of `H` in coordinate `i`. -/
def rmCoordinateVanishingPolynomial
    {m : ℕ} (i : Fin m) (H : Finset F) :
    MvPolynomial (Fin m) F :=
  ∏ h ∈ H, (MvPolynomial.X i - MvPolynomial.C h)

omit [Fintype F] [DecidableEq F] in
theorem rmCoordinateVanishingPolynomial_degreeOf_le
    {m : ℕ} (i j : Fin m) (H : Finset F) :
    MvPolynomial.degreeOf j (rmCoordinateVanishingPolynomial i H) ≤ H.card := by
  classical
  calc
    MvPolynomial.degreeOf j (rmCoordinateVanishingPolynomial i H) ≤
        ∑ h ∈ H, MvPolynomial.degreeOf j
          (MvPolynomial.X i - MvPolynomial.C h) := by
      simpa [rmCoordinateVanishingPolynomial] using
        (MvPolynomial.degreeOf_prod_le j H
          (fun h => MvPolynomial.X i - MvPolynomial.C h))
    _ ≤ ∑ _h ∈ H, 1 := by
      apply Finset.sum_le_sum
      intro h hh
      calc
        MvPolynomial.degreeOf j (MvPolynomial.X i - MvPolynomial.C h) ≤
            max (MvPolynomial.degreeOf j (MvPolynomial.X i))
              (MvPolynomial.degreeOf j (MvPolynomial.C h)) :=
          MvPolynomial.degreeOf_sub_le j _ _
        _ ≤ 1 := by
          simp only [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C,
            Nat.max_eq_left, Nat.zero_le]
          split_ifs <;> simp
    _ = H.card := by simp

omit [Fintype F] [DecidableEq F] in
theorem rmCoordinateVanishingPolynomial_eval_eq_vanishingPolynomial_eval
    {m : ℕ} (i : Fin m) (H : Finset F) (x : Fin m → F) :
    MvPolynomial.eval x (rmCoordinateVanishingPolynomial i H) =
      (vanishingPolynomial H).eval (x i) := by
  simp [rmCoordinateVanishingPolynomial, vanishingPolynomial, Polynomial.eval_prod]

/-- Lemma 14's comparison polynomial `Q_0 - ∑_i Q_{i+1} · ∏_{h ∈ H} (X_i - h)`; it is zero exactly
when the tables `Q_{i+1}` factor `Q_0` over the coordinate vanishing polynomials. -/
def multivariateComparisonPolynomial
    {m : ℕ} (H : Finset F)
    (Q : Fin (m + 1) → MvPolynomial (Fin m) F) :
    MvPolynomial (Fin m) F :=
  Q 0 - ∑ i : Fin m, Q i.succ * rmCoordinateVanishingPolynomial i H

omit [Fintype F] [DecidableEq F] in
theorem multivariateComparisonPolynomial_degreeOf_le
    {m d : ℕ} (H : Finset F)
    (Q : Fin (m + 1) → MvPolynomial (Fin m) F)
    (hQdeg : ∀ k i, MvPolynomial.degreeOf i (Q k) ≤ d) :
    ∀ j, MvPolynomial.degreeOf j
      (multivariateComparisonPolynomial H Q) ≤ d + H.card := by
  intro j
  have hsum : MvPolynomial.degreeOf j
      (∑ i : Fin m, Q i.succ * rmCoordinateVanishingPolynomial i H) ≤
      d + H.card := by
    have hsum' := MvPolynomial.degreeOf_sum_le j
      (Finset.univ : Finset (Fin m))
      (fun i => Q i.succ * rmCoordinateVanishingPolynomial i H)
    refine hsum'.trans ?_
    apply Finset.sup_le
    intro i hi
    calc
      MvPolynomial.degreeOf j
          (Q i.succ * rmCoordinateVanishingPolynomial i H) ≤
          MvPolynomial.degreeOf j (Q i.succ) +
            MvPolynomial.degreeOf j (rmCoordinateVanishingPolynomial i H) := by
        exact MvPolynomial.degreeOf_mul_le j _ _
      _ ≤ d + H.card := by
        exact Nat.add_le_add (hQdeg i.succ j)
          (rmCoordinateVanishingPolynomial_degreeOf_le i j H)
  calc
    MvPolynomial.degreeOf j (multivariateComparisonPolynomial H Q) ≤
          max (MvPolynomial.degreeOf j (Q 0))
          (MvPolynomial.degreeOf j
          (∑ i : Fin m, Q i.succ * rmCoordinateVanishingPolynomial i H)) := by
      simpa [multivariateComparisonPolynomial] using
        (MvPolynomial.degreeOf_sub_le j (Q 0)
          (∑ i : Fin m, Q i.succ * rmCoordinateVanishingPolynomial i H))
    _ ≤ d + H.card := by
      exact max_le ((hQdeg 0 j).trans (Nat.le_add_right _ _)) hsum

/-- If `p` is `δ`-far from the vanishing Reed–Muller code and the base words are `δ`-close to the
Reed–Muller words of `Q`, with `Q 0` decoding `p`, then the comparison polynomial is nonzero:
otherwise Lemma 14 would place `Q 0` in the vanishing code. -/
theorem multivariateComparisonPolynomial_ne_zero
    {S H : Finset F} {d m : ℕ}
    (p : Word (RMGrid S m) F)
    (hfar : δ ≤ distanceFromCode (vanishingReedMullerCode S H d m) p)
    (baseWord : Fin (m + 1) → Word (RMGrid S m) F)
    (hbase0 : baseWord 0 = p)
    (Q : Fin (m + 1) → MvPolynomial (Fin m) F)
    (hQdeg : ∀ k i, MvPolynomial.degreeOf i (Q k) ≤ d)
    (hclose : ∀ k, relativeDistance (baseWord k)
      (reedMullerEvaluationTable (Q k)) < δ) :
    multivariateComparisonPolynomial H Q ≠ 0 := by
  intro hzero
  have hfactor : Q 0 = ∑ i : Fin m,
      Q i.succ * rmCoordinateVanishingPolynomial i H :=
    sub_eq_zero.mp (by simpa [multivariateComparisonPolynomial] using hzero)
  have hfactor14 : Q 0 = ∑ i : Fin m,
      Q i.succ * ∏ h ∈ H, (MvPolynomial.X i - MvPolynomial.C h) := by
    simpa [rmCoordinateVanishingPolynomial] using hfactor
  have hvanish : ∀ x : Fin m → F, (∀ i, x i ∈ H) →
      MvPolynomial.eval x (Q 0) = 0 := by
    exact (lemma14_vanishingRectangle_factorization H (Q 0)
      (hQdeg 0)).mpr ⟨(fun i => Q i.succ),
        (by intro i j; exact hQdeg i.succ j), hfactor14⟩
  have hmem : reedMullerEvaluationTable (Q 0) ∈
      vanishingReedMullerCode S H d m := by
    refine ⟨Q 0, hQdeg 0, hvanish, rfl⟩
  have hfar0 : δ ≤ relativeDistance p
      (reedMullerEvaluationTable (Q 0)) :=
    hfar.trans (distanceFromCode_le hmem)
  have hclose0 : relativeDistance p
      (reedMullerEvaluationTable (Q 0)) < δ := by
    rw [← hbase0]
    exact hclose 0
  linarith

/-- The factorization tables and the `m+1` base PCPP proof oracles. -/
abbrev multivariateVanishingProofIndex (S : Finset F) (m : ℕ)
    (ProofIndex : Type*) :=
  (Fin m × RMGrid S m) ⊕ (Fin (m + 1) × ProofIndex)

omit [Field F] [Fintype F] [DecidableEq F] [DecidableEq ProofIndex] in
theorem multivariateVanishingProofIndex_card
    (S : Finset F) (m : ℕ) :
    Fintype.card (multivariateVanishingProofIndex S m ProofIndex) =
      m * S.card ^ m + (m + 1) * Fintype.card ProofIndex := by
  simp [multivariateVanishingProofIndex, RMGrid]

omit [Field F] [Fintype F] [DecidableEq F] in
theorem multivariateVanishingRandomCarrier_card
    (S : Finset F) (m : ℕ) :
    Fintype.card (Rand × RMGrid S m) = Fintype.card Rand * S.card ^ m := by
  simp [RMGrid]

/-- The input word seen by the `j`th base Reed--Muller test.  `j = 0` denotes
the received word and `j = i.succ` denotes the `i`th factorization table. -/
def multivariateVanishingBaseInput {S : Finset F} {m : ℕ}
    (j : Fin (m + 1)) (x : RMGrid S m) :
    RMGrid S m ⊕ multivariateVanishingProofIndex S m ProofIndex :=
  Fin.cases (Sum.inl x)
    (fun i => Sum.inr (Sum.inl (i, x))) j

/-- Tag a proof query with the base test to which it belongs. -/
def multivariateVanishingBaseProof {S : Finset F} {m : ℕ}
    (j : Fin (m + 1)) (b : ProofIndex) :
    RMGrid S m ⊕ multivariateVanishingProofIndex S m ProofIndex :=
  Sum.inr (Sum.inr (j, b))

/-- Transport one base verifier query into the combined proof oracle. -/
def multivariateVanishingLiftQuery {S : Finset F} {m : ℕ}
    (j : Fin (m + 1)) :
    (RMGrid S m ⊕ ProofIndex) →
      (RMGrid S m ⊕ multivariateVanishingProofIndex S m ProofIndex) :=
  Sum.elim (multivariateVanishingBaseInput (ProofIndex := ProofIndex) j)
    (multivariateVanishingBaseProof (ProofIndex := ProofIndex) j)

omit [Field F] [Fintype F] [DecidableEq F] [Fintype ProofIndex] [DecidableEq ProofIndex] in
@[simp]
theorem multivariateVanishingLiftQuery_input {S : Finset F} {m : ℕ}
    (j : Fin (m + 1)) (x : RMGrid S m) :
    multivariateVanishingLiftQuery (ProofIndex := ProofIndex) j (Sum.inl x) =
      multivariateVanishingBaseInput (ProofIndex := ProofIndex) j x := rfl

omit [Field F] [Fintype F] [DecidableEq F] [Fintype ProofIndex] [DecidableEq ProofIndex] in
@[simp]
theorem multivariateVanishingLiftQuery_proof {S : Finset F} {m : ℕ}
    (j : Fin (m + 1)) (b : ProofIndex) :
    multivariateVanishingLiftQuery (S := S) (ProofIndex := ProofIndex) j (Sum.inr b) =
      multivariateVanishingBaseProof (S := S) (ProofIndex := ProofIndex) j b := rfl

/-- The query used for the additional factorization check at a grid point. -/
def multivariateVanishingFactorQuery {S : Finset F} {m : ℕ}
    (j : Fin (m + 1)) (x : RMGrid S m) :
    RMGrid S m ⊕ multivariateVanishingProofIndex S m ProofIndex :=
  multivariateVanishingBaseInput (ProofIndex := ProofIndex) j x

/-- The full query schedule of Lemma 13.  Each `j` gets `q` base queries and
one final factorization-check query. -/
def multivariateVanishingQuery {S : Finset F} {d m q : ℕ}
    (V : PCPPVerifier (Index := RMGrid S m) (ProofIndex := ProofIndex)
      q Rand (reedMullerCode S d m) s)
    (r : Rand × RMGrid S m) (k : Fin ((m + 1) * (q + 1))) :
    RMGrid S m ⊕ multivariateVanishingProofIndex S m ProofIndex :=
  let jk := finProdFinEquiv.symm k
  Fin.lastCases
    (multivariateVanishingFactorQuery (ProofIndex := ProofIndex) jk.1 r.2)
    (fun i => multivariateVanishingLiftQuery (ProofIndex := ProofIndex) jk.1
      (V.query r.1 i)) jk.2

omit [DecidableEq ProofIndex] in
@[simp]
theorem multivariateVanishingQuery_base {S : Finset F} {d m q : ℕ}
    (V : PCPPVerifier (Index := RMGrid S m) (ProofIndex := ProofIndex)
      q Rand (reedMullerCode S d m) s)
    (r : Rand × RMGrid S m) (j : Fin (m + 1)) (i : Fin q) :
    multivariateVanishingQuery (ProofIndex := ProofIndex) V r
        (finProdFinEquiv (j, i.castSucc)) =
      multivariateVanishingLiftQuery (ProofIndex := ProofIndex) j
        (V.query r.1 i) := by
  simp [multivariateVanishingQuery]

omit [DecidableEq ProofIndex] in
@[simp]
theorem multivariateVanishingQuery_factor {S : Finset F} {d m q : ℕ}
    (V : PCPPVerifier (Index := RMGrid S m) (ProofIndex := ProofIndex)
      q Rand (reedMullerCode S d m) s)
    (r : Rand × RMGrid S m) (j : Fin (m + 1)) :
    multivariateVanishingQuery (ProofIndex := ProofIndex) V r
        (finProdFinEquiv (j, Fin.last q)) =
      multivariateVanishingFactorQuery (ProofIndex := ProofIndex) j r.2 := by
  simp [multivariateVanishingQuery]

/-- The `j`th Reed–Muller word exposed by the combined proof: the input `p` for `j = 0`, and the
`(j - 1)`th factorization table otherwise. -/

def multivariateVanishingProofWord {S : Finset F} {m : ℕ}
    (p : Word (RMGrid S m) F)
    (π : multivariateVanishingProofIndex S m ProofIndex → F)
    (j : Fin (m + 1)) : Word (RMGrid S m) F :=
  Fin.cases p
    (fun i => fun x => π (Sum.inl (i, x))) j

/-- The base proof oracle for the `j`th Reed–Muller test inside the combined proof. -/
def multivariateVanishingProofOracle {S : Finset F} {m : ℕ}
    (π : multivariateVanishingProofIndex S m ProofIndex → F)
    (j : Fin (m + 1)) (b : ProofIndex) : F :=
  π (Sum.inr (j, b))

omit [DecidableEq ProofIndex] in
theorem multivariateVanishingBaseView_eq
    {S : Finset F} {d m q : ℕ}
    (V : PCPPVerifier (Index := RMGrid S m) (ProofIndex := ProofIndex)
      q Rand (reedMullerCode S d m) s)
    (p : Word (RMGrid S m) F)
    (π : multivariateVanishingProofIndex S m ProofIndex → F)
    (r : Rand × RMGrid S m) (j : Fin (m + 1)) :
    (fun i : Fin q =>
      Sum.elim p π
        (multivariateVanishingQuery (ProofIndex := ProofIndex) V r
          (finProdFinEquiv (j, i.castSucc)))) =
      (fun i : Fin q =>
        Sum.elim (multivariateVanishingProofWord (ProofIndex := ProofIndex) p π j)
          (multivariateVanishingProofOracle (ProofIndex := ProofIndex) π j)
          (V.query r.1 i)) := by
  funext i
  rw [multivariateVanishingQuery_base]
  cases hquery : V.query r.1 i with
  | inl x =>
      cases hj : j using Fin.cases with
      | zero => simp [multivariateVanishingLiftQuery, multivariateVanishingBaseInput,
          multivariateVanishingProofWord]
      | succ k =>
          simp [multivariateVanishingLiftQuery, multivariateVanishingBaseInput,
            multivariateVanishingProofWord]
  | inr b =>
      simp [multivariateVanishingLiftQuery, multivariateVanishingBaseProof,
        multivariateVanishingProofWord, multivariateVanishingProofOracle]

/-- The local predicate of the multivariate zero-testing verifier. -/
def multivariateVanishingAccept {S H : Finset F} {d m q : ℕ}
    (V : PCPPVerifier (Index := RMGrid S m) (ProofIndex := ProofIndex)
      q Rand (reedMullerCode S d m) s)
    (r : Rand × RMGrid S m)
    (a : Fin ((m + 1) * (q + 1)) → F) : Prop :=
  (∀ j : Fin (m + 1),
    V.accept r.1 (fun i =>
      a (finProdFinEquiv (j, i.castSucc)))) ∧
    a (finProdFinEquiv (0, Fin.last q)) =
      ∑ i : Fin m,
        (vanishingPolynomial H).eval (r.2 i : F) *
          a (finProdFinEquiv (i.succ, Fin.last q))

omit [DecidableEq ProofIndex] in
/-- Perfect completeness of the Lemma 13 verifier: every word of the vanishing Reed–Muller code
has a combined proof accepted on every random string. -/
theorem multivariateVanishingCompleteness
    {S H : Finset F} {d m q : ℕ}
    (V : PCPPVerifier (Index := RMGrid S m) (ProofIndex := ProofIndex)
      q Rand (reedMullerCode S d m) s) :
    ∀ p : Word (RMGrid S m) F,
      p ∈ vanishingReedMullerCode S H d m →
        ∃ π : multivariateVanishingProofIndex S m ProofIndex → F,
          ∀ r : Rand × RMGrid S m,
            multivariateVanishingAccept (H := H) (ProofIndex := ProofIndex) V r
              (fun k =>
                Sum.elim p π
                  (multivariateVanishingQuery (ProofIndex := ProofIndex) V r k)) := by
  intro p hp
  rcases hp with ⟨Q, hQdeg, hQvanish, hpQ⟩
  obtain ⟨A, hAdeg, hfactor⟩ :=
    lemma13_completeness_identity H Q hQdeg hQvanish
  let baseWord : Fin (m + 1) → Word (RMGrid S m) F :=
    fun j => Fin.cases p (fun i => reedMullerEvaluationTable (A i)) j
  have hbaseMem : ∀ j, baseWord j ∈ reedMullerCode S d m := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ⟨Q, hQdeg, hpQ⟩
    · exact ⟨A i, hAdeg i, rfl⟩
  have hbaseProof : ∀ j : Fin (m + 1),
      ∃ πj : ProofIndex → F, ∀ R : Rand,
        V.accept R (fun i => Sum.elim (baseWord j) πj (V.query R i)) := by
    intro j
    exact V.completeness (baseWord j) (hbaseMem j)
  choose πj hπj using hbaseProof
  let π : multivariateVanishingProofIndex S m ProofIndex → F :=
    Sum.elim
      (fun z : Fin m × RMGrid S m =>
        MvPolynomial.eval (fun i => (z.2 i : F)) (A z.1))
      (fun z : Fin (m + 1) × ProofIndex => πj z.1 z.2)
  refine ⟨π, ?_⟩
  intro r
  constructor
  · intro j
    have hview :
        (fun i : Fin q =>
          Sum.elim p π
            (multivariateVanishingQuery (ProofIndex := ProofIndex) V r
              (finProdFinEquiv (j, i.castSucc)))) =
        (fun i : Fin q =>
          Sum.elim (baseWord j) (πj j) (V.query r.1 i)) := by
      funext i
      rw [multivariateVanishingQuery_base]
      cases hquery : V.query r.1 i with
      | inl x =>
          cases hj : j using Fin.cases with
          | zero => simp [multivariateVanishingLiftQuery, multivariateVanishingBaseInput,
              baseWord, π]
          | succ k => simp [multivariateVanishingLiftQuery, multivariateVanishingBaseInput,
              reedMullerEvaluationTable, baseWord, π]
      | inr b =>
          simp [multivariateVanishingLiftQuery, multivariateVanishingBaseProof,
            baseWord, π]
    rw [hview]
    exact hπj j r.1
  · have hfactor' : ∀ x : RMGrid S m,
        p x = ∑ i : Fin m,
          (vanishingPolynomial H).eval (x i : F) *
            MvPolynomial.eval (fun k => (x k : F)) (A i) := by
      intro x
      rw [hpQ]
      simpa [reedMullerEvaluationTable, vanishingPolynomial,
        Polynomial.eval_prod] using hfactor (fun k => (x k : F))
    have hfactor'' := hfactor' r.2
    simp_rw [multivariateVanishingQuery_factor]
    simp only [multivariateVanishingFactorQuery, multivariateVanishingBaseInput]
    simpa [Fin.cases, π] using hfactor''

omit [DecidableEq ProofIndex] in
/-- Soundness of the Lemma 13 verifier: if `p` is `δ`-far from the vanishing Reed–Muller code,
every combined proof is rejected with probability at least
`min (s δ) (1 - ((m + 1) δ + m (d + |H|) / |S|))`. This is the sum-form error term of
`ERRATA.md` E146. -/
theorem multivariateVanishingSoundness
    {S H : Finset F} {d m q : ℕ}
    (hS : S.Nonempty) [Nonempty Rand]
    (V : PCPPVerifier (Index := RMGrid S m) (ProofIndex := ProofIndex)
      q Rand (reedMullerCode S d m) s)
    {δ : ℝ} (p : Word (RMGrid S m) F)
    (hfar : δ ≤ distanceFromCode (vanishingReedMullerCode S H d m) p)
    (π : multivariateVanishingProofIndex S m ProofIndex → F) :
    min (s δ)
        (1 - (((m + 1 : ℕ) : ℝ) * δ +
          ((m * (d + H.card) : ℕ) : ℝ) / (S.card : ℝ))) ≤
      Probability.eventProb (fun r : Rand × RMGrid S m =>
        ¬ multivariateVanishingAccept (H := H) (ProofIndex := ProofIndex) V r
          (fun k => Sum.elim p π
            (multivariateVanishingQuery (ProofIndex := ProofIndex) V r k))) := by
  let : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  let combinedView : (Rand × RMGrid S m) →
      (Fin ((m + 1) * (q + 1)) → F) := fun r k =>
    Sum.elim p π (multivariateVanishingQuery (ProofIndex := ProofIndex) V r k)
  let acceptEvent : (Rand × RMGrid S m) → Prop := fun r =>
    multivariateVanishingAccept (H := H) (ProofIndex := ProofIndex) V r
      (combinedView r)
  change min (s δ)
      (1 - (((m + 1 : ℕ) : ℝ) * δ +
        ((m * (d + H.card) : ℕ) : ℝ) / (S.card : ℝ))) ≤
    Probability.eventProb (fun r => ¬ acceptEvent r)
  let baseWord : Fin (m + 1) → Word (RMGrid S m) F := fun j =>
    multivariateVanishingProofWord (ProofIndex := ProofIndex) p π j
  let baseProof : Fin (m + 1) → ProofIndex → F := fun j =>
    multivariateVanishingProofOracle (ProofIndex := ProofIndex) π j
  by_cases hbaseFar : ∃ j : Fin (m + 1),
      δ ≤ distanceFromCode (reedMullerCode S d m) (baseWord j)
  · rcases hbaseFar with ⟨j, hj⟩
    have hbase := V.soundness δ (baseWord j) hj (baseProof j)
    have hmono :
        Probability.eventProb (fun r : Rand × RMGrid S m =>
          ¬ V.accept r.1 (fun i =>
            Sum.elim (baseWord j) (baseProof j) (V.query r.1 i))) ≤
        Probability.eventProb (fun r : Rand × RMGrid S m => ¬ acceptEvent r) := by
      apply Probability.eventProb_mono
      intro r hr hacc
      apply hr
      have hacc' : multivariateVanishingAccept
          (H := H) (ProofIndex := ProofIndex) V r (combinedView r) := by
        exact hacc
      have hview := hacc'.1 j
      rw [multivariateVanishingBaseView_eq V p π r j] at hview
      simpa [baseWord, baseProof] using hview
    calc
      min (s δ)
          (1 - (((m + 1 : ℕ) : ℝ) * δ +
            ((m * (d + H.card) : ℕ) : ℝ) / (S.card : ℝ))) ≤ s δ :=
        min_le_left _ _
      _ ≤ Probability.eventProb (fun R : Rand =>
          ¬ V.accept R (fun i =>
            Sum.elim (baseWord j) (baseProof j) (V.query R i))) := hbase
      _ = Probability.eventProb (fun r : Rand × RMGrid S m =>
          ¬ V.accept r.1 (fun i =>
            Sum.elim (baseWord j) (baseProof j) (V.query r.1 i))) := by
        symm
        exact eventProb_prod_fst
          (A := Rand) (B := RMGrid S m)
          (fun R : Rand =>
            ¬ V.accept R (fun i =>
              Sum.elim (baseWord j) (baseProof j) (V.query R i)))
      _ ≤ Probability.eventProb (fun r => ¬ acceptEvent r) := hmono
  · have hclose : ∀ j : Fin (m + 1),
        distanceFromCode (reedMullerCode S d m) (baseWord j) < δ := by
      intro j
      exact lt_of_not_ge (fun hj => hbaseFar ⟨j, hj⟩)
    have hRMnonempty : (reedMullerCode S d m).Nonempty := by
      refine ⟨fun _ => 0, ?_⟩
      refine ⟨0, ?_, ?_⟩
      · intro i
        simp
      · funext x
        simp [reedMullerEvaluationTable]
    have hclosest : ∀ j : Fin (m + 1), ∃ c : Word (RMGrid S m) F,
        c ∈ reedMullerCode S d m ∧
          relativeDistance (baseWord j) c < δ := by
      intro j
      exact exists_codeword_lt_of_distanceFromCode_lt hRMnonempty (hclose j)
    choose c hc hrel using hclosest
    have hpolys : ∀ j : Fin (m + 1), ∃ Q : MvPolynomial (Fin m) F,
        (∀ i, MvPolynomial.degreeOf i Q ≤ d) ∧
          c j = reedMullerEvaluationTable Q := by
      intro j
      exact hc j
    choose Q hQdeg hcQ using hpolys
    have hrelQ : ∀ j : Fin (m + 1), relativeDistance (baseWord j)
        (reedMullerEvaluationTable (Q j)) < δ := by
      intro j
      simpa [hcQ j] using hrel j
    have hbase0 : baseWord 0 = p := by
      funext x
      simp [baseWord, multivariateVanishingProofWord]
    have hcomparison_ne : multivariateComparisonPolynomial H Q ≠ 0 :=
      multivariateComparisonPolynomial_ne_zero p hfar baseWord hbase0 Q
        (by intro k i; exact hQdeg k i) hrelQ
    have hcomparison_deg : ∀ i, MvPolynomial.degreeOf i
        (multivariateComparisonPolynomial H Q) ≤ d + H.card := by
      exact multivariateComparisonPolynomial_degreeOf_le H Q
        (by intro k i; exact hQdeg k i)
    have hroot_grid :
        Probability.eventProb (fun α : RMGrid S m =>
          MvPolynomial.eval (fun i => (α i : F))
            (multivariateComparisonPolynomial H Q) = 0) ≤
          ((m * (d + H.card) : ℕ) : ℝ) / (S.card : ℝ) := by
      exact rmGrid_zero_eventProb_le_of_degreeOf_le S m (d + H.card)
        (multivariateComparisonPolynomial H Q) hcomparison_ne hcomparison_deg
    let mismatch : Fin (m + 1) → (Rand × RMGrid S m) → Prop := fun j r =>
      baseWord j r.2 ≠ reedMullerEvaluationTable (Q j) r.2
    let rootEvent : (Rand × RMGrid S m) → Prop := fun r =>
      MvPolynomial.eval (fun i => (r.2 i : F))
          (multivariateComparisonPolynomial H Q) = 0
    have haccept_mono :
        Probability.eventProb (fun r => acceptEvent r) ≤
          Probability.eventProb (fun r => (∃ j, mismatch j r) ∨ rootEvent r) := by
      apply Probability.eventProb_mono
      intro r hacc
      by_cases hmis : ∃ j, mismatch j r
      · exact Or.inl hmis
      · right
        have hacc' : multivariateVanishingAccept
            (H := H) (ProofIndex := ProofIndex) V r (combinedView r) := hacc
        have hfactor : p r.2 = ∑ i : Fin m,
            (vanishingPolynomial H).eval (r.2 i : F) *
              baseWord i.succ r.2 := by
          simpa [combinedView, multivariateVanishingQuery_factor,
            multivariateVanishingFactorQuery, multivariateVanishingBaseInput,
            baseWord, multivariateVanishingProofWord] using hacc'.2
        have hbaseeq : ∀ j, baseWord j r.2 =
            reedMullerEvaluationTable (Q j) r.2 := by
          intro j
          have hnot : ¬ baseWord j r.2 ≠
              reedMullerEvaluationTable (Q j) r.2 := by
            intro hne
            exact hmis ⟨j, by simpa [mismatch] using hne⟩
          exact not_ne_iff.mp hnot
        have hQ0 : MvPolynomial.eval (fun i => (r.2 i : F)) (Q 0) =
            p r.2 := by
          simpa [baseWord, multivariateVanishingProofWord,
            reedMullerEvaluationTable] using (hbaseeq 0).symm
        have hcomparison_eval :
            MvPolynomial.eval (fun i => (r.2 i : F))
                (multivariateComparisonPolynomial H Q) =
              p r.2 - ∑ i : Fin m,
                (vanishingPolynomial H).eval (r.2 i : F) *
                  baseWord i.succ r.2 := by
          simp [multivariateComparisonPolynomial,
            rmCoordinateVanishingPolynomial_eval_eq_vanishingPolynomial_eval,
            hQ0, hbaseeq, reedMullerEvaluationTable, mul_comm]
        change MvPolynomial.eval (fun i => (r.2 i : F))
            (multivariateComparisonPolynomial H Q) = 0
        rw [hcomparison_eval, hfactor]
        ring
    have hmismatch_prob : ∀ j : Fin (m + 1),
        Probability.eventProb (mismatch j) < δ := by
      intro j
      calc
        Probability.eventProb (mismatch j) = Probability.eventProb (fun α : RMGrid S m =>
            baseWord j α ≠ reedMullerEvaluationTable (Q j) α) := by
          simpa [mismatch] using
            (eventProb_prod_snd (A := Rand) (B := RMGrid S m)
              (fun α : RMGrid S m =>
                baseWord j α ≠ reedMullerEvaluationTable (Q j) α))
        _ = relativeDistance (baseWord j)
            (reedMullerEvaluationTable (Q j)) :=
          eventProb_mismatch_eq_relativeDistance _ _
        _ < δ := hrelQ j
    have hmismatch_bound :
        Probability.eventProb (fun r : Rand × RMGrid S m => ∃ j, mismatch j r) ≤
          ((m + 1 : ℕ) : ℝ) * δ := by
      calc
        Probability.eventProb (fun r : Rand × RMGrid S m => ∃ j, mismatch j r) ≤
            ∑ j : Fin (m + 1), Probability.eventProb (mismatch j) :=
          Probability.eventProb_exists_le_sum (fun j r => mismatch j r)
        _ ≤ ∑ _j : Fin (m + 1), δ := by
          exact Finset.sum_le_sum fun j _hj => le_of_lt (hmismatch_prob j)
        _ = ((m + 1 : ℕ) : ℝ) * δ := by
          simp
    have hroot_bound : Probability.eventProb rootEvent ≤
        ((m * (d + H.card) : ℕ) : ℝ) / (S.card : ℝ) := by
      calc
        Probability.eventProb rootEvent = Probability.eventProb (fun α : RMGrid S m =>
            MvPolynomial.eval (fun i => (α i : F))
              (multivariateComparisonPolynomial H Q) = 0) := by
          simpa [rootEvent] using
            (eventProb_prod_snd (A := Rand) (B := RMGrid S m)
              (fun α : RMGrid S m =>
                MvPolynomial.eval (fun i => (α i : F))
                  (multivariateComparisonPolynomial H Q) = 0))
        _ ≤ ((m * (d + H.card) : ℕ) : ℝ) / (S.card : ℝ) := hroot_grid
    have hunion : Probability.eventProb (fun r : Rand × RMGrid S m =>
        (∃ j, mismatch j r) ∨ rootEvent r) ≤
        Probability.eventProb (fun r : Rand × RMGrid S m => ∃ j, mismatch j r) +
          Probability.eventProb rootEvent := by
      have h := Probability.eventProb_union3_le
        (Ω := Rand × RMGrid S m)
        (Bad := fun r => (∃ j, mismatch j r) ∨ rootEvent r)
        (A := fun r => ∃ j, mismatch j r) (B := rootEvent)
        (C := fun _ => False) (by
          intro r hr
          rcases hr with hr | hr
          · exact Or.inl hr
          · exact Or.inr (Or.inl hr))
      simpa using h
    have haccept_bound : Probability.eventProb (fun r => acceptEvent r) ≤
        ((m + 1 : ℕ) : ℝ) * δ +
          ((m * (d + H.card) : ℕ) : ℝ) / (S.card : ℝ) := by
      calc
        Probability.eventProb (fun r => acceptEvent r) ≤
            Probability.eventProb (fun r => (∃ j, mismatch j r) ∨ rootEvent r) :=
          haccept_mono
        _ ≤ Probability.eventProb (fun r : Rand × RMGrid S m => ∃ j, mismatch j r) +
              Probability.eventProb rootEvent := hunion
        _ ≤ ((m + 1 : ℕ) : ℝ) * δ +
              ((m * (d + H.card) : ℕ) : ℝ) / (S.card : ℝ) := by
          exact add_le_add hmismatch_bound hroot_bound
    have hreject :
        1 - (((m + 1 : ℕ) : ℝ) * δ +
          ((m * (d + H.card) : ℕ) : ℝ) / (S.card : ℝ)) ≤
          Probability.eventProb (fun r => ¬ acceptEvent r) := by
      rw [Probability.eventProb_not_eq_one_sub]
      linarith
    exact (min_le_right _ _).trans hreject

/-- Lemma 13 of Ben-Sasson and Sudan: the PCPP verifier for the Reed–Muller words vanishing on
`H^m`, built from a PCPP verifier `V` for the Reed–Muller code. It makes `(m + 1)(q + 1)` queries,
uses randomness `Rand × S^m`, and has soundness function
`δ ↦ min (s δ) (1 - ((m + 1) δ + m (d + |H|) / |S|))`. -/
def multivariateVanishingPCPPVerifier
    {S H : Finset F} {d m q : ℕ}
    (hS : S.Nonempty) [Nonempty Rand]
    (V : PCPPVerifier (Index := RMGrid S m) (ProofIndex := ProofIndex)
      q Rand (reedMullerCode S d m) s) :
    PCPPVerifier (Index := RMGrid S m)
      (ProofIndex := multivariateVanishingProofIndex S m ProofIndex)
      ((m + 1) * (q + 1)) (Rand × RMGrid S m)
      (vanishingReedMullerCode S H d m)
      (fun δ => min (s δ)
        (1 - (((m + 1 : ℕ) : ℝ) * δ +
          ((m * (d + H.card) : ℕ) : ℝ) / (S.card : ℝ)))) := by
  refine
    { query := multivariateVanishingQuery (ProofIndex := ProofIndex) V
      accept := multivariateVanishingAccept (H := H) (ProofIndex := ProofIndex) V
      completeness := ?_
      soundness := ?_ }
  · intro p hp
    exact multivariateVanishingCompleteness V p hp
  · intro δ p hp π
    exact multivariateVanishingSoundness hS V p hp π

end
end
end PCP.BenSassonSudan
