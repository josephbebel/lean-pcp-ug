import PCP.ABSSW.Algorithm8.Basic
import Probability.Average.Selection

/-!
# Algorithm 8 soundness: Equations (16), (18) and Claim 7.3

This file proves the parts of the Section 7 soundness argument of
Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (*A simple algebraic proof of the PCP theorem*)
that concern the validity test and the colour-difference test of Algorithm 8.

* Equation (18): the self-corrected Line-4 word `algorithm8ValidityReceivedOracle` is, on average
  over the shift `R`, at most twice as far from the encoding of `χ̃³ - 1` as the received table
  is from the encoding of `χ̃` (`algorithm8ValidityReceivedDistance_avg_le_two`).
* Equation (16): a shift `R` good both for Equation (18) and for the first ZERO call exists
  (`algorithm8ValidityReceivedOracle_exists_good_R`), and at such an `R` Theorem 6.1 shows that
  `χ̃³ - 1` vanishes on `H^m` (`algorithm8ValidityReceivedOracle_zero_soundness`).
* Claim 7.3: the union bound over the Line-8 check and the three approximation errors, its
  transfer from encoded values to field values (Observation 3.8), and the conclusion that the
  recovered `χ'` equals `χ(X) - χ(Y)` (`algorithm8Claim73_eq_of_encodedMismatch_small`).
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The identification of a pair of points of `F^m` with one point of `F^(2m)`, by
`Fin.addCases`. -/
def finAddCasesFunctionEquiv (m : ℕ) :
    (Fin m → F) × (Fin m → F) ≃ (Fin (m + m) → F) where
  toFun := fun ab => Fin.addCases ab.1 ab.2
  invFun := fun x =>
    (fun i => x (Fin.castAdd m i), fun i => x (Fin.natAdd m i))
  left_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext <;> funext i
    · simp
    · change Fin.addCases a b (Fin.natAdd m i) = b i
      rw [Fin.addCases_right]
  right_inv := by
    intro x
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp
    · intro j
      change Fin.addCases (fun i => x (Fin.castAdd m i))
        (fun i => x (Fin.natAdd m i)) (Fin.natAdd m j) = x (Fin.natAdd m j)
      rw [Fin.addCases_right]

/-- Self-correction at a fixed query `Λ`: if `received` is `ε`-close to the Hadamard encoding of
`x`, then for a uniformly random shift `R` the self-corrected value at `Λ` differs from the
encoding of `x` at `Λ` with probability at most `2ε`, since each of the two queried positions is
uniformly distributed. -/
theorem degreeHadamardSelfCorrect_received_eventProb_le_two {t r : ℕ}
    [Fintype (DegreeHadamardQuery t r)]
    (received : DegreeHadamardQuery t r → ZMod 2)
    (x : Fin t → ZMod 2) (Lambda : DegreeHadamardQuery t r) {epsilon : ℝ}
    (hclose : Probability.eventProb (fun Q => received Q ≠ degreeHadamardEncode x Q) ≤ epsilon) :
    Probability.eventProb (fun R =>
      degreeHadamardSelfCorrect received Lambda R ≠ degreeHadamardEncode x Lambda) ≤
      2 * epsilon := by
  let translate : DegreeHadamardQuery t r ≃ DegreeHadamardQuery t r := {
    toFun := fun R => Lambda + R
    invFun := fun R => Lambda + R
    left_inv := by
      intro R
      apply Subtype.ext
      change Lambda.1 + (Lambda.1 + R.1) = R.1
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    right_inv := by
      intro R
      apply Subtype.ext
      change Lambda.1 + (Lambda.1 + R.1) = R.1
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] }
  let error : DegreeHadamardQuery t r → Prop := fun Q =>
    received Q ≠ degreeHadamardEncode x Q
  have htranslate : Probability.eventProb (fun R => error (Lambda + R)) =
      Probability.eventProb error := by
    change Probability.eventProb (fun R => error (translate R)) = Probability.eventProb error
    exact PCP.DFKRS.DHK.eventProb_comp_equiv translate error
  have hcover : ∀ R,
      degreeHadamardSelfCorrect received Lambda R ≠ degreeHadamardEncode x Lambda →
        error (Lambda + R) ∨ error R := by
    intro R hbad
    by_cases hleft : error (Lambda + R)
    · exact Or.inl hleft
    · right
      intro hright
      apply hbad
      have hleftEq : received (Lambda + R) = degreeHadamardEncode x (Lambda + R) :=
        not_not.mp hleft
      have hrightEq : received R = degreeHadamardEncode x R := hright
      unfold degreeHadamardSelfCorrect
      rw [hleftEq, hrightEq, degreeHadamardEncode_add]
      abel
  calc
    Probability.eventProb (fun R =>
        degreeHadamardSelfCorrect received Lambda R ≠ degreeHadamardEncode x Lambda) ≤
        Probability.eventProb (fun R => error (Lambda + R) ∨ error R) :=
      Probability.eventProb_mono hcover
    _ ≤ Probability.eventProb (fun R => error (Lambda + R)) + Probability.eventProb error :=
      PCP.DFKRS.DHK.eventProb_or_le _ _
    _ = 2 * Probability.eventProb error := by rw [htranslate]; ring
    _ ≤ 2 * epsilon := by
      change Probability.eventProb error ≤ epsilon at hclose
      gcongr

/-- The degree-3 query that Algorithm 8 Line 4 associates with an affine degree-one query `Q`:
the homogeneous part is lifted through Claim 3.7 and the constant coefficient is kept. -/
noncomputable def algorithm8ValidityLiftQuery [Algebra (ZMod 2) F] {t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (Q : DegreeHadamardQuery t 1) : DegreeHadamardQuery t 3 :=
  affineQueryLiftQuery basis
    (homogeneousHadamardFieldLinear basis
      (fun i => Q.1.coeff (Finsupp.single i 1)))
    (Polynomial.X ^ 3 - 1) (Q.1.coeff 0) (by
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) (by simp)))

/-- Claim 3.7 for affine degree-one queries: the degree-3 encoding of `χ(a)` at the Line-4 lift
of `Q` equals the degree-one encoding of `χ(a)³ - 1` at `Q`. -/
theorem degreeHadamardEncode_algorithm8ValidityLiftQuery
    [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (chi : MvPolynomial (Fin m) F) (a : Fin m → F)
    (Q : DegreeHadamardQuery t 1) :
    degreeHadamardEncode (basis.repr (MvPolynomial.eval a chi))
        (algorithm8ValidityLiftQuery basis Q) =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval a
        (threeColorValidityPolynomial chi))) Q := by
  unfold algorithm8ValidityLiftQuery
  rw [degreeHadamardEncode_affineQueryLift]
  conv_rhs =>
    rw [← degreeHadamardQuery_degree_one_normalForm Q,
      degreeHadamardEncode_add]
  rw [degreeHadamardEncode_homogeneousHadamardDegreeQuery]
  simp only [degreeHadamardEncode, degreeHadamardConstantQuery, MvPolynomial.eval_C,
    threeColorValidityPolynomial_eval]
  rw [homogeneousHadamardFieldLinear_apply]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]
  change
    homogeneousHadamardEncode (basis.repr (threeColorValidity (MvPolynomial.eval a chi)))
        (fun i => Q.1.coeff (Finsupp.single i 1)) + Q.1.coeff 0 =
      Q.1.coeff 0 +
        homogeneousHadamardEncode
          (basis.repr (threeColorValidity (MvPolynomial.eval a chi)))
          (fun i => Q.1.coeff (Finsupp.single i 1))
  abel

/-- The degree-one word built in Algorithm 8 Line 4 from the received colouring table: its value
at a point `a` and an affine degree-one query `Q` is the self-correction, with shift `R`, of
`receivedChi a` at the Line-4 lift of `Q`. Every affine degree-one query is self-corrected. -/
noncomputable def algorithm8ValidityReceivedOracle [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (R : DegreeHadamardQuery t 3) :
    (Fin m → F) → DegreeHadamardQuery t 1 → ZMod 2 := fun a Q =>
  degreeHadamardSelfCorrect (receivedChi a)
    (algorithm8ValidityLiftQuery basis Q) R

/-- The first inequality of Equation (18): if `receivedChi` is `ε`-close to the encoding of
`χ̃`, then over a uniform point, affine degree-one query and shift, the Line-4 word differs from
the degree-one encoding of `χ̃³ - 1` with probability at most `2ε`. -/
theorem algorithm8ValidityReceivedOracle_eventProb_le_two
    [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiTilde : MvPolynomial (Fin m) F) {epsilon : ℝ}
    (hclose : letI : Fintype (DegreeHadamardQuery t 3) :=
      degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 3 =>
        receivedChi p.1 p.2 ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiTilde)) p.2) ≤
        epsilon) :
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
    Probability.eventProb (fun p : ((Fin m → F) × DegreeHadamardQuery t 1) ×
        DegreeHadamardQuery t 3 =>
      algorithm8ValidityReceivedOracle basis receivedChi p.2 p.1.1 p.1.2 ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1
          (threeColorValidityPolynomial chiTilde))) p.1.2) ≤ 2 * epsilon := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  let sourceError : (Fin m → F) × DegreeHadamardQuery t 3 → Prop := fun p =>
    receivedChi p.1 p.2 ≠
      degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiTilde)) p.2
  let shiftedError : ((Fin m → F) × DegreeHadamardQuery t 1) ×
      DegreeHadamardQuery t 3 → Prop := fun p =>
    sourceError (p.1.1, algorithm8ValidityLiftQuery basis p.1.2 + p.2)
  let residualError : ((Fin m → F) × DegreeHadamardQuery t 1) ×
      DegreeHadamardQuery t 3 → Prop := fun p => sourceError (p.1.1, p.2)
  let derivedError : ((Fin m → F) × DegreeHadamardQuery t 1) ×
      DegreeHadamardQuery t 3 → Prop := fun p =>
    algorithm8ValidityReceivedOracle basis receivedChi p.2 p.1.1 p.1.2 ≠
      degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1
        (threeColorValidityPolynomial chiTilde))) p.1.2
  have hsource : Probability.eventProb sourceError ≤ epsilon := by
    simpa only [sourceError] using hclose
  have hcover : ∀ p, derivedError p → shiftedError p ∨ residualError p := by
    intro p hbad
    by_cases hshift : shiftedError p
    · exact Or.inl hshift
    · by_cases hresidual : residualError p
      · exact Or.inr hresidual
      · exfalso
        apply hbad
        have hshiftEq : receivedChi p.1.1
            (algorithm8ValidityLiftQuery basis p.1.2 + p.2) =
            degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1 chiTilde))
              (algorithm8ValidityLiftQuery basis p.1.2 + p.2) :=
          not_not.mp hshift
        have hresidualEq : receivedChi p.1.1 p.2 =
            degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1 chiTilde)) p.2 :=
          not_not.mp hresidual
        calc
          algorithm8ValidityReceivedOracle basis receivedChi p.2 p.1.1 p.1.2 =
              degreeHadamardSelfCorrect (receivedChi p.1.1)
                (algorithm8ValidityLiftQuery basis p.1.2) p.2 := rfl
          _ = degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1 chiTilde))
              (algorithm8ValidityLiftQuery basis p.1.2) := by
            unfold degreeHadamardSelfCorrect
            rw [hshiftEq, hresidualEq, degreeHadamardEncode_add]
            abel
          _ = degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1
              (threeColorValidityPolynomial chiTilde))) p.1.2 :=
            degreeHadamardEncode_algorithm8ValidityLiftQuery basis chiTilde p.1.1 p.1.2
  let residualReindex : ((Fin m → F) × DegreeHadamardQuery t 1) ×
      DegreeHadamardQuery t 3 ≃ ((Fin m → F) × DegreeHadamardQuery t 3) ×
      DegreeHadamardQuery t 1 := {
    toFun := fun p => ((p.1.1, p.2), p.1.2)
    invFun := fun p => ((p.1.1, p.2), p.1.2)
    left_inv _ := rfl
    right_inv _ := rfl }
  have hresidual : Probability.eventProb residualError = Probability.eventProb sourceError := by
    calc
      Probability.eventProb residualError = Probability.eventProb (fun p :
          ((Fin m → F) × DegreeHadamardQuery t 3) × DegreeHadamardQuery t 1 =>
          sourceError p.1) := by
        change Probability.eventProb (fun p => sourceError (residualReindex p).1) = _
        exact PCP.DFKRS.DHK.eventProb_comp_equiv residualReindex
          (fun p : ((Fin m → F) × DegreeHadamardQuery t 3) ×
            DegreeHadamardQuery t 1 => sourceError p.1)
      _ = Probability.eventProb sourceError := PCP.DFKRS.DHK.eventProb_fst sourceError
  let translate : ((Fin m → F) × DegreeHadamardQuery t 1) ×
      DegreeHadamardQuery t 3 ≃ ((Fin m → F) × DegreeHadamardQuery t 1) ×
      DegreeHadamardQuery t 3 := {
    toFun := fun p => (p.1, algorithm8ValidityLiftQuery basis p.1.2 + p.2)
    invFun := fun p => (p.1, algorithm8ValidityLiftQuery basis p.1.2 + p.2)
    left_inv := by
      intro p
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change (algorithm8ValidityLiftQuery basis p.1.2).1 +
            ((algorithm8ValidityLiftQuery basis p.1.2).1 + p.2.1) = p.2.1
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    right_inv := by
      intro p
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change (algorithm8ValidityLiftQuery basis p.1.2).1 +
            ((algorithm8ValidityLiftQuery basis p.1.2).1 + p.2.1) = p.2.1
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] }
  have hshifted : Probability.eventProb shiftedError = Probability.eventProb sourceError := by
    calc
      Probability.eventProb shiftedError = Probability.eventProb residualError := by
        change Probability.eventProb (fun p => residualError (translate p)) =
          Probability.eventProb residualError
        exact PCP.DFKRS.DHK.eventProb_comp_equiv translate residualError
      _ = Probability.eventProb sourceError := hresidual
  calc
    Probability.eventProb (fun p : ((Fin m → F) × DegreeHadamardQuery t 1) ×
        DegreeHadamardQuery t 3 =>
        algorithm8ValidityReceivedOracle basis receivedChi p.2 p.1.1 p.1.2 ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1
            (threeColorValidityPolynomial chiTilde))) p.1.2) =
        Probability.eventProb derivedError := by rfl
    _ ≤ Probability.eventProb (fun p => shiftedError p ∨ residualError p) :=
      Probability.eventProb_mono hcover
    _ ≤ Probability.eventProb shiftedError + Probability.eventProb residualError :=
      PCP.DFKRS.DHK.eventProb_or_le shiftedError residualError
    _ = 2 * Probability.eventProb sourceError := by rw [hshifted, hresidual]; ring
    _ ≤ 2 * epsilon := by gcongr

/-- For a fixed shift `R`, the probability over a uniform point and affine degree-one query that
the Line-4 word differs from the degree-one encoding of `χ̃³ - 1`; the left side of
Equation (18). -/
noncomputable def algorithm8ValidityReceivedDistance
    {m t : ℕ} [Fintype F] [DecidableEq F]
    [Fintype (DegreeHadamardQuery t 1)] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiTilde : MvPolynomial (Fin m) F) (R : DegreeHadamardQuery t 3) : ℝ :=
  Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
    algorithm8ValidityReceivedOracle basis receivedChi R p.1 p.2 ≠
      degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1
        (threeColorValidityPolynomial chiTilde))) p.2)

/-- Equation (18): if `receivedChi` is `ε`-close to the encoding of `χ̃`, the average over the
shift `R` of `algorithm8ValidityReceivedDistance` is at most `2ε`. -/
theorem algorithm8ValidityReceivedDistance_avg_le_two
    [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiTilde : MvPolynomial (Fin m) F) {epsilon : ℝ}
    (hclose : letI : Fintype (DegreeHadamardQuery t 3) :=
      degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 3 =>
        receivedChi p.1 p.2 ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiTilde)) p.2) ≤
        epsilon) :
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
    Probability.avg (algorithm8ValidityReceivedDistance basis receivedChi chiTilde) ≤ 2 * epsilon := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  let E : DegreeHadamardQuery t 3 × ((Fin m → F) × DegreeHadamardQuery t 1) → Prop :=
    fun p => algorithm8ValidityReceivedOracle basis receivedChi p.1 p.2.1 p.2.2 ≠
      degreeHadamardEncode (basis.repr (MvPolynomial.eval p.2.1
        (threeColorValidityPolynomial chiTilde))) p.2.2
  let reindex : ((Fin m → F) × DegreeHadamardQuery t 1) ×
      DegreeHadamardQuery t 3 ≃ DegreeHadamardQuery t 3 ×
      ((Fin m → F) × DegreeHadamardQuery t 1) :=
    Equiv.prodComm _ _
  have hreindex : Probability.eventProb E = Probability.eventProb (fun p :
      ((Fin m → F) × DegreeHadamardQuery t 1) × DegreeHadamardQuery t 3 =>
      algorithm8ValidityReceivedOracle basis receivedChi p.2 p.1.1 p.1.2 ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1
          (threeColorValidityPolynomial chiTilde))) p.1.2) := by
    symm
    change Probability.eventProb (fun p => E (reindex p)) = Probability.eventProb E
    exact PCP.DFKRS.DHK.eventProb_comp_equiv reindex E
  calc
    Probability.avg (algorithm8ValidityReceivedDistance basis receivedChi chiTilde) =
        Probability.eventProb E := by
      change Probability.avg (fun R : DegreeHadamardQuery t 3 =>
        Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 => E (R, p))) = _
      exact (Probability.eventProb_prod_eq_avg_right E).symm
    _ = Probability.eventProb (fun p : ((Fin m → F) × DegreeHadamardQuery t 1) ×
        DegreeHadamardQuery t 3 =>
        algorithm8ValidityReceivedOracle basis receivedChi p.2 p.1.1 p.1.2 ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1
            (threeColorValidityPolynomial chiTilde))) p.1.2) := hreindex
    _ ≤ 2 * epsilon := algorithm8ValidityReceivedOracle_eventProb_le_two
      basis receivedChi chiTilde hclose

/-- If two functions on a finite nonempty set have averages at most `A` and `B`, some point has
`f ω + g ω ≤ A + B`. Used to choose one self-correction shift for Equation (16). -/
theorem exists_common_good_of_avg_bounds {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f g : Ω → ℝ) {A B : ℝ}
    (hf : Probability.avg f ≤ A) (hg : Probability.avg g ≤ B) :
    ∃ ω : Ω, f ω + g ω ≤ A + B :=
  Probability.exists_common_good_of_avg_bounds f g hf hg

/-- If `receivedChi` is `ε`-close to the encoding of `χ̃` and `zeroRejectMass` has average at
most `η`, some shift `R` satisfies
`algorithm8ValidityReceivedDistance … R + zeroRejectMass R ≤ 2ε + η`. -/
theorem algorithm8ValidityReceivedDistance_exists_common_good
    [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiTilde : MvPolynomial (Fin m) F) (zeroRejectMass : DegreeHadamardQuery t 3 → ℝ)
    {epsilon eta : ℝ}
    (hclose : letI : Fintype (DegreeHadamardQuery t 3) :=
      degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 3 =>
        receivedChi p.1 p.2 ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiTilde)) p.2) ≤
        epsilon)
    (hzero : letI : Fintype (DegreeHadamardQuery t 3) :=
      degreeHadamardQueryFintype t 3
      Probability.avg zeroRejectMass ≤ eta) :
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
    ∃ R : DegreeHadamardQuery t 3,
      algorithm8ValidityReceivedDistance basis receivedChi chiTilde R + zeroRejectMass R ≤
        2 * epsilon + eta := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  exact exists_common_good_of_avg_bounds
    (algorithm8ValidityReceivedDistance basis receivedChi chiTilde) zeroRejectMass
    (algorithm8ValidityReceivedDistance_avg_le_two basis receivedChi chiTilde hclose) hzero

/-- The rejection probability of the first ZERO call of Algorithm 8 with the shift `R` fixed:
the ZERO test run on the Line-4 word at `R` and the certificate `pi` with line tables
`piLines`. -/
noncomputable def algorithm8ValidityZeroRejectMass
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F]
    [Fintype (DegreeHadamardQuery t 1)]
    [Fintype (zeroGridSample (F := F) m m1 c t 1)] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (R : DegreeHadamardQuery t 3)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2) : ℝ :=
  Probability.eventProb (zeroGridRejectEvent (zeroGridVanishingEvaluationMap H) basis zeta le_rfl
    (algorithm8ValidityReceivedOracle basis receivedChi R) pi piLines)

/-- Choice of the shift after Equation (18): under the hypotheses of
`algorithm8ValidityReceivedDistance_exists_common_good`, with the second function the first ZERO
rejection probability `algorithm8ValidityZeroRejectMass`, some shift `R` has Line-4 distance plus
ZERO rejection probability at most `2ε + η`. -/
theorem algorithm8ValidityReceivedOracle_exists_good_R
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiTilde : MvPolynomial (Fin m) F)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    {epsilon eta : ℝ}
    (hclose : letI : Fintype (DegreeHadamardQuery t 3) :=
      degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 3 =>
        receivedChi p.1 p.2 ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiTilde)) p.2) ≤
        epsilon)
    (hzero : letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
        weightedNewLCTestSampleFintype (m + m) m1 c t 1
      letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
        dsimp [zeroGridSample]
        infer_instance
      letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
      Probability.avg (algorithm8ValidityZeroRejectMass H basis zeta receivedChi · pi piLines) ≤ eta) :
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t 1
    letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
      dsimp [zeroGridSample]
      infer_instance
    letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
    ∃ R : DegreeHadamardQuery t 3,
      algorithm8ValidityReceivedDistance basis receivedChi chiTilde R +
          algorithm8ValidityZeroRejectMass H basis zeta receivedChi R pi piLines ≤
        2 * epsilon + eta := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  exact algorithm8ValidityReceivedDistance_exists_common_good basis receivedChi chiTilde
    (algorithm8ValidityZeroRejectMass H basis zeta receivedChi · pi piLines) hclose hzero

/-- Equation (16) at a fixed shift `R`. Suppose the certificate `pi` is `δ`-close to the
degree-one encoding of a polynomial `M` of total degree at most `4cd`, the Line-4 distance at `R`
is at most `δ`, the first ZERO rejection probability at `R` is at most `η`, and the two numerical
threshold conditions of Theorem 6.1 hold. Then `χ̃³ - 1` (`threeColorValidityPolynomial χ̃`)
vanishes at every point of `H^m`. -/
theorem algorithm8ValidityReceivedOracle_zero_soundness
    {m m1 c d dP t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [CharP F 2] (hcEven : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (hH : 1 ≤ H.card)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiTilde : MvPolynomial (Fin m) F) (R : DegreeHadamardQuery t 3)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (hvalidityDegree : (threeColorValidityPolynomial chiTilde).totalDegree ≤ dP)
    (M : MvPolynomial (Fin (m + m)) F) (hM : M.totalDegree ≤ 4 * c * d)
    (delta eta : ℝ) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
      weightedNewLCTestSampleFintype (m + m) m1 c t 1
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis le_rfl pi M) ≤ delta →
    algorithm8ValidityReceivedDistance basis receivedChi chiTilde R ≤ delta →
    algorithm8ValidityZeroRejectMass H basis zeta receivedChi R pi piLines ≤ eta →
    2 * (eta + newLCFixedPointFailureBound (F := F) c (4 * c * d) eta
      (2 * delta)) < 1 - (4 * c * d : ℝ) / (Fintype.card F : ℝ) →
    2 * (eta + newLCFixedPointFailureBound (F := F) c (4 * c * d) eta
      (2 * delta) + 2 * delta) <
        1 - ((max (4 * c * d) dP * H.card : ℕ) : ℝ) / (Fintype.card F : ℝ) →
    ∀ a : Fin m → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a (threeColorValidityPolynomial chiTilde) = 0 := by
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  intro hpiM hdistance hrejection horiginThreshold hgraphThreshold
  apply zeroGrid_theorem61_soundness hcEven hzeta hroom hfield basis le_rfl H hH
    (algorithm8ValidityReceivedOracle basis receivedChi R) pi piLines hc hcm hd
    (threeColorValidityPolynomial chiTilde) hvalidityDegree M hM delta eta
  · exact hpiM
  · change Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
      algorithm8ValidityReceivedOracle basis receivedChi R p.1
          (degreeHadamardQueryLift le_rfl p.2) ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1
          (threeColorValidityPolynomial chiTilde)))
          (degreeHadamardQueryLift le_rfl p.2)) ≤ delta
    have hlift (Q : DegreeHadamardQuery t 1) : degreeHadamardQueryLift le_rfl Q = Q := by
      apply Subtype.ext
      rfl
    simp_rw [hlift]
    exact hdistance
  · exact hrejection
  · exact horiginThreshold
  · exact hgraphThreshold

/-- Pointwise inclusion for Claim 7.3: at a sample `(a, b, L)`, if the encodings of `χ'(a, b)`
and `χ(a) - χ(b)` differ at `L`, then the Line-8 check fails or one of the three received values
differs from the corresponding encoding. -/
theorem algorithm8Claim73_mismatch_subset [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (receivedChi : (Fin m → F) → HomogeneousHadamardQuery t → ZMod 2)
    (receivedChiPrime :
      (Fin (m + m) → F) → HomogeneousHadamardQuery t → ZMod 2)
    (chi : MvPolynomial (Fin m) F)
    (chiPrime : MvPolynomial (Fin (m + m)) F)
    (a b : Fin m → F) (L : HomogeneousHadamardQuery t)
    (hmismatch :
      degreeHadamardEncode (basis.repr (MvPolynomial.eval (Fin.addCases a b) chiPrime))
          (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L) ≠
        degreeHadamardEncode
            (basis.repr (MvPolynomial.eval (Fin.addCases a b)
              (threeColorDifferencePolynomial chi)))
          (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L)) :
    receivedChiPrime (Fin.addCases a b) L ≠ receivedChi a L - receivedChi b L ∨
      receivedChiPrime (Fin.addCases a b) L ≠
        degreeHadamardEncode
          (basis.repr (MvPolynomial.eval (Fin.addCases a b) chiPrime))
          (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L) ∨
      receivedChi a L ≠ degreeHadamardEncode (basis.repr (MvPolynomial.eval a chi))
          (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L) ∨
      receivedChi b L ≠ degreeHadamardEncode (basis.repr (MvPolynomial.eval b chi))
          (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L) := by
  by_contra hbad
  simp only [not_or, not_not] at hbad
  rcases hbad with ⟨hline, hprime, hleft, hright⟩
  apply hmismatch
  calc
    degreeHadamardEncode
        (basis.repr (MvPolynomial.eval (Fin.addCases a b) chiPrime))
        (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L) =
        receivedChiPrime (Fin.addCases a b) L := hprime.symm
    _ = receivedChi a L - receivedChi b L := hline
    _ = degreeHadamardEncode (basis.repr (MvPolynomial.eval a chi))
          (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L) -
        degreeHadamardEncode (basis.repr (MvPolynomial.eval b chi))
          (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L) := by
      rw [hleft, hright]
    _ = degreeHadamardEncode
          (basis.repr (MvPolynomial.eval (Fin.addCases a b)
            (threeColorDifferencePolynomial chi)))
          (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L) := by
      exact (threeColorDifference_hadamard_consistency basis
        (show 1 ≤ 1 from le_rfl) chi a b L).symm

/-- The union bound of Claim 7.3: if the Line-8 check fails with probability at most `ε_line`,
`receivedChiPrime` is `ε'`-far from the encoding of `χ'` and `receivedChi` is `ε_χ`-far from the
encoding of `χ`, then over uniform `(a, b, L)` the encodings of `χ'(a, b)` and `χ(a) - χ(b)` differ
with probability at most `ε_line + ε' + 2ε_χ`. -/
theorem algorithm8Claim73_encodedMismatch_eventProb_le
    [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (receivedChi : (Fin m → F) → HomogeneousHadamardQuery t → ZMod 2)
    (receivedChiPrime :
      (Fin (m + m) → F) → HomogeneousHadamardQuery t → ZMod 2)
    (chi : MvPolynomial (Fin m) F)
    (chiPrime : MvPolynomial (Fin (m + m)) F)
    {epsilonLine epsilonChi epsilonPrime : ℝ}
    (hline : Probability.eventProb (fun p :
        ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t =>
        receivedChiPrime (Fin.addCases p.1.1 p.1.2) p.2 ≠
          receivedChi p.1.1 p.2 - receivedChi p.1.2 p.2) ≤ epsilonLine)
    (hchi : Probability.eventProb (fun p :
        (Fin m → F) × HomogeneousHadamardQuery t =>
        receivedChi p.1 p.2 ≠
          homogeneousHadamardEncode (basis.repr (MvPolynomial.eval p.1 chi)) p.2) ≤
      epsilonChi)
    (hprime : Probability.eventProb (fun p :
        ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t =>
        receivedChiPrime (Fin.addCases p.1.1 p.1.2) p.2 ≠
          homogeneousHadamardEncode
            (basis.repr (MvPolynomial.eval (Fin.addCases p.1.1 p.1.2) chiPrime)) p.2) ≤
      epsilonPrime) :
    Probability.eventProb (fun p :
        ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t =>
        homogeneousHadamardEncode
            (basis.repr (MvPolynomial.eval (Fin.addCases p.1.1 p.1.2) chiPrime)) p.2 ≠
          homogeneousHadamardEncode
            (basis.repr (MvPolynomial.eval (Fin.addCases p.1.1 p.1.2)
              (threeColorDifferencePolynomial chi))) p.2) ≤
      epsilonLine + epsilonPrime + epsilonChi + epsilonChi := by
  let chiError : (Fin m → F) × HomogeneousHadamardQuery t → Prop := fun p =>
    receivedChi p.1 p.2 ≠
      homogeneousHadamardEncode (basis.repr (MvPolynomial.eval p.1 chi)) p.2
  let lineError :
      ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t → Prop := fun p =>
    receivedChiPrime (Fin.addCases p.1.1 p.1.2) p.2 ≠
      receivedChi p.1.1 p.2 - receivedChi p.1.2 p.2
  let primeError :
      ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t → Prop := fun p =>
    receivedChiPrime (Fin.addCases p.1.1 p.1.2) p.2 ≠
      homogeneousHadamardEncode
        (basis.repr (MvPolynomial.eval (Fin.addCases p.1.1 p.1.2) chiPrime)) p.2
  let leftError :
      ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t → Prop := fun p =>
    chiError (p.1.1, p.2)
  let rightError :
      ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t → Prop := fun p =>
    chiError (p.1.2, p.2)
  let mismatch :
      ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t → Prop := fun p =>
    homogeneousHadamardEncode
        (basis.repr (MvPolynomial.eval (Fin.addCases p.1.1 p.1.2) chiPrime)) p.2 ≠
      homogeneousHadamardEncode
        (basis.repr (MvPolynomial.eval (Fin.addCases p.1.1 p.1.2)
          (threeColorDifferencePolynomial chi))) p.2
  let leftReindex :
      ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t ≃
        ((Fin m → F) × HomogeneousHadamardQuery t) × (Fin m → F) := {
    toFun p := ((p.1.1, p.2), p.1.2)
    invFun p := ((p.1.1, p.2), p.1.2)
    left_inv _ := rfl
    right_inv _ := rfl }
  let rightReindex :
      ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t ≃
        ((Fin m → F) × HomogeneousHadamardQuery t) × (Fin m → F) := {
    toFun p := ((p.1.2, p.2), p.1.1)
    invFun p := ((p.2, p.1.1), p.1.2)
    left_inv _ := rfl
    right_inv _ := rfl }
  have hleft : Probability.eventProb leftError ≤ epsilonChi := by
    calc
      Probability.eventProb leftError =
          Probability.eventProb (fun p :
            ((Fin m → F) × HomogeneousHadamardQuery t) × (Fin m → F) =>
            chiError p.1) := by
        change Probability.eventProb (fun p => chiError (leftReindex p).1) = _
        exact PCP.DFKRS.DHK.eventProb_comp_equiv leftReindex
          (fun p : ((Fin m → F) × HomogeneousHadamardQuery t) × (Fin m → F) =>
            chiError p.1)
      _ = Probability.eventProb chiError := PCP.DFKRS.DHK.eventProb_fst chiError
      _ ≤ epsilonChi := hchi
  have hright : Probability.eventProb rightError ≤ epsilonChi := by
    calc
      Probability.eventProb rightError =
          Probability.eventProb (fun p :
            ((Fin m → F) × HomogeneousHadamardQuery t) × (Fin m → F) =>
            chiError p.1) := by
        change Probability.eventProb (fun p => chiError (rightReindex p).1) = _
        exact PCP.DFKRS.DHK.eventProb_comp_equiv rightReindex
          (fun p : ((Fin m → F) × HomogeneousHadamardQuery t) × (Fin m → F) =>
            chiError p.1)
      _ = Probability.eventProb chiError := PCP.DFKRS.DHK.eventProb_fst chiError
      _ ≤ epsilonChi := hchi
  have hcover : ∀ p, mismatch p →
      lineError p ∨ primeError p ∨ leftError p ∨ rightError p := by
    intro p hp
    simpa only [mismatch, lineError, primeError, leftError, rightError, chiError,
      degreeHadamardEncode_homogeneousHadamardDegreeQuery] using
      (algorithm8Claim73_mismatch_subset basis receivedChi receivedChiPrime chi chiPrime
        p.1.1 p.1.2 p.2 (by
          simpa only [degreeHadamardEncode_homogeneousHadamardDegreeQuery] using hp))
  calc
    Probability.eventProb mismatch ≤ Probability.eventProb (fun p =>
        lineError p ∨ primeError p ∨ leftError p ∨ rightError p) :=
      Probability.eventProb_mono hcover
    _ ≤ Probability.eventProb lineError + Probability.eventProb primeError +
        Probability.eventProb leftError + Probability.eventProb rightError := by
      calc
        Probability.eventProb (fun p => lineError p ∨ primeError p ∨ leftError p ∨ rightError p) ≤
            Probability.eventProb lineError +
              Probability.eventProb (fun p => primeError p ∨ leftError p ∨ rightError p) :=
          PCP.DFKRS.DHK.eventProb_or_le lineError
            (fun p => primeError p ∨ leftError p ∨ rightError p)
        _ ≤ Probability.eventProb lineError + Probability.eventProb primeError +
            Probability.eventProb leftError + Probability.eventProb rightError := by
          have hrest := PCP.DFKRS.DHK.eventProb_or_le primeError
            (fun p => leftError p ∨ rightError p)
          have hlast := PCP.DFKRS.DHK.eventProb_or_le leftError rightError
          linarith
    _ ≤ epsilonLine + epsilonPrime + epsilonChi + epsilonChi := by
      change Probability.eventProb lineError ≤ epsilonLine at hline
      change Probability.eventProb primeError ≤ epsilonPrime at hprime
      linarith

/-- Observation 3.8 applied to Claim 7.3: if the encodings of `χ'(a, b)` and `χ(a) - χ(b)` differ
with probability at most `ε` over `(a, b, L)`, then the values `χ'(a, b)` and `χ(a) - χ(b)`
themselves differ with probability at most `2ε` over `(a, b)`. -/
theorem algorithm8Claim73_sourceMismatch_eventProb_le
    [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (chi : MvPolynomial (Fin m) F)
    (chiPrime : MvPolynomial (Fin (m + m)) F) {epsilon : ℝ}
    (hencoded : Probability.eventProb (fun p :
        ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t =>
        homogeneousHadamardEncode
            (basis.repr (MvPolynomial.eval (Fin.addCases p.1.1 p.1.2) chiPrime)) p.2 ≠
          homogeneousHadamardEncode
            (basis.repr (MvPolynomial.eval (Fin.addCases p.1.1 p.1.2)
              (threeColorDifferencePolynomial chi))) p.2) ≤ epsilon) :
    Probability.eventProb (fun ab : (Fin m → F) × (Fin m → F) =>
        MvPolynomial.eval (Fin.addCases ab.1 ab.2) chiPrime ≠
          MvPolynomial.eval (Fin.addCases ab.1 ab.2)
            (threeColorDifferencePolynomial chi)) ≤ 2 * epsilon := by
  let f : (Fin m → F) × (Fin m → F) → Fin t → ZMod 2 := fun ab =>
    basis.repr (MvPolynomial.eval (Fin.addCases ab.1 ab.2) chiPrime)
  let g : (Fin m → F) × (Fin m → F) → Fin t → ZMod 2 := fun ab =>
    basis.repr (MvPolynomial.eval (Fin.addCases ab.1 ab.2)
      (threeColorDifferencePolynomial chi))
  have hsource : Probability.eventProb (fun ab : (Fin m → F) × (Fin m → F) =>
      MvPolynomial.eval (Fin.addCases ab.1 ab.2) chiPrime ≠
        MvPolynomial.eval (Fin.addCases ab.1 ab.2)
          (threeColorDifferencePolynomial chi)) =
      Probability.eventProb (fun ab : (Fin m → F) × (Fin m → F) => f ab ≠ g ab) := by
    congr 1
    funext ab
    apply propext
    constructor
    · intro h hrepr
      apply h
      apply basis.repr.injective
      exact DFunLike.coe_injective hrepr
    · intro hrepr heval
      apply hrepr
      simpa only [f, g] using
        congrArg (fun x : F => (basis.repr x : Fin t → ZMod 2)) heval
  have htransport := homogeneousHadamardEncodeFunction_eventProb f g
  have hencoded' : Probability.eventProb (fun p :
      ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t =>
      homogeneousHadamardEncode (f p.1) p.2 ≠
        homogeneousHadamardEncode (g p.1) p.2) ≤ epsilon := by
    simpa only [f, g] using hencoded
  have htwice : Probability.eventProb (fun ab : (Fin m → F) × (Fin m → F) =>
      f ab ≠ g ab) =
      2 * Probability.eventProb (fun p :
        ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t =>
        homogeneousHadamardEncode (f p.1) p.2 ≠
          homogeneousHadamardEncode (g p.1) p.2) := by
    rw [htransport]
    ring
  calc
    Probability.eventProb (fun ab : (Fin m → F) × (Fin m → F) =>
        MvPolynomial.eval (Fin.addCases ab.1 ab.2) chiPrime ≠
          MvPolynomial.eval (Fin.addCases ab.1 ab.2)
            (threeColorDifferencePolynomial chi)) =
        Probability.eventProb (fun ab : (Fin m → F) × (Fin m → F) => f ab ≠ g ab) := hsource
    _ = 2 * Probability.eventProb (fun p :
        ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t =>
        homogeneousHadamardEncode (f p.1) p.2 ≠
          homogeneousHadamardEncode (g p.1) p.2) := htwice
    _ ≤ 2 * epsilon := by gcongr

/-- Claim 7.3: if `χ' - (χ(X) - χ(Y))` has total degree at most `d`, the encoded mismatch
probability is at most `ε`, and `2ε < 1 - d/|F|`, then `χ' = χ(X) - χ(Y)`. The proof combines
`algorithm8Claim73_sourceMismatch_eventProb_le` with
`mvPolynomial_eq_zero_of_eventProb_ne_zero_lt_one_sub_degree_div_card` (Schwartz–Zippel). -/
theorem algorithm8Claim73_eq_of_encodedMismatch_small
    [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m t d : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (chi : MvPolynomial (Fin m) F)
    (chiPrime : MvPolynomial (Fin (m + m)) F) {epsilon : ℝ}
    (hdegree : (chiPrime - threeColorDifferencePolynomial chi).totalDegree ≤ d)
    (hencoded : Probability.eventProb (fun p :
        ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t =>
        homogeneousHadamardEncode
            (basis.repr (MvPolynomial.eval (Fin.addCases p.1.1 p.1.2) chiPrime)) p.2 ≠
          homogeneousHadamardEncode
            (basis.repr (MvPolynomial.eval (Fin.addCases p.1.1 p.1.2)
              (threeColorDifferencePolynomial chi))) p.2) ≤ epsilon)
    (hsmall : 2 * epsilon < 1 - (d : ℝ) / (Fintype.card F : ℝ)) :
    chiPrime = threeColorDifferencePolynomial chi := by
  have hsource := algorithm8Claim73_sourceMismatch_eventProb_le basis chi chiPrime hencoded
  let mismatchValue : (Fin (m + m) → F) → Prop := fun x =>
    MvPolynomial.eval x chiPrime ≠
      MvPolynomial.eval x (threeColorDifferencePolynomial chi)
  have hpairReindexAux : Probability.eventProb (fun ab : (Fin m → F) × (Fin m → F) =>
      mismatchValue (finAddCasesFunctionEquiv (F := F) m ab)) =
      Probability.eventProb mismatchValue :=
    PCP.DFKRS.DHK.eventProb_comp_equiv (finAddCasesFunctionEquiv (F := F) m)
      mismatchValue
  have hpairReindex : Probability.eventProb (fun ab : (Fin m → F) × (Fin m → F) =>
      MvPolynomial.eval (Fin.addCases ab.1 ab.2) chiPrime ≠
        MvPolynomial.eval (Fin.addCases ab.1 ab.2)
          (threeColorDifferencePolynomial chi)) =
      Probability.eventProb (fun x : Fin (m + m) → F =>
        MvPolynomial.eval x chiPrime ≠
          MvPolynomial.eval x (threeColorDifferencePolynomial chi)) := by
    calc
      Probability.eventProb (fun ab : (Fin m → F) × (Fin m → F) =>
          MvPolynomial.eval (Fin.addCases ab.1 ab.2) chiPrime ≠
            MvPolynomial.eval (Fin.addCases ab.1 ab.2)
              (threeColorDifferencePolynomial chi)) =
      Probability.eventProb (fun ab : (Fin m → F) × (Fin m → F) =>
            MvPolynomial.eval (finAddCasesFunctionEquiv (F := F) m ab) chiPrime ≠
              MvPolynomial.eval (finAddCasesFunctionEquiv (F := F) m ab)
                (threeColorDifferencePolynomial chi)) := by rfl
      _ = Probability.eventProb mismatchValue := hpairReindexAux
      _ = Probability.eventProb (fun x : Fin (m + m) → F =>
          MvPolynomial.eval x chiPrime ≠
            MvPolynomial.eval x (threeColorDifferencePolynomial chi)) := by rfl
  have hnonzero : Probability.eventProb (fun x : Fin (m + m) → F =>
      MvPolynomial.eval x (chiPrime - threeColorDifferencePolynomial chi) ≠ 0) <
      1 - (d : ℝ) / (Fintype.card F : ℝ) := by
    calc
      Probability.eventProb (fun x : Fin (m + m) → F =>
          MvPolynomial.eval x (chiPrime - threeColorDifferencePolynomial chi) ≠ 0) =
          Probability.eventProb (fun x : Fin (m + m) → F =>
            MvPolynomial.eval x chiPrime ≠
              MvPolynomial.eval x (threeColorDifferencePolynomial chi)) := by
        congr 1
        funext x
        simp only [MvPolynomial.eval_sub, sub_ne_zero]
      _ = Probability.eventProb (fun ab : (Fin m → F) × (Fin m → F) =>
          MvPolynomial.eval (Fin.addCases ab.1 ab.2) chiPrime ≠
            MvPolynomial.eval (Fin.addCases ab.1 ab.2)
              (threeColorDifferencePolynomial chi)) := hpairReindex.symm
      _ ≤ 2 * epsilon := hsource
      _ < 1 - (d : ℝ) / (Fintype.card F : ℝ) := hsmall
  apply sub_eq_zero.mp
  exact mvPolynomial_eq_zero_of_eventProb_ne_zero_lt_one_sub_degree_div_card
    (chiPrime - threeColorDifferencePolynomial chi) hdegree hnonzero

end

end
end PCP.ABSSW
