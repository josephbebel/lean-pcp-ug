import PCP.ABSSW.Algorithm8.Global

/-!
# Algorithm 8 soundness: the self-correction step of Equation (17)

Line 5 of Algorithm 8 (the PCP verifier of TR26-134) defines the derived oracle
`Π_Prop[(a', b'), L'] = SC(Π_χ'[(a', b'), ·], Λ_{a',b',L'})` by self-correcting the received
colour-difference oracle `Π_χ'` at the query `Λ_{a',b',L'}` of Claim 3.7, whose scalar
polynomial is `Ê(a', b') · (Y³ - 1)`. This file proves the first step of the proof of
Equation (17): if `Π_χ'` is `ε`-close to the degree-three Hadamard encoding of a polynomial
`χ'`, then, averaged over the shift `R`, the derived oracle is `2ε`-close to the degree-one
Hadamard encoding of the properness polynomial `Ê · (χ'³ - 1)`. Both the paper's homogeneous
queries `L'` and the full space of affine degree-one queries are treated. The properness half of
the soundness argument is kept apart from the validity half (Equation (16)).
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- Algorithm 8 Line 5's degree-three query obtained from a homogeneous
degree-one query.  Its scalar polynomial is exactly
`Ehat(ab) * (Y^3 - 1)`. -/
noncomputable def algorithm8PropernessLiftQuery [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (ab : Fin (m + m) → F) (L : HomogeneousHadamardQuery t) :
    DegreeHadamardQuery t 3 :=
  affineQueryLiftQuery basis (homogeneousHadamardFieldLinear basis L)
    (Polynomial.C (MvPolynomial.eval ab edgeIndicator) *
      (Polynomial.X ^ 3 - 1)) 0 (by
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by norm_num) (by simp)))

/-- Claim 3.7 for the Line-5 query: the degree-three Hadamard encoding of `χ'(ab)` at the
lifted query equals the degree-one Hadamard encoding of the properness value
`Ê(ab) · (χ'(ab)³ - 1)` at `L`. Claim 7.3 identifies `chiPrimeTilde` with
`χ̃(X) - χ̃(Y)`. -/
theorem degreeHadamardEncode_algorithm8PropernessLiftQuery
    [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator chiPrimeTilde : MvPolynomial (Fin (m + m)) F)
    (ab : Fin (m + m) → F) (L : HomogeneousHadamardQuery t) :
    degreeHadamardEncode (basis.repr (MvPolynomial.eval ab chiPrimeTilde))
        (algorithm8PropernessLiftQuery basis edgeIndicator ab L) =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval ab
        (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde)))
        (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) L) := by
  simpa only [algorithm8PropernessLiftQuery] using
    (threeColorPropernessPolynomial_hadamard_query_lift basis edgeIndicator
      chiPrimeTilde ab L)

/-- The Line-5 lift of an arbitrary affine degree-one query `Q`, whose scalar polynomial is
`Ê(ab) · (Y³ - 1)`. The constant coefficient of `Q` is kept as the constant term of the lift, as
in Claim 3.7. -/
noncomputable def algorithm8PropernessAffineLiftQuery [Algebra (ZMod 2) F]
    {m t : ℕ} (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (ab : Fin (m + m) → F) (Q : DegreeHadamardQuery t 1) :
    DegreeHadamardQuery t 3 :=
  affineQueryLiftQuery basis
    (homogeneousHadamardFieldLinear basis
      (fun i => Q.1.coeff (Finsupp.single i 1)))
    (Polynomial.C (MvPolynomial.eval ab edgeIndicator) *
      (Polynomial.X ^ 3 - 1)) (Q.1.coeff 0) (by
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by norm_num) (by simp)))

/-- Claim 3.7 for the Line-5 lift of an affine degree-one query `Q`. -/
theorem degreeHadamardEncode_algorithm8PropernessAffineLiftQuery
    [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator chiPrimeTilde : MvPolynomial (Fin (m + m)) F)
    (ab : Fin (m + m) → F) (Q : DegreeHadamardQuery t 1) :
    degreeHadamardEncode (basis.repr (MvPolynomial.eval ab chiPrimeTilde))
        (algorithm8PropernessAffineLiftQuery basis edgeIndicator ab Q) =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval ab
        (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde))) Q := by
  unfold algorithm8PropernessAffineLiftQuery
  rw [degreeHadamardEncode_affineQueryLift]
  conv_rhs =>
    rw [← degreeHadamardQuery_degree_one_normalForm Q,
      degreeHadamardEncode_add]
  rw [degreeHadamardEncode_homogeneousHadamardDegreeQuery]
  simp only [degreeHadamardEncode, degreeHadamardConstantQuery, MvPolynomial.eval_C,
    threeColorPropernessPolynomial_eval]
  rw [homogeneousHadamardFieldLinear_apply]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  change homogeneousHadamardEncode (basis.repr
      (threeColorProperness (MvPolynomial.eval ab edgeIndicator)
        (MvPolynomial.eval ab chiPrimeTilde)))
      (fun i => Q.1.coeff (Finsupp.single i 1)) + Q.1.coeff 0 =
    Q.1.coeff 0 + homogeneousHadamardEncode (basis.repr
      (threeColorProperness (MvPolynomial.eval ab edgeIndicator)
        (MvPolynomial.eval ab chiPrimeTilde)))
      (fun i => Q.1.coeff (Finsupp.single i 1))
  abel

/-- The derived oracle `Π_Prop` of Algorithm 8 Line 5 on homogeneous degree-one queries: the
self-correction `Π_χ'[ab, Λ + R] - Π_χ'[ab, R]` of the received oracle at the lifted query
`Λ = algorithm8PropernessLiftQuery`, with shift `R`. These are the queries the second ZERO call
makes. -/
noncomputable def algorithm8PropernessReceivedHomogeneousOracle
    [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (R : DegreeHadamardQuery t 3) (ab : Fin (m + m) → F)
    (L : HomogeneousHadamardQuery t) : ZMod 2 :=
  degreeHadamardSelfCorrect (receivedChiPrime ab)
    (algorithm8PropernessLiftQuery basis edgeIndicator ab L) R

/-- The derived oracle `Π_Prop` of Algorithm 8 Line 5 on all affine degree-one queries, with
shift `R`. This is the word passed to the second ZERO call of Algorithm 8. -/
noncomputable def algorithm8PropernessReceivedOracle [Algebra (ZMod 2) F]
    {m t : ℕ} (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (R : DegreeHadamardQuery t 3) :
    (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2 := fun ab Q =>
  degreeHadamardSelfCorrect (receivedChiPrime ab)
    (algorithm8PropernessAffineLiftQuery basis edgeIndicator ab Q) R

/-- If the received oracle `Π_χ'` agrees with the encoding of `chiPrimeTilde` at the two
queried positions `Λ + R` and `R`, the derived oracle at `(ab, Q)` equals the degree-one
encoding of the properness polynomial. -/
theorem algorithm8PropernessReceivedOracle_eq_of_agree
    [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator chiPrimeTilde : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (R : DegreeHadamardQuery t 3) (ab : Fin (m + m) → F)
    (Q : DegreeHadamardQuery t 1)
    (hshift : receivedChiPrime ab
        (algorithm8PropernessAffineLiftQuery basis edgeIndicator ab Q + R) =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval ab chiPrimeTilde))
        (algorithm8PropernessAffineLiftQuery basis edgeIndicator ab Q + R))
    (hresidual : receivedChiPrime ab R =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval ab chiPrimeTilde)) R) :
    algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime R ab Q =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval ab
        (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde))) Q := by
  calc
    algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime R ab Q =
        degreeHadamardEncode (basis.repr (MvPolynomial.eval ab chiPrimeTilde))
          (algorithm8PropernessAffineLiftQuery basis edgeIndicator ab Q) := by
      unfold algorithm8PropernessReceivedOracle degreeHadamardSelfCorrect
      rw [hshift, hresidual, degreeHadamardEncode_add]
      abel
    _ = degreeHadamardEncode (basis.repr (MvPolynomial.eval ab
          (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde))) Q :=
      degreeHadamardEncode_algorithm8PropernessAffineLiftQuery basis edgeIndicator
        chiPrimeTilde ab Q

/-- The self-correction estimate of Equation (17) on affine degree-one queries: if `Π_χ'` is
`ε`-close to the degree-three encoding of `chiPrimeTilde`, then over uniform `(ab, Q, R)` the
derived oracle disagrees with the degree-one encoding of the properness polynomial with
probability at most `2ε`. This is the closeness hypothesis needed to apply the soundness of ZERO
(Theorem 6.1); the paper's displayed calculation is its restriction to homogeneous queries. -/
theorem algorithm8PropernessReceivedOracle_eventProb_le_two
    [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator chiPrimeTilde : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    {epsilon : ℝ}
    (hclose : letI : Fintype (DegreeHadamardQuery t 3) :=
      degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 3 =>
        receivedChiPrime p.1 p.2 ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrimeTilde)) p.2) ≤
        epsilon) :
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
    Probability.eventProb (fun p : ((Fin (m + m) → F) × DegreeHadamardQuery t 1) ×
        DegreeHadamardQuery t 3 =>
      algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime p.2 p.1.1 p.1.2 ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1
          (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde))) p.1.2) ≤
      2 * epsilon := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  let sourceError : (Fin (m + m) → F) × DegreeHadamardQuery t 3 → Prop := fun p =>
    receivedChiPrime p.1 p.2 ≠
      degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrimeTilde)) p.2
  let shiftedError : ((Fin (m + m) → F) × DegreeHadamardQuery t 1) ×
      DegreeHadamardQuery t 3 → Prop := fun p =>
    sourceError (p.1.1,
      algorithm8PropernessAffineLiftQuery basis edgeIndicator p.1.1 p.1.2 + p.2)
  let residualError : ((Fin (m + m) → F) × DegreeHadamardQuery t 1) ×
      DegreeHadamardQuery t 3 → Prop := fun p => sourceError (p.1.1, p.2)
  let derivedError : ((Fin (m + m) → F) × DegreeHadamardQuery t 1) ×
      DegreeHadamardQuery t 3 → Prop := fun p =>
    algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime p.2 p.1.1 p.1.2 ≠
      degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1
        (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde))) p.1.2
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
        exact algorithm8PropernessReceivedOracle_eq_of_agree basis edgeIndicator
          chiPrimeTilde receivedChiPrime p.2 p.1.1 p.1.2
          (not_not.mp hshift) (not_not.mp hresidual)
  let residualReindex : ((Fin (m + m) → F) × DegreeHadamardQuery t 1) ×
      DegreeHadamardQuery t 3 ≃
      ((Fin (m + m) → F) × DegreeHadamardQuery t 3) × DegreeHadamardQuery t 1 := {
    toFun := fun p => ((p.1.1, p.2), p.1.2)
    invFun := fun p => ((p.1.1, p.2), p.1.2)
    left_inv _ := rfl
    right_inv _ := rfl }
  have hresidual : Probability.eventProb residualError = Probability.eventProb sourceError := by
    calc
      Probability.eventProb residualError = Probability.eventProb (fun p :
          ((Fin (m + m) → F) × DegreeHadamardQuery t 3) × DegreeHadamardQuery t 1 =>
          sourceError p.1) := by
        change Probability.eventProb (fun p => sourceError (residualReindex p).1) = _
        exact PCP.DFKRS.DHK.eventProb_comp_equiv residualReindex
          (fun p : ((Fin (m + m) → F) × DegreeHadamardQuery t 3) ×
            DegreeHadamardQuery t 1 => sourceError p.1)
      _ = Probability.eventProb sourceError := PCP.DFKRS.DHK.eventProb_fst sourceError
  let translate : ((Fin (m + m) → F) × DegreeHadamardQuery t 1) ×
      DegreeHadamardQuery t 3 ≃
      ((Fin (m + m) → F) × DegreeHadamardQuery t 1) × DegreeHadamardQuery t 3 := {
    toFun := fun p => (p.1,
      algorithm8PropernessAffineLiftQuery basis edgeIndicator p.1.1 p.1.2 + p.2)
    invFun := fun p => (p.1,
      algorithm8PropernessAffineLiftQuery basis edgeIndicator p.1.1 p.1.2 + p.2)
    left_inv := by
      intro p
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change (algorithm8PropernessAffineLiftQuery basis edgeIndicator p.1.1 p.1.2).1 +
            ((algorithm8PropernessAffineLiftQuery basis edgeIndicator p.1.1 p.1.2).1 + p.2.1) =
          p.2.1
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    right_inv := by
      intro p
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change (algorithm8PropernessAffineLiftQuery basis edgeIndicator p.1.1 p.1.2).1 +
            ((algorithm8PropernessAffineLiftQuery basis edgeIndicator p.1.1 p.1.2).1 + p.2.1) =
          p.2.1
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] }
  have hshifted : Probability.eventProb shiftedError = Probability.eventProb sourceError := by
    calc
      Probability.eventProb shiftedError = Probability.eventProb residualError := by
        change Probability.eventProb (fun p => residualError (translate p)) =
          Probability.eventProb residualError
        exact PCP.DFKRS.DHK.eventProb_comp_equiv translate residualError
      _ = Probability.eventProb sourceError := hresidual
  calc
    Probability.eventProb (fun p : ((Fin (m + m) → F) × DegreeHadamardQuery t 1) ×
        DegreeHadamardQuery t 3 =>
        algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime p.2 p.1.1 p.1.2 ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1
            (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde))) p.1.2) =
        Probability.eventProb derivedError := by rfl
    _ ≤ Probability.eventProb (fun p => shiftedError p ∨ residualError p) :=
      Probability.eventProb_mono hcover
    _ ≤ Probability.eventProb shiftedError + Probability.eventProb residualError :=
      PCP.DFKRS.DHK.eventProb_or_le shiftedError residualError
    _ = 2 * Probability.eventProb sourceError := by rw [hshifted, hresidual]; ring
    _ ≤ 2 * epsilon := by gcongr

/-- For a fixed shift `R`, the fraction of pairs `(ab, Q)` at which the derived oracle
disagrees with the degree-one encoding of the properness polynomial. -/
noncomputable def algorithm8PropernessReceivedDistance
    {m t : ℕ} [Fintype F] [DecidableEq F]
    [Fintype (DegreeHadamardQuery t 1)] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator chiPrimeTilde : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (R : DegreeHadamardQuery t 3) : ℝ :=
  Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 1 =>
    algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime R p.1 p.2 ≠
      degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1
        (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde))) p.2)

/-- The average over the shift `R` of `algorithm8PropernessReceivedDistance` is at most `2ε`,
when `Π_χ'` is `ε`-close to the degree-three encoding of `chiPrimeTilde`. -/
theorem algorithm8PropernessReceivedDistance_avg_le_two
    [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator chiPrimeTilde : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    {epsilon : ℝ}
    (hclose : letI : Fintype (DegreeHadamardQuery t 3) :=
      degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 3 =>
        receivedChiPrime p.1 p.2 ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrimeTilde)) p.2) ≤
        epsilon) :
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
    Probability.avg (algorithm8PropernessReceivedDistance basis edgeIndicator chiPrimeTilde
      receivedChiPrime) ≤ 2 * epsilon := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  let E : DegreeHadamardQuery t 3 ×
      ((Fin (m + m) → F) × DegreeHadamardQuery t 1) → Prop := fun p =>
    algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime p.1 p.2.1 p.2.2 ≠
      degreeHadamardEncode (basis.repr (MvPolynomial.eval p.2.1
        (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde))) p.2.2
  let reindex : ((Fin (m + m) → F) × DegreeHadamardQuery t 1) ×
      DegreeHadamardQuery t 3 ≃ DegreeHadamardQuery t 3 ×
      ((Fin (m + m) → F) × DegreeHadamardQuery t 1) :=
    Equiv.prodComm _ _
  have hreindex : Probability.eventProb E = Probability.eventProb (fun p :
      ((Fin (m + m) → F) × DegreeHadamardQuery t 1) × DegreeHadamardQuery t 3 =>
      algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime p.2 p.1.1 p.1.2 ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1
          (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde))) p.1.2) := by
    symm
    change Probability.eventProb (fun p => E (reindex p)) = Probability.eventProb E
    exact PCP.DFKRS.DHK.eventProb_comp_equiv reindex E
  calc
    Probability.avg (algorithm8PropernessReceivedDistance basis edgeIndicator chiPrimeTilde
        receivedChiPrime) = Probability.eventProb E := by
      change Probability.avg (fun R : DegreeHadamardQuery t 3 =>
        Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 1 => E (R, p))) = _
      exact (Probability.eventProb_prod_eq_avg_right E).symm
    _ = Probability.eventProb (fun p : ((Fin (m + m) → F) × DegreeHadamardQuery t 1) ×
        DegreeHadamardQuery t 3 =>
        algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime p.2 p.1.1 p.1.2 ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1
            (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde))) p.1.2) := hreindex
    _ ≤ 2 * epsilon := algorithm8PropernessReceivedOracle_eventProb_le_two basis
      edgeIndicator chiPrimeTilde receivedChiPrime hclose

/-- If the received oracle agrees with the encoding of `chiPrimeTilde` at the two queried
positions, the derived oracle on a homogeneous query `L` equals the degree-one encoding of the
properness value. This is the pointwise implication averaged in the proof of Equation (17). -/
theorem algorithm8PropernessReceivedHomogeneousOracle_eq_of_agree
    [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator chiPrimeTilde : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (R : DegreeHadamardQuery t 3) (ab : Fin (m + m) → F)
    (L : HomogeneousHadamardQuery t)
    (hshift : receivedChiPrime ab
        (algorithm8PropernessLiftQuery basis edgeIndicator ab L + R) =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval ab chiPrimeTilde))
        (algorithm8PropernessLiftQuery basis edgeIndicator ab L + R))
    (hresidual : receivedChiPrime ab R =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval ab chiPrimeTilde)) R) :
    algorithm8PropernessReceivedHomogeneousOracle basis edgeIndicator
        receivedChiPrime R ab L =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval ab
        (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde)))
        (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L) := by
  calc
    algorithm8PropernessReceivedHomogeneousOracle basis edgeIndicator
        receivedChiPrime R ab L =
        degreeHadamardEncode (basis.repr (MvPolynomial.eval ab chiPrimeTilde))
          (algorithm8PropernessLiftQuery basis edgeIndicator ab L) := by
      unfold algorithm8PropernessReceivedHomogeneousOracle degreeHadamardSelfCorrect
      rw [hshift, hresidual, degreeHadamardEncode_add]
      abel
    _ = degreeHadamardEncode (basis.repr (MvPolynomial.eval ab
          (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde)))
          (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) L) :=
      degreeHadamardEncode_algorithm8PropernessLiftQuery basis edgeIndicator
        chiPrimeTilde ab L
    _ = degreeHadamardEncode (basis.repr (MvPolynomial.eval ab
          (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde)))
          (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L) := by
      rfl

/-- The self-correction estimate of Equation (17) on homogeneous queries: if `Π_χ'` is
`ε`-close to the degree-three encoding of `chiPrimeTilde`, then over uniform `(ab, L, R)` the
derived oracle disagrees with the degree-one encoding of the properness polynomial with
probability at most `2ε`. The proof bounds the two failure events, at `Λ + R` and at `R`, by
their uniform shift marginals. -/
theorem algorithm8PropernessReceivedHomogeneousOracle_eventProb_le_two
    [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator chiPrimeTilde : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    {epsilon : ℝ}
    (hclose : letI : Fintype (DegreeHadamardQuery t 3) :=
      degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 3 =>
        receivedChiPrime p.1 p.2 ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrimeTilde)) p.2) ≤
        epsilon) :
    letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
    Probability.eventProb (fun p : ((Fin (m + m) → F) × HomogeneousHadamardQuery t) ×
        DegreeHadamardQuery t 3 =>
      algorithm8PropernessReceivedHomogeneousOracle basis edgeIndicator
          receivedChiPrime p.2 p.1.1 p.1.2 ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1
          (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde)))
          (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) p.1.2)) ≤
      2 * epsilon := by
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  let sourceError : (Fin (m + m) → F) × DegreeHadamardQuery t 3 → Prop := fun p =>
    receivedChiPrime p.1 p.2 ≠
      degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrimeTilde)) p.2
  let shiftedError : ((Fin (m + m) → F) × HomogeneousHadamardQuery t) ×
      DegreeHadamardQuery t 3 → Prop := fun p =>
    sourceError (p.1.1, algorithm8PropernessLiftQuery basis edgeIndicator p.1.1 p.1.2 + p.2)
  let residualError : ((Fin (m + m) → F) × HomogeneousHadamardQuery t) ×
      DegreeHadamardQuery t 3 → Prop := fun p => sourceError (p.1.1, p.2)
  let derivedError : ((Fin (m + m) → F) × HomogeneousHadamardQuery t) ×
      DegreeHadamardQuery t 3 → Prop := fun p =>
    algorithm8PropernessReceivedHomogeneousOracle basis edgeIndicator
        receivedChiPrime p.2 p.1.1 p.1.2 ≠
      degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1
        (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde)))
        (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) p.1.2)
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
        exact algorithm8PropernessReceivedHomogeneousOracle_eq_of_agree basis
          edgeIndicator chiPrimeTilde receivedChiPrime p.2 p.1.1 p.1.2
          (not_not.mp hshift) (not_not.mp hresidual)
  let residualReindex : ((Fin (m + m) → F) × HomogeneousHadamardQuery t) ×
      DegreeHadamardQuery t 3 ≃
      ((Fin (m + m) → F) × DegreeHadamardQuery t 3) ×
        HomogeneousHadamardQuery t := {
    toFun := fun p => ((p.1.1, p.2), p.1.2)
    invFun := fun p => ((p.1.1, p.2), p.1.2)
    left_inv _ := rfl
    right_inv _ := rfl }
  have hresidual : Probability.eventProb residualError = Probability.eventProb sourceError := by
    calc
      Probability.eventProb residualError = Probability.eventProb (fun p :
          ((Fin (m + m) → F) × DegreeHadamardQuery t 3) ×
            HomogeneousHadamardQuery t => sourceError p.1) := by
        change Probability.eventProb (fun p => sourceError (residualReindex p).1) = _
        exact PCP.DFKRS.DHK.eventProb_comp_equiv residualReindex
          (fun p : ((Fin (m + m) → F) × DegreeHadamardQuery t 3) ×
            HomogeneousHadamardQuery t => sourceError p.1)
      _ = Probability.eventProb sourceError := PCP.DFKRS.DHK.eventProb_fst sourceError
  let translate : ((Fin (m + m) → F) × HomogeneousHadamardQuery t) ×
      DegreeHadamardQuery t 3 ≃
      ((Fin (m + m) → F) × HomogeneousHadamardQuery t) ×
        DegreeHadamardQuery t 3 := {
    toFun := fun p => (p.1,
      algorithm8PropernessLiftQuery basis edgeIndicator p.1.1 p.1.2 + p.2)
    invFun := fun p => (p.1,
      algorithm8PropernessLiftQuery basis edgeIndicator p.1.1 p.1.2 + p.2)
    left_inv := by
      intro p
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change (algorithm8PropernessLiftQuery basis edgeIndicator p.1.1 p.1.2).1 +
            ((algorithm8PropernessLiftQuery basis edgeIndicator p.1.1 p.1.2).1 + p.2.1) =
          p.2.1
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    right_inv := by
      intro p
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change (algorithm8PropernessLiftQuery basis edgeIndicator p.1.1 p.1.2).1 +
            ((algorithm8PropernessLiftQuery basis edgeIndicator p.1.1 p.1.2).1 + p.2.1) =
          p.2.1
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] }
  have hshifted : Probability.eventProb shiftedError = Probability.eventProb sourceError := by
    calc
      Probability.eventProb shiftedError = Probability.eventProb residualError := by
        change Probability.eventProb (fun p => residualError (translate p)) =
          Probability.eventProb residualError
        exact PCP.DFKRS.DHK.eventProb_comp_equiv translate residualError
      _ = Probability.eventProb sourceError := hresidual
  calc
    Probability.eventProb (fun p : ((Fin (m + m) → F) × HomogeneousHadamardQuery t) ×
        DegreeHadamardQuery t 3 =>
        algorithm8PropernessReceivedHomogeneousOracle basis edgeIndicator
            receivedChiPrime p.2 p.1.1 p.1.2 ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1.1
            (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde)))
            (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) p.1.2)) =
        Probability.eventProb derivedError := by rfl
    _ ≤ Probability.eventProb (fun p => shiftedError p ∨ residualError p) :=
      Probability.eventProb_mono hcover
    _ ≤ Probability.eventProb shiftedError + Probability.eventProb residualError :=
      PCP.DFKRS.DHK.eventProb_or_le shiftedError residualError
    _ = 2 * Probability.eventProb sourceError := by rw [hshifted, hresidual]; ring
    _ ≤ 2 * epsilon := by gcongr

end

end
end PCP.ABSSW
