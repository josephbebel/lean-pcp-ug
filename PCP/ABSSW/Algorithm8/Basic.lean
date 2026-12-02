import PCP.ABSSW.Section7.ThreeColor

/-!
# Algorithm 8: the printed verifier and its completeness

Algorithm 8 is the PCP verifier of Section 7 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard
(*A simple algebraic proof of the PCP theorem*, ECCC TR26-134) for graph three-colourability.
This file defines its self-correction subroutine (`degreeHadamardSelfCorrect`) and the derived
validity and properness words of Lines 4 and 5, the Line 6 low-degree tests both as printed
(`algorithm8Line6Reject`) and with the barycentric syntactic test of the errata
(`algorithm8CorrectedLine6Reject`), and the full rejection predicate `algorithm8Reject` with all
its randomness given as arguments. It proves perfect completeness: for a proper three-colouring
the honest tables are never rejected (`exists_algorithm8Reject_honest_not`).
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- Algorithm 8's self-correction subroutine at one fixed base point:
evaluate a received degree-Hadamard word at `Lambda + R` and subtract its
value at `R`. -/
def degreeHadamardSelfCorrect {t r : ℕ}
    (g : DegreeHadamardQuery t r → ZMod 2)
    (Lambda R : DegreeHadamardQuery t r) : ZMod 2 :=
  g (Lambda + R) - g R

/-- On an honest degree-Hadamard word, Algorithm 8's self-correction exactly
recovers the requested query value. -/
theorem degreeHadamardSelfCorrect_honest {t r : ℕ}
    (x : Fin t → ZMod 2) (Lambda R : DegreeHadamardQuery t r) :
    degreeHadamardSelfCorrect (degreeHadamardEncode x) Lambda R =
      degreeHadamardEncode x Lambda := by
  unfold degreeHadamardSelfCorrect
  rw [degreeHadamardEncode_add]
  abel

/-- Algorithm 8 Line 4's honest self-corrected derived oracle is the
degree-one Hadamard table of `Val`. -/
theorem threeColorValidity_selfCorrected_hadamard_query_lift
    [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (chi : MvPolynomial (Fin m) F) (a : Fin m → F)
    (L : HomogeneousHadamardQuery t) (R : DegreeHadamardQuery t 3) :
    degreeHadamardSelfCorrect
        (degreeHadamardEncode (basis.repr (MvPolynomial.eval a chi)) )
        (affineQueryLiftQuery (r := 3) basis (homogeneousHadamardFieldLinear basis L)
          (Polynomial.X ^ 3 - 1) 0 (by
            exact (Polynomial.natDegree_sub_le _ _).trans
              (max_le (by simp) (by simp)))) R =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval a
        (threeColorValidityPolynomial chi)))
        (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) L) := by
  rw [degreeHadamardSelfCorrect_honest]
  exact threeColorValidity_hadamard_query_lift basis chi a L

/-- Algorithm 8 Line 5's honest self-corrected derived oracle is the
degree-one Hadamard table of `Prop`. -/
theorem threeColorProperness_selfCorrected_hadamard_query_lift
    [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (a b : Fin m → F)
    (L : HomogeneousHadamardQuery t) (R : DegreeHadamardQuery t 3) :
    degreeHadamardSelfCorrect
        (degreeHadamardEncode (basis.repr (MvPolynomial.eval (Fin.addCases a b)
          (threeColorDifferencePolynomial chi))))
        (affineQueryLiftQuery (r := 3) basis (homogeneousHadamardFieldLinear basis L)
          (Polynomial.C (MvPolynomial.eval (Fin.addCases a b) edgeIndicator) *
            (Polynomial.X ^ 3 - 1)) 0 (by
            refine Polynomial.natDegree_mul_le.trans ?_
            rw [Polynomial.natDegree_C, zero_add]
            exact (Polynomial.natDegree_sub_le _ _).trans
              (max_le (by norm_num) (by simp)))) R =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval (Fin.addCases a b)
        (threeColorPropernessFromColorPolynomial edgeIndicator chi)))
        (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) L) := by
  rw [degreeHadamardSelfCorrect_honest]
  exact threeColorProperness_hadamard_query_lift basis edgeIndicator chi a b L

/-- The degree-one word passed to Algorithm 8's first ZERO call (Algorithm 7). On homogeneous
queries, the only ones ZERO reads, it is Line 4's self-correction of the `χ` table at the base
point `R`; on all other queries it is defined as the honest table of `Val`, so that it is a
word on all degree-one queries. -/
noncomputable def algorithm8ValidityOracle [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (chi : MvPolynomial (Fin m) F) (R : DegreeHadamardQuery t 3) :
    (Fin m → F) → DegreeHadamardQuery t 1 → ZMod 2 := fun a Q =>
  if hQ : ∃ L : HomogeneousHadamardQuery t,
      Q = homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L then
    degreeHadamardSelfCorrect
      (degreeHadamardEncode (basis.repr (MvPolynomial.eval a chi)))
      (affineQueryLiftQuery (r := 3) basis
        (homogeneousHadamardFieldLinear basis (Classical.choose hQ))
        (Polynomial.X ^ 3 - 1) 0 (by
          exact (Polynomial.natDegree_sub_le _ _).trans
            (max_le (by simp) (by simp)))) R
  else
    degreeHadamardEncode (basis.repr (MvPolynomial.eval a
      (threeColorValidityPolynomial chi))) Q

/-- On every homogeneous query executed by ZERO, the completed Line-4 word
is exactly the honest degree-one Hadamard table of `Val`. -/
theorem algorithm8ValidityOracle_homogeneous [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (chi : MvPolynomial (Fin m) F) (R : DegreeHadamardQuery t 3)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t) :
    algorithm8ValidityOracle basis chi R a
        (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L) =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval a
        (threeColorValidityPolynomial chi)))
        (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L) := by
  classical
  unfold algorithm8ValidityOracle
  have hQ : ∃ L' : HomogeneousHadamardQuery t,
      homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L =
        homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L' :=
    ⟨L, rfl⟩
  rw [dite_eq_left hQ]
  rw [threeColorValidity_selfCorrected_hadamard_query_lift basis chi a
    (Classical.choose hQ) R]
  exact congrArg
    (degreeHadamardEncode (basis.repr (MvPolynomial.eval a
      (threeColorValidityPolynomial chi))))
    (Classical.choose_spec hQ).symm

/-- The degree-one word passed to Algorithm 8's second ZERO call: Line 5's self-correction on
homogeneous queries, and the honest table of `Prop` elsewhere, as in
`algorithm8ValidityOracle`. -/
noncomputable def algorithm8PropernessOracle [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (R : DegreeHadamardQuery t 3) :
    (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2 := fun ab Q =>
  if hQ : ∃ L : HomogeneousHadamardQuery t,
      Q = homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L then
    degreeHadamardSelfCorrect
      (degreeHadamardEncode (basis.repr (MvPolynomial.eval ab
        (threeColorDifferencePolynomial chi))))
      (affineQueryLiftQuery (r := 3) basis
        (homogeneousHadamardFieldLinear basis (Classical.choose hQ))
        (Polynomial.C (MvPolynomial.eval ab edgeIndicator) *
          (Polynomial.X ^ 3 - 1)) 0 (by
          refine Polynomial.natDegree_mul_le.trans ?_
          rw [Polynomial.natDegree_C, zero_add]
          exact (Polynomial.natDegree_sub_le _ _).trans
            (max_le (by norm_num) (by simp)))) R
  else
    degreeHadamardEncode (basis.repr (MvPolynomial.eval ab
      (threeColorPropernessFromColorPolynomial edgeIndicator chi))) Q

/-- On every homogeneous query executed by ZERO, the completed Line-5 word
is exactly the honest degree-one Hadamard table of `Prop`. -/
theorem algorithm8PropernessOracle_homogeneous [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (R : DegreeHadamardQuery t 3)
    (a b : Fin m → F) (L : HomogeneousHadamardQuery t) :
    algorithm8PropernessOracle basis edgeIndicator chi R (Fin.addCases a b)
        (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L) =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval (Fin.addCases a b)
        (threeColorPropernessFromColorPolynomial edgeIndicator chi)))
        (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L) := by
  classical
  unfold algorithm8PropernessOracle
  have hQ : ∃ L' : HomogeneousHadamardQuery t,
      homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L =
        homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L' :=
    ⟨L, rfl⟩
  rw [dite_eq_left hQ]
  rw [threeColorProperness_selfCorrected_hadamard_query_lift basis
    edgeIndicator chi a b (Classical.choose hQ) R]
  exact congrArg
    (degreeHadamardEncode (basis.repr (MvPolynomial.eval (Fin.addCases a b)
      (threeColorPropernessFromColorPolynomial edgeIndicator chi))))
    (Classical.choose_spec hQ).symm

/-- The Line-5 oracle identity at an arbitrary doubled-variable point, in
the form used by the ZERO sample. -/
theorem algorithm8PropernessOracle_homogeneous_all [Algebra (ZMod 2) F]
    {m t : ℕ} (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (R : DegreeHadamardQuery t 3)
    (ab : Fin (m + m) → F) (L : HomogeneousHadamardQuery t) :
    algorithm8PropernessOracle basis edgeIndicator chi R ab
        (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L) =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval ab
        (threeColorPropernessFromColorPolynomial edgeIndicator chi)))
        (homogeneousHadamardDegreeQuery (show 1 ≤ 1 from le_rfl) L) := by
  let a : Fin m → F := fun i => ab (Fin.castAdd m i)
  let b : Fin m → F := fun i => ab (Fin.natAdd m i)
  have hab : Fin.addCases a b = ab := by
    funext i
    exact Fin.addCases (fun j => (Fin.addCases_left j).trans rfl)
      (fun j => (Fin.addCases_right j).trans rfl) i
  rw [← hab]
  exact algorithm8PropernessOracle_homogeneous basis edgeIndicator chi R a b L

/-- ZERO is insensitive to replacing its source word by another word with the
same values on the homogeneous queries it executes. -/
theorem zeroGridReject_congr_homogeneous {m m1 c t r : ℕ}
    [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f g : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (hfg : ∀ a L, f a (homogeneousHadamardDegreeQuery hr L) =
      g a (homogeneousHadamardDegreeQuery hr L))
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :
    zeroGridReject Z basis zeta hr f pi piLines a L s ↔
      zeroGridReject Z basis zeta hr g pi piLines a L s := by
  simp [zeroGridReject, hfg a L]

/-- Algorithm 8's first ZERO call accepts the completed self-corrected word
whenever its constructed certificate has the two Corollary-2.10 identities. -/
theorem algorithm8ValidityZero_honest_not {m m1 c t : ℕ}
    [Algebra (ZMod 2) F] [CharP F 2]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F)
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (chi : MvPolynomial (Fin m) F)
    (M : MvPolynomial (Fin (m + m)) F)
    (hM : M.totalDegree < m1 ^ c) (R : DegreeHadamardQuery t 3)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (horigin : MvPolynomial.eval (zeroGridOrigin a) M = 0)
    (hgraph : MvPolynomial.eval (zeroGridGraphPoint (zeroGridVanishingEvaluationMap H) a) M =
      MvPolynomial.eval a (threeColorValidityPolynomial chi))
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :
    ¬ zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta (by omega)
      (algorithm8ValidityOracle basis chi R) (zeroGridHonestTable basis M)
      (zeroGridHonestLineTable basis M hm1 M.totalDegree le_rfl hM) a L s := by
  intro h
  apply (zeroGridReject_honest_not basis (by omega) hc hzeta hm1
    (zeroGridVanishingEvaluationMap H) (threeColorValidityPolynomial chi) M hM a L
    horigin hgraph s)
  exact (zeroGridReject_congr_homogeneous (zeroGridVanishingEvaluationMap H) basis zeta
    (by omega) (algorithm8ValidityOracle basis chi R)
    (zeroGridHonestTable basis (threeColorValidityPolynomial chi))
    (zeroGridHonestTable basis M)
    (zeroGridHonestLineTable basis M hm1 M.totalDegree le_rfl hM)
    (fun x Q => algorithm8ValidityOracle_homogeneous basis chi R x Q) a L s).mp h

/-- Algorithm 8's second ZERO call accepts the completed `Prop` word under
the corresponding constructed certificate identities. -/
theorem algorithm8PropernessZero_honest_not {m m1 c t : ℕ}
    [Algebra (ZMod 2) F] [CharP F 2]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F)
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (edge : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F)
    (M : MvPolynomial (Fin ((m + m) + (m + m))) F)
    (hM : M.totalDegree < m1 ^ c) (R : DegreeHadamardQuery t 3)
    (a : Fin (m + m) → F) (L : HomogeneousHadamardQuery t)
    (horigin : MvPolynomial.eval (zeroGridOrigin a) M = 0)
    (hgraph : MvPolynomial.eval (zeroGridGraphPoint (zeroGridVanishingEvaluationMap H) a) M =
      MvPolynomial.eval a (threeColorPropernessFromColorPolynomial edge chi))
    (s : WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :
    ¬ zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta (by omega)
      (algorithm8PropernessOracle basis edge chi R) (zeroGridHonestTable basis M)
      (zeroGridHonestLineTable basis M hm1 M.totalDegree le_rfl hM) a L s := by
  intro h
  apply (zeroGridReject_honest_not basis (by omega) hc hzeta hm1
    (zeroGridVanishingEvaluationMap H) (threeColorPropernessFromColorPolynomial edge chi)
    M hM a L horigin hgraph s)
  exact (zeroGridReject_congr_homogeneous (zeroGridVanishingEvaluationMap H) basis zeta
    (by omega) (algorithm8PropernessOracle basis edge chi R)
    (zeroGridHonestTable basis (threeColorPropernessFromColorPolynomial edge chi))
    (zeroGridHonestTable basis M)
    (zeroGridHonestLineTable basis M hm1 M.totalDegree le_rfl hM)
    (fun x Q => algorithm8PropernessOracle_homogeneous_all basis edge chi R x Q) a L s).mp h

/-- Algorithm 8 Line 6: the disjunction of the four NewLDT rejection events.
The four oracle pairs respectively encode `chi`, `M_Val`, `chi'`, and
`M_Prop`.  Their complete samples remain separate because Algorithm 8 samples
each invocation independently. -/
def algorithm8Line6Reject {m m1 c t : ℕ}
    (zeta : F) (hr3 : 1 ≤ 3) (hr1 : 1 ≤ 1)
    (chi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiLines : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (colorDifference : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifferenceLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (chiSample : NewLDTTestSample (F := F) m m1 c t 3)
    (valCertificateSample : NewLDTTestSample (F := F) (m + m) m1 c t 1)
    (colorDifferenceSample : NewLDTTestSample (F := F) (m + m) m1 c t 3)
    (propernessCertificateSample :
      NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) : Prop :=
  newLDTReject zeta hr3 chi chiLines chiSample ∨
    newLDTReject zeta hr1 valCertificate valCertificateLines valCertificateSample ∨
    newLDTReject zeta hr3 colorDifference colorDifferenceLines colorDifferenceSample ∨
    newLDTReject zeta hr1 propernessCertificate propernessCertificateLines
      propernessCertificateSample

/-- Line 6 of Algorithm 8 corrected as in `ERRATA.md` E139: the same four Algorithm 5 (NewLDT)
calls on the same samples, with the root-of-unity syntactic check, which is false as printed,
replaced by the barycentric check of `weightedNewLDTReject`. The printed Line 6 is
`algorithm8Line6Reject`. -/
def algorithm8CorrectedLine6Reject {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (hr3 : 1 ≤ 3) (hr1 : 1 ≤ 1)
    (chi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiLines : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (colorDifference : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifferenceLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (chiSample : NewLDTTestSample (F := F) m m1 c t 3)
    (valCertificateSample : NewLDTTestSample (F := F) (m + m) m1 c t 1)
    (colorDifferenceSample : NewLDTTestSample (F := F) (m + m) m1 c t 3)
    (propernessCertificateSample :
      NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) : Prop :=
  weightedNewLDTReject basis zeta hr3 chi chiLines chiSample ∨
    weightedNewLDTReject basis zeta hr1 valCertificate valCertificateLines
      valCertificateSample ∨
    weightedNewLDTReject basis zeta hr3 colorDifference colorDifferenceLines
      colorDifferenceSample ∨
    weightedNewLDTReject basis zeta hr1 propernessCertificate propernessCertificateLines
      propernessCertificateSample

/-- In the honest proof of Algorithm 8, every one of Line 6's four NewLDT
calls accepts every complete sample. -/
theorem algorithm8Line6Reject_honest_not {m m1 c D t : ℕ}
    [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (hd : D < m1 ^ c)
    (chi : MvPolynomial (Fin m) F) (hchi : chi.totalDegree ≤ D)
    (valCertificate : MvPolynomial (Fin (m + m)) F)
    (hvalCertificate : valCertificate.totalDegree ≤ D)
    (colorDifference : MvPolynomial (Fin (m + m)) F)
    (hcolorDifference : colorDifference.totalDegree ≤ D)
    (propernessCertificate : MvPolynomial (Fin ((m + m) + (m + m))) F)
    (hpropernessCertificate : propernessCertificate.totalDegree ≤ D)
    (chiSample : NewLDTTestSample (F := F) m m1 c t 3)
    (valCertificateSample : NewLDTTestSample (F := F) (m + m) m1 c t 1)
    (colorDifferenceSample : NewLDTTestSample (F := F) (m + m) m1 c t 3)
    (propernessCertificateSample :
      NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :
    ¬ algorithm8Line6Reject zeta (by omega) (by omega)
      (zeroGridHonestTable basis chi)
      (zeroGridHonestLineTable basis chi hm1 D hchi hd)
      (zeroGridHonestTable basis valCertificate)
      (zeroGridHonestLineTable basis valCertificate hm1 D hvalCertificate hd)
      (zeroGridHonestTable basis colorDifference)
      (zeroGridHonestLineTable basis colorDifference hm1 D hcolorDifference hd)
      (zeroGridHonestTable basis propernessCertificate)
      (zeroGridHonestLineTable basis propernessCertificate hm1 D
        hpropernessCertificate hd)
      chiSample valCertificateSample colorDifferenceSample
      propernessCertificateSample := by
  unfold algorithm8Line6Reject
  rintro (hchiReject | hvalReject | hcolorDifferenceReject | hpropernessReject)
  · exact newLDTReject_honest_not basis (by omega) hc hzeta hm1 chi hchi hd
      chiSample (by
        convert hchiReject using 1 <;> rfl)
  · exact newLDTReject_honest_not basis (by omega) hc hzeta hm1 valCertificate
      hvalCertificate hd valCertificateSample
      (by convert hvalReject using 1 <;> rfl)
  · exact newLDTReject_honest_not basis (by omega) hc hzeta hm1 colorDifference
      hcolorDifference hd colorDifferenceSample
      (by convert hcolorDifferenceReject using 1 <;> rfl)
  · exact newLDTReject_honest_not basis (by omega) hc hzeta hm1 propernessCertificate
      hpropernessCertificate hd propernessCertificateSample
      (by convert hpropernessReject using 1 <;> rfl)

/-- The rejection predicate of the printed Algorithm 8, with its randomness given as arguments:
it rejects if one of the four Line 6 NewLDT tests rejects on its sample, if either ZERO call
(on the validity word or the properness word) rejects on its sample, or if the colour-difference
table fails the consistency check `χ'(a, b) = χ(a) - χ(b)` at the homogeneous query `L`. -/
def algorithm8Reject {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F)
    (zeta : F) (hr3 : 1 ≤ 3) (hr1 : 1 ≤ 1)
    (chi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiLines : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (colorDifference : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifferenceLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (validity : (Fin m → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (properness : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (chiSample : NewLDTTestSample (F := F) m m1 c t 3)
    (valCertificateSample : NewLDTTestSample (F := F) (m + m) m1 c t 1)
    (colorDifferenceSample : NewLDTTestSample (F := F) (m + m) m1 c t 3)
    (propernessCertificateSample :
      NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1)
    (validitySample : zeroGridSample (F := F) m m1 c t 1)
    (a b : Fin m → F) (L : HomogeneousHadamardQuery t)
    (propernessSample : zeroGridSample (F := F) (m + m) m1 c t 1) : Prop :=
  algorithm8Line6Reject zeta hr3 hr1 chi chiLines valCertificate
      valCertificateLines colorDifference colorDifferenceLines
      propernessCertificate propernessCertificateLines chiSample
      valCertificateSample colorDifferenceSample propernessCertificateSample ∨
    zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta hr1 validity
      valCertificate valCertificateLines validitySample.1 validitySample.2.1
      validitySample.2.2 ∨
    colorDifference (Fin.addCases a b) (homogeneousHadamardDegreeQuery hr3 L) ≠
      chi a (homogeneousHadamardDegreeQuery hr3 L) -
        chi b (homogeneousHadamardDegreeQuery hr3 L) ∨
    zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta hr1 properness
      propernessCertificate propernessCertificateLines propernessSample.1
      propernessSample.2.1 propernessSample.2.2

/-- Algorithm 8 does not reject on a sample if none of its four component tests rejects: the
Line 6 low-degree tests, the two ZERO calls and the consistency check. -/
theorem algorithm8Reject_not_of_components {m m1 c t : ℕ}
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F)
    (zeta : F) (hr3 : 1 ≤ 3) (hr1 : 1 ≤ 1)
    (chi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiLines : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (colorDifference : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifferenceLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (validity : (Fin m → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (properness : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (chiSample : NewLDTTestSample (F := F) m m1 c t 3)
    (valCertificateSample : NewLDTTestSample (F := F) (m + m) m1 c t 1)
    (colorDifferenceSample : NewLDTTestSample (F := F) (m + m) m1 c t 3)
    (propernessCertificateSample :
      NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1)
    (validitySample : zeroGridSample (F := F) m m1 c t 1)
    (a b : Fin m → F) (L : HomogeneousHadamardQuery t)
    (propernessSample : zeroGridSample (F := F) (m + m) m1 c t 1)
    (hLine6 : ¬ algorithm8Line6Reject zeta hr3 hr1 chi chiLines valCertificate
      valCertificateLines colorDifference colorDifferenceLines
      propernessCertificate propernessCertificateLines chiSample
      valCertificateSample colorDifferenceSample propernessCertificateSample)
    (hValidity : ¬ zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta hr1
      validity valCertificate valCertificateLines validitySample.1 validitySample.2.1
      validitySample.2.2)
    (hConsistency : colorDifference (Fin.addCases a b)
      (homogeneousHadamardDegreeQuery hr3 L) =
        chi a (homogeneousHadamardDegreeQuery hr3 L) -
          chi b (homogeneousHadamardDegreeQuery hr3 L))
    (hProperness : ¬ zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta hr1
      properness propernessCertificate propernessCertificateLines propernessSample.1
      propernessSample.2.1 propernessSample.2.2) :
    ¬ algorithm8Reject H basis zeta hr3 hr1 chi chiLines valCertificate
      valCertificateLines colorDifference colorDifferenceLines propernessCertificate
      propernessCertificateLines validity properness chiSample valCertificateSample
      colorDifferenceSample propernessCertificateSample validitySample a b L
      propernessSample := by
  unfold algorithm8Reject
  rintro (h | h | h | h)
  · exact hLine6 h
  · exact hValidity h
  · exact h hConsistency
  · exact hProperness h

/-- Perfect completeness of Algorithm 8 (Section 7). If `χ` takes values in `{1, ω, ω²}` on
`H^m`, `χ(a) ≠ χ(b)` for `a, b ∈ H^m` whenever the edge indicator is nonzero at `(a, b)`, `χ`
and the edge indicator have total degree at most `h · m` and `2 · h · m`, and
`5 · h · m ≤ D < m1 ^ c`, then there are validity and properness certificates of total degree at
most `D` (Corollary 2.10) such that the rejection predicate is false on the honest tables for
every choice of the samples. -/
theorem exists_algorithm8Reject_honest_not {m h m1 c D t : ℕ}
    [Algebra (ZMod 2) F] [CharP F 2]
    (H : Finset F) (hH : H.Nonempty)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (chi : MvPolynomial (Fin m) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F) (omega : F)
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hchi : chi.totalDegree ≤ h * m)
    (hedge : edgeIndicator.totalDegree ≤ 2 * h * m)
    (hcolor : ∀ a : Fin m → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
        MvPolynomial.eval a chi = omega ^ 2)
    (hproper : ∀ a b : Fin m → F, (∀ i, a i ∈ H) → (∀ i, b i ∈ H) →
      MvPolynomial.eval (Fin.addCases a b) edgeIndicator = 0 ∨
        MvPolynomial.eval a chi ≠ MvPolynomial.eval b chi)
    (hbudget : 5 * h * m ≤ D) (hD : D < m1 ^ c) :
    ∃ valCertificate : MvPolynomial (Fin (m + m)) F,
      ∃ propernessCertificate : MvPolynomial (Fin ((m + m) + (m + m))) F,
      ∃ hvalCertificate : valCertificate.totalDegree ≤ D,
      ∃ hpropernessCertificate : propernessCertificate.totalDegree ≤ D,
      ∀ (R : DegreeHadamardQuery t 3)
        (chiSample : NewLDTTestSample (F := F) m m1 c t 3)
        (valCertificateSample : NewLDTTestSample (F := F) (m + m) m1 c t 1)
        (colorDifferenceSample : NewLDTTestSample (F := F) (m + m) m1 c t 3)
        (propernessCertificateSample :
          NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1)
        (validitySample : zeroGridSample (F := F) m m1 c t 1)
        (a b : Fin m → F) (L : HomogeneousHadamardQuery t)
        (propernessSample : zeroGridSample (F := F) (m + m) m1 c t 1),
        ¬ algorithm8Reject H basis zeta (by omega) (by omega)
          (zeroGridHonestTable basis chi)
          (zeroGridHonestLineTable basis chi hm1 D
            (hchi.trans (by
              calc
                h * m ≤ 5 * (h * m) := by omega
                _ = 5 * h * m := by ring
                _ ≤ D := hbudget)) hD)
          (zeroGridHonestTable basis valCertificate)
          (zeroGridHonestLineTable basis valCertificate hm1 D hvalCertificate hD)
          (zeroGridHonestTable basis (threeColorDifferencePolynomial chi))
          (zeroGridHonestLineTable basis (threeColorDifferencePolynomial chi) hm1 D
            ((threeColorDifferencePolynomial_totalDegree_le chi).trans
              (hchi.trans (by
                calc
                  h * m ≤ 5 * (h * m) := by omega
                  _ = 5 * h * m := by ring
                  _ ≤ D := hbudget))) hD)
          (zeroGridHonestTable basis propernessCertificate)
          (zeroGridHonestLineTable basis propernessCertificate hm1 D
            hpropernessCertificate hD)
          (algorithm8ValidityOracle basis chi R)
          (algorithm8PropernessOracle basis edgeIndicator chi R)
          chiSample valCertificateSample colorDifferenceSample
          propernessCertificateSample validitySample a b L propernessSample := by
  obtain ⟨valCertificate, hvalSourceDegree, hvalOrigin, hvalGraph⟩ :=
    exists_threeColorValidityCertificate H hH chi omega homega hcolor
  obtain ⟨propernessCertificate, hpropernessSourceDegree, hpropernessOrigin,
      hpropernessGraph⟩ :=
    exists_threeColorPropernessCertificate H hH edgeIndicator chi omega homega hone
      hcolor hproper
  have hvalidityDegree :
      (threeColorValidityPolynomial chi).totalDegree ≤ D := by
    exact (threeColorValidityPolynomial_totalDegree_le_five_mul chi hchi).trans hbudget
  have hpropernessDegree :
      (threeColorPropernessFromColorPolynomial edgeIndicator chi).totalDegree ≤ D := by
    exact (threeColorPropernessFromColorPolynomial_totalDegree_le_five_mul
      edgeIndicator chi hedge hchi).trans hbudget
  have hchiDegree : chi.totalDegree ≤ D := by
    apply Nat.le_trans hchi
    calc
      h * m ≤ 5 * (h * m) := by omega
      _ = 5 * h * m := by ring
      _ ≤ D := hbudget
  have hcolorDifferenceDegree :
      (threeColorDifferencePolynomial chi).totalDegree ≤ D := by
    exact (threeColorDifferencePolynomial_totalDegree_le chi).trans hchiDegree
  have hvalCertificateDegree : valCertificate.totalDegree ≤ D := by
    exact hvalSourceDegree.trans hvalidityDegree
  have hpropernessCertificateDegree : propernessCertificate.totalDegree ≤ D := by
    exact hpropernessSourceDegree.trans hpropernessDegree
  refine ⟨valCertificate, propernessCertificate, hvalCertificateDegree,
    hpropernessCertificateDegree, ?_⟩
  intro R chiSample valCertificateSample colorDifferenceSample
    propernessCertificateSample validitySample a b L propernessSample
  apply algorithm8Reject_not_of_components
  · exact algorithm8Line6Reject_honest_not basis hc hzeta hm1 hD chi hchiDegree
      valCertificate hvalCertificateDegree (threeColorDifferencePolynomial chi)
      hcolorDifferenceDegree propernessCertificate hpropernessCertificateDegree
      chiSample valCertificateSample colorDifferenceSample propernessCertificateSample
  · apply algorithm8ValidityZero_honest_not H basis hc hzeta hm1 chi valCertificate
      (lt_of_le_of_lt hvalCertificateDegree hD) R validitySample.1 validitySample.2.1
    · exact hvalOrigin validitySample.1
    · change MvPolynomial.eval
          (zeroGridGraphPoint
            (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i))
            validitySample.1) valCertificate =
          MvPolynomial.eval validitySample.1 (threeColorValidityPolynomial chi)
      exact hvalGraph validitySample.1
  · exact threeColorDifference_hadamard_consistency basis (by omega) chi a b L
  · apply algorithm8PropernessZero_honest_not H basis hc hzeta hm1 edgeIndicator chi
      propernessCertificate (lt_of_le_of_lt hpropernessCertificateDegree hD) R
      propernessSample.1 propernessSample.2.1
    · exact hpropernessOrigin propernessSample.1
    · change MvPolynomial.eval
          (zeroGridGraphPoint
            (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i))
            propernessSample.1) propernessCertificate =
          MvPolynomial.eval propernessSample.1
            (threeColorPropernessFromColorPolynomial edgeIndicator chi)
      exact hpropernessGraph propernessSample.1

end

end
end PCP.ABSSW
