import PCP.ABSSW.Endgame.FiniteParameters
import PCP.ABSSW.Algorithm8.Corrected.GlobalClaim73
import PCP.ABSSW.Algorithm8.Corrected.ScalarRecovery

/-!
# Corrected Algorithm 8: recovered polynomials and Claim 7.3

A step of the soundness proof of Section 7 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard
(*A simple algebraic proof of the PCP theorem*, ECCC TR26-134). If the corrected Algorithm 8
rejects with small probability `G`, Theorem 4.1 applied to the four Line 6 tests recovers
polynomials `χ`, `M_Val`, `χ'` and `M_Prop` of degree at most `4cd` close to the four received
tables, and Claim 7.3 gives `χ' = χ(X) - χ(Y)`. The conclusion
`algorithm8CorrectedRecoveredClaimWitnesses` records the distances of the `χ` and `χ'` tables on
all degree-three queries and of the certificate tables on degree-one queries.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The conclusion of the recovery step at rejection rate `G`, with `M = M(G)` the error term of
Theorem 4.1, `A = G + 20G + 4M` and `B = 3G + 20G + 4M`: there are polynomials `χ`, `M_Val`, `χ'`
and `M_Prop` of total degree at most `4cd` with `χ' = χ(X) - χ(Y)`, such that the validity
polynomial of `χ` has degree at most `12cd`, the properness polynomial of `χ'` has degree at most
`edgeDegree + 12cd`, the received `χ` and `χ'` tables differ from their encodings with
probability at most `A`, and the two certificate tables differ from the encodings of `M_Val` and
`M_Prop` on degree-one queries with probability at most `B`. The definition is irreducible so
that it is not unfolded where it is used. -/
@[irreducible] def algorithm8CorrectedRecoveredClaimWitnesses
    {m m1 c t : ℕ} (d edgeDegree : ℕ) [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) (G : ℝ) : Prop :=
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let M := newLDTTheorem41Budget c rho G
  let A := G + G / (1 / 20 : ℝ) + 4 * M
  let B := 3 * G + G / (1 / 20 : ℝ) + 4 * M
  ∃ chi MVal chiPrime MProp,
    chi.totalDegree ≤ 4 * c * d ∧ MVal.totalDegree ≤ 4 * c * d ∧
    chiPrime.totalDegree ≤ 4 * c * d ∧ MProp.totalDegree ≤ 4 * c * d ∧
    chiPrime = threeColorDifferencePolynomial chi ∧
    (threeColorValidityPolynomial chi).totalDegree ≤ 12 * c * d ∧
    (threeColorPropernessPolynomial D.edgeIndicator chiPrime).totalDegree ≤
      edgeDegree + 12 * c * d ∧
    Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 3 =>
      D.receivedChi p.1 p.2 ≠ degreeHadamardEncode
        (basis.repr (MvPolynomial.eval p.1 chi)) p.2) ≤ A ∧
    Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis le_rfl
      D.valCertificate MVal) ≤ B ∧
    Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 3 =>
      D.colorDifference p.1 p.2 ≠ degreeHadamardEncode
        (basis.repr (MvPolynomial.eval p.1 chiPrime)) p.2) ≤ A ∧
    Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis le_rfl
      D.propernessCertificate MProp) ≤ B

/-- Recovery and Claim 7.3 for the corrected Algorithm 8. Under the field-size conditions of
Section 7, if `G` is its rejection probability on the oracle `D`, `4 · M(G) ≤ 10⁻⁵` and
`2 · (G + 6B) < 1 - 4cd / |F|`, then `algorithm8CorrectedRecoveredClaimWitnesses` holds at `G`. -/
theorem algorithm8Corrected_recover_claim_of_globalRate
    {m m1 c d edgeDegree t : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [CharP F 2]
    [Fintype (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8Line8Residual (F := F) m m1 c t)]
    [Nonempty (Algorithm8Line8Residual (F := F) m m1 c t)]
    (hcEven : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (hedge : D.edgeIndicator.totalDegree ≤ edgeDegree)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F)
    (G : ℝ) (hG : G = D.finiteGlobalRate H basis zeta)
    (hsmall :
      let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
      4 * newLDTTheorem41Budget c rho G ≤ 1 / 100000)
    (hclaimMargin :
      let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
      let M := newLDTTheorem41Budget c rho G
      let B := 3 * G + G / (1 / 20 : ℝ) + 4 * M
      2 * (G + 6 * B) < 1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ)) :
    algorithm8CorrectedRecoveredClaimWitnesses d edgeDegree basis D G := by
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let M := newLDTTheorem41Budget c rho G
  let A := G + G / (1 / 20 : ℝ) + 4 * M
  let B := 3 * G + G / (1 / 20 : ℝ) + 4 * M
  have hG' : G = D.globalRate H basis zeta := by
    rw [Algorithm8CorrectedOracleData.finiteGlobalRate] at hG
    exact hG
  obtain ⟨chi, MVal, chiPrime, MProp, hchiDegree, hMValDegree,
      hchiPrimeDegree, hMPropDegree, hchiFull, hchiOne, hMValClose,
      hchiPrimeFull, hchiPrimeOne, hMPropClose⟩ :=
    algorithm8Corrected_recover_all_at_globalRate hcEven hzeta hroom hfield H basis D
      hc hcm hd htabfield G hG' (by simpa only [rho] using hsmall)
  have hclaim : chiPrime = threeColorDifferencePolynomial chi :=
    algorithm8CorrectedClaim73_of_globalRate H basis D G B hG' chi chiPrime
      hchiDegree hchiPrimeDegree hchiOne hchiPrimeOne
      (by simpa only [rho, M, B] using hclaimMargin)
  have hvalidityDegree :
      (threeColorValidityPolynomial chi).totalDegree ≤ 12 * c * d := by
    calc
      (threeColorValidityPolynomial chi).totalDegree ≤ 3 * chi.totalDegree :=
        threeColorValidityPolynomial_totalDegree_le chi
      _ ≤ 3 * (4 * c * d) := Nat.mul_le_mul_left 3 hchiDegree
      _ = 12 * c * d := by ring
  have hpropernessDegree :
      (threeColorPropernessPolynomial D.edgeIndicator chiPrime).totalDegree ≤
        edgeDegree + 12 * c * d := by
    calc
      (threeColorPropernessPolynomial D.edgeIndicator chiPrime).totalDegree ≤
          D.edgeIndicator.totalDegree + 3 * chiPrime.totalDegree :=
        threeColorPropernessPolynomial_totalDegree_le D.edgeIndicator chiPrime
      _ ≤ edgeDegree + 3 * (4 * c * d) :=
        Nat.add_le_add hedge (Nat.mul_le_mul_left 3 hchiPrimeDegree)
      _ = edgeDegree + 12 * c * d := by ring
  have hvalEvent : zeroGridCertificateDegreeOneMismatch basis le_rfl
      D.valCertificate MVal = fun p =>
        D.valCertificate p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 MVal)) p.2 := by
    funext p
    simp only [zeroGridCertificateDegreeOneMismatch]
    have hlift : degreeHadamardQueryLift le_rfl p.2 = p.2 := by
      apply Subtype.ext
      rfl
    rw [hlift]
  have hpropEvent : zeroGridCertificateDegreeOneMismatch basis le_rfl
      D.propernessCertificate MProp = fun p =>
        D.propernessCertificate p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 MProp)) p.2 := by
    funext p
    simp only [zeroGridCertificateDegreeOneMismatch]
    have hlift : degreeHadamardQueryLift le_rfl p.2 = p.2 := by
      apply Subtype.ext
      rfl
    rw [hlift]
  unfold algorithm8CorrectedRecoveredClaimWitnesses
  exact ⟨chi, MVal, chiPrime, MProp, hchiDegree, hMValDegree,
    hchiPrimeDegree, hMPropDegree, hclaim, hvalidityDegree,
    hpropernessDegree, hchiFull,
    (by rw [hvalEvent]; exact hMValClose),
    hchiPrimeFull,
    (by rw [hpropEvent]; exact hMPropClose)⟩

end

end
end PCP.ABSSW
