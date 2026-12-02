import PCP.ABSSW.Algorithm8.Corrected.Recovery

/-!
# Corrected Algorithm 8: simultaneous recovery of the four polynomials

This file combines the four recovery theorems of
`PCP.ABSSW.Algorithm8.Corrected.Recovery` (Amireddy–Behera–Srinivasan–Sudan–Willumsgaard,
*A simple algebraic proof of the PCP theorem*, Section 7) into one statement, with the
properness oracle instantiated as `algorithm8PropernessReceivedOracle`. It is the first step of
the finite-parameter soundness theorem for corrected Algorithm 8.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- If `4 M(G) ≤ 1/100000`, where `G` is the global rejection probability of corrected
Algorithm 8 and `M = newLDTTheorem41Budget c ρ G` is the Theorem 4.1 error term, then there are
polynomials `χ`, `M_Val`, `χ'`, `M_Prop`, each of total degree at most `4cd`, whose Hadamard
encodings agree with `receivedChi`, `valCertificate`, `colorDifference` and
`propernessCertificate` up to the bounds of `algorithm8CorrectedChi_recover`,
`algorithm8CorrectedVal_recover`, `algorithm8CorrectedColor_recover` and
`algorithm8CorrectedProper_recover`. -/
theorem algorithm8Corrected_recover_all
    {m m1 c d t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [CharP F 2]
    [Fintype (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    (hcEven : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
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
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F)
    (hsmall :
      letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
        algorithm8SampleFintype m m1 c t
      let G := Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
        receivedChi chiLines valCertificate valCertificateLines colorDifference
        colorDifferenceLines propernessCertificate propernessCertificateLines
        (fun R => algorithm8PropernessReceivedOracle basis edgeIndicator colorDifference R))
      let rho : ℝ :=
        ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
      4 * newLDTTheorem41Budget c rho G ≤ 1 / 100000) :
    letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    let G := Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
      receivedChi chiLines valCertificate valCertificateLines colorDifference
      colorDifferenceLines propernessCertificate propernessCertificateLines
      (fun R => algorithm8PropernessReceivedOracle basis edgeIndicator colorDifference R))
    let rho : ℝ :=
      ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
    let M := newLDTTheorem41Budget c rho G
    ∃ chi MVal chiPrime MProp,
      chi.totalDegree ≤ 4 * c * d ∧
      MVal.totalDegree ≤ 4 * c * d ∧
      chiPrime.totalDegree ≤ 4 * c * d ∧
      MProp.totalDegree ≤ 4 * c * d ∧
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 3 =>
        receivedChi p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 chi)) p.2) ≤
        G + G / (1 / 20 : ℝ) + 4 * M ∧
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
        receivedChi p.1 (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chi))
            (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2)) ≤
        3 * G + G / (1 / 20 : ℝ) + 4 * M ∧
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 1 =>
        valCertificate p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 MVal)) p.2) ≤
        3 * G + G / (1 / 20 : ℝ) + 4 * M ∧
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 3 =>
        colorDifference p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 chiPrime)) p.2) ≤
        G + G / (1 / 20 : ℝ) + 4 * M ∧
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 1 =>
        colorDifference p.1 (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrime))
            (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2)) ≤
        3 * G + G / (1 / 20 : ℝ) + 4 * M ∧
      Probability.eventProb (fun p :
        (Fin ((m + m) + (m + m)) → F) × DegreeHadamardQuery t 1 =>
        propernessCertificate p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 MProp)) p.2) ≤
        3 * G + G / (1 / 20 : ℝ) + 4 * M := by
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  obtain ⟨chi, hchiDegree, hchiFull, hchiOne⟩ :=
    algorithm8CorrectedChi_recover hcEven hzeta hroom hfield H basis receivedChi chiLines
      valCertificate valCertificateLines colorDifference colorDifferenceLines
      propernessCertificate propernessCertificateLines
      (fun R => algorithm8PropernessReceivedOracle basis edgeIndicator colorDifference R)
      hc hcm hd htabfield hsmall
  obtain ⟨MVal, hMValDegree, hMValClose⟩ :=
    algorithm8CorrectedVal_recover hcEven hzeta hroom hfield H basis receivedChi chiLines
      valCertificate valCertificateLines colorDifference colorDifferenceLines
      propernessCertificate propernessCertificateLines
      (fun R => algorithm8PropernessReceivedOracle basis edgeIndicator colorDifference R)
      hc hcm hd htabfield hsmall
  obtain ⟨chiPrime, hchiPrimeDegree, hchiPrimeFull, hchiPrimeOne⟩ :=
    algorithm8CorrectedColor_recover hcEven hzeta hroom hfield H basis receivedChi chiLines
      valCertificate valCertificateLines colorDifference colorDifferenceLines
      propernessCertificate propernessCertificateLines
      (fun R => algorithm8PropernessReceivedOracle basis edgeIndicator colorDifference R)
      hc hcm hd htabfield hsmall
  obtain ⟨MProp, hMPropDegree, hMPropClose⟩ :=
    algorithm8CorrectedProper_recover hcEven hzeta hroom hfield H basis receivedChi chiLines
      valCertificate valCertificateLines colorDifference colorDifferenceLines
      propernessCertificate propernessCertificateLines
      (fun R => algorithm8PropernessReceivedOracle basis edgeIndicator colorDifference R)
      hc hcm hd htabfield hsmall
  exact ⟨chi, MVal, chiPrime, MProp, hchiDegree, hMValDegree, hchiPrimeDegree,
    hMPropDegree, hchiFull, hchiOne, hMValClose, hchiPrimeFull, hchiPrimeOne,
    hMPropClose⟩

end

end
end PCP.ABSSW
