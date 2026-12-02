import PCP.ABSSW.Algorithm8.Corrected.Verifier

/-!
# Corrected Algorithm 8: recovery stated with a real-valued global rate

This file restates `algorithm8Corrected_recover_all` for a proof given as
`Algorithm8CorrectedOracleData`, with the global rejection probability of corrected Algorithm 8
replaced by a real number `G` and a hypothesis `G = D.globalRate H basis zeta`. Stating the
bounds in terms of a plain real `G` keeps later statements free of the dependent global-event
expression.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- `algorithm8Corrected_recover_all` for oracle data `D` with global rejection rate `G`: if
`4 M(G) ≤ 1/100000`, there are polynomials `χ`, `M_Val`, `χ'`, `M_Prop` of total degree at most
`4cd` whose Hadamard encodings are within `G + G/(1/20) + 4M` (degree-3 queries) or
`3G + G/(1/20) + 4M` (degree-one queries) of the corresponding tables of `D`. -/
theorem algorithm8Corrected_recover_all_at_globalRate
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
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F)
    (G : ℝ)
    (hG :
      letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
        algorithm8SampleFintype m m1 c t
      G = D.globalRate H basis zeta)
    (hsmall :
      let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
      4 * newLDTTheorem41Budget c rho G ≤ 1 / 100000) :
    letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) := algorithm8SampleFintype m m1 c t
    let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
    let M := newLDTTheorem41Budget c rho G
    ∃ chi MVal chiPrime MProp,
      chi.totalDegree ≤ 4 * c * d ∧ MVal.totalDegree ≤ 4 * c * d ∧
      chiPrime.totalDegree ≤ 4 * c * d ∧ MProp.totalDegree ≤ 4 * c * d ∧
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 3 =>
        D.receivedChi p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 chi)) p.2) ≤ G + G / (1 / 20 : ℝ) + 4 * M ∧
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
        D.receivedChi p.1 (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chi))
            (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2)) ≤
          3 * G + G / (1 / 20 : ℝ) + 4 * M ∧
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 1 =>
        D.valCertificate p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 MVal)) p.2) ≤
          3 * G + G / (1 / 20 : ℝ) + 4 * M ∧
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 3 =>
        D.colorDifference p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 chiPrime)) p.2) ≤
          G + G / (1 / 20 : ℝ) + 4 * M ∧
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 1 =>
        D.colorDifference p.1 (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrime))
            (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2)) ≤
          3 * G + G / (1 / 20 : ℝ) + 4 * M ∧
      Probability.eventProb (fun p : (Fin ((m + m) + (m + m)) → F) × DegreeHadamardQuery t 1 =>
        D.propernessCertificate p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 MProp)) p.2) ≤
          3 * G + G / (1 / 20 : ℝ) + 4 * M := by
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) := algorithm8SampleFintype m m1 c t
  let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let M := newLDTTheorem41Budget c rho G
  have hGExpanded : G = Probability.eventProb
      (algorithm8CorrectedGlobalRejectEvent H basis zeta D.receivedChi D.chiLines
        D.valCertificate D.valCertificateLines D.colorDifference D.colorDifferenceLines
        D.propernessCertificate D.propernessCertificateLines
        (fun R => algorithm8PropernessReceivedOracle basis D.edgeIndicator D.colorDifference R)) := by
    simpa only [Algorithm8CorrectedOracleData.globalRate,
      Algorithm8CorrectedOracleData.globalRejectEvent] using hG
  have hsmallRaw : 4 * newLDTTheorem41Budget c rho
      (Probability.eventProb (D.globalRejectEvent H basis zeta)) ≤ 1 / 100000 := by
    simpa only [rho, Algorithm8CorrectedOracleData.globalRejectEvent, ← hGExpanded] using hsmall
  obtain ⟨chi, MVal, chiPrime, MProp, hchiDegree, hMValDegree, hchiPrimeDegree,
      hMPropDegree, hchiFull, hchiOne, hMValClose, hchiPrimeFull, hchiPrimeOne,
      hMPropClose⟩ :=
    algorithm8Corrected_recover_all hcEven hzeta hroom hfield H basis D.edgeIndicator
      D.receivedChi D.chiLines D.valCertificate D.valCertificateLines D.colorDifference
      D.colorDifferenceLines D.propernessCertificate D.propernessCertificateLines
      hc hcm hd htabfield hsmallRaw
  refine ⟨chi, MVal, chiPrime, MProp, hchiDegree, hMValDegree, hchiPrimeDegree,
    hMPropDegree, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [rho, M, ← hGExpanded] using hchiFull
  · simpa only [rho, M, ← hGExpanded] using hchiOne
  · simpa only [rho, M, ← hGExpanded] using hMValClose
  · simpa only [rho, M, ← hGExpanded] using hchiPrimeFull
  · simpa only [rho, M, ← hGExpanded] using hchiPrimeOne
  · simpa only [rho, M, ← hGExpanded] using hMPropClose

end

end
end PCP.ABSSW
