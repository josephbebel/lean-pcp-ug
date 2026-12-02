import PCP.ABSSW.Algorithm8.Corrected.Verifier
import PCP.ABSSW.Algorithm8.Corrected.Claim73

/-!
# Claim 7.3 in terms of the rejection probability of the corrected Algorithm 8

Claim 7.3 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (*A simple algebraic proof of the PCP
theorem*, ECCC TR26-134) with the Line 8 error bounded by the rejection probability `G` of the
corrected Algorithm 8 (`algorithm8Line8_eventProb_le_correctedGlobal`). It is deduced from
`algorithm8CorrectedClaim73_eq_of_degreeOneBounds`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- Claim 7.3 at the rejection probability `G` of the corrected Algorithm 8 on the oracle `D`. Let
`χ` and `χ'` have total degree at most `4cd`, and suppose the received `χ` and colour-difference
tables disagree with the encodings of `χ` and `χ'` on degree-one queries with probability at
most `B`. If `2 · (G + 6B) < 1 - 4cd / |F|`, then `χ' = χ(X) - χ(Y)`. -/
theorem algorithm8CorrectedClaim73_of_globalRate
    {m m1 c d t : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [CharP F 2]
    [Fintype (Algorithm8Line8Residual (F := F) m m1 c t)]
    [Nonempty (Algorithm8Line8Residual (F := F) m m1 c t)]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) {zeta : F}
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (G B : ℝ)
    (hG :
      letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
        algorithm8SampleFintype m m1 c t
      G = D.globalRate H basis zeta)
    (chi : MvPolynomial (Fin m) F)
    (chiPrime : MvPolynomial (Fin (m + m)) F)
    (hchiDegree : chi.totalDegree ≤ 4 * c * d)
    (hchiPrimeDegree : chiPrime.totalDegree ≤ 4 * c * d)
    (hchiOne :
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
        D.receivedChi p.1 (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chi))
            (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2)) ≤ B)
    (hchiPrimeOne :
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 1 =>
        D.colorDifference p.1 (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrime))
            (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2)) ≤ B)
    (hmargin : 2 * (G + 6 * B) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ)) :
    chiPrime = threeColorDifferencePolynomial chi := by
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  have hGExpanded : G = Probability.eventProb
      (algorithm8CorrectedGlobalRejectEvent H basis zeta D.receivedChi D.chiLines
        D.valCertificate D.valCertificateLines D.colorDifference D.colorDifferenceLines
        D.propernessCertificate D.propernessCertificateLines
        (fun R => algorithm8PropernessReceivedOracle basis D.edgeIndicator D.colorDifference R)) := by
    simpa only [Algorithm8CorrectedOracleData.globalRate,
      Algorithm8CorrectedOracleData.globalRejectEvent] using hG
  have hline := algorithm8Line8_eventProb_le_correctedGlobal H basis zeta D.receivedChi
    D.chiLines D.valCertificate D.valCertificateLines D.colorDifference D.colorDifferenceLines
    D.propernessCertificate D.propernessCertificateLines
    (fun R => algorithm8PropernessReceivedOracle basis D.edgeIndicator D.colorDifference R)
  have hlineG : Probability.eventProb (fun p :
      ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t =>
      D.colorDifference (Fin.addCases p.1.1 p.1.2)
          (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) p.2) ≠
        D.receivedChi p.1.1 (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) p.2) -
          D.receivedChi p.1.2
            (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) p.2)) ≤ G := by
    apply hline.trans
    exact hGExpanded.symm.le
  have hmargin' : 2 * (G + 2 * B + 2 * B + 2 * B) <
      1 - ((4 * c * d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    nlinarith
  exact algorithm8CorrectedClaim73_eq_of_degreeOneBounds basis D.receivedChi
    D.colorDifference chi chiPrime hchiDegree hchiPrimeDegree hlineG hchiOne
    hchiPrimeOne hmargin'

end

end
end PCP.ABSSW
