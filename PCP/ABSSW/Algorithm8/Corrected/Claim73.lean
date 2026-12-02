import PCP.ABSSW.Algorithm8.Corrected.Recovery
import PCP.ABSSW.Algorithm8.Corrected.Line8

/-!
# Corrected Algorithm 8, Claim 7.3

Claim 7.3 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (*A simple algebraic proof of the PCP
theorem*, ECCC TR26-134): if Algorithm 8 rejects with small probability, the polynomial `χ'`
recovered from the colour-difference table equals `χ(X) - χ(Y)`, where `χ` is the polynomial
recovered from the colouring table. The hypotheses are three error probabilities: the Line 8
consistency check, and the distances of the two received tables, on degree-one queries, from the
encodings of `χ` and `χ'` (Equations (12) and (14) of the paper).
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- Claim 7.3 from separate error bounds. Let `χ` and `χ'` have total degree at most `d`. If the
Line 8 check `χ'(a, b) = χ(a) - χ(b)` on homogeneous queries fails with probability at most
`epsilonLine`, and the received `χ` and `χ'` tables disagree with the encodings of `χ` and `χ'` on
degree-one queries with probability at most `epsilonChi` and `epsilonPrime`, and
`2 · (epsilonLine + 2 · epsilonPrime + 4 · epsilonChi) < 1 - d / |F|`, then
`χ' = χ(X) - χ(Y)`. -/
theorem algorithm8CorrectedClaim73_eq_of_degreeOneBounds
    [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m t d : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifference : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chi : MvPolynomial (Fin m) F)
    (chiPrime : MvPolynomial (Fin (m + m)) F)
    (hchiDegree : chi.totalDegree ≤ d)
    (hchiPrimeDegree : chiPrime.totalDegree ≤ d)
    {epsilonLine epsilonChi epsilonPrime : ℝ}
    (hline : Probability.eventProb (fun p :
        ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t =>
        colorDifference (Fin.addCases p.1.1 p.1.2)
            (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) p.2) ≠
          receivedChi p.1.1 (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) p.2) -
            receivedChi p.1.2
              (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) p.2)) ≤ epsilonLine)
    (hchi : letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
        receivedChi p.1 (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chi))
            (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2)) ≤ epsilonChi)
    (hprime : letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 1 =>
        colorDifference p.1 (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrime))
            (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2)) ≤ epsilonPrime)
    (hsmall : 2 * (epsilonLine + 2 * epsilonPrime + 2 * epsilonChi + 2 * epsilonChi) <
      1 - (d : ℝ) / (Fintype.card F : ℝ)) :
    chiPrime = threeColorDifferencePolynomial chi := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  have hchiHom : Probability.eventProb (fun p :
      (Fin m → F) × HomogeneousHadamardQuery t =>
      receivedChi p.1 (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) p.2) ≠
        homogeneousHadamardEncode (basis.repr (MvPolynomial.eval p.1 chi)) p.2) ≤
      2 * epsilonChi := by
    simpa only [degreeHadamardEncode_homogeneousHadamardDegreeQuery] using
      (eventProb_homogeneousDegreeOneSlice_le_two_mul
        (fun p : (Fin m → F) × DegreeHadamardQuery t 3 =>
          receivedChi p.1 p.2 ≠
            degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chi)) p.2)).trans
        (by
          simpa only using mul_le_mul_of_nonneg_left hchi (by norm_num : (0 : ℝ) ≤ 2))
  have hprimeHom : Probability.eventProb (fun p :
      (Fin (m + m) → F) × HomogeneousHadamardQuery t =>
      colorDifference p.1 (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) p.2) ≠
        homogeneousHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrime)) p.2) ≤
      2 * epsilonPrime := by
    simpa only [degreeHadamardEncode_homogeneousHadamardDegreeQuery] using
      (eventProb_homogeneousDegreeOneSlice_le_two_mul
        (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 3 =>
          colorDifference p.1 p.2 ≠
            degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrime)) p.2)).trans
        (by
          simpa only using mul_le_mul_of_nonneg_left hprime (by norm_num : (0 : ℝ) ≤ 2))
  let sourceReindex :
      ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t ≃
        (Fin (m + m) → F) × HomogeneousHadamardQuery t :=
    Equiv.prodCongr (finAddCasesFunctionEquiv (F := F) m) (Equiv.refl _)
  have hprimePair : Probability.eventProb (fun p :
      ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t =>
      colorDifference (Fin.addCases p.1.1 p.1.2)
          (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) p.2) ≠
        homogeneousHadamardEncode
          (basis.repr (MvPolynomial.eval (Fin.addCases p.1.1 p.1.2) chiPrime)) p.2) ≤
      2 * epsilonPrime := by
    calc
      Probability.eventProb (fun p :
          ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t =>
          colorDifference (Fin.addCases p.1.1 p.1.2)
              (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) p.2) ≠
            homogeneousHadamardEncode
              (basis.repr (MvPolynomial.eval (Fin.addCases p.1.1 p.1.2) chiPrime)) p.2) =
          Probability.eventProb (fun p :
            (Fin (m + m) → F) × HomogeneousHadamardQuery t =>
            colorDifference p.1 (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) p.2) ≠
              homogeneousHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrime)) p.2) := by
        change Probability.eventProb (fun p =>
          colorDifference (sourceReindex p).1
              (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) (sourceReindex p).2) ≠
            homogeneousHadamardEncode
              (basis.repr (MvPolynomial.eval (sourceReindex p).1 chiPrime)) (sourceReindex p).2) = _
        simpa only [sourceReindex] using
          (PCP.DFKRS.DHK.eventProb_comp_equiv sourceReindex
            (fun p : (Fin (m + m) → F) × HomogeneousHadamardQuery t =>
              colorDifference p.1
                  (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) p.2) ≠
                homogeneousHadamardEncode
                  (basis.repr (MvPolynomial.eval p.1 chiPrime)) p.2))
      _ ≤ 2 * epsilonPrime := hprimeHom
  have hencoded := algorithm8Claim73_encodedMismatch_eventProb_le basis
    (fun a L => receivedChi a (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) L))
    (fun x L => colorDifference x (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) L))
    chi chiPrime hline hchiHom hprimePair
  have hdegree : (chiPrime - threeColorDifferencePolynomial chi).totalDegree ≤ d := by
    calc
      (chiPrime - threeColorDifferencePolynomial chi).totalDegree ≤
          max chiPrime.totalDegree (threeColorDifferencePolynomial chi).totalDegree :=
        MvPolynomial.totalDegree_sub _ _
      _ ≤ d := max_le hchiPrimeDegree
        ((threeColorDifferencePolynomial_totalDegree_le chi).trans hchiDegree)
  exact algorithm8Claim73_eq_of_encodedMismatch_small basis chi chiPrime hdegree hencoded hsmall

/-- Claim 7.3 with the error bounds of the corrected Algorithm 8: the Line 8 check fails with
probability at most `G`, and both degree-one table errors are at most `3G + 20G + 4M` (the
bound supplied by Theorem 4.1). If `2 · (G + 6 · (3G + 20G + 4M)) < 1 - d / |F|`, then
`χ' = χ(X) - χ(Y)`. -/
theorem algorithm8CorrectedClaim73_eq_of_globalBounds
    [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m t d : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifference : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chi : MvPolynomial (Fin m) F)
    (chiPrime : MvPolynomial (Fin (m + m)) F)
    (hchiDegree : chi.totalDegree ≤ d)
    (hchiPrimeDegree : chiPrime.totalDegree ≤ d)
    {G M : ℝ}
    (hline : Probability.eventProb (fun p :
        ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t =>
        colorDifference (Fin.addCases p.1.1 p.1.2)
            (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) p.2) ≠
          receivedChi p.1.1 (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) p.2) -
            receivedChi p.1.2
              (homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) p.2)) ≤ G)
    (hchi : letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
        receivedChi p.1 (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chi))
            (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2)) ≤
        3 * G + G / (1 / 20 : ℝ) + 4 * M)
    (hprime : letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 1 =>
        colorDifference p.1 (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrime))
            (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2)) ≤
        3 * G + G / (1 / 20 : ℝ) + 4 * M)
    (hsmall : 2 * (G + 6 * (3 * G + G / (1 / 20 : ℝ) + 4 * M)) <
      1 - (d : ℝ) / (Fintype.card F : ℝ)) :
    chiPrime = threeColorDifferencePolynomial chi := by
  apply algorithm8CorrectedClaim73_eq_of_degreeOneBounds basis receivedChi colorDifference
    chi chiPrime hchiDegree hchiPrimeDegree hline hchi hprime
  convert hsmall using 1 <;> ring

end

end
end PCP.ABSSW
