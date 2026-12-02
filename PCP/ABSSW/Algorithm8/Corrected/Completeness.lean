import PCP.ABSSW.Algorithm8.Corrected.Proof

/-!
# Perfect completeness of the corrected Algorithm 8

The corrected Algorithm 8 (Section 7 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *A simple
algebraic proof of the PCP theorem*, ECCC TR26-134, with the barycentric syntactic test of
`ERRATA.md` E139 in Line 6) differs from the printed one only in Algorithm 5's syntactic check.
This file proves that the honest tables pass the four corrected Line 6 tests and the two ZERO
calls, and concludes that a proper three-colouring gives a binary proof
(`Algorithm8CorrectedProof`) that the corrected verifier accepts on every random tape
(`exists_algorithm8CorrectedProofReject_honest_not`).
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- None of the four corrected Line 6 tests rejects the honest tables of `χ`, the validity
certificate, the colour difference and the properness certificate, on any sample. -/
theorem algorithm8CorrectedLine6Reject_honest_not {m m1 c D t : ℕ}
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
    ¬ algorithm8CorrectedLine6Reject basis zeta (by omega) (by omega)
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
  unfold algorithm8CorrectedLine6Reject
  rintro (hchiReject | hvalReject | hcolorDifferenceReject | hpropernessReject)
  · exact weightedNewLDTReject_honest_not basis (by omega) hc hzeta hm1 chi hchi hd
      chiSample hchiReject
  · exact weightedNewLDTReject_honest_not basis (by omega) hc hzeta hm1 valCertificate
      hvalCertificate hd valCertificateSample hvalReject
  · exact weightedNewLDTReject_honest_not basis (by omega) hc hzeta hm1 colorDifference
      hcolorDifference hd colorDifferenceSample hcolorDifferenceReject
  · exact weightedNewLDTReject_honest_not basis (by omega) hc hzeta hm1 propernessCertificate
      hpropernessCertificate hd propernessCertificateSample hpropernessReject

/-- ZERO does not reject the honest tables of `P` and of a certificate `M` with `M = 0` at the
origin point and `M = P` at the graph point, when the line table of `M` is built for any degree
bound `d ≥ deg M` (with `d < m1 ^ c`). `zeroGridReject_honest_not` is the case of the exact
degree; Algorithm 8 builds all its line tables for the common bound `D`. -/
theorem zeroGridReject_honest_not_of_degree_bound
    {m m1 c d t r : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (Z : (Fin m → F) → Fin m → F)
    (P : MvPolynomial (Fin m) F)
    (M : MvPolynomial (Fin (m + m)) F)
    (hMdegree : M.totalDegree ≤ d) (hd : d < m1 ^ c)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (hzero : MvPolynomial.eval (zeroGridOrigin a) M = 0)
    (hgraph : MvPolynomial.eval (zeroGridGraphPoint Z a) M =
      MvPolynomial.eval a P)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :
    ¬ zeroGridReject Z basis zeta hr
      (zeroGridHonestTable basis P)
      (zeroGridHonestTable basis M)
      (zeroGridHonestLineTable basis M hm1 d hMdegree hd) a L s := by
  have horigin := weightedNewLC_honest_not_and_value
    basis hr hc hzeta hm1 M hMdegree hd (zeroGridOrigin a) L s
  have hgraphPoint := weightedNewLC_honest_not_and_value
    basis hr hc hzeta hm1 M hMdegree hd (zeroGridGraphPoint Z a) L s
  unfold zeroGridReject
  dsimp only [zeroGridHonestTable, zeroGridHonestLineTable]
  rintro (hreject | hvalue | hreject | hvalue)
  · exact horigin.1 hreject
  · apply hvalue
    unfold zeroGridHonestLineTable
    rw [horigin.2, degreeHadamardEncode_basis_homogeneousHadamardDegreeQuery]
    simp [homogeneousHadamardEncode, hzero]
  · exact hgraphPoint.1 hreject
  · apply hvalue
    unfold zeroGridHonestLineTable
    rw [hgraphPoint.2, hgraph]

/-- On the honest `χ` table, Line 4's self-corrected validity word agrees with the honest table of
the validity polynomial of `χ` at every degree-one query, for every shift `R`. -/
theorem algorithm8ValidityReceivedOracle_honest
    [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (chi : MvPolynomial (Fin m) F) (R : DegreeHadamardQuery t 3)
    (a : Fin m → F) (Q : DegreeHadamardQuery t 1) :
    algorithm8ValidityReceivedOracle basis (zeroGridHonestTable basis chi) R a Q =
      zeroGridHonestTable basis (threeColorValidityPolynomial chi) a Q := by
  unfold algorithm8ValidityReceivedOracle zeroGridHonestTable
  rw [degreeHadamardSelfCorrect_honest]
  exact degreeHadamardEncode_algorithm8ValidityLiftQuery basis chi a Q

/-- On the honest colour-difference table, Line 5's self-corrected properness word agrees with the
honest table of the properness polynomial at every degree-one query, for every shift `R`. -/
theorem algorithm8PropernessReceivedOracle_honest
    [Algebra (ZMod 2) F] {m t : ℕ}
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (chi : MvPolynomial (Fin m) F) (R : DegreeHadamardQuery t 3)
    (ab : Fin (m + m) → F) (Q : DegreeHadamardQuery t 1) :
    algorithm8PropernessReceivedOracle basis edgeIndicator
      (zeroGridHonestTable basis (threeColorDifferencePolynomial chi)) R ab Q =
      zeroGridHonestTable basis (threeColorPropernessFromColorPolynomial edgeIndicator chi)
        ab Q := by
  unfold algorithm8PropernessReceivedOracle zeroGridHonestTable
  rw [degreeHadamardSelfCorrect_honest]
  exact degreeHadamardEncode_algorithm8PropernessAffineLiftQuery basis edgeIndicator
    (threeColorDifferencePolynomial chi) ab Q

/-- Perfect completeness of the corrected Algorithm 8. If `χ` takes values in `{1, ω, ω²}` on
`H^m`, `χ(a) ≠ χ(b)` for `a, b ∈ H^m` whenever the edge indicator is nonzero at `(a, b)`, `χ`
and the edge indicator have total degree at most `h · m` and `2 · h · m`, and
`5 · h · m ≤ D < m1 ^ c`, then there is a binary proof that the corrected verifier accepts on
every random tape. -/
theorem exists_algorithm8CorrectedProofReject_honest_not {m h m1 c D t : ℕ}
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
    ∃ proof : Algorithm8CorrectedProof (F := F) m m1 c t,
      ∀ s : Algorithm8Sample (F := F) m m1 c t,
        ¬ algorithm8CorrectedProofReject H basis zeta edgeIndicator proof s := by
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
  let oracleData : Algorithm8CorrectedOracleData (F := F) m m1 c t :=
    {
    edgeIndicator := edgeIndicator
    receivedChi := zeroGridHonestTable basis chi
    chiLines := zeroGridHonestLineTable basis chi hm1 D hchiDegree hD
    valCertificate := zeroGridHonestTable basis valCertificate
    valCertificateLines := zeroGridHonestLineTable basis valCertificate hm1 D
      hvalCertificateDegree hD
    colorDifference := zeroGridHonestTable basis (threeColorDifferencePolynomial chi)
    colorDifferenceLines := zeroGridHonestLineTable basis
      (threeColorDifferencePolynomial chi) hm1 D hcolorDifferenceDegree hD
    propernessCertificate := zeroGridHonestTable basis propernessCertificate
    propernessCertificateLines := zeroGridHonestLineTable basis propernessCertificate hm1 D
      hpropernessCertificateDegree hD
    }
  refine ⟨algorithm8CorrectedProofOfOracleData oracleData, ?_⟩
  intro s hreject
  have hdecoded := (algorithm8CorrectedProofReject_proofOf H basis zeta oracleData s).mp hreject
  dsimp [Algorithm8CorrectedOracleData.globalRejectEvent, oracleData] at hdecoded
  unfold algorithm8CorrectedGlobalRejectEvent at hdecoded
  rcases hdecoded with hline6 | hvalidity | hconsistency | hproperness
  · exact algorithm8CorrectedLine6Reject_honest_not basis hc hzeta hm1 hD chi hchiDegree
      valCertificate hvalCertificateDegree (threeColorDifferencePolynomial chi)
      hcolorDifferenceDegree propernessCertificate hpropernessCertificateDegree
      s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 hline6
  · apply zeroGridReject_honest_not_of_degree_bound basis (by omega) hc hzeta hm1
      (zeroGridVanishingEvaluationMap H) (threeColorValidityPolynomial chi)
      valCertificate hvalCertificateDegree hD s.2.1.1 s.2.1.2.1
      (by
        exact hvalOrigin s.2.1.1)
      (by
        change MvPolynomial.eval
            (zeroGridGraphPoint
              (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i))
              s.2.1.1) valCertificate =
            MvPolynomial.eval s.2.1.1 (threeColorValidityPolynomial chi)
        exact hvalGraph s.2.1.1)
      s.2.1.2.2
    exact (zeroGridReject_congr_homogeneous (zeroGridVanishingEvaluationMap H) basis zeta
      (by omega) (algorithm8ValidityReceivedOracle basis (zeroGridHonestTable basis chi) s.1)
      (zeroGridHonestTable basis (threeColorValidityPolynomial chi))
      (zeroGridHonestTable basis valCertificate)
      (zeroGridHonestLineTable basis valCertificate hm1 D hvalCertificateDegree hD)
      (fun x L => algorithm8ValidityReceivedOracle_honest basis chi s.1 x
        (homogeneousHadamardDegreeQuery (by omega) L))
      s.2.1.1 s.2.1.2.1 s.2.1.2.2).mp hvalidity
  · exact hconsistency (threeColorDifference_hadamard_consistency basis (by omega) chi
      s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.1)
  · apply zeroGridReject_honest_not_of_degree_bound basis (by omega) hc hzeta hm1
      (zeroGridVanishingEvaluationMap H)
      (threeColorPropernessFromColorPolynomial edgeIndicator chi)
      propernessCertificate hpropernessCertificateDegree hD
      s.2.2.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.2.2.1
      (by
        exact hpropernessOrigin s.2.2.2.2.2.2.2.2.2.1)
      (by
        change MvPolynomial.eval
            (zeroGridGraphPoint
              (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i))
              s.2.2.2.2.2.2.2.2.2.1) propernessCertificate =
            MvPolynomial.eval s.2.2.2.2.2.2.2.2.2.1
              (threeColorPropernessFromColorPolynomial edgeIndicator chi)
        exact hpropernessGraph s.2.2.2.2.2.2.2.2.2.1)
      s.2.2.2.2.2.2.2.2.2.2.2
    exact (zeroGridReject_congr_homogeneous (zeroGridVanishingEvaluationMap H) basis zeta
      (by omega) (algorithm8PropernessReceivedOracle basis edgeIndicator
        (zeroGridHonestTable basis (threeColorDifferencePolynomial chi)) s.1)
      (zeroGridHonestTable basis (threeColorPropernessFromColorPolynomial edgeIndicator chi))
      (zeroGridHonestTable basis propernessCertificate)
      (zeroGridHonestLineTable basis propernessCertificate hm1 D
        hpropernessCertificateDegree hD)
      (fun x L => algorithm8PropernessReceivedOracle_honest basis edgeIndicator chi s.1 x
        (homogeneousHadamardDegreeQuery (by omega) L))
      s.2.2.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.2.2.1
      s.2.2.2.2.2.2.2.2.2.2.2).mp hproperness

end

end
end PCP.ABSSW
