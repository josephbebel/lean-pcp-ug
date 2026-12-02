import PCP.ABSSW.Algorithm8.PropernessZeroSoundness

/-!
# Algorithm 8 soundness: Equations (16) and (17) at fixed shifts

The soundness proof of Section 7 of TR26-134 first selects self-correction shifts `R` at which
the derived validity and properness oracles are close to their honest encodings. This file
proves the remaining deterministic part: at such fixed shifts, the soundness of the two ZERO
calls gives Equations (16) and (17), `Val̃ = χ̃³ - 1` vanishing on `H^m` and `Prop̃` vanishing on
`H^(2m)`, and with Claim 7.3 these say that `χ̃` takes the values `1, ω, ω²` on the grid and
differs across every edge.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The fixed-shift part of the Section 7 soundness proof. Suppose the shifts `RValidity` and
`RProperness` give derived oracles within `deltaValidity`, `deltaProperness` of their honest
encodings, the certificate oracles are that close to degree-one encodings of low-degree
`MValidity`, `MProperness`, and the ZERO rejection masses are at most `etaValidity`,
`etaProperness`, with the numerical conditions of the ZERO soundness theorem. If moreover
`chiDoublePrime = χ(X) - χ(Y)` (Claim 7.3), then `χ` takes a value in `{1, ω, ω²}` at every grid
point, and `χ(a) ≠ χ(b)` for all grid points `a, b` with `Ê(a, b) ≠ 0`. -/
theorem algorithm8FixedShifts_zero_soundness_implies_color_and_proper
    {m m1 c d dValidity dProperness t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [CharP F 2] (hcEven : Even c) {zeta omega : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1)) (homega : omega ^ 3 = 1)
    (hone : omega ≠ 1) (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (hH : 1 ≤ H.card)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chi : MvPolynomial (Fin m) F)
    (chiDoublePrime : MvPolynomial (Fin (m + m)) F)
    (RValidity RProperness : DegreeHadamardQuery t 3)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (hvalidityDegree : (threeColorValidityPolynomial chi).totalDegree ≤ dValidity)
    (hpropernessDegree :
      (threeColorPropernessPolynomial edgeIndicator chiDoublePrime).totalDegree ≤ dProperness)
    (MValidity : MvPolynomial (Fin (m + m)) F)
    (hMValidity : MValidity.totalDegree ≤ 4 * c * d)
    (MProperness : MvPolynomial (Fin ((m + m) + (m + m))) F)
    (hMProperness : MProperness.totalDegree ≤ 4 * c * d)
    (deltaValidity etaValidity deltaProperness etaProperness : ℝ)
    (hValidityCertificate :
      letI : Fintype Fˣ := Fintype.ofFinite _
      letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
        weightedNewLCTestSampleFintype (m + m) m1 c t 1
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
        dsimp [zeroGridSample]
        infer_instance
      Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis le_rfl
        valCertificate MValidity) ≤ deltaValidity)
    (hValidityDistance :
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      algorithm8ValidityReceivedDistance basis receivedChi chi RValidity ≤ deltaValidity)
    (hValidityReject :
      letI : Fintype Fˣ := Fintype.ofFinite _
      letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
        weightedNewLCTestSampleFintype (m + m) m1 c t 1
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
        dsimp [zeroGridSample]
        infer_instance
      algorithm8ValidityZeroRejectMass H basis zeta receivedChi RValidity
        valCertificate valCertificateLines ≤ etaValidity)
    (hValidityOrigin : 2 * (etaValidity +
      newLCFixedPointFailureBound (F := F) c (4 * c * d) etaValidity
        (2 * deltaValidity)) < 1 - (4 * c * d : ℝ) / (Fintype.card F : ℝ))
    (hValidityGraph : 2 * (etaValidity +
      newLCFixedPointFailureBound (F := F) c (4 * c * d) etaValidity
        (2 * deltaValidity) + 2 * deltaValidity) <
        1 - ((max (4 * c * d) dValidity * H.card : ℕ) : ℝ) /
          (Fintype.card F : ℝ))
    (hPropernessCertificate :
      letI : Fintype Fˣ := Fintype.ofFinite _
      letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
        weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
        dsimp [zeroGridSample]
        infer_instance
      Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis le_rfl
        propernessCertificate MProperness) ≤ deltaProperness)
    (hPropernessDistance :
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      algorithm8PropernessReceivedDistance basis edgeIndicator chiDoublePrime
        receivedChiPrime RProperness ≤ deltaProperness)
    (hPropernessReject :
      letI : Fintype Fˣ := Fintype.ofFinite _
      letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
        weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
        dsimp [zeroGridSample]
        infer_instance
      algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator receivedChiPrime
        RProperness propernessCertificate propernessCertificateLines ≤ etaProperness)
    (hPropernessOrigin : 2 * (etaProperness +
      newLCFixedPointFailureBound (F := F) c (4 * c * d) etaProperness
        (2 * deltaProperness)) < 1 - (4 * c * d : ℝ) / (Fintype.card F : ℝ))
    (hPropernessGraph : 2 * (etaProperness +
      newLCFixedPointFailureBound (F := F) c (4 * c * d) etaProperness
        (2 * deltaProperness) + 2 * deltaProperness) <
        1 - ((max (4 * c * d) dProperness * H.card : ℕ) : ℝ) /
          (Fintype.card F : ℝ))
    (hclaim73 : chiDoublePrime = threeColorDifferencePolynomial chi) :
    (∀ a : Fin m → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
        MvPolynomial.eval a chi = omega ^ 2) ∧
      ∀ a b : Fin m → F, (∀ i, a i ∈ H) → (∀ i, b i ∈ H) →
        MvPolynomial.eval (Fin.addCases a b) edgeIndicator ≠ 0 →
          MvPolynomial.eval a chi ≠ MvPolynomial.eval b chi := by
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  have hvalid : ∀ a : Fin m → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a (threeColorValidityPolynomial chi) = 0 :=
    algorithm8ValidityReceivedOracle_zero_soundness hcEven hzeta hroom hfield H hH basis
      receivedChi chi RValidity valCertificate valCertificateLines hc hcm hd hvalidityDegree
      MValidity hMValidity deltaValidity etaValidity hValidityCertificate hValidityDistance
      hValidityReject hValidityOrigin hValidityGraph
  have hproper : ∀ ab : Fin (m + m) → F, (∀ i, ab i ∈ H) →
      MvPolynomial.eval ab
        (threeColorPropernessPolynomial edgeIndicator chiDoublePrime) = 0 :=
    algorithm8PropernessReceivedOracle_zero_soundness hcEven hzeta hroom hfield H hH basis
      edgeIndicator chiDoublePrime receivedChiPrime RProperness propernessCertificate
      propernessCertificateLines hc hcm hd hpropernessDegree MProperness hMProperness
      deltaProperness etaProperness hPropernessCertificate hPropernessDistance
      hPropernessReject hPropernessOrigin hPropernessGraph
  exact threeColor_grid_vanishing_of_claim73_implies_color_and_proper H edgeIndicator chi
    chiDoublePrime omega homega hone hclaim73 hvalid hproper

end

end
end PCP.ABSSW
