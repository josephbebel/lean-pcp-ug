import PCP.ABSSW.Algorithm8.PropernessGlobal

/-!
# Algorithm 8: Equation (17) with the self-correction shift fixed

This file applies Theorem 6.1 (soundness of the ZERO test) to the second ZERO call of
Algorithm 8, the properness test, after the Line-5 self-correction shift `R` has been fixed. It
also selects a shift `R` that is good both for the Line-5 distance and for the Line-9 rejection
probability.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- Selection of a good shift for Equation (17). If `receivedChiPrime` is `ε`-close to the
encoding of `chiPrimeTilde` and the average over `R` of the Line-9 ZERO rejection probability is
at most `η`, then some shift `R` has Line-5 distance plus Line-9 rejection probability at most
`2ε + η`. -/
theorem algorithm8PropernessReceivedOracle_exists_good_R
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator chiPrimeTilde : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    {epsilon eta : ℝ}
    (hclose : letI : Fintype (DegreeHadamardQuery t 3) :=
      degreeHadamardQueryFintype t 3
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 3 =>
        receivedChiPrime p.1 p.2 ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrimeTilde)) p.2) ≤
        epsilon)
    (hzero : letI : Fintype Fˣ := Fintype.ofFinite _
      letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
      letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
        weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
      letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
        dsimp [zeroGridSample]
        infer_instance
      letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
      Probability.avg (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator
        receivedChiPrime · propernessCertificate propernessCertificateLines) ≤ eta) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
      weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
    letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
      dsimp [zeroGridSample]
      infer_instance
    letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
    ∃ R : DegreeHadamardQuery t 3,
      algorithm8PropernessReceivedDistance basis edgeIndicator chiPrimeTilde
          receivedChiPrime R +
        algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator receivedChiPrime R
          propernessCertificate propernessCertificateLines ≤
        2 * epsilon + eta := by
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  exact exists_common_good_of_avg_bounds
    (algorithm8PropernessReceivedDistance basis edgeIndicator chiPrimeTilde receivedChiPrime)
    (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator receivedChiPrime ·
      propernessCertificate propernessCertificateLines)
    (algorithm8PropernessReceivedDistance_avg_le_two basis edgeIndicator chiPrimeTilde
      receivedChiPrime hclose) hzero

/-- Equation (17) at a fixed shift `R`. Suppose the properness certificate is `δ`-close to the
degree-one encoding of a polynomial `M` of total degree at most `4cd`, the Line-5 properness
oracle at `R` is `δ`-close to the encoding of the properness polynomial of `chiPrimeTilde`, the
Line-9 ZERO rejection probability at `R` is at most `η`, and the two numerical threshold
conditions of Theorem 6.1 hold. Then the properness polynomial
`threeColorPropernessPolynomial edgeIndicator chiPrimeTilde` vanishes at every point of `H^(2m)`. -/
theorem algorithm8PropernessReceivedOracle_zero_soundness
    {m m1 c d dP t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [CharP F 2] (hcEven : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (hH : 1 ≤ H.card)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator chiPrimeTilde : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (R : DegreeHadamardQuery t 3)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (hpropernessDegree :
      (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde).totalDegree ≤ dP)
    (M : MvPolynomial (Fin ((m + m) + (m + m))) F)
    (hM : M.totalDegree ≤ 4 * c * d) (delta eta : ℝ) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
      weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
      dsimp [zeroGridSample]
      infer_instance
    Probability.eventProb (zeroGridCertificateDegreeOneMismatch basis le_rfl
      propernessCertificate M) ≤ delta →
    algorithm8PropernessReceivedDistance basis edgeIndicator chiPrimeTilde
      receivedChiPrime R ≤ delta →
    algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator receivedChiPrime R
      propernessCertificate propernessCertificateLines ≤ eta →
    2 * (eta + newLCFixedPointFailureBound (F := F) c (4 * c * d) eta
      (2 * delta)) < 1 - (4 * c * d : ℝ) / (Fintype.card F : ℝ) →
    2 * (eta + newLCFixedPointFailureBound (F := F) c (4 * c * d) eta
      (2 * delta) + 2 * delta) <
        1 - ((max (4 * c * d) dP * H.card : ℕ) : ℝ) / (Fintype.card F : ℝ) →
    ∀ ab : Fin (m + m) → F, (∀ i, ab i ∈ H) →
      MvPolynomial.eval ab (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde) = 0 := by
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  intro hpiM hdistance hrejection horiginThreshold hgraphThreshold
  apply zeroGrid_theorem61_soundness hcEven hzeta hroom hfield basis le_rfl H hH
    (algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime R)
    propernessCertificate propernessCertificateLines hc hcm hd
    (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde) hpropernessDegree M hM delta eta
  · exact hpiM
  · change Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 1 =>
      algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime R p.1
          (degreeHadamardQueryLift le_rfl p.2) ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1
          (threeColorPropernessPolynomial edgeIndicator chiPrimeTilde)))
          (degreeHadamardQueryLift le_rfl p.2)) ≤ delta
    have hlift (Q : DegreeHadamardQuery t 1) : degreeHadamardQueryLift le_rfl Q = Q := by
      apply Subtype.ext
      rfl
    simp_rw [hlift]
    exact hdistance
  · exact hrejection
  · exact horiginThreshold
  · exact hgraphThreshold

end

end
end PCP.ABSSW
