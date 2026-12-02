import PCP.ABSSW.Endgame.WitnessAssembly
import PCP.ABSSW.Algorithm8.Section7Soundness

/-!
# Corrected Algorithm 8: soundness from fixed-shift witnesses

The deterministic last step of the corrected Section 7 soundness argument (ABSSW, ECCC
TR26-134): from the validity and properness fixed-shift witnesses, the two ZERO soundness
applications produce a low-degree polynomial that is a proper three-colouring of the encoded
graph.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- Given the two fixed-shift witnesses (`algorithm8CorrectedFiniteSplitFixedShiftWitnesses`),
there is a polynomial `chi` of degree at most `4cd` whose values on `H^m` are cube roots of
unity (`1`, `omega`, `omega²`) and differ at the endpoints of every edge, i.e. a proper
three-colouring of the graph described by `D.edgeIndicator`. -/
theorem algorithm8Corrected_fixedShiftWitnesses_imply_color_and_proper
    {m m1 c d edgeDegree t : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [CharP F 2]
    (hcEven : Even c) {zeta omega : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1))
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (hH : 1 ≤ H.card)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (S : ℝ)
    (hwitnesses : algorithm8CorrectedFiniteSplitFixedShiftWitnesses
      d edgeDegree H basis zeta D S) :
    ∃ chi : MvPolynomial (Fin m) F, chi.totalDegree ≤ 4 * c * d ∧
      (∀ a : Fin m → F, (∀ i, a i ∈ H) →
        MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
          MvPolynomial.eval a chi = omega ^ 2) ∧
      ∀ a b : Fin m → F, (∀ i, a i ∈ H) → (∀ i, b i ∈ H) →
        MvPolynomial.eval (Fin.addCases a b) D.edgeIndicator ≠ 0 →
          MvPolynomial.eval a chi ≠ MvPolynomial.eval b chi := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSampleFintype m m1 c t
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
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  unfold algorithm8CorrectedFiniteSplitFixedShiftWitnesses at hwitnesses
  obtain ⟨chi, MVal, chiPrime, MProp, hchiDegree, hMValDegree,
      hchiPrimeDegree, hMPropDegree, hclaim, hvalidityDegree,
      hpropernessDegree, hvalidWitness, hproperWitness⟩ := hwitnesses
  unfold Algorithm8CorrectedOracleData.validityFixedShiftWitness at hvalidWitness
  obtain ⟨RVal, hvalCertificate, hvalidDistance, hvalidReject,
    _hvalidActualOrigin, _hvalidActualGraph, hvalidOrigin, hvalidGraph⟩ :=
    hvalidWitness
  unfold Algorithm8CorrectedOracleData.propernessFixedShiftWitness at hproperWitness
  obtain ⟨RProp, hpropCertificate, hproperDistance, hproperReject,
    _hproperActualOrigin, _hproperActualGraph, hproperOrigin, hproperGraph⟩ :=
    hproperWitness
  have hvalidOrigin' : 2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S)) <
      1 - (4 * c * d : ℝ) / (Fintype.card F : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hvalidOrigin
  have hproperOrigin' : 2 * (S + newLCFixedPointFailureBound (F := F)
      c (4 * c * d) S (2 * S)) <
      1 - (4 * c * d : ℝ) / (Fintype.card F : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hproperOrigin
  refine ⟨chi, hchiDegree, ?_⟩
  exact algorithm8FixedShifts_zero_soundness_implies_color_and_proper
    hcEven hzeta homega hone hroom hfield H hH basis D.edgeIndicator
    D.receivedChi D.colorDifference chi chiPrime RVal RProp D.valCertificate
    D.valCertificateLines D.propernessCertificate D.propernessCertificateLines
    hc hcm hd hvalidityDegree hpropernessDegree MVal hMValDegree MProp
    hMPropDegree S S S S hvalCertificate hvalidDistance hvalidReject
    hvalidOrigin' hvalidGraph hpropCertificate hproperDistance hproperReject
    hproperOrigin' hproperGraph hclaim

end

end
end PCP.ABSSW
