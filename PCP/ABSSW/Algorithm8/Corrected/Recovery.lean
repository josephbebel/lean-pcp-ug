import PCP.ABSSW.Algorithm8.Corrected.Basic

/-!
# Corrected Algorithm 8: recovering the four polynomials via Theorem 4.1

This file is part of the formalization of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard,
*A simple algebraic proof of the PCP theorem*. Algorithm 8 (in the corrected form recorded in
the component's errata) runs four Line-6 low-degree tests: on the received colouring `χ`, on the
degree-one certificate `M_Val`, on the colour difference `χ'`, and on the degree-one properness
certificate `M_Prop`. Each test's rejection probability is at most the global rejection
probability `G` of Algorithm 8. Writing `M = newLDTTheorem41Budget c ρ G` for the error term
`M(R)` of Theorem 4.1 at `ρ = (|F| - (c + 1)) / |F|`, the theorems here show: if
`4 M ≤ 1/100000`, then each of the four tables is close to the Hadamard encoding of a polynomial
of total degree at most `4cd`, with distance bounds of the form `G + 20G + 4M` (all queries) or
`3G + 20G + 4M` (degree-one queries).
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- If `R ≤ G` and `4 M(G) ≤ 1/100000`, then `4 M(R) ≤ 1/100000`, where `M` is the Theorem 4.1
error term `newLDTTheorem41Budget c ρ` (monotone in its last argument for `ρ ≥ 0`). -/
theorem newLDTTheorem41Budget_small_of_le (c : ℕ) {rho R G : ℝ}
    (hrho : 0 ≤ rho) (hRG : R ≤ G)
    (hsmall : 4 * newLDTTheorem41Budget c rho G ≤ 1 / 100000) :
    4 * newLDTTheorem41Budget c rho R ≤ 1 / 100000 := by
  calc
    4 * newLDTTheorem41Budget c rho R ≤
        4 * newLDTTheorem41Budget c rho G := by
      gcongr
      exact newLDTTheorem41Budget_mono c hrho hRG
    _ ≤ 1 / 100000 := hsmall

/-- The Theorem 4.1 smallness hypothesis `4 M(G) ≤ 1/100000` at the global rejection
probability `G` of corrected Algorithm 8 implies the same hypothesis at the rejection probability
of the Line-6 test on the received colouring, since that probability is at most `G`. -/
theorem algorithm8CorrectedChi_budget_small_of_global
    {m m1 c t : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    [Fintype (Algorithm8Sample (F := F) m m1 c t)]
    [Fintype (NewLDTTestSample (F := F) m m1 c t 3)]
    [Fintype (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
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
    (properness : DegreeHadamardQuery t 3 →
      (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (hsmall :
      let G := Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
        receivedChi chiLines valCertificate valCertificateLines colorDifference
        colorDifferenceLines propernessCertificate propernessCertificateLines properness)
      let rho : ℝ :=
        ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
      4 * newLDTTheorem41Budget c rho G ≤ 1 / 100000) :
    let R := Probability.eventProb (weightedNewLDTReject basis zeta (by omega) receivedChi chiLines)
    let rho : ℝ :=
      ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
    4 * newLDTTheorem41Budget c rho R ≤ 1 / 100000 := by
  dsimp only
  have hRG :
      Probability.eventProb (weightedNewLDTReject basis zeta (by omega) receivedChi chiLines) ≤
        Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
          receivedChi chiLines valCertificate valCertificateLines colorDifference
          colorDifferenceLines propernessCertificate propernessCertificateLines properness) :=
    algorithm8CorrectedChiLine6_eventProb_le_globalReject H basis zeta receivedChi
      chiLines valCertificate valCertificateLines colorDifference colorDifferenceLines
      propernessCertificate propernessCertificateLines properness
  have hrho : 0 ≤ ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    positivity
  calc
    4 * newLDTTheorem41Budget c
        (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ))
        (Probability.eventProb (weightedNewLDTReject basis zeta (by omega) receivedChi chiLines)) ≤
        4 * newLDTTheorem41Budget c
          (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ))
          (Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
            receivedChi chiLines valCertificate valCertificateLines colorDifference
            colorDifferenceLines propernessCertificate propernessCertificateLines properness)) := by
      gcongr
      exact newLDTTheorem41Budget_mono c hrho hRG
    _ ≤ 1 / 100000 := hsmall

/-- Recovery of the received colouring. If `4 M(G) ≤ 1/100000`, there is a polynomial `χ̃` of
total degree at most `4cd` such that `receivedChi` disagrees with the Hadamard encoding of `χ̃` with
probability at most `G + G/(1/20) + 4M` over all degree-3 queries, and at most
`3G + G/(1/20) + 4M` over the degree-one queries (lifted to degree 3). -/
theorem algorithm8CorrectedChi_recover
    {m m1 c d t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [CharP F 2]
    [Fintype (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    (hcEven : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F)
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
    (properness : DegreeHadamardQuery t 3 →
      (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F)
    (hsmall :
      letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
        algorithm8SampleFintype m m1 c t
      let G := Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
        receivedChi chiLines valCertificate valCertificateLines colorDifference
        colorDifferenceLines propernessCertificate propernessCertificateLines properness)
      let rho : ℝ :=
        ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
      4 * newLDTTheorem41Budget c rho G ≤ 1 / 100000) :
    letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    let G := Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
      receivedChi chiLines valCertificate valCertificateLines colorDifference
      colorDifferenceLines propernessCertificate propernessCertificateLines properness)
    let rho : ℝ :=
      ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
    let M := newLDTTheorem41Budget c rho G
    ∃ chiTilde : MvPolynomial (Fin m) F, chiTilde.totalDegree ≤ 4 * c * d ∧
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 3 =>
        receivedChi p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 chiTilde)) p.2) ≤
        G + G / (1 / 20 : ℝ) + 4 * M ∧
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
        receivedChi p.1 (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiTilde))
            (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2)) ≤
        3 * G + G / (1 / 20 : ℝ) + 4 * M := by
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  letI : Fintype (NewLDTTestSample (F := F) m m1 c t 3) :=
    newLDTTestSampleFintype m m1 c t 3
  dsimp only
  let R := Probability.eventProb (weightedNewLDTReject basis zeta (by omega) receivedChi chiLines)
  let G := Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
    receivedChi chiLines valCertificate valCertificateLines colorDifference
    colorDifferenceLines propernessCertificate propernessCertificateLines properness)
  let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let MR := newLDTTheorem41Budget c rho R
  let MG := newLDTTheorem41Budget c rho G
  have hsmallR : 4 * MR ≤ 1 / 100000 := by
    change 4 * newLDTTheorem41Budget c rho
      (Probability.eventProb (weightedNewLDTReject basis zeta (by omega) receivedChi chiLines)) ≤
        1 / 100000
    exact algorithm8CorrectedChi_budget_small_of_global H basis zeta receivedChi
      chiLines valCertificate valCertificateLines colorDifference colorDifferenceLines
      propernessCertificate propernessCertificateLines properness hsmall
  have hRG : R ≤ G := by
    exact algorithm8CorrectedChiLine6_eventProb_le_globalReject H basis zeta receivedChi
      chiLines valCertificate valCertificateLines colorDifference colorDifferenceLines
      propernessCertificate propernessCertificateLines properness
  have hrho : 0 ≤ rho := by
    dsimp [rho]
    positivity
  have hMRMG : MR ≤ MG := newLDTTheorem41Budget_mono c hrho hRG
  obtain ⟨chiTilde, hdegree, _, hfull, hdegreeOne⟩ :=
    newLDT_full_degreeHadamard_soundness hcEven hzeta hroom hfield basis
      (show 1 ≤ 3 by omega) receivedChi chiLines hc hcm hd htabfield (by
        simpa [MR, R, rho, newLDTTheorem41Budget] using hsmallR)
  refine ⟨chiTilde, hdegree, ?_, ?_⟩
  · calc
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 3 =>
          receivedChi p.1 p.2 ≠ degreeHadamardEncode
            (basis.repr (MvPolynomial.eval p.1 chiTilde)) p.2) ≤
          R + R / (1 / 20 : ℝ) + 4 * MR := by
        simpa [MR, R, rho, newLDTTheorem41Budget] using hfull
      _ ≤ G + G / (1 / 20 : ℝ) + 4 * MG := by
        gcongr
  · calc
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
          receivedChi p.1 (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2) ≠
            degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiTilde))
              (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2)) ≤
          3 * R + R / (1 / 20 : ℝ) + 4 * MR := by
        simpa [MR, R, rho, newLDTTheorem41Budget] using hdegreeOne
      _ ≤ 3 * G + G / (1 / 20 : ℝ) + 4 * MG := by
        gcongr

/-- Recovery of the `M_Val` certificate. If `4 M(G) ≤ 1/100000`, there is a polynomial `M_Val`
in `2m` variables of total degree at most `4cd` such that `valCertificate` disagrees with its
degree-one Hadamard encoding with probability at most `3G + G/(1/20) + 4M`. -/
theorem algorithm8CorrectedVal_recover
    {m m1 c d t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [CharP F 2] [Fintype (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    (hcEven : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F)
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
    (properness : DegreeHadamardQuery t 3 →
      (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F)
    (hsmall :
      letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
        algorithm8SampleFintype m m1 c t
      let G := Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
        receivedChi chiLines valCertificate valCertificateLines colorDifference
        colorDifferenceLines propernessCertificate propernessCertificateLines properness)
      let rho : ℝ :=
        ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
      4 * newLDTTheorem41Budget c rho G ≤ 1 / 100000) :
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    let G := Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
      receivedChi chiLines valCertificate valCertificateLines colorDifference
      colorDifferenceLines propernessCertificate propernessCertificateLines properness)
    let rho : ℝ :=
      ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
    let M := newLDTTheorem41Budget c rho G
    ∃ MVal : MvPolynomial (Fin (m + m)) F, MVal.totalDegree ≤ 4 * c * d ∧
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 1 =>
        valCertificate p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 MVal)) p.2) ≤
        3 * G + G / (1 / 20 : ℝ) + 4 * M := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  letI : Fintype (NewLDTTestSample (F := F) (m + m) m1 c t 1) :=
    newLDTTestSampleFintype (m + m) m1 c t 1
  dsimp only
  let R := Probability.eventProb (weightedNewLDTReject basis zeta le_rfl
    valCertificate valCertificateLines)
  let G := Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
    receivedChi chiLines valCertificate valCertificateLines colorDifference
    colorDifferenceLines propernessCertificate propernessCertificateLines properness)
  let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let MR := newLDTTheorem41Budget c rho R
  let MG := newLDTTheorem41Budget c rho G
  have hrho : 0 ≤ rho := by
    dsimp [rho]
    positivity
  have hRG : R ≤ G := by
    exact algorithm8CorrectedValLine6_eventProb_le_globalReject H basis zeta receivedChi
      chiLines valCertificate valCertificateLines colorDifference colorDifferenceLines
      propernessCertificate propernessCertificateLines properness
  have hsmallR : 4 * MR ≤ 1 / 100000 := by
    apply newLDTTheorem41Budget_small_of_le c hrho hRG
    exact hsmall
  have hMRMG : MR ≤ MG := newLDTTheorem41Budget_mono c hrho hRG
  obtain ⟨MVal, hdegree, hdegreeOne⟩ :=
    newLDT_degreeOneHadamard_soundness hcEven hzeta hroom hfield basis le_rfl
      valCertificate valCertificateLines hc hcm hd htabfield (by
        simpa [MR, R, rho, newLDTTheorem41Budget] using hsmallR)
  refine ⟨MVal, hdegree, ?_⟩
  have hlift (Q : DegreeHadamardQuery t 1) : degreeHadamardQueryLift le_rfl Q = Q := by
    apply Subtype.ext
    rfl
  calc
    Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 1 =>
        valCertificate p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 MVal)) p.2) ≤
        3 * R + R / (1 / 20 : ℝ) + 4 * MR := by
      simpa [MR, R, rho, newLDTTheorem41Budget, hlift] using hdegreeOne
    _ ≤ 3 * G + G / (1 / 20 : ℝ) + 4 * MG := by
      gcongr

/-- Recovery of the colour difference `χ'`. If `4 M(G) ≤ 1/100000`, there is a polynomial in `2m`
variables of total degree at most `4cd` whose Hadamard encoding `colorDifference` matches up to
probability `G + G/(1/20) + 4M` on all degree-3 queries and `3G + G/(1/20) + 4M` on degree-one
queries; the first bound is used for Equation (17), the second for Claim 7.3. -/
theorem algorithm8CorrectedColor_recover
    {m m1 c d t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [CharP F 2] [Fintype (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    (hcEven : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F)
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
    (properness : DegreeHadamardQuery t 3 →
      (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F)
    (hsmall :
      letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
        algorithm8SampleFintype m m1 c t
      let G := Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
        receivedChi chiLines valCertificate valCertificateLines colorDifference
        colorDifferenceLines propernessCertificate propernessCertificateLines properness)
      let rho : ℝ :=
        ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
      4 * newLDTTheorem41Budget c rho G ≤ 1 / 100000) :
    letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    let G := Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
      receivedChi chiLines valCertificate valCertificateLines colorDifference
      colorDifferenceLines propernessCertificate propernessCertificateLines properness)
    let rho : ℝ :=
      ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
    let M := newLDTTheorem41Budget c rho G
    ∃ chiPrimeTilde : MvPolynomial (Fin (m + m)) F,
      chiPrimeTilde.totalDegree ≤ 4 * c * d ∧
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 3 =>
        colorDifference p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 chiPrimeTilde)) p.2) ≤
        G + G / (1 / 20 : ℝ) + 4 * M ∧
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 1 =>
        colorDifference p.1 (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2) ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrimeTilde))
            (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2)) ≤
        3 * G + G / (1 / 20 : ℝ) + 4 * M := by
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  letI : Fintype (NewLDTTestSample (F := F) (m + m) m1 c t 3) :=
    newLDTTestSampleFintype (m + m) m1 c t 3
  dsimp only
  let R := Probability.eventProb (weightedNewLDTReject basis zeta (by omega)
    colorDifference colorDifferenceLines)
  let G := Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
    receivedChi chiLines valCertificate valCertificateLines colorDifference
    colorDifferenceLines propernessCertificate propernessCertificateLines properness)
  let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let MR := newLDTTheorem41Budget c rho R
  let MG := newLDTTheorem41Budget c rho G
  have hrho : 0 ≤ rho := by
    dsimp [rho]
    positivity
  have hRG : R ≤ G := by
    exact algorithm8CorrectedColorLine6_eventProb_le_globalReject H basis zeta receivedChi
      chiLines valCertificate valCertificateLines colorDifference colorDifferenceLines
      propernessCertificate propernessCertificateLines properness
  have hsmallR : 4 * MR ≤ 1 / 100000 := by
    apply newLDTTheorem41Budget_small_of_le c hrho hRG
    exact hsmall
  have hMRMG : MR ≤ MG := newLDTTheorem41Budget_mono c hrho hRG
  obtain ⟨chiPrimeTilde, hdegree, _, hfull, hdegreeOne⟩ :=
    newLDT_full_degreeHadamard_soundness hcEven hzeta hroom hfield basis
      (show 1 ≤ 3 by omega) colorDifference colorDifferenceLines hc hcm hd htabfield (by
        simpa [MR, R, rho, newLDTTheorem41Budget] using hsmallR)
  refine ⟨chiPrimeTilde, hdegree, ?_, ?_⟩
  · calc
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 3 =>
          colorDifference p.1 p.2 ≠ degreeHadamardEncode
            (basis.repr (MvPolynomial.eval p.1 chiPrimeTilde)) p.2) ≤
          R + R / (1 / 20 : ℝ) + 4 * MR := by
        simpa [MR, R, rho, newLDTTheorem41Budget] using hfull
      _ ≤ G + G / (1 / 20 : ℝ) + 4 * MG := by
        gcongr
  · calc
      Probability.eventProb (fun p : (Fin (m + m) → F) × DegreeHadamardQuery t 1 =>
          colorDifference p.1 (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2) ≠
            degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 chiPrimeTilde))
              (degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2)) ≤
          3 * R + R / (1 / 20 : ℝ) + 4 * MR := by
        simpa [MR, R, rho, newLDTTheorem41Budget] using hdegreeOne
      _ ≤ 3 * G + G / (1 / 20 : ℝ) + 4 * MG := by
        gcongr

/-- Recovery of the properness certificate `M_Prop`, the input of the properness ZERO test. If
`4 M(G) ≤ 1/100000`, there is a polynomial in `4m` variables of total degree at most `4cd` such
that `propernessCertificate` disagrees with its degree-one Hadamard encoding with probability at
most `3G + G/(1/20) + 4M`. -/
theorem algorithm8CorrectedProper_recover
    {m m1 c d t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [CharP F 2] [Fintype (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    (hcEven : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F)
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
    (properness : DegreeHadamardQuery t 3 →
      (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F)
    (hsmall :
      letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
        algorithm8SampleFintype m m1 c t
      let G := Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
        receivedChi chiLines valCertificate valCertificateLines colorDifference
        colorDifferenceLines propernessCertificate propernessCertificateLines properness)
      let rho : ℝ :=
        ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
      4 * newLDTTheorem41Budget c rho G ≤ 1 / 100000) :
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    let G := Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
      receivedChi chiLines valCertificate valCertificateLines colorDifference
      colorDifferenceLines propernessCertificate propernessCertificateLines properness)
    let rho : ℝ :=
      ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
    let M := newLDTTheorem41Budget c rho G
    ∃ MProp : MvPolynomial (Fin ((m + m) + (m + m))) F,
      MProp.totalDegree ≤ 4 * c * d ∧
      Probability.eventProb (fun p : (Fin ((m + m) + (m + m)) → F) × DegreeHadamardQuery t 1 =>
        propernessCertificate p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 MProp)) p.2) ≤
        3 * G + G / (1 / 20 : ℝ) + 4 * M := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  letI : Fintype (NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    newLDTTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  dsimp only
  let R := Probability.eventProb (weightedNewLDTReject basis zeta le_rfl
    propernessCertificate propernessCertificateLines)
  let G := Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta
    receivedChi chiLines valCertificate valCertificateLines colorDifference
    colorDifferenceLines propernessCertificate propernessCertificateLines properness)
  let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let MR := newLDTTheorem41Budget c rho R
  let MG := newLDTTheorem41Budget c rho G
  have hrho : 0 ≤ rho := by
    dsimp [rho]
    positivity
  have hRG : R ≤ G := by
    exact algorithm8CorrectedProperLine6_eventProb_le_globalReject H basis zeta receivedChi
      chiLines valCertificate valCertificateLines colorDifference colorDifferenceLines
      propernessCertificate propernessCertificateLines properness
  have hsmallR : 4 * MR ≤ 1 / 100000 := by
    apply newLDTTheorem41Budget_small_of_le c hrho hRG
    exact hsmall
  have hMRMG : MR ≤ MG := newLDTTheorem41Budget_mono c hrho hRG
  obtain ⟨MProp, hdegree, hdegreeOne⟩ :=
    newLDT_degreeOneHadamard_soundness hcEven hzeta hroom hfield basis le_rfl
      propernessCertificate propernessCertificateLines hc hcm hd htabfield (by
        simpa [MR, R, rho, newLDTTheorem41Budget] using hsmallR)
  refine ⟨MProp, hdegree, ?_⟩
  have hlift (Q : DegreeHadamardQuery t 1) : degreeHadamardQueryLift le_rfl Q = Q := by
    apply Subtype.ext
    rfl
  calc
    Probability.eventProb (fun p : (Fin ((m + m) + (m + m)) → F) × DegreeHadamardQuery t 1 =>
        propernessCertificate p.1 p.2 ≠ degreeHadamardEncode
          (basis.repr (MvPolynomial.eval p.1 MProp)) p.2) ≤
        3 * R + R / (1 / 20 : ℝ) + 4 * MR := by
      simpa [MR, R, rho, newLDTTheorem41Budget, hlift] using hdegreeOne
    _ ≤ 3 * G + G / (1 / 20 : ℝ) + 4 * MG := by
      gcongr

end

end
end PCP.ABSSW
