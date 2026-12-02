import PCP.ABSSW.Algorithm8.Corrected.RecoveredClaim
import PCP.ABSSW.Endgame.ValidityWitness
import PCP.ABSSW.Endgame.PropernessWitness

/-!
# Corrected Algorithm 8: the recovered polynomials together with both shift witnesses

This file combines the recovered polynomials of Claim 7.3 with the validity and properness shift
witnesses (Equations (18) and (17)) at the common bound `S = 2A + G`
(`algorithm8CorrectedFiniteEndgameBudget`), where `A = G + 20G + 4M` is the recovery error and
`M` the Theorem 4.1 error term at `G`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- There are polynomials `χ`, `M_Val`, `χ'`, `M_Prop` of total degree at most `4cd` with
`χ' = χ(X) - χ(Y)`, the validity polynomial of `χ` of total degree at most `12cd`, the properness
polynomial of `χ'` of total degree at most `edgeDegree + 12cd`, and the validity and properness
shift witnesses `validityFixedShiftWitness` and `propernessFixedShiftWitness` with bound `S`. -/
@[irreducible] def algorithm8CorrectedFiniteSplitFixedShiftWitnesses
    {m m1 c t : ℕ} (d edgeDegree : ℕ) [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) (S : ℝ) : Prop :=
  ∃ chi MVal chiPrime MProp,
    chi.totalDegree ≤ 4 * c * d ∧ MVal.totalDegree ≤ 4 * c * d ∧
    chiPrime.totalDegree ≤ 4 * c * d ∧ MProp.totalDegree ≤ 4 * c * d ∧
    chiPrime = threeColorDifferencePolynomial chi ∧
    (threeColorValidityPolynomial chi).totalDegree ≤ 12 * c * d ∧
    (threeColorPropernessPolynomial D.edgeIndicator chiPrime).totalDegree ≤
      edgeDegree + 12 * c * d ∧
    D.validityFixedShiftWitness d H basis zeta chi MVal S ∧
    D.propernessFixedShiftWitness d edgeDegree H basis zeta chiPrime MProp S

/-- If `c + 1 < |F|`, the numerical conditions `algorithm8CorrectedFiniteExactMargins` hold at
`G = D.finiteGlobalRate H basis zeta`, and the recovered polynomials of Claim 7.3 exist
(`algorithm8CorrectedRecoveredClaimWitnesses`), then
`algorithm8CorrectedFiniteSplitFixedShiftWitnesses` holds with
`S = algorithm8CorrectedFiniteEndgameBudget c G = 2A + G`. The shifts are
selected by Equations (18) and (17). -/
theorem algorithm8Corrected_select_fixedShifts_of_recoveredClaim
    {m m1 c d edgeDegree t : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) {zeta : F}
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (G : ℝ) (hG : G = D.finiteGlobalRate H basis zeta)
    (hmargins : algorithm8CorrectedFiniteExactMargins (F := F)
      c d edgeDegree H G)
    (hrecovered : algorithm8CorrectedRecoveredClaimWitnesses
      d edgeDegree basis D G) :
    algorithm8CorrectedFiniteSplitFixedShiftWitnesses d edgeDegree H basis
      zeta D (algorithm8CorrectedFiniteEndgameBudget (F := F) c G) := by
  let rho : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) /
    (Fintype.card F : ℝ)
  let M := newLDTTheorem41Budget c rho G
  let A := G + G / (1 / 20 : ℝ) + 4 * M
  let B := 3 * G + G / (1 / 20 : ℝ) + 4 * M
  let S := algorithm8CorrectedFiniteEndgameBudget (F := F) c G
  rw [algorithm8CorrectedFiniteExactMargins] at hmargins
  rcases hmargins with ⟨_hsmall, _hclaimMargin, horiginMargin,
    hvalidGraphMargin, hproperGraphMargin⟩
  unfold algorithm8CorrectedRecoveredClaimWitnesses at hrecovered
  obtain ⟨chi, MVal, chiPrime, MProp, hchiDegree, hMValDegree,
      hchiPrimeDegree, hMPropDegree, hclaim, hvalidityDegree,
      hpropernessDegree, hchiFull, hMValClose, hchiPrimeFull, hMPropClose⟩ :=
    hrecovered
  have hGnonneg : 0 ≤ G := by
    rw [hG]
    exact D.finiteGlobalRate_nonneg H basis zeta
  have hMnonneg : 0 ≤ M := by
    dsimp [M, rho, newLDTTheorem41Budget]
    positivity
  have hB_le_S : B ≤ S := by
    dsimp [A, B, S, algorithm8CorrectedFiniteEndgameBudget]
    nlinarith
  have hselected : 2 * A + G ≤ S := by
    dsimp [A, S, M, rho, algorithm8CorrectedFiniteEndgameBudget]
    exact le_rfl
  have hvalidWitness :=
    algorithm8Corrected_validityFixedShiftWitness_of_globalRate
      (d := d) hroom H basis zeta D chi MVal hG hchiFull hMValClose
      hselected hB_le_S horiginMargin hvalidGraphMargin
  have hproperWitness :=
    algorithm8Corrected_propernessFixedShiftWitness_of_globalRate
      (d := d) (edgeDegree := edgeDegree) hroom H basis zeta D chiPrime MProp
      hG hchiPrimeFull hMPropClose hselected hB_le_S horiginMargin
      hproperGraphMargin
  unfold algorithm8CorrectedFiniteSplitFixedShiftWitnesses
  exact ⟨chi, MVal, chiPrime, MProp, hchiDegree, hMValDegree,
    hchiPrimeDegree, hMPropDegree, hclaim, hvalidityDegree,
    hpropernessDegree, hvalidWitness, hproperWitness⟩

end

end
end PCP.ABSSW
