import UniqueGames.ConstantRegime.MixedGrassmann.WeightedF2

/-!
# Four-consistency mixed-Grassmann absorption algebra

The representative route splits each vertex consistency into an inter-dual-image
term and a same-dual-image fiber-coherence term.  This file proves the
corresponding coefficient absorption
for a mixed value with four consistency components and one projection component.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/--
Projection value bound after representative aggregation with separate inter/fiber deficits on
the left and right sides.
-/
theorem projectionValue_le_tau_add_fourConsistencyDeficits
    {τP Kinter Kfiber χ s projectionValue compatibleMass
      missLi missLf missRi missRf VLi VLf VRi VRf : ℝ}
    (hτP1 : τP ≤ 1)
    (hprojection : projectionValue ≤ τP + (1 - τP) * compatibleMass)
    (hcompatible : compatibleMass ≤ missLi + missLf + missRi + missRf + χ + s)
    (hmissLi : missLi ≤ Kinter * (1 - VLi))
    (hmissLf : missLf ≤ Kfiber * (1 - VLf))
    (hmissRi : missRi ≤ Kinter * (1 - VRi))
    (hmissRf : missRf ≤ Kfiber * (1 - VRf)) :
    projectionValue ≤
      τP + (1 - τP) *
        (Kinter * (1 - VLi) + Kfiber * (1 - VLf) +
          Kinter * (1 - VRi) + Kfiber * (1 - VRf) + χ + s) := by
  have hcoef_nonneg : 0 ≤ 1 - τP := by linarith
  have hcompatible' :
      compatibleMass ≤
        Kinter * (1 - VLi) + Kfiber * (1 - VLf) +
          Kinter * (1 - VRi) + Kfiber * (1 - VRf) + χ + s := by
    nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hcompatible' hcoef_nonneg
  nlinarith

/--
Pure coefficient absorption for four consistency deficits.  The four consistency weights pay for
the four deficit terms appearing in the projection component.
-/
theorem mixedValue_le_one_sub_gap_of_projectionTradeoff_fourConsistency
    {wLi wLf wRi wRf wP τ Kinter Kfiber χ s VLi VLf VRi VRf VP : ℝ}
    (hw_sum : wLi + wLf + wRi + wRf + wP = 1)
    (hwP0 : 0 ≤ wP)
    (hVP_bound :
      VP ≤ τ + (1 - τ) *
        (Kinter * (1 - VLi) + Kfiber * (1 - VLf) +
          Kinter * (1 - VRi) + Kfiber * (1 - VRf) + χ + s))
    (habsLi : wP * (1 - τ) * Kinter ≤ wLi)
    (habsLf : wP * (1 - τ) * Kfiber ≤ wLf)
    (habsRi : wP * (1 - τ) * Kinter ≤ wRi)
    (habsRf : wP * (1 - τ) * Kfiber ≤ wRf)
    (hVLi1 : VLi ≤ 1)
    (hVLf1 : VLf ≤ 1)
    (hVRi1 : VRi ≤ 1)
    (hVRf1 : VRf ≤ 1) :
    wLi * VLi + wLf * VLf + wRi * VRi + wRf * VRf + wP * VP
      ≤
    1 - wP * (1 - τ) * (1 - (χ + s)) := by
  have hDLi0 : 0 ≤ 1 - VLi := by linarith
  have hDLf0 : 0 ≤ 1 - VLf := by linarith
  have hDRi0 : 0 ≤ 1 - VRi := by linarith
  have hDRf0 : 0 ≤ 1 - VRf := by linarith
  have hcoefLi_nonpos : wP * (1 - τ) * Kinter - wLi ≤ 0 := by nlinarith
  have hcoefLf_nonpos : wP * (1 - τ) * Kfiber - wLf ≤ 0 := by nlinarith
  have hcoefRi_nonpos : wP * (1 - τ) * Kinter - wRi ≤ 0 := by nlinarith
  have hcoefRf_nonpos : wP * (1 - τ) * Kfiber - wRf ≤ 0 := by nlinarith
  have htermLi : (wP * (1 - τ) * Kinter - wLi) * (1 - VLi) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoefLi_nonpos hDLi0
  have htermLf : (wP * (1 - τ) * Kfiber - wLf) * (1 - VLf) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoefLf_nonpos hDLf0
  have htermRi : (wP * (1 - τ) * Kinter - wRi) * (1 - VRi) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoefRi_nonpos hDRi0
  have htermRf : (wP * (1 - τ) * Kfiber - wRf) * (1 - VRf) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoefRf_nonpos hDRf0
  have hVP_weighted :
      wP * VP ≤
        wP *
          (τ + (1 - τ) *
            (Kinter * (1 - VLi) + Kfiber * (1 - VLf) +
              Kinter * (1 - VRi) + Kfiber * (1 - VRf) + χ + s)) :=
    mul_le_mul_of_nonneg_left hVP_bound hwP0
  nlinarith

end

end UniqueGames.ConstantRegime
