import UniqueGames.ConstantRegime.DHKBridge.Normalization
import Probability.Events.Basic
import Mathlib.Tactic

/-!
# Additive scalar soundness route (note §3, §4)

`constant_regime_dhk_to_ugc_missing_proofs_20260615.md` §3–§4.  DHK's common-candidate output is an
**additive** projection bound `V_P ≤ M + ε` (note §1.8), not the normalized `V_P ≤ τ + (1-τ)·M`.  This
file is the additive analogue of the normalized route in
`UniqueGames/ConstantRegime/MixedGrassmann/WeightedF2.lean`:

* `additive_projectionValue_le` (§3.1): fold the compatible-mass decomposition and endpoint miss
  bounds into `V_P ≤ K(1-V_L) + K(1-V_R) + B`, `B = σ_L+σ_R+χ+s_List+ε`.
* `mixedValue_le_constantGap_additive_chosenWeights` (§3.2): with the balanced weights and `B ≤ 1/4`,
  `V_mix ≤ 1 - (3/4)·w_P` — a constant gap.
* `compatibleMass_le_sum_of_subset_union4` (§4): the projection compatible-mass union bound.

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-! ## §3.1 additive projection value bound -/

/--
**Additive projection value bound (note §3.1).**  From the additive DHK projection bound
`V_P ≤ M + ε`, the compatible-mass decomposition `M ≤ miss_L + miss_R + χ + s`, and the endpoint
miss bounds `miss_L ≤ σ_L + K(1-V_L)`, `miss_R ≤ σ_R + K(1-V_R)`, conclude
`V_P ≤ K(1-V_L) + K(1-V_R) + B` with `B = σ_L + σ_R + χ + s + ε`. -/
theorem additive_projectionValue_le
    {K σL σR χ s ε projectionValue compatibleMass missL missR leftValue rightValue B : ℝ}
    (hB : B = σL + σR + χ + s + ε)
    (hprojection : projectionValue ≤ compatibleMass + ε)
    (hcompatible : compatibleMass ≤ missL + missR + χ + s)
    (hmissL : missL ≤ σL + K * (1 - leftValue))
    (hmissR : missR ≤ σR + K * (1 - rightValue)) :
    projectionValue ≤ K * (1 - leftValue) + K * (1 - rightValue) + B := by
  subst hB; linarith

/-! ## §3.2 mixed-value constant gap (additive) -/

/-- Balanced weights `w_P = 1/(4(1+K))`, `w_L = w_R = (1-w_P)/2` sum to one, are positive, and absorb
the coefficient `K` additively: `w_P·K ≤ w_L` and `w_P·K ≤ w_R`. -/
theorem additive_mixedWeights {K : ℝ} (hK0 : 0 ≤ K) :
    (1 - 1 / (4 * (1 + K))) / 2 + (1 - 1 / (4 * (1 + K))) / 2 + 1 / (4 * (1 + K)) = 1 ∧
      0 < 1 / (4 * (1 + K)) ∧
      (1 / (4 * (1 + K))) * K ≤ (1 - 1 / (4 * (1 + K))) / 2 ∧
      (1 / (4 * (1 + K))) * K ≤ (1 - 1 / (4 * (1 + K))) / 2 := by
  have hden_pos : 0 < 4 * (1 + K) := by nlinarith
  have hwP_pos : 0 < 1 / (4 * (1 + K)) := by positivity
  have key : (1 / (4 * (1 + K))) * (2 * K + 1) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hden_pos]; nlinarith
  have hexp : (1 / (4 * (1 + K))) * (2 * K + 1)
      = 2 * ((1 / (4 * (1 + K))) * K) + 1 / (4 * (1 + K)) := by ring
  have hwPK : (1 / (4 * (1 + K))) * K ≤ (1 - 1 / (4 * (1 + K))) / 2 := by linarith
  refine ⟨by ring, hwP_pos, hwPK, hwPK⟩

/-- Coefficient absorption (additive): the consistency-deficit terms in the projection component are
paid for by the left/right consistency weights, giving `V_mix ≤ 1 - w_P·(1-B)`. -/
theorem mixedValue_le_one_sub_gap_additive
    {wL wR wP K B VL VR VP : ℝ}
    (hw_sum : wL + wR + wP = 1)
    (hwP0 : 0 ≤ wP)
    (hVP_bound : VP ≤ K * (1 - VL) + K * (1 - VR) + B)
    (habsL : wP * K ≤ wL)
    (habsR : wP * K ≤ wR)
    (hVL1 : VL ≤ 1)
    (hVR1 : VR ≤ 1) :
    wL * VL + wR * VR + wP * VP ≤ 1 - wP * (1 - B) := by
  have hDL0 : 0 ≤ 1 - VL := by linarith
  have hDR0 : 0 ≤ 1 - VR := by linarith
  have htermL : (wP * K - wL) * (1 - VL) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hDL0
  have htermR : (wP * K - wR) * (1 - VR) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hDR0
  have hVP_weighted : wP * VP ≤ wP * (K * (1 - VL) + K * (1 - VR) + B) :=
    mul_le_mul_of_nonneg_left hVP_bound hwP0
  have hmain :
      wL * VL + wR * VR + wP * VP ≤
        wL * VL + wR * VR + wP * (K * (1 - VL) + K * (1 - VR) + B) := by nlinarith
  nlinarith

/-- Constant-gap closure (additive): `B ≤ 1/4` turns `1 - w_P·(1-B)` into `1 - (3/4)·w_P`. -/
theorem constantGap_additive {mixedValue wP B : ℝ}
    (hwP0 : 0 ≤ wP) (hB : B ≤ 1 / 4)
    (hbound : mixedValue ≤ 1 - wP * (1 - B)) :
    mixedValue ≤ 1 - 3 * wP / 4 := by
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : (3:ℝ)/4 ≤ 1 - B) hwP0]

/--
**Chosen-weight additive constant gap (note §3.2).**  With the balanced weights and `B ≤ 1/4`, the
additive projection bound `V_P ≤ K(1-V_L) + K(1-V_R) + B` yields the constant gap
`V_mix ≤ 1 - (3/4)·w_P`. -/
theorem mixedValue_le_constantGap_additive_chosenWeights
    {K B VL VR VP : ℝ}
    (hK0 : 0 ≤ K) (hB : B ≤ 1 / 4) (hVL1 : VL ≤ 1) (hVR1 : VR ≤ 1)
    (hVP_bound : VP ≤ K * (1 - VL) + K * (1 - VR) + B) :
    let wP := 1 / (4 * (1 + K))
    let wL := (1 - wP) / 2
    let wR := (1 - wP) / 2
    wL * VL + wR * VR + wP * VP ≤ 1 - 3 * wP / 4 := by
  intro wP wL wR
  obtain ⟨hsum, hwP_pos, habsL, habsR⟩ := additive_mixedWeights (K := K) hK0
  have htradeoff : wL * VL + wR * VR + wP * VP ≤ 1 - wP * (1 - B) :=
    mixedValue_le_one_sub_gap_additive hsum (le_of_lt hwP_pos) hVP_bound habsL habsR hVL1 hVR1
  exact constantGap_additive (le_of_lt hwP_pos) hB htradeoff

/-! ## §4 projection compatible-mass union bound -/

/--
**Projection compatible-mass union bound (note §4).**  If every locally-compatible sample lies in
one of the four bad/satisfaction events `N_L, N_R, C, O`, then the compatible mass is at most the
sum of their probabilities.  This is the finite-event bound feeding `compatibleMass` (the `M` of
§3.1) from endpoint-noncover, collision, and outer-list-soundness budgets. -/
theorem compatibleMass_le_sum_of_subset_union4 {Ω : Type*} [Fintype Ω]
    (LocalCompatible NL NR C O : Ω → Prop)
    (h : ∀ ω, LocalCompatible ω → NL ω ∨ NR ω ∨ C ω ∨ O ω) :
    Probability.eventProb LocalCompatible ≤
      Probability.eventProb NL + Probability.eventProb NR + Probability.eventProb C + Probability.eventProb O := by
  have hsub1 : ∀ ω, LocalCompatible ω → NL ω ∨ NR ω ∨ (C ω ∨ O ω) := by
    intro ω hω
    rcases h ω hω with hNL | hNR | hC | hO
    · exact Or.inl hNL
    · exact Or.inr (Or.inl hNR)
    · exact Or.inr (Or.inr (Or.inl hC))
    · exact Or.inr (Or.inr (Or.inr hO))
  have h1 := Probability.eventProb_union3_le hsub1
  have hsub2 : ∀ ω, (C ω ∨ O ω) → C ω ∨ O ω ∨ False := by
    intro ω hω; rcases hω with hC | hO
    · exact Or.inl hC
    · exact Or.inr (Or.inl hO)
  have h2 := Probability.eventProb_union3_le hsub2
  simp only [Probability.eventProb_false] at h2
  linarith

end

end UniqueGames.ConstantRegime
