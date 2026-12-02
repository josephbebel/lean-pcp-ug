import PCP.BGHSV04.Common.Binary.Claim85Aggregate

/-!
# An instance-independent lower bound for the binary robustness threshold

The robustness threshold `commonTwoIndex_binaryRobustThreshold` of the binary common two-index
verifier depends on the instance through its route dimension. This file defines
`commonTwoIndex_binaryRobustThresholdUniform`, which depends only on `n`, `B` and the parameters,
and proves that it is a lower bound (`commonTwoIndex_binaryRobustThresholdUniform_le`) by
comparing each of the six thresholds with its counterpart over the common carrier.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-- For `0 < h ≤ B`, rounding `5B` down to a multiple of `5h` keeps at least half of it. -/
theorem commonTwoIndex_zeroPropagationRatio_ge_half
    {h B : ℕ} (hh : 0 < h) (hB : h ≤ B) :
    (1 / 2 : ℝ) ≤
      ((((5 * B) / (5 * h) : ℕ) : ℝ) * (5 * h : ℝ)) / (5 * B : ℝ) := by
  have hd : 0 < 5 * h := Nat.mul_pos (by decide) hh
  have hN : 0 < 5 * B :=
    lt_of_lt_of_le (Nat.mul_pos (by decide) hh) (Nat.mul_le_mul_left 5 hB)
  let q : ℕ := (5 * B) / (5 * h)
  have hq : 1 ≤ q := by
    dsimp [q]
    apply (Nat.le_div_iff_mul_le hd).2
    simpa using (Nat.mul_le_mul_left 5 hB)
  have hlt : 5 * B < (q + 1) * (5 * h) := by
    dsimp [q]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((5 * B) / (5 * h)))
  have hq2 : q + 1 ≤ 2 * q := by omega
  have hlt2 : 5 * B < 2 * (q * (5 * h)) := by
    calc
      5 * B < (q + 1) * (5 * h) := hlt
      _ ≤ (2 * q) * (5 * h) := Nat.mul_le_mul_right _ hq2
      _ = 2 * (q * (5 * h)) := by ring
  apply (le_div_iff₀ (show (0 : ℝ) < 5 * B by exact_mod_cast hN)).2
  norm_num
  have hlt2' : (5 * B : ℝ) < 2 * (q * (5 * h) : ℝ) := by
    exact_mod_cast hlt2
  nlinarith

/-- The number of field queries of an instance is at most that of the common carrier. -/
theorem commonTwoIndex_binaryCarrier_le_common
    {n B : ℕ} {F : Type*} [Fintype F]
    (X : CircuitValueInput n)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B) :
    ((Fintype.card (algebraicQuerySlot F (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 0
        (Fintype.card (Fin (RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))) +
        2 * Fintype.card F : ℕ) : ℝ) ≤
      ((Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
        2 * Fintype.card F : ℕ) : ℝ) := by
  have hcard := twoIndex_algebraicQueryCount_le_common (F := F)
    (commonTwoIndexRouteDimension_le X hB)
  exact_mod_cast hcard

theorem commonTwoIndex_binaryCarrier_pos
    {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (X : CircuitValueInput n) :
    0 < ((Fintype.card (algebraicQuerySlot F (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) 0
        (Fintype.card (Fin (RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))) +
        2 * Fintype.card F : ℕ) : ℝ) := by
  have hF : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  positivity

theorem commonTwoIndex_zeroNumerator_lower
    {h B : ℕ} {F : Type*} [Field F] [Fintype F]
    {ε : ℝ} (hh : 0 < h) (hB : h ≤ B)
    (hε41 : 41 * ε ≤ 1) :
    (1 / 2 : ℝ) * (1 / ((10 * B : ℕ) : ℝ)) *
        (2 * (Fintype.card F : ℝ)) * ((1 - 19 * ε) / 2) ≤
      ((((5 * B) / (5 * h) : ℕ) : ℝ) * (5 * h : ℝ)) /
          (5 * B : ℝ) *
        (1 / (Fintype.card (Fin (5 * h) × Fin 2) : ℝ)) *
        (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2) := by
  have hratio := commonTwoIndex_zeroPropagationRatio_ge_half hh hB
  have hqcard : Fintype.card (Fin (5 * h) × Fin 2) ≤ 10 * B := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have hqposNat : 0 < Fintype.card (Fin (5 * h) × Fin 2) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hh) (by decide)
  have hqpos : (0 : ℝ) < Fintype.card (Fin (5 * h) × Fin 2) := by
    exact_mod_cast hqposNat
  have hrecip :
      (1 / ((10 * B : ℕ) : ℝ)) ≤
        1 / (Fintype.card (Fin (5 * h) × Fin 2) : ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num) hqpos
    exact_mod_cast hqcard
  have hfield : 0 ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
  have hterm : 0 ≤ (1 - 19 * ε) / 2 := by
    nlinarith
  have hpair : (Fintype.card (Fin 2 × F) : ℝ) =
      2 * (Fintype.card F : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    norm_num
  rw [hpair]
  gcongr

theorem commonTwoIndex_edgeThresholdNumerator_eq
    {F : Type*} [Fintype F]
    {ε : ℝ} {h : ℕ} (hh : 0 < h) :
    (Fintype.card (edgeQuerySlot F (5 * h)) : ℝ) *
        (1 / (Fintype.card (Fin (5 * h)) : ℝ)) * ((1 - 41 * ε) / 5) =
      (Fintype.card F : ℝ) * (1 - 41 * ε) := by
  rw [edgeQuerySlot_card]
  simp only [Fintype.card_fin, Nat.cast_mul]
  have hh' : (0 : ℝ) < 5 * h := by
    exact_mod_cast (Nat.mul_pos (by decide) hh)
  field_simp
  ring

theorem commonTwoIndex_claim85ThresholdNumerator_eq
    {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {samplingDelta inputFarDelta : ℝ} :
    (Fintype.card F : ℝ) * (1 - samplingDelta / 3) *
        ((inputFarDelta - samplingDelta / 648) *
          ((n : ℝ) / (Fintype.card F : ℝ))) =
      (1 - samplingDelta / 3) * (inputFarDelta - samplingDelta / 648) * (n : ℝ) := by
  have hF : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  field_simp

/-- The instance-independent robustness threshold: the minimum of the six thresholds of
`commonTwoIndex_binaryRobustThreshold` with every instance-dependent quantity replaced by a bound
that depends only on `n`, `B` and `|F|`: the instance's query count by that of the common carrier,
the zero-propagation ratio by `1 / 2`, the zero-propagation and edge normalizations by bounds in
terms of `B` and `|F|`, and the input-location probability `n / |F|` cancelled against `|F|`. -/
noncomputable def commonTwoIndex_binaryRobustThresholdUniform
    {n B answerBits : ℕ} {ε samplingDelta inputFarDelta : ℝ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] : ℝ :=
  let carrier :=
    ((Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F : ℕ) : ℝ)
  let factor := spielmanRobustFactor answerBits
  let fieldCard := (Fintype.card F : ℝ)
  let badThreshold : ℝ := carrier⁻¹ * factor
  let lowThreshold : ℝ := factor * (fieldCard * (8 * ε)) / carrier
  let terminalThreshold : ℝ := factor * (fieldCard * (1 - 9 * ε)) / carrier
  let zeroThreshold : ℝ := factor *
      ((1 / 2 : ℝ) * (1 / ((10 * B : ℕ) : ℝ)) *
        (2 * fieldCard) * ((1 - 19 * ε) / 2)) / carrier
  let edgeThreshold : ℝ := factor * (fieldCard * (1 - 41 * ε)) / carrier
  let claim85Threshold : ℝ := factor *
      ((1 - samplingDelta / 3) * (inputFarDelta - samplingDelta / 648) * (n : ℝ)) /
        carrier
  min badThreshold (min lowThreshold
    (min terminalThreshold (min zeroThreshold
      (min edgeThreshold claim85Threshold))))

/-- The instance-independent threshold is at most the robustness threshold of every instance with
`n > 0` inputs, for `0 ≤ ε ≤ 1 / 41` and `0 < samplingDelta < inputFarDelta ≤ 1`. -/
theorem commonTwoIndex_binaryRobustThresholdUniform_le
    {n B answerBits : ℕ} {ε samplingDelta inputFarDelta : ℝ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (X : CircuitValueInput n)
    (hε : 0 ≤ ε)
    (hε41 : 41 * ε ≤ 1)
    (hsamplingDelta : 0 < samplingDelta)
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hn : 0 < n) :
    commonTwoIndex_binaryRobustThresholdUniform
        (n := n) (B := B) (F := F) (answerBits := answerBits) (ε := ε)
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta) ≤
      commonTwoIndex_binaryRobustThreshold
        (n := n) (B := B) (F := F) (answerBits := answerBits) (ε := ε)
        (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta) X := by
  classical
  let hX := RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
  let carrierX : ℝ :=
    ((Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F : ℕ) : ℝ)
  let carrierB : ℝ :=
    ((Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
      2 * Fintype.card F : ℕ) : ℝ)
  let factor : ℝ := spielmanRobustFactor answerBits
  let fieldCard : ℝ := Fintype.card F
  let globalBad : ℝ := carrierB⁻¹ * factor
  let globalLow : ℝ := factor * (fieldCard * (8 * ε)) / carrierB
  let globalTerminal : ℝ := factor * (fieldCard * (1 - 9 * ε)) / carrierB
  let globalZero : ℝ := factor *
    ((1 / 2 : ℝ) * (1 / ((10 * B : ℕ) : ℝ)) *
      (2 * fieldCard) * ((1 - 19 * ε) / 2)) / carrierB
  let globalEdge : ℝ := factor * (fieldCard * (1 - 41 * ε)) / carrierB
  let globalClaim : ℝ := factor * ((1 - samplingDelta / 3) *
    (inputFarDelta - samplingDelta / 648) * (n : ℝ)) / carrierB
  let rho : ℝ := min globalBad (min globalLow
    (min globalTerminal (min globalZero (min globalEdge globalClaim))))
  change rho ≤ commonTwoIndex_binaryRobustThreshold
    (n := n) (B := B) (F := F) (answerBits := answerBits) (ε := ε)
    (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta) X
  have hXle : hX ≤ B := by
    exact commonTwoIndexRouteDimension_le X hB
  have hXpos : 0 < hX := by
    have h := commonTwoIndexLayerPos X
    omega
  have hcarrierXpos : 0 < carrierX := by
    dsimp [carrierX]
    positivity
  have hcarrierBpos : 0 < carrierB := by
    dsimp [carrierB]
    positivity
  have hcarrier_le : carrierX ≤ carrierB := by
    dsimp [carrierX, carrierB, hX]
    exact commonTwoIndex_binaryCarrier_le_common X hB
  have hfield : 0 < fieldCard := by
    dsimp [fieldCard]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hfactor : 0 ≤ factor := spielmanRobustFactor_nonneg
  have hlowNum : 0 ≤ factor * (fieldCard * (8 * ε)) := by
    dsimp [fieldCard]
    positivity
  have hterminalNum : 0 ≤ factor * (fieldCard * (1 - 9 * ε)) := by
    have h9 : 9 * ε ≤ 1 := by nlinarith
    dsimp [fieldCard]
    positivity
  have hzeroTerm : 0 ≤ (1 - 19 * ε) / 2 := by
    nlinarith
  have hzeroNumGlobal :
      (1 / 2 : ℝ) * (1 / ((10 * B : ℕ) : ℝ)) *
          (2 * fieldCard) * ((1 - 19 * ε) / 2) ≤
        ((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) /
            (5 * B : ℝ) *
          (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
        (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2) := by
    simpa [fieldCard] using
      (commonTwoIndex_zeroNumerator_lower (F := F) hXpos hXle hε41)
  have hzeroDiv :
      globalZero ≤ factor *
          (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) /
            (5 * B : ℝ) *
            (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
            (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2)) / carrierX := by
    dsimp [globalZero]
    calc
      factor *
          ((1 / 2 : ℝ) * (1 / ((10 * B : ℕ) : ℝ)) *
            (2 * fieldCard) * ((1 - 19 * ε) / 2)) / carrierB ≤
          factor *
            ((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ) /
              (5 * B : ℝ) *
              (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
              (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2)) / carrierB := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hzeroNumGlobal hfactor
        · exact le_of_lt hcarrierBpos
      _ ≤ factor *
            ((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ) /
              (5 * B : ℝ) *
              (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
              (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2)) / carrierX := by
        apply div_le_div_of_nonneg_left
        · have hratio := commonTwoIndex_zeroPropagationRatio_ge_half hXpos hXle
          have hqposNat : 0 < Fintype.card (Fin (5 * hX) × Fin 2) := by
            simp only [Fintype.card_prod, Fintype.card_fin]
            exact Nat.mul_pos (Nat.mul_pos (by decide) hXpos) (by decide)
          have hqpos : (0 : ℝ) < Fintype.card (Fin (5 * hX) × Fin 2) := by
            exact_mod_cast hqposNat
          have hratio_nonneg : 0 ≤
              ((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) /
                (5 * B : ℝ) := by
            exact (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hratio
          have hqinv_nonneg : 0 ≤
              1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ) := by
            exact div_nonneg (by norm_num) (le_of_lt hqpos)
          have hpair_nonneg : 0 ≤ (Fintype.card (Fin 2 × F) : ℝ) :=
            by exact_mod_cast (Nat.zero_le (Fintype.card (Fin 2 × F)))
          exact mul_nonneg hfactor
            (mul_nonneg (mul_nonneg (mul_nonneg hratio_nonneg hqinv_nonneg)
              hpair_nonneg) hzeroTerm)
        · exact hcarrierXpos
        · exact hcarrier_le
  have hbad : globalBad ≤ carrierX⁻¹ * factor := by
    dsimp [globalBad]
    have h := div_le_div_of_nonneg_left hfactor hcarrierXpos hcarrier_le
    simpa [div_eq_mul_inv, mul_comm] using h
  have hlow : globalLow ≤ factor * (fieldCard * (8 * ε)) / carrierX := by
    dsimp [globalLow]
    exact div_le_div_of_nonneg_left hlowNum hcarrierXpos hcarrier_le
  have hterminal : globalTerminal ≤
      factor * (fieldCard * (1 - 9 * ε)) / carrierX := by
    dsimp [globalTerminal]
    exact div_le_div_of_nonneg_left hterminalNum hcarrierXpos hcarrier_le
  have hedge : globalEdge ≤ factor *
      ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
        (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) *
        ((1 - 41 * ε) / 5)) / carrierX := by
    dsimp [globalEdge]
    rw [commonTwoIndex_edgeThresholdNumerator_eq hXpos]
    exact div_le_div_of_nonneg_left
      (by
        have h41 : 0 ≤ 1 - 41 * ε := by nlinarith
        positivity)
      hcarrierXpos hcarrier_le
  have hclaim : globalClaim ≤ factor *
      ((Fintype.card F : ℝ) * (1 - samplingDelta / 3) *
        ((inputFarDelta - samplingDelta / 648) *
          ((n : ℝ) / (Fintype.card F : ℝ)))) / carrierX := by
    dsimp [globalClaim]
    rw [commonTwoIndex_claim85ThresholdNumerator_eq]
    exact div_le_div_of_nonneg_left (by
      have hs : samplingDelta < 1 := lt_of_lt_of_le hinput_lt hinput_le_one
      have hfirst : 0 ≤ 1 - samplingDelta / 3 := by nlinarith
      have hsecond : 0 ≤ inputFarDelta - samplingDelta / 648 := by nlinarith
      positivity) hcarrierXpos hcarrier_le
  have hglobalBad : rho ≤ globalBad := by
    dsimp [rho]
    exact min_le_left _ _
  have hglobalLow : rho ≤ globalLow := by
    dsimp [rho]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hglobalTerminal : rho ≤ globalTerminal := by
    dsimp [rho]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hglobalZero : rho ≤ globalZero := by
    dsimp [rho]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hglobalEdge : rho ≤ globalEdge := by
    dsimp [rho]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hglobalClaim : rho ≤ globalClaim := by
    dsimp [rho]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  dsimp [commonTwoIndex_binaryRobustThreshold]
  refine le_min ?_ ?_
  · change rho ≤ carrierX⁻¹ * factor
    exact hglobalBad.trans hbad
  · refine le_min ?_ ?_
    · change rho ≤ factor * (fieldCard * (8 * ε)) / carrierX
      exact hglobalLow.trans hlow
    · refine le_min ?_ ?_
      · change rho ≤ factor * (fieldCard * (1 - 9 * ε)) / carrierX
        exact hglobalTerminal.trans hterminal
      · refine le_min ?_ ?_
        · change rho ≤ factor *
            (((((5 * B) / (5 * hX) : ℕ) : ℝ) * (5 * hX : ℝ)) /
              (5 * B : ℝ) *
              (1 / (Fintype.card (Fin (5 * hX) × Fin 2) : ℝ)) *
              (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2)) / carrierX
          exact hglobalZero.trans hzeroDiv
        · refine le_min ?_ ?_
          · change rho ≤ factor *
              ((Fintype.card (edgeQuerySlot F (5 * hX)) : ℝ) *
                (1 / (Fintype.card (Fin (5 * hX)) : ℝ)) *
                ((1 - 41 * ε) / 5)) / carrierX
            exact hglobalEdge.trans hedge
          · change rho ≤ factor *
              ((Fintype.card F : ℝ) * (1 - samplingDelta / 3) *
                ((inputFarDelta - samplingDelta / 648) *
                  ((n : ℝ) / (Fintype.card F : ℝ)))) / carrierX
            exact hglobalClaim.trans hclaim

end

end
end PCP.BGHSV04
