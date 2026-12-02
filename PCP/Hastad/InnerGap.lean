import PCP.Verifier.GapReduction
import PCP.Max3Lin.Bit
import PCP.Hastad.FoldedMax3Lin
import Games.Unique.Basic

/-!
# Completeness and soundness of the folded Håstad MAX-3LIN instance

This file states the gap of Håstad's folded verifier for a single projection game, without
parallel repetition: value `1` gives MAX-3LIN value at least `1 - ρ`, and value at most `ρ δ²`
gives MAX-3LIN value at most `1/2 + δ`.  Each statement is given for the real objective `value` and
for the Boolean/XOR objective `bitValue`.  It specializes the gap to unique games, whose value need
not be `1` (completeness `1 - ζ` gives `1/2 + (1/2 - ρ)(1 - ζ)`), and records it as a
`GapReduction` from unique games to weighted MAX-3LIN
(`uniqueGameToWeightedMax3LinGapReduction`).
-/

namespace PCP.Hastad

noncomputable section

section

open Games

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]
variable [DecidableEq A] [DecidableEq B]

omit [DecidableEq X] [DecidableEq Y] in
/-- A Boolean/XOR assignment to the folded MAX-3LIN instance has exactly the verifier acceptance
probability of the induced folded proof. -/
theorem foldedMax3Lin_bitSatProb_eq_verifierAcceptance
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (τ : FoldedQueryVar X Y A B → Bool) :
    (foldedMax3Lin G ρ hρ).bitSatProb τ =
      verifierAcceptance G (foldedProofOfAssignment G τ) ρ hρ := by
  rw [WeightedMax3Lin.bitSatProb_eq_satProb]
  exact foldedMax3Lin_satProb_eq_verifierAcceptance G ρ hρ τ

/-- The Boolean/XOR value of the folded Håstad MAX-3LIN instance is the folded verifier value. -/
theorem foldedMax3Lin_bitValue_eq_foldedVerifierValue
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    (foldedMax3Lin G ρ hρ).bitValue = foldedVerifierValue G ρ hρ := by
  rw [WeightedMax3Lin.bitValue_eq_value, foldedMax3Lin_value_eq_foldedVerifierValue]

/-- Soundness in positive-part form: for `0 < ρ ≤ 1/2`,
`ρ · max(0, value - 1/2)² ≤ G.value` for the folded MAX-3LIN instance.  It follows from
`rho_mul_foldedMax3Lin_value_advantage_sq_le_value`, which bounds the square without the positive
part. -/
theorem rho_mul_foldedMax3Lin_value_posPart_advantage_sq_le_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2) :
    (ρ : ℝ) * ((max 0 ((foldedMax3Lin G ρ hρ).value - 1 / 2)) ^ 2) ≤
      G.value := by
  let adv : ℝ := (foldedMax3Lin G ρ hρ).value - 1 / 2
  change (ρ : ℝ) * ((max 0 adv) ^ 2) ≤ G.value
  by_cases hadv : 0 ≤ adv
  · rw [max_eq_right hadv]
    simpa [adv] using
      rho_mul_foldedMax3Lin_value_advantage_sq_le_value G ρ hρ hρpos hρhalf
  · have hnonpos : adv ≤ 0 := le_of_not_ge hadv
    rw [max_eq_left hnonpos]
    have hnonneg : 0 ≤ G.value := ProjectionGame.value_nonneg G
    simpa using hnonneg

/-- `rho_mul_foldedMax3Lin_value_posPart_advantage_sq_le_value` for the Boolean/XOR objective
`bitValue`. -/
theorem rho_mul_foldedMax3Lin_bitValue_posPart_advantage_sq_le_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2) :
    (ρ : ℝ) * ((max 0 ((foldedMax3Lin G ρ hρ).bitValue - 1 / 2)) ^ 2) ≤
      G.value := by
  rw [WeightedMax3Lin.bitValue_eq_value]
  exact rho_mul_foldedMax3Lin_value_posPart_advantage_sq_le_value
    G ρ hρ hρpos hρhalf

/-- The gap of the folded instance, for `0 < ρ ≤ 1/2` and `δ ≥ 0`: if `G.value = 1` the MAX-3LIN
value is at least `1 - ρ`, and if `G.value ≤ ρ δ²` it is at most `1/2 + δ`. -/
theorem foldedMax3Lin_inner_gap_correct
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (G.value = 1 → 1 - (ρ : ℝ) ≤ (foldedMax3Lin G ρ hρ).value) ∧
      (G.value ≤ (ρ : ℝ) * δ ^ 2 →
        (foldedMax3Lin G ρ hρ).value ≤ 1 / 2 + δ) := by
  constructor
  · intro hyes
    exact foldedMax3Lin_value_ge_one_sub_noise_of_value_one G ρ hρ hyes
  · intro hno
    exact foldedMax3Lin_value_le_half_add_of_value_le G ρ hρ hρpos hρhalf δ hδ hno

/-- `foldedMax3Lin_inner_gap_correct` for the Boolean/XOR objective `bitValue`. -/
theorem foldedMax3Lin_inner_bitGap_correct
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (G.value = 1 → 1 - (ρ : ℝ) ≤ (foldedMax3Lin G ρ hρ).bitValue) ∧
      (G.value ≤ (ρ : ℝ) * δ ^ 2 →
        (foldedMax3Lin G ρ hρ).bitValue ≤ 1 / 2 + δ) := by
  rw [WeightedMax3Lin.bitValue_eq_value]
  exact foldedMax3Lin_inner_gap_correct G ρ hρ hρpos hρhalf δ hδ

/-- The gap with a single parameter: if `0 < ρ ≤ 1/2`, `0 ≤ ε` and `ρ ≤ ε`, then `G.value = 1`
gives MAX-3LIN value at least `1 - ε`, and `G.value ≤ ρ ε²` gives value at most `1/2 + ε`. -/
theorem foldedMax3Lin_inner_epsilon_gap_correct
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hρleε : (ρ : ℝ) ≤ ε) :
    (G.value = 1 → 1 - ε ≤ (foldedMax3Lin G ρ hρ).value) ∧
      (G.value ≤ (ρ : ℝ) * ε ^ 2 →
        (foldedMax3Lin G ρ hρ).value ≤ 1 / 2 + ε) := by
  constructor
  · intro hyes
    have hbase : 1 - (ρ : ℝ) ≤ (foldedMax3Lin G ρ hρ).value :=
      foldedMax3Lin_value_ge_one_sub_noise_of_value_one G ρ hρ hyes
    linarith
  · intro hno
    exact foldedMax3Lin_value_le_half_add_of_value_le G ρ hρ hρpos hρhalf ε hε0 hno

/-- `foldedMax3Lin_inner_epsilon_gap_correct` for the Boolean/XOR objective `bitValue`. -/
theorem foldedMax3Lin_inner_epsilon_bitGap_correct
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hρleε : (ρ : ℝ) ≤ ε) :
    (G.value = 1 → 1 - ε ≤ (foldedMax3Lin G ρ hρ).bitValue) ∧
      (G.value ≤ (ρ : ℝ) * ε ^ 2 →
        (foldedMax3Lin G ρ hρ).bitValue ≤ 1 / 2 + ε) := by
  rw [WeightedMax3Lin.bitValue_eq_value]
  exact foldedMax3Lin_inner_epsilon_gap_correct G ρ hρ hρpos hρhalf hε0 hρleε

/--
Completeness arithmetic for choosing parameters: if `ρ, ζn ≥ 0` and `ρ + ζn / 2 ≤ η`, then
`1 - η ≤ 1/2 + (1/2 - ρ)(1 - ζn)`.  Here `ρ` is the noise and `1 - ζn` the completeness of the
outer game, so the right side is the verifier's completeness bound.
-/
theorem hastad_parallel_completeness_target
    {η ρ ζn : ℝ}
    (hρnonneg : 0 ≤ ρ)
    (hζnnonneg : 0 ≤ ζn)
    (htarget : ρ + ζn / 2 ≤ η) :
    1 - η ≤ 1 / 2 + (1 / 2 - ρ) * (1 - ζn) := by
  have hprod : 0 ≤ ρ * ζn := mul_nonneg hρnonneg hζnnonneg
  nlinarith

variable {S : Type*}
variable [Fintype S] [DecidableEq S]

/-- The gap for a unique game `G`, with imperfect completeness: for `0 < ρ ≤ 1/2` and `δ ≥ 0`,
`1 - ζ ≤ G.value` gives MAX-3LIN value at least `1/2 + (1/2 - ρ)(1 - ζ)`, and
`G.value ≤ ρ δ²` gives value at most `1/2 + δ`. -/
theorem unique_foldedMax3Lin_inner_gap_correct
    (G : UniqueGame X Y S) [Nonempty S]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    {ζ δ : ℝ} (hδ : 0 ≤ δ) :
    (1 - ζ ≤ G.value →
        1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - ζ) ≤
          (foldedMax3Lin G.toProjectionGame ρ hρ).value) ∧
      (G.value ≤ (ρ : ℝ) * δ ^ 2 →
        (foldedMax3Lin G.toProjectionGame ρ hρ).value ≤ 1 / 2 + δ) := by
  constructor
  · intro hyes
    have hyes' : 1 - ζ ≤ G.toProjectionGame.value := by
      simpa [UniqueGame.value] using hyes
    have hcoef : 0 ≤ 1 / 2 - (ρ : ℝ) := by
      linarith
    have hmono :
        1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - ζ) ≤
          1 / 2 + (1 / 2 - (ρ : ℝ)) * G.toProjectionGame.value := by
      nlinarith
    exact hmono.trans (foldedMax3Lin_value_ge_completeness G.toProjectionGame ρ hρ)
  · intro hno
    have hno' : G.toProjectionGame.value ≤ (ρ : ℝ) * δ ^ 2 := by
      simpa [UniqueGame.value] using hno
    exact foldedMax3Lin_value_le_half_add_of_value_le
      G.toProjectionGame ρ hρ hρpos hρhalf δ hδ hno'

/-- `unique_foldedMax3Lin_inner_gap_correct` for the Boolean/XOR objective `bitValue`. -/
theorem unique_foldedMax3Lin_inner_bitGap_correct
    (G : UniqueGame X Y S) [Nonempty S]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    {ζ δ : ℝ} (hδ : 0 ≤ δ) :
    (1 - ζ ≤ G.value →
        1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - ζ) ≤
          (foldedMax3Lin G.toProjectionGame ρ hρ).bitValue) ∧
      (G.value ≤ (ρ : ℝ) * δ ^ 2 →
        (foldedMax3Lin G.toProjectionGame ρ hρ).bitValue ≤ 1 / 2 + δ) := by
  rw [WeightedMax3Lin.bitValue_eq_value]
  exact unique_foldedMax3Lin_inner_gap_correct G ρ hρ hρpos hρhalf hδ

/-- The gap problem whose instances are the unique games on question sets `X`, `Y` and label set
`S`, with value the game value. -/
def uniqueGameGapProblem (X Y S : Type*) [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty S] : GapProblem where
  Instance := UniqueGame X Y S
  value := fun G => G.value

/-- The gap problem whose instances are weighted MAX-3LIN instances on variables `Var`, with value
the Boolean/XOR value `bitValue`. -/
def weightedMax3LinGapProblem (Var : Type*) [Fintype Var] : GapProblem where
  Instance := WeightedMax3Lin Var
  value := WeightedMax3Lin.bitValue

/--
Håstad's folded verifier as a gap reduction from unique games to weighted MAX-3LIN.

The reduction maps a unique game `G` to `foldedMax3Lin G.toProjectionGame ρ hρ`, and maps the gap
`1 - ζ` versus `ρ δ²` to `1/2 + (1/2 - ρ)(1 - ζ)` versus `1/2 + δ`.
-/
def uniqueGameToWeightedMax3LinGapReduction
    [Nonempty S]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    {ζ δ : ℝ} (hδ : 0 ≤ δ) :
    GapReduction
      (uniqueGameGapProblem X Y S)
      (weightedMax3LinGapProblem (FoldedQueryVar X Y S S))
      (1 - ζ)
      ((ρ : ℝ) * δ ^ 2)
      (1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - ζ))
      (1 / 2 + δ) where
  reduce := fun G => foldedMax3Lin G.toProjectionGame ρ hρ
  completeness := by
    intro G hG
    exact (unique_foldedMax3Lin_inner_bitGap_correct
      (G := G) ρ hρ hρpos hρhalf (ζ := ζ) (δ := δ) hδ).1 hG
  soundness := by
    intro G hG
    exact (unique_foldedMax3Lin_inner_bitGap_correct
      (G := G) ρ hρ hρpos hρhalf (ζ := ζ) (δ := δ) hδ).2 hG


end

end

end PCP.Hastad
