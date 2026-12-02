import Probability.Hellinger.Averaging
import Probability.Hellinger.Sampling

/-!
# Power miss probabilities for sampled cover

This file instantiates the abstract `miss` function of `Probability.Hellinger.SampledCover`
with the independent-sampling miss probability `(1 - ν c)^N`: the probability that `N`
independent samples from `ν` all miss `c`. It proves the resulting bounds for one side
(`weightedPowerMissMass`) and for both sides (`twoSidedPowerMissMass`), pointwise and averaged
over an index `ω`, with the Hellinger deficit either explicit or bounded through a consistency
value `V ≤ τ + (1 - τ) 𝔼_ω[H]`.
-/

open scoped BigOperators

noncomputable section

namespace Probability
namespace Hellinger

variable {Ω C : Type*}

/-- The probability `(1 - ν c)^N` that `N` independent samples from the mass `ν` all miss the
point `c`. -/
def powerMiss (N : ℕ) (ν : C → ℝ) (c : C) : ℝ :=
  (1 - ν c) ^ N

/-- The `μ`-weighted miss mass `∑ c, μ c (1 - ν c)^N` for `N` samples from `ν`. -/
def weightedPowerMissMass [Fintype C] (N : ℕ) (μ ν : C → ℝ) : ℝ :=
  weightedMissMass μ (powerMiss N ν)

/-- The symmetrized miss mass: `μ`-weighted miss mass of `N` samples from `ν` plus the
`ν`-weighted miss mass of `N` samples from `μ`. -/
def twoSidedPowerMissMass [Fintype C] (N : ℕ) (μ ν : C → ℝ) : ℝ :=
  weightedPowerMissMass N μ ν + weightedPowerMissMass N ν μ

/-- `N`-sample miss probability is at most one for a probability mass. -/
theorem powerMiss_le_one [Fintype C] (N : ℕ) (ν : C → ℝ)
    (hν_nonneg : ∀ c, 0 ≤ ν c) (hν_sum : ∑ c : C, ν c = 1) (c : C) :
    powerMiss N ν c ≤ 1 := by
  have hν_le_one : ν c ≤ 1 :=
    pointwise_le_one_of_sum_eq_one ν hν_nonneg hν_sum c
  unfold powerMiss
  have hbase0 : 0 ≤ 1 - ν c := by linarith
  have hbase1 : 1 - ν c ≤ 1 := by linarith [hν_nonneg c]
  have hpow : (1 - ν c) ^ N ≤ (1 : ℝ) ^ N :=
    pow_le_pow_left₀ hbase0 hbase1 N
  simp at hpow
  exact hpow

/--
If `(1 - s)^N ≤ ζ` and `ν` is a probability mass, then `powerMiss N ν c ≤ ζ` whenever
`s ≤ ν c`. This is the large-mass hypothesis of `weightedMissMass_le_zeta_add_smallSetMass`.
-/
theorem powerMiss_le_zeta_of_large [Fintype C] (N : ℕ) (ν : C → ℝ)
    {s ζ : ℝ}
    (hν_nonneg : ∀ c, 0 ≤ ν c) (hν_sum : ∑ c : C, ν c = 1)
    (hpow : (1 - s) ^ N ≤ ζ) :
    ∀ c, s ≤ ν c → powerMiss N ν c ≤ ζ := by
  intro c hc
  have hν_le_one : ν c ≤ 1 :=
    pointwise_le_one_of_sum_eq_one ν hν_nonneg hν_sum c
  unfold powerMiss
  have hbase0 : 0 ≤ 1 - ν c := by linarith
  have hbase_le : 1 - ν c ≤ 1 - s := by linarith
  have hmiss_le : (1 - ν c) ^ N ≤ (1 - s) ^ N :=
    pow_le_pow_left₀ hbase0 hbase_le N
  exact le_trans hmiss_le hpow

variable [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
/-- Hellinger overlap is symmetric. -/
theorem hellingerOverlap_comm (μ ν : C → ℝ) :
    hellingerOverlap μ ν = hellingerOverlap ν μ := by
  unfold hellingerOverlap
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_comm]

/-- If `(1 - s)^N ≤ ζ`, `0 ≤ s`, `0 ≤ ζ`, `μ ≥ 0` with `∑ μ ≤ 1`, and `ν` is a probability mass,
then `weightedPowerMissMass N μ ν ≤ ζ + |C| s + ∑ c, (μ c - ν c)⁺`. -/
theorem weightedPowerMissMass_le_zeta_add_card_mul_add_positivePart
    (N : ℕ) (μ ν : C → ℝ) {s ζ : ℝ}
    (hs : 0 ≤ s)
    (hμ_nonneg : ∀ c, 0 ≤ μ c)
    (hμ_sum : ∑ c : C, μ c ≤ 1)
    (hν_nonneg : ∀ c, 0 ≤ ν c)
    (hν_sum : ∑ c : C, ν c = 1)
    (hζ : 0 ≤ ζ)
    (hpow : (1 - s) ^ N ≤ ζ) :
    weightedPowerMissMass N μ ν ≤
      ζ + (Fintype.card C : ℝ) * s + ∑ c : C, positivePart (μ c - ν c) := by
  unfold weightedPowerMissMass
  exact weightedMissMass_le_zeta_add_card_mul_add_positivePart μ ν (powerMiss N ν)
    hs hμ_nonneg hμ_sum hζ
    (powerMiss_le_zeta_of_large N ν hν_nonneg hν_sum hpow)
    (powerMiss_le_one N ν hν_nonneg hν_sum)

/-- For probability masses `μ`, `ν`, if `(1 - s)^N ≤ ζ`, `0 ≤ s` and `0 ≤ ζ`, then
`weightedPowerMissMass N μ ν ≤ ζ + |C| s + √(2 (1 - H(μ, ν)))`. -/
theorem weightedPowerMissMass_le_zeta_add_card_mul_add_sqrt_hellinger_deficit
    (N : ℕ) (μ ν : C → ℝ) {s ζ : ℝ}
    (hs : 0 ≤ s)
    (hμ_nonneg : ∀ c, 0 ≤ μ c)
    (hν_nonneg : ∀ c, 0 ≤ ν c)
    (hμ_sum : ∑ c : C, μ c = 1)
    (hν_sum : ∑ c : C, ν c = 1)
    (hζ : 0 ≤ ζ)
    (hpow : (1 - s) ^ N ≤ ζ) :
    weightedPowerMissMass N μ ν ≤
      ζ + (Fintype.card C : ℝ) * s
        + Real.sqrt (2 * (1 - hellingerOverlap μ ν)) := by
  unfold weightedPowerMissMass
  exact weightedMissMass_le_zeta_add_card_mul_add_sqrt_hellinger_deficit
    μ ν (powerMiss N ν) hs hμ_nonneg hν_nonneg hμ_sum hν_sum hζ
    (powerMiss_le_zeta_of_large N ν hν_nonneg hν_sum hpow)
    (powerMiss_le_one N ν hν_nonneg hν_sum)

/-- For probability masses `μ`, `ν`, if `(1 - s)^N ≤ ζ`, `0 ≤ s` and `0 ≤ ζ`, then
`twoSidedPowerMissMass N μ ν ≤ 2ζ + 2 |C| s + 2 √(2 (1 - H(μ, ν)))`. -/
theorem twoSidedPowerMissMass_le_two_zeta_add_two_card_mul_add_two_sqrt_hellinger_deficit
    (N : ℕ) (μ ν : C → ℝ) {s ζ : ℝ}
    (hs : 0 ≤ s)
    (hμ_nonneg : ∀ c, 0 ≤ μ c)
    (hν_nonneg : ∀ c, 0 ≤ ν c)
    (hμ_sum : ∑ c : C, μ c = 1)
    (hν_sum : ∑ c : C, ν c = 1)
    (hζ : 0 ≤ ζ)
    (hpow : (1 - s) ^ N ≤ ζ) :
    twoSidedPowerMissMass N μ ν ≤
      2 * ζ + 2 * (Fintype.card C : ℝ) * s
        + 2 * Real.sqrt (2 * (1 - hellingerOverlap μ ν)) := by
  unfold twoSidedPowerMissMass
  have hf := weightedPowerMissMass_le_zeta_add_card_mul_add_sqrt_hellinger_deficit
    N μ ν hs hμ_nonneg hν_nonneg hμ_sum hν_sum hζ hpow
  have hr := weightedPowerMissMass_le_zeta_add_card_mul_add_sqrt_hellinger_deficit
    N ν μ hs hν_nonneg hμ_nonneg hν_sum hμ_sum hζ hpow
  rw [hellingerOverlap_comm ν μ] at hr
  linarith

variable [Fintype Ω] [Nonempty Ω]

omit [Nonempty Ω] in
/-- Uniform average of a sum. -/
theorem avg_add (f g : Ω → ℝ) :
    Probability.avg (fun ω : Ω => f ω + g ω) = Probability.avg f + Probability.avg g := by
  unfold Probability.avg
  rw [Finset.sum_add_distrib]
  ring

/-- Averaged form of
`weightedPowerMissMass_le_zeta_add_card_mul_add_sqrt_hellinger_deficit`: the average over `ω`
of `weightedPowerMissMass N (μ ω) (ν ω)` is at most `ζ + |C| s + √(2 𝔼_ω[1 - H(μ ω, ν ω)])`. -/
theorem avg_weightedPowerMissMass_le_zeta_add_card_mul_add_sqrt_avg_deficit
    (N : ℕ) (μ ν : Ω → C → ℝ) {s ζ : ℝ}
    (hs : 0 ≤ s)
    (hμ_nonneg : ∀ ω c, 0 ≤ μ ω c)
    (hν_nonneg : ∀ ω c, 0 ≤ ν ω c)
    (hμ_sum : ∀ ω, ∑ c : C, μ ω c = 1)
    (hν_sum : ∀ ω, ∑ c : C, ν ω c = 1)
    (hζ : 0 ≤ ζ)
    (hpow : (1 - s) ^ N ≤ ζ) :
    Probability.avg (fun ω : Ω => weightedPowerMissMass N (μ ω) (ν ω)) ≤
      ζ + (Fintype.card C : ℝ) * s
        + Real.sqrt (2 * Probability.avg
            (fun ω : Ω => 1 - hellingerOverlap (μ ω) (ν ω))) := by
  unfold weightedPowerMissMass
  exact avg_weightedMissMass_le_zeta_add_card_mul_add_sqrt_avg_deficit
    μ ν (fun ω => powerMiss N (ν ω)) hs hμ_nonneg hν_nonneg hμ_sum hν_sum hζ
    (fun ω => powerMiss_le_zeta_of_large N (ν ω) (hν_nonneg ω) (hν_sum ω) hpow)
    (fun ω => powerMiss_le_one N (ν ω) (hν_nonneg ω) (hν_sum ω))

/--
The bound of `avg_weightedPowerMissMass_le_zeta_add_card_mul_add_sqrt_avg_deficit` with the
Hellinger deficit bounded through a consistency value: if `τ < 1` and
`1 - ε ≤ V ≤ τ + (1 - τ) 𝔼_ω[H(μ ω, ν ω)]`, the average is at most `ζ + |C| s + √(2 ε / (1 - τ))`.
-/
theorem avg_weightedPowerMissMass_le_zeta_add_card_mul_add_sqrt_value_deficit
    (N : ℕ) (μ ν : Ω → C → ℝ) {s ζ V τ ε : ℝ}
    (hs : 0 ≤ s)
    (hμ_nonneg : ∀ ω c, 0 ≤ μ ω c)
    (hν_nonneg : ∀ ω c, 0 ≤ ν ω c)
    (hμ_sum : ∀ ω, ∑ c : C, μ ω c = 1)
    (hν_sum : ∀ ω, ∑ c : C, ν ω c = 1)
    (hζ : 0 ≤ ζ)
    (hpow : (1 - s) ^ N ≤ ζ)
    (hτ : τ < 1)
    (hV_lower : 1 - ε ≤ V)
    (hV_upper :
      V ≤ τ + (1 - τ) * Probability.avg
        (fun ω : Ω => hellingerOverlap (μ ω) (ν ω))) :
    Probability.avg (fun ω : Ω => weightedPowerMissMass N (μ ω) (ν ω)) ≤
      ζ + (Fintype.card C : ℝ) * s
        + Real.sqrt (2 * (ε / (1 - τ))) := by
  unfold weightedPowerMissMass
  exact avg_weightedMissMass_le_zeta_add_card_mul_add_sqrt_value_deficit
    μ ν (fun ω => powerMiss N (ν ω)) hs hμ_nonneg hν_nonneg hμ_sum hν_sum hζ
    (fun ω => powerMiss_le_zeta_of_large N (ν ω) (hν_nonneg ω) (hν_sum ω) hpow)
    (fun ω => powerMiss_le_one N (ν ω) (hν_nonneg ω) (hν_sum ω))
    hτ hV_lower hV_upper

/-- Averaged two-sided bound: the average over `ω` of `twoSidedPowerMissMass N (μ ω) (ν ω)` is
at most `2ζ + 2 |C| s + 2 √(2 𝔼_ω[1 - H(μ ω, ν ω)])`. -/
theorem avg_twoSidedPowerMissMass_le_two_zeta_add_two_card_mul_add_two_sqrt_avg_deficit
    (N : ℕ) (μ ν : Ω → C → ℝ) {s ζ : ℝ}
    (hs : 0 ≤ s)
    (hμ_nonneg : ∀ ω c, 0 ≤ μ ω c)
    (hν_nonneg : ∀ ω c, 0 ≤ ν ω c)
    (hμ_sum : ∀ ω, ∑ c : C, μ ω c = 1)
    (hν_sum : ∀ ω, ∑ c : C, ν ω c = 1)
    (hζ : 0 ≤ ζ)
    (hpow : (1 - s) ^ N ≤ ζ) :
    Probability.avg (fun ω : Ω => twoSidedPowerMissMass N (μ ω) (ν ω)) ≤
      2 * ζ + 2 * (Fintype.card C : ℝ) * s
        + 2 * Real.sqrt (2 * Probability.avg
            (fun ω : Ω => 1 - hellingerOverlap (μ ω) (ν ω))) := by
  unfold twoSidedPowerMissMass
  rw [avg_add]
  have hf := avg_weightedPowerMissMass_le_zeta_add_card_mul_add_sqrt_avg_deficit
    N μ ν hs hμ_nonneg hν_nonneg hμ_sum hν_sum hζ hpow
  have hr := avg_weightedPowerMissMass_le_zeta_add_card_mul_add_sqrt_avg_deficit
    N ν μ hs hν_nonneg hμ_nonneg hν_sum hμ_sum hζ hpow
  have hdef_eq :
      Probability.avg (fun ω : Ω => 1 - hellingerOverlap (ν ω) (μ ω)) =
        Probability.avg (fun ω : Ω => 1 - hellingerOverlap (μ ω) (ν ω)) := by
    apply congrArg Probability.avg
    funext ω
    rw [hellingerOverlap_comm (ν ω) (μ ω)]
  rw [hdef_eq] at hr
  linarith

/--
Averaged two-sided bound with the Hellinger deficit bounded through a consistency value: if
`τ < 1` and `1 - ε ≤ V ≤ τ + (1 - τ) 𝔼_ω[H(μ ω, ν ω)]`, the average over `ω` of
`twoSidedPowerMissMass N (μ ω) (ν ω)` is at most `2ζ + 2 |C| s + 2 √(2 ε / (1 - τ))`.
-/
theorem avg_twoSidedPowerMissMass_le_two_zeta_add_two_card_mul_add_two_sqrt_value_deficit
    (N : ℕ) (μ ν : Ω → C → ℝ) {s ζ V τ ε : ℝ}
    (hs : 0 ≤ s)
    (hμ_nonneg : ∀ ω c, 0 ≤ μ ω c)
    (hν_nonneg : ∀ ω c, 0 ≤ ν ω c)
    (hμ_sum : ∀ ω, ∑ c : C, μ ω c = 1)
    (hν_sum : ∀ ω, ∑ c : C, ν ω c = 1)
    (hζ : 0 ≤ ζ)
    (hpow : (1 - s) ^ N ≤ ζ)
    (hτ : τ < 1)
    (hV_lower : 1 - ε ≤ V)
    (hV_upper :
      V ≤ τ + (1 - τ) * Probability.avg
        (fun ω : Ω => hellingerOverlap (μ ω) (ν ω))) :
    Probability.avg (fun ω : Ω => twoSidedPowerMissMass N (μ ω) (ν ω)) ≤
      2 * ζ + 2 * (Fintype.card C : ℝ) * s
        + 2 * Real.sqrt (2 * (ε / (1 - τ))) := by
  unfold twoSidedPowerMissMass
  rw [avg_add]
  have hf := avg_weightedPowerMissMass_le_zeta_add_card_mul_add_sqrt_value_deficit
    N μ ν hs hμ_nonneg hν_nonneg hμ_sum hν_sum hζ hpow hτ hV_lower hV_upper
  have hHavg_eq :
      Probability.avg (fun ω : Ω => hellingerOverlap (ν ω) (μ ω)) =
        Probability.avg (fun ω : Ω => hellingerOverlap (μ ω) (ν ω)) := by
    apply congrArg Probability.avg
    funext ω
    exact hellingerOverlap_comm (ν ω) (μ ω)
  have hV_upper_rev :
      V ≤ τ + (1 - τ) * Probability.avg
        (fun ω : Ω => hellingerOverlap (ν ω) (μ ω)) := by
    rw [hHavg_eq]
    exact hV_upper
  have hr := avg_weightedPowerMissMass_le_zeta_add_card_mul_add_sqrt_value_deficit
    N ν μ hs hν_nonneg hμ_nonneg hν_sum hμ_sum hζ hpow hτ hV_lower hV_upper_rev
  linarith

end Hellinger
end Probability

end
