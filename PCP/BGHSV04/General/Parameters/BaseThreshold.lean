import PCP.BGHSV04.General.Parameters.SamplingCondition

/-!
# The §8.3 base threshold over a field of arbitrary extra exponent

`PCP.BGHSV04.General.Parameters.SamplingNumerics` shows, over the §6.2 field
`blockMainConstructField`, that some repetition count `rep` makes the per-line *base* robustness
threshold reach Theorem 3.1's expected robustness on all but a `samplingDelta / 6` fraction of
canonical lines.  That proof uses the field only through `card_pos`, `blockHeight ≤ |F|` and the
slot-count bound `slotC`, so this file restates it over
`blockExpField (d + 1) N e = GaloisField 2 (blockHeight (d + 1) N + e)` for an arbitrary extra
exponent `e > 0`; the window verifier needs a larger exponent than `blockFieldExponent`.

`blockExpField_lineDensity_ge_of_pow_le` makes the per-line density condition explicit: with
`m = d + 1` and `|F| = 2^{h + e}`, the condition `10077696 ≤ sd³ · K / |F|^{m-1}` follows from
`10077696 · 2^{(m-1)(h+e)} ≤ sd³ · K`.  Raising the exponent from `e` to `e'` multiplies the
required input count `K` by `(2^{e' - e})^{m-1}`; from `blockFieldExponent m` to
`blockWindowFieldExponent m ε` that factor is at most `(4m·⌈1/ε⌉)^{m-1}`.  The requirement is still
of the form `K ≳_m n^{(m-1)/m}`, and it is vacuous at `m = 1`.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open DHK
open PCP.BGHSV04.TwoIndex.StraightLineBridge Probability

noncomputable section

/-- Over `blockExpField (d + 1) N e`, whose size is `2^{h + e}`, the numeric bound
`10077696 · 2^{d(h + e)} ≤ sd³ · K` implies the per-line sampling condition
`10077696 ≤ sd³ · (K / |F|^d)`.  Exponent-generic form of
`blockMainConstructField_lineDensity_ge_of_pow_le`. -/
theorem blockExpField_lineDensity_ge_of_pow_le {d e N K : ℕ} {sd : ℝ} (he : 0 < e)
    (hle : 10077696 * ((2 : ℝ) ^ (d * (blockHeight (d + 1) N + e))) ≤ sd ^ 3 * (K : ℝ)) :
    10077696 ≤ sd ^ 3 * ((K : ℝ) / (Fintype.card (blockExpField (d + 1) N e) : ℝ) ^ d) := by
  have hcard : (Fintype.card (blockExpField (d + 1) N e) : ℝ) =
      (2 : ℝ) ^ (blockHeight (d + 1) N + e) := by
    rw [blockExpField_card he]
    push_cast
    ring
  have hpow : (Fintype.card (blockExpField (d + 1) N e) : ℝ) ^ d =
      (2 : ℝ) ^ (d * (blockHeight (d + 1) N + e)) := by
    rw [hcard, ← pow_mul, Nat.mul_comm]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (d * (blockHeight (d + 1) N + e)) := by positivity
  rw [hpow, mul_div_assoc', le_div_iff₀ hpos]
  linarith

set_option maxHeartbeats 1000000 in
/-- **The general-`m` §8.3 base threshold over `blockExpField (d + 1) N e`.**

Given a small-bias direction family (bias `λ`), `K ≤ 3|F|^{d+1}` distinct input points, the
per-line density and bias conditions `hline`, `hbias`, and the constant conditions on
`γ, δ, ε, samplingDelta, c`, there is a repetition count `rep > 0` such that, for a uniformly
random canonical line `s`, the probability that
`bundledPhysicalGeneralBaseRobustThreshold` (computed from the number of proximity input slots on
`s`) is below `(1 - γ/3)² · δ` is at most `samplingDelta / 6`.  Exponent-generic form of
`exists_rep_blockMainConstructField_baseRobustThreshold_ge_expectedRobustness`. -/
theorem exists_rep_blockExpField_baseRobustThreshold_ge_expectedRobustness
    {Y : Type*} [Fintype Y] [Nonempty Y] {d e N K bundleBits : ℕ}
    (direction : Y → (Fin (d + 1) → blockExpField (d + 1) N e))
    (hdirY : ∀ y : Y, direction y ≠ 0)
    (inputPoint : Fin K → (Fin (d + 1) → blockExpField (d + 1) N e))
    (hinj : Function.Injective inputPoint)
    {ε samplingDelta δ γ c lambda : ℝ}
    (he : 0 < e) (hK : 0 < K)
    (hsmall : finiteFieldSmallBias direction lambda) (hlambda : 0 ≤ lambda)
    (hKsmall : (K : ℝ) ≤ 3 * (Fintype.card (blockExpField (d + 1) N e) : ℝ) ^ (d + 1))
    (hline : 10077696 ≤ samplingDelta ^ 3 *
      ((K : ℝ) / (Fintype.card (blockExpField (d + 1) N e) : ℝ) ^ d))
    (hbias : lambda ≤ samplingDelta ^ 3 *
      ((K : ℝ) / (Fintype.card (blockExpField (d + 1) N e) : ℝ) ^ (d + 1)) / 10077696)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling1 : samplingDelta ≤ 1)
    (hsampling : samplingDelta ≤ γ * δ / 2)
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits * ((ε / 2 ^ 28) / 8))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits * (1 / 32))
    (hδγ : δ ≤ γ / c) :
    ∃ rep : ℕ, 0 < rep ∧
      eventProb (fun s : canonicalLineCarrier (F := blockExpField (d + 1) N e)
          (nonzeroDirectionPivot (F := blockExpField (d + 1) N e) direction hdirY) =>
        ¬ ((1 - γ / 3) ^ 2 * δ ≤ bundledPhysicalGeneralBaseRobustThreshold rep
            (Nat.card (proximityInputSlot direction
              (nonzeroDirectionPivot (F := blockExpField (d + 1) N e) direction hdirY)
              s inputPoint))
            (blockHeight (d + 1) N) bundleBits (blockExpField (d + 1) N e)
            ε samplingDelta δ)) ≤ samplingDelta / 6 := by
  have hFpos : (0 : ℝ) < (Fintype.card (blockExpField (d + 1) N e) : ℝ) := by
    exact_mod_cast blockExpField_card_pos (d + 1) N e
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  refine exists_rep_proximityInputSlot_generalBaseRobustThreshold_ge_expectedRobustness
    (F := blockExpField (d + 1) N e) (h := blockHeight (d + 1) N)
    direction hdirY inputPoint hinj
    (blockHeight_le_blockExpField_card he (d + 1) N) hK hsmall hlambda ?_ ?_
    hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling1 hsampling hfactor hc0 hcAlg hcArm hδγ
  · exact slotC_of_card_pow_le_general (hsd0 := hsampling0.le) (hsd1 := by linarith) hKsmall
  · exact generalSamplingParam_of_lineDensity_ge hFpos hKr hsampling0 hline hbias

end

end
end PCP.BGHSV04
