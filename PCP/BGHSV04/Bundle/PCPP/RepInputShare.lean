import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Field.Basic
import PCP.RobustLTC.Basic

/-!
# The share of a repeated input slot can be pushed toward `1`

This file proves the arithmetic fact behind the weighting of Remark 7.3 of Ben-Sasson, Goldreich,
Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*:
repeating each oracle's queries only among themselves lets the input share of a local view approach
`1`.

With the unrepeated Proximity input slot, the input share of the local view in the input branch of
`bundledPhysicalShortWeightedRobustThresholdValid` is
`Nat.card (proximityInputSlot …) / (Fintype.card F + Nat.card (proximityInputSlot …))`. This is at
most `K / (Fintype.card F + K)` for every choice of repeat counts, and
`bundledPhysicalShortWeightedRobustThresholdValid_lt_expectedRobustness` shows that it forces the
whole threshold strictly below `(1 - γ / 3) ^ 2 * inputFarDelta` once `15 * K ≤ Fintype.card F`
(which the Main Construct requires).

The slot `proximityInputSlotRep rep` contains `rep` copies of each input position. At ambient
dimension one its cardinality is exactly `rep * K` (`proximityInputSlotRep_card_dim_one`), so the
share becomes `rep * K / (C + rep * K)`, where `C` collects every term of the local view that does
not depend on `rep`. Unlike `K / (C + K)`, this ratio exceeds any target `ρ < 1` for `rep` large
enough (`exists_rep_repeatedShare_ge`). The file also proves that repetition does not change
relative Hamming distance (`relativeDistance_repeat_eq`).
-/

namespace PCP.BGHSV04
section

/-- For any `C ≥ 0`, any `K > 0` and any target `0 ≤ ρ < 1`, some number of copies `rep`
makes the repeated share `rep * K / (C + rep * K)` at least `ρ`. By contrast the unrepeated share
`K / (C + K)` is a fixed number below `1` whenever `C > 0`. -/
theorem exists_rep_repeatedShare_ge
    (C K : ℝ) (hC : 0 ≤ C) (hK : 0 < K) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ rep : ℕ, ρ ≤ (rep : ℝ) * K / (C + (rep : ℝ) * K) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hKρ : 0 < K * (1 - ρ) := mul_pos hK h1ρ
  obtain ⟨rep, hrep⟩ := exists_nat_gt (ρ * C / (K * (1 - ρ)))
  refine ⟨rep, ?_⟩
  have hrep' : ρ * C < (rep : ℝ) * (K * (1 - ρ)) := (div_lt_iff₀ hKρ).mp hrep
  have hCnonneg : 0 ≤ ρ * C := mul_nonneg hρ0 hC
  have hrepK : 0 < (rep : ℝ) * (K * (1 - ρ)) := lt_of_le_of_lt hCnonneg hrep'
  have hrepPos : 0 < (rep : ℝ) := by
    rcases Nat.eq_zero_or_pos rep with h0 | hpos
    · exfalso; rw [h0] at hrepK; simp at hrepK
    · exact_mod_cast hpos
  have hden : 0 < C + (rep : ℝ) * K := by nlinarith [mul_pos hrepPos hK]
  rw [le_div_iff₀ hden]
  nlinarith [hrep']

/-- For any `C ≥ 0`, `K > 0` and `ε > 0`, some number of copies `rep` makes the repeated share
`rep * K / (C + rep * K)` at least `1 - ε`. -/
theorem exists_rep_repeatedShare_ge_one_sub
    (C K : ℝ) (hC : 0 ≤ C) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ rep : ℕ, 1 - ε ≤ (rep : ℝ) * K / (C + (rep : ℝ) * K) := by
  by_cases hε1 : ε ≤ 1
  · exact exists_rep_repeatedShare_ge C K hC hK (1 - ε) (by linarith) (by linarith)
  · rw [not_le] at hε1
    exact ⟨0, by simp only [Nat.cast_zero, zero_mul, zero_div]; linarith⟩

/-- Repeating two words `rep` times, each copy indexed by `Fin rep × Index`, does not change
their relative Hamming distance: numerator and denominator both scale by `rep`. Hence in the
Claim-8.5 input-repair argument the `rep` copies of an input position in `proximityInputSlotRep`
contribute to relative distance exactly as the single position does in the unrepeated slot. -/
theorem relativeDistance_repeat_eq
    {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet] [DecidableEq Index]
    [DecidableEq Alphabet] (rep : ℕ) (hrep : 0 < rep) (hIndex : 0 < Fintype.card Index)
    (x y : Index → Alphabet) :
    PCP.RobustLTC.relativeDistance (fun p : Fin rep × Index => x p.2)
        (fun p : Fin rep × Index => y p.2) =
      PCP.RobustLTC.relativeDistance x y := by
  have hset :
      (Finset.univ : Finset (Fin rep × Index)).filter (fun p => x p.2 ≠ y p.2) =
        (Finset.univ : Finset (Fin rep)) ×ˢ
          ((Finset.univ : Finset Index).filter (fun i => x i ≠ y i)) := by
    ext p
    simp [Finset.mem_filter, Finset.mem_product]
  have hcard :
      PCP.RobustLTC.hammingDistance (fun p : Fin rep × Index => x p.2)
          (fun p : Fin rep × Index => y p.2) =
        rep * PCP.RobustLTC.hammingDistance x y := by
    show (Finset.univ.filter (fun p : Fin rep × Index => x p.2 ≠ y p.2)).card = _
    rw [hset, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rfl
  have hrepR : (rep : ℝ) ≠ 0 := by exact_mod_cast hrep.ne'
  have hIdxR : (Fintype.card Index : ℝ) ≠ 0 := by exact_mod_cast hIndex.ne'
  have hcardR : (rep : ℝ) * (Fintype.card Index : ℝ) ≠ 0 := mul_ne_zero hrepR hIdxR
  show (PCP.RobustLTC.hammingDistance (fun p : Fin rep × Index => x p.2)
      (fun p : Fin rep × Index => y p.2) : ℝ) / (Fintype.card (Fin rep × Index) : ℝ) =
    (PCP.RobustLTC.hammingDistance x y : ℝ) / (Fintype.card Index : ℝ)
  rw [hcard, Fintype.card_prod, Fintype.card_fin]
  push_cast
  rw [div_eq_div_iff hcardR hIdxR]
  ring

end
end PCP.BGHSV04
