import PCP.Dinur.Powering.WalkMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Index arithmetic for the middle window of Dinur's amplification proof

This file proves elementary arithmetic about the middle window `middleWindow t` of indices
`i` with `t/2 - √t/2 < i ≤ t/2 + √t/2` used in the moment bounds of Dinur's gap amplification
(Section 6 of *The PCP theorem by gap amplification*): the `ℕ`-subtraction identities for each
index (`middleWindow_regime`) and for each pair (`middleWindow_regime_pair`), and the bounds
`|middleWindow t| ≥ √t - 1` and `≥ 1` (`middleWindow_card_ge`, `middleWindow_card_ge_one`).
They are used in the self-loop moment bounds (e.g. `PCP.Dinur.SelfLoop.Split`,
`PCP.Dinur.SelfLoop.Marginal`).

## Main results

* `middleWindow_one_le`: every `i ∈ middleWindow t` satisfies `1 ≤ i`.
* `middleWindow_regime`: the length identities for each index `i`.
* `middleWindow_regime_pair`: the identities for the pair `(min i j, max i j)`.
* `middleWindow_card_ge`: `√t - 1 ≤ |middleWindow t|` for `t ≥ 1`.
* `middleWindow_card_ge_one`: `middleWindow t` is non-empty for `t ≥ 1`.
-/

namespace PCP.Dinur
section

open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## Length identities for middle indices -/

/-- For `t ≥ 1`, `√t ≤ t`. -/
theorem sqrt_le_self_of_one_le {t : ℕ} (ht : 1 ≤ t) :
    Real.sqrt t ≤ (t : ℝ) := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  nlinarith [h1]

/-- Every middle index is `≥ 1`.  (If `i = 0` then `0 > t/2 - √t/2`, i.e.
`√t > t`, impossible for `t ≥ 1`; and for `t = 0` the window is empty.) -/
theorem middleWindow_one_le {t i : ℕ} (hi : i ∈ middleWindow t) : 1 ≤ i := by
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · exfalso
    subst h0
    rw [mem_middleWindow] at hi
    obtain ⟨_, hlt, _⟩ := hi
    -- hlt : t/2 - √t/2 < 0  ⟹  t < √t
    simp only [Nat.cast_zero] at hlt
    have hts : (t : ℝ) < Real.sqrt t := by linarith
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · subst ht0
      simp only [Nat.cast_zero, Real.sqrt_zero] at hts
      linarith
    · have : Real.sqrt t ≤ (t : ℝ) := sqrt_le_self_of_one_le htpos
      linarith
  · exact hpos

/-- For every middle index `i`: `1 ≤ i ≤ t`, `(i-1) + (t-(i-1)) = t`,
`1 + (t-(i-1)-1) = t-(i-1)` and `t-(i-1)-1 = t-i` (identities in truncated `ℕ`
subtraction). -/
theorem middleWindow_regime {t i : ℕ} (hi : i ∈ middleWindow t) :
    1 ≤ i ∧ i ≤ t ∧
      i - 1 + (t - (i - 1)) = t ∧
      1 + (t - (i - 1) - 1) = t - (i - 1) ∧
      t - (i - 1) - 1 = t - i := by
  have h1 : 1 ≤ i := middleWindow_one_le hi
  have hit : i ≤ t := (mem_middleWindow.mp hi).1
  refine ⟨h1, hit, ?_, ?_, ?_⟩ <;> omega

/-- For distinct middle indices `i ≠ j`, with `m = min i j` and `M = max i j`: `1 ≤ m`,
`(m-1) + (t-(m-1)) = t`, `1 + (t-(m-1)-1) = t-(m-1)`, `M - m ≤ t-(m-1)-1` and
`1 ≤ t-(m-1)-1`.  These are the index side conditions of the cross-term bound. -/
theorem middleWindow_regime_pair {t i j : ℕ}
    (hi : i ∈ middleWindow t) (hj : j ∈ (middleWindow t).erase i) :
    1 ≤ min i j ∧ min i j - 1 + (t - (min i j - 1)) = t ∧
      1 + (t - (min i j - 1) - 1) = t - (min i j - 1) ∧
      max i j - min i j ≤ t - (min i j - 1) - 1 ∧
      1 ≤ t - (min i j - 1) - 1 := by
  rw [Finset.mem_erase] at hj
  obtain ⟨hne, hjmem⟩ := hj
  have hi1 : 1 ≤ i := middleWindow_one_le hi
  have hj1 : 1 ≤ j := middleWindow_one_le hjmem
  have hit : i ≤ t := (mem_middleWindow.mp hi).1
  have hjt : j ≤ t := (mem_middleWindow.mp hjmem).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## A lower bound on the window cardinality `|I| ≳ √t` -/

/-- The half-open integer interval `(⌊t/2-√t/2⌋₊, ⌊t/2+√t/2⌋₊]` sits inside the
middle window.  This is the geometric core of the `√t` cardinality bound. -/
theorem Ioc_subset_middleWindow {t : ℕ} (ht : 1 ≤ t) :
    Finset.Ioc (⌊(t : ℝ) / 2 - Real.sqrt t / 2⌋₊)
        (⌊(t : ℝ) / 2 + Real.sqrt t / 2⌋₊) ⊆ middleWindow t := by
  intro i hi
  rw [Finset.mem_Ioc] at hi
  obtain ⟨hlo, hhi⟩ := hi
  rw [mem_middleWindow]
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt t := Real.sqrt_nonneg _
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hsqrt_le : Real.sqrt t ≤ (t : ℝ) := sqrt_le_self_of_one_le ht
  -- upper bound: (i:ℝ) ≤ ⌊t/2+√t/2⌋₊ ≤ t/2+√t/2
  have hupper : (i : ℝ) ≤ (t : ℝ) / 2 + Real.sqrt t / 2 := by
    calc (i : ℝ) ≤ (⌊(t : ℝ) / 2 + Real.sqrt t / 2⌋₊ : ℝ) := by exact_mod_cast hhi
      _ ≤ (t : ℝ) / 2 + Real.sqrt t / 2 :=
          Nat.floor_le (by positivity)
  -- lower bound: t/2-√t/2 < ⌊t/2-√t/2⌋₊ + 1 ≤ i
  have hlower : (t : ℝ) / 2 - Real.sqrt t / 2 < (i : ℝ) := by
    have h1 : (t : ℝ) / 2 - Real.sqrt t / 2 <
        (⌊(t : ℝ) / 2 - Real.sqrt t / 2⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : (⌊(t : ℝ) / 2 - Real.sqrt t / 2⌋₊ : ℝ) + 1 ≤ (i : ℝ) := by
      have : ⌊(t : ℝ) / 2 - Real.sqrt t / 2⌋₊ + 1 ≤ i := hlo
      exact_mod_cast this
    linarith
  -- i ≤ t : i ≤ t/2 + √t/2 ≤ t/2 + t/2 = t
  have hit : i ≤ t := by
    have : (i : ℝ) ≤ (t : ℝ) := by
      have : (t : ℝ) / 2 + Real.sqrt t / 2 ≤ (t : ℝ) := by linarith
      linarith [hupper]
    exact_mod_cast this
  exact ⟨hit, hlower, hupper⟩

/-- `⌊t/2-√t/2⌋₊ ≤ ⌊t/2+√t/2⌋₊`, so the window interval is non-degenerate. -/
theorem floor_lo_le_floor_hi {t : ℕ} :
    ⌊(t : ℝ) / 2 - Real.sqrt t / 2⌋₊ ≤ ⌊(t : ℝ) / 2 + Real.sqrt t / 2⌋₊ := by
  apply Nat.floor_le_floor
  have : (0 : ℝ) ≤ Real.sqrt t := Real.sqrt_nonneg _
  linarith

/-- `√t - 1 ≤ |middleWindow t|` for `t ≥ 1`.
The window interval `(t/2-√t/2, t/2+√t/2]` has real length `√t`, so it contains
at least `√t - 1` integers. -/
theorem middleWindow_card_ge {t : ℕ} (ht : 1 ≤ t) :
    Real.sqrt t - 1 ≤ ((middleWindow t).card : ℝ) := by
  set a := ⌊(t : ℝ) / 2 - Real.sqrt t / 2⌋₊ with ha
  set b := ⌊(t : ℝ) / 2 + Real.sqrt t / 2⌋₊ with hb
  have hsub : Finset.Ioc a b ⊆ middleWindow t := Ioc_subset_middleWindow ht
  have hcard : (Finset.Ioc a b).card ≤ (middleWindow t).card :=
    Finset.card_le_card hsub
  have hcard_Ioc : (Finset.Ioc a b).card = b - a := Nat.card_Ioc a b
  -- real lower bound on (b - a : ℕ)
  have hab : a ≤ b := floor_lo_le_floor_hi
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt t := Real.sqrt_nonneg _
  -- (b:ℝ) ≥ t/2+√t/2 - 1  (floor > value - 1)
  have hb_lo : (t : ℝ) / 2 + Real.sqrt t / 2 - 1 < (b : ℝ) := by
    have := Nat.lt_floor_add_one ((t : ℝ) / 2 + Real.sqrt t / 2)
    rw [← hb] at this
    linarith
  -- (a:ℝ) ≤ t/2-√t/2  (floor ≤ value)
  have ha_hi : (a : ℝ) ≤ (t : ℝ) / 2 - Real.sqrt t / 2 := by
    rw [ha]
    apply Nat.floor_le
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hsqrt_le : Real.sqrt t ≤ (t : ℝ) := sqrt_le_self_of_one_le ht
    linarith
  -- so (b:ℝ) - (a:ℝ) > √t - 1
  have hdiff : Real.sqrt t - 1 < (b : ℝ) - (a : ℝ) := by linarith
  -- relate to nat subtraction
  have hba_cast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by
    rw [Nat.cast_sub hab]
  calc Real.sqrt t - 1 ≤ (b : ℝ) - (a : ℝ) := le_of_lt hdiff
    _ = ((b - a : ℕ) : ℝ) := hba_cast.symm
    _ = ((Finset.Ioc a b).card : ℝ) := by rw [hcard_Ioc]
    _ ≤ ((middleWindow t).card : ℝ) := by exact_mod_cast hcard

/-- For `t ≥ 1`, the upper endpoint floor `⌊t/2+√t/2⌋₊` is itself a member of the
middle window. -/
theorem floor_hi_mem_middleWindow {t : ℕ} (ht : 1 ≤ t) :
    ⌊(t : ℝ) / 2 + Real.sqrt t / 2⌋₊ ∈ middleWindow t := by
  set b := ⌊(t : ℝ) / 2 + Real.sqrt t / 2⌋₊ with hb
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt t := Real.sqrt_nonneg _
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt t := by
    rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
    exact Real.sqrt_le_sqrt ht1
  have hsqrt_le : Real.sqrt t ≤ (t : ℝ) := sqrt_le_self_of_one_le ht
  rw [mem_middleWindow]
  have hb_le : (b : ℝ) ≤ (t : ℝ) / 2 + Real.sqrt t / 2 :=
    Nat.floor_le (by positivity)
  have hb_lo : (t : ℝ) / 2 + Real.sqrt t / 2 - 1 < (b : ℝ) := by
    have := Nat.lt_floor_add_one ((t : ℝ) / 2 + Real.sqrt t / 2)
    rw [← hb] at this
    linarith
  refine ⟨?_, ?_, hb_le⟩
  · -- b ≤ t
    have : (b : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  · -- t/2 - √t/2 < b
    linarith

/-- `1 ≤ |middleWindow t|` for `t ≥ 1`. -/
theorem middleWindow_card_ge_one {t : ℕ} (ht : 1 ≤ t) :
    1 ≤ (middleWindow t).card :=
  Finset.card_pos.mpr ⟨_, floor_hi_mem_middleWindow ht⟩

end PoweringData

end
end PCP.Dinur
