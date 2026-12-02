import Hardness.HastadKhot.TwoProver
import PCP.Hastad.InnerGap

/-!
# Max-E3-Lin-2 is hard to approximate within `2 − ε`

Reference: Johan Håstad, *Some optimal inapproximability results*, JACM 48 (2001), §5,
Theorems 5.4–5.5.

Håstad's linear-equations test is `PCP.Hastad.foldedMax3Lin`, which turns any projection game into
a weighted system of three-variable linear equations over `GF(2)` and satisfies

* `foldedMax3Lin_value_ge_completeness` — `1/2 + (1/2 − ρ)·value(G) ≤ value(foldedMax3Lin G ρ)`;
* `foldedMax3Lin_value_le_half_add_of_value_le` — if `value(G) ≤ ρδ²` then
  `value(foldedMax3Lin G ρ) ≤ 1/2 + δ`.

`PCP.Hastad.InnerGap` instantiates these at unique games.  This file instantiates them at the
two-prover protocol `2PP(u)` of Håstad–Khot (*Query Efficient PCPs with Perfect Completeness*),
whose two properties are proved in `Hardness.HastadKhot.TwoProver`:

* `twoPP_value_eq_one` — perfect completeness on a satisfiable formula;
* `twoPP_value_le` (Håstad–Khot Theorem 2.1, via Rao's parallel repetition) — value at most `d^u`,
  `d < 1`, on a formula that is at most `c`-satisfiable.

Choosing `u` with `d^u ≤ ρδ²` gives Håstad's gap: **`1 − ρ` versus `1/2 + δ`**.  Since a random
assignment satisfies half the equations, and `(1 − ρ)/(1/2 + δ) → 2`, this is the `2 − ε`
inapproximability of Max-E3-Lin-2, conditional on the NP-hardness of the outer gap problem
(distinguishing satisfiable 3-CNF formulas from at-most-`c`-satisfiable ones — Håstad's
Theorem 2.24, the PCP theorem, which is not proved in this file).
-/

namespace Hardness.HastadKhot

open PCP Games

open scoped BigOperators

noncomputable section

/-- **Håstad's gap for Max-E3-Lin-2**, over the two-prover protocol `2PP(u)`.

For a fixed `c < 1` and noise/error parameters `ρ, δ`, once `u` is large enough:

* a satisfiable formula produces a system in which `1 − ρ` of the equations can be satisfied;
* a formula that is at most `c`-satisfiable produces one in which at most `1/2 + δ` can be.

`ρ` and `δ` may be taken arbitrarily small, so the ratio between the two thresholds is arbitrarily
close to `2`, which a random assignment already achieves. -/
theorem max3Lin_gap {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ρ : NNReal) (hρ : ρ ≤ 1) (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u₀ : ℕ, ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
      (_ : NeZero φ.numClauses) (u : ℕ), u₀ ≤ u →
      ((∃ τ : Var → Bool, φ.SatBy τ) →
          1 - (ρ : ℝ) ≤ (PCP.Hastad.foldedMax3Lin (twoPP φ u) ρ hρ).bitValue) ∧
      ((∀ τ : Var → Bool, φ.satFrac τ ≤ c) →
          (PCP.Hastad.foldedMax3Lin (twoPP φ u) ρ hρ).bitValue ≤ 1 / 2 + δ) := by
  obtain ⟨d, hd0, hd1, hval⟩ := twoPP_value_le hc0 hc1
  obtain ⟨u₀, hu₀⟩ : ∃ n : ℕ, d ^ n < (ρ : ℝ) * δ ^ 2 :=
    exists_pow_lt_of_lt_one (by positivity) hd1
  refine ⟨u₀, ?_⟩
  intro Var hFin hDec φ hNZ u hu
  rw [PCP.WeightedMax3Lin.bitValue_eq_value]
  constructor
  · rintro ⟨τ, hτ⟩
    have hcomp := PCP.Hastad.foldedMax3Lin_value_ge_completeness (twoPP φ u) ρ hρ
    rw [twoPP_value_eq_one φ u hτ] at hcomp
    have : (1 : ℝ) - (ρ : ℝ) = 1 / 2 + (1 / 2 - (ρ : ℝ)) * 1 := by ring
    rw [this]
    exact hcomp
  · intro hsat
    refine PCP.Hastad.foldedMax3Lin_value_le_half_add_of_value_le (twoPP φ u) ρ hρ hρpos hρhalf
      δ (le_of_lt hδ) ?_
    have h2 : (twoPP φ u).value ≤ d ^ u := hval Var hFin hDec φ hNZ u hsat
    have h3 : d ^ u ≤ d ^ u₀ := pow_le_pow_of_le_one hd0 (le_of_lt hd1) hu
    linarith

end

end Hardness.HastadKhot
