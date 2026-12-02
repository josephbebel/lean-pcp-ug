import Invariance.Mossel.Relaxed.Reduction

/-!
# Positive-prefix quantitative relaxed MIST bound

This file bundles the positive-prefix relaxed Majority is Stablest (MIST) bound obtained from the
scalar budget in `Invariance.Mossel.Relaxed.Reduction`: given a quantitative all-low-influence
MIST bound `H`, for every `ε > 0` there are a relaxed degree `e` and a threshold `τ > 0` such that
every bounded pair with no coordinate at which both block influences exceed `τ` satisfies the
upper `r`-stability bound with error `ε`.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {α ρ r : ℝ}

/--
Bundled positive-prefix relaxed MIST bound: a relaxed degree `e`, a threshold `tau > 0`, and the
statement that every `[0,1]`-valued pair `f`, `g` on a positive-length product of a quantitative
MIST source, such that at every coordinate the smaller of the left and right degree-`e` block
influences is at most `tau`, satisfies the upper `r`-stability bound with error `ε`.

Naming the bundle keeps later theorem statements from carrying a large dependent quantifier
block.
-/
structure RelaxedMISTPositivePrefixBound
    (H : QuantitativeAllLowMISTBound α ρ r) (ε : ℝ) where
  e : ℕ
  tau : ℝ
  tau_pos : 0 < tau
  bound :
    ∀ {X Y : Type} [Fintype X] [Fintype Y] {m n : ℕ}
      (D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ)
      (f : NonemptyTensorPowerType X (n + 1) → ℝ)
      (g : NonemptyTensorPowerType Y (n + 1) → ℝ),
      PairFunctionsMemIccLeftRight f g →
      MistPaperBlockNoCommon D.PXY D.EX D.EY (n + 1) e f g tau →
        MistPaperPairAvgStabUpperCtx D (n + 1) r ε f g

namespace RelaxedMISTPositivePrefixBound

/-- Build the bundled positive-prefix theorem from an explicit scalar budget. -/
def ofScalarBudget
    (H : QuantitativeAllLowMISTBound α ρ r)
    {ε : ℝ}
    (hρr : ρ ≤ r) (hr0 : 0 < r) (hr1 : r < 1)
    (B : RelaxedMISTPositivePrefixScalarBudget H ε) :
    RelaxedMISTPositivePrefixBound H ε where
  e := B.e
  tau := B.tau
  tau_pos := B.tau_pos
  bound := by
    intro X Y _instX _instY m n D f g hfg hnoCommon
    exact
      pairAvg_le_stab_add_of_relaxedMIST_positivePrefix_chosen
        (H := H) (D := D) (n := n) (r := r)
        hρr hr0 hr1 B hfg hnoCommon

/--
Positive-prefix relaxed MIST theorem with the scalar parameters chosen existentially: for
`ρ ≤ r`, `0 < r < 1` and every target error `ε > 0`, a `RelaxedMISTPositivePrefixBound` exists.
-/
theorem exists_of_allLow
    (H : QuantitativeAllLowMISTBound α ρ r)
    {ε : ℝ} (hε : 0 < ε)
    (hρr : ρ ≤ r) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ _ : RelaxedMISTPositivePrefixBound H ε, True := by
  rcases RelaxedMISTPositivePrefixScalarBudget.exists_of_pos
      (H := H) hε hr0 hr1 with
    ⟨B, _hB⟩
  exact ⟨ofScalarBudget H hρr hr0 hr1 B, trivial⟩

end RelaxedMISTPositivePrefixBound

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
