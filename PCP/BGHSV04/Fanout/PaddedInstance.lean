import PCP.BGHSV04.Fanout.BlockPadding

/-!
# One padded Circuit Value instance, parametrized by the pad count

The `m = 1` padded instance `inputPaddedTranslatedCircuit C hk` and the `m`-divisible
`blockPaddedTranslatedCircuit m C hk` of `PCP.BGHSV04.Fanout.BlockPadding` are the same
construction

`appendCircuit (normalizeCircuit (liftInputCircuit (translatedCircuit C) hk)) p`

at two different pad counts `p` (`routePadCount C hk` and `blockRoutePadCount m C hk`). This file
names that construction `padTranslatedCircuit C hk p`, records the two identifications as `rfl`,
and proves the facts the general-`m` construction uses about its padded circuit: one input node per
variable, route dimension at least `5`, evaluation on inputs, and preservation of satisfiability.

These hold for every pad count `p ≥ 17`, so the general-`m` construction can be stated once over
`padTranslatedCircuit` and instantiated at both pad counts. The `m`-divisible one is needed because
the route dimension of the `m = 1` instance is in general not divisible by `m`
(`not_dvd_uniformRouteDimension`).
-/

namespace PCP.BGHSV04.TwoIndex

open PCP

open PCP.BGHSV04

namespace StraightLineBridge

open CircuitNormalization
open CircuitPadding
open FanoutCircuit
open FanoutRoute

noncomputable section

/-- The translated, lifted, normalized Circuit Value instance padded by `p` constant nodes. -/
def padTranslatedCircuit {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) (p : ℕ) :
    Circuit (n + (C.numVars + 2) + p) n :=
  CircuitPadding.appendCircuit
    (CircuitNormalization.normalizeCircuit (liftInputCircuit (translatedCircuit C) hk)) p

theorem inputPaddedTranslatedCircuit_eq_pad {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) :
    inputPaddedTranslatedCircuit C hk = padTranslatedCircuit C hk (routePadCount C hk) := rfl

theorem blockPaddedTranslatedCircuit_eq_pad {n k : ℕ} (m : ℕ) (C : PCP.Circuit k) (hk : k ≤ n) :
    blockPaddedTranslatedCircuit m C hk =
      padTranslatedCircuit C hk (blockRoutePadCount m C hk) := rfl

theorem padTranslatedCircuit_oneInputNodePerVar
    {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) (p : ℕ) :
    OneInputNodePerVar (padTranslatedCircuit C hk p) := by
  simpa [padTranslatedCircuit] using
    (CircuitPadding.appendCircuit_oneInputNodePerVar
      (CircuitNormalization.normalizeCircuit (liftInputCircuit (translatedCircuit C) hk)) p
      (CircuitNormalization.normalizeCircuit_oneInputNodePerVar
        (liftInputCircuit (translatedCircuit C) hk)))

theorem padTranslatedCircuit_routeDimension_ge_five
    {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) {p : ℕ} (hp : 17 ≤ p) :
    5 ≤ RouteDimension (padTranslatedCircuit C hk p) := by
  simpa [padTranslatedCircuit] using
    (CircuitPadding.appendCircuit_routeDimension_ge_five
      (CircuitNormalization.normalizeCircuit (liftInputCircuit (translatedCircuit C) hk)) p hp)

theorem padTranslatedCircuit_routeDimension_pos
    {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) {p : ℕ} (hp : 17 ≤ p) :
    0 < RouteDimension (padTranslatedCircuit C hk p) := by
  simpa [padTranslatedCircuit] using
    (CircuitPadding.appendCircuit_routeDimension_pos
      (CircuitNormalization.normalizeCircuit (liftInputCircuit (translatedCircuit C) hk)) p hp)

theorem padTranslatedCircuit_eval_of_input
    {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) (p : ℕ) (σ : Fin n → Bool) :
    (padTranslatedCircuit C hk p).eval σ (padTranslatedCircuit C hk p).output =
      C.value (fun i => σ (Fin.castLE hk i)) C.output := by
  calc
    (padTranslatedCircuit C hk p).eval σ (padTranslatedCircuit C hk p).output =
        (CircuitNormalization.normalizeCircuit
          (liftInputCircuit (translatedCircuit C) hk)).eval σ
          (CircuitNormalization.normalizeCircuit
            (liftInputCircuit (translatedCircuit C) hk)).output := by
      simpa [padTranslatedCircuit] using
        (CircuitPadding.appendCircuit_preserves_function
          (CircuitNormalization.normalizeCircuit
            (liftInputCircuit (translatedCircuit C) hk)) p σ)
    _ = C.value (fun i => σ (Fin.castLE hk i)) C.output := by
      have h := inputPaddedTranslatedCircuit_eval_of_input C hk σ
      rw [inputPaddedTranslatedCircuit_eq_pad] at h
      calc
        _ = (padTranslatedCircuit C hk (routePadCount C hk)).eval σ
              (padTranslatedCircuit C hk (routePadCount C hk)).output := by
          simpa [padTranslatedCircuit] using
            (CircuitPadding.appendCircuit_preserves_function
              (CircuitNormalization.normalizeCircuit
                (liftInputCircuit (translatedCircuit C) hk)) (routePadCount C hk) σ).symm
        _ = _ := h

theorem padTranslatedCircuit_satisfiable_iff
    {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) (p : ℕ) :
    (padTranslatedCircuit C hk p).Satisfiable ↔ C.Satisfiable := by
  have hpad :
      (padTranslatedCircuit C hk p).Satisfiable ↔
        (CircuitNormalization.normalizeCircuit
          (liftInputCircuit (translatedCircuit C) hk)).Satisfiable :=
    CircuitPadding.appendCircuit_satisfiable_iff _ _
  have hnorm :
      (CircuitNormalization.normalizeCircuit
          (liftInputCircuit (translatedCircuit C) hk)).Satisfiable ↔
        (liftInputCircuit (translatedCircuit C) hk).Satisfiable := by
    constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, (CircuitNormalization.normalizeCircuit_preserves_function
        (liftInputCircuit (translatedCircuit C) hk) σ).symm ▸ hσ⟩
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, CircuitNormalization.normalizeCircuit_preserves_function
        (liftInputCircuit (translatedCircuit C) hk) σ ▸ hσ⟩
  exact hpad.trans (hnorm.trans
    ((liftInputCircuit_satisfiable_iff (translatedCircuit C) hk).trans
      (translatedCircuit_satisfiable_iff C)))

/-! ### Shorthands at a Circuit Value instance

The side condition `17 ≤ p` is a `Fact` instance, so that the pad count can be an implicit
parameter: for the two padded circuits it is supplied by `instFactRoutePadCount` and
`instFactBlockRoutePadCount`. -/

/-- The pad count `routePadCount C hk` of the `m = 1` instance is at least `17`. -/
instance instFactRoutePadCount {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) :
    Fact (17 ≤ routePadCount C hk) :=
  ⟨routePadCount_ge_seventeen C hk⟩

/-- The `m`-divisible pad count `blockRoutePadCount m C hk` is at least `17`. -/
instance instFactBlockRoutePadCount {n k : ℕ} (m : ℕ) (C : PCP.Circuit k) (hk : k ≤ n) :
    Fact (17 ≤ blockRoutePadCount m C hk) :=
  ⟨blockRoutePadCount_ge_seventeen m C hk⟩

/-- `padTranslatedCircuit` at a Circuit Value instance. -/
abbrev padTranslatedCircuitOf {n : ℕ} (X : CircuitValueInput n) (p : ℕ) :
    Circuit (n + (X.2.1.numVars + 2) + p) n :=
  padTranslatedCircuit X.2.1 X.1.2 p

theorem padTranslatedCircuitOf_oneInputNodePerVar {n : ℕ} (X : CircuitValueInput n) (p : ℕ) :
    OneInputNodePerVar (padTranslatedCircuitOf X p) :=
  padTranslatedCircuit_oneInputNodePerVar X.2.1 X.1.2 p

theorem padTranslatedCircuitOf_routeDimension_ge_five
    {n : ℕ} (X : CircuitValueInput n) (p : ℕ) [hp : Fact (17 ≤ p)] :
    5 ≤ RouteDimension (padTranslatedCircuitOf X p) :=
  padTranslatedCircuit_routeDimension_ge_five X.2.1 X.1.2 hp.out

theorem padTranslatedCircuitOf_routeDimension_pos
    {n : ℕ} (X : CircuitValueInput n) (p : ℕ) [hp : Fact (17 ≤ p)] :
    0 < RouteDimension (padTranslatedCircuitOf X p) :=
  padTranslatedCircuit_routeDimension_pos X.2.1 X.1.2 hp.out

theorem padTranslatedCircuitOf_layerPos
    {n : ℕ} (X : CircuitValueInput n) (p : ℕ) [hp : Fact (17 ≤ p)] :
    0 < 5 * RouteDimension (padTranslatedCircuitOf X p) :=
  Nat.mul_pos (by decide) (padTranslatedCircuit_routeDimension_pos X.2.1 X.1.2 hp.out)

end

end StraightLineBridge

end PCP.BGHSV04.TwoIndex
