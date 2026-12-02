import PCP.BGHSV04.Basic
import PCP.BGHSV04.Fanout.LabelPadding
import PCP.BGHSV04.Circuit.StraightLine
import PCP.BGHSV04.Fanout.StructuredFull

/-!
# From Circuit Value instances to padded Structured-CktSAT instances

A Circuit Value instance of size `n` has `k ≤ n` meaningful input wires, but its oracle has length
`n`. This file builds the circuit on which the Structured-CktSAT reduction (Proposition 6.5 of the
paper) is run: the straight-line circuit is translated into the two-index model
(`translatedCircuit`), its inputs are relabeled into `Fin n` (`liftInputCircuit`), canonical-input
normalization gives one input node for every coordinate (`OneInputNodePerVar`), and unreachable
constant nodes are appended so that the expanded-node count is exactly
`2 ^ uniformRouteDimension n`. The route dimension of the result is therefore the same for every
instance of size `n` (`inputPaddedTranslatedCircuit_routeDimension_eq`).

## Main results

* `inputPaddedTranslatedCircuit_satisfiable_iff`: the padded circuit is satisfiable iff the
  original circuit is.
* `exists_inputPadded_fullStructuredCktSat_iff`: there is a gate table on the `5 · h` layers of
  the wrapped de Bruijn graph (`h` the route dimension, `m = 1`) such that the circuit is
  satisfiable iff some assignment table is legal for `paddedFourGateRule`.
* `exists_inputPadded_fullStructuredCktSat_iff_circuitValue`: the same, stated for membership in
  the Circuit Value language.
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

/-- The **uniform route dimension** of the Main Construct at input size `n`.

Every circuit of a Circuit Value instance of size `n` is padded so that its expanded-node count is
exactly `2 ^ uniformRouteDimension n`, hence its route dimension is exactly this number. This makes
the layer count `5 · h`, the algebraic random carrier, the query count and, for the bundled §8.2
verifier, the bundle alphabet `bundledProofAlphabet F (5 · h) 1` the same for every circuit of a
given size. -/
def uniformRouteDimension (n : ℕ) : ℕ := Nat.clog 2 (5 * (3 * n + 19))

/-- The number of unreachable constant nodes appended to the normalized translated circuit.

It is chosen so that the padded circuit has exactly `2 ^ uniformRouteDimension n` expanded nodes;
the `max 17` guard keeps the unconditional `5 ≤ RouteDimension` bound available for circuits that
are already larger than the target (which cannot happen for a `CircuitValueInput n`, see
`inputPaddedTranslatedCircuit_routeDimension_eq`). -/
def routePadCount {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) : ℕ :=
  max 17
    (2 ^ uniformRouteDimension n -
      Fintype.card (ExpandedNode
        (CircuitNormalization.normalizeCircuit (liftInputCircuit (translatedCircuit C) hk))))

theorem routePadCount_def {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) :
    routePadCount C hk =
      max 17
        (2 ^ uniformRouteDimension n -
          Fintype.card (ExpandedNode
            (CircuitNormalization.normalizeCircuit
              (liftInputCircuit (translatedCircuit C) hk)))) := rfl

-- `routePadCount` is a `Fintype.card` computation over the expanded-node type. If it were
-- reducible, every `whnf` on the padded circuit's node count would unfold that cardinality, which
-- makes elaboration very slow. Downstream lemmas use only `routePadCount_def` and
-- `routePadCount_ge_seventeen`.
attribute [irreducible] routePadCount

theorem routePadCount_ge_seventeen {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) :
    17 ≤ routePadCount C hk := by
  rw [routePadCount_def]
  exact le_max_left _ _

/-- The padded circuit of a straight-line circuit `C` with `k ≤ n` inputs: `C` translated into the
two-index model, with input labels lifted to `Fin n`, normalized to one input node per variable,
and extended by `routePadCount C hk` unreachable constant nodes. -/
def inputPaddedTranslatedCircuit {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) :
    Circuit (n + (C.numVars + 2) + routePadCount C hk) n :=
  CircuitPadding.appendCircuit
    (CircuitNormalization.normalizeCircuit
      (liftInputCircuit (translatedCircuit C) hk)) (routePadCount C hk)

theorem inputPaddedTranslatedCircuit_oneInputNodePerVar
    {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) :
    OneInputNodePerVar (inputPaddedTranslatedCircuit C hk) := by
  simpa [inputPaddedTranslatedCircuit] using
    (CircuitPadding.appendCircuit_oneInputNodePerVar
      (CircuitNormalization.normalizeCircuit
        (liftInputCircuit (translatedCircuit C) hk)) (routePadCount C hk)
      (CircuitNormalization.normalizeCircuit_oneInputNodePerVar
        (liftInputCircuit (translatedCircuit C) hk)))

theorem inputPaddedTranslatedCircuit_routeDimension_ge_five
    {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) :
    5 ≤ RouteDimension (inputPaddedTranslatedCircuit C hk) := by
  simpa [inputPaddedTranslatedCircuit] using
    (CircuitPadding.appendCircuit_routeDimension_ge_five
      (CircuitNormalization.normalizeCircuit
        (liftInputCircuit (translatedCircuit C) hk)) (routePadCount C hk)
      (routePadCount_ge_seventeen C hk))

theorem inputPaddedTranslatedCircuit_routeDimension_pos
    {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) :
    0 < RouteDimension (inputPaddedTranslatedCircuit C hk) := by
  simpa [inputPaddedTranslatedCircuit] using
    (CircuitPadding.appendCircuit_routeDimension_pos
      (CircuitNormalization.normalizeCircuit
        (liftInputCircuit (translatedCircuit C) hk)) (routePadCount C hk)
      (routePadCount_ge_seventeen C hk))

/-- Before padding, the normalized translated circuit of a Circuit Value instance of size `n` has
at most `5 · (3n + 2)` expanded nodes. -/
theorem normalized_expandedNode_card_le
    {n : ℕ} (X : CircuitValueInput n) :
    Fintype.card (ExpandedNode
        (CircuitNormalization.normalizeCircuit
          (liftInputCircuit (translatedCircuit X.2.1) X.1.2))) ≤ 5 * (3 * n + 2) := by
  have hbound := CircuitPadding.expandedNode_card_le_five_mul_nodes
    (CircuitNormalization.normalizeCircuit
      (liftInputCircuit (translatedCircuit X.2.1) X.1.2))
  have harg : n + (X.2.1.numVars + 2) ≤ 3 * n + 2 := by
    have hk : X.1.1 ≤ n := X.1.2
    rw [X.2.2]
    omega
  exact hbound.trans (Nat.mul_le_mul_left 5 harg)

/-- **The uniform route dimension is attained exactly.**

The padding appends only unreachable constant nodes, each of which contributes exactly one
expanded node and no fanout copy, so the padded expanded-node count is exactly the prescribed
power of two. -/
theorem inputPaddedTranslatedCircuit_routeDimension_eq
    {n : ℕ} (X : CircuitValueInput n) :
    RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2) = uniformRouteDimension n := by
  set base := CircuitNormalization.normalizeCircuit
    (liftInputCircuit (translatedCircuit X.2.1) X.1.2) with hbase
  have hle : Fintype.card (ExpandedNode base) ≤ 5 * (3 * n + 2) :=
    normalized_expandedNode_card_le X
  have htarget : 5 * (3 * n + 19) ≤ 2 ^ uniformRouteDimension n :=
    Nat.le_pow_clog (by norm_num) _
  have hpad : routePadCount X.2.1 X.1.2 =
      2 ^ uniformRouteDimension n - Fintype.card (ExpandedNode base) := by
    rw [routePadCount_def, ← hbase]
    exact max_eq_right (by omega)
  have hsum : Fintype.card (ExpandedNode base) + routePadCount X.2.1 X.1.2 =
      2 ^ uniformRouteDimension n := by
    rw [hpad]
    omega
  exact CircuitPadding.appendCircuit_routeDimension_eq_of_card base
    (routePadCount X.2.1 X.1.2) hsum

theorem inputPaddedTranslatedCircuit_routeDimension_le
    {n : ℕ} (X : CircuitValueInput n) :
    RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤
      Nat.clog 2 (5 * (3 * n + 19)) :=
  le_of_eq (inputPaddedTranslatedCircuit_routeDimension_eq X)

/-- An enumeration of the `72` elements of the padded gate alphabet `PaddedGate`. The argument
`_n` is not used. -/
noncomputable def paddedGateEquiv (_n : ℕ) : Fin 72 ≃ PaddedGate :=
  Fintype.equivOfCardEq (by decide)

theorem paddedGate_card_eq
    {nNodes nVars : ℕ} (C : Circuit nNodes nVars) :
    Fintype.card (PaddedGateOf C) =
      72 := by
  change Fintype.card PaddedGate = 72
  decide

theorem inputPaddedTranslatedCircuit_gate_card_le
    {n : ℕ} (X : CircuitValueInput n) :
    Fintype.card (PaddedGateOf (inputPaddedTranslatedCircuit X.2.1 X.1.2)) ≤
      10 * (3 * n + 19) + 5 := by
  rw [paddedGate_card_eq]
  omega

/-- The padded circuit is satisfiable iff the original straight-line circuit is. -/
theorem inputPaddedTranslatedCircuit_satisfiable_iff
    {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) :
    (inputPaddedTranslatedCircuit C hk).Satisfiable ↔ C.Satisfiable := by
  have hpad :
      (inputPaddedTranslatedCircuit C hk).Satisfiable ↔
        (CircuitNormalization.normalizeCircuit
          (liftInputCircuit (translatedCircuit C) hk)).Satisfiable := by
    exact CircuitPadding.appendCircuit_satisfiable_iff _ _
  have hnorm :
      (CircuitNormalization.normalizeCircuit
          (liftInputCircuit (translatedCircuit C) hk)).Satisfiable ↔
        (liftInputCircuit (translatedCircuit C) hk).Satisfiable := by
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      exact (CircuitNormalization.normalizeCircuit_preserves_function
        (liftInputCircuit (translatedCircuit C) hk) σ).symm ▸ hσ
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      exact CircuitNormalization.normalizeCircuit_preserves_function
        (liftInputCircuit (translatedCircuit C) hk) σ ▸ hσ
  exact hpad.trans (hnorm.trans
    ((liftInputCircuit_satisfiable_iff (translatedCircuit C) hk).trans
      (translatedCircuit_satisfiable_iff C)))

/-- The padded circuit evaluated at `σ : Fin n → Bool` computes the value of the original circuit
at the first `k` coordinates of `σ`. -/
theorem inputPaddedTranslatedCircuit_eval_of_input
    {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) (σ : Fin n → Bool) :
    (inputPaddedTranslatedCircuit C hk).eval
        σ
        (inputPaddedTranslatedCircuit C hk).output =
      C.value (fun i => σ (Fin.castLE hk i)) C.output := by
  calc
    (inputPaddedTranslatedCircuit C hk).eval σ
        (inputPaddedTranslatedCircuit C hk).output =
        (CircuitNormalization.normalizeCircuit
          (liftInputCircuit (translatedCircuit C) hk)).eval σ
          (CircuitNormalization.normalizeCircuit
            (liftInputCircuit (translatedCircuit C) hk)).output := by
      simpa [inputPaddedTranslatedCircuit] using
        (CircuitPadding.appendCircuit_preserves_function
          (CircuitNormalization.normalizeCircuit
            (liftInputCircuit (translatedCircuit C) hk)) (routePadCount C hk) σ)
    _ = (liftInputCircuit (translatedCircuit C) hk).eval σ
          (liftInputCircuit (translatedCircuit C) hk).output := by
      exact CircuitNormalization.normalizeCircuit_preserves_function
        (liftInputCircuit (translatedCircuit C) hk) σ
    _ = (translatedCircuit C).eval
          (fun i => σ (Fin.castLE hk i)) (translatedCircuit C).output := by
      exact liftInputCircuit_eval (translatedCircuit C) hk σ
        (translatedCircuit C).output
    _ = C.value (fun i => σ (Fin.castLE hk i)) C.output :=
      translated_eval_output C (fun i => σ (Fin.castLE hk i))

set_option maxHeartbeats 1200000 in
/-- Proposition 6.5 of the paper for the padded circuit: there is a gate table on the
`5 · h` layers of the wrapped de Bruijn graph of dimension `h = RouteDimension` (with `m = 1`)
such that `C` is satisfiable iff some assignment table makes every vertex legal for the local rule
`paddedFourGateRule`. -/
theorem exists_inputPadded_fullStructuredCktSat_iff
    {n k : ℕ} (C : PCP.Circuit k) (hk : k ≤ n) :
    ∃ gateTable : Fin (5 * RouteDimension (inputPaddedTranslatedCircuit C hk)) →
        (Fin (1 * RouteDimension (inputPaddedTranslatedCircuit C hk)) → ZMod 2) →
          PaddedGateOf (inputPaddedTranslatedCircuit C hk),
      C.Satisfiable ↔
        ∃ assignmentTable : Fin (5 * RouteDimension (inputPaddedTranslatedCircuit C hk)) →
            (Fin (1 * RouteDimension (inputPaddedTranslatedCircuit C hk)) → ZMod 2) →
              (Fin 4 → ZMod 2),
          structuredCktSatLegal (m := 1)
            (h := RouteDimension (inputPaddedTranslatedCircuit C hk))
            (l := 5 * RouteDimension (inputPaddedTranslatedCircuit C hk))
            (by decide)
            (CircuitPadding.appendCircuit_routeDimension_pos
              (CircuitNormalization.normalizeCircuit
                (liftInputCircuit (translatedCircuit C) hk)) (routePadCount C hk)
              (routePadCount_ge_seventeen C hk))
            (Nat.mul_pos (by decide)
              (CircuitPadding.appendCircuit_routeDimension_pos
                (CircuitNormalization.normalizeCircuit
                  (liftInputCircuit (translatedCircuit C) hk)) (routePadCount C hk)
                (routePadCount_ge_seventeen C hk)))
            (paddedFourGateRule (F := ZMod 2))
            gateTable assignmentTable := by
  let D : Circuit (n + (C.numVars + 2) + routePadCount C hk) n :=
    inputPaddedTranslatedCircuit C hk
  rcases FanoutCircuit.exists_padded_normalized_fullStructuredCktSat_iff
      (C := liftInputCircuit (translatedCircuit C) hk) (routePadCount C hk)
      (routePadCount_ge_seventeen C hk) with
    ⟨gateTable, htable⟩
  refine ⟨gateTable, ?_⟩
  have hsourceLift :
      (liftInputCircuit (translatedCircuit C) hk).Satisfiable ↔ C.Satisfiable := by
    exact (liftInputCircuit_satisfiable_iff (translatedCircuit C) hk).trans
      (translatedCircuit_satisfiable_iff C)
  convert hsourceLift.symm.trans htable using 1
  rfl

/-- `exists_inputPadded_fullStructuredCktSat_iff` for a Circuit Value instance `X`: some input
`y` puts `(X, y)` in the Circuit Value language iff the Structured-CktSAT instance has a legal
assignment table. -/
theorem exists_inputPadded_fullStructuredCktSat_iff_circuitValue
    {n : ℕ} (X : CircuitValueInput n) :
    ∃ gateTable : Fin (5 * RouteDimension
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
        (Fin (1 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) →
          PaddedGateOf (inputPaddedTranslatedCircuit X.2.1 X.1.2),
      (∃ y : ImplicitInput n 1, circuitValueLanguage n X y) ↔
        ∃ assignmentTable : Fin (5 * RouteDimension
            (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
            (Fin (1 * RouteDimension
              (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) →
              (Fin 4 → ZMod 2),
          structuredCktSatLegal (m := 1)
            (h := RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))
            (l := 5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))
            (by decide)
            (CircuitPadding.appendCircuit_routeDimension_pos
              (CircuitNormalization.normalizeCircuit
                (liftInputCircuit (translatedCircuit X.2.1) X.1.2))
              (routePadCount X.2.1 X.1.2) (routePadCount_ge_seventeen X.2.1 X.1.2))
            (Nat.mul_pos (by decide)
              (CircuitPadding.appendCircuit_routeDimension_pos
                (CircuitNormalization.normalizeCircuit
                  (liftInputCircuit (translatedCircuit X.2.1) X.1.2))
                (routePadCount X.2.1 X.1.2) (routePadCount_ge_seventeen X.2.1 X.1.2)))
            (paddedFourGateRule (F := ZMod 2))
            gateTable assignmentTable := by
  rcases exists_inputPadded_fullStructuredCktSat_iff X.2.1 X.1.2 with
    ⟨gateTable, htable⟩
  refine ⟨gateTable, ?_⟩
  exact (circuitValueLanguage_exists_iff_satisfiable X.1.2 X.2.1 X.2.2).trans htable

end

end StraightLineBridge

end PCP.BGHSV04.TwoIndex
