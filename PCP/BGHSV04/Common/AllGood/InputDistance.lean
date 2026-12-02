import PCP.BGHSV04.Common.UniformCarrier
import PCP.BGHSV04.Fanout.PaddedInstance

/-!
# Input distance for padded circuit-value inputs

The padded Circuit Value language constrains only the first `k` (meaningful) input coordinates.
This file shows that overwriting those coordinates of `y` by the corresponding bits of `y'` does
not move `y` further than `y'` (`relativeDistance_padBinaryInput_le`), and uses it to show that an
input far from the circuit-value language cannot be close to a satisfying assignment of the padded
circuit, nor to the input read off from any legal table of the padded circuit
(`no_close_legal_input_table_of_isFar`).
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.MRLowDegree
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

variable {padCount : ℕ} [Fact (17 ≤ padCount)]

/-- Replacing the first `k` coordinates of `y` by those of `y'` gives a word at relative distance
at most `relativeDistance y y'` from `y`. -/
theorem relativeDistance_padBinaryInput_le
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (y y' : Fin n → Fin 2) :
    relativeDistance y
        (padBinaryInput y
          (fun i : Fin k => decide (y' (Fin.castLE hk i) = 1))) ≤
      relativeDistance y y' := by
  have hcard :
      (Finset.univ.filter (fun j : Fin n =>
        y j ≠ padBinaryInput y
          (fun i : Fin k => decide (y' (Fin.castLE hk i) = 1)) j)).card ≤
      (Finset.univ.filter (fun j : Fin n => y j ≠ y' j)).card := by
    apply Finset.card_le_card
    intro j hj
    have hj' : y j ≠ padBinaryInput y
        (fun i : Fin k => decide (y' (Fin.castLE hk i) = 1)) j := by
      exact (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hjk : (j : ℕ) < k
    · have hbin : (if y' j = 1 then (1 : Fin 2) else 0) = y' j := by
        have hval : (y' j).val = 0 ∨ (y' j).val = 1 := by
          omega
        rcases hval with h0 | h1
        · have hz : y' j = 0 := Fin.ext h0
          simp [hz]
        · have hz : y' j = 1 := Fin.ext h1
          simp [hz]
      have hpad :
          padBinaryInput y
              (fun i : Fin k => decide (y' (Fin.castLE hk i) = 1)) j = y' j := by
        simp only [padBinaryInput, dite_eq_left hjk]
        simp [hbin]
      intro hEq
      apply hj'
      rw [hEq, hpad]
    · simp [padBinaryInput, hjk] at hj'
  unfold relativeDistance
  simp only [Fintype.card_fin]
  apply (div_le_div_iff_of_pos_right (by exact_mod_cast hn)).mpr
  exact_mod_cast hcard

omit [Fact (17 ≤ padCount)] in
/-- If `(X, W)` is `δ`-far from the circuit-value language, then `W` is not `δ`-close to any
assignment `σ` that makes the padded translated circuit output `true`. -/
theorem not_isFarFrom_circuitValue_of_padded_eval_close
    {n : ℕ} (hn : 0 < n) (X : CircuitValueInput n) (W : ImplicitInput n 1) (δ : ℝ)
    (σ : Fin n → Bool)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W δ)
    (heval :
      (padTranslatedCircuitOf X padCount).eval σ
        (padTranslatedCircuitOf X padCount).output = true)
    (hclose :
      relativeDistance W (fun i : Fin n => if σ i then 1 else 0) < δ) :
    False := by
  let inp : Fin X.1.1 → Bool := fun i =>
    decide ((if σ (Fin.castLE X.1.2 i) then (1 : Fin 2) else 0) = 1)
  have hval : X.2.1.value inp X.2.1.output = true := by
    have heq := padTranslatedCircuit_eval_of_input X.2.1 X.1.2 padCount σ
    have hval' :
        X.2.1.value (fun i => σ (Fin.castLE X.1.2 i)) X.2.1.output = true := by
      rw [← heq]
      exact heval
    simpa [inp] using hval'
  have hsat : X.2.1.satByInput inp := hval
  have hfar' :=
    (isFarFrom_circuitValueLanguage_iff hn X W δ).mp hfar inp hsat
  have hpad := relativeDistance_padBinaryInput_le hn X.1.2 W
    (fun i : Fin n => if σ i then 1 else 0)
  have hpad' :
      relativeDistance W (padBinaryInput W inp) ≤
        relativeDistance W (fun i : Fin n => if σ i then 1 else 0) := by
    simpa [inp] using hpad
  linarith

/-- For an input `(X, W)` that is `δ`-far from the circuit-value language there is a gate table
(the canonical one) such that, for every assignment table legal for it, the input bits read off
from layer `0` at the variable nodes are not `δ`-close to `W`. -/
theorem no_close_legal_input_table_of_isFar
    {n : ℕ} (hn : 0 < n) (X : CircuitValueInput n) (W : ImplicitInput n 1) (δ : ℝ)
    (hfar : IsFarFromLanguage (circuitValueLanguage n) X W δ) :
    ∃ gateTable : Fin (5 * RouteDimension
        (padTranslatedCircuitOf X padCount)) →
        (Fin (1 * RouteDimension
          (padTranslatedCircuitOf X padCount)) → ZMod 2) →
          PaddedGateOf (padTranslatedCircuitOf X padCount),
      ∀ assignmentTable : Fin (5 * RouteDimension
          (padTranslatedCircuitOf X padCount)) →
          (Fin (1 * RouteDimension
            (padTranslatedCircuitOf X padCount)) → ZMod 2) →
            (Fin 4 → ZMod 2),
        structuredCktSatLegal (m := 1)
          (h := RouteDimension (padTranslatedCircuitOf X padCount))
          (l := 5 * RouteDimension (padTranslatedCircuitOf X padCount))
          (by decide)
          (padTranslatedCircuitOf_routeDimension_pos X padCount)
          (Nat.mul_pos (by decide)
            (padTranslatedCircuitOf_routeDimension_pos X padCount))
          (paddedFourGateRule (F := ZMod 2))
          gateTable assignmentTable →
        ¬ relativeDistance W
          (fun i : Fin n =>
            if zmodTwoToBool
                (assignmentTable ⟨0, by
                  have hDpos := padTranslatedCircuitOf_routeDimension_pos X padCount
                  omega⟩
                  (fullWordToBlock (padTranslatedCircuitOf X padCount)
                    (boolWordToZMod2
                      (powerNodeWordEquiv (padTranslatedCircuitOf X padCount)
                        (Sum.inl (expandedEquiv (padTranslatedCircuitOf X padCount)
                          (Sum.inl (OneInputNodePerVar.varNode
                            (padTranslatedCircuitOf_oneInputNodePerVar X padCount) i))))))) 2)
            then 1 else 0) < δ := by
  let D := padTranslatedCircuitOf X padCount
  have hNF : OneInputNodePerVar D :=
    padTranslatedCircuitOf_oneInputNodePerVar X padCount
  have hN : 5 ≤ RouteDimension D :=
    padTranslatedCircuitOf_routeDimension_ge_five X padCount
  let gateTable := canonicalFullGateTable D hN
  refine ⟨gateTable, ?_⟩
  intro assignmentTable hlegal hclose
  rcases canonicalFullGateTable_reverse_witness (C := D) hNF hN assignmentTable hlegal with
    ⟨σ, heval, hread⟩
  apply not_isFarFrom_circuitValue_of_padded_eval_close hn X W δ σ hfar
    heval
  simpa [D, hread] using hclose

end
end
end PCP.BGHSV04
