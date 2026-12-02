import PCP.BGHSV05.Machine.LayeredEval.FrontierFold
import PCP.BGHSV05.Machine.LayeredEval.FrontierParse
import PCP.BGHSV05.Machine.LayeredEval.FrontierClamp

/-! Evaluate a sequence of decoded layers with a single streaming input cursor. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

abbrev FrontierLayer := List (ℕ × ℕ × ℕ)
abbrev FrontierLayerState := ℕ × List Bool

def frontierLayerEncoding : FrontierLayer ↪ List Bool := encList emitGateDataEncoding
def frontierLayerStateEncoding : FrontierLayerState ↪ List Bool := encPair encUnary encBits

def frontierLayerNext (x : FrontierLayerState × FrontierLayer) : FrontierLayerState :=
  (x.1.1, frontierEvalGateFields (x.1.1, x.1.2, x.2))

theorem computableInO_frontierLayerNext :
    ∃ g dv dr a b c d e K : ℕ,
      ComputableInO frontierLayerNext (encPair frontierLayerStateEncoding frontierLayerEncoding)
        frontierLayerStateEncoding
        (fun x => 3 * ((encPair frontierLayerStateEncoding frontierLayerEncoding) x).length +
          frontierClampedGateFieldsBudget g dv dr a b c d e K (x.1.1, x.1.2, x.2))
        (fun x => 3 * ((encPair frontierLayerStateEncoding frontierLayerEncoding) x).length +
          frontierClampedGateFieldsBudget g dv dr a b c d e K (x.1.1, x.1.2, x.2)) := by
  have hstate := ComputableInDegree.fst frontierLayerStateEncoding frontierLayerEncoding
  have hfields := ComputableInDegree.snd frontierLayerStateEncoding frontierLayerEncoding
  have hw := (ComputableInDegree.fst encUnary encBits).comp hstate
  have hv := (ComputableInDegree.snd encUnary encBits).comp hstate
  have hpack := (hw.prod (hv.prod hfields)).inO_one
  obtain ⟨g, dv, dr, a, b, c, d, e, K, hstep⟩ := computableInO_frontierClampedGateFields
  have h := hw.inO_one.prod (hstep.comp' hpack)
  refine ⟨g, dv, dr, a, b, c, d, e, K, h.mono 1 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    simp only [Nat.one_mul, Function.comp_apply]
    omega

def frontierLayerLoop (x : FrontierLayerState × List FrontierLayer) : FrontierLayerState :=
  streamState x.1 frontierLayerNext x.2 x.2.length

theorem gateOfParserGateFields (g : LayerGate) :
    gateOfFields (parserGateFields g).1 (parserGateFields g).2.1 (parserGateFields g).2.2 = g := by
  cases g with
  | const b => cases b <;> rfl
  | copy _ | neg _ | conj _ _ | excl _ _ => rfl

theorem frontierLayerNext_eq (l : ℕ) (layer : List LayerGate) (rest : LayeredProgram)
    (values : List Bool) (h : evalPotential (layer :: rest, values) ≤ 3 * l) :
    frontierLayerNext ((bodyWidth l, values), layer.map parserGateFields) =
      (bodyWidth l, layer.map (LayerGate.eval values)) := by
  obtain ⟨hv, hs⟩ := layerRecordAddresses_fit h
  have hw : 3 ≤ bodyWidth l := by unfold bodyWidth; omega
  unfold frontierLayerNext
  dsimp only
  congr 1
  rw [frontierEvalGateFields_eq _ _ _ hw hv (by simpa using hs), List.map_map]
  apply List.map_congr_left
  intro g _
  change (gateOfFields (parserGateFields g).1 (parserGateFields g).2.1
    (parserGateFields g).2.2).eval values = g.eval values
  rw [gateOfParserGateFields]

theorem frontierLayerLoop_eq (l : ℕ) (program : LayeredProgram) (values : List Bool)
    (h : evalPotential (program, values) ≤ 3 * l) :
    frontierLayerLoop ((bodyWidth l, values), program.map (List.map parserGateFields)) =
      (bodyWidth l, program.eval values) := by
  induction program generalizing values with
  | nil => rfl
  | cons layer rest ih =>
    have hrest : evalPotential (rest, layer.map (LayerGate.eval values)) ≤ 3 * l := by
      have hstep := evalPotential_step layer rest values
      rw [layerStep_cons] at hstep
      exact (Nat.le_add_left _ _).trans (hstep.trans h)
    simp only [frontierLayerLoop, streamState, List.take_length, List.map_cons, List.foldl_cons,
      frontierLayerNext_eq l layer rest values h, LayeredProgram.eval] at ih ⊢
    exact ih _ hrest

theorem frontierLayerLoop_eq_onRequest (program : LayeredProgram) (values : List Bool) :
    let w := bodyWidth (encodeRequest program values).length
    frontierLayerLoop ((w, values), program.map (List.map parserGateFields)) =
      (w, program.eval values) :=
  frontierLayerLoop_eq _ program values (evalPotential_le_length program values)

def frontierLayerLoopEncoding : (FrontierLayerState × List FrontierLayer) ↪ List Bool :=
  encPair frontierLayerStateEncoding (encList frontierLayerEncoding)

noncomputable def frontierLayerRoundCharge (g dv dr a b c d e K : ℕ)
    (x : FrontierLayerState × List FrontierLayer) (j : ℕ) : ℕ :=
  let s := streamState x.1 frontierLayerNext x.2 j
  let row := x.2.getD j []
  let n := (encPair frontierLayerStateEncoding frontierLayerEncoding (s, row)).length
  2 * (3 * n + frontierClampedGateFieldsBudget g dv dr a b c d e K (s.1, s.2, row)) +
    (frontierLayerStateEncoding s).length +
    (frontierLayerStateEncoding (frontierLayerNext (s, row))).length +
    (frontierLayerEncoding row).length + 1

def frontierLayerLoopWidth (x : FrontierLayerState × List FrontierLayer) : ℕ :=
  (Finset.range (x.2.length + 1)).sup (fun j =>
    (frontierLayerStateEncoding (streamState x.1 frontierLayerNext x.2 j)).length) +
    listMax (fun row => (frontierLayerEncoding row).length) x.2

theorem frontierLayerRoundCharge_sum (g dv dr a b c d e K l : ℕ)
    (program : LayeredProgram) (values : List Bool)
    (h : evalPotential (program, values) ≤ 3 * l) :
    let cost := fun layer v => frontierLayerRoundCharge g dv dr a b c d e K
      ((bodyWidth l, v), [layer.map parserGateFields]) 0
    (∑ j ∈ Finset.range program.length, frontierLayerRoundCharge g dv dr a b c d e K
      ((bodyWidth l, values), program.map (List.map parserGateFields)) j) =
      layerRunCost cost program values := by
  dsimp only
  induction program generalizing values with
  | nil => simp [layerRunCost]
  | cons layer rest ih =>
    have hstep := evalPotential_step layer rest values
    rw [layerStep_cons] at hstep
    have hrest : evalPotential (rest, layer.map (LayerGate.eval values)) ≤ 3 * l :=
      (Nat.le_add_left _ _).trans (hstep.trans h)
    have hnext := frontierLayerNext_eq l layer rest values h
    simp only [List.length_cons, Finset.sum_range_succ', layerRunCost]
    rw [Nat.add_comm]
    congr 1
    rw [← ih _ hrest]
    apply Finset.sum_congr rfl
    intro j _
    unfold frontierLayerRoundCharge
    simp only [List.map_cons, List.getD_cons_succ, streamState, List.take_succ_cons,
      List.foldl_cons, hnext]

theorem frontierLayerRoundCharge_sum_le (g dv dr a b c d e K l factor : ℕ)
    (program : LayeredProgram) (values : List Bool)
    (h : evalPotential (program, values) ≤ 3 * l)
    (hcost : ∀ layer v, frontierLayerRoundCharge g dv dr a b c d e K
      ((bodyWidth l, v), [layer.map parserGateFields]) 0 ≤ factor * layerCharge layer v) :
    (∑ j ∈ Finset.range program.length, frontierLayerRoundCharge g dv dr a b c d e K
      ((bodyWidth l, values), program.map (List.map parserGateFields)) j) +
      factor * (program.eval values).length ≤ factor * (3 * l) := by
  rw [frontierLayerRoundCharge_sum g dv dr a b c d e K l program values h]
  exact (layerRunCost_add_output_le _ factor hcost program values).trans
    (Nat.mul_le_mul_left _ h)

noncomputable def frontierLayerLoopBudget (g dv dr a b c d e K : ℕ)
    (x : FrontierLayerState × List FrontierLayer) : ℕ :=
  (frontierLayerLoopEncoding x).length +
    (∑ j ∈ Finset.range x.2.length, frontierLayerRoundCharge g dv dr a b c d e K x j) +
    frontierLayerLoopWidth x + 1

/-- Execute decoded layers without copying the rest of the program on every round.
The bounds sum the actual per-layer charges along the computation. -/
theorem computableInTimeAndSpace_frontierLayerLoop :
    ∃ g dv dr a b c d e K scale : ℕ,
      ComputableInTimeAndSpace frontierLayerLoop frontierLayerLoopEncoding
        frontierLayerStateEncoding
        (fun x => scale * frontierLayerLoopBudget g dv dr a b c d e K x)
        (fun x => scale * frontierLayerLoopBudget g dv dr a b c d e K x) := by
  obtain ⟨g, dv, dr, a, b, c, d, e, K, h⟩ := computableInO_frontierLayerNext
  obtain ⟨scale, hloop⟩ := computableInTimeAndSpace_foldLayerStream h
    (frontierLayerRoundCharge g dv dr a b c d e K) frontierLayerLoopWidth
    (fun x j hj => by
      unfold frontierLayerRoundCharge
      rw [List.getD_eq_getElem _ _ hj]
      dsimp only
      omega)
    (fun x j hj => (Finset.le_sup
      (f := fun i => (frontierLayerStateEncoding (streamState x.1 frontierLayerNext x.2 i)).length)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (Nat.le_add_right _ _))
    (fun x _ hj => (le_listMax (f := fun row => (frontierLayerEncoding row).length)
      (List.getElem_mem hj)).trans (Nat.le_add_left _ _))
  exact ⟨g, dv, dr, a, b, c, d, e, K, scale, hloop⟩

end PCP.BGHSV05
