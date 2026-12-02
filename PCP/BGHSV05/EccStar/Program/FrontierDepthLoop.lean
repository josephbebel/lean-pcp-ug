import PCP.BGHSV05.EccStar.Program.FrontierClockLoop
import PCP.BGHSV05.EccStar.Program.FrontierDepthStepSpec
import PCP.BGHSV05.EccStar.Program.FrontierSweep
import PCP.BGHSV05.EccStar.Program.FrontierSweepLoop

/-! Clocked native relaxation of the sparse circuit depth table. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman EccStarProgramMachine

def frontierDepthInitialize {σ : Type} (x : LiveSweepInput σ) : DepthRelaxInput σ :=
  (x.1.2 + 1, x.1.1, x.2.map depthSeed)

/-- Reuse the ordered liveness state, adding one bit for the source-sort tag and
initializing one zero depth per live address. -/
theorem computableInO_frontierDepthInitialize {σ : Type} (enc : σ ↪ List Bool) :
    ComputableInO frontierDepthInitialize (liveSweepEncoding enc) (depthRelaxEncoding enc)
      (fun x => (liveSweepEncoding enc x).length) (fun x => (liveSweepEncoding enc x).length) := by
  let H := liveSweepHeaderEncoding enc
  let L := encList encNat
  have hh := ComputableInO.fst H L
  have hw := hh.snd'
  have hs := hh.fst'
  have hinc := ComputableInDegree.natAdd.inO_one.comp_linear
    (hw.prod (ComputableInO.const (encMid := encNat) 1))
  have hseed := (computableInO_mapRecords_linear computableInO_depthSeed).comp_linear
    (ComputableInO.snd H L)
  have h := hinc.prod (hs.prod hseed)
  exact h.mono 4 (fun _ => by simp only [H, L, liveSweepEncoding]; omega)
    (fun _ => by simp only [H, L, liveSweepEncoding]; omega)

def frontierDepthRelaxLoop {σ : Type} (args : σ × ℕ → List ℕ) : DepthRelaxInput σ × ℕ → DepthRelaxInput σ :=
  clockedLoop (frontierDepthRelaxStep args)

/-- Compile the full loop using the same local argument machine at each round. -/
theorem computableInTimeAndSpace_frontierDepthRelaxLoop {σ : Type} {enc : σ ↪ List Bool}
    {args : σ × ℕ → List ℕ} (hf : ComputableInPolyTime args (encPair enc encNat) (encList encNat)) :
    ∃ g a b d e C : ℕ, ComputableInTimeAndSpace (frontierDepthRelaxLoop args)
      (clockedLoopEncoding (depthRelaxEncoding enc)) (depthRelaxEncoding enc)
      (fun p => C * clockedLoopBudget (depthRelaxEncoding enc) (frontierDepthRelaxStep args)
        (frontierDepthRelaxStepBudget enc args g a b d e) p)
      (fun p => C * clockedLoopBudget (depthRelaxEncoding enc) (frontierDepthRelaxStep args)
        (frontierDepthRelaxStepBudget enc args g a b d e) p) := by
  obtain ⟨g, a, b, d, e, h⟩ := computableInO_frontierDepthRelaxStep hf
  obtain ⟨C, hc⟩ := computableInTimeAndSpace_clockedLoop h
  exact ⟨g, a, b, d, e, C, hc⟩

theorem frontierDepthRelaxLoop_circuit {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (width k rounds : ℕ) (hclock : circuitDepth C ≤ k + 1) (hw : C.nNodes ≤ 2 ^ width) :
    let live := natSweepList C (k + 1)
    frontierDepthRelaxLoop (fun p : Unit × ℕ => natNodeArgs C p.2)
      ((width + 1, (), live.map fun v => (v, 0)), rounds) =
      (width + 1, (), live.map fun v => (v, natDepthRelax C rounds v)) :=
  frontierDepthRelax_iterate_circuit C width k rounds hclock hw

def frontierDepthAfterSweepInput {σ : Type} (args : σ × ℕ → List ℕ) (p : LiveSweepInput σ × ℕ) :
    DepthRelaxInput σ × ℕ := (frontierDepthInitialize (liveSweepLoop args p), p.2)

def frontierDepthAfterSweep {σ : Type} (args : σ × ℕ → List ℕ) (p : LiveSweepInput σ × ℕ) :
    DepthRelaxInput σ := frontierDepthRelaxLoop args (frontierDepthAfterSweepInput args p)

noncomputable def frontierDepthAfterSweepBudget {σ : Type} (enc : σ ↪ List Bool) (args : σ × ℕ → List ℕ)
    (sd se g a b d e : ℕ) (p : LiveSweepInput σ × ℕ) : ℕ :=
  (liveSweepLoopEncoding enc p).length + liveSweepLoopBudget enc args sd se p +
    clockedLoopBudget (depthRelaxEncoding enc) (frontierDepthRelaxStep args)
      (frontierDepthRelaxStepBudget enc args g a b d e) (frontierDepthAfterSweepInput args p)

/-- Run the backward sweep and depth relaxation consecutively on the same clock. -/
theorem computableInO_frontierDepthAfterSweep {σ : Type} {enc : σ ↪ List Bool}
    {args : σ × ℕ → List ℕ} (hf : ComputableInPolyTime args (encPair enc encNat) (encList encNat)) :
    ∃ sd se g a b d e : ℕ,
      ComputableInO (frontierDepthAfterSweep args) (liveSweepLoopEncoding enc) (depthRelaxEncoding enc)
        (frontierDepthAfterSweepBudget enc args sd se g a b d e)
        (frontierDepthAfterSweepBudget enc args sd se g a b d e) := by
  obtain ⟨sd, se, C, hs⟩ := computableInTimeAndSpace_liveSweepLoop hf
  obtain ⟨g, a, b, d, e, K, hd⟩ := computableInTimeAndSpace_frontierDepthRelaxLoop hf
  let S := liveSweepLoopBudget enc args sd se
  let D := clockedLoopBudget (depthRelaxEncoding enc) (frontierDepthRelaxStep args)
    (frontierDepthRelaxStepBudget enc args g a b d e)
  have hs' : ComputableInO (liveSweepLoop args) (liveSweepLoopEncoding enc) (liveSweepEncoding enc) S S :=
    ComputableInO.of_bounds hs C (fun x => Nat.mul_le_mul_left _ (Nat.le_succ (S x)))
      (fun x => Nat.mul_le_mul_left _ (Nat.le_succ (S x)))
      (fun x => (hs.length_le x).trans (Nat.mul_le_mul_left _ (Nat.le_succ (S x))))
  have hd' : ComputableInO (frontierDepthRelaxLoop args) (clockedLoopEncoding (depthRelaxEncoding enc))
      (depthRelaxEncoding enc) D D :=
    ComputableInO.of_bounds hd K (fun x => Nat.mul_le_mul_left _ (Nat.le_succ (D x)))
      (fun x => Nat.mul_le_mul_left _ (Nat.le_succ (D x)))
      (fun x => (hd.length_le x).trans (Nat.mul_le_mul_left _ (Nat.le_succ (D x))))
  have hi := (computableInO_frontierDepthInitialize enc).comp_linear hs'
  have hclock := ComputableInO.snd (liveSweepEncoding enc) liveSweepClockEncoding
  have h := hd'.comp' (hi.prod hclock)
  refine ⟨sd, se, g, a, b, d, e, h.mono 1 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    simp only [frontierDepthAfterSweepBudget, S, D, frontierDepthAfterSweepInput,
      liveSweepLoopEncoding, Function.comp_apply, Nat.one_mul]
    omega

theorem frontierDepthRelaxStep_context {σ τ : Type} (args : σ × ℕ → List ℕ) (args' : τ × ℕ → List ℕ)
    (s : σ) (t : τ) (width : ℕ) (table : List DepthReduceRecord)
    (h : ∀ a, args (s, a) = args' (t, a)) :
    (frontierDepthRelaxStep args (width, s, table)).2.2 =
      (frontierDepthRelaxStep args' (width, t, table)).2.2 := by
  change frontierDepthRound (width, table.map Prod.fst, depthRoundRequestStream args (s, table)) =
    frontierDepthRound (width, table.map Prod.fst, depthRoundRequestStream args' (t, table))
  simp only [depthRoundRequestStream, depthRoundRecords, h]

theorem frontierDepthRelaxLoop_context {σ τ : Type} (args : σ × ℕ → List ℕ) (args' : τ × ℕ → List ℕ)
    (s : σ) (t : τ) (width : ℕ) (table : List DepthReduceRecord) (clock : ℕ)
    (h : ∀ a, args (s, a) = args' (t, a)) :
    (frontierDepthRelaxLoop args ((width, s, table), clock)).2.2 =
      (frontierDepthRelaxLoop args' ((width, t, table), clock)).2.2 := by
  change (((frontierDepthRelaxStep args)^[clock]) (width, s, table)).2.2 =
    (((frontierDepthRelaxStep args')^[clock]) (width, t, table)).2.2
  induction clock generalizing table with
  | zero => rfl
  | succ clock ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    let next := (frontierDepthRelaxStep args (width, s, table)).2.2
    have he := frontierDepthRelaxStep_context args args' s t width table h
    change (((frontierDepthRelaxStep args)^[clock]) (width, s, next)).2.2 =
      (((frontierDepthRelaxStep args')^[clock]) (width, t,
        (frontierDepthRelaxStep args' (width, t, table)).2.2)).2.2
    rw [← he]
    exact ih next

open Codes.Spielman.VariableLength in
theorem frontierDepthAfterSweep_round_circuit (D : StrongRecursiveData) (scale width k rounds : ℕ)
    (hclock : circuitDepth (spielmanSystematicCircuit D scale) ≤ k + 1)
    (hw : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width) :
    let C := spielmanSystematicCircuit D scale
    let p := (((scale, width), natOutputList C), k + 1)
    frontierDepthRelaxLoop (eccSparseNodeArgs D)
      ((frontierDepthAfterSweepInput (eccSparseNodeArgs D) p).1, rounds) =
      (width + 1, scale, (natSweepList C (k + 1)).map (fun v => (v, natDepthRelax C rounds v))) := by
  intro C
  let seed : LiveSweepInput ℕ × ℕ := (((scale, width), natOutputList C), k + 1)
  have hs : liveSweepLoop (eccSparseNodeArgs D) seed = ((scale, width), natSweepList C (k + 1)) :=
    Prod.ext (eccLiveSweepState_header D scale width (k + 1))
      (eccLiveSweepState_addresses D scale width (k + 1) hw)
  have hwidth : C.nNodes ≤ 2 ^ width := by
    rw [length_encNat_eq_size] at hw
    exact (Nat.size_le.mp hw).le
  change frontierDepthRelaxLoop (eccSparseNodeArgs D) (frontierDepthInitialize
    (liveSweepLoop (eccSparseNodeArgs D) seed), rounds) = _
  rw [hs]
  have hheader (table : List DepthReduceRecord) (j : ℕ) :
      let q := frontierDepthRelaxLoop (eccSparseNodeArgs D) ((width + 1, scale, table), j)
      q.1 = width + 1 ∧ q.2.1 = scale := by
    induction j generalizing table with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      simp only [frontierDepthRelaxLoop, clockedLoop, Function.iterate_succ_apply]
      exact ih _
  let table := (natSweepList C (k + 1)).map depthSeed
  obtain ⟨hw', hs'⟩ := hheader table rounds
  refine Prod.ext hw' (Prod.ext hs' ?_)
  change (frontierDepthRelaxLoop (eccSparseNodeArgs D) ((width + 1, scale, table), rounds)).2.2 = _
  rw [frontierDepthRelaxLoop_context _ (fun p : Unit × ℕ => natNodeArgs C p.2) scale () _ _ _ (fun _ => rfl)]
  exact congrArg (fun p : DepthRelaxInput Unit => p.2.2)
    (frontierDepthRelaxLoop_circuit C width k rounds hclock hwidth)

open Codes.Spielman.VariableLength in
theorem frontierDepthAfterSweep_circuit (D : StrongRecursiveData) (scale width k : ℕ)
    (hclock : circuitDepth (spielmanSystematicCircuit D scale) ≤ k + 1)
    (hw : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width) :
    let C := spielmanSystematicCircuit D scale
    (frontierDepthAfterSweep (eccSparseNodeArgs D) (((scale, width), natOutputList C), k + 1)).2.2 =
      (natSweepList C (k + 1)).map (fun v => (v, natDepthRelax C (k + 1) v)) :=
  congrArg (fun p : DepthRelaxInput ℕ => p.2.2)
    (frontierDepthAfterSweep_round_circuit D scale width k (k + 1) hclock hw)

end PCP.BGHSV05
