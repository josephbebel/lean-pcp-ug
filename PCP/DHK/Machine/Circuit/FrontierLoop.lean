import PCP.DHK.Machine.Circuit.FrontierEnter

/-! Bounded execution of the Frontier circuit evaluator. -/

namespace PCP.DHK.Encoding

open PCP.HPS.QuadEq (readUnary readUnary_eq_some_iff unaryBits_length)

/-- A completed computation and a rejected computation are both fixed points. -/
def circuitAdvance (p width : ℕ) (pos : Option CircuitPosition) : Option CircuitPosition := do
  let ((enter, stack, env, value), bits) ← pos
  if enter then
    circuitEnterStep (p, width, stack, env, bits)
  else
    match stack with
    | [] => pos
    | frame :: rest => (circuitReturnStep p frame rest env value).map fun state => (state, bits)

def circuitPositionMeaning (p width : ℕ) (pos : Option CircuitPosition) :
    Option (ℕ × List Bool) :=
  pos.bind fun q => circuitReturnMeaning p width q.2 q.1

theorem circuitAdvance_sound (p width : ℕ) (hp : p ≠ 0) (pos : Option CircuitPosition) :
    circuitPositionMeaning p width (circuitAdvance p width pos) =
      circuitPositionMeaning p width pos := by
  rcases pos with _ | ⟨⟨enter, stack, env, value⟩, bits⟩
  · rfl
  · cases enter
    · cases stack with
      | nil => rfl
      | cons frame rest =>
        have hsound := circuitReturnStep_sound p width frame rest env value bits
        cases hr : circuitReturnStep p frame rest env value <;>
          simpa [circuitAdvance, circuitPositionMeaning, circuitReturnMeaning, hr] using hsound
    · simpa [circuitAdvance, circuitPositionMeaning, circuitReturnMeaning] using
        circuitEnterStep_sound p width stack env bits hp

/-- Pending left operands pay for two returns, and all other frames pay for one. -/
def circuitFrameWeight (frame : CircuitFrame) : ℕ :=
  if frame.1 = 1 ∨ frame.1 = 2 ∨ frame.1 = 6 then 2 else 1

def circuitWork (pos : CircuitPosition) : ℕ :=
  3 * pos.2.length + (pos.1.2.1.map circuitFrameWeight).sum

theorem circuitReturnStep_work_lt {p : ℕ} {frame : CircuitFrame} {stack : List CircuitFrame}
    {env : List ℕ} {value : ℕ} {state : CircuitReturn} (bits : List Bool)
    (h : circuitReturnStep p frame stack env value = some state) :
    circuitWork (state, bits) < circuitWork ((false, frame :: stack, env, value), bits) := by
  obtain ⟨tag, payload⟩ := frame
  rcases tag with _ | _ | _ | _ | _ | _ | _ | tag
  all_goals simp [circuitReturnStep] at h
  all_goals subst state
  all_goals simp [circuitWork, circuitFrameWeight]

theorem readUnary_tail_lt {bits tail : List Bool} {tag : ℕ}
    (h : readUnary bits = some (tag, tail)) : tail.length < bits.length := by
  rw [(readUnary_eq_some_iff _ _ _).mp h, List.length_append, unaryBits_length]
  omega

theorem evalCircuitVariable_tail_le {p value : ℕ} {env : List ℕ} {bits tail : List Bool}
    (h : evalCircuitVariable p env bits = some (value, tail)) : tail.length ≤ bits.length := by
  obtain ⟨⟨i, rest⟩, hi, hval⟩ := Option.bind_eq_some_iff.mp h
  by_cases hb : i < env.length
  · simp only [hb, ite_true, Option.some.injEq, Prod.mk.injEq] at hval
    exact hval.2 ▸ (readUnary_tail_lt hi).le
  · simp [hb] at hval

theorem evalCircuitConstant_tail_le {p width value : ℕ} {bits tail : List Bool}
    (h : evalCircuitConstant p width bits = some (value, tail)) : tail.length ≤ bits.length := by
  unfold evalCircuitConstant at h
  split at h
  · cases h
    simp
  · contradiction

theorem circuitEnterTagged_work_le {p width tag : ℕ} {stack : List CircuitFrame}
    {env : List ℕ} {bits : List Bool} {next : CircuitPosition}
    (h : circuitEnterTagged (p, width, stack, env, tag, bits) = some next) :
    circuitWork next ≤ circuitWork ((true, stack, env, 0), bits) + 2 := by
  rcases tag with _ | _ | _ | _ | _ | tag
  · obtain ⟨⟨value, tail⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have hle := evalCircuitVariable_tail_le hr
    simp only [circuitWork]
    omega
  · obtain ⟨⟨value, tail⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have hle := evalCircuitConstant_tail_le hr
    simp only [circuitWork]
    omega
  all_goals simp [circuitEnterTagged] at h
  all_goals subst next
  all_goals simp [circuitWork, circuitFrameWeight]
  all_goals omega

theorem circuitEnterStep_work_lt {p width : ℕ} {stack : List CircuitFrame} {env : List ℕ}
    {bits : List Bool} {next : CircuitPosition} (value : ℕ)
    (h : circuitEnterStep (p, width, stack, env, bits) = some next) :
    circuitWork next < circuitWork ((true, stack, env, value), bits) := by
  obtain ⟨⟨tag, rest⟩, hread, htag⟩ := Option.bind_eq_some_iff.mp h
  have hlt : rest.length < bits.length := readUnary_tail_lt hread
  have hle := circuitEnterTagged_work_le htag
  simp only [circuitWork] at hle ⊢
  omega

def circuitRun (p width : ℕ) : ℕ → Option CircuitPosition → Option CircuitPosition
  | 0, pos => pos
  | fuel + 1, pos => circuitRun p width fuel (circuitAdvance p width pos)

def circuitHaltedResult : Option CircuitPosition → Option (ℕ × List Bool)
  | some ((false, [], _, value), bits) => some (value, bits)
  | _ => none

theorem circuitRun_rejected (p width fuel : ℕ) :
    circuitRun p width fuel none = none := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => exact ih

theorem circuitRun_completed (p width fuel : ℕ) (env : List ℕ) (value : ℕ) (bits : List Bool) :
    circuitRun p width fuel (some ((false, [], env, value), bits)) =
      some ((false, [], env, value), bits) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => exact ih

theorem circuitRun_correct (p width : ℕ) (hp : p ≠ 0) (fuel : ℕ) (pos : CircuitPosition)
    (hwork : circuitWork pos ≤ fuel) :
    circuitHaltedResult (circuitRun p width fuel (some pos)) =
      circuitPositionMeaning p width (some pos) := by
  induction fuel generalizing pos with
  | zero =>
    obtain ⟨⟨enter, stack, env, value⟩, bits⟩ := pos
    have hb : bits = [] := List.length_eq_zero_iff.mp (by simp only [circuitWork] at hwork; omega)
    subst bits
    have hs : stack = [] := by
      cases stack with
      | nil => rfl
      | cons frame rest =>
        simp only [circuitWork, List.length_nil, Nat.mul_zero, List.map_cons, List.sum_cons,
          Nat.zero_add, nonpos_iff_eq_zero] at hwork
        unfold circuitFrameWeight at hwork
        split at hwork <;> omega
    subst stack
    cases enter <;> simp [circuitRun, circuitHaltedResult, circuitPositionMeaning,
      circuitReturnMeaning, evalCircuitContinuation, evalAlgCircuit, evalAlgCircuitAux,
      readUnary, hp, bind]
  | succ fuel ih =>
    obtain ⟨⟨enter, stack, env, value⟩, bits⟩ := pos
    cases enter
    · cases stack with
      | nil => simp [circuitRun_completed, circuitHaltedResult, circuitPositionMeaning,
          circuitReturnMeaning, evalCircuitContinuation]
      | cons frame rest =>
        have hsound := circuitAdvance_sound p width hp (some ((false, frame :: rest, env, value), bits))
        simp only [circuitRun, circuitAdvance, bind, Option.bind_some, Bool.false_eq_true,
          ite_false]
        cases hr : circuitReturnStep p frame rest env value with
        | none =>
          rw [← hsound]
          simp [circuitAdvance, hr, circuitRun_rejected, circuitHaltedResult, circuitPositionMeaning]
        | some state =>
          have hlt := circuitReturnStep_work_lt bits hr
          rw [← hsound]
          simpa [circuitAdvance, hr] using ih (state, bits) (by omega)
    · have hsound := circuitAdvance_sound p width hp (some ((true, stack, env, value), bits))
      simp only [circuitRun, circuitAdvance, bind, Option.bind_some, ite_true]
      cases he : circuitEnterStep (p, width, stack, env, bits) with
      | none =>
        rw [← hsound]
        simp [circuitAdvance, he, circuitRun_rejected, circuitHaltedResult, circuitPositionMeaning]
      | some next =>
        have hlt := circuitEnterStep_work_lt value he
        rw [← hsound]
        simpa [circuitAdvance, he] using ih next (by omega)

/-- Evaluate an input word with at most three transitions per input bit. -/
def frontierEvalCircuit (p width : ℕ) (env : List ℕ) (bits : List Bool) :
    Option (ℕ × List Bool) :=
  if p = 0 then none
  else circuitHaltedResult (circuitRun p width (3 * bits.length)
    (some ((true, [], env, 0), bits)))

theorem frontierEvalCircuit_eq (p width : ℕ) (env : List ℕ) (bits : List Bool) :
    frontierEvalCircuit p width env bits =
      evalAlgCircuit p width env.length (fun i => env[i.val]) bits := by
  by_cases hp : p = 0
  · simp [frontierEvalCircuit, evalAlgCircuit, hp]
  · rw [frontierEvalCircuit, ite_eq_right hp, circuitRun_correct p width hp]
    · unfold circuitPositionMeaning circuitReturnMeaning
      simp only [Option.bind_some, ite_true, evalCircuitContinuation]
      cases h : evalAlgCircuit p width env.length (fun i => env[i.val]) bits <;> rfl
    · simp [circuitWork]

end PCP.DHK.Encoding
