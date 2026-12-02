import PCP.DHK.Machine.Circuit.FrontierSpace

/-! Polynomial-time certificate for the bounded algebraic-circuit evaluator. -/

namespace PCP.DHK.Encoding

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev encCircuitParameters : (ℕ × ℕ) ↪ List Bool := encPair encNat encNat
abbrev encCircuitState : Option CircuitPosition ↪ List Bool := encOption encCircuitPosition
abbrev encCircuitStepInput : ((ℕ × ℕ) × CircuitPosition) ↪ List Bool :=
  encPair encCircuitParameters encCircuitPosition

theorem circuitAdvance_enter_computableInPolyTime :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × CircuitPosition =>
      circuitEnterStep (x.1.1, x.1.2, x.2.1.2.1, x.2.1.2.2.1, x.2.2))
      encCircuitStepInput encCircuitState := by
  have hp := fst encCircuitParameters encCircuitPosition
  have hx := snd encCircuitParameters encCircuitPosition
  have hs := hx.fst'.snd'
  exact circuitEnterStep_computableInPolyTime.comp
    (hp.fst'.prod (hp.snd'.prod (hs.fst'.prod (hs.snd'.fst'.prod hx.snd'))))

def circuitPop (x : (ℕ × ℕ) × CircuitPosition) : Option CircuitPosition :=
  let s := x.2.1.2
  if s.1.isEmpty then some x.2
  else (circuitReturnStep x.1.1 (s.1.headD (0, 0)) s.1.tail s.2.1 s.2.2).map
    fun next => (next, x.2.2)

theorem circuitPop_computableInPolyTime :
    ComputableInPolyTime circuitPop encCircuitStepInput encCircuitState := by
  have hp := (fst encCircuitParameters encCircuitPosition).fst'
  have hx := snd encCircuitParameters encCircuitPosition
  have hs := hx.fst'.snd'.fst'
  have he := hx.fst'.snd'.snd'.fst'
  have hv := hx.fst'.snd'.snd'.snd'
  have hh := (headD (encA := encCircuitFrame) (0, 0)).comp hs
  have ht := (listTail encCircuitFrame).comp hs
  have htest := (listIsEmpty' encCircuitFrame).comp hs
  have hret := circuitReturnStep_computableInPolyTime.comp (hp.prod (hh.prod (ht.prod (he.prod hv))))
  have hbits : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × CircuitPosition) × CircuitReturn => (x.2, x.1.2.2))
      (encPair encCircuitStepInput encCircuitReturn) encCircuitPosition :=
    (snd encCircuitStepInput encCircuitReturn).prod
      (hx.snd'.comp (fst encCircuitStepInput encCircuitReturn))
  exact ite' htest ((optionSome encCircuitPosition).comp hx)
    (optionMapWithInput (f := fun x r => (r, x.2.2)) hret hbits)

theorem circuitAdvance_some_computableInPolyTime :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × CircuitPosition =>
      circuitAdvance x.1.1 x.1.2 (some x.2)) encCircuitStepInput encCircuitState := by
  have hmode := (snd encCircuitParameters encCircuitPosition).fst'.fst'
  apply (ite' hmode circuitAdvance_enter_computableInPolyTime circuitPop_computableInPolyTime).of_enc_eq
  rintro ⟨⟨p, width⟩, ⟨enter, stack, env, value⟩, bits⟩
  cases enter <;> cases stack <;> rfl

theorem circuitAdvance_computableInPolyTime :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × Option CircuitPosition =>
      circuitAdvance x.1.1 x.1.2 x.2) (encPair encCircuitParameters encCircuitState)
      encCircuitState := by
  let input := encPair encCircuitParameters encCircuitState
  have hstate := snd encCircuitParameters encCircuitState
  have hpos := optionGetDWithInput hstate (const ((false, [], [], 0), []))
  have hbody := circuitAdvance_some_computableInPolyTime.comp
    ((fst encCircuitParameters encCircuitState).prod hpos)
  apply (ite' (optionIsSome hstate) hbody (const none)).of_enc_eq
  rintro ⟨⟨p, width⟩, pos⟩
  cases pos <;> rfl

def circuitStart (x : ℕ × ℕ × List ℕ × List Bool) : Option CircuitPosition :=
  if x.1 = 0 then none else some ((true, [], x.2.2.1, 0), x.2.2.2)

theorem circuitStart_computableInPolyTime :
    ComputableInPolyTime circuitStart encCircuitPacketData encCircuitState := by
  have hp := fst encNat (encPair encNat encCircuitEnvironment)
  have hdata := (snd encNat (encPair encNat encCircuitEnvironment)).snd'
  have hr : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ × List Bool =>
      (true, [], x.2.2.1, 0)) encCircuitPacketData encCircuitReturn :=
    (const true).prod ((const []).prod (hdata.fst'.prod (const 0)))
  apply (ite' (decide_eq' hp (const 0)) (const none)
    ((optionSome encCircuitPosition).comp (hr.prod hdata.snd'))).of_enc_eq
  intro x
  simp [circuitStart, Function.comp_apply]

theorem circuitRun_eq_iterate (p width i : ℕ) (pos : Option CircuitPosition) :
    circuitRun p width i pos = (circuitAdvance p width)^[i] pos := by
  induction i generalizing pos with
  | zero => rfl
  | succ i ih => rw [circuitRun, ih, Function.iterate_succ_apply]

theorem circuitState_length_bound (x : ℕ × ℕ × List ℕ × List Bool)
    (i : ℕ) (hi : i ≤ 3 * x.2.2.2.length) :
    (encCircuitState (circuitRun x.1 x.2.1 i (circuitStart x))).length ≤
      1601 * ((encCircuitPacketData x).length + 1) ^ 2 := by
  obtain ⟨p, width, env, bits⟩ := x
  let n := (encCircuitPacketData (p, width, env, bits)).length
  change i ≤ 3 * bits.length at hi
  have hi' := circuitInitial_bounded (p, width, env, bits)
  change p < 2 ^ n ∧ CircuitPosition.Bounded n ((true, [], env, 0), bits) at hi'
  have hni : n + i + 1 ≤ 4 * (n + 1) := by
    have hlen : bits.length ≤ n := hi'.2.1
    omega
  by_cases hp : p = 0
  · simp [circuitStart, hp, circuitRun_rejected, encCircuitState]
  · have hs : circuitStart (p, width, env, bits) = some ((true, [], env, 0), bits) := by
      simp [circuitStart, hp]
    rw [hs]
    cases hr : circuitRun p width i (some ((true, [], env, 0), bits)) with
    | none => simp [encCircuitState]
    | some next =>
      have hn := (circuitRun_bounded (Nat.pos_of_ne_zero hp) hi'.1.le i _ _ hi'.2 hr).encoded_length
      simp only [encCircuitState, encOption_some, List.length_cons]
      have hsq := Nat.pow_le_pow_left hni 2
      change (encCircuitPosition next).length + 1 ≤ 1601 * (n + 1) ^ 2
      nlinarith

theorem circuitRunInput_computableInPolyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ × List Bool =>
      circuitRun x.1 x.2.1 (3 * x.2.2.2.length) (circuitStart x))
      encCircuitPacketData encCircuitState := by
  have hp := fst encNat (encPair encNat encCircuitEnvironment)
  have htail := snd encNat (encPair encNat encCircuitEnvironment)
  have hcount := unary_mul' (const 3) (length_bits.comp htail.snd'.snd')
  have h := iterateWith (step := fun (p : ℕ × ℕ) => circuitAdvance p.1 p.2)
    (hp.prod htail.fst') hcount circuitStart_computableInPolyTime
    circuitAdvance_computableInPolyTime
    (bound := fun x => 1601 * ((encCircuitPacketData x).length + 1) ^ 2)
    (PolyBounded.of_forall_le 1601 2 (fun _ => le_rfl))
    (fun x i hi => by rw [← circuitRun_eq_iterate]; exact circuitState_length_bound x i hi)
  exact h.of_enc_eq (fun x => congrArg encCircuitState (circuitRun_eq_iterate _ _ _ _))

abbrev encCircuitResult : Option (ℕ × List Bool) ↪ List Bool :=
  encOption (encPair encNat encBits)

theorem circuitHaltedResult_computableInPolyTime :
    ComputableInPolyTime circuitHaltedResult encCircuitState encCircuitResult := by
  have hx := optionGetDWithInput (id' (encIn := encCircuitState))
    (const ((false, [], [], 0), []))
  have hdone := bool_and' (optionIsSome (id' (encIn := encCircuitState)))
    (bool_and' (bool_not.comp hx.fst'.fst')
      ((listIsEmpty' encCircuitFrame).comp hx.fst'.snd'.fst'))
  have hresult := (optionSome (encPair encNat encBits)).comp
    (hx.fst'.snd'.snd'.snd'.prod hx.snd')
  apply (ite' hdone hresult (const none)).of_enc_eq
  intro state
  rcases state with _ | ⟨⟨mode, stack, env, value⟩, bits⟩
  · rfl
  · cases mode <;> cases stack <;> rfl

theorem frontierEvalCircuit_computableInPolyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ × List Bool =>
      frontierEvalCircuit x.1 x.2.1 x.2.2.1 x.2.2.2) encCircuitPacketData encCircuitResult := by
  apply (circuitHaltedResult_computableInPolyTime.comp circuitRunInput_computableInPolyTime).of_enc_eq
  intro x
  by_cases h : x.1 = 0 <;>
    simp [frontierEvalCircuit, circuitStart, circuitRun_rejected, circuitHaltedResult, h,
      Function.comp_apply]

def circuitResultIsZero (result : Option (ℕ × List Bool)) : Bool :=
  match result with
  | some (value, []) => decide (value = 0)
  | _ => false

theorem circuitResultIsZero_computableInPolyTime :
    ComputableInPolyTime circuitResultIsZero encCircuitResult encBool := by
  let pair := encPair encNat encBits
  have hval := optionGetDWithInput (id' (encIn := encCircuitResult)) (const (0, []))
  have hzero := decide_eq' hval.fst' (const 0)
  have hempty := decide_eq' hval.snd' (const [])
  apply (bool_and' (optionIsSome (id' (encIn := encCircuitResult)))
    (bool_and' hzero hempty)).of_enc_eq
  rintro (_ | ⟨v, w⟩)
  · rfl
  · cases w <;> simp [circuitResultIsZero]

def circuitDataIsZero (x : ℕ × ℕ × List ℕ × List Bool) : Bool :=
  circuitResultIsZero (frontierEvalCircuit x.1 x.2.1 x.2.2.1 x.2.2.2)

theorem frontierCircuitPacketPredicate_computableInPolyTime :
    ComputableInPolyTime frontierCircuitPacketPredicate encBits encBits := by
  have hbool : ComputableInPolyTime circuitDataIsZero encCircuitPacketData encBool :=
    circuitResultIsZero_computableInPolyTime.comp frontierEvalCircuit_computableInPolyTime
  have hbody : ComputableInPolyTime (fun x : List Bool × (ℕ × ℕ × List ℕ × List Bool) =>
      circuitDataIsZero x.2) (encPair encBits encCircuitPacketData) encBool :=
    hbool.comp (snd encBits encCircuitPacketData)
  have hcheck := decodeCircuitPacket_computableInPolyTime.optionElimWithInput
    (body := fun _ x => circuitDataIsZero x)
    (const false) hbody
  have hsingle : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    of_eq fun _ => rfl
  apply (hsingle.comp hcheck).of_enc_eq
  intro bits
  cases h : decodeCircuitPacket bits with
  | none => simp [frontierCircuitPacketPredicate, h, Function.comp_apply]
  | some values =>
    obtain ⟨p, width, env, body⟩ := values
    simp only [frontierCircuitPacketPredicate, h, Function.comp_apply, Option.elim_some, circuitDataIsZero,
      frontierEvalCircuit_eq]
    unfold evalAlgCircuitPredicate circuitResultIsZero
    cases evalAlgCircuit p width env.length (fun i => env[i.val]) body <;> rfl

end PCP.DHK.Encoding
