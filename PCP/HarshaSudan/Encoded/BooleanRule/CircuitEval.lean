import PCP.HarshaSudan.Encoded.BooleanRule.CircuitCode

/-! # Polynomial-time evaluation of serialized color arithmetic circuits

`colorEvalPackedProgram` evaluates a serialized `ColorWordCircuit 7` (`colorCircuitCode`) on seven
input words, as a single word program. It is a stack
machine: the work stack holds frames, each either an evaluation frame carrying a serialized
subtree or an arithmetic frame carrying only an addition or multiplication tag, and the value
stack holds computed words; both stacks are encoded with the pairing `wirePair`. The machine traverses
the tree in postorder and applies `polyAdd` and `frontierGraphModularMul` at the binary nodes.
On the code of a circuit it returns `evalColorWordCircuit` (`colorEvalPackedProgram_reflect`). -/

namespace PCP.HarshaSudan
section

open BinaryPolynomial UniqueGames.DKKMS

/-- The evaluation frame of a circuit: tag `[false, false]` and the serialized circuit. -/
def colorEvalFrame {n : ℕ} (c : ColorWordCircuit n) : List Bool :=
  wirePair [false, false] (colorCircuitCode c)

/-- The arithmetic frame that adds the top two values of the value stack. -/
def colorAddFrame : List Bool := wirePair [true, false] []

/-- The arithmetic frame that multiplies the top two values of the value stack. -/
def colorMulFrame : List Bool := wirePair [true, true] []

/-- Pushes a frame onto the work stack. -/
def colorEvalPush (frame work : List Bool) : List Bool := wirePair frame work

/-- One operation of the stack machine on `wirePair work stack`. An evaluation frame of a leaf pushes
its value (looked up with `lookup` for a variable); one of a binary node is replaced by the frames
of its two children and its arithmetic frame. An arithmetic frame pops the right and then the left
operand (the value stack has its most recent value at the head) and pushes the result, keeping the
operand order of `evalColorWordCircuit`. An empty work stack is a fixed point. -/
def colorEvalStep (lower : List Bool) (lookup : List Bool → List Bool)
    (state : List Bool) : List Bool :=
  let work := wirePairPrefix state
  let stack := wirePairSuffix state
  if work == [] then state else
    let frame := wirePairPrefix work
    let rest := wirePairSuffix work
    let tag := wirePairPrefix frame
    if tag == [false, false] then
      let code := wirePairSuffix frame
      let nodeTag := wirePairPrefix code
      if nodeTag == [] then
        wirePair rest (wirePair (lookup (wirePairSuffix code)) stack)
      else if nodeTag == [false] then
        wirePair rest (wirePair (wirePairSuffix code) stack)
      else if nodeTag == [true, false] then
        let children := wirePairSuffix code
        wirePair (colorEvalPush
          (wirePair [false, false] (wirePairPrefix children))
          (colorEvalPush
            (wirePair [false, false] (wirePairSuffix children))
            (colorEvalPush colorAddFrame rest))) stack
      else if nodeTag == [true, true] then
        let children := wirePairSuffix code
        wirePair (colorEvalPush
          (wirePair [false, false] (wirePairPrefix children))
          (colorEvalPush
            (wirePair [false, false] (wirePairSuffix children))
            (colorEvalPush colorMulFrame rest))) stack
      else wirePair rest stack
    else if tag == [true, false] then
      let right := wirePairPrefix stack
      let left := wirePairPrefix (wirePairSuffix stack)
      let tail := wirePairSuffix (wirePairSuffix stack)
      wirePair rest (wirePair
        (Cslib.AffineDisperser.Li.polyAdd left right) tail)
    else if tag == [true, true] then
      let right := wirePairPrefix stack
      let left := wirePairPrefix (wirePairSuffix stack)
      let tail := wirePairSuffix (wirePairSuffix stack)
      wirePair rest (wirePair (frontierGraphModularMul lower left right) tail)
    else wirePair rest stack

/-- The number of machine operations needed to evaluate a circuit: one per leaf and two per binary
node. -/
def colorEvalCost {n : ℕ} : ColorWordCircuit n → ℕ
  | .var _ => 1
  | .const _ => 1
  | .add a b => colorEvalCost a + colorEvalCost b + 2
  | .mul a b => colorEvalCost a + colorEvalCost b + 2

theorem colorEvalCost_le_twice_size {n : ℕ} (c : ColorWordCircuit n) :
    colorEvalCost c ≤ 2 * c.size := by
  induction c with
  | var _ => simp [colorEvalCost, ColorWordCircuit.size]
  | const _ => simp [colorEvalCost, ColorWordCircuit.size]
  | add a b iha ihb =>
      simp only [colorEvalCost, ColorWordCircuit.size]
      omega
  | mul a b iha ihb =>
      simp only [colorEvalCost, ColorWordCircuit.size]
      omega

theorem colorEvalStep_var (lower : List Bool) (lookup : List Bool → List Bool)
    (i : Fin 7) (work stack : List Bool) :
    colorEvalStep lower lookup
      (wirePair (colorEvalPush (colorEvalFrame (ColorWordCircuit.var i)) work) stack) =
      wirePair work (wirePair (lookup (Cslib.BitString.lowBits 7 i.val)) stack) := by
  simp [colorEvalStep, colorEvalPush, colorEvalFrame, colorCircuitCode]
  intro h
  have hlen := congrArg List.length h
  simp [wirePair_length] at hlen

theorem colorEvalStep_const (lower : List Bool) (lookup : List Bool → List Bool)
    (w work stack : List Bool) :
    colorEvalStep lower lookup
      (wirePair (colorEvalPush (colorEvalFrame (ColorWordCircuit.const w :
        ColorWordCircuit 7)) work) stack) =
      wirePair work (wirePair w stack) := by
  simp [colorEvalStep, colorEvalPush, colorEvalFrame, colorCircuitCode]
  intro h
  have hlen := congrArg List.length h
  simp [wirePair_length] at hlen

theorem colorEvalStep_add_begin (lower : List Bool) (lookup : List Bool → List Bool)
    (a b : ColorWordCircuit 7) (work stack : List Bool) :
    colorEvalStep lower lookup
      (wirePair (colorEvalPush (colorEvalFrame (.add a b)) work) stack) =
      wirePair (colorEvalPush (colorEvalFrame a)
        (colorEvalPush (colorEvalFrame b)
          (colorEvalPush colorAddFrame work))) stack := by
  simp [colorEvalStep, colorEvalPush, colorEvalFrame, colorCircuitCode]
  intro h
  have hlen := congrArg List.length h
  simp [wirePair_length] at hlen

theorem colorEvalStep_mul_begin (lower : List Bool) (lookup : List Bool → List Bool)
    (a b : ColorWordCircuit 7) (work stack : List Bool) :
    colorEvalStep lower lookup
      (wirePair (colorEvalPush (colorEvalFrame (.mul a b)) work) stack) =
      wirePair (colorEvalPush (colorEvalFrame a)
        (colorEvalPush (colorEvalFrame b)
          (colorEvalPush colorMulFrame work))) stack := by
  simp [colorEvalStep, colorEvalPush, colorEvalFrame, colorCircuitCode]
  intro h
  have hlen := congrArg List.length h
  simp [wirePair_length] at hlen

theorem colorEvalStep_add_finish (lower : List Bool) (lookup : List Bool → List Bool)
    (left right work stack : List Bool) :
    colorEvalStep lower lookup
      (wirePair (colorEvalPush colorAddFrame work)
        (wirePair right (wirePair left stack))) =
      wirePair work (wirePair
        (Cslib.AffineDisperser.Li.polyAdd left right) stack) := by
  simp [colorEvalStep, colorEvalPush, colorAddFrame]
  intro h
  have hlen := congrArg List.length h
  simp [wirePair_length] at hlen

theorem colorEvalStep_mul_finish (lower : List Bool) (lookup : List Bool → List Bool)
    (left right work stack : List Bool) :
    colorEvalStep lower lookup
      (wirePair (colorEvalPush colorMulFrame work)
        (wirePair right (wirePair left stack))) =
      wirePair work (wirePair (frontierGraphModularMul lower left right) stack) := by
  simp [colorEvalStep, colorEvalPush, colorMulFrame]
  intro h
  have hlen := congrArg List.length h
  simp [wirePair_length] at hlen

/-- For any remaining work stack and value stack, `colorEvalCost c` operations on the evaluation
frame of `c` leave the value of `c` on top of the value stack. -/
theorem colorEvalStep_iterate (lower : List Bool)
    (lookup : List Bool → List Bool) (values : Fin 7 → List Bool)
    (hlookup : ∀ i, lookup (Cslib.BitString.lowBits 7 i.val) = values i)
    (c : ColorWordCircuit 7) (work stack : List Bool) :
    (colorEvalStep lower lookup)^[colorEvalCost c]
      (wirePair (colorEvalPush (colorEvalFrame c) work) stack) =
      wirePair work (wirePair (evalColorWordCircuit lower values c) stack) := by
  induction c generalizing work stack with
  | var i =>
      simp only [colorEvalCost, Function.iterate_one, colorEvalStep_var,
        hlookup, evalColorWordCircuit]
  | const w =>
      simp only [colorEvalCost, Function.iterate_one, colorEvalStep_const,
        evalColorWordCircuit]
  | add a b iha ihb =>
      let step := colorEvalStep lower lookup
      have hcost : colorEvalCost (.add a b : ColorWordCircuit 7) =
          1 + (colorEvalCost b + (colorEvalCost a + 1)) := by
        simp only [colorEvalCost]
        omega
      rw [hcost, Function.iterate_add_apply, Function.iterate_one,
        Function.iterate_add_apply, Function.iterate_succ_apply]
      rw [colorEvalStep_add_begin, iha, ihb, colorEvalStep_add_finish]
      rfl
  | mul a b iha ihb =>
      have hcost : colorEvalCost (.mul a b : ColorWordCircuit 7) =
          1 + (colorEvalCost b + (colorEvalCost a + 1)) := by
        simp only [colorEvalCost]
        omega
      rw [hcost, Function.iterate_add_apply, Function.iterate_one,
        Function.iterate_add_apply, Function.iterate_succ_apply]
      rw [colorEvalStep_mul_begin, iha, ihb, colorEvalStep_mul_finish]
      rfl

theorem colorEvalStep_empty (lower : List Bool) (lookup : List Bool → List Bool)
    (stack : List Bool) :
    colorEvalStep lower lookup (wirePair [] stack) = wirePair [] stack := by
  simp [colorEvalStep]

theorem colorEvalStep_empty_iterate (lower : List Bool)
    (lookup : List Bool → List Bool) (stack : List Bool) (fuel : ℕ) :
    (colorEvalStep lower lookup)^[fuel] (wirePair [] stack) = wirePair [] stack := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
      rw [Function.iterate_succ_apply', ih, colorEvalStep_empty]

/-- Running the machine for twice the code length, from the evaluation frame of `c` and empty
stacks, returns the value of `c`: the code length bounds the circuit size, and surplus operations
leave the state with an empty work stack unchanged. -/
theorem colorEvalMachine_reflect (lower : List Bool)
    (lookup : List Bool → List Bool) (values : Fin 7 → List Bool)
    (hlookup : ∀ i, lookup (Cslib.BitString.lowBits 7 i.val) = values i)
    (c : ColorWordCircuit 7) :
    wirePairPrefix (wirePairSuffix
      ((colorEvalStep lower lookup)^[2 * (colorCircuitCode c).length]
        (wirePair (colorEvalPush (wirePair [false, false] (colorCircuitCode c)) []) []))) =
      evalColorWordCircuit lower values c := by
  have hbound : colorEvalCost c ≤ 2 * (colorCircuitCode c).length := by
    exact (colorEvalCost_le_twice_size c).trans
      (Nat.mul_le_mul_left 2 (colorCircuitCode_size_le_length c))
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hbound
  rw [hextra, show colorEvalCost c + extra = extra + colorEvalCost c by omega,
    Function.iterate_add_apply]
  have hmain := colorEvalStep_iterate lower lookup values hlookup c [] []
  have hmain' :
      (colorEvalStep lower lookup)^[colorEvalCost c]
        (wirePair (colorEvalPush (wirePair [false, false] (colorCircuitCode c)) []) []) =
        wirePair [] (wirePair (evalColorWordCircuit lower values c) []) := by
    simpa only [colorEvalPush, colorEvalFrame] using hmain
  rw [hmain', colorEvalStep_empty_iterate]
  simp only [wirePairSuffix_wirePair, wirePairPrefix_wirePair]

/-- Packs the seven input words, one per variable slot of the `AP'` rule, into one word. -/
def colorEvalValues (values : Fin 7 → List Bool) : List Bool :=
  wirePair (values 0) (wirePair (values 1) (wirePair (values 2)
    (wirePair (values 3) (wirePair (values 4) (wirePair (values 5)
      (wirePair (values 6) []))))))

/-- The `i`-th word of a packed tuple of seven input words. -/
def colorEvalValueAt (packed : List Bool) : Fin 7 → List Bool
  | ⟨0, _⟩ => wirePairPrefix packed
  | ⟨1, _⟩ => wirePairPrefix (wirePairSuffix packed)
  | ⟨2, _⟩ => wirePairPrefix (wirePairSuffix (wirePairSuffix packed))
  | ⟨3, _⟩ => wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix packed)))
  | ⟨4, _⟩ => wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix packed))))
  | ⟨5, _⟩ => wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix packed)))))
  | ⟨6, _⟩ => wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix
      (wirePairSuffix packed))))))

/-- Read the variable indexed by the three low bits. Short words and index seven return an empty
word. -/
def colorEvalLookup (packed code : List Bool) : List Bool :=
  let index := Cslib.BitString.lsbValue (code.take 3)
  if 3 ≤ code.length then
    if hi : index < 7 then colorEvalValueAt packed ⟨index, hi⟩ else []
  else []

theorem colorEvalValueAt_values (values : Fin 7 → List Bool) (i : Fin 7) :
    colorEvalValueAt (colorEvalValues values) i = values i := by
  fin_cases i <;> simp [colorEvalValueAt, colorEvalValues]

theorem colorEvalLookup_values (values : Fin 7 → List Bool) (i : Fin 7) :
    colorEvalLookup (colorEvalValues values) (Cslib.BitString.lowBits 7 i.val) = values i := by
  fin_cases i <;> simp (config := { decide := true })
    [colorEvalLookup, colorEvalValueAt_values] <;> rfl


/-- One machine operation with its context `wirePair lower values` carried in the state, so that the
machine is one fixed word program rather than a family indexed by the modulus and inputs. -/
def colorEvalPackedStep (state : List Bool) : List Bool :=
  let ctx := wirePairPrefix state
  let lower := wirePairPrefix ctx
  let values := wirePairSuffix ctx
  wirePair ctx (colorEvalStep lower (colorEvalLookup values) (wirePairSuffix state))

/-- The initial state for input `wirePair lower (wirePair values code)`: context `wirePair lower values`, work
stack holding the evaluation frame of `code`, empty value stack. -/
def colorEvalPackedInit (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let values := wirePairPrefix (wirePairSuffix z)
  let code := wirePairSuffix (wirePairSuffix z)
  wirePair (wirePair lower values)
    (wirePair (colorEvalPush (wirePair [false, false] code) []) [])

/-- The fuel ruler: a zero word of twice the code length. -/
def colorEvalPackedRuler (z : List Bool) : List Bool :=
  List.replicate (2 * (wirePairSuffix (wirePairSuffix z)).length) false

/-- The serialized circuit evaluator on `wirePair lower (wirePair values code)`: runs the machine for twice
the code length and returns the top of the value stack. It is total; on malformed input it still
returns some word, with state and fuel determined by the pairing and the code length. -/
def colorEvalPackedProgram (z : List Bool) : List Bool :=
  wirePairPrefix (wirePairSuffix (wirePairSuffix
    ((colorEvalPackedStep)^[(colorEvalPackedRuler z).length]
      (colorEvalPackedInit z))))

theorem colorEvalPackedStep_iterate (lower values : List Bool)
    (state : List Bool) (fuel : ℕ) :
    (colorEvalPackedStep)^[fuel] (wirePair (wirePair lower values) state) =
      wirePair (wirePair lower values)
        ((colorEvalStep lower (colorEvalLookup values))^[fuel] state) := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
      rw [Function.iterate_succ_apply]
      simp only [colorEvalPackedStep,
        wirePairPrefix_wirePair, wirePairSuffix_wirePair, ih]
      rw [Function.iterate_succ_apply]

theorem colorEvalPackedProgram_reflect (lower : List Bool)
    (values : Fin 7 → List Bool) (c : ColorWordCircuit 7) :
    colorEvalPackedProgram
      (wirePair lower (wirePair (colorEvalValues values) (colorCircuitCode c))) =
      evalColorWordCircuit lower values c := by
  simp only [colorEvalPackedProgram, colorEvalPackedRuler,
    colorEvalPackedInit,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, colorEvalPackedStep_iterate]
  exact colorEvalMachine_reflect lower (colorEvalLookup (colorEvalValues values))
    values (colorEvalLookup_values values) c

theorem colorEvalPackedProgram_eq_serialized (lower : List Bool)
    (values : Fin 7 → List Bool) (c : ColorWordCircuit 7) :
    colorEvalPackedProgram
      (wirePair lower (wirePair (colorEvalValues values) (colorCircuitCode c))) =
      evalColorCircuitCode lower values (colorCircuitCode c) := by
  rw [colorEvalPackedProgram_reflect, evalColorCircuitCode,
    parseColorCircuit_code c (colorCircuitCode c).length
      (colorCircuitCode_size_le_length c)]


attribute [local irreducible]
  BinaryPolynomial.frontierGraphModularMul
  colorEvalLookup


/-- For every word `z`, even one that is not a well-formed wirePair, `2 * |wirePairPrefix z| + |wirePairSuffix z|`
is at most `|z|`. -/
theorem pairParts_weighted_length_le (z : List Bool) :
    2 * (wirePairPrefix z).length + (wirePairSuffix z).length ≤ z.length := by
  have hfst : ∀ w : List Bool, 2 * (wirePairPrefix w).length ≤ w.length := by
    intro w
    induction w using wirePairPrefix.induct <;>
      simp [wirePairPrefix] <;> omega
  rcases hu : decodeWirePair? z with _ | ⟨a, b⟩
  · rw [wirePairSuffix, hu]
    simpa using hfst z
  · have hz : z = wirePair a b := eq_wirePair_of_decodeWirePair hu
    rw [hz, wirePairPrefix_wirePair, wirePairSuffix_wirePair, wirePair_length]
    omega

theorem colorEvalWirePrefix_length_le (z : List Bool) :
    (wirePairPrefix z).length ≤ z.length := by
  have h := pairParts_weighted_length_le z
  omega

theorem colorEvalWireSuffix_length_le (z : List Bool) :
    (wirePairSuffix z).length ≤ z.length := by
  have h := pairParts_weighted_length_le z
  omega

theorem colorEvalValueAt_length_le (packed : List Bool) (i : Fin 7) :
    (colorEvalValueAt packed i).length ≤ packed.length := by
  have h0 := colorEvalWirePrefix_length_le packed
  have h1 := colorEvalWireSuffix_length_le packed
  have h2 := colorEvalWireSuffix_length_le (wirePairSuffix packed)
  have h3 := colorEvalWireSuffix_length_le (wirePairSuffix (wirePairSuffix packed))
  have h4 := colorEvalWireSuffix_length_le
    (wirePairSuffix (wirePairSuffix (wirePairSuffix packed)))
  have h5 := colorEvalWireSuffix_length_le
    (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix packed))))
  have h6 := colorEvalWireSuffix_length_le
    (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix packed)))))
  have hf1 := colorEvalWirePrefix_length_le (wirePairSuffix packed)
  have hf2 := colorEvalWirePrefix_length_le
    (wirePairSuffix (wirePairSuffix packed))
  have hf3 := colorEvalWirePrefix_length_le
    (wirePairSuffix (wirePairSuffix (wirePairSuffix packed)))
  have hf4 := colorEvalWirePrefix_length_le
    (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix packed))))
  have hf5 := colorEvalWirePrefix_length_le
    (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix packed)))))
  have hf6 := colorEvalWirePrefix_length_le
    (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix packed))))))
  fin_cases i <;> simp only [colorEvalValueAt] <;> omega

theorem colorEvalLookup_length_le (packed code : List Bool) :
    (colorEvalLookup packed code).length ≤ packed.length := by
  unfold colorEvalLookup
  dsimp only
  split
  · split
    · exact colorEvalValueAt_length_le _ _
    · simp
  · simp

/-- One machine operation increases the state length by at most a fixed overhead plus one looked-up
input word or one modular result. The bound holds for malformed words too, so the complexity
argument needs no well-formedness assumption on the input. -/
theorem colorEvalStep_length_le (lower packed state : List Bool) :
    (colorEvalStep lower (colorEvalLookup packed) state).length ≤
      state.length + 100 + 2 * packed.length + 2 * lower.length := by
  let work := wirePairPrefix state
  let stack := wirePairSuffix state
  let frame := wirePairPrefix work
  let rest := wirePairSuffix work
  let tag := wirePairPrefix frame
  let code := wirePairSuffix frame
  let nodeTag := wirePairPrefix code
  let payload := wirePairSuffix code
  let childA := wirePairPrefix payload
  let childB := wirePairSuffix payload
  let right := wirePairPrefix stack
  let inner := wirePairSuffix stack
  let left := wirePairPrefix inner
  let tail := wirePairSuffix inner
  have hs := pairParts_weighted_length_le state
  have hw := pairParts_weighted_length_le work
  have hf := pairParts_weighted_length_le frame
  have hc := pairParts_weighted_length_le code
  have hp := pairParts_weighted_length_le payload
  have hv := pairParts_weighted_length_le stack
  have hi := pairParts_weighted_length_le inner
  have hlookup := colorEvalLookup_length_le packed payload
  have hadd := Cslib.AffineDisperser.Li.length_polyAdd_le left right
  have hmul := frontierGraphModularMul_length_le lower left right
  unfold colorEvalStep
  dsimp only
  split_ifs
  all_goals
    try simp only [colorEvalPush, colorAddFrame, colorMulFrame,
      wirePair_length, List.length_cons, List.length_nil]
    try dsimp only [work, stack, frame, rest, tag, code, nodeTag,
      payload, childA, childB, right, inner, left, tail] at *
    try simp only [wirePair_length, List.length_cons, List.length_nil]
    omega

theorem colorEvalStep_iterate_length_le
    (lower packed state : List Bool) (fuel : ℕ) :
    ((colorEvalStep lower (colorEvalLookup packed))^[fuel] state).length ≤
      state.length + fuel * (100 + 2 * packed.length + 2 * lower.length) := by
  induction fuel with
  | zero => simp
  | succ fuel ih =>
      rw [Function.iterate_succ_apply']
      have hs := colorEvalStep_length_le lower packed
        ((colorEvalStep lower (colorEvalLookup packed))^[fuel] state)
      rw [Nat.succ_mul fuel (100 + 2 * packed.length + 2 * lower.length)]
      omega

theorem colorEvalPackedStep_iterate_length_le
    (lower packed state : List Bool) (fuel : ℕ) :
    ((colorEvalPackedStep)^[fuel] (wirePair (wirePair lower packed) state)).length ≤
      (wirePair (wirePair lower packed) state).length +
        fuel * (100 + 2 * packed.length + 2 * lower.length) := by
  rw [colorEvalPackedStep_iterate]
  have hs := colorEvalStep_iterate_length_le lower packed state fuel
  simp only [wirePair_length]
  omega

/-- The width ruler `16·n² + 256·n + 64` (as a zero word, `n = |z|`) bounding every state of the
machine on input `z`. -/
def colorEvalPackedWidth (z : List Bool) : List Bool :=
  List.replicate (16 * z.length * z.length) false ++
    (List.replicate (256 * z.length) false ++ List.replicate 64 false)


theorem colorEvalPackedWidth_bounds (z : List Bool)
    (fuel : ℕ) (hfuel : fuel ≤ (colorEvalPackedRuler z).length) :
    ((colorEvalPackedStep)^[fuel] (colorEvalPackedInit z)).length ≤
      (colorEvalPackedWidth z).length := by
  let lower := wirePairPrefix z
  let packed := wirePairPrefix (wirePairSuffix z)
  let code := wirePairSuffix (wirePairSuffix z)
  have hlower : lower.length ≤ z.length :=
    colorEvalWirePrefix_length_le z
  have hpacked : packed.length ≤ z.length :=
    (colorEvalWirePrefix_length_le (wirePairSuffix z)).trans
      (colorEvalWireSuffix_length_le z)
  have hcode : code.length ≤ z.length :=
    (colorEvalWireSuffix_length_le (wirePairSuffix z)).trans
      (colorEvalWireSuffix_length_le z)
  have hinit : (colorEvalPackedInit z).length ≤ 10 * z.length + 36 := by
    change (wirePair (wirePair lower packed)
      (wirePair (colorEvalPush (wirePair [false, false] code) []) [])).length ≤ _
    simp only [colorEvalPush, wirePair_length, List.length_nil,
      List.length_cons]
    omega
  have hsteps := colorEvalPackedStep_iterate_length_le lower packed
    (wirePair (colorEvalPush (wirePair [false, false] code) []) []) fuel
  have hmain :
      ((colorEvalPackedStep)^[fuel] (colorEvalPackedInit z)).length ≤
        (colorEvalPackedInit z).length +
          fuel * (100 + 2 * packed.length + 2 * lower.length) := by
    change ((colorEvalPackedStep)^[fuel]
      (wirePair (wirePair lower packed)
        (wirePair (colorEvalPush (wirePair [false, false] code) []) []))).length ≤
      (wirePair (wirePair lower packed)
        (wirePair (colorEvalPush (wirePair [false, false] code) []) [])).length +
        fuel * (100 + 2 * packed.length + 2 * lower.length)
    exact hsteps
  have hn : fuel ≤ 2 * z.length := by
    simp only [colorEvalPackedRuler] at hfuel
    change fuel ≤ (List.replicate (2 * code.length) false).length at hfuel
    rw [List.length_replicate] at hfuel
    omega
  have hB : 100 + 2 * packed.length + 2 * lower.length ≤
      100 + 4 * z.length := by omega
  have hprod := Nat.mul_le_mul hn hB
  simp only [colorEvalPackedWidth, List.length_append,
    List.length_replicate]
  nlinarith


end
end PCP.HarshaSudan
