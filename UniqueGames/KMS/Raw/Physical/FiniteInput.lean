import UniqueGames.KMS.Raw.Physical.Finite

/-!
# KMS: reading the source wire from the input tape

This file wraps the finite runtime of `UniqueGames.KMS.Raw.Physical.Finite` in a Turing machine,
`rawFinitePhysicalSourceRelationTableOutputInputMachine`, that reads the source from its input
tape instead of taking it as a parameter. The input is `rawSourceThinInputWord bits`: `n` in unary,
`m` in unary, the length `m * (n + 1)` in unary, and then the `m * (n + 1)` source bits. The
machine checks the three unary fields against the fixed `n` and `m` with countdown states
(halting with `none` on a mismatch), stores the source bits in its finite control, and then runs
the finite runtime on them without moving the head.

The main result, `rawFinitePhysicalSourceRelationTableOutputInputMachine_run_encodedInput`, states
that after `(rawSourceThinInputWord bits).length + 1` steps on this input the machine is in the
runtime phase, at the initial runtime state for `bits`.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding
open KMS.ExecutableCandidateEnumeration

noncomputable section

/-- States of the input machine: countdowns `dimensionN`, `dimensionM` and `sourceLength` over the
three unary fields; `sourceBits` with the next write position and the bits read so far; `runtime`,
running the finite runtime on the stored source; and `halted`. -/
inductive RawFinitePhysicalSourceRelationTableOutputInputState (n m ell k : ℕ) where
  | dimensionN : Fin (n + 1) → RawFinitePhysicalSourceRelationTableOutputInputState n m ell k
  | dimensionM : Fin (m + 1) → RawFinitePhysicalSourceRelationTableOutputInputState n m ell k
  | sourceLength : Fin (m * (n + 1) + 1) → RawFinitePhysicalSourceRelationTableOutputInputState n m ell k
  | sourceBits : Fin (m * (n + 1) + 1) → SourceBitString n m → RawFinitePhysicalSourceRelationTableOutputInputState n m ell k
  | runtime : (source : SourceBitString n m) →
      RawFinitePhysicalSourceRelationTableOutputState n m ell k source →
      RawFinitePhysicalSourceRelationTableOutputInputState n m ell k
  | halted : RawCanonicalSourceRelationTableOutputResult m ell k → RawFinitePhysicalSourceRelationTableOutputInputState n m ell k
  deriving DecidableEq, Fintype

/-- The all-`false` source wire, the initial content of the bit accumulator. -/
def rawFinitePhysicalSourceRelationTableOutputInputZeroSource {n m : ℕ} : SourceBitString n m := fun _ => false

/-- The countdown state for the unary field `n`, starting at `n`. -/
def rawFinitePhysicalSourceRelationTableOutputInputDimensionNInitial {n m ell k : ℕ} : RawFinitePhysicalSourceRelationTableOutputInputState n m ell k :=
  .dimensionN ⟨n, by omega⟩

/-- The countdown state for the unary field `m`, starting at `m`. -/
def rawFinitePhysicalSourceRelationTableOutputInputDimensionMInitial {n m ell k : ℕ} : RawFinitePhysicalSourceRelationTableOutputInputState n m ell k :=
  .dimensionM ⟨m, by omega⟩

/-- The countdown state for the unary length field, starting at `m * (n + 1)`. -/
def rawFinitePhysicalSourceRelationTableOutputInputSourceLengthInitial {n m ell k : ℕ} : RawFinitePhysicalSourceRelationTableOutputInputState n m ell k :=
  .sourceLength ⟨m * (n + 1), by omega⟩

/-- The initial state of the input machine: the countdown for the field `n`. -/
def rawFinitePhysicalSourceRelationTableOutputInputInitial {n m ell k : ℕ} : RawFinitePhysicalSourceRelationTableOutputInputState n m ell k :=
  rawFinitePhysicalSourceRelationTableOutputInputDimensionNInitial

/-- The transition on the scanned cell. A countdown state with a positive count reads a `true`
and decrements; at count `0` it reads the terminating `false` and moves to the next field. Any
other cell halts with `none`. In `sourceBits`, the next `m * (n + 1)` cells are stored; then a
`false` cell starts the finite runtime on the stored source. In `runtime`, the cell is ignored and
one runtime step is taken. -/
def rawFinitePhysicalSourceRelationTableOutputInputNext {n m ell k : ℕ} (hell : 1 ≤ ell) :
    RawFinitePhysicalSourceRelationTableOutputInputState n m ell k → Bool → RawFinitePhysicalSourceRelationTableOutputInputState n m ell k
  | .dimensionN cursor, cell =>
      if h : 0 < cursor.val then
        if cell then
          .dimensionN ⟨cursor.val - 1, by omega⟩
        else
          .halted none
      else if cell = false then
        rawFinitePhysicalSourceRelationTableOutputInputDimensionMInitial
      else
        .halted none
  | .dimensionM cursor, cell =>
      if h : 0 < cursor.val then
        if cell then
          .dimensionM ⟨cursor.val - 1, by omega⟩
        else
          .halted none
      else if cell = false then
        rawFinitePhysicalSourceRelationTableOutputInputSourceLengthInitial
      else
        .halted none
  | .sourceLength cursor, cell =>
      if h : 0 < cursor.val then
        if cell then
          .sourceLength ⟨cursor.val - 1, by omega⟩
        else
          .halted none
      else if cell = false then
        .sourceBits 0 rawFinitePhysicalSourceRelationTableOutputInputZeroSource
      else
        .halted none
  | .sourceBits cursor source, cell =>
      if h : cursor.val < m * (n + 1) then
        let source' := Function.update source ⟨cursor.val, h⟩ cell
        .sourceBits ⟨cursor.val + 1, by omega⟩ source'
      else if cell = false then
        .runtime source (rawFinitePhysicalSourceRelationTableOutputInitial hell source)
      else
        .halted none
  | .runtime source state, _cell =>
      .runtime source (rawFinitePhysicalSourceRelationTableOutputStep source state)
  | .halted result, _cell => .halted result

/-- The head moves right while the input is read, and stays during the runtime and after
halting. -/
def rawFinitePhysicalSourceRelationTableOutputInputMove {n m ell k : ℕ} : RawFinitePhysicalSourceRelationTableOutputInputState n m ell k → TMDir
  | .dimensionN _ => .right
  | .dimensionM _ => .right
  | .sourceLength _ => .right
  | .sourceBits _ _ => .right
  | .runtime _ _ => .stay
  | .halted _ => .stay

/-- The input machine as a `TuringMachine Bool`; it writes back the scanned cell unchanged. -/
def rawFinitePhysicalSourceRelationTableOutputInputMachine {n m ell k : ℕ} (hell : 1 ≤ ell) :
    TuringMachine Bool (RawFinitePhysicalSourceRelationTableOutputInputState n m ell k) :=
  { δ := fun state cell =>
      (rawFinitePhysicalSourceRelationTableOutputInputNext hell state cell, cell, rawFinitePhysicalSourceRelationTableOutputInputMove state) }

theorem rawFinitePhysicalSourceRelationTableOutputInputMachine_run_dimensionN
    {n m ell k : ℕ} (hell : 1 ≤ ell) (remaining : ℕ)
    (hremaining : remaining ≤ n) (pre tail : List Bool) :
    TapeConfig.run (rawFinitePhysicalSourceRelationTableOutputInputMachine (n := n) (m := m) (ell := ell) (k := k) hell) (remaining + 1)
        { tape := universalLoadTape (pre ++ universalUnaryNat remaining ++ tail)
          head := pre.length
          state := .dimensionN ⟨remaining, Nat.lt_succ_of_le hremaining⟩ } =
      { tape := universalLoadTape (pre ++ universalUnaryNat remaining ++ tail)
        head := pre.length + (remaining + 1)
        state := rawFinitePhysicalSourceRelationTableOutputInputDimensionMInitial (n := n) (m := m) (ell := ell) (k := k) } := by
  induction remaining generalizing pre with
  | zero =>
      have hcell :
          universalLoadTape (pre ++ universalUnaryNat 0 ++ tail) pre.length = false := by
        simp only [universalUnaryNat, List.replicate_zero, List.nil_append, List.append_assoc]
        change (pre ++ ([false] ++ tail)).getD (pre.length + 0) false = false
        rw [list_getD_append_right]
        simp
      have hcell' :
          universalLoadTape (pre ++ (universalUnaryNat 0 ++ tail)) pre.length = false := by
        simpa [List.append_assoc] using hcell
      simp [TapeConfig.run, TapeConfig.step, rawFinitePhysicalSourceRelationTableOutputInputMachine, rawFinitePhysicalSourceRelationTableOutputInputNext,
        rawFinitePhysicalSourceRelationTableOutputInputMove, TapeConfig.move, hcell']
  | succ remaining ih =>
      have hunary : universalUnaryNat (remaining + 1) = true :: universalUnaryNat remaining := by
        simp [universalUnaryNat, List.replicate_succ]
      rw [hunary]
      rw [TapeConfig.run_succ]
      have hcell :
          universalLoadTape (pre ++ (true :: universalUnaryNat remaining) ++ tail)
              pre.length = true := by
        rw [show pre ++ (true :: universalUnaryNat remaining) ++ tail =
            pre ++ (true :: (universalUnaryNat remaining ++ tail)) by
          simp [List.append_assoc]]
        change (pre ++ (true :: (universalUnaryNat remaining ++ tail))).getD
          (pre.length + 0) false = true
        rw [list_getD_append_right]
        simp
      have hstep :
          TapeConfig.step
              (rawFinitePhysicalSourceRelationTableOutputInputMachine (n := n) (m := m) (ell := ell) (k := k) hell)
              { tape := universalLoadTape (pre ++ (true :: universalUnaryNat remaining) ++ tail)
                head := pre.length
                state := .dimensionN ⟨remaining + 1, Nat.lt_succ_of_le hremaining⟩ } =
            { tape := universalLoadTape (pre ++ (true :: universalUnaryNat remaining) ++ tail)
              head := pre.length + 1
              state := .dimensionN ⟨remaining, Nat.lt_succ_of_le (by omega)⟩ } := by
        have hcell' :
            universalLoadTape (pre ++ (true :: (universalUnaryNat remaining ++ tail)))
                pre.length = true := by
          simpa [List.append_assoc] using hcell
        have hpos : 0 < remaining + 1 := by omega
        simp only [TapeConfig.step, rawFinitePhysicalSourceRelationTableOutputInputMachine, rawFinitePhysicalSourceRelationTableOutputInputNext,
          rawFinitePhysicalSourceRelationTableOutputInputMove, TapeConfig.move]
        simp [hpos, hcell']
      rw [hstep]
      simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (ih (hremaining := by omega) (pre := pre ++ [true]))

theorem rawFinitePhysicalSourceRelationTableOutputInputMachine_run_dimensionM
    {n m ell k : ℕ} (hell : 1 ≤ ell) (remaining : ℕ)
    (hremaining : remaining ≤ m) (pre tail : List Bool) :
    TapeConfig.run (rawFinitePhysicalSourceRelationTableOutputInputMachine (n := n) (m := m) (ell := ell) (k := k) hell)
        (remaining + 1)
        { tape := universalLoadTape (pre ++ universalUnaryNat remaining ++ tail)
          head := pre.length
          state := .dimensionM ⟨remaining, Nat.lt_succ_of_le hremaining⟩ } =
      { tape := universalLoadTape (pre ++ universalUnaryNat remaining ++ tail)
        head := pre.length + (remaining + 1)
        state := rawFinitePhysicalSourceRelationTableOutputInputSourceLengthInitial (n := n) (m := m) (ell := ell) (k := k) } := by
  induction remaining generalizing pre with
  | zero =>
      have hcell :
          universalLoadTape (pre ++ universalUnaryNat 0 ++ tail) pre.length = false := by
        simp only [universalUnaryNat, List.replicate_zero, List.nil_append, List.append_assoc]
        change (pre ++ ([false] ++ tail)).getD (pre.length + 0) false = false
        rw [list_getD_append_right]
        simp
      have hcell' :
          universalLoadTape (pre ++ (universalUnaryNat 0 ++ tail)) pre.length = false := by
        simpa [List.append_assoc] using hcell
      simp [TapeConfig.run, TapeConfig.step, rawFinitePhysicalSourceRelationTableOutputInputMachine, rawFinitePhysicalSourceRelationTableOutputInputNext,
        rawFinitePhysicalSourceRelationTableOutputInputMove, TapeConfig.move, hcell']
  | succ remaining ih =>
      have hunary : universalUnaryNat (remaining + 1) = true :: universalUnaryNat remaining := by
        simp [universalUnaryNat, List.replicate_succ]
      rw [hunary]
      rw [TapeConfig.run_succ]
      have hcell :
          universalLoadTape (pre ++ (true :: universalUnaryNat remaining) ++ tail)
              pre.length = true := by
        rw [show pre ++ (true :: universalUnaryNat remaining) ++ tail =
            pre ++ (true :: (universalUnaryNat remaining ++ tail)) by
          simp [List.append_assoc]]
        change (pre ++ (true :: (universalUnaryNat remaining ++ tail))).getD
          (pre.length + 0) false = true
        rw [list_getD_append_right]
        simp
      have hstep :
          TapeConfig.step
              (rawFinitePhysicalSourceRelationTableOutputInputMachine (n := n) (m := m) (ell := ell) (k := k) hell)
              { tape := universalLoadTape (pre ++ (true :: universalUnaryNat remaining) ++ tail)
                head := pre.length
                state := .dimensionM ⟨remaining + 1, Nat.lt_succ_of_le hremaining⟩ } =
            { tape := universalLoadTape (pre ++ (true :: universalUnaryNat remaining) ++ tail)
              head := pre.length + 1
              state := .dimensionM ⟨remaining, Nat.lt_succ_of_le (by omega)⟩ } := by
        have hcell' :
            universalLoadTape (pre ++ (true :: (universalUnaryNat remaining ++ tail)))
                pre.length = true := by
          simpa [List.append_assoc] using hcell
        have hpos : 0 < remaining + 1 := by omega
        simp only [TapeConfig.step, rawFinitePhysicalSourceRelationTableOutputInputMachine, rawFinitePhysicalSourceRelationTableOutputInputNext,
          rawFinitePhysicalSourceRelationTableOutputInputMove, TapeConfig.move]
        simp [hpos, hcell']
      rw [hstep]
      simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (ih (hremaining := by omega) (pre := pre ++ [true]))

theorem rawFinitePhysicalSourceRelationTableOutputInputMachine_run_sourceLength
    {n m ell k : ℕ} (hell : 1 ≤ ell) (remaining : ℕ)
    (hremaining : remaining ≤ m * (n + 1)) (pre tail : List Bool) :
    TapeConfig.run (rawFinitePhysicalSourceRelationTableOutputInputMachine (n := n) (m := m) (ell := ell) (k := k) hell)
        (remaining + 1)
        { tape := universalLoadTape (pre ++ universalUnaryNat remaining ++ tail)
          head := pre.length
          state := .sourceLength ⟨remaining, Nat.lt_succ_of_le hremaining⟩ } =
      { tape := universalLoadTape (pre ++ universalUnaryNat remaining ++ tail)
        head := pre.length + (remaining + 1)
        state := .sourceBits 0 rawFinitePhysicalSourceRelationTableOutputInputZeroSource } := by
  induction remaining generalizing pre with
  | zero =>
      have hcell :
          universalLoadTape (pre ++ universalUnaryNat 0 ++ tail) pre.length = false := by
        simp only [universalUnaryNat, List.replicate_zero, List.nil_append, List.append_assoc]
        change (pre ++ ([false] ++ tail)).getD (pre.length + 0) false = false
        rw [list_getD_append_right]
        simp
      have hcell' :
          universalLoadTape (pre ++ (universalUnaryNat 0 ++ tail)) pre.length = false := by
        simpa [List.append_assoc] using hcell
      simp [TapeConfig.run, TapeConfig.step, rawFinitePhysicalSourceRelationTableOutputInputMachine, rawFinitePhysicalSourceRelationTableOutputInputNext,
        rawFinitePhysicalSourceRelationTableOutputInputMove, TapeConfig.move, hcell']
  | succ remaining ih =>
      have hunary : universalUnaryNat (remaining + 1) = true :: universalUnaryNat remaining := by
        simp [universalUnaryNat, List.replicate_succ]
      rw [hunary]
      rw [TapeConfig.run_succ]
      have hcell :
          universalLoadTape (pre ++ (true :: universalUnaryNat remaining) ++ tail)
              pre.length = true := by
        rw [show pre ++ (true :: universalUnaryNat remaining) ++ tail =
            pre ++ (true :: (universalUnaryNat remaining ++ tail)) by
          simp [List.append_assoc]]
        change (pre ++ (true :: (universalUnaryNat remaining ++ tail))).getD
          (pre.length + 0) false = true
        rw [list_getD_append_right]
        simp
      have hstep :
          TapeConfig.step
              (rawFinitePhysicalSourceRelationTableOutputInputMachine (n := n) (m := m) (ell := ell) (k := k) hell)
              { tape := universalLoadTape (pre ++ (true :: universalUnaryNat remaining) ++ tail)
                head := pre.length
                state := .sourceLength
                  ⟨remaining + 1, Nat.lt_succ_of_le hremaining⟩ } =
            { tape := universalLoadTape (pre ++ (true :: universalUnaryNat remaining) ++ tail)
              head := pre.length + 1
              state := .sourceLength
                ⟨remaining, Nat.lt_succ_of_le (by omega)⟩ } := by
        have hcell' :
            universalLoadTape (pre ++ (true :: (universalUnaryNat remaining ++ tail)))
                pre.length = true := by
          simpa [List.append_assoc] using hcell
        have hpos : 0 < remaining + 1 := by omega
        simp only [TapeConfig.step, rawFinitePhysicalSourceRelationTableOutputInputMachine, rawFinitePhysicalSourceRelationTableOutputInputNext,
          rawFinitePhysicalSourceRelationTableOutputInputMove, TapeConfig.move]
        simp [hpos, hcell']
      rw [hstep]
      simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (ih (hremaining := by omega) (pre := pre ++ [true]))

/-- The source wire whose first bits are `pre`, padded with `false`. -/
def rawFinitePhysicalSourceRelationTableOutputInputAccumulator {n m : ℕ} (pre : List Bool) : SourceBitString n m :=
  fun i => pre.getD i.val false

theorem rawFinitePhysicalSourceRelationTableOutputInputAccumulator_nil {n m : ℕ} :
    rawFinitePhysicalSourceRelationTableOutputInputAccumulator (n := n) (m := m) [] = rawFinitePhysicalSourceRelationTableOutputInputZeroSource := by
  funext i
  simp [rawFinitePhysicalSourceRelationTableOutputInputAccumulator, rawFinitePhysicalSourceRelationTableOutputInputZeroSource]

theorem rawFinitePhysicalSourceRelationTableOutputInputAccumulator_update {n m : ℕ}
    (pre : List Bool) (bit : Bool)
    (hpre : pre.length < m * (n + 1)) :
    Function.update (rawFinitePhysicalSourceRelationTableOutputInputAccumulator (n := n) (m := m) pre)
        ⟨pre.length, hpre⟩ bit =
      rawFinitePhysicalSourceRelationTableOutputInputAccumulator (n := n) (m := m) (pre ++ [bit]) := by
  funext i
  by_cases hlt : i.val < pre.length
  · have hne : i.val ≠ pre.length := by omega
    have hne' : i ≠ (⟨pre.length, hpre⟩ : Fin (m * (n + 1))) := by
      intro hi
      exact hne (congrArg Fin.val hi)
    simp [Function.update, hne', rawFinitePhysicalSourceRelationTableOutputInputAccumulator]
    change pre.getD i.val false = (pre ++ [bit]).getD i.val false
    exact (list_getD_append_left pre [bit] i.val hlt false).symm
  · by_cases heq : i.val = pre.length
    · have hi : i = ⟨pre.length, hpre⟩ := by
        apply Fin.ext
        exact heq
      subst i
      simp [Function.update, rawFinitePhysicalSourceRelationTableOutputInputAccumulator]
    · have hgt : pre.length < i.val := by omega
      have hne' : i ≠ (⟨pre.length, hpre⟩ : Fin (m * (n + 1))) := by
        intro hi
        exact heq (congrArg Fin.val hi)
      simp [Function.update, rawFinitePhysicalSourceRelationTableOutputInputAccumulator, hne', hlt, hgt,
        List.getD_eq_getElem?_getD]

theorem rawFinitePhysicalSourceRelationTableOutputInputMachine_run_sourceBits
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (pre seen todo tail : List Bool)
    (hseen : seen.length ≤ m * (n + 1))
    (htotal : seen.length + todo.length ≤ m * (n + 1)) :
    TapeConfig.run (rawFinitePhysicalSourceRelationTableOutputInputMachine (n := n) (m := m) (ell := ell) (k := k) hell)
        todo.length
        { tape := universalLoadTape (pre ++ seen ++ todo ++ tail)
          head := (pre ++ seen).length
          state := .sourceBits
            ⟨seen.length, by omega⟩
            (rawFinitePhysicalSourceRelationTableOutputInputAccumulator (n := n) (m := m) seen) } =
      { tape := universalLoadTape (pre ++ seen ++ todo ++ tail)
        head := (pre ++ seen).length + todo.length
        state := .sourceBits
          ⟨seen.length + todo.length, by omega⟩
          (rawFinitePhysicalSourceRelationTableOutputInputAccumulator (n := n) (m := m) (seen ++ todo)) } := by
  induction todo generalizing seen with
  | nil =>
      simp [List.length_append]
  | cons bit todo ih =>
      simp only [List.length_cons]
      simp only [List.length_cons] at htotal
      rw [TapeConfig.run_succ]
      have hcell :
          universalLoadTape (pre ++ seen ++ (bit :: todo) ++ tail) (pre ++ seen).length = bit := by
        rw [show pre ++ seen ++ (bit :: todo) ++ tail =
            (pre ++ seen) ++ (bit :: (todo ++ tail)) by simp [List.append_assoc]]
        change ((pre ++ seen) ++ (bit :: (todo ++ tail))).getD
          ((pre ++ seen).length + 0) false = bit
        rw [list_getD_append_right]
        simp
      have hcursor : seen.length + 1 ≤ m * (n + 1) := by
        have hnonneg : 0 ≤ todo.length := Nat.zero_le _
        omega
      have hcursor' : seen.length < m * (n + 1) := by omega
      have hupdate := rawFinitePhysicalSourceRelationTableOutputInputAccumulator_update (n := n) (m := m)
        seen bit hcursor'
      have hstep :
          TapeConfig.step
              (rawFinitePhysicalSourceRelationTableOutputInputMachine (n := n) (m := m) (ell := ell) (k := k) hell)
              { tape := universalLoadTape (pre ++ seen ++ (bit :: todo) ++ tail)
                head := (pre ++ seen).length
                state := .sourceBits
                  ⟨seen.length, by omega⟩
                  (rawFinitePhysicalSourceRelationTableOutputInputAccumulator (n := n) (m := m) seen) } =
            { tape := universalLoadTape (pre ++ seen ++ (bit :: todo) ++ tail)
              head := (pre ++ seen).length + 1
              state := .sourceBits
                ⟨seen.length + 1, by omega⟩
                (rawFinitePhysicalSourceRelationTableOutputInputAccumulator (n := n) (m := m) (seen ++ [bit])) } := by
        have hcell' :
            universalLoadTape (pre ++ seen ++ (bit :: (todo ++ tail))) (pre ++ seen).length = bit := by
          simpa [List.append_assoc] using hcell
        have hcell'' :
            universalLoadTape (pre ++ (seen ++ bit :: (todo ++ tail)))
                (pre.length + seen.length) = bit := by
          simpa [List.append_assoc, List.length_append, Nat.add_assoc] using hcell'
        simp only [TapeConfig.step, rawFinitePhysicalSourceRelationTableOutputInputMachine, rawFinitePhysicalSourceRelationTableOutputInputNext,
          rawFinitePhysicalSourceRelationTableOutputInputMove, TapeConfig.move]
        simp [hcell'', hcursor', hupdate]
      rw [hstep]
      have hseen' : (seen ++ [bit]).length ≤ m * (n + 1) := by
        simp only [List.length_append, List.length_singleton]
        omega
      have htotal' : (seen ++ [bit]).length + todo.length ≤ m * (n + 1) := by
        simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htotal
      simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (ih (seen := seen ++ [bit]) hseen' htotal')

theorem rawFinitePhysicalSourceRelationTableOutputInputAccumulator_ofFn {n m : ℕ}
    (bits : SourceBitString n m) :
    rawFinitePhysicalSourceRelationTableOutputInputAccumulator (n := n) (m := m) (List.ofFn bits) = bits := by
  funext i
  rw [rawFinitePhysicalSourceRelationTableOutputInputAccumulator]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
  exact List.getElem_ofFn (by simp)

theorem rawFinitePhysicalSourceRelationTableOutputInputMachine_run_sourceBits_finish
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (bits : SourceBitString n m) :
    TapeConfig.run
        (rawFinitePhysicalSourceRelationTableOutputInputMachine (n := n) (m := m) (ell := ell) (k := k) hell) 1
        { tape := universalLoadTape (rawSourceThinInputWord bits)
          head := (rawSourceThinInputWord bits).length
          state := .sourceBits
            ⟨m * (n + 1), by omega⟩ bits } =
      { tape := universalLoadTape (rawSourceThinInputWord bits)
        head := (rawSourceThinInputWord bits).length + 1
        state := .runtime bits
          (rawFinitePhysicalSourceRelationTableOutputInitial hell bits) } := by
  have hblank :
      universalLoadTape (rawSourceThinInputWord bits)
          (rawSourceThinInputWord bits).length = false := by
    simp [universalLoadTape, List.getD_eq_getElem?_getD]
  have hnext :
      rawFinitePhysicalSourceRelationTableOutputInputNext (n := n) (m := m) (ell := ell) (k := k) hell
          (.sourceBits ⟨m * (n + 1), by omega⟩ bits)
          (universalLoadTape (rawSourceThinInputWord bits)
            (rawSourceThinInputWord bits).length) =
        .runtime bits
          (rawFinitePhysicalSourceRelationTableOutputInitial
            (n := n) (m := m) (ell := ell) (k := k) hell bits) := by
    simp [rawFinitePhysicalSourceRelationTableOutputInputNext, hblank]
  have htape :
      Function.update (universalLoadTape (rawSourceThinInputWord bits))
          (rawSourceThinInputWord bits).length false =
        universalLoadTape (rawSourceThinInputWord bits) := by
    funext i
    by_cases hi : i = (rawSourceThinInputWord bits).length
    · subst i
      simp [hblank]
    · simp [Function.update, hi]
  have hstep :
      TapeConfig.step
          (rawFinitePhysicalSourceRelationTableOutputInputMachine (n := n) (m := m) (ell := ell) (k := k) hell)
          { tape := universalLoadTape (rawSourceThinInputWord bits)
            head := (rawSourceThinInputWord bits).length
            state := .sourceBits
              ⟨m * (n + 1), by omega⟩ bits } =
        { tape := universalLoadTape (rawSourceThinInputWord bits)
          head := (rawSourceThinInputWord bits).length + 1
          state := .runtime bits
            (rawFinitePhysicalSourceRelationTableOutputInitial
              (n := n) (m := m) (ell := ell) (k := k) hell bits) } := by
    simp only [TapeConfig.step, rawFinitePhysicalSourceRelationTableOutputInputMachine, rawFinitePhysicalSourceRelationTableOutputInputMove, TapeConfig.move]
    have hnext' :
        rawFinitePhysicalSourceRelationTableOutputInputNext (n := n) (m := m) (ell := ell) (k := k) hell
            (.sourceBits ⟨m * (n + 1), by omega⟩ bits) false =
          .runtime bits
            (rawFinitePhysicalSourceRelationTableOutputInitial
              (n := n) (m := m) (ell := ell) (k := k) hell bits) := by
      simpa [hblank] using hnext
    rw [hblank, hnext', htape]
  rw [TapeConfig.run_succ]
  exact hstep

/-- Loaded with `rawSourceThinInputWord bits`, the input machine reads the whole input in
`(rawSourceThinInputWord bits).length + 1` steps and is then in the runtime phase, at the initial
runtime state for `bits`, with the head at position
`(rawSourceThinInputWord bits).length + 1`. -/
theorem rawFinitePhysicalSourceRelationTableOutputInputMachine_run_encodedInput
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (bits : SourceBitString n m) :
    TapeConfig.run
        (rawFinitePhysicalSourceRelationTableOutputInputMachine (n := n) (m := m) (ell := ell) (k := k) hell)
        ((rawSourceThinInputWord bits).length + 1)
        (TapeConfig.loadWord false
          (rawFinitePhysicalSourceRelationTableOutputInputInitial (n := n) (m := m) (ell := ell) (k := k))
          (rawSourceThinInputWord bits)) =
      { tape := universalLoadTape (rawSourceThinInputWord bits)
        head := (rawSourceThinInputWord bits).length + 1
        state := .runtime bits
          (rawFinitePhysicalSourceRelationTableOutputInitial
            (n := n) (m := m) (ell := ell) (k := k) hell bits) } := by
  have hsteps :
      (rawSourceThinInputWord bits).length + 1 =
        (n + 1) + ((m + 1) +
          ((m * (n + 1) + 1) + (m * (n + 1) + 1))) := by
    simp [rawSourceThinInputWord, universalEncodeWord, universalUnaryNat]
    omega
  have hN := rawFinitePhysicalSourceRelationTableOutputInputMachine_run_dimensionN
    (n := n) (m := m) (ell := ell) (k := k) hell n (by omega) []
      (universalUnaryNat m ++ universalEncodeWord (List.ofFn bits))
  have hN' :
      TapeConfig.run
          (rawFinitePhysicalSourceRelationTableOutputInputMachine (n := n) (m := m) (ell := ell) (k := k) hell)
          (n + 1)
          (TapeConfig.loadWord false
            (rawFinitePhysicalSourceRelationTableOutputInputInitial (n := n) (m := m) (ell := ell) (k := k))
            (rawSourceThinInputWord bits)) =
        { tape := universalLoadTape (rawSourceThinInputWord bits)
          head := n + 1
          state := rawFinitePhysicalSourceRelationTableOutputInputDimensionMInitial (n := n) (m := m) (ell := ell) (k := k) } := by
    change TapeConfig.run
        (rawFinitePhysicalSourceRelationTableOutputInputMachine (n := n) (m := m) (ell := ell) (k := k) hell)
        (n + 1)
        { tape := universalLoadTape (rawSourceThinInputWord bits)
          head := 0
          state := .dimensionN ⟨n, by omega⟩ } = _
    simpa [rawSourceThinInputWord, rawFinitePhysicalSourceRelationTableOutputInputInitial, rawFinitePhysicalSourceRelationTableOutputInputDimensionNInitial,
      TapeConfig.loadWord, universalLoadTape, List.append_assoc,
      universalUnaryNat] using hN
  have hM := rawFinitePhysicalSourceRelationTableOutputInputMachine_run_dimensionM
    (n := n) (m := m) (ell := ell) (k := k) hell m (by omega)
      (universalUnaryNat n) (universalEncodeWord (List.ofFn bits))
  have hM' :
      TapeConfig.run
          (rawFinitePhysicalSourceRelationTableOutputInputMachine (n := n) (m := m) (ell := ell) (k := k) hell)
          (m + 1)
          { tape := universalLoadTape (rawSourceThinInputWord bits)
            head := n + 1
            state := rawFinitePhysicalSourceRelationTableOutputInputDimensionMInitial
              (n := n) (m := m) (ell := ell) (k := k) } =
        { tape := universalLoadTape (rawSourceThinInputWord bits)
          head := (n + 1) + (m + 1)
          state := rawFinitePhysicalSourceRelationTableOutputInputSourceLengthInitial
            (n := n) (m := m) (ell := ell) (k := k) } := by
    simpa [rawSourceThinInputWord, universalEncodeWord, rawFinitePhysicalSourceRelationTableOutputInputDimensionMInitial,
      TapeConfig.loadWord, universalLoadTape, List.append_assoc, universalUnaryNat,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hM
  have hL := rawFinitePhysicalSourceRelationTableOutputInputMachine_run_sourceLength
    (n := n) (m := m) (ell := ell) (k := k) hell (m * (n + 1)) (by omega)
      (universalUnaryNat n ++ universalUnaryNat m) (List.ofFn bits)
  have hL' :
      TapeConfig.run
          (rawFinitePhysicalSourceRelationTableOutputInputMachine (n := n) (m := m) (ell := ell) (k := k) hell)
          (m * (n + 1) + 1)
          { tape := universalLoadTape (rawSourceThinInputWord bits)
            head := (n + 1) + (m + 1)
            state := rawFinitePhysicalSourceRelationTableOutputInputSourceLengthInitial
              (n := n) (m := m) (ell := ell) (k := k) } =
        { tape := universalLoadTape (rawSourceThinInputWord bits)
          head := (n + 1) + (m + 1) + (m * (n + 1) + 1)
          state := .sourceBits 0 rawFinitePhysicalSourceRelationTableOutputInputZeroSource } := by
    simpa [rawSourceThinInputWord, universalEncodeWord, rawFinitePhysicalSourceRelationTableOutputInputSourceLengthInitial,
      TapeConfig.loadWord, universalLoadTape, List.append_assoc, universalUnaryNat,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hL
  have hB := rawFinitePhysicalSourceRelationTableOutputInputMachine_run_sourceBits
    (n := n) (m := m) (ell := ell) (k := k) hell
      (universalUnaryNat n ++ universalUnaryNat m ++ universalUnaryNat (m * (n + 1)))
      [] (List.ofFn bits) [] (by simp) (by simp [List.length_ofFn])
  have hB' :
      TapeConfig.run
          (rawFinitePhysicalSourceRelationTableOutputInputMachine (n := n) (m := m) (ell := ell) (k := k) hell)
          (m * (n + 1))
          { tape := universalLoadTape (rawSourceThinInputWord bits)
            head := (n + 1) + (m + 1) + (m * (n + 1) + 1)
            state := .sourceBits 0 rawFinitePhysicalSourceRelationTableOutputInputZeroSource } =
        { tape := universalLoadTape (rawSourceThinInputWord bits)
          head := (n + 1) + (m + 1) + (m * (n + 1) + 1) + (m * (n + 1))
          state := .sourceBits
            ⟨m * (n + 1), by simp⟩ bits } := by
    have hacc := rawFinitePhysicalSourceRelationTableOutputInputAccumulator_ofFn bits
    convert hB using 1 <;>
      simp [rawSourceThinInputWord, universalEncodeWord, 
        List.append_assoc, universalUnaryNat, hacc,
        rawFinitePhysicalSourceRelationTableOutputInputAccumulator_nil, List.length_ofFn, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] <;> ring_nf
  have hF := rawFinitePhysicalSourceRelationTableOutputInputMachine_run_sourceBits_finish
    (n := n) (m := m) (ell := ell) (k := k) hell bits
  rw [hsteps, TapeConfig.run_add, hN', TapeConfig.run_add, hM',
    TapeConfig.run_add, hL', TapeConfig.run_add, hB']
  have hhead :
      (n + 1) + (m + 1) + (m * (n + 1) + 1) + (m * (n + 1)) =
        (rawSourceThinInputWord bits).length := by
    simp [rawSourceThinInputWord, universalEncodeWord, universalUnaryNat,
      List.append_assoc, List.length_append, List.length_ofFn]
    omega
  rw [hhead]
  rw [← hsteps]
  exact hF

theorem rawFinitePhysicalSourceRelationTableOutputInputWord_length {n m : ℕ} (bits : SourceBitString n m) :
    (rawSourceThinInputWord bits).length =
      (n + 1) + (m + 1) + ((m * (n + 1) + 1) + m * (n + 1)) := by
  simp [rawSourceThinInputWord, universalEncodeWord, universalUnaryNat]
  ring

end
end ComputationalEncoding
end UniqueGames.KMS
