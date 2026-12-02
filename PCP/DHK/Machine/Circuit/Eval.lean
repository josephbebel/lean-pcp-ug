import PCP.DHK.Machine.Encoding

/-!
# Numeric evaluator for prefix-encoded algebraic circuits

`evalAlgCircuit` interprets the prefix circuit encoding `encodeAlgCircuit` over
natural-number residues modulo `p`, with shared `letIn` bindings, and returns the
unconsumed suffix.  `evalAlgCircuit_encode` shows that it agrees with field evaluation, and
`evalAlgCircuitPredicate` is the zero test on a whole word.  This is the specification that
the RAM interpreter `circuitCoreCmd` implements.
-/

namespace PCP.DHK.Encoding

open PCP.BGHSV05

/-- Evaluation of a prefix-encoded circuit (the encoding `encodeAlgCircuit`) with fuel, over
residues modulo `p`. Each node starts with a unary tag: `0` an environment variable (by unary
index), `1` a `fieldBits`-bit constant, `2`/`3` addition/multiplication of two subcircuits, and
`4` a `let` binding whose value extends the environment for the body. Returns the value and the
unread suffix, or `none` on malformed input or exhausted fuel. -/
def evalAlgCircuitAux : ℕ → (p fieldBits n : ℕ) → (Fin n → ℕ) → List Bool →
    Option (ℕ × List Bool)
  | 0, _, _, _, _, _ => none
  | fuel + 1, p, fieldBits, n, env, bits => do
      let (tag, rest) ← PCP.HPS.QuadEq.readUnary bits
      match tag with
      | 0 =>
          let (i, tail) ← PCP.HPS.QuadEq.readUnary rest
          if h : i < n then some (env ⟨i, h⟩ % p, tail) else none
      | 1 =>
          if fieldBits ≤ rest.length then
            some (Cslib.BitString.binaryValue (rest.take fieldBits) % p, rest.drop fieldBits)
          else none
      | 2 =>
          let (a, rest') ← evalAlgCircuitAux fuel p fieldBits n env rest
          let (b, tail) ← evalAlgCircuitAux fuel p fieldBits n env rest'
          some ((a + b) % p, tail)
      | 3 =>
          let (a, rest') ← evalAlgCircuitAux fuel p fieldBits n env rest
          let (b, tail) ← evalAlgCircuitAux fuel p fieldBits n env rest'
          some (a * b % p, tail)
      | 4 =>
          let (a, rest') ← evalAlgCircuitAux fuel p fieldBits n env rest
          evalAlgCircuitAux fuel p fieldBits (n + 1) (Fin.snoc env a) rest'
      | _ => none

/-- Circuit evaluation modulo `p` with fuel `bits.length + 1`: `none` for `p = 0` or malformed
input, otherwise the value and the unread suffix. -/
def evalAlgCircuit (p fieldBits n : ℕ) (env : Fin n → ℕ) (bits : List Bool) :
    Option (ℕ × List Bool) :=
  if p = 0 then none else evalAlgCircuitAux (bits.length + 1) p fieldBits n env bits

/-- Every successfully produced value is a bounded residue, even for noncanonical input words. -/
theorem evalAlgCircuitAux_value_lt {fuel p fieldBits n : ℕ} {env : Fin n → ℕ}
    {bits tail : List Bool} {value : ℕ} (hp : 0 < p)
    (h : evalAlgCircuitAux fuel p fieldBits n env bits = some (value, tail)) : value < p := by
  induction fuel generalizing n env bits value tail with
  | zero => simp [evalAlgCircuitAux] at h
  | succ fuel ih =>
      rw [evalAlgCircuitAux] at h
      simp only [bind] at h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨⟨tag, rest⟩, _, h⟩ := h
      split at h
      · obtain ⟨⟨i, rest'⟩, _, hi⟩ := Option.bind_eq_some_iff.mp h
        split at hi
        · cases hi
          exact Nat.mod_lt _ hp
        · contradiction
      · split at h
        · cases h
          exact Nat.mod_lt _ hp
        · contradiction
      · obtain ⟨a, _, ha⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b, _, hb⟩ := Option.bind_eq_some_iff.mp ha
        cases hb
        exact Nat.mod_lt _ hp
      · obtain ⟨a, _, ha⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b, _, hb⟩ := Option.bind_eq_some_iff.mp ha
        cases hb
        exact Nat.mod_lt _ hp
      · obtain ⟨a, _, ha⟩ := Option.bind_eq_some_iff.mp h
        apply ih
        exact ha
      · contradiction

/-- Evaluating the encoding of a circuit `C` over `ZMod p` followed by any suffix gives the value of
`C` and that suffix, provided the fuel exceeds the encoding's length. A `let` body is evaluated
once, with its value in the environment. -/
theorem evalAlgCircuitAux_encode {p fieldBits : ℕ} [NeZero p]
    (hp : p ≤ 2 ^ fieldBits) :
    ∀ (fuel n : ℕ) (C : AlgCircuit (ZMod p) n) (env : Fin n → ZMod p) (rest : List Bool),
      (encodeAlgCircuit fieldBits C ++ rest).length ≤ fuel →
      evalAlgCircuitAux fuel p fieldBits n (fun i => (env i).val)
        (encodeAlgCircuit fieldBits C ++ rest) = some ((C.eval env).val, rest) := by
  intro fuel
  induction fuel with
  | zero =>
      intro n C env rest h
      have hn := encodeAlgCircuit_ne_nil C (fieldBits := fieldBits)
      have he : encodeAlgCircuit fieldBits C = [] := by
        simp only [List.length_append] at h
        have hl : (encodeAlgCircuit fieldBits C).length = 0 := by omega
        simpa using hl
      exact False.elim (hn he)
  | succ fuel ih =>
      intro n C env rest h
      cases C with
      | var i =>
          simp [evalAlgCircuitAux, encodeAlgCircuit, AlgCircuit.eval,
            Nat.mod_eq_of_lt (ZMod.val_lt (env i))]
      | const c =>
          simp [evalAlgCircuitAux, encodeAlgCircuit, AlgCircuit.eval,
            binaryValue_encodeZMod hp c, Nat.mod_eq_of_lt (ZMod.val_lt c)]
      | add a b =>
          have ha : (encodeAlgCircuit fieldBits a ++ (encodeAlgCircuit fieldBits b ++ rest)).length ≤
              fuel := by
            simp only [encodeAlgCircuit, PCP.HPS.QuadEq.unaryBits, List.length_replicate, List.length_singleton, List.length_append] at h ⊢
            omega
          have hb : (encodeAlgCircuit fieldBits b ++ rest).length ≤ fuel := by
            simp only [List.length_append] at ha ⊢
            omega
          simp [evalAlgCircuitAux, encodeAlgCircuit, List.append_assoc,
            ih _ a env (encodeAlgCircuit fieldBits b ++ rest) ha, ih _ b env rest hb,
            AlgCircuit.eval, ZMod.val_add]
      | mul a b =>
          have ha : (encodeAlgCircuit fieldBits a ++ (encodeAlgCircuit fieldBits b ++ rest)).length ≤
              fuel := by
            simp only [encodeAlgCircuit, PCP.HPS.QuadEq.unaryBits, List.length_replicate, List.length_singleton, List.length_append] at h ⊢
            omega
          have hb : (encodeAlgCircuit fieldBits b ++ rest).length ≤ fuel := by
            simp only [List.length_append] at ha ⊢
            omega
          simp [evalAlgCircuitAux, encodeAlgCircuit, List.append_assoc,
            ih _ a env (encodeAlgCircuit fieldBits b ++ rest) ha, ih _ b env rest hb,
            AlgCircuit.eval, ZMod.val_mul]
      | letIn e b =>
          have he : (encodeAlgCircuit fieldBits e ++ (encodeAlgCircuit fieldBits b ++ rest)).length ≤
              fuel := by
            simp only [encodeAlgCircuit, PCP.HPS.QuadEq.unaryBits, List.length_replicate, List.length_singleton, List.length_append] at h ⊢
            omega
          have hb : (encodeAlgCircuit fieldBits b ++ rest).length ≤ fuel := by
            simp only [List.length_append] at he ⊢
            omega
          have hbody := ih _ b (Fin.snoc env (e.eval env)) rest hb
          rw [snoc_apply_comp] at hbody
          simp [evalAlgCircuitAux, encodeAlgCircuit, List.append_assoc,
            ih _ e env (encodeAlgCircuit fieldBits b ++ rest) he, hbody, AlgCircuit.eval]

/-- `evalAlgCircuit` on the encoding of `C` followed by `rest` returns the value of `C` (as a
natural number below `p`) and `rest`. -/
theorem evalAlgCircuit_encode {p fieldBits n : ℕ} [NeZero p]
    (hp : p ≤ 2 ^ fieldBits) (C : AlgCircuit (ZMod p) n)
    (env : Fin n → ZMod p) (rest : List Bool) :
    evalAlgCircuit p fieldBits n (fun i => (env i).val) (encodeAlgCircuit fieldBits C ++ rest) =
      some ((C.eval env).val, rest) := by
  rw [evalAlgCircuit, ite_eq_right (NeZero.ne p)]
  apply evalAlgCircuitAux_encode hp
  omega

/-- The zero test of an encoded circuit: true exactly when the whole word is consumed and the
value is `0`. -/
def evalAlgCircuitPredicate (p fieldBits n : ℕ) (env : Fin n → ℕ) (bits : List Bool) : Bool :=
  match evalAlgCircuit p fieldBits n env bits with
  | some (value, []) => decide (value = 0)
  | _ => false

/-- On the encoding of a circuit `C`, `evalAlgCircuitPredicate` is the test `C.eval env = 0`. -/
theorem evalAlgCircuitPredicate_encode {p fieldBits n : ℕ} [NeZero p]
    (hp : p ≤ 2 ^ fieldBits) (C : AlgCircuit (ZMod p) n) (env : Fin n → ZMod p) :
    evalAlgCircuitPredicate p fieldBits n (fun i => (env i).val) (encodeAlgCircuit fieldBits C) =
      decide (C.eval env = 0) := by
  have h := evalAlgCircuit_encode hp C env []
  simp only [List.append_nil] at h
  simp [evalAlgCircuitPredicate, h, ZMod.val_eq_zero]

end PCP.DHK.Encoding
