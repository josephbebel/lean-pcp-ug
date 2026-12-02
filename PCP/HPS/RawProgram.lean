import PCP.HPS.SatReduction

/-!
# Straight-line programs with unbounded references

`PCP.Circuit n` (`PCP.HPS.SatReduction`) stores its gates as a dependent family
`Fin (numVars - n) → Gate numVars`, so every operand carries a `Fin` bound proof. That suits the
arithmetization, but makes it awkward to build a circuit gate by gate.

This file provides an intermediate presentation, `PCP.RawProgram n`, whose gates refer to
variables by plain natural numbers, together with

* `PCP.RawProgram.toCircuit`: the assembled `PCP.Circuit n`;
* `PCP.RawProgram.val`: the value of a raw variable index, with the three unfolding lemmas
  `val_input`, `val_and`, `val_not` stated entirely at the `ℕ` level;
* `PCP.RawProgram.pad`: padding a program to a prescribed number of gates;
* `PCP.RawProgram.satByInput_toCircuit`: acceptance of the assembled circuit.

`PCP.HPS.CircuitOfPredicate` uses this to realize an arbitrary Boolean predicate.
-/

namespace PCP.HPS

noncomputable section

/-- A straight-line instruction whose operands are unbounded natural-number references. -/
inductive _root_.PCP.RawGate where
  /-- `and a b` defines the current variable as `x_a ∧ x_b`. -/
  | and (a b : ℕ) : RawGate
  /-- `not a` defines the current variable as `¬ x_a`. -/
  | not (a : ℕ) : RawGate
  deriving DecidableEq

section

/-- The largest variable index referenced by a raw gate. -/
def _root_.PCP.RawGate.maxRef : RawGate → ℕ
  | .and a b => max a b
  | .not a => a
open PCP.RawGate

/-- Interpret a raw gate as a `Gate m`, clamping every reference modulo `m`.  The clamping is
inert on the wellformed gates we care about (`maxRef < m`), and it keeps `toGate` free of any
proof argument depending on the gate, so `rw` on the gate is available. -/
def _root_.PCP.RawGate.toGate (g : RawGate) (m : ℕ) (hm : 0 < m) : Gate m :=
  match g with
  | .and a b => Gate.andGate ⟨a % m, Nat.mod_lt _ hm⟩ ⟨b % m, Nat.mod_lt _ hm⟩
  | .not a => Gate.notGate ⟨a % m, Nat.mod_lt _ hm⟩

theorem _root_.PCP.RawGate.maxRef_toGate (g : RawGate) (m : ℕ) (hm : 0 < m) (h : g.maxRef < m) :
    (g.toGate m hm).maxRef = g.maxRef := by
  cases g with
  | and a b =>
      have ha : a < m := lt_of_le_of_lt (le_max_left a b) h
      have hb : b < m := lt_of_le_of_lt (le_max_right a b) h
      simp [toGate, Gate.maxRef, maxRef, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  | not a =>
      have ha : a < m := h
      simp [toGate, Gate.maxRef, maxRef, Nat.mod_eq_of_lt ha]

/-- The two operands of an assembled `and` gate are distinct as soon as the raw ones are. -/
theorem _root_.PCP.RawGate.toGate_andDistinct {m : ℕ} (g : RawGate) (hm : 0 < m) (h : g.maxRef < m)
    (hd : ∀ a b, g = .and a b → a ≠ b) {j k : Fin m} (he : g.toGate m hm = Gate.andGate j k) :
    j ≠ k := by
  cases g with
  | and a b =>
      have ha : a < m := lt_of_le_of_lt (le_max_left a b) h
      have hb : b < m := lt_of_le_of_lt (le_max_right a b) h
      have hab : a ≠ b := hd a b rfl
      simp only [toGate, Gate.andGate.injEq] at he
      obtain ⟨hj, hk⟩ := he
      subst hj
      subst hk
      simp [Fin.ext_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hab]
  | not a => simp [toGate] at he

theorem _root_.PCP.RawGate.eval_toGate_of_and {m : ℕ} {g : RawGate} {a b : ℕ} (hm : 0 < m)
    (hg : g = .and a b) (vals : Fin m → Bool) (ha : a < m) (hb : b < m) :
    (g.toGate m hm).eval vals = (vals ⟨a, ha⟩ && vals ⟨b, hb⟩) := by
  subst hg
  have hea : (⟨a % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨a, ha⟩ := Fin.ext (Nat.mod_eq_of_lt ha)
  have heb : (⟨b % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨b, hb⟩ := Fin.ext (Nat.mod_eq_of_lt hb)
  simp [toGate, Gate.eval, hea, heb]

theorem _root_.PCP.RawGate.eval_toGate_of_not {m : ℕ} {g : RawGate} {a : ℕ} (hm : 0 < m)
    (hg : g = .not a) (vals : Fin m → Bool) (ha : a < m) :
    (g.toGate m hm).eval vals = !(vals ⟨a, ha⟩) := by
  subst hg
  have hea : (⟨a % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨a, ha⟩ := Fin.ext (Nat.mod_eq_of_lt ha)
  simp [toGate, Gate.eval, hea]

end

/-- A Boolean straight-line program on `n` free inputs, with `ℕ`-indexed references.

Gate `t` defines variable `n + t`; `wf` says it refers only to strictly earlier variables, and
`andDistinct` is the paper's "no square monomial" condition. -/
structure _root_.PCP.RawProgram (n : ℕ) where
  /-- Number of gates. -/
  numGates : ℕ
  /-- Gate `t` defines variable `n + t`. -/
  gate : ℕ → RawGate
  /-- Gate `t` refers only to variables with index `< n + t`. -/
  wf : ∀ t, t < numGates → (gate t).maxRef < n + t
  /-- The two operands of an `and` gate are distinct. -/
  andDistinct : ∀ t a b, t < numGates → gate t = .and a b → a ≠ b
  /-- Index of the designated output variable. -/
  out : ℕ
  /-- The output index is a program variable index. -/
  out_lt : out < n + numGates

section

variable {n : ℕ} (p : RawProgram n)

theorem _root_.PCP.RawProgram.numVars_pos : 0 < n + p.numGates := lt_of_le_of_lt (Nat.zero_le _) p.out_lt

theorem _root_.PCP.RawProgram.maxRef_lt (t : ℕ) (ht : t < p.numGates) : (p.gate t).maxRef < n + p.numGates :=
  lt_of_lt_of_le (p.wf t ht) (by omega)

/-- The `PCP.Circuit n` realized by a raw straight-line program. -/
def _root_.PCP.RawProgram.toCircuit : Circuit n where
  numVars := n + p.numGates
  inputs_le := Nat.le_add_right _ _
  gate := fun t => (p.gate t).toGate _ p.numVars_pos
  wf := by
    intro t
    have ht : (t : ℕ) < p.numGates := by have := t.2; omega
    rw [RawGate.maxRef_toGate _ _ _ (p.maxRef_lt t ht)]
    exact p.wf t ht
  andDistinct := by
    intro t j k he
    have ht : (t : ℕ) < p.numGates := by have := t.2; omega
    exact RawGate.toGate_andDistinct _ _ (p.maxRef_lt t ht)
      (fun a b hab => p.andDistinct t a b ht hab) he
  output := ⟨p.out, p.out_lt⟩
open PCP.RawProgram

/-- The Boolean value of the raw variable `v` under the input assignment `inp`
(`false` on out-of-range indices). -/
def _root_.PCP.RawProgram.val (inp : Fin n → Bool) (v : ℕ) : Bool :=
  if hv : v < n + p.numGates then p.toCircuit.value inp ⟨v, hv⟩ else false

theorem _root_.PCP.RawProgram.val_eq (inp : Fin n → Bool) {v : ℕ} (hv : v < n + p.numGates) :
    p.val inp v = p.toCircuit.value inp ⟨v, hv⟩ := by
  simp only [val, hv, ↓reduceDIte]

theorem _root_.PCP.RawProgram.val_input (inp : Fin n → Bool) {v : ℕ} (hv : v < n) : p.val inp v = inp ⟨v, hv⟩ := by
  rw [p.val_eq inp (by omega : v < n + p.numGates)]
  exact Circuit.value_input _ _ _ hv

theorem _root_.PCP.RawProgram.val_gate (inp : Fin n → Bool) {t : ℕ} (ht : t < p.numGates) :
    p.val inp (n + t) =
      Gate.eval ((p.gate t).toGate _ p.numVars_pos)
        (fun v : Fin (n + p.numGates) => p.val inp v) := by
  have hv : n + t < n + p.numGates := by omega
  have ht' : (t : ℕ) < p.toCircuit.numVars - n := by simp only [toCircuit]; omega
  rw [p.val_eq inp hv, Circuit.value_gate p.toCircuit inp ⟨t, ht'⟩ ⟨n + t, hv⟩ rfl]
  congr 1
  funext v
  rw [p.val_eq inp v.2]

theorem _root_.PCP.RawProgram.val_and (inp : Fin n → Bool) {t a b : ℕ} (ht : t < p.numGates)
    (hg : p.gate t = .and a b) : p.val inp (n + t) = (p.val inp a && p.val inp b) := by
  have hmax := p.wf t ht
  rw [hg] at hmax
  have hab : max a b < n + t := hmax
  have ha : a < n + p.numGates := by omega
  have hb : b < n + p.numGates := by omega
  rw [p.val_gate inp ht, RawGate.eval_toGate_of_and _ hg _ ha hb, p.val_eq inp ha,
    p.val_eq inp hb]

theorem _root_.PCP.RawProgram.val_not (inp : Fin n → Bool) {t a : ℕ} (ht : t < p.numGates)
    (hg : p.gate t = .not a) : p.val inp (n + t) = !(p.val inp a) := by
  have hmax := p.wf t ht
  rw [hg] at hmax
  have ha' : a < n + t := hmax
  have ha : a < n + p.numGates := by omega
  rw [p.val_gate inp ht, RawGate.eval_toGate_of_not _ hg _ ha, p.val_eq inp ha]

/-- Extend a program with dummy `¬x₀` gates so that it has exactly `N` gates.  The output index
is unchanged, so the padded program computes the same function. -/
def _root_.PCP.RawProgram.pad (hn : 0 < n) (N : ℕ) (hN : p.numGates ≤ N) : RawProgram n where
  numGates := N
  gate := fun t => if t < p.numGates then p.gate t else .not 0
  wf := by
    intro t ht
    by_cases h : t < p.numGates
    · simpa [h] using p.wf t h
    · simp only [h, ↓reduceIte]
      show (0 : ℕ) < n + t
      omega
  andDistinct := by
    intro t a b ht hg
    by_cases h : t < p.numGates
    · exact p.andDistinct t a b h (by simpa [h] using hg)
    · simp [h] at hg
  out := p.out
  out_lt := by have := p.out_lt; omega

theorem _root_.PCP.RawProgram.pad_gate_eq (hn : 0 < n) (N : ℕ) (hN : p.numGates ≤ N) {t : ℕ} (ht : t < p.numGates) :
    (p.pad hn N hN).gate t = p.gate t := by simp [pad, ht]

theorem _root_.PCP.RawProgram.pad_out (hn : 0 < n) (N : ℕ) (hN : p.numGates ≤ N) :
    (p.pad hn N hN).out = p.out := rfl

/-- Padding does not change any value computed by the original program. -/
theorem _root_.PCP.RawProgram.pad_val (hn : 0 < n) (N : ℕ) (hN : p.numGates ≤ N) (inp : Fin n → Bool) :
    ∀ v, v < n + p.numGates → (p.pad hn N hN).val inp v = p.val inp v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases hlt : v < n
    · rw [(p.pad hn N hN).val_input inp hlt, p.val_input inp hlt]
    · have ht : v - n < p.numGates := by omega
      have hvt : v = n + (v - n) := by omega
      have hmax := p.wf (v - n) ht
      have hgp : (p.pad hn N hN).gate (v - n) = p.gate (v - n) := p.pad_gate_eq hn N hN ht
      have hpn : (p.pad hn N hN).numGates = N := rfl
      rw [hvt]
      cases hg : p.gate (v - n) with
      | and a b =>
          rw [hg] at hmax
          have ha : a < n + (v - n) := lt_of_le_of_lt (le_max_left a b) hmax
          have hb : b < n + (v - n) := lt_of_le_of_lt (le_max_right a b) hmax
          rw [(p.pad hn N hN).val_and inp (by omega) (hgp.trans hg),
            p.val_and inp ht hg, ih a (by omega) (by omega), ih b (by omega) (by omega)]
      | not a =>
          rw [hg] at hmax
          have ha : a < n + (v - n) := hmax
          rw [(p.pad hn N hN).val_not inp (by omega) (hgp.trans hg),
            p.val_not inp ht hg, ih a (by omega) (by omega)]

/-- The assembled circuit accepts the input `inp` exactly when the program's output variable has
value `true`. -/
theorem _root_.PCP.RawProgram.satByInput_toCircuit (inp : Fin n → Bool) :
    p.toCircuit.satByInput inp ↔ p.val inp p.out = true := by
  rw [Circuit.satByInput, p.val_eq inp p.out_lt]
  exact Iff.rfl

end

end

end PCP.HPS
