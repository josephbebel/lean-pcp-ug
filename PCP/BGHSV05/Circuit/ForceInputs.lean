import PCP.HPS.SatReduction

/-!
# Forcing some inputs of a straight-line circuit to fixed constants

`PCP.Circuit n` (`PCP.HPS.SatReduction`) is the straight-line-program circuit model behind
`PCP.BGHSV05.CircuitPresentation`. Given a circuit `C : Circuit n` and a partial assignment
`σ : Fin n → Option Bool` naming which of `C`'s `n` inputs are to be forced to a fixed bit, this
file builds a circuit `C.forceInputs σ hn : Circuit n` of the same arity computing
`x ↦ C.satByInput (fun i => (σ i).getD (x i))`: `C` read with the forced coordinates set to their
bits and the others passed through unchanged (`Circuit.forceInputs_satByInput`).

The other transports of circuit presentations (`CircuitPresentation.comp`, the Circuit-Value
restriction and repetition transports) relabel the explicit input or add zero constants at fresh
coordinates; none of them fixes coordinates the circuit already reads while keeping its arity.
That is what is needed for the decision circuit of a verifier whose answers are partly fixed, as
in `hatTransportAnswer`, which sets some query answers to bits determined by the query position
(itself fixed once the random string is fixed) and leaves the rest alone, at the same query count
`q`.

## Construction

`C.forceInputs σ hn` inserts `n + 3` fresh variables immediately after `C`'s own `n` (unchanged)
inputs, and then places every gate of `C` unchanged (shifted by `n + 3`) on top:

* three gates build `¬x₀`, then `x₀ ∧ ¬x₀` (`= false`, for any value of `x₀`), then its negation
  (`= true`): the two constants the forced positions need;
* `n` substitution gates, one per original input position `i`, each the negation of the constant
  that is not the value `σ i` asks for (so a forced-`true` position reads `¬false`, a
  forced-`false` position reads `¬true`; for unforced positions this gate is unused, and references
  go to the original input instead).

Each original position has its own substitution gate, rather than sharing one gate per constant,
because of `Circuit`'s `andDistinct` field: two different forced positions read together by one
`andGate` of `C` must still map to distinct new indices, even when they are forced to the same bit.

Every reference inside a shifted gate is rewritten by `forceRemapAux`: an input reference is left
alone if unforced, or redirected to its substitution gate if forced; a gate reference is shifted by
`n + 3`. `forceRemapAux_lt` shows that every reference stays strictly before the gate that makes
it, as `Circuit` requires, and `forceRemapAux_ne` shows that distinct references stay distinct,
preserving `andDistinct`.
-/

namespace PCP.BGHSV05
section
open PCP.Circuit

open Gate

section ForceRemap

variable {n : ℕ} (σ : Fin n → Option Bool)

/-- The absolute-index remap `Circuit.forceInputs` uses: an unforced input position is left alone,
a forced input position `j` is redirected to its dedicated substitution node (at `n + 3 + j`, right
after the three shared bootstrap nodes), and every other (i.e. original gate) position `j ≥ n` is
shifted up by `n + 3` to make room. -/
def _root_.PCP.Circuit.forceRemapAux (j : ℕ) : ℕ :=
  if h : j < n then
    (if (σ ⟨j, h⟩).isSome then n + 3 + j else j)
  else
    j + (n + 3)

/-- The remap keeps every reference strictly before wherever it is used: if the old reference `j`
is strictly before some old position `v`, the remapped reference is strictly before `v + (n + 3)`
— exactly the new position that old position `v` is re-hosted at. -/
theorem _root_.PCP.Circuit.forceRemapAux_lt {j v : ℕ} (h : j < v) : forceRemapAux σ j < v + (n + 3) := by
  unfold forceRemapAux
  split_ifs <;> omega

/-- The remap sends distinct old references to distinct new ones. -/
theorem _root_.PCP.Circuit.forceRemapAux_ne {j k : ℕ} (h : j ≠ k) : forceRemapAux σ j ≠ forceRemapAux σ k := by
  unfold forceRemapAux
  split_ifs <;> omega

end ForceRemap

section MapGate

/-- Rename every reference of a gate along `f`. -/
def _root_.PCP.Circuit.mapGate {m m' : ℕ} (f : Fin m → Fin m') : Gate m → Gate m'
  | Gate.andGate j k => Gate.andGate (f j) (f k)
  | Gate.notGate j => Gate.notGate (f j)

@[simp] theorem _root_.PCP.Circuit.eval_mapGate {m m' : ℕ} (f : Fin m → Fin m') (g : Gate m) (vals : Fin m' → Bool) :
    (mapGate f g).eval vals = g.eval (fun j => vals (f j)) := by
  cases g <;> rfl

/-- `Gate.eval` only depends on `vals` at the (finitely many) positions the gate references, so it
agrees on any two valuations that agree there. -/
theorem _root_.PCP.Circuit.Gate.eval_congr {m : ℕ} (g : Gate m) (vals1 vals2 : Fin m → Bool)
    (h : ∀ j : Fin m, (j : ℕ) ≤ g.maxRef → vals1 j = vals2 j) :
    g.eval vals1 = g.eval vals2 := by
  cases g with
  | andGate j k =>
      have hrl := (Gate.ref_le_maxRef (Gate.andGate j k)).1 j k rfl
      show (vals1 j && vals1 k) = (vals2 j && vals2 k)
      rw [h j hrl.1, h k hrl.2]
  | notGate j =>
      have hrl := (Gate.ref_le_maxRef (Gate.notGate j)).2 j rfl
      show (!(vals1 j)) = (!(vals2 j))
      rw [h j hrl]

end MapGate

section ForceInputs

variable {n : ℕ} (C : Circuit n) (σ : Fin n → Option Bool)

/-- The value substituted for input `i` once `σ` forces some positions: the forced bit if `σ i` is
`some`, otherwise the actual input bit. -/
def _root_.PCP.Circuit.substOf (x : Fin n → Bool) (i : Fin n) : Bool := (σ i).getD (x i)

/-- The gate list of `Circuit.forceInputs` (see the module docstring), as a separate `def` so that
its value on each of its five index ranges is given by its own rewrite lemma. -/
noncomputable def _root_.PCP.Circuit.forceInputsGateFn (t : Fin (C.numVars + n + 3 - n)) :
    Gate (C.numVars + n + 3) :=
  if h0 : (t : ℕ) = 0 then
    Gate.notGate ⟨0, by omega⟩
  else if h1 : (t : ℕ) = 1 then
    Gate.andGate ⟨0, by omega⟩ ⟨n, by omega⟩
  else if h2 : (t : ℕ) = 2 then
    Gate.notGate ⟨n + 1, by omega⟩
  else if h3 : (t : ℕ) < 3 + n then
    (if σ ⟨(t : ℕ) - 3, by omega⟩ = some true then
      Gate.notGate ⟨n + 1, by omega⟩
    else
      Gate.notGate ⟨n + 2, by omega⟩)
  else
    mapGate (fun j : Fin C.numVars => (⟨forceRemapAux σ (j : ℕ), by
        have := forceRemapAux_lt σ (v := C.numVars) j.isLt
        omega⟩ : Fin (C.numVars + n + 3)))
      (C.gate ⟨(t : ℕ) - 3 - n, by omega⟩)

variable {t : Fin (C.numVars + n + 3 - n)}

theorem _root_.PCP.Circuit.forceInputsGateFn_zero (h : (t : ℕ) = 0) :
    forceInputsGateFn C σ t = Gate.notGate ⟨0, by omega⟩ := by
  unfold forceInputsGateFn
  rw [dite_eq_left h]

theorem _root_.PCP.Circuit.forceInputsGateFn_one (h0 : (t : ℕ) ≠ 0) (h1 : (t : ℕ) = 1) :
    forceInputsGateFn C σ t = Gate.andGate ⟨0, by omega⟩ ⟨n, by omega⟩ := by
  unfold forceInputsGateFn
  rw [dite_eq_right h0, dite_eq_left h1]

theorem _root_.PCP.Circuit.forceInputsGateFn_two (h0 : (t : ℕ) ≠ 0) (h1 : (t : ℕ) ≠ 1) (h2 : (t : ℕ) = 2) :
    forceInputsGateFn C σ t = Gate.notGate ⟨n + 1, by omega⟩ := by
  unfold forceInputsGateFn
  rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]

theorem _root_.PCP.Circuit.forceInputsGateFn_sub (h0 : (t : ℕ) ≠ 0) (h1 : (t : ℕ) ≠ 1) (h2 : (t : ℕ) ≠ 2)
    (h3 : (t : ℕ) < 3 + n) :
    forceInputsGateFn C σ t =
      if σ ⟨(t : ℕ) - 3, by omega⟩ = some true then
        Gate.notGate ⟨n + 1, by omega⟩
      else
        Gate.notGate ⟨n + 2, by omega⟩ := by
  unfold forceInputsGateFn
  rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]

theorem _root_.PCP.Circuit.forceInputsGateFn_shift (h0 : (t : ℕ) ≠ 0) (h1 : (t : ℕ) ≠ 1) (h2 : (t : ℕ) ≠ 2)
    (h3 : ¬ (t : ℕ) < 3 + n) :
    forceInputsGateFn C σ t =
      mapGate (fun j : Fin C.numVars => (⟨forceRemapAux σ (j : ℕ), by
          have := forceRemapAux_lt σ (v := C.numVars) j.isLt
          omega⟩ : Fin (C.numVars + n + 3)))
        (C.gate ⟨(t : ℕ) - 3 - n, by omega⟩) := by
  unfold forceInputsGateFn
  rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]

theorem _root_.PCP.Circuit.forceInputsGateFn_wf (hn : 0 < n) :
    (forceInputsGateFn C σ t).maxRef < n + (t : ℕ) := by
  by_cases h0 : (t : ℕ) = 0
  · rw [forceInputsGateFn_zero C σ h0]
    show (0 : ℕ) < n + (t : ℕ)
    omega
  by_cases h1 : (t : ℕ) = 1
  · rw [forceInputsGateFn_one C σ h0 h1]
    show max (0 : ℕ) n < n + (t : ℕ)
    omega
  by_cases h2 : (t : ℕ) = 2
  · rw [forceInputsGateFn_two C σ h0 h1 h2]
    show (n + 1 : ℕ) < n + (t : ℕ)
    omega
  by_cases h3 : (t : ℕ) < 3 + n
  · rw [forceInputsGateFn_sub C σ h0 h1 h2 h3]
    split_ifs <;> simp only [Gate.maxRef] <;> omega
  · rw [forceInputsGateFn_shift C σ h0 h1 h2 h3]
    rcases hg : C.gate ⟨(t : ℕ) - 3 - n, by omega⟩ with ⟨j, k⟩ | j
    · have hwf := C.wf ⟨(t : ℕ) - 3 - n, by omega⟩
      have hrl := (Gate.ref_le_maxRef (C.gate ⟨(t : ℕ) - 3 - n, by omega⟩)).1 j k hg
      simp only [mapGate, Gate.maxRef]
      have hj : (j : ℕ) < n + ((t : ℕ) - 3 - n) := lt_of_le_of_lt hrl.1 hwf
      have hk : (k : ℕ) < n + ((t : ℕ) - 3 - n) := lt_of_le_of_lt hrl.2 hwf
      have hjr := forceRemapAux_lt σ hj
      have hkr := forceRemapAux_lt σ hk
      omega
    · have hwf := C.wf ⟨(t : ℕ) - 3 - n, by omega⟩
      have hrl := (Gate.ref_le_maxRef (C.gate ⟨(t : ℕ) - 3 - n, by omega⟩)).2 j hg
      simp only [mapGate, Gate.maxRef]
      have hj : (j : ℕ) < n + ((t : ℕ) - 3 - n) := lt_of_le_of_lt hrl hwf
      have hjr := forceRemapAux_lt σ hj
      omega

theorem _root_.PCP.Circuit.forceInputsGateFn_andDistinct (hn : 0 < n) (j k : Fin (C.numVars + n + 3))
    (hjk : forceInputsGateFn C σ t = Gate.andGate j k) : j ≠ k := by
  by_cases h0 : (t : ℕ) = 0
  · rw [forceInputsGateFn_zero C σ h0] at hjk
    cases hjk
  by_cases h1 : (t : ℕ) = 1
  · rw [forceInputsGateFn_one C σ h0 h1] at hjk
    injection hjk with hj hk
    rw [← hj, ← hk]
    intro he
    have := congrArg (fun x : Fin (C.numVars + n + 3) => (x : ℕ)) he
    simp at this
    omega
  by_cases h2 : (t : ℕ) = 2
  · rw [forceInputsGateFn_two C σ h0 h1 h2] at hjk
    cases hjk
  by_cases h3 : (t : ℕ) < 3 + n
  · rw [forceInputsGateFn_sub C σ h0 h1 h2 h3] at hjk
    split_ifs at hjk
  · rw [forceInputsGateFn_shift C σ h0 h1 h2 h3] at hjk
    rcases hg : C.gate ⟨(t : ℕ) - 3 - n, by omega⟩ with ⟨j0, k0⟩ | j0
    · rw [hg] at hjk
      simp only [mapGate, Gate.andGate.injEq] at hjk
      have hj0k0 : j0 ≠ k0 := C.andDistinct ⟨(t : ℕ) - 3 - n, by omega⟩ j0 k0 hg
      have hne : forceRemapAux σ (j0 : ℕ) ≠ forceRemapAux σ (k0 : ℕ) :=
        forceRemapAux_ne σ (fun he => hj0k0 (Fin.ext he))
      rw [← hjk.1, ← hjk.2]
      intro hcontra
      exact hne (congrArg (fun x : Fin (C.numVars + n + 3) => (x : ℕ)) hcontra)
    · rw [hg] at hjk
      simp [mapGate] at hjk

end ForceInputs

section ForceInputsMain

variable {n : ℕ} (C : Circuit n) (σ : Fin n → Option Bool) (hn : 0 < n)

/-- **Forcing some of `C`'s inputs to fixed constants.** The circuit has the same arity `n` and
`n + 3` more variables than `C`; see the module docstring for the construction.

It is `@[reducible]` so that `(C.forceInputs σ hn).numVars` and its unfolding
`C.numVars + n + 3` are interchangeable for `rw` and `simp`, which do not unfold semireducible
definitions. -/
@[reducible] noncomputable def _root_.PCP.Circuit.forceInputs : Circuit n where
  numVars := C.numVars + n + 3
  inputs_le := by omega
  gate := forceInputsGateFn C σ
  wf := fun t => forceInputsGateFn_wf C σ hn
  andDistinct := fun t j k hjk => forceInputsGateFn_andDistinct C σ hn j k hjk
  output := ⟨forceRemapAux σ (C.output : ℕ), by
    have := forceRemapAux_lt σ (v := C.numVars) C.output.isLt
    omega⟩

end ForceInputsMain

section ForceInputsCorrect

variable {n : ℕ} (C : Circuit n) (σ : Fin n → Option Bool) (hn : 0 < n)

/-- The number of variables of `Circuit.forceInputs`, as an explicit expression. -/
theorem _root_.PCP.Circuit.forceInputs_numVars : (C.forceInputs σ hn).numVars = C.numVars + n + 3 := rfl

theorem _root_.PCP.Circuit.forceInputs_value_zero (x : Fin n → Bool)
    (h0 : (0 : ℕ) < (C.forceInputs σ hn).numVars) :
    (C.forceInputs σ hn).value x ⟨0, h0⟩ = x ⟨0, hn⟩ :=
  Circuit.value_input (C.forceInputs σ hn) x ⟨0, h0⟩ hn

theorem _root_.PCP.Circuit.forceInputs_value_notX0 (x : Fin n → Bool)
    (hi : n < (C.forceInputs σ hn).numVars) :
    (C.forceInputs σ hn).value x ⟨n, hi⟩ = !(x ⟨0, hn⟩) := by
  have hnv := forceInputs_numVars C σ hn
  have ht : (0 : ℕ) < (C.forceInputs σ hn).numVars - n := by omega
  have htC : (0 : ℕ) < C.numVars + n + 3 - n := by omega
  have hie : n = n + (0 : ℕ) := by omega
  have hstep := Circuit.value_gate (C.forceInputs σ hn) x ⟨0, ht⟩ ⟨n, hi⟩ hie
  rw [hstep]
  have hbridge : (C.forceInputs σ hn).gate ⟨0, ht⟩ = forceInputsGateFn C σ ⟨0, htC⟩ := rfl
  have hgate : forceInputsGateFn C σ ⟨0, htC⟩ = Gate.notGate ⟨0, by omega⟩ :=
    forceInputsGateFn_zero C σ rfl
  rw [hbridge, hgate]
  simp only [Gate.eval]
  have h0 : (0 : ℕ) < (C.forceInputs σ hn).numVars := by omega
  have h0C : (0 : ℕ) < C.numVars + n + 3 := by omega
  have hbridge2 : (C.forceInputs σ hn).value x ⟨0, h0C⟩ =
      (C.forceInputs σ hn).value x ⟨0, h0⟩ := rfl
  rw [hbridge2, forceInputs_value_zero]

theorem _root_.PCP.Circuit.forceInputs_value_falseNode (x : Fin n → Bool)
    (hi : n + 1 < (C.forceInputs σ hn).numVars) :
    (C.forceInputs σ hn).value x ⟨n + 1, hi⟩ = false := by
  have hnv := forceInputs_numVars C σ hn
  have ht : (1 : ℕ) < (C.forceInputs σ hn).numVars - n := by omega
  have htC : (1 : ℕ) < C.numVars + n + 3 - n := by omega
  have hie : n + 1 = n + (1 : ℕ) := by omega
  have hstep := Circuit.value_gate (C.forceInputs σ hn) x ⟨1, ht⟩ ⟨n + 1, hi⟩ hie
  rw [hstep]
  have hbridge : (C.forceInputs σ hn).gate ⟨1, ht⟩ = forceInputsGateFn C σ ⟨1, htC⟩ := rfl
  have hgate : forceInputsGateFn C σ ⟨1, htC⟩ = Gate.andGate ⟨0, by omega⟩ ⟨n, by omega⟩ :=
    forceInputsGateFn_one C σ (t := ⟨1, htC⟩) (show (1 : ℕ) ≠ 0 by decide) rfl
  rw [hbridge, hgate]
  simp only [Gate.eval]
  have h0 : (0 : ℕ) < (C.forceInputs σ hn).numVars := by omega
  have hn' : n < (C.forceInputs σ hn).numVars := by omega
  have h0C : (0 : ℕ) < C.numVars + n + 3 := by omega
  have hnC : n < C.numVars + n + 3 := by omega
  have hbridge2 : ((C.forceInputs σ hn).value x ⟨0, h0C⟩ &&
      (C.forceInputs σ hn).value x ⟨n, hnC⟩) =
      ((C.forceInputs σ hn).value x ⟨0, h0⟩ && (C.forceInputs σ hn).value x ⟨n, hn'⟩) := rfl
  rw [hbridge2, forceInputs_value_notX0, forceInputs_value_zero]
  simp

theorem _root_.PCP.Circuit.forceInputs_value_trueNode (x : Fin n → Bool)
    (hi : n + 2 < (C.forceInputs σ hn).numVars) :
    (C.forceInputs σ hn).value x ⟨n + 2, hi⟩ = true := by
  have hnv := forceInputs_numVars C σ hn
  have ht : (2 : ℕ) < (C.forceInputs σ hn).numVars - n := by omega
  have htC : (2 : ℕ) < C.numVars + n + 3 - n := by omega
  have hie : n + 2 = n + (2 : ℕ) := by omega
  have hstep := Circuit.value_gate (C.forceInputs σ hn) x ⟨2, ht⟩ ⟨n + 2, hi⟩ hie
  rw [hstep]
  have hbridge : (C.forceInputs σ hn).gate ⟨2, ht⟩ = forceInputsGateFn C σ ⟨2, htC⟩ := rfl
  have hgate : forceInputsGateFn C σ ⟨2, htC⟩ = Gate.notGate ⟨n + 1, by omega⟩ :=
    forceInputsGateFn_two C σ (t := ⟨2, htC⟩)
      (show (2 : ℕ) ≠ 0 by decide) (show (2 : ℕ) ≠ 1 by decide) rfl
  rw [hbridge, hgate]
  simp only [Gate.eval]
  have hn1 : n + 1 < (C.forceInputs σ hn).numVars := by omega
  have hn1C : n + 1 < C.numVars + n + 3 := by omega
  have hbridge2 : (C.forceInputs σ hn).value x ⟨n + 1, hn1C⟩ =
      (C.forceInputs σ hn).value x ⟨n + 1, hn1⟩ := rfl
  rw [hbridge2, forceInputs_value_falseNode]
  rfl

/-- **Correctness at every index.** The value of `Circuit.forceInputs` at the remapped position
`forceRemapAux σ v` equals the value of `C` at `v` on the input `substOf σ x`. The proof is by
strong induction on `v`: an unforced input is read directly (`Circuit.value_input` on both sides),
a forced input lands on its substitution gate (`forceInputs_value_falseNode`/`_trueNode`), and an
original gate is evaluated on values given by the induction hypothesis at the earlier positions it
references (via `Gate.eval_congr`). -/
theorem _root_.PCP.Circuit.forceInputs_value_eq (x : Fin n → Bool) :
    ∀ v : ℕ, (hv : v < C.numVars) → (hvR : forceRemapAux σ v < C.numVars + n + 3) →
      (C.forceInputs σ hn).value x ⟨forceRemapAux σ v, hvR⟩ = C.value (substOf σ x) ⟨v, hv⟩ := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv hvR
  have hnv := forceInputs_numVars C σ hn
  by_cases hvn : v < n
  · by_cases hsome : (σ ⟨v, hvn⟩).isSome
    · -- forced input: lands on the dedicated substitution node.
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
      have hremap : forceRemapAux σ v = n + 3 + v := by
        unfold forceRemapAux
        rw [dite_eq_left hvn, ite_eq_left hsome]
      have ht : (3 + v : ℕ) < C.numVars + n + 3 - n := by omega
      have hi : n + 3 + v < C.numVars + n + 3 := by omega
      have hie : n + 3 + v = n + (3 + v) := by omega
      have hbridgeV : (C.forceInputs σ hn).value x ⟨forceRemapAux σ v, hvR⟩ =
          (C.forceInputs σ hn).value x ⟨n + 3 + v, hi⟩ :=
        congrArg (fun i => (C.forceInputs σ hn).value x i) (Fin.ext hremap)
      rw [hbridgeV]
      have hstep := Circuit.value_gate (C.forceInputs σ hn) x ⟨3 + v, ht⟩ ⟨n + 3 + v, hi⟩ hie
      rw [hstep]
      have hbridge : (C.forceInputs σ hn).gate ⟨3 + v, ht⟩ = forceInputsGateFn C σ ⟨3 + v, ht⟩ :=
        rfl
      have h3v0 : (3 + v : ℕ) ≠ 0 := by omega
      have h3v1 : (3 + v : ℕ) ≠ 1 := by omega
      have h3v2 : (3 + v : ℕ) ≠ 2 := by omega
      have h3vlt : (3 + v : ℕ) < 3 + n := by omega
      have hgate := forceInputsGateFn_sub C σ (t := ⟨3 + v, ht⟩) h3v0 h3v1 h3v2 h3vlt
      have h3v3 : (3 + v : ℕ) - 3 < n := by omega
      have hidxeq : (3 + v : ℕ) - 3 = v := by omega
      have hidx : (⟨(3 + v : ℕ) - 3, h3v3⟩ : Fin n) = ⟨v, hvn⟩ := Fin.ext hidxeq
      rw [hidx] at hgate
      have hn1 : n + 1 < (C.forceInputs σ hn).numVars := by omega
      have hn2 : n + 2 < (C.forceInputs σ hn).numVars := by omega
      have hrhs : C.value (substOf σ x) ⟨v, hv⟩ = b := by
        rw [Circuit.value_input C (substOf σ x) ⟨v, hv⟩ hvn]
        show substOf σ x ⟨v, hvn⟩ = b
        unfold substOf
        rw [hb]
        rfl
      rw [hbridge, hgate, hb, hrhs]
      cases b with
      | false =>
          rw [ite_eq_right (by decide : ¬ ((some false : Option Bool) = some true))]
          simp only [Gate.eval]
          show (!(C.forceInputs σ hn).value x ⟨n + 2, hn2⟩) = false
          rw [forceInputs_value_trueNode]
          rfl
      | true =>
          rw [ite_eq_left (rfl : (some true : Option Bool) = some true)]
          simp only [Gate.eval]
          show (!(C.forceInputs σ hn).value x ⟨n + 1, hn1⟩) = true
          rw [forceInputs_value_falseNode]
          rfl
    · -- unforced input: passes straight through.
      have hnone : σ ⟨v, hvn⟩ = none := Option.not_isSome_iff_eq_none.mp hsome
      have hremap : forceRemapAux σ v = v := by
        unfold forceRemapAux
        rw [dite_eq_left hvn, ite_eq_right hsome]
      have hvOpaque : v < (C.forceInputs σ hn).numVars := by omega
      have hbridgeV : (C.forceInputs σ hn).value x ⟨forceRemapAux σ v, hvR⟩ =
          (C.forceInputs σ hn).value x ⟨v, hvOpaque⟩ :=
        congrArg (fun i => (C.forceInputs σ hn).value x i) (Fin.ext hremap)
      rw [hbridgeV, Circuit.value_input (C.forceInputs σ hn) x ⟨v, hvOpaque⟩ hvn,
        Circuit.value_input C (substOf σ x) ⟨v, hv⟩ hvn]
      show x ⟨v, hvn⟩ = substOf σ x ⟨v, hvn⟩
      unfold substOf
      rw [hnone]
      rfl
  · -- original gate: evaluated on the values the induction hypothesis gives at its references.
    have hvn' : n ≤ v := by omega
    have hremap : forceRemapAux σ v = v + (n + 3) := by
      unfold forceRemapAux
      rw [dite_eq_right (by omega : ¬ v < n)]
    have ht : v - n < C.numVars - n := by omega
    have htC : v + 3 < C.numVars + n + 3 - n := by omega
    have hi : v + (n + 3) < C.numVars + n + 3 := by omega
    have hie : v + (n + 3) = n + (v + 3) := by omega
    have hbridgeV : (C.forceInputs σ hn).value x ⟨forceRemapAux σ v, hvR⟩ =
        (C.forceInputs σ hn).value x ⟨v + (n + 3), hi⟩ :=
      congrArg (fun i => (C.forceInputs σ hn).value x i) (Fin.ext hremap)
    rw [hbridgeV]
    have hstep := Circuit.value_gate (C.forceInputs σ hn) x ⟨v + 3, htC⟩ ⟨v + (n + 3), hi⟩ hie
    rw [hstep]
    have hbridge : (C.forceInputs σ hn).gate ⟨v + 3, htC⟩ =
        forceInputsGateFn C σ ⟨v + 3, htC⟩ := rfl
    have h0 : (v + 3 : ℕ) ≠ 0 := by omega
    have h1 : (v + 3 : ℕ) ≠ 1 := by omega
    have h2 : (v + 3 : ℕ) ≠ 2 := by omega
    have h3 : ¬ (v + 3 : ℕ) < 3 + n := by omega
    have hgate := forceInputsGateFn_shift C σ (t := ⟨v + 3, htC⟩) h0 h1 h2 h3
    have hidxb : (v + 3 : ℕ) - 3 - n < C.numVars - n := by omega
    have hidxeq : (v + 3 : ℕ) - 3 - n = v - n := by omega
    have hidx : (⟨(v + 3 : ℕ) - 3 - n, hidxb⟩ : Fin (C.numVars - n)) = ⟨v - n, ht⟩ :=
      Fin.ext hidxeq
    rw [hidx] at hgate
    rw [hbridge, hgate, eval_mapGate]
    have hvn'' : v = n + (v - n) := by omega
    have hvgate := Circuit.value_gate C (substOf σ x) ⟨v - n, ht⟩ ⟨v, hv⟩ hvn''
    rw [hvgate]
    apply Gate.eval_congr
    intro j hj
    have hjv : (j : ℕ) < v := by
      have hwf := C.wf ⟨v - n, ht⟩
      have hbnd : (j : ℕ) ≤ (C.gate ⟨v - n, ht⟩).maxRef := hj
      have hlt : (j : ℕ) < n + (v - n) := lt_of_le_of_lt hbnd hwf
      omega
    have hjR : forceRemapAux σ (j : ℕ) < C.numVars + n + 3 := by
      have := forceRemapAux_lt σ hjv
      omega
    exact ih (j : ℕ) hjv j.isLt hjR

/-- `Circuit.forceInputs` accepts `x` exactly when `C` accepts `substOf σ x`, the input with the
forced coordinates set to their bits. -/
theorem _root_.PCP.Circuit.forceInputs_satByInput (x : Fin n → Bool) :
    (C.forceInputs σ hn).satByInput x ↔ C.satByInput (substOf σ x) := by
  have hvR : forceRemapAux σ (C.output : ℕ) < C.numVars + n + 3 := by
    have := forceRemapAux_lt σ (v := C.numVars) C.output.isLt
    omega
  have heq := forceInputs_value_eq C σ hn x (C.output : ℕ) C.output.isLt hvR
  have houtEq : (C.forceInputs σ hn).output = ⟨forceRemapAux σ (C.output : ℕ), hvR⟩ := rfl
  show (C.forceInputs σ hn).value x (C.forceInputs σ hn).output = true ↔
    C.value (substOf σ x) C.output = true
  rw [houtEq, heq]

end ForceInputsCorrect

end
end PCP.BGHSV05
