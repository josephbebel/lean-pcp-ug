import PCP.BGHSV05.Circuit.Presentation

/-!
# Padding a circuit presentation to a canonical gate count

`LinearCircuitPresented cIn X K L` only places the gate count of the presenting circuits in the
interval `[K, cIn·K]`. The proof length, query count and randomness of the Main Construct of
Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and
Applications to Coding* (BGHSV04a) depend on the gate count of the circuit it is applied to, so to obtain parameters that
depend on `K` alone the presentation is first padded to the gate count `cIn·K`.

A straight-line program can be extended by trailing dummy gates without changing the value of any
earlier variable, in particular of its output, so a presentation with `gates` gates is also a
presentation with any `gates' ≥ gates` gates.

* `padCircuit`: append `e` dummy `¬x₀` gates to a straight-line program.
* `padCircuit_value`: every variable of the original program keeps its value.
* `CircuitPresentation.padGates`: the presentation with the larger gate count.
* `exists_canonicalCircuitPresentation`: every `LinearCircuitPresented cIn` language has a
  presentation with exactly `cIn·K` gates.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## Widening a gate -/

/-- Re-read a gate over a larger variable-index type. -/
def widenGate {m m' : ℕ} (h : m ≤ m') : Gate m → Gate m'
  | .andGate j k => .andGate (Fin.castLE h j) (Fin.castLE h k)
  | .notGate j => .notGate (Fin.castLE h j)

@[simp] theorem maxRef_widenGate {m m' : ℕ} (h : m ≤ m') (g : Gate m) :
    (widenGate h g).maxRef = g.maxRef := by
  cases g <;> simp [widenGate, Gate.maxRef]

theorem eval_widenGate {m m' : ℕ} (h : m ≤ m') (g : Gate m) (vals : Fin m' → Bool) :
    (widenGate h g).eval vals = g.eval fun r => vals (Fin.castLE h r) := by
  cases g <;> simp [widenGate, Gate.eval]

/-- A widened gate is an `andGate` only if the original one was, with the same operands. -/
theorem widenGate_eq_andGate {m m' : ℕ} (h : m ≤ m') {g : Gate m} {j k : Fin m'}
    (hg : widenGate h g = .andGate j k) :
    ∃ j' k' : Fin m, g = .andGate j' k' ∧ j = Fin.castLE h j' ∧ k = Fin.castLE h k' := by
  cases g with
  | andGate j' k' =>
      simp only [widenGate, Gate.andGate.injEq] at hg
      exact ⟨j', k', rfl, hg.1.symm, hg.2.symm⟩
  | notGate j' => simp [widenGate] at hg

/-- Gate evaluation only depends on the values below the gate's reference bound. -/
theorem eval_congr_of_lt {m : ℕ} (g : Gate m) (b : ℕ) (hb : g.maxRef < b) (f f' : Fin m → Bool)
    (h : ∀ r : Fin m, (r : ℕ) < b → f r = f' r) : g.eval f = g.eval f' := by
  cases g with
  | andGate j k =>
      have hj := h j (lt_of_le_of_lt (le_max_left _ _) hb)
      have hk := h k (lt_of_le_of_lt (le_max_right _ _) hb)
      simp [Gate.eval, hj, hk]
  | notGate j => simp [Gate.eval, h j hb]

/-! ## Padding a straight-line program -/

variable {n : ℕ}

/-- **Append `e` dummy gates to a straight-line program.**

Each dummy gate is `¬x₀`, which is well-formed because it refers to variable `0` and `0 < n`. The
output variable and every original gate are unchanged. -/
def padCircuit (C : Circuit n) (hn : 0 < n) (e : ℕ) : Circuit n where
  numVars := C.numVars + e
  inputs_le := le_trans C.inputs_le (Nat.le_add_right _ _)
  gate := fun t =>
    if ht : (t : ℕ) < C.numVars - n then
      widenGate (Nat.le_add_right _ _) (C.gate ⟨t, ht⟩)
    else
      .notGate ⟨0, by have := C.inputs_le; omega⟩
  wf := by
    intro t
    by_cases ht : (t : ℕ) < C.numVars - n
    · have hw := C.wf ⟨t, ht⟩
      rw [dite_eq_left ht, maxRef_widenGate]
      exact hw
    · rw [dite_eq_right ht]
      simp only [Gate.maxRef]
      omega
  andDistinct := by
    intro t j k hjk
    by_cases ht : (t : ℕ) < C.numVars - n
    · rw [dite_eq_left ht] at hjk
      obtain ⟨j', k', hg, hj, hk⟩ := widenGate_eq_andGate _ hjk
      have hne := C.andDistinct ⟨t, ht⟩ j' k' hg
      subst hj; subst hk
      exact fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
    · rw [dite_eq_right ht] at hjk
      simp at hjk
  output := Fin.castLE (Nat.le_add_right _ _) C.output

@[simp] theorem padCircuit_numVars (C : Circuit n) (hn : 0 < n) (e : ℕ) :
    (padCircuit C hn e).numVars = C.numVars + e := rfl

theorem padCircuit_gate_lt (C : Circuit n) (hn : 0 < n) (e t : ℕ)
    (ht' : t < (padCircuit C hn e).numVars - n) (ht : t < C.numVars - n)
    (h : C.numVars ≤ (padCircuit C hn e).numVars) :
    (padCircuit C hn e).gate ⟨t, ht'⟩ = widenGate h (C.gate ⟨t, ht⟩) :=
  dite_eq_left ht

/-- **Padding does not change the value of any original variable.** -/
theorem padCircuit_value (C : Circuit n) (hn : 0 < n) (e : ℕ) (inp : Fin n → Bool) :
    ∀ v : ℕ, ∀ (hv : v < C.numVars) (hv' : v < (padCircuit C hn e).numVars),
      (padCircuit C hn e).value inp ⟨v, hv'⟩ = C.value inp ⟨v, hv⟩ := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv hv'
    by_cases hlt : v < n
    · rw [Circuit.value_input _ _ _ hlt, Circuit.value_input _ _ _ hlt]
    · have ht : v - n < C.numVars - n := by omega
      have ht' : v - n < (padCircuit C hn e).numVars - n := by
        rw [padCircuit_numVars]; omega
      have hi : ((⟨v, hv⟩ : Fin C.numVars) : ℕ) = n + (v - n) := by simp; omega
      have hi' : ((⟨v, hv'⟩ : Fin (padCircuit C hn e).numVars) : ℕ) = n + (v - n) := by
        simp; omega
      rw [Circuit.value_gate _ _ ⟨v - n, ht'⟩ _ hi', Circuit.value_gate _ _ ⟨v - n, ht⟩ _ hi,
        padCircuit_gate_lt C hn e (v - n) ht' ht (by rw [padCircuit_numVars]; omega),
        eval_widenGate]
      have hw : (C.gate ⟨v - n, ht⟩).maxRef < v := by
        have := C.wf ⟨v - n, ht⟩
        simp only [] at this
        omega
      refine eval_congr_of_lt _ v hw _ _ ?_
      intro r hr
      have hrpad : (r : ℕ) < (padCircuit C hn e).numVars := by
        rw [padCircuit_numVars]; omega
      have hstep := ih (r : ℕ) hr r.2 hrpad
      exact hstep

/-- **Padding preserves satisfaction.** -/
theorem padCircuit_satByInput (C : Circuit n) (hn : 0 < n) (e : ℕ) (inp : Fin n → Bool) :
    (padCircuit C hn e).satByInput inp ↔ C.satByInput inp := by
  unfold Circuit.satByInput
  have hout : (padCircuit C hn e).output =
      ⟨(C.output : ℕ), by rw [padCircuit_numVars]; omega⟩ := rfl
  rw [hout, padCircuit_value C hn e inp (C.output : ℕ) C.output.2]

/-! ## Padding a circuit presentation -/

/-- A circuit presentation with `gates` gates gives one with any larger number `gates'` of
gates. -/
def CircuitPresentation.padGates {X : Type} {K gates gates' : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} (P : CircuitPresentation X K gates L) (hK : 0 < K)
    (hle : gates ≤ gates') : CircuitPresentation X K gates' L where
  circuit := fun x => padCircuit (P.circuit x) hK (gates' - gates)
  numVars_eq := fun x => by
    have h := P.numVars_eq x
    rw [padCircuit_numVars, h]
    omega
  decides := fun x y => (P.decides x y).trans (padCircuit_satByInput _ _ _ _).symm

/-- **Every linearly presented language has a presentation with exactly `cIn·K` gates.**

So the Main Construct can be applied at one gate count for every language of implicit-input
length `K`, whatever the gate count of the given presentation. -/
theorem exists_canonicalCircuitPresentation {cIn : ℕ} {X : Type} {K : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} (hK : 0 < K) (h : LinearCircuitPresented cIn X K L) :
    Nonempty (CircuitPresentation X K (cIn * K) L) := by
  obtain ⟨gates, hKg, hgc, ⟨P⟩⟩ := h
  exact ⟨P.padGates hK hgc⟩

end

end
end PCP.BGHSV05
