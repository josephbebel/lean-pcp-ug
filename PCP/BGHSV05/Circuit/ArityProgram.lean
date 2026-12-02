import PCP.BGHSV05.Circuit.RawSplice
import PCP.HPS.CircuitOfPredicate

/-!
# Straight-line programs for conjunctions of bounded-arity checks: building blocks

A verifier whose local acceptance predicate is a conjunction of `m` checks, each reading a fixed
`k`-tuple of the local view's coordinates, has a decision circuit of size `O(m)` as soon as `k` is
a constant: each check is realized by its own DNF program (`PCP.HPS.exists_circuit_of_predicate`,
`2 ^ k * (k + 2) + k + 3` gates) spliced in along the wire map that names its coordinates, and the
outputs are chained by one `and` gate apiece. This file contains the pieces of that chain:

* `PCP.BGHSV05.trueSeed`: the three-gate program whose output is the constant `true`.
* `PCP.BGHSV05.andGadget`: the one-gate program computing the `and` of its two inputs.
* facts about the DNF program `PCP.HPS.DnfCircuit.prog` (its gate count and output) and about
  `splice`.
* `PCP.BGHSV05.wireOf`: the wire map naming the coordinates a check reads.

The steps and the whole chain are `conjStep` (`PCP.BGHSV05.Circuit.ArityConjunction`) and
`conjProgram` (`PCP.BGHSV05.Circuit.ArityPresentation`). The selector of each check must be
injective; a check that reads one coordinate twice is a check of smaller arity, so this costs no
generality.
-/

namespace PCP.BGHSV05
section
open PCP.HPS

noncomputable section

/-! ## The constant-`true` seed -/

/-- The three-gate program `¬x₀`, `x₀ ∧ ¬x₀`, `¬(x₀ ∧ ¬x₀)`, whose output is `true`. -/
def trueSeed (K : ℕ) (hK : 0 < K) : RawProgram K where
  numGates := 3
  gate := fun t => match t with
    | 0 => .not 0
    | 1 => .and 0 K
    | _ => .not (K + 1)
  wf := by
    intro t ht
    interval_cases t <;> show RawGate.maxRef _ < _ <;> simp only [RawGate.maxRef] <;> omega
  andDistinct := by
    intro t a b ht hg
    interval_cases t
    · simp at hg
    · simp only [RawGate.and.injEq] at hg
      omega
    · simp at hg
  out := K + 2
  out_lt := by omega

theorem trueSeed_val (K : ℕ) (hK : 0 < K) (inp : Fin K → Bool) :
    (trueSeed K hK).val inp (trueSeed K hK).out = true := by
  have h0 : (trueSeed K hK).val inp (K + 0) = !(inp ⟨0, hK⟩) := by
    rw [(trueSeed K hK).val_not inp (by norm_num : (0 : ℕ) < 3) rfl,
      (trueSeed K hK).val_input inp hK]
  have h1 : (trueSeed K hK).val inp (K + 1) = false := by
    rw [(trueSeed K hK).val_and inp (by norm_num : (1 : ℕ) < 3) rfl,
      show (trueSeed K hK).val inp 0 = inp ⟨0, hK⟩ from (trueSeed K hK).val_input inp hK,
      show (trueSeed K hK).val inp K = !(inp ⟨0, hK⟩) from h0]
    cases inp ⟨0, hK⟩ <;> rfl
  show (trueSeed K hK).val inp (K + 2) = true
  rw [(trueSeed K hK).val_not inp (by norm_num : (2 : ℕ) < 3) rfl, h1]
  rfl

/-! ## The two-input `and` gadget -/

/-- The one-gate program computing the conjunction of its two inputs. -/
def andGadget : RawProgram 2 where
  numGates := 1
  gate := fun _ => .and 0 1
  wf := by intro t ht; simp only [RawGate.maxRef]; omega
  andDistinct := by intro t a b _ hg; simp only [RawGate.and.injEq] at hg; omega
  out := 2
  out_lt := by omega

theorem andGadget_val (inp : Fin 2 → Bool) :
    andGadget.val inp andGadget.out = (inp 0 && inp 1) := by
  show andGadget.val inp (2 + 0) = _
  rw [andGadget.val_and inp (by norm_num : (0 : ℕ) < 1) rfl,
    show andGadget.val inp 0 = inp 0 from andGadget.val_input inp (by norm_num),
    show andGadget.val inp 1 = inp 1 from andGadget.val_input inp (by norm_num)]

/-! ## Splicing in one check -/

/-- The output of a spliced program whose inner output is a gate lies above the outer program. -/
theorem splice_out_ge {N n : ℕ} (p : RawProgram N) (q : RawProgram n) (w : ℕ → ℕ) (hw hinj)
    (hq : n ≤ q.out) : N + p.numGates ≤ (splice p q w hw hinj).out := by
  show N + p.numGates ≤ relocRef n (N + p.numGates) w q.out
  simp [relocRef, Nat.not_lt.mpr hq]

/-- The DNF program's output is a gate, not an input. -/
theorem prog_out_ge {k : ℕ} (hk : 0 < k) (P : (Fin k → Bool) → Bool) :
    k ≤ (DnfCircuit.prog hk P).out := by
  show k ≤ DnfCircuit.rowBase k (2 ^ k)
  unfold DnfCircuit.rowBase
  omega

theorem prog_numGates {k : ℕ} (hk : 0 < k) (P : (Fin k → Bool) → Bool) :
    (DnfCircuit.prog hk P).numGates = 2 ^ k * (k + 2) + k + 3 := by
  show DnfCircuit.gateCount k = _
  unfold DnfCircuit.gateCount DnfCircuit.rowGateCount
  omega

/-- The DNF program's output variable carries the predicate's value. -/
theorem prog_val_out {k : ℕ} (hk : 0 < k) (P : (Fin k → Bool) → Bool) (inp : Fin k → Bool) :
    (DnfCircuit.prog hk P).val inp (DnfCircuit.prog hk P).out = P inp :=
  Bool.eq_iff_iff.mpr
    (((DnfCircuit.prog hk P).satByInput_toCircuit inp).symm.trans
      (DnfCircuit.satByInput_prog_iff hk P inp))

/-- The wire map naming the coordinates a check reads: wire `v < k` goes to coordinate `s v`, and
every other wire to `0`. -/
def wireOf {K k : ℕ} (s : Fin k → Fin K) : ℕ → ℕ :=
  fun v => if h : v < k then (s ⟨v, h⟩ : ℕ) else 0

theorem wireOf_lt {K k : ℕ} (s : Fin k → Fin K) {v : ℕ} (hv : v < k) : wireOf s v < K := by
  simp only [wireOf, hv, ↓reduceDIte]
  exact (s ⟨v, hv⟩).2

theorem wireOf_injOn {K k : ℕ} {s : Fin k → Fin K} (hs : Function.Injective s) :
    ∀ u v, u < k → v < k → u ≠ v → wireOf s u ≠ wireOf s v := by
  intro u v hu hv huv hne
  simp only [wireOf, hu, hv, ↓reduceDIte] at hne
  exact huv (congrArg Fin.val (hs (Fin.ext hne)))

end

end
end PCP.BGHSV05
