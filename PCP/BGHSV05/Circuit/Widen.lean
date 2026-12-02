import PCP.BGHSV05.Circuit.Presentation
import PCP.HPS.RawProgram

/-!
# Widening a circuit's input-wire block

`PCP.BGHSV05.Theorem26.RepetitionCircuitValue` presents the repetition-coded version of a `K`-bit
language as a Circuit Value instance whose input wires are all `n` coordinates of the code. The
composite circuit has to run the language's own circuit, which has only `K` input wires, on the
first `K` of those `n` wires. Since a `PCP.Circuit`'s gate variables are numbered after its input
wires, this is a re-indexing: input references stay where they are, gate references shift by
`n - K`. This file defines that re-indexing.

* `widenRef`: the variable re-indexing, with its injectivity and monotonicity.
* `widenProgram`: the original circuit, read as a `PCP.RawProgram n`.
* `widenProgram_val`: every variable of the original circuit keeps its value, at the re-indexed
  position. In particular (`widenProgram_val_out`, `widenProgram_val_out_eq_true`) the widened
  program's output is the original circuit's output on the first `K` inputs.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## The variable re-indexing -/

/-- Re-index a variable when the input-wire block grows from `K` to `K + d`: input wires stay put,
gate variables shift by `d`. -/
def widenRef (K d v : ℕ) : ℕ := if v < K then v else v + d

theorem widenRef_of_lt {K d v : ℕ} (h : v < K) : widenRef K d v = v := by
  simp [widenRef, h]

theorem widenRef_of_ge {K d v : ℕ} (h : K ≤ v) : widenRef K d v = v + d := by
  simp [widenRef, Nat.not_lt.mpr h]

theorem widenRef_injective (K d : ℕ) : Function.Injective (widenRef K d) := by
  intro a b h
  unfold widenRef at h
  split_ifs at h <;> omega

theorem widenRef_lt_add {K d v b : ℕ} (h : v < K + b) : widenRef K d v < K + d + b := by
  unfold widenRef
  split_ifs <;> omega

theorem widenRef_max (K d a b : ℕ) :
    max (widenRef K d a) (widenRef K d b) = widenRef K d (max a b) := by
  unfold widenRef
  split_ifs <;> omega

/-- Re-index every reference of a gate. -/
def widenRawGate (K d : ℕ) {m : ℕ} : Gate m → RawGate
  | .andGate j k => .and (widenRef K d j) (widenRef K d k)
  | .notGate j => .not (widenRef K d j)

@[simp] theorem maxRef_widenRawGate (K d : ℕ) {m : ℕ} (g : Gate m) :
    (widenRawGate K d g).maxRef = widenRef K d g.maxRef := by
  cases g <;> simp [widenRawGate, RawGate.maxRef, Gate.maxRef, widenRef_max]

/-! ## The widened program -/

variable {K G n : ℕ}

/-- Every `t < G` is a gate index of `C`, i.e. `t < C.numVars - K`. -/
theorem widen_gate_index (C : Circuit K) (hnum : C.numVars = K + G) {t : ℕ} (h : t < G) :
    t < C.numVars - K := by omega

/-- **The original circuit, read as a straight-line program on `n ≥ K` input wires.** -/
def widenProgram (C : Circuit K) (hnum : C.numVars = K + G) (n : ℕ) (hKn : K ≤ n) :
    RawProgram n where
  numGates := G
  gate := fun t =>
    if h : t < G then widenRawGate K (n - K) (C.gate ⟨t, widen_gate_index C hnum h⟩)
    else .not 0
  wf := by
    intro t ht
    rw [dite_eq_left ht, maxRef_widenRawGate]
    have hC := C.wf ⟨t, widen_gate_index C hnum ht⟩
    have hval : ((⟨t, widen_gate_index C hnum ht⟩ : Fin (C.numVars - K)) : ℕ) = t := rfl
    rw [hval] at hC
    have hlt := widenRef_lt_add (d := n - K) hC
    have hn : K + (n - K) = n := by omega
    omega
  andDistinct := by
    intro t a b ht hg
    rw [dite_eq_left ht] at hg
    cases hC : C.gate ⟨t, widen_gate_index C hnum ht⟩ with
    | andGate j k =>
        rw [hC] at hg
        simp only [widenRawGate, RawGate.and.injEq] at hg
        have hjk : j ≠ k := C.andDistinct _ j k hC
        obtain ⟨ha, hb⟩ := hg
        subst ha
        subst hb
        exact fun h => hjk (Fin.ext (widenRef_injective K (n - K) h))
    | notGate j => rw [hC] at hg; simp [widenRawGate] at hg
  out := widenRef K (n - K) C.output
  out_lt := by
    have h := C.output.2
    have := widenRef_lt_add (K := K) (d := n - K) (v := (C.output : ℕ)) (b := G) (by omega)
    omega

@[simp] theorem widenProgram_numGates (C : Circuit K) (hnum : C.numVars = K + G) (n : ℕ)
    (hKn : K ≤ n) : (widenProgram C hnum n hKn).numGates = G := rfl

theorem widenProgram_gate (C : Circuit K) (hnum : C.numVars = K + G) (n : ℕ) (hKn : K ≤ n)
    {t : ℕ} (ht : t < G) :
    (widenProgram C hnum n hKn).gate t =
      widenRawGate K (n - K) (C.gate ⟨t, widen_gate_index C hnum ht⟩) := dite_eq_left ht

/-! ## The widened program computes the original values -/

/-- **Every variable of the original circuit keeps its value at the re-indexed position.** -/
theorem widenProgram_val (C : Circuit K) (hnum : C.numVars = K + G) (n : ℕ) (hKn : K ≤ n)
    (z : Fin n → Bool) :
    ∀ v : ℕ, ∀ hv : v < C.numVars,
      (widenProgram C hnum n hKn).val z (widenRef K (n - K) v) =
        C.value (fun i : Fin K => z (Fin.castLE hKn i)) ⟨v, hv⟩ := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases hlt : v < K
    · rw [widenRef_of_lt hlt, (widenProgram C hnum n hKn).val_input z (lt_of_lt_of_le hlt hKn),
        Circuit.value_input C _ ⟨v, hv⟩ hlt]
      exact congrArg z (Fin.ext rfl)
    · have hKv : K ≤ v := Nat.not_lt.mp hlt
      have ht : v - K < G := by omega
      have hidx : ((⟨v - K, widen_gate_index C hnum ht⟩ : Fin (C.numVars - K)) : ℕ) = v - K := rfl
      have hmax : (C.gate ⟨v - K, widen_gate_index C hnum ht⟩).maxRef < v := by
        have hCwf := C.wf ⟨v - K, widen_gate_index C hnum ht⟩
        rw [hidx] at hCwf
        omega
      have hw : widenRef K (n - K) v = n + (v - K) := by rw [widenRef_of_ge hKv]; omega
      rw [hw, Circuit.value_gate C _ ⟨v - K, widen_gate_index C hnum ht⟩ ⟨v, hv⟩
        (show v = K + (v - K) by omega)]
      cases hg : C.gate ⟨v - K, widen_gate_index C hnum ht⟩ with
      | andGate j k =>
          have hgr : (widenProgram C hnum n hKn).gate (v - K) =
              .and (widenRef K (n - K) j) (widenRef K (n - K) k) := by
            rw [widenProgram_gate C hnum n hKn ht, hg]; rfl
          have hjv : (j : ℕ) < v := by
            rw [hg] at hmax; exact lt_of_le_of_lt (le_max_left _ _) hmax
          have hkv : (k : ℕ) < v := by
            rw [hg] at hmax; exact lt_of_le_of_lt (le_max_right _ _) hmax
          rw [(widenProgram C hnum n hKn).val_and z ht hgr, ih _ hjv j.2, ih _ hkv k.2]
          simp [Gate.eval]
      | notGate j =>
          have hgr : (widenProgram C hnum n hKn).gate (v - K) =
              .not (widenRef K (n - K) j) := by
            rw [widenProgram_gate C hnum n hKn ht, hg]; rfl
          have hjv : (j : ℕ) < v := by rw [hg] at hmax; exact hmax
          rw [(widenProgram C hnum n hKn).val_not z ht hgr, ih _ hjv j.2]
          simp [Gate.eval]

/-- The widened program's output is the original circuit's output on the first `K` inputs. -/
theorem widenProgram_val_out (C : Circuit K) (hnum : C.numVars = K + G) (n : ℕ) (hKn : K ≤ n)
    (z : Fin n → Bool) :
    (widenProgram C hnum n hKn).val z (widenProgram C hnum n hKn).out =
      C.value (fun i : Fin K => z (Fin.castLE hKn i)) C.output :=
  widenProgram_val C hnum n hKn z (C.output : ℕ) C.output.2

/-- **The widened program decides what the original circuit decides.** -/
theorem widenProgram_val_out_eq_true (C : Circuit K) (hnum : C.numVars = K + G) (n : ℕ)
    (hKn : K ≤ n) (z : Fin n → Bool) :
    (widenProgram C hnum n hKn).val z (widenProgram C hnum n hKn).out = true ↔
      C.satByInput fun i : Fin K => z (Fin.castLE hKn i) := by
  rw [widenProgram_val_out]
  exact Iff.rfl

end

end
end PCP.BGHSV05
