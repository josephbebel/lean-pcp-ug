import PCP.HPS.RawProgram

/-!
# Splicing a straight-line program into another along a wire map

`PCP.HPS.CircuitOfPredicate` realizes a Boolean predicate on `k` bits as a `PCP.RawProgram k`,
reading its `k` arguments at the input variables `0, …, k-1`. To assemble a decision circuit for a
verifier whose local predicate is a conjunction of many small checks, each of those small programs
has to be run on `k` chosen wires of a larger program. This file provides that substitution.

* `PCP.BGHSV05.relocRef` / `relocGate`: re-address one instruction of the inner program: an input
  reference `v < n` is sent through the wire map `w`, a gate reference is shifted to start at
  `base`.
* `PCP.BGHSV05.splice`: the outer program with the relocated inner gates appended, its output the
  relocated inner output.
* `splice_val_outer`, `splice_val_inner`: the outer program's variables keep their values, and the
  inner program's variables take the values they would take on the arguments read off the wires.

The wire map must be injective on the inner inputs (`hinj`); otherwise the relocation could
identify the two operands of an `and` gate, which `PCP.RawProgram.andDistinct` forbids.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-- Re-address a variable reference `v` of a program on `n` inputs: an input `v < n` goes to the
wire `w v`, and gate `n + j` goes to `base + j`. -/
def relocRef (n base : ℕ) (w : ℕ → ℕ) (v : ℕ) : ℕ :=
  if v < n then w v else base + (v - n)

/-- Re-address a raw instruction of a program on `n` inputs. -/
def relocGate (n base : ℕ) (w : ℕ → ℕ) : RawGate → RawGate
  | .and a b => .and (relocRef n base w a) (relocRef n base w b)
  | .not a => .not (relocRef n base w a)

theorem relocRef_lt {n base s : ℕ} {w : ℕ → ℕ} (hw : ∀ v, v < n → w v < base) {v : ℕ}
    (hv : v < n + s) : relocRef n base w v < base + s := by
  unfold relocRef
  split
  · next h => exact lt_of_lt_of_le (hw v h) (Nat.le_add_right _ _)
  · next h => omega

theorem maxRef_relocGate {n base s : ℕ} {w : ℕ → ℕ} (g : RawGate) (hg : g.maxRef < n + s)
    (hw : ∀ v, v < n → w v < base) : (relocGate n base w g).maxRef < base + s := by
  cases g with
  | and a b =>
      have ha : a < n + s := lt_of_le_of_lt (le_max_left a b) hg
      have hb : b < n + s := lt_of_le_of_lt (le_max_right a b) hg
      simp only [relocGate, RawGate.maxRef, max_lt_iff]
      exact ⟨relocRef_lt hw ha, relocRef_lt hw hb⟩
  | not a =>
      simp only [relocGate, RawGate.maxRef] at hg ⊢
      exact relocRef_lt hw hg

/-- Relocation keeps the two operands of an `and` gate apart. -/
theorem relocRef_ne {n base : ℕ} {w : ℕ → ℕ} (hw : ∀ v, v < n → w v < base)
    (hinj : ∀ u v, u < n → v < n → u ≠ v → w u ≠ w v) {a b : ℕ} (hab : a ≠ b) :
    relocRef n base w a ≠ relocRef n base w b := by
  unfold relocRef
  by_cases ha : a < n <;> by_cases hb : b < n <;> simp only [ha, hb, ↓reduceIte]
  · exact hinj a b ha hb hab
  · exact Nat.ne_of_lt (lt_of_lt_of_le (hw a ha) (Nat.le_add_right _ _))
  · exact Nat.ne_of_gt (lt_of_lt_of_le (hw b hb) (Nat.le_add_right _ _))
  · omega

/-- The relocated `and` instruction, unfolded. -/
theorem relocGate_and {n base : ℕ} {w : ℕ → ℕ} {g : RawGate} {a b : ℕ} (hg : g = .and a b) :
    relocGate n base w g = .and (relocRef n base w a) (relocRef n base w b) := by
  subst hg; rfl

/-- The relocated `not` instruction, unfolded. -/
theorem relocGate_not {n base : ℕ} {w : ℕ → ℕ} {g : RawGate} {a : ℕ} (hg : g = .not a) :
    relocGate n base w g = .not (relocRef n base w a) := by
  subst hg; rfl

/-- A relocated instruction is an `and` only if the original one was. -/
theorem eq_and_of_relocGate {n base : ℕ} {w : ℕ → ℕ} {g : RawGate} {a b : ℕ}
    (hg : relocGate n base w g = .and a b) :
    ∃ a' b', g = .and a' b' ∧ a = relocRef n base w a' ∧ b = relocRef n base w b' := by
  cases g with
  | and a' b' =>
      refine ⟨a', b', rfl, ?_, ?_⟩ <;> · simp only [relocGate, RawGate.and.injEq] at hg; omega
  | not a' => simp [relocGate] at hg

variable {N n : ℕ}

/-- **Splice the program `q` into `p`, reading `q`'s arguments off the wires `w`.**

The gates of `p` are kept verbatim and the relocated gates of `q` are appended; the output is `q`'s
output, relocated. The wire map must land inside `p`'s variables (`hw`) and be injective on `q`'s
inputs (`hinj`), the latter so that relocation cannot merge the two operands of an `and` gate. -/
def splice (p : RawProgram N) (q : RawProgram n) (w : ℕ → ℕ)
    (hw : ∀ v, v < n → w v < N + p.numGates)
    (hinj : ∀ u v, u < n → v < n → u ≠ v → w u ≠ w v) : RawProgram N where
  numGates := p.numGates + q.numGates
  gate := fun t =>
    if t < p.numGates then p.gate t
    else relocGate n (N + p.numGates) w (q.gate (t - p.numGates))
  wf := by
    intro t ht
    by_cases h : t < p.numGates
    · simpa [h] using p.wf t h
    · simp only [h, ↓reduceIte]
      have hs : t - p.numGates < q.numGates := by omega
      have hb := maxRef_relocGate (base := N + p.numGates) (s := t - p.numGates)
        (q.gate (t - p.numGates)) (q.wf _ hs) hw
      omega
  andDistinct := by
    intro t a b ht hg
    by_cases h : t < p.numGates
    · exact p.andDistinct t a b h (by simpa [h] using hg)
    · simp only [h, ↓reduceIte] at hg
      obtain ⟨a', b', hg', ha, hb⟩ := eq_and_of_relocGate hg
      have hs : t - p.numGates < q.numGates := by omega
      have hne := q.andDistinct _ a' b' hs hg'
      subst ha; subst hb
      exact relocRef_ne hw hinj hne
  out := relocRef n (N + p.numGates) w q.out
  out_lt := by
    have hb := relocRef_lt (base := N + p.numGates) (s := q.numGates) hw q.out_lt
    omega

@[simp] theorem splice_numGates (p : RawProgram N) (q : RawProgram n) (w : ℕ → ℕ) (hw hinj) :
    (splice p q w hw hinj).numGates = p.numGates + q.numGates := rfl

theorem splice_gate_lt (p : RawProgram N) (q : RawProgram n) (w : ℕ → ℕ) (hw hinj) {t : ℕ}
    (ht : t < p.numGates) : (splice p q w hw hinj).gate t = p.gate t := by
  show (if t < p.numGates then _ else _) = _
  simp [ht]

theorem splice_gate_ge (p : RawProgram N) (q : RawProgram n) (w : ℕ → ℕ) (hw hinj) (s : ℕ) :
    (splice p q w hw hinj).gate (p.numGates + s)
      = relocGate n (N + p.numGates) w (q.gate s) := by
  have h : ¬ (p.numGates + s < p.numGates) := by omega
  show (if p.numGates + s < p.numGates then _ else _) = _
  simp [h]

/-- **Splicing does not change the value of any variable of the outer program.** -/
theorem splice_val_outer (p : RawProgram N) (q : RawProgram n) (w : ℕ → ℕ) (hw hinj)
    (inp : Fin N → Bool) :
    ∀ v, v < N + p.numGates → (splice p q w hw hinj).val inp v = p.val inp v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    have hnum : (splice p q w hw hinj).numGates = p.numGates + q.numGates := rfl
    by_cases hlt : v < N
    · rw [(splice p q w hw hinj).val_input inp hlt, p.val_input inp hlt]
    · have ht : v - N < p.numGates := by omega
      have hmax := p.wf (v - N) ht
      have hgp : (splice p q w hw hinj).gate (v - N) = p.gate (v - N) :=
        splice_gate_lt p q w hw hinj ht
      rw [show v = N + (v - N) by omega]
      cases hg : p.gate (v - N) with
      | and a b =>
          rw [hg] at hmax
          have ha : a < N + (v - N) := lt_of_le_of_lt (le_max_left a b) hmax
          have hb : b < N + (v - N) := lt_of_le_of_lt (le_max_right a b) hmax
          rw [(splice p q w hw hinj).val_and inp (by omega) (hgp.trans hg),
            p.val_and inp ht hg, ih a (by omega) (by omega), ih b (by omega) (by omega)]
      | not a =>
          rw [hg] at hmax
          have ha : a < N + (v - N) := hmax
          rw [(splice p q w hw hinj).val_not inp (by omega) (hgp.trans hg),
            p.val_not inp ht hg, ih a (by omega) (by omega)]

/-- **The spliced copy of `q` computes what `q` computes on the values read off the wires.** -/
theorem splice_val_inner (p : RawProgram N) (q : RawProgram n) (w : ℕ → ℕ) (hw hinj)
    (inp : Fin N → Bool) :
    ∀ v, v < n + q.numGates →
      (splice p q w hw hinj).val inp (relocRef n (N + p.numGates) w v)
        = q.val (fun i : Fin n => p.val inp (w i)) v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    have hnum : (splice p q w hw hinj).numGates = p.numGates + q.numGates := rfl
    by_cases hlt : v < n
    · rw [show relocRef n (N + p.numGates) w v = w v by simp [relocRef, hlt],
        splice_val_outer p q w hw hinj inp _ (hw v hlt), q.val_input _ hlt]
    · have hs : v - n < q.numGates := by omega
      have hmax := q.wf (v - n) hs
      have hrel : relocRef n (N + p.numGates) w v = N + (p.numGates + (v - n)) := by
        simp only [relocRef, hlt, ↓reduceIte]; omega
      have hgq : (splice p q w hw hinj).gate (p.numGates + (v - n))
          = relocGate n (N + p.numGates) w (q.gate (v - n)) :=
        splice_gate_ge p q w hw hinj (v - n)
      have hvn : n + (v - n) = v := by omega
      cases hg : q.gate (v - n) with
      | and a b =>
          rw [hg] at hmax
          have ha : a < n + (v - n) := lt_of_le_of_lt (le_max_left a b) hmax
          have hb : b < n + (v - n) := lt_of_le_of_lt (le_max_right a b) hmax
          have h2 := (splice p q w hw hinj).val_and inp (t := p.numGates + (v - n))
            (by omega) (hgq.trans (relocGate_and hg))
          have h3 := q.val_and (fun i : Fin n => p.val inp (w i)) hs hg
          rw [hvn] at h3
          rw [hrel, h2, h3, ih a (by omega) (by omega), ih b (by omega) (by omega)]
      | not a =>
          rw [hg] at hmax
          have ha : a < n + (v - n) := hmax
          have h2 := (splice p q w hw hinj).val_not inp (t := p.numGates + (v - n))
            (by omega) (hgq.trans (relocGate_not hg))
          have h3 := q.val_not (fun i : Fin n => p.val inp (w i)) hs hg
          rw [hvn] at h3
          rw [hrel, h2, h3, ih a (by omega) (by omega)]

/-- The spliced program's output value is `q`'s output value on the wired arguments. -/
theorem splice_val_out (p : RawProgram N) (q : RawProgram n) (w : ℕ → ℕ) (hw hinj)
    (inp : Fin N → Bool) :
    (splice p q w hw hinj).val inp (splice p q w hw hinj).out
      = q.val (fun i : Fin n => p.val inp (w i)) q.out :=
  splice_val_inner p q w hw hinj inp q.out q.out_lt

end

end
end PCP.BGHSV05
