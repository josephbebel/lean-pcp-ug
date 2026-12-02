import PCP.HPS.RawProgram

/-!
# Extending Boolean straight-line programs

Constructions for building a `RawProgram` (a straight-line program of AND/NOT gates that compiles
to a `PCP.Circuit`) one gate at a time, used to translate a shared Boolean DAG into `PCP.Circuit`.
`rawProgramPushGate` appends one well-formed gate without changing the value of any existing
reference, and `RawProgramExtends` records this relation between programs. On top of it,
`exists_rawProgram_not_extension`, `exists_rawProgram_and_extension` and
`exists_rawProgram_xor_extension` add references computing `¬a`, `a ∧ b` and `a ⊕ b` with at most
`1`, `1` and `7` new gates; `rawProgramBooleanConstants` provides constant false and true
references, and `rawProgramSetOutput` chooses the output reference.
-/

namespace PCP.BGHSV05
section

/-- A three-gate source of reusable false and true references.  Reference `n + 1` is false and
reference `n + 2` is true, independently of the first input bit. -/
def rawProgramBooleanConstants (n : ℕ) (hn : 0 < n) : RawProgram n where
  numGates := 3
  gate t :=
    match t with
    | 0 => .not 0
    | 1 => .and 0 n
    | _ => .not (n + 1)
  wf t ht := by
    interval_cases t
    all_goals simp [RawGate.maxRef]
    all_goals omega
  andDistinct t a b ht hab := by
    interval_cases t
    · simp at hab
    · simp at hab
      obtain ⟨rfl, rfl⟩ := hab
      omega
    · simp at hab
  out := n + 2
  out_lt := by omega

theorem rawProgramBooleanConstants_false (n : ℕ) (hn : 0 < n)
    (inp : Fin n → Bool) :
    (rawProgramBooleanConstants n hn).val inp (n + 1) = false := by
  rw [(rawProgramBooleanConstants n hn).val_and
      (t := 1) (a := 0) (b := n) inp (by simp [rawProgramBooleanConstants])
      (by simp [rawProgramBooleanConstants])]
  rw [(rawProgramBooleanConstants n hn).val_input inp hn]
  have hnot : (rawProgramBooleanConstants n hn).val inp n =
      !((rawProgramBooleanConstants n hn).val inp 0) := by
    simpa only [Nat.add_zero] using
      (rawProgramBooleanConstants n hn).val_not
        (t := 0) (a := 0) inp (by simp [rawProgramBooleanConstants])
        (by simp [rawProgramBooleanConstants])
  rw [hnot, (rawProgramBooleanConstants n hn).val_input inp hn]
  cases inp ⟨0, hn⟩ <;> rfl

theorem rawProgramBooleanConstants_true (n : ℕ) (hn : 0 < n)
    (inp : Fin n → Bool) :
    (rawProgramBooleanConstants n hn).val inp (n + 2) = true := by
  rw [(rawProgramBooleanConstants n hn).val_not
      (t := 2) (a := n + 1) inp (by simp [rawProgramBooleanConstants])
      (by simp [rawProgramBooleanConstants])]
  rw [rawProgramBooleanConstants_false]
  rfl

/-- Append one gate to a straight-line program; the gate must read only existing references, and
an `and` gate must read two distinct ones. -/
def rawProgramPushGate {n : ℕ} (p : RawProgram n) (g : RawGate)
    (hwf : g.maxRef < n + p.numGates)
    (hdist : ∀ a b, g = .and a b → a ≠ b) : RawProgram n where
  numGates := p.numGates + 1
  gate t := if h : t < p.numGates then p.gate t else g
  wf t ht := by
    by_cases h : t < p.numGates
    · simpa [h] using p.wf t h
    · have heq : t = p.numGates := by omega
      subst t
      simpa using hwf
  andDistinct t a b ht hab := by
    by_cases h : t < p.numGates
    · exact p.andDistinct t a b h (by simpa [h] using hab)
    · exact hdist a b (by simpa [h] using hab)
  out := n + p.numGates
  out_lt := by omega

@[simp] theorem rawProgramPushGate_numGates {n : ℕ} (p : RawProgram n) (g : RawGate)
    (hwf : g.maxRef < n + p.numGates)
    (hdist : ∀ a b, g = .and a b → a ≠ b) :
    (rawProgramPushGate p g hwf hdist).numGates = p.numGates + 1 := rfl

theorem rawProgramPushGate_gate_old {n : ℕ} (p : RawProgram n) (g : RawGate)
    (hwf : g.maxRef < n + p.numGates)
    (hdist : ∀ a b, g = .and a b → a ≠ b)
    {t : ℕ} (ht : t < p.numGates) :
    (rawProgramPushGate p g hwf hdist).gate t = p.gate t := by
  simp [rawProgramPushGate, ht]

theorem rawProgramPushGate_gate_new {n : ℕ} (p : RawProgram n) (g : RawGate)
    (hwf : g.maxRef < n + p.numGates)
    (hdist : ∀ a b, g = .and a b → a ≠ b) :
    (rawProgramPushGate p g hwf hdist).gate p.numGates = g := by
  simp [rawProgramPushGate]

/-- Appending one gate does not change any previously defined value. -/
theorem rawProgramPushGate_val_old {n : ℕ} (p : RawProgram n) (g : RawGate)
    (hwf : g.maxRef < n + p.numGates)
    (hdist : ∀ a b, g = .and a b → a ≠ b)
    (inp : Fin n → Bool) {v : ℕ} (hv : v < n + p.numGates) :
    (rawProgramPushGate p g hwf hdist).val inp v = p.val inp v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
      by_cases hvn : v < n
      · rw [(rawProgramPushGate p g hwf hdist).val_input inp hvn,
          p.val_input inp hvn]
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hvn)
        have ht : t < p.numGates := by omega
        have ht' : t < (rawProgramPushGate p g hwf hdist).numGates := by
          simp [rawProgramPushGate]
          omega
        cases hgate : p.gate t with
        | and a b =>
            have href := p.wf t ht
            simp [hgate, RawGate.maxRef] at href
            rw [(rawProgramPushGate p g hwf hdist).val_and
                (t := t) (a := a) (b := b) inp ht'
                (by simp [rawProgramPushGate, ht, hgate]),
              p.val_and (t := t) (a := a) (b := b) inp ht hgate,
              ih a (by omega) (by omega), ih b (by omega) (by omega)]
        | not a =>
            have href := p.wf t ht
            simp [hgate, RawGate.maxRef] at href
            rw [(rawProgramPushGate p g hwf hdist).val_not
                (t := t) (a := a) inp ht'
                (by simp [rawProgramPushGate, ht, hgate]),
              p.val_not (t := t) (a := a) inp ht hgate,
              ih a (by omega) (by omega)]

/-- The newly appended reference evaluates by applying the appended raw gate to the old values. -/
theorem rawProgramPushGate_val_new {n : ℕ} (p : RawProgram n) (g : RawGate)
    (hwf : g.maxRef < n + p.numGates)
    (hdist : ∀ a b, g = .and a b → a ≠ b)
    (inp : Fin n → Bool) :
    (rawProgramPushGate p g hwf hdist).val inp (n + p.numGates) =
      match g with
      | .and a b => p.val inp a && p.val inp b
      | .not a => !p.val inp a := by
  cases g with
  | and a b =>
      have href : a < n + p.numGates ∧ b < n + p.numGates := by
        simpa [RawGate.maxRef] using hwf
      rw [(rawProgramPushGate p (.and a b) hwf hdist).val_and
          (t := p.numGates) (a := a) (b := b) inp
          (by simp [rawProgramPushGate]) (by simp [rawProgramPushGate]),
        rawProgramPushGate_val_old _ _ _ _ inp href.1,
        rawProgramPushGate_val_old _ _ _ _ inp href.2]
  | not a =>
      have href : a < n + p.numGates := by
        simpa [RawGate.maxRef] using hwf
      rw [(rawProgramPushGate p (.not a) hwf hdist).val_not
          (t := p.numGates) (a := a) inp
          (by simp [rawProgramPushGate]) (by simp [rawProgramPushGate]),
        rawProgramPushGate_val_old _ _ _ _ inp href]

/-- `q` extends `p`: it has at least as many gates, and on every input it agrees with `p` at every
reference of `p`. -/
def RawProgramExtends {n : ℕ} (p q : RawProgram n) : Prop :=
  p.numGates ≤ q.numGates ∧
    ∀ (inp : Fin n → Bool) (v : ℕ), v < n + p.numGates → q.val inp v = p.val inp v

theorem RawProgramExtends.refl {n : ℕ} (p : RawProgram n) : RawProgramExtends p p := by
  exact ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

theorem RawProgramExtends.trans {n : ℕ} {p q r : RawProgram n}
    (hpq : RawProgramExtends p q) (hqr : RawProgramExtends q r) :
    RawProgramExtends p r := by
  refine ⟨hpq.1.trans hqr.1, ?_⟩
  intro inp v hv
  have hvq : v < n + q.numGates :=
    lt_of_lt_of_le hv (Nat.add_le_add_left hpq.1 n)
  rw [hqr.2 inp v hvq, hpq.2 inp v hv]

theorem rawProgramPushGate_extends {n : ℕ} (p : RawProgram n) (g : RawGate)
    (hwf : g.maxRef < n + p.numGates)
    (hdist : ∀ a b, g = .and a b → a ≠ b) :
    RawProgramExtends p (rawProgramPushGate p g hwf hdist) := by
  refine ⟨by simp [rawProgramPushGate], ?_⟩
  exact rawProgramPushGate_val_old p g hwf hdist

/-- Select any in-range program reference as the designated output without changing its gates or
values. -/
def rawProgramSetOutput {n : ℕ} (p : RawProgram n) (r : ℕ)
    (hr : r < n + p.numGates) : RawProgram n where
  numGates := p.numGates
  gate := p.gate
  wf := p.wf
  andDistinct := p.andDistinct
  out := r
  out_lt := hr

@[simp] theorem rawProgramSetOutput_numGates {n : ℕ} (p : RawProgram n) (r : ℕ)
    (hr : r < n + p.numGates) :
    (rawProgramSetOutput p r hr).numGates = p.numGates := rfl

@[simp] theorem rawProgramSetOutput_val {n : ℕ} (p : RawProgram n) (r : ℕ)
    (hr : r < n + p.numGates) (inp : Fin n → Bool) (v : ℕ) :
    (rawProgramSetOutput p r hr).val inp v = p.val inp v := rfl

/-- Every reference `a` of `p` can be negated with one new gate: some extension `q` of `p` with
`p.numGates + 1` gates has a reference `r` computing `¬a`. -/
theorem exists_rawProgram_not_extension {n : ℕ} (p : RawProgram n)
    (a : ℕ) (ha : a < n + p.numGates) :
    ∃ (q : RawProgram n) (r : ℕ),
      RawProgramExtends p q ∧
      r < n + q.numGates ∧
      q.numGates = p.numGates + 1 ∧
      ∀ inp, q.val inp r = !p.val inp a := by
  let q := rawProgramPushGate p (.not a) (by simpa [RawGate.maxRef] using ha) (by simp)
  refine ⟨q, n + p.numGates, rawProgramPushGate_extends _ _ _ _, ?_, rfl, ?_⟩
  · simp [q, rawProgramPushGate]
  · intro inp
    simpa [q] using
      rawProgramPushGate_val_new p (.not a) (by simpa [RawGate.maxRef] using ha)
        (by simp) inp

/-- Any two references `a`, `b` of `p` can be conjoined with at most one new gate: some extension
`q` of `p` has a reference `r` computing `a ∧ b`. When `a = b` the reference `a` itself is used,
since an `and` gate must read two distinct references (`andDistinct`). -/
theorem exists_rawProgram_and_extension {n : ℕ} (p : RawProgram n)
    (a b : ℕ) (ha : a < n + p.numGates) (hb : b < n + p.numGates) :
    ∃ (q : RawProgram n) (r : ℕ),
      RawProgramExtends p q ∧
      r < n + q.numGates ∧
      q.numGates ≤ p.numGates + 1 ∧
      ∀ inp, q.val inp r = (p.val inp a && p.val inp b) := by
  by_cases hab : a = b
  · subst b
    exact ⟨p, a, RawProgramExtends.refl p, ha, by omega, fun inp => by simp⟩
  · let q := rawProgramPushGate p (.and a b)
      (by simpa [RawGate.maxRef] using And.intro ha hb)
      (by
        intro x y h
        cases h
        exact hab)
    refine ⟨q, n + p.numGates, rawProgramPushGate_extends _ _ _ _, ?_, by simp [q], ?_⟩
    · simp [q, rawProgramPushGate]
    · intro inp
      simpa [q] using
        rawProgramPushGate_val_new p (.and a b)
          (by simpa [RawGate.maxRef] using And.intro ha hb)
          (by
            intro x y h
            cases h
            exact hab) inp

/-- Given a reference `falseRef` of `p` that is constantly false, any two references `a`, `b` can be
combined into their exclusive or with at most seven new AND/NOT gates. When `a = b` the result is
`falseRef` itself. -/
theorem exists_rawProgram_xor_extension {n : ℕ} (p : RawProgram n)
    (falseRef a b : ℕ)
    (hfalse : falseRef < n + p.numGates)
    (hfalseVal : ∀ inp, p.val inp falseRef = false)
    (ha : a < n + p.numGates) (hb : b < n + p.numGates) :
    ∃ (q : RawProgram n) (r : ℕ),
      RawProgramExtends p q ∧
      r < n + q.numGates ∧
      q.numGates ≤ p.numGates + 7 ∧
      ∀ inp, q.val inp r = (p.val inp a ^^ p.val inp b) := by
  by_cases hab : a = b
  · subst b
    refine ⟨p, falseRef, RawProgramExtends.refl p, hfalse, by omega, ?_⟩
    intro inp
    rw [hfalseVal]
    cases p.val inp a <;> rfl
  · obtain ⟨p1, na, hp1, hnaRef, hp1g, hna⟩ :=
      exists_rawProgram_not_extension p a ha
    have hp01 : RawProgramExtends p p1 := hp1
    obtain ⟨p2, nb, hp2, hnbRef, hp2g, hnb⟩ :=
      exists_rawProgram_not_extension p1 b
        (lt_of_lt_of_le hb (Nat.add_le_add_left hp01.1 n))
    have hp02 : RawProgramExtends p p2 := hp01.trans hp2
    obtain ⟨p3, bothNot, hp3, hbothNotRef, hp3g, hbothNot⟩ :=
      exists_rawProgram_and_extension p2 na nb
        (lt_of_lt_of_le hnaRef (Nat.add_le_add_left hp2.1 n)) hnbRef
    have hp03 : RawProgramExtends p p3 := hp02.trans hp3
    obtain ⟨p4, either, hp4, heitherRef, hp4g, heither⟩ :=
      exists_rawProgram_not_extension p3 bothNot hbothNotRef
    have hp04 : RawProgramExtends p p4 := hp03.trans hp4
    obtain ⟨p5, both, hp5, hbothRef, hp5g, hboth⟩ :=
      exists_rawProgram_and_extension p4 a b
        (lt_of_lt_of_le ha (Nat.add_le_add_left hp04.1 n))
        (lt_of_lt_of_le hb (Nat.add_le_add_left hp04.1 n))
    have hp05 : RawProgramExtends p p5 := hp04.trans hp5
    obtain ⟨p6, notBoth, hp6, hnotBothRef, hp6g, hnotBoth⟩ :=
      exists_rawProgram_not_extension p5 both hbothRef
    have hp06 : RawProgramExtends p p6 := hp05.trans hp6
    obtain ⟨p7, out, hp7, houtRef, hp7g, hout⟩ :=
      exists_rawProgram_and_extension p6 either notBoth
        (lt_of_lt_of_le heitherRef
          (Nat.add_le_add_left (hp5.trans hp6).1 n)) hnotBothRef
    refine ⟨p7, out, hp06.trans hp7, houtRef, by omega, ?_⟩
    intro inp
    have hna2 : p2.val inp na = !p.val inp a := by
      rw [hp2.2 inp na hnaRef, hna]
    have hnb2 : p2.val inp nb = !p.val inp b := by
      rw [hnb, hp1.2 inp b hb]
    have hbothNot3 : p3.val inp bothNot = (!p.val inp a && !p.val inp b) := by
      rw [hbothNot, hna2, hnb2]
    have heither4 : p4.val inp either = !(!p.val inp a && !p.val inp b) := by
      rw [heither, hbothNot3]
    have hboth5 : p5.val inp both = (p.val inp a && p.val inp b) := by
      rw [hboth, hp04.2 inp a ha, hp04.2 inp b hb]
    have hnotBoth6 : p6.val inp notBoth = !(p.val inp a && p.val inp b) := by
      rw [hnotBoth, hboth5]
    rw [hout, (hp5.trans hp6).2 inp either heitherRef, heither4, hnotBoth6]
    cases p.val inp a <;> cases p.val inp b <;> rfl

end
end PCP.BGHSV05
