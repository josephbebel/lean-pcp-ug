import PCP.Verifier.ThreeSAT
import PCP.HPS.RawProgram

/-!
# A linear straight-line circuit for 3SAT

This file gives the first step of the BSVW Section 6.1 reduction: a Boolean circuit for a
3SAT formula.  A fixed-layout straight-line program computes a three-gate constant-true
accumulator and then appends thirteen gates for every clause.  The last gate of each block is the
conjunction of the previous accumulator with the current three-literal disjunction.

The construction is linear in `threeSATSize`; in particular it does not use the exponential DNF
circuit for an arbitrary Boolean predicate.
-/

namespace PCP.BSVW03
section
open Games

noncomputable section

/-- A nonempty three-CNF formula necessarily has at least one variable. -/
theorem threeSAT_numVars_pos (phi : ThreeSAT) : 0 < phi.numVars := by
  obtain ⟨c, _hc⟩ := List.exists_mem_of_ne_nil phi.clauses phi.clauses_nonempty
  have hv := c.lit1.var.isLt
  omega

/-- Total access to a clause.  The circuit only reads clauses with `q` in range. -/
def threeSATClauseAt (phi : ThreeSAT) (q : ℕ) : Clause phi.numVars :=
  if hq : q < phi.clauses.length then phi.clauses[q]
  else phi.clauses.head phi.clauses_nonempty

@[simp] theorem threeSATClauseAt_eq_get (phi : ThreeSAT) (q : ℕ)
    (hq : q < phi.clauses.length) :
    threeSATClauseAt phi q = phi.clauses[q] := by
  simp [threeSATClauseAt, hq]

/-- First program-variable index in the block for clause `q`. -/
def threeSATBlockBase (phi : ThreeSAT) (q : ℕ) : ℕ :=
  phi.numVars + 3 + 13 * q

/-- The thirteen-gate block for one three-literal clause.

Positions `0,1,2`, `3,4,5`, and `6,7,8` make fresh copies of the complements of the three
literals. Positions `9,10,11` compute their conjunction and negate it. Position `12` combines
the resulting clause value with the preceding accumulator. -/
def threeSATClauseBlockGate (phi : ThreeSAT) (q : ℕ) (r : Fin 13) : PCP.RawGate :=
  let c := threeSATClauseAt phi q
  let b := threeSATBlockBase phi q
  match r.1 with
  | 0 => .not c.lit1.var
  | 1 => .not b
  | 2 => .not (if c.lit1.polarity then b + 1 else b)
  | 3 => .not c.lit2.var
  | 4 => .not (b + 3)
  | 5 => .not (if c.lit2.polarity then b + 4 else b + 3)
  | 6 => .not c.lit3.var
  | 7 => .not (b + 6)
  | 8 => .not (if c.lit3.polarity then b + 7 else b + 6)
  | 9 => .and (b + 2) (b + 5)
  | 10 => .and (b + 9) (b + 8)
  | 11 => .not (b + 10)
  | _ => .and (phi.numVars + 2 + 13 * q) (b + 11)

/-- Raw gate at program position `t`.  The first three gates construct `true`; all later gates
belong to fixed thirteen-gate clause blocks. -/
def threeSATRawGate (phi : ThreeSAT) (t : ℕ) : PCP.RawGate :=
  if t = 0 then .not 0
  else if t = 1 then .and 0 phi.numVars
  else if t = 2 then .not (phi.numVars + 1)
  else
    threeSATClauseBlockGate phi ((t - 3) / 13)
      ⟨(t - 3) % 13, Nat.mod_lt _ (by decide)⟩

theorem threeSATRawGate_block (phi : ThreeSAT) (q r : ℕ)
    (_hq : q < phi.clauses.length) (hr : r < 13) :
    threeSATRawGate phi (3 + 13 * q + r) =
      threeSATClauseBlockGate phi q ⟨r, hr⟩ := by
  have hne0 : 3 + 13 * q + r ≠ 0 := by omega
  have hne1 : 3 + 13 * q + r ≠ 1 := by omega
  have hne2 : 3 + 13 * q + r ≠ 2 := by omega
  have hsub : 3 + 13 * q + r - 3 = 13 * q + r := by omega
  have hdiv : (13 * q + r) / 13 = q := by omega
  have hmod : (13 * q + r) % 13 = r := by omega
  simp only [threeSATRawGate, hne0, hne1, hne2, ↓reduceIte, hsub, hdiv, hmod]

/-- The linear-size raw straight-line program computing a 3SAT formula. -/
def threeSATRawProgram (phi : ThreeSAT) : PCP.RawProgram phi.numVars where
  numGates := 3 + 13 * phi.clauses.length
  gate := threeSATRawGate phi
  wf := by
    intro t ht
    have hn := threeSAT_numVars_pos phi
    unfold threeSATRawGate
    split_ifs with h0 h1 h2
    · subst t
      simp [PCP.RawGate.maxRef]
      exact hn
    · subst t
      simp only [PCP.RawGate.maxRef]
      omega
    · subst t
      simp [PCP.RawGate.maxRef]
    · let q := (t - 3) / 13
      let r := (t - 3) % 13
      have ht3 : 3 ≤ t := by omega
      have hq : q < phi.clauses.length := by
        dsimp [q]
        omega
      have hr : r < 13 := Nat.mod_lt _ (by decide)
      have htqr : t = 3 + 13 * q + r := by
        dsimp [q, r]
        omega
      rw [show threeSATClauseBlockGate phi ((t - 3) / 13)
          ⟨(t - 3) % 13, Nat.mod_lt _ (by decide)⟩ =
          threeSATClauseBlockGate phi q ⟨r, hr⟩ by rfl]
      rw [htqr]
      have hl1 := (threeSATClauseAt phi q).lit1.var.isLt
      have hl2 := (threeSATClauseAt phi q).lit2.var.isLt
      have hl3 := (threeSATClauseAt phi q).lit3.var.isLt
      unfold threeSATClauseBlockGate threeSATBlockBase
      interval_cases r <;> simp [PCP.RawGate.maxRef] <;> (try split) <;> omega
  andDistinct := by
    intro t a b ht hg
    have hn := threeSAT_numVars_pos phi
    by_cases h0 : t = 0
    · subst t
      simp [threeSATRawGate] at hg
    by_cases h1 : t = 1
    · subst t
      simp [threeSATRawGate] at hg
      rcases hg with ⟨rfl, rfl⟩
      exact Nat.ne_of_lt hn
    by_cases h2 : t = 2
    · subst t
      simp [threeSATRawGate] at hg
    simp only [threeSATRawGate, h0, h1, h2, ↓reduceIte] at hg
    let q := (t - 3) / 13
    let r := (t - 3) % 13
    have ht3 : 3 ≤ t := by omega
    have hq : q < phi.clauses.length := by
      dsimp [q]
      omega
    have hr : r < 13 := Nat.mod_lt _ (by decide)
    rw [show threeSATClauseBlockGate phi ((t - 3) / 13)
        ⟨(t - 3) % 13, Nat.mod_lt _ (by decide)⟩ =
        threeSATClauseBlockGate phi q ⟨r, hr⟩ by rfl] at hg
    unfold threeSATClauseBlockGate threeSATBlockBase at hg
    interval_cases r <;> simp at hg
    all_goals omega
  out := phi.numVars + 2 + 13 * phi.clauses.length
  out_lt := by omega

/-- The 3SAT circuit, in the form used by the structured-circuit routing construction. -/
def threeSATCircuit (phi : ThreeSAT) : PCP.Circuit phi.numVars :=
  (threeSATRawProgram phi).toCircuit

@[simp] theorem threeSATCircuit_numVars (phi : ThreeSAT) :
    (threeSATCircuit phi).numVars = phi.numVars + 3 + 13 * phi.clauses.length := by
  simp [threeSATCircuit, PCP.RawProgram.toCircuit, threeSATRawProgram]
  omega

/-! ## Program semantics -/

/-- The accumulator before the first clause has value `true`. -/
theorem threeSATRawProgram_val_initial
    (phi : ThreeSAT) (a : Fin phi.numVars → Bool) :
    (threeSATRawProgram phi).val a (phi.numVars + 2) = true := by
  let p := threeSATRawProgram phi
  have h0 : p.gate 0 = .not 0 := by
    simp [p, threeSATRawProgram, threeSATRawGate]
  have h1 : p.gate 1 = .and 0 phi.numVars := by
    simp [p, threeSATRawProgram, threeSATRawGate]
  have h2 : p.gate 2 = .not (phi.numVars + 1) := by
    simp [p, threeSATRawProgram, threeSATRawGate]
  have hn := threeSAT_numVars_pos phi
  have v0 := p.val_not a (t := 0) (by simp [p, threeSATRawProgram]) h0
  have v1 := p.val_and a (t := 1) (by
    dsimp [p, threeSATRawProgram]
    omega) h1
  have v2 := p.val_not a (t := 2) (by
    dsimp [p, threeSATRawProgram]
    omega) h2
  have vn : p.val a phi.numVars = !p.val a 0 := by simpa using v0
  rw [show phi.numVars + 2 = phi.numVars + (2 : ℕ) by omega, v2]
  rw [show phi.numVars + 1 = phi.numVars + (1 : ℕ) by omega, v1]
  rw [vn, p.val_input a hn]
  simp

theorem threeSATRawProgram_gate_block (phi : ThreeSAT) (q r : ℕ)
    (hq : q < phi.clauses.length) (hr : r < 13) :
    (threeSATRawProgram phi).gate (3 + 13 * q + r) =
      threeSATClauseBlockGate phi q ⟨r, hr⟩ := by
  exact threeSATRawGate_block phi q r hq hr

/-- The third fresh gate for the first literal computes the complement of that literal. -/
theorem threeSATRawProgram_val_notLit1
    (phi : ThreeSAT) (a : Fin phi.numVars → Bool) (q : ℕ)
    (hq : q < phi.clauses.length) :
    (threeSATRawProgram phi).val a (threeSATBlockBase phi q + 2) =
      !(ThreeSAT.evalLiteral a (threeSATClauseAt phi q).lit1) := by
  let p := threeSATRawProgram phi
  let c := threeSATClauseAt phi q
  let b := threeSATBlockBase phi q
  have ht (r : ℕ) (hr : r < 13) : 3 + 13 * q + r < p.numGates := by
    dsimp [p, threeSATRawProgram]
    omega
  have h0 : p.gate (3 + 13 * q) = .not c.lit1.var := by
    rw [show 3 + 13 * q = 3 + 13 * q + 0 by omega,
      threeSATRawProgram_gate_block phi q 0 hq (by omega)]
    rfl
  have h1 : p.gate (3 + 13 * q + 1) = .not b := by
    rw [threeSATRawProgram_gate_block phi q 1 hq (by omega)]
    rfl
  have h2 : p.gate (3 + 13 * q + 2) =
      .not (if c.lit1.polarity then b + 1 else b) := by
    rw [threeSATRawProgram_gate_block phi q 2 hq (by omega)]
    rfl
  have v0 := p.val_not a (ht 0 (by omega)) h0
  have v1 := p.val_not a (ht 1 (by omega)) h1
  have v2 := p.val_not a (ht 2 (by omega)) h2
  have vb0 : p.val a b = !p.val a c.lit1.var := by
    dsimp [b, threeSATBlockBase]
    simpa only [Nat.add_assoc, Nat.add_zero] using v0
  have vb1 : p.val a (b + 1) = !p.val a b := by
    dsimp [b, threeSATBlockBase] at v1 ⊢
    simpa only [Nat.add_assoc, Nat.add_zero] using v1
  have vb2 : p.val a (b + 2) =
      !p.val a (if c.lit1.polarity then b + 1 else b) := by
    dsimp [b, threeSATBlockBase] at v2 ⊢
    simpa only [Nat.add_assoc, Nat.add_zero] using v2
  have hinput : p.val a c.lit1.var = a c.lit1.var := by
    exact p.val_input a c.lit1.var.isLt
  change p.val a (b + 2) = !(ThreeSAT.evalLiteral a c.lit1)
  cases hp : c.lit1.polarity <;>
    simp [hp, ThreeSAT.evalLiteral] at vb2 ⊢
  · rw [vb2, vb0, hinput]
    simp
  · rw [vb2, vb1, vb0, hinput]
    simp

/-- The third fresh gate for the second literal computes the complement of that literal. -/
theorem threeSATRawProgram_val_notLit2
    (phi : ThreeSAT) (a : Fin phi.numVars → Bool) (q : ℕ)
    (hq : q < phi.clauses.length) :
    (threeSATRawProgram phi).val a (threeSATBlockBase phi q + 5) =
      !(ThreeSAT.evalLiteral a (threeSATClauseAt phi q).lit2) := by
  let p := threeSATRawProgram phi
  let c := threeSATClauseAt phi q
  let b := threeSATBlockBase phi q
  have ht (r : ℕ) (hr : r < 13) : 3 + 13 * q + r < p.numGates := by
    dsimp [p, threeSATRawProgram]
    omega
  have h0 : p.gate (3 + 13 * q + 3) = .not c.lit2.var := by
    rw [threeSATRawProgram_gate_block phi q 3 hq (by omega)]
    rfl
  have h1 : p.gate (3 + 13 * q + 4) = .not (b + 3) := by
    rw [threeSATRawProgram_gate_block phi q 4 hq (by omega)]
    rfl
  have h2 : p.gate (3 + 13 * q + 5) =
      .not (if c.lit2.polarity then b + 4 else b + 3) := by
    rw [threeSATRawProgram_gate_block phi q 5 hq (by omega)]
    rfl
  have v0 := p.val_not a (ht 3 (by omega)) h0
  have v1 := p.val_not a (ht 4 (by omega)) h1
  have v2 := p.val_not a (ht 5 (by omega)) h2
  have vb0 : p.val a (b + 3) = !p.val a c.lit2.var := by
    dsimp [b, threeSATBlockBase]
    simpa only [Nat.add_assoc, Nat.add_zero] using v0
  have vb1 : p.val a (b + 4) = !p.val a (b + 3) := by
    dsimp [b, threeSATBlockBase] at v1 ⊢
    simpa only [Nat.add_assoc, Nat.add_zero] using v1
  have vb2 : p.val a (b + 5) =
      !p.val a (if c.lit2.polarity then b + 4 else b + 3) := by
    dsimp [b, threeSATBlockBase] at v2 ⊢
    simpa only [Nat.add_assoc, Nat.add_zero] using v2
  have hinput : p.val a c.lit2.var = a c.lit2.var := by
    exact p.val_input a c.lit2.var.isLt
  change p.val a (b + 5) = !(ThreeSAT.evalLiteral a c.lit2)
  cases hp : c.lit2.polarity <;>
    simp [hp, ThreeSAT.evalLiteral] at vb2 ⊢
  · rw [vb2, vb0, hinput]
    simp
  · rw [vb2, vb1, vb0, hinput]
    simp

/-- The third fresh gate for the third literal computes the complement of that literal. -/
theorem threeSATRawProgram_val_notLit3
    (phi : ThreeSAT) (a : Fin phi.numVars → Bool) (q : ℕ)
    (hq : q < phi.clauses.length) :
    (threeSATRawProgram phi).val a (threeSATBlockBase phi q + 8) =
      !(ThreeSAT.evalLiteral a (threeSATClauseAt phi q).lit3) := by
  let p := threeSATRawProgram phi
  let c := threeSATClauseAt phi q
  let b := threeSATBlockBase phi q
  have ht (r : ℕ) (hr : r < 13) : 3 + 13 * q + r < p.numGates := by
    dsimp [p, threeSATRawProgram]
    omega
  have h0 : p.gate (3 + 13 * q + 6) = .not c.lit3.var := by
    rw [threeSATRawProgram_gate_block phi q 6 hq (by omega)]
    rfl
  have h1 : p.gate (3 + 13 * q + 7) = .not (b + 6) := by
    rw [threeSATRawProgram_gate_block phi q 7 hq (by omega)]
    rfl
  have h2 : p.gate (3 + 13 * q + 8) =
      .not (if c.lit3.polarity then b + 7 else b + 6) := by
    rw [threeSATRawProgram_gate_block phi q 8 hq (by omega)]
    rfl
  have v0 := p.val_not a (ht 6 (by omega)) h0
  have v1 := p.val_not a (ht 7 (by omega)) h1
  have v2 := p.val_not a (ht 8 (by omega)) h2
  have vb0 : p.val a (b + 6) = !p.val a c.lit3.var := by
    dsimp [b, threeSATBlockBase]
    simpa only [Nat.add_assoc, Nat.add_zero] using v0
  have vb1 : p.val a (b + 7) = !p.val a (b + 6) := by
    dsimp [b, threeSATBlockBase] at v1 ⊢
    simpa only [Nat.add_assoc, Nat.add_zero] using v1
  have vb2 : p.val a (b + 8) =
      !p.val a (if c.lit3.polarity then b + 7 else b + 6) := by
    dsimp [b, threeSATBlockBase] at v2 ⊢
    simpa only [Nat.add_assoc, Nat.add_zero] using v2
  have hinput : p.val a c.lit3.var = a c.lit3.var := by
    exact p.val_input a c.lit3.var.isLt
  change p.val a (b + 8) = !(ThreeSAT.evalLiteral a c.lit3)
  cases hp : c.lit3.polarity <;>
    simp [hp, ThreeSAT.evalLiteral] at vb2 ⊢
  · rw [vb2, vb0, hinput]
    simp
  · rw [vb2, vb1, vb0, hinput]
    simp

/-- The clause-output gate computes the disjunction of its three literals. -/
theorem threeSATRawProgram_val_clause
    (phi : ThreeSAT) (a : Fin phi.numVars → Bool) (q : ℕ)
    (hq : q < phi.clauses.length) :
    (threeSATRawProgram phi).val a (threeSATBlockBase phi q + 11) = true ↔
      ThreeSAT.satisfiesClause a (threeSATClauseAt phi q) := by
  let p := threeSATRawProgram phi
  let b := threeSATBlockBase phi q
  have ht (r : ℕ) (hr : r < 13) : 3 + 13 * q + r < p.numGates := by
    dsimp [p, threeSATRawProgram]
    omega
  have h9 : p.gate (3 + 13 * q + 9) = .and (b + 2) (b + 5) := by
    rw [threeSATRawProgram_gate_block phi q 9 hq (by omega)]
    rfl
  have h10 : p.gate (3 + 13 * q + 10) = .and (b + 9) (b + 8) := by
    rw [threeSATRawProgram_gate_block phi q 10 hq (by omega)]
    rfl
  have h11 : p.gate (3 + 13 * q + 11) = .not (b + 10) := by
    rw [threeSATRawProgram_gate_block phi q 11 hq (by omega)]
    rfl
  have v9 := p.val_and a (ht 9 (by omega)) h9
  have v10 := p.val_and a (ht 10 (by omega)) h10
  have v11 := p.val_not a (ht 11 (by omega)) h11
  have vb9 : p.val a (b + 9) = (p.val a (b + 2) && p.val a (b + 5)) := by
    dsimp [b, threeSATBlockBase] at v9 ⊢
    simpa only [Nat.add_assoc, Nat.add_zero] using v9
  have vb10 : p.val a (b + 10) = (p.val a (b + 9) && p.val a (b + 8)) := by
    dsimp [b, threeSATBlockBase] at v10 ⊢
    simpa only [Nat.add_assoc, Nat.add_zero] using v10
  have vb11 : p.val a (b + 11) = !p.val a (b + 10) := by
    dsimp [b, threeSATBlockBase] at v11 ⊢
    simpa only [Nat.add_assoc, Nat.add_zero] using v11
  have hl1 := threeSATRawProgram_val_notLit1 phi a q hq
  have hl2 := threeSATRawProgram_val_notLit2 phi a q hq
  have hl3 := threeSATRawProgram_val_notLit3 phi a q hq
  change p.val a (b + 11) = true ↔ _
  rw [vb11, vb10, vb9]
  rw [hl1, hl2, hl3]
  unfold ThreeSAT.satisfiesClause
  generalize ThreeSAT.evalLiteral a (threeSATClauseAt phi q).lit1 = l1
  generalize ThreeSAT.evalLiteral a (threeSATClauseAt phi q).lit2 = l2
  generalize ThreeSAT.evalLiteral a (threeSATClauseAt phi q).lit3 = l3
  fin_cases l1 <;> fin_cases l2 <;> fin_cases l3 <;> decide

/-- Index of the accumulator after the first `q` clauses. -/
def threeSATAccumulatorIndex (phi : ThreeSAT) (q : ℕ) : ℕ :=
  phi.numVars + 2 + 13 * q

/-- One clause block conjoins its clause value with the preceding accumulator. -/
theorem threeSATRawProgram_val_accumulator_succ
    (phi : ThreeSAT) (a : Fin phi.numVars → Bool) (q : ℕ)
    (hq : q < phi.clauses.length) :
    (threeSATRawProgram phi).val a (threeSATAccumulatorIndex phi (q + 1)) = true ↔
      (threeSATRawProgram phi).val a (threeSATAccumulatorIndex phi q) = true ∧
        ThreeSAT.satisfiesClause a (threeSATClauseAt phi q) := by
  let p := threeSATRawProgram phi
  let b := threeSATBlockBase phi q
  have h12 : p.gate (3 + 13 * q + 12) =
      .and (threeSATAccumulatorIndex phi q) (b + 11) := by
    rw [threeSATRawProgram_gate_block phi q 12 hq (by omega)]
    rfl
  have v12 := p.val_and a (t := 3 + 13 * q + 12) (by
    dsimp [p, threeSATRawProgram]
    omega) h12
  rw [show threeSATAccumulatorIndex phi (q + 1) =
      phi.numVars + (3 + 13 * q + 12) by
    simp only [threeSATAccumulatorIndex]
    omega]
  rw [v12, Bool.and_eq_true]
  exact and_congr Iff.rfl (threeSATRawProgram_val_clause phi a q hq)

/-- The source-level predicate accumulated after the first `q` clauses. -/
def threeSATPrefixSatisfied (phi : ThreeSAT) (a : Fin phi.numVars → Bool) (q : ℕ) : Prop :=
  ∀ i : ℕ, i < q → ThreeSAT.satisfiesClause a (threeSATClauseAt phi i)

theorem threeSATPrefixSatisfied_succ (phi : ThreeSAT) (a : Fin phi.numVars → Bool) (q : ℕ) :
    threeSATPrefixSatisfied phi a (q + 1) ↔
      threeSATPrefixSatisfied phi a q ∧
        ThreeSAT.satisfiesClause a (threeSATClauseAt phi q) := by
  constructor
  · intro h
    refine ⟨fun i hi => h i (by omega), h q (by omega)⟩
  · rintro ⟨hp, hq⟩ i hi
    by_cases hiq : i = q
    · simpa [hiq] using hq
    · exact hp i (by omega)

/-- The `q`-th accumulator is true exactly when the first `q` clauses are satisfied. -/
theorem threeSATRawProgram_val_accumulator_iff_prefix
    (phi : ThreeSAT) (a : Fin phi.numVars → Bool) (q : ℕ)
    (hq : q ≤ phi.clauses.length) :
    (threeSATRawProgram phi).val a (threeSATAccumulatorIndex phi q) = true ↔
      threeSATPrefixSatisfied phi a q := by
  induction q with
  | zero =>
      simpa [threeSATAccumulatorIndex, threeSATPrefixSatisfied] using
        threeSATRawProgram_val_initial phi a
  | succ q ih =>
      rw [threeSATRawProgram_val_accumulator_succ phi a q (by omega),
        ih (by omega), threeSATPrefixSatisfied_succ]

theorem threeSATPrefixSatisfied_length_iff (phi : ThreeSAT)
    (a : Fin phi.numVars → Bool) :
    threeSATPrefixSatisfied phi a phi.clauses.length ↔ ThreeSAT.satisfies phi a := by
  constructor
  · intro h c hc
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    simpa using h i i.isLt
  · intro h i hi
    have hc := h phi.clauses[i] (List.get_mem phi.clauses ⟨i, hi⟩)
    rw [threeSATClauseAt_eq_get phi i hi]
    exact hc

/-- Pointwise correctness of the linear circuit. -/
theorem threeSATCircuit_satByInput_iff (phi : ThreeSAT)
    (a : Fin phi.numVars → Bool) :
    (threeSATCircuit phi).satByInput a ↔ ThreeSAT.satisfies phi a := by
  rw [threeSATCircuit, PCP.RawProgram.satByInput_toCircuit]
  change (threeSATRawProgram phi).val a
      (threeSATAccumulatorIndex phi phi.clauses.length) = true ↔ _
  exact (threeSATRawProgram_val_accumulator_iff_prefix phi a phi.clauses.length le_rfl).trans
    (threeSATPrefixSatisfied_length_iff phi a)

/-- The linear circuit is satisfiable exactly when the original 3SAT formula is. -/
theorem threeSATCircuit_satisfiable_iff (phi : ThreeSAT) :
    (threeSATCircuit phi).Satisfiable ↔ ThreeSAT.IsSatisfiable phi := by
  unfold PCP.Circuit.Satisfiable ThreeSAT.IsSatisfiable
  exact exists_congr fun a => threeSATCircuit_satByInput_iff phi a

/-- The circuit has linear size in the 3SAT encoding length `PCP.threeSATSize`. -/
theorem threeSATCircuit_numVars_le (phi : ThreeSAT) :
    (threeSATCircuit phi).numVars ≤ 13 * PCP.threeSATSize phi + 3 := by
  rw [threeSATCircuit_numVars]
  simp only [PCP.threeSATSize]
  omega

/-- Exact-size specialization of the linear circuit bound. -/
theorem threeSATCircuit_numVars_le_of_sized {n : ℕ} (phi : PCP.SizedThreeSAT n) :
    (threeSATCircuit phi.1).numVars ≤ 13 * n + 3 := by
  rw [threeSATCircuit_numVars]
  have hsize := phi.2
  simp only [PCP.threeSATSize] at hsize
  omega

end

end
end PCP.BSVW03
