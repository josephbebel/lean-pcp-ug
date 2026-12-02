import PCP.HPS.RawProgram
import PCP.Verifier.ThreeSAT

/-!
# 3SAT formulas as straight-line circuits

This file compiles a 3SAT formula into a Boolean circuit for the HPS reduction of Theorem 4.2
(Håstad, Phillips, Safra, *A well-characterized approximation problem*), and proves that the
circuit is satisfiable exactly when the formula is (`circuit_satisfiable_iff`), hence exactly
when the resulting `QS_p` system is fully satisfiable (`qSystem_fullySat_iff`).

The circuit computes the conjunction of the three-literal clauses. Wires `0, …, n-1` are the
inputs and gate `t` writes wire `n + t`. The first `n` gates negate the inputs; the next two
compute the constant `false = x₀ ∧ ¬x₀` and the initial accumulator `true`. Each clause then
uses a nine-gate block: it forms the first two literals' disjunction by De Morgan, then its
disjunction with the third literal, then the conjunction with the previous clause accumulator.
Every AND reads two different wires, so repeated source literals never introduce square
monomials in the HPS circuit-to-quadratic-system gadget.

The circuit has linear size. The polynomial-time encoded writer and NP membership are in
`PCP.HPS.EncodedReduction` and `PCP.HPS.EncodedNP`.
-/

namespace PCP.HPS
namespace ThreeSATReduction
open Games

theorem numVars_pos (φ : ThreeSAT) : 0 < φ.numVars := by
  have h := (φ.clauses.head φ.clauses_nonempty).lit1.var.isLt
  omega

/-- The `r`-th clause of `φ`, defaulting to the first clause when `r` is out of range. -/
def clauseAt (φ : ThreeSAT) (r : ℕ) : Clause φ.numVars :=
  if h : r < φ.clauses.length then φ.clauses[r] else φ.clauses.head φ.clauses_nonempty

/-- The wire carrying a literal: wire `v` for the positive literal `x_v`, and wire `n + v`
(the output of the negation gate on `x_v`) for `¬x_v`. -/
def literalRef {n : ℕ} (l : Literal n) : ℕ :=
  if l.polarity then l.var else n + l.var

theorem literalRef_lt {n : ℕ} (l : Literal n) : literalRef l < 2 * n := by
  have := l.var.isLt
  unfold literalRef
  split_ifs <;> omega

/-- The first wire of the nine-gate block of clause `r`. -/
def blockBase (n r : ℕ) : ℕ := 2 * n + 2 + 9 * r

/-- The wire holding the conjunction of the first `r` clauses (wire `2n + 1` holds `true`). -/
def accumulator (n r : ℕ) : ℕ := 2 * n + 1 + 9 * r

/-- Gate `j < 9` of the block of clause `r = (l₁ ∨ l₂ ∨ l₃)`, writing wire `blockBase n r + j`:
`¬l₁`, `¬l₂`, `¬l₁ ∧ ¬l₂`, `l₁ ∨ l₂`, `¬(l₁ ∨ l₂)`, `¬l₃`, `¬(l₁ ∨ l₂ ∨ l₃)`, the clause value
`l₁ ∨ l₂ ∨ l₃`, and finally its conjunction with `accumulator n r`. -/
def clauseGate (φ : ThreeSAT) (r j : ℕ) : RawGate :=
  let b := blockBase φ.numVars r
  let c := clauseAt φ r
  match j with
  | 0 => .not (literalRef c.lit1)
  | 1 => .not (literalRef c.lit2)
  | 2 => .and b (b + 1)
  | 3 => .not (b + 2)
  | 4 => .not (b + 3)
  | 5 => .not (literalRef c.lit3)
  | 6 => .and (b + 4) (b + 5)
  | 7 => .not (b + 6)
  | _ => .and (accumulator φ.numVars r) (b + 7)

/-- The number of gates: `n` input negations, two constant gates, and nine gates per clause. -/
def gateCount (φ : ThreeSAT) : ℕ := φ.numVars + 2 + 9 * φ.clauses.length

/-- Gate `t` of the circuit: negation of input `t` for `t < n`, then `x₀ ∧ ¬x₀ = false`, then
`¬false = true`, then the clause blocks `clauseGate`. -/
def gateAt (φ : ThreeSAT) (t : ℕ) : RawGate :=
  if t < φ.numVars then .not t
  else if t = φ.numVars then .and 0 φ.numVars
  else if t = φ.numVars + 1 then .not (2 * φ.numVars)
  else clauseGate φ ((t - (φ.numVars + 2)) / 9) ((t - (φ.numVars + 2)) % 9)

theorem clauseGate_wf (φ : ThreeSAT) (r j : ℕ) (hj : j < 9) :
    (clauseGate φ r j).maxRef < blockBase φ.numVars r + j := by
  have h1 := literalRef_lt (clauseAt φ r).lit1
  have h2 := literalRef_lt (clauseAt φ r).lit2
  have h3 := literalRef_lt (clauseAt φ r).lit3
  interval_cases j <;> simp only [clauseGate, RawGate.maxRef, Nat.max_lt]
  all_goals simp only [blockBase, accumulator] at *
  all_goals omega

theorem clauseGate_andDistinct (φ : ThreeSAT) (r j a b : ℕ) (hj : j < 9)
    (hg : clauseGate φ r j = .and a b) : a ≠ b := by
  interval_cases j <;> simp only [clauseGate, RawGate.and.injEq, reduceCtorEq] at hg
  all_goals simp only [blockBase, accumulator] at *
  all_goals omega

theorem gateAt_clause (φ : ThreeSAT) (r j : ℕ) (hj : j < 9) :
    gateAt φ (φ.numVars + 2 + (9 * r + j)) = clauseGate φ r j := by
  have hdiv : (9 * r + j) / 9 = r := by omega
  have hmod : (9 * r + j) % 9 = j := by omega
  simp [gateAt, show ¬ φ.numVars + 2 + (9 * r + j) < φ.numVars by omega,
    show φ.numVars + 2 + (9 * r + j) ≠ φ.numVars by omega,
    show φ.numVars + 2 + (9 * r + j) ≠ φ.numVars + 1 by omega,
    hdiv, hmod]

theorem gateAt_wf (φ : ThreeSAT) (t : ℕ) :
    (gateAt φ t).maxRef < φ.numVars + t := by
  have hn := numVars_pos φ
  unfold gateAt
  split_ifs with h1 h2 h3
  · simp only [RawGate.maxRef]; omega
  · simp only [RawGate.maxRef, Nat.max_lt]; omega
  · simp only [RawGate.maxRef]; omega
  · have hlow : φ.numVars + 2 ≤ t := by omega
    have hmod := Nat.mod_lt (t - (φ.numVars + 2)) (by omega : 0 < 9)
    have h := clauseGate_wf φ ((t - (φ.numVars + 2)) / 9)
      ((t - (φ.numVars + 2)) % 9) hmod
    have hdiv := Nat.div_add_mod (t - (φ.numVars + 2)) 9
    unfold blockBase at h
    omega

theorem gateAt_andDistinct (φ : ThreeSAT) (t a b : ℕ)
    (hg : gateAt φ t = .and a b) : a ≠ b := by
  have hn := numVars_pos φ
  unfold gateAt at hg
  split_ifs at hg with h1 h2 h3
  · simp only [RawGate.and.injEq] at hg; omega
  · exact clauseGate_andDistinct φ _ _ a b (Nat.mod_lt _ (by omega)) hg

/-- The straight-line program computing the conjunction of the clauses of `φ`; its output is the
last accumulator wire. -/
def program (φ : ThreeSAT) : RawProgram φ.numVars where
  numGates := gateCount φ
  gate := gateAt φ
  wf := fun t _ => gateAt_wf φ t
  andDistinct := fun t a b _ h => gateAt_andDistinct φ t a b h
  out := accumulator φ.numVars φ.clauses.length
  out_lt := by unfold accumulator gateCount; omega

/-- The Boolean circuit of `φ` (the HPS source circuit for Theorem 4.2). -/
def circuit (φ : ThreeSAT) : Circuit φ.numVars := (program φ).toCircuit

theorem circuit_numVars (φ : ThreeSAT) :
    (circuit φ).numVars = 2 * φ.numVars + 2 + 9 * φ.clauses.length := by
  simp only [circuit, RawProgram.toCircuit, program, gateCount]
  omega

theorem program_clause_lt (φ : ThreeSAT) (r j : ℕ)
    (hr : r < φ.clauses.length) (hj : j < 9) :
    φ.numVars + 2 + (9 * r + j) < (program φ).numGates := by
  change φ.numVars + 2 + (9 * r + j) < gateCount φ
  unfold gateCount
  omega

theorem program_clause_val (φ : ThreeSAT) (a : Fin φ.numVars → Bool) (r j : ℕ)
    (hr : r < φ.clauses.length) (hj : j < 9) :
    (program φ).val a (blockBase φ.numVars r + j) =
      (match clauseGate φ r j with
      | .not v => !(program φ).val a v
      | .and u v => (program φ).val a u && (program φ).val a v) := by
  have hi : blockBase φ.numVars r + j = φ.numVars + (φ.numVars + 2 + (9 * r + j)) := by
    unfold blockBase; omega
  have hg : (program φ).gate (φ.numVars + 2 + (9 * r + j)) = clauseGate φ r j :=
    gateAt_clause φ r j hj
  rw [hi]
  cases hc : clauseGate φ r j with
  | not v => exact (program φ).val_not a (program_clause_lt φ r j hr hj) (hg.trans hc)
  | and u v => exact (program φ).val_and a (program_clause_lt φ r j hr hj) (hg.trans hc)

theorem program_neg_val (φ : ThreeSAT) (a : Fin φ.numVars → Bool)
    (i : Fin φ.numVars) : (program φ).val a (φ.numVars + i.val) = !a i := by
  have ht : i.val < (program φ).numGates := by
    change i.val < gateCount φ; unfold gateCount; omega
  have hg : (program φ).gate i.val = .not i.val := by
    simp [program, gateAt, i.isLt]
  rw [(program φ).val_not a ht hg, (program φ).val_input a i.isLt]

theorem program_literal_val (φ : ThreeSAT) (a : Fin φ.numVars → Bool)
    (l : Literal φ.numVars) :
    (program φ).val a (literalRef l) = ThreeSAT.evalLiteral a l := by
  cases hp : l.polarity <;> simp [literalRef, ThreeSAT.evalLiteral, hp,
    program_neg_val, (program φ).val_input a l.var.isLt]

theorem program_true_val (φ : ThreeSAT) (a : Fin φ.numVars → Bool) :
    (program φ).val a (accumulator φ.numVars 0) = true := by
  have hn := numVars_pos φ
  have ht0 : φ.numVars < (program φ).numGates := by
    change φ.numVars < gateCount φ; unfold gateCount; omega
  have ht1 : φ.numVars + 1 < (program φ).numGates := by
    change φ.numVars + 1 < gateCount φ; unfold gateCount; omega
  have hg0 : (program φ).gate φ.numVars = .and 0 φ.numVars := by
    simp [program, gateAt]
  have hg1 : (program φ).gate (φ.numVars + 1) = .not (2 * φ.numVars) := by
    simp [program, gateAt]
  have hneg := program_neg_val φ a ⟨0, hn⟩
  have hfalse : (program φ).val a (2 * φ.numVars) = false := by
    rw [show 2 * φ.numVars = φ.numVars + φ.numVars by omega,
      (program φ).val_and a ht0 hg0, (program φ).val_input a hn]
    simp only [Nat.add_zero] at hneg
    rw [hneg]
    cases a ⟨0, hn⟩ <;> rfl
  change (program φ).val a (2 * φ.numVars + 1) = true
  rw [show 2 * φ.numVars + 1 = φ.numVars + (φ.numVars + 1) by omega,
    (program φ).val_not a ht1 hg1, hfalse]
  rfl

theorem program_clause_or_val (φ : ThreeSAT) (a : Fin φ.numVars → Bool)
    (r : ℕ) (hr : r < φ.clauses.length) :
    (program φ).val a (blockBase φ.numVars r + 7) =
      (ThreeSAT.evalLiteral a (clauseAt φ r).lit1 ||
        ThreeSAT.evalLiteral a (clauseAt φ r).lit2 ||
        ThreeSAT.evalLiteral a (clauseAt φ r).lit3) := by
  have h0 := program_clause_val φ a r 0 hr (by omega)
  have h1 := program_clause_val φ a r 1 hr (by omega)
  have h2 := program_clause_val φ a r 2 hr (by omega)
  have h3 := program_clause_val φ a r 3 hr (by omega)
  have h4 := program_clause_val φ a r 4 hr (by omega)
  have h5 := program_clause_val φ a r 5 hr (by omega)
  have h6 := program_clause_val φ a r 6 hr (by omega)
  have h7 := program_clause_val φ a r 7 hr (by omega)
  simp only [clauseGate] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [Nat.add_zero, program_literal_val] at h0 h1 h5
  rw [h7, h6, h4, h3, h2, h0, h1, h5]
  cases ThreeSAT.evalLiteral a (clauseAt φ r).lit1 <;>
    cases ThreeSAT.evalLiteral a (clauseAt φ r).lit2 <;>
      cases ThreeSAT.evalLiteral a (clauseAt φ r).lit3 <;> rfl

theorem program_accumulator_val (φ : ThreeSAT) (a : Fin φ.numVars → Bool) :
    ∀ r, r ≤ φ.clauses.length →
      (program φ).val a (accumulator φ.numVars r) =
        (φ.clauses.take r).all (fun c => ThreeSAT.evalLiteral a c.lit1 ||
          ThreeSAT.evalLiteral a c.lit2 || ThreeSAT.evalLiteral a c.lit3) := by
  intro r
  induction r with
  | zero => intro _; simp [program_true_val]
  | succ r ih =>
    intro hr
    have hrl : r < φ.clauses.length := by omega
    have h := program_clause_val φ a r 8 hrl (by omega)
    simp only [clauseGate] at h
    rw [show accumulator φ.numVars (r + 1) = blockBase φ.numVars r + 8 by
      unfold accumulator blockBase; omega, h, ih (by omega), program_clause_or_val φ a r hrl]
    rw [List.take_succ_eq_append_getElem hrl, List.all_append]
    simp [clauseAt, hrl]

/-- The circuit accepts an input exactly when the input satisfies `φ`. -/
theorem circuit_satByInput_iff (φ : ThreeSAT) (a : Fin φ.numVars → Bool) :
    (circuit φ).satByInput a ↔ ThreeSAT.satisfies φ a := by
  rw [circuit, (program φ).satByInput_toCircuit]
  change (program φ).val a (accumulator φ.numVars φ.clauses.length) = true ↔ _
  rw [program_accumulator_val φ a _ (le_refl _), List.take_length]
  simp only [List.all_eq_true, Bool.or_eq_true, ThreeSAT.satisfies, ThreeSAT.satisfiesClause,
    or_assoc]

/-- The circuit of `φ` is satisfiable if and only if `φ` is. -/
theorem circuit_satisfiable_iff (φ : ThreeSAT) :
    (circuit φ).Satisfiable ↔ ThreeSAT.IsSatisfiable φ := by
  simp only [Circuit.Satisfiable, ThreeSAT.IsSatisfiable]
  exact exists_congr (circuit_satByInput_iff φ)

/-- The HPS `QS_p` system of the circuit of `φ` (Theorem 4.2) is fully satisfiable if and only if
`φ` is satisfiable. -/
theorem qSystem_fullySat_iff (φ : ThreeSAT) (p : ℕ) [Fact p.Prime] :
    (∃ a, ((circuit φ).toQSystem (p := p)).fullySat a) ↔ ThreeSAT.IsSatisfiable φ := by
  rw [Circuit.toQSystem_fullySat_iff_satisfiable, circuit_satisfiable_iff]

end ThreeSATReduction
end PCP.HPS
