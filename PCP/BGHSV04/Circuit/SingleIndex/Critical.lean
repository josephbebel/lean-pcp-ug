import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded
import Mathlib.Tactic
import PCP.BGHSV04.Circuit.SingleIndex.Basic
import PCP.BGHSV04.Circuit.SingleIndex.Support

/-!
# Critical gates: basic consequences

Elementary consequences of the definition of a `Critical` gate (a gate `g` of `C` whose support
in the restricted circuit contains the witness set `W`, while the support of no ancestor of `g`
does): the support dichotomy at an ancestor, the minimality violation, the fact that no ancestor
of a critical gate is critical, and the inclusion of `W` in the support.
-/

namespace PCP.BGHSV04.SingleIndex
set_option linter.unusedVariables false
set_option maxRecDepth 2000
set_option maxHeartbeats 400000

open scoped Nat
open Finset BigOperators
open WellFounded
open Nat
open Classical
open Circuit

universe u

/--
Support dichotomy for an ancestor gate: either some variable in `W` is unsupported at `h`, or
every variable in `W` is supported there. This is an instance of excluded middle; the hypotheses
`h_crit` and `h_anc` are not used. The second case contradicts minimality by
`critical_minimality_violation`.
-/
theorem critical_support_inheritance {B : Finset (Fin n)} {ρ : Restriction n}
    {T : TwoOrMore} {W : Finset (Fin n)} {g h : Fin n}
    (h_crit : Critical C B ρ T W g)
    (h_anc : C.Ancestor h g) :
    (∃ i ∈ W, ¬support (restrictCircuit C ρ) h i) ∨
    (∀ i ∈ W, support (restrictCircuit C ρ) h i) := by
  classical
  by_cases h_all_supp : ∀ i ∈ W, support (restrictCircuit C ρ) h i
  · right; exact h_all_supp
  · left
    push Not at h_all_supp
    exact h_all_supp

/-- If an ancestor `h` of the critical gate `g` supports every variable of `W`, the minimality
condition of `g` is violated. -/
theorem critical_minimality_violation {B : Finset (Fin n)} {ρ : Restriction n}
    {T : TwoOrMore} {W : Finset (Fin n)} {g h : Fin n}
    (h_crit : Critical C B ρ T W g)
    (h_anc : C.Ancestor h g)
    (h_all_supp : ∀ i ∈ W, support (restrictCircuit C ρ) h i) :
    False := by
  exact h_crit.minimal h h_anc h_all_supp

/-- No ancestor of a critical gate `g` is critical, since it would support all of `W`. -/
lemma critical_gate_minimal_depth {n : ℕ} {C : Circuit n} {B : Finset (Fin n)}
    {ρ : Restriction n} {T : TwoOrMore} {W : Finset (Fin n)} {g : Fin n}
    (hCrit : Critical C B ρ T W g) :
    ∀ h, Critical C B ρ T W h →
    (∀ k, C.Ancestor k g → ¬Critical C B ρ T W k) := by
  intro h hCrit_h k h_anc_k hCrit_k
  exact hCrit.minimal k h_anc_k hCrit_k.supp

/-- Every critical gate supports all variables in its witness set (and possibly others). -/
lemma critical_supports_witness
    {n : ℕ} {C : Circuit n}
    {B : Finset (Fin n)} {ρ : Restriction n} {T : TwoOrMore} {W : Finset (Fin n)} {g : Fin n}
    (hCrit : Critical C B ρ T W g) :
    W ⊆ supportSet (restrictCircuit C ρ) g := by
  intro i hi
  simp [supportSet]
  exact hCrit.supp i hi
end PCP.BGHSV04.SingleIndex
