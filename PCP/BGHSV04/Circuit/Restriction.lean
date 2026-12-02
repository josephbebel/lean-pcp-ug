import Mathlib.Data.Finset.Card
import Mathlib.Tactic

import PCP.BGHSV04.Circuit.Basic

/-!
# Calculus of restrictions

A `Restriction nVars` fixes some variable labels and leaves the rest free.  This file adds the
operations needed to compose and account for them:

* `singleVarRestriction x b` — fix one variable;
* `compRestr` — composition with left priority (notation for `combine_restrictions`);
* `applyRestr ρ σ` — the assignment obtained by overriding `σ` with `ρ`, together with
  `applyRestr_compRestr` saying that composition of restrictions is composition of overrides;
* `FreeSet` bookkeeping: `FreeSet_compRestr` (intersection), and the count
  `FreeSet_singleVarRestriction_card : ... = nVars - 1` that drives every "restrict one variable and
  recurse" induction.
-/

set_option maxRecDepth 2000
set_option maxHeartbeats 400000

open scoped Nat
open Finset BigOperators
open Classical
namespace PCP.BGHSV04.TwoIndex

variable {nVars : ℕ}

open PCP.BGHSV04.TwoIndex.Circuit

/-! ### Restriction primitives -/

/-- Standard restriction fixing variable `x` to value `b`. -/
def singleVarRestriction (x : Fin nVars) (b : Bool) : Restriction nVars :=
  fun i => if i = x then some b else none

/-- Compose restrictions with left priority: if `ρ₁ i` is fixed, keep it; otherwise use `ρ₂ i`. -/
abbrev compRestr (ρ₁ ρ₂ : Restriction nVars) : Restriction nVars :=
  combine_restrictions ρ₁ ρ₂

/-- Apply a restriction to an assignment: fixed vars override `σ`. -/
def applyRestr (ρ : Restriction nVars) (σ : Fin nVars → Bool) : Fin nVars → Bool :=
  fun j => (ρ j).getD (σ j)

lemma applyRestr_compRestr (ρ₁ ρ₂ : Restriction nVars) (σ : Fin nVars → Bool) :
    applyRestr (compRestr ρ₁ ρ₂) σ = applyRestr ρ₁ (applyRestr ρ₂ σ) := by
  funext j
  cases h : ρ₁ j <;> simp [applyRestr, compRestr, Circuit.combine_restrictions, h]

/-! ### FreeSet bookkeeping -/

lemma FreeSet_compRestr (ρ₁ ρ₂ : Restriction nVars) :
    FreeSet (compRestr ρ₁ ρ₂) = FreeSet ρ₁ ∩ FreeSet ρ₂ := by
  classical
  ext j
  simp only [Finset.mem_inter, mem_FreeSet_iff]
  cases h1 : ρ₁ j <;> cases h2 : ρ₂ j <;>
    simp [compRestr, Circuit.combine_restrictions, h1, h2]

lemma FreeSet_singleVarRestriction_eq_erase (x : Fin nVars) (b : Bool) :
    FreeSet (singleVarRestriction (nVars := nVars) x b) = (Finset.univ : Finset (Fin nVars)).erase x := by
  classical
  unfold FreeSet singleVarRestriction
  ext i
  by_cases hi : i = x <;> simp [hi]

lemma FreeSet_singleVarRestriction_card (x : Fin nVars) (b : Bool) :
    (FreeSet (singleVarRestriction (nVars := nVars) x b)).card = nVars - 1 := by
  classical
  rw [FreeSet_singleVarRestriction_eq_erase (nVars := nVars) (x := x) (b := b)]
  have hx : x ∈ (Finset.univ : Finset (Fin nVars)) := Finset.mem_univ x
  simp [Finset.card_univ]


end PCP.BGHSV04.TwoIndex
