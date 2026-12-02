import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded
import Mathlib.Tactic
import PCP.BGHSV04.Circuit.SingleIndex.Basic
import PCP.BGHSV04.Circuit.Arithmetic

/-!
# Support of circuit nodes

The support of a node `g` of a `Circuit` is the set of variables `i` for which some pair of
assignments differing only at `i` gives `g` different values. This file proves evaluation under a
restriction agrees with evaluation of the restricted circuit (`eval_restrict_canonical`), that
restriction only shrinks the support and keeps it inside the free variables
(`support_restrict_to_original`, `support_restrict_subset_free`), that the support of a gate lies
in the union of its parents' supports (with equality for disjoint parent supports and a
sensitive gate label, `support_union_core`), the support of variable and constant nodes, and the
inclusion of a critical gate's witness set in its support.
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

section GadgetHelpers

/-- Evaluating the restricted circuit at `σ` is evaluating `C` at `σ` overridden by `ρ`. -/
lemma eval_restrict_circuit {n : ℕ} {C : Circuit n} {ρ : Restriction n} {σ : Fin n → Bool} {g : Fin n} :
    eval (restrictCircuit C ρ) σ g = eval C (fun i => match ρ i with | none => σ i | some b => b) g := by
  have := circuit_well_founded C
  apply WellFounded.induction this g
  intro g' IH
  rw [eval_eq, eval_eq]
  cases h : C.node g' with
  | var j =>
    simp [restrictCircuit, h]
    cases hρ : ρ j with
    | none => simp
    | some b => simp
  | const b =>
    simp [restrictCircuit, h]
  | gate l u v =>
    simp [restrictCircuit, h]
    congr 1
    · apply IH
      exact Relation.TransGen.single (by simp [edgeTo, h])
    · apply IH
      exact Relation.TransGen.single (by simp [edgeTo, h])

end GadgetHelpers

/-- The support of node `g` in `C`: the variables `i` with `support C g i`. -/
noncomputable def supportSet {n} (C : Circuit n) (g : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => support C g i)

lemma critical_support_in_block_weak_fixed
    {α : Type*} [DecidableEq α]
    {support_C support_R : Finset α} {B : Finset α}
    (h_restrict : ∀ i ∈ B, i ∈ support_C ↔ i ∈ support_R)
    (h_outside : ∀ i ∉ B, i ∉ support_R) :
    support_C ∩ B = support_R := by
  ext i
  simp only [Finset.mem_inter]
  constructor
  · intro ⟨hi_C, hi_B⟩
    exact (h_restrict i hi_B).mp hi_C
  · intro hi_R
    by_cases hi_B : i ∈ B
    · exact ⟨(h_restrict i hi_B).mpr hi_R, hi_B⟩
    · exfalso
      exact h_outside i hi_B hi_R

/-- `k ≤ (2k)^(m-1)` for `k > 0` and `m ≥ 2`. -/
lemma support_bound_for_non_gates {k m : ℕ} (hk_pos : 0 < k) (hm : 2 ≤ m) :
    k ≤ (2 * k) ^ (m - 1) := by
  have hm_sub : 1 ≤ m - 1 := by omega
  calc k
    = k^1 := by simp
    _ ≤ (2*k)^1 := by simp; linarith
    _ ≤ (2*k)^(m - 1) := by
      apply Nat.pow_le_pow_right
      · linarith
      · exact hm_sub

/-- `|S| ≤ |S \ B| + |B|` for a support set `S` and a block `B` with `|B| = k`. -/
lemma support_outside_block_bound {α : Type*} {n k : ℕ}
    {supportSet : α → Fin n → Finset (Fin n)}
    {C : α} {g : Fin n} {B : Finset (Fin n)}
    (h_card_B : B.card = k) :
    (supportSet C g).card ≤ (supportSet C g \ B).card + k := by
  -- Split `S` as the disjoint union of `S ∩ B` and `S \ B`.
  have : (supportSet C g).card ≤ (supportSet C g ∩ B).card + (supportSet C g \ B).card := by
    rw [add_comm]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter (supportSet C g) B)]
    rw [Finset.sdiff_union_inter (supportSet C g) B]
  have h_bound : (supportSet C g ∩ B).card ≤ B.card :=
    Finset.card_le_card (Finset.inter_subset_right)
  linarith [h_card_B]

@[simp] lemma eval_restrict_canonical {n : ℕ} {C : Circuit n} {ρ : Restriction n} {τ : Fin n → Bool} {g : Fin n} :
    eval (restrictCircuit C ρ) τ g = eval C (fun i => match ρ i with | some b => b | none => τ i) g := by
  have : WellFounded (Relation.TransGen C.edgeTo) := circuit_well_founded C
  apply WellFounded.induction this g
  intro g' ih
  cases h_node : C.node g' with
  | var j =>
    cases h_ρ : ρ j with
    | none =>
      have h_restrict : (restrictCircuit C ρ).node g' = NodeKind.var j := by
        simp [restrictCircuit, h_node, h_ρ]
      rw [eval_var_general h_restrict, eval_var_general h_node]
      simp [h_ρ]
    | some b =>
      have h_restrict : (restrictCircuit C ρ).node g' = NodeKind.const b := by
        simp [restrictCircuit, h_node, h_ρ]
      rw [eval_const h_restrict, eval_var_general h_node]
      simp [h_ρ]
  | const b =>
    have h_restrict : (restrictCircuit C ρ).node g' = NodeKind.const b := by
      simp [restrictCircuit, h_node]
    rw [eval_const h_restrict, eval_const h_node]
  | gate f l r =>
    have h_restrict : (restrictCircuit C ρ).node g' = NodeKind.gate f l r := by
      simp [restrictCircuit, h_node]
    rw [eval_gate h_restrict, eval_gate h_node]
    have hl_edge : C.edgeTo l g' := by simp [Circuit.edgeTo, h_node]
    have hr_edge : C.edgeTo r g' := by simp [Circuit.edgeTo, h_node]
    have hl_anc : Relation.TransGen C.edgeTo l g' := Relation.TransGen.single hl_edge
    have hr_anc : Relation.TransGen C.edgeTo r g' := Relation.TransGen.single hr_edge
    rw [ih l hl_anc, ih r hr_anc]

/-- The support of a node in the restricted circuit is contained in its support in `C`. -/
@[simp] lemma support_restrict_subset {n : ℕ} {C : Circuit n} {ρ : Restriction n} {g : Fin n} :
    supportSet (restrictCircuit C ρ) g ⊆ supportSet C g := by
  intro i hi
  rw [supportSet, Finset.mem_filter] at hi ⊢
  constructor
  · exact Finset.mem_univ i
  · obtain ⟨σ₁, σ₂, h_agree, h_diff⟩ := hi.2
    let τ₁ := fun j => match ρ j with | some b => b | none => σ₁ j
    let τ₂ := fun j => match ρ j with | some b => b | none => σ₂ j
    have h_agree_τ : ∀ j, j ≠ i → τ₁ j = τ₂ j := by
      intro j hj
      simp only [τ₁, τ₂]
      cases ρ j
      · exact h_agree j hj
      · rfl
    have h_eval₁ : eval (restrictCircuit C ρ) σ₁ g = eval C τ₁ g := by
      dsimp [τ₁] at *
      simp [eval_restrict_canonical]
    have h_eval₂ : eval (restrictCircuit C ρ) σ₂ g = eval C τ₂ g := by
      dsimp [τ₂] at *
      simp [eval_restrict_canonical]
    have h_diff_τ : eval C τ₁ g ≠ eval C τ₂ g := by
      rw [← h_eval₁, ← h_eval₂]
      exact h_diff
    exact ⟨τ₁, τ₂, h_agree_τ, h_diff_τ⟩

/-- If `i` is in the support of a gate of the restricted circuit, it is in the support of one of
its parents. -/
lemma support_from_gate_to_parent {n : ℕ} {C : Circuit n} {ρ : Restriction n}
    {g l r : Fin n} {label : GateLabel}
    (hnode : (restrictCircuit C ρ).node g = NodeKind.gate label l r)
    {i : Fin n} (hi : support (restrictCircuit C ρ) g i) :
    support (restrictCircuit C ρ) l i ∨ support (restrictCircuit C ρ) r i := by
  unfold support at hi ⊢
  obtain ⟨σ₁, σ₂, h_diff, h_eval_diff⟩ := hi

  by_contra h_contra
  push Not at h_contra
  obtain ⟨h_not_l, h_not_r⟩ := h_contra

  have h_l_const : ∀ τ₁ τ₂, (∀ j, j ≠ i → τ₁ j = τ₂ j) →
    eval (restrictCircuit C ρ) τ₁ l = eval (restrictCircuit C ρ) τ₂ l := by
    intros τ₁ τ₂ h_diff_only_i
    exact h_not_l τ₁ τ₂ h_diff_only_i

  have h_r_const : ∀ τ₁ τ₂, (∀ j, j ≠ i → τ₁ j = τ₂ j) →
    eval (restrictCircuit C ρ) τ₁ r = eval (restrictCircuit C ρ) τ₂ r := by
    intros τ₁ τ₂ h_diff_only_i
    exact h_not_r τ₁ τ₂ h_diff_only_i

  have h_l_same := h_l_const σ₁ σ₂ h_diff
  have h_r_same := h_r_const σ₁ σ₂ h_diff

  have h_gate_same : eval (restrictCircuit C ρ) σ₁ g = eval (restrictCircuit C ρ) σ₂ g := by
    rw [eval_eq (restrictCircuit C ρ) σ₁ g, hnode]
    rw [eval_eq (restrictCircuit C ρ) σ₂ g, hnode]
    simp only [h_l_same, h_r_same]

  exact h_eval_diff h_gate_same

/-- Restatement of `support_from_gate_to_parent`. -/
lemma support_flows_to_some_parent {n : ℕ} {C : Circuit n} {ρ : Restriction n}
    {g l r i : Fin n} {label : GateLabel}
    (hnode : (restrictCircuit C ρ).node g = NodeKind.gate label l r)
    (hsupp : support (restrictCircuit C ρ) g i) :
    support (restrictCircuit C ρ) l i ∨ support (restrictCircuit C ρ) r i := by
  exact support_from_gate_to_parent hnode hsupp

/-- Existential form of `support_from_gate_to_parent`, for a gate of the original circuit. -/
lemma support_propagates_to_some_parent {n : ℕ} {C : Circuit n} {ρ : Restriction n}
    {g l r : Fin n} {label : GateLabel} {i : Fin n}
    (hnode : C.node g = NodeKind.gate label l r)
    (hsupp : support (restrictCircuit C ρ) g i) :
    ∃ parent, (parent = l ∨ parent = r) ∧ support (restrictCircuit C ρ) parent i := by
  have h_restricted : (restrictCircuit C ρ).node g = NodeKind.gate label l r := by
    simp [restrictCircuit, hnode]
  have h_some_parent := support_from_gate_to_parent h_restricted hsupp
  cases h_some_parent with
  | inl h_l =>
    use l
    exact ⟨Or.inl rfl, h_l⟩
  | inr h_r =>
    use r
    exact ⟨Or.inr rfl, h_r⟩

lemma eval_const_of_const
    {n : ℕ} {C : Circuit n} {ρ : Restriction n}
    {g : Fin n} {b : Bool}
    (h : (restrictCircuit C ρ).node g = NodeKind.const b) :
    ∀ σ, eval (restrictCircuit C ρ) σ g = b := by
  intro σ
  exact eval_const h

/-- The pair of parents of a gate node, or `none` for a variable or constant node. -/
def getparent {n} (C : Circuit n) (g : Fin n) : Option (Fin n × Fin n) :=
  match C.node g with
  | NodeKind.gate _ l r => some (l, r)
  | _ => none

/-- If `i` is in the support of a gate of `C`, it is in the support of one of its parents. -/
lemma support_from_gate_to_parent_core
    {n} {C : Circuit n} {g l r i : Fin n} {label : GateLabel}
    (hgate : C.node g = NodeKind.gate label l r)
    (hsupp : support C g i) :
    support C l i ∨ support C r i := by
  unfold support at hsupp ⊢
  obtain ⟨σ₁, σ₂, h_diff, h_eval_diff⟩ := hsupp

  by_contra h_contra
  push Not at h_contra
  obtain ⟨h_not_l, h_not_r⟩ := h_contra

  have h_l_const : ∀ τ₁ τ₂, (∀ j, j ≠ i → τ₁ j = τ₂ j) →
    eval C τ₁ l = eval C τ₂ l := by
    intros τ₁ τ₂ h_diff_only_i
    exact h_not_l τ₁ τ₂ h_diff_only_i

  have h_r_const : ∀ τ₁ τ₂, (∀ j, j ≠ i → τ₁ j = τ₂ j) →
    eval C τ₁ r = eval C τ₂ r := by
    intros τ₁ τ₂ h_diff_only_i
    exact h_not_r τ₁ τ₂ h_diff_only_i

  rw [eval_eq C σ₁ g, hgate] at h_eval_diff
  rw [eval_eq C σ₂ g, hgate] at h_eval_diff
  simp at h_eval_diff

  have h_l_same := h_l_const σ₁ σ₂ h_diff
  have h_r_same := h_r_const σ₁ σ₂ h_diff

  rw [h_l_same, h_r_same] at h_eval_diff
  exact h_eval_diff rfl

/-- The support of a gate with an input-sensitive label and parents of disjoint supports is the
union of the supports of its parents. This holds for any circuit, original or restricted. -/
lemma support_union_core
    {n : ℕ} {C₀ : Circuit n}
    {g l r : Fin n} {label : GateLabel}
    (hgate : C₀.node g = NodeKind.gate label l r)
    (hdisj : Disjoint (supportSet C₀ l) (supportSet C₀ r))
    (hsens : inputSensitive label) :
    supportSet C₀ g = supportSet C₀ l ∪ supportSet C₀ r := by
  ext i
  simp [supportSet, Finset.mem_union, Finset.mem_filter]
  constructor

  -- ⊆ direction: if i supports g, then i supports l or r
  · intro h_supp_g
    exact support_from_gate_to_parent_core hgate h_supp_g

  -- ⊇ direction: if i supports l or r, then i supports g
  · intro h_supp_parent
    cases h_supp_parent with
    | inl h_supp_l =>
      -- Case `i` in the support of `l`; by disjointness `i` is not in the support of `r`.
      have h_not_r : ¬support C₀ r i := by
        intro h_r
        have h_mem_l : i ∈ supportSet C₀ l := by
          exact Finset.mem_filter.2 ⟨Finset.mem_univ i, h_supp_l⟩
        have h_mem_r : i ∈ supportSet C₀ r := by
          exact Finset.mem_filter.2 ⟨Finset.mem_univ i, h_r⟩
        exact Finset.disjoint_left.1 hdisj h_mem_l h_mem_r

      unfold support at h_supp_l ⊢
      rcases h_supp_l with ⟨σ₁, σ₂, h_agree, h_diff_l⟩

      have h_eq_r : eval C₀ σ₁ r = eval C₀ σ₂ r := by
        by_contra h_neq
        exact h_not_r ⟨σ₁, σ₂, h_agree, h_neq⟩

      -- Sensitivity of the gate label in its first argument
      obtain ⟨x, h_sens_x⟩ := sensitive_first hsens (eval C₀ σ₁ r)

      have h_case : eval C₀ σ₁ l = x ∨ eval C₀ σ₁ l = !x := by
        cases eval C₀ σ₁ l <;> cases x <;> simp

      cases h_case with
      | inl h_eq =>
        have h_eq2 : eval C₀ σ₂ l = !x := by
          have h_neq : eval C₀ σ₂ l ≠ x := by
            intro h_contra
            rw [h_contra, ← h_eq] at h_diff_l
            exact h_diff_l rfl
          exact bool_not_eq_of_ne h_neq

        use σ₁, σ₂, h_agree
        have h1 : eval C₀ σ₁ g = label.eval (eval C₀ σ₁ l) (eval C₀ σ₁ r) :=
          by simpa using (eval_gate (C := C₀) (σ := σ₁) hgate)
        have h2 : eval C₀ σ₂ g = label.eval (eval C₀ σ₂ l) (eval C₀ σ₂ r) :=
          by simpa using (eval_gate (C := C₀) (σ := σ₂) hgate)
        rw [h1, h2, h_eq, h_eq2, ← h_eq_r]
        simp only [GateLabel.eval]
        exact h_sens_x

      | inr h_eq =>
        have h_eq2 : eval C₀ σ₂ l = x := by
          have h_neq : eval C₀ σ₂ l ≠ !x := by
            intro h_contra
            rw [h_contra, ← h_eq] at h_diff_l
            exact h_diff_l rfl
          rw [bool_not_eq_of_ne h_neq]
          simp

        refine ⟨σ₂, σ₁, ?agree1, ?diff1⟩
        · intro j hj; symm; exact h_agree j hj
        · have h1 : eval C₀ σ₂ g = label.eval (eval C₀ σ₂ l) (eval C₀ σ₂ r) :=
            by simpa using (eval_gate (C := C₀) (σ := σ₂) hgate)
          have h2 : eval C₀ σ₁ g = label.eval (eval C₀ σ₁ l) (eval C₀ σ₁ r) :=
            by simpa using (eval_gate (C := C₀) (σ := σ₁) hgate)
          rw [h1, h2, h_eq2, h_eq, h_eq_r]
          simp only [GateLabel.eval]
          rwa [h_eq_r] at h_sens_x

    | inr h_supp_r =>
      -- Case `i` in the support of `r`: symmetric, with `l` and `r` exchanged.
      have h_not_l : ¬support C₀ l i := by
        intro h_l
        have h_mem_l : i ∈ supportSet C₀ l := by
          exact Finset.mem_filter.2 ⟨Finset.mem_univ i, h_l⟩
        have h_mem_r : i ∈ supportSet C₀ r := by
          exact Finset.mem_filter.2 ⟨Finset.mem_univ i, h_supp_r⟩
        exact Finset.disjoint_left.1 hdisj h_mem_l h_mem_r

      unfold support at h_supp_r ⊢
      rcases h_supp_r with ⟨σ₁, σ₂, h_agree, h_diff_r⟩

      have h_eq_l : eval C₀ σ₁ l = eval C₀ σ₂ l := by
        by_contra h_neq
        exact h_not_l ⟨σ₁, σ₂, h_agree, h_neq⟩

      -- Sensitivity of the gate label in its second argument
      obtain ⟨y, h_sens_y⟩ := sensitive_second hsens (eval C₀ σ₁ l)

      have h_case : eval C₀ σ₁ r = y ∨ eval C₀ σ₁ r = !y := by
        cases eval C₀ σ₁ r <;> cases y <;> simp

      cases h_case with
      | inl h_eq =>
        have h_eq2 : eval C₀ σ₂ r = !y := by
          have h_neq : eval C₀ σ₂ r ≠ y := by
            intro h_contra
            rw [h_contra, ← h_eq] at h_diff_r
            exact h_diff_r rfl
          exact bool_not_eq_of_ne h_neq

        use σ₁, σ₂, h_agree
        have h1 : eval C₀ σ₁ g = label.eval (eval C₀ σ₁ l) (eval C₀ σ₁ r) :=
          by simpa using (eval_gate (C := C₀) (σ := σ₁) hgate)
        have h2 : eval C₀ σ₂ g = label.eval (eval C₀ σ₂ l) (eval C₀ σ₂ r) :=
          by simpa using (eval_gate (C := C₀) (σ := σ₂) hgate)
        rw [h1, h2, h_eq_l, h_eq, h_eq2]
        simp only [GateLabel.eval]
        rwa [h_eq_l] at h_sens_y

      | inr h_eq =>
        have h_eq2 : eval C₀ σ₂ r = y := by
          have h_neq : eval C₀ σ₂ r ≠ !y := by
            intro h_contra
            rw [h_contra, ← h_eq] at h_diff_r
            exact h_diff_r rfl
          rw [bool_not_eq_of_ne h_neq]
          simp

        refine ⟨σ₂, σ₁, ?agree2, ?diff2⟩
        · intro j hj; symm; exact h_agree j hj
        · have h1 : eval C₀ σ₂ g = label.eval (eval C₀ σ₂ l) (eval C₀ σ₂ r) :=
            by simpa using (eval_gate (C := C₀) (σ := σ₂) hgate)
          have h2 : eval C₀ σ₁ g = label.eval (eval C₀ σ₁ l) (eval C₀ σ₁ r) :=
            by simpa using (eval_gate (C := C₀) (σ := σ₁) hgate)
          rw [h1, h2, ← h_eq_l, h_eq2, h_eq]
          simp only [GateLabel.eval]
          exact h_sens_y

/-- In the restricted circuit, the support of a gate lies in the union of the supports of its
parents. -/
lemma support_union_restrict {n : ℕ} {C : Circuit n} {ρ : Restriction n}
    (hPruned : isPruned C)
    {g l r : Fin n} {label : GateLabel}
    (hnode : (restrictCircuit C ρ).node g = NodeKind.gate label l r) :
    supportSet (restrictCircuit C ρ) g ⊆ supportSet (restrictCircuit C ρ) l ∪ supportSet (restrictCircuit C ρ) r := by
  intro i hi
  simp [supportSet, Finset.mem_union] at hi ⊢
  have h_parent := support_from_gate_to_parent hnode hi
  cases' h_parent with hl hr
  · left; exact hl
  · right; exact hr

/-- If `σ` agrees with `τ` on the free variables of `ρ` and with `ρ` on the fixed ones, then the
restricted circuit at `τ` and `C` at `σ` give the same value. -/
lemma eval_restrict_agree {n : ℕ} {C : Circuit n} {ρ : Restriction n} {σ τ : Fin n → Bool} {g : Fin n}
    (h_agree : ∀ i, i ∈ FreeSet ρ → σ i = τ i)
    (h_respects : ∀ i b, ρ i = some b → σ i = b) :
    eval (restrictCircuit C ρ) τ g = eval C σ g := by
  rw [eval_restrict_canonical]
  congr
  ext i
  by_cases h : i ∈ FreeSet ρ
  · have h_none : ρ i = none := mem_FreeSet_iff.mp h
    simp [h_none]
    exact (h_agree i h).symm
  · have h_some : ρ i ≠ none := by
      intro h_none
      have : i ∈ FreeSet ρ := mem_FreeSet_iff.mpr h_none
      contradiction
    obtain ⟨b, hb⟩ : ∃ b, ρ i = some b := by
      cases h' : ρ i with
      | none => contradiction
      | some b => exact ⟨b, rfl⟩
    simp [hb, h_respects i b hb]

/-- If `i` is in the support of `g` in the restricted circuit, then `i` is free in `ρ` and in the
support of `g` in `C`. -/
lemma support_restrict_to_original {n : ℕ} {C : Circuit n} {ρ : Restriction n}
    {g i : Fin n} :
    support (restrictCircuit C ρ) g i →
      (i ∈ FreeSet ρ ∧ support C g i) := by
  intro ⟨σ₁, σ₂, hdiff, heval_diff⟩
  constructor
  · rw [mem_FreeSet_iff]
    by_contra hbound
    push Not at hbound
    obtain ⟨b, hb⟩ : ∃ b, ρ i = some b := by
      cases h : ρ i with
      | none => contradiction
      | some b => exact ⟨b, rfl⟩

    have h_same : eval (restrictCircuit C ρ) σ₁ g = eval (restrictCircuit C ρ) σ₂ g := by
      rw [eval_restrict_canonical, eval_restrict_canonical]
      congr 1
      ext j
      split
      · rfl
      · rename_i h_none
        by_cases hji : j = i
        · subst hji
          rw [hb] at h_none
          simp at h_none
        · exact hdiff j hji

    exact heval_diff h_same

  · let τ₁ := fun j => match ρ j with | some b => b | none => σ₁ j
    let τ₂ := fun j => match ρ j with | some b => b | none => σ₂ j
    use τ₁, τ₂
    constructor
    · intro j hj
      simp only [τ₁, τ₂]
      split
      · rfl
      · exact hdiff j hj
    · have h₁ : eval (restrictCircuit C ρ) σ₁ g = eval C τ₁ g := eval_restrict_canonical
      have h₂ : eval (restrictCircuit C ρ) σ₂ g = eval C τ₂ g := eval_restrict_canonical
      rw [← h₁, ← h₂]
      exact heval_diff

/-- The support in the restricted circuit lies in the original support and in the free
variables. -/
lemma support_restrict_subset_free {n : ℕ} {C : Circuit n} {ρ : Restriction n} {g : Fin n}
    {B : Finset (Fin n)} (hB : B = FreeSet ρ) :
    supportSet (restrictCircuit C ρ) g ⊆ supportSet C g ∩ B := by
  intro i hi
  simp only [supportSet, Finset.mem_inter, Finset.mem_filter] at hi ⊢
  obtain ⟨_, hi_supp⟩ := hi
  obtain ⟨hi_free, hi_orig⟩ := support_restrict_to_original hi_supp
  exact ⟨⟨Finset.mem_univ i, hi_orig⟩, hB ▸ hi_free⟩

lemma support_flows_to_gate {n : ℕ} {C : Circuit n} {g l r : Fin n} {label : GateLabel}
    (hgate : C.node g = NodeKind.gate label l r) :
    supportSet C g ⊆ supportSet C l ∪ supportSet C r := by
  intro i hi
  simp only [supportSet, Finset.mem_union, Finset.mem_filter] at hi ⊢
  obtain ⟨_, hsupp⟩ := hi

  by_contra h_neither
  have h_not_l : ¬support C l i := by
    intro hl
    apply h_neither
    left
    exact ⟨Finset.mem_univ i, hl⟩
  have h_not_r : ¬support C r i := by
    intro hr
    apply h_neither
    right
    exact ⟨Finset.mem_univ i, hr⟩

  obtain ⟨σ₁, σ₂, hdiff, heval_diff⟩ := hsupp

  have h_l_same : eval C σ₁ l = eval C σ₂ l := by
    by_contra h_ne
    exact h_not_l ⟨σ₁, σ₂, hdiff, h_ne⟩

  have h_r_same : eval C σ₁ r = eval C σ₂ r := by
    by_contra h_ne
    exact h_not_r ⟨σ₁, σ₂, hdiff, h_ne⟩

  have h_g_same : eval C σ₁ g = eval C σ₂ g := by
    rw [eval_gate hgate, eval_gate hgate, h_l_same, h_r_same]

  exact heval_diff h_g_same

lemma support_union_bound {n : ℕ} {C : Circuit n} {g l r : Fin n} {label : GateLabel}
    (hnode : C.node g = NodeKind.gate label l r) :
    (supportSet C g).card ≤ (supportSet C l).card + (supportSet C r).card := by
  have h_subset : supportSet C g ⊆ supportSet C l ∪ supportSet C r := by
    exact support_flows_to_gate hnode
  calc (supportSet C g).card
    ≤ (supportSet C l ∪ supportSet C r).card := Finset.card_le_card h_subset
    _ ≤ (supportSet C l).card + (supportSet C r).card := Finset.card_union_le _ _

lemma support_in_parent
    {n : ℕ} {C : Circuit n} {ρ : Restriction n}
    {g l r i : Fin n} {label : GateLabel}
    (hnode : C.node g = NodeKind.gate label l r)
    (hsupp : support (restrictCircuit C ρ) g i) :
    support (restrictCircuit C ρ) l i
  ∨ support (restrictCircuit C ρ) r i := by
  have hrestrict_node : (restrictCircuit C ρ).node g = NodeKind.gate label l r := by
    simp [restrictCircuit, hnode]
  exact support_from_gate_to_parent hrestrict_node hsupp

/-- A list of nodes from `i` to `g` in which every node other than `i` is a gate whose support in
the restricted circuit is `{i}`. Consecutive entries are not required to be joined by edges. -/
def isUnaryPath {n : ℕ} (C : Circuit n) (ρ : Restriction n) (g i : Fin n) : Prop :=
  ∃ path : List (Fin n),
    path.head? = some i ∧
    path.getLast? = some g ∧
    (∀ j ∈ path, j ≠ i → isGate C.node j) ∧
    (∀ j ∈ path, j ≠ i → supportSet (restrictCircuit C ρ) j = {i})

/-- The support of any node in the restricted circuit consists of free variables. -/
lemma support_subset_free_in_restricted {n : ℕ} {C : Circuit n} {ρ : Restriction n} {g : Fin n} :
    supportSet (restrictCircuit C ρ) g ⊆ FreeSet ρ := by
  intro i hi
  rw [supportSet, Finset.mem_filter] at hi
  have h_supp : support (restrictCircuit C ρ) g i := hi.2
  exact (support_restrict_to_original h_supp).1

/-- Every witness variable supported at a gate is supported at one of its parents. -/
lemma support_partition {n : ℕ} {C : Circuit n} {ρ : Restriction n}
    {g l r : Fin n} {label : GateLabel} {W : Finset (Fin n)}
    (hgate : (restrictCircuit C ρ).node g = NodeKind.gate label l r)
    (hcrit : ∀ i, i ∈ W → support (restrictCircuit C ρ) g i) :
    ∀ i ∈ W, support (restrictCircuit C ρ) l i ∨ support (restrictCircuit C ρ) r i := by
  intro i hi
  have h_supp := hcrit i hi
  exact support_from_gate_to_parent hgate h_supp

/-- A variable node has support of size at most one. -/
lemma support_var_le_one {n : ℕ} {C : Circuit n} {g : Fin n} {j : Fin n}
    (h : C.node g = NodeKind.var j) :
    (supportSet C g).card ≤ 1 := by
  -- `eval C σ g` is just `σ j`, hence only position `j`
  -- can possibly influence the value.
  have hsub : supportSet C g ⊆ {j} := by
    intro i hi
    rw [supportSet, Finset.mem_filter] at hi
    have hi_support : support C g i := hi.2
    obtain ⟨σ₁, σ₂, hAgree, hDiff⟩ := hi_support
    have h₁ : eval C σ₁ g = σ₁ j := by
      rw [eval_var_general h]
    have h₂ : eval C σ₂ g = σ₂ j := by
      rw [eval_var_general h]
    -- If `i ≠ j` then σ₁ j = σ₂ j so the outputs cannot differ
    by_cases hij : i = j
    · simp [hij]
    · have : σ₁ j = σ₂ j := hAgree j (Ne.symm hij)
      have : eval C σ₁ g = eval C σ₂ g := by
        rw [h₁, h₂, this]
      exact absurd this hDiff
  exact Finset.card_le_card hsub

/-- A constant node has empty support. -/
lemma support_const_empty {n : ℕ} {C : Circuit n} {g : Fin n} {b : Bool}
    (h : C.node g = NodeKind.const b) :
    (supportSet C g).card = 0 := by
  have : supportSet C g = ∅ := by
    ext i
    simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h_support
      obtain ⟨σ₁, σ₂, hAgree, hDiff⟩ := h_support
      have h₁ : eval C σ₁ g = b := by rw [eval_eq, h]
      have h₂ : eval C σ₂ g = b := by rw [eval_eq, h]
      have : eval C σ₁ g = eval C σ₂ g := by rw [h₁, h₂]
      exact absurd this hDiff
    · intro h
      cases h
  rw [this]
  simp

/-- `|s| ≤ |t| + |u|` when `s ⊆ t ∪ u`. -/
lemma card_subset_union {α} [DecidableEq α] {s t u : Finset α}
    (hsub : s ⊆ t ∪ u) :
    s.card ≤ t.card + u.card := by
  have := Finset.card_le_card hsub
  calc s.card
    ≤ (t ∪ u).card := this
    _ ≤ t.card + u.card := Finset.card_union_le _ _

/-- A fixed variable is in the support of no node of the restricted circuit. -/
lemma fixed_not_in_support {n : ℕ} {C : Circuit n} {ρ : Restriction n} {g k : Fin n}
    (hk_fixed : k ∉ FreeSet ρ) :
    ¬support (restrictCircuit C ρ) g k := by
  intro h_supp
  obtain ⟨σ₁, σ₂, h_diff, h_eval_diff⟩ := h_supp
  have ⟨b, hb⟩ : ∃ b, ρ k = some b := by
    simp [FreeSet] at hk_fixed
    push Not at hk_fixed
    cases hρ : ρ k with
    | none => exact absurd hρ hk_fixed
    | some b => exact ⟨b, rfl⟩
  have : (restrictCircuit C ρ).node k ≠ NodeKind.var k := by
    simp [restrictCircuit]
    cases hC : C.node k with
    | var j =>
      by_cases hj : j = k
      · subst hj
        simp [hb]
      · cases hρj : ρ j with
        | some b' =>
          simp [hρj]
        | none =>
          simp [hρj]
          intro h
          have : j = k := by
            cases h
            rfl
          exact hj this
    | const c =>
      simp
    | gate l u v =>
      simp
  -- Contradiction with `h_supp`: since `k` is fixed, the two assignments extend to the same
  -- assignment of `C`, so the restricted circuit gives them the same value.
  have h_same₁ : eval (restrictCircuit C ρ) σ₁ g = eval C (fun j => match ρ j with | some b' => b' | none => σ₁ j) g :=
    eval_restrict_canonical
  have h_same₂ : eval (restrictCircuit C ρ) σ₂ g = eval C (fun j => match ρ j with | some b' => b' | none => σ₂ j) g :=
    eval_restrict_canonical
  have h_ext_same : (fun j => match ρ j with | some b' => b' | none => σ₁ j) =
                    (fun j => match ρ j with | some b' => b' | none => σ₂ j) := by
    ext j
    cases h : ρ j with
    | some b' => simp
    | none =>
      by_cases hj : j = k
      · subst hj
        rw [hb] at h
        simp at h
      · exact h_diff j hj
  rw [h_same₁, h_same₂, h_ext_same] at h_eval_diff
  exact h_eval_diff rfl

/-- The witness set of a critical gate is contained in its support in the restricted circuit. -/
lemma witness_subset_support_restrict {n : ℕ} {C : Circuit n}
    {B : Finset (Fin n)} {ρ : Restriction n} {T : TwoOrMore} {W : Finset (Fin n)} {g : Fin n}
    (hCrit : Critical C B ρ T W g) :
    W ⊆ supportSet (restrictCircuit C ρ) g := by
  intro i hi
  simp [supportSet]
  exact hCrit.supp i hi

/-- The witness set of a critical gate is contained in its support in the original circuit. -/
lemma witness_subset_support_original {n : ℕ} {C : Circuit n}
    {B : Finset (Fin n)} {ρ : Restriction n} {T : TwoOrMore} {W : Finset (Fin n)} {g : Fin n}
    (hCrit : Critical C B ρ T W g) :
    W ⊆ supportSet C g := by
  have hW_sub : W ⊆ B := hCrit.witness.1
  have hB_free : B ⊆ FreeSet ρ := by
    rw [← hCrit.free]

  intro i hi
  simp [supportSet]
  have hi_free : i ∈ FreeSet ρ := by
    apply hB_free
    apply hW_sub
    exact hi

  have h_supp_restrict : support (restrictCircuit C ρ) g i := hCrit.supp i hi
  exact (support_restrict_to_original h_supp_restrict).2
end PCP.BGHSV04.SingleIndex
