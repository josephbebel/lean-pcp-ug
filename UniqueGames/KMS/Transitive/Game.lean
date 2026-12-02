import UniqueGames.KMS.Transitive.Coloring
import Mathlib.Tactic

/-!
# KMS: transitive games with mixed 1-to-1 and 2-to-2 constraints

This file defines the constraint algebra of the transitive 2-to-2 game in Khot–Minzer–Safra
(KMS), *On Independent Sets, 2-to-2 Games and Grassmann Graphs*. A 1-to-1 constraint is a
permutation of the common alphabet `Fin n`; a 2-to-2 constraint is given by two 2-to-1 maps
`Fin n → Fin t` and accepts `(a, b)` when both maps send them to the same point. A `Game` is a
directed instance whose edges carry such constraints and which is reflexive, symmetric and
transitive along 1-to-1 edges. `composeOne` composes a 1-to-1 edge with the following edge, and
`transitive_composeOne` shows that the transitivity law determines the composite constraint.
-/

open scoped BigOperators
open BigOperators Finset

namespace UniqueGames.KMS
namespace TransitiveGame

noncomputable section

/-- A constraint over the common alphabet `Fin n`: either a 1-to-1 constraint given by a
permutation `σ`, or a 2-to-2 constraint given by two maps `π₁ π₂ : Fin n → Fin t`. -/
inductive Constraint (n t : ℕ)
  | oneToOne (σ : Equiv.Perm (Fin n))
  | twoToTwo (π₁ π₂ : Fin n → Fin t)

/-- The accepted-pair relation of a common-alphabet constraint. -/
def accepts {n t : ℕ} : Constraint n t → Fin n → Fin n → Prop
  | .oneToOne σ, a, b => σ a = b
  | .twoToTwo π₁ π₂, a, b => π₁ a = π₂ b

/-- A map `π : Fin n → Fin t` is 2-to-1: every fiber has exactly two elements. -/
def isTwoToOne {n t : ℕ} (π : Fin n → Fin t) : Prop :=
  ∀ g, (Finset.univ.filter (fun s => π s = g)).card = 2

/-- A constraint is valid when it is 1-to-1, or 2-to-2 with both maps 2-to-1. -/
def validConstraint {n t : ℕ} : Constraint n t → Prop
  | .oneToOne _ => True
  | .twoToTwo π₁ π₂ => isTwoToOne π₁ ∧ isTwoToOne π₂

/-- Two constraints are of the same kind: both 1-to-1 or both 2-to-2. The permutation or the
maps of the two constraints may differ. -/
def sameKind {n t : ℕ} : Constraint n t → Constraint n t → Prop
  | Constraint.oneToOne _, Constraint.oneToOne _ => True
  | Constraint.twoToTwo _ _, Constraint.twoToTwo _ _ => True
  | _, _ => False

/-- Composes the 1-to-1 constraint `σ` with the next constraint `c`: the result accepts `(a, b)`
exactly when `c` accepts `(σ a, b)` (`accepts_composeOne_iff`). -/
def composeOne {n t : ℕ} (σ : Equiv.Perm (Fin n)) :
    Constraint n t → Constraint n t
  | .oneToOne τ => .oneToOne (σ.trans τ)
  | .twoToTwo π₁ π₂ => .twoToTwo (π₁ ∘ σ) π₂

/-- Reverses the orientation of a constraint: `σ` becomes `σ⁻¹` and the two maps of a 2-to-2
constraint are swapped. -/
def reverseConstraint {n t : ℕ} : Constraint n t → Constraint n t
  | .oneToOne σ => .oneToOne σ.symm
  | .twoToTwo π₁ π₂ => .twoToTwo π₂ π₁

lemma accepts_reverse_iff {n t : ℕ} (c : Constraint n t)
    (a b : Fin n) :
    accepts (reverseConstraint c) b a ↔ accepts c a b := by
  cases c with
  | oneToOne σ =>
      change σ.symm b = a ↔ σ a = b
      constructor
      · intro h
        have h' := congrArg σ h
        simpa using h'.symm
      · intro h
        have h' := congrArg σ.symm h
        simpa using h'.symm
  | twoToTwo π₁ π₂ =>
      change π₂ b = π₁ a ↔ π₁ a = π₂ b
      exact eq_comm

lemma validConstraint_reverse {n t : ℕ} (c : Constraint n t)
    (hc : validConstraint c) : validConstraint (reverseConstraint c) := by
  cases c with
  | oneToOne σ => trivial
  | twoToTwo π₁ π₂ => exact ⟨hc.2, hc.1⟩

lemma isTwoToOne_comp_perm {n t : ℕ} (σ : Equiv.Perm (Fin n))
    (π : Fin n → Fin t) (hπ : isTwoToOne π) :
    isTwoToOne (π ∘ σ) := by
  intro g
  calc
    (Finset.univ.filter (fun s => (π ∘ σ) s = g)).card =
        (Finset.univ.filter (fun s => π s = g)).card := by
      apply Finset.card_bij'
        (fun s _ => σ s) (fun s _ => σ.symm s)
      · intro s hs
        simpa [Function.comp_def] using Finset.mem_filter.mp hs
      · intro s hs
        simpa [Function.comp_def] using Finset.mem_filter.mp hs
      · intro s hs
        simp
      · intro s hs
        simp
    _ = 2 := hπ g

lemma validConstraint_composeOne {n t : ℕ} (σ : Equiv.Perm (Fin n))
    {c : Constraint n t} (hc : validConstraint c) :
    validConstraint (composeOne σ c) := by
  cases c with
  | oneToOne τ => trivial
  | twoToTwo π₁ π₂ =>
      exact ⟨isTwoToOne_comp_perm σ π₁ hc.1, hc.2⟩

theorem accepts_composeOne_iff {n t : ℕ} (σ : Equiv.Perm (Fin n))
    (c : Constraint n t) (a b : Fin n) :
    accepts (composeOne σ c) a b ↔
      ∃ m, accepts (Constraint.oneToOne (n := n) (t := t) σ) a m ∧
        accepts c m b := by
  cases c <;> simp [composeOne, accepts, Function.comp_def]

/-- A directed game on vertex set `α` with alphabet `Fin n`, in which each ordered pair of
vertices carries at most one valid constraint, satisfying the transitivity law of the KMS
reduction:

* `diagonal`: every vertex has the identity 1-to-1 edge to itself;
* `symmetric`: every edge `u → v` has a reverse edge `v → u` of the same kind accepting the
  transposed pairs;
* `transitive`: a 1-to-1 edge `u → v` followed by an edge `v → w` yields an edge `u → w` of the
  same kind that accepts every composite pair.

The diagonal identity edge corresponds to the optional 1-to-1 edge inside each cloud in the
paper's reduction. With it, transitivity and symmetry together never force a loop constraint
that cannot be present. -/
structure Game (α : Type*) (n t : ℕ) where
  edge : α → α → Option (Constraint n t)
  valid_edge : ∀ {u v c}, edge u v = some c → validConstraint c
  diagonal : ∀ u, edge u u = some (.oneToOne 1)
  symmetric : ∀ {u v c}, edge u v = some c →
    ∃ c', edge v u = some c' ∧ sameKind c c' ∧
      ∀ {a b}, accepts c a b ↔ accepts c' b a
  transitive : ∀ {u v w : α} {σ : Equiv.Perm (Fin n)} {c : Constraint n t},
    edge u v = some (.oneToOne σ) →
    edge v w = some c →
    ∃ c', edge u w = some c' ∧ sameKind c c' ∧
      ∀ {a b d}, accepts (Constraint.oneToOne (n := n) (t := t) σ) a b →
      accepts c b d →
      accepts c' a d

theorem symmetric_oneToOne
    {α : Type*} {n t : ℕ} (G : Game α n t)
    {u v : α} {σ : Equiv.Perm (Fin n)}
    (hσ : G.edge u v = some (.oneToOne σ)) :
    ∃ ρ : Equiv.Perm (Fin n),
      G.edge v u = some (.oneToOne ρ) ∧ ρ = σ.symm := by
  obtain ⟨c', hEdge, hKind, hIff⟩ := G.symmetric hσ
  cases c' with
  | oneToOne ρ =>
      refine ⟨ρ, hEdge, ?_⟩
      ext b
      have hacc := (hIff (a := σ.symm b) (b := b)).1 (by simp [accepts])
      simpa using congrArg Fin.val hacc
  | twoToTwo π₁ π₂ =>
      simp [sameKind] at hKind

theorem transitive_oneToOne
    {α : Type*} [DecidableEq α] {n t : ℕ}
    (G : Game α n t) {u v w : α} {σ τ : Equiv.Perm (Fin n)}
    (hσ : G.edge u v = some (.oneToOne σ))
    (hτ : G.edge v w = some (.oneToOne τ)) :
    ∃ ρ : Equiv.Perm (Fin n),
      G.edge u w = some (.oneToOne ρ) ∧ ρ = σ.trans τ := by
  obtain ⟨c', hEdge, hKind, hImp⟩ := G.transitive hσ hτ
  cases c' with
  | oneToOne ρ =>
      refine ⟨ρ, hEdge, ?_⟩
      ext a
      have hacc := hImp (a := a) (b := σ a) (d := τ (σ a))
        (by simp [accepts]) (by simp [accepts])
      have hEq : ρ a = τ (σ a) := by
        simpa [accepts] using hacc
      simpa using congrArg Fin.val hEq
  | twoToTwo π₁ π₂ =>
      simp [sameKind] at hKind

/-- If `u → v` is the 1-to-1 edge `σ` and `v → w` carries `c`, then the edge `u → w` provided by
transitivity has the same kind as `c` and accepts exactly the pairs accepted by
`composeOne σ c`. For 2-to-2 constraints this uses that both fibers have size two. -/
theorem transitive_composeOne
    {α : Type*} {n t : ℕ} (G : Game α n t)
    {u v w : α} {σ : Equiv.Perm (Fin n)} {c : Constraint n t}
    (hσ : G.edge u v = some (.oneToOne σ))
    (hc : G.edge v w = some c) :
    ∃ c', G.edge u w = some c' ∧ sameKind c c' ∧
      ∀ a d, accepts c' a d ↔ accepts (composeOne σ c) a d := by
  obtain ⟨c', hEdge, hKind, hImp⟩ := G.transitive hσ hc
  have hcValid : validConstraint c := G.valid_edge hc
  have hc'Valid : validConstraint c' := G.valid_edge hEdge
  refine ⟨c', hEdge, hKind, ?_⟩
  cases c with
  | oneToOne τ =>
      cases c' with
      | oneToOne ρ =>
          intro a d
          have hρτ : ρ a = τ (σ a) := by
            have h := hImp (a := a) (b := σ a) (d := τ (σ a))
              (by simp [accepts]) (by simp [accepts])
            simpa [accepts] using h
          constructor
          · intro hρ
            have hτ : τ (σ a) = d := by rw [← hρτ, hρ]
            simpa [composeOne, accepts, Function.comp_def] using hτ
          · intro hτ
            have hτ' : τ (σ a) = d := by
              simpa [composeOne, accepts, Function.comp_def] using hτ
            have hρ : ρ a = d := hρτ.trans hτ'
            simpa [accepts] using hρ
      | twoToTwo π₁ π₂ =>
          simp [sameKind] at hKind
  | twoToTwo π₁ π₂ =>
      cases c' with
      | oneToOne ρ =>
          simp [sameKind] at hKind
      | twoToTwo ρ₁ ρ₂ =>
          intro a d
          have hπ₂ : isTwoToOne π₂ := hcValid.2
          have hρ₂ : isTwoToOne ρ₂ := hc'Valid.2
          let S : Finset (Fin n) :=
            Finset.univ.filter (fun d' => π₂ d' = π₁ (σ a))
          let T : Finset (Fin n) :=
            Finset.univ.filter (fun d' => ρ₂ d' = ρ₁ a)
          have hS_card : S.card = 2 := by
            simpa [S] using hπ₂ (π₁ (σ a))
          have hT_card : T.card = 2 := by
            simpa [T] using hρ₂ (ρ₁ a)
          have hST : S ⊆ T := by
            intro d' hd'
            have hd'π : π₁ (σ a) = π₂ d' :=
              (Finset.mem_filter.mp hd').2.symm
            have hacc := hImp (a := a) (b := σ a) (d := d')
              (by simp [accepts]) (by simpa [accepts] using hd'π)
            have hρ : ρ₁ a = ρ₂ d' := by simpa [accepts] using hacc
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ.symm⟩
          have hSTeq : S = T :=
            Finset.eq_of_subset_of_card_le hST (by
              simp [hS_card, hT_card])
          constructor
          · intro hρ
            have hdT : d ∈ T := by
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [accepts] using hρ.symm⟩
            have hdS : d ∈ S := by
              rw [hSTeq]
              exact hdT
            have hdπ : π₂ d = π₁ (σ a) :=
              (Finset.mem_filter.mp hdS).2
            simpa [composeOne, accepts, Function.comp_def] using hdπ.symm
          · intro hπ
            have hπ' : π₁ (σ a) = π₂ d := by
              simpa [composeOne, accepts, Function.comp_def] using hπ
            have hacc := hImp (a := a) (b := σ a) (d := d)
              (by simp [accepts]) (by simpa [accepts] using hπ')
            simpa [accepts] using hacc

end
end TransitiveGame
end UniqueGames.KMS
