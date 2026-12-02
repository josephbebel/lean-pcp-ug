import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Copy-chain expansion of a finite incidence relation

For a finite incidence relation `I` with maps `source : I → α` and `target : I → β`, this file
constructs the graph underlying the usual fan-out-two normal form.  Every source `a` gets one
initial copy edge and a chain of copies indexed by its source fiber.  A copy has at most two
outgoing edges: one to the target of its incidence and one to the next copy in the chain
(`edgeSourceFiber_card_le_two`).  The Boolean circuit realization, with projection gates and
acyclicity, is `TwoIndex.FanoutCircuit.fanoutCircuit`.
-/

namespace PCP.BGHSV04.TwoIndex
namespace FanoutChain

noncomputable section

open Classical

variable {I α β : Type*}
variable [Fintype I]
variable [DecidableEq α]

/-- The fiber of `source` over `a`: the incidences whose source is `a`. -/
def sourceFiber (source : I → α) (a : α) :=
  {e : I // source e = a}

instance sourceFiber_fintype (source : I → α) (a : α) :
    Fintype (sourceFiber source a) :=
  Fintype.subtype (Finset.univ.filter (fun e : I => source e = a)) (by
    intro e
    simp [])

/-- The copies of the sources: one copy of `a` for each incidence in its fiber, numbered by
`Fin` of the fiber's size. -/
abbrev Copy (source : I → α) :=
  Σ a : α, Fin (Fintype.card (sourceFiber source a))

/-- The sources with nonempty fiber, each of which receives an initial copy edge. -/
abbrev Initial (source : I → α) :=
  {a : α // Nonempty (sourceFiber source a)}

/-- The copy assigned to an incidence `e`: its position in the fiber of `source e`. -/
def copyIndex (source : I → α) (e : I) : Copy source :=
  let z : sourceFiber source (source e) := ⟨e, rfl⟩
  ⟨source e, (Fintype.equivFin (sourceFiber source (source e))) z⟩

/-- The incidence assigned to a copy; a left inverse of `copyIndex`. -/
def copyIndexInv (source : I → α) (z : Copy source) : I :=
  ((Fintype.equivFin (sourceFiber source z.1)).symm z.2).1

lemma copyIndexInv_copyIndex (source : I → α) (e : I) :
    copyIndexInv source (copyIndex source e) = e := by
  let E := Fintype.equivFin (sourceFiber source (source e))
  have h := E.symm_apply_apply
    (show sourceFiber source (source e) from ⟨e, rfl⟩)
  exact congrArg Subtype.val h

lemma copyIndex_injective_on_fiber (source : I → α) {e₁ e₂ : I}
    (hcopy : copyIndex source e₁ = copyIndex source e₂) :
    e₁ = e₂ := by
  calc
    e₁ = copyIndexInv source (copyIndex source e₁) :=
      (copyIndexInv_copyIndex source e₁).symm
    _ = copyIndexInv source (copyIndex source e₂) := congrArg _ hcopy
    _ = e₂ := copyIndexInv_copyIndex source e₂

variable [Fintype α]

instance initial_fintype (source : I → α) : Fintype (Initial source) := by
  classical
  exact Fintype.subtype
    (Finset.univ.filter (fun a : α => Nonempty (sourceFiber source a))) (by
      intro a
      simp [])

/-- The first copy (index `0`) of a source with nonempty fiber. -/
def initialCopy (source : I → α) (a : Initial source) : Copy source :=
  ⟨a.1, ⟨0, by
    have hpos : 0 < Fintype.card (sourceFiber source a.1) :=
      Fintype.card_pos_iff.mpr a.2
    omega⟩⟩

/-- The next copy of the same source in the chain. -/
def nextCopy (source : I → α) (z : Copy source)
    (h : z.2.1 + 1 < Fintype.card (sourceFiber source z.1)) : Copy source :=
  ⟨z.1, ⟨z.2.1 + 1, h⟩⟩

/-- The chain edges: copies that have a successor in their chain. -/
abbrev ChainEdge (source : I → α) :=
  {z : Copy source // z.2.1 + 1 < Fintype.card (sourceFiber source z.1)}

instance chainEdge_fintype (source : I → α) : Fintype (ChainEdge source) :=
  Fintype.subtype
    (Finset.univ.filter
      (fun z : Copy source => z.2.1 + 1 < Fintype.card (sourceFiber source z.1))) (by
    intro z
    simp [])

/-- The edges of the expanded graph: initial edges (source to its first copy), chain edges (copy
to next copy) and one incidence edge per element of `I` (copy to target). -/
abbrev Edge (source : I → α) :=
  Initial source ⊕ ChainEdge source ⊕ I

/-- The vertices of the expanded graph: sources, copies and targets. -/
abbrev Vertex (source : I → α) (_target : I → β) :=
  α ⊕ Copy source ⊕ β

/-- The tail of an edge of the expanded graph. -/
def edgeSource (source : I → α) (target : I → β) :
    Edge source → Vertex source target
  | Sum.inl a => Sum.inl a.1
  | Sum.inr (Sum.inl z) => Sum.inr (Sum.inl z.1)
  | Sum.inr (Sum.inr e) => Sum.inr (Sum.inl (copyIndex source e))

/-- The head of an edge of the expanded graph. -/
def edgeTarget (source : I → α) (target : I → β) :
    Edge source → Vertex source target
  | Sum.inl a => Sum.inr (Sum.inl (initialCopy source a))
  | Sum.inr (Sum.inl z) => Sum.inr (Sum.inl (nextCopy source z.1 z.2))
  | Sum.inr (Sum.inr e) => Sum.inr (Sum.inr (target e))

/-- The edges leaving a vertex `v` of the expanded graph. -/
def edgeSourceFiber (source : I → α) (target : I → β)
    (v : Vertex source target) : Finset (Edge source) :=
  Finset.univ.filter (fun e => edgeSource source target e = v)

/-- Every vertex of the expanded graph has out-degree at most two. -/
lemma edgeSourceFiber_card_le_two (source : I → α) (target : I → β)
    (v : Vertex source target) :
    (edgeSourceFiber source target v).card ≤ 2 := by
  classical
  let f : Edge source → Bool := fun e =>
    match e with
    | Sum.inl _ => false
    | Sum.inr (Sum.inl _) => true
    | Sum.inr (Sum.inr _) => false
  suffices (edgeSourceFiber source target v).card ≤
      (Finset.univ : Finset Bool).card by simpa using this
  apply Finset.card_le_card_of_injOn
    (s := edgeSourceFiber source target v) (t := (Finset.univ : Finset Bool)) f
  · intro e he
    exact Finset.mem_univ _
  · intro e₁ he₁ e₂ he₂ hfe
    have h₁ : edgeSource source target e₁ = v :=
      by
        have he₁' : e₁ ∈ Finset.univ.filter
            (fun e => edgeSource source target e = v) := by
          simpa [edgeSourceFiber] using he₁
        exact (Finset.mem_filter.mp he₁').2
    have h₂ : edgeSource source target e₂ = v :=
      by
        have he₂' : e₂ ∈ Finset.univ.filter
            (fun e => edgeSource source target e = v) := by
          simpa [edgeSourceFiber] using he₂
        exact (Finset.mem_filter.mp he₂').2
    cases v with
    | inl a =>
        cases e₁ with
        | inl a₁ =>
            cases e₂ with
            | inl a₂ =>
                simp only [edgeSource, Sum.inl.injEq] at h₁ h₂
                congr
                exact Subtype.ext (h₁.trans h₂.symm)
            | inr e₂ =>
                cases e₂ with
                | inl z₂ => simp [edgeSource] at h₂
                | inr e₂ => simp [edgeSource] at h₂
        | inr e₁ =>
            cases e₁ with
            | inl z₁ => simp [edgeSource] at h₁
            | inr e₁ => simp [edgeSource] at h₁
    | inr v' =>
        cases v' with
        | inl z =>
            cases e₁ with
            | inl a₁ => simp [edgeSource] at h₁
            | inr e₁ =>
                cases e₁ with
                | inl z₁ =>
                    cases e₂ with
                    | inl a₂ => simp [edgeSource] at h₂
                    | inr e₂ =>
                        cases e₂ with
                        | inl z₂ =>
                            have hz : z₁.1 = z₂.1 := by
                              simpa [edgeSource] using h₁.trans h₂.symm
                            exact congrArg (fun z : ChainEdge source => Sum.inr (Sum.inl z))
                              (Subtype.ext hz)
                        | inr e₂ =>
                            change (true : Bool) = false at hfe
                            cases hfe
                | inr e₁ =>
                    cases e₂ with
                    | inl z₂ =>
                        simp [edgeSource] at h₂
                    | inr e₂ =>
                        cases e₂ with
                        | inl z₂ =>
                            change (false : Bool) = true at hfe
                            cases hfe
                        | inr e₂ =>
                            have hz : copyIndex source e₁ = copyIndex source e₂ := by
                              simpa [edgeSource] using h₁.trans h₂.symm
                            exact congrArg (fun e : I => Sum.inr (Sum.inr e))
                              (copyIndex_injective_on_fiber source hz)
        | inr b =>
            cases e₁ with
            | inl a₁ => simp [edgeSource] at h₁
            | inr e₁ =>
                cases e₁ with
                | inl z₁ => simp [edgeSource] at h₁
                | inr e₁ => simp [edgeSource] at h₁

end

end FanoutChain
end PCP.BGHSV04.TwoIndex
