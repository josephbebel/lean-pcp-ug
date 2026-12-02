import PCP.Composition.Soundness
import PCP.DHK.HadLR.ChangeVariables

/-!
# Had-LR list-decoding assembly

This file proves the averaging step at the end of Proposition 11.0.4 of Moshkovitz–Raz (MR) for
the Had-LR construction. Proposition 11.0.3 controls satisfied edges whose right endpoint is
outside the global list. Proposition 11.0.4 controls, for each fixed left vertex, satisfied edges
whose right endpoint is inside the list but whose left local answer is not a listed restriction.
Left-regularity is represented by the product sampler: choose a left vertex uniformly, then an
outgoing Had-LR edge parameter uniformly.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

variable {F Left Candidate : Type*} {k : ℕ}

section ProductAssembly

variable [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Left] [Nonempty Left]

/--
If satisfied edges with right value outside the list have probability at most `δOutside`, and
for every fixed left vertex the satisfied, left-outside, right-inside edges have probability at
most `δInside`, then the satisfied left-outside edges have probability at most
`δOutside + δInside`.
-/
theorem eventProb_hadLR_leftOutsideSatisfied_le_rightOutside_add_inside
    (Satisfied LeftOutside RightOutside :
      Left × HadLREdgeParam F k → Prop)
    {δOutside δInside : ℝ}
    (houtside :
      eventProb (fun sample : Left × HadLREdgeParam F k =>
        Satisfied sample ∧ RightOutside sample) ≤ δOutside)
    (hinside :
      ∀ a : Left,
        eventProb (fun p : HadLREdgeParam F k =>
          Satisfied (a, p) ∧ LeftOutside (a, p) ∧ ¬ RightOutside (a, p)) ≤
            δInside) :
    eventProb (fun sample : Left × HadLREdgeParam F k =>
      Satisfied sample ∧ LeftOutside sample) ≤ δOutside + δInside := by
  let OutsideEvent : Left × HadLREdgeParam F k → Prop :=
    fun sample => Satisfied sample ∧ RightOutside sample
  let InsideEvent : Left × HadLREdgeParam F k → Prop :=
    fun sample => Satisfied sample ∧ LeftOutside sample ∧ ¬ RightOutside sample
  have hcover :
      ∀ sample : Left × HadLREdgeParam F k,
        Satisfied sample ∧ LeftOutside sample →
          OutsideEvent sample ∨ InsideEvent sample := by
    intro sample hsample
    by_cases hout : RightOutside sample
    · exact Or.inl ⟨hsample.1, hout⟩
    · exact Or.inr ⟨hsample.1, hsample.2, hout⟩
  have hmono :
      eventProb (fun sample : Left × HadLREdgeParam F k =>
        Satisfied sample ∧ LeftOutside sample) ≤
          eventProb (fun sample : Left × HadLREdgeParam F k =>
            OutsideEvent sample ∨ InsideEvent sample) :=
    eventProb_mono hcover
  have hor := eventProb_or_le OutsideEvent InsideEvent
  have hinsideProduct :
      eventProb InsideEvent ≤ δInside := by
    exact eventProb_prod_le_of_right_fiber_bound
      (A := Left) (B := HadLREdgeParam F k) InsideEvent hinside
  nlinarith [hmono, hor, houtside, hinsideProduct]

/--
Had-LR list decoding from MR Propositions 11.0.3 and 11.0.4. `RightInside` is the event that the
queried right value lies in the linearity list, and `houtside` is Proposition 11.0.3. The
remaining hypotheses are the fixed-left data of Proposition 11.0.4: a candidate list `Good a` at
each left vertex, the implication from satisfied, left-outside, right-inside edges to agreement
with a listed candidate, collision probabilities at most `η`, `|Good a| ≤ L`, and
`L · η ≤ C · δInside`. The conclusion is that satisfied left-outside edges have probability at
most `δOutside + C · δInside`.
-/
theorem eventProb_hadLR_leftOutsideSatisfied_le_rightOutside_add_candidateBudget
    [Fintype Candidate] [DecidableEq Candidate]
    (Good : Left → Finset Candidate)
    (leftValue : Left → HadLREdgeParam F k → F)
    (candidateValue : Left → Candidate → HadLREdgeParam F k → F)
    (Satisfied LeftOutside RightInside :
      Left × HadLREdgeParam F k → Prop)
    {η L C δOutside δInside : ℝ}
    (hη_nonneg : 0 ≤ η)
    (houtside :
      eventProb (fun sample : Left × HadLREdgeParam F k =>
        Satisfied sample ∧ ¬ RightInside sample) ≤ δOutside)
    (hread :
      ∀ (a : Left) (p : HadLREdgeParam F k),
        Satisfied (a, p) → LeftOutside (a, p) → RightInside (a, p) →
          ∃ c : Candidate, c ∈ Good a ∧ leftValue a p = candidateValue a c p)
    (hcollision :
      ∀ (a : Left) (c : Candidate), c ∈ Good a →
        eventProb (fun p : HadLREdgeParam F k =>
          leftValue a p = candidateValue a c p) ≤ η)
    (hcard : ∀ a : Left, ((Good a).card : ℝ) ≤ L)
    (hbudget : L * η ≤ C * δInside) :
    eventProb (fun sample : Left × HadLREdgeParam F k =>
      Satisfied sample ∧ LeftOutside sample) ≤ δOutside + C * δInside := by
  refine eventProb_hadLR_leftOutsideSatisfied_le_rightOutside_add_inside
    (F := F) (Left := Left) (k := k)
    Satisfied LeftOutside (fun sample => ¬ RightInside sample) houtside ?_
  intro a
  have hfixed :=
    eventProb_hadLREdge_insideListSatisfied_le_budget
      (F := F) (k := k) (Good a) (leftValue a) (candidateValue a)
      (fun p : HadLREdgeParam F k => Satisfied (a, p) ∧ LeftOutside (a, p))
      (fun p : HadLREdgeParam F k => RightInside (a, p))
      (η := η) (L := L) (C := C) (δ := δInside)
      hη_nonneg
      (by
        intro p hp hright
        exact hread a p hp.1 hp.2 hright)
      (by
        intro c hc
        exact hcollision a c hc)
      (hcard a) hbudget
  have hmono :
      eventProb (fun p : HadLREdgeParam F k =>
        Satisfied (a, p) ∧ LeftOutside (a, p) ∧ ¬ ¬ RightInside (a, p)) ≤
          eventProb (fun p : HadLREdgeParam F k =>
            (Satisfied (a, p) ∧ LeftOutside (a, p)) ∧ RightInside (a, p)) := by
    apply eventProb_mono
    intro p hp
    have hright : RightInside (a, p) := by
      by_contra hnot
      exact hp.2.2 hnot
    exact ⟨⟨hp.1, hp.2.1⟩, hright⟩
  exact le_trans hmono hfixed

end ProductAssembly

end HadLintest

end

end PCP.DHK
