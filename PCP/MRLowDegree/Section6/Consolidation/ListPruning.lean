import PCP.MRLowDegree.Section6.Consolidation.List

/-!
# List pruning for Moshkovitz–Raz Lemma 6.2

This file formalizes the finite pruning step of Section 6.1 of Moshkovitz–Raz, *Sub-constant
error low degree test of almost-linear size*.  Given a list that explains almost all consistent
local samples, discard every candidate whose explanation event has probability at most `θ`.  A
union bound shows that the discarded candidates explain at most `|Good| θ`, so the remaining
list still explains almost all consistent samples.
-/

namespace PCP.MRLowDegree
section
open Probability Codes

noncomputable section

variable {Ω ι : Type*}

/-- The candidates of `Good` whose explanation event has probability greater than `θ`. -/
def usefulSublist [Fintype Ω] [DecidableEq ι]
    (Good : Finset ι) (Explains : ι → Ω → Prop) (θ : ℝ) : Finset ι := by
  classical
  exact Good.filter fun i : ι => θ < eventProb (Explains i)

/-- The candidates of `Good` whose explanation event has probability at most `θ`. -/
def lowUseSublist [Fintype Ω] [DecidableEq ι]
    (Good : Finset ι) (Explains : ι → Ω → Prop) (θ : ℝ) : Finset ι := by
  classical
  exact Good.filter fun i : ι => eventProb (Explains i) ≤ θ

theorem mem_usefulSublist_iff [Fintype Ω] [DecidableEq ι]
    {Good : Finset ι} {Explains : ι → Ω → Prop} {θ : ℝ} {i : ι} :
    i ∈ usefulSublist Good Explains θ ↔
      i ∈ Good ∧ θ < eventProb (Explains i) := by
  classical
  simp [usefulSublist]

theorem mem_lowUseSublist_iff [Fintype Ω] [DecidableEq ι]
    {Good : Finset ι} {Explains : ι → Ω → Prop} {θ : ℝ} {i : ι} :
    i ∈ lowUseSublist Good Explains θ ↔
      i ∈ Good ∧ eventProb (Explains i) ≤ θ := by
  classical
  simp [lowUseSublist]

/--
Union bound for the candidates discarded in Lemma 6.2.  If each
discarded candidate explains at most `θ` of the local samples, then all
discarded candidates together explain at most `|Good| θ`.
-/
theorem lowUseSublist_explained_prob_le_card_mul
    [Fintype Ω] [DecidableEq ι]
    (Good : Finset ι) (Explains : ι → Ω → Prop) {θ : ℝ}
    (hθ_nonneg : 0 ≤ θ) :
    eventProb
        (fun ω : Ω =>
          ListSoundness.goodIndexedEvent (lowUseSublist Good Explains θ) Explains ω) ≤
      (Good.card : ℝ) * θ := by
  classical
  have hlow_each :
      ∀ i : ι, i ∈ lowUseSublist Good Explains θ → eventProb (Explains i) ≤ θ := by
    intro i hi
    exact (mem_lowUseSublist_iff.1 hi).2
  have hlow :=
    ListSoundness.goodIndexedEvent_prob_le_card_mul
      (Ω := Ω) (ι := ι) (lowUseSublist Good Explains θ) Explains hlow_each
  have hcard_nat :
      (lowUseSublist Good Explains θ).card ≤ Good.card := by
    exact Finset.card_le_card (by
      intro i hi
      exact (mem_lowUseSublist_iff.1 hi).1)
  have hcard : ((lowUseSublist Good Explains θ).card : ℝ) ≤ (Good.card : ℝ) := by
    exact_mod_cast hcard_nat
  have hbudget :
      ((lowUseSublist Good Explains θ).card : ℝ) * θ ≤ (Good.card : ℝ) * θ :=
    mul_le_mul_of_nonneg_right hcard hθ_nonneg
  exact hlow.trans hbudget

/--
Lemma 6.2, abstract finite form.  Start with a list `Good` such that
`¬ Consistent ∨ some candidate explains` has probability at least `1 - δ`, and prune the
candidates with explanation probability at most `θ ≥ 0`.  If `|Good| θ ≤ ε`, then every
retained candidate lies in `Good` and has explanation probability above `θ`, and
`¬ Consistent ∨ some retained candidate explains` has probability at least `1 - δ - ε`.
-/
theorem usefulSublist_pruning_consolidation
    [Fintype Ω] [DecidableEq ι]
    (Good : Finset ι) (Consistent : Ω → Prop) (Explains : ι → Ω → Prop)
    {θ δ ε : ℝ}
    (hθ_nonneg : 0 ≤ θ)
    (hBudget : (Good.card : ℝ) * θ ≤ ε)
    (hFull :
      1 - δ ≤
        eventProb (fun ω : Ω =>
          ¬ Consistent ω ∨ ListSoundness.goodIndexedEvent Good Explains ω)) :
    (∀ i : ι, i ∈ usefulSublist Good Explains θ →
        i ∈ Good ∧ θ < eventProb (Explains i)) ∧
      1 - δ - ε ≤
        eventProb (fun ω : Ω =>
          ¬ Consistent ω ∨
            ListSoundness.goodIndexedEvent (usefulSublist Good Explains θ) Explains ω) := by
  classical
  constructor
  · intro i hi
    exact mem_usefulSublist_iff.1 hi
  · let Full : Ω → Prop :=
      fun ω : Ω => ¬ Consistent ω ∨ ListSoundness.goodIndexedEvent Good Explains ω
    let Pruned : Ω → Prop :=
      fun ω : Ω =>
        ¬ Consistent ω ∨
          ListSoundness.goodIndexedEvent (usefulSublist Good Explains θ) Explains ω
    let Low : Ω → Prop :=
      fun ω : Ω =>
        ListSoundness.goodIndexedEvent (lowUseSublist Good Explains θ) Explains ω
    have hLowProb : eventProb Low ≤ ε := by
      dsimp [Low]
      exact (lowUseSublist_explained_prob_le_card_mul
        (Ω := Ω) Good Explains hθ_nonneg).trans hBudget
    have hcover : ∀ ω : Ω, Full ω → Pruned ω ∨ Low ω := by
      intro ω hω
      rcases hω with hnot | hexplained
      · exact Or.inl (Or.inl hnot)
      · rcases hexplained with ⟨i, hiGood, hiExplain⟩
        by_cases hiUseful : θ < eventProb (Explains i)
        · exact Or.inl (Or.inr ⟨i, mem_usefulSublist_iff.2 ⟨hiGood, hiUseful⟩,
            hiExplain⟩)
        · have hiLow : eventProb (Explains i) ≤ θ := le_of_not_gt hiUseful
          exact Or.inr ⟨i, mem_lowUseSublist_iff.2 ⟨hiGood, hiLow⟩, hiExplain⟩
    have hPruned :=
      eventProb_ge_sub_of_event_imp_or
        (Ω := Ω) (Ideal := Full) (Actual := Pruned) (Bad := Low) hcover
    dsimp [Pruned] at hPruned ⊢
    linarith

end

end
end PCP.MRLowDegree
