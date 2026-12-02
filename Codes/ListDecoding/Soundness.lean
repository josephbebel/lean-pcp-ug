import PCP.Composition.PaperSoundness

/-!
# Finite list-soundness union bounds

This file proves the union bounds common to the soundness proofs of the Hadamard and sumcheck
decodable PCPs, Lemmas 6.10 and 6.15 of Dinur–Harsha–Kindler (DHK), *Polynomially low error PCPs
with polyloglog n queries via modular composition*. A low-degree or linearity test supplies a finite
list of candidate functions and a bound for the event that the prover value is outside the list. The
lemmas here bound the events around the good sublist: `E1` (the prover value misses the good
sublist), `E2` (two good candidates match), and the view-disagreement events indexed by good
candidates.
-/

namespace Codes

open scoped BigOperators

noncomputable section

namespace ListSoundness
open Probability

variable {Ω ι Symbol : Type*} [Fintype Ω]

/-- The prover value misses every candidate in the list. -/
def missesAll (B : Ω → Symbol) (g : ι → Ω → Symbol) (ω : Ω) : Prop :=
  ∀ i : ι, B ω ≠ g i ω

/-- The prover value misses every candidate in the selected good sublist. -/
def missesGood (Good : Finset ι) (B : Ω → Symbol) (g : ι → Ω → Symbol) (ω : Ω) :
    Prop :=
  ∀ i : ι, i ∈ Good → B ω ≠ g i ω

/-- Matching a candidate outside the selected good sublist. -/
def outsideGoodMatch (Good : Finset ι) (B : Ω → Symbol) (g : ι → Ω → Symbol)
    (i : {i : ι // i ∉ Good}) (ω : Ω) : Prop :=
  B ω = g i.1 ω

/--
List-soundness step for event `E1`: if an accepting outcome misses the good
sublist, then either it misses the whole list or it matches a bad candidate.
The latter is bounded by a union bound over bad candidates.
-/
theorem accepting_missesGood_prob_le_listError_add_badSum
    [Fintype ι] [DecidableEq ι]
    (Accept : Ω → Prop) (Good : Finset ι) (B : Ω → Symbol) (g : ι → Ω → Symbol)
    {δList δBad : ℝ}
    (hList : eventProb (fun ω : Ω => Accept ω ∧ missesAll B g ω) ≤ δList)
    (hBad : ∀ i : ι, i ∉ Good →
      eventProb (fun ω : Ω => Accept ω ∧ B ω = g i ω) ≤ δBad) :
    eventProb (fun ω : Ω => Accept ω ∧ missesGood Good B g ω) ≤
      δList + (Fintype.card {i : ι // i ∉ Good} : ℝ) * δBad := by
  let BadIdx := {i : ι // i ∉ Good}
  let ListBad : Ω → Prop := fun ω => Accept ω ∧ missesAll B g ω
  let BadMatch : BadIdx → Ω → Prop := fun i ω => Accept ω ∧ outsideGoodMatch Good B g i ω
  have hsubset :
      ∀ ω : Ω, Accept ω ∧ missesGood Good B g ω →
        ListBad ω ∨ ∃ i : BadIdx, BadMatch i ω := by
    intro ω hω
    by_cases hall : missesAll B g ω
    · exact Or.inl ⟨hω.1, hall⟩
    · have hall' : ∃ i : ι, B ω = g i ω := by
        simpa [missesAll] using hall
      rcases hall' with ⟨i, hi⟩
      by_cases hgood : i ∈ Good
      · exact False.elim ((hω.2 i hgood) hi)
      · exact Or.inr ⟨⟨i, hgood⟩, hω.1, hi⟩
  have hmono := eventProb_mono hsubset
  have hor := eventProb_or_le ListBad (fun ω : Ω => ∃ i : BadIdx, BadMatch i ω)
  have hexists :
      eventProb (fun ω : Ω => ∃ i : BadIdx, BadMatch i ω) ≤
        ∑ i : BadIdx, eventProb (BadMatch i) :=
    eventProb_exists_le_sum BadMatch
  have hsum :
      (∑ i : BadIdx, eventProb (BadMatch i)) ≤
        (Fintype.card BadIdx : ℝ) * δBad := by
    calc
      (∑ i : BadIdx, eventProb (BadMatch i)) ≤ ∑ _i : BadIdx, δBad := by
        apply Finset.sum_le_sum
        intro i _hi
        exact hBad i.1 i.2
      _ = (Fintype.card BadIdx : ℝ) * δBad := by
        simp [nsmul_eq_mul]
  calc
    eventProb (fun ω : Ω => Accept ω ∧ missesGood Good B g ω)
        ≤ eventProb (fun ω : Ω => ListBad ω ∨ ∃ i : BadIdx, BadMatch i ω) := hmono
    _ ≤ eventProb ListBad + eventProb (fun ω : Ω => ∃ i : BadIdx, BadMatch i ω) := hor
    _ ≤ δList + (Fintype.card BadIdx : ℝ) * δBad := by
          nlinarith [hList, hexists, hsum]

/--
The `E2` event: two distinct good candidates both match the prover value at the
sampled point.
-/
def multipleGoodMatch (Good : Finset ι) (B : Ω → Symbol) (g : ι → Ω → Symbol)
    (ω : Ω) : Prop :=
  ∃ i : ι, ∃ j : ι,
    i ∈ Good ∧ j ∈ Good ∧ i ≠ j ∧ B ω = g i ω ∧ B ω = g j ω

/--
The `E2` union bound.  If each ordered good pair collides with probability at
most `μ`, then the probability of a non-unique good match is at most the number
of ordered good pairs times `μ`.
-/
theorem multipleGoodMatch_prob_le_orderedPair_mul
    (Good : Finset ι) (B : Ω → Symbol) (g : ι → Ω → Symbol)
    {μ : ℝ}
    (hPair : ∀ i j : ι, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun ω : Ω => B ω = g i ω ∧ B ω = g j ω) ≤ μ) :
    eventProb (fun ω : Ω => multipleGoodMatch Good B g ω) ≤
      (Good.offDiag.card : ℝ) * μ := by
  classical
  let Pair := {p : ι × ι // p ∈ Good.offDiag}
  let PairEvent : Pair → Ω → Prop := fun p ω => B ω = g p.1.1 ω ∧ B ω = g p.1.2 ω
  have hsubset : ∀ ω : Ω,
      multipleGoodMatch Good B g ω → ∃ p : Pair, PairEvent p ω := by
    intro ω hω
    rcases hω with ⟨i, j, hi, hj, hij, hBi, hBj⟩
    have hp : (i, j) ∈ Good.offDiag := by
      simp [Finset.mem_offDiag, hi, hj, hij]
    exact ⟨⟨(i, j), hp⟩, hBi, hBj⟩
  have hmono := eventProb_mono hsubset
  have hexists :
      eventProb (fun ω : Ω => ∃ p : Pair, PairEvent p ω) ≤
        ∑ p : Pair, eventProb (PairEvent p) :=
    eventProb_exists_le_sum PairEvent
  have hsum :
      (∑ p : Pair, eventProb (PairEvent p)) ≤ (Good.offDiag.card : ℝ) * μ := by
    calc
      (∑ p : Pair, eventProb (PairEvent p)) ≤ ∑ _p : Pair, μ := by
        apply Finset.sum_le_sum
        intro p _hp
        have hmem := Finset.mem_offDiag.1 p.2
        exact hPair p.1.1 p.1.2 hmem.1 hmem.2.1 hmem.2.2
      _ = (Good.offDiag.card : ℝ) * μ := by
        simp [Pair, nsmul_eq_mul]
  exact le_trans hmono (le_trans hexists hsum)

/--
`multipleGoodMatch_prob_le_orderedPair_mul` from a pairwise agreement bound: if distinct good
candidates agree with probability at most `μ`, the event `E2` has probability at most the number
of ordered good pairs times `μ`.
-/
theorem multipleGoodMatch_prob_le_orderedPair_mul_of_candidateAgreement
    (Good : Finset ι) (B : Ω → Symbol) (g : ι → Ω → Symbol)
    {μ : ℝ}
    (hAgree : ∀ i j : ι, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun ω : Ω => g i ω = g j ω) ≤ μ) :
    eventProb (fun ω : Ω => multipleGoodMatch Good B g ω) ≤
      (Good.offDiag.card : ℝ) * μ := by
  apply multipleGoodMatch_prob_le_orderedPair_mul
  intro i j hi hj hij
  have hsubset :
      ∀ ω : Ω, B ω = g i ω ∧ B ω = g j ω → g i ω = g j ω := by
    intro ω hω
    exact hω.1.symm.trans hω.2
  exact (eventProb_mono hsubset).trans (hAgree i j hi hj hij)

/--
Bound on DHK's event "accept and `fakeΠ = ⊥`", the union of `E1` (the prover value misses the
good list) and `E2` (two distinct good candidates match): its probability is at most the
outside-list error, plus a union bound over bad candidates, plus the number of ordered good pairs
times the pair-collision bound `μ` (in the paper, a term such as `binom L 2 / |F|`).
-/
theorem accepting_missesGood_or_multipleGoodMatch_prob_le
    [Fintype ι] [DecidableEq ι]
    (Accept : Ω → Prop) (Good : Finset ι) (B : Ω → Symbol) (g : ι → Ω → Symbol)
    {δList δBad μ : ℝ}
    (hList : eventProb (fun ω : Ω => Accept ω ∧ missesAll B g ω) ≤ δList)
    (hBad : ∀ i : ι, i ∉ Good →
      eventProb (fun ω : Ω => Accept ω ∧ B ω = g i ω) ≤ δBad)
    (hAgree : ∀ i j : ι, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun ω : Ω => g i ω = g j ω) ≤ μ) :
    eventProb (fun ω : Ω =>
        (Accept ω ∧ missesGood Good B g ω) ∨ multipleGoodMatch Good B g ω)
      ≤ δList + (Fintype.card {i : ι // i ∉ Good} : ℝ) * δBad +
        (Good.offDiag.card : ℝ) * μ := by
  have hE1 :
      eventProb (fun ω : Ω => Accept ω ∧ missesGood Good B g ω) ≤
        δList + (Fintype.card {i : ι // i ∉ Good} : ℝ) * δBad :=
    accepting_missesGood_prob_le_listError_add_badSum Accept Good B g hList hBad
  have hE2 :
      eventProb (fun ω : Ω => multipleGoodMatch Good B g ω) ≤
        (Good.offDiag.card : ℝ) * μ :=
    multipleGoodMatch_prob_le_orderedPair_mul_of_candidateAgreement Good B g hAgree
  have hor := eventProb_or_le
    (fun ω : Ω => Accept ω ∧ missesGood Good B g ω)
    (fun ω : Ω => multipleGoodMatch Good B g ω)
  nlinarith

/-- A finite event indexed by the selected good sublist. -/
def goodIndexedEvent (Good : Finset ι) (E : ι → Ω → Prop) (ω : Ω) : Prop :=
  ∃ i : ι, i ∈ Good ∧ E i ω

/--
Union bound over the selected good sublist. This bounds the remaining case of the list-soundness
proofs, where a fake proof is selected but the local view still differs from it.
-/
theorem goodIndexedEvent_prob_le_card_mul
    (Good : Finset ι) (E : ι → Ω → Prop) {δ : ℝ}
    (hE : ∀ i : ι, i ∈ Good → eventProb (E i) ≤ δ) :
    eventProb (fun ω : Ω => goodIndexedEvent Good E ω) ≤ (Good.card : ℝ) * δ := by
  let GoodIdx := {i : ι // i ∈ Good}
  let EGood : GoodIdx → Ω → Prop := fun i ω => E i.1 ω
  have hsubset : ∀ ω : Ω,
      goodIndexedEvent Good E ω → ∃ i : GoodIdx, EGood i ω := by
    intro ω hω
    rcases hω with ⟨i, hi, hEi⟩
    exact ⟨⟨i, hi⟩, hEi⟩
  have hmono := eventProb_mono hsubset
  have hexists :
      eventProb (fun ω : Ω => ∃ i : GoodIdx, EGood i ω) ≤
        ∑ i : GoodIdx, eventProb (EGood i) :=
    eventProb_exists_le_sum EGood
  have hsum :
      (∑ i : GoodIdx, eventProb (EGood i)) ≤ (Good.card : ℝ) * δ := by
    calc
      (∑ i : GoodIdx, eventProb (EGood i)) ≤ ∑ _i : GoodIdx, δ := by
        apply Finset.sum_le_sum
        intro i _hi
        exact hE i.1 i.2
      _ = (Good.card : ℝ) * δ := by
        simp [GoodIdx, nsmul_eq_mul]
  exact le_trans hmono (le_trans hexists hsum)

end ListSoundness

end

end Codes
