import Games.Rao.Edge.Paper.FixedEvent

/-!
# Claim 30 for `(A, R_{-i})` from conditional-fiber estimates

Claim 30 of Rao, *Parallel Repetition in Projection Games and a Concentration Bound*, says that on
average over `i ∉ S` the law of `(A, R_{-i})` given the full question pair at coordinate `i` is
close to its law given only one player's question. In this file the closeness is measured by the
conditional-fiber TV distance (`FDist.condFiberTv`) of the variable `edgeRaoPaperARMinusVar`
between conditioning on the target edge and conditioning on one endpoint of it.

The results reduce Claim 30 to a hypothesis about `(A, R_{-i})` itself (rather than about the full
public variable `(R, A)`), under the source conditioned on `W_S` and on the heavy event
`edgeRaoFullAliceHeavy` (Alice's answers have conditional probability at least
`τ = 5β² Pr[W_S]` given the full public variable). All results assume `0 < β < 1/18` and
`n - |S| ≥ log₂(1/(5β²)) / (2β²)`:

* under the heavy-conditioned source, an average conditional-fiber TV bound `12β`, or an average
  conditional-fiber relative-entropy bound `(12β)²`, gives the bound `12β` for Alice's and for
  Bob's endpoint;
* under the source conditioned on `W_S` alone, the same hypotheses give the bound `18β`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

local instance _root_.Games.EdgeProjectionGame.edgeRaoPaperFiberSourceRawWinsDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (fun rv : (Fin n → E) × (Fin n → Bool) => G.rawWinsOn n σ S rv.1) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoPaperFiberFullAliceHeavyDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) :
    DecidablePred (G.edgeRaoFullAliceHeavy n σ S τ) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoPaperFiberFullAliceHeavyEventDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) :
    DecidablePred
      (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) := by
  classical
  exact Classical.decPred _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Claim 30 for Alice's endpoint under the heavy-conditioned source: if the average over `i ∉ S`
of the conditional-fiber TV distance of `(A, R_{-i})` (target edge versus Alice's endpoint) under
the source conditioned on `W_S` and the heavy event is at most `12β`, then so is the average of
`edgeRaoFullAliceHeavyLeftPaperARMinusTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_of_paper_condFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0)
    (havg :
      letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
        ⟨(fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none })⟩
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let hHτ :=
        (by
          simpa [τ] using hH)
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hHτ
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.left
            (G.edgeRaoPaperARMinusVar n σ S i.1)) /
          (Fintype.card I : ℝ)) ≤
        12 * β) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let hHτ :=
    (by
      simpa [τ] using hH)
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hHτ
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have havg_eq :
      avgOutside S
          (fun i =>
            G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S τ hHτ i) =
        (∑ i : I,
          G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S τ hHτ i.1) /
          (Fintype.card I : ℝ) := by
    simpa [I] using
      avgOutside_eq_subtype_sum_div_of_nonempty S hout
        (fun i => G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S τ hHτ i)
  calc
    avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i)
        =
      avgOutside S
        (fun i => G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S τ hHτ i) := by
        simp [τ]
    _ =
      (∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.left
            (G.edgeRaoPaperARMinusVar n σ S i.1)) /
        (Fintype.card I : ℝ) := by
        rw [havg_eq]
        apply congrArg (fun x => x / (Fintype.card I : ℝ))
        apply Finset.sum_congr rfl
        intro i _hi
        simp [edgeRaoFullAliceHeavyLeftPaperARMinusTv, μ]
    _ ≤ 12 * β := by
        simpa [τ, hHτ, μ, I] using havg

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Bob-endpoint version of
`avgOutside_edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_of_paper_condFiberTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyRightPaperARMinusTv_le_of_paper_condFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0)
    (havg :
      letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
        ⟨(fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none })⟩
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let hHτ :=
        (by
          simpa [τ] using hH)
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hHτ
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.right
            (G.edgeRaoPaperARMinusVar n σ S i.1)) /
          (Fintype.card I : ℝ)) ≤
        12 * β) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let hHτ :=
    (by
      simpa [τ] using hH)
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hHτ
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have havg_eq :
      avgOutside S
          (fun i =>
            G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S τ hHτ i) =
        (∑ i : I,
          G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S τ hHτ i.1) /
          (Fintype.card I : ℝ) := by
    simpa [I] using
      avgOutside_eq_subtype_sum_div_of_nonempty S hout
        (fun i => G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S τ hHτ i)
  calc
    avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i)
        =
      avgOutside S
        (fun i => G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S τ hHτ i) := by
        simp [τ]
    _ =
      (∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.right
            (G.edgeRaoPaperARMinusVar n σ S i.1)) /
        (Fintype.card I : ℝ) := by
        rw [havg_eq]
        apply congrArg (fun x => x / (Fintype.card I : ℝ))
        apply Finset.sum_congr rfl
        intro i _hi
        simp [edgeRaoFullAliceHeavyRightPaperARMinusTv, μ]
    _ ≤ 12 * β := by
        simpa [τ, hHτ, μ, I] using havg

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Claim 30 for Alice's endpoint under the heavy-conditioned source, from relative entropy: if the
average over `i ∉ S` of the conditional-fiber relative entropy of `(A, R_{-i})` under the source
conditioned on `W_S` and the heavy event is at most `(12β)²`, then the average of
`edgeRaoFullAliceHeavyLeftPaperARMinusTv` is at most `12β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_of_paper_cmi
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0)
    (hcmi :
      letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
        ⟨(fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none })⟩
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let hHτ :=
        (by
          simpa [τ] using hH)
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hHτ
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberRelEnt μ (edgeRaoTargetEdge (E := E) i.1) G.left
            (G.edgeRaoPaperARMinusVar n σ S i.1)) /
          (Fintype.card I : ℝ)) ≤
        (12 * β) ^ 2) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let hHτ :=
    (by
      simpa [τ] using hH)
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hHτ
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have hI : Nonempty I := by
    rcases hout with ⟨i, hi⟩
    exact ⟨⟨i, hi⟩⟩
  let : Nonempty I := hI
  have htv :
      ((∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.left
            (G.edgeRaoPaperARMinusVar n σ S i.1)) /
          (Fintype.card I : ℝ)) ≤
        12 * β := by
    have h :=
      FDist.mixed_condFiberTv_avg_le_of_condFiberRelEnt_avg
        (μ := μ)
        (Fine := fun i : I => edgeRaoTargetEdge (E := E) i.1)
        (Coarse := fun _i : I => G.left)
        (Zvar := fun i : I => G.edgeRaoPaperARMinusVar n σ S i.1)
        (ε := 12 * β)
        (by positivity)
        (by
          simpa [τ, hHτ, μ, I] using hcmi)
    simpa [μ, I] using h
  exact
    G.avgOutside_edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_of_paper_condFiberTv
      n σ S hβ hsmall hsize hH (by
        simpa [τ, hHτ, μ, I] using htv)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Bob-endpoint version of
`avgOutside_edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_of_paper_cmi`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyRightPaperARMinusTv_le_of_paper_cmi
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0)
    (hcmi :
      letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
        ⟨(fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none })⟩
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let hHτ :=
        (by
          simpa [τ] using hH)
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hHτ
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberRelEnt μ (edgeRaoTargetEdge (E := E) i.1) G.right
            (G.edgeRaoPaperARMinusVar n σ S i.1)) /
          (Fintype.card I : ℝ)) ≤
        (12 * β) ^ 2) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let hHτ :=
    (by
      simpa [τ] using hH)
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hHτ
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have hI : Nonempty I := by
    rcases hout with ⟨i, hi⟩
    exact ⟨⟨i, hi⟩⟩
  let : Nonempty I := hI
  have htv :
      ((∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.right
            (G.edgeRaoPaperARMinusVar n σ S i.1)) /
          (Fintype.card I : ℝ)) ≤
        12 * β := by
    have h :=
      FDist.mixed_condFiberTv_avg_le_of_condFiberRelEnt_avg
        (μ := μ)
        (Fine := fun i : I => edgeRaoTargetEdge (E := E) i.1)
        (Coarse := fun _i : I => G.right)
        (Zvar := fun i : I => G.edgeRaoPaperARMinusVar n σ S i.1)
        (ε := 12 * β)
        (by positivity)
        (by
          simpa [τ, hHτ, μ, I] using hcmi)
    simpa [μ, I] using h
  exact
    G.avgOutside_edgeRaoFullAliceHeavyRightPaperARMinusTv_le_of_paper_condFiberTv
      n σ S hβ hsmall hsize hH (by
        simpa [τ, hHτ, μ, I] using htv)

omit [DecidableEq A] in
/-- Claim 30 for Alice's endpoint under `W_S`: if the average conditional-fiber TV distance of
`(A, R_{-i})` under the heavy-conditioned source is at most `12β`, then the average over `i ∉ S` of
`edgeRaoLeftPaperARMinusCondFiberTv` (under the source conditioned on `W_S`) is at most `18β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_of_heavy_paper_condFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (havg :
      letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
        ⟨(fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none })⟩
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let hH :=
        (by
          simpa [τ] using
            G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.left
            (G.edgeRaoPaperARMinusVar n σ S i.1)) /
          (Fintype.card I : ℝ)) ≤
        12 * β) :
    avgOutside S (fun i => G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i) ≤
      18 * β := by
  classical
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let hH :=
    (by
      simpa [τ] using
        G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
  have hheavy :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S τ hH i) ≤
        12 * β := by
    simpa [τ, hH] using
      G.avgOutside_edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_of_paper_condFiberTv
        n σ S hβ hsmall hsize hH (by
          simpa [τ, hH] using havg)
  exact
    G.avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_of_fullAliceHeavy
      n σ S hβ hsmall hS hheavy

omit [DecidableEq A] in
/-- Bob-endpoint version of
`avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_of_heavy_paper_condFiberTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le_of_heavy_paper_condFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (havg :
      letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
        ⟨(fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none })⟩
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let hH :=
        (by
          simpa [τ] using
            G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.right
            (G.edgeRaoPaperARMinusVar n σ S i.1)) /
          (Fintype.card I : ℝ)) ≤
        12 * β) :
    avgOutside S (fun i => G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i) ≤
      18 * β := by
  classical
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let hH :=
    (by
      simpa [τ] using
        G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
  have hheavy :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S τ hH i) ≤
        12 * β := by
    simpa [τ, hH] using
      G.avgOutside_edgeRaoFullAliceHeavyRightPaperARMinusTv_le_of_paper_condFiberTv
        n σ S hβ hsmall hsize hH (by
          simpa [τ, hH] using havg)
  exact
    G.avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le_of_fullAliceHeavy
      n σ S hβ hsmall hS hheavy

omit [DecidableEq A] in
/-- Claim 30 for Alice's endpoint under `W_S`, from relative entropy: if the average
conditional-fiber relative entropy of `(A, R_{-i})` under the heavy-conditioned source is at most
`(12β)²`, then the average over `i ∉ S` of `edgeRaoLeftPaperARMinusCondFiberTv` is at most `18β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_of_heavy_paper_cmi
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hcmi :
      letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
        ⟨(fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none })⟩
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let hH :=
        (by
          simpa [τ] using
            G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberRelEnt μ (edgeRaoTargetEdge (E := E) i.1) G.left
            (G.edgeRaoPaperARMinusVar n σ S i.1)) /
          (Fintype.card I : ℝ)) ≤
        (12 * β) ^ 2) :
    avgOutside S (fun i => G.edgeRaoLeftPaperARMinusCondFiberTv n σ S hS i) ≤
      18 * β := by
  classical
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let hH :=
    (by
      simpa [τ] using
        G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
  have hheavy :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S τ hH i) ≤
        12 * β := by
    simpa [τ, hH] using
      G.avgOutside_edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_of_paper_cmi
        n σ S hβ hsmall hsize hH (by
          simpa [τ, hH] using hcmi)
  exact
    G.avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_of_fullAliceHeavy
      n σ S hβ hsmall hS hheavy

omit [DecidableEq A] in
/-- Bob-endpoint version of
`avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_of_heavy_paper_cmi`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le_of_heavy_paper_cmi
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hcmi :
      letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
        ⟨(fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none })⟩
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let hH :=
        (by
          simpa [τ] using
            G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberRelEnt μ (edgeRaoTargetEdge (E := E) i.1) G.right
            (G.edgeRaoPaperARMinusVar n σ S i.1)) /
          (Fintype.card I : ℝ)) ≤
        (12 * β) ^ 2) :
    avgOutside S (fun i => G.edgeRaoRightPaperARMinusCondFiberTv n σ S hS i) ≤
      18 * β := by
  classical
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let hH :=
    (by
      simpa [τ] using
        G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
  have hheavy :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S τ hH i) ≤
        12 * β := by
    simpa [τ, hH] using
      G.avgOutside_edgeRaoFullAliceHeavyRightPaperARMinusTv_le_of_paper_cmi
        n σ S hβ hsmall hsize hH (by
          simpa [τ, hH] using hcmi)
  exact
    G.avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le_of_fullAliceHeavy
      n σ S hβ hsmall hS hheavy

end

end

end Games.Rao
