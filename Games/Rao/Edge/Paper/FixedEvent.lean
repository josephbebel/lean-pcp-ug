import Games.Rao.Edge.SmallSupport

/-!
# Claim 30 for `(A, R_{-i})` from estimates on the full public variable

Claim 30 of Rao, *Parallel Repetition in Projection Games and a Concentration Bound*, bounds, on
average over `i ∉ S`, how much the law of `(A, R_{-i})` changes between conditioning on the target
edge at coordinate `i` and conditioning on one endpoint of it. This file derives that bound for the
variable `(A, R_{-i})` (`edgeRaoPaperARMinusVar`) from an estimate on the full public variable
`(R, A)` (`edgeRaoFullR` together with Alice's selected answers), under the source conditioned on
`W_S` and the heavy event `edgeRaoFullAliceHeavy` (threshold `τ = 5β² Pr[W_S]`). The estimate on
`(R, A)` is taken in three forms:

* pointwise: for every value `x` of `(R, A)` of positive heavy-fiber mass `m(x)`, the sum over
  `i ∉ S` of the TV distances between the target-edge posterior given `x` and its endpoint-coarse
  counterpart is at most `√(|[n] \ S| · log₂(1/m(x)))` (the tensorization estimate);
* an average conditional-fiber TV bound `12β`;
* an average conditional-fiber relative-entropy bound `(12β)²`.

Each gives the bound `12β` under the heavy-conditioned source and `18β` under the source conditioned
on `W_S` alone, for Alice's and for Bob's endpoint. All results assume `0 < β < 1/18` and
`n - |S| ≥ log₂(1/(5β²)) / (2β²)`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

local instance _root_.Games.EdgeProjectionGame.edgeRaoPaperFixedEventSourceRawWinsDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (fun rv : (Fin n → E) × (Fin n → Bool) => G.rawWinsOn n σ S rv.1) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoPaperFixedEventFullAliceHeavyDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) :
    DecidablePred (G.edgeRaoFullAliceHeavy n σ S τ) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoPaperFixedEventFullAliceHeavyEventDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) :
    DecidablePred
      (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoPaperFixedEventFullRNonemptyInst
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) :
    Nonempty (EdgeRaoFullR G n) :=
  G.edgeRaoFullRNonempty n

/-- Claim 30 for Alice's endpoint under the heavy-conditioned source, from the pointwise
tensorization estimate `hfiber` on the full public variable `(R, A)`: the average over `i ∉ S` of
`edgeRaoFullAliceHeavyLeftPaperARMinusTv` is at most `12β`. The proof first bounds the variable that
keeps the target mask bit (`edgeRaoFullAliceHeavyLeftARMinusTv`) and then erases the bit. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_of_publicFiber_target_hfiber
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
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0)
    (hfiber :
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
          simpa [τ] using hH)
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
        FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S τ rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      let J : I → FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) := fun i =>
        (μ.map (edgeRaoTargetEdge (E := E) i.1)).bind fun e =>
          (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1)
            G.left Xvar (G.left e)).map fun x => (x, e)
      ∀ x : {x : EdgeRaoFullR G n × (Fin n → Option A) // mH x.1 x.2 ≠ 0},
        (∑ i : I,
            FDist.tv
              (FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x.1)
              ((J i).condFst x.1)) ≤
          Real.sqrt
            ((Fintype.card I : ℝ) *
              log2 (((mH (x.1).1 (x.1).2 : ℝ))⁻¹))) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  have har :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
        12 * β :=
    G.avgOutside_edgeRaoFullAliceHeavyLeftARMinusTv_le_of_publicFiber_target_hfiber
      n σ S hβ hsmall hS hsize hdense hH hfiber
  have hmono :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
        avgOutside S
          (fun i =>
            G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) :=
    avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i _hi
      exact G.edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_arMinusTv
        n σ S (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i)
  exact le_trans hmono har

/-- Bob-endpoint version of
`avgOutside_edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_of_publicFiber_target_hfiber`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyRightPaperARMinusTv_le_of_publicFiber_target_hfiber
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
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0)
    (hfiber :
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
          simpa [τ] using hH)
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
        FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S τ rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      let J : I → FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) := fun i =>
        (μ.map (edgeRaoTargetEdge (E := E) i.1)).bind fun e =>
          (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1)
            G.right Xvar (G.right e)).map fun x => (x, e)
      ∀ x : {x : EdgeRaoFullR G n × (Fin n → Option A) // mH x.1 x.2 ≠ 0},
        (∑ i : I,
            FDist.tv
              (FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x.1)
              ((J i).condFst x.1)) ≤
          Real.sqrt
            ((Fintype.card I : ℝ) *
              log2 (((mH (x.1).1 (x.1).2 : ℝ))⁻¹))) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  have har :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyRightARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
        12 * β :=
    G.avgOutside_edgeRaoFullAliceHeavyRightARMinusTv_le_of_publicFiber_target_hfiber
      n σ S hβ hsmall hS hsize hdense hH hfiber
  have hmono :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
        avgOutside S
          (fun i =>
            G.edgeRaoFullAliceHeavyRightARMinusTv n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) :=
    avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i _hi
      exact G.edgeRaoFullAliceHeavyRightPaperARMinusTv_le_arMinusTv
        n σ S (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i)
  exact le_trans hmono har

/-- Claim 30 for Alice's endpoint under the heavy-conditioned source, from an average estimate: if
the conditional-fiber TV distance of the full public variable `(R, A)` averages to at most `12β`
over `i ∉ S`, then so does `edgeRaoFullAliceHeavyLeftPaperARMinusTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_of_fullPublic_condFiberTv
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
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
          simpa [τ] using hH)
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.left Xvar) /
          (Fintype.card I : ℝ)) ≤
        12 * β) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  have har :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
        12 * β :=
    G.avgOutside_edgeRaoFullAliceHeavyLeftARMinusTv_le_of_fullPublic_condFiberTv
      n σ S hβ hsmall hsize hH havg
  have hmono :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
        avgOutside S
          (fun i =>
            G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) :=
    avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i _hi
      exact G.edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_arMinusTv
        n σ S (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i)
  exact le_trans hmono har

/-- Bob-endpoint version of
`avgOutside_edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_of_fullPublic_condFiberTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyRightPaperARMinusTv_le_of_fullPublic_condFiberTv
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
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
          simpa [τ] using hH)
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.right Xvar) /
          (Fintype.card I : ℝ)) ≤
        12 * β) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  have har :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyRightARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
        12 * β :=
    G.avgOutside_edgeRaoFullAliceHeavyRightARMinusTv_le_of_fullPublic_condFiberTv
      n σ S hβ hsmall hsize hH havg
  have hmono :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
        avgOutside S
          (fun i =>
            G.edgeRaoFullAliceHeavyRightARMinusTv n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) :=
    avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i _hi
      exact G.edgeRaoFullAliceHeavyRightPaperARMinusTv_le_arMinusTv
        n σ S (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i)
  exact le_trans hmono har

/-- Claim 30 for Alice's endpoint under the heavy-conditioned source: if the conditional-fiber
relative entropy of the full public variable `(R, A)` averages to at most `(12β)²` over `i ∉ S`,
then `edgeRaoFullAliceHeavyLeftPaperARMinusTv` averages to at most `12β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_of_fullPublic_cmi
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
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
          simpa [τ] using hH)
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberRelEnt μ (edgeRaoTargetEdge (E := E) i.1) G.left Xvar) /
          (Fintype.card I : ℝ)) ≤
        (12 * β) ^ 2) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  have har :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
        12 * β :=
    G.avgOutside_edgeRaoFullAliceHeavyLeftARMinusTv_le_of_fullPublic_cmi
      n σ S hβ hsmall hsize hH hcmi
  have hmono :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyLeftPaperARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
        avgOutside S
          (fun i =>
            G.edgeRaoFullAliceHeavyLeftARMinusTv n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) :=
    avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i _hi
      exact G.edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_arMinusTv
        n σ S (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i)
  exact le_trans hmono har

/-- Bob-endpoint version of
`avgOutside_edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_of_fullPublic_cmi`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavyRightPaperARMinusTv_le_of_fullPublic_cmi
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
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
          simpa [τ] using hH)
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberRelEnt μ (edgeRaoTargetEdge (E := E) i.1) G.right Xvar) /
          (Fintype.card I : ℝ)) ≤
        (12 * β) ^ 2) :
    avgOutside S
      (fun i =>
        G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
      12 * β := by
  classical
  have har :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyRightARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
        12 * β :=
    G.avgOutside_edgeRaoFullAliceHeavyRightARMinusTv_le_of_fullPublic_cmi
      n σ S hβ hsmall hsize hH hcmi
  have hmono :
      avgOutside S
        (fun i =>
          G.edgeRaoFullAliceHeavyRightPaperARMinusTv n σ S
            (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) ≤
        avgOutside S
          (fun i =>
            G.edgeRaoFullAliceHeavyRightARMinusTv n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i) :=
    avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro i _hi
      exact G.edgeRaoFullAliceHeavyRightPaperARMinusTv_le_arMinusTv
        n σ S (5 * β ^ 2 * G.rawWinsOnProb n σ S) hH i)
  exact le_trans hmono har

/-- Claim 30 for Alice's endpoint under `W_S`, from the pointwise tensorization estimate on the full
public variable: the average over `i ∉ S` of `edgeRaoLeftPaperARMinusCondFiberTv` is at most `18β`.
The `12β` bound under the heavy-conditioned source is transferred back to `W_S`, at a cost of
`6 · TV ≤ 30β² ≤ 6β`, since the two sources are within TV distance `5β²`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_of_publicFiber_target_hfiber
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
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (hfiber :
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let hH :=
        (by
          simpa [τ] using
            G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
        FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S τ rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      let J : I → FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) := fun i =>
        (μ.map (edgeRaoTargetEdge (E := E) i.1)).bind fun e =>
          (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1)
            G.left Xvar (G.left e)).map fun x => (x, e)
      ∀ x : {x : EdgeRaoFullR G n × (Fin n → Option A) // mH x.1 x.2 ≠ 0},
        (∑ i : I,
            FDist.tv
              (FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x.1)
              ((J i).condFst x.1)) ≤
          Real.sqrt
            ((Fintype.card I : ℝ) *
              log2 (((mH (x.1).1 (x.1).2 : ℝ))⁻¹))) :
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
      G.avgOutside_edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_of_publicFiber_target_hfiber
        n σ S hβ hsmall hS hsize hdense hH (by
          simpa [τ, hH] using hfiber)
  exact
    G.avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_of_fullAliceHeavy
      n σ S hβ hsmall hS hheavy

/-- Claim 30 for Alice's endpoint under `W_S`: if the conditional-fiber TV distance of the full
public variable `(R, A)` under the heavy-conditioned source averages to at most `12β`, then
`edgeRaoLeftPaperARMinusCondFiberTv` averages to at most `18β` over `i ∉ S`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_of_fullPublic_condFiberTv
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
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let hH :=
        (by
          simpa [τ] using
            G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.left Xvar) /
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
      G.avgOutside_edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_of_fullPublic_condFiberTv
        n σ S hβ hsmall hsize hH (by
          simpa [τ, hH] using havg)
  exact
    G.avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_of_fullAliceHeavy
      n σ S hβ hsmall hS hheavy

/-- Claim 30 for Alice's endpoint under `W_S`: if the conditional-fiber relative entropy of the full
public variable `(R, A)` under the heavy-conditioned source averages to at most `(12β)²`, then
`edgeRaoLeftPaperARMinusCondFiberTv` averages to at most `18β` over `i ∉ S`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_of_fullPublic_cmi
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
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let hH :=
        (by
          simpa [τ] using
            G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberRelEnt μ (edgeRaoTargetEdge (E := E) i.1) G.left Xvar) /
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
      G.avgOutside_edgeRaoFullAliceHeavyLeftPaperARMinusTv_le_of_fullPublic_cmi
        n σ S hβ hsmall hsize hH (by
          simpa [τ, hH] using hcmi)
  exact
    G.avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_of_fullAliceHeavy
      n σ S hβ hsmall hS hheavy

/-- Bob-endpoint version of
`avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_of_publicFiber_target_hfiber`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le_of_publicFiber_target_hfiber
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
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (hfiber :
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let hH :=
        (by
          simpa [τ] using
            G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
        FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv =>
            G.rawWinsOn n σ S rv.1 ∧
              G.edgeRaoFullAliceHeavy n σ S τ rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      let J : I → FDist ((EdgeRaoFullR G n × (Fin n → Option A)) × E) := fun i =>
        (μ.map (edgeRaoTargetEdge (E := E) i.1)).bind fun e =>
          (FDist.condLawGivenCoarse μ (edgeRaoTargetEdge (E := E) i.1)
            G.right Xvar (G.right e)).map fun x => (x, e)
      ∀ x : {x : EdgeRaoFullR G n × (Fin n → Option A) // mH x.1 x.2 ≠ 0},
        (∑ i : I,
            FDist.tv
              (FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x.1)
              ((J i).condFst x.1)) ≤
          Real.sqrt
            ((Fintype.card I : ℝ) *
              log2 (((mH (x.1).1 (x.1).2 : ℝ))⁻¹))) :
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
      G.avgOutside_edgeRaoFullAliceHeavyRightPaperARMinusTv_le_of_publicFiber_target_hfiber
        n σ S hβ hsmall hS hsize hdense hH (by
          simpa [τ, hH] using hfiber)
  exact
    G.avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le_of_fullAliceHeavy
      n σ S hβ hsmall hS hheavy

/-- Bob-endpoint version of
`avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_of_fullPublic_condFiberTv`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le_of_fullPublic_condFiberTv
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
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let hH :=
        (by
          simpa [τ] using
            G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberTv μ (edgeRaoTargetEdge (E := E) i.1) G.right Xvar) /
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
      G.avgOutside_edgeRaoFullAliceHeavyRightPaperARMinusTv_le_of_fullPublic_condFiberTv
        n σ S hβ hsmall hsize hH (by
          simpa [τ, hH] using havg)
  exact
    G.avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le_of_fullAliceHeavy
      n σ S hβ hsmall hS hheavy

/-- Bob-endpoint version of
`avgOutside_edgeRaoLeftPaperARMinusCondFiberTv_le_of_fullPublic_cmi`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le_of_fullPublic_cmi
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
      letI : Nonempty E := G.edgeRaoEdgeNonempty
      let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
      let hH :=
        (by
          simpa [τ] using
            G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
      let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
      let Xvar : ((Fin n → E) × (Fin n → Bool)) →
          EdgeRaoFullR G n × (Fin n → Option A) :=
        fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
      let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
      ((∑ i : I,
          FDist.condFiberRelEnt μ (edgeRaoTargetEdge (E := E) i.1) G.right Xvar) /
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
      G.avgOutside_edgeRaoFullAliceHeavyRightPaperARMinusTv_le_of_fullPublic_cmi
        n σ S hβ hsmall hsize hH (by
          simpa [τ, hH] using hcmi)
  exact
    G.avgOutside_edgeRaoRightPaperARMinusCondFiberTv_le_of_fullAliceHeavy
      n σ S hβ hsmall hS hheavy

end

end

end Games.Rao
