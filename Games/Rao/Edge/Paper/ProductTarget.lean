import Games.Rao.Edge.Paper.Fiber

/-!
# Product target laws for `(E_i, (A, R_{-i}))` under the heavy-conditioned source

In the proof of Claim 30 of Rao, *Parallel Repetition in Projection Games and a Concentration
Bound*, the true law of the pair (target edge `E_i`, variable `(A, R_{-i})`) is compared with a
"product target" law: sample the public variable `(R, A)` from its posterior under `W_S` and the
heavy event `edgeRaoFullAliceHeavy`, then resample the target edge at coordinate `i` from
`q × fair` given the public value at `i`. This file defines both laws and their fiberwise TV
distance, proves that the product target law has the same `(A, R_{-i})` marginal as the true law
(also jointly with the mask bit `V_i`), and deduces that the fiberwise TV distance averages to at
most `12β` over `i ∉ S`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

local instance _root_.Games.EdgeProjectionGame.edgeRaoPaperProductLawHeavyEventDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) :
    DecidablePred
      (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) := by
  classical
  exact Classical.decPred _

/-- The product target law of `(E_i, (A, R_{-i}))` under the heavy-conditioned source: sample the
public variable `(R, A)` from its posterior given `W_S` and the heavy event (threshold `τ`), then
sample `E_i` from `q × fair` conditioned on the public value at coordinate `i`, and record `E_i`
together with the `(A, R_{-i})` read off from the public variable. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyPaperProductTarget
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) :
    FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) := by
  classical
  letI : Nonempty E := G.edgeRaoEdgeNonempty
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        exact hH)
  exact
    post.bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            (e, G.edgeRaoPaperARMinusOfFullPublic S i x)

/-- The true law of `(E_i, (A, R_{-i}))` under the source conditioned on `W_S` and the heavy event
(threshold `τ`). -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyPaperTrueTarget
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) :
    FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
  (G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH).map fun rv =>
    (edgeRaoTargetEdge (E := E) i rv, G.edgeRaoPaperARMinusVar n σ S i rv)

/-- The TV distance between the true and product target laws of `(E_i, (A, R_{-i}))`, computed
fiberwise over the value of `(A, R_{-i})`: the average, over the heavy-conditioned law of
`(A, R_{-i})`, of the TV distance between the two conditional laws of `E_i`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyPaperProductFiberTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) : ℝ :=
  letI : Nonempty E := G.edgeRaoEdgeNonempty
  letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let P : FDist (((Fin n → Option A) × EdgeRaoR G n) × E) :=
    (G.edgeRaoFullAliceHeavyPaperTrueTarget n σ S τ hH i).map fun z => (z.2, z.1)
  let Q : FDist (((Fin n → Option A) × EdgeRaoR G n) × E) :=
    (G.edgeRaoFullAliceHeavyPaperProductTarget n σ S τ hH i).map fun z => (z.2, z.1)
  FDist.fiberTv (μ.map (G.edgeRaoPaperARMinusVar n σ S i))
    (fun z => P.condFst z)
    (fun z => Q.condFst z)

/-- The product target law (`edgeRaoFullAliceHeavyPaperProductTarget`) has the same `(A, R_{-i})`
marginal as the true heavy-conditioned law: resampling the target edge does not change the
variable. This is the `(A, R_{-i})` projection of
`edgeRaoFullAliceHeavy_arMinus_productTarget_snd_marginal_eq`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_paperARMinus_productTarget_paper_marginal_eq
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
    let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
      FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          exact hH)
    let Lprod : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      post.bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
              (e, G.edgeRaoPaperARMinusOfFullPublic S i x)
    Lprod.map Prod.snd =
      μ.map (G.edgeRaoPaperARMinusVar n σ S i) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        exact hH)
  let erase :
      (Fin n → Option A) × EdgeRaoR G n →
        (Fin n → Option A) × EdgeRaoR G n :=
    fun ζ => (ζ.1, G.edgeRaoRDropTargetMask i ζ.2)
  let Lold : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    post.bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i x)
  let Lprod : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    post.bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            (e, G.edgeRaoPaperARMinusOfFullPublic S i x)
  have hold :
      Lold.map Prod.snd =
        μ.map (G.edgeRaoARMinusVar n σ S i) := by
    simpa [μ, post, Lold] using
      G.edgeRaoFullAliceHeavy_arMinus_productTarget_snd_marginal_eq n σ S τ hH i
  have hL' :
      Lold.map (fun z => erase z.2) = Lprod.map Prod.snd := by
    dsimp [Lold, Lprod, erase]
    rw [FDist.map_bind, FDist.map_bind]
    congr
    funext x
    rw [FDist.map_map, FDist.map_map]
    rfl
  have hL :
      Lprod.map Prod.snd = (Lold.map Prod.snd).map erase := by
    calc
      Lprod.map Prod.snd = Lold.map (fun z => erase z.2) := hL'.symm
      _ = (Lold.map Prod.snd).map erase := by
          rw [FDist.map_map]
  calc
    Lprod.map Prod.snd = (Lold.map Prod.snd).map erase := hL
    _ = (μ.map (G.edgeRaoARMinusVar n σ S i)).map erase := by
        rw [hold]
    _ = μ.map (G.edgeRaoPaperARMinusVar n σ S i) := by
        dsimp [erase]
        rw [FDist.map_map]
        rfl

/-- Version of `edgeRaoFullAliceHeavy_paperARMinus_productTarget_paper_marginal_eq` that keeps the
mask bit `V_i`: the product target law and the true heavy-conditioned law have the same joint
marginal of `(V_i, (A, R_{-i}))`. Under the heavy-conditioned source `V_i` need not be a fair
bit. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavy_branchPaperARMinus_productTarget_branchPaper_marginal_eq
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (τ : ℝ)
    (hH : (G.edgeRaoSource n).probNNReal
        (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0)
    (i : Fin n) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
    let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
      FDist.publicFiberPosteriorFull
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (FDist.publicEventFiberMass
          (G.edgeRaoSource n)
          (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
          (G.edgeRaoSelectedAlice n σ S)
          (fun rv => G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S τ rv))
        (by
          rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
          exact hH)
    let Q : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
      post.bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i x).2.mask i,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i x))
    Q.map (fun z => (z.1, z.2.2)) =
      μ.map fun rv =>
        ((G.edgeRaoARMinusVar n σ S i rv).2.mask i,
          G.edgeRaoPaperARMinusVar n σ S i rv) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hH
  let post : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull
      ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
      (FDist.publicEventFiberMass
        (G.edgeRaoSource n)
        (fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoSelectedAlice n σ S)
        (fun rv => G.rawWinsOn n σ S rv.1 ∧
          G.edgeRaoFullAliceHeavy n σ S τ rv))
      (by
        rw [FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal]
        exact hH)
  let branchPaper :
      (Fin n → Option A) × EdgeRaoR G n →
        Bool × ((Fin n → Option A) × EdgeRaoR G n) :=
    fun ζ => (ζ.2.mask i, (ζ.1, G.edgeRaoRDropTargetMask i ζ.2))
  let Lold : FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    post.bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            (e, G.edgeRaoARMinusOfFullPublic S i x)
  let Q : FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) :=
    post.bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i x).2.mask i,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i x))
  have hold :
      Lold.map Prod.snd =
        μ.map (G.edgeRaoARMinusVar n σ S i) := by
    simpa [μ, post, Lold] using
      G.edgeRaoFullAliceHeavy_arMinus_productTarget_snd_marginal_eq n σ S τ hH i
  have hQ' :
      Lold.map (fun z => branchPaper z.2) =
        Q.map (fun z => (z.1, z.2.2)) := by
    dsimp [Q, Lold, branchPaper]
    rw [FDist.map_bind, FDist.map_bind]
    congr
    funext x
    rw [FDist.map_map, FDist.map_map]
    rfl
  have hQ :
      Q.map (fun z => (z.1, z.2.2)) =
        (Lold.map Prod.snd).map branchPaper := by
    calc
      Q.map (fun z => (z.1, z.2.2)) =
          Lold.map (fun z => branchPaper z.2) := hQ'.symm
      _ = (Lold.map Prod.snd).map branchPaper := by
          rw [FDist.map_map]
  calc
    Q.map (fun z => (z.1, z.2.2)) =
        (Lold.map Prod.snd).map branchPaper := hQ
    _ = (μ.map (G.edgeRaoARMinusVar n σ S i)).map branchPaper := by
        rw [hold]
    _ =
        μ.map fun rv =>
          ((G.edgeRaoARMinusVar n σ S i rv).2.mask i,
            G.edgeRaoPaperARMinusVar n σ S i rv) := by
        dsimp [branchPaper]
        rw [FDist.map_map]
        rfl

/-- Under the hypotheses of the Main Lemma with `0 < β < 1/18`, the fiberwise TV distance
`edgeRaoFullAliceHeavyPaperProductFiberTv` (with threshold `τ = 5β² Pr[W_S]`) averages to at most
`12β` over `i ∉ S`. Since the two laws have the same `(A, R_{-i})` marginal, this fiberwise
distance equals the TV distance between the laws, which is bounded by
`avgOutside_edgeRaoFullAliceHeavy_paperARMinus_productTargetTv_le` (the Corollary 27 comparison). -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoFullAliceHeavy_paperARMinus_productTargetFiberTv_le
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
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv) ≠ 0) :
    let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
    let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
    ((∑ i : I,
        G.edgeRaoFullAliceHeavyPaperProductFiberTv n σ S τ (by
          simpa [τ] using hH) i.1) /
        (Fintype.card I : ℝ)) ≤
      12 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let hHτ : (G.edgeRaoSource n).probNNReal
      (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0 := by
    simpa [τ] using hH
  let I : Type := {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}
  let Pold : I → FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) := fun i =>
    G.edgeRaoFullAliceHeavyPaperTrueTarget n σ S τ hHτ i.1
  let P : I → FDist (((Fin n → Option A) × EdgeRaoR G n) × E) := fun i =>
    (Pold i).map fun z => (z.2, z.1)
  let Lprod : I → FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) := fun i =>
    G.edgeRaoFullAliceHeavyPaperProductTarget n σ S τ hHτ i.1
  let Q : I → FDist (((Fin n → Option A) × EdgeRaoR G n) × E) := fun i =>
    (Lprod i).map fun z => (z.2, z.1)
  have hprod :
      ((∑ i : I,
        FDist.tv (Pold i) (Lprod i)) /
          (Fintype.card I : ℝ)) ≤
        12 * β := by
    simpa [τ, hHτ, I, Pold, Lprod, edgeRaoFullAliceHeavyPaperTrueTarget,
      edgeRaoFullAliceHeavyPaperProductTarget] using
      G.avgOutside_edgeRaoFullAliceHeavy_paperARMinus_productTargetTv_le
        n σ S hβ hsmall hS hsize hdense hH
  have hpoint :
      ∀ i : I,
        G.edgeRaoFullAliceHeavyPaperProductFiberTv n σ S τ hHτ i.1 =
          FDist.tv (Pold i) (Lprod i) := by
    intro i
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ hHτ
    have hPfst :
        (P i).map Prod.fst =
          μ.map (G.edgeRaoPaperARMinusVar n σ S i.1) := by
      dsimp [P, Pold, μ, edgeRaoFullAliceHeavyPaperTrueTarget]
      rw [FDist.map_map, FDist.map_map]
    have hQfst :
        (Q i).map Prod.fst =
          μ.map (G.edgeRaoPaperARMinusVar n σ S i.1) := by
      calc
        (Q i).map Prod.fst = (Lprod i).map Prod.snd := by
            dsimp [Q]
            rw [FDist.map_map]
        _ = μ.map (G.edgeRaoPaperARMinusVar n σ S i.1) := by
            simpa [μ, Lprod, edgeRaoFullAliceHeavyPaperProductTarget] using
              G.edgeRaoFullAliceHeavy_paperARMinus_productTarget_paper_marginal_eq
                n σ S τ hHτ i.1
    have hfst : (P i).map Prod.fst = (Q i).map Prod.fst := by
      rw [hPfst, hQfst]
    have hfiber :
        FDist.tv (P i) (Q i) =
          FDist.fiberTv (μ.map (G.edgeRaoPaperARMinusVar n σ S i.1))
            (fun z => (P i).condFst z)
            (fun z => (Q i).condFst z) := by
      simpa [hPfst] using
        FDist.tv_eq_fiberTv_condFst_of_map_fst_eq (P i) (Q i) hfst
    have hswap :
        FDist.tv (P i) (Q i) = FDist.tv (Pold i) (Lprod i) := by
      dsimp [P, Q]
      exact FDist.tv_map_prod_swap (Pold i) (Lprod i)
    rw [edgeRaoFullAliceHeavyPaperProductFiberTv]
    change
      FDist.fiberTv (μ.map (G.edgeRaoPaperARMinusVar n σ S i.1))
          (fun z => (P i).condFst z)
          (fun z => (Q i).condFst z) =
        FDist.tv (Pold i) (Lprod i)
    rw [← hfiber, hswap]
  calc
    (∑ i : I,
      G.edgeRaoFullAliceHeavyPaperProductFiberTv n σ S τ hHτ i.1) /
        (Fintype.card I : ℝ)
        =
      (∑ i : I, FDist.tv (Pold i) (Lprod i)) / (Fintype.card I : ℝ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _hi
        exact hpoint i
    _ ≤ 12 * β := hprod

end

end

end Games.Rao
