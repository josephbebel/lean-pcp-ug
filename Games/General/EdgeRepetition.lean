import Probability.FDist.Conditioning
import Probability.FDist.MapBind
import Probability.FDist.TotalVariation.Basic
import Games.General.Edge

/-!
# Repeated games with an explicit edge set

The obstruction of Moshkovitz–Ramnarayan–Yuen (MRY), *A no-go theorem for derandomized parallel
repetition: beyond Feige–Kilian*, treats the repeated verifier's edge set as a possibly
correlated subset of `E^k`.  Keeping that edge set explicit matters: different edges may have the
same visible pair of questions while carrying different constraints.

This file defines `RepeatedEdgeGame` (a repeated verifier that samples uniformly from an edge
type `E'`, each of whose edges is a `k`-tuple of base edges), lower bounds on its value from
history-dependent strategies, the uniform-marginals property and its counting consequence, and
the notions MRY's theorem is stated with: coordinate embeddings, robust embeddings and the size
blowup.
-/

namespace Games

open scoped BigOperators

noncomputable section

namespace EdgeGame
open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [Nonempty E]
variable {G : EdgeGame X Y A B E} {k : ℕ}

open Classical

/-- Under the uniform distribution, the probability of `P` is `|{a | P a}| / |α|`. -/
theorem uniform_prob_eq_filter_card
    (α : Type*) [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    (FDist.uniform α).prob P =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [FDist.uniform_prob_eq_average_indicator]
  rw [Finset.sum_boole]

/-- A repeated edge game whose verifier samples an edge `h` uniformly from `E'` and asks a
correlated `k`-tuple of base edges `source h`, checking the base predicate in every
coordinate. -/
structure RepeatedEdgeGame (G : EdgeGame X Y A B E) (k : ℕ) (E' : Type*)
    [Fintype E'] [Nonempty E'] where
  /-- The repeated verifier, with its own edge type `E'`. -/
  H : EdgeGame (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B) E'
  /-- The base edge used in each repeated coordinate. -/
  source : E' → Fin k → E
  /-- The visible repeated questions are induced from `source`. -/
  left_eq : ∀ h i, H.left h i = G.left (source h i)
  right_eq : ∀ h i, H.right h i = G.right (source h i)
  /-- The repeated verifier checks the base predicate in every coordinate. -/
  accept_eq : ∀ h (as : Fin k → A) (bs : Fin k → B),
    H.accept h as bs ↔ ∀ i, G.accept (source h i) (as i) (bs i)
  /-- The repeated edge is sampled uniformly. -/
  uniform : H.q = FDist.uniform E'

omit [Nonempty E] in
/-- A repeated edge game with a single edge has value `1` whenever every base edge has some
accepted answer pair: answer the fixed `k`-tuple of base edges correctly in every coordinate. -/
theorem RepeatedEdgeGame.value_eq_one_of_card_eq_one
    {E' : Type*} [Fintype E'] [Nonempty E']
    [Nonempty A] [Nonempty B]
    (R : RepeatedEdgeGame G k E')
    (hcard : Fintype.card E' = 1)
    (hlocal : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b) :
    R.H.value = 1 := by
  classical
  obtain ⟨h₀, hh₀⟩ := Fintype.card_eq_one_iff.mp hcard
  choose a b hab using fun i : Fin k => hlocal (R.source h₀ i)
  let σ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B) :=
    (fun _ => a, fun _ => b)
  have hall : ∀ h : E', R.H.wins h (σ.1 (R.H.left h)) (σ.2 (R.H.right h)) := by
    intro h
    rw [hh₀ h]
    change R.H.accept h₀ (σ.1 (R.H.left h₀)) (σ.2 (R.H.right h₀))
    rw [R.accept_eq]
    intro i
    simpa [σ] using hab i
  have hwin : R.H.winProb σ = 1 := by
    unfold EdgeGame.winProb
    rw [R.uniform]
    calc
      (FDist.uniform E').prob
          (fun h => R.H.wins h (σ.1 (R.H.left h)) (σ.2 (R.H.right h))) =
          (FDist.uniform E').prob (fun _ => True) := by
            apply FDist.prob_congr
            intro h
            exact ⟨fun _ => trivial, fun _ => hall h⟩
      _ = 1 := FDist.prob_true _
  have hval : 1 ≤ R.H.value := by
    calc
      1 = R.H.winProb σ := hwin.symm
      _ ≤ R.H.value := R.H.strategyValue_le_value σ
  exact le_antisymm R.H.value_le_one hval

/-- The prefix of a repeated question vector visible before coordinate `i`. -/
def historyPrefix {Z : Type*} {k : ℕ} (i : Fin k) (zs : Fin k → Z) :
    Fin i.val → Z :=
  fun j => zs ⟨j.val, j.isLt.trans i.isLt⟩

omit [Nonempty E] in
/-- Rules that answer coordinate `i` from the prover's own questions in coordinates `< i` and its
current question, and that win every coordinate on every repeated edge, combine into a parallel
strategy that wins every repeated edge. -/
theorem exists_history_strategy_wins
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E')
    (leftRule : ∀ i : Fin k, (Fin i.val → X) → X → A)
    (rightRule : ∀ i : Fin k, (Fin i.val → Y) → Y → B)
    (hcoord : ∀ h i,
      G.accept (R.source h i)
        (leftRule i (historyPrefix i (R.H.left h)) (R.H.left h i))
        (rightRule i (historyPrefix i (R.H.right h)) (R.H.right h i))) :
    ∃ σ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B),
      ∀ h, R.H.wins h (σ.1 (R.H.left h)) (σ.2 (R.H.right h)) := by
  let σ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B) :=
    (fun xs i => leftRule i (historyPrefix i xs) (xs i),
      fun ys i => rightRule i (historyPrefix i ys) (ys i))
  refine ⟨σ, ?_⟩
  intro h
  change R.H.accept h (σ.1 (R.H.left h)) (σ.2 (R.H.right h))
  rw [R.accept_eq]
  intro i
  simpa [σ] using hcoord h i

omit [Nonempty E] in
/-- If history-dependent coordinate rules win every coordinate on every repeated edge in `Good`,
then the repeated game has value at least `|Good| / |E'|`. -/
theorem value_ge_card_ratio_of_history_rules
    [Nonempty A] [Nonempty B]
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (Good : Finset E')
    (leftRule : ∀ i : Fin k, (Fin i.val → X) → X → A)
    (rightRule : ∀ i : Fin k, (Fin i.val → Y) → Y → B)
    (hcoord : ∀ h ∈ Good, ∀ i,
      G.accept (R.source h i)
        (leftRule i (historyPrefix i (R.H.left h)) (R.H.left h i))
        (rightRule i (historyPrefix i (R.H.right h)) (R.H.right h i))) :
    (Good.card : ℝ) / (Fintype.card E' : ℝ) ≤ R.H.value := by
  let σ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B) :=
    (fun xs i => leftRule i (historyPrefix i xs) (xs i),
      fun ys i => rightRule i (historyPrefix i ys) (ys i))
  have hwin : ∀ h ∈ Good,
      R.H.wins h (σ.1 (R.H.left h)) (σ.2 (R.H.right h)) := by
    intro h hh
    change R.H.accept h (σ.1 (R.H.left h)) (σ.2 (R.H.right h))
    rw [R.accept_eq]
    intro i
    simpa [σ] using hcoord h hh i
  have hprob : (Good.card : ℝ) / (Fintype.card E' : ℝ) ≤ R.H.winProb σ := by
    unfold EdgeGame.winProb
    rw [R.uniform]
    calc
      (Good.card : ℝ) / (Fintype.card E' : ℝ) =
          (FDist.uniform E').prob (fun h => h ∈ Good) := by
            rw [uniform_prob_eq_filter_card]
            simp
      _ ≤ (FDist.uniform E').prob
          (fun h => R.H.wins h (σ.1 (R.H.left h)) (σ.2 (R.H.right h))) := by
            apply FDist.prob_mono
            intro h hh
            exact hwin h hh
  exact hprob.trans (R.H.strategyValue_le_value σ)

/-- The distribution of the base edge in coordinate `i` of the repeated game. -/
def sourceMarginal
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (i : Fin k) : FDist E :=
  R.H.q.map (fun h => R.source h i)

/-- MRY's uniform-marginals property: in every coordinate the base edge is uniformly
distributed. -/
def HasUniformMarginals
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') : Prop :=
  ∀ i : Fin k, sourceMarginal R i = FDist.uniform E

/-- Uniform marginals make every base edge equally likely in each repeated coordinate. -/
theorem sourceMarginal_prob_eq_uniform
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (hMarg : HasUniformMarginals R)
    (i : Fin k) (e : E) :
    R.H.q.prob (fun h => R.source h i = e) =
      (FDist.uniform E).prob (fun e' => e' = e) := by
  classical
  calc
    R.H.q.prob (fun h => R.source h i = e) =
        (sourceMarginal R i).prob (fun e' => e' = e) := by
          symm
          exact FDist.prob_map_preimage R.H.q (fun h => R.source h i)
            (fun e' => e' = e)
    _ = (FDist.uniform E).prob (fun e' => e' = e) := by rw [hMarg i]

/-- The MRY marginal-count consequence: with uniform marginals, a fixed base edge `e` occurs in
coordinate `i` of exactly a `1/|E|` fraction of the repeated edges.  The statement is a ratio over
`ℝ`, so it does not need divisibility of `|E'|` by `|E|`. -/
theorem source_fiber_card_ratio
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (hMarg : HasUniformMarginals R)
    (i : Fin k) (e : E) :
    ((Finset.univ.filter (fun h => R.source h i = e)).card : ℝ) /
        (Fintype.card E' : ℝ) = 1 / (Fintype.card E : ℝ) := by
  have hq :
      R.H.q.prob (fun h => R.source h i = e) =
        ((Finset.univ.filter (fun h => R.source h i = e)).card : ℝ) /
          (Fintype.card E' : ℝ) := by
    rw [R.uniform]
    exact uniform_prob_eq_filter_card (α := E') (P := fun h => R.source h i = e)
  have hm := sourceMarginal_prob_eq_uniform R hMarg i e
  have he :
      (FDist.uniform E).prob (fun e' => e' = e) = 1 / (Fintype.card E : ℝ) := by
    rw [uniform_prob_eq_filter_card]
    have hfilter :
        (Finset.univ.filter (fun e' : E => e' = e)).card = 1 := by
      apply Finset.card_eq_one.mpr
      refine ⟨e, ?_⟩
      ext e'
      simp
    rw [hfilter]
    simp [one_div]
  linarith [hq, hm, he]

/-- The event that a repeated strategy wins in every coordinate in `C`. -/
def winsOn
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E')
    (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B))
    (C : Finset (Fin k)) (h : E') : Prop :=
  ∀ i ∈ C,
    G.accept (R.source h i)
      ((ψ.1 (R.H.left h)) i)
      ((ψ.2 (R.H.right h)) i)

omit [Nonempty E] in
@[simp]
theorem winsOn_empty
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E')
    (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B)) (h : E') :
    winsOn R ψ ∅ h := by
  intro i hi
  simp at hi

omit [Nonempty E] in
/-- Winning in more coordinates implies winning in every smaller coordinate set. -/
theorem winsOn_mono
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E')
    (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B))
    {C D : Finset (Fin k)} (hCD : C ⊆ D) {h : E'}
    (hwin : winsOn R ψ D h) : winsOn R ψ C h := by
  intro i hi
  exact hwin i (hCD hi)

omit [Nonempty E] in
/-- The corresponding winning-event probabilities are monotone in the coordinate set. -/
theorem winsOn_prob_mono
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E')
    (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B))
    {C D : Finset (Fin k)} (hCD : C ⊆ D) :
    R.H.q.prob (winsOn R ψ D) ≤ R.H.q.prob (winsOn R ψ C) := by
  apply R.H.q.prob_mono
  intro h hwin
  exact winsOn_mono R ψ hCD hwin

/-- An embedding of the base game into coordinate `i` of the repeated game, with the edge sets
explicit (MRY's separable embedding).

`left` and `right` extend a base question to a repeated question with the given question in
coordinate `i`; `lift` sends a base edge to a repeated edge whose visible questions are these
extensions and whose coordinate-`i` base edge is the original one.  The `lift` field is needed
when there are parallel edges with distinct constraints; a map on visible question pairs alone
would lose that information. -/
structure CoordinateEmbedding
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (i : Fin k) where
  left : X → Fin k → X
  right : Y → Fin k → Y
  lift : E → E'
  left_coordinate : ∀ x, left x i = x
  right_coordinate : ∀ y, right y i = y
  lift_left : ∀ e, R.H.left (lift e) = left (G.left e)
  lift_right : ∀ e, R.H.right (lift e) = right (G.right e)
  /-- The lifted incidence remembers the base incidence it realizes. -/
  source_coordinate : ∀ e, R.source (lift e) i = e

/-- The probability, over a base edge `e ∼ G.q`, that the repeated strategy `ψ` wins every
coordinate in `C` on the lifted repeated edge `lift e`. -/
def CoordinateEmbedding.winProb
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E')
    (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B))
    (C : Finset (Fin k)) (emb : CoordinateEmbedding R i) : ℝ :=
  G.q.prob (winsOn R ψ C ∘ emb.lift)

/-- MRY's robust-embedding condition: for every repeated strategy `ψ` and coordinate set `C`
there are a coordinate `i ∉ C` and an embedding into coordinate `i` such that, if `ψ` wins every
coordinate of `C` with probability at least `γ C.card`, then it also wins every coordinate of `C` on
the lifted base edges with probability at least `1 - ε`. -/
def IsRobustEmbedding
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (γ : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B))
    (C : Finset (Fin k)),
    ∃ i : Fin k, i ∉ C ∧
      ∃ emb : CoordinateEmbedding R i,
        R.H.q.prob (winsOn R ψ C) ≥ γ C.card →
          emb.winProb R ψ C ≥ 1 - ε

/-- The size blowup of the repeated verifier: the number of edges in the support of its edge law
divided by the number of base edges (which is `|E'| / |E|`, `sizeBlowup_eq_card_ratio`). -/
def sizeBlowup
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') : ℝ :=
  ((Finset.univ.filter fun e => R.H.q.p e ≠ 0).card : ℝ) /
    (Fintype.card E : ℝ)

omit [Nonempty E] in
@[simp]
theorem sizeBlowup_eq_card_ratio
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') :
    sizeBlowup R = (Fintype.card E' : ℝ) / (Fintype.card E : ℝ) := by
  simp [sizeBlowup, R.uniform, FDist.uniform_apply]

end EdgeGame

end

end Games
