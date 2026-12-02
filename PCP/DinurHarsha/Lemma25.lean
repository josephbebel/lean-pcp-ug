import PCP.DinurHarsha.Definitions

/-!
# Robust PCPs and Label-Cover (Lemma 2.5 of Dinur–Harsha)

This file formalises the structural correspondence between robust PCP
verifiers (Definition 2.3) and Label-Cover instances (Definition 2.2) of Dinur–Harsha,
*Composition of low-error 2-query PCPs using decodable PCPs*.

The paper's Lemma 2.5 is stated at the level of NP-hardness; the
relevant *per-instance* content is the pair of constructions:

* `RobustPCPVerifier.toLabelCover V x` produces a Label-Cover instance
  whose left vertices are random strings, right vertices are proof
  positions, and edges record which proof positions are read on which
  random string.
* `LabelCover.WindowListing.toRobustPCPVerifier WL` produces, from a Label-Cover
  instance `I` with a listing `WL` of each left vertex's neighbours, a robust PCP
  verifier whose random strings are left vertices, whose local window reads
  the right neighbours, and whose local predicate asserts the existence
  of a consistent left label.

## Main results

* `RobustPCPVerifier.complete_implies_LC_value_one` — completeness of `V` gives an
  accepting labeling of `V.toLabelCover x` satisfying every edge;
* `RobustPCPVerifier.LC_value_one_implies_complete` — the converse, under window
  injectivity (`WindowInjective`);
* `RobustPCPVerifier.toLabelCover_satFrac_eq_avg_agrPair` and
  `RobustPCPVerifier.robustSoundnessBound_implies_LC_satFrac_le` — under window
  injectivity, robust soundness `δ` bounds the satisfied fraction of every accepting
  labeling by `δ`;
* `LabelCover.WindowListing.toRobustPCPVerifier_complete` and
  `LabelCover.WindowListing.toRobustPCPVerifier_robustSoundness` — completeness and
  robust soundness of the verifier built from a Label-Cover instance with a window
  listing.
-/

namespace PCP.DinurHarsha
section

open scoped BigOperators

noncomputable section

namespace RobustPCPVerifier

variable {Stmt α : Type*} {m q : ℕ} {Rand : Type*} [Fintype Rand]
variable (V : RobustPCPVerifier Stmt α m q Rand)

/--
**Lemma 2.5, (2 → 1) construction.**

The Label-Cover instance associated to a robust PCP verifier `V` and
statement `x`:

* **Left vertices:** `Rand` (random strings of `V`).
* **Right vertices:** `Fin m` (proof positions).
* **Edges:** `(R, i)` whenever some query of `V` on `(x, R)` reads
  position `i`.
* **Left alphabet:** `Fin q → α` (a local view).
* **Right alphabet:** `α` (a single proof symbol).
* **Projection** on edge `(R, i)`: select any `j` with `window x R j = i`
  (we pick a canonical one via `Classical.choose`) and return the `j`-th
  symbol of the left view.
-/
def toLabelCover [Nonempty α] (x : Stmt) :
    LabelCover Rand (Fin m) (Fin q → α) α := by
  classical
  refine
    { edges := (Finset.univ : Finset (Rand × Fin m)).filter
        (fun p => ∃ j : Fin q, V.window x p.1 j = p.2)
      proj := fun p v =>
        if h : ∃ j : Fin q, V.window x p.1 j = p.2
          then v (Classical.choose h)
          else Classical.arbitrary α
      -- The paper's "accepting view" restriction (Lemma 2.5): only consider
      -- labelings whose left labels are accepting views at each random
      -- string. This is what makes `ValueAtMost δ` match `V.RobustSoundness δ`
      -- rather than always trivially holding via the L₁ := localView trick.
      validLeftLabel := fun L₁ : Rand → (Fin q → α) =>
        ∀ R : Rand, V.predicate x R (L₁ R) }

/--
A Label-Cover labeling whose left labels are *accepting* local views,
i.e., views passing the verifier's local predicate. This is the side
condition that Lemma 2.5 silently bakes into the choice of left
alphabet `Σ′(n)`.
-/
def IsAcceptingLabeling (x : Stmt)
    (L : Labeling Rand (Fin m) (Fin q → α) α) : Prop :=
  ∀ R : Rand, V.predicate x R (L.1 R)

@[simp]
theorem mem_toLabelCover_edges [Nonempty α] (x : Stmt) (p : Rand × Fin m) :
    p ∈ ((V.toLabelCover x).edges) ↔ ∃ j : Fin q, V.window x p.1 j = p.2 := by
  classical
  simp [toLabelCover]

theorem toLabelCover_proj_of_edge [Nonempty α] (x : Stmt) (p : Rand × Fin m)
    (h : ∃ j : Fin q, V.window x p.1 j = p.2) (v : Fin q → α) :
    (V.toLabelCover x).proj p v = v (Classical.choose h) := by
  classical
  simp [toLabelCover, dite_eq_left h]

/--
**Lemma 2.5 — completeness direction (forward).**

If some proof makes every local predicate hold, then the associated
Label-Cover instance admits an accepting labeling satisfying every
edge.

In other words, every "completely-accepting proof" of `V` exhibits a
left-and-right labeling that satisfies every edge constraint, with
left labels chosen to be accepting local views (the labeling of left
vertices is precisely the per-random-string local view of the proof).
-/
theorem complete_implies_LC_value_one [Nonempty α] (x : Stmt)
    (h : ∃ π : Fin m → α, ∀ R : Rand, V.predicate x R (V.localView x π R)) :
    ∃ L : Labeling Rand (Fin m) (Fin q → α) α,
      V.IsAcceptingLabeling x L ∧
        ∀ e ∈ (V.toLabelCover x).edges, (V.toLabelCover x).SatisfiesEdge L e := by
  classical
  rcases h with ⟨π, hπ⟩
  refine ⟨(fun R => V.localView x π R, π), ?_, ?_⟩
  · -- The left labels are the verifier's local views, which are accepting.
    intro R
    exact hπ R
  · -- Every edge is satisfied: the proj selects some `j` with
    -- `window R j = i`, and the right symbol at `i` is exactly `π i`.
    rintro ⟨R, i⟩ hRi
    have hex : ∃ j : Fin q, V.window x R j = i :=
      (V.mem_toLabelCover_edges x ⟨R, i⟩).mp hRi
    have hjspec : V.window x R (Classical.choose hex) = i :=
      Classical.choose_spec hex
    show (V.toLabelCover x).proj (R, i) (V.localView x π R) = π i
    rw [V.toLabelCover_proj_of_edge x (R, i) hex]
    -- `localView x π R j = π (window x R j) = π i` for the chosen `j`
    change π (V.window x R (Classical.choose hex)) = π i
    rw [hjspec]

/--
**Window injectivity.** A statement-local hypothesis: for every random
string `R`, the local window `Fin q → Fin m` does not visit any
proof position twice. Under this assumption the backward direction of
Lemma 2.5 also goes through.
-/
def WindowInjective (x : Stmt) : Prop :=
  ∀ R : Rand, Function.Injective (V.window x R)

/--
**Lemma 2.5 — completeness direction (backward, under window injectivity).**

If `V`'s window is injective for every `R` at `x` and the associated
Label-Cover instance admits an accepting labeling satisfying every
edge, then some proof of `V` makes every local predicate hold.
-/
theorem LC_value_one_implies_complete [Nonempty α] (x : Stmt)
    (hinj : V.WindowInjective x)
    (h : ∃ L : Labeling Rand (Fin m) (Fin q → α) α,
            V.IsAcceptingLabeling x L ∧
              ∀ e ∈ (V.toLabelCover x).edges,
                (V.toLabelCover x).SatisfiesEdge L e) :
    ∃ π : Fin m → α, ∀ R : Rand, V.predicate x R (V.localView x π R) := by
  classical
  rcases h with ⟨L, hacc, hedges⟩
  refine ⟨L.2, fun R => ?_⟩
  -- `localView L.2 R = L.1 R`; then `hacc` applies
  have h_eq : V.localView x L.2 R = L.1 R := by
    funext j
    -- For each `j`, the edge `(R, V.window x R j)` exists and is satisfied.
    have hex : ∃ j' : Fin q, V.window x R j' = V.window x R j := ⟨j, rfl⟩
    have hmem : (R, V.window x R j) ∈ (V.toLabelCover x).edges := by
      rw [V.mem_toLabelCover_edges]; exact hex
    have hsat := hedges _ hmem
    have h_proj := V.toLabelCover_proj_of_edge x (R, V.window x R j) hex (L.1 R)
    -- Window injectivity ⇒ the canonical `j'` equals `j`.
    have hjspec : V.window x R (Classical.choose hex) = V.window x R j :=
      Classical.choose_spec hex
    have h_jeq : Classical.choose hex = j := hinj R hjspec
    show L.2 (V.window x R j) = L.1 R j
    have hsat' : (V.toLabelCover x).proj (R, V.window x R j) (L.1 R) = L.2 (V.window x R j) :=
      hsat
    rw [h_proj, h_jeq] at hsat'
    exact hsat'.symm
  rw [h_eq]
  exact hacc R

/-! ### Robust soundness direction (under window injectivity)

The `(R, j) ↦ (R, V.window x R j)` mapping sends queries to edges of the
Label-Cover instance. Under window injectivity, this map is injective and
its image is exactly the edge set, which lets us identify

`(V.toLabelCover x).satFrac L = Probability.avg (fun R => agrPair (localView L.2 R) (L.1 R))`

for any accepting labeling `L`. Combined with `agrPair_le_agrSet`, this
gives the soundness direction of Lemma 2.5: robust soundness ≤ δ implies
every accepting LC labeling has satisfaction fraction ≤ δ.

The identity `satFrac = avg agrPair` is a counting argument: an image of an injection
`Rand × Fin q ↪ edges`, plus indicator sum-of-product manipulations.  The composition
theorem (Section 4) does not use this direction; it works directly with robust PCP
verifiers.
-/

/--
The `(R, j) ↦ (R, V.window x R j)` map sending a query to the edge it
witnesses. Under `WindowInjective`, this map is injective and its image
is exactly the edge set of `V.toLabelCover x`.
-/
def queryEdge (x : Stmt) : Rand × Fin q → Rand × Fin m :=
  fun p => (p.1, V.window x p.1 p.2)

theorem queryEdge_injective (x : Stmt) (hinj : V.WindowInjective x) :
    Function.Injective (V.queryEdge x) := by
  rintro ⟨R₁, j₁⟩ ⟨R₂, j₂⟩ h
  have hR : R₁ = R₂ := (Prod.mk.injEq _ _ _ _).mp h |>.1
  have hw : V.window x R₁ j₁ = V.window x R₂ j₂ :=
    (Prod.mk.injEq _ _ _ _).mp h |>.2
  subst hR
  exact Prod.ext rfl (hinj _ hw)

theorem toLabelCover_edges_eq_image [Nonempty α] [DecidableEq Rand] (x : Stmt) :
    (V.toLabelCover x).edges =
      (Finset.univ : Finset (Rand × Fin q)).image (V.queryEdge x) := by
  classical
  ext ⟨R, i⟩
  constructor
  · intro hRi
    rcases (V.mem_toLabelCover_edges x ⟨R, i⟩).mp hRi with ⟨j, hj⟩
    exact Finset.mem_image.mpr ⟨(R, j), Finset.mem_univ _, by simp [queryEdge, hj]⟩
  · rintro himg
    rcases Finset.mem_image.mp himg with ⟨⟨R', j⟩, _, hp⟩
    have hRR : R' = R := (Prod.mk.injEq _ _ _ _).mp hp |>.1
    have hij : V.window x R' j = i := (Prod.mk.injEq _ _ _ _).mp hp |>.2
    rw [hRR] at hij
    exact (V.mem_toLabelCover_edges x ⟨R, i⟩).mpr ⟨j, hij⟩

theorem toLabelCover_edges_card [Nonempty α] [DecidableEq Rand] (x : Stmt)
    (hinj : V.WindowInjective x) :
    ((V.toLabelCover x).edges).card = Fintype.card Rand * q := by
  classical
  rw [V.toLabelCover_edges_eq_image x]
  rw [Finset.card_image_of_injective _ (V.queryEdge_injective x hinj)]
  simp [Fintype.card_prod, Fintype.card_fin]

/-! #### Supporting lemmas for the sat-edge / sat-query bijection

The chain of identities

  `(filter sat-edge).card`
    `=` (image-of-injection, under window injectivity)
  `(filter sat-query).card`
    `=` (Finset.sum_filter / sum-of-indicators)
  `∑ R, |{j : L.1 R j = L.2 (V.window x R j)}|`

is encapsulated in `toLabelCover_satFilter_eq_image` (set equality) plus
`Finset.card_image_of_injective` plus `Finset.card_filter`.
-/

/--
**Sat-edge image identity.** Under window injectivity, the satisfied
edges of `V.toLabelCover x` are exactly the image under `queryEdge` of
the "satisfied query" pairs `{(R, j) : L.1 R j = L.2 (V.window x R j)}`.
-/
theorem toLabelCover_satFilter_eq_image
    [Nonempty α] [DecidableEq α] [DecidableEq Rand]
    (x : Stmt) (hinj : V.WindowInjective x)
    (L : Labeling Rand (Fin m) (Fin q → α) α) :
    ((V.toLabelCover x).edges.filter ((V.toLabelCover x).SatisfiesEdge L)) =
      ((Finset.univ : Finset (Rand × Fin q)).filter
          (fun p : Rand × Fin q => L.1 p.1 p.2 = L.2 (V.window x p.1 p.2))).image
        (V.queryEdge x) := by
  classical
  ext ⟨R, i⟩
  constructor
  · rintro hmem
    rw [Finset.mem_filter] at hmem
    rcases hmem with ⟨hRi, hsat⟩
    rcases (V.mem_toLabelCover_edges x ⟨R, i⟩).mp hRi with ⟨j, hj⟩
    have hex : ∃ j' : Fin q, V.window x R j' = i := ⟨j, hj⟩
    have hjspec : V.window x R (Classical.choose hex) = i :=
      Classical.choose_spec hex
    -- Under injectivity, the canonical `j'` equals `j`.
    have hj_eq : Classical.choose hex = j := by
      apply hinj R
      rw [hjspec, hj]
    have h_proj := V.toLabelCover_proj_of_edge x (R, i) hex (L.1 R)
    have hsat' : (V.toLabelCover x).proj (R, i) (L.1 R) = L.2 i := hsat
    rw [h_proj, hj_eq] at hsat'
    refine Finset.mem_image.mpr ⟨(R, j), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      show L.1 R j = L.2 (V.window x R j)
      rw [hj]; exact hsat'
    · simp [queryEdge, hj]
  · intro himg
    rcases Finset.mem_image.mp himg with ⟨⟨R', j⟩, hpq, hp⟩
    rw [Finset.mem_filter] at hpq
    have hpq2 : L.1 R' j = L.2 (V.window x R' j) := hpq.2
    have hRR : R' = R := (Prod.mk.injEq _ _ _ _).mp hp |>.1
    have hij : V.window x R' j = i := (Prod.mk.injEq _ _ _ _).mp hp |>.2
    rw [hRR] at hpq2 hij
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact (V.mem_toLabelCover_edges x ⟨R, i⟩).mpr ⟨j, hij⟩
    · have hex : ∃ j' : Fin q, V.window x R j' = i := ⟨j, hij⟩
      have hjspec : V.window x R (Classical.choose hex) = i :=
        Classical.choose_spec hex
      have hj_eq : Classical.choose hex = j := by
        apply hinj R
        rw [hjspec, hij]
      have h_proj := V.toLabelCover_proj_of_edge x (R, i) hex (L.1 R)
      show (V.toLabelCover x).proj (R, i) (L.1 R) = L.2 i
      rw [h_proj, hj_eq]
      rw [hij] at hpq2
      exact hpq2

/--
**Filter cardinality of satisfied edges.** Under window injectivity,
the satisfied edges are in bijection with the "satisfied queries"
`{(R, j) : L.1 R j = L.2 (V.window x R j)}`.
-/
theorem toLabelCover_filter_satEdge_card [Nonempty α] [DecidableEq α] [DecidableEq Rand]
    (x : Stmt)
    (hinj : V.WindowInjective x)
    (L : Labeling Rand (Fin m) (Fin q → α) α) :
    (((V.toLabelCover x).edges).filter
        ((V.toLabelCover x).SatisfiesEdge L)).card =
      ((Finset.univ : Finset (Rand × Fin q)).filter
        (fun p : Rand × Fin q => L.1 p.1 p.2 = L.2 (V.window x p.1 p.2))).card := by
  classical
  rw [V.toLabelCover_satFilter_eq_image x hinj L]
  exact Finset.card_image_of_injective _ (V.queryEdge_injective x hinj)

/--
`agrPair` of two `Fin q → α` views equals the cardinality of the agreeing
positions divided by `q`.
-/
theorem agrPair_eq_filter_card_div [DecidableEq α]
    (x y : Fin q → α) :
    agrPair x y =
      (((Finset.univ : Finset (Fin q)).filter (fun j => x j = y j)).card : ℝ) /
        (q : ℝ) := by
  classical
  have h_card_eq :
      ((Finset.univ : Finset (Fin q)).filter (fun j => x j = y j)).card =
      ∑ j : Fin q, (if x j = y j then (1 : ℕ) else 0) := Finset.card_filter _ _
  unfold agrPair Probability.eventProb Probability.avg
  rw [Fintype.card_fin]
  congr 1
  rw [h_card_eq]
  push_cast
  -- Both sides sum the indicator over `Fin q`; the decidability instance
  -- in the unfolded `eventProb` is `Classical.propDecidable`, while the
  -- inferred one here may differ — reconcile via a per-element case split.
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : x j = y j
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/--
**Sum-of-cards identity.** The cardinality of the sat-query filter
equals the sum over `R` of the per-`R` agreeing-position count.
-/
theorem satQuery_filter_card_eq_sum [DecidableEq α] [DecidableEq Rand]
    (x : Stmt) (L : Labeling Rand (Fin m) (Fin q → α) α) :
    (((Finset.univ : Finset (Rand × Fin q)).filter
        (fun p : Rand × Fin q => L.1 p.1 p.2 = L.2 (V.window x p.1 p.2))).card : ℝ) =
      ∑ R : Rand,
        (((Finset.univ : Finset (Fin q)).filter
          (fun j => L.1 R j = L.2 (V.window x R j))).card : ℝ) := by
  classical
  have h_split :
      ((Finset.univ : Finset (Rand × Fin q)).filter
        (fun p : Rand × Fin q => L.1 p.1 p.2 = L.2 (V.window x p.1 p.2))).card =
      ∑ R : Rand,
        ((Finset.univ : Finset (Fin q)).filter
          (fun j => L.1 R j = L.2 (V.window x R j))).card := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    rw [Finset.card_filter]
  exact_mod_cast h_split

/--
**Lemma 2.5 — robust soundness direction (identity step).**

Under window injectivity, the satisfaction fraction of any labeling of
`V.toLabelCover x` is exactly the average over `R` of the pairwise
agreement between the local view of `L.2` and the left label `L.1 R`.
-/
theorem toLabelCover_satFrac_eq_avg_agrPair
    [Nonempty α] [DecidableEq α] [DecidableEq Rand] [Nonempty Rand]
    (x : Stmt) (hq : 0 < q) (hinj : V.WindowInjective x)
    (L : Labeling Rand (Fin m) (Fin q → α) α) :
    (V.toLabelCover x).satFrac L =
      Probability.avg (fun R : Rand => agrPair (V.localView x L.2 R) (L.1 R)) := by
  classical
  have h_edges_pos : 0 < ((V.toLabelCover x).edges).card := by
    rw [V.toLabelCover_edges_card x hinj]
    exact Nat.mul_pos Fintype.card_pos hq
  have h_satFrac :
      (V.toLabelCover x).satFrac L =
        (((V.toLabelCover x).edges.filter
            ((V.toLabelCover x).SatisfiesEdge L)).card : ℝ) /
          ((V.toLabelCover x).edges.card : ℝ) := by
    unfold LabelCover.satFrac
    rw [ite_eq_right h_edges_pos.ne']
  rw [h_satFrac, V.toLabelCover_filter_satEdge_card x hinj L,
      V.toLabelCover_edges_card x hinj,
      V.satQuery_filter_card_eq_sum x L]
  -- each `agrPair` is a filter cardinality divided by `q`
  have h_agrPair_eq : ∀ R : Rand,
      agrPair (V.localView x L.2 R) (L.1 R) =
        (((Finset.univ : Finset (Fin q)).filter
            (fun j => L.1 R j = L.2 (V.window x R j))).card : ℝ) /
          (q : ℝ) := by
    intro R
    rw [agrPair_eq_filter_card_div]
    congr 1
    refine congr_arg (fun s : Finset (Fin q) => (s.card : ℝ)) ?_
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    show V.localView x L.2 R j = L.1 R j ↔ L.1 R j = L.2 (V.window x R j)
    exact eq_comm
  show _ = Probability.avg (fun R : Rand => agrPair (V.localView x L.2 R) (L.1 R))
  rw [show (fun R : Rand => agrPair (V.localView x L.2 R) (L.1 R)) =
        (fun R : Rand =>
          (((Finset.univ : Finset (Fin q)).filter
              (fun j => L.1 R j = L.2 (V.window x R j))).card : ℝ) /
            (q : ℝ)) from funext h_agrPair_eq]
  unfold Probability.avg
  rw [← Finset.sum_div]
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hR_ne : (Fintype.card Rand : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp

/--
**Lemma 2.5 — robust soundness direction (final form).**

Under window injectivity, if `V` has robust soundness ≤ δ at `x`, then
every accepting labeling of `V.toLabelCover x` satisfies at most a
`δ`-fraction of the edges.
-/
theorem robustSoundnessBound_implies_LC_satFrac_le
    [Nonempty α] [Fintype α] [DecidableEq α] [DecidableEq Rand] [Nonempty Rand]
    (x : Stmt) (hq : 0 < q)
    [∀ R, DecidablePred (V.predicate x R)]
    (hinj : V.WindowInjective x) {δ : ℝ}
    (h : ∀ π : Fin m → α,
      Probability.avg (fun R : Rand =>
        agrSet (V.localView x π R)
          ((Finset.univ : Finset (Fin q → α)).filter (V.predicate x R))) ≤ δ) :
    ∀ L : Labeling Rand (Fin m) (Fin q → α) α,
      V.IsAcceptingLabeling x L →
      (V.toLabelCover x).satFrac L ≤ δ := by
  classical
  intro L hL
  rw [V.toLabelCover_satFrac_eq_avg_agrPair x hq hinj L]
  -- for each `R`, `agrPair (localView L.2 R) (L.1 R) ≤ agrSet (localView, accepting)`
  have h_agr_le_agrSet : ∀ R : Rand,
      agrPair (V.localView x L.2 R) (L.1 R) ≤
        agrSet (V.localView x L.2 R)
          ((Finset.univ : Finset (Fin q → α)).filter (V.predicate x R)) := by
    intro R
    apply agrPair_le_agrSet
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL R⟩
  -- average over `R` and apply `h`
  refine le_trans ?_ (h L.2)
  unfold Probability.avg
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum (fun R _ => h_agr_le_agrSet R)

end RobustPCPVerifier

/-! ## Lemma 2.5, (1 → 2) construction (Label-Cover → Robust PCP) -/

namespace LabelCover

variable {U V_ α₁ α₂ : Type*}

/--
The (right-)degree of left vertex `u` in the Label-Cover instance:
the number of edges incident to `u`.
-/
def leftDegree [DecidableEq U] [DecidableEq V_]
    (I : LabelCover U V_ α₁ α₂) (u : U) : ℕ :=
  (I.edges.filter (fun p => p.1 = u)).card

/--
**Lemma 2.5, (1 → 2) construction.**

The robust PCP verifier associated to a Label-Cover instance `I` is
parameterised by an explicit listing of each left vertex's neighbours
(an order on incident edges), since the paper assumes a fixed window
structure of size `q`.

For a left vertex `u` with `q` listed neighbours
`v₀, …, v_{q−1}`, the verifier on random string `u` reads positions
`v₀, …, v_{q−1}` and accepts iff there exists some left label
`σ ∈ α₁` such that `proj (u, v_j) σ = π v_j` for every `j`.

We package the listing as a function `windowList : U → Fin q → V_`
together with a witness that each `windowList u j` is a neighbour of `u`.
-/
structure WindowListing (I : LabelCover U V_ α₁ α₂) (q : ℕ) where
  /-- An explicit ordering of `u`'s neighbours, of length `q`. -/
  windowList : U → Fin q → V_
  /-- Each listed pair is an edge of `I`. -/
  isNeighbour : ∀ (u : U) (j : Fin q), (u, windowList u j) ∈ I.edges

namespace WindowListing

variable {I : LabelCover U V_ α₁ α₂} {q : ℕ}

/--
The robust PCP verifier built from a Label-Cover instance with an
explicit window listing of length `q`. The proof is a `V_`-indexed
assignment of right symbols (i.e., a labelling of right vertices),
the random string is a left vertex `u`, and the local predicate at
`u` asks for the existence of a left label consistent with the view.
-/
def toRobustPCPVerifier [Fintype V_] [Fintype U]
    (WL : WindowListing I q) :
    RobustPCPVerifier Unit α₂ (Fintype.card V_) q U where
  window := fun _ u j =>
    Fintype.equivFin V_ (WL.windowList u j)
  predicate := fun _ u view =>
    ∃ σ : α₁,
      ∀ j : Fin q, I.proj (u, WL.windowList u j) σ = view j
  -- A proof `π : Fin (card V_) → α₂` is "valid" iff there is a left labeling
  -- `L₁ : U → α₁` such that for every `u, j`, the projection at the listed edge
  -- agrees with `π` at the right vertex. When the window listing covers all
  -- edges of `I`, this is equivalent to `(L₁, π ∘ (Fintype.equivFin V_).symm)`
  -- being a satisfying labeling of `I`.
  validProof := fun _ π =>
    ∃ L₁ : U → α₁, ∀ u : U, ∀ j : Fin q,
      I.proj (u, WL.windowList u j) (L₁ u) =
        π (Fintype.equivFin V_ (WL.windowList u j))

/-- **Lemma 2.5, (1 → 2) — completeness direction.**

If `I` admits a labeling `L = (L₁, L₂)` satisfying every edge, then the constructed
verifier `toRobustPCPVerifier WL` has the `Completeness` property of robust PCP verifiers.
The witnessing proof is `π i := L.2 ((Fintype.equivFin V_).symm i)` (encode `L.2` via the
canonical enumeration of `V_`), and the witnessing left label at random string `u` is
`L.1 u`. -/
theorem toRobustPCPVerifier_complete [Fintype V_] [Fintype U]
    (WL : WindowListing I q)
    (L : Labeling U V_ α₁ α₂)
    (hL : ∀ e ∈ I.edges, I.SatisfiesEdge L e) :
    (WL.toRobustPCPVerifier).Completeness := by
  classical
  intro x _hx
  -- the proof `L.2`, reindexed along `Fintype.equivFin`
  refine ⟨fun i => L.2 ((Fintype.equivFin V_).symm i), ?_⟩
  intro u
  show ∃ σ : α₁, ∀ j : Fin q,
      I.proj (u, WL.windowList u j) σ =
        (WL.toRobustPCPVerifier).localView x
          (fun i => L.2 ((Fintype.equivFin V_).symm i)) u j
  refine ⟨L.1 u, ?_⟩
  intro j
  -- `localView u j = π (window u j) = L.2 (windowList u j)`
  show I.proj (u, WL.windowList u j) (L.1 u) =
        L.2 ((Fintype.equivFin V_).symm
          ((WL.toRobustPCPVerifier).window x u j))
  show I.proj (u, WL.windowList u j) (L.1 u) =
        L.2 ((Fintype.equivFin V_).symm
          (Fintype.equivFin V_ (WL.windowList u j)))
  rw [Equiv.symm_apply_apply]
  -- `L` satisfies the edge `(u, windowList u j)` of `I`
  exact hL (u, WL.windowList u j) (WL.isNeighbour u j)

/-! ### Lemma 2.5, (1 → 2): robust soundness direction

If `I` has Label-Cover value at most `δ` and the window listing covers each
left vertex's neighbors exactly once (i.e., `I.edges` equals the disjoint
union of `windowList u`'s image as `u` varies), then the constructed
verifier `toRobustPCPVerifier WL` has `RobustSoundness ≤ δ`.

The proof builds, for any proof `π`, a Label-Cover labeling `(L₁, L₂)`:
- `L₂(v) := π(Fintype.equivFin V_ v)` encodes `π` as a right labeling.
- `L₁(u)` is chosen to maximise per-`u` agreement (via `argmax_σ`).

Then `satFrac(L₁, L₂)` equals exactly the robust-soundness measure
`avg_u agrSet(localView u, accepting_views)`, and the value bound gives
the result.

For the cardinality computation we need the window listing to enumerate
edges injectively and surjectively per `u`. -/

/-- **Lemma 2.5, (1 → 2) — robust soundness direction.**

If `I.ValueAtMost δ` and the window listing is `q`-regular (each `u`'s window
enumerates exactly its `q` neighbors in `I`, without duplicates, covering
every neighbor), then `toRobustPCPVerifier WL` has robust soundness at most
`δ`.

Proof:
1. For each `u`, choose `σ_u : α₁` achieving the agrSet maximum (via
   `Finset.exists_max_image` over `α₁`).
2. Build the LC labeling `(L₁ := σ_u, L₂ := π ∘ Fintype.equivFin V_)`.
3. By `hδ`, `satFrac(L₁, L₂) ≤ δ`.
4. Show `satFrac(L₁, L₂) = avg_u agrSet(localView, accepting)` via the
   q-regularity of the window listing.

Step 4 unfolds `satFrac`, `agrSet` and `agrPair` and uses `h_edges_eq` and `h_wl_inj` for
the cardinality count; it parallels `toLabelCover_satFrac_eq_avg_agrPair` from the
(2 → 1) direction. -/
theorem toRobustPCPVerifier_robustSoundness
    [Fintype V_] [DecidableEq V_] [Fintype U] [DecidableEq U] [Nonempty U]
    [Fintype α₁] [DecidableEq α₁] [Nonempty α₁]
    [Fintype α₂] [DecidableEq α₂]
    (WL : WindowListing I q) (hq : 0 < q)
    (h_wl_inj : ∀ u : U, Function.Injective (WL.windowList u))
    (h_edges_eq : I.edges = (Finset.univ : Finset (U × Fin q)).image
        (fun p => (p.1, WL.windowList p.1 p.2)))
    -- Every left labeling must be valid for `I`. This holds trivially when
    -- `validLeftLabel = fun _ => True`; it is needed because the proof applies `hδ` to a
    -- left labeling chosen by maximising agreement.
    (h_valid_all : ∀ L₁ : U → α₁, I.validLeftLabel L₁)
    {δ : ℝ} (hδ : I.ValueAtMost δ) :
    (WL.toRobustPCPVerifier).RobustSoundness δ := by
  classical
  intro _x _hx π
  -- for each `u`, a label `σ_u : α₁` maximising `agrPair` over `α₁`
  have h_σ_u : ∀ u : U, ∃ σ : α₁,
      ∀ τ : α₁,
        agrPair ((WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u)
            (fun j : Fin q => I.proj (u, WL.windowList u j) τ) ≤
          agrPair ((WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u)
            (fun j : Fin q => I.proj (u, WL.windowList u j) σ) := by
    intro u
    obtain ⟨σ, _, h_max⟩ :=
      (Finset.univ : Finset α₁).exists_max_image
        (fun σ => agrPair ((WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u)
          (fun j : Fin q => I.proj (u, WL.windowList u j) σ))
        Finset.univ_nonempty
    exact ⟨σ, fun τ => h_max τ (Finset.mem_univ _)⟩
  let L₁ : U → α₁ := fun u => (h_σ_u u).choose
  let L₂ : V_ → α₂ := fun v => π (Fintype.equivFin V_ v)
  have h_max_at : ∀ u : U, ∀ τ : α₁,
      agrPair ((WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u)
          (fun j : Fin q => I.proj (u, WL.windowList u j) τ) ≤
        agrPair ((WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u)
          (fun j : Fin q => I.proj (u, WL.windowList u j) (L₁ u)) :=
    fun u => (h_σ_u u).choose_spec
  have h_image_inj : Function.Injective
      (fun p : U × Fin q => (p.1, WL.windowList p.1 p.2)) := by
    intros p₁ p₂ h
    obtain ⟨u₁, j₁⟩ := p₁
    obtain ⟨u₂, j₂⟩ := p₂
    simp at h
    obtain ⟨h_u, h_w⟩ := h
    subst h_u
    have h_j : j₁ = j₂ := h_wl_inj u₁ h_w
    subst h_j
    rfl
  have h_card_edges : (I.edges.card : ℝ) = (Fintype.card U) * q := by
    rw [h_edges_eq, Finset.card_image_of_injective _ h_image_inj,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  have h_satFrac_le : I.satFrac (L₁, L₂) ≤ δ := hδ (L₁, L₂) (h_valid_all L₁)
  -- `satFrac (L₁, L₂)` as an average of `agrPair`
  have h_edges_card_pos : 0 < I.edges.card := by
    rw [h_edges_eq]
    rw [Finset.card_image_of_injective _ h_image_inj]
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos Fintype.card_pos hq
  have h_card_edges_ne : (I.edges.card : ℝ) ≠ 0 := by
    exact_mod_cast h_edges_card_pos.ne'
  have h_satFrac_eq : I.satFrac (L₁, L₂) =
      (∑ p : U × Fin q,
        (if I.proj (p.1, WL.windowList p.1 p.2) (L₁ p.1) = L₂ (WL.windowList p.1 p.2)
         then (1 : ℝ) else 0)) / I.edges.card := by
    unfold LabelCover.satFrac
    rw [ite_eq_right h_edges_card_pos.ne']
    congr 1
    rw [Finset.card_filter]
    push_cast
    rw [h_edges_eq, Finset.sum_image (fun p₁ _ p₂ _ h => h_image_inj h)]
  have h_L₂_eq : ∀ u j, L₂ (WL.windowList u j) =
      (WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u j := by
    intros u j
    show π (Fintype.equivFin V_ (WL.windowList u j)) = π _
    rfl
  have h_sum_eq :
      (∑ p : U × Fin q,
        (if I.proj (p.1, WL.windowList p.1 p.2) (L₁ p.1) = L₂ (WL.windowList p.1 p.2)
         then (1 : ℝ) else 0)) =
      ∑ u : U, ∑ j : Fin q,
        (if I.proj (u, WL.windowList u j) (L₁ u) =
            (WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u j
         then (1 : ℝ) else 0) := by
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl ?_
    intros p _
    obtain ⟨u, j⟩ := p
    rw [h_L₂_eq u j]
  rw [h_sum_eq] at h_satFrac_eq
  -- the sum over `j` is `q · agrPair (localView u, view_{L₁ u})`
  have h_per_u : ∀ u : U,
      (∑ j : Fin q,
        (if I.proj (u, WL.windowList u j) (L₁ u) =
            (WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u j
         then (1 : ℝ) else 0)) =
      q * agrPair ((WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u)
        (fun j : Fin q => I.proj (u, WL.windowList u j) (L₁ u)) := by
    intro u
    unfold agrPair Probability.eventProb Probability.avg
    have h_card_q : (Fintype.card (Fin q) : ℝ) = q := by
      rw [Fintype.card_fin]
    rw [h_card_q]
    have h_eq_swap : ∀ j : Fin q,
        (if I.proj (u, WL.windowList u j) (L₁ u) =
            (WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u j
         then (1 : ℝ) else 0) =
        (if (WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u j =
            I.proj (u, WL.windowList u j) (L₁ u)
         then (1 : ℝ) else 0) := by
      intro j
      by_cases h : I.proj (u, WL.windowList u j) (L₁ u) =
          (WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u j
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
    rw [show (∑ j : Fin q, (if I.proj (u, WL.windowList u j) (L₁ u) =
                                (WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u j
                            then (1 : ℝ) else 0)) =
            (∑ j : Fin q, (if (WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u j =
                                I.proj (u, WL.windowList u j) (L₁ u)
                            then (1 : ℝ) else 0)) from
      Finset.sum_congr rfl fun j _ => h_eq_swap j]
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
  rw [show (∑ u : U, ∑ j : Fin q,
            (if I.proj (u, WL.windowList u j) (L₁ u) =
                (WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u j
             then (1 : ℝ) else 0)) =
        (∑ u : U, q * agrPair ((WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u)
            (fun j : Fin q => I.proj (u, WL.windowList u j) (L₁ u))) from
      Finset.sum_congr rfl (fun u _ => h_per_u u)] at h_satFrac_eq
  rw [← Finset.mul_sum] at h_satFrac_eq
  rw [h_card_edges] at h_satFrac_eq
  have h_satFrac_simp : I.satFrac (L₁, L₂) =
      (1 / (Fintype.card U : ℝ)) *
      (∑ u : U, agrPair ((WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u)
        (fun j : Fin q => I.proj (u, WL.windowList u j) (L₁ u))) := by
    rw [h_satFrac_eq]
    have h_U_pos : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
    have h_q_pos : (0 : ℝ) < q := by exact_mod_cast hq
    field_simp
  show Probability.avg (fun u : U =>
      agrSet ((WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u)
        ((Finset.univ : Finset (Fin q → α₂)).filter
          ((WL.toRobustPCPVerifier).predicate (⟨⟩ : Unit) u))) ≤ δ
  -- `agrSet` at `u` is attained at `view_{L₁ u}`
  have h_agrSet_le : ∀ u : U,
      agrSet ((WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u)
        ((Finset.univ : Finset (Fin q → α₂)).filter
          ((WL.toRobustPCPVerifier).predicate (⟨⟩ : Unit) u)) ≤
      agrPair ((WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u)
        (fun j : Fin q => I.proj (u, WL.windowList u j) (L₁ u)) := by
    intro u
    -- the accepting views are exactly the `view_σ`, `σ : α₁`, and `L₁ u` maximises
    -- `agrPair` among them
    unfold agrSet
    have h_ne : ((Finset.univ : Finset (Fin q → α₂)).filter
        ((WL.toRobustPCPVerifier).predicate (⟨⟩ : Unit) u)).Nonempty := by
      obtain ⟨σ₀⟩ := ‹Nonempty α₁›
      refine ⟨fun j => I.proj (u, WL.windowList u j) σ₀, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, σ₀, fun j => rfl⟩
    rw [dite_eq_left h_ne]
    apply Finset.max'_le
    intros y hy
    obtain ⟨w, hw_mem, hw_eq⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_filter] at hw_mem
    obtain ⟨_, τ, hτ⟩ := hw_mem
    have h_w_eq : w = fun j : Fin q => I.proj (u, WL.windowList u j) τ := by
      funext j; exact (hτ j).symm
    rw [← hw_eq, h_w_eq]
    exact h_max_at u τ
  -- `avg_u agrSet ≤ avg_u agrPair = satFrac ≤ δ`
  have h_avg_le_satFrac :
      Probability.avg (fun u : U =>
        agrSet ((WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u)
          ((Finset.univ : Finset (Fin q → α₂)).filter
            ((WL.toRobustPCPVerifier).predicate (⟨⟩ : Unit) u))) ≤
      I.satFrac (L₁, L₂) := by
    rw [h_satFrac_simp]
    unfold Probability.avg
    have h_U_pos : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
    rw [show ((1 : ℝ) / (Fintype.card U : ℝ)) *
            (∑ u : U, agrPair ((WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u)
              (fun j : Fin q => I.proj (u, WL.windowList u j) (L₁ u))) =
          (∑ u : U, agrPair ((WL.toRobustPCPVerifier).localView (⟨⟩ : Unit) π u)
              (fun j : Fin q => I.proj (u, WL.windowList u j) (L₁ u))) / (Fintype.card U : ℝ) from by
      ring]
    apply div_le_div_of_nonneg_right _ h_U_pos.le
    exact Finset.sum_le_sum (fun u _ => h_agrSet_le u)
  linarith

end WindowListing

end LabelCover

end

end
end PCP.DinurHarsha
