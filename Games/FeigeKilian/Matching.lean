import Mathlib.Combinatorics.Hall.Basic
import Games.General.Edge

/-!
# Feige--Kilian: the matching strategy

This file formalizes the matching argument in the proof of Theorem 1 of Feige--Kilian,
*Impossibility results for recycling random bits in two-prover proof systems*: Lemmas 7 and 8,
Corollary 9, and the counting of matching rounds in Theorem 1, together with a finite form of
Lemma 10. The basic step is that a matching of question pairs has disjoint prover views, so
locally satisfiable edge constraints can be assembled into one deterministic strategy
(`EdgeGame.exists_strategy_wins_matching`).

## Main results

* `EdgeGame.exists_matching_cover_of_bounded_support`: a bipartite multigraph of maximum degree
  at most `d` is the union of `d` matchings.
* `EdgeGame.feigeKilian_lemma8_strategy_mass_bound`: Lemma 8.
* `EdgeGame.exists_good_partition_of_mass`: Lemma 7 in finite weighted form.
* `EdgeGame.feigeKilian_corollary9_finite_seed_failure_bound`: Corollary 9.
* `EdgeGame.feigeKilian_exists_stateIndexed_unit_terminal_bound_of_real_seed_budget`: the terminal
  mass bound of Theorem 1 under the paper's seed budget `|R| ≤ N^c`.
* `EdgeGame.exists_partition_of_mass_or_small_boundary`: a finite form of Lemma 10.
-/

namespace Games.FeigeKilian

open scoped BigOperators

noncomputable section

section
open Games.EdgeGame Probability

open Classical

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The selected edge set is a matching in the visible bipartite question graph. -/
def _root_.Games.EdgeGame.IsEdgeMatching (G : EdgeGame X Y A B E) (M : Finset E) : Prop :=
  ∀ ⦃e⦄, e ∈ M → ∀ ⦃e'⦄, e' ∈ M → e ≠ e' →
    G.left e ≠ G.left e' ∧ G.right e ≠ G.right e'

/-- Every sampled edge admits at least one accepting pair of answers. -/
def _root_.Games.EdgeGame.EdgeLocallySatisfiable (G : EdgeGame X Y A B E) : Prop :=
  ∀ e, ∃ a : A, ∃ b : B, G.accept e a b

/--
**Feige--Kilian matching strategy step.**  If the selected edges form a matching and each edge
has a locally accepting pair of answers, the provers can agree on one global strategy that wins
all selected edges.  The proof uses no communication or shared randomness: disjointness of the
visible endpoints is exactly what makes the independently chosen local answers compatible.
-/
theorem _root_.Games.EdgeGame.exists_strategy_wins_matching
    (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B]
    (M : Finset E) (hmatch : G.IsEdgeMatching M)
    (hlocal : ∀ e ∈ M, ∃ a : A, ∃ b : B, G.accept e a b) :
    ∃ σ : Strategy X Y A B, ∀ e ∈ M,
      G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)) := by
  classical
  have hlocal' : ∀ e ∈ M, ∃ p : A × B, G.accept e p.1 p.2 := by
    intro e he
    obtain ⟨a, b, hab⟩ := hlocal e he
    exact ⟨(a, b), hab⟩
  let edgeAnswer : E → A × B := fun e =>
    if h : ∃ p : A × B, G.accept e p.1 p.2 then
      Classical.choose h
    else
      (Classical.choice (inferInstance : Nonempty A),
        Classical.choice (inferInstance : Nonempty B))
  let leftLabel : X → A := fun x =>
    if h : ∃ e, e ∈ M ∧ G.left e = x then
      (edgeAnswer (Classical.choose h)).1
    else
      Classical.choice (inferInstance : Nonempty A)
  let rightLabel : Y → B := fun y =>
    if h : ∃ e, e ∈ M ∧ G.right e = y then
      (edgeAnswer (Classical.choose h)).2
    else
      Classical.choice (inferInstance : Nonempty B)
  refine ⟨(leftLabel, rightLabel), ?_⟩
  intro e he
  have hleft : leftLabel (G.left e) = (edgeAnswer e).1 := by
    simp only [leftLabel]
    split
    · rename_i h
      have he' : Classical.choose h ∈ M := (Classical.choose_spec h).1
      have hxe' : G.left (Classical.choose h) = G.left e := by
        exact (Classical.choose_spec h).2
      by_cases heq : Classical.choose h = e
      · rw [heq]
      · exact False.elim ((hmatch he' he heq).1 hxe')
    · rename_i h
      exact False.elim (h ⟨e, he, rfl⟩)
  have hright : rightLabel (G.right e) = (edgeAnswer e).2 := by
    simp only [rightLabel]
    split
    · rename_i h
      have he' : Classical.choose h ∈ M := (Classical.choose_spec h).1
      have hye' : G.right (Classical.choose h) = G.right e := by
        exact (Classical.choose_spec h).2
      by_cases heq : Classical.choose h = e
      · rw [heq]
      · exact False.elim ((hmatch he' he heq).2 hye')
    · rename_i h
      exact False.elim (h ⟨e, he, rfl⟩)
  change G.accept e (leftLabel (G.left e)) (rightLabel (G.right e))
  rw [hleft, hright]
  have heacc : G.accept e (edgeAnswer e).1 (edgeAnswer e).2 := by
    have hex : ∃ p : A × B, G.accept e p.1 p.2 := hlocal' e he
    simp only [edgeAnswer]
    split
    · rename_i h
      exact Classical.choose_spec h
    · rename_i h
      exact False.elim (h hex)
  exact heacc

/-! ## The regular-support matching step -/

/-- The number of selected support edges incident with a left question. -/
def _root_.Games.EdgeGame.leftDegreeOn (G : EdgeGame X Y A B E) (S : Finset E) (x : X) : ℕ :=
  (S.filter (fun e => G.left e = x)).card

/-- The number of selected support edges incident with a right question. -/
def _root_.Games.EdgeGame.rightDegreeOn (G : EdgeGame X Y A B E) (S : Finset E) (y : Y) : ℕ :=
  (S.filter (fun e => G.right e = y)).card

/-- The right questions touched by selected support edges out of a left set. -/
def _root_.Games.EdgeGame.neighborsOn (G : EdgeGame X Y A B E) (S : Finset E) (U : Finset X) : Finset Y :=
  (S.filter (fun e => G.left e ∈ U)).image G.right

/-- The selected support edges sharing a left endpoint with an edge in `A₀`. -/
def _root_.Games.EdgeGame.leftClawEdges (G : EdgeGame X Y A B E) (S A₀ : Finset E) : Finset E :=
  A₀.biUnion (fun e => S.filter (fun e' => G.left e' = G.left e))

/-- The selected support edges sharing a right endpoint with an edge in `A₀`. -/
def _root_.Games.EdgeGame.rightClawEdges (G : EdgeGame X Y A B E) (S A₀ : Finset E) : Finset E :=
  A₀.biUnion (fun e => S.filter (fun e' => G.right e' = G.right e))

/-- The border of `A₀`: support edges outside `A₀` that form a left or right claw with it. -/
def _root_.Games.EdgeGame.edgeBoundary (G : EdgeGame X Y A B E) (S A₀ : Finset E) : Finset E :=
  (S \ A₀).filter (fun e =>
    (∃ e' ∈ A₀, G.left e = G.left e') ∨
      (∃ e' ∈ A₀, G.right e = G.right e'))

theorem _root_.Games.EdgeGame.edgeBoundary_subset_claw_union
    (G : EdgeGame X Y A B E) (S A₀ : Finset E) :
    edgeBoundary G S A₀ ⊆ leftClawEdges G S A₀ ∪ rightClawEdges G S A₀ := by
  intro e he
  have he' := Finset.mem_filter.mp he
  rcases he'.2 with hleft | hright
  · obtain ⟨e₀, he₀, heeq⟩ := hleft
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_biUnion.mpr
    refine ⟨e₀, he₀,
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he'.1).1, ?_⟩⟩
    exact heeq
  · obtain ⟨e₀, he₀, heeq⟩ := hright
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_biUnion.mpr
    refine ⟨e₀, he₀,
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he'.1).1, ?_⟩⟩
    exact heeq

theorem _root_.Games.EdgeGame.edgeBoundary_card_le
    (G : EdgeGame X Y A B E) (S A₀ : Finset E) {d : ℕ}
    (hleft : ∀ x, G.leftDegreeOn S x ≤ d)
    (hright : ∀ y, G.rightDegreeOn S y ≤ d) :
    (edgeBoundary G S A₀).card ≤ A₀.card * d + A₀.card * d := by
  have hleftFiber : ∀ e ∈ A₀,
      (S.filter (fun e' => G.left e' = G.left e)).card ≤ d := by
    intro e he
    exact hleft (G.left e)
  have hrightFiber : ∀ e ∈ A₀,
      (S.filter (fun e' => G.right e' = G.right e)).card ≤ d := by
    intro e he
    exact hright (G.right e)
  have hleftCard : (leftClawEdges G S A₀).card ≤ A₀.card * d := by
    unfold leftClawEdges
    exact Finset.card_biUnion_le_card_mul A₀
      (fun e => S.filter (fun e' => G.left e' = G.left e)) d hleftFiber
  have hrightCard : (rightClawEdges G S A₀).card ≤ A₀.card * d := by
    unfold rightClawEdges
    exact Finset.card_biUnion_le_card_mul A₀
      (fun e => S.filter (fun e' => G.right e' = G.right e)) d hrightFiber
  exact (Finset.card_le_card (edgeBoundary_subset_claw_union G S A₀)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hleftCard hrightCard))

theorem _root_.Games.EdgeGame.edge_union_boundary_card_le
    (G : EdgeGame X Y A B E) (S A₀ : Finset E) {d : ℕ}
    (hleft : ∀ x, G.leftDegreeOn S x ≤ d)
    (hright : ∀ y, G.rightDegreeOn S y ≤ d) (hA₀ : A₀ ⊆ S) :
    (A₀ ∪ edgeBoundary G S A₀).card ≤ A₀.card * d + A₀.card * d := by
  have hleftFiber : ∀ e ∈ A₀,
      (S.filter (fun e' => G.left e' = G.left e)).card ≤ d := by
    intro e he
    exact hleft (G.left e)
  have hrightFiber : ∀ e ∈ A₀,
      (S.filter (fun e' => G.right e' = G.right e)).card ≤ d := by
    intro e he
    exact hright (G.right e)
  have hleftCard : (leftClawEdges G S A₀).card ≤ A₀.card * d := by
    unfold leftClawEdges
    exact Finset.card_biUnion_le_card_mul A₀
      (fun e => S.filter (fun e' => G.left e' = G.left e)) d hleftFiber
  have hrightCard : (rightClawEdges G S A₀).card ≤ A₀.card * d := by
    unfold rightClawEdges
    exact Finset.card_biUnion_le_card_mul A₀
      (fun e => S.filter (fun e' => G.right e' = G.right e)) d hrightFiber
  have hsub : A₀ ∪ edgeBoundary G S A₀ ⊆
      leftClawEdges G S A₀ ∪ rightClawEdges G S A₀ := by
    intro e he
    rcases Finset.mem_union.mp he with heA | heB
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_biUnion.mpr
      exact ⟨e, heA, Finset.mem_filter.mpr ⟨hA₀ heA, rfl⟩⟩
    · exact edgeBoundary_subset_claw_union G S A₀ heB
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hleftCard hrightCard))

/--
The Hall inequality for a finite `d`-regular bipartite multigraph.  The explicit edge carrier is
retained in both incidence types, so the argument counts parallel edges with their multiplicity.
-/
theorem _root_.Games.EdgeGame.regular_support_hall
    (G : EdgeGame X Y A B E) (S : Finset E) {d : ℕ} (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn S x = d)
    (hright : ∀ y, G.rightDegreeOn S y = d)
    (U : Finset X) :
    U.card ≤ (G.neighborsOn S U).card := by
  classical
  let Dom := Σ x : U, {e : E // e ∈ S ∧ G.left e = x.1}
  let Cod := Σ y : G.neighborsOn S U, {e : E // e ∈ S ∧ G.right e = y.1}
  let f : Dom → Cod := fun z =>
    ⟨⟨G.right z.2.1, by
      apply Finset.mem_image.mpr
      exact ⟨z.2.1,
        Finset.mem_filter.mpr ⟨z.2.2.1, by simp [z.2.2.2, z.1.2]⟩,
        rfl⟩⟩,
      ⟨z.2.1, z.2.2.1, rfl⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    have he : a.2.1 = b.2.1 := congrArg (fun z => z.2.1) hab
    have hx : a.1.1 = b.1.1 := by
      calc
        a.1.1 = G.left a.2.1 := a.2.2.2.symm
        _ = G.left b.2.1 := by rw [he]
        _ = b.1.1 := b.2.2.2
    have hxa : a.1 = b.1 := Subtype.ext hx
    cases a with
    | mk a₁ a₂ =>
      cases b with
      | mk b₁ b₂ =>
        have hxa' : a₁ = b₁ := by simpa using hxa
        subst b₁
        have he' : a₂.1 = b₂.1 := by simpa using he
        have hsub : a₂ = b₂ := Subtype.ext he'
        cases hsub
        rfl
  have hcard := Fintype.card_le_of_injective f hf
  have hcard_left (x : X) :
      Fintype.card {e : E // e ∈ S ∧ G.left e = x} = G.leftDegreeOn S x := by
    unfold leftDegreeOn
    apply Fintype.card_of_subtype
    intro e
    simp
  have hcard_right (y : Y) :
      Fintype.card {e : E // e ∈ S ∧ G.right e = y} = G.rightDegreeOn S y := by
    unfold rightDegreeOn
    apply Fintype.card_of_subtype
    intro e
    simp
  have hcard_dom : Fintype.card Dom = U.card * d := by
    simp only [Dom, Fintype.card_sigma]
    calc
      (∑ x : U, Fintype.card {e : E // e ∈ S ∧ G.left e = ↑x}) =
          ∑ x : U, G.leftDegreeOn S x := by
            apply Finset.sum_congr rfl
            intro x _
            exact hcard_left x
      _ = U.card * d := by simp [hleft]
  have hcard_cod : Fintype.card Cod = (G.neighborsOn S U).card * d := by
    simp only [Cod, Fintype.card_sigma]
    calc
      (∑ y : G.neighborsOn S U,
          Fintype.card {e : E // e ∈ S ∧ G.right e = ↑y}) =
          ∑ y : G.neighborsOn S U, G.rightDegreeOn S y := by
            apply Finset.sum_congr rfl
            intro y _
            exact hcard_right y
      _ = (G.neighborsOn S U).card * d := by simp [hright]
  rw [hcard_dom, hcard_cod] at hcard
  exact Nat.le_of_mul_le_mul_right hcard hd

/--
One matching layer in the degree-`d` edge-colouring argument.  This is the finite multigraph form
of the Feige--Kilian step: every left and right question is covered once, while distinct parallel
edges remain distinct elements of the selected carrier.
-/
theorem _root_.Games.EdgeGame.exists_perfect_matching_of_regular_support
    (G : EdgeGame X Y A B E) (S : Finset E) {d : ℕ} (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn S x = d)
    (hright : ∀ y, G.rightDegreeOn S y = d) :
    ∃ M : Finset E, M ⊆ S ∧ G.IsEdgeMatching M ∧
      (∀ x, ∃ e ∈ M, G.left e = x) ∧
      (∀ y, ∃ e ∈ M, G.right e = y) := by
  classical
  let t : X → Finset Y := fun x =>
    (S.filter (fun e => G.left e = x)).image G.right
  have hHall : ∀ U : Finset X, U.card ≤ (U.biUnion t).card := by
    intro U
    have hbiUnion : U.biUnion t = G.neighborsOn S U := by
      ext y
      simp [t, neighborsOn, and_assoc, and_left_comm]
    rw [hbiUnion]
    exact regular_support_hall G S hd hleft hright U
  obtain ⟨f, hf, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  have hcard_left : S.card = Fintype.card X * d := by
    calc
      S.card = ∑ x : X, (S.filter (fun e => G.left e = x)).card := by
        calc
          S.card = (∑ e ∈ S, 1) := by simp
          _ = (∑ x : X, (∑ e ∈ S.filter (fun e => G.left e = x), 1)) :=
            (Finset.sum_fiberwise S G.left (fun _ : E => 1)).symm
          _ = ∑ x : X, (S.filter (fun e => G.left e = x)).card := by simp
      _ = ∑ x : X, G.leftDegreeOn S x := by rfl
      _ = Fintype.card X * d := by simp [hleft]
  have hcard_right : S.card = Fintype.card Y * d := by
    calc
      S.card = ∑ y : Y, (S.filter (fun e => G.right e = y)).card := by
        calc
          S.card = (∑ e ∈ S, 1) := by simp
          _ = (∑ y : Y, (∑ e ∈ S.filter (fun e => G.right e = y), 1)) :=
            (Finset.sum_fiberwise S G.right (fun _ : E => 1)).symm
          _ = ∑ y : Y, (S.filter (fun e => G.right e = y)).card := by simp
      _ = ∑ y : Y, G.rightDegreeOn S y := by rfl
      _ = Fintype.card Y * d := by simp [hright]
  have hcard_xy : Fintype.card X = Fintype.card Y := by
    apply Nat.eq_of_mul_eq_mul_right hd
    rw [← hcard_left, ← hcard_right]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard_xy⟩
  have hmem' : ∀ x, f x ∈ (S.filter (fun e => G.left e = x)).image G.right := by
    simpa [t] using hmem
  let eOf : X → E := fun x =>
    Classical.choose (Finset.mem_image.mp (hmem' x))
  have heOf : ∀ x, eOf x ∈ S ∧ G.left (eOf x) = x ∧ G.right (eOf x) = f x := by
    intro x
    have hs := Classical.choose_spec (Finset.mem_image.mp (hmem' x))
    exact ⟨(Finset.mem_filter.mp hs.1).1, (Finset.mem_filter.mp hs.1).2, hs.2⟩
  let M : Finset E := Finset.univ.image eOf
  have hmatch : G.IsEdgeMatching M := by
    intro e he e' he' hne
    obtain ⟨x, _hx, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨x', _hx', rfl⟩ := Finset.mem_image.mp he'
    have hxx : x ≠ x' := by
      intro hxx
      apply hne
      rw [hxx]
    constructor
    · simpa [heOf x, heOf x'] using hxx
    · intro hright_eq
      apply hxx
      apply hf
      calc
        f x = G.right (eOf x) := (heOf x).2.2.symm
        _ = G.right (eOf x') := hright_eq
        _ = f x' := (heOf x').2.2
  have hsubset : M ⊆ S := by
    intro e he
    obtain ⟨x, _hx, rfl⟩ := Finset.mem_image.mp he
    exact (heOf x).1
  refine ⟨M, hsubset, hmatch, ?_, ?_⟩
  · intro x
    exact ⟨eOf x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, (heOf x).2.1⟩
  · intro y
    obtain ⟨x, rfl⟩ := hf_bij.2 y
    exact ⟨eOf x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, (heOf x).2.2⟩

/--
The finite edge-colouring consequence used by Feige--Kilian.  A regular support is recursively
split into matching layers; the explicit carrier makes the statement valid for bipartite
multigraphs, including parallel edges.
-/
theorem _root_.Games.EdgeGame.exists_matching_cover_of_regular_support
    (G : EdgeGame X Y A B E) (S : Finset E) {d : ℕ}
    (hleft : ∀ x, G.leftDegreeOn S x = d)
    (hright : ∀ y, G.rightDegreeOn S y = d) :
    ∃ M : Fin d → Finset E,
      (∀ j, M j ⊆ S) ∧
      (∀ j, G.IsEdgeMatching (M j)) ∧
      (∀ e ∈ S, ∃ j, e ∈ M j) := by
  induction d generalizing S with
  | zero =>
      have hSempty : S = ∅ := by
        apply Finset.card_eq_zero.mp
        by_contra hcard
        have hpos : 0 < S.card := Nat.pos_of_ne_zero hcard
        obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
        have hfilter_pos : 0 < G.leftDegreeOn S (G.left e) := by
          unfold leftDegreeOn
          exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
        rw [hleft (G.left e)] at hfilter_pos
        omega
      refine ⟨fun j => Finset.empty, ?_, ?_, ?_⟩
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
      · rw [hSempty]
        simp
  | succ d ih =>
      obtain ⟨M₀, hM₀sub, hM₀match, hM₀left, hM₀right⟩ :=
        exists_perfect_matching_of_regular_support G S (Nat.succ_pos d) hleft hright
      let S' : Finset E := S \ M₀
      have hleft' : ∀ x, G.leftDegreeOn S' x = d := by
        intro x
        have hMcard : (M₀.filter (fun e => G.left e = x)).card = 1 := by
          have hpos : 0 < (M₀.filter (fun e => G.left e = x)).card := by
            apply Finset.card_pos.mpr
            obtain ⟨e, he, hxe⟩ := hM₀left x
            exact ⟨e, Finset.mem_filter.mpr ⟨he, hxe⟩⟩
          have hle : (M₀.filter (fun e => G.left e = x)).card ≤ 1 := by
            apply Finset.card_le_one.mpr
            intro e he e' he'
            have hxe : G.left e = x := (Finset.mem_filter.mp he).2
            have hxe' : G.left e' = x := (Finset.mem_filter.mp he').2
            by_contra hne
            exact False.elim ((hM₀match (Finset.mem_filter.mp he).1
              (Finset.mem_filter.mp he').1 hne).1 (hxe.trans hxe'.symm))
          omega
        have hsubset :
            M₀.filter (fun e => G.left e = x) ⊆ S.filter (fun e => G.left e = x) := by
          intro e he
          exact Finset.mem_filter.mpr ⟨hM₀sub (Finset.mem_filter.mp he).1,
            (Finset.mem_filter.mp he).2⟩
        have hfilter :
            S'.filter (fun e => G.left e = x) =
              (S.filter (fun e => G.left e = x)) \ (M₀.filter (fun e => G.left e = x)) := by
          ext e
          simp only [S', Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨heS, heM⟩, hleftx⟩
            refine ⟨⟨heS, hleftx⟩, ?_⟩
            intro heMfilter
            exact heM heMfilter.1
          · rintro ⟨⟨heS, hleftx⟩, heMfilter⟩
            refine ⟨⟨heS, ?_⟩, hleftx⟩
            intro heM
            apply heMfilter
            exact ⟨heM, hleftx⟩
        change (S'.filter (fun e => G.left e = x)).card = d
        rw [hfilter, Finset.card_sdiff_of_subset hsubset]
        simp only [hMcard]
        have hleftx := hleft x
        unfold leftDegreeOn at hleftx
        rw [hleftx]
        omega
      have hright' : ∀ y, G.rightDegreeOn S' y = d := by
        intro y
        have hMcard : (M₀.filter (fun e => G.right e = y)).card = 1 := by
          have hpos : 0 < (M₀.filter (fun e => G.right e = y)).card := by
            apply Finset.card_pos.mpr
            obtain ⟨e, he, hye⟩ := hM₀right y
            exact ⟨e, Finset.mem_filter.mpr ⟨he, hye⟩⟩
          have hle : (M₀.filter (fun e => G.right e = y)).card ≤ 1 := by
            apply Finset.card_le_one.mpr
            intro e he e' he'
            have hye : G.right e = y := (Finset.mem_filter.mp he).2
            have hye' : G.right e' = y := (Finset.mem_filter.mp he').2
            by_contra hne
            exact False.elim ((hM₀match (Finset.mem_filter.mp he).1
              (Finset.mem_filter.mp he').1 hne).2 (hye.trans hye'.symm))
          omega
        have hsubset :
            M₀.filter (fun e => G.right e = y) ⊆ S.filter (fun e => G.right e = y) := by
          intro e he
          exact Finset.mem_filter.mpr ⟨hM₀sub (Finset.mem_filter.mp he).1,
            (Finset.mem_filter.mp he).2⟩
        have hfilter :
            S'.filter (fun e => G.right e = y) =
              (S.filter (fun e => G.right e = y)) \ (M₀.filter (fun e => G.right e = y)) := by
          ext e
          simp only [S', Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨heS, heM⟩, hrighty⟩
            refine ⟨⟨heS, hrighty⟩, ?_⟩
            intro heMfilter
            exact heM heMfilter.1
          · rintro ⟨⟨heS, hrighty⟩, heMfilter⟩
            refine ⟨⟨heS, ?_⟩, hrighty⟩
            intro heM
            apply heMfilter
            exact ⟨heM, hrighty⟩
        change (S'.filter (fun e => G.right e = y)).card = d
        rw [hfilter, Finset.card_sdiff_of_subset hsubset]
        simp only [hMcard]
        have hrighty := hright y
        unfold rightDegreeOn at hrighty
        rw [hrighty]
        omega
      obtain ⟨Mrest, hrestsub, hrestmatch, hrestcover⟩ := ih S' hleft' hright'
      let M : Fin (Nat.succ d) → Finset E := Fin.cases M₀ (fun j => Mrest j)
      refine ⟨M, ?_, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · exact hM₀sub
        · intro e he
          exact (Finset.mem_sdiff.mp (hrestsub j he)).1
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · exact hM₀match
        · exact hrestmatch j
      · intro e he
        by_cases heM₀ : e ∈ M₀
        · exact ⟨0, by simpa [M] using heM₀⟩
        · have heS' : e ∈ S' := Finset.mem_sdiff.mpr ⟨he, heM₀⟩
          obtain ⟨j, hj⟩ := hrestcover e heS'
          exact ⟨Fin.succ j, by simpa [M] using hj⟩

/-- Every nonempty support of maximum left and right degree at most `d` is covered by `d`
matchings. The proof completes the support to a `d`-regular one by adding dummy vertices and
dummy edge incidences. The completion is made on endpoint slots rather than on question pairs, so
the argument remains valid when distinct edges have the same endpoints. -/
theorem _root_.Games.EdgeGame.exists_matching_cover_of_bounded_support_nonempty
    (G : EdgeGame X Y A B E) (S : Finset E) {d : ℕ}
    (hleft : ∀ x, G.leftDegreeOn S x ≤ d)
    (hright : ∀ y, G.rightDegreeOn S y ≤ d) (hS : S.Nonempty) :
    ∃ M : Fin d → Finset E,
      (∀ j, M j ⊆ S) ∧
      (∀ j, G.IsEdgeMatching (M j)) ∧
      (∀ e ∈ S, ∃ j, e ∈ M j) := by
  classical
  have hd : 0 < d := by
    rcases hS with ⟨e, heS⟩
    have hdegree : 0 < G.leftDegreeOn S (G.left e) := by
      unfold leftDegreeOn
      apply Finset.card_pos.mpr
      exact ⟨e, Finset.mem_filter.mpr ⟨heS, rfl⟩⟩
    exact Nat.lt_of_lt_of_le hdegree (hleft (G.left e))
  let X' := X ⊕ Y
  let Y' := Y ⊕ X
  let fiberL (x : X) := {e : E // e ∈ S ∧ G.left e = x}
  let fiberR (y : Y) := {e : E // e ∈ S ∧ G.right e = y}
  have hcardFiberL (x : X) : Fintype.card (fiberL x) ≤ d := by
    have hcard : Fintype.card (fiberL x) = G.leftDegreeOn S x := by
      unfold fiberL leftDegreeOn
      apply Fintype.card_of_subtype
      intro e
      simp
    rw [hcard]
    exact hleft x
  have hcardFiberR (y : Y) : Fintype.card (fiberR y) ≤ d := by
    have hcard : Fintype.card (fiberR y) = G.rightDegreeOn S y := by
      unfold fiberR rightDegreeOn
      apply Fintype.card_of_subtype
      intro e
      simp
    rw [hcard]
    exact hright y
  let localSlotL : ∀ x, fiberL x → Fin d := fun x e =>
    Fin.castLE (hcardFiberL x) ((Fintype.equivFin (fiberL x)) e)
  let localSlotR : ∀ y, fiberR y → Fin d := fun y e =>
    Fin.castLE (hcardFiberR y) ((Fintype.equivFin (fiberR y)) e)
  have localSlotL_inj (x : X) : Function.Injective (localSlotL x) := by
    intro e e' h
    apply (Fintype.equivFin (fiberL x)).injective
    exact Fin.castLE_injective (hcardFiberL x) h
  have localSlotR_inj (y : Y) : Function.Injective (localSlotR y) := by
    intro e e' h
    apply (Fintype.equivFin (fiberR y)).injective
    exact Fin.castLE_injective (hcardFiberR y) h
  have localSlotL_transport {x x' : X} (hx : x = x') (e : fiberL x') :
      localSlotL x' e = localSlotL x (hx.symm ▸ e) := by
    subst x'
    rfl
  have localSlotR_transport {y y' : Y} (hy : y = y') (e : fiberR y') :
      localSlotR y' e = localSlotR y (hy.symm ▸ e) := by
    subst y'
    rfl
  have fiberL_transport_val {x x' : X} (hx : x = x') (e : fiberL x') :
      (hx.symm ▸ e).val = e.val := by
    subst x'
    rfl
  have fiberR_transport_val {y y' : Y} (hy : y = y') (e : fiberR y') :
      (hy.symm ▸ e).val = e.val := by
    subst y'
    rfl
  let SE := {e : E // e ∈ S}
  let leftSlot : SE → (Σ x : X', Fin d) := fun e =>
    ⟨Sum.inl (G.left e.1), localSlotL (G.left e.1) ⟨e.1, e.2, rfl⟩⟩
  let rightSlot : SE → (Σ y : Y', Fin d) := fun e =>
    ⟨Sum.inl (G.right e.1), localSlotR (G.right e.1) ⟨e.1, e.2, rfl⟩⟩
  have leftSlot_inj : Function.Injective leftSlot := by
    intro e e' h
    have hx : G.left e.1 = G.left e'.1 := by
      have h' := congrArg Sigma.fst h
      have h'' : (Sum.inl (G.left e.1) : X') = Sum.inl (G.left e'.1) := by
        simpa [leftSlot, X'] using h'
      exact Sum.inl.inj h''
    have hslot :
        localSlotL (G.left e.1) ⟨e.1, e.2, rfl⟩ =
          localSlotL (G.left e.1)
            (hx.symm ▸ (⟨e'.1, e'.2, rfl⟩ : fiberL (G.left e'.1))) := by
      have h' := congrArg Sigma.snd h
      change
        localSlotL (G.left e.1) ⟨e.1, e.2, rfl⟩ =
          localSlotL (G.left e'.1) ⟨e'.1, e'.2, rfl⟩ at h'
      exact h'.trans (localSlotL_transport hx
        (⟨e'.1, e'.2, rfl⟩ : fiberL (G.left e'.1)))
    have hfiber :
        (⟨e.1, e.2, rfl⟩ : fiberL (G.left e.1)) =
          hx.symm ▸ (⟨e'.1, e'.2, rfl⟩ : fiberL (G.left e'.1)) :=
      localSlotL_inj _ hslot
    have hval : e.val = e'.val := by
      calc
        e.val = (⟨e.1, e.2, rfl⟩ : fiberL (G.left e.1)).val := rfl
        _ = (hx.symm ▸ (⟨e'.1, e'.2, rfl⟩ : fiberL (G.left e'.1))).val :=
          congrArg (fun z : fiberL (G.left e.1) => z.val) hfiber
        _ = e'.val := fiberL_transport_val hx ⟨e'.1, e'.2, rfl⟩
    exact Subtype.ext hval
  have rightSlot_inj : Function.Injective rightSlot := by
    intro e e' h
    have hy : G.right e.1 = G.right e'.1 := by
      have h' := congrArg Sigma.fst h
      have h'' : (Sum.inl (G.right e.1) : Y') = Sum.inl (G.right e'.1) := by
        simpa [rightSlot, Y'] using h'
      exact Sum.inl.inj h''
    have hslot :
        localSlotR (G.right e.1) ⟨e.1, e.2, rfl⟩ =
          localSlotR (G.right e.1)
            (hy.symm ▸ (⟨e'.1, e'.2, rfl⟩ : fiberR (G.right e'.1))) := by
      have h' := congrArg Sigma.snd h
      change
        localSlotR (G.right e.1) ⟨e.1, e.2, rfl⟩ =
          localSlotR (G.right e'.1) ⟨e'.1, e'.2, rfl⟩ at h'
      exact h'.trans (localSlotR_transport hy
        (⟨e'.1, e'.2, rfl⟩ : fiberR (G.right e'.1)))
    have hfiber :
        (⟨e.1, e.2, rfl⟩ : fiberR (G.right e.1)) =
          hy.symm ▸ (⟨e'.1, e'.2, rfl⟩ : fiberR (G.right e'.1)) :=
      localSlotR_inj _ hslot
    have hval : e.val = e'.val := by
      calc
        e.val = (⟨e.1, e.2, rfl⟩ : fiberR (G.right e.1)).val := rfl
        _ = (hy.symm ▸ (⟨e'.1, e'.2, rfl⟩ : fiberR (G.right e'.1))).val :=
          congrArg (fun z : fiberR (G.right e.1) => z.val) hfiber
        _ = e'.val := fiberR_transport_val hy ⟨e'.1, e'.2, rfl⟩
    exact Subtype.ext hval
  let L := Σ x : X', Fin d
  let R := Σ y : Y', Fin d
  let usedL : Finset L := (Finset.univ : Finset SE).image leftSlot
  let usedR : Finset R := (Finset.univ : Finset SE).image rightSlot
  let freeL : Finset L := Finset.univ \ usedL
  let freeR : Finset R := Finset.univ \ usedR
  have hSEcard : Fintype.card SE = S.card := by
    change Fintype.card {e : E // e ∈ S} = S.card
    exact Fintype.card_coe S
  have husedL : usedL.card = S.card := by
    simp [usedL, Finset.card_image_of_injective _ leftSlot_inj, hSEcard]
  have husedR : usedR.card = S.card := by
    simp [usedR, Finset.card_image_of_injective _ rightSlot_inj, hSEcard]
  have hfreeL : freeL.card = Fintype.card L - S.card := by
    change (Finset.univ \ usedL).card = Fintype.card L - S.card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), husedL]
    simp
  have hfreeR : freeR.card = Fintype.card R - S.card := by
    change (Finset.univ \ usedR).card = Fintype.card R - S.card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), husedR]
    simp
  have hcardLR : Fintype.card L = Fintype.card R := by
    simp [L, R, X', Y', Fintype.card_sigma, Fintype.card_sum, add_comm]
  have hcardFree : Fintype.card freeL = Fintype.card freeR := by
    rw [Fintype.card_coe, Fintype.card_coe, hfreeL, hfreeR, hcardLR]
  have hdisjointL : Disjoint usedL freeL := by
    exact Finset.disjoint_sdiff
  have hdisjointR : Disjoint usedR freeR := by
    exact Finset.disjoint_sdiff
  have hunionL : usedL ∪ freeL = Finset.univ := by
    ext z
    simp [freeL]
  have hunionR : usedR ∪ freeR = Finset.univ := by
    ext z
    simp [freeR]
  let unionToL : (↥(usedL ∪ freeL)) ≃ L :=
    Equiv.ofBijective (fun z : ↥(usedL ∪ freeL) => z.1) (by
      constructor
      · intro a b h
        exact Subtype.ext h
      · intro z
        have hz : z ∈ usedL ∪ freeL := by
          rw [hunionL]
          simp
        exact ⟨⟨z, hz⟩, rfl⟩)
  let unionToR : (↥(usedR ∪ freeR)) ≃ R :=
    Equiv.ofBijective (fun z : ↥(usedR ∪ freeR) => z.1) (by
      constructor
      · intro a b h
        exact Subtype.ext h
      · intro z
        have hz : z ∈ usedR ∪ freeR := by
          rw [hunionR]
          simp
        exact ⟨⟨z, hz⟩, rfl⟩)
  let usedLEquiv : SE ≃ usedL :=
    Equiv.ofBijective
      (fun e => ⟨leftSlot e, Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩)
      (by
        constructor
        · intro e e' h
          apply leftSlot_inj
          exact congrArg Subtype.val h
        · intro z
          obtain ⟨e, _he, hze⟩ := Finset.mem_image.mp z.2
          exact ⟨e, Subtype.ext hze⟩)
  let usedREquiv : SE ≃ usedR :=
    Equiv.ofBijective
      (fun e => ⟨rightSlot e, Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩)
      (by
        constructor
        · intro e e' h
          apply rightSlot_inj
          exact congrArg Subtype.val h
        · intro z
          obtain ⟨e, _he, hze⟩ := Finset.mem_image.mp z.2
          exact ⟨e, Subtype.ext hze⟩)
  let freeEquiv : freeL ≃ freeR := Fintype.equivOfCardEq hcardFree
  let compCarrier := SE ⊕ freeL
  have hSE : Nonempty SE := by
    obtain ⟨e, he⟩ := hS
    exact ⟨⟨e, he⟩⟩
  let compToL : compCarrier ≃ L :=
    (Equiv.sumCongr usedLEquiv (Equiv.refl freeL)).trans
      ((Equiv.Finset.union usedL freeL hdisjointL).trans unionToL)
  let compToR : compCarrier ≃ R :=
    (Equiv.sumCongr usedREquiv freeEquiv).trans
      ((Equiv.Finset.union usedR freeR hdisjointR).trans unionToR)
  let H : EdgeGame X' Y' A B compCarrier :=
    { q := FDist.uniform compCarrier
      left := fun e => (compToL e).1
      right := fun e => (compToR e).1
      accept := fun _ _ _ => True }
  have hcompToL_inl (e : SE) :
      (compToL (Sum.inl e)).1 = (leftSlot e).1 := by
    change (leftSlot e).1 = (leftSlot e).1
    rfl
  have hcompToR_inl (e : SE) :
      (compToR (Sum.inl e)).1 = (rightSlot e).1 := by
    change (rightSlot e).1 = (rightSlot e).1
    rfl
  have hslotFiberL (x : X') :
      Fintype.card {s : L // s.1 = x} = d := by
    let e : Fin d ≃ {s : L // s.1 = x} :=
      { toFun := fun i => ⟨⟨x, i⟩, rfl⟩
        invFun := fun s => s.1.2
        left_inv := by intro i; rfl
        right_inv := by
          intro s
          apply Subtype.ext
          cases s with
          | mk s hs =>
            cases s with
            | mk x i => cases hs; rfl }
    simpa using (Fintype.card_congr e).symm
  have hslotFiberR (y : Y') :
      Fintype.card {s : R // s.1 = y} = d := by
    let e : Fin d ≃ {s : R // s.1 = y} :=
      { toFun := fun i => ⟨⟨y, i⟩, rfl⟩
        invFun := fun s => s.1.2
        left_inv := by intro i; rfl
        right_inv := by
          intro s
          apply Subtype.ext
          cases s with
          | mk s hs =>
            cases s with
            | mk y i => cases hs; rfl }
    simpa using (Fintype.card_congr e).symm
  have hleftReg : ∀ x : X', H.leftDegreeOn Finset.univ x = d := by
    intro x
    have hcard : H.leftDegreeOn Finset.univ x =
        Fintype.card {e : compCarrier // H.left e = x} := by
      unfold leftDegreeOn
      symm
      apply Fintype.card_of_subtype
      intro e
      simp
    let e : {e : compCarrier // H.left e = x} ≃ {s : L // s.1 = x} :=
      Equiv.subtypeEquiv compToL (fun e => Iff.rfl)
    calc
      H.leftDegreeOn Finset.univ x =
          Fintype.card {e : compCarrier // H.left e = x} := hcard
      _ = d := by simpa [H] using (Fintype.card_congr e).trans (hslotFiberL x)
  have hrightReg : ∀ y : Y', H.rightDegreeOn Finset.univ y = d := by
    intro y
    have hcard : H.rightDegreeOn Finset.univ y =
        Fintype.card {e : compCarrier // H.right e = y} := by
      unfold rightDegreeOn
      symm
      apply Fintype.card_of_subtype
      intro e
      simp
    let e : {e : compCarrier // H.right e = y} ≃ {s : R // s.1 = y} :=
      Equiv.subtypeEquiv compToR (fun e => Iff.rfl)
    calc
      H.rightDegreeOn Finset.univ y =
          Fintype.card {e : compCarrier // H.right e = y} := hcard
      _ = d := by simpa [H] using (Fintype.card_congr e).trans (hslotFiberR y)
  obtain ⟨N, hNsub, hNmatch, hNcover⟩ :=
    exists_matching_cover_of_regular_support H (Finset.univ : Finset compCarrier)
      hleftReg hrightReg
  have hleft_inl (e : SE) : H.left (Sum.inl e) = Sum.inl (G.left e.1) := by
    change (compToL (Sum.inl e)).1 = Sum.inl (G.left e.1)
    rw [hcompToL_inl]
  have hright_inl (e : SE) : H.right (Sum.inl e) = Sum.inl (G.right e.1) := by
    change (compToR (Sum.inl e)).1 = Sum.inl (G.right e.1)
    rw [hcompToR_inl]
  let Msub : Fin d → Finset SE := fun j =>
    Finset.univ.filter (fun e => (Sum.inl e : compCarrier) ∈ N j)
  let M : Fin d → Finset E := fun j => (Msub j).image Subtype.val
  have hMsub : ∀ j, M j ⊆ S := by
    intro j e he
    obtain ⟨se, _hse, rfl⟩ := Finset.mem_image.mp he
    exact se.2
  have hMmatch : ∀ j, G.IsEdgeMatching (M j) := by
    intro j e he e' he' hne
    obtain ⟨se, hse, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨se', hse', rfl⟩ := Finset.mem_image.mp he'
    have hNse : Sum.inl se ∈ N j := (Finset.mem_filter.mp hse).2
    have hNse' : Sum.inl se' ∈ N j := (Finset.mem_filter.mp hse').2
    have hneq : (Sum.inl se : compCarrier) ≠ Sum.inl se' := by
      intro h
      apply hne
      exact congrArg Subtype.val (Sum.inl.inj h)
    have hmatch := hNmatch j hNse hNse' hneq
    constructor
    · intro hleft_eq
      apply hmatch.1
      rw [hleft_inl, hleft_inl, hleft_eq]
    · intro hright_eq
      apply hmatch.2
      rw [hright_inl, hright_inl, hright_eq]
  refine ⟨M, hMsub, hMmatch, ?_⟩
  intro e he
  obtain ⟨j, hj⟩ := hNcover
    (Sum.inl (⟨e, he⟩ : SE) : compCarrier) (Finset.mem_univ _)
  refine ⟨j, Finset.mem_image.mpr ⟨⟨e, he⟩, ?_, rfl⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩

/-- A support of maximum left and right degree at most `d` is the union of `d` matchings
(König's edge-colouring theorem for bipartite multigraphs; Feige--Kilian cite problem 7.10 of
Lovász, *Combinatorial Problems and Exercises*). -/
theorem _root_.Games.EdgeGame.exists_matching_cover_of_bounded_support
    (G : EdgeGame X Y A B E) (S : Finset E) {d : ℕ}
    (hleft : ∀ x, G.leftDegreeOn S x ≤ d)
    (hright : ∀ y, G.rightDegreeOn S y ≤ d) :
    ∃ M : Fin d → Finset E,
      (∀ j, M j ⊆ S) ∧
      (∀ j, G.IsEdgeMatching (M j)) ∧
      (∀ e ∈ S, ∃ j, e ∈ M j) := by
  classical
  by_cases hS : S.Nonempty
  · exact exists_matching_cover_of_bounded_support_nonempty G S hleft hright hS
  · refine ⟨fun _ => ∅, ?_, ?_, ?_⟩
    · intro j
      simp
    · intro j
      simp [IsEdgeMatching]
    · intro e he
      exact (hS ⟨e, he⟩).elim

/-! ## The weighted part of the matching estimate -/

/-- Total weight carried by a finite edge set. -/
def _root_.Games.EdgeGame.matchingWeight (w : E → ℝ) (M : Finset E) : ℝ :=
  ∑ e ∈ M, w e

omit [Fintype E] in
/-- A finite support has a cardinality-constrained subset maximizing total edge mass.  The exchange
argument strengthens maximality to the paper's top-mass property: every edge outside the selected
set has mass at most every selected edge. -/
theorem _root_.Games.EdgeGame.exists_top_weight_subset
    (S : Finset E) (w : E → ℝ) {q : ℕ} (hq : q ≤ S.card) :
    ∃ A : Finset E, A ⊆ S ∧ A.card = q ∧
      ∀ e ∈ A, ∀ e' ∈ S \ A, w e' ≤ w e := by
  classical
  obtain ⟨A, hAcan, hAmax⟩ :=
    Finset.exists_max_image (S.powersetCard q)
      (fun T => matchingWeight w T)
      (Finset.powersetCard_nonempty.mpr hq)
  have hAsub : A ⊆ S := (Finset.mem_powersetCard.mp hAcan).1
  have hAcard : A.card = q := (Finset.mem_powersetCard.mp hAcan).2
  refine ⟨A, hAsub, hAcard, ?_⟩
  intro e heA e' heoutside
  by_contra hnot
  have hlt : w e < w e' := lt_of_not_ge hnot
  have he'S : e' ∈ S := (Finset.mem_sdiff.mp heoutside).1
  have he'notA : e' ∉ A := (Finset.mem_sdiff.mp heoutside).2
  let A' : Finset E := insert e' (A.erase e)
  have he_not_erase : e ∉ A.erase e := by simp
  have he'not_erase : e' ∉ A.erase e := by
    intro hz
    exact he'notA (Finset.mem_erase.mp hz).2
  have hA'can : A' ∈ S.powersetCard q := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro z hz
      simp only [A', Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact he'S
      · exact hAsub (Finset.mem_erase.mp hz).2
    · dsimp [A']
      rw [Finset.card_insert_of_notMem he'not_erase, Finset.card_erase_of_mem heA]
      have hAcardpos : 1 ≤ A.card :=
        Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨e, heA⟩)
      omega
  have hmax' := hAmax A' hA'can
  have hsum : matchingWeight w A' = matchingWeight w A - w e + w e' := by
    unfold A' matchingWeight
    rw [Finset.sum_insert he'not_erase, ← Finset.add_sum_erase A w heA]
    ring
  rw [hsum] at hmax'
  linarith

/-- If `d` matchings cover `S` and the weights are nonnegative, one of the matchings carries at
least `w(S) / d`. Combined with `exists_matching_cover_of_bounded_support`, this is the weighted
step in the proof of Feige--Kilian Lemma 8. -/
theorem _root_.Games.EdgeGame.exists_matching_weight_ge_div
    (G : EdgeGame X Y A B E) {d : ℕ} (hd : 0 < d)
    (S : Finset E) (w : E → ℝ) (M : Fin d → Finset E)
    (hcover : ∀ e ∈ S, ∃ j, e ∈ M j)
    (hweight : ∀ e, 0 ≤ w e)
    (hmatch : ∀ j, G.IsEdgeMatching (M j)) :
    ∃ j, G.IsEdgeMatching (M j) ∧
      matchingWeight w (M j) ≥ matchingWeight w S / (d : ℝ) := by
  classical
  let assign : E → Fin d := fun e =>
    if he : e ∈ S then Classical.choose (hcover e he)
    else ⟨0, Nat.pos_of_ne_zero (Nat.ne_of_gt hd)⟩
  have hmem_assigned : ∀ e ∈ S, e ∈ M (assign e) := by
    intro e he
    simp only [assign, dite_eq_left he]
    exact Classical.choose_spec (hcover e he)
  have hfilter_subset (j : Fin d) :
      S.filter (fun e => assign e = j) ⊆ M j := by
    intro e he
    have hmem := Finset.mem_filter.mp he
    have hS : e ∈ S := hmem.1
    have hM : e ∈ M (assign e) := hmem_assigned e hS
    simpa [hmem.2] using hM
  have hfilter_le (j : Fin d) :
      matchingWeight w (S.filter (fun e => assign e = j)) ≤
        matchingWeight w (M j) := by
    unfold matchingWeight
    exact Finset.sum_le_sum_of_subset_of_nonneg (hfilter_subset j)
      (by
        intro e _he _hne
        exact hweight e)
  have hdecomp :
      matchingWeight w S =
        ∑ j : Fin d, matchingWeight w (S.filter (fun e => assign e = j)) := by
    unfold matchingWeight
    exact (Finset.sum_fiberwise S assign w).symm
  have htotal_le :
      matchingWeight w S ≤ ∑ j : Fin d, matchingWeight w (M j) := by
    rw [hdecomp]
    exact Finset.sum_le_sum fun j _hj => hfilter_le j
  by_contra hno
  have hno' : ∀ j : Fin d,
      matchingWeight w (M j) < matchingWeight w S / (d : ℝ) := by
    intro j
    by_contra hj
    apply hno
    exact ⟨j, hmatch j, le_of_not_gt hj⟩
  have hsumlt :
      (∑ j : Fin d, matchingWeight w (M j)) < matchingWeight w S := by
    calc
      (∑ j : Fin d, matchingWeight w (M j))
          < ∑ j : Fin d, matchingWeight w S / (d : ℝ) := by
            apply Finset.sum_lt_sum
            · intro j _hj
              exact (hno' j).le
            · exact ⟨⟨0, Nat.pos_of_ne_zero (Nat.ne_of_gt hd)⟩,
                Finset.mem_univ _, hno' ⟨0, Nat.pos_of_ne_zero (Nat.ne_of_gt hd)⟩⟩
      _ = matchingWeight w S := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
  exact (not_lt_of_ge htotal_le) hsumlt

/-- The matching step of Feige--Kilian Lemma 8: a support of maximum degree at most `d` with
nonnegative weights contains a matching of weight at least `w(S) / d`. Edges, rather than only
their endpoint pairs, are assigned to the matchings, so parallel edges are allowed. -/
theorem _root_.Games.EdgeGame.exists_matching_weight_ge_div_of_bounded_support
    (G : EdgeGame X Y A B E) {d : ℕ} (hd : 0 < d)
    (S : Finset E) (w : E → ℝ)
    (hleft : ∀ x, G.leftDegreeOn S x ≤ d)
    (hright : ∀ y, G.rightDegreeOn S y ≤ d)
    (hweight : ∀ e, 0 ≤ w e) :
    ∃ M : Finset E, M ⊆ S ∧ G.IsEdgeMatching M ∧
      matchingWeight w M ≥ matchingWeight w S / (d : ℝ) := by
  obtain ⟨M, hMsub, hMmatch, hMcover⟩ :=
    exists_matching_cover_of_bounded_support G S hleft hright
  obtain ⟨j, hjmatch, hjweight⟩ :=
    exists_matching_weight_ge_div G hd S w M hMcover hweight hMmatch
  exact ⟨M j, hMsub j, hjmatch, hjweight⟩

/-- The graph-theoretic part of Feige--Kilian's matching strategy: a nonnegative mass on a
bounded-degree locally satisfiable support yields one matching, its local deterministic answer
strategy, and the `p(C)/d` mass bound in one statement. -/
theorem _root_.Games.EdgeGame.exists_strategy_wins_weighted_matching
    (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B]
    {d : ℕ} (hd : 0 < d) (S : Finset E) (w : E → ℝ)
    (hleft : ∀ x, G.leftDegreeOn S x ≤ d)
    (hright : ∀ y, G.rightDegreeOn S y ≤ d)
    (hweight : ∀ e, 0 ≤ w e)
    (hlocal : ∀ e ∈ S, ∃ a : A, ∃ b : B, G.accept e a b) :
    ∃ M : Finset E, ∃ σ : Strategy X Y A B,
      M ⊆ S ∧ G.IsEdgeMatching M ∧
        matchingWeight w M ≥ matchingWeight w S / (d : ℝ) ∧
          (∀ e ∈ M, G.wins e (σ.1 (G.left e)) (σ.2 (G.right e))) := by
  obtain ⟨M, hMsub, hMmatch, hMweight⟩ :=
    exists_matching_weight_ge_div_of_bounded_support G hd S w hleft hright hweight
  have hMlocal : ∀ e ∈ M, ∃ a : A, ∃ b : B, G.accept e a b := by
    intro e he
    exact hlocal e (hMsub he)
  obtain ⟨σ, hσ⟩ := exists_strategy_wins_matching G M hMmatch hMlocal
  exact ⟨M, σ, hMsub, hMmatch, hMweight, hσ⟩

/-! ### Feige--Kilian Lemma 8 -/

/--
**Feige--Kilian, Lemma 8.**  A border/remainder mass ratio together with the bounded-degree
matching strategy gives the paper's `d * α` loss.  The conclusion retains the matching's local
winning strategy, since the argument over the sequential rounds uses it.
-/
theorem _root_.Games.EdgeGame.feigeKilian_lemma8_strategy_mass_bound
    (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B]
    {d : ℕ} (hd : 0 < d)
    (border remainder : Finset E) (w : E → ℝ) {α : ℝ}
    (hleft : ∀ x, G.leftDegreeOn remainder x ≤ d)
    (hright : ∀ y, G.rightDegreeOn remainder y ≤ d)
    (hweight : ∀ e, 0 ≤ w e) (hα : 0 ≤ α)
    (hpartition : matchingWeight w (border ∪ remainder) ≤
      α * matchingWeight w remainder)
    (hlocal : ∀ e ∈ remainder, ∃ a : A, ∃ b : B, G.accept e a b) :
    ∃ M : Finset E, ∃ σ : Strategy X Y A B,
      M ⊆ remainder ∧ G.IsEdgeMatching M ∧
        matchingWeight w (border ∪ remainder) ≤
          (d : ℝ) * α * matchingWeight w M ∧
        (∀ e ∈ M, G.wins e (σ.1 (G.left e)) (σ.2 (G.right e))) := by
  obtain ⟨M, σ, hMsub, hMmatch, hMweight, hσ⟩ :=
    exists_strategy_wins_weighted_matching G hd remainder w hleft hright hweight hlocal
  refine ⟨M, σ, hMsub, hMmatch, ?_, hσ⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hscaled :
      (d : ℝ) * α * (matchingWeight w remainder / (d : ℝ)) ≤
        (d : ℝ) * α * matchingWeight w M := by
    exact mul_le_mul_of_nonneg_left hMweight
      (mul_nonneg (by positivity) hα)
  have hcancel :
      α * matchingWeight w remainder =
        (d : ℝ) * α * (matchingWeight w remainder / (d : ℝ)) := by
    field_simp [ne_of_gt hdR]
  calc
    matchingWeight w (border ∪ remainder) ≤ α * matchingWeight w remainder := hpartition
    _ = (d : ℝ) * α * (matchingWeight w remainder / (d : ℝ)) := hcancel
    _ ≤ (d : ℝ) * α * matchingWeight w M := hscaled

omit [Fintype E] in
/--
**Feige--Kilian, Corollary 9 (finite mass step).**  Removing the selected matching from
the border/remainder support leaves at most the paper's `1 - 1 / (d * α)` fraction of the total
mass.  This is the finite set-difference inequality; the statement about the first round at
which a seed leaves `A` is derived from it below.
-/
theorem _root_.Games.EdgeGame.feigeKilian_corollary9_failure_mass_bound
    (border remainder M : Finset E) (w : E → ℝ) {d : ℕ} {α : ℝ}
    (hd : 0 < d) (hα : 0 < α)
    (hMsub : M ⊆ remainder)
    (hlemma8 : matchingWeight w (border ∪ remainder) ≤
      (d : ℝ) * α * matchingWeight w M) :
    matchingWeight w ((border ∪ remainder) \ M) ≤
      (1 - 1 / ((d : ℝ) * α)) * matchingWeight w (border ∪ remainder) := by
  classical
  let T : Finset E := border ∪ remainder
  have hMsubT : M ⊆ T := by
    intro e he
    exact Finset.mem_union.mpr (Or.inr (hMsub he))
  have hsum : matchingWeight w (T \ M) + matchingWeight w M =
      matchingWeight w T := by
    unfold matchingWeight
    exact Finset.sum_sdiff hMsubT
  have hdR : (0 : ℝ) < d := by
    exact_mod_cast hd
  have hqpos : 0 < (d : ℝ) * α := mul_pos hdR hα
  have hMlower : matchingWeight w T / ((d : ℝ) * α) ≤ matchingWeight w M := by
    apply (div_le_iff₀ hqpos).2
    simpa [T, mul_assoc, mul_comm, mul_left_comm] using hlemma8
  have hdiff : matchingWeight w (T \ M) =
      matchingWeight w T - matchingWeight w M := by
    linarith [hsum]
  calc
    matchingWeight w ((border ∪ remainder) \ M) =
        matchingWeight w (T \ M) := by rfl
    _ = matchingWeight w T - matchingWeight w M := hdiff
    _ ≤ matchingWeight w T - matchingWeight w T / ((d : ℝ) * α) := by
      linarith
    _ = (1 - 1 / ((d : ℝ) * α)) * matchingWeight w T := by ring
    _ = (1 - 1 / ((d : ℝ) * α)) * matchingWeight w (border ∪ remainder) := by rfl

/-! ### Feige--Kilian Corollary 9 first-boundary slices -/

/-- The rounds `k` with `i < k`. -/
def _root_.Games.EdgeGame.feigeKilian_futureRounds {N : ℕ} (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun k => i < k)

/--
The event "fail before next `M`" of Feige--Kilian Corollary 9: the seeds `r` of `carrier` for
which some round `k > i` has `roundPair r k ∉ aSets k ∪ mSets k`, while no round `j` with
`i < j < k` has `roundPair r j ∈ mSets j`.
-/
def _root_.Games.EdgeGame.feigeKilian_failureBeforeNextM {R : Type*} {N : ℕ}
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets mSets : Fin N → Finset E) (i : Fin N) : Finset R :=
  carrier.filter (fun r =>
    ∃ k, i < k ∧ roundPair r k ∉ aSets k ∪ mSets k ∧
      ∀ j, i < j ∧ j < k → roundPair r j ∉ mSets j)

/-- The seeds whose round pairs lie in `aSets j` for `i < j < k` and whose round-`k` pair lies
outside `aSets k ∪ mSets k`: they fail at round `k`, the first round after `i` outside `A`. -/
def _root_.Games.EdgeGame.feigeKilian_firstBoundaryFailureSlice {R : Type*} {N : ℕ}
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets mSets : Fin N → Finset E) (i k : Fin N) : Finset R :=
  carrier.filter (fun r =>
    i < k ∧ roundPair r k ∉ aSets k ∪ mSets k ∧
      ∀ j, i < j ∧ j < k → roundPair r j ∈ aSets j)

/-- The seeds whose round pairs lie in `aSets j` for `i < j < k` and whose round-`k` pair lies
in `mSets k`: round `k` is their next matching round. -/
def _root_.Games.EdgeGame.feigeKilian_firstBoundaryMatchingSlice {R : Type*} {N : ℕ}
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets mSets : Fin N → Finset E) (i k : Fin N) : Finset R :=
  carrier.filter (fun r =>
    i < k ∧ roundPair r k ∈ mSets k ∧
      ∀ j, i < j ∧ j < k → roundPair r j ∈ aSets j)

/-- The seeds whose round pairs lie in `aSets j` for `i < j < k` and whose round-`k` pair is the
question pair `e`. -/
def _root_.Games.EdgeGame.feigeKilian_firstBoundaryMatchingEdgeSlice {R : Type*} {N : ℕ}
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets : Fin N → Finset E) (i k : Fin N) (e : E) : Finset R :=
  carrier.filter (fun r =>
    i < k ∧ roundPair r k = e ∧
      ∀ j, i < j ∧ j < k → roundPair r j ∈ aSets j)

/-- The seeds whose first round after `i` outside the `A`-sets is a matching round: the union
over `k > i` of `feigeKilian_firstBoundaryMatchingSlice`. -/
def _root_.Games.EdgeGame.feigeKilian_matchingBeforeFailure {R : Type*} [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets mSets : Fin N → Finset E) (i : Fin N) : Finset R :=
  (feigeKilian_futureRounds i).biUnion
    (feigeKilian_firstBoundaryMatchingSlice carrier roundPair aSets mSets i)

/-- The seeds whose round pairs lie in `aSets k` for every round `k > i`. This is the
terminal event, used when no further matching round occurs. -/
def _root_.Games.EdgeGame.feigeKilian_terminalAEvent {R : Type*} [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets : Fin N → Finset E) (i : Fin N) : Finset R :=
  carrier.filter (fun r =>
    ∀ k, i < k → roundPair r k ∈ aSets k)

omit [Fintype E] in
/--
**Feige--Kilian, Corollary 9 (first-boundary slices).**  If each `aSets k` is disjoint
from its matching set `mSets k`, the event "fail before next `M`" is covered by its first failure
slices, while the failure and matching slices are pairwise disjoint and lie inside the carrier.
-/
theorem _root_.Games.EdgeGame.feigeKilian_first_boundary_slices
    {R : Type*} {N : ℕ} [DecidableEq R]
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets mSets : Fin N → Finset E) (i : Fin N)
    (hAM : ∀ k, Disjoint (aSets k) (mSets k)) :
    feigeKilian_failureBeforeNextM carrier roundPair aSets mSets i ⊆
        (feigeKilian_futureRounds i).biUnion
          (feigeKilian_firstBoundaryFailureSlice carrier roundPair aSets mSets i) ∧
      (↑(feigeKilian_futureRounds i) : Set (Fin N)).PairwiseDisjoint
        (fun k =>
          feigeKilian_firstBoundaryFailureSlice carrier roundPair aSets mSets i k ∪
            feigeKilian_firstBoundaryMatchingSlice carrier roundPair aSets mSets i k) ∧
      (∀ k ∈ feigeKilian_futureRounds i,
        Disjoint
          (feigeKilian_firstBoundaryFailureSlice carrier roundPair aSets mSets i k)
          (feigeKilian_firstBoundaryMatchingSlice carrier roundPair aSets mSets i k)) ∧
      (∀ k ∈ feigeKilian_futureRounds i,
        feigeKilian_firstBoundaryFailureSlice carrier roundPair aSets mSets i k ∪
            feigeKilian_firstBoundaryMatchingSlice carrier roundPair aSets mSets i k ⊆ carrier) := by
  constructor
  · intro r hr
    have hr' := Finset.mem_filter.mp hr
    rcases hr' with ⟨hrcarrier, ⟨k, hik, hbad, hnoM⟩⟩
    let witnesses : Finset (Fin N) :=
      Finset.univ.filter (fun k =>
        i < k ∧ roundPair r k ∉ aSets k ∪ mSets k ∧
          ∀ j, i < j ∧ j < k → roundPair r j ∉ mSets j)
    have hkW : k ∈ witnesses := by
      simp only [witnesses, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hik, hbad, hnoM⟩
    have hnonempty : witnesses.Nonempty := ⟨k, hkW⟩
    let k0 : Fin N := witnesses.min' hnonempty
    have hk0W : k0 ∈ witnesses := by
      exact Finset.min'_mem witnesses hnonempty
    have hk0data :
        i < k0 ∧ roundPair r k0 ∉ aSets k0 ∪ mSets k0 ∧
          ∀ j, i < j ∧ j < k0 → roundPair r j ∉ mSets j := by
      simpa [witnesses] using hk0W
    have hpriorA : ∀ j, i < j ∧ j < k0 → roundPair r j ∈ aSets j := by
      intro j hj
      by_contra hnotA
      have hnotM : roundPair r j ∉ mSets j :=
        hk0data.2.2 j ⟨hj.1, hj.2⟩
      have hbadj : roundPair r j ∉ aSets j ∪ mSets j := by
        intro h
        rcases Finset.mem_union.mp h with hA | hM
        · exact hnotA hA
        · exact hnotM hM
      have hjW : j ∈ witnesses := by
        simp only [witnesses, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hj.1, hbadj, ?_⟩
        intro l hl
        exact hk0data.2.2 l ⟨hl.1, lt_trans hl.2 hj.2⟩
      exact (not_le_of_gt hj.2) (Finset.min'_le witnesses j hjW)
    apply Finset.mem_biUnion.mpr
    refine ⟨k0, ?_, ?_⟩
    · simp [feigeKilian_futureRounds, hk0data.1]
    · simp only [feigeKilian_firstBoundaryFailureSlice, Finset.mem_filter]
      exact ⟨hrcarrier, hk0data.1, hk0data.2.1, hpriorA⟩
  constructor
  · intro k hk l hl hkl
    change Disjoint
      (feigeKilian_firstBoundaryFailureSlice carrier roundPair aSets mSets i k ∪
        feigeKilian_firstBoundaryMatchingSlice carrier roundPair aSets mSets i k)
      (feigeKilian_firstBoundaryFailureSlice carrier roundPair aSets mSets i l ∪
        feigeKilian_firstBoundaryMatchingSlice carrier roundPair aSets mSets i l)
    rw [Finset.disjoint_left]
    intro r hrk hrl
    have hsliceData :
        ∀ {k : Fin N},
          r ∈ feigeKilian_firstBoundaryFailureSlice carrier roundPair aSets mSets i k ∪
              feigeKilian_firstBoundaryMatchingSlice carrier roundPair aSets mSets i k →
            i < k ∧
              (roundPair r k ∉ aSets k ∪ mSets k ∨
                roundPair r k ∈ mSets k) ∧
              (∀ j, i < j ∧ j < k → roundPair r j ∈ aSets j) := by
      intro k hk
      rcases Finset.mem_union.mp hk with hfail | hmatch
      · have h := Finset.mem_filter.mp hfail
        exact ⟨h.2.1, Or.inl h.2.2.1, h.2.2.2⟩
      · have h := Finset.mem_filter.mp hmatch
        exact ⟨h.2.1, Or.inr h.2.2.1, h.2.2.2⟩
    have hkdata := hsliceData hrk
    have hldata := hsliceData hrl
    rcases lt_or_gt_of_ne hkl with hkl' | hlk'
    · have hAl : roundPair r k ∈ aSets k :=
        hldata.2.2 k ⟨hkdata.1, hkl'⟩
      rcases hkdata.2 with hbad | hm
      · exact hbad (Finset.mem_union.mpr (Or.inl hAl))
      · exact (Finset.disjoint_left.mp (hAM k)) hAl hm
    · have hAk : roundPair r l ∈ aSets l :=
        hkdata.2.2 l ⟨hldata.1, hlk'⟩
      rcases hldata.2 with hbad | hm
      · exact hbad (Finset.mem_union.mpr (Or.inl hAk))
      · exact (Finset.disjoint_left.mp (hAM l)) hAk hm
  constructor
  · intro k hk
    rw [Finset.disjoint_left]
    intro r hfail hmatch
    have hf := Finset.mem_filter.mp hfail
    have hm := Finset.mem_filter.mp hmatch
    exact hf.2.2.1 (Finset.mem_union.mpr (Or.inr hm.2.2.1))
  · intro k hk r hr
    rcases Finset.mem_union.mp hr with hfail | hmatch
    · exact (Finset.mem_filter.mp hfail).1
    · exact (Finset.mem_filter.mp hmatch).1

omit [Fintype E] in
/-- **Feige--Kilian, proof of Theorem 1 (matching successor mass).**  The first future
matching event is the disjoint union of the first-boundary matching slices, so its mass is the
sum of their masses. This identity is used when the provers pass to the smaller common seed set
at a matching round. -/
lemma _root_.Games.EdgeGame.feigeKilian_matching_successor_mass
    {R : Type*} {N : ℕ} [DecidableEq R]
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets mSets : Fin N → Finset E) (i : Fin N) (weight : R → ℝ)
    (hAM : ∀ k, Disjoint (aSets k) (mSets k)) :
    (∑ r ∈ feigeKilian_matchingBeforeFailure carrier roundPair aSets mSets i,
      weight r) =
      ∑ k ∈ feigeKilian_futureRounds i,
        ∑ r ∈ feigeKilian_firstBoundaryMatchingSlice carrier roundPair aSets mSets i k,
          weight r := by
  have hpartition := feigeKilian_first_boundary_slices
    carrier roundPair aSets mSets i hAM
  have hpairMatching :
      (↑(feigeKilian_futureRounds i) : Set (Fin N)).PairwiseDisjoint
        (fun k => feigeKilian_firstBoundaryMatchingSlice carrier roundPair aSets mSets i k) := by
    intro k hk l hl hkl
    exact Finset.disjoint_of_subset_right Finset.subset_union_right
      (Finset.disjoint_of_subset_left Finset.subset_union_right
        (hpartition.2.1 hk hl hkl))
  rw [feigeKilian_matchingBeforeFailure]
  exact Finset.sum_biUnion hpairMatching

/-- The adaptive states reached from `state = (carrier, i)` at a matching round: for every round
`k > i` and every matching edge `e ∈ mSets state k` with a nonempty first-boundary slice, the state
consisting of that slice and the round `k`. The round is part of the state because different seeds
reach their first future matching round at different times. -/
def _root_.Games.EdgeGame.feigeKilian_matchingSuccessors {R : Type*} [DecidableEq R] {N : ℕ}
    (roundPair : R → Fin N → E)
    (aSets mSets : (Finset R × Fin N) → Fin N → Finset E)
    (state : Finset R × Fin N) : Finset (Finset R × Fin N) :=
  ((feigeKilian_futureRounds state.2).biUnion (fun k =>
    ((mSets state k).filter (fun e =>
      (feigeKilian_firstBoundaryMatchingEdgeSlice state.1 roundPair (aSets state)
        state.2 k e).Nonempty)).biUnion (fun e =>
      {(feigeKilian_firstBoundaryMatchingEdgeSlice state.1 roundPair (aSets state)
        state.2 k e, k)})))

omit [Fintype E] in
lemma _root_.Games.EdgeGame.feigeKilian_matchingSuccessors_mass
    {R : Type*} [DecidableEq R] {N : ℕ}
    (roundPair : R → Fin N → E)
    (aSets mSets : (Finset R × Fin N) → Fin N → Finset E)
    (state : Finset R × Fin N) (weight : R → ℝ)
    (hAM : ∀ k, Disjoint ((aSets state) k) ((mSets state) k)) :
    (∑ child ∈ feigeKilian_matchingSuccessors roundPair aSets mSets state,
      ∑ r ∈ child.1, weight r) =
      ∑ r ∈ feigeKilian_matchingBeforeFailure state.1 roundPair (aSets state) (mSets state)
          state.2,
        weight r := by
  let edgeSlice := fun (k : Fin N) (e : E) =>
    feigeKilian_firstBoundaryMatchingEdgeSlice state.1 roundPair (aSets state) state.2 k e
  let eligible := fun (k : Fin N) =>
    (mSets state k).filter (fun e => (edgeSlice k e).Nonempty)
  have hEdgePair (k : Fin N) :
      (↑(eligible k) : Set E).PairwiseDisjoint (fun e => edgeSlice k e) := by
    intro e he e' he' hee
    change Disjoint (edgeSlice k e) (edgeSlice k e')
    rw [Finset.disjoint_left]
    intro r hre hre'
    have hreData := Finset.mem_filter.mp hre
    have hreData' := Finset.mem_filter.mp hre'
    exact hee (hreData.2.2.1.symm.trans hreData'.2.2.1)
  have hEdgeUnion (k : Fin N) :
      (eligible k).biUnion (edgeSlice k) =
        feigeKilian_firstBoundaryMatchingSlice state.1 roundPair (aSets state) (mSets state)
          state.2 k := by
    ext r
    constructor
    · intro hr
      rcases Finset.mem_biUnion.mp hr with ⟨e, he, hre⟩
      have heData := Finset.mem_filter.mp he
      have hreData := Finset.mem_filter.mp hre
      exact Finset.mem_filter.mpr ⟨hreData.1,
        ⟨hreData.2.1, by rw [hreData.2.2.1]; exact heData.1, hreData.2.2.2⟩⟩
    · intro hr
      have hrData := Finset.mem_filter.mp hr
      refine Finset.mem_biUnion.mpr ⟨roundPair r k, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        exact ⟨hrData.2.2.1, ⟨r, by
          apply Finset.mem_filter.mpr
          exact ⟨hrData.1, ⟨hrData.2.1, rfl, hrData.2.2.2⟩⟩⟩⟩
      · apply Finset.mem_filter.mpr
        exact ⟨hrData.1, ⟨hrData.2.1, rfl, hrData.2.2.2⟩⟩
  have hSingletonPair (k : Fin N) :
      (↑(eligible k) : Set E).PairwiseDisjoint
        (fun e => ({(edgeSlice k e, k)} : Finset (Finset R × Fin N))) := by
    intro e he e' he' hee
    change Disjoint ({(edgeSlice k e, k)} : Finset (Finset R × Fin N))
      ({(edgeSlice k e', k)} : Finset (Finset R × Fin N))
    rw [Finset.disjoint_left]
    intro child hchild hother
    have hchildEq := Finset.mem_singleton.mp hchild
    have hotherEq := Finset.mem_singleton.mp hother
    have hslice : edgeSlice k e = edgeSlice k e' :=
      congrArg Prod.fst (hchildEq.symm.trans hotherEq)
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp he).2
    have hr' : r ∈ edgeSlice k e' := by
      rw [← hslice]
      exact hr
    have hrData := Finset.mem_filter.mp hr
    have hrData' := Finset.mem_filter.mp hr'
    exact hee (hrData.2.2.1.symm.trans hrData'.2.2.1)
  have hOuterPair :
      (↑(feigeKilian_futureRounds state.2) : Set (Fin N)).PairwiseDisjoint
        (fun k =>
          (eligible k).biUnion (fun e =>
            ({(edgeSlice k e, k)} : Finset (Finset R × Fin N)))) := by
    intro k hk l hl hkl
    change Disjoint
      ((eligible k).biUnion (fun e =>
        ({(edgeSlice k e, k)} : Finset (Finset R × Fin N))))
      ((eligible l).biUnion (fun e =>
        ({(edgeSlice l e, l)} : Finset (Finset R × Fin N))))
    rw [Finset.disjoint_left]
    intro child hchild hother
    rcases Finset.mem_biUnion.mp hchild with ⟨e, he, hsingleton⟩
    rcases Finset.mem_biUnion.mp hother with ⟨e', he', hsingleton'⟩
    have hchildEq := Finset.mem_singleton.mp hsingleton
    have hotherEq := Finset.mem_singleton.mp hsingleton'
    apply hkl
    exact congrArg Prod.snd (hchildEq.symm.trans hotherEq)
  have hInnerMass (k : Fin N) :
      (∑ e ∈ eligible k, ∑ r ∈ edgeSlice k e, weight r) =
        ∑ r ∈ feigeKilian_firstBoundaryMatchingSlice
          state.1 roundPair (aSets state) (mSets state) state.2 k, weight r := by
    calc
      (∑ e ∈ eligible k, ∑ r ∈ edgeSlice k e, weight r) =
          ∑ r ∈ (eligible k).biUnion (edgeSlice k), weight r :=
        (Finset.sum_biUnion (hEdgePair k)).symm
      _ = ∑ r ∈ feigeKilian_firstBoundaryMatchingSlice
          state.1 roundPair (aSets state) (mSets state) state.2 k, weight r := by
        rw [hEdgeUnion k]
  change (∑ child ∈
      (feigeKilian_futureRounds state.2).biUnion (fun k =>
        (eligible k).biUnion (fun e =>
          ({(edgeSlice k e, k)} : Finset (Finset R × Fin N)))),
      ∑ r ∈ child.1, weight r) = _
  calc
    (∑ child ∈
        (feigeKilian_futureRounds state.2).biUnion (fun k =>
          (eligible k).biUnion (fun e =>
            ({(edgeSlice k e, k)} : Finset (Finset R × Fin N)))),
        ∑ r ∈ child.1, weight r) =
        ∑ k ∈ feigeKilian_futureRounds state.2,
          ∑ child ∈ (eligible k).biUnion (fun e =>
            ({(edgeSlice k e, k)} : Finset (Finset R × Fin N))),
            ∑ r ∈ child.1, weight r := by
              rw [Finset.sum_biUnion hOuterPair]
    _ = ∑ k ∈ feigeKilian_futureRounds state.2,
          ∑ e ∈ eligible k, ∑ r ∈ edgeSlice k e, weight r := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.sum_biUnion (hSingletonPair k)]
            apply Finset.sum_congr rfl
            intro e he
            simp
    _ = ∑ k ∈ feigeKilian_futureRounds state.2,
          ∑ r ∈ feigeKilian_firstBoundaryMatchingSlice
            state.1 roundPair (aSets state) (mSets state) state.2 k, weight r := by
              apply Finset.sum_congr rfl
              intro k hk
              exact hInnerMass k
    _ = ∑ r ∈ feigeKilian_matchingBeforeFailure state.1 roundPair (aSets state) (mSets state)
          state.2,
          weight r := (feigeKilian_matching_successor_mass
            state.1 roundPair (aSets state) (mSets state) state.2 weight hAM).symm

/-- The adaptive states after `t` matching epochs, starting from `(carrier, i)` and applying
`feigeKilian_matchingSuccessors` `t` times. This is a finite family of states rather than a
scalar recurrence: each state keeps its own current round. -/
def _root_.Games.EdgeGame.feigeKilian_epochStates {R : Type*} [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (i : Fin N)
    (roundPair : R → Fin N → E)
    (aSets mSets : (Finset R × Fin N) → Fin N → Finset E) :
    ℕ → Finset (Finset R × Fin N)
  | 0 => {(carrier, i)}
  | t + 1 =>
      (feigeKilian_epochStates carrier i roundPair aSets mSets t).biUnion
        (feigeKilian_matchingSuccessors roundPair aSets mSets)

omit [Fintype E] in
lemma _root_.Games.EdgeGame.feigeKilian_matchingSuccessors_spec
    {R : Type*} [DecidableEq R] {N : ℕ}
    (roundPair : R → Fin N → E)
    (aSets mSets : (Finset R × Fin N) → Fin N → Finset E)
    (state : Finset R × Fin N)
    (hAM : ∀ k, Disjoint ((aSets state) k) ((mSets state) k)) :
    (∀ child ∈ feigeKilian_matchingSuccessors roundPair aSets mSets state,
      child.1 ⊆ state.1) ∧
      (↑(feigeKilian_matchingSuccessors roundPair aSets mSets state) :
          Set (Finset R × Fin N)).PairwiseDisjoint (fun child => child.1) := by
  have hpartition := feigeKilian_first_boundary_slices
    state.1 roundPair (aSets state) (mSets state) state.2 hAM
  have hpairMatching :
      (↑(feigeKilian_futureRounds state.2) : Set (Fin N)).PairwiseDisjoint
        (fun k =>
          feigeKilian_firstBoundaryMatchingSlice state.1 roundPair (aSets state) (mSets state)
            state.2 k) := by
    intro k hk l hl hkl
    exact Finset.disjoint_of_subset_right Finset.subset_union_right
      (Finset.disjoint_of_subset_left Finset.subset_union_right
        (hpartition.2.1 hk hl hkl))
  have hEdgeSub : ∀ (k : Fin N) (e : E), e ∈ (mSets state) k →
      feigeKilian_firstBoundaryMatchingEdgeSlice state.1 roundPair (aSets state) state.2 k e ⊆
        feigeKilian_firstBoundaryMatchingSlice state.1 roundPair (aSets state) (mSets state)
          state.2 k := by
    intro k e he r hr
    have hrData := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrData.1,
      ⟨hrData.2.1, by rw [hrData.2.2.1]; exact he, hrData.2.2.2⟩⟩
  have hEdgeDisjoint : ∀ (k : Fin N) (e e' : E), e ≠ e' →
      Disjoint
        (feigeKilian_firstBoundaryMatchingEdgeSlice state.1 roundPair (aSets state) state.2 k e)
        (feigeKilian_firstBoundaryMatchingEdgeSlice state.1 roundPair (aSets state) state.2 k e') := by
    intro k e e' hee
    rw [Finset.disjoint_left]
    intro r hre hre'
    have hreData := Finset.mem_filter.mp hre
    have hreData' := Finset.mem_filter.mp hre'
    exact hee (hreData.2.2.1.symm.trans hreData'.2.2.1)
  constructor
  · intro child hchild
    rcases Finset.mem_biUnion.mp hchild with ⟨k, hk, hchild'⟩
    rcases Finset.mem_biUnion.mp hchild' with ⟨e, he, hsingleton⟩
    have heData := Finset.mem_filter.mp he
    have hstate := Finset.mem_singleton.mp hsingleton
    rw [hstate]
    exact (hEdgeSub k e heData.1).trans
      (Finset.subset_union_right.trans (hpartition.2.2.2 k hk))
  · intro child hchild other hother hne
    rcases Finset.mem_biUnion.mp hchild with ⟨k, hk, hchild'⟩
    rcases Finset.mem_biUnion.mp hchild' with ⟨e, he, hsingleton⟩
    rcases Finset.mem_biUnion.mp hother with ⟨l, hl, hother'⟩
    rcases Finset.mem_biUnion.mp hother' with ⟨e', he', hsingleton'⟩
    have heData := Finset.mem_filter.mp he
    have heData' := Finset.mem_filter.mp he'
    have hchildEq : child =
        (feigeKilian_firstBoundaryMatchingEdgeSlice state.1 roundPair (aSets state) state.2 k e,
          k) := by
      exact Finset.mem_singleton.mp hsingleton
    have hotherEq : other =
        (feigeKilian_firstBoundaryMatchingEdgeSlice state.1 roundPair (aSets state) state.2 l e',
          l) := by
      exact Finset.mem_singleton.mp hsingleton'
    by_cases hkl : k = l
    · subst l
      have hee : e ≠ e' := by
        intro hee
        apply hne
        rw [hchildEq, hotherEq, hee]
      rw [hchildEq, hotherEq]
      exact hEdgeDisjoint k e e' hee
    · rw [hchildEq, hotherEq]
      exact Finset.disjoint_of_subset_right (hEdgeSub l e' heData'.1)
        (Finset.disjoint_of_subset_left (hEdgeSub k e heData.1)
          (hpairMatching hk hl hkl))

omit [Fintype E] in
lemma _root_.Games.EdgeGame.feigeKilian_matchingSuccessors_disjoint
    {R : Type*} [DecidableEq R] {N : ℕ}
    (roundPair : R → Fin N → E)
    (aSets mSets : (Finset R × Fin N) → Fin N → Finset E)
    (parent parent' : Finset R × Fin N)
    (hparent : Disjoint parent.1 parent'.1)
    (hAM : ∀ k, Disjoint ((aSets parent) k) ((mSets parent) k))
    (hAM' : ∀ k, Disjoint ((aSets parent') k) ((mSets parent') k)) :
    Disjoint
      (feigeKilian_matchingSuccessors roundPair aSets mSets parent)
      (feigeKilian_matchingSuccessors roundPair aSets mSets parent') := by
  rw [Finset.disjoint_left]
  intro child hchild hother
  rcases Finset.mem_biUnion.mp hchild with ⟨k, hk, hchild'⟩
  rcases Finset.mem_biUnion.mp hchild' with ⟨e, he, hsingleton⟩
  have hchildEq := Finset.mem_singleton.mp hsingleton
  have hchildNonempty : child.1.Nonempty := by
    rw [hchildEq]
    exact (Finset.mem_filter.mp he).2
  have hchildSub :=
    (feigeKilian_matchingSuccessors_spec roundPair aSets mSets parent hAM).1
      child hchild
  have hotherSub :=
    (feigeKilian_matchingSuccessors_spec roundPair aSets mSets parent' hAM').1
      child hother
  obtain ⟨r, hr⟩ := hchildNonempty
  exact (Finset.disjoint_left.mp hparent) (hchildSub hr) (hotherSub hr)

omit [Fintype E] in
lemma _root_.Games.EdgeGame.feigeKilian_epochStates_pairwiseDisjoint
    {R : Type*} [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (i : Fin N)
    (roundPair : R → Fin N → E)
    (aSets mSets : (Finset R × Fin N) → Fin N → Finset E)
    (hAM : ∀ t state, state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t →
      ∀ k, Disjoint ((aSets state) k) ((mSets state) k)) (t : ℕ) :
    (↑(feigeKilian_epochStates carrier i roundPair aSets mSets t) :
        Set (Finset R × Fin N)).PairwiseDisjoint (fun state => state.1) := by
  induction t with
  | zero =>
      intro state hstate other hother hne
      have hstate' : state = (carrier, i) := by
        simpa [feigeKilian_epochStates] using hstate
      have hother' : other = (carrier, i) := by
        simpa [feigeKilian_epochStates] using hother
      exact False.elim (hne (hstate'.trans hother'.symm))
  | succ t iht =>
      intro child hchild other hother hne
      simp only [feigeKilian_epochStates] at hchild hother
      rcases Finset.mem_biUnion.mp hchild with ⟨parent, hparent, hchild'⟩
      rcases Finset.mem_biUnion.mp hother with ⟨parent', hparent', hother'⟩
      by_cases hparentEq : parent = parent'
      · subst parent'
        exact (feigeKilian_matchingSuccessors_spec roundPair aSets mSets parent
          (hAM t parent hparent)).2
          hchild' hother' hne
      · have hparentDisj := iht hparent hparent' hparentEq
        have hchildSub :=
          (feigeKilian_matchingSuccessors_spec roundPair aSets mSets parent
            (hAM t parent hparent)).1
            child hchild'
        have hotherSub :=
          (feigeKilian_matchingSuccessors_spec roundPair aSets mSets parent'
            (hAM t parent' hparent')).1
            other hother'
        change Disjoint child.1 other.1
        rw [Finset.disjoint_left]
        intro r hrchild hrother
        exact (Finset.disjoint_left.mp hparentDisj)
          (hchildSub hrchild) (hotherSub hrother)

omit [Fintype E] in
lemma _root_.Games.EdgeGame.feigeKilian_epochStates_successor_mass
    {R : Type*} [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (i : Fin N)
    (roundPair : R → Fin N → E)
    (aSets mSets : (Finset R × Fin N) → Fin N → Finset E)
    (hAM : ∀ t state, state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t →
      ∀ k, Disjoint ((aSets state) k) ((mSets state) k))
    (t : ℕ) (weight : R → ℝ) :
    (∑ child ∈ feigeKilian_epochStates carrier i roundPair aSets mSets (t + 1),
      ∑ r ∈ child.1, weight r) =
      ∑ parent ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
        ∑ r ∈ feigeKilian_matchingBeforeFailure parent.1 roundPair (aSets parent) (mSets parent)
            parent.2,
          weight r := by
  have hstates := feigeKilian_epochStates_pairwiseDisjoint
    carrier i roundPair aSets mSets hAM t
  have hparentChildren :
      (↑(feigeKilian_epochStates carrier i roundPair aSets mSets t) :
          Set (Finset R × Fin N)).PairwiseDisjoint
        (fun parent => feigeKilian_matchingSuccessors roundPair aSets mSets parent) := by
    intro parent hparent parent' hparent' hne
    exact feigeKilian_matchingSuccessors_disjoint
      roundPair aSets mSets parent parent' (hstates hparent hparent' hne)
      (hAM t parent hparent) (hAM t parent' hparent')
  have houter :
      (∑ child ∈
          (feigeKilian_epochStates carrier i roundPair aSets mSets t).biUnion
            (feigeKilian_matchingSuccessors roundPair aSets mSets),
        ∑ r ∈ child.1, weight r) =
        ∑ parent ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
          ∑ child ∈ feigeKilian_matchingSuccessors roundPair aSets mSets parent,
            ∑ r ∈ child.1, weight r := by
    exact Finset.sum_biUnion hparentChildren
  calc
    (∑ child ∈ feigeKilian_epochStates carrier i roundPair aSets mSets (t + 1),
        ∑ r ∈ child.1, weight r) =
        ∑ child ∈
          (feigeKilian_epochStates carrier i roundPair aSets mSets t).biUnion
            (feigeKilian_matchingSuccessors roundPair aSets mSets),
          ∑ r ∈ child.1, weight r := by
            rfl
    _ = ∑ parent ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
          ∑ child ∈ feigeKilian_matchingSuccessors roundPair aSets mSets parent,
            ∑ r ∈ child.1, weight r := houter
    _ = ∑ parent ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
          ∑ r ∈ feigeKilian_matchingBeforeFailure parent.1 roundPair (aSets parent) (mSets parent)
              parent.2,
            weight r := by
      apply Finset.sum_congr rfl
      intro parent hparent
      exact feigeKilian_matchingSuccessors_mass
        roundPair aSets mSets parent weight (hAM t parent hparent)

omit [Fintype E] in
lemma _root_.Games.EdgeGame.feigeKilian_epochStates_continuation_mass
    {R : Type*} [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (i : Fin N)
    (roundPair : R → Fin N → E)
    (aSets mSets : (Finset R × Fin N) → Fin N → Finset E)
    (hAM : ∀ t state, state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t →
      ∀ k, Disjoint ((aSets state) k) ((mSets state) k))
    (t : ℕ) (weight : R → ℝ)
    (p : ℝ)
    (hcontinue : ∀ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
      p * (∑ r ∈ state.1, weight r) ≤
        (∑ r ∈ feigeKilian_matchingBeforeFailure state.1 roundPair (aSets state) (mSets state)
            state.2,
          weight r) +
          ∑ r ∈ feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2,
            weight r) :
    p * (∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
      ∑ r ∈ state.1, weight r) ≤
      (∑ child ∈ feigeKilian_epochStates carrier i roundPair aSets mSets (t + 1),
        ∑ r ∈ child.1, weight r) +
        ∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
          ∑ r ∈ feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2,
            weight r := by
  have hlocal :
      (∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
        p * (∑ r ∈ state.1, weight r)) ≤
        ∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
          ((∑ r ∈ feigeKilian_matchingBeforeFailure state.1 roundPair (aSets state) (mSets state)
              state.2,
              weight r) +
            ∑ r ∈ feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2,
              weight r) := by
    apply Finset.sum_le_sum
    intro state hstate
    exact hcontinue state hstate
  calc
    p * (∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
        ∑ r ∈ state.1, weight r) =
        ∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
          p * (∑ r ∈ state.1, weight r) := by
            rw [Finset.mul_sum]
    _ ≤ ∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
          ((∑ r ∈ feigeKilian_matchingBeforeFailure state.1 roundPair (aSets state) (mSets state)
              state.2,
              weight r) +
            ∑ r ∈ feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2,
              weight r) := hlocal
    _ = (∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
          ∑ r ∈ feigeKilian_matchingBeforeFailure state.1 roundPair (aSets state) (mSets state)
              state.2,
            weight r) +
        ∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
          ∑ r ∈ feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2,
            weight r := by
            rw [Finset.sum_add_distrib]
    _ = (∑ child ∈ feigeKilian_epochStates carrier i roundPair aSets mSets (t + 1),
          ∑ r ∈ child.1, weight r) +
        ∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
          ∑ r ∈ feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2,
            weight r := by
            rw [feigeKilian_epochStates_successor_mass
              carrier i roundPair aSets mSets hAM t weight]

lemma _root_.Games.EdgeGame.feigeKilian_epoch_terminal_mass_bound
    (K : ℕ) (p : ℝ) (activeMass terminalMass : ℕ → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hterminal : ∀ t, 0 ≤ terminalMass t)
    (hstep : ∀ t, t < K →
      p * activeMass t ≤ activeMass (t + 1) + terminalMass t) :
    p ^ K * activeMass 0 ≤
      activeMass K + ∑ t ∈ Finset.range K, terminalMass t := by
  induction K with
  | zero =>
      simp
  | succ K ih =>
      have hih := ih (fun t ht => hstep t (lt_trans ht (Nat.lt_succ_self K)))
      have hterms : 0 ≤ ∑ t ∈ Finset.range K, terminalMass t := by
        exact Finset.sum_nonneg (fun t ht => hterminal t)
      have htermsMul :
          p * (∑ t ∈ Finset.range K, terminalMass t) ≤
            ∑ t ∈ Finset.range K, terminalMass t := by
        nlinarith
      calc
        p ^ (K + 1) * activeMass 0 =
            p * (p ^ K * activeMass 0) := by
              rw [pow_succ]
              ring
        _ ≤ p * (activeMass K + ∑ t ∈ Finset.range K, terminalMass t) := by
              exact mul_le_mul_of_nonneg_left hih hp0
        _ = p * activeMass K +
              p * (∑ t ∈ Finset.range K, terminalMass t) := by ring
        _ ≤ (activeMass (K + 1) + terminalMass K) +
              ∑ t ∈ Finset.range K, terminalMass t := by
              have hcurrent := hstep K (Nat.lt_succ_self K)
              linarith
        _ = activeMass (K + 1) +
              ∑ t ∈ Finset.range (K + 1), terminalMass t := by
              rw [Finset.sum_range_succ]
              ring

omit [Fintype E] in
lemma _root_.Games.EdgeGame.feigeKilian_epochStates_card_bound
    {R : Type*} [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (i : Fin N)
    (roundPair : R → Fin N → E)
    (aSets mSets : (Finset R × Fin N) → Fin N → Finset E)
    (s K : ℕ)
    (hshrink : ∀ t, t < K →
      ∀ parent ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
        ∀ child ∈ feigeKilian_matchingSuccessors roundPair aSets mSets parent,
          s * child.1.card ≤ parent.1.card) :
    ∀ t, t ≤ K →
      ∀ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
        s ^ t * state.1.card ≤ carrier.card := by
  intro t
  induction t with
  | zero =>
      intro ht state hstate
      have hstate' : state = (carrier, i) := by
        simpa [feigeKilian_epochStates] using hstate
      rw [hstate']
      simp
  | succ t iht =>
      intro ht child hchild
      simp only [feigeKilian_epochStates] at hchild
      rcases Finset.mem_biUnion.mp hchild with ⟨parent, hparent, hchild'⟩
      have hchildShrink := hshrink t (by omega) parent hparent child hchild'
      have hparentBound := iht (by omega) parent hparent
      calc
        s ^ (t + 1) * child.1.card =
            s ^ t * (s * child.1.card) := by
              rw [pow_succ]
              ring
        _ ≤ s ^ t * parent.1.card := Nat.mul_le_mul_left _ hchildShrink
        _ ≤ carrier.card := hparentBound

omit [Fintype E] in
lemma _root_.Games.EdgeGame.feigeKilian_epochStates_empty_of_card_lt
    {R : Type*} [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (i : Fin N)
    (roundPair : R → Fin N → E)
    (aSets mSets : (Finset R × Fin N) → Fin N → Finset E)
    (s K : ℕ)
    (hshrink : ∀ t, t < K →
      ∀ parent ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
        ∀ child ∈ feigeKilian_matchingSuccessors roundPair aSets mSets parent,
          s * child.1.card ≤ parent.1.card)
    (hK : 0 < K)
    (hcard : carrier.card < s ^ K) :
    feigeKilian_epochStates carrier i roundPair aSets mSets K = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro hnonempty
  obtain ⟨state, hstate⟩ := hnonempty
  have hstateNonempty : state.1.Nonempty := by
    cases K with
    | zero => omega
    | succ K =>
        simp only [feigeKilian_epochStates] at hstate
        rcases Finset.mem_biUnion.mp hstate with ⟨parent, hparent, hchild⟩
        rcases Finset.mem_biUnion.mp hchild with ⟨k, hk, hchild'⟩
        rcases Finset.mem_biUnion.mp hchild' with ⟨e, he, hsingleton⟩
        have hstate := Finset.mem_singleton.mp hsingleton
        rw [hstate]
        exact (Finset.mem_filter.mp he).2
  have hbound := feigeKilian_epochStates_card_bound
    carrier i roundPair aSets mSets s K hshrink K (le_refl K) state hstate
  have hstateCard : 0 < state.1.card := Finset.card_pos.mpr hstateNonempty
  have hpow : s ^ K ≤ s ^ K * state.1.card :=
    Nat.le_mul_of_pos_right _ hstateCard
  have hpowCard : s ^ K ≤ carrier.card := hpow.trans hbound
  exact (Nat.not_lt_of_ge hpowCard) hcard

omit [Fintype E] in
lemma _root_.Games.EdgeGame.feigeKilian_epochStates_subset_carrier
    {R : Type*} [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (i : Fin N)
    (roundPair : R → Fin N → E)
    (aSets mSets : (Finset R × Fin N) → Fin N → Finset E) (t : ℕ) :
    ∀ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
      state.1 ⊆ carrier := by
  induction t with
  | zero =>
      intro state hstate
      have hstate' : state = (carrier, i) := by
        simpa [feigeKilian_epochStates] using hstate
      rw [hstate']
  | succ t iht =>
      intro child hchild
      simp only [feigeKilian_epochStates] at hchild
      rcases Finset.mem_biUnion.mp hchild with ⟨parent, hparent, hchild'⟩
      rcases Finset.mem_biUnion.mp hchild' with ⟨k, hk, hchild''⟩
      rcases Finset.mem_biUnion.mp hchild'' with ⟨e, he, hsingleton⟩
      have hstate := Finset.mem_singleton.mp hsingleton
      rw [hstate]
      exact (Finset.filter_subset _ _).trans (iht parent hparent)

omit [Fintype E] in
lemma _root_.Games.EdgeGame.feigeKilian_epochStates_mass_le_carrier
    {R : Type*} [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (i : Fin N)
    (roundPair : R → Fin N → E)
    (aSets mSets : (Finset R × Fin N) → Fin N → Finset E)
    (hAM : ∀ t state, state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t →
      ∀ k, Disjoint ((aSets state) k) ((mSets state) k)) (t : ℕ) (weight : R → ℝ)
    (hweight : ∀ r ∈ carrier, 0 ≤ weight r) :
    (∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
      ∑ r ∈ state.1, weight r) ≤
      ∑ r ∈ carrier, weight r := by
  have hstates := feigeKilian_epochStates_pairwiseDisjoint
    carrier i roundPair aSets mSets hAM t
  have hsubset :
      (feigeKilian_epochStates carrier i roundPair aSets mSets t).biUnion
          (fun state => state.1) ⊆ carrier := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨state, hstate, hrstate⟩
    exact (feigeKilian_epochStates_subset_carrier
      carrier i roundPair aSets mSets t state hstate) hrstate
  have hmass :
      (∑ r ∈ (feigeKilian_epochStates carrier i roundPair aSets mSets t).biUnion
          (fun state => state.1), weight r) =
        ∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
          ∑ r ∈ state.1, weight r := by
    exact Finset.sum_biUnion hstates
  calc
    (∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
        ∑ r ∈ state.1, weight r) =
        ∑ r ∈ (feigeKilian_epochStates carrier i roundPair aSets mSets t).biUnion
          (fun state => state.1), weight r := hmass.symm
    _ ≤ ∑ r ∈ carrier, weight r := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro r hr _
      exact hweight r hr

omit [Fintype E] in
/-- **Feige--Kilian, Corollary 9 (finite first-boundary partition).**  Every seed in the
current carrier either fails before its next matching round, reaches a first future matching
round after staying in `A`, or remains in `A` through the finite horizon.  These three events are
disjoint, so the Corollary 9 estimate can be applied to each of them. -/
lemma _root_.Games.EdgeGame.feigeKilian_first_boundary_partition
    {R : Type*} {N : ℕ} [DecidableEq R]
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets mSets : Fin N → Finset E) (i : Fin N)
    (hAM : ∀ k, Disjoint (aSets k) (mSets k)) :
    (carrier =
        feigeKilian_failureBeforeNextM carrier roundPair aSets mSets i ∪
          feigeKilian_matchingBeforeFailure carrier roundPair aSets mSets i ∪
            feigeKilian_terminalAEvent carrier roundPair aSets i) ∧
      Disjoint
        (feigeKilian_failureBeforeNextM carrier roundPair aSets mSets i)
        (feigeKilian_matchingBeforeFailure carrier roundPair aSets mSets i) ∧
      Disjoint
        (feigeKilian_failureBeforeNextM carrier roundPair aSets mSets i)
        (feigeKilian_terminalAEvent carrier roundPair aSets i) ∧
      Disjoint
        (feigeKilian_matchingBeforeFailure carrier roundPair aSets mSets i)
        (feigeKilian_terminalAEvent carrier roundPair aSets i) := by
  classical
  have hmatching_subset :
      feigeKilian_matchingBeforeFailure carrier roundPair aSets mSets i ⊆ carrier := by
    intro r hr
    simp only [feigeKilian_matchingBeforeFailure] at hr
    rcases Finset.mem_biUnion.mp hr with ⟨k, hk, hrk⟩
    exact (Finset.mem_filter.mp hrk).1
  have hterminal_subset :
      feigeKilian_terminalAEvent carrier roundPair aSets i ⊆ carrier := by
    intro r hr
    exact (Finset.mem_filter.mp hr).1
  have hcover :
      carrier ⊆
        feigeKilian_failureBeforeNextM carrier roundPair aSets mSets i ∪
          feigeKilian_matchingBeforeFailure carrier roundPair aSets mSets i ∪
            feigeKilian_terminalAEvent carrier roundPair aSets i := by
    intro r hr
    by_cases hfail :
        r ∈ feigeKilian_failureBeforeNextM carrier roundPair aSets mSets i
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_union.mpr (Or.inl hfail)))
    · by_cases hmatch :
          r ∈ feigeKilian_matchingBeforeFailure carrier roundPair aSets mSets i
      · exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_union.mpr (Or.inr hmatch)))
      · have hnoM : ∀ k, i < k → roundPair r k ∉ mSets k := by
          intro k hik hm
          let witnesses : Finset (Fin N) :=
            (feigeKilian_futureRounds i).filter (fun j => roundPair r j ∈ mSets j)
          have hnonempty : witnesses.Nonempty := by
            refine ⟨k, ?_⟩
            simp only [witnesses, Finset.mem_filter, feigeKilian_futureRounds,
              Finset.mem_univ, true_and]
            exact ⟨hik, hm⟩
          let k0 : Fin N := witnesses.min' hnonempty
          have hk0W : k0 ∈ witnesses := Finset.min'_mem witnesses hnonempty
          have hk0data : i < k0 ∧ roundPair r k0 ∈ mSets k0 := by
            simpa [witnesses, feigeKilian_futureRounds] using hk0W
          have hpriorA : ∀ j, i < j ∧ j < k0 → roundPair r j ∈ aSets j := by
            intro j hj
            by_contra hnotA
            have hnotM : roundPair r j ∉ mSets j := by
              intro hMj
              have hjW : j ∈ witnesses := by
                simp only [witnesses, Finset.mem_filter, feigeKilian_futureRounds,
                  Finset.mem_univ, true_and]
                exact ⟨hj.1, hMj⟩
              exact (not_le_of_gt hj.2) (Finset.min'_le witnesses j hjW)
            have hbad : roundPair r j ∉ aSets j ∪ mSets j := by
              intro h
              rcases Finset.mem_union.mp h with hA | hM
              · exact hnotA hA
              · exact hnotM hM
            have hnoMprior : ∀ l, i < l ∧ l < j → roundPair r l ∉ mSets l := by
              intro l hl hMl
              have hlW : l ∈ witnesses := by
                simp only [witnesses, Finset.mem_filter, feigeKilian_futureRounds,
                  Finset.mem_univ, true_and]
                exact ⟨hl.1, hMl⟩
              exact (not_le_of_gt hj.2) ((Finset.min'_le witnesses l hlW).trans
                (le_of_lt hl.2))
            exact hfail (Finset.mem_filter.mpr
              ⟨hr, ⟨j, hj.1, hbad, hnoMprior⟩⟩)
          have hk0future : k0 ∈ feigeKilian_futureRounds i := by
            simp [feigeKilian_futureRounds, hk0data.1]
          apply hmatch
          simp only [feigeKilian_matchingBeforeFailure]
          apply Finset.mem_biUnion.mpr
          refine ⟨k0, hk0future, ?_⟩
          simp only [feigeKilian_firstBoundaryMatchingSlice, Finset.mem_filter]
          exact ⟨hr, hk0data.1, hk0data.2, hpriorA⟩
        have hterminal :
            r ∈ feigeKilian_terminalAEvent carrier roundPair aSets i := by
          apply Finset.mem_filter.mpr
          refine ⟨hr, ?_⟩
          intro k hik
          by_cases hA : roundPair r k ∈ aSets k
          · exact hA
          · have hbad : roundPair r k ∉ aSets k ∪ mSets k := by
              intro h
              rcases Finset.mem_union.mp h with hA' | hM
              · exact hA hA'
              · exact hnoM k hik hM
            exact False.elim (hfail (Finset.mem_filter.mpr
              ⟨hr, ⟨k, hik, hbad, fun j hj => hnoM j hj.1⟩⟩))
        exact Finset.mem_union.mpr (Or.inr hterminal)
  have heq :
      carrier =
        feigeKilian_failureBeforeNextM carrier roundPair aSets mSets i ∪
          feigeKilian_matchingBeforeFailure carrier roundPair aSets mSets i ∪
            feigeKilian_terminalAEvent carrier roundPair aSets i := by
    apply Finset.Subset.antisymm hcover
    intro r hr
    rcases Finset.mem_union.mp hr with hfirst | hterminal
    · rcases Finset.mem_union.mp hfirst with hfail | hmatch
      · exact (Finset.mem_filter.mp hfail).1
      · exact hmatching_subset hmatch
    · exact hterminal_subset hterminal
  have hfailmatch :
      Disjoint
        (feigeKilian_failureBeforeNextM carrier roundPair aSets mSets i)
        (feigeKilian_matchingBeforeFailure carrier roundPair aSets mSets i) := by
    rw [Finset.disjoint_left]
    intro r hfail hmatch
    simp only [feigeKilian_matchingBeforeFailure] at hmatch
    rcases Finset.mem_biUnion.mp hmatch with ⟨k, hk, hslice⟩
    have hm := Finset.mem_filter.mp hslice
    have hf := Finset.mem_filter.mp hfail
    rcases hf.2 with ⟨l, hil, hbad, hnoM⟩
    have hne : l ≠ k := by
      intro h
      subst l
      exact hbad (Finset.mem_union.mpr (Or.inr hm.2.2.1))
    rcases lt_or_gt_of_ne hne with hlk | hkl
    · exact hbad (Finset.mem_union.mpr (Or.inl
        (hm.2.2.2 l ⟨hil, hlk⟩)))
    · exact hnoM k ⟨hm.2.1, hkl⟩ hm.2.2.1
  have hfailterminal :
      Disjoint
        (feigeKilian_failureBeforeNextM carrier roundPair aSets mSets i)
        (feigeKilian_terminalAEvent carrier roundPair aSets i) := by
    rw [Finset.disjoint_left]
    intro r hfail hterminal
    have hf := Finset.mem_filter.mp hfail
    have ht := Finset.mem_filter.mp hterminal
    rcases hf.2 with ⟨k, hik, hbad, hnoM⟩
    exact hbad (Finset.mem_union.mpr (Or.inl (ht.2 k hik)))
  have hmatchterminal :
      Disjoint
        (feigeKilian_matchingBeforeFailure carrier roundPair aSets mSets i)
        (feigeKilian_terminalAEvent carrier roundPair aSets i) := by
    rw [Finset.disjoint_left]
    intro r hmatch hterminal
    simp only [feigeKilian_matchingBeforeFailure] at hmatch
    rcases Finset.mem_biUnion.mp hmatch with ⟨k, hk, hslice⟩
    have hm := Finset.mem_filter.mp hslice
    have ht := Finset.mem_filter.mp hterminal
    exact (Finset.disjoint_left.mp (hAM k)) (ht.2 k hm.2.1) hm.2.2.1
  exact ⟨heq, hfailmatch, hfailterminal, hmatchterminal⟩

/-! ### Seed mass and edge fiber weights -/

/-- The weight of an edge `e`: the total weight of the seeds of `carrier` whose question pair
is `e`. -/
def _root_.Games.EdgeGame.feigeKilian_fiberWeight {R : Type*}
    (carrier : Finset R) (roundPair : R → E) (weight : R → ℝ) : E → ℝ :=
  fun e => ∑ r ∈ carrier.filter (fun r => roundPair r = e), weight r

omit [Fintype E] in
/--
The fiber weight of an edge set `U` is the total weight of the seeds whose question pair lies in
`U`. This turns the current seed carrier into the edge-weighted game of Corollary 9.
-/
theorem _root_.Games.EdgeGame.feigeKilian_matchingWeight_fiberWeight
    {R : Type*} [DecidableEq R]
    (carrier : Finset R) (roundPair : R → E) (weight : R → ℝ) (U : Finset E) :
    matchingWeight (feigeKilian_fiberWeight carrier roundPair weight) U =
      ∑ r ∈ carrier.filter (fun r => roundPair r ∈ U), weight r := by
  classical
  let fiber : E → Finset R := fun e =>
    carrier.filter (fun r => roundPair r = e)
  have hpair : (↑U : Set E).PairwiseDisjoint fiber := by
    intro e he e' he' hne
    change Disjoint (fiber e) (fiber e')
    rw [Finset.disjoint_left]
    intro r hre hre'
    have heq : roundPair r = e := (Finset.mem_filter.mp hre).2
    have heq' : roundPair r = e' := (Finset.mem_filter.mp hre').2
    exact hne (heq.symm.trans heq')
  have hunion :
      U.biUnion fiber = carrier.filter (fun r => roundPair r ∈ U) := by
    ext r
    simp [fiber, and_comm]
  unfold matchingWeight feigeKilian_fiberWeight
  change (∑ e ∈ U, ∑ r ∈ fiber e, weight r) =
    ∑ r ∈ carrier.filter (fun r => roundPair r ∈ U), weight r
  rw [← hunion, Finset.sum_biUnion hpair]

omit [Fintype E] in
/--
The Corollary 9 failure bound for a finite seed carrier, obtained by applying the edge-weighted
bound to the fiber weight of the carrier.
-/
theorem _root_.Games.EdgeGame.feigeKilian_failureSlice_mass_bound_of_fiberWeight
    {R : Type*} [DecidableEq R]
    (carrier : Finset R) (roundPair : R → E)
    (border remainder M : Finset E) (weight : R → ℝ)
    {d : ℕ} {α : ℝ} (hd : 0 < d) (hα : 0 < α)
    (hMsub : M ⊆ remainder)
    (hlemma8 :
      matchingWeight (feigeKilian_fiberWeight carrier roundPair weight) (border ∪ remainder) ≤
        (d : ℝ) * α *
          matchingWeight (feigeKilian_fiberWeight carrier roundPair weight) M) :
    (∑ r ∈ carrier.filter
        (fun r => roundPair r ∈ (border ∪ remainder) \ M), weight r) ≤
      (1 - 1 / ((d : ℝ) * α)) *
        (∑ r ∈ carrier.filter
          (fun r => roundPair r ∈ border ∪ remainder), weight r) := by
  have hedge := feigeKilian_corollary9_failure_mass_bound
    (border := border) (remainder := remainder) (M := M)
    (w := feigeKilian_fiberWeight carrier roundPair weight)
    hd hα hMsub hlemma8
  calc
    (∑ r ∈ carrier.filter
        (fun r => roundPair r ∈ (border ∪ remainder) \ M), weight r) =
        matchingWeight (feigeKilian_fiberWeight carrier roundPair weight)
          ((border ∪ remainder) \ M) := by
      symm
      exact feigeKilian_matchingWeight_fiberWeight carrier roundPair weight
        ((border ∪ remainder) \ M)
    _ ≤ (1 - 1 / ((d : ℝ) * α)) *
        matchingWeight (feigeKilian_fiberWeight carrier roundPair weight)
          (border ∪ remainder) := hedge
    _ = (1 - 1 / ((d : ℝ) * α)) *
        (∑ r ∈ carrier.filter
          (fun r => roundPair r ∈ border ∪ remainder), weight r) := by
      rw [feigeKilian_matchingWeight_fiberWeight]

/-- The seeds whose round pairs lie in `aSets j` for every round `j` with `i < j < k`: the
seeds still in the `A` case just before round `k`. -/
def _root_.Games.EdgeGame.feigeKilian_survivorCarrier {R : Type*} {N : ℕ}
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets : Fin N → Finset E) (i k : Fin N) : Finset R :=
  carrier.filter (fun r =>
    ∀ j, i < j ∧ j < k → roundPair r j ∈ aSets j)

omit [Fintype E] in
lemma _root_.Games.EdgeGame.feigeKilian_survivorCarrier_update_of_le
    {R : Type*} [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets : Fin N → Finset E) (i k l : Fin N) (Anew : Finset E)
    (hlk : l ≤ k) :
    feigeKilian_survivorCarrier carrier roundPair (Function.update aSets k Anew) i l =
      feigeKilian_survivorCarrier carrier roundPair aSets i l := by
  ext r
  simp only [feigeKilian_survivorCarrier, Finset.mem_filter]
  constructor
  · rintro ⟨hr, hgood⟩
    refine ⟨hr, ?_⟩
    intro j hj
    have hjk : j ≠ k := by
      intro h
      subst k
      omega
    have hval := hgood j hj
    rw [Function.update_of_ne hjk] at hval
    exact hval
  · rintro ⟨hr, hgood⟩
    refine ⟨hr, ?_⟩
    intro j hj
    have hjk : j ≠ k := by
      intro h
      subst k
      omega
    have hval := hgood j hj
    rw [Function.update_of_ne hjk]
    exact hval

/-- The survivor sets in the proof of Theorem 1: the seeds whose round pairs lie in
`aSets j ∪ mSets j` for every round `j < k`. The index `k : Fin (N + 1)` counts the rounds already
played, so the initial and terminal sets live in one finite type while the question pairs remain
indexed by `Fin N`. -/
def _root_.Games.EdgeGame.feigeKilian_survivorPrefix {R : Type*} {N : ℕ}
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets mSets : Fin N → Finset E) (k : Fin (N + 1)) : Finset R :=
  carrier.filter (fun r =>
    ∀ j : Fin N, (j : ℕ) < k.val →
      roundPair r j ∈ aSets j ∪ mSets j)

omit [Fintype E] in
/-- The survivor sets start at the full carrier, and each round filters them by
`aSets k ∪ mSets k`. -/
lemma _root_.Games.EdgeGame.feigeKilian_survivorPrefix_recursion
    {R : Type*} {N : ℕ} [DecidableEq R]
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets mSets : Fin N → Finset E) :
    feigeKilian_survivorPrefix carrier roundPair aSets mSets 0 = carrier ∧
      ∀ k : Fin N,
        feigeKilian_survivorPrefix carrier roundPair aSets mSets (Fin.succ k) =
          (feigeKilian_survivorPrefix carrier roundPair aSets mSets (Fin.castSucc k)).filter
            (fun r => roundPair r k ∈ aSets k ∪ mSets k) := by
  constructor
  · ext r
    simp [feigeKilian_survivorPrefix]
  · intro k
    ext r
    simp only [feigeKilian_survivorPrefix, Finset.mem_filter]
    constructor
    · rintro ⟨hrcarrier, hgood⟩
      have hklt : (k : ℕ) < (Fin.succ k).val := by
        simp
      refine ⟨⟨hrcarrier, ?_⟩, hgood k hklt⟩
      intro j hj
      have hj' : (j : ℕ) < (k : ℕ) := by
        simpa using hj
      exact hgood j (lt_trans hj' (Nat.lt_succ_self _))
    · rintro ⟨⟨hrcarrier, hprior⟩, hcurrent⟩
      refine ⟨hrcarrier, ?_⟩
      intro j hj
      by_cases hjeq : j = k
      · simpa [hjeq] using hcurrent
      · have hle : (j : ℕ) ≤ (k : ℕ) := by
          apply Nat.le_of_lt_succ
          simpa using hj
        have hneval : (j : ℕ) ≠ (k : ℕ) := by
          intro h
          apply hjeq
          exact Fin.ext h
        have hjlt : (j : ℕ) < (k : ℕ) :=
          Nat.lt_of_le_of_ne hle hneval
        exact hprior j (by simpa using hjlt)

omit [Fintype E] in
/--
The local first-boundary mass inequality, obtained from the edge-weighted Lemma 8 bound applied to
the seed fibers of the survivor carrier.
-/
theorem _root_.Games.EdgeGame.feigeKilian_first_boundary_local_mass_bound
    {R : Type*} {N : ℕ} [DecidableEq R]
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets mSets : Fin N → Finset E)
    (borderSets remainderSets : Fin N → Finset E)
    (i : Fin N) (weight : R → ℝ)
    {d : ℕ} {α : ℝ} (hd : 0 < d) (hα : 0 < α)
    (hMsub : ∀ k, mSets k ⊆ remainderSets k)
    (hAdisj : ∀ k, Disjoint (aSets k) (borderSets k ∪ remainderSets k))
    (hsupport : ∀ k ∈ feigeKilian_futureRounds i, ∀ r ∈
        feigeKilian_survivorCarrier carrier roundPair aSets i k,
        roundPair r k ∈ aSets k ∪ (borderSets k ∪ remainderSets k))
    (hlemma8 : ∀ k ∈ feigeKilian_futureRounds i,
      matchingWeight
          (feigeKilian_fiberWeight
            (feigeKilian_survivorCarrier carrier roundPair aSets i k)
            (fun r => roundPair r k) weight)
          (borderSets k ∪ remainderSets k) ≤
        (d : ℝ) * α *
          matchingWeight
            (feigeKilian_fiberWeight
              (feigeKilian_survivorCarrier carrier roundPair aSets i k)
              (fun r => roundPair r k) weight)
            (mSets k)) :
    ∀ k ∈ feigeKilian_futureRounds i,
      (∑ r ∈ feigeKilian_firstBoundaryFailureSlice carrier roundPair aSets mSets i k,
        weight r) ≤
        (1 - 1 / ((d : ℝ) * α)) *
          ((∑ r ∈ feigeKilian_firstBoundaryFailureSlice
              carrier roundPair aSets mSets i k, weight r) +
            ∑ r ∈ feigeKilian_firstBoundaryMatchingSlice
              carrier roundPair aSets mSets i k, weight r) := by
  intro k hk
  have hik : i < k := (Finset.mem_filter.mp hk).2
  let survivor := feigeKilian_survivorCarrier carrier roundPair aSets i k
  let boundary := borderSets k ∪ remainderSets k
  let failure := feigeKilian_firstBoundaryFailureSlice
    carrier roundPair aSets mSets i k
  let matching := feigeKilian_firstBoundaryMatchingSlice
    carrier roundPair aSets mSets i k
  have hfailureEq :
      failure =
        survivor.filter (fun r => roundPair r k ∈ boundary \ mSets k) := by
    ext r
    constructor
    · intro hr
      have hf := Finset.mem_filter.mp hr
      have hsurvivor : r ∈ survivor := by
        simp only [survivor, feigeKilian_survivorCarrier, Finset.mem_filter]
        exact ⟨hf.1, hf.2.2.2⟩
      apply Finset.mem_filter.mpr
      refine ⟨hsurvivor, ?_⟩
      apply Finset.mem_sdiff.mpr
      constructor
      · have hs := hsupport k hk r hsurvivor
        rcases Finset.mem_union.mp hs with hA | hboundary
        · exact False.elim (hf.2.2.1 (Finset.mem_union.mpr (Or.inl hA)))
        · exact hboundary
      · intro hM
        exact hf.2.2.1 (Finset.mem_union.mpr (Or.inr hM))
    · intro hr
      have hp := Finset.mem_filter.mp hr
      have hs := Finset.mem_filter.mp hp.1
      have hb := Finset.mem_sdiff.mp hp.2
      apply Finset.mem_filter.mpr
      refine ⟨hs.1, hik, ?_, hs.2⟩
      intro hAM
      rcases Finset.mem_union.mp hAM with hA | hM
      · exact (Finset.disjoint_left.mp (hAdisj k)) hA hb.1
      · exact hb.2 hM
  have hmatchingEq :
      matching =
        survivor.filter (fun r => roundPair r k ∈ mSets k) := by
    ext r
    constructor
    · intro hr
      have hm := Finset.mem_filter.mp hr
      have hsurvivor : r ∈ survivor := by
        simp only [survivor, feigeKilian_survivorCarrier, Finset.mem_filter]
        exact ⟨hm.1, hm.2.2.2⟩
      exact Finset.mem_filter.mpr ⟨hsurvivor, hm.2.2.1⟩
    · intro hr
      have hp := Finset.mem_filter.mp hr
      have hs := Finset.mem_filter.mp hp.1
      apply Finset.mem_filter.mpr
      exact ⟨hs.1, hik, hp.2, hs.2⟩
  have hunion :
      failure ∪ matching =
        survivor.filter (fun r => roundPair r k ∈ boundary) := by
    ext r
    constructor
    · intro hr
      rcases Finset.mem_union.mp hr with hfail | hmatch
      · have hf := Finset.mem_filter.mp (hfailureEq ▸ hfail)
        exact Finset.mem_filter.mpr ⟨hf.1, Finset.mem_sdiff.mp hf.2 |>.1⟩
      · have hm := Finset.mem_filter.mp (hmatchingEq ▸ hmatch)
        exact Finset.mem_filter.mpr ⟨hm.1,
          Finset.mem_union.mpr (Or.inr (hMsub k hm.2))⟩
    · intro hr
      have hp := Finset.mem_filter.mp hr
      by_cases hm : roundPair r k ∈ mSets k
      · apply Finset.mem_union.mpr (Or.inr ?_)
        rw [hmatchingEq]
        exact Finset.mem_filter.mpr ⟨hp.1, hm⟩
      · apply Finset.mem_union.mpr (Or.inl ?_)
        rw [hfailureEq]
        exact Finset.mem_filter.mpr ⟨hp.1, Finset.mem_sdiff.mpr ⟨hp.2, hm⟩⟩
  have hdisj : Disjoint failure matching := by
    rw [hfailureEq, hmatchingEq, Finset.disjoint_left]
    intro r hf hm
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).2).2
      (Finset.mem_filter.mp hm).2
  have hsum :
      (∑ r ∈ failure, weight r) + ∑ r ∈ matching, weight r =
        ∑ r ∈ survivor.filter (fun r => roundPair r k ∈ boundary), weight r := by
    rw [← hunion, Finset.sum_union hdisj]
  have hbound := feigeKilian_failureSlice_mass_bound_of_fiberWeight
    (carrier := survivor) (roundPair := fun r => roundPair r k)
    (border := borderSets k) (remainder := remainderSets k) (M := mSets k)
    (weight := weight) hd hα (hMsub k) (hlemma8 k hk)
  calc
    (∑ r ∈ failure, weight r) ≤
        (1 - 1 / ((d : ℝ) * α)) *
          ((∑ r ∈ failure, weight r) + ∑ r ∈ matching, weight r) := by
      calc
        (∑ r ∈ failure, weight r) =
            ∑ r ∈ survivor.filter
              (fun r => roundPair r k ∈ boundary \ mSets k), weight r := by
          rw [hfailureEq]
        _ ≤ (1 - 1 / ((d : ℝ) * α)) *
            (∑ r ∈ survivor.filter
              (fun r => roundPair r k ∈ boundary), weight r) := by
          simpa [boundary] using hbound
        _ = (1 - 1 / ((d : ℝ) * α)) *
            ((∑ r ∈ failure, weight r) + ∑ r ∈ matching, weight r) := by
          rw [hsum]

/--
**Feige--Kilian, Corollary 9 (first-boundary aggregation).**  The failure slices and the
next-`M` slices at the possible first boundary rounds are disjoint and lie in the current
survivor carrier.  Summing the finite Corollary 9 bound over those slices gives the conditional
failure bound for the whole finite-horizon event.  The slices are given abstractly here;
`feigeKilian_first_boundary_slices` constructs them from the round-pair sequence.
-/
theorem _root_.Games.EdgeGame.feigeKilian_corollary9_first_boundary_mass_bound
    {R I : Type*} [DecidableEq R] [DecidableEq I]
    (carrier failureEvent : Finset R) (stages : Finset I)
    (failureSlices matchingSlices : I → Finset R)
    (weight : R → ℝ) (q : ℝ)
    (hweight : ∀ r ∈ carrier, 0 ≤ weight r)
    (hfailure : failureEvent ⊆ stages.biUnion failureSlices)
    (hdisjoint :
      (↑stages : Set I).PairwiseDisjoint
        (fun i => failureSlices i ∪ matchingSlices i))
    (hwithin : ∀ i ∈ stages, Disjoint (failureSlices i) (matchingSlices i))
    (hcover : ∀ i ∈ stages,
      failureSlices i ∪ matchingSlices i ⊆ carrier)
    (hlocal : ∀ i ∈ stages,
      (∑ r ∈ failureSlices i, weight r) ≤
        q * ((∑ r ∈ failureSlices i, weight r) +
          ∑ r ∈ matchingSlices i, weight r))
    (hq : 0 ≤ q) :
    (∑ r ∈ failureEvent, weight r) ≤ q * (∑ r ∈ carrier, weight r) := by
  classical
  have hpairFailure :
      (↑stages : Set I).PairwiseDisjoint failureSlices := by
    intro i hi j hj hij
    exact Finset.disjoint_of_subset_right Finset.subset_union_left
      (Finset.disjoint_of_subset_left Finset.subset_union_left
        (hdisjoint hi hj hij))
  have hfailureMass :
      (∑ r ∈ failureEvent, weight r) ≤
        ∑ r ∈ stages.biUnion failureSlices, weight r := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hfailure
    intro r hr hnot
    exact hweight r (by
      rcases Finset.mem_biUnion.mp hr with ⟨i, hi, hri⟩
      exact hcover i hi (Finset.mem_union.mpr (Or.inl hri)))
  have hfailureUnion :
      (∑ r ∈ stages.biUnion failureSlices, weight r) =
        ∑ i ∈ stages, ∑ r ∈ failureSlices i, weight r := by
    exact Finset.sum_biUnion hpairFailure
  have htotalSub :
      stages.biUnion (fun i => failureSlices i ∪ matchingSlices i) ⊆ carrier := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨i, hi, hri⟩
    exact hcover i hi hri
  have htotalMass :
      (∑ r ∈ stages.biUnion (fun i => failureSlices i ∪ matchingSlices i), weight r) ≤
        ∑ r ∈ carrier, weight r := by
    apply Finset.sum_le_sum_of_subset_of_nonneg htotalSub
    intro r hr hnot
    exact hweight r hr
  have htotalUnion :
      (∑ r ∈ stages.biUnion (fun i => failureSlices i ∪ matchingSlices i), weight r) =
        ∑ i ∈ stages,
          ((∑ r ∈ failureSlices i, weight r) +
            ∑ r ∈ matchingSlices i, weight r) := by
    rw [Finset.sum_biUnion hdisjoint]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_union (hwithin i hi)]
  have hlocalSum :
      (∑ i ∈ stages, ∑ r ∈ failureSlices i, weight r) ≤
        q * ∑ i ∈ stages,
          ((∑ r ∈ failureSlices i, weight r) +
            ∑ r ∈ matchingSlices i, weight r) := by
    calc
      (∑ i ∈ stages, ∑ r ∈ failureSlices i, weight r) ≤
          ∑ i ∈ stages, q * ((∑ r ∈ failureSlices i, weight r) +
            ∑ r ∈ matchingSlices i, weight r) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hlocal i hi
      _ = q * ∑ i ∈ stages,
          ((∑ r ∈ failureSlices i, weight r) +
            ∑ r ∈ matchingSlices i, weight r) := by
        rw [Finset.mul_sum]
  calc
    (∑ r ∈ failureEvent, weight r) ≤
        ∑ i ∈ stages, ∑ r ∈ failureSlices i, weight r := by
      rw [← hfailureUnion]
      exact hfailureMass
    _ ≤ q * ∑ i ∈ stages,
          ((∑ r ∈ failureSlices i, weight r) +
            ∑ r ∈ matchingSlices i, weight r) := hlocalSum
    _ = q * (∑ r ∈ stages.biUnion
          (fun i => failureSlices i ∪ matchingSlices i), weight r) := by
      rw [htotalUnion]
    _ ≤ q * (∑ r ∈ carrier, weight r) := by
      gcongr

omit [Fintype E] in
/--
**Feige--Kilian, Corollary 9 (finite-seed form).**  The finite-horizon event "fail before next
`M`" has mass at most the fraction `1 - 1 / (d * α)` of the current carrier.
-/
theorem _root_.Games.EdgeGame.feigeKilian_corollary9_finite_seed_failure_bound
    {R : Type*} {N : ℕ} [DecidableEq R]
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets mSets : Fin N → Finset E)
    (borderSets remainderSets : Fin N → Finset E)
    (i : Fin N) (weight : R → ℝ)
    {d : ℕ} {α : ℝ} (hd : 0 < d) (hα : 0 < α)
    (hweight : ∀ r ∈ carrier, 0 ≤ weight r)
    (hAM : ∀ k, Disjoint (aSets k) (mSets k))
    (hMsub : ∀ k, mSets k ⊆ remainderSets k)
    (hAdisj : ∀ k, Disjoint (aSets k) (borderSets k ∪ remainderSets k))
    (hsupport : ∀ k ∈ feigeKilian_futureRounds i, ∀ r ∈
        feigeKilian_survivorCarrier carrier roundPair aSets i k,
        roundPair r k ∈ aSets k ∪ (borderSets k ∪ remainderSets k))
    (hlemma8 : ∀ k ∈ feigeKilian_futureRounds i,
      matchingWeight
          (feigeKilian_fiberWeight
            (feigeKilian_survivorCarrier carrier roundPair aSets i k)
            (fun r => roundPair r k) weight)
          (borderSets k ∪ remainderSets k) ≤
        (d : ℝ) * α *
          matchingWeight
            (feigeKilian_fiberWeight
              (feigeKilian_survivorCarrier carrier roundPair aSets i k)
              (fun r => roundPair r k) weight)
            (mSets k))
    (hq : 0 ≤ 1 - 1 / ((d : ℝ) * α)) :
    (∑ r ∈ feigeKilian_failureBeforeNextM carrier roundPair aSets mSets i,
      weight r) ≤
      (1 - 1 / ((d : ℝ) * α)) * (∑ r ∈ carrier, weight r) := by
  have hpartition := feigeKilian_first_boundary_slices
    carrier roundPair aSets mSets i hAM
  rcases hpartition with ⟨hfail, hdisj, hwithin, hcover⟩
  have hlocal := feigeKilian_first_boundary_local_mass_bound
    carrier roundPair aSets mSets borderSets remainderSets i weight
    hd hα hMsub hAdisj hsupport hlemma8
  exact feigeKilian_corollary9_first_boundary_mass_bound
    (carrier := carrier)
    (failureEvent := feigeKilian_failureBeforeNextM carrier roundPair aSets mSets i)
    (stages := feigeKilian_futureRounds i)
    (failureSlices :=
      feigeKilian_firstBoundaryFailureSlice carrier roundPair aSets mSets i)
    (matchingSlices :=
      feigeKilian_firstBoundaryMatchingSlice carrier roundPair aSets mSets i)
    (weight := weight) (q := 1 - 1 / ((d : ℝ) * α))
    hweight hfail hdisj hwithin hcover hlocal hq

/-- **Feige--Kilian, proof of Theorem 1 (number of matching rounds).**  Let the survivor sets
decrease over rounds `0, ..., L`, shrink by a factor `s` at each matching round, and end nonempty.
Then `s ^ (number of matching rounds) ≤ |survivor 0|`, so the number of matching rounds is
logarithmically bounded by the initial carrier. -/
theorem _root_.Games.EdgeGame.feigeKilian_matching_round_count_bound
    {S : Type*} [DecidableEq S]
    (L s : ℕ) (survivor : ℕ → Finset S) (matchingRounds : Finset ℕ)
    (hMlt : ∀ j ∈ matchingRounds, j < L)
    (hmono : ∀ j, j < L → survivor (j + 1) ⊆ survivor j)
    (hshrink : ∀ j ∈ matchingRounds,
      s * (survivor (j + 1)).card ≤ (survivor j).card)
    (hfinal : (survivor L).Nonempty) :
    s ^ matchingRounds.card ≤ (survivor 0).card := by
  have hinvariant : ∀ j, j ≤ L →
      s ^ (matchingRounds.filter (fun k => k < j)).card * (survivor j).card ≤
        (survivor 0).card := by
    intro j hj
    induction j with
    | zero =>
        simp
    | succ j ih =>
        by_cases hmatch : j ∈ matchingRounds
        · have hfilter :
              matchingRounds.filter (fun k => k < j + 1) =
                insert j (matchingRounds.filter (fun k => k < j)) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hk, hklt⟩
              by_cases hkj : k = j
              · exact Or.inl hkj
              · exact Or.inr ⟨hk, by omega⟩
            · intro hk
              rcases hk with rfl | ⟨hk, hklt⟩
              · exact ⟨hmatch, by omega⟩
              · exact ⟨hk, by omega⟩
          have hnotmem :
              j ∉ matchingRounds.filter (fun k => k < j) := by
            simp
          rw [hfilter]
          simp [hnotmem, pow_succ]
          calc
            s ^ (matchingRounds.filter (fun k => k < j)).card *
                s * (survivor (j + 1)).card =
                s ^ (matchingRounds.filter (fun k => k < j)).card *
                  (s * (survivor (j + 1)).card) := by ring
            _ ≤ s ^ (matchingRounds.filter (fun k => k < j)).card *
                  (survivor j).card := by
              exact Nat.mul_le_mul_left _ (hshrink j hmatch)
            _ ≤ (survivor 0).card := ih (by omega)
        · have hfilter :
              matchingRounds.filter (fun k => k < j + 1) =
                matchingRounds.filter (fun k => k < j) := by
            ext k
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hk, hklt⟩
              by_cases hkj : k = j
              · subst k
                exact False.elim (hmatch hk)
              · exact ⟨hk, by omega⟩
            · rintro ⟨hk, hklt⟩
              exact ⟨hk, by omega⟩
          rw [hfilter]
          calc
            s ^ (matchingRounds.filter (fun k => k < j)).card *
                (survivor (j + 1)).card ≤
                s ^ (matchingRounds.filter (fun k => k < j)).card *
                  (survivor j).card := by
              exact Nat.mul_le_mul_left _ (Finset.card_le_card
                (hmono j (by omega)))
            _ ≤ (survivor 0).card := ih (by omega)
  have hL := hinvariant L (le_refl L)
  have hcard : 0 < (survivor L).card := Finset.card_pos.mpr hfinal
  have hpow :
      s ^ (matchingRounds.filter (fun k => k < L)).card ≤
        (survivor 0).card := by
    exact (Nat.le_mul_of_pos_right _ hcard).trans hL
  have hfilterL :
      matchingRounds.filter (fun k => k < L) = matchingRounds := by
    apply Finset.filter_eq_self.mpr
    intro k hk
    exact hMlt k hk
  rw [hfilterL] at hpow
  exact hpow

omit [Fintype E] in
/--
**Feige--Kilian, Corollary 9 (continuation mass).**  The first-boundary partition turns the
failure estimate into the complementary statement used in the induction over rounds: the seeds
which reach a next matching round or remain in `A` through the finite horizon retain at least
`1 / (d * α)` of the current carrier mass.
-/
lemma _root_.Games.EdgeGame.feigeKilian_first_boundary_continuation_mass_bound
    {R : Type*} {N : ℕ} [DecidableEq R]
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets mSets : Fin N → Finset E)
    (borderSets remainderSets : Fin N → Finset E)
    (i : Fin N) (weight : R → ℝ)
    {d : ℕ} {α : ℝ} (hd : 0 < d) (hα : 0 < α)
    (hweight : ∀ r ∈ carrier, 0 ≤ weight r)
    (hAM : ∀ k, Disjoint (aSets k) (mSets k))
    (hMsub : ∀ k, mSets k ⊆ remainderSets k)
    (hAdisj : ∀ k, Disjoint (aSets k) (borderSets k ∪ remainderSets k))
    (hsupport : ∀ k ∈ feigeKilian_futureRounds i, ∀ r ∈
        feigeKilian_survivorCarrier carrier roundPair aSets i k,
        roundPair r k ∈ aSets k ∪ (borderSets k ∪ remainderSets k))
    (hlemma8 : ∀ k ∈ feigeKilian_futureRounds i,
      matchingWeight
          (feigeKilian_fiberWeight
            (feigeKilian_survivorCarrier carrier roundPair aSets i k)
            (fun r => roundPair r k) weight)
          (borderSets k ∪ remainderSets k) ≤
        (d : ℝ) * α *
          matchingWeight
            (feigeKilian_fiberWeight
              (feigeKilian_survivorCarrier carrier roundPair aSets i k)
              (fun r => roundPair r k) weight)
            (mSets k))
    (hq : 0 ≤ 1 - 1 / ((d : ℝ) * α)) :
    1 / ((d : ℝ) * α) * (∑ r ∈ carrier, weight r) ≤
      ∑ r ∈ feigeKilian_matchingBeforeFailure carrier roundPair aSets mSets i ∪
        feigeKilian_terminalAEvent carrier roundPair aSets i, weight r := by
  let failure := feigeKilian_failureBeforeNextM carrier roundPair aSets mSets i
  let matching := feigeKilian_matchingBeforeFailure carrier roundPair aSets mSets i
  let terminal := feigeKilian_terminalAEvent carrier roundPair aSets i
  have hpartition := feigeKilian_first_boundary_partition
    carrier roundPair aSets mSets i hAM
  have hcarrier : carrier = failure ∪ matching ∪ terminal := by
    simpa [failure, matching, terminal] using hpartition.1
  have hfailure :
      (∑ r ∈ failure, weight r) ≤
        (1 - 1 / ((d : ℝ) * α)) * (∑ r ∈ carrier, weight r) := by
    simpa [failure] using
      (feigeKilian_corollary9_finite_seed_failure_bound
        (carrier := carrier) (roundPair := roundPair) (aSets := aSets)
        (mSets := mSets) (borderSets := borderSets) (remainderSets := remainderSets)
        (i := i) (weight := weight) hd hα hweight hAM hMsub hAdisj hsupport hlemma8 hq)
  have hdisjFailureContinuation : Disjoint failure (matching ∪ terminal) := by
    rw [Finset.disjoint_left]
    intro r hfail hr
    rcases Finset.mem_union.mp hr with hmatch | hterminal
    · exact (Finset.disjoint_left.mp hpartition.2.1) hfail hmatch
    · exact (Finset.disjoint_left.mp hpartition.2.2.1) hfail hterminal
  have hmass :
      (∑ r ∈ failure, weight r) +
          ∑ r ∈ matching ∪ terminal, weight r =
        ∑ r ∈ carrier, weight r := by
    calc
      (∑ r ∈ failure, weight r) +
          ∑ r ∈ matching ∪ terminal, weight r =
          ∑ r ∈ failure ∪ (matching ∪ terminal), weight r := by
        rw [Finset.sum_union hdisjFailureContinuation]
      _ = ∑ r ∈ (failure ∪ matching) ∪ terminal, weight r := by
        congr 1
        ext r
        simp [Finset.union_assoc]
      _ = ∑ r ∈ carrier, weight r := by
        rw [hcarrier]
  change 1 / ((d : ℝ) * α) * (∑ r ∈ carrier, weight r) ≤
    ∑ r ∈ matching ∪ terminal, weight r
  calc
    1 / ((d : ℝ) * α) * (∑ r ∈ carrier, weight r) =
        (∑ r ∈ carrier, weight r) -
          (1 - 1 / ((d : ℝ) * α)) * (∑ r ∈ carrier, weight r) := by
      ring
    _ ≤ (∑ r ∈ carrier, weight r) - (∑ r ∈ failure, weight r) := by
      linarith
    _ = ∑ r ∈ matching ∪ terminal, weight r := by
      linarith

/-- **Feige--Kilian, proof of Theorem 1 (epoch mass induction).**  If each matching epoch
retains a fraction `p ≥ 0` of the previous epoch's mass, then `K` epochs retain the factor `p ^ K`.
No independence between rounds is assumed. -/
lemma _root_.Games.EdgeGame.feigeKilian_epoch_mass_product_bound
    {R : Type*}
    (K : ℕ) (p : ℝ) (epochCarrier : ℕ → Finset R) (weight : R → ℝ)
    (hp : 0 ≤ p)
    (hstep : ∀ t, t < K →
      p * (∑ r ∈ epochCarrier t, weight r) ≤
        ∑ r ∈ epochCarrier (t + 1), weight r) :
    p ^ K * (∑ r ∈ epochCarrier 0, weight r) ≤
      ∑ r ∈ epochCarrier K, weight r := by
  induction K with
  | zero =>
      simp
  | succ K ih =>
      calc
        p ^ (K + 1) * (∑ r ∈ epochCarrier 0, weight r) =
            p * (p ^ K * (∑ r ∈ epochCarrier 0, weight r)) := by
              rw [pow_succ]
              ring
        _ ≤ p * (∑ r ∈ epochCarrier K, weight r) := by
              exact mul_le_mul_of_nonneg_left
                (ih (fun t ht => hstep t (lt_trans ht (Nat.lt_succ_self K)))) hp
        _ ≤ ∑ r ∈ epochCarrier (K + 1), weight r :=
              hstep K (Nat.lt_succ_self K)

/-- The support left after removing `A₀` and its border. -/
def _root_.Games.EdgeGame.edgeRemainder (G : EdgeGame X Y A B E) (S A₀ : Finset E) : Finset E :=
  S \ (A₀ ∪ edgeBoundary G S A₀)

theorem _root_.Games.EdgeGame.edgeBoundary_subset_sdiff
    (G : EdgeGame X Y A B E) (S A₀ : Finset E) :
    edgeBoundary G S A₀ ⊆ S \ A₀ := by
  intro e he
  exact Finset.mem_filter.mp he |>.1

theorem _root_.Games.EdgeGame.edgeBoundary_union_remainder
    (G : EdgeGame X Y A B E) (S A₀ : Finset E) :
    edgeBoundary G S A₀ ∪ edgeRemainder G S A₀ = S \ A₀ := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_union.mp he with heB | heC
    · exact edgeBoundary_subset_sdiff G S A₀ heB
    · have hC := Finset.mem_sdiff.mp heC
      refine Finset.mem_sdiff.mpr ⟨hC.1, ?_⟩
      intro heA
      exact hC.2 (Finset.mem_union.mpr (Or.inl heA))
  · intro he
    by_cases heB : e ∈ edgeBoundary G S A₀
    · exact Finset.mem_union.mpr (Or.inl heB)
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_sdiff.mpr
      refine ⟨(Finset.mem_sdiff.mp he).1, ?_⟩
      intro heAB
      rcases Finset.mem_union.mp heAB with heA | heB'
      · exact (Finset.mem_sdiff.mp he).2 heA
      · exact heB heB'

theorem _root_.Games.EdgeGame.edgeRemainder_subset_sdiff
    (G : EdgeGame X Y A B E) (S A₀ : Finset E) :
    edgeRemainder G S A₀ ⊆ S \ A₀ := by
  intro e he
  have he' : e ∈ S \ (A₀ ∪ edgeBoundary G S A₀) := by
    simpa [edgeRemainder] using he
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp he').1,
    fun heA => (Finset.mem_sdiff.mp he').2 (Finset.mem_union.mpr (Or.inl heA))⟩

omit [Fintype E] in
theorem _root_.Games.EdgeGame.matchingWeight_ge_of_mem
    (w : E → ℝ) (S T : Finset E) (hT : T ⊆ S)
    (hweight : ∀ e ∈ S, 0 ≤ w e) {μ : ℝ}
    (hmin : ∀ e ∈ S, μ ≤ w e) {e : E} (he : e ∈ T) :
    μ ≤ matchingWeight w T := by
  have hsingleton : ({e} : Finset E) ⊆ T := by
    intro e' he'
    have heeq : e' = e := by simpa using he'
    simpa [heeq] using he
  have hle : matchingWeight w ({e} : Finset E) ≤ matchingWeight w T := by
    unfold matchingWeight
    exact Finset.sum_le_sum_of_subset_of_nonneg hsingleton
      (by
        intro e' he'T _hne
        exact hweight e' (hT he'T))
  calc
    μ ≤ w e := hmin e (hT he)
    _ = matchingWeight w ({e} : Finset E) := by simp [matchingWeight]
    _ ≤ matchingWeight w T := hle

/-- Two strategies, one winning every edge of `U` and one winning every edge of a set `M` inside
the remainder `edgeRemainder G S U`, combine into one strategy winning `U ∪ M`. No endpoint of an
edge of `M` is an endpoint of an edge of `U`, so each prover can tell from its own question which
strategy to follow. In Feige--Kilian, `U = A` and `M` is the matching inside `C`. -/
theorem _root_.Games.EdgeGame.exists_strategy_wins_partition_union
    (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B]
    (S U M : Finset E)
    (σU σM : Strategy X Y A B)
    (hσU : ∀ e ∈ U, G.wins e (σU.1 (G.left e)) (σU.2 (G.right e)))
    (hσM : ∀ e ∈ M, G.wins e (σM.1 (G.left e)) (σM.2 (G.right e)))
    (hM : M ⊆ edgeRemainder G S U) :
    ∃ σ : Strategy X Y A B, ∀ e ∈ U ∪ M,
      G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)) := by
  classical
  have hleft_sep : ∀ e ∈ M, ¬∃ e' ∈ U, G.left e = G.left e' := by
    intro e heM hleft
    obtain ⟨e', he'U, heeq⟩ := hleft
    have heR := hM heM
    have heNotBoundary : e ∉ edgeBoundary G S U := by
      have heNotUnion : e ∉ U ∪ edgeBoundary G S U :=
        (Finset.mem_sdiff.mp heR).2
      intro heB
      exact heNotUnion (Finset.mem_union.mpr (Or.inr heB))
    apply heNotBoundary
    have heSU : e ∈ S \ U := edgeRemainder_subset_sdiff G S U heR
    exact Finset.mem_filter.mpr ⟨heSU, Or.inl ⟨e', he'U, heeq⟩⟩
  have hright_sep : ∀ e ∈ M, ¬∃ e' ∈ U, G.right e = G.right e' := by
    intro e heM hright
    obtain ⟨e', he'U, heeq⟩ := hright
    have heR := hM heM
    have heNotBoundary : e ∉ edgeBoundary G S U := by
      have heNotUnion : e ∉ U ∪ edgeBoundary G S U :=
        (Finset.mem_sdiff.mp heR).2
      intro heB
      exact heNotUnion (Finset.mem_union.mpr (Or.inr heB))
    apply heNotBoundary
    have heSU : e ∈ S \ U := edgeRemainder_subset_sdiff G S U heR
    exact Finset.mem_filter.mpr ⟨heSU, Or.inr ⟨e', he'U, heeq⟩⟩
  let σ : Strategy X Y A B :=
    (fun x => if h : ∃ e ∈ U, G.left e = x then σU.1 x else σM.1 x,
      fun y => if h : ∃ e ∈ U, G.right e = y then σU.2 y else σM.2 y)
  refine ⟨σ, ?_⟩
  intro e he
  rcases Finset.mem_union.mp he with heU | heM
  · have hleft : σ.1 (G.left e) = σU.1 (G.left e) := by
      simp only [σ]
      rw [dite_eq_left ⟨e, heU, rfl⟩]
    have hright : σ.2 (G.right e) = σU.2 (G.right e) := by
      simp only [σ]
      rw [dite_eq_left ⟨e, heU, rfl⟩]
    simpa [hleft, hright] using hσU e heU
  · have hleft : σ.1 (G.left e) = σM.1 (G.left e) := by
      simp only [σ]
      rw [dite_eq_right]
      intro h
      obtain ⟨e', he'U, heeq⟩ := h
      exact hleft_sep e heM ⟨e', he'U, heeq.symm⟩
    have hright : σ.2 (G.right e) = σM.2 (G.right e) := by
      simp only [σ]
      rw [dite_eq_right]
      intro h
      obtain ⟨e', he'U, heeq⟩ := h
      exact hright_sep e heM ⟨e', he'U, heeq.symm⟩
    simpa [hleft, hright] using hσM e heM

/-- Feige--Kilian, Lemma 7 in finite weighted form.  Starting from `A₀`, the iteration either
already has the required border-to-remainder mass ratio or adds the border.
The seed lower mass `μ` prevents more than `r` bad expansions when `β < μ * α^r`; the endpoint
degree bound controls the simultaneous cardinality growth by `2d`. -/
theorem _root_.Games.EdgeGame.exists_good_partition_of_mass
    (G : EdgeGame X Y A B E) (S : Finset E) {d : ℕ}
    (hd : 0 < d) (hleft : ∀ x, G.leftDegreeOn S x ≤ d)
    (hright : ∀ y, G.rightDegreeOn S y ≤ d)
    (w : E → ℝ) {α μ : ℝ} (halpha : 1 < α)
    (hweight : ∀ e ∈ S, 0 ≤ w e)
    (hmin : ∀ e ∈ S, μ ≤ w e)
    (A₀ : Finset E) (hA₀ : A₀ ⊆ S) {β : ℝ} (hβ : 0 ≤ β)
    (r : ℕ) (houtside : matchingWeight w (S \ A₀) ≤ β)
    (hbudget : β < μ * α ^ r) :
    ∃ A B C, A₀ ⊆ A ∧ A ⊆ S ∧
      A.card ≤ A₀.card * (2 * d) ^ r ∧
      B = edgeBoundary G S A ∧ C = edgeRemainder G S A ∧
      matchingWeight w (B ∪ C) ≤ α * matchingWeight w C := by
  induction r generalizing A₀ β with
  | zero =>
      by_cases hgood :
          matchingWeight w (edgeBoundary G S A₀ ∪ edgeRemainder G S A₀) ≤
            α * matchingWeight w (edgeRemainder G S A₀)
      · refine ⟨A₀, edgeBoundary G S A₀, edgeRemainder G S A₀,
          subset_rfl, hA₀, ?_, rfl, rfl, hgood⟩
        simp
      · have hSAempty : S \ A₀ = ∅ := by
          apply Finset.ext
          intro e
          constructor
          · intro he
            have hlower : μ ≤ matchingWeight w (S \ A₀) :=
              matchingWeight_ge_of_mem w S (S \ A₀)
                (Finset.sdiff_subset) hweight hmin he
            have hlt : matchingWeight w (S \ A₀) < μ := by
              have hbudget0 : β < μ := by simpa using hbudget
              exact lt_of_le_of_lt houtside hbudget0
            exact ((not_lt_of_ge hlower) hlt).elim
          · intro he
            simp at he
        have hBempty : edgeBoundary G S A₀ = ∅ := by
          apply Finset.ext
          intro e
          constructor
          · intro he
            have he' : e ∈ S \ A₀ := edgeBoundary_subset_sdiff G S A₀ he
            rw [hSAempty] at he'
            exact he'
          · intro he
            simp at he
        have hCempty : edgeRemainder G S A₀ = ∅ := by
          apply Finset.ext
          intro e
          constructor
          · intro he
            have he' : e ∈ S \ A₀ := edgeRemainder_subset_sdiff G S A₀ he
            rw [hSAempty] at he'
            exact he'
          · intro he
            simp at he
        have hgood' :
            matchingWeight w (edgeBoundary G S A₀ ∪ edgeRemainder G S A₀) ≤
              α * matchingWeight w (edgeRemainder G S A₀) := by
          simp [hBempty, hCempty, matchingWeight]
        exact False.elim (hgood hgood')
  | succ r ih =>
      by_cases hgood :
          matchingWeight w (edgeBoundary G S A₀ ∪ edgeRemainder G S A₀) ≤
            α * matchingWeight w (edgeRemainder G S A₀)
      · refine ⟨A₀, edgeBoundary G S A₀, edgeRemainder G S A₀,
          subset_rfl, hA₀, ?_, rfl, rfl, hgood⟩
        have hfactor : 1 ≤ 2 * d := by omega
        calc
          A₀.card = A₀.card * 1 := by simp
          _ ≤ A₀.card * (2 * d) ^ (Nat.succ r) := by
            exact Nat.mul_le_mul_left A₀.card (Nat.one_le_pow _ _ hfactor)
      · have hαpos : 0 < α := lt_trans zero_lt_one halpha
        have hβ' : 0 ≤ β / α := div_nonneg hβ hαpos.le
        have hA₁ : A₀ ∪ edgeBoundary G S A₀ ⊆ S := by
          apply Finset.union_subset hA₀
          exact (edgeBoundary_subset_sdiff G S A₀).trans (Finset.sdiff_subset)
        have houtside₁ :
            matchingWeight w (S \ (A₀ ∪ edgeBoundary G S A₀)) ≤ β / α := by
          have htotal :
              matchingWeight w (edgeBoundary G S A₀ ∪ edgeRemainder G S A₀) ≤ β := by
            rw [edgeBoundary_union_remainder G S A₀]
            exact houtside
          have hlt : α * matchingWeight w (edgeRemainder G S A₀) < β := by
            exact (lt_of_not_ge hgood).trans_le htotal
          have hlt' : matchingWeight w (edgeRemainder G S A₀) < β / α := by
            apply (lt_div_iff₀ hαpos).2
            simpa [mul_comm] using hlt
          simpa [edgeRemainder] using hlt'.le
        have hbudget₁ : β / α < μ * α ^ r := by
          apply (div_lt_iff₀ hαpos).2
          calc
            β < μ * α ^ (Nat.succ r) := hbudget
            _ = (μ * α ^ r) * α := by rw [pow_succ]; ring
        obtain ⟨A, B, C, hA₀A, hAS, hAcard, hB, hC, hgood'⟩ :=
          ih (A₀ ∪ edgeBoundary G S A₀) hA₁ hβ' houtside₁ hbudget₁
        refine ⟨A, B, C, Finset.subset_union_left.trans hA₀A, hAS, ?_, hB, hC,
          hgood'⟩
        have hA₁card :
            (A₀ ∪ edgeBoundary G S A₀).card ≤ A₀.card * d + A₀.card * d :=
          edge_union_boundary_card_le G S A₀ hleft hright hA₀
        have hfactor : 1 ≤ 2 * d := by omega
        calc
          A.card ≤ (A₀ ∪ edgeBoundary G S A₀).card * (2 * d) ^ r := hAcard
          _ ≤ (A₀.card * (2 * d)) * (2 * d) ^ r := by
            have hcard' :
                (A₀ ∪ edgeBoundary G S A₀).card ≤ A₀.card * (2 * d) := by
              calc
                (A₀ ∪ edgeBoundary G S A₀).card ≤ A₀.card * d + A₀.card * d := hA₁card
                _ = A₀.card * (2 * d) := by ring
            exact Nat.mul_le_mul_right _ hcard'
          _ = A₀.card * (2 * d) ^ (Nat.succ r) := by
            rw [pow_succ]
            ring

/-- **Feige--Kilian, Lemmas 7 and 8 (partition and common strategy).**  The good partition
from the weighted iteration is combined with the matching supplied by Lemma 8, and
`exists_strategy_wins_partition_union` merges the perfect strategy on `A` and the matching strategy
on `M` into one strategy winning `A ∪ M`. -/
theorem _root_.Games.EdgeGame.feigeKilian_exists_partition_matching_strategy
    (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B]
    (S : Finset E) {d : ℕ}
    (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn S x ≤ d)
    (hright : ∀ y, G.rightDegreeOn S y ≤ d)
    (w : E → ℝ) (hweight : ∀ e, 0 ≤ w e)
    {α μ β : ℝ} (halpha : 1 < α)
    (hmin : ∀ e ∈ S, μ ≤ w e)
    (A₀ : Finset E) (hA₀ : A₀ ⊆ S)
    (hβ : 0 ≤ β) (r : ℕ)
    (houtside : matchingWeight w (S \ A₀) ≤ β)
    (hbudget : β < μ * α ^ r)
    (q : ℕ)
    (hcardA₀ : A₀.card * (2 * d) ^ r ≤ q)
    (hsoft : ∀ U : Finset E, U ⊆ S → U.card ≤ q →
      ∃ σ : Strategy X Y A B, ∀ e ∈ U,
        G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))
    (hlocal : ∀ e ∈ S, ∃ a : A, ∃ b : B, G.accept e a b) :
    ∃ Aset Bset Cset Mset, ∃ σ : Strategy X Y A B,
      A₀ ⊆ Aset ∧ Aset ⊆ S ∧
      Aset.card ≤ A₀.card * (2 * d) ^ r ∧
      Bset = edgeBoundary G S Aset ∧ Cset = edgeRemainder G S Aset ∧
      matchingWeight w (Bset ∪ Cset) ≤ α * matchingWeight w Cset ∧
      Mset ⊆ Cset ∧ G.IsEdgeMatching Mset ∧
      matchingWeight w (Bset ∪ Cset) ≤ (d : ℝ) * α * matchingWeight w Mset ∧
      (∀ e ∈ Aset ∪ Mset,
        G.wins e (σ.1 (G.left e)) (σ.2 (G.right e))) := by
  have hweightS : ∀ e ∈ S, 0 ≤ w e := by
    intro e _he
    exact hweight e
  obtain ⟨Aset, Bset, Cset, hA₀A, hAS, hAcard, hB, hC, hgood⟩ :=
    exists_good_partition_of_mass G S hd hleft hright w halpha hweightS hmin A₀ hA₀ hβ r
      houtside hbudget
  obtain ⟨σA, hσA⟩ := hsoft Aset hAS (hAcard.trans hcardA₀)
  have hCsub : Cset ⊆ S := by
    rw [hC]
    exact (edgeRemainder_subset_sdiff G S Aset).trans Finset.sdiff_subset
  have hleftC : ∀ x, G.leftDegreeOn Cset x ≤ d := by
    intro x
    change (Cset.filter (fun e => G.left e = x)).card ≤ d
    calc
      (Cset.filter (fun e => G.left e = x)).card ≤
          (S.filter (fun e => G.left e = x)).card := by
            apply Finset.card_le_card
            intro e he
            exact Finset.mem_filter.mpr ⟨hCsub (Finset.mem_filter.mp he).1,
              (Finset.mem_filter.mp he).2⟩
      _ ≤ d := hleft x
  have hrightC : ∀ y, G.rightDegreeOn Cset y ≤ d := by
    intro y
    change (Cset.filter (fun e => G.right e = y)).card ≤ d
    calc
      (Cset.filter (fun e => G.right e = y)).card ≤
          (S.filter (fun e => G.right e = y)).card := by
            apply Finset.card_le_card
            intro e he
            exact Finset.mem_filter.mpr ⟨hCsub (Finset.mem_filter.mp he).1,
              (Finset.mem_filter.mp he).2⟩
      _ ≤ d := hright y
  have hlocalC : ∀ e ∈ Cset, ∃ a : A, ∃ b : B, G.accept e a b := by
    intro e he
    exact hlocal e (hCsub he)
  obtain ⟨Mset, σM, hMsub, hMmatch, hlemma8, hσM⟩ :=
    feigeKilian_lemma8_strategy_mass_bound G hd Bset Cset w hleftC hrightC hweight
      (le_of_lt (lt_trans zero_lt_one halpha)) hgood hlocalC
  have hMsubRemainder : Mset ⊆ edgeRemainder G S Aset := by
    rw [← hC]
    exact hMsub
  obtain ⟨σ, hσ⟩ :=
    exists_strategy_wins_partition_union G S Aset Mset σA σM hσA hσM hMsubRemainder
  exact ⟨Aset, Bset, Cset, Mset, σ, hA₀A, hAS, hAcard, hB, hC, hgood, hMsub, hMmatch,
    hlemma8, hσ⟩

/-- The finite support of one round induced by a current seed carrier. -/
def _root_.Games.EdgeGame.feigeKilian_roundSupport {R : Type*} {N : ℕ}
    (carrier : Finset R) (roundPair : R → Fin N → E) (k : Fin N) : Finset E :=
  carrier.image (fun r => roundPair r k)

/-- The unnormalized fiber mass of one round induced by a current seed carrier. -/
def _root_.Games.EdgeGame.feigeKilian_roundFiberWeight {R : Type*} {N : ℕ}
    (carrier : Finset R) (roundPair : R → Fin N → E) (k : Fin N)
    (weight : R → ℝ) : E → ℝ :=
  feigeKilian_fiberWeight carrier (fun r => roundPair r k) weight

/-- The proposition that `(Aset, Bset, Cset, Mset, σ)` is valid data for round `k`, relative to the
seeds `feigeKilian_survivorCarrier carrier roundPair aSets i k` with unit weights: `Aset` is a
subset of the round's support with at most `q` edges, `Bset` and `Cset` are its border and
remainder, the border/remainder mass ratio is at most `α`, `Mset ⊆ Cset` is a matching with
`w(Bset ∪ Cset) ≤ d α w(Mset)`, every edge of `Mset` has weight at most `|survivor| / q0`, and `σ`
wins every edge of `Aset ∪ Mset`. -/
def _root_.Games.EdgeGame.feigeKilian_fiberRoundData
    (G : EdgeGame X Y A B E) {R : Type*} {N : ℕ} [DecidableEq R]
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets : Fin N → Finset E) (i k : Fin N)
    (Aset Bset Cset Mset : Finset E) (σ : Strategy X Y A B)
    {d q q0 : ℕ} {α : ℝ} : Prop :=
  let survivor := feigeKilian_survivorCarrier carrier roundPair aSets i k
  let support := feigeKilian_roundSupport survivor roundPair k
  let w := feigeKilian_roundFiberWeight survivor roundPair k (fun _ => (1 : ℝ))
  Aset ⊆ support ∧
    Aset.card ≤ q ∧
    Bset = edgeBoundary G support Aset ∧
    Cset = edgeRemainder G support Aset ∧
    matchingWeight w (Bset ∪ Cset) ≤ α * matchingWeight w Cset ∧
    Mset ⊆ Cset ∧ G.IsEdgeMatching Mset ∧
    matchingWeight w (Bset ∪ Cset) ≤
      (d : ℝ) * α * matchingWeight w Mset ∧
    (∀ e ∈ Mset, (q0 : ℝ) * w e ≤ (survivor.card : ℝ)) ∧
    (∀ e ∈ Aset ∪ Mset,
      G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))

/-- **Feige--Kilian, proof of Theorem 1 (terminal case).**  A seed which remains in the
`A`-sets for every future round is won in every such round by the strategy selected for that round.
This is used to turn terminal seed mass into accepting transcripts. -/
theorem _root_.Games.EdgeGame.feigeKilian_terminalAEvent_round_wins
    (G : EdgeGame X Y A B E)
    {R : Type*} {N : ℕ} [Fintype R] [DecidableEq R]
    (roundPair : R → Fin N → E)
    (state : Finset R × Fin N)
    (aSets bSets cSets mSets :
      (Finset R × Fin N) → Fin N → Finset E)
    (strategies : (Finset R × Fin N) → Fin N → Strategy X Y A B)
    {d q q0 : ℕ} {α : ℝ}
    (hdata :
      ∀ k : Fin N, state.2 < k →
        @feigeKilian_fiberRoundData X Y A B E _ _ _ _ _ G R N _
          state.1 roundPair (aSets state) state.2 k
          (aSets state k) (bSets state k) (cSets state k) (mSets state k)
          (strategies state k) d q q0 α)
    {r : R}
    (hr : r ∈ feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2) :
    ∀ k : Fin N, state.2 < k →
      G.wins (roundPair r k)
        ((strategies state k).1 (G.left (roundPair r k)))
        ((strategies state k).2 (G.right (roundPair r k))) := by
  intro k hik
  have hround := hdata k hik
  rcases hround with ⟨_, _, _, _, _, _, _, _, _, hwin⟩
  have heA : roundPair r k ∈ aSets state k := by
    exact (Finset.mem_filter.mp hr).2 k hik
  exact hwin _ (Finset.mem_union.mpr (Or.inl heA))

/-- **Feige--Kilian, proof of Theorem 1 (partition for one state).**  The support and fiber
weight induced by one seed carrier admit the paper's `A/B/C/M` partition and one common strategy.
When the support is small, softness applies directly; otherwise a top-weight subset of the support
of size `q0` is the initial `A₀` for Lemma 7, and the bound on the carrier's cardinality gives the
iteration hypothesis. -/
theorem _root_.Games.EdgeGame.feigeKilian_exists_fiber_partition_matching_strategy
    (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B]
    {R : Type*} [Fintype R] [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (roundPair : R → Fin N → E) (k : Fin N)
    {d q q0 K : ℕ} (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn (Finset.univ : Finset E) x ≤ d)
    (hright : ∀ y, G.rightDegreeOn (Finset.univ : Finset E) y ≤ d)
    {α : ℝ} (halpha : 1 < α)
    (hcarrier : (carrier.card : ℝ) < α ^ K)
    (hqfactor : q0 * (2 * d) ^ K ≤ q)
    (hsoft : ∀ U : Finset E, U.card ≤ q →
      ∃ σ : Strategy X Y A B, ∀ e ∈ U,
        G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))
    (hlocal : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b) :
    ∃ Aset Bset Cset Mset, ∃ σ : Strategy X Y A B,
      Aset ⊆ feigeKilian_roundSupport carrier roundPair k ∧
      Aset.card ≤ q ∧
      Bset = edgeBoundary G (feigeKilian_roundSupport carrier roundPair k) Aset ∧
      Cset = edgeRemainder G (feigeKilian_roundSupport carrier roundPair k) Aset ∧
      matchingWeight (feigeKilian_roundFiberWeight carrier roundPair k (fun _ => (1 : ℝ)))
          (Bset ∪ Cset) ≤
        α * matchingWeight (feigeKilian_roundFiberWeight carrier roundPair k (fun _ => (1 : ℝ)))
          Cset ∧
      Mset ⊆ Cset ∧ G.IsEdgeMatching Mset ∧
      matchingWeight (feigeKilian_roundFiberWeight carrier roundPair k (fun _ => (1 : ℝ)))
          (Bset ∪ Cset) ≤
        (d : ℝ) * α *
      matchingWeight (feigeKilian_roundFiberWeight carrier roundPair k
            (fun _ => (1 : ℝ))) Mset ∧
      (∀ e ∈ Mset,
        (q0 : ℝ) *
            feigeKilian_roundFiberWeight carrier roundPair k (fun _ => (1 : ℝ)) e ≤
          (carrier.card : ℝ)) ∧
      (∀ e ∈ Aset ∪ Mset,
        G.wins e (σ.1 (G.left e)) (σ.2 (G.right e))) := by
  classical
  let S := feigeKilian_roundSupport carrier roundPair k
  let w := feigeKilian_roundFiberWeight carrier roundPair k (fun _ => (1 : ℝ))
  change ∃ Aset Bset Cset Mset, ∃ σ : Strategy X Y A B,
    Aset ⊆ S ∧ Aset.card ≤ q ∧
    Bset = edgeBoundary G S Aset ∧ Cset = edgeRemainder G S Aset ∧
    matchingWeight w (Bset ∪ Cset) ≤ α * matchingWeight w Cset ∧
    Mset ⊆ Cset ∧ G.IsEdgeMatching Mset ∧
    matchingWeight w (Bset ∪ Cset) ≤ (d : ℝ) * α * matchingWeight w Mset ∧
    (∀ e ∈ Mset,
      (q0 : ℝ) * w e ≤ (carrier.card : ℝ)) ∧
    (∀ e ∈ Aset ∪ Mset,
      G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))
  have hSsub : S ⊆ (Finset.univ : Finset E) := by
    intro e he
    simp
  have hw_nonneg : ∀ e, 0 ≤ w e := by
    intro e
    change 0 ≤ ∑ r ∈ carrier.filter (fun r => roundPair r k = e), (1 : ℝ)
    exact Finset.sum_nonneg fun r hr => by norm_num
  have hw_lower : ∀ e ∈ S, (1 : ℝ) ≤ w e := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨r, hr, hre⟩
    change (1 : ℝ) ≤ ∑ r' ∈ carrier.filter (fun r' => roundPair r' k = e), (1 : ℝ)
    have hsingleton : ({r} : Finset R) ⊆
        carrier.filter (fun r' => roundPair r' k = e) := by
      intro r' hr'
      have hrr' : r' = r := by simpa using hr'
      subst r'
      exact Finset.mem_filter.mpr ⟨hr, hre⟩
    calc
      (1 : ℝ) = ∑ r' ∈ ({r} : Finset R), (1 : ℝ) := by simp
      _ ≤ ∑ r' ∈ carrier.filter (fun r' => roundPair r' k = e), (1 : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsingleton
        intro r' _hr' _hne
        norm_num
  have hmass : matchingWeight w S = (carrier.card : ℝ) := by
    change matchingWeight
      (feigeKilian_fiberWeight carrier (fun r => roundPair r k) (fun _ => (1 : ℝ))) S =
      (carrier.card : ℝ)
    rw [feigeKilian_matchingWeight_fiberWeight]
    have hfilter : carrier.filter (fun r => roundPair r k ∈ S) = carrier := by
      apply Finset.filter_eq_self.mpr
      intro r hr
      exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
    rw [hfilter]
    simp
  have hleftS : ∀ x, G.leftDegreeOn S x ≤ d := by
    intro x
    change (S.filter (fun e => G.left e = x)).card ≤ d
    calc
      (S.filter (fun e => G.left e = x)).card ≤
          ((Finset.univ : Finset E).filter (fun e => G.left e = x)).card := by
            apply Finset.card_le_card
            intro e he
            exact Finset.mem_filter.mpr ⟨hSsub (Finset.mem_filter.mp he).1,
              (Finset.mem_filter.mp he).2⟩
      _ ≤ d := hleft x
  have hrightS : ∀ y, G.rightDegreeOn S y ≤ d := by
    intro y
    change (S.filter (fun e => G.right e = y)).card ≤ d
    calc
      (S.filter (fun e => G.right e = y)).card ≤
          ((Finset.univ : Finset E).filter (fun e => G.right e = y)).card := by
            apply Finset.card_le_card
            intro e he
            exact Finset.mem_filter.mpr ⟨hSsub (Finset.mem_filter.mp he).1,
              (Finset.mem_filter.mp he).2⟩
      _ ≤ d := hright y
  have hfactor : 1 ≤ 2 * d := by omega
  have hq0_le_q : q0 ≤ q := by
    calc
      q0 = q0 * 1 := by simp
      _ ≤ q0 * (2 * d) ^ K := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hfactor)
      _ ≤ q := hqfactor
  by_cases hsmall : S.card < q0
  · have hScard : S.card ≤ q := (Nat.le_of_lt hsmall).trans hq0_le_q
    obtain ⟨σ, hσ⟩ := hsoft S hScard
    have hBempty : edgeBoundary G S S = ∅ := by
      simp [edgeBoundary]
    have hCempty : edgeRemainder G S S = ∅ := by
      simp [edgeRemainder, edgeBoundary]
    refine ⟨S, ∅, ∅, ∅, σ, subset_rfl, hScard, hBempty.symm, hCempty.symm,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [matchingWeight]
    · simp
    · simp [IsEdgeMatching]
    · simp [matchingWeight]
    · intro e he
      simp at he
    · intro e he
      exact hσ e (by simpa using he)
  · have hlarge : q0 ≤ S.card := Nat.le_of_not_gt hsmall
    obtain ⟨A₀, hA₀S, hA₀card, hAtop⟩ := exists_top_weight_subset S w hlarge
    have hdiff_nonneg : 0 ≤ matchingWeight w (S \ A₀) := by
      unfold matchingWeight
      exact Finset.sum_nonneg fun e he => hw_nonneg e
    have hdiff_le : matchingWeight w (S \ A₀) ≤ matchingWeight w S := by
      unfold matchingWeight
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
        (fun e _he _hne => hw_nonneg e)
    have houtside : matchingWeight w (S \ A₀) ≤ (carrier.card : ℝ) := by
      calc
        matchingWeight w (S \ A₀) ≤ matchingWeight w S := hdiff_le
        _ = (carrier.card : ℝ) := hmass
    have hbudget : matchingWeight w (S \ A₀) < (1 : ℝ) * α ^ K := by
      calc
        matchingWeight w (S \ A₀) ≤ (carrier.card : ℝ) := houtside
        _ < α ^ K := hcarrier
        _ = (1 : ℝ) * α ^ K := by ring
    have hcardA₀ : A₀.card * (2 * d) ^ K ≤ q := by
      rw [hA₀card]
      exact hqfactor
    have hsoftS : ∀ U : Finset E, U ⊆ S → U.card ≤ q →
        ∃ σ : Strategy X Y A B, ∀ e ∈ U,
          G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)) := by
      intro U _hU hUcard
      exact hsoft U hUcard
    obtain ⟨Aset, Bset, Cset, Mset, σ, hA₀A, hAS, hAcard, hB, hC, hgood, hMsub,
        hMmatch, hlemma8, hσ⟩ :=
      feigeKilian_exists_partition_matching_strategy G S hd hleftS hrightS w hw_nonneg
        (α := α) (μ := (1 : ℝ)) (β := matchingWeight w (S \ A₀)) halpha hw_lower A₀ hA₀S
        hdiff_nonneg K le_rfl hbudget q hcardA₀ hsoftS
        (fun e _he => hlocal e)
    have hAcardQ : Aset.card ≤ q := hAcard.trans hcardA₀
    have hMsubSdiffA₀ : Mset ⊆ S \ A₀ := by
      intro e he
      have heC : e ∈ Cset := hMsub he
      rw [hC] at heC
      have heSdiffA : e ∈ S \ Aset := edgeRemainder_subset_sdiff G S Aset heC
      have heSdiffA' := Finset.mem_sdiff.mp heSdiffA
      exact Finset.mem_sdiff.mpr ⟨heSdiffA'.1, fun heA₀ => heSdiffA'.2 (hA₀A heA₀)⟩
    have hA₀mass : matchingWeight w A₀ ≤ matchingWeight w S := by
      unfold matchingWeight
      exact Finset.sum_le_sum_of_subset_of_nonneg hA₀S
        (fun e _he _hne => hw_nonneg e)
    have hMcap : ∀ e ∈ Mset, (q0 : ℝ) * w e ≤ (carrier.card : ℝ) := by
      intro e he
      have htop : ∀ a ∈ A₀, w e ≤ w a := by
        intro a ha
        exact hAtop a ha e (hMsubSdiffA₀ he)
      have hsum : (∑ a ∈ A₀, w e) ≤ ∑ a ∈ A₀, w a := by
        exact Finset.sum_le_sum fun a ha => htop a ha
      have hq0 : (q0 : ℝ) * w e ≤ matchingWeight w A₀ := by
        calc
          (q0 : ℝ) * w e = (A₀.card : ℝ) * w e := by rw [hA₀card]
          _ = ∑ a ∈ A₀, w e := by simp
          _ ≤ ∑ a ∈ A₀, w a := hsum
          _ = matchingWeight w A₀ := by rfl
      exact hq0.trans (hA₀mass.trans_eq hmass)
    exact ⟨Aset, Bset, Cset, Mset, σ, hAS, hAcardQ, hB, hC, hgood, hMsub, hMmatch,
      hlemma8, (by simpa [S, w] using hMcap), hσ⟩

/-- **Feige--Kilian, proof of Theorem 1 (recursive schedule for one state).**  The fiber
partitions are constructed in increasing round order.  At round `k`,
`feigeKilian_exists_fiber_partition_matching_strategy` is applied to the seeds surviving the
previously selected `A`-sets, so the resulting schedule has the conditioning required by
Corollary 9. -/
theorem _root_.Games.EdgeGame.feigeKilian_exists_recursive_fiber_schedule
    (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B]
    {R : Type*} [Fintype R] [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (roundPair : R → Fin N → E) (i : Fin N)
    {d q q0 K : ℕ} (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn (Finset.univ : Finset E) x ≤ d)
    (hright : ∀ y, G.rightDegreeOn (Finset.univ : Finset E) y ≤ d)
    {α : ℝ} (halpha : 1 < α)
    (hcarrier : (carrier.card : ℝ) < α ^ K)
    (hqfactor : q0 * (2 * d) ^ K ≤ q)
    (hsoft : ∀ U : Finset E, U.card ≤ q →
      ∃ σ : Strategy X Y A B, ∀ e ∈ U,
        G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))
    (hlocal : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b) :
    ∃ (aSets bSets cSets mSets : Fin N → Finset E)
      (strategies : Fin N → Strategy X Y A B),
      (∀ k : Fin N, i < k →
        feigeKilian_fiberRoundData (d := d) (q := q) (q0 := q0) (α := α)
          G carrier roundPair aSets i k
          (aSets k) (bSets k) (cSets k) (mSets k) (strategies k)) ∧
      (∀ k : Fin N, ¬i < k →
        aSets k = ∅ ∧ bSets k = ∅ ∧ cSets k = ∅ ∧ mSets k = ∅) := by
  classical
  have hlocalData :
      ∀ (aSets : Fin N → Finset E) (k : Fin N),
        ∃ Aset Bset Cset Mset, ∃ σ : Strategy X Y A B,
          feigeKilian_fiberRoundData (d := d) (q := q) (q0 := q0) (α := α)
            G carrier roundPair aSets i k Aset Bset Cset Mset σ := by
    intro aSets k
    let survivor := feigeKilian_survivorCarrier carrier roundPair aSets i k
    have hsurvivor_sub : survivor ⊆ carrier := by
      exact Finset.filter_subset _ _
    have hsurvivor_card : (survivor.card : ℝ) < α ^ K := by
      have hcardNat : survivor.card ≤ carrier.card := Finset.card_le_card hsurvivor_sub
      have hcardReal : (survivor.card : ℝ) ≤ (carrier.card : ℝ) := by
        exact_mod_cast hcardNat
      exact hcardReal.trans_lt hcarrier
    obtain ⟨Aset, Bset, Cset, Mset, σ, hA, hAcard, hB, hC, hgood, hMsub, hMmatch,
        hlemma8, hcap, hσ⟩ :=
      feigeKilian_exists_fiber_partition_matching_strategy
        G survivor roundPair k hd hleft hright halpha hsurvivor_card hqfactor hsoft hlocal
    refine ⟨Aset, Bset, Cset, Mset, σ, ?_⟩
    simpa [feigeKilian_fiberRoundData, survivor] using
      (show
        Aset ⊆ feigeKilian_roundSupport survivor roundPair k ∧
          Aset.card ≤ q ∧
          Bset = edgeBoundary G (feigeKilian_roundSupport survivor roundPair k) Aset ∧
          Cset = edgeRemainder G (feigeKilian_roundSupport survivor roundPair k) Aset ∧
          matchingWeight
              (feigeKilian_roundFiberWeight survivor roundPair k (fun _ => (1 : ℝ)))
              (Bset ∪ Cset) ≤
            α * matchingWeight
              (feigeKilian_roundFiberWeight survivor roundPair k (fun _ => (1 : ℝ))) Cset ∧
          Mset ⊆ Cset ∧ G.IsEdgeMatching Mset ∧
          matchingWeight
              (feigeKilian_roundFiberWeight survivor roundPair k (fun _ => (1 : ℝ)))
              (Bset ∪ Cset) ≤
              (d : ℝ) * α * matchingWeight
              (feigeKilian_roundFiberWeight survivor roundPair k (fun _ => (1 : ℝ))) Mset ∧
          (∀ e ∈ Mset,
            (q0 : ℝ) * feigeKilian_roundFiberWeight survivor roundPair k (fun _ => (1 : ℝ)) e ≤
              (survivor.card : ℝ)) ∧
          (∀ e ∈ Aset ∪ Mset,
            G.wins e (σ.1 (G.left e)) (σ.2 (G.right e))) from
        ⟨hA, hAcard, hB, hC, hgood, hMsub, hMmatch, hlemma8, hcap, hσ⟩)
  have hbuild :
      ∀ n : ℕ,
        ∃ (aSets bSets cSets mSets : Fin N → Finset E)
          (strategies : Fin N → Strategy X Y A B),
          (∀ k : Fin N, k.val < n → i < k →
            feigeKilian_fiberRoundData (d := d) (q := q) (q0 := q0) (α := α)
              G carrier roundPair aSets i k
              (aSets k) (bSets k) (cSets k) (mSets k) (strategies k)) ∧
          (∀ k : Fin N, ¬i < k →
            aSets k = ∅ ∧ bSets k = ∅ ∧ cSets k = ∅ ∧ mSets k = ∅) := by
    intro n
    induction n with
    | zero =>
        let σ₀ : Strategy X Y A B :=
          (fun _ => Classical.choice (inferInstance : Nonempty A),
            fun _ => Classical.choice (inferInstance : Nonempty B))
        refine ⟨(fun _ => ∅), (fun _ => ∅), (fun _ => ∅), (fun _ => ∅),
          (fun _ => σ₀), ?_, ?_⟩
        intro k hk
        omega
        · intro k hk
          simp
    | succ n ih =>
        obtain ⟨aSets, bSets, cSets, mSets, strategies, hprefix, hzero⟩ := ih
        by_cases hn : n < N
        · let k : Fin N := ⟨n, hn⟩
          by_cases hik : i < k
          · obtain ⟨Anew, Bnew, Cnew, Mnew, σnew, hnew⟩ := hlocalData aSets k
            let aSets' := Function.update aSets k Anew
            let bSets' := Function.update bSets k Bnew
            let cSets' := Function.update cSets k Cnew
            let mSets' := Function.update mSets k Mnew
            let strategies' := Function.update strategies k σnew
            refine ⟨aSets', bSets', cSets', mSets', strategies', ?_, ?_⟩
            · intro l hl hil
              by_cases h_lk : l = k
              · subst l
                have hsurvivor := feigeKilian_survivorCarrier_update_of_le
                  carrier roundPair aSets i k k Anew (le_refl k)
                simpa [feigeKilian_fiberRoundData, aSets', bSets', cSets', mSets', strategies',
                  hsurvivor] using hnew
              · have hval_ne : l.val ≠ n := by
                  intro hval
                  apply h_lk
                  apply Fin.ext
                  simpa [k] using hval
                have hlt : l.val < n := by
                  have hle : l.val ≤ n := by omega
                  exact Nat.lt_of_le_of_ne hle hval_ne
                have hle : l ≤ k :=
                  Fin.le_iff_val_le_val.mpr (by simpa [k] using Nat.le_of_lt hlt)
                have hsurvivor := feigeKilian_survivorCarrier_update_of_le
                  carrier roundPair aSets i k l Anew hle
                have ha : aSets' l = aSets l := by
                  dsimp [aSets']
                  exact Function.update_of_ne h_lk Anew aSets
                have hb : bSets' l = bSets l := by
                  dsimp [bSets']
                  exact Function.update_of_ne h_lk Bnew bSets
                have hc : cSets' l = cSets l := by
                  dsimp [cSets']
                  exact Function.update_of_ne h_lk Cnew cSets
                have hm : mSets' l = mSets l := by
                  dsimp [mSets']
                  exact Function.update_of_ne h_lk Mnew mSets
                have hs : strategies' l = strategies l := by
                  dsimp [strategies']
                  exact Function.update_of_ne h_lk σnew strategies
                have hprev := hprefix l hlt hil
                simpa [feigeKilian_fiberRoundData, aSets', ha, hb, hc, hm, hs, hsurvivor] using hprev
            · intro l hnot
              have h_lk : l ≠ k := by
                intro h_eq
                subst l
                exact hnot hik
              have hzeroPrev := hzero l hnot
              have ha : aSets' l = aSets l := by
                dsimp [aSets']
                exact Function.update_of_ne h_lk Anew aSets
              have hb : bSets' l = bSets l := by
                dsimp [bSets']
                exact Function.update_of_ne h_lk Bnew bSets
              have hc : cSets' l = cSets l := by
                dsimp [cSets']
                exact Function.update_of_ne h_lk Cnew cSets
              have hm : mSets' l = mSets l := by
                dsimp [mSets']
                exact Function.update_of_ne h_lk Mnew mSets
              exact ⟨ha.trans hzeroPrev.1, hb.trans hzeroPrev.2.1,
                hc.trans hzeroPrev.2.2.1, hm.trans hzeroPrev.2.2.2⟩
          · refine ⟨aSets, bSets, cSets, mSets, strategies, ?_, hzero⟩
            intro l hl hil
            have hval_ne : l.val ≠ n := by
              intro hval
              have hl_eq : l = k := by
                apply Fin.ext
                simpa [k] using hval
              exact hik (by simpa [hl_eq] using hil)
            have hlt : l.val < n := by
              have hle : l.val ≤ n := by omega
              exact Nat.lt_of_le_of_ne hle hval_ne
            exact hprefix l hlt hil
        · refine ⟨aSets, bSets, cSets, mSets, strategies, ?_, hzero⟩
          intro l hl hil
          have hlt : l.val < n := by omega
          exact hprefix l hlt hil
  obtain ⟨aSets, bSets, cSets, mSets, strategies, hprefix, hzero⟩ := hbuild N
  refine ⟨aSets, bSets, cSets, mSets, strategies, ?_, hzero⟩
  intro k hik
  exact hprefix k (by omega) hik

/-- The fiber data of a recursive schedule give the first-boundary hypotheses of Corollary 9:
the partition and remainder equations and the fiber mass bound, transported to each round. -/
theorem _root_.Games.EdgeGame.feigeKilian_recursive_schedule_first_boundary_data
    (G : EdgeGame X Y A B E) {R : Type*} [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (roundPair : R → Fin N → E)
    (aSets bSets cSets mSets : Fin N → Finset E)
    (strategies : Fin N → Strategy X Y A B) (i : Fin N)
    {d q : ℕ} {α : ℝ}
    (hschedule : ∀ k : Fin N, i < k →
      feigeKilian_fiberRoundData (d := d) (q := q) (q0 := q0) (α := α)
        G carrier roundPair aSets i k
        (aSets k) (bSets k) (cSets k) (mSets k) (strategies k))
    (hzero : ∀ k : Fin N, ¬i < k →
      aSets k = ∅ ∧ bSets k = ∅ ∧ cSets k = ∅ ∧ mSets k = ∅) :
    (∀ k, Disjoint (aSets k) (mSets k)) ∧
      (∀ k, mSets k ⊆ cSets k) ∧
      (∀ k, Disjoint (aSets k) (bSets k ∪ cSets k)) ∧
      (∀ k ∈ feigeKilian_futureRounds i, ∀ r ∈
        feigeKilian_survivorCarrier carrier roundPair aSets i k,
        roundPair r k ∈ aSets k ∪ (bSets k ∪ cSets k)) ∧
      (∀ k ∈ feigeKilian_futureRounds i,
        matchingWeight
            (feigeKilian_roundFiberWeight
              (feigeKilian_survivorCarrier carrier roundPair aSets i k)
              roundPair k (fun _ => (1 : ℝ)))
            (bSets k ∪ cSets k) ≤
          (d : ℝ) * α *
            matchingWeight
              (feigeKilian_roundFiberWeight
                (feigeKilian_survivorCarrier carrier roundPair aSets i k)
                roundPair k (fun _ => (1 : ℝ)))
              (mSets k)) := by
  have hdata_at : ∀ k : Fin N, i < k →
      aSets k ⊆ feigeKilian_roundSupport
          (feigeKilian_survivorCarrier carrier roundPair aSets i k) roundPair k ∧
        bSets k = edgeBoundary G
          (feigeKilian_roundSupport
            (feigeKilian_survivorCarrier carrier roundPair aSets i k) roundPair k) (aSets k) ∧
        cSets k = edgeRemainder G
          (feigeKilian_roundSupport
            (feigeKilian_survivorCarrier carrier roundPair aSets i k) roundPair k) (aSets k) ∧
        mSets k ⊆ cSets k ∧
        matchingWeight
            (feigeKilian_roundFiberWeight
              (feigeKilian_survivorCarrier carrier roundPair aSets i k)
              roundPair k (fun _ => (1 : ℝ)))
            (bSets k ∪ cSets k) ≤
          (d : ℝ) * α *
            matchingWeight
              (feigeKilian_roundFiberWeight
                (feigeKilian_survivorCarrier carrier roundPair aSets i k)
                roundPair k (fun _ => (1 : ℝ)))
              (mSets k) := by
    intro k hk
    have hdata := hschedule k hk
    dsimp [feigeKilian_fiberRoundData] at hdata
    rcases hdata with
      ⟨hA, _hcard, hB, hC, _hgood, hMsub, _hmatch, hlemma8, _hcap, _hσ⟩
    exact ⟨hA, hB, hC, hMsub, hlemma8⟩
  have hAM : ∀ k, Disjoint (aSets k) (mSets k) := by
    intro k
    by_cases hk : i < k
    · rcases hdata_at k hk with ⟨_hA, _hB, hC, hMsub, _hlemma8⟩
      apply Finset.disjoint_left.mpr
      intro e heA heM
      have heC : e ∈ cSets k := hMsub heM
      rw [hC] at heC
      exact (Finset.mem_sdiff.mp
        (edgeRemainder_subset_sdiff G _ _ heC)).2 heA
    · rcases hzero k hk with ⟨hA, _hB, _hC, hM⟩
      simp [hA, hM]
  have hMsub' : ∀ k, mSets k ⊆ cSets k := by
    intro k
    by_cases hk : i < k
    · exact (hdata_at k hk).2.2.2.1
    · rcases hzero k hk with ⟨_hA, _hB, hC, hM⟩
      simp [hM, hC]
  have hAdisj : ∀ k, Disjoint (aSets k) (bSets k ∪ cSets k) := by
    intro k
    by_cases hk : i < k
    · rcases hdata_at k hk with ⟨_hA, hB, hC, _hMsub, _hlemma8⟩
      apply Finset.disjoint_left.mpr
      intro e heA heBC
      rcases Finset.mem_union.mp heBC with heB | heC
      · rw [hB] at heB
        exact (Finset.mem_sdiff.mp
          (edgeBoundary_subset_sdiff G _ _ heB)).2 heA
      · rw [hC] at heC
        exact (Finset.mem_sdiff.mp
          (edgeRemainder_subset_sdiff G _ _ heC)).2 heA
    · rcases hzero k hk with ⟨hA, hB, hC, _hM⟩
      simp [hA, hB, hC]
  have hsupport : ∀ k ∈ feigeKilian_futureRounds i, ∀ r ∈
      feigeKilian_survivorCarrier carrier roundPair aSets i k,
      roundPair r k ∈ aSets k ∪ (bSets k ∪ cSets k) := by
    intro k hk r hr
    have hik : i < k := (Finset.mem_filter.mp hk).2
    rcases hdata_at k hik with ⟨hA, hB, hC, _hMsub, _hlemma8⟩
    have heS : roundPair r k ∈
        feigeKilian_roundSupport
          (feigeKilian_survivorCarrier carrier roundPair aSets i k) roundPair k := by
      exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
    by_cases heA : roundPair r k ∈ aSets k
    · exact Finset.mem_union.mpr (Or.inl heA)
    · apply Finset.mem_union.mpr
      right
      have heDiff : roundPair r k ∈
          feigeKilian_roundSupport
              (feigeKilian_survivorCarrier carrier roundPair aSets i k) roundPair k \ aSets k :=
        Finset.mem_sdiff.mpr ⟨heS, heA⟩
      rw [hB, hC, edgeBoundary_union_remainder]
      exact heDiff
  have hlemma8 : ∀ k ∈ feigeKilian_futureRounds i,
      matchingWeight
          (feigeKilian_roundFiberWeight
            (feigeKilian_survivorCarrier carrier roundPair aSets i k)
            roundPair k (fun _ => (1 : ℝ)))
          (bSets k ∪ cSets k) ≤
        (d : ℝ) * α *
          matchingWeight
            (feigeKilian_roundFiberWeight
              (feigeKilian_survivorCarrier carrier roundPair aSets i k)
              roundPair k (fun _ => (1 : ℝ)))
            (mSets k) := by
    intro k hk
    exact (hdata_at k (Finset.mem_filter.mp hk).2).2.2.2.2
  exact ⟨hAM, hMsub', hAdisj, hsupport, hlemma8⟩

/-- **Feige--Kilian, Corollary 9 (recursive schedule, unit weight).**  A recursively
conditioned schedule for one state supplies the first-boundary partition for unit seed weight, so
the Corollary 9 aggregation gives the corresponding count bound.  Only unit seed weight is
treated, because the selector `feigeKilian_exists_fiber_partition_matching_strategy` constructs
unit fiber weights. -/
theorem _root_.Games.EdgeGame.feigeKilian_exists_recursive_corollary9_unit_bound
    (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B]
    {R : Type*} [Fintype R] [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (roundPair : R → Fin N → E) (i : Fin N)
    {d q q0 K : ℕ} (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn (Finset.univ : Finset E) x ≤ d)
    (hright : ∀ y, G.rightDegreeOn (Finset.univ : Finset E) y ≤ d)
    {α : ℝ} (halpha : 1 < α)
    (hcarrier : (carrier.card : ℝ) < α ^ K)
    (hqfactor : q0 * (2 * d) ^ K ≤ q)
    (hsoft : ∀ U : Finset E, U.card ≤ q →
      ∃ σ : Strategy X Y A B, ∀ e ∈ U,
        G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))
    (hlocal : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b)
    (hq : 0 ≤ 1 - 1 / ((d : ℝ) * α)) :
    ∃ (aSets bSets cSets mSets : Fin N → Finset E)
      (strategies : Fin N → Strategy X Y A B),
      (∀ k : Fin N, i < k →
        feigeKilian_fiberRoundData (d := d) (q := q) (q0 := q0) (α := α)
          G carrier roundPair aSets i k
          (aSets k) (bSets k) (cSets k) (mSets k) (strategies k)) ∧
      (∀ k : Fin N, ¬i < k →
        aSets k = ∅ ∧ bSets k = ∅ ∧ cSets k = ∅ ∧ mSets k = ∅) ∧
      ((feigeKilian_failureBeforeNextM carrier roundPair aSets mSets i).card : ℝ) ≤
        (1 - 1 / ((d : ℝ) * α)) * (carrier.card : ℝ) := by
  have hα : 0 < α := lt_trans zero_lt_one halpha
  obtain ⟨aSets, bSets, cSets, mSets, strategies, hschedule, hzero⟩ :=
    feigeKilian_exists_recursive_fiber_schedule
      G carrier roundPair i hd hleft hright halpha hcarrier hqfactor hsoft hlocal
  obtain ⟨hAM, hMsub, hAdisj, hsupport, hlemma8⟩ :=
    feigeKilian_recursive_schedule_first_boundary_data
      G carrier roundPair aSets bSets cSets mSets strategies i hschedule hzero
  have hbound := feigeKilian_corollary9_finite_seed_failure_bound
    (carrier := carrier) (roundPair := roundPair) (aSets := aSets) (mSets := mSets)
      (borderSets := bSets) (remainderSets := cSets) (i := i)
      (weight := fun _ => (1 : ℝ)) hd hα (by
        intro r _hr
        norm_num) hAM hMsub hAdisj hsupport hlemma8 hq
  exact ⟨aSets, bSets, cSets, mSets, strategies, hschedule, hzero, by simpa using hbound⟩

/-- The paper's conditional probability statement for one adaptive state, in unit-seed form: the
continuation inequality of `feigeKilian_first_boundary_continuation_mass_bound`, with the common
denominator `carrier.card` cancelled, for a recursively constructed schedule. -/
theorem _root_.Games.EdgeGame.feigeKilian_exists_recursive_continuation_unit_bound
    (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B]
    {R : Type*} [Fintype R] [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (roundPair : R → Fin N → E) (i : Fin N)
    {d q q0 K : ℕ} (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn (Finset.univ : Finset E) x ≤ d)
    (hright : ∀ y, G.rightDegreeOn (Finset.univ : Finset E) y ≤ d)
    {α : ℝ} (halpha : 1 < α)
    (hcarrier : (carrier.card : ℝ) < α ^ K)
    (hqfactor : q0 * (2 * d) ^ K ≤ q)
    (hsoft : ∀ U : Finset E, U.card ≤ q →
      ∃ σ : Strategy X Y A B, ∀ e ∈ U,
        G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))
    (hlocal : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b)
    (hq : 0 ≤ 1 - 1 / ((d : ℝ) * α)) :
    ∃ (aSets bSets cSets mSets : Fin N → Finset E)
      (strategies : Fin N → Strategy X Y A B),
      (∀ k : Fin N, i < k →
      feigeKilian_fiberRoundData (d := d) (q := q) (q0 := q0) (α := α)
          G carrier roundPair aSets i k
          (aSets k) (bSets k) (cSets k) (mSets k) (strategies k)) ∧
      (∀ k : Fin N, ¬i < k →
        aSets k = ∅ ∧ bSets k = ∅ ∧ cSets k = ∅ ∧ mSets k = ∅) ∧
      1 / ((d : ℝ) * α) * (carrier.card : ℝ) ≤
        (feigeKilian_matchingBeforeFailure carrier roundPair aSets mSets i ∪
          feigeKilian_terminalAEvent carrier roundPair aSets i).card := by
  have hα : 0 < α := lt_trans zero_lt_one halpha
  obtain ⟨aSets, bSets, cSets, mSets, strategies, hschedule, hzero⟩ :=
    feigeKilian_exists_recursive_fiber_schedule
      G carrier roundPair i hd hleft hright halpha hcarrier hqfactor hsoft hlocal
  obtain ⟨hAM, hMsub, hAdisj, hsupport, hlemma8⟩ :=
    feigeKilian_recursive_schedule_first_boundary_data
      G carrier roundPair aSets bSets cSets mSets strategies i hschedule hzero
  have hcont := feigeKilian_first_boundary_continuation_mass_bound
    (carrier := carrier) (roundPair := roundPair) (aSets := aSets) (mSets := mSets)
      (borderSets := bSets) (remainderSets := cSets) (i := i)
      (weight := fun _ => (1 : ℝ)) hd hα (by
        intro r _hr
        norm_num) hAM hMsub hAdisj hsupport hlemma8 hq
  exact ⟨aSets, bSets, cSets, mSets, strategies, hschedule, hzero, by simpa using hcont⟩

/-- A recursive schedule chosen independently for every possible state `(carrier, current round)`.
States outside the cardinality budget receive the empty default; every epoch state reachable from
the initial carrier lies inside it and therefore satisfies the continuation inequality. -/
theorem _root_.Games.EdgeGame.feigeKilian_exists_stateIndexed_unit_schedule
    (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B]
    {R : Type*} [Fintype R] [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (i : Fin N) (roundPair : R → Fin N → E)
    {d q q0 K : ℕ} (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn (Finset.univ : Finset E) x ≤ d)
    (hright : ∀ y, G.rightDegreeOn (Finset.univ : Finset E) y ≤ d)
    {α : ℝ} (halpha : 1 < α)
    (hcarrier : (carrier.card : ℝ) < α ^ K)
    (hqfactor : q0 * (2 * d) ^ K ≤ q)
    (hsoft : ∀ U : Finset E, U.card ≤ q →
      ∃ σ : Strategy X Y A B, ∀ e ∈ U,
        G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))
    (hlocal : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b)
    (hq : 0 ≤ 1 - 1 / ((d : ℝ) * α)) :
    ∃ (aSets mSets : (Finset R × Fin N) → Fin N → Finset E),
      (∀ state k, Disjoint ((aSets state) k) ((mSets state) k)) ∧
      (∀ state k e, e ∈ (mSets state) k →
        (q0 : ℝ) *
            feigeKilian_roundFiberWeight
              (feigeKilian_survivorCarrier state.1 roundPair (aSets state) state.2 k)
              roundPair k (fun _ => (1 : ℝ)) e ≤
          (state.1.card : ℝ)) ∧
      (∀ t state, state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t →
        1 / ((d : ℝ) * α) * (state.1.card : ℝ) ≤
          (feigeKilian_matchingBeforeFailure state.1 roundPair
              (aSets state) (mSets state) state.2).card +
            (feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2).card) := by
  classical
  let σ₀ : Strategy X Y A B :=
    (fun _ => Classical.choice (inferInstance : Nonempty A),
      fun _ => Classical.choice (inferInstance : Nonempty B))
  have hstateSchedule : ∀ state : Finset R × Fin N,
      ∃ (aSets mSets : Fin N → Finset E),
        (∀ k, Disjoint (aSets k) (mSets k)) ∧
        (∀ k e, e ∈ mSets k →
          (q0 : ℝ) *
              feigeKilian_roundFiberWeight
                (feigeKilian_survivorCarrier state.1 roundPair aSets state.2 k)
                roundPair k (fun _ => (1 : ℝ)) e ≤
            (state.1.card : ℝ)) ∧
        ((state.1.card : ℝ) < α ^ K →
          1 / ((d : ℝ) * α) * (state.1.card : ℝ) ≤
            (feigeKilian_matchingBeforeFailure state.1 roundPair aSets mSets state.2).card +
              (feigeKilian_terminalAEvent state.1 roundPair aSets state.2).card) := by
    intro state
    by_cases hstateCard : (state.1.card : ℝ) < α ^ K
    · obtain ⟨aSets, bSets, cSets, mSets, strategies, hschedule, hzero, hcont⟩ :=
        feigeKilian_exists_recursive_continuation_unit_bound
          G state.1 roundPair state.2 hd hleft hright halpha hstateCard hqfactor hsoft hlocal hq
      obtain ⟨hAM, _hMsub, _hAdisj, _hsupport, _hlemma8⟩ :=
        feigeKilian_recursive_schedule_first_boundary_data
          G state.1 roundPair aSets bSets cSets mSets strategies state.2 hschedule hzero
      have hcap : ∀ k e, e ∈ mSets k →
          (q0 : ℝ) *
              feigeKilian_roundFiberWeight
                (feigeKilian_survivorCarrier state.1 roundPair aSets state.2 k)
                roundPair k (fun _ => (1 : ℝ)) e ≤
            (state.1.card : ℝ) := by
        intro k e he
        by_cases hk : state.2 < k
        · have hdata := hschedule k hk
          dsimp [feigeKilian_fiberRoundData] at hdata
          rcases hdata with
            ⟨_hA, _hcard, _hB, _hC, _hgood, _hMsub, _hmatch, _hlemma8, hcap, _hσ⟩
          have hsurvivorSub :
              feigeKilian_survivorCarrier state.1 roundPair aSets state.2 k ⊆ state.1 :=
            Finset.filter_subset _ _
          have hsurvivorCard := Finset.card_le_card hsurvivorSub
          have hsurvivorCardReal :
              (feigeKilian_survivorCarrier state.1 roundPair aSets state.2 k).card ≤
                state.1.card := hsurvivorCard
          have hsurvivorCardReal' :
              (feigeKilian_survivorCarrier state.1 roundPair aSets state.2 k).card ≤
                (state.1.card : ℝ) := by
            exact_mod_cast hsurvivorCardReal
          exact (hcap e he).trans hsurvivorCardReal'
        · have hzeroData := hzero k hk
          rw [hzeroData.2.2.2] at he
          simp at he
      have hpartition := feigeKilian_first_boundary_partition
        state.1 roundPair aSets mSets state.2 hAM
      have hcont' := hcont
      rw [Finset.card_union_of_disjoint hpartition.2.2.2] at hcont'
      exact ⟨aSets, mSets, hAM, hcap,
        fun _ => by simpa only [Nat.cast_add] using hcont'⟩
    · refine ⟨(fun _ => ∅), (fun _ => ∅), ?_, ?_, ?_⟩
      · intro k
        simp
      · intro k e he
        simp at he
      · intro hbudget
        exact False.elim (hstateCard hbudget)
  choose aSets mSets hAM hcap hcontinue using hstateSchedule
  refine ⟨aSets, mSets, hAM, ?_, ?_⟩
  · intro state k e he
    exact hcap state k e he
  · intro t state hstate
    have hsub := feigeKilian_epochStates_subset_carrier
      carrier i roundPair aSets mSets t state hstate
    have hcardNat : state.1.card ≤ carrier.card := Finset.card_le_card hsub
    have hcardReal : (state.1.card : ℝ) ≤ (carrier.card : ℝ) := by
      exact_mod_cast hcardNat
    exact hcontinue state (hcardReal.trans_lt hcarrier)

omit [Fintype E] in
/-- The state-indexed schedule gives the paper's shrinking of matching fibers for each successor
state: the real-valued bound on the fiber weight is converted to the cardinality bound used in the
epoch induction. -/
lemma _root_.Games.EdgeGame.feigeKilian_stateIndexed_unit_successor_card_bound
    {R : Type*} [DecidableEq R] {N : ℕ}
    (roundPair : R → Fin N → E)
    (aSets mSets : (Finset R × Fin N) → Fin N → Finset E)
    {q0 : ℕ}
    (hcap : ∀ state k e, e ∈ (mSets state) k →
      (q0 : ℝ) *
          feigeKilian_roundFiberWeight
            (feigeKilian_survivorCarrier state.1 roundPair (aSets state) state.2 k)
            roundPair k (fun _ => (1 : ℝ)) e ≤
        (state.1.card : ℝ))
    (parent child : Finset R × Fin N)
    (hchild : child ∈ feigeKilian_matchingSuccessors roundPair aSets mSets parent) :
    q0 * child.1.card ≤ parent.1.card := by
  rcases Finset.mem_biUnion.mp hchild with ⟨k, hk, hchild'⟩
  rcases Finset.mem_biUnion.mp hchild' with ⟨e, he, hsingleton⟩
  have heData := Finset.mem_filter.mp he
  have hchildEq := Finset.mem_singleton.mp hsingleton
  have hik : parent.2 < k := by
    simpa [feigeKilian_futureRounds] using hk
  have hEdgeEq :
      feigeKilian_firstBoundaryMatchingEdgeSlice parent.1 roundPair (aSets parent) parent.2 k e =
        (feigeKilian_survivorCarrier parent.1 roundPair (aSets parent) parent.2 k).filter
          (fun r => roundPair r k = e) := by
    ext r
    simp [feigeKilian_firstBoundaryMatchingEdgeSlice, feigeKilian_survivorCarrier,
      and_left_comm, and_comm, hik]
  have hreal : (q0 : ℝ) * (child.1.card : ℝ) ≤ (parent.1.card : ℝ) := by
    rw [hchildEq, hEdgeEq]
    simpa [feigeKilian_roundFiberWeight, feigeKilian_fiberWeight] using
      hcap parent k e heData.1
  exact_mod_cast hreal

/-- The one-epoch continuation step for the state-indexed schedule: each state contributes its
matching mass and its terminal mass, and the matching contributions are the next epoch's states. -/
theorem _root_.Games.EdgeGame.feigeKilian_exists_stateIndexed_unit_epoch_continuation
    (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B]
    {R : Type*} [Fintype R] [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (i : Fin N) (roundPair : R → Fin N → E)
    {d q q0 K : ℕ} (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn (Finset.univ : Finset E) x ≤ d)
    (hright : ∀ y, G.rightDegreeOn (Finset.univ : Finset E) y ≤ d)
    {α : ℝ} (halpha : 1 < α)
    (hcarrier : (carrier.card : ℝ) < α ^ K)
    (hqfactor : q0 * (2 * d) ^ K ≤ q)
    (hsoft : ∀ U : Finset E, U.card ≤ q →
      ∃ σ : Strategy X Y A B, ∀ e ∈ U,
        G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))
    (hlocal : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b)
    (hq : 0 ≤ 1 - 1 / ((d : ℝ) * α)) (t : ℕ) :
    ∃ (aSets mSets : (Finset R × Fin N) → Fin N → Finset E),
      (∀ state k, Disjoint ((aSets state) k) ((mSets state) k)) ∧
      (∀ t' state, state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t' →
        1 / ((d : ℝ) * α) * (state.1.card : ℝ) ≤
          (feigeKilian_matchingBeforeFailure state.1 roundPair
              (aSets state) (mSets state) state.2).card +
            (feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2).card) ∧
      1 / ((d : ℝ) * α) *
          (∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
            (state.1.card : ℝ)) ≤
        (∑ child ∈ feigeKilian_epochStates carrier i roundPair aSets mSets (t + 1),
          (child.1.card : ℝ)) +
          ∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
            (feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2).card := by
  obtain ⟨aSets, mSets, hAM, _hcap, hcontinue⟩ :=
    feigeKilian_exists_stateIndexed_unit_schedule
      G carrier i roundPair hd hleft hright halpha hcarrier hqfactor hsoft hlocal hq
  have hAM' : ∀ t' state,
      state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t' →
        ∀ k, Disjoint ((aSets state) k) ((mSets state) k) := by
    intro t' state hstate k
    exact hAM state k
  let unitWeight : R → ℝ := fun _ => 1
  have hcontinue' : ∀ state,
      state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t →
        1 / ((d : ℝ) * α) * (∑ r ∈ state.1, unitWeight r) ≤
          (∑ r ∈ feigeKilian_matchingBeforeFailure state.1 roundPair
              (aSets state) (mSets state) state.2, unitWeight r) +
            ∑ r ∈ feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2,
              unitWeight r := by
    intro state hstate
    simpa [unitWeight] using hcontinue t state hstate
  refine ⟨aSets, mSets, hAM, hcontinue, ?_⟩
  simpa [unitWeight] using (feigeKilian_epochStates_continuation_mass
    carrier i roundPair aSets mSets hAM' t unitWeight
      (1 / ((d : ℝ) * α)) hcontinue')

/-- The one-epoch continuation inequality telescopes over finitely many matching epochs.
The state-indexed schedule is selected once and used at every depth, so the terminal mass bound
describes one common strategy. -/
theorem _root_.Games.EdgeGame.feigeKilian_exists_stateIndexed_unit_terminal_mass_bound
    (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B]
    {R : Type*} [Fintype R] [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (i : Fin N) (roundPair : R → Fin N → E)
    {d q q0 K : ℕ} (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn (Finset.univ : Finset E) x ≤ d)
    (hright : ∀ y, G.rightDegreeOn (Finset.univ : Finset E) y ≤ d)
    {α : ℝ} (halpha : 1 < α)
    (hcarrier : (carrier.card : ℝ) < α ^ K)
    (hqfactor : q0 * (2 * d) ^ K ≤ q)
    (hsoft : ∀ U : Finset E, U.card ≤ q →
      ∃ σ : Strategy X Y A B, ∀ e ∈ U,
        G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))
    (hlocal : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b)
    (hq : 0 ≤ 1 - 1 / ((d : ℝ) * α)) (L : ℕ) :
    ∃ (aSets mSets : (Finset R × Fin N) → Fin N → Finset E),
      (∀ state k, Disjoint ((aSets state) k) ((mSets state) k)) ∧
      (∀ state k e, e ∈ (mSets state) k →
        (q0 : ℝ) *
            feigeKilian_roundFiberWeight
              (feigeKilian_survivorCarrier state.1 roundPair (aSets state) state.2 k)
              roundPair k (fun _ => (1 : ℝ)) e ≤
          (state.1.card : ℝ)) ∧
      (∀ t state, state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t →
        1 / ((d : ℝ) * α) * (state.1.card : ℝ) ≤
          (feigeKilian_matchingBeforeFailure state.1 roundPair
              (aSets state) (mSets state) state.2).card +
            (feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2).card) ∧
      (1 / ((d : ℝ) * α)) ^ L * (carrier.card : ℝ) ≤
        (∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets L,
          (state.1.card : ℝ)) +
          ∑ t ∈ Finset.range L,
            ∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
              (feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2).card := by
  obtain ⟨aSets, mSets, hAM, hcap, hcontinue⟩ :=
    feigeKilian_exists_stateIndexed_unit_schedule
      G carrier i roundPair hd hleft hright halpha hcarrier hqfactor hsoft hlocal hq
  have hAM' : ∀ t state,
      state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t →
        ∀ k, Disjoint ((aSets state) k) ((mSets state) k) := by
    intro t state hstate k
    exact hAM state k
  let activeMass : ℕ → ℝ := fun t =>
    ∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
      (state.1.card : ℝ)
  let terminalMass : ℕ → ℝ := fun t =>
    ∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
      (feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2).card
  have hdR : (0 : ℝ) < d := by
    exact_mod_cast hd
  have hαpos : 0 < α := lt_trans zero_lt_one halpha
  have hprodpos : 0 < (d : ℝ) * α := mul_pos hdR hαpos
  have hp0 : 0 ≤ 1 / ((d : ℝ) * α) := le_of_lt (one_div_pos.mpr hprodpos)
  have hdge : (1 : ℝ) ≤ d := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
  have hprodone : (1 : ℝ) ≤ (d : ℝ) * α := by
    calc
      (1 : ℝ) ≤ α := le_of_lt halpha
      _ ≤ (d : ℝ) * α := by
        simpa using (mul_le_mul_of_nonneg_right hdge hαpos.le)
  have hp1 : 1 / ((d : ℝ) * α) ≤ (1 : ℝ) := by
    apply (div_le_iff₀ hprodpos).2
    simpa using hprodone
  have hterminal : ∀ t, 0 ≤ terminalMass t := by
    intro t
    dsimp [terminalMass]
    exact Finset.sum_nonneg fun state hstate =>
      by positivity
  let unitWeight : R → ℝ := fun _ => 1
  have hstep : ∀ t, t < L →
      (1 / ((d : ℝ) * α)) * activeMass t ≤
        activeMass (t + 1) + terminalMass t := by
    intro t _ht
    have hcontinue' : ∀ state,
        state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t →
          1 / ((d : ℝ) * α) * (∑ r ∈ state.1, unitWeight r) ≤
            (∑ r ∈ feigeKilian_matchingBeforeFailure state.1 roundPair
                (aSets state) (mSets state) state.2, unitWeight r) +
              ∑ r ∈ feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2,
                unitWeight r := by
      intro state hstate
      simpa [unitWeight] using hcontinue t state hstate
    simpa [activeMass, terminalMass, unitWeight] using
      (feigeKilian_epochStates_continuation_mass
        carrier i roundPair aSets mSets hAM' t unitWeight
          (1 / ((d : ℝ) * α)) hcontinue')
  have htel := feigeKilian_epoch_terminal_mass_bound
    L (1 / ((d : ℝ) * α)) activeMass terminalMass hp0 hp1 hterminal hstep
  refine ⟨aSets, mSets, hAM, hcap, hcontinue, ?_⟩
  simpa [activeMass, terminalMass, feigeKilian_epochStates] using htel

/-- The terminal bound when `carrier.card < q0 ^ L`: the matching-fiber shrinking empties the
epoch family after `L` epochs, and the terminal masses over the first `L` epochs total at least
`(1 / (d α)) ^ L · |carrier|`. One schedule witnesses both statements. -/
theorem _root_.Games.EdgeGame.feigeKilian_exists_stateIndexed_unit_terminal_bound_of_matching_depth
    (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B]
    {R : Type*} [Fintype R] [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (i : Fin N) (roundPair : R → Fin N → E)
    {d q q0 K : ℕ} (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn (Finset.univ : Finset E) x ≤ d)
    (hright : ∀ y, G.rightDegreeOn (Finset.univ : Finset E) y ≤ d)
    {α : ℝ} (halpha : 1 < α)
    (hcarrier : (carrier.card : ℝ) < α ^ K)
    (hqfactor : q0 * (2 * d) ^ K ≤ q)
    (hsoft : ∀ U : Finset E, U.card ≤ q →
      ∃ σ : Strategy X Y A B, ∀ e ∈ U,
        G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))
    (hlocal : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b)
    (hq : 0 ≤ 1 - 1 / ((d : ℝ) * α)) (L : ℕ) (hL : 0 < L)
    (hdepth : carrier.card < q0 ^ L) :
    ∃ (aSets mSets : (Finset R × Fin N) → Fin N → Finset E),
      (∀ state k, Disjoint ((aSets state) k) ((mSets state) k)) ∧
      (∀ t state, state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t →
        1 / ((d : ℝ) * α) * (state.1.card : ℝ) ≤
          (feigeKilian_matchingBeforeFailure state.1 roundPair
              (aSets state) (mSets state) state.2).card +
            (feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2).card) ∧
      feigeKilian_epochStates carrier i roundPair aSets mSets L = ∅ ∧
      (1 / ((d : ℝ) * α)) ^ L * (carrier.card : ℝ) ≤
          ∑ t ∈ Finset.range L,
          ∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
            (feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2).card := by
  obtain ⟨aSets, mSets, hAM, hcap, hcontinue, htel⟩ :=
    feigeKilian_exists_stateIndexed_unit_terminal_mass_bound
      G carrier i roundPair hd hleft hright halpha hcarrier hqfactor hsoft hlocal hq L
  have hshrink : ∀ t, t < L →
      ∀ parent ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
        ∀ child ∈ feigeKilian_matchingSuccessors roundPair aSets mSets parent,
          q0 * child.1.card ≤ parent.1.card := by
    intro t ht parent hparent child hchild
    exact feigeKilian_stateIndexed_unit_successor_card_bound
      roundPair aSets mSets hcap parent child hchild
  have hempty := feigeKilian_epochStates_empty_of_card_lt
    carrier i roundPair aSets mSets q0 L hshrink hL hdepth
  refine ⟨aSets, mSets, hAM, hcontinue, hempty, ?_⟩
  simpa [hempty] using htel

/-- Finite form of the paper's choice of the number of matching epochs.  If the initial seed
carrier has at most `q0 ^ m` elements and `q0 > 1`, then `m + 1` epochs satisfy the strict
cardinality hypothesis of the terminal bound.  In the paper's parameters, `q0` is the discrete
form of `n^(ε / 2)` and `m` bounds the number `2 c / ε` of matching events; the conversion from
real to natural parameters is the hypothesis `hseed` here. -/
theorem _root_.Games.EdgeGame.feigeKilian_exists_stateIndexed_unit_terminal_bound_of_seed_budget
    (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B]
    {R : Type*} [Fintype R] [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (i : Fin N) (roundPair : R → Fin N → E)
    {d q q0 K : ℕ} (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn (Finset.univ : Finset E) x ≤ d)
    (hright : ∀ y, G.rightDegreeOn (Finset.univ : Finset E) y ≤ d)
    {α : ℝ} (halpha : 1 < α)
    (hcarrier : (carrier.card : ℝ) < α ^ K)
    (hqfactor : q0 * (2 * d) ^ K ≤ q)
    (hsoft : ∀ U : Finset E, U.card ≤ q →
      ∃ σ : Strategy X Y A B, ∀ e ∈ U,
        G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))
    (hlocal : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b)
    (hq : 0 ≤ 1 - 1 / ((d : ℝ) * α))
    (m : ℕ) (hq0 : 1 < q0) (hseed : carrier.card ≤ q0 ^ m) :
    ∃ (aSets mSets : (Finset R × Fin N) → Fin N → Finset E),
      (∀ state k, Disjoint ((aSets state) k) ((mSets state) k)) ∧
      (∀ t state, state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t →
        1 / ((d : ℝ) * α) * (state.1.card : ℝ) ≤
          (feigeKilian_matchingBeforeFailure state.1 roundPair
              (aSets state) (mSets state) state.2).card +
            (feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2).card) ∧
      feigeKilian_epochStates carrier i roundPair aSets mSets (m + 1) = ∅ ∧
      (1 / ((d : ℝ) * α)) ^ (m + 1) * (carrier.card : ℝ) ≤
        ∑ t ∈ Finset.range (m + 1),
          ∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
            (feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2).card := by
  have hdepth : carrier.card < q0 ^ (m + 1) :=
    hseed.trans_lt (Nat.pow_lt_pow_right hq0 (Nat.lt_succ_self m))
  exact feigeKilian_exists_stateIndexed_unit_terminal_bound_of_matching_depth
    G carrier i roundPair hd hleft hright halpha hcarrier hqfactor hsoft hlocal hq
      (m + 1) (Nat.zero_lt_succ m) hdepth

/-- Conversion of the paper's real-power seed budget to natural numbers: if `1 < N`, `0 < η`
and `C ≤ N ^ c`, then `q0 = ⌈N ^ (η / 2)⌉` satisfies `1 < q0` and `C ≤ q0 ^ ⌈2 c / η⌉`. -/
theorem _root_.Games.EdgeGame.feigeKilian_nat_seed_budget_of_real_power
    {C N : ℕ} {c η : ℝ}
    (hN : 1 < (N : ℝ)) (hη : 0 < η)
    (hcard : (C : ℝ) ≤ (N : ℝ) ^ c) :
    1 < Nat.ceil ((N : ℝ) ^ (η / 2)) ∧
      C ≤ (Nat.ceil ((N : ℝ) ^ (η / 2))) ^ Nat.ceil (2 * c / η) := by
  let q0 : ℕ := Nat.ceil ((N : ℝ) ^ (η / 2))
  let m : ℕ := Nat.ceil (2 * c / η)
  have hNpos : 0 < (N : ℝ) := lt_trans zero_lt_one hN
  have heta : 0 < η / 2 := by positivity
  have hq0real : (N : ℝ) ^ (η / 2) ≤ (q0 : ℝ) := by
    dsimp [q0]
    exact Nat.le_ceil _
  have hq0one : (1 : ℝ) < (q0 : ℝ) := by
    exact (Real.one_lt_rpow hN heta).trans_le hq0real
  have hq0 : 1 < q0 := by
    exact_mod_cast hq0one
  have hmreal : 2 * c / η ≤ (m : ℝ) := by
    dsimp [m]
    exact Nat.le_ceil _
  have hexp : c ≤ (η / 2) * (m : ℝ) := by
    calc
      c = (η / 2) * (2 * c / η) := by field_simp
      _ ≤ (η / 2) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hmreal (by positivity)
  have hpowexp :
      (N : ℝ) ^ c ≤ (N : ℝ) ^ ((η / 2) * (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN.le hexp
  have hpowmul :
      (N : ℝ) ^ ((η / 2) * (m : ℝ)) =
        ((N : ℝ) ^ (η / 2)) ^ (m : ℝ) :=
    Real.rpow_mul hNpos.le _ _
  have hceilpow :
      ((N : ℝ) ^ (η / 2)) ^ (m : ℝ) ≤ (q0 : ℝ) ^ (m : ℝ) :=
    Real.rpow_le_rpow (by positivity) hq0real (by positivity)
  have hreal : (C : ℝ) ≤ (q0 : ℝ) ^ m := by
    calc
      (C : ℝ) ≤ (N : ℝ) ^ c := hcard
      _ ≤ (N : ℝ) ^ ((η / 2) * (m : ℝ)) := hpowexp
      _ = ((N : ℝ) ^ (η / 2)) ^ (m : ℝ) := hpowmul
      _ ≤ (q0 : ℝ) ^ (m : ℝ) := hceilpow
      _ = (q0 : ℝ) ^ m := by rw [Real.rpow_natCast]
  exact ⟨hq0, by
    dsimp [q0, m] at hreal
    exact_mod_cast hreal⟩

/-- The terminal bound under the real-power seed budget `|carrier| ≤ N ^ c`.  The number of
matching epochs is `⌈2 c / η⌉ + 1`; the strict exhaustion hypothesis is proved from the budget, and
the state-indexed terminal bound applies with no further hypothesis. -/
theorem _root_.Games.EdgeGame.feigeKilian_exists_stateIndexed_unit_terminal_bound_of_real_seed_budget
    (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B]
    {R : Type*} [Fintype R] [DecidableEq R] {N : ℕ}
    (carrier : Finset R) (i : Fin N) (roundPair : R → Fin N → E)
    {d q K : ℕ} (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn (Finset.univ : Finset E) x ≤ d)
    (hright : ∀ y, G.rightDegreeOn (Finset.univ : Finset E) y ≤ d)
    {α : ℝ} (halpha : 1 < α)
    (hcarrier : (carrier.card : ℝ) < α ^ K)
    {η c : ℝ} (hN : 1 < (Fintype.card E : ℝ)) (hη : 0 < η)
    (hseed : (carrier.card : ℝ) ≤ (Fintype.card E : ℝ) ^ c)
    (hqfactor : Nat.ceil ((Fintype.card E : ℝ) ^ (η / 2)) * (2 * d) ^ K ≤ q)
    (hsoft : ∀ U : Finset E, U.card ≤ q →
      ∃ σ : Strategy X Y A B, ∀ e ∈ U,
        G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))
    (hlocal : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b)
    (hq : 0 ≤ 1 - 1 / ((d : ℝ) * α)) :
    ∃ (aSets mSets : (Finset R × Fin N) → Fin N → Finset E),
      (∀ state k, Disjoint ((aSets state) k) ((mSets state) k)) ∧
      (∀ t state, state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t →
        1 / ((d : ℝ) * α) * (state.1.card : ℝ) ≤
          (feigeKilian_matchingBeforeFailure state.1 roundPair
              (aSets state) (mSets state) state.2).card +
            (feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2).card) ∧
      feigeKilian_epochStates carrier i roundPair aSets mSets
          (Nat.ceil (2 * c / η) + 1) = ∅ ∧
      (1 / ((d : ℝ) * α)) ^ (Nat.ceil (2 * c / η) + 1) * (carrier.card : ℝ) ≤
        ∑ t ∈ Finset.range (Nat.ceil (2 * c / η) + 1),
          ∑ state ∈ feigeKilian_epochStates carrier i roundPair aSets mSets t,
            (feigeKilian_terminalAEvent state.1 roundPair (aSets state) state.2).card := by
  obtain ⟨hq0, hseed'⟩ := feigeKilian_nat_seed_budget_of_real_power
    hN hη hseed
  exact feigeKilian_exists_stateIndexed_unit_terminal_bound_of_seed_budget
    G carrier i roundPair hd hleft hright halpha hcarrier hqfactor hsoft hlocal hq
      (Nat.ceil (2 * c / η)) hq0 hseed'

/-- A finite form of Feige--Kilian Lemma 10, whose proof the paper omits.  A bad ratio step is
charged only when its border has mass at least `δ`, so the normalization `w(S) ≤ 1` bounds the
number of such steps by `K` independently of the ratio parameter `α`.  The final partition has
either the border/remainder ratio `α` or a border of mass less than `δ`. -/
theorem _root_.Games.EdgeGame.exists_partition_of_mass_or_small_boundary
    (G : EdgeGame X Y A B E) (S : Finset E) {d : ℕ}
    (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn S x ≤ d)
    (hright : ∀ y, G.rightDegreeOn S y ≤ d)
    (w : E → ℝ) (hweight : ∀ e ∈ S, 0 ≤ w e)
    (htotal : matchingWeight w S ≤ 1)
    (A₀ : Finset E) (hA₀ : A₀ ⊆ S) {δ α : ℝ} (hδ : 0 < δ)
    {K : ℕ} (hK : 1 < ((K + 1 : ℕ) : ℝ) * δ) :
    ∃ (A B C : Finset E) (r : ℕ), A₀ ⊆ A ∧ A ⊆ S ∧
      A.card ≤ A₀.card * (2 * d) ^ K ∧ r ≤ K ∧
      ((r : ℝ) * δ ≤ matchingWeight w (A \ A₀)) ∧
      B = edgeBoundary G S A ∧ C = edgeRemainder G S A ∧
      (matchingWeight w (B ∪ C) ≤ α * matchingWeight w C ∨
        matchingWeight w B < δ) := by
  classical
  have aux : ∀ n : ℕ, ∀ U : Finset E, U ⊆ S →
      (S \ U).card = n →
      ∃ (A B C : Finset E) (r : ℕ), U ⊆ A ∧ A ⊆ S ∧
        A.card ≤ U.card * (2 * d) ^ r ∧
        ((r : ℝ) * δ ≤ matchingWeight w (A \ U)) ∧
        B = edgeBoundary G S A ∧ C = edgeRemainder G S A ∧
        (matchingWeight w (B ∪ C) ≤ α * matchingWeight w C ∨
          matchingWeight w B < δ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro U hU hN
        by_cases hgood :
            matchingWeight w (edgeBoundary G S U ∪ edgeRemainder G S U) ≤
              α * matchingWeight w (edgeRemainder G S U)
        · refine ⟨U, edgeBoundary G S U, edgeRemainder G S U, 0,
            subset_rfl, hU, ?_, ?_, rfl, rfl, Or.inl hgood⟩
          · simp
          · simp [matchingWeight]
        by_cases hsmall : matchingWeight w (edgeBoundary G S U) < δ
        · refine ⟨U, edgeBoundary G S U, edgeRemainder G S U, 0,
            subset_rfl, hU, ?_, ?_, rfl, rfl, Or.inr hsmall⟩
          · simp
          · simp [matchingWeight]
        let B₀ : Finset E := edgeBoundary G S U
        let U₁ : Finset E := U ∪ B₀
        have hBmass : δ ≤ matchingWeight w B₀ := by
          exact le_of_not_gt (by simpa [B₀] using hsmall)
        have hBsub : B₀ ⊆ S \ U := by
          simpa [B₀] using (edgeBoundary_subset_sdiff G S U)
        have hBne : B₀.Nonempty := by
          by_contra hne
          have hBempty : B₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have hzero : matchingWeight w B₀ = 0 := by simp [hBempty, matchingWeight]
          rw [hzero] at hBmass
          linarith
        have hU₁ : U₁ ⊆ S := by
          dsimp [U₁]
          exact Finset.union_subset hU (fun e he => (Finset.mem_sdiff.mp (hBsub he)).1)
        have hcomp : S \ U₁ = (S \ U) \ B₀ := by
          ext e
          simp [U₁, and_assoc]
        have hNlt : (S \ U₁).card < n := by
          rw [hcomp]
          have hlt : ((S \ U) \ B₀).card < (S \ U).card :=
            Finset.card_lt_card (Finset.sdiff_ssubset hBsub hBne)
          simpa [hN] using hlt
        obtain ⟨A, B, C, r, hU₁A, hAS, hAcard, hcharge, hB, hC, hcase⟩ :=
          ih (S \ U₁).card hNlt U₁ hU₁ rfl
        have hU₁card : U₁.card ≤ U.card * (2 * d) := by
          dsimp [U₁, B₀]
          calc
            (U ∪ edgeBoundary G S U).card ≤ U.card * d + U.card * d :=
              edge_union_boundary_card_le G S U hleft hright hU
            _ = U.card * (2 * d) := by ring
        have hAcard' : A.card ≤ U.card * (2 * d) ^ (r + 1) := by
          calc
            A.card ≤ U₁.card * (2 * d) ^ r := hAcard
            _ ≤ (U.card * (2 * d)) * (2 * d) ^ r :=
              Nat.mul_le_mul_right _ hU₁card
            _ = U.card * (2 * d) ^ (r + 1) := by
              rw [pow_succ]
              ring
        have hBsubA : B₀ ⊆ A := by
          intro e he
          apply hU₁A
          exact Finset.mem_union.mpr (Or.inr he)
        have hdiff : A \ U = B₀ ∪ (A \ U₁) := by
          ext e
          constructor
          · intro he
            have heA := (Finset.mem_sdiff.mp he).1
            have heU := (Finset.mem_sdiff.mp he).2
            by_cases heB : e ∈ B₀
            · exact Finset.mem_union.mpr (Or.inl heB)
            · apply Finset.mem_union.mpr
              right
              apply Finset.mem_sdiff.mpr
              refine ⟨heA, ?_⟩
              intro heU₁
              rcases Finset.mem_union.mp (by simpa [U₁] using heU₁) with heU' | heB'
              · exact heU heU'
              · exact heB heB'
          · intro he
            rcases Finset.mem_union.mp he with heB | heA
            · exact Finset.mem_sdiff.mpr ⟨hBsubA heB, (Finset.mem_sdiff.mp (hBsub heB)).2⟩
            · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp heA).1, fun heU =>
                (Finset.mem_sdiff.mp heA).2 (by
                  exact Finset.mem_union.mpr (Or.inl heU))⟩
        have hdisj : Disjoint B₀ (A \ U₁) := by
          apply Finset.disjoint_left.mpr
          intro e heB heA
          exact (Finset.mem_sdiff.mp heA).2 (by
            simpa [U₁] using (Finset.mem_union.mpr (Or.inr heB)))
        have hweightdiff :
            matchingWeight w (A \ U) =
              matchingWeight w B₀ + matchingWeight w (A \ U₁) := by
          unfold matchingWeight
          rw [hdiff, Finset.sum_union hdisj]
        have hcharge' :
            ((r + 1 : ℕ) : ℝ) * δ ≤ matchingWeight w (A \ U) := by
          calc
            ((r + 1 : ℕ) : ℝ) * δ = δ + (r : ℝ) * δ := by
              push_cast
              ring
            _ ≤ matchingWeight w B₀ + matchingWeight w (A \ U₁) :=
              add_le_add hBmass hcharge
            _ = matchingWeight w (A \ U) := hweightdiff.symm
        have hUU₁ : U ⊆ U₁ := by
          intro e he
          simpa [U₁] using (Finset.mem_union.mpr (Or.inl he))
        have hUA : U ⊆ A := hUU₁.trans hU₁A
        exact ⟨A, B, C, r + 1, hUA, hAS, hAcard', hcharge', hB, hC,
          hcase⟩
  obtain ⟨A, B, C, r, hA₀A, hAS, hAcard, hcharge, hB, hC, hcase⟩ :=
    aux (S \ A₀).card A₀ hA₀ rfl
  have hdiffsub : A \ A₀ ⊆ S := by
    intro e he
    exact hAS (Finset.mem_sdiff.mp he).1
  have hweightdiff : matchingWeight w (A \ A₀) ≤ matchingWeight w S := by
    unfold matchingWeight
    exact Finset.sum_le_sum_of_subset_of_nonneg hdiffsub
      (fun e he _hne => hweight e he)
  have hchargeOne : (r : ℝ) * δ ≤ 1 := hcharge.trans (hweightdiff.trans htotal)
  have hrK : r ≤ K := by
    by_contra hnot
    have hKr : K + 1 ≤ r := by omega
    have hKr' : ((K + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hKr
    have hmul : ((K + 1 : ℕ) : ℝ) * δ ≤ (r : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hKr' hδ.le
    linarith
  have hbase : 1 ≤ 2 * d := by omega
  have hpow : (2 * d) ^ r ≤ (2 * d) ^ K :=
    pow_le_pow_right' hbase hrK
  have hAcardK : A.card ≤ A₀.card * (2 * d) ^ K :=
    hAcard.trans (Nat.mul_le_mul_left A₀.card hpow)
  exact ⟨A, B, C, r, hA₀A, hAS, hAcardK, hrK, hcharge, hB, hC, hcase⟩

/-- Lemma 7 iteration with a real budget `K > 0`: if the mass outside `A₀` is at most `β` and
`β α ^ K ≤ μ`, where every edge has mass at least `μ`, the iteration ends with
`|A| ≤ |A₀| (2d) ^ K` and border/remainder ratio at most `α`.  The paper chooses a real `K` with
`α ^ K` equal to the seed-carrier cardinality bound, and rounding `K` up to a natural number would
lose the exact `(2d) ^ K` bound.  The proof inducts on the support outside the current set and
spends budget only when a bad border is added. -/
theorem _root_.Games.EdgeGame.exists_good_partition_of_mass_rpow
    (G : EdgeGame X Y A B E) (S : Finset E) {d : ℕ}
    (hd : 0 < d) (hleft : ∀ x, G.leftDegreeOn S x ≤ d)
    (hright : ∀ y, G.rightDegreeOn S y ≤ d)
    (w : E → ℝ) {α μ : ℝ} (halpha : 1 < α)
    (hweight : ∀ e ∈ S, 0 ≤ w e)
    (hmin : ∀ e ∈ S, μ ≤ w e)
    (A₀ : Finset E) (hA₀ : A₀ ⊆ S) {β : ℝ} (hβ : 0 ≤ β)
    {K : ℝ} (hK : 0 < K) (hμ : 0 < μ)
    (houtside : matchingWeight w (S \ A₀) ≤ β)
    (hbudget : β * α ^ K ≤ μ) :
    ∃ A B C, A₀ ⊆ A ∧ A ⊆ S ∧
      (A.card : ℝ) ≤ (A₀.card : ℝ) * (2 * (d : ℝ)) ^ K ∧
      B = edgeBoundary G S A ∧ C = edgeRemainder G S A ∧
      matchingWeight w (B ∪ C) ≤ α * matchingWeight w C := by
  have hweight_nonneg : ∀ T : Finset E, T ⊆ S → 0 ≤ matchingWeight w T := by
    intro T hT
    unfold matchingWeight
    exact Finset.sum_nonneg fun e he => hweight e (hT he)
  have hαpos : 0 < α := lt_trans zero_lt_one halpha
  have hbase : 1 < (2 * (d : ℝ)) := by
    have hd' : (1 : ℝ) ≤ d := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
    nlinarith
  have hbasepos : 0 < (2 * (d : ℝ)) := lt_trans zero_lt_one hbase
  have aux : ∀ n : ℕ, ∀ (A₀ : Finset E), A₀ ⊆ S →
      ∀ (β : ℝ), 0 ≤ β → ∀ (K : ℝ), 0 < K →
      matchingWeight w (S \ A₀) ≤ β → β * α ^ K ≤ μ →
      S.card - A₀.card = n →
      ∃ A B C, A₀ ⊆ A ∧ A ⊆ S ∧
        (A.card : ℝ) ≤ (A₀.card : ℝ) * (2 * (d : ℝ)) ^ K ∧
        B = edgeBoundary G S A ∧ C = edgeRemainder G S A ∧
        matchingWeight w (B ∪ C) ≤ α * matchingWeight w C := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro A₀ hA₀ β hβ K hK houtside hbudget hN
        by_cases hgood :
            matchingWeight w (edgeBoundary G S A₀ ∪ edgeRemainder G S A₀) ≤
              α * matchingWeight w (edgeRemainder G S A₀)
        · refine ⟨A₀, edgeBoundary G S A₀, edgeRemainder G S A₀,
            subset_rfl, hA₀, ?_, rfl, rfl, hgood⟩
          exact le_mul_of_one_le_right (by positivity)
            (Real.one_lt_rpow hbase hK).le
        · have hSdiff_ne : (S \ A₀).Nonempty := by
            by_contra hne
            have hSdiff : S \ A₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
            have hBempty : edgeBoundary G S A₀ = ∅ := by
              apply Finset.ext
              intro e
              constructor
              · intro he
                have he' := edgeBoundary_subset_sdiff G S A₀ he
                rw [hSdiff] at he'
                exact he'
              · intro he
                simp at he
            have hCempty : edgeRemainder G S A₀ = ∅ := by
              apply Finset.ext
              intro e
              constructor
              · intro he
                have he' := edgeRemainder_subset_sdiff G S A₀ he
                rw [hSdiff] at he'
                exact he'
              · intro he
                simp at he
            apply hgood
            simp [hBempty, hCempty, matchingWeight]
          by_cases hKlt : K ≤ 1
          · have hpow : 1 < α ^ K := Real.one_lt_rpow halpha hK
            have hβμ : β < μ := by
              by_cases hβzero : β = 0
              · simpa [hβzero] using hμ
              · have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβzero)
                have hβlt : β < β * α ^ K := by
                  nlinarith
                exact hβlt.trans_le hbudget
            obtain ⟨e, he⟩ := hSdiff_ne
            have hlow : μ ≤ matchingWeight w (S \ A₀) :=
              matchingWeight_ge_of_mem w S (S \ A₀)
                (Finset.sdiff_subset) hweight hmin he
            linarith
          · have hK1 : 1 < K := lt_of_not_ge hKlt
            have hBne : (edgeBoundary G S A₀).Nonempty := by
              by_contra hne
              have hBempty : edgeBoundary G S A₀ = ∅ :=
                Finset.not_nonempty_iff_eq_empty.mp hne
              have hBC := edgeBoundary_union_remainder G S A₀
              rw [hBempty, Finset.empty_union] at hBC
              have hgood' :
                  matchingWeight w (edgeBoundary G S A₀ ∪ edgeRemainder G S A₀) ≤
                    α * matchingWeight w (edgeRemainder G S A₀) := by
                rw [hBempty, Finset.empty_union, hBC]
                have hnonneg := hweight_nonneg (S \ A₀) (Finset.sdiff_subset)
                nlinarith [halpha]
              exact hgood hgood'
            have hA₁ : A₀ ∪ edgeBoundary G S A₀ ⊆ S := by
              apply Finset.union_subset hA₀
              exact (edgeBoundary_subset_sdiff G S A₀).trans (Finset.sdiff_subset)
            have houtside₁ :
                matchingWeight w (S \ (A₀ ∪ edgeBoundary G S A₀)) ≤ β / α := by
              have htotal :
                  matchingWeight w (edgeBoundary G S A₀ ∪ edgeRemainder G S A₀) ≤ β := by
                rw [edgeBoundary_union_remainder G S A₀]
                exact houtside
              have hlt : α * matchingWeight w (edgeRemainder G S A₀) < β := by
                exact (lt_of_not_ge hgood).trans_le htotal
              have hlt' : matchingWeight w (edgeRemainder G S A₀) < β / α := by
                apply (lt_div_iff₀ hαpos).2
                simpa [mul_comm] using hlt
              simpa [edgeRemainder] using hlt'.le
            have hβ' : 0 ≤ β / α := div_nonneg hβ hαpos.le
            have hK' : 0 < K - 1 := sub_pos.mpr hK1
            have hbudget' : (β / α) * α ^ (K - 1) ≤ μ := by
              rw [Real.rpow_sub hαpos, Real.rpow_one]
              have hden : 1 ≤ α * α := by nlinarith [halpha]
              calc
                (β / α) * (α ^ K / α) = (β * α ^ K) / (α * α) := by ring
                _ ≤ β * α ^ K := by
                  exact div_le_self (mul_nonneg hβ (Real.rpow_nonneg hαpos.le K)) hden
                _ ≤ μ := hbudget
            have hA₀lt : A₀.card < (A₀ ∪ edgeBoundary G S A₀).card := by
              apply Finset.card_lt_card
              refine ⟨Finset.subset_union_left, ?_⟩
              intro hsub
              obtain ⟨e, he⟩ := hBne
              have heA : e ∈ A₀ := hsub (Finset.mem_union.mpr (Or.inr he))
              exact (Finset.mem_sdiff.mp (edgeBoundary_subset_sdiff G S A₀ he)).2 heA
            have hNlt :
                S.card - (A₀ ∪ edgeBoundary G S A₀).card < n := by
              have hA₁card_le :
                  (A₀ ∪ edgeBoundary G S A₀).card ≤ S.card :=
                Finset.card_le_card hA₁
              omega
            obtain ⟨A, B, C, hA₁A, hAS, hAcard, hB, hC, hgood'⟩ :=
              ih (S.card - (A₀ ∪ edgeBoundary G S A₀).card) hNlt
                (A₀ ∪ edgeBoundary G S A₀) hA₁ (β / α) hβ' (K - 1) hK'
                houtside₁ hbudget' rfl
            refine ⟨A, B, C, Finset.subset_union_left.trans hA₁A, hAS, ?_, hB, hC,
              hgood'⟩
            have hA₁card :
                (A₀ ∪ edgeBoundary G S A₀).card ≤ A₀.card * (2 * d) := by
              calc
                (A₀ ∪ edgeBoundary G S A₀).card ≤
                    A₀.card * d + A₀.card * d :=
                  edge_union_boundary_card_le G S A₀ hleft hright hA₀
                _ = A₀.card * (2 * d) := by ring
            have hA₁card' :
                ((A₀ ∪ edgeBoundary G S A₀).card : ℝ) ≤
                  (A₀.card : ℝ) * (2 * (d : ℝ)) := by
              exact_mod_cast hA₁card
            have hpow :
                (2 * (d : ℝ)) * (2 * (d : ℝ)) ^ (K - 1) =
                  (2 * (d : ℝ)) ^ K := by
              calc
                (2 * (d : ℝ)) * (2 * (d : ℝ)) ^ (K - 1) =
                    (2 * (d : ℝ)) ^ (1 : ℝ) *
                      (2 * (d : ℝ)) ^ (K - 1) := by rw [Real.rpow_one]
                _ = (2 * (d : ℝ)) ^ (1 + (K - 1)) :=
                  (Real.rpow_add hbasepos _ _).symm
                _ = (2 * (d : ℝ)) ^ K := by congr 1; ring
            calc
              (A.card : ℝ) ≤
                  ((A₀ ∪ edgeBoundary G S A₀).card : ℝ) *
                    (2 * (d : ℝ)) ^ (K - 1) := hAcard
              _ ≤ ((A₀.card : ℝ) * (2 * (d : ℝ))) *
                    (2 * (d : ℝ)) ^ (K - 1) := by
                exact mul_le_mul_of_nonneg_right hA₁card'
                  (Real.rpow_nonneg hbasepos.le _)
              _ = (A₀.card : ℝ) *
                    ((2 * (d : ℝ)) * (2 * (d : ℝ)) ^ (K - 1)) := by ring
              _ = (A₀.card : ℝ) * (2 * (d : ℝ)) ^ K := by rw [hpow]
  exact aux (S.card - A₀.card) A₀ hA₀ β hβ K hK houtside hbudget rfl

end

end

end Games.FeigeKilian
