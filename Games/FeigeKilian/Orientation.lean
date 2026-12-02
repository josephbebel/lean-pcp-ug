import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Probability.FDist.Uniform
import Games.General.Edge

/-!
# Feige--Kilian: the regular-graph orientation game

This file formalizes the orientation games of Section 5.1 of Feige--Kilian, *Impossibility
results for recycling random bits in two-prover proof systems*. The verifier picks a uniformly
random dart `(x, y)` of a `δ`-regular graph and sends `x` to the first prover and `y` to the
second. Each prover answers an orientation of the edges at its vertex (`o u = true` meaning that
the edge to `u` points toward the answering vertex). A vertex is *fed* if at most `k` of its edges
point away from it, and the verifier accepts iff both vertices are fed and the common edge is
oriented consistently.

## Main results

* `feigeKilian_orientation_value_le`: Lemma 13, the game has value at most `2k / δ`. The proof
  counts winning darts oriented toward each endpoint.
* `feigeKilian_orientation_game_perfect_strategy_on_dart_subset_of_expansion`: Lemma 14, if all
  sets of at most `n / δ` vertices have edge expansion at least `δ - k/4`, the provers have a
  perfect strategy on every set of at most `n / (2δ)` darts. The orientation is built by peeling
  off, one at a time, a vertex with at least `δ - k/2` neighbours outside the remaining set.
* `feigeKilian_orientation_y_soft_of_degree_sq`: the Y-softness part of Lemma 15 under the
  condition `δ² t < n`. An orientation feeding a set `A` of at most `t` vertices is fixed first;
  it is then extended, without changing the edges at `A`, to a perfect strategy on any set of at
  most `t` darts. The extension first closes `A` under adding vertices with at least `3k/8`
  neighbours in the current set, and then peels relative to the closure.
-/

namespace Games.FeigeKilian

open scoped BigOperators

noncomputable section

section
open Probability

open Classical

variable {V : Type*}

/-- An answer `o` feeds `v` when at most `k` edges at `v` point away from `v`, where `o u = true`
means that the edge `vu` points toward `v`. -/
def orientationFed
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    (k : ℕ) (v : V) (o : V → Bool) : Prop :=
  ((H.neighborFinset v).filter (fun u => o u = false)).card ≤ k

/-- The fed vertices for one prover's vertex-indexed orientation answers. -/
abbrev orientationFedVertices
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    (k : ℕ) (o : V → V → Bool) :=
  {v : V // orientationFed H k v (o v)}

/-- The peeling step in the proof of Lemma 14: `v ∈ Q` has at least `δ - k/2` neighbours outside
`Q` (stated as `2δ ≤ 2 |N(v) \ Q| + k`). -/
def orientationBoundaryStep
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (δ k : ℕ) (Q : Finset V) (v : V) : Prop :=
  v ∈ Q ∧
    2 * δ ≤ 2 * ((H.neighborFinset v).filter (fun u => u ∉ Q)).card + k

/-- `l` peels `Q`: `l` lists the vertices of `Q`, and each vertex of `l` satisfies the peeling step
`orientationBoundaryStep` for the set of itself and the vertices after it. -/
def IsPeeling
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (δ k : ℕ) : Finset V → List V → Prop
  | Q, [] => Q = ∅
  | Q, v :: rest =>
      orientationBoundaryStep H δ k Q v ∧ IsPeeling H δ k (Q.erase v) rest

lemma exists_isPeeling
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (δ k m : ℕ)
    (hstep : ∀ Q : Finset V, Q.Nonempty → Q.card ≤ m →
      ∃ v, orientationBoundaryStep H δ k Q v) :
    ∀ Q : Finset V, Q.card ≤ m →
      ∃ l : List V, IsPeeling H δ k Q l := by
  classical
  intro Q
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
      intro hQ
      by_cases hzero : Q = ∅
      · refine ⟨[], ?_⟩
        simp [IsPeeling, hzero]
      · obtain ⟨v, hv⟩ := hstep Q (Finset.nonempty_iff_ne_empty.mpr hzero) hQ
        have herase : (Q.erase v).card < Q.card :=
          Finset.card_erase_lt_of_mem hv.1
        obtain ⟨l, hl⟩ := ih (Q.erase v) (Finset.erase_ssubset hv.1)
          (herase.le.trans hQ)
        exact ⟨v :: l, ⟨hv, hl⟩⟩

/-- The default orientation, pointing every edge toward its larger endpoint; it is used for edges
with no endpoint in the peeling list. -/
def baseOrientation [LinearOrder V] (x y : V) : Bool :=
  decide (y < x)

lemma baseOrientation_consistent [LinearOrder V]
    {x y : V} (hxy : x ≠ y) :
    baseOrientation x y = Bool.not (baseOrientation y x) := by
  rcases lt_or_gt_of_ne hxy with hxylt | hyxlt
  · have hyx : ¬ y < x := not_lt_of_ge (le_of_lt hxylt)
    simp [baseOrientation, hxylt, hyx]
  · have hxylt : ¬ x < y := not_lt_of_ge (le_of_lt hyxlt)
    simp [baseOrientation, hxylt, hyxlt]

/-- The orientation defined by a peeling list `v :: rest`: an edge from `v` to a vertex of `rest`
points toward that vertex, any other edge at `v` points toward `v`, and the remaining edges are
oriented by `rest`; with the empty list, `baseOrientation` is used. Each edge is thus oriented at
the first of its endpoints in the list. -/
def peelerOrientation [LinearOrder V] : List V → V → V → Bool
  | [], x, y => baseOrientation x y
  | v :: rest, x, y =>
      if x = v then
        if y = v then baseOrientation x y
        else if y ∈ rest then false else true
      else if y = v then
        if x ∈ rest then true else false
      else peelerOrientation rest x y

lemma peelerOrientation_consistent [LinearOrder V]
    (l : List V) {x y : V} (hxy : x ≠ y) :
    peelerOrientation l x y = Bool.not (peelerOrientation l y x) := by
  induction l with
  | nil => exact baseOrientation_consistent hxy
  | cons v rest ih =>
      by_cases hx : x = v
      · subst x
        by_cases hy : y = v
        · exact False.elim (hxy hy.symm)
        · by_cases hyr : y ∈ rest <;> simp [peelerOrientation, hy, hyr]
      · by_cases hy : y = v
        · subst y
          by_cases hxr : x ∈ rest <;> simp [peelerOrientation, hx, hxr]
        · simpa [peelerOrientation, hx, hy] using ih

lemma IsPeeling.toFinset_eq
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (δ k : ℕ) {Q : Finset V} {l : List V}
    (h : IsPeeling H δ k Q l) : l.toFinset = Q := by
  induction l generalizing Q with
  | nil =>
      change Q = ∅ at h
      exact h.symm
  | cons v rest ih =>
      change orientationBoundaryStep H δ k Q v ∧
        IsPeeling H δ k (Q.erase v) rest at h
      have hv : v ∈ Q := h.1.1
      have hrest : rest.toFinset = Q.erase v := ih h.2
      rw [List.toFinset_cons, hrest]
      exact Finset.insert_erase hv

lemma peeler_orientation_head_fed
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V]
    (δ k : ℕ) (Q : Finset V) (v : V) (rest : List V)
    (hbound : orientationBoundaryStep H δ k Q v)
    (hrest : ∀ u ∈ rest, u ∈ Q)
    (hreg : H.IsRegularOfDegree δ) :
    orientationFed H k v (fun u => peelerOrientation (v :: rest) v u) := by
  classical
  let N := H.neighborFinset v
  let B := N.filter (fun u => u ∉ Q)
  change v ∈ Q ∧
    2 * δ ≤ 2 * ((H.neighborFinset v).filter (fun u => u ∉ Q)).card + k at hbound
  have hawaySub :
      (N.filter (fun u => peelerOrientation (v :: rest) v u = false)) ⊆ N \ B := by
    intro u hu
    have huN : u ∈ N := (Finset.mem_filter.mp hu).1
    refine Finset.mem_sdiff.mpr ⟨huN, ?_⟩
    intro huB
    have huout : u ∉ Q := (Finset.mem_filter.mp huB).2
    have huv : u ≠ v := by
      intro huv
      subst u
      exact H.notMem_neighborFinset_self v huN
    have hurest : u ∉ rest := by
      intro hur
      exact huout (hrest u hur)
    have horient : peelerOrientation (v :: rest) v u = true := by
      simp [peelerOrientation, huv, hurest]
    have huaway : peelerOrientation (v :: rest) v u = false :=
      (Finset.mem_filter.mp hu).2
    rw [horient] at huaway
    simp at huaway
  have hBsub : B ⊆ N := Finset.filter_subset _ _
  have hpartition : (N \ B).card + B.card = N.card :=
    Finset.card_sdiff_add_card_eq_card hBsub
  have hdegree : N.card = δ := by
    simpa [N, H.card_neighborFinset_eq_degree] using hreg.degree_eq v
  have hboundary : 2 * δ ≤ 2 * B.card + k := by
    simpa [B, N] using hbound.2
  have hcomp : (N \ B).card ≤ k := by
    omega
  change (N.filter (fun u => peelerOrientation (v :: rest) v u = false)).card ≤ k
  exact (Finset.card_le_card hawaySub).trans hcomp

lemma peeler_orientation_fed
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V]
    (δ k : ℕ) {Q : Finset V} {l : List V}
    (hpeel : IsPeeling H δ k Q l)
    (hreg : H.IsRegularOfDegree δ) :
    ∀ v ∈ Q, orientationFed H k v (fun u => peelerOrientation l v u) := by
  classical
  induction l generalizing Q with
  | nil =>
      change Q = ∅ at hpeel
      subst Q
      simp
  | cons v rest ih =>
      change orientationBoundaryStep H δ k Q v ∧
        IsPeeling H δ k (Q.erase v) rest at hpeel
      have hv : v ∈ Q := hpeel.1.1
      have hrestFinset : rest.toFinset = Q.erase v :=
        IsPeeling.toFinset_eq H δ k hpeel.2
      have hrestQ : ∀ u ∈ rest, u ∈ Q := by
        intro u hu
        have huerase : u ∈ Q.erase v := by
          rw [← hrestFinset]
          exact List.mem_toFinset.mpr hu
        exact (Finset.mem_erase.mp huerase).2
      intro w hw
      by_cases hwv : w = v
      · subst w
        exact peeler_orientation_head_fed H δ k Q v rest hpeel.1 hrestQ hreg
      · have hwerase : w ∈ Q.erase v := Finset.mem_erase.mpr ⟨hwv, hw⟩
        have hrec :
            ((H.neighborFinset w).filter
                (fun u => peelerOrientation rest w u = false)).card ≤ k := by
          simpa [orientationFed] using ih hpeel.2 w hwerase
        have hawaySub :
            (H.neighborFinset w).filter
                (fun u => peelerOrientation (v :: rest) w u = false) ⊆
              (H.neighborFinset w).filter
                (fun u => peelerOrientation rest w u = false) := by
          intro u hu
          have huN : u ∈ H.neighborFinset w := (Finset.mem_filter.mp hu).1
          have huaway : peelerOrientation (v :: rest) w u = false :=
            (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨huN, ?_⟩
          by_cases huv : u = v
          · have hwr : w ∈ rest := by
              rw [← List.mem_toFinset, hrestFinset]
              exact Finset.mem_erase.mpr ⟨hwv, hw⟩
            subst u
            have horient : peelerOrientation (v :: rest) w v = true := by
              simp [peelerOrientation, hwv, hwr]
            rw [horient] at huaway
            simp at huaway
          · have horient : peelerOrientation (v :: rest) w u =
                peelerOrientation rest w u := by
              simp [peelerOrientation, hwv, huv]
            rw [← horient]
            exact huaway
        change ((H.neighborFinset w).filter
            (fun u => peelerOrientation (v :: rest) w u = false)).card ≤ k
        exact (Finset.card_le_card hawaySub).trans hrec

/-- The orientation construction in the proof of Lemma 14 of Feige--Kilian. If `H` is `δ`-regular
and every nonempty set of at most `m` vertices contains a vertex satisfying the peeling step, then
every set `Q` of at most `m` vertices is fed by a single consistent orientation `o`. -/
theorem feigeKilian_exists_orientation_feeding_finset
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V]
    (δ k m : ℕ)
    (hreg : H.IsRegularOfDegree δ)
    (hstep : ∀ Q : Finset V, Q.Nonempty → Q.card ≤ m →
      ∃ v, orientationBoundaryStep H δ k Q v)
    (Q : Finset V) (hQ : Q.card ≤ m) :
    ∃ o : V → V → Bool,
      (∀ ⦃x y⦄, H.Adj x y → o x y = Bool.not (o y x)) ∧
        ∀ v ∈ Q, orientationFed H k v (o v) := by
  obtain ⟨l, hl⟩ := exists_isPeeling H δ k m hstep Q hQ
  refine ⟨fun x y => peelerOrientation l x y, ?_, ?_⟩
  · intro x y hxy
    apply peelerOrientation_consistent
    intro hxy'
    subst y
    exact H.irrefl hxy
  · exact peeler_orientation_fed H δ k hl hreg

/-- The set of endpoints of the darts in `S`. -/
def orientationEndpointCarrier
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (S : Finset H.Dart) : Finset V :=
  S.biUnion (fun e => {e.fst, e.snd})

lemma orientationEndpointCarrier_card_le
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (S : Finset H.Dart) :
    (orientationEndpointCarrier H S).card ≤ 2 * S.card := by
  classical
  unfold orientationEndpointCarrier
  calc
    (S.biUnion (fun e => {e.fst, e.snd})).card ≤
        ∑ e ∈ S, ({e.fst, e.snd} : Finset V).card := Finset.card_biUnion_le
    _ = ∑ _e ∈ S, 2 := by
      apply Finset.sum_congr rfl
      intro e _he
      simp
    _ = 2 * S.card := by simp [mul_comm]

/-- The number of edges leaving `Q`, counted from the vertices of `Q`. -/
def externalNeighborSum
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (Q : Finset V) : ℕ :=
  ∑ v ∈ Q, ((H.neighborFinset v).filter (fun u => u ∉ Q)).card

/-- The sum over `v ∈ Q` of the number of neighbours of `v` in `Q`, twice the number of edges
inside `Q`. -/
def internalNeighborSum
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (Q : Finset V) : ℕ :=
  ∑ v ∈ Q, ((H.neighborFinset v).filter (fun u => u ∈ Q)).card

/-- The edge expansion of `Q` is at least `δ - k/4`, stated without division or subtraction as
`4 δ |Q| ≤ 4 e(Q, Qᶜ) + k |Q|`. -/
def edgeExpansionAtLeast
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (δ k : ℕ) (Q : Finset V) : Prop :=
  4 * δ * Q.card ≤ 4 * externalNeighborSum H Q + k * Q.card

/-- If a nonempty `Q` has edge expansion at least `δ - k/4`, some vertex of `Q` has at least
`δ - k/2` neighbours outside `Q` (the averaging step in the proof of Lemma 14). -/
theorem feigeKilian_exists_boundary_step_of_expansion
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] (δ k : ℕ) (Q : Finset V) (hQ : Q.Nonempty)
    (hexpand : edgeExpansionAtLeast H δ k Q) :
    ∃ v, orientationBoundaryStep H δ k Q v := by
  classical
  change 4 * δ * Q.card ≤ 4 * externalNeighborSum H Q + k * Q.card at hexpand
  by_contra hno
  have hbad : ∀ v ∈ Q,
      2 * ((H.neighborFinset v).filter (fun u => u ∉ Q)).card + k < 2 * δ := by
    intro v hv
    by_contra hnot
    apply hno
    exact ⟨v, hv, Nat.le_of_not_gt hnot⟩
  have hbadSum0 :
      (∑ v ∈ Q, (2 * ((H.neighborFinset v).filter
        (fun u => u ∉ Q)).card + k)) < 2 * δ * Q.card := by
    have hsum :
        (∑ v ∈ Q, (2 * ((H.neighborFinset v).filter
          (fun u => u ∉ Q)).card + k)) < ∑ v ∈ Q, 2 * δ := by
      apply Finset.sum_lt_sum
      · intro v hv
        exact (hbad v hv).le
      · rcases hQ with ⟨v, hv⟩
        exact ⟨v, hv, hbad v hv⟩
    simpa [mul_assoc, mul_comm] using hsum
  have hbadSum : 2 * externalNeighborSum H Q + k * Q.card <
      2 * δ * Q.card := by
    calc
      2 * externalNeighborSum H Q + k * Q.card =
          (∑ v ∈ Q, 2 * ((H.neighborFinset v).filter
            (fun u => u ∉ Q)).card) + ∑ _v ∈ Q, k := by
        simp [externalNeighborSum, Finset.mul_sum, mul_comm]
      _ = ∑ v ∈ Q, (2 * ((H.neighborFinset v).filter
          (fun u => u ∉ Q)).card + k) := by rw [Finset.sum_add_distrib]
      _ < 2 * δ * Q.card := hbadSum0
  have hbad2 : 4 * externalNeighborSum H Q + 2 * k * Q.card <
      4 * (δ * Q.card) := by
    have h := (Nat.mul_lt_mul_left (by norm_num : (0 : ℕ) < 2)).2 hbadSum
    calc
      4 * externalNeighborSum H Q + 2 * k * Q.card =
          2 * (2 * externalNeighborSum H Q + k * Q.card) := by ring
      _ < 2 * (2 * δ * Q.card) := h
      _ = 4 * (δ * Q.card) := by ring
  have hkn : k * Q.card ≤ 2 * k * Q.card := by
    calc
      k * Q.card = 1 * (k * Q.card) := by ring
      _ ≤ 2 * (k * Q.card) := by
        exact Nat.mul_le_mul_right (k * Q.card) (show (1 : ℕ) ≤ 2 by omega)
      _ = 2 * k * Q.card := by ring
  have hupper : 4 * externalNeighborSum H Q + k * Q.card <
      4 * (δ * Q.card) := by
    exact lt_of_le_of_lt (Nat.add_le_add_left hkn _) hbad2
  have hexpand' : 4 * (δ * Q.card) ≤
      4 * externalNeighborSum H Q + k * Q.card := by
    simpa [mul_assoc] using hexpand
  exact (Nat.not_lt_of_ge hexpand') hupper

/-- `l` is a closure insertion order from `A` to `C`: starting from `A`, each vertex of `l` is not
in the current set and has at least `3k/8` neighbours in it, is then added, and the final set is
`C`. -/
def IsClosureInsertion
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (k : ℕ) (A C : Finset V) : List V → Prop
  | [] => C = A
  | v :: rest =>
      v ∉ A ∧
        3 * k ≤ 8 * ((H.neighborFinset v).filter (fun u => u ∈ A)).card ∧
          IsClosureInsertion H k (insert v A) C rest

lemma IsClosureInsertion.union_eq
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (k : ℕ) {A C : Finset V} {l : List V}
    (h : IsClosureInsertion H k A C l) : A ∪ l.toFinset = C := by
  induction l generalizing A C with
  | nil => simpa [IsClosureInsertion] using h.symm
  | cons v rest ih =>
      change v ∉ A ∧
        3 * k ≤ 8 * ((H.neighborFinset v).filter (fun u => u ∈ A)).card ∧
          IsClosureInsertion H k (insert v A) C rest at h
      have hrest : insert v A ∪ rest.toFinset = C := ih h.2.2
      rw [← hrest]
      simp [List.toFinset_cons, Finset.insert_union]

lemma IsClosureInsertion.disjoint
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (k : ℕ) {A C : Finset V} {l : List V}
    (h : IsClosureInsertion H k A C l) : Disjoint A l.toFinset := by
  induction l generalizing A C with
  | nil => simp
  | cons v rest ih =>
      change v ∉ A ∧
        3 * k ≤ 8 * ((H.neighborFinset v).filter (fun u => u ∈ A)).card ∧
          IsClosureInsertion H k (insert v A) C rest at h
      have hrest := ih h.2.2
      refine Finset.disjoint_left.mpr ?_
      intro u huA hu
      rcases List.mem_cons.mp (List.mem_toFinset.mp hu) with huv | hurest
      · subst u
        exact h.1 huA
      · exact (Finset.disjoint_left.mp hrest)
          (Finset.mem_insert.mpr (Or.inr huA)) (List.mem_toFinset.mpr hurest)

lemma IsClosureInsertion.nodup
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (k : ℕ) {A C : Finset V} {l : List V}
    (h : IsClosureInsertion H k A C l) : l.Nodup := by
  induction l generalizing A C with
  | nil => simp
  | cons v rest ih =>
      change v ∉ A ∧
        3 * k ≤ 8 * ((H.neighborFinset v).filter (fun u => u ∈ A)).card ∧
          IsClosureInsertion H k (insert v A) C rest at h
      have hrestDisjoint := IsClosureInsertion.disjoint H k h.2.2
      have hvrest : v ∉ rest.toFinset := by
        intro hv
        exact (Finset.disjoint_left.mp hrestDisjoint)
          (Finset.mem_insert_self v A) hv
      exact List.nodup_cons.mpr ⟨by simpa using hvrest, ih h.2.2⟩

lemma IsClosureInsertion.card_eq
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (k : ℕ) {A C : Finset V} {l : List V}
    (h : IsClosureInsertion H k A C l) : C.card = A.card + l.length := by
  rw [← h.union_eq]
  rw [Finset.card_union_of_disjoint (IsClosureInsertion.disjoint H k h)]
  rw [List.toFinset_card_of_nodup (IsClosureInsertion.nodup H k h)]

lemma internalNeighborSum_eq_external_add
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (δ : ℕ) (Q : Finset V) (hreg : H.IsRegularOfDegree δ) :
    internalNeighborSum H Q + externalNeighborSum H Q = δ * Q.card := by
  classical
  unfold internalNeighborSum externalNeighborSum
  rw [← Finset.sum_add_distrib]
  calc
    (∑ v ∈ Q, (((H.neighborFinset v).filter (fun u => u ∈ Q)).card +
        ((H.neighborFinset v).filter (fun u => u ∉ Q)).card)) =
        ∑ v ∈ Q, (H.neighborFinset v).card := by
      apply Finset.sum_congr rfl
      intro v hv
      exact Finset.card_filter_add_card_filter_not
        (s := H.neighborFinset v) (p := fun u => u ∈ Q)
    _ = ∑ _v ∈ Q, δ := by
      apply Finset.sum_congr rfl
      intro v hv
      exact (H.card_neighborFinset_eq_degree v).trans (hreg.degree_eq v)
    _ = δ * Q.card := by simp [mul_comm]

lemma internalNeighborSum_insert
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (Q : Finset V) (v : V) (hv : v ∉ Q) :
    internalNeighborSum H (insert v Q) =
      internalNeighborSum H Q +
        2 * ((H.neighborFinset v).filter (fun u => u ∈ Q)).card := by
  classical
  have hterm : ∀ w ∈ Q,
      ((H.neighborFinset w).filter (fun u => u ∈ insert v Q)).card =
        ((H.neighborFinset w).filter (fun u => u ∈ Q)).card +
          if H.Adj w v then 1 else 0 := by
    intro w hw
    by_cases hadj : H.Adj w v
    · have hfilter :
          (H.neighborFinset w).filter (fun u => u ∈ insert v Q) =
            insert v ((H.neighborFinset w).filter (fun u => u ∈ Q)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert, H.mem_neighborFinset]
        constructor
        · rintro ⟨hwu, huv | huQ⟩
          · exact Or.inl huv
          · exact Or.inr ⟨hwu, huQ⟩
        · intro hu
          rcases hu with huv | ⟨hwu, huQ⟩
          · subst u
            exact ⟨hadj, Or.inl rfl⟩
          · exact ⟨hwu, Or.inr huQ⟩
      have hnot : v ∉ (H.neighborFinset w).filter (fun u => u ∈ Q) := by
        simp [hv]
      rw [hfilter, Finset.card_insert_of_notMem hnot]
      simp [hadj]
    · have hfilter :
          (H.neighborFinset w).filter (fun u => u ∈ insert v Q) =
            (H.neighborFinset w).filter (fun u => u ∈ Q) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert, H.mem_neighborFinset]
        constructor
        · rintro ⟨hwu, huv | huQ⟩
          · exact False.elim (hadj (by simpa [huv] using hwu))
          · exact ⟨hwu, huQ⟩
        · rintro ⟨hwu, huQ⟩
          exact ⟨hwu, Or.inr huQ⟩
      rw [hfilter]
      simp [hadj]
  unfold internalNeighborSum
  rw [Finset.sum_insert hv]
  have hself :
      ((H.neighborFinset v).filter (fun u => u ∈ insert v Q)).card =
        ((H.neighborFinset v).filter (fun u => u ∈ Q)).card := by
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert, H.mem_neighborFinset]
    constructor
    · rintro ⟨hvu, huv | huQ⟩
      · subst u
        exact False.elim (H.irrefl hvu)
      · exact ⟨hvu, huQ⟩
    · rintro ⟨hvu, huQ⟩
      exact ⟨hvu, Or.inr huQ⟩
  rw [hself]
  calc
    ((H.neighborFinset v).filter (fun u => u ∈ Q)).card +
        ∑ w ∈ Q, ((H.neighborFinset w).filter (fun u => u ∈ insert v Q)).card =
        ((H.neighborFinset v).filter (fun u => u ∈ Q)).card +
          ∑ w ∈ Q, (((H.neighborFinset w).filter (fun u => u ∈ Q)).card +
            if H.Adj w v then 1 else 0) := by
      apply congrArg (fun n => ((H.neighborFinset v).filter (fun u => u ∈ Q)).card + n)
      apply Finset.sum_congr rfl
      intro w hw
      exact hterm w hw
    _ = internalNeighborSum H Q +
        ((H.neighborFinset v).filter (fun u => u ∈ Q)).card +
          ∑ w ∈ Q, if H.Adj w v then 1 else 0 := by
      rw [Finset.sum_add_distrib]
      simp only [internalNeighborSum]
      omega
    _ = internalNeighborSum H Q +
        ((H.neighborFinset v).filter (fun u => u ∈ Q)).card +
          ((H.neighborFinset v).filter (fun u => u ∈ Q)).card := by
      have hcount :
          (∑ w ∈ Q, if H.Adj w v then 1 else 0) =
            ((H.neighborFinset v).filter (fun u => u ∈ Q)).card := by
        rw [Finset.sum_boole]
        apply congrArg Finset.card
        ext w
        simp [H.mem_neighborFinset, H.adj_comm, and_comm]
      rw [hcount]
    _ = internalNeighborSum H Q +
        2 * ((H.neighborFinset v).filter (fun u => u ∈ Q)).card := by omega

lemma IsClosureInsertion.internal_gain
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (k : ℕ) {A C : Finset V} {l : List V}
    (h : IsClosureInsertion H k A C l) :
    4 * internalNeighborSum H A + k * (3 * l.length) ≤
      4 * internalNeighborSum H C := by
  induction l generalizing A C with
  | nil =>
      change C = A at h
      subst C
      simp
  | cons v rest ih =>
      change v ∉ A ∧
        3 * k ≤ 8 * ((H.neighborFinset v).filter (fun u => u ∈ A)).card ∧
          IsClosureInsertion H k (insert v A) C rest at h
      have hlocal :
          4 * internalNeighborSum H A + 3 * k ≤
            4 * internalNeighborSum H (insert v A) := by
        rw [internalNeighborSum_insert H A v h.1]
        omega
      have htail := ih h.2.2
      change 4 * internalNeighborSum H A + k * (3 * (rest.length + 1)) ≤
        4 * internalNeighborSum H C
      calc
        4 * internalNeighborSum H A + k * (3 * (rest.length + 1)) =
            (4 * internalNeighborSum H A + 3 * k) + k * (3 * rest.length) := by ring
        _ ≤ 4 * internalNeighborSum H (insert v A) + k * (3 * rest.length) :=
          Nat.add_le_add_right hlocal _
        _ ≤ 4 * internalNeighborSum H C := htail

/-- If `H` is `δ`-regular, `k > 0`, `C` is obtained from `A` by closure insertion and `C` has edge
expansion at least `δ - k/4`, then `2 |C| ≤ 3 |A|`. -/
theorem feigeKilian_closure_card_le
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (δ k : ℕ) (hreg : H.IsRegularOfDegree δ) (hk : 0 < k)
    {A C : Finset V} {l : List V}
    (horder : IsClosureInsertion H k A C l)
    (hexpand : edgeExpansionAtLeast H δ k C) :
    2 * C.card ≤ 3 * A.card := by
  change 4 * δ * C.card ≤ 4 * externalNeighborSum H C + k * C.card at hexpand
  have hsum := internalNeighborSum_eq_external_add H δ C hreg
  have hexpand' : 4 * (δ * C.card) ≤
      4 * externalNeighborSum H C + k * C.card := by
    simpa [mul_assoc] using hexpand
  have hinter : 4 * internalNeighborSum H C ≤ k * C.card := by
    omega
  have hgain := IsClosureInsertion.internal_gain H k horder
  have hgain' : k * (3 * l.length) ≤ 4 * internalNeighborSum H C := by
    omega
  have hprod : k * (3 * l.length) ≤ k * C.card := hgain'.trans hinter
  have hlen : 3 * l.length ≤ C.card := Nat.le_of_mul_le_mul_left hprod hk
  have hcard := IsClosureInsertion.card_eq H k horder
  omega

/-- The number of edges from `Q` into `C`, counted from the vertices of `Q`. -/
def protectedNeighborSum
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (C Q : Finset V) : ℕ :=
  ∑ v ∈ Q, ((H.neighborFinset v).filter (fun u => u ∈ C)).card

/-- The number of edges from `Q` to vertices outside `C ∪ Q`, counted from the vertices of `Q`. -/
def relativeExternalNeighborSum
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (C Q : Finset V) : ℕ :=
  ∑ v ∈ Q, ((H.neighborFinset v).filter (fun u => u ∉ C ∪ Q)).card

lemma externalNeighborSum_eq_protected_add_relative
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (C Q : Finset V) (hdisjoint : Disjoint C Q) :
    externalNeighborSum H Q =
      protectedNeighborSum H C Q + relativeExternalNeighborSum H C Q := by
  classical
  have hCnotQ : ∀ u, u ∈ C → u ∉ Q := by
    intro u huC huQ
    exact (Finset.disjoint_left.mp hdisjoint) huC huQ
  unfold externalNeighborSum protectedNeighborSum relativeExternalNeighborSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have hCfilter :
      ((H.neighborFinset v).filter (fun u => u ∉ Q)).filter (fun u => u ∈ C) =
        (H.neighborFinset v).filter (fun u => u ∈ C) := by
    ext u
    simp only [Finset.mem_filter, H.mem_neighborFinset]
    aesop
  have hRfilter :
      ((H.neighborFinset v).filter (fun u => u ∉ Q)).filter (fun u => u ∉ C) =
        (H.neighborFinset v).filter (fun u => u ∉ C ∪ Q) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (H.neighborFinset v).filter (fun u => u ∉ Q)) (p := fun u => u ∈ C)
  rw [hCfilter, hRfilter] at hcard
  exact hcard.symm

/-- The relative peeling step in the proof of Lemma 15: `v ∈ Q` has at least `δ - k` neighbours
outside `A ∪ Q`, where the edges at `A` are already oriented. -/
def orientationBoundaryStepRelative
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (δ k : ℕ) (A Q : Finset V) (v : V) : Prop :=
  v ∈ Q ∧
    δ ≤ ((H.neighborFinset v).filter (fun u => u ∉ A ∪ Q)).card + k

/-- If `C` and `Q` are disjoint, `Q` is nonempty with edge expansion at least `δ - k/4`, and every
vertex of `Q` has fewer than `3k/8` neighbours in `C`, then some vertex of `Q` satisfies the
relative peeling step: it has at least `δ - k` neighbours outside `C ∪ Q`. -/
theorem feigeKilian_exists_relative_boundary_step
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (δ k : ℕ) (C Q : Finset V)
    (hQ : Q.Nonempty) (hdisjoint : Disjoint C Q)
    (hexpand : edgeExpansionAtLeast H δ k Q)
    (hprotected : ∀ v ∈ Q, 8 * ((H.neighborFinset v).filter
      (fun u => u ∈ C)).card < 3 * k) :
    ∃ v, orientationBoundaryStepRelative H δ k C Q v := by
  classical
  have hprot : 8 * protectedNeighborSum H C Q < 3 * k * Q.card := by
    unfold protectedNeighborSum
    have hsum :
        (∑ v ∈ Q, 8 * ((H.neighborFinset v).filter
          (fun u => u ∈ C)).card) < ∑ v ∈ Q, 3 * k := by
      apply Finset.sum_lt_sum
      · intro v hv
        exact (hprotected v hv).le
      · rcases hQ with ⟨v, hv⟩
        exact ⟨v, hv, hprotected v hv⟩
    calc
      8 * (∑ v ∈ Q, ((H.neighborFinset v).filter
          (fun u => u ∈ C)).card) =
          ∑ v ∈ Q, 8 * ((H.neighborFinset v).filter
            (fun u => u ∈ C)).card := by rw [Finset.mul_sum]
      _ < ∑ v ∈ Q, 3 * k := hsum
      _ = 3 * k * Q.card := by simp [mul_comm]
  change 4 * δ * Q.card ≤ 4 * externalNeighborSum H Q + k * Q.card at hexpand
  have hexpand2 := Nat.mul_le_mul_left 2 hexpand
  have hexpand2' : 8 * (δ * Q.card) ≤
      8 * externalNeighborSum H Q + 2 * k * Q.card := by
    calc
      8 * (δ * Q.card) = 2 * (4 * (δ * Q.card)) := by ring
      _ ≤ 2 * (4 * externalNeighborSum H Q + k * Q.card) := by
        convert hexpand2 using 1; ring
      _ = 8 * externalNeighborSum H Q + 2 * k * Q.card := by ring
  have hsplit := externalNeighborSum_eq_protected_add_relative H C Q hdisjoint
  rw [hsplit] at hexpand2'
  have hexpand2'' : 8 * (δ * Q.card) ≤
      8 * protectedNeighborSum H C Q +
        8 * relativeExternalNeighborSum H C Q + 2 * k * Q.card := by
    calc
      8 * (δ * Q.card) ≤
          8 * (protectedNeighborSum H C Q +
            relativeExternalNeighborSum H C Q) + 2 * k * Q.card := hexpand2'
      _ = 8 * protectedNeighborSum H C Q +
          8 * relativeExternalNeighborSum H C Q + 2 * k * Q.card := by ring
  have hrelLower : 8 * (δ * Q.card) <
      8 * relativeExternalNeighborSum H C Q + 5 * k * Q.card := by
    have hupper :
        8 * protectedNeighborSum H C Q +
            8 * relativeExternalNeighborSum H C Q + 2 * k * Q.card <
          3 * k * Q.card + 8 * relativeExternalNeighborSum H C Q +
            2 * k * Q.card := by
      omega
    calc
      8 * (δ * Q.card) ≤
          8 * protectedNeighborSum H C Q +
            8 * relativeExternalNeighborSum H C Q + 2 * k * Q.card :=
        hexpand2''
      _ < 3 * k * Q.card + 8 * relativeExternalNeighborSum H C Q +
          2 * k * Q.card := hupper
      _ = 8 * relativeExternalNeighborSum H C Q + 5 * k * Q.card := by ring
  by_contra hno
  have hbad : ∀ v ∈ Q,
      ((H.neighborFinset v).filter (fun u => u ∉ C ∪ Q)).card + k < δ := by
    intro v hv
    by_contra hnot
    apply hno
    refine ⟨v, hv, ?_⟩
    exact Nat.le_of_not_gt hnot
  have hbadSum0 :
      (∑ v ∈ Q, (((H.neighborFinset v).filter
        (fun u => u ∉ C ∪ Q)).card + k)) < δ * Q.card := by
    have hsum :
        (∑ v ∈ Q, (((H.neighborFinset v).filter
          (fun u => u ∉ C ∪ Q)).card + k)) < ∑ v ∈ Q, δ := by
      apply Finset.sum_lt_sum
      · intro v hv
        exact (hbad v hv).le
      · rcases hQ with ⟨v, hv⟩
        exact ⟨v, hv, hbad v hv⟩
    simpa [mul_comm] using hsum
  have hbadSum :
      relativeExternalNeighborSum H C Q + k * Q.card < δ * Q.card := by
    calc
      relativeExternalNeighborSum H C Q + k * Q.card =
          (∑ v ∈ Q, (((H.neighborFinset v).filter
            (fun u => u ∉ C ∪ Q)).card + k)) := by
        simp [relativeExternalNeighborSum, Finset.sum_add_distrib, mul_comm]
      _ < δ * Q.card := hbadSum0
  have hbad8 :
      8 * relativeExternalNeighborSum H C Q + 8 * k * Q.card <
        8 * (δ * Q.card) := by
    have h := (Nat.mul_lt_mul_left (by norm_num : (0 : ℕ) < 8)).2 hbadSum
    calc
      8 * relativeExternalNeighborSum H C Q + 8 * k * Q.card =
          8 * (relativeExternalNeighborSum H C Q + k * Q.card) := by ring
      _ < 8 * (δ * Q.card) := h
  have hfive : 5 * k * Q.card ≤ 8 * k * Q.card := by
    calc
      5 * k * Q.card = 5 * (k * Q.card) := by ring
      _ ≤ 8 * (k * Q.card) :=
        Nat.mul_le_mul_right (k * Q.card) (by omega)
      _ = 8 * k * Q.card := by ring
  have hupper :
      8 * relativeExternalNeighborSum H C Q + 5 * k * Q.card <
        8 * (δ * Q.card) := by
    exact (lt_of_le_of_lt (Nat.add_le_add_left hfive _) hbad8)
  exact (Nat.not_lt_of_ge hupper.le) hrelLower

/-- Every set `A` has a closure: a closure insertion order from `A` to some `C` such that every
vertex outside `C` has fewer than `3k/8` neighbours in `C`. -/
theorem feigeKilian_exists_closure_insertion
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] (k : ℕ) (A : Finset V) :
    ∃ C l, IsClosureInsertion H k A C l ∧
      ∀ v, v ∉ C →
        8 * ((H.neighborFinset v).filter (fun u => u ∈ C)).card < 3 * k := by
  have haux : ∀ R : Finset V,
      ∃ C l, IsClosureInsertion H k (Finset.univ \ R) C l ∧
        ∀ v, v ∉ C →
          8 * ((H.neighborFinset v).filter (fun u => u ∈ C)).card < 3 * k := by
    intro R
    induction R using Finset.strongInductionOn with
    | _ R ih =>
        by_cases hgood : ∃ v ∈ R, 3 * k ≤
            8 * ((H.neighborFinset v).filter
              (fun u => u ∈ Finset.univ \ R)).card
        · obtain ⟨v, hvR, hv⟩ := hgood
          obtain ⟨C, l, horder, hclosed⟩ := ih (R.erase v)
            (Finset.erase_ssubset hvR)
          have hAeq : Finset.univ \ R.erase v =
              insert v (Finset.univ \ R) := by
            ext u
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.mem_erase, Finset.mem_insert]
            tauto
          refine ⟨C, v :: l, ?_, hclosed⟩
          change v ∉ Finset.univ \ R ∧
            3 * k ≤ 8 * ((H.neighborFinset v).filter
              (fun u => u ∈ Finset.univ \ R)).card ∧
              IsClosureInsertion H k (insert v (Finset.univ \ R)) C l
          refine ⟨?_, hv, ?_⟩
          · simpa using hvR
          · simpa [← hAeq] using horder
        · refine ⟨Finset.univ \ R, [], ?_, ?_⟩
          · simp [IsClosureInsertion]
          · intro v hvC
            have hvR : v ∈ R := by simpa using hvC
            apply Nat.lt_of_not_ge
            intro hv
            exact hgood ⟨v, hvR, hv⟩
  obtain ⟨C, l, horder, hclosed⟩ := haux (Finset.univ \ A)
  have hAeq : Finset.univ \ (Finset.univ \ A) = A := by simp
  refine ⟨C, l, ?_, hclosed⟩
  simpa [hAeq] using horder

lemma IsClosureInsertion.prefix
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (k : ℕ) {A C : Finset V} {l : List V}
    (h : IsClosureInsertion H k A C l) (t : ℕ) :
    ∃ C', IsClosureInsertion H k A C' (l.take t) ∧ C' ⊆ C := by
  induction l generalizing A C t with
  | nil =>
      change C = A at h
      subst C
      exact ⟨A, by simp [IsClosureInsertion], by simp⟩
  | cons v rest ih =>
      change v ∉ A ∧
        3 * k ≤ 8 * ((H.neighborFinset v).filter (fun u => u ∈ A)).card ∧
          IsClosureInsertion H k (insert v A) C rest at h
      cases t with
      | zero =>
          refine ⟨A, ?_, ?_⟩
          · simp [IsClosureInsertion]
          · rw [← h.2.2.union_eq]
            exact (Finset.subset_insert v A).trans Finset.subset_union_left
      | succ t =>
          obtain ⟨C', hprefix, hsubset⟩ := ih h.2.2 t
          refine ⟨C', ?_, hsubset⟩
          change IsClosureInsertion H k A C' (v :: rest.take t)
          exact ⟨h.1, h.2.1, hprefix⟩

/-- If `H` is `δ`-regular, `k > 0`, `3 |A| < 2m` and every set of at most `m` vertices has edge
expansion at least `δ - k/4`, then `A` has a closure `C` with `|C| ≤ m`; in particular `C` itself
expands and every vertex outside `C` has fewer than `3k/8` neighbours in `C`. -/
theorem feigeKilian_exists_range_safe_closure
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] (δ k m : ℕ) (hreg : H.IsRegularOfDegree δ)
    (hk : 0 < k) (A : Finset V) (hslack : 3 * A.card < 2 * m)
    (hexpand : ∀ Q : Finset V, Q.card ≤ m → edgeExpansionAtLeast H δ k Q) :
    ∃ C l, IsClosureInsertion H k A C l ∧ C.card ≤ m ∧
      edgeExpansionAtLeast H δ k C ∧
        ∀ v, v ∉ C →
          8 * ((H.neighborFinset v).filter (fun u => u ∈ C)).card < 3 * k := by
  obtain ⟨C, l, horder, hclosed⟩ :=
    feigeKilian_exists_closure_insertion H k A
  have hAcard : A.card ≤ m := by omega
  have hcard := IsClosureInsertion.card_eq H k horder
  have hCcard : C.card ≤ m := by
    by_contra hnot
    have hmlt : m < C.card := Nat.lt_of_not_ge hnot
    have ht : m - A.card ≤ l.length := by omega
    obtain ⟨Cp, hp, hpsub⟩ := IsClosureInsertion.prefix H k horder (m - A.card)
    have htlength : (l.take (m - A.card)).length = m - A.card :=
      List.length_take_of_le ht
    have hpcard := IsClosureInsertion.card_eq H k hp
    have hCpSize : Cp.card = m := by omega
    have hCpBound := feigeKilian_closure_card_le H δ k hreg hk hp
      (hexpand Cp hCpSize.le)
    omega
  refine ⟨C, l, horder, hCcard, hexpand C hCcard, hclosed⟩

/-- A list is a valid relative peeling order for `Q` outside the protected set `A`. -/
def IsRelativePeeling
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (δ k : ℕ) (A : Finset V) : Finset V → List V → Prop
  | Q, [] => Q = ∅
  | Q, v :: rest =>
      orientationBoundaryStepRelative H δ k A Q v ∧
        IsRelativePeeling H δ k A (Q.erase v) rest

lemma exists_isRelativePeeling
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (δ k m : ℕ) (A : Finset V)
    (hstep : ∀ Q : Finset V, Q.Nonempty → Disjoint A Q → (A ∪ Q).card ≤ m →
      ∃ v, orientationBoundaryStepRelative H δ k A Q v) :
    ∀ Q : Finset V, Disjoint A Q → (A ∪ Q).card ≤ m →
      ∃ l : List V, IsRelativePeeling H δ k A Q l := by
  classical
  intro Q
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
      intro hAQ hQ
      by_cases hzero : Q = ∅
      · refine ⟨[], ?_⟩
        change Q = ∅
        exact hzero
      · obtain ⟨v, hv⟩ := hstep Q (Finset.nonempty_iff_ne_empty.mpr hzero) hAQ hQ
        have hsub : A ∪ Q.erase v ⊆ A ∪ Q :=
          Finset.union_subset_union (by intro u hu; exact hu)
            (Finset.erase_subset _ _)
        have hle : (A ∪ Q.erase v).card ≤ m :=
          (Finset.card_le_card hsub).trans hQ
        have hAQerase : Disjoint A (Q.erase v) := by
          refine Finset.disjoint_left.mpr ?_
          intro u huA huErase
          exact (Finset.disjoint_left.mp hAQ) huA
            (Finset.mem_erase.mp huErase).2
        obtain ⟨l, hl⟩ := ih (Q.erase v) (Finset.erase_ssubset hv.1)
          hAQerase hle
        exact ⟨v :: l, ⟨hv, hl⟩⟩

lemma IsRelativePeeling.toFinset_eq
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    (δ k : ℕ) (A : Finset V) {Q : Finset V} {l : List V}
    (h : IsRelativePeeling H δ k A Q l) : l.toFinset = Q := by
  induction l generalizing Q with
  | nil =>
      change Q = ∅ at h
      exact h.symm
  | cons v rest ih =>
      change orientationBoundaryStepRelative H δ k A Q v ∧
        IsRelativePeeling H δ k A (Q.erase v) rest at h
      have hv : v ∈ Q := h.1.1
      have hrest : rest.toFinset = Q.erase v :=
        ih h.2
      rw [List.toFinset_cons, hrest]
      exact Finset.insert_erase hv

/-- The orientation equal to `base` on every edge with an endpoint in `A`, and to the peeling
orientation of `l` on all other edges. -/
def peelerExtensionOrientation [LinearOrder V]
    (A : Finset V) (base : V → V → Bool)
    (l : List V) (x y : V) : Bool :=
  if x ∈ A ∨ y ∈ A then base x y else peelerOrientation l x y

lemma peelerExtensionOrientation_consistent [LinearOrder V]
    (A : Finset V) (base : V → V → Bool) (l : List V)
    (hbase : ∀ ⦃x y : V⦄, x ≠ y → base x y = Bool.not (base y x)) :
    ∀ ⦃x y : V⦄, x ≠ y →
      peelerExtensionOrientation A base l x y =
        Bool.not (peelerExtensionOrientation A base l y x) := by
  intro x y hxy
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp [peelerExtensionOrientation, hx, hy, hbase hxy]
  · simp [peelerExtensionOrientation, hx, hy, hbase hxy]
  · simp [peelerExtensionOrientation, hx, hy, hbase hxy]
  · simp [peelerExtensionOrientation, hx, hy,
      peelerOrientation_consistent l hxy]

lemma peeler_extension_orientation_head_fed
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V]
    (δ k : ℕ) (A Q : Finset V) (v : V) (rest : List V)
    (base : V → V → Bool)
    (hbound : orientationBoundaryStepRelative H δ k A Q v)
    (hrest : ∀ u ∈ rest, u ∈ Q)
    (hdisjoint : Disjoint A Q)
    (hreg : H.IsRegularOfDegree δ) :
    orientationFed H k v
      (fun u => peelerExtensionOrientation A base (v :: rest) v u) := by
  classical
  let N := H.neighborFinset v
  let B := N.filter (fun u => u ∉ A ∪ Q)
  change v ∈ Q ∧
    δ ≤ ((H.neighborFinset v).filter
      (fun u => u ∉ A ∪ Q)).card + k at hbound
  have hvA : v ∉ A := by
    intro hvA
    exact (Finset.disjoint_left.mp hdisjoint) hvA hbound.1
  have hawaySub :
      (N.filter (fun u =>
        peelerExtensionOrientation A base (v :: rest) v u = false)) ⊆ N \ B := by
    intro u hu
    have huN : u ∈ N := (Finset.mem_filter.mp hu).1
    refine Finset.mem_sdiff.mpr ⟨huN, ?_⟩
    intro huB
    have huout : u ∉ A ∪ Q := (Finset.mem_filter.mp huB).2
    have huA : u ∉ A := by
      intro huA
      exact huout (Finset.mem_union.mpr (Or.inl huA))
    have huQ : u ∉ Q := by
      intro huQ
      exact huout (Finset.mem_union.mpr (Or.inr huQ))
    have huv : u ≠ v := by
      intro huv
      subst u
      exact H.notMem_neighborFinset_self v huN
    have hurest : u ∉ rest := by
      intro hur
      exact huQ (hrest u hur)
    have horient :
        peelerExtensionOrientation A base (v :: rest) v u = true := by
      simp [peelerExtensionOrientation, huA, hvA, peelerOrientation, huv, hurest]
    have huaway :
        peelerExtensionOrientation A base (v :: rest) v u = false :=
      (Finset.mem_filter.mp hu).2
    rw [horient] at huaway
    simp at huaway
  have hBsub : B ⊆ N := Finset.filter_subset _ _
  have hpartition : (N \ B).card + B.card = N.card :=
    Finset.card_sdiff_add_card_eq_card hBsub
  have hdegree : N.card = δ := by
    simpa [N, H.card_neighborFinset_eq_degree] using hreg.degree_eq v
  have hboundary : δ ≤ B.card + k := by
    simpa [B, N] using hbound.2
  have hcomp : (N \ B).card ≤ k := by
    omega
  change (N.filter (fun u =>
    peelerExtensionOrientation A base (v :: rest) v u = false)).card ≤ k
  exact (Finset.card_le_card hawaySub).trans hcomp

lemma peeler_extension_orientation_fed
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V]
    (δ k : ℕ) (A : Finset V) (base : V → V → Bool)
    {Q : Finset V} {l : List V}
    (hpeel : IsRelativePeeling H δ k A Q l)
    (hdisjoint : Disjoint A Q)
    (hreg : H.IsRegularOfDegree δ) :
    ∀ v ∈ Q, orientationFed H k v
      (fun u => peelerExtensionOrientation A base l v u) := by
  classical
  induction l generalizing Q with
  | nil =>
      change Q = ∅ at hpeel
      subst Q
      simp
  | cons v rest ih =>
      change orientationBoundaryStepRelative H δ k A Q v ∧
        IsRelativePeeling H δ k A (Q.erase v) rest at hpeel
      have hv : v ∈ Q := hpeel.1.1
      have hrestFinset : rest.toFinset = Q.erase v :=
        IsRelativePeeling.toFinset_eq H δ k A hpeel.2
      have hrestQ : ∀ u ∈ rest, u ∈ Q := by
        intro u hu
        have huerase : u ∈ Q.erase v := by
          rw [← hrestFinset]
          exact List.mem_toFinset.mpr hu
        exact (Finset.mem_erase.mp huerase).2
      have hdisjointRest : Disjoint A (Q.erase v) := by
        refine Finset.disjoint_left.mpr ?_
        intro u huA huerase
        exact (Finset.disjoint_left.mp hdisjoint) huA
          (Finset.mem_erase.mp huerase).2
      intro w hw
      by_cases hwv : w = v
      · subst w
        exact peeler_extension_orientation_head_fed H δ k A Q v rest base
          hpeel.1 hrestQ hdisjoint hreg
      · have hwerase : w ∈ Q.erase v := Finset.mem_erase.mpr ⟨hwv, hw⟩
        have hrec :
            ((H.neighborFinset w).filter (fun u =>
              peelerExtensionOrientation A base rest w u = false)).card ≤ k := by
          simpa [orientationFed] using ih hpeel.2 hdisjointRest w hwerase
        have hawaySub :
            (H.neighborFinset w).filter (fun u =>
              peelerExtensionOrientation A base (v :: rest) w u = false) ⊆
              (H.neighborFinset w).filter (fun u =>
                peelerExtensionOrientation A base rest w u = false) := by
          intro u hu
          have huN : u ∈ H.neighborFinset w := (Finset.mem_filter.mp hu).1
          have huaway :
              peelerExtensionOrientation A base (v :: rest) w u = false :=
            (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨huN, ?_⟩
          by_cases huv : u = v
          · have hwA : w ∉ A := by
              intro hwA
              exact (Finset.disjoint_left.mp hdisjoint) hwA hw
            have hvA : v ∉ A := by
              intro hvA
              exact (Finset.disjoint_left.mp hdisjoint) hvA hv
            have hwr : w ∈ rest := by
              rw [← List.mem_toFinset, hrestFinset]
              exact Finset.mem_erase.mpr ⟨hwv, hw⟩
            subst u
            have horient :
                peelerExtensionOrientation A base (v :: rest) w v = true := by
              simp [peelerExtensionOrientation, hwA, hvA, peelerOrientation, hwv, hwr]
            rw [horient] at huaway
            simp at huaway
          · by_cases hwA : w ∈ A <;> by_cases huA : u ∈ A
            · simpa [peelerExtensionOrientation, hwA, huA] using huaway
            · simpa [peelerExtensionOrientation, hwA, huA] using huaway
            · simpa [peelerExtensionOrientation, hwA, huA] using huaway
            · simp [peelerExtensionOrientation, hwA, huA,
                peelerOrientation, hwv, huv] at huaway ⊢
              exact huaway
        change ((H.neighborFinset w).filter (fun u =>
          peelerExtensionOrientation A base (v :: rest) w u = false)).card ≤ k
        exact (Finset.card_le_card hawaySub).trans hrec

/-- The two-step orientation in the proof of Lemma 15 of Feige--Kilian. Suppose `H` is
`δ`-regular, every nonempty set of at most `m` vertices contains a peeling vertex, `|A| ≤ m`, and
every nonempty `Q` disjoint from `A` with `|A ∪ Q| ≤ m` contains a relative peeling vertex. Then
for every `B` disjoint from `A` with `|A ∪ B| ≤ m` there are consistent orientations `oA`,
feeding `A`, and `oAB`, feeding `A ∪ B` and agreeing with `oA` on every edge with an endpoint in
`A`. -/
theorem feigeKilian_exists_orientation_extension
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V]
    (δ k m : ℕ)
    (hreg : H.IsRegularOfDegree δ)
    (hstep : ∀ Q : Finset V, Q.Nonempty → Q.card ≤ m →
      ∃ v, orientationBoundaryStep H δ k Q v)
    (A : Finset V) (hA : A.card ≤ m)
    (hstepRelative : ∀ Q : Finset V, Q.Nonempty → Disjoint A Q →
      (A ∪ Q).card ≤ m →
      ∃ v, orientationBoundaryStepRelative H δ k A Q v)
    (B : Finset V) (hdisjoint : Disjoint A B)
    (hAB : (A ∪ B).card ≤ m) :
    ∃ oA oAB : V → V → Bool,
      (∀ ⦃x y⦄, x ≠ y → oA x y = Bool.not (oA y x)) ∧
        (∀ ⦃x y⦄, x ≠ y → oAB x y = Bool.not (oAB y x)) ∧
          (∀ ⦃x y⦄, x ∈ A ∨ y ∈ A → oAB x y = oA x y) ∧
            (∀ v ∈ A, orientationFed H k v (oA v)) ∧
              (∀ v ∈ A ∪ B, orientationFed H k v (oAB v)) := by
  obtain ⟨lA, hlA⟩ := exists_isPeeling H δ k m hstep A hA
  obtain ⟨lB, hlB⟩ := exists_isRelativePeeling H δ k m A hstepRelative B hdisjoint hAB
  let oA : V → V → Bool := fun x y => peelerOrientation lA x y
  let oAB : V → V → Bool := peelerExtensionOrientation A oA lB
  have hoA : ∀ ⦃x y⦄, x ≠ y → oA x y = Bool.not (oA y x) := by
    intro x y hxy
    exact peelerOrientation_consistent lA hxy
  have hoAB : ∀ ⦃x y⦄, x ≠ y → oAB x y = Bool.not (oAB y x) := by
    intro x y hxy
    exact peelerExtensionOrientation_consistent A oA lB hoA hxy
  have hfeedA : ∀ v ∈ A, orientationFed H k v (oA v) := by
    intro v hv
    simpa [oA] using peeler_orientation_fed H δ k hlA hreg v hv
  have hfeedB : ∀ v ∈ B, orientationFed H k v (oAB v) := by
    intro v hv
    simpa [oAB] using
      peeler_extension_orientation_fed H δ k A oA hlB hdisjoint hreg v hv
  have hagree : ∀ ⦃x y⦄, x ∈ A ∨ y ∈ A → oAB x y = oA x y := by
    intro x y hxy
    simp [oAB, peelerExtensionOrientation, hxy]
  have hfeedAExt : ∀ v ∈ A, orientationFed H k v (oAB v) := by
    intro v hv
    have hsame : oAB v = oA v := by
      funext u
      simp [oAB, peelerExtensionOrientation, hv]
    rw [hsame]
    exact hfeedA v hv
  refine ⟨oA, oAB, hoA, hoAB, hagree, hfeedA, ?_⟩
  intro v hv
  rcases Finset.mem_union.mp hv with hvA | hvB
  · exact hfeedAExt v hvA
  · exact hfeedB v hvB

/-- Acceptance for the orientation game: both endpoints are fed and the common edge agrees. -/
def orientationWins
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    (k : ℕ) (e : H.Dart) (a b : V → Bool) : Prop :=
  orientationFed H k e.fst a ∧
    orientationFed H k e.snd b ∧
      a e.snd = Bool.not (b e.fst)

/-- A finite form of the Y-softness in Lemma 15 of Feige--Kilian. If `H` is `δ`-regular, `k > 0`,
`3a + 4s < 2m` and every set of at most `m` vertices has edge expansion at least `δ - k/4`, then
for every `A` with `|A| ≤ a` there is a consistent orientation `oA` feeding `A` such that every set
`S` of at most `s` darts has a consistent orientation `o`, agreeing with `oA` on the edges at `A`,
under which every dart of `S` is won. -/
theorem feigeKilian_orientation_y_soft_extension
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V]
    (δ k m a s : ℕ)
    (hreg : H.IsRegularOfDegree δ) (hk : 0 < k)
    (hsize : 3 * a + 4 * s < 2 * m)
    (hexpand : ∀ Q : Finset V, Q.card ≤ m → edgeExpansionAtLeast H δ k Q)
    (A : Finset V) (hA : A.card ≤ a) :
    ∃ oA : V → V → Bool,
      (∀ ⦃x y⦄, x ≠ y → oA x y = Bool.not (oA y x)) ∧
        (∀ v ∈ A, orientationFed H k v (oA v)) ∧
          ∀ S : Finset H.Dart, S.card ≤ s →
            ∃ o : V → V → Bool,
              (∀ ⦃x y⦄, x ≠ y → o x y = Bool.not (o y x)) ∧
                (∀ ⦃x y⦄, x ∈ A ∨ y ∈ A → o x y = oA x y) ∧
                  ∀ e ∈ S, orientationWins H k e (o e.fst) (o e.snd) := by
  have hslack : 3 * A.card < 2 * m := by omega
  obtain ⟨C, lC, hCorder, hCcard, hCexp, hCclosed⟩ :=
    feigeKilian_exists_range_safe_closure H δ k m hreg hk A hslack hexpand
  have hA_sub_C : A ⊆ C := by
    rw [← hCorder.union_eq]
    exact Finset.subset_union_left
  have hstep : ∀ Q : Finset V, Q.Nonempty → Q.card ≤ m →
      ∃ v, orientationBoundaryStep H δ k Q v := by
    intro Q hQ hQcard
    exact feigeKilian_exists_boundary_step_of_expansion H δ k Q hQ
      (hexpand Q hQcard)
  have hstepRelative : ∀ Q : Finset V, Q.Nonempty → Disjoint C Q →
      (C ∪ Q).card ≤ m →
      ∃ v, orientationBoundaryStepRelative H δ k C Q v := by
    intro Q hQ hCQ hCQcard
    apply feigeKilian_exists_relative_boundary_step H δ k C Q hQ hCQ
    · exact hexpand Q ((Finset.card_le_card Finset.subset_union_right).trans hCQcard)
    · intro v hvQ
      have hvC : v ∉ C := by
        intro hv
        exact (Finset.disjoint_left.mp hCQ) hv hvQ
      exact hCclosed v hvC
  obtain ⟨lA, hlA⟩ := exists_isPeeling H δ k m hstep C hCcard
  let oC : V → V → Bool := fun x y => peelerOrientation lA x y
  have hoC : ∀ ⦃x y⦄, x ≠ y → oC x y = Bool.not (oC y x) := by
    intro x y hxy
    exact peelerOrientation_consistent lA hxy
  have hfeedC : ∀ v ∈ C, orientationFed H k v (oC v) := by
    intro v hv
    simpa [oC] using peeler_orientation_fed H δ k hlA hreg v hv
  refine ⟨oC, hoC, ?_, ?_⟩
  · intro v hv
    exact hfeedC v (hA_sub_C hv)
  intro S hS
  let E := orientationEndpointCarrier H S
  let B := E \ C
  have hEcard : E.card ≤ 2 * S.card := orientationEndpointCarrier_card_le H S
  have hCEcard : (C ∪ E).card ≤ m := by
    have hCbound : 2 * C.card ≤ 3 * a := by
      have hCboundA := feigeKilian_closure_card_le H δ k hreg hk hCorder hCexp
      omega
    have hSbound : S.card ≤ s := hS
    have hsum : C.card + E.card ≤ m := by
      have hsum2 : 2 * (C.card + E.card) ≤ 3 * a + 4 * s := by
        omega
      omega
    exact (Finset.card_union_le C E).trans hsum
  have hdisjoint : Disjoint C B := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvC hvB
    exact (Finset.mem_sdiff.mp hvB).2 hvC
  have hCBcard : (C ∪ B).card ≤ m := by
    apply (Finset.card_le_card ?_).trans hCEcard
    intro v hv
    rcases Finset.mem_union.mp hv with hvC | hvB
    · exact Finset.mem_union.mpr (Or.inl hvC)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp hvB).1)
  obtain ⟨lB, hlB⟩ :=
    exists_isRelativePeeling H δ k m C hstepRelative B hdisjoint hCBcard
  let oFinal : V → V → Bool := peelerExtensionOrientation C oC lB
  have hoFinal : ∀ ⦃x y⦄, x ≠ y →
      oFinal x y = Bool.not (oFinal y x) := by
    intro x y hxy
    exact peelerExtensionOrientation_consistent C oC lB hoC hxy
  have hagree : ∀ ⦃x y⦄, x ∈ C ∨ y ∈ C → oFinal x y = oC x y := by
    intro x y hxy
    simp [oFinal, peelerExtensionOrientation, hxy]
  have hfeedB : ∀ v ∈ B, orientationFed H k v (oFinal v) := by
    intro v hv
    simpa [oFinal] using
      peeler_extension_orientation_fed H δ k C oC hlB hdisjoint hreg v hv
  have hfeedUnion : ∀ v ∈ C ∪ B, orientationFed H k v (oFinal v) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvC | hvB
    · have hsame : oFinal v = oC v := by
        funext u
        simp [oFinal, peelerExtensionOrientation, hvC]
      rw [hsame]
      exact hfeedC v hvC
    · exact hfeedB v hvB
  refine ⟨oFinal, hoFinal, ?_, ?_⟩
  · intro x y hxy
    apply hagree
    rcases hxy with hxA | hyA
    · exact Or.inl (hA_sub_C hxA)
    · exact Or.inr (hA_sub_C hyA)
  · intro e he
    have hendpoint : ∀ v, v ∈ E → v ∈ C ∪ B := by
      intro v hvE
      by_cases hvC : v ∈ C
      · exact Finset.mem_union.mpr (Or.inl hvC)
      · exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_sdiff.mpr ⟨hvE, hvC⟩))
    have hfst : e.fst ∈ C ∪ B := by
      exact hendpoint e.fst (by
        unfold E orientationEndpointCarrier
        exact Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)
    have hsnd : e.snd ∈ C ∪ B := by
      exact hendpoint e.snd (by
        unfold E orientationEndpointCarrier
        exact Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)
    have hne : e.fst ≠ e.snd := by
      intro h
      have hadj : H.Adj e.fst e.fst := by
        simpa [h] using e.adj
      exact H.irrefl hadj
    exact ⟨hfeedUnion e.fst hfst, hfeedUnion e.snd hsnd, hoFinal hne⟩

/-- If `4 ≤ d`, `0 < t` and `d² t < n`, then `3t + 4t < 2 ⌊n/d⌋`: the size condition of
`feigeKilian_orientation_y_soft_extension` for `a = s = t` and `m = n / d`. -/
lemma feigeKilian_degree_sq_range_slack
    (n d t : ℕ) (hd : 4 ≤ d) (ht : 0 < t)
    (hdegree : d ^ 2 * t < n) :
    3 * t + 4 * t < 2 * (n / d) := by
  have hdpos : 0 < d := by omega
  have hprod : (d * t) * d < n := by
    calc
      (d * t) * d = d ^ 2 * t := by ring
      _ < n := hdegree
  have hdiv : d * t ≤ n / d :=
    (Nat.le_div_iff_mul_le hdpos).2 hprod.le
  have hfour : 4 * t ≤ d * t := Nat.mul_le_mul_right t hd
  have hdouble : 2 * (4 * t) ≤ 2 * (d * t) :=
    Nat.mul_le_mul_left 2 hfour
  calc
    3 * t + 4 * t = 7 * t := by omega
    _ < 2 * (4 * t) := by omega
    _ ≤ 2 * (d * t) := hdouble
    _ ≤ 2 * (n / d) := Nat.mul_le_mul_left 2 hdiv

/-- The Y-softness of Lemma 15 of Feige--Kilian under the paper's condition `δ² n^ε < n`, with
`t` in place of `n^ε`. If `H` is `d`-regular on `n` vertices, `4 ≤ d`, `0 < k`, `0 < t`,
`d² t < n` and every set of at most `n / d` vertices has edge expansion at least `d - k/4`, then
for every `A` with `|A| ≤ t` there is a consistent orientation `oA` feeding `A` such that every set
of at most `t` darts has a consistent orientation agreeing with `oA` on the edges at `A` under
which every dart of the set is won. -/
theorem feigeKilian_orientation_y_soft_of_degree_sq
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V]
    (n d t k : ℕ) (hcard : Fintype.card V = n)
    (hreg : H.IsRegularOfDegree d) (hk : 0 < k)
    (hd : 4 ≤ d) (ht : 0 < t) (hdegree : d ^ 2 * t < n)
    (hexpand : ∀ Q : Finset V, Q.card ≤ Fintype.card V / d →
      edgeExpansionAtLeast H d k Q) :
    ∀ A : Finset V, A.card ≤ t →
      ∃ oA : V → V → Bool,
        (∀ ⦃x y⦄, x ≠ y → oA x y = Bool.not (oA y x)) ∧
          (∀ v ∈ A, orientationFed H k v (oA v)) ∧
            ∀ S : Finset H.Dart, S.card ≤ t →
              ∃ o : V → V → Bool,
                (∀ ⦃x y⦄, x ≠ y → o x y = Bool.not (o y x)) ∧
                  (∀ ⦃x y⦄, x ∈ A ∨ y ∈ A → o x y = oA x y) ∧
                    ∀ e ∈ S, orientationWins H k e (o e.fst) (o e.snd) := by
  have hsizeN := feigeKilian_degree_sq_range_slack n d t hd ht hdegree
  have hsize : 3 * t + 4 * t < 2 * (Fintype.card V / d) := by
    simpa [hcard] using hsizeN
  intro A hA
  exact feigeKilian_orientation_y_soft_extension H d k (Fintype.card V / d) t t
    hreg hk hsize hexpand A hA

/-- The orientation game of Feige--Kilian Section 5.1 on `H`: the question is a uniform dart
`(x, y)`, `x` goes to the first prover and `y` to the second, each answers an orientation of the
edges at its vertex, and the verifier accepts iff `orientationWins`. -/
def orientationGame
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V]
    (k : ℕ) [Nonempty H.Dart] :
    EdgeGame V V (V → Bool) (V → Bool) H.Dart where
  q := FDist.uniform H.Dart
  left := fun e => e.fst
  right := fun e => e.snd
  accept := orientationWins H k

/-- If every nonempty set of at most `m` vertices contains a peeling vertex, then for every set `S`
of darts with `2 |S| ≤ m` some deterministic strategy wins on every dart of `S`: both provers
answer according to one orientation feeding all endpoints of `S`. -/
theorem feigeKilian_orientation_perfect_strategy_on_dart_subset
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V]
    (δ k m : ℕ) [Nonempty H.Dart]
    (hreg : H.IsRegularOfDegree δ)
    (hstep : ∀ Q : Finset V, Q.Nonempty → Q.card ≤ m →
      ∃ v, orientationBoundaryStep H δ k Q v)
    (S : Finset H.Dart) (hS : 2 * S.card ≤ m) :
    ∃ σ : Strategy V V (V → Bool) (V → Bool),
      ∀ e ∈ S, orientationWins H k e (σ.1 e.fst) (σ.2 e.snd) := by
  have hQ : (orientationEndpointCarrier H S).card ≤ m :=
    (orientationEndpointCarrier_card_le H S).trans hS
  obtain ⟨o, horient, hfeed⟩ :=
    feigeKilian_exists_orientation_feeding_finset H δ k m hreg hstep
      (orientationEndpointCarrier H S) hQ
  refine ⟨(fun x => o x, fun y => o y), ?_⟩
  intro e he
  have hleft : e.fst ∈ orientationEndpointCarrier H S := by
    unfold orientationEndpointCarrier
    exact Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
  have hright : e.snd ∈ orientationEndpointCarrier H S := by
    unfold orientationEndpointCarrier
    exact Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
  exact ⟨hfeed e.fst hleft, hfeed e.snd hright, horient e.adj⟩

/-- Lemma 14 of Feige--Kilian: if `H` is `d`-regular on `n` vertices and every set of at most
`n / d` vertices has edge expansion at least `d - k/4`, then for every set `S` of darts with
`2 |S| ≤ n / d` the provers have a strategy winning the orientation game on every dart of `S`. -/
theorem feigeKilian_orientation_game_perfect_strategy_on_dart_subset_of_expansion
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V] [Nonempty H.Dart]
    (n d k : ℕ) (hcard : Fintype.card V = n)
    (hreg : H.IsRegularOfDegree d)
    (hexpand : ∀ Q : Finset V, Q.card ≤ Fintype.card V / d →
      edgeExpansionAtLeast H d k Q)
    (S : Finset H.Dart) (hS : 2 * S.card ≤ n / d) :
    ∃ σ : Strategy V V (V → Bool) (V → Bool),
      ∀ e ∈ S, (orientationGame H k).wins e
        (σ.1 e.fst) (σ.2 e.snd) := by
  have hS' : 2 * S.card ≤ Fintype.card V / d := by
    rw [hcard]
    exact hS
  have hstep : ∀ Q : Finset V, Q.Nonempty → Q.card ≤ Fintype.card V / d →
      ∃ v, orientationBoundaryStep H d k Q v := by
    intro Q hQ hQcard
    exact feigeKilian_exists_boundary_step_of_expansion H d k Q hQ
      (hexpand Q hQcard)
  obtain ⟨σ, hσ⟩ :=
    feigeKilian_orientation_perfect_strategy_on_dart_subset H d k
      (Fintype.card V / d) hreg hstep S hS'
  refine ⟨σ, ?_⟩
  intro e he
  simpa [orientationGame, EdgeGame.wins] using hσ e he

/-- The winning oriented edges of a deterministic pair of orientation answers. -/
def orientationWinningDarts
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    (k : ℕ) (σ : Strategy V V (V → Bool) (V → Bool)) : Finset H.Dart :=
  Finset.univ.filter (fun e => orientationWins H k e (σ.1 e.fst) (σ.2 e.snd))

/-- Winning darts whose common orientation points toward the first endpoint. -/
def orientationTowardLeftDarts
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    (k : ℕ) (σ : Strategy V V (V → Bool) (V → Bool)) : Finset H.Dart :=
  (orientationWinningDarts H k σ).filter (fun e => (σ.1 e.fst) e.snd = true)

/-- Winning darts whose common orientation points toward the second endpoint. -/
def orientationTowardRightDarts
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    (k : ℕ) (σ : Strategy V V (V → Bool) (V → Bool)) : Finset H.Dart :=
  (orientationWinningDarts H k σ).filter (fun e => (σ.1 e.fst) e.snd = false)

lemma uniform_prob_eq_filter_card_div
    (α : Type*) [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    (FDist.uniform α).prob P =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [FDist.uniform_prob_eq_average_indicator]
  congr 1
  simp

lemma orientation_toward_left_card_le
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    (k : ℕ) (σ : Strategy V V (V → Bool) (V → Bool)) :
    (orientationTowardLeftDarts H k σ).card ≤ k * Fintype.card V := by
  classical
  let W := orientationTowardLeftDarts H k σ
  let f : {e : H.Dart // e ∈ W} →
      Σ y : orientationFedVertices H k σ.2,
        {x : V // x ∈ ((H.neighborFinset y.1).filter
          (fun x => (σ.2 y.1) x = false))} :=
    fun e => by
      have he : orientationWins H k e.1 (σ.1 e.1.fst) (σ.2 e.1.snd) ∧
          (σ.1 e.1.fst) e.1.snd = true := by
        simpa [W, orientationTowardLeftDarts, orientationWinningDarts] using e.2
      have haway : (σ.2 e.1.snd) e.1.fst = false := by
        have hcons : (σ.1 e.1.fst) e.1.snd =
            Bool.not ((σ.2 e.1.snd) e.1.fst) := he.1.2.2
        rw [he.2] at hcons
        exact Bool.eq_false_of_not_eq_true (by
          intro hb
          rw [hb] at hcons
          simp at hcons)
      have hmem : e.1.fst ∈
          (H.neighborFinset e.1.snd).filter
            (fun x => (σ.2 e.1.snd) x = false) :=
        Finset.mem_filter.mpr
          ⟨(H.mem_neighborFinset e.1.snd e.1.fst).2 e.1.adj.symm, haway⟩
      exact ⟨⟨e.1.snd, he.1.2.1⟩, ⟨e.1.fst, hmem⟩⟩
  have hf : Function.Injective f := by
    intro e e' heq
    have hsnd : e.1.snd = e'.1.snd := by
      have h := congrArg (fun z => z.1.1) heq
      simpa [f] using h
    have hfst : e.1.fst = e'.1.fst := by
      have h := congrArg (fun z => z.2.1) heq
      simpa [f] using h
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    exact Prod.ext hfst hsnd
  have hcard : W.card ≤
      Fintype.card
        (Σ y : orientationFedVertices H k σ.2,
          {x : V // x ∈ ((H.neighborFinset y.1).filter
            (fun x => (σ.2 y.1) x = false))}) := by
    calc
      W.card = Fintype.card {e : H.Dart // e ∈ W} := (Fintype.card_coe W).symm
      _ ≤ Fintype.card
          (Σ y : orientationFedVertices H k σ.2,
            {x : V // x ∈ ((H.neighborFinset y.1).filter
              (fun x => (σ.2 y.1) x = false))}) :=
        Fintype.card_le_of_injective f hf
  have htarget :
      Fintype.card
        (Σ y : orientationFedVertices H k σ.2,
          {x : V // x ∈ ((H.neighborFinset y.1).filter
            (fun x => (σ.2 y.1) x = false))}) ≤
        k * Fintype.card V := by
    rw [Fintype.card_sigma]
    calc
      (∑ y : orientationFedVertices H k σ.2,
          Fintype.card {x : V // x ∈ ((H.neighborFinset y.1).filter
            (fun x => (σ.2 y.1) x = false))}) =
          ∑ y : orientationFedVertices H k σ.2,
            ((H.neighborFinset y.1).filter
              (fun x => (σ.2 y.1) x = false)).card := by
        apply Finset.sum_congr rfl
        intro y _hy
        exact Fintype.card_coe _
      _ ≤ ∑ _y : orientationFedVertices H k σ.2, k := by
        apply Finset.sum_le_sum
        intro y _hy
        exact y.2
      _ = k * Fintype.card (orientationFedVertices H k σ.2) := by simp [mul_comm]
      _ ≤ k * Fintype.card V := by
        exact Nat.mul_le_mul_left k (Fintype.card_subtype_le _)
  exact hcard.trans htarget

lemma orientation_toward_right_card_le
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    (k : ℕ) (σ : Strategy V V (V → Bool) (V → Bool)) :
    (orientationTowardRightDarts H k σ).card ≤ k * Fintype.card V := by
  classical
  let W := orientationTowardRightDarts H k σ
  let f : {e : H.Dart // e ∈ W} →
      Σ x : orientationFedVertices H k σ.1,
        {y : V // y ∈ ((H.neighborFinset x.1).filter
          (fun y => (σ.1 x.1) y = false))} :=
    fun e => by
      have he : orientationWins H k e.1 (σ.1 e.1.fst) (σ.2 e.1.snd) ∧
          (σ.1 e.1.fst) e.1.snd = false := by
        simpa [W, orientationTowardRightDarts, orientationWinningDarts] using e.2
      have hmem : e.1.snd ∈
          (H.neighborFinset e.1.fst).filter
            (fun y => (σ.1 e.1.fst) y = false) :=
        Finset.mem_filter.mpr
          ⟨(H.mem_neighborFinset e.1.fst e.1.snd).2 e.1.adj, he.2⟩
      exact ⟨⟨e.1.fst, he.1.1⟩, ⟨e.1.snd, hmem⟩⟩
  have hf : Function.Injective f := by
    intro e e' heq
    have hfst : e.1.fst = e'.1.fst := by
      have h := congrArg (fun z => z.1.1) heq
      simpa [f] using h
    have hsnd : e.1.snd = e'.1.snd := by
      have h := congrArg (fun z => z.2.1) heq
      simpa [f] using h
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    exact Prod.ext hfst hsnd
  have hcard : W.card ≤
      Fintype.card
        (Σ x : orientationFedVertices H k σ.1,
          {y : V // y ∈ ((H.neighborFinset x.1).filter
            (fun y => (σ.1 x.1) y = false))}) := by
    calc
      W.card = Fintype.card {e : H.Dart // e ∈ W} := (Fintype.card_coe W).symm
      _ ≤ Fintype.card
          (Σ x : orientationFedVertices H k σ.1,
            {y : V // y ∈ ((H.neighborFinset x.1).filter
              (fun y => (σ.1 x.1) y = false))}) :=
        Fintype.card_le_of_injective f hf
  have htarget :
      Fintype.card
        (Σ x : orientationFedVertices H k σ.1,
          {y : V // y ∈ ((H.neighborFinset x.1).filter
            (fun y => (σ.1 x.1) y = false))}) ≤
        k * Fintype.card V := by
    rw [Fintype.card_sigma]
    calc
      (∑ x : orientationFedVertices H k σ.1,
          Fintype.card {y : V // y ∈ ((H.neighborFinset x.1).filter
            (fun y => (σ.1 x.1) y = false))}) =
          ∑ x : orientationFedVertices H k σ.1,
            ((H.neighborFinset x.1).filter
              (fun y => (σ.1 x.1) y = false)).card := by
        apply Finset.sum_congr rfl
        intro x _hx
        exact Fintype.card_coe _
      _ ≤ ∑ _x : orientationFedVertices H k σ.1, k := by
        apply Finset.sum_le_sum
        intro x _hx
        exact x.2
      _ = k * Fintype.card (orientationFedVertices H k σ.1) := by simp [mul_comm]
      _ ≤ k * Fintype.card V := by
        exact Nat.mul_le_mul_left k (Fintype.card_subtype_le _)
  exact hcard.trans htarget

lemma orientation_winning_card_le
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    (k : ℕ) (σ : Strategy V V (V → Bool) (V → Bool)) :
    (orientationWinningDarts H k σ).card ≤ 2 * k * Fintype.card V := by
  classical
  let W := orientationWinningDarts H k σ
  let WL := orientationTowardLeftDarts H k σ
  let WR := orientationTowardRightDarts H k σ
  have hsub : W ⊆ WL ∪ WR := by
    intro e he
    by_cases hdir : (σ.1 e.fst) e.snd = true
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨he, hdir⟩))
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨he, Bool.eq_false_of_not_eq_true hdir⟩))
  have hleft : WL.card ≤ k * Fintype.card V := by
    simpa [WL] using orientation_toward_left_card_le H k σ
  have hright : WR.card ≤ k * Fintype.card V := by
    simpa [WR] using orientation_toward_right_card_le H k σ
  calc
    W.card ≤ (WL ∪ WR).card := Finset.card_le_card hsub
    _ ≤ WL.card + WR.card := Finset.card_union_le _ _
    _ ≤ k * Fintype.card V + k * Fintype.card V := add_le_add hleft hright
    _ = 2 * k * Fintype.card V := by ring

lemma orientation_winProb_le
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V]
    (δ k : ℕ) [Nonempty H.Dart]
    (hreg : H.IsRegularOfDegree δ) (hδ : 0 < δ)
    (σ : Strategy V V (V → Bool) (V → Bool)) :
    (orientationGame H k).winProb σ ≤ 2 * (k : ℝ) / (δ : ℝ) := by
  classical
  let W := orientationWinningDarts H k σ
  have hcardW : W.card ≤ 2 * k * Fintype.card V := by
    exact orientation_winning_card_le H k σ
  have hcardDart : Fintype.card H.Dart = δ * Fintype.card V := by
    rw [H.dart_card_eq_sum_degrees]
    simp_rw [hreg.degree_eq]
    simp [mul_comm]
  have hprob : (orientationGame H k).winProb σ =
      (W.card : ℝ) / (Fintype.card H.Dart : ℝ) := by
    change (FDist.uniform H.Dart).prob
        (fun e => orientationWins H k e (σ.1 e.fst) (σ.2 e.snd)) = _
    simpa [W, orientationWinningDarts] using
      (uniform_prob_eq_filter_card_div H.Dart
        (fun e => orientationWins H k e (σ.1 e.fst) (σ.2 e.snd)))
  rw [hprob, hcardDart]
  have hVne : Nonempty V := by
    rcases (inferInstance : Nonempty H.Dart) with ⟨e⟩
    exact ⟨e.fst⟩
  have hV : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hVne
  have hδreal : 0 < (δ : ℝ) := by
    exact_mod_cast hδ
  have hwreal : (W.card : ℝ) ≤
      2 * (k : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast hcardW
  calc
    (W.card : ℝ) / ((δ * Fintype.card V : ℕ) : ℝ) ≤
        (2 * (k : ℝ) * (Fintype.card V : ℝ)) /
          ((δ * Fintype.card V : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_right hwreal
      positivity
    _ = 2 * (k : ℝ) / (δ : ℝ) := by
      rw [Nat.cast_mul]
      field_simp [ne_of_gt hδreal, ne_of_gt hV]

/-- Feige--Kilian Lemma 13: the regular-graph orientation game has value at most `2k / δ`. -/
theorem feigeKilian_orientation_value_le
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V]
    (δ k : ℕ) [Nonempty H.Dart]
    (hreg : H.IsRegularOfDegree δ) (hδ : 0 < δ) :
    (orientationGame H k).value ≤ 2 * (k : ℝ) / (δ : ℝ) := by
  apply (orientationGame H k).value_le_of_forall_strategy
  intro σ
  exact orientation_winProb_le H δ k hreg hδ σ

end

end

end Games.FeigeKilian
