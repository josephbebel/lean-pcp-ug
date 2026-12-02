import Games.FeigeKilian.McKayWormald.DoubleLinks.SwitchingAverage
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# McKay–Wormald: fixed double-link fibers

For a pairing `P` of the configuration model on `n` cells of `d` points each, `D(P)` is the
simple graph on the cells joining two distinct cells that carry exactly two links (a double
link), and `S(P)` is the simple graph of distinct cells joined by exactly one link. This file
defines both graphs and partitions a configuration class by the value of `D(P)`, and further by
`S(P)`.

For a class with no loops and no triple links, a fixed `(D, S)` fiber, with the two ports of
every double link coloured, is in bijection with the local port assignments
(`mckayWormaldDSPortAssignmentColoredFiberEquiv`); when every cell has `S`-degree plus twice its
`D`-degree equal to `d`, it therefore has `(d!)^n` elements
(`mckayWormaldDSColoredFiber_card_eq_factorial_pow`). The file also rewrites the class sums of
the double-link degree statistics that appear in the switching estimates as sums over the
fixed-`D` fibers. The asymptotic ratio between neighbouring fixed-`D` fibers is a separate
result of McKay–Wormald and is not assumed here.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The double-link graph `D(P)`: distinct cells `u, v` are adjacent when exactly two links of
`p` join them. -/
noncomputable def mckayWormaldDoubleLinkGraph {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => pairingCellMultiplicity p u v = 2)

theorem mckayWormaldDoubleLinkGraph_adj_iff {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n) :
    (mckayWormaldDoubleLinkGraph p).Adj u v ↔
      u ≠ v ∧ pairingCellMultiplicity p u v = 2 := by
  rw [mckayWormaldDoubleLinkGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, huv | hvu⟩
    · exact ⟨hne, huv⟩
    · exact ⟨hne, (mckayWormald_pairingCellMultiplicity_comm p v u).symm ▸ hvu⟩
  · rintro ⟨hne, huv⟩
    exact ⟨hne, Or.inl huv⟩

/-- For `u < v`, adjacency in `D(P)` is membership of `(u, v)` in the canonical oriented
double-link finset. -/
theorem mckayWormaldDoubleLinkGraph_adj_iff_finset_mem_of_lt {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) {u v : Fin n} (huv : u < v) :
    (mckayWormaldDoubleLinkGraph p).Adj u v ↔
      (u, v) ∈ mckayWormaldDoubleLinkFinset p := by
  rw [mckayWormaldDoubleLinkGraph_adj_iff]
  simp only [mckayWormaldDoubleLinkFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨huv, h.2⟩
  · intro h
    exact ⟨huv.ne, h.2⟩

theorem mckayWormaldDoubleLinkGraph_degree_eq_cellDegree {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (v : Fin n) :
    (mckayWormaldDoubleLinkGraph p).degree v =
      mckayWormaldDoubleLinkCellDegree p v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  simp only [mckayWormaldDoubleLinkGraph_adj_iff]
  rw [← Fintype.card_subtype]
  simp [mckayWormaldDoubleLinkCellDegree,
    mckayWormald_pairingCellMultiplicity_comm]

/-- The number of edges of `D(P)` is the number of double links of `p`. -/
theorem mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    (mckayWormaldDoubleLinkGraph p).edgeFinset.card =
      mckayWormaldDoubleLinkCount p := by
  have hdegree : ∀ v : Fin n,
      (mckayWormaldDoubleLinkGraph p).degree v =
        mckayWormaldDoubleLinkCellDegree p v :=
    mckayWormaldDoubleLinkGraph_degree_eq_cellDegree p
  have hsum :
      ∑ v : Fin n, (mckayWormaldDoubleLinkGraph p).degree v =
        2 * mckayWormaldDoubleLinkCount p := by
    calc
      ∑ v : Fin n, (mckayWormaldDoubleLinkGraph p).degree v =
          ∑ v : Fin n, mckayWormaldDoubleLinkCellDegree p v := by
            apply Finset.sum_congr rfl
            intro v hv
            exact hdegree v
      _ = 2 * mckayWormaldDoubleLinkCount p :=
        mckayWormaldDoubleLinkCellDegree_sum_eq_two_mul_count p
  have hgraph := SimpleGraph.sum_degrees_eq_twice_card_edges
    (mckayWormaldDoubleLinkGraph p)
  omega

/-- The single-link graph `S(P)`: distinct cells `u, v` are adjacent when exactly one link of
`p` joins them. -/
noncomputable def mckayWormaldSingleLinkGraph {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => pairingCellMultiplicity p u v = 1)

theorem mckayWormaldSingleLinkGraph_adj_iff {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n) :
    (mckayWormaldSingleLinkGraph p).Adj u v ↔
      u ≠ v ∧ pairingCellMultiplicity p u v = 1 := by
  rw [mckayWormaldSingleLinkGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, huv | hvu⟩
    · exact ⟨hne, huv⟩
    · exact ⟨hne, (mckayWormald_pairingCellMultiplicity_comm p v u).symm ▸ hvu⟩
  · rintro ⟨hne, huv⟩
    exact ⟨hne, Or.inl huv⟩

/-- The number of cells `w ≠ v` joined to `v` by exactly one link of `p`, i.e. the degree of
`v` in `S(P)`. -/
def mckayWormaldSingleLinkCellDegree
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) (v : Fin n) : ℕ :=
  Fintype.card {w : Fin n // v ≠ w ∧ pairingCellMultiplicity p w v = 1}

theorem mckayWormaldSingleLinkGraph_degree_eq_cellDegree {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (v : Fin n) :
    (mckayWormaldSingleLinkGraph p).degree v =
      mckayWormaldSingleLinkCellDegree p v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  simp only [mckayWormaldSingleLinkGraph_adj_iff]
  rw [← Fintype.card_subtype]
  simp [mckayWormaldSingleLinkCellDegree,
    mckayWormald_pairingCellMultiplicity_comm]

/-- In a truncated pairing with no loops and no triple links, the single-link degree plus twice
the double-link degree of every cell is `d`. -/
theorem mckayWormald_cleanSingleLinkCellDegree_add_two_mul_doubleLinkCellDegree_eq
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p)
    (hloop : mckayWormaldLoopPairCount p = 0)
    (htr : mckayWormaldTripleLinkCount p = 0)
    (v : Fin n) :
    mckayWormaldSingleLinkCellDegree p v +
        2 * mckayWormaldDoubleLinkCellDegree p v = d := by
  have hzero : pairingCellMultiplicity p v v = 0 :=
    mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero hloop v
  have hpoint : ∀ w : Fin n,
      pairingCellMultiplicity p w v =
        (if v ≠ w ∧ pairingCellMultiplicity p w v = 1 then 1 else 0) +
          2 * (if v ≠ w ∧ pairingCellMultiplicity p w v = 2 then 1 else 0) := by
    intro w
    by_cases hvw : v = w
    · subst w
      simp [hzero]
    · have hle : pairingCellMultiplicity p w v ≤ 3 := by
        rcases lt_or_gt_of_ne hvw with hvw' | hwv
        · rw [mckayWormald_pairingCellMultiplicity_comm p w v]
          exact ht.2 v w hvw'
        · exact ht.2 w v hwv
      have hnot3 : pairingCellMultiplicity p w v ≠ 3 := by
        intro hthree
        have htriple_empty : mckayWormaldTripleLinkFinset p = ∅ := by
          apply Finset.card_eq_zero.mp
          exact htr
        rcases lt_or_gt_of_ne hvw with hvw' | hwv
        · have hmem : (v, w) ∈ mckayWormaldTripleLinkFinset p := by
            simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨hvw', by
              rw [mckayWormald_pairingCellMultiplicity_comm p v w]
              exact hthree⟩
          rw [htriple_empty] at hmem
          simp at hmem
        · have hmem : (w, v) ∈ mckayWormaldTripleLinkFinset p := by
            simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨hwv, hthree⟩
          rw [htriple_empty] at hmem
          simp at hmem
      by_cases hzero' : pairingCellMultiplicity p w v = 0
      · simp [hzero', hvw]
      · by_cases hone : pairingCellMultiplicity p w v = 1
        · simp [hone, hvw]
        · have htwo : pairingCellMultiplicity p w v = 2 := by
            omega
          simp [hvw, htwo]
  have hsingle :
      mckayWormaldSingleLinkCellDegree p v =
        ∑ w : Fin n, if v ≠ w ∧ pairingCellMultiplicity p w v = 1 then 1 else 0 := by
    unfold mckayWormaldSingleLinkCellDegree
    rw [Fintype.card_subtype, Finset.card_filter]
  have hdouble :
      mckayWormaldDoubleLinkCellDegree p v =
        ∑ w : Fin n, if v ≠ w ∧ pairingCellMultiplicity p w v = 2 then 1 else 0 := by
    unfold mckayWormaldDoubleLinkCellDegree
    rw [Fintype.card_subtype, Finset.card_filter]
  calc
    mckayWormaldSingleLinkCellDegree p v +
        2 * mckayWormaldDoubleLinkCellDegree p v =
        (∑ w : Fin n,
            (if v ≠ w ∧ pairingCellMultiplicity p w v = 1 then 1 else 0)) +
          2 * (∑ w : Fin n,
            if v ≠ w ∧ pairingCellMultiplicity p w v = 2 then 1 else 0) := by
              rw [hsingle, hdouble]
    _ = ∑ w : Fin n,
        ((if v ≠ w ∧ pairingCellMultiplicity p w v = 1 then 1 else 0) +
          2 * (if v ≠ w ∧ pairingCellMultiplicity p w v = 2 then 1 else 0)) := by
            rw [Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
    _ = ∑ w : Fin n, pairingCellMultiplicity p w v := by
          apply Finset.sum_congr rfl
          intro w hw
          exact (hpoint w).symm
    _ = d := mckayWormald_cellMultiplicity_sum_eq_degree v

/-- The double-link and single-link graphs are edge-disjoint. -/
theorem mckayWormaldDoubleLinkGraph_disjoint_singleLinkGraph {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Disjoint (mckayWormaldDoubleLinkGraph p) (mckayWormaldSingleLinkGraph p) := by
  rw [← SimpleGraph.disjoint_edgeSet]
  refine Set.disjoint_left.2 ?_
  intro e heD heS
  rcases e with ⟨u, v⟩
  have hD := (mckayWormaldDoubleLinkGraph_adj_iff p u v).mp heD
  have hS := (mckayWormaldSingleLinkGraph_adj_iff p u v).mp heS
  omega

/-- The pairings of the configuration class `i` whose double-link graph is `D`. -/
def mckayWormaldDoubleLinkFiber {n d : ℕ}
    (i : mckayWormaldClassIndex n d) (D : SimpleGraph (Fin n)) :=
  {p : mckayWormaldConfigurationClass i //
    mckayWormaldDoubleLinkGraph p.1.1 = D}

noncomputable instance mckayWormaldDoubleLinkFiberFintype
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D : SimpleGraph (Fin n)) :
    Fintype (mckayWormaldDoubleLinkFiber i D) := by
  classical
  unfold mckayWormaldDoubleLinkFiber
  infer_instance

/-- The pairings of the fixed double-link fiber `(i, D)` whose single-link graph is `S`. -/
def mckayWormaldDoubleLinkSingleLinkFiber {n d : ℕ}
    (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n)) :=
  {p : mckayWormaldDoubleLinkFiber i D //
    mckayWormaldSingleLinkGraph p.1.1.1 = S}

noncomputable instance mckayWormaldDoubleLinkSingleLinkFiberFintype
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n)) :
    Fintype (mckayWormaldDoubleLinkSingleLinkFiber i D S) := by
  classical
  unfold mckayWormaldDoubleLinkSingleLinkFiber
  infer_instance

/-- The local incidences at cell `v` for a fixed profile `(D, S)`: a `D`-edge at `v`
contributes two incidences, labelled by `Fin 2`, and an `S`-edge contributes one. -/
def mckayWormaldDSIncidence {n : ℕ} (D S : SimpleGraph (Fin n)) (v : Fin n) :=
  (D.neighborFinset v × Fin 2) ⊕ S.neighborFinset v

noncomputable instance mckayWormaldDSIncidenceFintype {n : ℕ}
    (D S : SimpleGraph (Fin n)) (v : Fin n) :
    Fintype (mckayWormaldDSIncidence D S v) := by
  unfold mckayWormaldDSIncidence
  infer_instance

/-- A port assignment for the profile `(D, S)`: at every cell, a bijection between its `d`
ports and its local incidences. -/
def mckayWormaldDSPortAssignment {n d : ℕ} (D S : SimpleGraph (Fin n)) :=
  ∀ v : Fin n, Fin d ≃ mckayWormaldDSIncidence D S v

noncomputable instance mckayWormaldDSPortAssignmentFintype {n d : ℕ}
    (D S : SimpleGraph (Fin n)) :
    Fintype (mckayWormaldDSPortAssignment (d := d) D S) := by
  unfold mckayWormaldDSPortAssignment
  infer_instance

/-- The other endpoint of a local incidence. -/
def mckayWormaldDSIncidenceEndpoint {n : ℕ} {D S : SimpleGraph (Fin n)}
    {v : Fin n} (x : mckayWormaldDSIncidence D S v) : Fin n :=
  match x with
  | Sum.inl ⟨w, _⟩ => w
  | Sum.inr w => w

/-- The same edge seen from its other endpoint, with the same `Fin 2` label for a double edge. -/
def mckayWormaldDSIncidenceReverse {n : ℕ} {D S : SimpleGraph (Fin n)}
    {v : Fin n} (x : mckayWormaldDSIncidence D S v) :
    mckayWormaldDSIncidence D S (mckayWormaldDSIncidenceEndpoint x) := by
  cases x with
  | inl x =>
      exact Sum.inl ⟨⟨v, (SimpleGraph.mem_neighborFinset D _ _).mpr
        ((D.adj_comm _ _).mp ((SimpleGraph.mem_neighborFinset D _ _).mp x.1.2))⟩, x.2⟩
  | inr w =>
      exact Sum.inr ⟨v, (SimpleGraph.mem_neighborFinset S _ _).mpr
        ((S.adj_comm _ _).mp ((SimpleGraph.mem_neighborFinset S _ _).mp w.2))⟩

lemma mckayWormaldDSIncidenceEndpoint_reverse {n : ℕ}
    {D S : SimpleGraph (Fin n)} {v : Fin n}
    (x : mckayWormaldDSIncidence D S v) :
    mckayWormaldDSIncidenceEndpoint (mckayWormaldDSIncidenceReverse x) = v := by
  cases x <;> rfl

lemma mckayWormaldDSIncidenceReverse_reverse {n : ℕ}
    {D S : SimpleGraph (Fin n)} {v : Fin n}
    (x : mckayWormaldDSIncidence D S v) :
    HEq (mckayWormaldDSIncidenceReverse (mckayWormaldDSIncidenceReverse x)) x := by
  cases x <;> rfl

lemma mckayWormaldDSIncidenceReverse_reverse_cast {n : ℕ}
    {D S : SimpleGraph (Fin n)} {v : Fin n}
    (x : mckayWormaldDSIncidence D S v) :
    cast (congrArg (mckayWormaldDSIncidence D S)
      (mckayWormaldDSIncidenceEndpoint_reverse x))
      (mckayWormaldDSIncidenceReverse (mckayWormaldDSIncidenceReverse x)) = x := by
  cases x <;> rfl

lemma mckayWormaldDSIncidenceEndpoint_ne {n : ℕ}
    {D S : SimpleGraph (Fin n)} {v : Fin n}
    (x : mckayWormaldDSIncidence D S v) :
    mckayWormaldDSIncidenceEndpoint x ≠ v := by
  cases x with
  | inl x =>
      intro h
      change x.1 = v at h
      exact D.irrefl (h ▸ (SimpleGraph.mem_neighborFinset D v x.1).mp x.1.2)
  | inr x =>
      intro h
      change x = v at h
      exact S.irrefl (h ▸ (SimpleGraph.mem_neighborFinset S v x).mp x.2)

lemma mckayWormaldDSPortAssignment_symm_cast {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (A : mckayWormaldDSPortAssignment (d := d) D S)
    {u v : Fin n} (h : u = v)
    (x : mckayWormaldDSIncidence D S v) :
    (A u).symm (cast (congrArg (mckayWormaldDSIncidence D S) h.symm) x) =
      (A v).symm x := by
  cases h
  rfl

/-- The matching on ports induced by a port assignment: a port is matched to the port at the
other endpoint that carries the reversed incidence. -/
noncomputable def mckayWormaldDSPortAssignmentMate {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (A : mckayWormaldDSPortAssignment (d := d) D S) :
    (Fin n × Fin d) → (Fin n × Fin d) := fun x =>
  let y := A x.1 x.2
  (mckayWormaldDSIncidenceEndpoint y,
    (A (mckayWormaldDSIncidenceEndpoint y)).symm
      (mckayWormaldDSIncidenceReverse y))

lemma mckayWormaldDSPortAssignmentMate_involutive {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (A : mckayWormaldDSPortAssignment (d := d) D S) :
    Function.Involutive (mckayWormaldDSPortAssignmentMate D S A) := by
  intro x
  rcases x with ⟨v, i⟩
  let y : mckayWormaldDSIncidence D S v := A v i
  let w : Fin n := mckayWormaldDSIncidenceEndpoint y
  let j : Fin d := (A w).symm (mckayWormaldDSIncidenceReverse y)
  have hAj : A w j = mckayWormaldDSIncidenceReverse y := by
    dsimp [j]
    exact (A w).apply_symm_apply _
  have hmate : mckayWormaldDSPortAssignmentMate D S A (v, i) = (w, j) := by
    rfl
  rw [hmate]
  unfold mckayWormaldDSPortAssignmentMate
  apply Prod.ext
  · change mckayWormaldDSIncidenceEndpoint (A w j) = v
    rw [hAj]
    exact mckayWormaldDSIncidenceEndpoint_reverse y
  · change (A (mckayWormaldDSIncidenceEndpoint (A w j))).symm
        (mckayWormaldDSIncidenceReverse (A w j)) = i
    rw [hAj]
    have hend := mckayWormaldDSIncidenceEndpoint_reverse y
    have hdouble :
        mckayWormaldDSIncidenceReverse (mckayWormaldDSIncidenceReverse y) =
          cast (congrArg (mckayWormaldDSIncidence D S) hend.symm) y := by
      have hcast := mckayWormaldDSIncidenceReverse_reverse_cast y
      have htransport := congrArg
        (fun z : mckayWormaldDSIncidence D S v =>
          cast (congrArg (mckayWormaldDSIncidence D S) hend.symm) z) hcast
      simpa using htransport
    rw [hdouble]
    rw [mckayWormaldDSPortAssignment_symm_cast D S A hend]
    apply (A v).injective
    rw [(A v).apply_symm_apply y]

lemma mckayWormaldDSPortAssignmentMate_fixedFree {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (A : mckayWormaldDSPortAssignment (d := d) D S) :
    ∀ x, mckayWormaldDSPortAssignmentMate D S A x ≠ x := by
  intro x h
  rcases x with ⟨v, i⟩
  apply mckayWormaldDSIncidenceEndpoint_ne (A v i)
  simpa [mckayWormaldDSPortAssignmentMate] using congrArg Prod.fst h

/-- The pairing of the configuration model defined by a port assignment
(`mckayWormaldDSPortAssignmentMate` is a fixed-point-free involution). -/
def mckayWormaldDSPortAssignmentPairing {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (A : mckayWormaldDSPortAssignment (d := d) D S) :
    FinitePairingOn (Fin n × Fin d) :=
  ⟨mckayWormaldDSPortAssignmentMate D S A,
    mckayWormaldDSPortAssignmentMate_involutive D S A,
    mckayWormaldDSPortAssignmentMate_fixedFree D S A⟩

/-- The ports of `u` matched to cell `v` by the pairing of a port assignment correspond to the
local incidences at `u` whose other endpoint is `v`. -/
noncomputable def mckayWormaldDSPortAssignmentPairingCellFiberEquiv {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (A : mckayWormaldDSPortAssignment (d := d) D S) (u v : Fin n) :
    pairingCellFiber (mckayWormaldDSPortAssignmentPairing D S A) u v ≃
      {x : mckayWormaldDSIncidence D S u //
        mckayWormaldDSIncidenceEndpoint x = v} where
  toFun i :=
    ⟨A u i.1, by
      simpa [mckayWormaldDSPortAssignmentPairing,
        mckayWormaldDSPortAssignmentMate, pairingCellFiber] using i.2⟩
  invFun x :=
    ⟨(A u).symm x.1, by
      simpa [mckayWormaldDSPortAssignmentPairing,
        mckayWormaldDSPortAssignmentMate, pairingCellFiber] using x.2⟩
  left_inv i := by
    apply Subtype.ext
    exact (A u).symm_apply_apply i.1
  right_inv x := by
    apply Subtype.ext
    exact (A u).apply_symm_apply x.1

/-- If `uv` is a `D`-edge and not an `S`-edge, the incidences at `u` ending at `v` are the two
labels in `Fin 2`. -/
noncomputable def mckayWormaldDSIncidenceEndpointFiberEquivFin2 {n : ℕ}
    (D S : SimpleGraph (Fin n)) {u v : Fin n}
    (hD : D.Adj u v) (hS : ¬ S.Adj u v) :
    {x : mckayWormaldDSIncidence D S u //
      mckayWormaldDSIncidenceEndpoint x = v} ≃ Fin 2 where
  toFun z := by
    rcases z with ⟨z, hz⟩
    cases z with
    | inl z => exact z.2
    | inr z =>
        change z.1 = v at hz
        exact False.elim (hS ((SimpleGraph.mem_neighborFinset S u v).mp
          (hz ▸ z.2)))
  invFun k :=
    ⟨Sum.inl (⟨⟨v, (SimpleGraph.mem_neighborFinset D u v).mpr hD⟩, k⟩), by rfl⟩
  left_inv z := by
    rcases z with ⟨z, hz⟩
    cases z with
    | inl z =>
        change z.1.1 = v at hz
        apply Subtype.ext
        apply congrArg Sum.inl
        apply Prod.ext
        · apply Subtype.ext
          exact hz.symm
        · rfl
    | inr z =>
        change z.1 = v at hz
        exact False.elim (hS ((SimpleGraph.mem_neighborFinset S u v).mp
          (hz ▸ z.2)))
  right_inv k := by rfl

lemma mckayWormaldDSIncidenceEndpointFiberEquivFin2_reverse {n : ℕ}
    (D S : SimpleGraph (Fin n)) {v : Fin n} (y : mckayWormaldDSIncidence D S v)
    (x : D.neighborFinset v) (k : Fin 2)
    (h : y = Sum.inl (x, k))
    (hD : D.Adj v (mckayWormaldDSIncidenceEndpoint y))
    (hS : ¬ S.Adj v (mckayWormaldDSIncidenceEndpoint y)) :
    (mckayWormaldDSIncidenceEndpointFiberEquivFin2 D S
        ((D.adj_comm v (mckayWormaldDSIncidenceEndpoint y)).mp hD)
        (by
          intro hSv
          apply hS
          exact (S.adj_comm (mckayWormaldDSIncidenceEndpoint y) v).mp hSv))
      ⟨mckayWormaldDSIncidenceReverse y,
        mckayWormaldDSIncidenceEndpoint_reverse y⟩ = k := by
  subst y
  rfl

/-- If `uv` is an `S`-edge and not a `D`-edge, there is exactly one incidence at `u` ending at
`v`. -/
noncomputable def mckayWormaldDSIncidenceEndpointFiberEquivFin1 {n : ℕ}
    (D S : SimpleGraph (Fin n)) {u v : Fin n}
    (hD : ¬ D.Adj u v) (hS : S.Adj u v) :
    {x : mckayWormaldDSIncidence D S u //
      mckayWormaldDSIncidenceEndpoint x = v} ≃ Fin 1 where
  toFun _ := 0
  invFun _ :=
    ⟨Sum.inr ⟨v, (SimpleGraph.mem_neighborFinset S u v).mpr hS⟩, by rfl⟩
  left_inv z := by
    rcases z with ⟨z, hz⟩
    cases z with
    | inl z =>
        change z.1.1 = v at hz
        exact False.elim (hD ((SimpleGraph.mem_neighborFinset D u v).mp
          (hz ▸ z.1.2)))
    | inr z =>
        change z = v at hz
        apply Subtype.ext
        apply congrArg Sum.inr
        apply Subtype.ext
        exact hz.symm
  right_inv k := by
    have hk : k = 0 := Fin.eq_zero k
    exact hk ▸ rfl

/-- If `uv` is neither a `D`-edge nor an `S`-edge, no incidence at `u` ends at `v`. -/
noncomputable def mckayWormaldDSIncidenceEndpointFiberEquivFin0 {n : ℕ}
    (D S : SimpleGraph (Fin n)) {u v : Fin n}
    (hD : ¬ D.Adj u v) (hS : ¬ S.Adj u v) :
    {x : mckayWormaldDSIncidence D S u //
      mckayWormaldDSIncidenceEndpoint x = v} ≃ Fin 0 where
  toFun z := by
    rcases z with ⟨z, hz⟩
    cases z with
    | inl z =>
        change z.1.1 = v at hz
        exact (hD ((SimpleGraph.mem_neighborFinset D u v).mp
          (hz ▸ z.1.2))).elim
    | inr z =>
        change z = v at hz
        exact (hS ((SimpleGraph.mem_neighborFinset S u v).mp
          (hz ▸ z.2))).elim
  invFun k := Fin.elim0 k
  left_inv z := by
    rcases z with ⟨z, hz⟩
    cases z with
    | inl z =>
        change z.1.1 = v at hz
        exact (hD ((SimpleGraph.mem_neighborFinset D u v).mp
          (hz ▸ z.1.2))).elim
    | inr z =>
        change z = v at hz
        exact (hS ((SimpleGraph.mem_neighborFinset S u v).mp
          (hz ▸ z.2))).elim
  right_inv k := by
    exact Fin.elim0 k

theorem mckayWormaldDSPortAssignmentPairing_cellMultiplicity_eq_profile
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hdisjoint : Disjoint D S)
    (A : mckayWormaldDSPortAssignment (d := d) D S) (u v : Fin n) :
    pairingCellMultiplicity (mckayWormaldDSPortAssignmentPairing D S A) u v =
      if D.Adj u v then 2 else if S.Adj u v then 1 else 0 := by
  change Fintype.card (pairingCellFiber
    (mckayWormaldDSPortAssignmentPairing D S A) u v) = _
  rw [Fintype.card_congr
    (mckayWormaldDSPortAssignmentPairingCellFiberEquiv D S A u v)]
  by_cases hD : D.Adj u v
  · have hS : ¬ S.Adj u v := by
      intro hSv
      have hdisjointEdge : Disjoint D.edgeSet S.edgeSet :=
        SimpleGraph.disjoint_edgeSet.mpr hdisjoint
      have hDmem : s(u, v) ∈ D.edgeSet := (SimpleGraph.mem_edgeSet D).mpr hD
      have hSmem : s(u, v) ∈ S.edgeSet := (SimpleGraph.mem_edgeSet S).mpr hSv
      exact (Set.disjoint_left.mp hdisjointEdge hDmem) hSmem
    rw [Fintype.card_congr
      (mckayWormaldDSIncidenceEndpointFiberEquivFin2 D S hD hS)]
    simp [hD]
  · by_cases hS : S.Adj u v
    · rw [Fintype.card_congr
        (mckayWormaldDSIncidenceEndpointFiberEquivFin1 D S hD hS)]
      simp [hD, hS]
    · rw [Fintype.card_congr
        (mckayWormaldDSIncidenceEndpointFiberEquivFin0 D S hD hS)]
      simp [hD, hS]

/-- For a class with no loops, no triple links and `|E(D)|` double links, and disjoint `D, S`,
the pairing of a port assignment lies in the fixed `(D, S)` fiber of the class. -/
noncomputable def mckayWormaldDSPortAssignmentFixedFiber
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hdisjoint : Disjoint D S)
    (A : mckayWormaldDSPortAssignment (d := d) D S) :
    mckayWormaldDoubleLinkSingleLinkFiber i D S := by
  let p : FinitePairingOn (Fin n × Fin d) :=
    mckayWormaldDSPortAssignmentPairing D S A
  have hprofile : ∀ u v : Fin n,
      pairingCellMultiplicity p u v =
        if D.Adj u v then 2 else if S.Adj u v then 1 else 0 := by
    intro u v
    exact mckayWormaldDSPortAssignmentPairing_cellMultiplicity_eq_profile
      D S hdisjoint A u v
  have hbound : ∀ u v : Fin n, pairingCellMultiplicity p u v ≤ 2 := by
    intro u v
    rw [hprofile u v]
    split_ifs <;> omega
  have htruncated : mckayWormaldTruncated p := by
    constructor
    · intro v
      exact hbound v v
    · intro u v huv
      exact hbound u v |>.trans (by omega)
  have hdiag : ∀ v : Fin n, pairingCellMultiplicity p v v = 0 := by
    intro v
    rw [hprofile v v]
    simp
  have hloops : mckayWormaldLoopPairCount p = 0 := by
    change (mckayWormaldLoopPairFinset p).card = 0
    apply Finset.card_eq_zero.mpr
    rw [mckayWormaldLoopPairFinset, Finset.filter_eq_empty_iff]
    intro x hx hcond
    rcases x with ⟨v, iport⟩
    have hcell : pairingCellFiber p v v := ⟨iport, hcond.1⟩
    have hcard : Fintype.card (pairingCellFiber p v v) = 0 := by
      exact hdiag v
    exact (Fintype.card_eq_zero_iff.mp hcard).false hcell
  have htriples : mckayWormaldTripleLinkCount p = 0 := by
    change (mckayWormaldTripleLinkFinset p).card = 0
    apply Finset.card_eq_zero.mpr
    rw [mckayWormaldTripleLinkFinset, Finset.filter_eq_empty_iff]
    intro uv huv hcond
    have hm := hbound uv.1 uv.2
    have hthree : pairingCellMultiplicity p uv.1 uv.2 = 3 := hcond.2
    omega
  have hDgraph : mckayWormaldDoubleLinkGraph p = D := by
    apply SimpleGraph.ext
    funext u v
    apply propext
    rw [mckayWormaldDoubleLinkGraph_adj_iff]
    constructor
    · rintro ⟨hne, hm⟩
      rw [hprofile u v] at hm
      by_cases hD : D.Adj u v
      · exact hD
      · by_cases hS : S.Adj u v
        · simp [hD, hS] at hm
        · simp [hD, hS] at hm
    · intro hD
      refine ⟨SimpleGraph.ne_of_adj D hD, ?_⟩
      rw [hprofile u v]
      simp [hD]
  have hSgraph : mckayWormaldSingleLinkGraph p = S := by
    apply SimpleGraph.ext
    funext u v
    apply propext
    rw [mckayWormaldSingleLinkGraph_adj_iff]
    constructor
    · rintro ⟨hne, hm⟩
      rw [hprofile u v] at hm
      by_cases hD : D.Adj u v
      · simp [hD] at hm
      · by_cases hS : S.Adj u v
        · exact hS
        · simp [hD, hS] at hm
    · intro hS
      have hD : ¬ D.Adj u v := by
        intro hD
        have hdisjointEdge : Disjoint D.edgeSet S.edgeSet :=
          SimpleGraph.disjoint_edgeSet.mpr hdisjoint
        have hDmem : s(u, v) ∈ D.edgeSet :=
          (SimpleGraph.mem_edgeSet D).mpr hD
        have hSmem : s(u, v) ∈ S.edgeSet :=
          (SimpleGraph.mem_edgeSet S).mpr hS
        exact (Set.disjoint_left.mp hdisjointEdge hDmem) hSmem
      refine ⟨SimpleGraph.ne_of_adj S hS, ?_⟩
      rw [hprofile u v]
      simp [hD, hS]
  have hdouble : mckayWormaldDoubleLinkCount p = D.edgeFinset.card := by
    rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
    rw [hDgraph]
  let pc : mckayWormaldTruncatedCarrier n d := ⟨p, htruncated⟩
  have hclass : mckayWormaldClassIndexOf pc = i := by
    apply Prod.ext
    · apply Fin.ext
      change mckayWormaldLoopPairCount p = (i.1.1 : ℕ)
      omega
    · apply Prod.ext
      · apply Fin.ext
        change mckayWormaldDoubleLinkCount p = (i.2.1.1 : ℕ)
        exact hdouble.trans hidouble.symm
      · apply Fin.ext
        change mckayWormaldTripleLinkCount p = (i.2.2.1 : ℕ)
        omega
  refine ⟨⟨⟨pc, hclass⟩, ?_⟩, ?_⟩
  · simpa [pc] using hDgraph
  · simpa [pc] using hSgraph

theorem mckayWormaldDSPortAssignment_card {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (hprofile : ∀ v : Fin n, S.degree v + 2 * D.degree v = d) :
    Fintype.card (mckayWormaldDSPortAssignment (d := d) D S) =
      (Nat.factorial d) ^ n := by
  unfold mckayWormaldDSPortAssignment
  rw [Fintype.card_pi]
  calc
    (∏ i, Fintype.card (Fin d ≃ mckayWormaldDSIncidence D S i)) =
        ∏ _i : Fin n, Nat.factorial d := by
      apply Finset.prod_congr rfl
      intro v hv
      have hvprofile := hprofile v
      have hcard : Fintype.card (mckayWormaldDSIncidence D S v) = d := by
        simp only [mckayWormaldDSIncidence, Fintype.card_sum, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_coe,
          SimpleGraph.card_neighborFinset_eq_degree]
        omega
      let e : Fin d ≃ mckayWormaldDSIncidence D S v :=
        (Fintype.equivFinOfCardEq (by simpa [Fintype.card_fin] using hcard)).symm
      rw [Fintype.card_equiv e, Fintype.card_fin]
    _ = (Nat.factorial d) ^ n := by simp

/-- A colouring of a pairing's double links: for each canonical double link `(u, v)` with
`u < v`, a labelling of its two ports at `u` by `Fin 2`. -/
def mckayWormaldDoubleLinkColoring {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  ∀ uv : mckayWormaldCanonicalDoubleLinkIndex p,
    Fin 2 ≃ pairingCellFiber p uv.1.1 uv.1.2

noncomputable instance mckayWormaldDoubleLinkColoringFintype {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldDoubleLinkColoring p) := by
  unfold mckayWormaldDoubleLinkColoring
  infer_instance

set_option maxHeartbeats 1000000 in
theorem mckayWormaldDoubleLinkColoring_card {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldDoubleLinkColoring p) =
      2 ^ mckayWormaldDoubleLinkCount p := by
  unfold mckayWormaldDoubleLinkColoring
  rw [Fintype.card_pi]
  calc
    (∏ uv : mckayWormaldCanonicalDoubleLinkIndex p,
      Fintype.card (Fin 2 ≃ pairingCellFiber p uv.1.1 uv.1.2)) =
        ∏ _uv : mckayWormaldCanonicalDoubleLinkIndex p, 2 := by
      apply Finset.prod_congr rfl
      intro uv huv
      have hcard :
          Fintype.card (pairingCellFiber p uv.1.1 uv.1.2) = 2 := by
        change pairingCellMultiplicity p uv.1.1 uv.1.2 = 2
        exact (Finset.mem_filter.mp uv.2).2.2
      let e : Fin 2 ≃ pairingCellFiber p uv.1.1 uv.1.2 :=
        (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
      rw [Fintype.card_equiv e, Fintype.card_fin]
      norm_num
    _ = 2 ^ mckayWormaldDoubleLinkCount p := by
      have hindex :
          Fintype.card (mckayWormaldCanonicalDoubleLinkIndex p) =
            mckayWormaldDoubleLinkCount p := by
        unfold mckayWormaldCanonicalDoubleLinkIndex mckayWormaldDoubleLinkCount
        exact Fintype.card_of_subtype _ (by
          intro uv
          simp)
      rw [← hindex]
      simp

theorem mckayWormaldDoubleLinkColoring_card_fixed
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype.card (mckayWormaldDoubleLinkColoring p.1.1.1.1) =
      2 ^ D.edgeFinset.card := by
  rw [mckayWormaldDoubleLinkColoring_card]
  have hcount :
      mckayWormaldDoubleLinkCount p.1.1.1.1 = D.edgeFinset.card := by
    rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
    rw [p.1.2]
  rw [hcount]

/-- The fixed `(D, S)` fiber with a double-link colouring attached to each pairing. Its size is
the fiber size times `2 ^ |E(D)|` (`mckayWormaldDSColoredFiber_card_eq`). -/
def mckayWormaldDSColoredFiber {n d : ℕ}
    (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n)) :=
  Σ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
    mckayWormaldDoubleLinkColoring p.1.1.1.1

noncomputable instance mckayWormaldDSColoredFiberFintype {n d : ℕ}
    (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n)) :
    Fintype (mckayWormaldDSColoredFiber i D S) := by
  unfold mckayWormaldDSColoredFiber
  infer_instance

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1000000 in
theorem mckayWormaldDSColoredFiber_card_eq
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n)) :
    Fintype.card (mckayWormaldDSColoredFiber i D S) =
      Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) *
        2 ^ D.edgeFinset.card := by
  unfold mckayWormaldDSColoredFiber
  rw [Fintype.card_sigma]
  calc
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
        Fintype.card (mckayWormaldDoubleLinkColoring p.1.1.1.1)) =
        ∑ _p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          2 ^ D.edgeFinset.card := by
      apply Finset.sum_congr rfl
      intro p hp
      exact mckayWormaldDoubleLinkColoring_card_fixed i D S p
    _ = Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) *
        2 ^ D.edgeFinset.card := by
      simp

theorem mckayWormaldDoubleLinkSingleLinkFiber_degree_profile
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (hiell : i.1.1 = 0) (hit : i.2.2.1 = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) (v : Fin n) :
    S.degree v + 2 * D.degree v = d := by
  have hqtr : mckayWormaldTruncated p.1.1.1.1 := p.1.1.1.2
  have hqloop : mckayWormaldLoopPairCount p.1.1.1.1 = 0 := by
    have h := mckayWormaldConfigurationClass_loopCount_eq i p.1.1
    change mckayWormaldLoopPairCount p.1.1.1.1 = i.1.1 at h
    exact h.trans hiell
  have hqtriple : mckayWormaldTripleLinkCount p.1.1.1.1 = 0 := by
    have h := mckayWormaldConfigurationClass_tripleLinkCount_eq i p.1.1
    change mckayWormaldTripleLinkCount p.1.1.1.1 = i.2.2.1 at h
    exact h.trans hit
  have hprofile :=
    mckayWormald_cleanSingleLinkCellDegree_add_two_mul_doubleLinkCellDegree_eq
      hqtr hqloop hqtriple v
  have hS0 :
      mckayWormaldSingleLinkGraph p.1.1.1.1 = S := by
    exact p.2
  have hS :
      S.degree v = mckayWormaldSingleLinkCellDegree p.1.1.1.1 v := by
    calc
      S.degree v = (mckayWormaldSingleLinkGraph p.1.1.1.1).degree v := by
        exact congrArg (fun G : SimpleGraph (Fin n) => G.degree v) hS0.symm
      _ = mckayWormaldSingleLinkCellDegree p.1.1.1.1 v :=
        mckayWormaldSingleLinkGraph_degree_eq_cellDegree p.1.1.1.1 v
  have hD0 :
      mckayWormaldDoubleLinkGraph p.1.1.1.1 = D := by
    exact p.1.2
  have hD :
      D.degree v = mckayWormaldDoubleLinkCellDegree p.1.1.1.1 v := by
    calc
      D.degree v = (mckayWormaldDoubleLinkGraph p.1.1.1.1).degree v := by
        exact congrArg (fun G : SimpleGraph (Fin n) => G.degree v) hD0.symm
      _ = mckayWormaldDoubleLinkCellDegree p.1.1.1.1 v :=
        mckayWormaldDoubleLinkGraph_degree_eq_cellDegree p.1.1.1.1 v
  rw [hS, hD]
  exact hprofile

theorem mckayWormaldDoubleLinkSingleLinkFiber_cellMultiplicity_eq_profile
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (hiell : i.1.1 = 0) (hit : i.2.2.1 = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (u v : Fin n) :
    pairingCellMultiplicity p.1.1.1.1 u v =
      if D.Adj u v then 2 else if S.Adj u v then 1 else 0 := by
  have hqtr : mckayWormaldTruncated p.1.1.1.1 := p.1.1.1.2
  have hqloop : mckayWormaldLoopPairCount p.1.1.1.1 = 0 := by
    have h := mckayWormaldConfigurationClass_loopCount_eq i p.1.1
    change mckayWormaldLoopPairCount p.1.1.1.1 = i.1.1 at h
    exact h.trans hiell
  have hqtriple : mckayWormaldTripleLinkCount p.1.1.1.1 = 0 := by
    have h := mckayWormaldConfigurationClass_tripleLinkCount_eq i p.1.1
    change mckayWormaldTripleLinkCount p.1.1.1.1 = i.2.2.1 at h
    exact h.trans hit
  have hD0 : mckayWormaldDoubleLinkGraph p.1.1.1.1 = D := p.1.2
  have hS0 : mckayWormaldSingleLinkGraph p.1.1.1.1 = S := p.2
  have hDadj : D.Adj u v ↔
      u ≠ v ∧ pairingCellMultiplicity p.1.1.1.1 u v = 2 := by
    simpa only [hD0] using
      (mckayWormaldDoubleLinkGraph_adj_iff p.1.1.1.1 u v)
  have hSadj : S.Adj u v ↔
      u ≠ v ∧ pairingCellMultiplicity p.1.1.1.1 u v = 1 := by
    simpa only [hS0] using
      (mckayWormaldSingleLinkGraph_adj_iff p.1.1.1.1 u v)
  have hzero : pairingCellMultiplicity p.1.1.1.1 u u = 0 := by
    exact mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero
      hqloop u
  by_cases huv : u = v
  · subst v
    simp [hzero]
  · have hle : pairingCellMultiplicity p.1.1.1.1 u v ≤ 3 := by
      rcases lt_or_gt_of_ne huv with huv' | hvu
      · exact hqtr.2 u v huv'
      · rw [mckayWormald_pairingCellMultiplicity_comm p.1.1.1.1 u v]
        exact hqtr.2 v u hvu
    have hnot3 : pairingCellMultiplicity p.1.1.1.1 u v ≠ 3 := by
      intro hthree
      have htriple_empty : mckayWormaldTripleLinkFinset p.1.1.1.1 = ∅ := by
        apply Finset.card_eq_zero.mp
        exact hqtriple
      rcases lt_or_gt_of_ne huv with huv' | hvu
      · have hmem : (u, v) ∈ mckayWormaldTripleLinkFinset p.1.1.1.1 := by
          simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨huv', hthree⟩
        rw [htriple_empty] at hmem
        simp at hmem
      · have hmem : (v, u) ∈ mckayWormaldTripleLinkFinset p.1.1.1.1 := by
          simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨hvu, by
            rw [mckayWormald_pairingCellMultiplicity_comm p.1.1.1.1 v u]
            exact hthree⟩
        rw [htriple_empty] at hmem
        simp at hmem
    by_cases hm0 : pairingCellMultiplicity p.1.1.1.1 u v = 0
    · simp [hm0, hDadj, hSadj, huv]
    · by_cases hm1 : pairingCellMultiplicity p.1.1.1.1 u v = 1
      · simp [hm1, hDadj, hSadj, huv]
      · have hm2 : pairingCellMultiplicity p.1.1.1.1 u v = 2 := by
          omega
        simp [hm2, hDadj, huv]

theorem mckayWormaldDoubleLinkSingleLinkFiber_disjoint {n d : ℕ}
    (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Disjoint D S := by
  have hbase := mckayWormaldDoubleLinkGraph_disjoint_singleLinkGraph p.1.1.1.1
  simpa only [← p.1.2, ← p.2] using hbase

/-- In a clean fixed `(D, S)` fiber, the colouring `c` labels the two ports of `v` matched to a
`D`-neighbour `w` by `Fin 2`; for `w < v` the labelling is transported from the cell `(w, v)`. -/
noncomputable def mckayWormaldDSColoredDoubleCellEquiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (c : mckayWormaldDoubleLinkColoring p.1.1.1.1)
    {v w : Fin n} (hD : D.Adj v w) :
    pairingCellFiber p.1.1.1.1 v w ≃ Fin 2 := by
  have hprofile :
      pairingCellMultiplicity p.1.1.1.1 v w =
        if D.Adj v w then 2 else if S.Adj v w then 1 else 0 :=
    mckayWormaldDoubleLinkSingleLinkFiber_cellMultiplicity_eq_profile
      i D S hiell hit p v w
  have hmult : pairingCellMultiplicity p.1.1.1.1 v w = 2 := by
    rw [hprofile]
    simp [hD]
  have hne : v ≠ w := SimpleGraph.ne_of_adj D hD
  by_cases hlt : v < w
  · let uv : mckayWormaldCanonicalDoubleLinkIndex p.1.1.1.1 :=
      ⟨⟨v, w⟩, by
        simp only [mckayWormaldDoubleLinkFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨hlt, hmult⟩⟩
    simpa [uv] using (c uv).symm
  · have hlt' : w < v := by
      exact lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    have hD' : D.Adj w v := (D.adj_comm v w).mp hD
    have hmult' : pairingCellMultiplicity p.1.1.1.1 w v = 2 := by
      have hprofile' :=
        mckayWormaldDoubleLinkSingleLinkFiber_cellMultiplicity_eq_profile
          i D S hiell hit p w v
      rw [hprofile']
      simp [hD']
    let uv : mckayWormaldCanonicalDoubleLinkIndex p.1.1.1.1 :=
      ⟨⟨w, v⟩, by
        simp only [mckayWormaldDoubleLinkFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨hlt', hmult'⟩⟩
    let e : Fin 2 ≃ pairingCellFiber p.1.1.1.1 w v := by
      simpa [uv] using c uv
    exact (mckayWormaldPairingCellFiberEquiv p.1.1.1.1 w v).symm.trans e.symm

/-- In a clean fixed `(D, S)` fiber, a single `S`-edge `vw` carries exactly one port of `v`. -/
noncomputable def mckayWormaldDSColoredSingleCellEquiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    {v w : Fin n} (hS : S.Adj v w) :
    pairingCellFiber p.1.1.1.1 v w ≃ Fin 1 := by
  have hD : ¬ D.Adj v w := by
    intro hD
    have hdisjoint := mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D S p
    have hdisjointEdge : Disjoint D.edgeSet S.edgeSet :=
      SimpleGraph.disjoint_edgeSet.mpr hdisjoint
    have hDmem : s(v, w) ∈ D.edgeSet :=
      (SimpleGraph.mem_edgeSet D).mpr hD
    have hSmem : s(v, w) ∈ S.edgeSet :=
      (SimpleGraph.mem_edgeSet S).mpr hS
    exact (Set.disjoint_left.mp hdisjointEdge hDmem) hSmem
  have hprofile :
      pairingCellMultiplicity p.1.1.1.1 v w =
        if D.Adj v w then 2 else if S.Adj v w then 1 else 0 :=
    mckayWormaldDoubleLinkSingleLinkFiber_cellMultiplicity_eq_profile
      i D S hiell hit p v w
  have hcard : Fintype.card (pairingCellFiber p.1.1.1.1 v w) = 1 := by
    change pairingCellMultiplicity p.1.1.1.1 v w = 1
    rw [hprofile]
    simp [hD, hS]
  exact Fintype.equivFinOfCardEq hcard

/-- The local incidence at `v` of a port of `v` matched to cell `w`, in a clean coloured fixed
`(D, S)` fiber: a labelled `D`-incidence or an `S`-incidence. -/
noncomputable def mckayWormaldDSColoredCellFiberMap
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (c : mckayWormaldDoubleLinkColoring p.1.1.1.1) (v : Fin n) :
    (Σ w : Fin n, pairingCellFiber p.1.1.1.1 v w) →
      mckayWormaldDSIncidence D S v :=
  fun z => by
    rcases z with ⟨w, x⟩
    have hprofile :
        pairingCellMultiplicity p.1.1.1.1 v w =
          if D.Adj v w then 2 else if S.Adj v w then 1 else 0 :=
      mckayWormaldDoubleLinkSingleLinkFiber_cellMultiplicity_eq_profile
        i D S hiell hit p v w
    have hpos : 0 < pairingCellMultiplicity p.1.1.1.1 v w :=
      Fintype.card_pos_iff.mpr ⟨x⟩
    by_cases hD : D.Adj v w
    · exact Sum.inl
        ⟨⟨w, (SimpleGraph.mem_neighborFinset D v w).mpr hD⟩,
          mckayWormaldDSColoredDoubleCellEquiv i D S hiell hit p c hD x⟩
    · by_cases hS : S.Adj v w
      · exact Sum.inr ⟨w, (SimpleGraph.mem_neighborFinset S v w).mpr hS⟩
      · rw [hprofile] at hpos
        simp [hD, hS] at hpos

lemma mckayWormaldDSColoredCellFiberMap_of_double
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (c : mckayWormaldDoubleLinkColoring p.1.1.1.1) (v w : Fin n)
    (hD : D.Adj v w) (x : pairingCellFiber p.1.1.1.1 v w) :
    mckayWormaldDSColoredCellFiberMap i D S hiell hit p c v ⟨w, x⟩ =
      Sum.inl
        ⟨⟨w, (SimpleGraph.mem_neighborFinset D v w).mpr hD⟩,
          mckayWormaldDSColoredDoubleCellEquiv i D S hiell hit p c hD x⟩ := by
  simp [mckayWormaldDSColoredCellFiberMap, hD]
  congr 2

lemma mckayWormaldDSColoredCellFiberMap_of_single
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (c : mckayWormaldDoubleLinkColoring p.1.1.1.1) (v w : Fin n)
    (hS : S.Adj v w) (x : pairingCellFiber p.1.1.1.1 v w) :
    mckayWormaldDSColoredCellFiberMap i D S hiell hit p c v ⟨w, x⟩ =
      Sum.inr ⟨w, (SimpleGraph.mem_neighborFinset S v w).mpr hS⟩ := by
  have hD : ¬ D.Adj v w := by
    intro hD
    have hdisjoint := mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D S p
    have hdisjointEdge : Disjoint D.edgeSet S.edgeSet :=
      SimpleGraph.disjoint_edgeSet.mpr hdisjoint
    have hDmem : s(v, w) ∈ D.edgeSet :=
      (SimpleGraph.mem_edgeSet D).mpr hD
    have hSmem : s(v, w) ∈ S.edgeSet :=
      (SimpleGraph.mem_edgeSet S).mpr hS
    exact (Set.disjoint_left.mp hdisjointEdge hDmem) hSmem
  simp [mckayWormaldDSColoredCellFiberMap, hD, hS]
  congr 2

/-- `mckayWormaldDSColoredCellFiberMap` is a bijection from the ports of `v` (sorted by the
cell they are matched to) onto the local incidences at `v`. -/
noncomputable def mckayWormaldDSColoredCellFiberEquiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (c : mckayWormaldDoubleLinkColoring p.1.1.1.1) (v : Fin n) :
    (Σ w : Fin n, pairingCellFiber p.1.1.1.1 v w) ≃
      mckayWormaldDSIncidence D S v := by
  let f :
      (Σ w : Fin n, pairingCellFiber p.1.1.1.1 v w) →
        mckayWormaldDSIncidence D S v :=
    mckayWormaldDSColoredCellFiberMap i D S hiell hit p c v
  have hclass : ∀ (w : Fin n) (x : pairingCellFiber p.1.1.1.1 v w),
      D.Adj v w ∨ S.Adj v w := by
    intro w x
    have hprofile :
        pairingCellMultiplicity p.1.1.1.1 v w =
          if D.Adj v w then 2 else if S.Adj v w then 1 else 0 :=
      mckayWormaldDoubleLinkSingleLinkFiber_cellMultiplicity_eq_profile
        i D S hiell hit p v w
    have hpos : 0 < pairingCellMultiplicity p.1.1.1.1 v w :=
      Fintype.card_pos_iff.mpr ⟨x⟩
    rw [hprofile] at hpos
    by_cases hD : D.Adj v w
    · exact Or.inl hD
    · by_cases hS : S.Adj v w
      · exact Or.inr hS
      · simp [hD, hS] at hpos
  have hinj : Function.Injective f := by
    intro z z' h
    rcases z with ⟨w, x⟩
    rcases z' with ⟨w', x'⟩
    rcases hclass w x with hDw | hSw <;>
      rcases hclass w' x' with hDw' | hSw'
    · have h' :
          (Sum.inl
              ⟨⟨w, (SimpleGraph.mem_neighborFinset D v w).mpr hDw⟩,
                mckayWormaldDSColoredDoubleCellEquiv i D S hiell hit p c hDw x⟩ :
            mckayWormaldDSIncidence D S v) =
            Sum.inl
              ⟨⟨w', (SimpleGraph.mem_neighborFinset D v w').mpr hDw'⟩,
                mckayWormaldDSColoredDoubleCellEquiv i D S hiell hit p c hDw' x'⟩ := by
          rw [← mckayWormaldDSColoredCellFiberMap_of_double
              i D S hiell hit p c v w hDw x,
            ← mckayWormaldDSColoredCellFiberMap_of_double
              i D S hiell hit p c v w' hDw' x']
          exact h
      have hpair := Sum.inl.inj h'
      have hw : w = w' := congrArg (fun q => q.1.1) hpair
      subst w'
      have hproof : hDw' = hDw := Subsingleton.elim _ _
      subst hDw'
      have hlabel := congrArg Prod.snd hpair
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        exact (mckayWormaldDSColoredDoubleCellEquiv
          i D S hiell hit p c hDw).injective hlabel
    · have h' :
          (Sum.inl
              ⟨⟨w, (SimpleGraph.mem_neighborFinset D v w).mpr hDw⟩,
                mckayWormaldDSColoredDoubleCellEquiv i D S hiell hit p c hDw x⟩ :
            mckayWormaldDSIncidence D S v) =
            Sum.inr
              ⟨w', (SimpleGraph.mem_neighborFinset S v w').mpr hSw'⟩ := by
          rw [← mckayWormaldDSColoredCellFiberMap_of_double
              i D S hiell hit p c v w hDw x,
            ← mckayWormaldDSColoredCellFiberMap_of_single
              i D S hiell hit p c v w' hSw' x']
          exact h
      cases h'
    · have h' :
          (Sum.inr
              ⟨w, (SimpleGraph.mem_neighborFinset S v w).mpr hSw⟩ :
            mckayWormaldDSIncidence D S v) =
            Sum.inl
              ⟨⟨w', (SimpleGraph.mem_neighborFinset D v w').mpr hDw'⟩,
                mckayWormaldDSColoredDoubleCellEquiv i D S hiell hit p c hDw' x'⟩ := by
          rw [← mckayWormaldDSColoredCellFiberMap_of_single
              i D S hiell hit p c v w hSw x,
            ← mckayWormaldDSColoredCellFiberMap_of_double
              i D S hiell hit p c v w' hDw' x']
          exact h
      cases h'
    · have h' :
          (Sum.inr
              ⟨w, (SimpleGraph.mem_neighborFinset S v w).mpr hSw⟩ :
            mckayWormaldDSIncidence D S v) =
            Sum.inr
              ⟨w', (SimpleGraph.mem_neighborFinset S v w').mpr hSw'⟩ := by
          rw [← mckayWormaldDSColoredCellFiberMap_of_single
              i D S hiell hit p c v w hSw x,
            ← mckayWormaldDSColoredCellFiberMap_of_single
              i D S hiell hit p c v w' hSw' x']
          exact h
      have hpair := Sum.inr.inj h'
      have hw : w = w' := congrArg Subtype.val hpair
      subst w'
      have hproof : hSw' = hSw := Subsingleton.elim _ _
      subst hSw'
      have hlabel :
          mckayWormaldDSColoredSingleCellEquiv i D S hiell hit p hSw x =
            mckayWormaldDSColoredSingleCellEquiv i D S hiell hit p hSw x' := by
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      have hx := (mckayWormaldDSColoredSingleCellEquiv
        i D S hiell hit p hSw).injective hlabel
      apply Sigma.ext
      · rfl
      · exact heq_of_eq hx
  have hsurj : Function.Surjective f := by
    intro y
    cases y with
    | inl y =>
        let w : Fin n := y.1.1
        have hD : D.Adj v w :=
          (SimpleGraph.mem_neighborFinset D v w).mp y.1.2
        let e := mckayWormaldDSColoredDoubleCellEquiv i D S hiell hit p c hD
        refine ⟨⟨w, e.symm y.2⟩, ?_⟩
        rw [show f ⟨w, e.symm y.2⟩ =
          mckayWormaldDSColoredCellFiberMap i D S hiell hit p c v
            ⟨w, e.symm y.2⟩ by rfl]
        rw [mckayWormaldDSColoredCellFiberMap_of_double
          i D S hiell hit p c v w hD (e.symm y.2)]
        congr 2
        exact e.apply_symm_apply y.2
    | inr w =>
        have hS : S.Adj v w.1 :=
          (SimpleGraph.mem_neighborFinset S v w.1).mp w.2
        let e := mckayWormaldDSColoredSingleCellEquiv i D S hiell hit p hS
        refine ⟨⟨w.1, e.symm 0⟩, ?_⟩
        rw [show f ⟨w.1, e.symm 0⟩ =
          mckayWormaldDSColoredCellFiberMap i D S hiell hit p c v
            ⟨w.1, e.symm 0⟩ by rfl]
        rw [mckayWormaldDSColoredCellFiberMap_of_single
          i D S hiell hit p c v w.1 hS (e.symm 0)]

  exact Equiv.ofBijective f ⟨hinj, hsurj⟩

/-- The canonical double-cell colouring is compatible with reversing an undirected double
link. The proof splits at the canonical orientation because the colouring is stored only on the
ordered cell with the smaller endpoint first. -/
lemma mckayWormaldDSColoredDoubleCellEquiv_reverse
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (c : mckayWormaldDoubleLinkColoring p.1.1.1.1)
    {v w : Fin n} (hD : D.Adj v w)
    (x : pairingCellFiber p.1.1.1.1 v w) :
    mckayWormaldDSColoredDoubleCellEquiv i D S hiell hit p c hD x =
      mckayWormaldDSColoredDoubleCellEquiv i D S hiell hit p c
        ((D.adj_comm v w).mp hD)
        ((mckayWormaldPairingCellFiberEquiv p.1.1.1.1 w v).symm x) := by
  have hne : v ≠ w := SimpleGraph.ne_of_adj D hD
  by_cases hlt : v < w
  · have hlt' : ¬ w < v := not_lt_of_ge (le_of_lt hlt)
    unfold mckayWormaldDSColoredDoubleCellEquiv
    rw [dite_eq_left hlt, dite_eq_right hlt']
    have hswap :
        (mckayWormaldPairingCellFiberEquiv p.1.1.1.1 w v).symm =
          mckayWormaldPairingCellFiberEquiv p.1.1.1.1 v w := by
      apply Equiv.ext
      intro y
      rfl
    rw [hswap]
    simp [Equiv.trans_apply]
  · have hlt' : w < v := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    unfold mckayWormaldDSColoredDoubleCellEquiv
    rw [dite_eq_right hlt, dite_eq_left hlt']
    simp [Equiv.trans_apply]

/-- Reversing a coloured double incidence gives the coloured incidence at the opposite
endpoint. The equality is heterogeneous because the incidence type depends on its source cell. -/
lemma mckayWormaldDSColoredCellFiberMap_reverse_of_double
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (c : mckayWormaldDoubleLinkColoring p.1.1.1.1)
    {v w : Fin n} (hD : D.Adj v w)
    (x : pairingCellFiber p.1.1.1.1 v w) :
    HEq
      (mckayWormaldDSIncidenceReverse
        (mckayWormaldDSColoredCellFiberMap i D S hiell hit p c v ⟨w, x⟩))
      (mckayWormaldDSColoredCellFiberMap i D S hiell hit p c w
        ⟨v, (mckayWormaldPairingCellFiberEquiv p.1.1.1.1 w v).symm x⟩) := by
  have hD' : D.Adj w v := (D.adj_comm v w).mp hD
  have hmap := mckayWormaldDSColoredCellFiberMap_of_double
    i D S hiell hit p c v w hD x
  have hmap' := mckayWormaldDSColoredCellFiberMap_of_double
    i D S hiell hit p c w v hD'
      ((mckayWormaldPairingCellFiberEquiv p.1.1.1.1 w v).symm x)
  have hsource := congrArg
    (fun y : mckayWormaldDSIncidence D S v =>
      (⟨mckayWormaldDSIncidenceEndpoint y,
        mckayWormaldDSIncidenceReverse y⟩ :
        Σ u : Fin n, mckayWormaldDSIncidence D S u)) hmap
  have htarget := congrArg
    (fun y : mckayWormaldDSIncidence D S w =>
      (⟨w, y⟩ : Σ u : Fin n, mckayWormaldDSIncidence D S u)) hmap'
  have hlabel :
      mckayWormaldDSColoredDoubleCellEquiv i D S hiell hit p c hD x =
        mckayWormaldDSColoredDoubleCellEquiv i D S hiell hit p c hD'
          ((mckayWormaldPairingCellFiberEquiv p.1.1.1.1 w v).symm x) := by
    simpa using mckayWormaldDSColoredDoubleCellEquiv_reverse
      i D S hiell hit p c hD x
  have hmid :
      (⟨w, mckayWormaldDSIncidenceReverse
          (Sum.inl
            ⟨⟨w, (SimpleGraph.mem_neighborFinset D v w).mpr hD⟩,
              mckayWormaldDSColoredDoubleCellEquiv i D S hiell hit p c hD x⟩)⟩ :
        Σ u : Fin n, mckayWormaldDSIncidence D S u) =
      ⟨w, Sum.inl
        ⟨⟨v, (SimpleGraph.mem_neighborFinset D w v).mpr hD'⟩,
          mckayWormaldDSColoredDoubleCellEquiv i D S hiell hit p c hD'
            ((mckayWormaldPairingCellFiberEquiv p.1.1.1.1 w v).symm x)⟩⟩ := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      simp [mckayWormaldDSIncidenceReverse, hlabel]
      rfl
  exact (Sigma.ext_iff.mp (hsource.trans (hmid.trans htarget.symm))).2

/-- The reverse law for a single-link incidence, which carries no colour label. -/
lemma mckayWormaldDSColoredCellFiberMap_reverse_of_single
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (c : mckayWormaldDoubleLinkColoring p.1.1.1.1)
    {v w : Fin n} (hS : S.Adj v w)
    (x : pairingCellFiber p.1.1.1.1 v w) :
    HEq
      (mckayWormaldDSIncidenceReverse
        (mckayWormaldDSColoredCellFiberMap i D S hiell hit p c v ⟨w, x⟩))
      (mckayWormaldDSColoredCellFiberMap i D S hiell hit p c w
        ⟨v, (mckayWormaldPairingCellFiberEquiv p.1.1.1.1 w v).symm x⟩) := by
  have hS' : S.Adj w v := (S.adj_comm v w).mp hS
  have hmap := mckayWormaldDSColoredCellFiberMap_of_single
    i D S hiell hit p c v w hS x
  have hmap' := mckayWormaldDSColoredCellFiberMap_of_single
    i D S hiell hit p c w v hS'
      ((mckayWormaldPairingCellFiberEquiv p.1.1.1.1 w v).symm x)
  have hsource := congrArg
    (fun y : mckayWormaldDSIncidence D S v =>
      (⟨mckayWormaldDSIncidenceEndpoint y,
        mckayWormaldDSIncidenceReverse y⟩ :
        Σ u : Fin n, mckayWormaldDSIncidence D S u)) hmap
  have htarget := congrArg
    (fun y : mckayWormaldDSIncidence D S w =>
      (⟨w, y⟩ : Σ u : Fin n, mckayWormaldDSIncidence D S u)) hmap'
  have hmid :
      (⟨w, mckayWormaldDSIncidenceReverse
          (Sum.inr
            ⟨w, (SimpleGraph.mem_neighborFinset S v w).mpr hS⟩)⟩ :
        Σ u : Fin n, mckayWormaldDSIncidence D S u) =
      ⟨w, mckayWormaldDSIncidenceReverse
        (Sum.inr
          ⟨w, (SimpleGraph.mem_neighborFinset S v w).mpr hS⟩)⟩ := by
    rfl
  exact (Sigma.ext_iff.mp (hsource.trans (hmid.trans htarget.symm))).2

/-- The colouring of the pairing of a port assignment: the two ports of each canonical double
link are labelled by their `Fin 2` incidence labels. -/
noncomputable def mckayWormaldDSPortAssignmentColoring {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hdisjoint : Disjoint D S)
    (A : mckayWormaldDSPortAssignment (d := d) D S) :
    mckayWormaldDoubleLinkColoring
      (mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A).1.1.1.1 := by
  let p := mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A
  intro uv
  have huv : uv.1.1 < uv.1.2 :=
    (Finset.mem_filter.mp uv.2).2.1
  have hpAdj :
      (mckayWormaldDoubleLinkGraph p.1.1.1.1).Adj uv.1.1 uv.1.2 :=
    (mckayWormaldDoubleLinkGraph_adj_iff_finset_mem_of_lt
      p.1.1.1.1 huv).mpr uv.2
  have hgraph : mckayWormaldDoubleLinkGraph p.1.1.1.1 = D := p.1.2
  have hadj := congrArg (fun G : SimpleGraph (Fin n) =>
    G.Adj uv.1.1 uv.1.2) hgraph
  have hD : D.Adj uv.1.1 uv.1.2 :=
    hadj ▸ hpAdj
  have hS : ¬ S.Adj uv.1.1 uv.1.2 := by
    intro hS
    have hdisjoint' := mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D S p
    have hdisjointEdge : Disjoint D.edgeSet S.edgeSet :=
      SimpleGraph.disjoint_edgeSet.mpr hdisjoint'
    have hDmem : s(uv.1.1, uv.1.2) ∈ D.edgeSet :=
      (SimpleGraph.mem_edgeSet D).mpr hD
    have hSmem : s(uv.1.1, uv.1.2) ∈ S.edgeSet :=
      (SimpleGraph.mem_edgeSet S).mpr hS
    exact (Set.disjoint_left.mp hdisjointEdge hDmem) hSmem
  exact ((mckayWormaldDSPortAssignmentPairingCellFiberEquiv D S A
      uv.1.1 uv.1.2).trans
      (mckayWormaldDSIncidenceEndpointFiberEquivFin2 D S hD hS)).symm

/-- A port assignment as an element of the coloured fixed `(D, S)` fiber: its pairing together
with its double-link colouring. -/
noncomputable def mckayWormaldDSPortAssignmentColoredFiberMap {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hdisjoint : Disjoint D S) :
    mckayWormaldDSPortAssignment (d := d) D S →
      mckayWormaldDSColoredFiber i D S :=
  fun A =>
    ⟨mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A,
      mckayWormaldDSPortAssignmentColoring i D S hiell hidouble hit hdisjoint A⟩

/-- The port assignment recovered from a pairing in the coloured fixed fiber and its
colouring. -/
noncomputable def mckayWormaldDSColoredFiberPortAssignment {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (z : mckayWormaldDSColoredFiber i D S) :
    mckayWormaldDSPortAssignment (d := d) D S := by
  rcases z with ⟨p, c⟩
  intro v
  let e : Fin d ≃ (Σ w : Fin n, pairingCellFiber p.1.1.1.1 v w) := by
    exact
      { toFun := fun j =>
          ⟨((p.1.1.1.1).1 (v, j)).1, ⟨j, rfl⟩⟩
        invFun := fun z => z.2.1
        left_inv := by
          intro j
          rfl
        right_inv := by
          rintro ⟨w, x⟩
          rcases x with ⟨j, hj⟩
          subst w
          rfl }
  exact e.trans (mckayWormaldDSColoredCellFiberEquiv
    i D S hiell hit p c v)

/-- The pairing of the recovered port assignment is the original pairing. The endpoint
coordinate uses the local cell-fiber equivalence; the port coordinate uses the reverse-incidence
lemmas above, with heterogeneous equality only at the changing incidence index. -/
theorem mckayWormaldDSPortAssignmentPairing_coloredFiberPortAssignment
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (c : mckayWormaldDoubleLinkColoring p.1.1.1.1) :
    let A := mckayWormaldDSColoredFiberPortAssignment i D S hiell hit ⟨p, c⟩
    mckayWormaldDSPortAssignmentPairing D S A = p.1.1.1.1 := by
  dsimp [mckayWormaldDSPortAssignmentPairing]
  apply Subtype.ext
  funext q
  rcases q with ⟨v, j⟩
  apply Prod.ext
  · dsimp [mckayWormaldDSPortAssignmentMate]
    dsimp [mckayWormaldDSColoredFiberPortAssignment]
    let w : Fin n := ((p.1.1.1.1).1 (v, j)).1
    have hx : pairingCellFiber p.1.1.1.1 v w := ⟨j, rfl⟩
    have hprofile := mckayWormaldDoubleLinkSingleLinkFiber_cellMultiplicity_eq_profile
      i D S hiell hit p v w
    have hpos : 0 < pairingCellMultiplicity p.1.1.1.1 v w :=
      Fintype.card_pos_iff.mpr ⟨hx⟩
    rw [hprofile] at hpos
    have hclass : D.Adj v w ∨ S.Adj v w := by
      by_cases hD : D.Adj v w
      · exact Or.inl hD
      · by_cases hS : S.Adj v w
        · exact Or.inr hS
        · simp [hD, hS] at hpos
    let z : Σ w : Fin n, pairingCellFiber p.1.1.1.1 v w := ⟨w, ⟨j, rfl⟩⟩
    have hz :
        (⟨((p.1.1.1.1).1 (v, j)).1, ⟨j, rfl⟩⟩ :
          Σ w : Fin n, pairingCellFiber p.1.1.1.1 v w) = z := by
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        apply Subtype.ext
        dsimp [z]
    rw [hz]
    have hcell :
        (mckayWormaldDSColoredCellFiberEquiv i D S hiell hit p c v) z =
          mckayWormaldDSColoredCellFiberMap i D S hiell hit p c v z := by
      rfl
    rw [hcell]
    dsimp [z]
    rcases hclass with hD | hS
    · simp [mckayWormaldDSColoredCellFiberMap,
        mckayWormaldDSIncidenceEndpoint, hD, w]
    · have hD : ¬ D.Adj v w := by
        intro hD
        have hdisjoint := mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D S p
        have hdisjointEdge : Disjoint D.edgeSet S.edgeSet :=
          SimpleGraph.disjoint_edgeSet.mpr hdisjoint
        have hDmem : s(v, w) ∈ D.edgeSet :=
          (SimpleGraph.mem_edgeSet D).mpr hD
        have hSmem : s(v, w) ∈ S.edgeSet :=
          (SimpleGraph.mem_edgeSet S).mpr hS
        exact (Set.disjoint_left.mp hdisjointEdge hDmem) hSmem
      simp [mckayWormaldDSColoredCellFiberMap,
        mckayWormaldDSIncidenceEndpoint, hD, hS, w]
  · let B := mckayWormaldDSColoredFiberPortAssignment i D S hiell hit ⟨p, c⟩
    change (B (mckayWormaldDSIncidenceEndpoint (B v j))).symm
        (mckayWormaldDSIncidenceReverse (B v j)) =
      ((p.1.1.1.1).1 (v, j)).2
    apply (B (mckayWormaldDSIncidenceEndpoint (B v j))).injective
    rw [(B (mckayWormaldDSIncidenceEndpoint (B v j))).apply_symm_apply]
    have hB_eval (u : Fin n) (q : Fin d) :
        B u q = mckayWormaldDSColoredCellFiberEquiv i D S hiell hit p c u
          ⟨((p.1.1.1.1).1 (u, q)).1, ⟨q, rfl⟩⟩ := by
      rfl
    let w : Fin n := ((p.1.1.1.1).1 (v, j)).1
    let x : pairingCellFiber p.1.1.1.1 v w := ⟨j, by rfl⟩
    have hprofile := mckayWormaldDoubleLinkSingleLinkFiber_cellMultiplicity_eq_profile
      i D S hiell hit p v w
    have hpos : 0 < pairingCellMultiplicity p.1.1.1.1 v w :=
      Fintype.card_pos_iff.mpr ⟨x⟩
    rw [hprofile] at hpos
    have hclass : D.Adj v w ∨ S.Adj v w := by
      by_cases hD : D.Adj v w
      · exact Or.inl hD
      · by_cases hS : S.Adj v w
        · exact Or.inr hS
        · simp [hD, hS] at hpos
    have hBv : B v j = mckayWormaldDSColoredCellFiberEquiv
        i D S hiell hit p c v ⟨w, x⟩ := by
      simpa [w, x] using hB_eval v j
    have hBendpoint : mckayWormaldDSIncidenceEndpoint
        (mckayWormaldDSColoredCellFiberEquiv i D S hiell hit p c v ⟨w, x⟩) = w := by
      rcases hclass with hD | hS
      · change mckayWormaldDSIncidenceEndpoint
          (mckayWormaldDSColoredCellFiberMap i D S hiell hit p c v ⟨w, x⟩) = w
        rw [mckayWormaldDSColoredCellFiberMap_of_double
          i D S hiell hit p c v w hD x]
        rfl
      · change mckayWormaldDSIncidenceEndpoint
          (mckayWormaldDSColoredCellFiberMap i D S hiell hit p c v ⟨w, x⟩) = w
        rw [mckayWormaldDSColoredCellFiberMap_of_single
          i D S hiell hit p c v w hS x]
        rfl
    let u : Fin n := mckayWormaldDSIncidenceEndpoint
      (mckayWormaldDSColoredCellFiberEquiv i D S hiell hit p c v ⟨w, x⟩)
    let a : Fin d := ((p.1.1.1.1).1 (v, j)).2
    have hu : u = w := by
      simpa [u] using hBendpoint
    have hpairW : (p.1.1.1.1).1 (w, a) = (v, j) := by
      simpa [w, a] using (p.1.1.1.1).2.1 (v, j)
    let xr : pairingCellFiber p.1.1.1.1 w v :=
      (mckayWormaldPairingCellFiberEquiv p.1.1.1.1 w v).symm x
    have hcell :
        (⟨((p.1.1.1.1).1 (w, a)).1, ⟨a, rfl⟩⟩ :
          Σ z : Fin n, pairingCellFiber p.1.1.1.1 w z) =
        ⟨v, xr⟩ := by
      apply Sigma.ext
      · exact congrArg Prod.fst hpairW
      · have hfst : ((p.1.1.1.1).1 (w, a)).1 = v :=
          congrArg Prod.fst hpairW
        let lhs : pairingCellFiber p.1.1.1.1 w
            ((p.1.1.1.1).1 (w, a)).1 := ⟨a, rfl⟩
        have hval {r : Fin n} (h : r = v)
            (q : pairingCellFiber p.1.1.1.1 w r) :
            (cast (congrArg (pairingCellFiber p.1.1.1.1 w) h) q).1 = q.1 := by
          cases h
          rfl
        have hxrval : xr.1 = a := by
          dsimp [xr, mckayWormaldPairingCellFiberEquiv, x, a]
          rfl
        have hcast : cast (congrArg (pairingCellFiber p.1.1.1.1 w) hfst) lhs = xr := by
          apply Subtype.ext
          calc
            (cast (congrArg (pairingCellFiber p.1.1.1.1 w) hfst) lhs).1 =
                lhs.1 := hval hfst lhs
            _ = a := rfl
            _ = xr.1 := hxrval.symm
        exact (cast_eq_iff_heq.mp hcast)
    have hBw : B w a =
        mckayWormaldDSColoredCellFiberEquiv i D S hiell hit p c w ⟨v, xr⟩ := by
      rw [hB_eval w a, hcell]
    have hrev : HEq
        (mckayWormaldDSIncidenceReverse
          (mckayWormaldDSColoredCellFiberEquiv i D S hiell hit p c v ⟨w, x⟩))
        (B w a) := by
      have hrev' : HEq
          (mckayWormaldDSIncidenceReverse
            (mckayWormaldDSColoredCellFiberMap i D S hiell hit p c v ⟨w, x⟩))
          (mckayWormaldDSColoredCellFiberMap i D S hiell hit p c w ⟨v, xr⟩) := by
        rcases hclass with hD | hS
        · exact mckayWormaldDSColoredCellFiberMap_reverse_of_double
            i D S hiell hit p c hD x
        · exact mckayWormaldDSColoredCellFiberMap_reverse_of_single
            i D S hiell hit p c hS x
      change HEq
        (mckayWormaldDSIncidenceReverse
          (mckayWormaldDSColoredCellFiberMap i D S hiell hit p c v ⟨w, x⟩))
        (mckayWormaldDSColoredCellFiberMap i D S hiell hit p c w ⟨v, xr⟩)
          at hrev'
      exact hrev'.trans (heq_of_eq hBw.symm)
    have hBuw : HEq (B u a) (B w a) := by
      have hp := congrArg
        (fun r : Fin n =>
          (⟨r, B r a⟩ : Σ t : Fin n, mckayWormaldDSIncidence D S t)) hu
      exact (Sigma.ext_iff.mp hp).2
    rw [hBv]
    change mckayWormaldDSIncidenceReverse
        (mckayWormaldDSColoredCellFiberEquiv i D S hiell hit p c v ⟨w, x⟩) =
      B u a
    exact eq_of_heq (hrev.trans hBuw.symm)

/-- A local cell-fiber equivalence determines the colouring from its port values. -/
lemma mckayWormaldDSPortAssignmentColoring_eq_of_cellFiberEquiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hdisjoint : Disjoint D S)
    (r : FinitePairingOn (Fin n × Fin d))
    (c : mckayWormaldDoubleLinkColoring r)
    (E : ∀ v : Fin n, (Σ w : Fin n, pairingCellFiber r v w) ≃
      mckayWormaldDSIncidence D S v)
    (hD : ∀ (uv : mckayWormaldCanonicalDoubleLinkIndex r),
      D.Adj uv.1.1 uv.1.2)
    (hE : ∀ (uv : mckayWormaldCanonicalDoubleLinkIndex r) (k : Fin 2),
      E uv.1.1 ⟨uv.1.2, c uv k⟩ =
        Sum.inl
          ⟨⟨uv.1.2,
            (SimpleGraph.mem_neighborFinset D uv.1.1 uv.1.2).mpr
              (hD uv)⟩, k⟩)
    (B : mckayWormaldDSPortAssignment (d := d) D S)
    (hpair : mckayWormaldDSPortAssignmentPairing D S B = r)
    (hB : ∀ (v : Fin n) (j : Fin d), B v j =
      E v ⟨((r.1 (v, j)).1), ⟨j, rfl⟩⟩) :
    cast (congrArg (fun q : FinitePairingOn (Fin n × Fin d) =>
      mckayWormaldDoubleLinkColoring q) hpair)
      (mckayWormaldDSPortAssignmentColoring i D S hiell hidouble hit hdisjoint B) = c := by
  cases hpair
  change mckayWormaldDSPortAssignmentColoring i D S hiell hidouble hit hdisjoint B = c
  funext uv
  apply Equiv.ext
  intro k
  dsimp [mckayWormaldDSPortAssignmentColoring]
  have hDuv : D.Adj uv.1.1 uv.1.2 := hD uv
  have hSuv : ¬ S.Adj uv.1.1 uv.1.2 := by
    intro hS
    have hdisjointEdge : Disjoint D.edgeSet S.edgeSet :=
      SimpleGraph.disjoint_edgeSet.mpr hdisjoint
    have hDmem : s(uv.1.1, uv.1.2) ∈ D.edgeSet :=
      (SimpleGraph.mem_edgeSet D).mpr hDuv
    have hSmem : s(uv.1.1, uv.1.2) ∈ S.edgeSet :=
      (SimpleGraph.mem_edgeSet S).mpr hS
    exact (Set.disjoint_left.mp hdisjointEdge hDmem) hSmem
  apply (mckayWormaldDSPortAssignmentPairingCellFiberEquiv D S B
    uv.1.1 uv.1.2).injective
  change (mckayWormaldDSPortAssignmentPairingCellFiberEquiv D S B
      uv.1.1 uv.1.2) ((mckayWormaldDSPortAssignmentPairingCellFiberEquiv D S B
        uv.1.1 uv.1.2).symm
      ((mckayWormaldDSIncidenceEndpointFiberEquivFin2 D S hDuv hSuv).symm k)) =
    (mckayWormaldDSPortAssignmentPairingCellFiberEquiv D S B
      uv.1.1 uv.1.2) (c uv k)
  rw [(mckayWormaldDSPortAssignmentPairingCellFiberEquiv D S B
    uv.1.1 uv.1.2).apply_symm_apply]
  let x : pairingCellFiber (mckayWormaldDSPortAssignmentPairing D S B)
      uv.1.1 uv.1.2 := c uv k
  let j : Fin d := x.1
  have hfirst : ((mckayWormaldDSPortAssignmentPairing D S B).1
      (uv.1.1, j)).1 = uv.1.2 := by
    simpa [j] using x.2
  have hcell :
      (⟨((mckayWormaldDSPortAssignmentPairing D S B).1
          (uv.1.1, j)).1, ⟨j, rfl⟩⟩ :
        Σ w : Fin n, pairingCellFiber
          (mckayWormaldDSPortAssignmentPairing D S B) uv.1.1 w) =
      ⟨uv.1.2, x⟩ := by
    apply Sigma.ext
    · exact hfirst
    · let lhs : pairingCellFiber (mckayWormaldDSPortAssignmentPairing D S B)
          uv.1.1 ((mckayWormaldDSPortAssignmentPairing D S B).1
            (uv.1.1, j)).1 := ⟨j, rfl⟩
      have hval {w : Fin n} (h : w = uv.1.2)
          (q : pairingCellFiber (mckayWormaldDSPortAssignmentPairing D S B)
            uv.1.1 w) :
          (cast (congrArg (pairingCellFiber
            (mckayWormaldDSPortAssignmentPairing D S B) uv.1.1) h) q).1 = q.1 := by
        cases h
        rfl
      have hcast : cast (congrArg
          (pairingCellFiber (mckayWormaldDSPortAssignmentPairing D S B) uv.1.1)
          hfirst) lhs = x := by
        apply Subtype.ext
        calc
          (cast (congrArg
              (pairingCellFiber (mckayWormaldDSPortAssignmentPairing D S B)
                uv.1.1) hfirst) lhs).1 = lhs.1 :=
            hval hfirst lhs
          _ = j := rfl
          _ = x.1 := by rfl
      exact cast_eq_iff_heq.mp hcast
  have hBx : B uv.1.1 j = E uv.1.1 ⟨uv.1.2, x⟩ := by
    rw [hB uv.1.1 j, hcell]
  have hinc :
      (mckayWormaldDSPortAssignmentPairingCellFiberEquiv D S B
        uv.1.1 uv.1.2) x =
        (⟨(Sum.inl
          ⟨⟨uv.1.2,
            (SimpleGraph.mem_neighborFinset D uv.1.1 uv.1.2).mpr hDuv⟩, k⟩ :
            mckayWormaldDSIncidence D S uv.1.1), by rfl⟩ :
          {y : mckayWormaldDSIncidence D S uv.1.1 //
            mckayWormaldDSIncidenceEndpoint y = uv.1.2}) := by
    calc
      (mckayWormaldDSPortAssignmentPairingCellFiberEquiv D S B
          uv.1.1 uv.1.2) x =
          ⟨B uv.1.1 x.1, by
            simpa [mckayWormaldDSPortAssignmentPairing,
              mckayWormaldDSPortAssignmentMate, pairingCellFiber] using x.2⟩ := by
        rfl
      _ = (⟨E uv.1.1 ⟨uv.1.2, x⟩, by
          rw [hE uv k]
          rfl⟩ :
          {y : mckayWormaldDSIncidence D S uv.1.1 //
            mckayWormaldDSIncidenceEndpoint y = uv.1.2}) := by
        apply Subtype.ext
        simpa [j] using hBx
      _ = _ := by
        apply Subtype.ext
        exact hE uv k
  rw [hinc]
  apply Subtype.ext
  rfl

/-- Recovering the port assignment is a left inverse of
`mckayWormaldDSPortAssignmentColoredFiberMap`. -/
theorem mckayWormaldDSColoredFiberPortAssignment_map_leftInverse
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hdisjoint : Disjoint D S)
    (A : mckayWormaldDSPortAssignment (d := d) D S) :
    mckayWormaldDSColoredFiberPortAssignment i D S hiell hit
        (mckayWormaldDSPortAssignmentColoredFiberMap i D S hiell hidouble hit
          hdisjoint A) = A := by
  funext v
  apply Equiv.ext
  intro j
  simp [mckayWormaldDSColoredFiberPortAssignment,
    mckayWormaldDSPortAssignmentColoredFiberMap]
  cases h : A v j with
  | inl x =>
      rcases x with ⟨x, k⟩
      simp [mckayWormaldDSColoredCellFiberEquiv]
      dsimp [Equiv.ofBijective]
      have hendpoint :
          (((mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A).1.1.1.1).1
            (v, j)).1 = x := by
        simp [mckayWormaldDSPortAssignmentFixedFiber,
          mckayWormaldDSPortAssignmentPairing,
          mckayWormaldDSPortAssignmentMate,
          mckayWormaldDSIncidenceEndpoint, h]
      have hD : D.Adj v
          (((mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A).1.1.1.1).1
            (v, j)).1 := by
        rw [hendpoint]
        exact (SimpleGraph.mem_neighborFinset D v x).mp x.property
      have hmap := mckayWormaldDSColoredCellFiberMap_of_double
        i D S hiell hit
        (mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A)
        (mckayWormaldDSPortAssignmentColoring i D S hiell hidouble hit hdisjoint A)
        v (((mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A).1.1.1.1).1
          (v, j)).1 hD (⟨j, rfl⟩)
      rw [hmap]
      apply congrArg Sum.inl
      apply Prod.ext
      · apply Subtype.ext
        exact hendpoint
      · change (mckayWormaldDSColoredDoubleCellEquiv i D S hiell hit
          (mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A)
          (mckayWormaldDSPortAssignmentColoring i D S hiell hidouble hit hdisjoint A) hD)
            ⟨j, rfl⟩ = k
        let w : Fin n :=
          (((mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A).1.1.1.1).1
            (v, j)).1
        have hw : w = x := hendpoint
        by_cases hlt : v < w
        · have hxlt : v < (x : Fin n) := by
            exact hw ▸ hlt
          have hS : ¬ S.Adj v w := by
            intro hSv
            have hdisjoint' := mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D S
              (mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A)
            have hdisjointEdge : Disjoint D.edgeSet S.edgeSet :=
              SimpleGraph.disjoint_edgeSet.mpr hdisjoint'
            have hDmem : s(v, w) ∈ D.edgeSet := by
              apply (SimpleGraph.mem_edgeSet D).mpr
              exact hD
            have hSmem : s(v, w) ∈ S.edgeSet :=
              (SimpleGraph.mem_edgeSet S).mpr hSv
            exact (Set.disjoint_left.mp hdisjointEdge hDmem) hSmem
          unfold mckayWormaldDSColoredDoubleCellEquiv
          rw [dite_eq_left hlt]
          have hAw : mckayWormaldDSIncidenceEndpoint (A v j) = w := by
            rw [h]
            exact hw.symm
          have hAw' : mckayWormaldDSIncidenceEndpoint (A v j) =
              (((mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A).1.1.1.1).1
                (v, j)).1 := by
            simpa [w] using hAw
          change (mckayWormaldDSIncidenceEndpointFiberEquivFin2 D S hD hS)
              ⟨(A v) j, hAw'⟩ = k
          have hsum : mckayWormaldDSIncidenceEndpoint
              (Sum.inl (x, k) : mckayWormaldDSIncidence D S v) =
              (((mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A).1.1.1.1).1
                (v, j)).1 := hendpoint.symm
          have hz : (⟨(A v) j, hAw'⟩ :
              {z : mckayWormaldDSIncidence D S v //
                mckayWormaldDSIncidenceEndpoint z =
                  (((mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A).1.1.1.1).1
                    (v, j)).1}) =
              ⟨Sum.inl (x, k), hsum⟩ := by
            apply Subtype.ext
            exact h
          rw [hz]
          rfl
        · have hlt' : w < v := by
            have hxne : (x : Fin n) ≠ v := by
              intro hx
              exact D.irrefl (hx ▸
                (SimpleGraph.mem_neighborFinset D v x).mp x.property)
            have hwne : w ≠ v := by
              intro hwv
              apply hxne
              exact hw ▸ hwv
            exact lt_of_le_of_ne (le_of_not_gt hlt) hwne
          unfold mckayWormaldDSColoredDoubleCellEquiv
          rw [dite_eq_right hlt]
          dsimp only
          unfold mckayWormaldDSPortAssignmentColoring
          dsimp only
          let p := mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A
          let w' : Fin n := (((p.1.1.1.1).1) (v, j)).1
          let z : pairingCellFiber p.1.1.1.1 v w' := ⟨j, rfl⟩
          have hDvw : D.Adj v w' := by
            exact hD
          have hDwv : D.Adj w' v := (D.adj_comm v w').mp hDvw
          have hSwv : ¬ S.Adj w' v := by
            intro hS
            have hSvw : S.Adj v w' := (S.adj_comm w' v).mp hS
            have hdisjoint' := mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D S p
            have hdisjointEdge : Disjoint D.edgeSet S.edgeSet :=
              SimpleGraph.disjoint_edgeSet.mpr hdisjoint'
            have hDmem : s(v, w') ∈ D.edgeSet :=
              (SimpleGraph.mem_edgeSet D).mpr hDvw
            have hSmem : s(v, w') ∈ S.edgeSet :=
              (SimpleGraph.mem_edgeSet S).mpr hSvw
            exact (Set.disjoint_left.mp hdisjointEdge hDmem) hSmem
          have hz :
              ((mckayWormaldPairingCellFiberEquiv p.1.1.1.1 w' v).symm z).1 =
                (A w').symm (mckayWormaldDSIncidenceReverse ((A v) j)) := by
            rfl
          have hAendpoint :
              mckayWormaldDSIncidenceEndpoint ((A v) j) = w' := by
            rw [h]
            exact hendpoint.symm
          have hinc :
              (mckayWormaldDSPortAssignmentPairingCellFiberEquiv D S A w' v)
                  ((mckayWormaldPairingCellFiberEquiv p.1.1.1.1 w' v).symm z) =
                (⟨mckayWormaldDSIncidenceReverse ((A v) j),
                  mckayWormaldDSIncidenceEndpoint_reverse ((A v) j)⟩ :
                  {y : mckayWormaldDSIncidence D S w' //
                    mckayWormaldDSIncidenceEndpoint y = v}) := by
            apply Subtype.ext
            change (A w')
                ((mckayWormaldPairingCellFiberEquiv p.1.1.1.1 w' v).symm z).1 =
              mckayWormaldDSIncidenceReverse ((A v) j)
            rw [hz]
            exact (A w').apply_symm_apply _
          have hD' : D.Adj v
              (mckayWormaldDSIncidenceEndpoint ((A v) j)) := by
            rw [hAendpoint]
            exact hDvw
          have hS' : ¬ S.Adj v
              (mckayWormaldDSIncidenceEndpoint ((A v) j)) := by
            intro hSv
            apply hSwv
            rw [← hAendpoint]
            exact (S.adj_comm _ _).mp hSv
          have hrev :
              (mckayWormaldDSIncidenceEndpointFiberEquivFin2 D S hDwv hSwv)
                  ⟨mckayWormaldDSIncidenceReverse ((A v) j),
                    mckayWormaldDSIncidenceEndpoint_reverse ((A v) j)⟩ = k := by
            have hlocal := mckayWormaldDSIncidenceEndpointFiberEquivFin2_reverse
              D S (y := (A v) j) x k h hD' hS'
            cases hAendpoint
            exact hlocal
          change (mckayWormaldDSIncidenceEndpointFiberEquivFin2 D S hDwv hSwv)
              ((mckayWormaldDSPortAssignmentPairingCellFiberEquiv D S A w' v)
                ((mckayWormaldPairingCellFiberEquiv p.1.1.1.1 w' v).symm z)) = k
          rw [hinc]
          exact hrev
  | inr x =>
      have hendpoint :
          (((mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A).1.1.1.1).1
            (v, j)).1 = x := by
        simp [mckayWormaldDSPortAssignmentFixedFiber,
          mckayWormaldDSPortAssignmentPairing,
          mckayWormaldDSPortAssignmentMate,
          mckayWormaldDSIncidenceEndpoint, h]
      have hS : S.Adj v
          (((mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A).1.1.1.1).1
            (v, j)).1 := by
        rw [hendpoint]
        exact (SimpleGraph.mem_neighborFinset S v x).mp x.property
      have hD : ¬ D.Adj v
          (((mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A).1.1.1.1).1
            (v, j)).1 := by
        intro hD
        have hdisjoint' := mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D S
          (mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A)
        have hdisjointEdge : Disjoint D.edgeSet S.edgeSet :=
          SimpleGraph.disjoint_edgeSet.mpr hdisjoint'
        have hDmem : s(v,
            (((mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A).1.1.1.1).1
              (v, j)).1) ∈ D.edgeSet :=
          (SimpleGraph.mem_edgeSet D).mpr hD
        have hSmem : s(v,
            (((mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A).1.1.1.1).1
              (v, j)).1) ∈ S.edgeSet :=
          (SimpleGraph.mem_edgeSet S).mpr hS
        exact (Set.disjoint_left.mp hdisjointEdge hDmem) hSmem
      change mckayWormaldDSColoredCellFiberMap i D S hiell hit
          (mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A)
          (mckayWormaldDSPortAssignmentColoring i D S hiell hidouble hit hdisjoint A) v
          ⟨(((mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A).1.1.1.1).1
            (v, j)).1, ⟨j, rfl⟩⟩ = Sum.inr x
      rw [mckayWormaldDSColoredCellFiberMap_of_single
        i D S hiell hit
        (mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit hdisjoint A)
        (mckayWormaldDSPortAssignmentColoring i D S hiell hidouble hit hdisjoint A)
        v _ hS ⟨j, rfl⟩]
      apply congrArg Sum.inr
      apply Subtype.ext
      exact hendpoint

/-- Recovering the port assignment is a right inverse of
`mckayWormaldDSPortAssignmentColoredFiberMap`. -/
theorem mckayWormaldDSPortAssignmentColoredFiberMap_rightInverse
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hdisjoint : Disjoint D S)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (c : mckayWormaldDoubleLinkColoring p.1.1.1.1) :
    mckayWormaldDSPortAssignmentColoredFiberMap i D S hiell hidouble hit hdisjoint
        (mckayWormaldDSColoredFiberPortAssignment i D S hiell hit ⟨p, c⟩) =
      ⟨p, c⟩ := by
  let B := mckayWormaldDSColoredFiberPortAssignment i D S hiell hit ⟨p, c⟩
  have hpair : mckayWormaldDSPortAssignmentPairing D S B = p.1.1.1.1 := by
    simpa [B] using mckayWormaldDSPortAssignmentPairing_coloredFiberPortAssignment
      i D S hiell hit p c
  have hfix : mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit
      hdisjoint B = p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    simpa [mckayWormaldDSPortAssignmentFixedFiber] using hpair
  have hD : ∀ (uv : mckayWormaldCanonicalDoubleLinkIndex p.1.1.1.1),
      D.Adj uv.1.1 uv.1.2 := by
    intro uv
    have huv : uv.1.1 < uv.1.2 :=
      (Finset.mem_filter.mp uv.2).2.1
    have hpAdj :
        (mckayWormaldDoubleLinkGraph p.1.1.1.1).Adj uv.1.1 uv.1.2 :=
      (mckayWormaldDoubleLinkGraph_adj_iff_finset_mem_of_lt
        p.1.1.1.1 huv).mpr uv.2
    rw [p.1.2] at hpAdj
    exact hpAdj
  have hE : ∀ (uv : mckayWormaldCanonicalDoubleLinkIndex p.1.1.1.1)
      (k : Fin 2),
      (mckayWormaldDSColoredCellFiberEquiv i D S hiell hit p c uv.1.1)
          ⟨uv.1.2, c uv k⟩ =
        Sum.inl
          ⟨⟨uv.1.2,
            (SimpleGraph.mem_neighborFinset D uv.1.1 uv.1.2).mpr
              (hD uv)⟩, k⟩ := by
    intro uv k
    have hm := Finset.mem_filter.mp uv.2
    have huv : uv.1.1 < uv.1.2 := hm.2.1
    dsimp [mckayWormaldDSColoredCellFiberEquiv]
    change mckayWormaldDSColoredCellFiberMap i D S hiell hit p c uv.1.1
      ⟨uv.1.2, c uv k⟩ = _
    rw [mckayWormaldDSColoredCellFiberMap_of_double
      i D S hiell hit p c uv.1.1 uv.1.2 (hD uv) (c uv k)]
    unfold mckayWormaldDSColoredDoubleCellEquiv
    rw [dite_eq_left huv]
    let uv' : mckayWormaldCanonicalDoubleLinkIndex p.1.1.1.1 :=
      ⟨⟨uv.1.1, uv.1.2⟩, by
        simp only [mckayWormaldDoubleLinkFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨huv, hm.2.2⟩⟩
    have hcanon : uv' = uv := by
      apply Subtype.ext
      rfl
    have hlabel : (c uv').symm ((c uv) k) = k := by
      cases hcanon
      exact (c uv).symm_apply_apply k
    change
      (Sum.inl
        ⟨⟨uv.1.2,
          (SimpleGraph.mem_neighborFinset D uv.1.1 uv.1.2).mpr
            (hD uv)⟩, (c uv').symm ((c uv) k)⟩ :
        mckayWormaldDSIncidence D S uv.1.1) =
      Sum.inl
        ⟨⟨uv.1.2,
          (SimpleGraph.mem_neighborFinset D uv.1.1 uv.1.2).mpr
            (hD uv)⟩, k⟩
    rw [hlabel]
  have hB_eval : ∀ (v : Fin n) (j : Fin d), B v j =
      mckayWormaldDSColoredCellFiberEquiv i D S hiell hit p c v
        ⟨((p.1.1.1.1).1 (v, j)).1, ⟨j, rfl⟩⟩ := by
    intro v j
    rfl
  have hcolor := mckayWormaldDSPortAssignmentColoring_eq_of_cellFiberEquiv
    i D S hiell hidouble hit hdisjoint
    p.1.1.1.1 c
    (fun v => mckayWormaldDSColoredCellFiberEquiv i D S hiell hit p c v)
    hD hE B hpair (by
      intro v j
      simpa [B] using hB_eval v j)
  change
    (⟨mckayWormaldDSPortAssignmentFixedFiber i D S hiell hidouble hit
        hdisjoint B,
      mckayWormaldDSPortAssignmentColoring i D S hiell hidouble hit
        hdisjoint B⟩ : mckayWormaldDSColoredFiber i D S) = ⟨p, c⟩
  apply Sigma.ext
  · exact hfix
  · exact cast_eq_iff_heq.mp hcolor

/-- For a class with no loops, no triple links and `|E(D)|` double links, and disjoint `D, S`,
port assignments for `(D, S)` correspond bijectively to the coloured fixed `(D, S)` fiber. -/
noncomputable def mckayWormaldDSPortAssignmentColoredFiberEquiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hdisjoint : Disjoint D S) :
    mckayWormaldDSPortAssignment (d := d) D S ≃
      mckayWormaldDSColoredFiber i D S :=
  { toFun := mckayWormaldDSPortAssignmentColoredFiberMap
      i D S hiell hidouble hit hdisjoint
    invFun := mckayWormaldDSColoredFiberPortAssignment i D S hiell hit
    left_inv := mckayWormaldDSColoredFiberPortAssignment_map_leftInverse
      i D S hiell hidouble hit hdisjoint
    right_inv := by
      rintro ⟨p, c⟩
      exact mckayWormaldDSPortAssignmentColoredFiberMap_rightInverse
        i D S hiell hidouble hit hdisjoint p c }

theorem mckayWormaldDSColoredFiber_card_eq_portAssignment_card
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hdisjoint : Disjoint D S) :
    Fintype.card (mckayWormaldDSColoredFiber i D S) =
      Fintype.card (mckayWormaldDSPortAssignment (d := d) D S) := by
  exact Fintype.card_congr
    (mckayWormaldDSPortAssignmentColoredFiberEquiv i D S hiell hidouble hit
      hdisjoint).symm

/-- If every cell has `S`-degree plus twice its `D`-degree equal to `d`, the coloured fixed
`(D, S)` fiber of a class with no loops, no triple links and `|E(D)|` double links has `(d!)^n`
elements. -/
theorem mckayWormaldDSColoredFiber_card_eq_factorial_pow
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hdisjoint : Disjoint D S)
    (hprofile : ∀ v : Fin n, S.degree v + 2 * D.degree v = d) :
    Fintype.card (mckayWormaldDSColoredFiber i D S) =
      (Nat.factorial d) ^ n := by
  calc
    Fintype.card (mckayWormaldDSColoredFiber i D S) =
        Fintype.card (mckayWormaldDSPortAssignment (d := d) D S) :=
      mckayWormaldDSColoredFiber_card_eq_portAssignment_card
        i D S hiell hidouble hit hdisjoint
    _ = (Nat.factorial d) ^ n :=
      mckayWormaldDSPortAssignment_card D S hprofile

theorem mckayWormaldDoubleLinkFiber_card_eq_sum_singleLinkFibers
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D : SimpleGraph (Fin n)) :
    Fintype.card (mckayWormaldDoubleLinkFiber i D) =
      ∑ S : SimpleGraph (Fin n),
        Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) := by
  classical
  let f : mckayWormaldDoubleLinkFiber i D → SimpleGraph (Fin n) :=
    fun p => mckayWormaldSingleLinkGraph p.1.1.1
  have hcard := Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
  rw [hcard, Fintype.card_sigma]
  rfl

/-- A configuration class is partitioned by the value of the double-link graph `D(P)`. -/
theorem mckayWormaldConfigurationClass_card_eq_sum_doubleLinkFibers
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    Fintype.card (mckayWormaldConfigurationClass i) =
      ∑ D : SimpleGraph (Fin n), Fintype.card (mckayWormaldDoubleLinkFiber i D) := by
  classical
  let f : mckayWormaldConfigurationClass i → SimpleGraph (Fin n) :=
    fun p => mckayWormaldDoubleLinkGraph p.1.1
  have hcard := Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
  rw [hcard, Fintype.card_sigma]
  rfl

/-- The class sum of `∑ᵥ deg_D(v)²` conditioned on the double-link graph `D(P)`. This is the
weighted partition used before the fiber-ratio estimate of Lemma 3.5. -/
theorem mckayWormaldConfigurationClass_doubleLinkDegreeSquare_sum_eq_fiber_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ p : mckayWormaldConfigurationClass i,
      ∑ v : Fin n,
        (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) =
      ∑ D : SimpleGraph (Fin n),
        Fintype.card (mckayWormaldDoubleLinkFiber i D) *
          ∑ v : Fin n, (D.degree v)^2 := by
  let f : mckayWormaldConfigurationClass i → SimpleGraph (Fin n) :=
    fun p => mckayWormaldDoubleLinkGraph p.1.1
  have hsum :
      (∑ p : mckayWormaldConfigurationClass i,
        ∑ v : Fin n,
          (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) =
        ∑ z : (Σ D : SimpleGraph (Fin n),
          {p : mckayWormaldConfigurationClass i // f p = D}),
            ∑ v : Fin n, (z.1.degree v)^2 := by
    apply Fintype.sum_equiv ((Equiv.sigmaFiberEquiv f).symm)
    intro p
    have hproj :
        ((Equiv.sigmaFiberEquiv f).symm p).1 = f p := by
      rfl
    rw [hproj]
    dsimp [f]
    apply Finset.sum_congr rfl
    intro v hv
    rw [mckayWormaldDoubleLinkGraph_degree_eq_cellDegree]
  rw [hsum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro D hD
  change (∑ _p : {p : mckayWormaldConfigurationClass i // f p = D},
      ∑ v : Fin n, (D.degree v)^2) =
    Fintype.card (mckayWormaldDoubleLinkFiber i D) *
      ∑ v : Fin n, (D.degree v)^2
  simp [mckayWormaldDoubleLinkFiber, f,
    Finset.sum_const_nat (m := ∑ v : Fin n, (D.degree v)^2)
      (fun p hp => rfl)]

/-- The class sum of the factorial moment `∑ᵥ deg_D(v) (deg_D(v) - 1)` conditioned on the
double-link graph `D(P)`. -/
theorem mckayWormaldConfigurationClass_doubleLinkDegreeFactorial_sum_eq_fiber_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ p : mckayWormaldConfigurationClass i,
      ∑ v : Fin n,
        mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) =
      ∑ D : SimpleGraph (Fin n),
        Fintype.card (mckayWormaldDoubleLinkFiber i D) *
          ∑ v : Fin n, D.degree v * (D.degree v - 1) := by
  let f : mckayWormaldConfigurationClass i → SimpleGraph (Fin n) :=
    fun p => mckayWormaldDoubleLinkGraph p.1.1
  have hsum :
      (∑ p : mckayWormaldConfigurationClass i,
        ∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p.1.1 v *
            (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) =
        ∑ z : (Σ D : SimpleGraph (Fin n),
          {p : mckayWormaldConfigurationClass i // f p = D}),
            ∑ v : Fin n, z.1.degree v * (z.1.degree v - 1) := by
    apply Fintype.sum_equiv ((Equiv.sigmaFiberEquiv f).symm)
    intro p
    have hproj :
        ((Equiv.sigmaFiberEquiv f).symm p).1 = f p := by
      rfl
    rw [hproj]
    dsimp [f]
    apply Finset.sum_congr rfl
    intro v hv
    rw [mckayWormaldDoubleLinkGraph_degree_eq_cellDegree]
  rw [hsum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro D hD
  change (∑ _p : {p : mckayWormaldConfigurationClass i // f p = D},
      ∑ v : Fin n, D.degree v * (D.degree v - 1)) =
    Fintype.card (mckayWormaldDoubleLinkFiber i D) *
      ∑ v : Fin n, D.degree v * (D.degree v - 1)
  simp [mckayWormaldDoubleLinkFiber, f,
    Finset.sum_const_nat
      (m := ∑ v : Fin n, D.degree v * (D.degree v - 1))
      (fun p hp => rfl)]

/-- The sum of the four raw `X₂` correction terms of the forward switching (`p1p2`, `p2p4`,
`p5p6`, `p6p8`) over a class with no loops and no triple links, written as a sum over the
fixed-`D(P)` fibers, keeping the factorial moment of the double-link degrees. -/
theorem mckayWormaldDSwitchingForwardRawX2_branchAggregate_eq_fixedDoubleLinkFiber
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate i +
        mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate i +
        mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate i +
        mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate i =
      (∑ D : SimpleGraph (Fin n),
        Fintype.card (mckayWormaldDoubleLinkFiber i D) *
          (4 * ((4 * i.2.1.1 * d -
            2 * ((∑ v : Fin n, D.degree v * (D.degree v - 1)) +
              2 * i.2.1.1)) * d *
            Fintype.card (Fin n × Fin d)))) := by
  rw [mckayWormaldDSwitchingForwardRawX2_branchAggregate_eq_fourfold_endpointCard_factorial
    i hloop htriple]
  let f : mckayWormaldConfigurationClass i → SimpleGraph (Fin n) :=
    fun p => mckayWormaldDoubleLinkGraph p.1.1
  have hsum :
      (∑ p : mckayWormaldConfigurationClass i,
        4 * ((4 * i.2.1.1 * d -
          2 * ((∑ v : Fin n,
            mckayWormaldDoubleLinkCellDegree p.1.1 v *
              (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) +
            2 * i.2.1.1)) * d *
          Fintype.card (Fin n × Fin d))) =
        ∑ z : (Σ D : SimpleGraph (Fin n),
          {p : mckayWormaldConfigurationClass i // f p = D}),
          4 * ((4 * i.2.1.1 * d -
            2 * ((∑ v : Fin n, z.1.degree v * (z.1.degree v - 1)) +
              2 * i.2.1.1)) * d *
            Fintype.card (Fin n × Fin d)) := by
    apply Fintype.sum_equiv ((Equiv.sigmaFiberEquiv f).symm)
    intro p
    have hproj :
        ((Equiv.sigmaFiberEquiv f).symm p).1 = f p := by
      rfl
    rw [hproj]
    dsimp [f]
    congr 6
    apply Finset.sum_congr rfl
    intro v hv
    rw [mckayWormaldDoubleLinkGraph_degree_eq_cellDegree]
  rw [hsum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro D hD
  change (∑ _p : {p : mckayWormaldConfigurationClass i // f p = D},
      4 * ((4 * i.2.1.1 * d -
        2 * ((∑ v : Fin n, D.degree v * (D.degree v - 1)) +
          2 * i.2.1.1)) * d *
        Fintype.card (Fin n × Fin d))) =
    Fintype.card (mckayWormaldDoubleLinkFiber i D) *
      (4 * ((4 * i.2.1.1 * d -
        2 * ((∑ v : Fin n, D.degree v * (D.degree v - 1)) +
          2 * i.2.1.1)) * d *
        Fintype.card (Fin n × Fin d)))
  simp [mckayWormaldDoubleLinkFiber, f]

/-- The averaged forward endpoint bound of a class with no loops and no triple links, written
over the fixed-`D(P)` fibers, keeping the signed factorial correction. -/
theorem mckayWormaldDSwitching_cleanAveragedForwardEndpoint_eq_fixedDoubleLinkFiber
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    mckayWormaldDSwitching_cleanAveragedForwardEndpoint i =
      (Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2)) -
        (Fintype.card (mckayWormaldConfigurationClass i) *
            (11 * (4 * i.2.1.1) * d *
              (n * d - 4 * i.2.1.1)) +
          ∑ D : SimpleGraph (Fin n),
            Fintype.card (mckayWormaldDoubleLinkFiber i D) *
              (4 * ((4 * i.2.1.1 * d -
                2 * ((∑ v : Fin n, D.degree v * (D.degree v - 1)) +
                  2 * i.2.1.1)) * d * (n * d)))) := by
  have hdegree :=
    mckayWormaldDSwitchingForwardRawX2_branchAggregate_eq_fourfold_endpointCard_degreeSquare
      i hloop htriple
  have hfixed :=
    mckayWormaldDSwitchingForwardRawX2_branchAggregate_eq_fixedDoubleLinkFiber
      i hloop htriple
  have hfixed' :
      mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate i =
        ∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber i D) *
            (4 * ((4 * i.2.1.1 * d -
              2 * ((∑ v : Fin n, D.degree v * (D.degree v - 1)) +
                2 * i.2.1.1)) * d * (n * d))) := by
    simpa using hfixed
  have hnormalize :
      mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate i +
          mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate i =
        ∑ p : mckayWormaldConfigurationClass i,
          4 * ((4 * i.2.1.1 * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
            (n * d)) := by
    rw [hdegree]
    apply Finset.sum_congr rfl
    intro p hp
    have hendpoint :
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
          4 * i.2.1.1 := by
      calc
        Fintype.card (mckayWormaldDoubleLinkEndpoint p.1.1) =
            4 * mckayWormaldDoubleLinkCount p.1.1 :=
          mckayWormaldDoubleLinkEndpoint_card p.1.1
        _ = 4 * i.2.1.1 := by
          rw [mckayWormaldConfigurationClass_doubleLinkCount_eq i p]
    rw [hendpoint]
    simp
  have hcorrection :
      (∑ p : mckayWormaldConfigurationClass i,
        4 * ((4 * i.2.1.1 * d -
          2 * ∑ v : Fin n,
            (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
          (n * d))) =
        ∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber i D) *
            (4 * ((4 * i.2.1.1 * d -
              2 * ((∑ v : Fin n, D.degree v * (D.degree v - 1)) +
                2 * i.2.1.1)) * d * (n * d))) := by
    calc
      (∑ p : mckayWormaldConfigurationClass i,
          4 * ((4 * i.2.1.1 * d -
            2 * ∑ v : Fin n,
              (mckayWormaldDoubleLinkCellDegree p.1.1 v)^2) * d *
            (n * d))) =
          mckayWormaldDSwitchingForwardRawX2_p1p2_classAggregate i +
            mckayWormaldDSwitchingForwardRawX2_p2p4_classAggregate i +
            mckayWormaldDSwitchingForwardRawX2_p5p6_classAggregate i +
            mckayWormaldDSwitchingForwardRawX2_p6p8_classAggregate i :=
        hnormalize.symm
      _ = ∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber i D) *
            (4 * ((4 * i.2.1.1 * d -
              2 * ((∑ v : Fin n, D.degree v * (D.degree v - 1)) +
                2 * i.2.1.1)) * d * (n * d))) :=
        hfixed'
  unfold mckayWormaldDSwitching_cleanAveragedForwardEndpoint
  rw [hcorrection]

end
end
end Games.FeigeKilian
