import Grassmann.BilinearForms.RankOne.Reindex

/-!
# Stability of affine pair families

This file proves the graph-theoretic facts behind the agreement theorem for affine pair families:
one selected two-point coset `{b, b + h}` of `F₂^r` in every nonzero direction `h`, tested by
checking that two random distinct pairs intersect.

* Perfect agreement: an injectively indexed family of at least four pairwise intersecting
  two-point sets has a common point (`exists_common_mem_of_pairwise_intersecting_pairs`). Three
  edges of a triangle show that four is needed; this triangle is the obstruction in dimension
  two over `F₂`. For affine pairs in dimension `r ≥ 3` this gives a point `x` with every pair
  equal to `{x, x + h}` (`selectedAffinePair_eq_pointStrategy_of_pairwise_intersecting`).
* Sharp disjoint-pair count: a family of `m ≥ 7` two-point edges with no common vertex has at
  least `2 * (m - 3)` ordered disjoint pairs
  (`twice_card_sub_three_le_orderedDisjointPairs_of_no_common_vertex`); a one-edge corruption of
  a star attains it (`exists_oneEdgeCorruption_acceptance_eq_sharpBound`).
* Stability: if a family of at least seven edges is rejected with probability at most `1 / 4`,
  some vertex lies outside at most a `3 * rejection` fraction of the edges
  (`exists_vertex_outsideFraction_le_three_mul_rejection`,
  `exists_point_selectedAffinePair_outsideFraction_le_three_mul_rejection`).
-/

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- A two-point finite set containing `x` consists of `x` and one other point. -/
theorem exists_eq_pair_of_card_eq_two_of_mem {V : Type*} [DecidableEq V]
    {edge : Finset V} {x : V} (hcard : edge.card = 2) (hx : x ∈ edge) :
    ∃ y, y ≠ x ∧ edge = {x, y} := by
  rw [Finset.card_eq_two] at hcard
  obtain ⟨a, b, hab, rfl⟩ := hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b, hab.symm, rfl⟩
  · exact ⟨a, hab, Finset.pair_comm _ _⟩

/-- Two distinct members determine a two-point finite set. -/
theorem eq_pair_of_card_eq_two_of_mem {V : Type*} [DecidableEq V]
    {edge : Finset V} {x y : V} (hcard : edge.card = 2)
    (hx : x ∈ edge) (hy : y ∈ edge) (hxy : x ≠ y) :
    edge = {x, y} := by
  obtain ⟨z, hzx, hedge⟩ := exists_eq_pair_of_card_eq_two_of_mem hcard hx
  rw [hedge] at hy ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with hy | hy
  · exact False.elim (hxy hy.symm)
  · rw [hy]

/-- Indices of the selected graph edges incident to `x`. -/
def pairFamilyStar {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (x : V) : Finset ι :=
  Finset.univ.filter fun i ↦ x ∈ edge i

/-- Edges in the star at `x` that meet a fixed selected edge. -/
def pairFamilyStarMeetingEdge
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (x : V) (i : ι) : Finset ι :=
  (pairFamilyStar edge x).filter fun j ↦ ¬Disjoint (edge j) (edge i)

/-- An edge outside a star can meet at most two edges of that star: each
meeting star edge is uniquely determined by its other endpoint in the fixed
two-point edge.  This is the counting step in the high-degree case of
the sharp disjoint-pair estimate. -/
theorem card_pairFamilyStarMeetingEdge_le_two
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (hsize : ∀ i, (edge i).card = 2)
    (hinjective : Function.Injective edge) (x : V) (i : ι)
    (hxi : x ∉ edge i) :
    (pairFamilyStarMeetingEdge edge x i).card ≤ 2 := by
  classical
  let commonVertex : {j // j ∈ pairFamilyStarMeetingEdge edge x i} → V :=
    fun j ↦ Classical.choose (Finset.not_disjoint_iff.mp
      (Finset.mem_filter.mp j.2).2)
  have hcommonVertex (j : {j // j ∈ pairFamilyStarMeetingEdge edge x i}) :
      commonVertex j ∈ edge j.1 ∧ commonVertex j ∈ edge i :=
    Classical.choose_spec (Finset.not_disjoint_iff.mp
      (Finset.mem_filter.mp j.2).2)
  let f : {j // j ∈ pairFamilyStarMeetingEdge edge x i} → {v // v ∈ edge i} :=
    fun j ↦ ⟨commonVertex j, (hcommonVertex j).2⟩
  have hf : Function.Injective f := by
    intro j k hjk
    apply Subtype.ext
    apply hinjective
    have hxj : x ∈ edge j.1 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp j.2).1).2
    have hxk : x ∈ edge k.1 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp k.2).1).2
    have hjne : x ≠ commonVertex j := by
      intro heq
      exact hxi (heq ▸ (hcommonVertex j).2)
    have hkne : x ≠ commonVertex k := by
      intro heq
      exact hxi (heq ▸ (hcommonVertex k).2)
    rw [eq_pair_of_card_eq_two_of_mem (hsize j.1) hxj
        (hcommonVertex j).1 hjne,
      eq_pair_of_card_eq_two_of_mem (hsize k.1) hxk
        (hcommonVertex k).1 hkne]
    have hvertices : commonVertex j = commonVertex k :=
      congrArg Subtype.val hjk
    rw [hvertices]
  calc
    (pairFamilyStarMeetingEdge edge x i).card =
        Fintype.card {j // j ∈ pairFamilyStarMeetingEdge edge x i} := by
      rw [Fintype.card_coe]
    _ ≤ Fintype.card {v // v ∈ edge i} := Fintype.card_le_of_injective f hf
    _ = 2 := by rw [Fintype.card_coe, hsize]

/-- Consequently, an edge outside a star of degree `Delta` is disjoint from
at least `Delta - 2` of its edges. -/
theorem star_card_sub_two_le_disjoint_star_edges
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (hsize : ∀ i, (edge i).card = 2)
    (hinjective : Function.Injective edge) (x : V) (i : ι)
    (hxi : x ∉ edge i) :
    (pairFamilyStar edge x).card - 2 ≤
      ((pairFamilyStar edge x).filter fun j ↦ Disjoint (edge j) (edge i)).card := by
  classical
  have hmeet := card_pairFamilyStarMeetingEdge_le_two
    edge hsize hinjective x i hxi
  have hpartition : (pairFamilyStar edge x).card =
      (pairFamilyStarMeetingEdge edge x i).card +
        ((pairFamilyStar edge x).filter fun j ↦ Disjoint (edge j) (edge i)).card := by
    simpa only [pairFamilyStarMeetingEdge, not_not] using
      (Finset.card_filter_add_card_filter_not
        (s := pairFamilyStar edge x) fun j ↦ ¬Disjoint (edge j) (edge i)).symm
  omega

/-- Indices of the other selected edges that meet a fixed edge. -/
def pairFamilyMeetingOtherEdges
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (i : ι) : Finset ι :=
  Finset.univ.filter fun j ↦ j ≠ i ∧ ¬Disjoint (edge j) (edge i)

/-- If every vertex has degree at most `Delta`, a fixed two-point edge meets
at most `2 * (Delta - 1)` other edges.  Indeed, after writing the edge as
`{x,y}`, every meeting edge lies in the star at `x` or the star at `y`, with
the fixed edge itself erased from both stars. -/
theorem card_pairFamilyMeetingOtherEdges_le
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (hsize : ∀ i, (edge i).card = 2)
    (Delta : ℕ) (hdegree : ∀ x, (pairFamilyStar edge x).card ≤ Delta)
    (i : ι) :
    (pairFamilyMeetingOtherEdges edge i).card ≤ 2 * (Delta - 1) := by
  classical
  obtain ⟨x, y, hxy, hi⟩ := Finset.card_eq_two.mp (hsize i)
  let cover := (pairFamilyStar edge x).erase i ∪ (pairFamilyStar edge y).erase i
  have hsubset : pairFamilyMeetingOtherEdges edge i ⊆ cover := by
    intro j hj
    have hjData := (Finset.mem_filter.mp hj).2
    obtain ⟨z, hzj, hzi⟩ := Finset.not_disjoint_iff.mp hjData.2
    simp only [hi, Finset.mem_insert, Finset.mem_singleton] at hzi
    rw [Finset.mem_union]
    rcases hzi with hzx | hzy
    · left
      apply Finset.mem_erase.mpr
      refine ⟨hjData.1, ?_⟩
      rw [pairFamilyStar, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hzx ▸ hzj⟩
    · right
      apply Finset.mem_erase.mpr
      refine ⟨hjData.1, ?_⟩
      rw [pairFamilyStar, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hzy ▸ hzj⟩
  have hix : i ∈ pairFamilyStar edge x := by
    rw [pairFamilyStar, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [hi]⟩
  have hiy : i ∈ pairFamilyStar edge y := by
    rw [pairFamilyStar, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [hi]⟩
  have hxDegree := hdegree x
  have hyDegree := hdegree y
  have hxCard : ((pairFamilyStar edge x).erase i).card ≤ Delta - 1 := by
    rw [Finset.card_erase_of_mem hix]
    omega
  have hyCard : ((pairFamilyStar edge y).erase i).card ≤ Delta - 1 := by
    rw [Finset.card_erase_of_mem hiy]
    omega
  calc
    (pairFamilyMeetingOtherEdges edge i).card ≤ cover.card :=
      Finset.card_le_card hsubset
    _ ≤ ((pairFamilyStar edge x).erase i).card +
        ((pairFamilyStar edge y).erase i).card := by
      exact Finset.card_union_le _ _
    _ ≤ 2 * (Delta - 1) := by omega

/-- Ordered pairs of distinct selected edges that intersect. -/
def pairFamilyOrderedMeetingPairs
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) : Finset (ι × ι) :=
  (Finset.univ.product Finset.univ).filter fun pair ↦
    pair.1 ≠ pair.2 ∧ ¬Disjoint (edge pair.1) (edge pair.2)

/-- Ordered pairs of distinct selected edges that are disjoint. -/
def pairFamilyOrderedDisjointPairs
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) : Finset (ι × ι) :=
  (Finset.univ.product Finset.univ).filter fun pair ↦
    pair.1 ≠ pair.2 ∧ Disjoint (edge pair.1) (edge pair.2)

/-- Regrouping ordered intersecting edge pairs by their first edge. -/
theorem card_pairFamilyOrderedMeetingPairs_eq_sum
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) :
    (pairFamilyOrderedMeetingPairs edge).card =
      ∑ i, (pairFamilyMeetingOtherEdges edge i).card := by
  classical
  calc
    (pairFamilyOrderedMeetingPairs edge).card =
        ∑ pair ∈ Finset.univ.product Finset.univ,
          if pair.1 ≠ pair.2 ∧ ¬Disjoint (edge pair.1) (edge pair.2) then 1 else 0 := by
      rw [pairFamilyOrderedMeetingPairs]
      exact (Finset.sum_boole _ _).symm
    _ = ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
          if i ≠ j ∧ ¬Disjoint (edge i) (edge j) then 1 else 0 := by
      exact Finset.sum_product _ _ _
    _ = ∑ i ∈ Finset.univ, (pairFamilyMeetingOtherEdges edge i).card := by
      apply Finset.sum_congr rfl
      intro i _
      rw [pairFamilyMeetingOtherEdges]
      have hbool := Finset.sum_boole (R := ℕ) (s := Finset.univ)
        (p := fun j ↦ j ≠ i ∧ ¬Disjoint (edge j) (edge i))
      simpa only [Nat.cast_id, ne_comm, disjoint_comm] using hbool
    _ = ∑ i, (pairFamilyMeetingOtherEdges edge i).card := by
      rfl

/-- Intersecting and disjoint ordered edge pairs partition all ordered pairs
of distinct indices. -/
theorem card_orderedMeeting_add_card_orderedDisjoint
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) :
    (pairFamilyOrderedMeetingPairs edge).card +
        (pairFamilyOrderedDisjointPairs edge).card =
      Fintype.card ι * Fintype.card ι - Fintype.card ι := by
  classical
  let distinctPairs :=
    (Finset.univ.product Finset.univ).filter fun pair : ι × ι ↦ pair.1 ≠ pair.2
  have hpartition : (pairFamilyOrderedMeetingPairs edge).card +
      (pairFamilyOrderedDisjointPairs edge).card = distinctPairs.card := by
    simpa only [pairFamilyOrderedMeetingPairs, pairFamilyOrderedDisjointPairs,
      distinctPairs, Finset.filter_filter, and_assoc, not_not] using
      (Finset.card_filter_add_card_filter_not
        (s := distinctPairs) fun pair ↦ ¬Disjoint (edge pair.1) (edge pair.2))
  have hdistinct : distinctPairs.card =
      Fintype.card ι * Fintype.card ι - Fintype.card ι := by
    have heq : distinctPairs = (Finset.univ : Finset ι).offDiag := by
      ext pair
      simp [distinctPairs]
    rw [heq, Finset.offDiag_card, Finset.card_univ]
  rw [hpartition, hdistinct]

/-- Low-degree case of the disjoint-pair count.  If every vertex has degree at most `Delta`, then
there are at least `m * m - m - m * (2 * (Delta - 1))` ordered disjoint pairs: summing the
pointwise meeting-edge estimate bounds the ordered intersecting pairs, and the disjoint pairs are
their complement. -/
theorem orderedDisjointPairs_lowerBound_of_degree_le
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (hsize : ∀ i, (edge i).card = 2)
    (Delta : ℕ) (hdegree : ∀ x, (pairFamilyStar edge x).card ≤ Delta) :
    Fintype.card ι * Fintype.card ι - Fintype.card ι -
        Fintype.card ι * (2 * (Delta - 1)) ≤
      (pairFamilyOrderedDisjointPairs edge).card := by
  have hpointwise : ∀ i,
      (pairFamilyMeetingOtherEdges edge i).card ≤ 2 * (Delta - 1) :=
    card_pairFamilyMeetingOtherEdges_le edge hsize Delta hdegree
  have hmeeting : (pairFamilyOrderedMeetingPairs edge).card ≤
      Fintype.card ι * (2 * (Delta - 1)) := by
    rw [card_pairFamilyOrderedMeetingPairs_eq_sum]
    calc
      ∑ i, (pairFamilyMeetingOtherEdges edge i).card ≤
          ∑ _i : ι, 2 * (Delta - 1) := by
        exact Finset.sum_le_sum fun i _ ↦ hpointwise i
      _ = Fintype.card ι * (2 * (Delta - 1)) := by simp
  have hpartition := card_orderedMeeting_add_card_orderedDisjoint edge
  omega

/-- Selected edges outside the star centered at `x`. -/
def pairFamilyOutsideStar
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (x : V) : Finset ι :=
  Finset.univ.filter fun i ↦ x ∉ edge i

/-- Disjoint ordered pairs directed from an edge outside the star at `x` to
an edge in that star. -/
def pairFamilyOutsideToStarDisjointPairs
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (x : V) : Finset (ι × ι) :=
  ((pairFamilyOutsideStar edge x).product (pairFamilyStar edge x)).filter
    fun pair ↦ Disjoint (edge pair.1) (edge pair.2)

/-- The directed outside-to-star disjoint pairs satisfy the aggregate form of
the pointwise `Delta - 2` estimate. -/
theorem outside_mul_star_sub_two_le_card_outsideToStarDisjointPairs
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (hsize : ∀ i, (edge i).card = 2)
    (hinjective : Function.Injective edge) (x : V) :
    (pairFamilyOutsideStar edge x).card * ((pairFamilyStar edge x).card - 2) ≤
      (pairFamilyOutsideToStarDisjointPairs edge x).card := by
  classical
  have hcard : (pairFamilyOutsideToStarDisjointPairs edge x).card =
      ∑ i ∈ pairFamilyOutsideStar edge x,
        ((pairFamilyStar edge x).filter fun j ↦ Disjoint (edge i) (edge j)).card := by
    calc
      (pairFamilyOutsideToStarDisjointPairs edge x).card =
          ∑ pair ∈ (pairFamilyOutsideStar edge x).product (pairFamilyStar edge x),
            if Disjoint (edge pair.1) (edge pair.2) then 1 else 0 := by
        rw [pairFamilyOutsideToStarDisjointPairs]
        exact (Finset.sum_boole _ _).symm
      _ = ∑ i ∈ pairFamilyOutsideStar edge x, ∑ j ∈ pairFamilyStar edge x,
            if Disjoint (edge i) (edge j) then 1 else 0 := by
        exact Finset.sum_product _ _ _
      _ = ∑ i ∈ pairFamilyOutsideStar edge x,
          ((pairFamilyStar edge x).filter fun j ↦ Disjoint (edge i) (edge j)).card := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_boole _ _
  rw [hcard]
  calc
    (pairFamilyOutsideStar edge x).card * ((pairFamilyStar edge x).card - 2) =
        ∑ _i ∈ pairFamilyOutsideStar edge x,
          ((pairFamilyStar edge x).card - 2) := by
      simp
    _ ≤ ∑ i ∈ pairFamilyOutsideStar edge x,
        ((pairFamilyStar edge x).filter fun j ↦ Disjoint (edge i) (edge j)).card := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [disjoint_comm] using
        (star_card_sub_two_le_disjoint_star_edges edge hsize hinjective x i
          (Finset.mem_filter.mp hi).2)

/-- High-degree case of the disjoint-pair count.  Both orientations of every
outside-to-star disjoint pair occur among the ordered disjoint pairs, and the
two orientations are disjoint because one starts outside the star and the
other starts inside it. -/
theorem twice_outside_mul_star_sub_two_le_orderedDisjointPairs
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (hsize : ∀ i, (edge i).card = 2)
    (hinjective : Function.Injective edge) (x : V) :
    2 * ((pairFamilyOutsideStar edge x).card *
        ((pairFamilyStar edge x).card - 2)) ≤
      (pairFamilyOrderedDisjointPairs edge).card := by
  classical
  let forward := pairFamilyOutsideToStarDisjointPairs edge x
  let backward := forward.image fun pair ↦ (pair.2, pair.1)
  have hswapInjective : Function.Injective (fun pair : ι × ι ↦ (pair.2, pair.1)) := by
    intro a b hab
    exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
  have hbackwardCard : backward.card = forward.card := by
    exact Finset.card_image_of_injective _ hswapInjective
  have hdisjoint : Disjoint forward backward := by
    rw [Finset.disjoint_left]
    intro pair hforward hbackward
    obtain ⟨source, hsource, hswap⟩ := Finset.mem_image.mp hbackward
    have hforwardProduct := (Finset.mem_filter.mp hforward).1
    have hsourceProduct := (Finset.mem_filter.mp hsource).1
    have hpairOutside := (Finset.mem_product.mp hforwardProduct).1
    have hsourceStar := (Finset.mem_product.mp hsourceProduct).2
    have heq : pair.1 = source.2 := congrArg Prod.fst hswap.symm
    have houtside : x ∉ edge pair.1 := (Finset.mem_filter.mp hpairOutside).2
    have hstar : x ∈ edge source.2 := (Finset.mem_filter.mp hsourceStar).2
    exact houtside (heq ▸ hstar)
  have hunionSubset : forward ∪ backward ⊆ pairFamilyOrderedDisjointPairs edge := by
    intro pair hpair
    rw [Finset.mem_union] at hpair
    rw [pairFamilyOrderedDisjointPairs, Finset.mem_filter]
    rcases hpair with hforward | hbackward
    · have hdata := Finset.mem_filter.mp hforward
      have hproduct := Finset.mem_product.mp hdata.1
      have houtside : x ∉ edge pair.1 := (Finset.mem_filter.mp hproduct.1).2
      have hstar : x ∈ edge pair.2 := (Finset.mem_filter.mp hproduct.2).2
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        ?_, hdata.2⟩
      intro heq
      exact houtside (heq ▸ hstar)
    · obtain ⟨source, hsource, hswap⟩ := Finset.mem_image.mp hbackward
      have hdata := Finset.mem_filter.mp hsource
      have hproduct := Finset.mem_product.mp hdata.1
      have houtside : x ∉ edge source.1 := (Finset.mem_filter.mp hproduct.1).2
      have hstar : x ∈ edge source.2 := (Finset.mem_filter.mp hproduct.2).2
      subst pair
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        ?_, hdata.2.symm⟩
      intro heq
      have heq' : source.2 = source.1 := by simpa using heq
      rw [heq'] at hstar
      exact houtside hstar
  have hforwardLower := outside_mul_star_sub_two_le_card_outsideToStarDisjointPairs
    edge hsize hinjective x
  change (pairFamilyOutsideStar edge x).card *
      ((pairFamilyStar edge x).card - 2) ≤ forward.card at hforwardLower
  calc
    2 * ((pairFamilyOutsideStar edge x).card *
        ((pairFamilyStar edge x).card - 2)) ≤ 2 * forward.card := by omega
    _ = (forward ∪ backward).card := by
      rw [Finset.card_union_of_disjoint hdisjoint, hbackwardCard]
      omega
    _ ≤ (pairFamilyOrderedDisjointPairs edge).card :=
      Finset.card_le_card hunionSubset

/-- Arithmetic step of the low-degree case (`2 * Delta ≤ m - 1`) for `m ≥ 7`. -/
theorem twice_card_sub_three_le_lowDegreeBound
    {m Delta : ℕ} (hm : 7 ≤ m) (hlow : 2 * Delta ≤ m - 1) :
    2 * (m - 3) ≤ m * m - m - m * (2 * (Delta - 1)) := by
  have hfactor : 2 * (Delta - 1) ≤ m - 3 := by omega
  have hmul := Nat.mul_le_mul_left m hfactor
  apply Nat.le_sub_of_add_le
  calc
    2 * (m - 3) + m * (2 * (Delta - 1)) ≤
        2 * (m - 3) + m * (m - 3) := Nat.add_le_add_left hmul _
    _ ≤ m * m - m := by
      have hmOne : (m - 1) + 1 = m := by omega
      have hmThree : (m - 3) + 3 = m := by omega
      have hrhs : m * m - m = m * (m - 1) := by
        calc
          m * m - m = m * m - m * 1 := by simp
          _ = m * (m - 1) := (Nat.mul_sub_left_distrib m m 1).symm
      rw [hrhs]
      nlinarith

/-- Arithmetic step of the high-degree case (`2 * Delta > m - 1`) for `m ≥ 7`. -/
theorem twice_card_sub_three_le_highDegreeBound
    {m Delta : ℕ} (hm : 7 ≤ m) (hDelta : Delta ≤ m - 1)
    (hhigh : ¬2 * Delta ≤ m - 1) :
    2 * (m - 3) ≤ 2 * ((m - Delta) * (Delta - 2)) := by
  have hDeltaThree : 3 ≤ Delta := by omega
  have hmDeltaPos : 1 ≤ m - Delta := by omega
  have hmThree : (m - 3) + 3 = m := by omega
  have hDeltaTwo : (Delta - 2) + 2 = Delta := by omega
  have hDeltaThreeEq : (Delta - 3) + 3 = Delta := by omega
  have hmDelta : (m - Delta) + Delta = m := by omega
  have hmDeltaSub : (m - Delta - 1) + 1 = m - Delta := by omega
  have hfactor : 0 ≤ (m - Delta - 1) * (Delta - 3) := Nat.zero_le _
  nlinarith

/-- Sharp disjoint-pair count: an injectively indexed family of at least
seven two-point edges with no common vertex has at least `2 * (m - 3)` ordered
disjoint edge pairs.  Equivalently, it has at least `m - 3` unordered disjoint
pairs. -/
theorem twice_card_sub_three_le_orderedDisjointPairs_of_no_common_vertex
    {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (hsize : ∀ i, (edge i).card = 2)
    (hinjective : Function.Injective edge) (hcard : 7 ≤ Fintype.card ι)
    (hnoCommon : ¬∃ x, ∀ i, x ∈ edge i) :
    2 * (Fintype.card ι - 3) ≤ (pairFamilyOrderedDisjointPairs edge).card := by
  classical
  have hindexNonempty : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let i₀ : ι := Classical.choice hindexNonempty
  have hedgeNonempty : (edge i₀).Nonempty := Finset.card_pos.mp (by rw [hsize]; omega)
  obtain ⟨v, hv⟩ := hedgeNonempty
  have hunivNonempty : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
  obtain ⟨x, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun y ↦ (pairFamilyStar edge y).card) hunivNonempty
  let Delta := (pairFamilyStar edge x).card
  have hdegree : ∀ y, (pairFamilyStar edge y).card ≤ Delta := by
    intro y
    exact hmax y (Finset.mem_univ y)
  have hDeltaLe : Delta ≤ Fintype.card ι := by
    exact Finset.card_le_univ (pairFamilyStar edge x)
  have hDeltaNe : Delta ≠ Fintype.card ι := by
    intro hDeltaEq
    apply hnoCommon
    refine ⟨x, fun i ↦ ?_⟩
    have hstarEq : pairFamilyStar edge x = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, ← hDeltaEq])
    have hiStar : i ∈ pairFamilyStar edge x := by
      rw [hstarEq]
      exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hiStar).2
  have hDelta : Delta ≤ Fintype.card ι - 1 := by omega
  have hstarPartition : (pairFamilyStar edge x).card +
      (pairFamilyOutsideStar edge x).card = Fintype.card ι := by
    simpa only [pairFamilyStar, pairFamilyOutsideStar, Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ι)) fun i ↦ x ∈ edge i)
  have houtsideCard : (pairFamilyOutsideStar edge x).card =
      Fintype.card ι - Delta := by omega
  by_cases hlow : 2 * Delta ≤ Fintype.card ι - 1
  · exact le_trans (twice_card_sub_three_le_lowDegreeBound hcard hlow)
      (orderedDisjointPairs_lowerBound_of_degree_le edge hsize Delta hdegree)
  · have hhigh := twice_outside_mul_star_sub_two_le_orderedDisjointPairs
      edge hsize hinjective x
    rw [houtsideCard] at hhigh
    exact le_trans (twice_card_sub_three_le_highDegreeBound hcard hDelta hlow) hhigh

/-- Acceptance probability of the pair-agreement test, sampled uniformly from
ordered pairs of distinct indices. -/
noncomputable def pairFamilyAcceptance
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) : ℝ :=
  ((pairFamilyOrderedMeetingPairs edge).card : ℝ) /
    (Fintype.card ι * (Fintype.card ι - 1) : ℕ)

/-- Rejection probability of the pair-agreement test, sampled uniformly from
ordered pairs of distinct indices. -/
noncomputable def pairFamilyRejection
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) : ℝ :=
  ((pairFamilyOrderedDisjointPairs edge).card : ℝ) /
    (Fintype.card ι * (Fintype.card ι - 1) : ℕ)

/-- Maximum-degree stability theorem with the exact bound: if an injective family of `m ≥ 7`
two-point edges has rejection probability `δ ≤ 1 / 4`, some vertex lies outside a fraction at most
`δ * (m - 1) / (m - 3 - δ * (m - 1))` of the edges. -/
theorem exists_vertex_outsideFraction_le_rejection_ratio
    {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (hsize : ∀ i, (edge i).card = 2)
    (hinjective : Function.Injective edge) (hcard : 7 ≤ Fintype.card ι)
    (hrejection : pairFamilyRejection edge ≤ 1 / 4) :
    ∃ x, ((pairFamilyOutsideStar edge x).card : ℝ) / Fintype.card ι ≤
      pairFamilyRejection edge * ((Fintype.card ι : ℝ) - 1) /
        ((Fintype.card ι : ℝ) - 3 -
          pairFamilyRejection edge * ((Fintype.card ι : ℝ) - 1)) := by
  classical
  let m := Fintype.card ι
  let d := (pairFamilyOrderedDisjointPairs edge).card
  let total := m * (m - 1)
  let delta := pairFamilyRejection edge
  have hindexNonempty : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let i₀ : ι := Classical.choice hindexNonempty
  have hedgeNonempty : (edge i₀).Nonempty := Finset.card_pos.mp (by rw [hsize]; omega)
  obtain ⟨v, hv⟩ := hedgeNonempty
  have hunivNonempty : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
  obtain ⟨x, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun y ↦ (pairFamilyStar edge y).card) hunivNonempty
  let Delta := (pairFamilyStar edge x).card
  let s := (pairFamilyOutsideStar edge x).card
  have hdegree : ∀ y, (pairFamilyStar edge y).card ≤ Delta := by
    intro y
    exact hmax y (Finset.mem_univ y)
  have hi₀Star : i₀ ∈ pairFamilyStar edge v := by
    rw [pairFamilyStar, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hv⟩
  have hDeltaPos : 1 ≤ Delta := by
    exact le_trans (Finset.one_le_card.mpr ⟨i₀, hi₀Star⟩)
      (hmax v (Finset.mem_univ v))
  have hstarPartition : Delta + s = m := by
    simpa only [Delta, s, m, pairFamilyStar, pairFamilyOutsideStar,
      Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ι)) fun i ↦ x ∈ edge i)
  have hlow := orderedDisjointPairs_lowerBound_of_degree_le
    edge hsize Delta hdegree
  change m * m - m - m * (2 * (Delta - 1)) ≤ d at hlow
  have htotalIdentity : m * m - m = total := by
    dsimp [total]
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hlowTotal : total ≤ d + m * (2 * (Delta - 1)) := by
    rw [← htotalIdentity]
    omega
  have hhigh := twice_outside_mul_star_sub_two_le_orderedDisjointPairs
    edge hsize hinjective x
  change 2 * (s * (Delta - 2)) ≤ d at hhigh
  have hm : 7 ≤ m := hcard
  have hmPosNat : 0 < m := by omega
  have hmOne : 1 ≤ m := by omega
  have htotalPosNat : 0 < total := by
    dsimp [total]
    exact Nat.mul_pos hmPosNat (by omega)
  have hmPos : (0 : ℝ) < m := by exact_mod_cast hmPosNat
  have hmMinusOnePos : (0 : ℝ) < m - 1 := by exact_mod_cast (show 0 < m - 1 by omega)
  have htotalPos : (0 : ℝ) < total := by exact_mod_cast htotalPosNat
  have hdeltaFormula : delta = (d : ℝ) / total := by
    rfl
  have hdeltaMul : delta * (total : ℝ) = d := by
    rw [hdeltaFormula]
    exact div_mul_cancel₀ _ htotalPos.ne'
  have hdeltaNonneg : 0 ≤ delta := by
    rw [hdeltaFormula]
    positivity
  have hdeltaQuarter : delta ≤ (1 : ℝ) / 4 := hrejection
  have htotalReal : (total : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    norm_num [total, Nat.cast_sub hmOne]
  have hlowReal : (total : ℝ) ≤
      (d : ℝ) + (m : ℝ) * (2 * ((Delta : ℝ) - 1)) := by
    exact_mod_cast hlowTotal
  have hlowProduct : (m : ℝ) * ((m : ℝ) - 1) ≤
      (m : ℝ) * (delta * ((m : ℝ) - 1) + 2 * ((Delta : ℝ) - 1)) := by
    nlinarith [hlowReal, hdeltaMul, htotalReal]
  have hlowCancelled :
      (m : ℝ) - 1 ≤ delta * ((m : ℝ) - 1) + 2 * ((Delta : ℝ) - 1) := by
    exact le_of_mul_le_mul_left hlowProduct hmPos
  have hDeltaLower :
      (m : ℝ) + 1 - delta * ((m : ℝ) - 1) ≤ 2 * Delta := by
    nlinarith [hlowCancelled]
  have hdeltaScaled := mul_le_mul_of_nonneg_right hdeltaQuarter hmMinusOnePos.le
  have hmReal : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hDeltaThreeReal : (3 : ℝ) ≤ Delta := by
    nlinarith [hDeltaLower, hdeltaScaled, hmReal]
  have hDeltaThree : 3 ≤ Delta := by exact_mod_cast hDeltaThreeReal
  have hDeltaTwo : 2 ≤ Delta := by omega
  have hhighRealRaw : (((2 * (s * (Delta - 2)) : ℕ) : ℝ)) ≤ d := by
    exact_mod_cast hhigh
  have hhighReal :
      2 * (s : ℝ) * ((Delta : ℝ) - 2) ≤ d := by
    norm_num [Nat.cast_sub hDeltaTwo] at hhighRealRaw
    rw [← mul_assoc] at hhighRealRaw
    exact hhighRealRaw
  have hdenomToDegree :
      (m : ℝ) - 3 - delta * ((m : ℝ) - 1) ≤ 2 * ((Delta : ℝ) - 2) := by
    nlinarith [hDeltaLower]
  have hsNonneg : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hscaledDegree := mul_le_mul_of_nonneg_left hdenomToDegree hsNonneg
  have hcombined :
      (s : ℝ) * ((m : ℝ) - 3 - delta * ((m : ℝ) - 1)) ≤
        delta * (m : ℝ) * ((m : ℝ) - 1) := by
    nlinarith [hscaledDegree, hhighReal, hdeltaMul, htotalReal]
  have hdenomLower :
      ((m : ℝ) - 1) / 3 ≤ (m : ℝ) - 3 - delta * ((m : ℝ) - 1) := by
    nlinarith [hdeltaScaled, hmReal]
  have hdenomPos :
      0 < (m : ℝ) - 3 - delta * ((m : ℝ) - 1) := by
    exact lt_of_lt_of_le (div_pos hmMinusOnePos (by norm_num)) hdenomLower
  refine ⟨x, ?_⟩
  change (s : ℝ) / m ≤
    delta * ((m : ℝ) - 1) /
      ((m : ℝ) - 3 - delta * ((m : ℝ) - 1))
  rw [div_le_div_iff₀ hmPos hdenomPos]
  nlinarith [hcombined]

/-- Maximum-degree stability theorem: if an injective family of
at least seven two-point edges rejects with probability at most `1 / 4`, some
vertex is absent from at most three times the rejection fraction of the
edges. -/
theorem exists_vertex_outsideFraction_le_three_mul_rejection
    {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (hsize : ∀ i, (edge i).card = 2)
    (hinjective : Function.Injective edge) (hcard : 7 ≤ Fintype.card ι)
    (hrejection : pairFamilyRejection edge ≤ 1 / 4) :
    ∃ x, ((pairFamilyOutsideStar edge x).card : ℝ) / Fintype.card ι ≤
      3 * pairFamilyRejection edge := by
  classical
  obtain ⟨x, hx⟩ := exists_vertex_outsideFraction_le_rejection_ratio
    edge hsize hinjective hcard hrejection
  let m := Fintype.card ι
  let delta := pairFamilyRejection edge
  have hm : 7 ≤ m := hcard
  have hmReal : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmMinusOnePos : (0 : ℝ) < (m : ℝ) - 1 := by
    linarith
  have hdeltaNonneg : 0 ≤ delta := by
    unfold delta pairFamilyRejection
    positivity
  have hdeltaScaled : delta * ((m : ℝ) - 1) ≤ (1 / 4 : ℝ) * ((m : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right hrejection hmMinusOnePos.le
  have hdenomLower :
      ((m : ℝ) - 1) / 3 ≤ (m : ℝ) - 3 - delta * ((m : ℝ) - 1) := by
    nlinarith
  have hdenomPos :
      0 < (m : ℝ) - 3 - delta * ((m : ℝ) - 1) := by
    exact lt_of_lt_of_le (div_pos hmMinusOnePos (by norm_num)) hdenomLower
  have hthreeDeltaNonneg : 0 ≤ (3 : ℝ) * delta :=
    mul_nonneg (by norm_num) hdeltaNonneg
  have hscaledDenom :=
    mul_le_mul_of_nonneg_left hdenomLower hthreeDeltaNonneg
  have hratio :
      delta * ((m : ℝ) - 1) /
          ((m : ℝ) - 3 - delta * ((m : ℝ) - 1)) ≤
        3 * delta := by
    apply (div_le_iff₀ hdenomPos).2
    nlinarith [hscaledDenom]
  refine ⟨x, le_trans hx ?_⟩
  exact hratio

/-- The sharp ordered disjoint-pair count gives the exact non-star acceptance
bound after normalization by `m * (m - 1)`. -/
theorem pairFamilyAcceptance_le_of_no_common_vertex
    {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (hsize : ∀ i, (edge i).card = 2)
    (hinjective : Function.Injective edge) (hcard : 7 ≤ Fintype.card ι)
    (hnoCommon : ¬∃ x, ∀ i, x ∈ edge i) :
    pairFamilyAcceptance edge ≤
      1 - ((2 * (Fintype.card ι - 3) : ℕ) : ℝ) /
        (Fintype.card ι * (Fintype.card ι - 1) : ℕ) := by
  let m := Fintype.card ι
  let total := m * (m - 1)
  let rejected := 2 * (m - 3)
  have hreject : rejected ≤ (pairFamilyOrderedDisjointPairs edge).card :=
    twice_card_sub_three_le_orderedDisjointPairs_of_no_common_vertex
      edge hsize hinjective hcard hnoCommon
  have hpartition := card_orderedMeeting_add_card_orderedDisjoint edge
  have htotalEq : m * m - m = total := by
    calc
      m * m - m = m * m - m * 1 := by simp
      _ = m * (m - 1) := (Nat.mul_sub_left_distrib m m 1).symm
  change (pairFamilyOrderedMeetingPairs edge).card +
      (pairFamilyOrderedDisjointPairs edge).card = m * m - m at hpartition
  have hmeeting : (pairFamilyOrderedMeetingPairs edge).card ≤ total - rejected := by
    rw [htotalEq] at hpartition
    omega
  have hrejectTotal : rejected ≤ total := by
    rw [← htotalEq]
    omega
  have hmeetingReal : ((pairFamilyOrderedMeetingPairs edge).card : ℝ) ≤
      (total : ℝ) - rejected := by
    exact_mod_cast hmeeting
  have htotalPosNat : 0 < total := by
    have hm : 7 ≤ m := hcard
    dsimp [total]
    exact Nat.mul_pos (by omega) (by omega)
  have htotalPos : (0 : ℝ) < total := by exact_mod_cast htotalPosNat
  unfold pairFamilyAcceptance
  change ((pairFamilyOrderedMeetingPairs edge).card : ℝ) / total ≤
    1 - (rejected : ℝ) / total
  calc
    ((pairFamilyOrderedMeetingPairs edge).card : ℝ) / total ≤
        ((total : ℝ) - rejected) / total := by
      exact div_le_div_of_nonneg_right hmeetingReal htotalPos.le
    _ = 1 - (rejected : ℝ) / total := by
      rw [sub_div, div_self htotalPos.ne']

/-- A pairwise-intersecting injective family of at least four graph edges is a
star.  The cardinality hypothesis is sharp: the three edges of a triangle are
pairwise intersecting and have no common vertex. -/
theorem exists_common_mem_of_pairwise_intersecting_pairs
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (hsize : ∀ i, (edge i).card = 2)
    (hinjective : Function.Injective edge) (hcard : 4 ≤ Fintype.card ι)
    (hintersect : ∀ i j, i ≠ j → ∃ x, x ∈ edge i ∧ x ∈ edge j) :
    ∃ x, ∀ i, x ∈ edge i := by
  classical
  have hnonempty : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let i₀ : ι := Classical.choice hnonempty
  obtain ⟨x, y, hxy, hi₀⟩ := Finset.card_eq_two.mp (hsize i₀)
  by_cases hx : ∀ i, x ∈ edge i
  · exact ⟨x, hx⟩
  push Not at hx
  obtain ⟨j, hxj⟩ := hx
  have hji₀ : j ≠ i₀ := by
    intro hji₀
    subst j
    simp [hi₀] at hxj
  have hyj : y ∈ edge j := by
    obtain ⟨z, hzj, hzi₀⟩ := hintersect j i₀ hji₀
    simp only [hi₀, Finset.mem_insert, Finset.mem_singleton] at hzi₀
    rcases hzi₀ with rfl | rfl
    · exact False.elim (hxj hzj)
    · exact hzj
  by_cases hy : ∀ i, y ∈ edge i
  · exact ⟨y, hy⟩
  push Not at hy
  obtain ⟨k, hyk⟩ := hy
  have hki₀ : k ≠ i₀ := by
    intro hki₀
    subst k
    simp [hi₀] at hyk
  have hxk : x ∈ edge k := by
    obtain ⟨z, hzk, hzi₀⟩ := hintersect k i₀ hki₀
    simp only [hi₀, Finset.mem_insert, Finset.mem_singleton] at hzi₀
    rcases hzi₀ with rfl | rfl
    · exact hzk
    · exact False.elim (hyk hzk)
  obtain ⟨z, hzy, hj⟩ := exists_eq_pair_of_card_eq_two_of_mem (hsize j) hyj
  obtain ⟨w, hwx, hk⟩ := exists_eq_pair_of_card_eq_two_of_mem (hsize k) hxk
  have hjk : j ≠ k := by
    intro hjk
    subst k
    exact hyk hyj
  obtain ⟨a, haj, hak⟩ := hintersect j k hjk
  have hzx : z ≠ x := by
    intro hzx
    subst z
    exact hxj (by simp [hj])
  have hwy : w ≠ y := by
    intro hwy
    subst w
    exact hyk (by simp [hk])
  have hwz : w = z := by
    simp only [hj, hk, Finset.mem_insert, Finset.mem_singleton] at haj hak
    grind
  subst w
  have hcover : ∀ l, l = i₀ ∨ l = j ∨ l = k := by
    intro l
    by_contra hl
    simp only [not_or] at hl
    obtain ⟨a, b, hab, hlpair⟩ := Finset.card_eq_two.mp (hsize l)
    obtain ⟨u, hul, hui₀⟩ := hintersect l i₀ hl.1
    obtain ⟨v, hvl, hvj⟩ := hintersect l j hl.2.1
    obtain ⟨t, htl, htk⟩ := hintersect l k hl.2.2
    simp only [hlpair, hi₀, hj, hk, Finset.mem_insert,
      Finset.mem_singleton] at hul hui₀ hvl hvj htl htk
    have hedge : edge l = edge i₀ ∨ edge l = edge j ∨ edge l = edge k := by
      simp only [hlpair, hi₀, hj, hk]
      grind
    rcases hedge with hedge | hedge | hedge
    · exact hl.1 (hinjective hedge)
    · exact hl.2.1 (hinjective hedge)
    · exact hl.2.2 (hinjective hedge)
  have hunivSubset : (Finset.univ : Finset ι) ⊆ {i₀, j, k} := by
    intro l _
    rcases hcover l with rfl | rfl | rfl <;> simp
  have hcardUpper : Fintype.card ι ≤ 3 := by
    calc
      Fintype.card ι = (Finset.univ : Finset ι).card := by rw [Finset.card_univ]
      _ ≤ ({i₀, j, k} : Finset ι).card := Finset.card_le_card hunivSubset
      _ ≤ 3 := Finset.card_le_three
  omega

/-- The selected coset in direction `h`, represented by either of its two
basepoints. -/
def selectedAffinePair {r : ℕ} (base : NonzeroVector r → (Fin r → F2))
    (h : NonzeroVector r) : Finset (Fin r → F2) :=
  {base h, base h + h.1}

/-- The sharpness construction: use the star at zero in every direction except
`h₀`, where the selected pair is translated by `a`. -/
def oneEdgeCorruptionBase {r : ℕ} (h₀ : NonzeroVector r) (a : Fin r → F2) :
    NonzeroVector r → (Fin r → F2) :=
  fun h ↦ if h = h₀ then a else 0

/-- Exact disjointness classification for the one-edge corruption.  Two
uncorrupted edges meet at zero, so every disjoint pair uses the corrupted
direction.  Such a pair is disjoint precisely when its other direction is
neither endpoint of the translated edge. -/
theorem disjoint_selectedAffinePair_oneEdgeCorruption_iff
    {r : ℕ} (h₀ : NonzeroVector r) (a : Fin r → F2)
    (haZero : a ≠ 0) (haDirection : a ≠ h₀.1) (h k : NonzeroVector r) :
    Disjoint
        (selectedAffinePair (oneEdgeCorruptionBase h₀ a) h)
        (selectedAffinePair (oneEdgeCorruptionBase h₀ a) k) ↔
      (h = h₀ ∧ k ≠ h₀ ∧ a ≠ k.1 ∧ a + h₀.1 ≠ k.1) ∨
        (k = h₀ ∧ h ≠ h₀ ∧ a ≠ h.1 ∧ a + h₀.1 ≠ h.1) := by
  have haAddZero : a + h₀.1 ≠ 0 := by
    intro ha
    apply haDirection
    funext i
    exact (f2_add_eq_zero_iff_eq (a i) (h₀.1 i)).mp (congrFun ha i)
  by_cases hh : h = h₀ <;> by_cases hk : k = h₀
  · subst h
    subst k
    simp [selectedAffinePair, oneEdgeCorruptionBase]
  · subst h
    simp [selectedAffinePair, oneEdgeCorruptionBase, hk, Finset.disjoint_left,
      haZero, haAddZero, ne_comm]
  · subst k
    simp [selectedAffinePair, oneEdgeCorruptionBase, hh, Finset.disjoint_left,
      haZero, haAddZero, ne_comm]
  · simp [selectedAffinePair, oneEdgeCorruptionBase, hh, hk, Finset.disjoint_left]

/-- The one-edge corruption has exactly `2 * (m - 3)` ordered disjoint pairs.
The three deleted directions are the corrupted direction and the two endpoints
of its translated edge. -/
theorem card_orderedDisjointPairs_oneEdgeCorruption
    {r : ℕ} (h₀ : NonzeroVector r) (a : Fin r → F2)
    (haZero : a ≠ 0) (haDirection : a ≠ h₀.1) :
    (pairFamilyOrderedDisjointPairs
        (selectedAffinePair (oneEdgeCorruptionBase h₀ a))).card =
      2 * (Fintype.card (NonzeroVector r) - 3) := by
  classical
  have haAddZero : a + h₀.1 ≠ 0 := by
    intro ha
    apply haDirection
    funext i
    exact (f2_add_eq_zero_iff_eq (a i) (h₀.1 i)).mp (congrFun ha i)
  let aDirection : NonzeroVector r := ⟨a, haZero⟩
  let shiftedDirection : NonzeroVector r := ⟨a + h₀.1, haAddZero⟩
  have haNeH₀ : aDirection ≠ h₀ := by
    intro heq
    exact haDirection (congrArg Subtype.val heq)
  have hshiftedNeH₀ : shiftedDirection ≠ h₀ := by
    intro heq
    apply haZero
    apply add_right_cancel (b := h₀.1)
    simpa [shiftedDirection] using congrArg Subtype.val heq
  have haNeShifted : aDirection ≠ shiftedDirection := by
    intro heq
    apply h₀.2
    apply add_left_cancel (a := a)
    simpa [aDirection, shiftedDirection] using (congrArg Subtype.val heq).symm
  let remaining :=
    (((Finset.univ : Finset (NonzeroVector r)).erase h₀).erase aDirection).erase
      shiftedDirection
  let forward := ({h₀} : Finset (NonzeroVector r)).product remaining
  let backward := remaining.product ({h₀} : Finset (NonzeroVector r))
  have hneA (d : NonzeroVector r) : d ≠ aDirection ↔ a ≠ d.1 := by
    constructor
    · intro hd ha
      apply hd
      apply Subtype.ext
      exact ha.symm
    · intro ha hd
      exact ha (congrArg Subtype.val hd).symm
  have hneShifted (d : NonzeroVector r) :
      d ≠ shiftedDirection ↔ a + h₀.1 ≠ d.1 := by
    constructor
    · intro hd ha
      apply hd
      apply Subtype.ext
      exact ha.symm
    · intro ha hd
      exact ha (congrArg Subtype.val hd).symm
  have hremainingIff (d : NonzeroVector r) :
      d ∈ remaining ↔ d ≠ h₀ ∧ a ≠ d.1 ∧ a + h₀.1 ≠ d.1 := by
    simp [remaining, hneA, hneShifted, and_assoc, and_left_comm, and_comm]
  have hset : pairFamilyOrderedDisjointPairs
      (selectedAffinePair (oneEdgeCorruptionBase h₀ a)) = forward ∪ backward := by
    ext pair
    constructor
    · intro hpair
      have hdata := Finset.mem_filter.mp hpair
      have hdisjoint := (disjoint_selectedAffinePair_oneEdgeCorruption_iff
        h₀ a haZero haDirection pair.1 pair.2).mp hdata.2.2
      rw [Finset.mem_union]
      rcases hdisjoint with hforward | hbackward
      · left
        apply Finset.mem_product.mpr
        exact ⟨Finset.mem_singleton.mpr hforward.1,
          (hremainingIff pair.2).mpr hforward.2⟩
      · right
        apply Finset.mem_product.mpr
        exact ⟨(hremainingIff pair.1).mpr hbackward.2,
          Finset.mem_singleton.mpr hbackward.1⟩
    · intro hpair
      rw [Finset.mem_union] at hpair
      rw [pairFamilyOrderedDisjointPairs, Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      rcases hpair with hforward | hbackward
      · have hf := Finset.mem_product.mp hforward
        have hfirst := Finset.mem_singleton.mp hf.1
        have hremaining := (hremainingIff pair.2).mp hf.2
        refine ⟨hfirst ▸ hremaining.1.symm, ?_⟩
        apply (disjoint_selectedAffinePair_oneEdgeCorruption_iff
          h₀ a haZero haDirection pair.1 pair.2).mpr
        exact Or.inl ⟨hfirst, hremaining⟩
      · have hb := Finset.mem_product.mp hbackward
        have hremaining := (hremainingIff pair.1).mp hb.1
        have hsecond := Finset.mem_singleton.mp hb.2
        refine ⟨hsecond ▸ hremaining.1, ?_⟩
        apply (disjoint_selectedAffinePair_oneEdgeCorruption_iff
          h₀ a haZero haDirection pair.1 pair.2).mpr
        exact Or.inr ⟨hsecond, hremaining⟩
  have haMem : aDirection ∈
      (Finset.univ : Finset (NonzeroVector r)).erase h₀ := by
    simp [haNeH₀]
  have hshiftedMem : shiftedDirection ∈
      ((Finset.univ : Finset (NonzeroVector r)).erase h₀).erase aDirection := by
    simp [hshiftedNeH₀, haNeShifted.symm]
  have hremainingCard : remaining.card = Fintype.card (NonzeroVector r) - 3 := by
    dsimp [remaining]
    rw [Finset.card_erase_of_mem hshiftedMem, Finset.card_erase_of_mem haMem,
      Finset.card_erase_of_mem (Finset.mem_univ h₀), Finset.card_univ]
    omega
  have hh₀NotRemaining : h₀ ∉ remaining := by
    simp [remaining]
  have hdisjoint : Disjoint forward backward := by
    rw [Finset.disjoint_left]
    intro pair hforward hbackward
    have hf := Finset.mem_product.mp hforward
    have hb := Finset.mem_product.mp hbackward
    have hfirst : pair.1 = h₀ := Finset.mem_singleton.mp hf.1
    exact hh₀NotRemaining (hfirst ▸ hb.1)
  rw [hset, Finset.card_union_of_disjoint hdisjoint]
  dsimp [forward, backward]
  rw [Finset.card_product, Finset.card_product, Finset.card_singleton,
    hremainingCard]
  omega

/-- The one-edge corruption attains the sharp acceptance bound exactly. -/
theorem pairFamilyAcceptance_oneEdgeCorruption
    {r : ℕ} (h₀ : NonzeroVector r) (a : Fin r → F2)
    (haZero : a ≠ 0) (haDirection : a ≠ h₀.1) :
    pairFamilyAcceptance
        (selectedAffinePair (oneEdgeCorruptionBase h₀ a)) =
      1 - ((2 * (Fintype.card (NonzeroVector r) - 3) : ℕ) : ℝ) /
        (Fintype.card (NonzeroVector r) *
          (Fintype.card (NonzeroVector r) - 1) : ℕ) := by
  let edge := selectedAffinePair (oneEdgeCorruptionBase h₀ a)
  let m := Fintype.card (NonzeroVector r)
  let total := m * (m - 1)
  let rejected := 2 * (m - 3)
  have hreject : (pairFamilyOrderedDisjointPairs edge).card = rejected := by
    exact card_orderedDisjointPairs_oneEdgeCorruption h₀ a haZero haDirection
  have hpartition := card_orderedMeeting_add_card_orderedDisjoint edge
  have hpartitionTotal :
      (pairFamilyOrderedMeetingPairs edge).card + rejected = total := by
    change (pairFamilyOrderedMeetingPairs edge).card +
      (pairFamilyOrderedDisjointPairs edge).card = m * m - m at hpartition
    rw [hreject] at hpartition
    calc
      (pairFamilyOrderedMeetingPairs edge).card + rejected = m * m - m := hpartition
      _ = total := by
        dsimp [total]
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hmeeting : (pairFamilyOrderedMeetingPairs edge).card = total - rejected := by
    omega
  let aDirection : NonzeroVector r := ⟨a, haZero⟩
  have haNeH₀ : aDirection ≠ h₀ := by
    intro heq
    exact haDirection (congrArg Subtype.val heq)
  have hm : 2 ≤ m := by
    calc
      2 = ({h₀, aDirection} : Finset (NonzeroVector r)).card := by
        rw [Finset.card_pair haNeH₀.symm]
      _ ≤ (Finset.univ : Finset (NonzeroVector r)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = m := by rw [Finset.card_univ]
  have htotalPosNat : 0 < total := by
    dsimp [total]
    exact Nat.mul_pos (by omega) (by omega)
  have hrejectLe : rejected ≤ total := by
    omega
  have hmeetingReal : ((pairFamilyOrderedMeetingPairs edge).card : ℝ) =
      (total : ℝ) - rejected := by
    rw [hmeeting]
    exact Nat.cast_sub hrejectLe
  have htotalPos : (0 : ℝ) < total := by
    exact_mod_cast htotalPosNat
  unfold pairFamilyAcceptance
  change ((pairFamilyOrderedMeetingPairs edge).card : ℝ) / total =
    1 - (rejected : ℝ) / total
  rw [hmeetingReal, sub_div, div_self htotalPos.ne']

/-- For every `r ≥ 3`, the sharp acceptance value is attained by translating
the first-coordinate edge by the second coordinate vector. -/
theorem exists_oneEdgeCorruption_acceptance_eq_sharpBound
    {r : ℕ} (hr : 3 ≤ r) :
    ∃ (h₀ : NonzeroVector r) (a : Fin r → F2),
      pairFamilyAcceptance
          (selectedAffinePair (oneEdgeCorruptionBase h₀ a)) =
        1 - ((2 * (Fintype.card (NonzeroVector r) - 3) : ℕ) : ℝ) /
          (Fintype.card (NonzeroVector r) *
            (Fintype.card (NonzeroVector r) - 1) : ℕ) := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hi : i₁ ≠ i₀ := by
    intro heq
    have hval := congrArg Fin.val heq
    simp [i₀, i₁] at hval
  let e₀ : Fin r → F2 := Pi.single i₀ 1
  let e₁ : Fin r → F2 := Pi.single i₁ 1
  have he₀Zero : e₀ ≠ 0 := by
    intro heq
    have hcoord := congrFun heq i₀
    simp [e₀] at hcoord
  have he₁Zero : e₁ ≠ 0 := by
    intro heq
    have hcoord := congrFun heq i₁
    simp [e₁] at hcoord
  let h₀ : NonzeroVector r := ⟨e₀, he₀Zero⟩
  have he₁Direction : e₁ ≠ h₀.1 := by
    intro heq
    have hcoord := congrFun heq i₀
    simp [e₁, h₀, e₀, hi] at hcoord
  refine ⟨h₀, e₁, ?_⟩
  exact pairFamilyAcceptance_oneEdgeCorruption h₀ e₁ he₁Zero he₁Direction

/-- A selected affine pair really has two distinct points. -/
theorem card_selectedAffinePair {r : ℕ}
    (base : NonzeroVector r → (Fin r → F2)) (h : NonzeroVector r) :
    (selectedAffinePair base h).card = 2 := by
  apply Finset.card_pair
  intro heq
  apply h.2
  apply add_left_cancel (a := base h)
  simpa using heq

/-- In characteristic two, summing the two points of an affine pair recovers
its nonzero direction.  This proves that pairs carrying distinct directions
are distinct without choosing an ordering of their endpoints. -/
theorem sum_selectedAffinePair_eq_direction {r : ℕ}
    (base : NonzeroVector r → (Fin r → F2)) (h : NonzeroVector r) :
    ∑ x ∈ selectedAffinePair base h, x = h.1 := by
  have hne : base h ≠ base h + h.1 := by
    intro heq
    apply h.2
    apply add_left_cancel (a := base h)
    simpa using heq
  rw [selectedAffinePair, Finset.sum_pair hne]
  apply funext
  intro i
  simp only [Pi.add_apply]
  rw [← add_assoc, f2_add_self, zero_add]

/-- The affine-pair family is injectively indexed by its nonzero directions. -/
theorem selectedAffinePair_injective {r : ℕ}
    (base : NonzeroVector r → (Fin r → F2)) :
    Function.Injective (selectedAffinePair base) := by
  intro h k hpair
  apply Subtype.ext
  rw [← sum_selectedAffinePair_eq_direction base h,
    ← sum_selectedAffinePair_eq_direction base k, hpair]

/-- There are exactly `2^r - 1` nonzero binary directions. -/
theorem card_nonzeroVector (r : ℕ) :
    Fintype.card (NonzeroVector r) = 2 ^ r - 1 := by
  change Fintype.card {v : Fin r → F2 // ¬v = 0} = 2 ^ r - 1
  rw [Fintype.card_subtype_compl (fun v : Fin r → F2 ↦ v = 0)]
  rw [Fintype.card_subtype_eq]
  have hcard : Fintype.card (Fin r → F2) = 2 ^ r := by
    rw [Module.card_eq_pow_finrank (K := F2) (V := Fin r → F2)]
    rw [Module.finrank_fintype_fun_eq_card]
    norm_num
  rw [hcard]

/-- Exact perfect-agreement theorem.  In dimension at least three, one
selected affine pair in every nonzero direction cannot form the triangle
obstruction.  Thus pairwise agreement decodes to a single common point, and
every selected pair is the corresponding point-strategy pair. -/
theorem selectedAffinePair_eq_pointStrategy_of_pairwise_intersecting
    {r : ℕ} (hr : 3 ≤ r) (base : NonzeroVector r → (Fin r → F2))
    (hintersect : ∀ h k, h ≠ k →
      ∃ x, x ∈ selectedAffinePair base h ∧ x ∈ selectedAffinePair base k) :
    ∃ x, ∀ h, selectedAffinePair base h = {x, x + h.1} := by
  have hcard : 4 ≤ Fintype.card (NonzeroVector r) := by
    rw [card_nonzeroVector]
    have hpow : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    norm_num at hpow ⊢
    omega
  obtain ⟨x, hx⟩ := exists_common_mem_of_pairwise_intersecting_pairs
    (selectedAffinePair base) (card_selectedAffinePair base)
    (selectedAffinePair_injective base) hcard hintersect
  refine ⟨x, fun h ↦ ?_⟩
  have hxPair := hx h
  simp only [selectedAffinePair, Finset.mem_insert,
    Finset.mem_singleton] at hxPair
  rcases hxPair with hxBase | hxTranslate
  · subst x
    rfl
  · have hreturn : base h + h.1 + h.1 = base h := by
      apply funext
      intro i
      simp only [Pi.add_apply]
      rw [add_assoc, f2_add_self, add_zero]
    rw [hxTranslate, hreturn]
    exact Finset.pair_comm _ _

/-- Exact non-point acceptance theorem: for `r ≥ 3`, an affine
pair strategy with no common point has acceptance at most
`1 - 2 * (m - 3) / (m * (m - 1))`, where `m = 2^r - 1`. -/
theorem selectedAffinePair_acceptance_le_of_no_common_point
    {r : ℕ} (hr : 3 ≤ r) (base : NonzeroVector r → (Fin r → F2))
    (hnoCommon : ¬∃ x, ∀ h, x ∈ selectedAffinePair base h) :
    pairFamilyAcceptance (selectedAffinePair base) ≤
      1 - ((2 * (Fintype.card (NonzeroVector r) - 3) : ℕ) : ℝ) /
        (Fintype.card (NonzeroVector r) *
          (Fintype.card (NonzeroVector r) - 1) : ℕ) := by
  have hcard : 7 ≤ Fintype.card (NonzeroVector r) := by
    rw [card_nonzeroVector]
    have hpow : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    norm_num at hpow ⊢
    omega
  exact pairFamilyAcceptance_le_of_no_common_vertex
    (selectedAffinePair base) (card_selectedAffinePair base)
    (selectedAffinePair_injective base) hcard hnoCommon

/-- Affine-pair stability theorem: if the pair-agreement test in
dimension `r ≥ 3` rejects with probability at most `1 / 4`, some point is
absent from at most three times the rejection fraction of the selected affine
pairs. -/
theorem exists_point_selectedAffinePair_outsideFraction_le_three_mul_rejection
    {r : ℕ} (hr : 3 ≤ r) (base : NonzeroVector r → (Fin r → F2))
    (hrejection : pairFamilyRejection (selectedAffinePair base) ≤ 1 / 4) :
    ∃ x, (((Finset.univ : Finset (NonzeroVector r)).filter
          fun h ↦ x ∉ selectedAffinePair base h).card : ℝ) /
        Fintype.card (NonzeroVector r) ≤
      3 * pairFamilyRejection (selectedAffinePair base) := by
  have hcard : 7 ≤ Fintype.card (NonzeroVector r) := by
    rw [card_nonzeroVector]
    have hpow : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    norm_num at hpow ⊢
    omega
  obtain ⟨x, hx⟩ := exists_vertex_outsideFraction_le_three_mul_rejection
    (selectedAffinePair base) (card_selectedAffinePair base)
    (selectedAffinePair_injective base) hcard hrejection
  refine ⟨x, ?_⟩
  rw [pairFamilyOutsideStar] at hx
  exact hx

end
end Grassmann.BilinearForms
