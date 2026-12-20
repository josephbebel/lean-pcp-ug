import Games.FeigeKilian.RandomGraph
import Games.FeigeKilian.CleverOrientation
import Games.FeigeKilian.RandomRegular.UnionBound

/-!
# Feige--Kilian: the complete graph as an explicit dense-degree family

Section 5.1 of Feige--Kilian permits the degree to grow with the number of vertices.  The complete
graph on `Fin n` is an explicit instance of that regime: it is the only `(n - 1)`-regular simple
graph on `Fin n`, and a vertex set `Q` spans exactly `choose |Q| 2` edges.  This file proves the
resulting small-set expansion bound and the `Y`-softness of the orientation game on the complete
graph, without any estimate on random regular graphs.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- In the complete graph, a set `Q` spans `choose |Q| 2` edges. -/
theorem completeGraph_internalEdgeCount
    {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableRel (⊤ : SimpleGraph V).Adj]
    (Q : Finset V) :
    internalEdgeCount (⊤ : SimpleGraph V) Q = Q.card.choose 2 := by
  let K : SimpleGraph Q := SimpleGraph.comap (fun v : Q => v.1) (⊤ : SimpleGraph V)
  have hK : K.edgeFinset = (⊤ : SimpleGraph Q).edgeFinset := by
    ext e
    induction e using Sym2.ind with | mk v w =>
      simp [K, SimpleGraph.comap_adj]
  change K.edgeFinset.card = Q.card.choose 2
  rw [hK, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  simp

/-- The only `(n - 1)`-regular simple graph on `Fin n` is the complete graph. -/
theorem regularGraph_degree_card_sub_one_eq_completeGraph
    {n : ℕ} (G : SimpleGraph (Fin n))
    (hreg : G.IsRegularOfDegree (n - 1)) :
    G = ⊤ := by
  classical
  apply SimpleGraph.ext
  funext v w
  simp only [SimpleGraph.top_adj]
  apply propext
  constructor
  · intro hadj hne
    subst w
    exact G.irrefl hadj
  · intro hne
    have hsub : G.neighborFinset v ⊆ (Finset.univ.erase v) := by
      intro u hu
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      intro huv
      subst u
      exact G.notMem_neighborFinset_self v hu
    have hcardN : (G.neighborFinset v).card = n - 1 := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg.degree_eq v
    have hcardU : (Finset.univ.erase v : Finset (Fin n)).card = n - 1 := by
      simp
    have hneigh : G.neighborFinset v = Finset.univ.erase v :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    apply (G.mem_neighborFinset v w).mp
    rw [hneigh]
    exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩

theorem simpleRegularGraphFinset_completeGraph_eq_singleton
    {n : ℕ} :
    simpleRegularGraphFinset n (n - 1) =
      ({(⊤ : SimpleGraph (Fin n))} : Finset (SimpleGraph (Fin n))) := by
  classical
  ext G
  constructor
  · intro hG
    rcases Finset.mem_image.mp hG with ⟨H, _, rfl⟩
    have htop := regularGraph_degree_card_sub_one_eq_completeGraph H.1 H.2
    simp [htop]
  · intro hG
    have htop : G = (⊤ : SimpleGraph (Fin n)) := by simpa using hG
    subst G
    let : DecidableRel (⊤ : SimpleGraph (Fin n)).Adj :=
      fun a b => Classical.propDecidable _
    let H : simpleRegularGraphCarrier n (n - 1) :=
      ⟨⊤, by
        intro v
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
        simp only [SimpleGraph.top_adj]
        have hfilter :
            (Finset.univ : Finset (Fin n)).filter (fun x => v ≠ x) =
              Finset.univ.erase v := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · intro h h'
            exact h h'.symm
          · intro h h'
            exact h h'.symm
        rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
        simp [Fintype.card_fin]⟩
    exact Finset.mem_image.mpr ⟨H, Finset.mem_univ _, rfl⟩

/-- Small-set expansion of the complete graph: if `4 (m - 1) ≤ k`, every set of at most `m`
vertices satisfies `edgeExpansionAtLeast` with degree `n - 1` and slack `k`. -/
theorem completeGraph_expansion_of_small_set
    {n k m : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (hk : 4 * (m - 1) ≤ k) :
    ∀ Q : Finset (Fin n), Q.card ≤ m →
      edgeExpansionAtLeast (⊤ : SimpleGraph (Fin n)) (n - 1) k Q := by
  intro Q hQ
  have hreg : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
    intro v
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    simp only [SimpleGraph.top_adj]
    have hfilter :
        (Finset.univ : Finset (Fin n)).filter (fun x => v ≠ x) =
          Finset.univ.erase v := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro h h'
        exact h h'.symm
      · intro h h'
        exact h h'.symm
    rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    simp [Fintype.card_fin]
  rw [edgeExpansionAtLeast_iff_internalEdgeCount_le (⊤ : SimpleGraph (Fin n))
    (n - 1) k Q hreg]
  rw [completeGraph_internalEdgeCount]
  have hq : 4 * (Q.card - 1) ≤ k := by
    apply le_trans (Nat.mul_le_mul_left 4 ?_) hk
    exact Nat.sub_le_sub_right hQ 1
  rw [Nat.choose_two_right]
  have hqmul : 4 * Q.card * (Q.card - 1) ≤ k * Q.card := by
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul_right Q.card hq
  calc
    8 * (Q.card * (Q.card - 1) / 2) ≤ 4 * (Q.card * (Q.card - 1)) := by omega
    _ = 4 * Q.card * (Q.card - 1) := by ring
    _ ≤ k * Q.card := hqmul

theorem completeGraph_badFilter_card_eq_zero
    {n k m : ℕ} (hk : 4 * (m - 1) ≤ k) :
    ((simpleRegularGraphFinset n (n - 1)).filter (fun H =>
      ∃ Q : Finset (Fin n), Q.card ≤ m ∧
        ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro H hH hbad
  have htop : H = (⊤ : SimpleGraph (Fin n)) := by
    have hfamily := simpleRegularGraphFinset_completeGraph_eq_singleton (n := n)
    rw [hfamily] at hH
    simpa using hH
  subst H
  rcases hbad with ⟨Q, hQ, hnot⟩
  let : DecidableRel (⊤ : SimpleGraph (Fin n)).Adj :=
    fun a b => Classical.propDecidable _
  have hreg : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
    intro v
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    simp only [SimpleGraph.top_adj]
    have hfilter :
        (Finset.univ : Finset (Fin n)).filter (fun x => v ≠ x) =
          Finset.univ.erase v := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro h h'
        exact h h'.symm
      · intro h h'
        exact h h'.symm
    rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    simp [Fintype.card_fin]
  have hexpand := completeGraph_expansion_of_small_set hk Q hQ
  have hineq := (edgeExpansionAtLeast_iff_internalEdgeCount_le
    (⊤ : SimpleGraph (Fin n)) (n - 1) k Q hreg).mp hexpand
  simpa [internalEdgeCount] using hnot hineq

theorem completeGraph_badFilter_card_lt
    {n k m : ℕ} (hk : 4 * (m - 1) ≤ k) :
    ((simpleRegularGraphFinset n (n - 1)).filter (fun H =>
      ∃ Q : Finset (Fin n), Q.card ≤ m ∧
        ¬ (8 * internalEdgeCount H Q ≤ k * Q.card))).card <
      (simpleRegularGraphFinset n (n - 1)).card := by
  have hfamily := simpleRegularGraphFinset_completeGraph_eq_singleton (n := n)
  rw [completeGraph_badFilter_card_eq_zero hk, hfamily]
  simp

/-- There is an `(n - 1)`-regular graph on `Fin n` (the complete graph) in which every set of at
most `m` vertices expands, provided `4 (m - 1) ≤ k`. -/
theorem exists_completeGraph_expanding_regular
    {n k m : ℕ} (hk : 4 * (m - 1) ≤ k) :
    ∃ H : SimpleGraph (Fin n),
      H.IsRegularOfDegree (n - 1) ∧
        ∀ Q : Finset (Fin n), Q.card ≤ m →
          edgeExpansionAtLeast H (n - 1) k Q := by
  apply exists_expanding_regular_graph_of_bad_count_lt
    (simpleRegularGraphFinset n (n - 1)) (n - 1) k m
  · exact simpleRegularGraphFinset_isRegular (n := n) (d := n - 1)
  · exact completeGraph_badFilter_card_lt hk

theorem exists_completeGraph_orientation_game_y_soft_of_small_set
    {n k m t : ℕ} [Nontrivial (Fin n)]
    (hk : 0 < k) (hsize : 7 * t < 2 * m)
    (hexpand : 4 * (m - 1) ≤ k) :
    ∃ H : SimpleGraph (Fin n),
      H.IsRegularOfDegree (n - 1) ∧
        (∀ Q : Finset (Fin n), Q.card ≤ m →
          edgeExpansionAtLeast H (n - 1) k Q) ∧
        YSoftExtension (orientationGameSupport H) (orientationPairAccept H k) t := by
  let : DecidableRel (⊤ : SimpleGraph (Fin n)).Adj :=
    fun a b => Classical.propDecidable _
  rcases exists_completeGraph_expanding_regular (n := n) (k := k) (m := m) hexpand with
    ⟨H, hreg, hexpandH⟩
  have htop : H = (⊤ : SimpleGraph (Fin n)) :=
    regularGraph_degree_card_sub_one_eq_completeGraph H hreg
  subst H
  have hysoft := feigeKilian_orientation_game_y_soft_of_expansion_range
    (⊤ : SimpleGraph (Fin n)) (n - 1) k m t hreg hk hsize hexpandH
  exact ⟨⊤, hreg, hexpandH, hysoft⟩

/-- The `Y`-softness of the orientation game on the complete graph, from its explicit small-set
expansion bound: if `0 < k`, `7t < 2m` and `4 (m - 1) ≤ k`, the game satisfies
`YSoftExtension` with parameter `t`. -/
theorem completeGraph_orientation_game_y_soft_of_small_set
    {n k m t : ℕ} [Nontrivial (Fin n)]
    (hk : 0 < k) (hsize : 7 * t < 2 * m)
    (hexpand : 4 * (m - 1) ≤ k) :
    YSoftExtension (orientationGameSupport (⊤ : SimpleGraph (Fin n)))
      (orientationPairAccept (⊤ : SimpleGraph (Fin n)) k) t := by
  have hreg : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
    simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin n))
  exact feigeKilian_orientation_game_y_soft_of_expansion_range
    (⊤ : SimpleGraph (Fin n)) (n - 1) k m t hreg hk hsize
    (completeGraph_expansion_of_small_set hexpand)

end
end
end Games.FeigeKilian
