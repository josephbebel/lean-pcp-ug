import Games.FeigeKilian.McKayWormald.P1.PairwiseCellAggregate

/-!
# McKay--Wormald: the non-shared `P₁` cell bound

The pairwise intersections of the four `P₁` source events split into a shared part and four
non-shared cell terms. This file bounds the non-shared terms: each cell configuration contains an
oriented `D`-edge and two `S`-paths of length two, which gives at most `2 |E(D)| d⁴` per term.
Summed over a class, the pairwise-intersection aggregate is at most the shared aggregate plus
`|class| · 16 δ d⁴`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The `S`-paths `v - x - y` of length two starting at `v`, recorded as the pairs `(x, y)`. -/
def mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier
    {n : ℕ} (S : SimpleGraph (Fin n)) (v : Fin n) :=
  {xy : Fin n × Fin n // S.Adj v xy.1 ∧ S.Adj xy.1 xy.2}

noncomputable instance
    mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrierFintype
    {n : ℕ} (S : SimpleGraph (Fin n)) (v : Fin n) :
    Fintype (mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier S v) := by
  unfold mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier
  infer_instance

/-- If every vertex has `S`-degree at most `d`, there are at most `d²` paths of length two from
`v`. -/
theorem mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier_card_le_degreeSquare
    {n d : ℕ} (S : SimpleGraph (Fin n)) (v : Fin n)
    (hS : ∀ w, S.degree w ≤ d) :
    Fintype.card
        (mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier S v) ≤ d * d := by
  let e : mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier S v ≃
      Σ x : {x : Fin n // S.Adj v x}, {y : Fin n // S.Adj x.1 y} :=
    { toFun := fun z => ⟨⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩⟩
      invFun := fun z => ⟨(z.1.1, z.2.1), ⟨z.1.2, z.2.2⟩⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        rintro ⟨x, y⟩
        rfl }
  have hcardInner : ∀ x : {x : Fin n // S.Adj v x},
      Fintype.card {y : Fin n // S.Adj x.1 y} ≤ d := by
    intro x
    change Fintype.card (S.neighborSet x.1) ≤ d
    rw [S.card_neighborSet_eq_degree]
    exact hS x.1
  have hsum :
      (∑ x : {x : Fin n // S.Adj v x},
        Fintype.card {y : Fin n // S.Adj x.1 y}) ≤
      ∑ _x : {x : Fin n // S.Adj v x}, d := by
    apply Finset.sum_le_sum
    intro x hx
    exact hcardInner x
  calc
    Fintype.card
        (mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier S v) =
        ∑ x : {x : Fin n // S.Adj v x},
          Fintype.card {y : Fin n // S.Adj x.1 y} := by
      rw [Fintype.card_congr e, Fintype.card_sigma]
    _ ≤ ∑ _x : {x : Fin n // S.Adj v x}, d := hsum
    _ = Fintype.card {x : Fin n // S.Adj v x} * d := by simp
    _ ≤ d * d := by
      have hcard : Fintype.card {x : Fin n // S.Adj v x} = S.degree v := by
        change Fintype.card (S.neighborSet v) = S.degree v
        exact S.card_neighborSet_eq_degree v
      rw [hcard]
      exact Nat.mul_le_mul_right d (hS v)

/-- If `T` injects into the triples of an oriented `D`-edge `e` and two `S`-paths of length two
starting at `g e` and `h e`, then `|T| ≤ 2 |E(D)| d⁴`. -/
theorem mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier_card_le_of_injective
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hS : ∀ w, S.degree w ≤ d)
    (g h : {uv : Fin n × Fin n // D.Adj uv.1 uv.2} → Fin n)
    {T : Type} [Fintype T]
    (f : T → Σ e : {uv : Fin n × Fin n // D.Adj uv.1 uv.2},
      mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier S (g e) ×
        mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier S (h e))
    (hf : Function.Injective f) :
    Fintype.card T ≤
      (2 * D.edgeFinset.card) * ((d * d) * (d * d)) := by
  let eD : {uv : Fin n × Fin n // D.Adj uv.1 uv.2} ≃
      Σ v : Fin n, {u : Fin n // D.Adj v u} :=
    { toFun := fun e => ⟨e.1.1, ⟨e.1.2, e.2⟩⟩
      invFun := fun e => ⟨(e.1, e.2.1), e.2.2⟩
      left_inv := by
        intro e
        apply Subtype.ext
        rfl
      right_inv := by
        rintro ⟨v, u⟩
        rfl }
  have hDcard : Fintype.card {uv : Fin n × Fin n // D.Adj uv.1 uv.2} =
      2 * D.edgeFinset.card := by
    calc
      Fintype.card {uv : Fin n × Fin n // D.Adj uv.1 uv.2} =
          ∑ v : Fin n, Fintype.card {u : Fin n // D.Adj v u} := by
        rw [Fintype.card_congr eD, Fintype.card_sigma]
      _ = ∑ v : Fin n, D.degree v := by
        apply Finset.sum_congr rfl
        intro v hv
        change Fintype.card (D.neighborSet v) = D.degree v
        exact D.card_neighborSet_eq_degree v
      _ = 2 * D.edgeFinset.card := D.sum_degrees_eq_twice_card_edges
  have hsum :
      (∑ e : {uv : Fin n × Fin n // D.Adj uv.1 uv.2},
        Fintype.card
            (mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier S (g e)) *
          Fintype.card
            (mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier S (h e))) ≤
        ∑ _e : {uv : Fin n × Fin n // D.Adj uv.1 uv.2},
          (d * d) * (d * d) := by
    apply Finset.sum_le_sum
    intro e he
    exact Nat.mul_le_mul
      (mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier_card_le_degreeSquare
        S (g e) hS)
      (mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier_card_le_degreeSquare
        S (h e) hS)
  calc
    Fintype.card T ≤
        Fintype.card
          (Σ e : {uv : Fin n × Fin n // D.Adj uv.1 uv.2},
            mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier S (g e) ×
              mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier S (h e)) :=
      Fintype.card_le_of_injective f hf
    _ = ∑ e : {uv : Fin n × Fin n // D.Adj uv.1 uv.2},
          Fintype.card
              (mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier S (g e)) *
            Fintype.card
              (mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier S (h e)) := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_prod]
    _ ≤ ∑ _e : {uv : Fin n × Fin n // D.Adj uv.1 uv.2},
          (d * d) * (d * d) := hsum
    _ = Fintype.card {uv : Fin n × Fin n // D.Adj uv.1 uv.2} *
          ((d * d) * (d * d)) := by simp
    _ = (2 * D.edgeFinset.card) * ((d * d) * (d * d)) := by rw [hDcard]

/-- The adjacent cell configurations (`p1p2 ∩ p2p4`) number at most `2 |E(D)| d⁴`; both paths
start at the first endpoint of the `D`-edge. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p2p4CellCarrier_card_le_twoStepScale
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hS : ∀ w, S.degree w ≤ d) :
    Fintype.card
        (mckayWormaldDSwitchingForwardP1_p1p2_p2p4CellCarrier D S) ≤
      (2 * D.edgeFinset.card) * ((d * d) * (d * d)) := by
  let f : mckayWormaldDSwitchingForwardP1_p1p2_p2p4CellCarrier D S →
      Σ e : {uv : Fin n × Fin n // D.Adj uv.1 uv.2},
        mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier S e.1.1 ×
          mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier S e.1.1 :=
    fun z =>
      ⟨⟨z.1.1, z.2.1⟩,
        (⟨(z.1.2.1.1, z.1.2.1.2),
            ⟨(S.adj_comm _ _).mp z.2.2.2.2.1, z.2.2.1⟩⟩,
          ⟨(z.1.2.2.1, z.1.2.2.2),
            ⟨z.2.2.2.2.2, z.2.2.2.1⟩⟩)⟩
  have hf : Function.Injective f := by
    intro z w hz
    apply Subtype.ext
    have hD : z.1.1 = w.1.1 := congrArg (fun q => q.1.1) hz
    have hX : z.1.2.1 = w.1.2.1 := congrArg (fun q => q.2.1.1) hz
    have hY : z.1.2.2 = w.1.2.2 := congrArg (fun q => q.2.2.1) hz
    exact Prod.ext hD (Prod.ext hX hY)
  exact
    mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier_card_le_of_injective
      D S hS (fun e => e.1.1) (fun e => e.1.1) f hf

/-- The cross cell configurations (`p1p2 ∩ p6p8`) number at most `2 |E(D)| d⁴`; the second path
starts at the other endpoint of the `D`-edge. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier_card_le_twoStepScale
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hS : ∀ w, S.degree w ≤ d) :
    Fintype.card
        (mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S) ≤
      (2 * D.edgeFinset.card) * ((d * d) * (d * d)) := by
  let f : mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S →
      Σ e : {uv : Fin n × Fin n // D.Adj uv.1 uv.2},
        mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier S e.1.1 ×
          mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier S e.1.2 :=
    fun z =>
      ⟨⟨z.1.1, z.2.1⟩,
        (⟨(z.1.2.1.1, z.1.2.1.2),
            ⟨(S.adj_comm _ _).mp z.2.2.2.2.1, z.2.2.1⟩⟩,
          ⟨(z.1.2.2.2, z.1.2.2.1),
            ⟨z.2.2.2.2.2, (S.adj_comm _ _).mp z.2.2.2.1⟩⟩)⟩
  have hf : Function.Injective f := by
    intro z w hz
    apply Subtype.ext
    have hD : z.1.1 = w.1.1 := congrArg (fun q => q.1.1) hz
    have hX : z.1.2.1 = w.1.2.1 := congrArg (fun q => q.2.1.1) hz
    have hY : z.1.2.2 = w.1.2.2 := by
      apply Prod.ext
      · exact congrArg (fun q => q.2.2.1.2) hz
      · exact congrArg (fun q => q.2.2.1.1) hz
    exact Prod.ext hD (Prod.ext hX hY)
  exact
    mckayWormaldDSwitchingForwardP1_twoStepResidualPathCarrier_card_le_of_injective
      D S hS (fun e => e.1.1) (fun e => e.1.2) f hf

set_option linter.constructorNameAsVariable false in
/-- For a class with no loops and no triple links, the pairwise-intersection aggregate of the four
`P₁` events is at most the shared aggregate plus `|class| · 16 δ d⁴`. -/
theorem mckayWormaldDSwitchingForwardP1_pairwiseIntersectionClassAggregate_le_shared_add_twoStepScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0) :
    mckayWormaldDSwitchingForwardP1_pairwiseIntersectionClassAggregate i ≤
      mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i +
        Fintype.card (mckayWormaldConfigurationClass i) *
          (16 * (i.2.1.1 : ℕ) * ((d * d) * (d * d))) := by
  rw [mckayWormaldDSwitchingForwardP1_pairwiseIntersectionClassAggregate_eq_shared_add_cellAggregates
        i hiell hit,
    mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate_eq_fixedDResidualFiberSum
      i]
  simp only [Finset.sum_add_distrib]
  apply Nat.add_le_add_left
  have hcell :
      (∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            (4 * Fintype.card
                (mckayWormaldDSwitchingForwardP1_p1p2_p2p4CellCarrier D S) +
              4 * Fintype.card
                (mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S))) ≤
      ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          ∑ _p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            (16 * (i.2.1.1 : ℕ) * ((d * d) * (d * d))) := by
    apply Finset.sum_le_sum
    intro D hD
    apply Finset.sum_le_sum
    intro S hS'
    apply Finset.sum_le_sum
    intro p hp
    have hdegree : ∀ v : Fin n, S.degree v ≤ d := by
      intro v
      have hprofile :=
        mckayWormaldDoubleLinkSingleLinkFiber_degree_profile i D S hiell hit p v
      omega
    have hDcard : D.edgeFinset.card = (i.2.1.1 : ℕ) := by
      rw [← p.1.2, mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
      exact mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1.1
    have hadj :=
      mckayWormaldDSwitchingForwardP1_p1p2_p2p4CellCarrier_card_le_twoStepScale
        D S hdegree
    have hcross :=
      mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier_card_le_twoStepScale
        D S hdegree
    calc
      4 * Fintype.card
            (mckayWormaldDSwitchingForwardP1_p1p2_p2p4CellCarrier D S) +
          4 * Fintype.card
            (mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S) ≤
          4 * ((2 * D.edgeFinset.card) * ((d * d) * (d * d))) +
            4 * ((2 * D.edgeFinset.card) * ((d * d) * (d * d))) := by
        exact Nat.add_le_add (Nat.mul_le_mul_left 4 hadj)
          (Nat.mul_le_mul_left 4 hcross)
      _ = 16 * (i.2.1.1 : ℕ) * ((d * d) * (d * d)) := by
        rw [hDcard]
        ring
  have hcard :
      Fintype.card (mckayWormaldConfigurationClass i) =
        ∑ D : SimpleGraph (Fin n),
          ∑ S : SimpleGraph (Fin n),
            Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) := by
    calc
      Fintype.card (mckayWormaldConfigurationClass i) =
          ∑ D : SimpleGraph (Fin n),
            Fintype.card (mckayWormaldDoubleLinkFiber i D) :=
        mckayWormaldConfigurationClass_card_eq_sum_doubleLinkFibers i
      _ = ∑ D : SimpleGraph (Fin n),
            ∑ S : SimpleGraph (Fin n),
              Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) := by
        apply Finset.sum_congr rfl
        intro D hD'
        exact mckayWormaldDoubleLinkFiber_card_eq_sum_singleLinkFibers i D
  calc
    (∑ D : SimpleGraph (Fin n),
      ∑ S : SimpleGraph (Fin n),
        ∑ _p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          4 * Fintype.card
            (mckayWormaldDSwitchingForwardP1_p1p2_p2p4CellCarrier D S)) +
      (∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          ∑ _p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            4 * Fintype.card
              (mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S)) =
        ∑ D : SimpleGraph (Fin n),
          ∑ S : SimpleGraph (Fin n),
            ∑ _p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
              (4 * Fintype.card
                  (mckayWormaldDSwitchingForwardP1_p1p2_p2p4CellCarrier D S) +
                4 * Fintype.card
                  (mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S)) := by
      simp only [Finset.sum_add_distrib]
    _ ≤ ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          ∑ _p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            (16 * (i.2.1.1 : ℕ) * ((d * d) * (d * d))) := hcell
    _ = ∑ D : SimpleGraph (Fin n),
          ∑ S : SimpleGraph (Fin n),
            Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) *
              (16 * (i.2.1.1 : ℕ) * ((d * d) * (d * d))) := by
      apply Finset.sum_congr rfl
      intro D hD'
      apply Finset.sum_congr rfl
      intro S hS'
      simp
    _ = (∑ D : SimpleGraph (Fin n),
          ∑ S : SimpleGraph (Fin n),
            Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S)) *
          (16 * (i.2.1.1 : ℕ) * ((d * d) * (d * d))) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro D hD'
      rw [Finset.sum_mul]
    _ = Fintype.card (mckayWormaldConfigurationClass i) *
          (16 * (i.2.1.1 : ℕ) * ((d * d) * (d * d))) := by
      rw [hcard]

end
end
end Games.FeigeKilian
