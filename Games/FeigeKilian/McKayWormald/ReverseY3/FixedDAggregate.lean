import Games.FeigeKilian.McKayWormald.ReverseY3.DSupported

/-!
# McKay–Wormald: the fixed-`D` reverse `Y₃` endpoint-cell aggregate

This file combines the source-link partition of
`Games.FeigeKilian.McKayWormald.ReverseY3.DSupported` with the fixed-`D` endpoint-cell profile
aggregate, normalizes by the number of clean residual graphs, and inserts the fixed-`D`
prescribed-graph probability estimate (Lemma 3.4 of McKay–Wormald). The main result,
`mckayWormald_eventually_fixedD_reverseY3_aggregate_exists_relativeError`, gives the aggregate
with a uniform eventual relative error under the global little-o hypotheses.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped BigOperators

/-- Sum the sixteen source-link slices over non-colliding reverse choices and endpoint cells. -/
theorem mckayWormaldDSwitchingReverseY3SupportedNonDiagonalFixedDAggregate_sum_eq_residualGraphSum
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (weight : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ) :
    (∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if
          (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
              z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
              e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
            (D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2) then
          ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
              weight e *
                mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.2.1 e.1.2 e.2.2
            else 0
        else 0) =
      ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if
            (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
                z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
                e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
              (D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2) then
            mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor D z.1 e * weight e *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e))
          else 0 := by
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro e he
  by_cases hneq :
      z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
        z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
        e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2
  · by_cases hDsupport : D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2
    · have houter :
          (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
              z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
              e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
            (D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2) :=
        ⟨hneq, hDsupport⟩
      simpa [houter] using
        (mckayWormaldDSwitchingReverseY3SupportedNonDiagonalSourceLinkPartition_sum_eq_residualGraph_card
          D z.1 e (weight e) hneq hDsupport)
    · simp [hneq, hDsupport]
  · have houter :
        ¬ ((z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
              z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
              e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
            (D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2)) := by
      intro h
      exact hneq h.1
    simp [houter]

/-- Normalize the completed fixed-`D` prescribed-carrier aggregate by the clean residual mass. -/
theorem mckayWormaldDSwitchingReverseY3SupportedNonDiagonalFixedDConditionalExpectation
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (weight : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ)
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)) :
    (((∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if
          (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
              z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
              e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
            (D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2) then
          mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor D z.1 e * weight e *
            Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) D
                (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e))
        else 0) : ℝ) /
      (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
      ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if
            (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
                z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
                e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
              (D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2) then
            (mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor D z.1 e : ℝ) *
              (weight e : ℝ) *
              ((Fintype.card
                  (mckayWormaldCleanResidualGraphWithPrescribedGraph
                    (d := d) D
                    (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e)) : ℝ) /
                (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ))
          else 0 := by
  have hcardR :
      (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard)
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h :
      (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
          z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
          e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
        (D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2)
  · simp [h]
    field_simp [hcardR]
  · simp [h]

/-- The residual source-link graph is disjoint from the fixed double-link graph. -/
theorem mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph_disjoint
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    Disjoint D
      (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e) := by
  have hlink (a b : Fin n) :
      Disjoint D
        (if D.Adj a b then (⊥ : SimpleGraph (Fin n)) else SimpleGraph.edge a b) := by
    by_cases h : D.Adj a b
    · simp [h]
    · rw [ite_eq_right h]
      exact (SimpleGraph.disjoint_edge D).2 h
  dsimp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph]
  exact disjoint_sup_right.mpr ⟨
    disjoint_sup_right.mpr ⟨
      disjoint_sup_right.mpr ⟨
        hlink z.1.1 e.1.1,
        hlink z.1.1 e.2.1⟩,
        hlink z.2.1 e.1.2⟩,
    hlink z.2.1 e.2.2⟩

/-- The residual source graph has at most four edges. -/
theorem mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph_edgeFinset_card_le_four
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e).edgeFinset.card ≤ 4 := by
  have edge_card_le_one (a b : Fin n) :
      (SimpleGraph.edge a b).edgeFinset.card ≤ 1 := by
    apply (Finset.card_le_one).2
    intro x hx y hy
    by_cases h : a = b
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      rw [SimpleGraph.edgeSet_edge] at hx'
      have hdiag : (s(a, b) : Sym2 (Fin n)).IsDiag := by
        rw [h]
        apply Sym2.mem_diagSet.mp
        simp
      exact False.elim (hx'.2 (hx'.1 ▸ hdiag))
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      have hy' := SimpleGraph.mem_edgeFinset.mp hy
      rw [SimpleGraph.edgeSet_edge_of_ne h] at hx' hy'
      simpa using hx'.trans hy'.symm
  have card_edgeFinset_le_one_of_le
      (G : SimpleGraph (Fin n)) (a b : Fin n)
      (hG : G ≤ SimpleGraph.edge a b) :
      G.edgeFinset.card ≤ 1 := by
    exact (Finset.card_le_card (SimpleGraph.edgeFinset_mono hG)).trans
      (edge_card_le_one a b)
  rw [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph]
  simp only [SimpleGraph.edgeFinset_sup]
  let A : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 e.1.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 e.1.1).edgeFinset
  let B : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 e.2.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 e.2.1).edgeFinset
  let C : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.2.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.1.2).edgeFinset
  let E : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.2.2).edgeFinset
  have hA : A.card ≤ 1 := by
    dsimp [A]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 e.1.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hB : B.card ≤ 1 := by
    dsimp [B]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 e.2.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hC : C.card ≤ 1 := by
    dsimp [C]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.2.1 e.1.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hE : E.card ≤ 1 := by
    dsimp [E]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.2.1 e.2.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hsum : A.card + B.card + C.card + E.card ≤ 4 := by omega
  change ((A ∪ B ∪ C) ∪ E).card ≤ 4
  calc
    ((A ∪ B ∪ C) ∪ E).card ≤ (A ∪ B ∪ C).card + E.card :=
      Finset.card_union_le _ _
    _ ≤ (A.card + B.card + C.card) + E.card := by
      apply Nat.add_le_add_right
      calc
        (A ∪ B ∪ C).card ≤ (A ∪ B).card + C.card :=
          Finset.card_union_le _ _
        _ ≤ (A.card + B.card) + C.card := by
          exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = A.card + B.card + C.card + E.card := by omega
    _ ≤ 4 := hsum

/-- The residual source graph has a uniformly controlled collision scale. -/
theorem mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph_collisionScale_le_six_mul
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d)) :
    mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport
          (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e))
        (fun _ : Fin n => d) ≤
      6 * mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
        (mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
          mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport D)) := by
  have hscale :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e))
          (fun _ : Fin n => d) ≤
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport D) (fun _ : Fin n => d) +
          4 * mckayWormaldDegreeMaximum (fun _ : Fin n => d) := by
    let G := mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e
    change mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (fun _ : Fin n => d) ≤
      mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport D) (fun _ : Fin n => d) +
        4 * mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    have hG : G.edgeFinset.card ≤ 4 := by
      simpa [G] using
        mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph_edgeFinset_card_le_four
          D z e
    let : DecidableRel (D ⊔ G).Adj := fun u v => Classical.propDecidable _
    have hdegree (v : Fin n) :
        (D ⊔ G).degree v ≤ D.degree v + G.degree v := by
      calc
        (D ⊔ G).degree v =
            ((D ⊔ G).neighborFinset v).card := by
              rw [SimpleGraph.card_neighborFinset_eq_degree]
        _ = (D.neighborFinset v ∪ G.neighborFinset v).card := by
          rw [SimpleGraph.neighborFinset_sup]
        _ ≤ (D.neighborFinset v).card + (G.neighborFinset v).card :=
          Finset.card_union_le _ _
        _ = D.degree v + G.degree v := by
          rw [SimpleGraph.card_neighborFinset_eq_degree,
            SimpleGraph.card_neighborFinset_eq_degree]
    have hGdegree (v : Fin n) : G.degree v ≤ 4 := by
      exact (G.degree_le_card_edgeFinset v).trans hG
    have hsupport :
        mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G)) ≤
          mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport D) + 4 := by
      refine Finset.sup_le ?_
      intro v hv
      rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq]
      have hmax := mckayWormaldSupportDegree_le_maximum
        (mckayWormaldLoopedSimpleGraphSupport D) v
      rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq] at hmax
      have hvdeg := hdegree v
      have hvGdeg := hGdegree v
      have hstep :
          (D ⊔ G).degree v + 2 ≤ D.degree v + 4 + 2 := by
        omega
      have hmax' :
          D.degree v + 4 + 2 ≤
            mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport D) + 4 := by
        omega
      exact hstep.trans hmax'
    unfold mckayWormaldLoopUpperCollisionScale
    have hmul := Nat.mul_le_mul_left
      (mckayWormaldDegreeMaximum (fun _ : Fin n => d)) hsupport
    have hmul' :
        mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
            mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G)) ≤
          mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
              mckayWormaldSupportDegreeMaximum
                (mckayWormaldLoopedSimpleGraphSupport D) +
            4 * mckayWormaldDegreeMaximum (fun _ : Fin n => d) := by
      simpa [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul
    have hbase := Nat.add_le_add_left hmul'
      (1 + mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
        mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2)
    simpa [Nat.add_assoc] using hbase
  let g := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport D)
  let q := g * (g + ell)
  have hqg : g ≤ q := by
    dsimp [q]
    nlinarith
  have hn : 0 < n := by
    by_contra hn
    have hnzero : n = 0 := by omega
    subst n
    simp [mckayWormaldDegreeMaximum] at hg
  let v0 : Fin n := ⟨0, hn⟩
  have hell' := mckayWormaldSupportDegree_le_maximum
    (mckayWormaldLoopedSimpleGraphSupport D) v0
  rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq] at hell'
  have hell : 1 ≤ ell := by
    dsimp [ell]
    omega
  have hqgap : g + 1 ≤ q := by
    dsimp [q]
    nlinarith
  have hqone : 1 ≤ q := le_trans hg hqg
  have hbase :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport D) (fun _ : Fin n => d) =
        1 + g + q := by
    simp [mckayWormaldLoopUpperCollisionScale, q, g, ell]
    ring
  rw [hbase] at hscale
  have hscale' :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e))
          (fun _ : Fin n => d) ≤ 1 + q + 5 * g := by
    omega
  have hresult :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e))
          (fun _ : Fin n => d) ≤ 6 * q := by
    omega
  simpa [q, g, ell, Nat.mul_assoc] using hresult

/-- Global scale bounds imply the finite probability side conditions for the residual source
graph. -/
theorem mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph_sideConditions_of_global_scales
    {n d M : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hH : 256 * mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) ≤ 2 * M)
    (hq : 2048 *
        (mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
          (mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
            mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport D))) ≤ 2 * M) :
    2 * (mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e))
          (fun _ : Fin n => d) +
        (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e).edgeFinset.card) ≤ M ∧
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e))
          (fun _ : Fin n => d) *
        (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e).edgeFinset.card ≤ M ∧
      ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e))
          (fun _ : Fin n => d) : ℝ) *
        ((mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e).edgeFinset.card : ℝ)) /
        (M : ℝ) ≤ 1 / 32 := by
  let G := mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e
  let g := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport D)
  let q := g * (g + ell)
  let gamma := mckayWormaldLoopUpperCollisionScale
    (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
    (fun _ : Fin n => d)
  have hG : G.edgeFinset.card ≤ 4 := by
    simpa [G] using
      mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph_edgeFinset_card_le_four
        D z e
  have hgamma : gamma ≤ 6 * q := by
    have hscale :=
      mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph_collisionScale_le_six_mul
        D z e hg
    simpa [gamma, q, g, ell, G, Nat.mul_assoc] using hscale
  have hqg : g ≤ q := by
    dsimp [q]
    nlinarith
  have hqone : 1 ≤ q := le_trans hg hqg
  have hH' : 256 * mckayWormaldMultigraphEdgeCount
      (mckayWormaldDoubleProfileMultigraph D) ≤ 2 * M := hH
  have hq' : 2048 * q ≤ 2 * M := by
    simpa [q, g, ell] using hq
  have hSpos : 0 < 2 * M := by omega
  have hMpos : 0 < M := by omega
  have hprod : gamma * G.edgeFinset.card ≤ (6 * q) * 4 := by
    exact Nat.mul_le_mul hgamma hG
  have hmass : 2 *
      (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph D) + gamma +
        G.edgeFinset.card) ≤ M := by
    omega
  have hprod2 : 2 * gamma * G.edgeFinset.card ≤ 2 * ((6 * q) * 4) := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hprod
  have hprodM : 2 * ((6 * q) * 4) ≤ M := by
    omega
  have hproduct : 2 * gamma * G.edgeFinset.card ≤ M := hprod2.trans hprodM
  have hnum : 32 * (gamma * G.edgeFinset.card) ≤ M := by
    nlinarith
  have hMreal : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast hMpos
  have hnumreal : (gamma : ℝ) * (G.edgeFinset.card : ℝ) ≤ (M : ℝ) / 32 := by
    have hnum' : (32 : ℝ) * ((gamma * G.edgeFinset.card : ℕ) : ℝ) ≤
        (M : ℝ) := by
      exact_mod_cast hnum
    have hcast : ((gamma * G.edgeFinset.card : ℕ) : ℝ) =
        (gamma : ℝ) * (G.edgeFinset.card : ℝ) := by
      norm_num
    rw [hcast] at hnum'
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simpa [G, gamma] using hmass
  · simpa [G, gamma] using hproduct
  · apply (div_le_iff₀ hMreal).2
    nlinarith [hnumreal]

/-- Under the global little-o hypotheses, the finite side conditions eventually hold uniformly
for the residual source graphs of all reverse `Y₃` choices and endpoint cells. -/
theorem mckayWormald_eventually_fixedD_reverseY3_residual_sideConditions
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (d : ℕ)
    (D : ∀ i, SimpleGraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ _v : Fin (n i), d) : ℝ)) l atTop)
    (hHsmall :
      (fun i =>
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D i)) : ℝ)) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hqsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D i)) : ℝ))) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D i))
          (mckayWormaldDoubleProfileMultigraph (D i))
          (fun _ : Fin (n i) => d))) :
    ∀ᶠ i in l, ∀ z : mckayWormaldDSwitchingReverseInitialChoice (n i) d,
      ∀ e : (Fin (n i) × Fin (n i)) × (Fin (n i) × Fin (n i)),
        2 * (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D i)) +
          mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (D i ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
                (D i) z e))
            (fun _ : Fin (n i) => d) +
          (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
            (D i) z e).edgeFinset.card) ≤
          (∑ _v : Fin (n i), d) / 2 ∧
        2 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (D i ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
                (D i) z e))
            (fun _ : Fin (n i) => d) *
          (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
            (D i) z e).edgeFinset.card ≤
          (∑ _v : Fin (n i), d) / 2 ∧
        ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (D i ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
                (D i) z e))
            (fun _ : Fin (n i) => d) : ℝ) *
          ((mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
            (D i) z e).edgeFinset.card : ℝ)) /
            (((∑ _v : Fin (n i), d) / 2 : ℕ) : ℝ) ≤ 1 / 32 := by
  have hparity : ∀ᶠ i in l, 2 ∣ ∑ _v : Fin (n i), d := by
    filter_upwards [hnonempty] with i hi
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hi
    have hEven : Even (Fintype.card
        (mckayWormaldPort (fun _ : Fin (n i) => d))) :=
      mckayWormald_finitePairingOn_card_even p.1
    rw [even_iff_two_dvd] at hEven
    simpa [mckayWormaldPort, Fintype.card_sigma] using hEven
  have hHbound := hHsmall.bound (by norm_num : (0 : ℝ) < 1 / 256)
  have hqbound := hqsmall.bound (by norm_num : (0 : ℝ) < 1 / 2048)
  have hSpos : ∀ᶠ i in l,
      (0 : ℝ) < ((∑ _v : Fin (n i), d) : ℝ) :=
    hM.eventually_gt_atTop 0
  filter_upwards [hparity, hHbound, hqbound, hSpos] with
      i hpar hHb hqb hSp
  have hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) := by
    by_contra hn
    have hz : mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) = 0 := by
      omega
    have hzero : ∑ _v : Fin (n i), d = 0 := Finset.sum_eq_zero (fun v _ => by
      have hv := mckayWormaldDegree_le_maximum (fun _ : Fin (n i) => d) v
      omega)
    have hSpN : 0 < ∑ _v : Fin (n i), d := by
      exact_mod_cast hSp
    omega
  let S : ℕ := ∑ _v : Fin (n i), d
  let h : ℕ := mckayWormaldMultigraphEdgeCount
    (mckayWormaldDoubleProfileMultigraph (D i))
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport (D i))
  let q : ℕ := g * (g + ell)
  have hcastS : (S : ℝ) = ∑ _v : Fin (n i), (d : ℝ) := by
    simp [S]
  change ‖(h : ℝ)‖ ≤
    (1 / 256 : ℝ) * ‖∑ _v : Fin (n i), (d : ℝ)‖ at hHb
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← hcastS] at hHb
  have hH256 : 256 * h ≤ S := by
    exact_mod_cast (show (256 : ℝ) * h ≤ S by nlinarith [hHb])
  change ‖(g : ℝ) * ((g : ℝ) + (ell : ℝ))‖ ≤
    (1 / 2048 : ℝ) * ‖∑ _v : Fin (n i), (d : ℝ)‖ at hqb
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← hcastS] at hqb
  have hq2048 : 2048 * q ≤ S := by
    have hcastQ : (q : ℝ) =
        (g : ℝ) * ((g : ℝ) + (ell : ℝ)) := by
      simp [q]
    rw [← hcastQ] at hqb
    exact_mod_cast (show (2048 : ℝ) * q ≤ S by nlinarith [hqb])
  have h2half : 2 * (S / 2) = S := by
    obtain ⟨k, hk⟩ := hpar
    omega
  have hH' : 256 * h ≤ 2 * (S / 2) := by
    omega
  have hq' : 2048 * q ≤ 2 * (S / 2) := by
    omega
  intro z e
  have hside :=
    mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph_sideConditions_of_global_scales
      (M := S / 2) (D i) z e hg (by simpa [h] using hH') (by simpa [q, g, ell] using hq')
  simpa [S] using hside

/-- Reverse the canonical non-loop prescribed profile.  This is the source-side direction of the
McKay switching argument: a realized top profile is peeled back one occurrence at a time, with the
global scale supplying the safe-choice denominator at every intermediate prefix. -/
theorem mckayWormaldGraphClass_reverseCanonical_card_pos_of_nonloop_target
    {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H J : MckayWormaldMultigraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hfullSupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H J) L)
    (hendpointBound : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldMultigraphEdgeCount J +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hJloop : mckayWormaldMultigraphLoopCount J = 0)
    (hfinal : 0 < Fintype.card
      (mckayWormaldGraphClass L
        (mckayWormaldMultigraphAdd H J) k)) :
    0 < Fintype.card (mckayWormaldGraphClass L H k) := by
  have hHsupport (l : List (mckayWormaldPrescribedEdge n))
      (hp : l <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldEdgeFold H l) L := by
    intro u v huv
    apply hfullSupport
    have hmono (a : ℕ) (t : List (mckayWormaldPrescribedEdge n)) :
        a ≤ List.foldl (fun x e => x +
          (mckayWormaldPrescribedEdgeMultigraph e).multiplicity u v) a t := by
      induction t generalizing a with
      | nil => exact le_rfl
      | cons e t ih =>
        exact le_trans (Nat.le_add_right _ _) (ih _)
    obtain ⟨t, ht⟩ := hp
    have hfull := congrArg (fun G : MckayWormaldMultigraph (Fin n) =>
        G.multiplicity u v) (mckayWormaldEdgeFold_canonical_eq_add H J)
    rw [← ht, mckayWormaldEdgeFold_multiplicity, List.foldl_append] at hfull
    have hle := hmono
      (List.foldl (fun x e =>
        x + (mckayWormaldPrescribedEdgeMultigraph e).multiplicity u v)
        (H.multiplicity u v) l) t
    rw [hfull] at hle
    rw [mckayWormaldEdgeFold_multiplicity] at huv
    omega
  have hKsupport (l : List (mckayWormaldPrescribedEdge n))
      (e : mckayWormaldPrescribedEdge n)
      (hp : l ++ [e] <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd (mckayWormaldEdgeFold H l)
          (mckayWormaldPrescribedEdgeMultigraph e)) L := by
    rw [← mckayWormaldEdgeFold_append_singleton]
    exact hHsupport (l ++ [e]) hp
  have hprefixCount (l : List (mckayWormaldPrescribedEdge n))
      (hp : l <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldMultigraphEdgeCount (mckayWormaldEdgeFold H l) ≤
        mckayWormaldMultigraphEdgeCount H +
          mckayWormaldMultigraphEdgeCount J := by
    have hlen := hp.length_le
    rw [mckayWormaldCanonicalEdgeList_length] at hlen
    rw [mckayWormaldEdgeFold_edgeCount]
    omega
  have hbound (l : List (mckayWormaldPrescribedEdge n))
      (hp : l <+: mckayWormaldCanonicalEdgeList J) :
      mckayWormaldMultigraphEdgeCount (mckayWormaldEdgeFold H l) +
        mckayWormaldCloseSwitchingDeltaPrime L k < M := by
    have := hprefixCount l hp
    omega
  have hloopList :
      mckayWormaldPrescribedEdgeLoopCount
          (mckayWormaldCanonicalEdgeList J) = 0 := by
    rw [mckayWormaldCanonicalEdgeList_loop_count]
    exact hJloop
  have happend :
      ∀ a b : List (mckayWormaldPrescribedEdge n),
        mckayWormaldPrescribedEdgeLoopCount (a ++ b) =
          mckayWormaldPrescribedEdgeLoopCount a +
            mckayWormaldPrescribedEdgeLoopCount b := by
    intro a b
    induction a with
    | nil =>
        simp [mckayWormaldPrescribedEdgeLoopCount]
    | cons x xs ih =>
        change mckayWormaldPrescribedEdgeLoopCount (x :: (xs ++ b)) =
          mckayWormaldPrescribedEdgeLoopCount (x :: xs) +
            mckayWormaldPrescribedEdgeLoopCount b
        change Sum (Fin n) (mckayWormaldNonloopCellPair n) at x
        rcases x with i | e
        · simp only [mckayWormaldPrescribedEdgeLoopCount]
          rw [ih]
          omega
        · simp only [mckayWormaldPrescribedEdgeLoopCount]
          rw [ih]
  have hnoLoopEdge {l : List (mckayWormaldPrescribedEdge n)}
      {e : mckayWormaldPrescribedEdge n}
      {t : List (mckayWormaldPrescribedEdge n)}
      (ht : (l ++ [e]) ++ t =
        mckayWormaldCanonicalEdgeList J) :
      ∀ i, e ≠ Sum.inl i := by
    intro i he
    subst e
    let ei : mckayWormaldPrescribedEdge n := Sum.inl i
    have hzero' := hloopList
    rw [← ht] at hzero'
    have hzero :
        mckayWormaldPrescribedEdgeLoopCount ((l ++ [ei]) ++ t) = 0 := by
      simpa [List.append_assoc, ei] using hzero'
    have hpos :
        0 < mckayWormaldPrescribedEdgeLoopCount ((l ++ [ei]) ++ t) := by
      rw [happend, happend]
      dsimp [ei]
      simp only [mckayWormaldPrescribedEdgeLoopCount]
      omega
    omega
  have hback (l : List (mckayWormaldPrescribedEdge n))
      (e : mckayWormaldPrescribedEdge n)
      (hp : l ++ [e] <+: mckayWormaldCanonicalEdgeList J)
      (hc : 0 < Fintype.card
        (mckayWormaldGraphClass L
          (mckayWormaldEdgeFold H (l ++ [e])) k)) :
      0 < Fintype.card
        (mckayWormaldGraphClass L (mckayWormaldEdgeFold H l) k) := by
    have hp0 := hp
    obtain ⟨t, ht⟩ := hp0
    have hp' : l ++ [e] <+: mckayWormaldCanonicalEdgeList J := ⟨t, ht⟩
    have ht' : (l ++ [e]) ++ t =
        mckayWormaldCanonicalEdgeList J := by
      simpa [List.append_assoc] using ht
    have hno := hnoLoopEdge ht'
    cases e with
    | inl i =>
        exact (hno i rfl).elim
    | inr e =>
        let ee : mckayWormaldPrescribedEdge n := Sum.inr e
        have hl := (List.prefix_append l [ee]).trans hp'
        have hs := hHsupport l hl
        have htS := hKsupport l ee hp'
        change 0 < Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldEdgeFold H (l ++ [ee])) k) at hc
        rw [mckayWormaldEdgeFold_append_singleton H l ee] at hc
        have hL : L.Adj e.1.1 e.1.2 := by
          apply htS
          simp [ee, mckayWormaldPrescribedEdgeMultigraph,
            mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, ne_of_lt e.2]
        have hell := mckayWormaldSupportDegreeMaximum_three_le_of_adj
          L (ne_of_lt e.2) hL
        have hd := mckayWormaldCloseSwitchingSafeChoiceCount_pos_of_global_scale
          L (mckayWormaldEdgeFold H l) k M e.1.1 e.1.2 e.2
          hport hg hell (hbound l hl)
        exact mckayWormaldGraphClass_add_singleEdge_base_nonempty_of_target_nonempty
          e.2 hs htS hd hc
  have hsuffix (t : List (mckayWormaldPrescribedEdge n)) :
      ∀ l, l ++ t = mckayWormaldCanonicalEdgeList J →
        0 < Fintype.card
          (mckayWormaldGraphClass L (mckayWormaldEdgeFold H l) k) := by
    induction t with
    | nil =>
        intro l hl
        simp only [List.append_nil] at hl
        rw [hl, mckayWormaldEdgeFold_canonical_eq_add]
        exact hfinal
    | cons e t ih =>
        intro l hl
        have heq : (l ++ [e]) ++ t =
            mckayWormaldCanonicalEdgeList J := by
          simp [List.append_assoc, hl]
        exact hback l e ⟨t, heq⟩ (ih (l ++ [e]) heq)
  have hcard : ∀ l : List (mckayWormaldPrescribedEdge n),
      l <+: mckayWormaldCanonicalEdgeList J →
        0 < Fintype.card
          (mckayWormaldGraphClass L (mckayWormaldEdgeFold H l) k) := by
    intro l ⟨t, ht⟩
    exact hsuffix t l ht
  change 0 < Fintype.card (mckayWormaldGraphClass L
    (mckayWormaldEdgeFold H []) k)
  exact hcard [] (by simp)

/-- If some clean residual graph contains `G` (disjoint from `D`), then the graph class with
support `D ⊔ G` and multigraph the doubled `D` plus `G` is nonempty. -/
theorem mckayWormaldFixedD_topGraphClass_card_pos_of_prescribed_carrier
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D G : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hDG : Disjoint D G)
    (hclean : 0 < Fintype.card
      (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G)) :
    0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (mckayWormaldMultigraphAdd
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph G))
        (fun _ : Fin n => d)) := by
  obtain ⟨S⟩ := Fintype.card_pos_iff.mp hclean
  have hSdisjoint : Disjoint D S.1.1 := S.1.2.1
  have hSprofile : ∀ v : Fin n, S.1.1.degree v + 2 * D.degree v = d :=
    S.1.2.2
  have hfiber : 0 < Fintype.card
      (mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) := by
    have hfactor :=
      mckayWormaldDoubleLinkSingleLinkFiber_card_mul_colorFactor_eq_factorial_pow
        i D S.1.1 hiell hidouble hit hSdisjoint hSprofile
    have hprod : 0 < Fintype.card
        (mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) *
          2 ^ D.edgeFinset.card := by
      rw [hfactor]
      positivity
    exact Nat.pos_of_mul_pos_right hprod
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hfiber
  let q := (mckayWormaldGraphClass_fixedProfileEquiv
    i D S.1.1 hiell hidouble hit hSdisjoint).invFun p
  let Jtop := mckayWormaldSimpleGraphSubgraph_top G
  have hintersection :
      mckayWormaldCleanResidualGraph_intersection D G S.1 = Jtop := by
    apply Subtype.ext
    apply SimpleGraph.ext
    funext u v
    apply propext
    change (S.1.1 ⊓ G).Adj u v ↔ G.Adj u v
    rw [SimpleGraph.inf_adj]
    constructor
    · intro h
      exact h.2
    · intro hG
      exact ⟨S.2 u v hG, hG⟩
  let E := mckayWormaldGraphClass_prescribedGraph_intersectionFiberEquiv
    (d := d) D G Jtop hDG
  let target := E.invFun ⟨⟨S.1, hintersection⟩, q⟩
  exact Fintype.card_pos_iff.mpr ⟨target⟩

/-- If some clean residual graph contains `G`, and the edge counts of the doubled `D` and of `G`
plus the close-switching term are below `M`, then the graph class with support `D ⊔ G` and
multigraph the doubled `D` is nonempty. -/
theorem mckayWormaldFixedD_sourceGraphClass_card_pos_of_prescribed_carrier
    {n d M : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D G : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hDG : Disjoint D G)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hendpointBound :
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldSimpleGraphMultigraph G) +
        mckayWormaldCloseSwitchingDeltaPrime
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) < M)
    (hclean : 0 < Fintype.card
      (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G)) :
    0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (mckayWormaldDoubleProfileMultigraph D)
        (fun _ : Fin n => d)) := by
  let L := mckayWormaldLoopedSimpleGraphSupport (D ⊔ G)
  let H := mckayWormaldDoubleProfileMultigraph D
  let J := mckayWormaldSimpleGraphMultigraph G
  have hHsupport : mckayWormaldMultigraphSupportedBy H L := by
    simpa [H, L] using
      (mckayWormaldDoubleProfileMultigraph_supportedBy_loopedSimpleGraphSupport
        D (D ⊔ G) (by
          intro u v hD
          exact Or.inl hD))
  have hJsupport : mckayWormaldMultigraphSupportedBy J L := by
    simpa [J, L] using
      (mckayWormaldSimpleGraphMultigraph_supportedBy_loopedSimpleGraphSupport
        G (D ⊔ G) (by
          intro u v hG
          exact Or.inr hG))
  have hfullSupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H J) L := by
    intro u v huv
    change H.multiplicity u v + J.multiplicity u v ≠ 0 at huv
    by_cases hHzero : H.multiplicity u v = 0
    · have hJnonzero : J.multiplicity u v ≠ 0 := by
        intro hJzero
        apply huv
        simp [hHzero, hJzero]
      exact hJsupport hJnonzero
    · exact hHsupport hHzero
  have htop : 0 < Fintype.card
      (mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J)
        (fun _ : Fin n => d)) := by
    exact mckayWormaldFixedD_topGraphClass_card_pos_of_prescribed_carrier
      i D G hiell hidouble hit hDG hclean
  have hJloop : mckayWormaldMultigraphLoopCount J = 0 := by
    simpa [J] using mckayWormaldSimpleGraphMultigraph_loopCount_eq_zero G
  have hsource := mckayWormaldGraphClass_reverseCanonical_card_pos_of_nonloop_target
    L H J (fun _ : Fin n => d) M hport hg hfullSupport (by
      simpa [L, H, J] using hendpointBound) hJloop htop
  simpa [L, H] using hsource

/-- Insert the finite prescribed-graph probability, with the empty-carrier case kept explicit. -/
theorem mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph_probability_exists_relativeError_or_zero
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hmass :
      2 * (mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e))
          (fun _ : Fin n => d) +
        (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e).edgeFinset.card) ≤
      (∑ _v : Fin n, d) / 2)
    (hproduct :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e))
          (fun _ : Fin n => d) *
        (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e).edgeFinset.card ≤
      (∑ _v : Fin n, d) / 2)
    (hsmall :
      ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e))
          (fun _ : Fin n => d) : ℝ) *
        ((mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e).edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 / 32)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) =
      2 * ((∑ _v : Fin n, d) / 2))
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d)) :
    ∃ r : ℝ,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e)) : ℝ) /
        (Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e)) then
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e))
            (fun _ : Fin n => d) * (1 + r)
        else 0) ∧
      |r| ≤ 40 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e))
          (fun _ : Fin n => d) : ℝ) *
        ((mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e).edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
  let G := mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e
  have hDG : Disjoint D G := by
    simpa [G] using
      mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph_disjoint D z e
  have hmass' :
      2 * (mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) + G.edgeFinset.card) ≤
      (∑ _v : Fin n, d) / 2 := by
    simpa [G] using hmass
  have hproduct' :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) * G.edgeFinset.card ≤
      (∑ _v : Fin n, d) / 2 := by
    simpa [G] using hproduct
  have hsmall' :
      ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) : ℝ) * (G.edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 / 32 := by
    simpa [G] using hsmall
  have hgamma_two :
      2 ≤ mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (fun _ : Fin n => d) := by
    unfold mckayWormaldLoopUpperCollisionScale
    omega
  have hM : 0 < (∑ _v : Fin n, d) / 2 := by
    omega
  by_cases hcleanG : 0 < Fintype.card
      (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G)
  · have hdelta :=
      mckayWormaldCloseSwitchingDeltaPrime_le_loopUpperCollisionScale_add_one
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G)) (fun _ : Fin n => d)
    have hendpoint :
        mckayWormaldMultigraphEdgeCount
            (mckayWormaldDoubleProfileMultigraph D) +
          mckayWormaldMultigraphEdgeCount
            (mckayWormaldSimpleGraphMultigraph G) +
          mckayWormaldCloseSwitchingDeltaPrime
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (fun _ : Fin n => d) <
          (∑ _v : Fin n, d) / 2 := by
      rw [mckayWormaldSimpleGraphMultigraph_edgeCount_eq]
      omega
    have hsource :=
      mckayWormaldFixedD_sourceGraphClass_card_pos_of_prescribed_carrier
        (mckayWormaldFixedDClassIndex (d := d) D) D G
        (mckayWormaldFixedDClassIndex_loopCount (d := d) D)
        (mckayWormaldFixedDClassIndex_doubleLinkCount (d := d) D)
        (mckayWormaldFixedDClassIndex_tripleLinkCount (d := d) D)
        hDG hport hg hendpoint hcleanG
    have hmassProb :
        2 * (2 * D.edgeFinset.card +
          mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (fun _ : Fin n => d) + G.edgeFinset.card) ≤
          (∑ _v : Fin n, d) / 2 := by
      simpa only [mckayWormaldDoubleProfileMultigraph_edgeCount_eq] using hmass'
    obtain ⟨r, hrEq, hrBound⟩ :=
      mckayWormald_fixedD_prescribedGraph_probability_exists_relativeError_of_mass
        D G hDG hsource hM hmassProb hproduct' hport hg hsmall'
    refine ⟨r, ?_, hrBound⟩
    simpa [G, hcleanG] using hrEq
  · have hzero :
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G) = 0 :=
      Nat.eq_zero_of_not_pos hcleanG
    have hzero' :
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e)) = 0 := by
      simpa [G] using hzero
    refine ⟨0, ?_, ?_⟩
    · simp [hzero']
    · rw [abs_zero]
      apply div_nonneg <;> positivity

/-- Under the global little-o hypotheses, eventually for every reverse `Y₃` choice `z` and
endpoint cells `e`, the fraction of clean residual graphs containing the residual source graph of
`(z, e)` is its main term times `1 + r` (or `0` when no clean residual graph contains it), with an
explicit bound on `|r|`. -/
theorem mckayWormald_eventually_fixedD_reverseY3_residual_probability_exists_relativeError_or_zero
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (d : ℕ)
    (D : ∀ i, SimpleGraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ _v : Fin (n i), d) : ℝ)) l atTop)
    (hHsmall :
      (fun i =>
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D i)) : ℝ)) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hqsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D i)) : ℝ))) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D i))
          (mckayWormaldDoubleProfileMultigraph (D i))
          (fun _ : Fin (n i) => d))) :
    ∀ᶠ i in l, ∀ z : mckayWormaldDSwitchingReverseInitialChoice (n i) d,
      ∀ e : (Fin (n i) × Fin (n i)) × (Fin (n i) × Fin (n i)),
        ∃ r : ℝ,
          ((Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) (D i)
              (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
                (D i) z e)) : ℝ) /
            (Fintype.card
              (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ)) =
            (if 0 < Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) (D i)
                (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
                  (D i) z e)) then
              mckayWormaldGraphClassRatioMainTerm
                (mckayWormaldDoubleProfileMultigraph (D i))
                (mckayWormaldSimpleGraphMultigraph
                  (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
                    (D i) z e))
                (fun _ : Fin (n i) => d) * (1 + r)
            else 0) ∧
          |r| ≤ 40 * ((mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                ((D i) ⊔
                  mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
                    (D i) z e))
              (fun _ : Fin (n i) => d) : ℝ) *
            ((mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
              (D i) z e).edgeFinset.card : ℝ)) /
            (((∑ _v : Fin (n i), d) / 2 : ℕ) : ℝ) := by
  have hside :=
    mckayWormald_eventually_fixedD_reverseY3_residual_sideConditions
      l n d D hM hHsmall hqsmall hnonempty
  have hparity : ∀ᶠ i in l, 2 ∣ ∑ _v : Fin (n i), d := by
    filter_upwards [hnonempty] with i hi
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hi
    have hEven : Even (Fintype.card
        (mckayWormaldPort (fun _ : Fin (n i) => d))) :=
      mckayWormald_finitePairingOn_card_even p.1
    rw [even_iff_two_dvd] at hEven
    simpa [mckayWormaldPort, Fintype.card_sigma] using hEven
  have hSpos : ∀ᶠ i in l,
      (0 : ℝ) < ((∑ _v : Fin (n i), d) : ℝ) :=
    hM.eventually_gt_atTop 0
  filter_upwards [hside, hparity, hSpos] with i hsidei hpar hSp
  have hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) := by
    by_contra hn
    have hz : mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) = 0 := by
      omega
    have hzero : ∑ _v : Fin (n i), d = 0 := Finset.sum_eq_zero (fun v _ => by
      have hv := mckayWormaldDegree_le_maximum (fun _ : Fin (n i) => d) v
      omega)
    have hSpN : 0 < ∑ _v : Fin (n i), d := by
      exact_mod_cast hSp
    omega
  have hport : Fintype.card (mckayWormaldPort (fun _ : Fin (n i) => d)) =
      2 * ((∑ _v : Fin (n i), d) / 2) := by
    have hcard : Fintype.card (mckayWormaldPort (fun _ : Fin (n i) => d)) =
        ∑ _v : Fin (n i), d := by
      simp [mckayWormaldPort, Fintype.card_sigma]
    rw [hcard]
    obtain ⟨k, hk⟩ := hpar
    omega
  intro z e
  rcases hsidei z e with ⟨hmass, hproduct, hsmall⟩
  exact
    mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph_probability_exists_relativeError_or_zero
      (D i) z e hmass hproduct hsmall hport hg

/-- Insert the fixed-cell probability expansion into the normalized endpoint-cell aggregate. -/
theorem mckayWormaldDSwitchingReverseY3SupportedNonDiagonalFixedDConditionalExpectation_insert_probability
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (weight : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ)
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D))
    (r : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1} →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ)
    (hr : ∀ z e,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e)) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e)) then
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e))
            (fun _ : Fin n => d) * (1 + r z e)
        else 0)) :
    (((∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if
          (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
              z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
              e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
            (D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2) then
          mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor D z.1 e * weight e *
            Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) D
                (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e))
        else 0) : ℝ) /
      (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
      ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if
            (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
                z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
                e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
              (D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2) then
            (mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor D z.1 e : ℝ) *
              (weight e : ℝ) *
              (if 0 < Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e)) then
                mckayWormaldGraphClassRatioMainTerm
                  (mckayWormaldDoubleProfileMultigraph D)
                  (mckayWormaldSimpleGraphMultigraph
                    (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e))
                  (fun _ : Fin n => d) * (1 + r z e)
              else 0)
          else 0 := by
  rw [mckayWormaldDSwitchingReverseY3SupportedNonDiagonalFixedDConditionalExpectation
    D weight hcard]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro e he
  by_cases houter :
      (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
          z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
          e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
        (D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2)
  · simp only [houter]
    rw [hr z e]
  · simp [houter]

/-- The fixed-cell relative errors, each bounded by `B`, collapse to one relative error `R` for
the whole endpoint-cell aggregate (`mckayWormald_finite_weighted_relativeError_exists`). -/
theorem mckayWormaldDSwitchingReverseY3SupportedNonDiagonalFixedD_aggregate_exists_relativeError
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (weight : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ)
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D))
    (r : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1} →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ)
    (hr : ∀ z e,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e)) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e)) then
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e))
            (fun _ : Fin n => d) * (1 + r z e)
        else 0))
    (B : ℝ)
    (hrBound : ∀ z e, |r z e| ≤ B)
    (hB : 0 ≤ B) :
    ∃ R : ℝ,
      (((∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if
            (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
                z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
                e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
              (D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2) then
            mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor D z.1 e * weight e *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e))
          else 0) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if
              (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
                  z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
                  e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
                (D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2) then
              (mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor D z.1 e : ℝ) *
                (weight e : ℝ) *
                (if 0 < Fintype.card
                  (mckayWormaldCleanResidualGraphWithPrescribedGraph
                    (d := d) D
                    (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e)) then
                  mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSimpleGraphMultigraph
                      (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e))
                    (fun _ : Fin n => d)
                else 0)
            else 0) * (1 + R) ∧
      |R| ≤ B := by
  let valid :
      ({z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1} ×
        ((Fin n × Fin n) × (Fin n × Fin n))) → Prop := fun x =>
    ((x.1.1.1.1 ≠ x.2.1.1 ∧ x.1.1.1.1 ≠ x.2.2.1 ∧
        x.1.1.2.1 ≠ x.2.1.2 ∧ x.1.1.2.1 ≠ x.2.2.2 ∧
        x.2.1.1 ≠ x.2.2.1 ∧ x.2.1.2 ≠ x.2.2.2) ∧
      (D.Adj x.2.1.1 x.2.1.2 ∧ D.Adj x.2.2.1 x.2.2.2)) ∧
      0 < Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D x.1.1 x.2))
  let a :
      ({z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1} ×
        ((Fin n × Fin n) × (Fin n × Fin n))) → ℝ := fun x =>
    if valid x then
      (mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor D x.1.1 x.2 : ℝ) *
        (weight x.2 : ℝ) *
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D x.1.1 x.2))
          (fun _ : Fin n => d)
    else 0
  let r' :
      ({z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1} ×
        ((Fin n × Fin n) × (Fin n × Fin n))) → ℝ := fun x => r x.1 x.2
  have ha : ∀ x ∈ Finset.univ.filter valid, 0 ≤ a x := by
    intro x hx
    have hxvalid : valid x := (Finset.mem_filter.mp hx).2
    have hmain :
        0 ≤ mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D x.1.1 x.2))
          (fun _ : Fin n => d) := by
      exact mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_nonneg
        D (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D x.1.1 x.2)
        (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph_disjoint D x.1.1 x.2)
    dsimp [a]
    rw [ite_eq_left hxvalid]
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) hmain
  have hr' : ∀ x ∈ Finset.univ.filter valid, |r' x| ≤ B := by
    intro x hx
    simpa [r'] using hrBound x.1 x.2
  obtain ⟨R, hRsum, hRbound⟩ :=
    mckayWormald_finite_weighted_relativeError_exists
      (s := Finset.univ.filter valid) (a := a) (r := r') (B := B) ha hr' hB
  have hsum_insert :
      (∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if
            (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
                z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
                e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
              (D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2) then
            (mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor D z.1 e : ℝ) *
              (weight e : ℝ) *
              (if 0 < Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e)) then
                mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSimpleGraphMultigraph
                      (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e))
                    (fun _ : Fin n => d) * (1 + r z e)
              else 0)
          else 0) =
      ∑ x ∈ Finset.univ.filter valid, a x * (1 + r' x) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z hz
    apply Finset.sum_congr rfl
    intro e he
    by_cases houter :
        (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
            z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
            e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
          (D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2)
    · by_cases hclean : 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e))
      · simp [valid, a, r', houter, hclean, mul_assoc]
      · simp [houter, hclean]
    · simp [houter]
  have hsum_main :
      (∑ x ∈ Finset.univ.filter valid, a x) =
        ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if
              (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
                  z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
                  e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
                (D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2) then
              (mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor D z.1 e : ℝ) *
                (weight e : ℝ) *
                (if 0 < Fintype.card
                  (mckayWormaldCleanResidualGraphWithPrescribedGraph
                    (d := d) D
                    (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e)) then
                  mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSimpleGraphMultigraph
                      (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e))
                    (fun _ : Fin n => d)
                else 0)
            else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z hz
    apply Finset.sum_congr rfl
    intro e he
    by_cases houter :
        (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
            z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
            e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
          (D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2)
    · by_cases hclean : 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z.1 e))
      · simp [valid, a, houter, hclean]
      · simp [a, houter, hclean]
    · simp [a, houter]
  refine ⟨R, ?_, hRbound⟩
  rw [mckayWormaldDSwitchingReverseY3SupportedNonDiagonalFixedDConditionalExpectation_insert_probability
    D weight hcard r hr]
  calc
    _ = ∑ x ∈ Finset.univ.filter valid, a x * (1 + r' x) := hsum_insert
    _ = (∑ x ∈ Finset.univ.filter valid, a x) * (1 + R) := hRsum
    _ = _ := by rw [hsum_main]

/-- Under the global little-o hypotheses, the normalized fixed-`D` reverse `Y₃` aggregate
eventually equals its main term times `1 + R`, with
`|R| ≤ 960 d (d + Δ) / (M / 2)`, where `M = n d` and `Δ` is the maximum degree of the support
of `D`. -/
theorem mckayWormald_eventually_fixedD_reverseY3_aggregate_exists_relativeError
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (d : ℕ)
    (D : ∀ i, SimpleGraph (Fin (n i)))
    (weight : ∀ i,
      ((Fin (n i) × Fin (n i)) × (Fin (n i) × Fin (n i))) → ℕ)
    (hM : Tendsto
      (fun i => ((∑ _v : Fin (n i), d) : ℝ)) l atTop)
    (hHsmall :
      (fun i =>
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D i)) : ℝ)) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hqsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D i)) : ℝ))) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D i))
          (mckayWormaldDoubleProfileMultigraph (D i))
          (fun _ : Fin (n i) => d))) :
    ∀ᶠ i in l, ∃ R : ℝ,
      (((∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice (n i) d //
          z.1.1 ≠ z.2.1},
        ∑ e : (Fin (n i) × Fin (n i)) × (Fin (n i) × Fin (n i)),
          if
            (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
                z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
                e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
              ((D i).Adj e.1.1 e.1.2 ∧ (D i).Adj e.2.1 e.2.2) then
            mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor (D i) z.1 e *
              weight i e *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) (D i)
                  (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
                    (D i) z.1 e))
          else 0) : ℝ) /
        (Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ)) =
        (∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice (n i) d //
            z.1.1 ≠ z.2.1},
          ∑ e : (Fin (n i) × Fin (n i)) × (Fin (n i) × Fin (n i)),
            if
              (z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
                  z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
                  e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∧
                ((D i).Adj e.1.1 e.1.2 ∧ (D i).Adj e.2.1 e.2.2) then
              (mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor (D i) z.1 e : ℝ) *
                (weight i e : ℝ) *
                (if 0 < Fintype.card
                  (mckayWormaldCleanResidualGraphWithPrescribedGraph
                    (d := d) (D i)
                    (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
                      (D i) z.1 e)) then
                  mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph (D i))
                    (mckayWormaldSimpleGraphMultigraph
                      (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
                        (D i) z.1 e))
                    (fun _ : Fin (n i) => d)
                else 0)
            else 0) * (1 + R) ∧
      |R| ≤
        960 * (mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D i)) : ℝ)) /
          (((∑ _v : Fin (n i), d) / 2 : ℕ) : ℝ) := by
  have hpoint :=
    mckayWormald_eventually_fixedD_reverseY3_residual_probability_exists_relativeError_or_zero
      l n d D hM hHsmall hqsmall hnonempty
  have hclean : ∀ᶠ i in l,
      0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) := by
    filter_upwards [hnonempty] with i hi
    exact
      mckayWormaldFixedD_clean_carrier_card_pos_of_fullGraphClass
        (mckayWormaldFixedDClassIndex (d := d) (D i)) (D i)
        (mckayWormaldFixedDClassIndex_loopCount (d := d) (D i))
        (mckayWormaldFixedDClassIndex_doubleLinkCount (d := d) (D i))
        (mckayWormaldFixedDClassIndex_tripleLinkCount (d := d) (D i)) hi
  have hparity : ∀ᶠ i in l, 2 ∣ ∑ _v : Fin (n i), d := by
    filter_upwards [hnonempty] with i hi
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hi
    have hEven : Even (Fintype.card
        (mckayWormaldPort (fun _ : Fin (n i) => d))) :=
      mckayWormald_finitePairingOn_card_even p.1
    rw [even_iff_two_dvd] at hEven
    simpa [mckayWormaldPort, Fintype.card_sigma] using hEven
  have hSpos : ∀ᶠ i in l,
      (0 : ℝ) < ((∑ _v : Fin (n i), d) : ℝ) :=
    hM.eventually_gt_atTop 0
  filter_upwards [hpoint, hclean, hparity, hSpos] with i hpointi hcleani hpari hSpi
  have hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) := by
    by_contra hnmax
    have hz : mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) = 0 := by
      omega
    have hzero : ∑ _v : Fin (n i), d = 0 := Finset.sum_eq_zero (fun v _ => by
      have hv := mckayWormaldDegree_le_maximum (fun _ : Fin (n i) => d) v
      omega)
    have hSpiN : 0 < ∑ _v : Fin (n i), d := by
      exact_mod_cast hSpi
    omega
  let M : ℕ := (∑ _v : Fin (n i), d) / 2
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport (D i))
  let q : ℕ := g * (g + ell)
  let B : ℝ := 960 * (q : ℝ) / (M : ℝ)
  have hMpos : 0 < M := by
    dsimp [M]
    have hsumpos : 0 < ∑ _v : Fin (n i), d := by
      exact_mod_cast hSpi
    obtain ⟨k, hk⟩ := hpari
    omega
  have hMreal : (0 : ℝ) < M := by
    exact_mod_cast hMpos
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  let r :
      {z : mckayWormaldDSwitchingReverseInitialChoice (n i) d // z.1.1 ≠ z.2.1} →
        ((Fin (n i) × Fin (n i)) × (Fin (n i) × Fin (n i))) → ℝ :=
    fun z e => Classical.choose (hpointi z.1 e)
  have hr : ∀ z e,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) (D i)
          (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
            (D i) z.1 e)) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) (D i)
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
              (D i) z.1 e)) then
          mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D i))
              (mckayWormaldSimpleGraphMultigraph
                (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
                  (D i) z.1 e))
              (fun _ : Fin (n i) => d) * (1 + r z e)
        else 0) := by
    intro z e
    exact (Classical.choose_spec (hpointi z.1 e)).1
  have hrBound : ∀ z e, |r z e| ≤ B := by
    intro z e
    have hpointBound := (Classical.choose_spec (hpointi z.1 e)).2
    have hscale :=
      mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph_collisionScale_le_six_mul
        (D i) z.1 e hg
    have hscale' :
        mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((D i) ⊔
                mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
                  (D i) z.1 e))
            (fun _ : Fin (n i) => d) ≤ 6 * q := by
      calc
        _ ≤ 6 * g * (g + ell) := by simpa [g, ell] using hscale
        _ = 6 * q := by
          dsimp [q]
          ring
    have hcardG :=
      mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph_edgeFinset_card_le_four
        (D i) z.1 e
    have hscaleReal :
        ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((D i) ⊔
              mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
                (D i) z.1 e))
          (fun _ : Fin (n i) => d) : ℝ) *
          (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
            (D i) z.1 e).edgeFinset.card : ℝ) ≤
        24 * (q : ℝ) := by
      have hscaleR :
          (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((D i) ⊔
                mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
                  (D i) z.1 e))
            (fun _ : Fin (n i) => d) : ℝ) ≤ (6 * q : ℝ) := by
        exact_mod_cast hscale'
      have hcardR :
          ((mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
            (D i) z.1 e).edgeFinset.card : ℝ) ≤ 4 := by
        exact_mod_cast hcardG
      have hcardRnonneg :
          0 ≤ ((mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
            (D i) z.1 e).edgeFinset.card : ℝ) := by
        exact_mod_cast Nat.zero_le _
      have hsixq : 0 ≤ (6 * (q : ℝ)) := by
        positivity
      calc
        _ ≤ (6 * (q : ℝ)) *
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
              (D i) z.1 e).edgeFinset.card :=
          mul_le_mul_of_nonneg_right hscaleR hcardRnonneg
        _ ≤ (6 * (q : ℝ)) * 4 :=
          mul_le_mul_of_nonneg_left hcardR hsixq
        _ = 24 * (q : ℝ) := by ring
    calc
      |r z e| ≤
          40 * ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((D i) ⊔
                mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
                  (D i) z.1 e))
            (fun _ : Fin (n i) => d) : ℝ) *
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
              (D i) z.1 e).edgeFinset.card : ℝ) /
            (M : ℝ) := by
        simpa [r, M, mul_assoc] using hpointBound
      _ ≤ 40 * (24 * (q : ℝ)) / (M : ℝ) := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hscaleReal (by norm_num)
        · exact le_of_lt hMreal
      _ = B := by
        dsimp [B]
        ring
  obtain ⟨R, hR, hRbound⟩ :=
    mckayWormaldDSwitchingReverseY3SupportedNonDiagonalFixedD_aggregate_exists_relativeError
      (D i) (weight i) hcleani r hr B hrBound hB
  refine ⟨R, hR, ?_⟩
  simpa [B, M, q, g, ell, mul_assoc] using hRbound


end
end
end Games.FeigeKilian
