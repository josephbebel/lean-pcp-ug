import Games.FeigeKilian.McKayWormald.SupportEdges.TwoIncidence

/-!
# McKay--Wormald: prescribed residual-graph probability

This file states Lemma 3.4 in the paper's form.  A fixed double-link graph `D` is
conditioned on, a simple residual graph `G` is prescribed, and the clean residual
carrier is counted after retaining the full `J ⊆ G` normalization.  The two-edge
reverse-`Y₃` carrier is a direct specialization of this statement after splitting
the endpoint pairs already supported by `D`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical Filter
open Asymptotics
open scoped BigOperators

/-- The clean residual graphs `S` (for the fixed double-link graph `D`) that contain every edge of
the prescribed simple graph `G`. -/
def mckayWormaldCleanResidualGraphWithPrescribedGraph {n d : ℕ}
    (D G : SimpleGraph (Fin n)) :=
  {S : mckayWormaldCleanResidualGraph (d := d) D //
    ∀ u v : Fin n, G.Adj u v → S.1.Adj u v}

noncomputable instance mckayWormaldCleanResidualGraphWithPrescribedGraphFintype
    {n d : ℕ} (D G : SimpleGraph (Fin n)) :
    Fintype (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G) := by
  classical
  unfold mckayWormaldCleanResidualGraphWithPrescribedGraph
  infer_instance

/-- The simple subgraphs `J ≤ G` of a prescribed graph; they index the partition of clean
residual graphs by their intersection `S ⊓ G`. -/
def mckayWormaldSimpleGraphSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {J : SimpleGraph (Fin n) // ∀ u v, J.Adj u v → G.Adj u v}

/-- `G` itself, as the top element of its simple subgraphs. -/
def mckayWormaldSimpleGraphSubgraph_top {n : ℕ} (G : SimpleGraph (Fin n)) :
    mckayWormaldSimpleGraphSubgraph G :=
  ⟨G, fun _ _ h => h⟩

noncomputable instance mckayWormaldSimpleGraphSubgraphFintype
    {n : ℕ} (G : SimpleGraph (Fin n)) :
    Fintype (mckayWormaldSimpleGraphSubgraph G) := by
  classical
  unfold mckayWormaldSimpleGraphSubgraph
  infer_instance

/-- The intersection `S ⊓ G` of a clean residual graph with the prescribed graph `G`. -/
def mckayWormaldCleanResidualGraph_intersection
    {n d : ℕ} (D G : SimpleGraph (Fin n))
    (S : mckayWormaldCleanResidualGraph (d := d) D) :
    mckayWormaldSimpleGraphSubgraph G :=
  ⟨S.1 ⊓ G, by
    intro u v huv
    exact (SimpleGraph.inf_adj S.1 G u v).mp huv |>.2⟩

/-- The clean residual graphs whose intersection with `G` is exactly `J`. -/
def mckayWormaldCleanResidualGraph_intersectionFiber
    {n d : ℕ} (D G : SimpleGraph (Fin n))
    (J : mckayWormaldSimpleGraphSubgraph G) :=
  {S : mckayWormaldCleanResidualGraph (d := d) D //
    mckayWormaldCleanResidualGraph_intersection D G S = J}

noncomputable instance mckayWormaldCleanResidualGraph_intersectionFiberFintype
    {n d : ℕ} (D G : SimpleGraph (Fin n))
    (J : mckayWormaldSimpleGraphSubgraph G) :
    Fintype (mckayWormaldCleanResidualGraph_intersectionFiber (d := d) D G J) := by
  classical
  unfold mckayWormaldCleanResidualGraph_intersectionFiber
  infer_instance

/-- Exact partition of the clean residual carrier by `J = S ∩ G`. -/
theorem mckayWormaldCleanResidualGraph_card_eq_sum_intersectionFiber_card
    {n d : ℕ} (D G : SimpleGraph (Fin n)) :
    Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) =
      ∑ J : mckayWormaldSimpleGraphSubgraph G,
        Fintype.card (mckayWormaldCleanResidualGraph_intersectionFiber (d := d) D G J) := by
  let f := mckayWormaldCleanResidualGraph_intersection (d := d) D G
  have hcard := Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
  rw [hcard, Fintype.card_sigma]
  rfl

/-- The prescribed residual carrier is the full-intersection fibre. -/
theorem mckayWormaldCleanResidualGraphWithPrescribedGraph_card_eq_fullIntersectionFiber_card
    {n d : ℕ} (D G : SimpleGraph (Fin n)) :
    Fintype.card (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G) =
      Fintype.card (mckayWormaldCleanResidualGraph_intersectionFiber (d := d) D G
        (mckayWormaldSimpleGraphSubgraph_top G)) := by
  let e :
      mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G ≃
        mckayWormaldCleanResidualGraph_intersectionFiber (d := d) D G
          (mckayWormaldSimpleGraphSubgraph_top G) :=
    { toFun := fun S =>
        ⟨S.1, by
          apply Subtype.ext
          apply SimpleGraph.ext
          funext u v
          change (S.1.1 ⊓ G).Adj u v = G.Adj u v
          rw [SimpleGraph.inf_adj]
          apply propext
          constructor
          · intro h
            exact h.2
          · intro h
            exact ⟨S.2 u v h, h⟩⟩
      invFun := fun S =>
        ⟨S.1, by
          intro u v hG
          have hEq := congrArg
            (fun K : mckayWormaldSimpleGraphSubgraph G => K.1.Adj u v) S.2
          change (S.1.1 ⊓ G).Adj u v = G.Adj u v at hEq
          have hInt : (S.1.1 ⊓ G).Adj u v := by
            rw [hEq]
            exact hG
          exact (SimpleGraph.inf_adj S.1.1 G u v).mp hInt |>.1⟩
      left_inv := by
        intro S
        rfl
      right_inv := by
        intro S
        rfl }
  exact Fintype.card_congr e

/-- A graph-class member with prescribed `D` and `J` has the residual profile `2D + S`. -/
theorem mckayWormaldGraphClass_prescribedGraph_profile
    {n d : ℕ} (D G J : SimpleGraph (Fin n))
    (hDG : Disjoint D G)
    (hJG : ∀ u v, J.Adj u v → G.Adj u v)
    (p : mckayWormaldGraphClass
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
      (mckayWormaldMultigraphAdd
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph J))
      (fun _ : Fin n => d)) :
    ∀ u v : Fin n,
      mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v =
        if D.Adj u v then 2 else
          if (mckayWormaldSingleLinkGraph
            (mckayWormaldConstantDegreePairing p.1)).Adj u v then 1 else 0 := by
  let q := mckayWormaldConstantDegreePairing p.1
  let S := mckayWormaldSingleLinkGraph q
  have hnotDG : ∀ ⦃u v : Fin n⦄, D.Adj u v → ¬ G.Adj u v := by
    intro u v hD hG
    have hdisjoint : Disjoint D.edgeSet G.edgeSet :=
      SimpleGraph.disjoint_edgeSet.mpr hDG
    exact (Set.disjoint_left.mp hdisjoint
      ((SimpleGraph.mem_edgeSet D).mpr hD))
      ((SimpleGraph.mem_edgeSet G).mpr hG)
  have hnotDJ : ∀ ⦃u v : Fin n⦄, D.Adj u v → ¬ J.Adj u v := by
    intro u v hD hJ
    exact hnotDG hD (hJG u v hJ)
  have hLofD : ∀ ⦃u v : Fin n⦄, D.Adj u v →
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G)).Adj u v := by
    intro u v hD
    change u = v ∨ (D ⊔ G).Adj u v
    exact Or.inr (by rw [SimpleGraph.sup_adj]; exact Or.inl hD)
  have hLofG : ∀ ⦃u v : Fin n⦄, G.Adj u v →
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G)).Adj u v := by
    intro u v hG
    change u = v ∨ (D ⊔ G).Adj u v
    exact Or.inr (by rw [SimpleGraph.sup_adj]; exact Or.inr hG)
  intro u v
  change mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v =
    if D.Adj u v then 2 else if S.Adj u v then 1 else 0
  have hcellq : pairingCellMultiplicity q u v =
      mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v := by
    dsimp [q]
    exact (mckayWormaldConstantDegreeCellMultiplicity_eq p.1 u v).symm
  by_cases hD : D.Adj u v
  · have hreq := p.2.1 u v (hLofD hD)
    have hne : u ≠ v := D.ne_of_adj hD
    have hcell : mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 2 := by
      rw [hreq]
      simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
        mckayWormaldDoubleProfileMultigraph, mckayWormaldSimpleGraphMultigraph,
        hD, hnotDJ hD, hne]
    have hS : ¬ S.Adj u v := by
      have hpair : pairingCellMultiplicity q u v = 2 := hcellq.trans hcell
      have hSiff : S.Adj u v ↔ u ≠ v ∧ pairingCellMultiplicity q u v = 1 := by
        simpa [S] using (mckayWormaldSingleLinkGraph_adj_iff q u v)
      exact fun h => by
        have := (hSiff.mp h).2
        omega
    rw [ite_eq_left hD]
    exact hcell
  · by_cases hG : G.Adj u v
    · have hreq := p.2.1 u v (hLofG hG)
      have hne : u ≠ v := G.ne_of_adj hG
      by_cases hJ : J.Adj u v
      · have hcell : mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 1 := by
          rw [hreq]
          simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
            mckayWormaldDoubleProfileMultigraph, mckayWormaldSimpleGraphMultigraph,
            hD, hJ, hne]
        have hS : S.Adj u v := by
          have hpair : pairingCellMultiplicity q u v = 1 := hcellq.trans hcell
          have hSiff : S.Adj u v ↔ u ≠ v ∧ pairingCellMultiplicity q u v = 1 := by
            simpa [S] using (mckayWormaldSingleLinkGraph_adj_iff q u v)
          exact hSiff.mpr ⟨hne, hpair⟩
        rw [ite_eq_right hD, ite_eq_left hS]
        exact hcell
      · have hcell : mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 0 := by
          rw [hreq]
          simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
            mckayWormaldDoubleProfileMultigraph, mckayWormaldSimpleGraphMultigraph,
            hD, hJ, hne]
        have hS : ¬ S.Adj u v := by
          have hpair : pairingCellMultiplicity q u v = 0 := hcellq.trans hcell
          have hSiff : S.Adj u v ↔ u ≠ v ∧ pairingCellMultiplicity q u v = 1 := by
            simpa [S] using (mckayWormaldSingleLinkGraph_adj_iff q u v)
          exact fun h => by
            have := (hSiff.mp h).2
            omega
        rw [ite_eq_right hD, ite_eq_right hS]
        exact hcell
    · by_cases huv : u = v
      · subst v
        have hreq := p.2.1 u u (by
          change u = u ∨ (D ⊔ G).Adj u u
          exact Or.inl rfl)
        have hcell : mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u u = 0 := by
          rw [hreq]
          simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
            mckayWormaldDoubleProfileMultigraph, mckayWormaldSimpleGraphMultigraph]
        have hS : ¬ S.Adj u u := S.loopless.irrefl u
        rw [ite_eq_right hD, ite_eq_right hS]
        exact hcell
      · have hL : ¬ (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G)).Adj u v := by
          intro hL
          change u = v ∨ (D ⊔ G).Adj u v at hL
          rcases hL with rfl | hL
          · exact huv rfl
          · rw [SimpleGraph.sup_adj] at hL
            rcases hL with hD' | hG'
            · exact hD hD'
            · exact hG hG'
        have hle := p.2.2 u v hL
        have hSiff : S.Adj u v ↔ u ≠ v ∧
            pairingCellMultiplicity q u v = 1 := by
          simpa [S] using (mckayWormaldSingleLinkGraph_adj_iff q u v)
        by_cases hS : S.Adj u v
        · have hone : mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 1 := by
            rw [← hcellq]
            exact (hSiff.mp hS).2
          rw [ite_eq_right hD, ite_eq_left hS]
          exact hone
        · have hneone : pairingCellMultiplicity q u v ≠ 1 := by
            intro hone
            apply hS
            exact hSiff.mpr ⟨huv, hone⟩
          have hzero : mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 0 := by
            rw [← hcellq]
            omega
          rw [ite_eq_right hD, ite_eq_right hS]
          exact hzero

/-- The clean residual graph of a member of the prescribed graph class: the single-link graph of
its constant-degree pairing. -/
noncomputable def mckayWormaldGraphClass_prescribedGraph_cleanResidual
    {n d : ℕ} (D G J : SimpleGraph (Fin n))
    (hDG : Disjoint D G)
    (hJG : ∀ u v, J.Adj u v → G.Adj u v)
    (p : mckayWormaldGraphClass
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
      (mckayWormaldMultigraphAdd
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph J))
      (fun _ : Fin n => d)) :
    mckayWormaldCleanResidualGraph (d := d) D := by
  let q := mckayWormaldConstantDegreePairing p.1
  let S := mckayWormaldSingleLinkGraph q
  have hcellq : ∀ u v : Fin n,
      pairingCellMultiplicity q u v =
        mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v := by
    intro u v
    exact (mckayWormaldConstantDegreeCellMultiplicity_eq p.1 u v).symm
  have hprofile : ∀ u v : Fin n,
      pairingCellMultiplicity q u v =
        if D.Adj u v then 2 else if S.Adj u v then 1 else 0 := by
    intro u v
    exact (hcellq u v).trans (mckayWormaldGraphClass_prescribedGraph_profile
      D G J hDG hJG p u v)
  have hbound : ∀ u v : Fin n, pairingCellMultiplicity q u v ≤ 2 := by
    intro u v
    rw [hprofile u v]
    split_ifs <;> omega
  have htruncated : mckayWormaldTruncated q := by
    constructor
    · intro v
      exact hbound v v
    · intro u v huv
      exact (hbound u v).trans (by omega)
  have hdiag : ∀ v : Fin n, pairingCellMultiplicity q v v = 0 := by
    intro v
    rw [hprofile v v]
    simp [S]
  have hloop : mckayWormaldLoopPairCount q = 0 := by
    change (mckayWormaldLoopPairFinset q).card = 0
    apply Finset.card_eq_zero.mpr
    rw [mckayWormaldLoopPairFinset, Finset.filter_eq_empty_iff]
    intro x hx hcond
    rcases x with ⟨v, iport⟩
    have hcell : pairingCellFiber q v v := ⟨iport, hcond.1⟩
    have hcard : Fintype.card (pairingCellFiber q v v) = 0 := by
      exact hdiag v
    exact (Fintype.card_eq_zero_iff.mp hcard).false hcell
  have htriple : mckayWormaldTripleLinkCount q = 0 := by
    change (mckayWormaldTripleLinkFinset q).card = 0
    apply Finset.card_eq_zero.mpr
    rw [mckayWormaldTripleLinkFinset, Finset.filter_eq_empty_iff]
    intro uv huv hcond
    have hm := hbound uv.1 uv.2
    have hthree : pairingCellMultiplicity q uv.1 uv.2 = 3 := hcond.2
    omega
  have hDgraph : mckayWormaldDoubleLinkGraph q = D := by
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
  have hdisjoint : Disjoint D S := by
    rw [← hDgraph]
    simpa [S] using mckayWormaldDoubleLinkGraph_disjoint_singleLinkGraph q
  have hdegree : ∀ v : Fin n, S.degree v + 2 * D.degree v = d := by
    intro v
    have hSdegree : S.degree v = mckayWormaldSingleLinkCellDegree q v := by
      dsimp [S]
      exact mckayWormaldSingleLinkGraph_degree_eq_cellDegree q v
    have hDdegree : D.degree v = mckayWormaldDoubleLinkCellDegree q v := by
      calc
        D.degree v = (mckayWormaldDoubleLinkGraph q).degree v := by
          rw [hDgraph]
        _ = mckayWormaldDoubleLinkCellDegree q v :=
          mckayWormaldDoubleLinkGraph_degree_eq_cellDegree q v
    rw [hSdegree, hDdegree]
    exact mckayWormald_cleanSingleLinkCellDegree_add_two_mul_doubleLinkCellDegree_eq
      htruncated hloop htriple v
  exact ⟨S, hdisjoint, hdegree⟩

/-- The prescribed graph class for `J ≤ G` (support `D ⊔ G`, profile `2D + J`) is equivalent to the
pairs `(S, p)` of a clean residual graph `S` with `S ⊓ G = J` and a member `p` of the graph class
of the complete support graph with the fixed profile determined by `D` and `S`. -/
noncomputable def mckayWormaldGraphClass_prescribedGraph_intersectionFiberEquiv
    {n d : ℕ} (D G : SimpleGraph (Fin n))
    (J : mckayWormaldSimpleGraphSubgraph G)
    (hDG : Disjoint D G) :
    mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (mckayWormaldMultigraphAdd
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph J.1))
        (fun _ : Fin n => d) ≃
      Σ S : mckayWormaldCleanResidualGraph_intersectionFiber
          (d := d) D G J,
        mckayWormaldGraphClass
          (mckayWormaldCompleteSupportGraph n)
          (mckayWormaldFixedProfileMultigraph D S.1.1)
          (fun _ : Fin n => d) := by
  let toFun :
      mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (mckayWormaldMultigraphAdd
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph J.1))
          (fun _ : Fin n => d) →
        Σ S : mckayWormaldCleanResidualGraph_intersectionFiber
            (d := d) D G J,
          mckayWormaldGraphClass
            (mckayWormaldCompleteSupportGraph n)
            (mckayWormaldFixedProfileMultigraph D S.1.1)
            (fun _ : Fin n => d) :=
    fun p => by
      let q := mckayWormaldConstantDegreePairing p.1
      let S := mckayWormaldSingleLinkGraph q
      let R := mckayWormaldGraphClass_prescribedGraph_cleanResidual
        D G J.1 hDG J.2 p
      have hSres : R.1 = S := by
        rfl
      have hcellq : ∀ u v : Fin n,
          pairingCellMultiplicity q u v =
            mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v := by
        intro u v
        exact (mckayWormaldConstantDegreeCellMultiplicity_eq p.1 u v).symm
      have hprofileCell : ∀ u v : Fin n,
          mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v =
            if D.Adj u v then 2 else if S.Adj u v then 1 else 0 := by
        intro u v
        simpa [q, S] using
          mckayWormaldGraphClass_prescribedGraph_profile
            D G J.1 hDG J.2 p u v
      have hS_on_G : ∀ u v : Fin n, G.Adj u v →
          (S.Adj u v ↔ J.1.Adj u v) := by
        intro u v hG
        have hD : ¬ D.Adj u v := by
          intro hD
          exact (Set.disjoint_left.mp (SimpleGraph.disjoint_edgeSet.mpr hDG)
            ((SimpleGraph.mem_edgeSet D).mpr hD))
            ((SimpleGraph.mem_edgeSet G).mpr hG)
        have hne : u ≠ v := G.ne_of_adj hG
        have hp := p.2.1 u v (by
          change u = v ∨ (D ⊔ G).Adj u v
          exact Or.inr (by
            rw [SimpleGraph.sup_adj]
            exact Or.inr hG))
        constructor
        · intro hS
          have hcell : mckayWormaldCellMultiplicity
              (fun _ : Fin n => d) p.1 u v = 1 := by
            rw [hprofileCell u v]
            simp [hD, hS]
          have hreq : mckayWormaldRequiredCellMultiplicity
              (mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSimpleGraphMultigraph J.1)) u v = 1 :=
            hp.symm.trans hcell
          by_cases hJ : J.1.Adj u v
          · exact hJ
          · exfalso
            have hzero : mckayWormaldRequiredCellMultiplicity
                (mckayWormaldMultigraphAdd
                  (mckayWormaldDoubleProfileMultigraph D)
                  (mckayWormaldSimpleGraphMultigraph J.1)) u v = 0 := by
              simp [mckayWormaldRequiredCellMultiplicity,
                mckayWormaldMultigraphAdd,
                mckayWormaldDoubleProfileMultigraph,
                mckayWormaldSimpleGraphMultigraph, hD, hJ, hne]
            omega
        · intro hJ
          have hreq : mckayWormaldRequiredCellMultiplicity
              (mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSimpleGraphMultigraph J.1)) u v = 1 := by
            simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd,
              mckayWormaldDoubleProfileMultigraph,
              mckayWormaldSimpleGraphMultigraph, hD, hJ, hne]
          have hcell : mckayWormaldCellMultiplicity
              (fun _ : Fin n => d) p.1 u v = 1 := hp.trans hreq
          have hpair : pairingCellMultiplicity q u v = 1 :=
            (hcellq u v).trans hcell
          have hS' : S.Adj u v := by
            simpa [S] using
              (mckayWormaldSingleLinkGraph_adj_iff q u v).mpr ⟨hne, hpair⟩
          exact hS'
      have hintersection :
          mckayWormaldCleanResidualGraph_intersection D G R = J := by
        apply Subtype.ext
        apply SimpleGraph.ext
        funext u v
        apply propext
        change (R.1 ⊓ G).Adj u v ↔ J.1.Adj u v
        rw [hSres, SimpleGraph.inf_adj]
        constructor
        · intro h
          exact (hS_on_G u v h.2).mp h.1
        · intro hJ
          exact ⟨(hS_on_G u v (J.2 u v hJ)).mpr hJ, J.2 u v hJ⟩
      have hfixedReq : ∀ u v : Fin n,
          (if D.Adj u v then 2 else if S.Adj u v then 1 else 0) =
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldFixedProfileMultigraph D S) u v := by
        intro u v
        by_cases huv : u = v
        · subst v
          simp [mckayWormaldFixedProfileMultigraph,
            mckayWormaldRequiredCellMultiplicity]
        · simp [mckayWormaldFixedProfileMultigraph,
            mckayWormaldRequiredCellMultiplicity, huv]
      have hclass :
          mckayWormaldGraphClass
            (mckayWormaldCompleteSupportGraph n)
            (mckayWormaldFixedProfileMultigraph D S)
            (fun _ : Fin n => d) := by
        refine ⟨p.1, ?_⟩
        constructor
        · intro u v huv
          exact (hprofileCell u v).trans (hfixedReq u v)
        · intro u v huv
          exact huv.elim (by trivial)
      have hclassR :
          mckayWormaldGraphClass
            (mckayWormaldCompleteSupportGraph n)
            (mckayWormaldFixedProfileMultigraph D R.1)
            (fun _ : Fin n => d) := by
        rw [hSres]
        exact hclass
      exact ⟨⟨R, hintersection⟩, hclassR⟩
  let invFun :
      (Σ S : mckayWormaldCleanResidualGraph_intersectionFiber
          (d := d) D G J,
        mckayWormaldGraphClass
          (mckayWormaldCompleteSupportGraph n)
          (mckayWormaldFixedProfileMultigraph D S.1.1)
          (fun _ : Fin n => d)) →
        mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (mckayWormaldMultigraphAdd
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph J.1))
          (fun _ : Fin n => d) :=
    fun z => by
      rcases z with ⟨⟨S, hSJ⟩, p⟩
      have hS_on_G : ∀ u v : Fin n, G.Adj u v →
          (S.1.Adj u v ↔ J.1.Adj u v) := by
        intro u v hG
        have hEq := congrArg
          (fun K : mckayWormaldSimpleGraphSubgraph G => K.1.Adj u v) hSJ
        change (S.1 ⊓ G).Adj u v = J.1.Adj u v at hEq
        constructor
        · intro hS
          have hInt : (S.1 ⊓ G).Adj u v :=
            (SimpleGraph.inf_adj S.1 G u v).mpr ⟨hS, hG⟩
          rw [hEq] at hInt
          exact hInt
        · intro hJ
          have hInt : (S.1 ⊓ G).Adj u v := by
            rw [hEq]
            exact hJ
          exact (SimpleGraph.inf_adj S.1 G u v).mp hInt |>.1
      have hreq_eq : ∀ u v : Fin n,
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G)).Adj u v →
          (mckayWormaldRequiredCellMultiplicity
            (mckayWormaldFixedProfileMultigraph D S.1) u v) =
          mckayWormaldRequiredCellMultiplicity
            (mckayWormaldMultigraphAdd
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph J.1)) u v := by
        intro u v hL
        by_cases huv : u = v
        · subst v
          simp [mckayWormaldFixedProfileMultigraph,
            mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd,
            mckayWormaldDoubleProfileMultigraph,
            mckayWormaldSimpleGraphMultigraph]
        · change u = v ∨ (D ⊔ G).Adj u v at hL
          rcases hL with hEq | hSup
          · exact (huv hEq).elim
          · rw [SimpleGraph.sup_adj] at hSup
            rcases hSup with hD | hG
            · have hJnot : ¬ J.1.Adj u v := by
                intro hJ
                have hG' := J.2 u v hJ
                exact (Set.disjoint_left.mp (SimpleGraph.disjoint_edgeSet.mpr hDG)
                  ((SimpleGraph.mem_edgeSet D).mpr hD))
                  ((SimpleGraph.mem_edgeSet G).mpr hG')
              simp [mckayWormaldFixedProfileMultigraph,
                mckayWormaldRequiredCellMultiplicity,
                mckayWormaldMultigraphAdd,
                mckayWormaldDoubleProfileMultigraph,
                mckayWormaldSimpleGraphMultigraph, hD, hJnot, huv]
            · have hDnot : ¬ D.Adj u v := by
                intro hD
                exact (Set.disjoint_left.mp
                  (SimpleGraph.disjoint_edgeSet.mpr hDG)
                  ((SimpleGraph.mem_edgeSet D).mpr hD))
                  ((SimpleGraph.mem_edgeSet G).mpr hG)
              by_cases hS : S.1.Adj u v
              · have hJ := (hS_on_G u v hG).mp hS
                simp [mckayWormaldFixedProfileMultigraph,
                  mckayWormaldRequiredCellMultiplicity,
                  mckayWormaldMultigraphAdd,
                  mckayWormaldDoubleProfileMultigraph,
                  mckayWormaldSimpleGraphMultigraph, hDnot, hS, hJ, huv]
              · have hJ : ¬ J.1.Adj u v := by
                  intro hJ
                  exact hS ((hS_on_G u v hG).mpr hJ)
                simp [mckayWormaldFixedProfileMultigraph,
                  mckayWormaldRequiredCellMultiplicity,
                  mckayWormaldMultigraphAdd,
                  mckayWormaldDoubleProfileMultigraph,
                  mckayWormaldSimpleGraphMultigraph, hDnot, hS, hJ, huv]
      refine ⟨p.1, ?_⟩
      constructor
      · intro u v hL
        calc
          mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v =
              mckayWormaldRequiredCellMultiplicity
                (mckayWormaldFixedProfileMultigraph D S.1) u v :=
            p.2.1 u v (by trivial)
          _ = mckayWormaldRequiredCellMultiplicity
              (mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSimpleGraphMultigraph J.1)) u v :=
            hreq_eq u v hL
      · intro u v hL
        have hne : u ≠ v := by
          intro huv
          apply hL
          change u = v ∨ (D ⊔ G).Adj u v
          exact Or.inl huv
        have hD : ¬ D.Adj u v := by
          intro hD
          apply hL
          change u = v ∨ (D ⊔ G).Adj u v
          exact Or.inr (by
            rw [SimpleGraph.sup_adj]
            exact Or.inl hD)
        rw [p.2.1 u v (by trivial)]
        simp [mckayWormaldFixedProfileMultigraph,
          mckayWormaldRequiredCellMultiplicity, hD, hne]
        split_ifs <;> omega
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := ?_
      right_inv := ?_ }
  · intro p
    simp only [toFun, invFun]
    apply Subtype.ext
    rfl
  · rintro ⟨⟨S, hSJ⟩, p⟩
    have hSgraph : mckayWormaldSingleLinkGraph
        (mckayWormaldConstantDegreePairing p.1) = S.1 := by
      apply SimpleGraph.ext
      funext u v
      apply propext
      rw [mckayWormaldSingleLinkGraph_adj_iff]
      constructor
      · rintro ⟨hne, hone⟩
        have hcell : mckayWormaldCellMultiplicity (fun _ : Fin n => d)
            p.1 u v = 1 := by
          exact (mckayWormaldConstantDegreeCellMultiplicity_eq p.1 u v).trans hone
        have hreq := p.2.1 u v (by trivial)
        rw [hreq] at hcell
        by_cases hD : D.Adj u v
        · simp [mckayWormaldFixedProfileMultigraph,
            mckayWormaldRequiredCellMultiplicity, hD, hne] at hcell
        · by_cases hS : S.1.Adj u v
          · exact hS
          · simp [mckayWormaldFixedProfileMultigraph,
              mckayWormaldRequiredCellMultiplicity, hD, hS, hne] at hcell
      · intro hS
        have hD : ¬ D.Adj u v := by
          intro hD
          exact (Set.disjoint_left.mp
            (SimpleGraph.disjoint_edgeSet.mpr S.2.1)
            ((SimpleGraph.mem_edgeSet D).mpr hD))
            ((SimpleGraph.mem_edgeSet S.1).mpr hS)
        have hne : u ≠ v := S.1.ne_of_adj hS
        refine ⟨hne, ?_⟩
        calc
          pairingCellMultiplicity (mckayWormaldConstantDegreePairing p.1) u v =
              mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v :=
            (mckayWormaldConstantDegreeCellMultiplicity_eq p.1 u v).symm
          _ = 1 := by
            rw [p.2.1 u v (by trivial)]
            simp [mckayWormaldFixedProfileMultigraph,
              mckayWormaldRequiredCellMultiplicity, hD, hS, hne]
    let p' := invFun (⟨⟨S, hSJ⟩, p⟩)
    have hcleanGraph :
        (mckayWormaldGraphClass_prescribedGraph_cleanResidual
          D G J.1 hDG J.2 p').1 = S.1 := by
      change mckayWormaldSingleLinkGraph
          (mckayWormaldConstantDegreePairing p.1) = S.1
      exact hSgraph
    have hprofileGraph :
        mckayWormaldFixedProfileMultigraph D
            (mckayWormaldGraphClass_prescribedGraph_cleanResidual
              D G J.1 hDG J.2 p').1 =
          mckayWormaldFixedProfileMultigraph D S.1 :=
      congrArg (mckayWormaldFixedProfileMultigraph D) hcleanGraph
    change toFun p' = ⟨⟨S, hSJ⟩, p⟩
    simp only [toFun]
    apply Sigma.ext
    · apply Subtype.ext
      apply Subtype.ext
      exact hcleanGraph
    · apply (Subtype.heq_iff_coe_eq ?_).2
      · apply Subtype.ext
        rfl
      · intro r
        simp only [hprofileGraph]
/-- Cardinal form of the fixed-intersection graph-class reindex. -/
theorem mckayWormaldGraphClass_prescribedGraph_card_eq_sum_intersectionFiber_card
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D G : SimpleGraph (Fin n))
    (J : mckayWormaldSimpleGraphSubgraph G)
    (hDG : Disjoint D G)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0) :
    Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (mckayWormaldMultigraphAdd
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph J.1))
          (fun _ : Fin n => d)) =
      ∑ S : mckayWormaldCleanResidualGraph_intersectionFiber
          (d := d) D G J,
        Fintype.card
          (mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) := by
  let e :=
    (mckayWormaldGraphClass_prescribedGraph_intersectionFiberEquiv
      D G J hDG).trans
      (Equiv.sigmaCongrRight (fun S =>
        mckayWormaldGraphClass_fixedProfileEquiv
          i D S.1.1 hiell hidouble hit S.1.2.1))
  have hcard := Fintype.card_congr e
  simpa only [Fintype.card_sigma] using hcard

/-- The fixed-profile completion factor is constant on every residual intersection fibre. -/
theorem mckayWormaldGraphClass_prescribedGraph_card_mul_colorFactor_eq_intersectionFiber_card_mul_factorial_pow
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D G : SimpleGraph (Fin n))
    (J : mckayWormaldSimpleGraphSubgraph G)
    (hDG : Disjoint D G)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0) :
    Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (mckayWormaldMultigraphAdd
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph J.1))
          (fun _ : Fin n => d)) *
        2 ^ D.edgeFinset.card =
      Fintype.card
          (mckayWormaldCleanResidualGraph_intersectionFiber
            (d := d) D G J) *
        (Nat.factorial d) ^ n := by
  rw [mckayWormaldGraphClass_prescribedGraph_card_eq_sum_intersectionFiber_card
    i D G J hDG hiell hidouble hit, Finset.sum_mul]
  calc
    (∑ S : mckayWormaldCleanResidualGraph_intersectionFiber
        (d := d) D G J,
      Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) *
        2 ^ D.edgeFinset.card) =
        ∑ _S : mckayWormaldCleanResidualGraph_intersectionFiber
          (d := d) D G J, (Nat.factorial d) ^ n := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDoubleLinkSingleLinkFiber_card_mul_colorFactor_eq_factorial_pow
        i D S.1.1 hiell hidouble hit S.1.2.1 S.1.2.2
    _ = Fintype.card
          (mckayWormaldCleanResidualGraph_intersectionFiber
            (d := d) D G J) *
        (Nat.factorial d) ^ n := by
      simp

/-- The fixed-`D` probability that a clean residual graph contains `G` is the graph-class odds
ratio for `J = G`, normalized by the sum of the graph-class counts over all `J ≤ G`: the
cross-multiplied identity between the prescribed carrier, that sum, the `J = G` class and the clean
carrier. -/
theorem mckayWormaldCleanResidualGraphWithPrescribedGraph_card_mul_graphClassSum_eq_graphClassTop_card_mul_cleanResidualGraph
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D G : SimpleGraph (Fin n))
    (hDG : Disjoint D G)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0) :
    Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G) *
        (∑ J : mckayWormaldSimpleGraphSubgraph G,
          Fintype.card
            (mckayWormaldGraphClass
              (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
              (mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSimpleGraphMultigraph J.1))
              (fun _ : Fin n => d))) =
      Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (mckayWormaldMultigraphAdd
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph G))
          (fun _ : Fin n => d)) *
        Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
  let Jtop := mckayWormaldSimpleGraphSubgraph_top G
  let A := 2 ^ D.edgeFinset.card
  let B := (Nat.factorial d) ^ n
  let C : mckayWormaldSimpleGraphSubgraph G → ℕ := fun J =>
    Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (mckayWormaldMultigraphAdd
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph J.1))
        (fun _ : Fin n => d))
  let F : mckayWormaldSimpleGraphSubgraph G → ℕ := fun J =>
    Fintype.card
      (mckayWormaldCleanResidualGraph_intersectionFiber (d := d) D G J)
  have hcomp (J : mckayWormaldSimpleGraphSubgraph G) :
      C J * A = F J * B := by
    dsimp [C, F, A, B]
    exact mckayWormaldGraphClass_prescribedGraph_card_mul_colorFactor_eq_intersectionFiber_card_mul_factorial_pow
      i D G J hDG hiell hidouble hit
  have hsum :
      (∑ J : mckayWormaldSimpleGraphSubgraph G, C J) * A =
        Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) * B := by
    calc
      (∑ J : mckayWormaldSimpleGraphSubgraph G, C J) * A =
          ∑ J : mckayWormaldSimpleGraphSubgraph G, C J * A := by
        rw [Finset.sum_mul]
      _ = ∑ J : mckayWormaldSimpleGraphSubgraph G, F J * B := by
        apply Finset.sum_congr rfl
        intro J hJ
        exact hcomp J
      _ = (∑ J : mckayWormaldSimpleGraphSubgraph G, F J) * B := by
        rw [Finset.sum_mul]
      _ = Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) * B := by
        dsimp [F]
        rw [← mckayWormaldCleanResidualGraph_card_eq_sum_intersectionFiber_card D G]
  have htop := hcomp Jtop
  have hprescribed :
      Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G) =
        F Jtop := by
    dsimp [F, Jtop]
    exact mckayWormaldCleanResidualGraphWithPrescribedGraph_card_eq_fullIntersectionFiber_card
      D G
  have hcross :
      F Jtop * (∑ J : mckayWormaldSimpleGraphSubgraph G, C J) =
        C Jtop * Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
    apply Nat.mul_right_cancel (show 0 < A by dsimp [A]; positivity)
    calc
      (F Jtop * (∑ J : mckayWormaldSimpleGraphSubgraph G, C J)) * A =
          F Jtop * ((∑ J : mckayWormaldSimpleGraphSubgraph G, C J) * A) := by ring
      _ = F Jtop *
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) * B) := by
        rw [hsum]
      _ = (F Jtop * B) *
          Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by ring
      _ = (C Jtop * A) *
          Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
        rw [← htop]
      _ = (C Jtop * Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D)) * A := by ring
  rw [← hprescribed] at hcross
  simpa [C, Jtop, mckayWormaldSimpleGraphSubgraph_top] using hcross

/-- The degree and edge counts of the simple residual profile. -/
theorem mckayWormaldSimpleGraphMultigraph_degree_eq
    {n : ℕ} (J : SimpleGraph (Fin n)) (v : Fin n) :
    mckayWormaldMultigraphDegree
        (mckayWormaldSimpleGraphMultigraph J) v = J.degree v := by
  change 2 * (if J.Adj v v then 1 else 0) +
      ∑ u ∈ (Finset.univ.erase v), (if J.Adj v u then 1 else 0) = J.degree v
  have hdiag : (if J.Adj v v then 1 else 0) = 0 := by simp
  rw [hdiag, mul_zero, zero_add]
  rw [← Finset.sum_filter]
  have hfilter :
      (Finset.univ.erase v).filter (J.Adj v) =
        (Finset.univ : Finset (Fin n)).filter (J.Adj v) := by
    rw [Finset.filter_erase, Finset.erase_eq_self]
    simp
  rw [hfilter]
  simp [SimpleGraph.degree, SimpleGraph.neighborFinset]

theorem mckayWormaldSimpleGraphMultigraph_loopCount_eq_zero
    {n : ℕ} (J : SimpleGraph (Fin n)) :
    mckayWormaldMultigraphLoopCount
        (mckayWormaldSimpleGraphMultigraph J) = 0 := by
  change ∑ v : Fin n, (if J.Adj v v then 1 else 0) = 0
  apply Finset.sum_eq_zero
  intro v hv
  simp

theorem mckayWormaldSimpleGraphMultigraph_edgeCount_eq
    {n : ℕ} (J : SimpleGraph (Fin n)) :
    mckayWormaldMultigraphEdgeCount
        (mckayWormaldSimpleGraphMultigraph J) = J.edgeFinset.card := by
  change
    (∑ v : Fin n, (if J.Adj v v then 1 else 0)) +
        ∑ u : Fin n, ∑ v ∈ Finset.Ioi u,
          (if J.Adj u v then 1 else 0) =
      J.edgeFinset.card
  have hloop :
      (∑ v : Fin n, (if J.Adj v v then 1 else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    simp
  rw [hloop]
  let f : Fin n → Fin n → ℕ := fun u v =>
    if J.Adj u v then 1 else 0
  have hrow (v : Fin n) :
      (∑ u ∈ (Finset.univ.erase v), f v u) = J.degree v := by
    have herase := Finset.sum_erase_add
      (Finset.univ : Finset (Fin n)) (f v) (Finset.mem_univ v)
    have hloop' : f v v = 0 := by
      simp [f]
    have hdeg := J.degree_eq_sum_if_adj (R := ℕ) v
    dsimp [f] at herase hloop' hdeg ⊢
    rw [hloop'] at herase
    calc
      (∑ u ∈ (Finset.univ.erase v), if J.Adj v u then 1 else 0) =
          (∑ u ∈ (Finset.univ.erase v), if J.Adj v u then 1 else 0) + 0 := by
            simp
      _ = ∑ u : Fin n, if J.Adj v u then 1 else 0 := herase
      _ = J.degree v := hdeg.symm
  have hoffdiag :
      (∑ v : Fin n, ∑ u ∈ (Finset.univ.erase v), f v u) =
        2 * J.edgeFinset.card := by
    calc
      (∑ v : Fin n, ∑ u ∈ (Finset.univ.erase v), f v u) =
          ∑ v : Fin n, J.degree v := by
            apply Finset.sum_congr rfl
            intro v hv
            exact hrow v
      _ = 2 * J.edgeFinset.card := J.sum_degrees_eq_twice_card_edges
  have hsym : ∀ u v, f u v = f v u := by
    intro u v
    simp [f, J.adj_comm]
  have hnonloop := nonloopCellPair_offdiag_sum_eq_two_mul f hsym
  rw [nonloopCellPair_sum_eq_nested] at hnonloop
  have hdouble :
      2 * (∑ u : Fin n, ∑ v ∈ Finset.Ioi u, f u v) =
        2 * J.edgeFinset.card := by
    calc
      2 * (∑ u : Fin n, ∑ v ∈ Finset.Ioi u, f u v) =
          ∑ v : Fin n, ∑ u ∈ (Finset.univ.erase v), f v u :=
        hnonloop.symm
      _ = 2 * J.edgeFinset.card := hoffdiag
  have hupper :
      (∑ u : Fin n, ∑ v ∈ Finset.Ioi u,
        (if J.Adj u v then 1 else 0)) = J.edgeFinset.card := by
    dsimp [f] at hdouble
    omega
  simpa only [zero_add] using hupper

/-- A simple residual profile has no multiplicity correction when it is disjoint from `D`. -/
theorem mckayWormaldAddedMultiplicityFactor_doubleProfile_simpleGraph_eq_one
    {n : ℕ} (D J : SimpleGraph (Fin n)) (hDJ : Disjoint D J) :
    mckayWormaldAddedMultiplicityFactor
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph J) = 1 := by
  have hDnot : ∀ ⦃u v : Fin n⦄, J.Adj u v → ¬ D.Adj u v := by
    intro u v hJ hD
    exact (Set.disjoint_left.mp (SimpleGraph.disjoint_edgeSet.mpr hDJ)
      ((SimpleGraph.mem_edgeSet D).mpr hD))
      ((SimpleGraph.mem_edgeSet J).mpr hJ)
  have hdiag (v : Fin n) :
      (mckayWormaldSimpleGraphMultigraph J).multiplicity v v = 0 := by
    simp [mckayWormaldSimpleGraphMultigraph]
  have hloopprod :
      (∏ v : Fin n,
        (Nat.descFactorial
          ((mckayWormaldMultigraphAdd
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph J)).multiplicity v v)
          ((mckayWormaldSimpleGraphMultigraph J).multiplicity v v) : ℝ)) = 1 := by
    apply Finset.prod_eq_one
    intro v hv
    rw [hdiag v]
    simp
  have hpair (u v : Fin n) (huv : u < v) :
      (Nat.descFactorial
          ((mckayWormaldMultigraphAdd
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph J)).multiplicity u v)
          ((mckayWormaldSimpleGraphMultigraph J).multiplicity u v) : ℝ) = 1 := by
    by_cases hJ : J.Adj u v
    · have hD : ¬ D.Adj u v := hDnot hJ
      simp [mckayWormaldMultigraphAdd, mckayWormaldDoubleProfileMultigraph,
        mckayWormaldSimpleGraphMultigraph, hD, hJ]
    · simp [mckayWormaldMultigraphAdd, mckayWormaldDoubleProfileMultigraph,
        mckayWormaldSimpleGraphMultigraph, hJ]
  have hpairprod :
      (∏ u : Fin n, ∏ v ∈ Finset.Ioi u,
        (Nat.descFactorial
          ((mckayWormaldMultigraphAdd
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph J)).multiplicity u v)
          ((mckayWormaldSimpleGraphMultigraph J).multiplicity u v) : ℝ)) = 1 := by
    apply Finset.prod_eq_one
    intro u hu
    apply Finset.prod_eq_one
    intro v hv
    exact hpair u v (Finset.mem_Ioi.mp hv)
  unfold mckayWormaldAddedMultiplicityFactor
  rw [hloopprod, hpairprod]
  norm_num

/-- The main term for a disjoint simple residual graph in paper notation. -/
theorem mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_eq
    {n d : ℕ} (D J : SimpleGraph (Fin n)) (hDJ : Disjoint D J) :
    mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph J)
        (fun _ : Fin n => d) =
      (∏ v : Fin n,
        (Nat.descFactorial (d - 2 * D.degree v) (J.degree v) : ℝ)) /
        ((2 : ℝ) ^ J.edgeFinset.card *
          (Nat.descFactorial
            ((∑ _v : Fin n, d) / 2 - 2 * D.edgeFinset.card)
            J.edgeFinset.card : ℝ)) := by
  rw [mckayWormaldGraphClassRatioMainTerm]
  rw [show mckayWormaldMultigraphLoopCount
      (mckayWormaldSimpleGraphMultigraph J) = 0 by
    exact mckayWormaldSimpleGraphMultigraph_loopCount_eq_zero J]
  rw [show mckayWormaldMultigraphEdgeCount
      (mckayWormaldSimpleGraphMultigraph J) = J.edgeFinset.card by
    exact mckayWormaldSimpleGraphMultigraph_edgeCount_eq J]
  rw [show mckayWormaldMultigraphEdgeCount
      (mckayWormaldDoubleProfileMultigraph D) = 2 * D.edgeFinset.card by
    exact mckayWormaldDoubleProfileMultigraph_edgeCount_eq D]
  simp_rw [mckayWormaldDoubleProfileMultigraph_degree_eq]
  simp_rw [mckayWormaldSimpleGraphMultigraph_degree_eq]
  rw [mckayWormaldAddedMultiplicityFactor_doubleProfile_simpleGraph_eq_one D J hDJ]
  simp

/-- Under the mass hypothesis, the main term of a disjoint simple residual profile `J` is at most
`(Γ / M)^{e(J)}`, where `M = (∑ d) / 2` and `Γ ≥ g²`. -/
theorem mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_le_pow
    {n d Gamma : ℕ}
    (D J : SimpleGraph (Fin n))
    (hDJ : Disjoint D J)
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hmass :
      2 * (2 * D.edgeFinset.card + Gamma + J.edgeFinset.card) ≤
        (∑ _v : Fin n, d) / 2)
    (hGamma :
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma) :
    mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph J)
        (fun _ : Fin n => d) ≤
      ((Gamma : ℝ) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ^ J.edgeFinset.card := by
  let M : ℕ := (∑ _v : Fin n, d) / 2
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  have hnpos : 0 < n := by
    by_contra hn
    have hnzero : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    simp at hM
  have hdg : d ≤ g := by
    have hv : Fin n := ⟨0, hnpos⟩
    exact mckayWormaldDegree_le_maximum (fun _ : Fin n => d) hv
  have hnum :
      (∏ v : Fin n,
        (Nat.descFactorial (d - 2 * D.degree v) (J.degree v) : ℝ)) ≤
        (g : ℝ) ^ (2 * J.edgeFinset.card) := by
    calc
      (∏ v : Fin n,
          (Nat.descFactorial (d - 2 * D.degree v) (J.degree v) : ℝ)) ≤
          ∏ v : Fin n, ((g : ℕ) ^ J.degree v : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro v hv
          positivity
        · intro v hv
          have hbase : d - 2 * D.degree v ≤ g := (Nat.sub_le _ _).trans hdg
          have hnat :
              Nat.descFactorial (d - 2 * D.degree v) (J.degree v) ≤
                g ^ J.degree v :=
            (Nat.descFactorial_le_pow _ _).trans
              (Nat.pow_le_pow_left hbase _)
          exact_mod_cast hnat
      _ = (g : ℝ) ^ (2 * J.edgeFinset.card) := by
        rw [Finset.prod_pow_eq_pow_sum]
        rw [J.sum_degrees_eq_twice_card_edges]
  have hdenmul :
      (M : ℝ) ^ J.edgeFinset.card ≤
        (2 : ℝ) ^ J.edgeFinset.card *
          (Nat.descFactorial (M - 2 * D.edgeFinset.card)
            J.edgeFinset.card : ℝ) := by
    calc
      (M : ℝ) ^ J.edgeFinset.card =
          ∏ _i ∈ Finset.range J.edgeFinset.card, (M : ℝ) := by
            simp
      _ ≤ ∏ i ∈ Finset.range J.edgeFinset.card,
          (2 : ℝ) * ((M - 2 * D.edgeFinset.card - i : ℕ) : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro i hi
          positivity
        · intro i hi
          have hi' : i < J.edgeFinset.card := Finset.mem_range.mp hi
          have hnat :
              M ≤ 2 * (M - 2 * D.edgeFinset.card - i) := by
            dsimp [M] at *
            omega
          exact_mod_cast hnat
      _ = (2 : ℝ) ^ J.edgeFinset.card *
          (Nat.descFactorial (M - 2 * D.edgeFinset.card)
            J.edgeFinset.card : ℝ) := by
        rw [Finset.prod_mul_distrib]
        simp [Nat.descFactorial_eq_prod_range]
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast hM
  have hMpow : (0 : ℝ) < (M : ℝ) ^ J.edgeFinset.card :=
    pow_pos hMpos _
  have hgam :
      (g : ℝ) ^ (2 * J.edgeFinset.card) ≤ (Gamma : ℝ) ^ J.edgeFinset.card := by
    have hgammabase : (g : ℝ) ^ 2 ≤ (Gamma : ℝ) := by
      exact_mod_cast hGamma
    have hpow := pow_le_pow_left₀ (by positivity) hgammabase J.edgeFinset.card
    simpa [pow_mul] using hpow
  have hnumGamma :
      (∏ v : Fin n,
        (Nat.descFactorial (d - 2 * D.degree v) (J.degree v) : ℝ)) ≤
        (Gamma : ℝ) ^ J.edgeFinset.card :=
    hnum.trans hgam
  have hgamnonneg : (0 : ℝ) ≤ (Gamma : ℝ) ^ J.edgeFinset.card := by
    positivity
  calc
    mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph J)
        (fun _ : Fin n => d) =
        (∏ v : Fin n,
          (Nat.descFactorial (d - 2 * D.degree v) (J.degree v) : ℝ)) /
        ((2 : ℝ) ^ J.edgeFinset.card *
          (Nat.descFactorial (M - 2 * D.edgeFinset.card)
            J.edgeFinset.card : ℝ)) := by
      simpa [M] using
        mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_eq D J hDJ
    _ ≤ (Gamma : ℝ) ^ J.edgeFinset.card /
        ((2 : ℝ) ^ J.edgeFinset.card *
          (Nat.descFactorial (M - 2 * D.edgeFinset.card)
            J.edgeFinset.card : ℝ)) :=
      div_le_div_of_nonneg_right hnumGamma (by positivity)
    _ ≤ (Gamma : ℝ) ^ J.edgeFinset.card / (M : ℝ) ^ J.edgeFinset.card :=
      div_le_div_of_nonneg_left hgamnonneg hMpow hdenmul
    _ = ((Gamma : ℝ) / (M : ℝ)) ^ J.edgeFinset.card := by
      rw [div_pow]
    _ = ((Gamma : ℝ) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ^ J.edgeFinset.card := by
      rfl

/-- A fixed edge-cardinality fibre injects into the corresponding edge subsets of `G`. -/
theorem mckayWormaldSimpleGraphSubgraph_edgeCard_fiber_card_le_choose
    {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) :
    Fintype.card
        {J : mckayWormaldSimpleGraphSubgraph G //
          J.1.edgeFinset.card = m} ≤
      Nat.choose G.edgeFinset.card m := by
  let f :
      {J : mckayWormaldSimpleGraphSubgraph G //
          J.1.edgeFinset.card = m} →
        Finset.powersetCard m G.edgeFinset :=
    fun J =>
      ⟨J.1.1.edgeFinset, by
        rw [Finset.mem_powersetCard]
        constructor
        · exact SimpleGraph.edgeFinset_mono J.1.2
        · exact J.2⟩
  have hf : Function.Injective f := by
    intro A B hAB
    apply Subtype.ext
    apply Subtype.ext
    apply SimpleGraph.ext
    funext u v
    apply propext
    constructor
    · intro hA
      have heA : s(u, v) ∈ A.1.1.edgeFinset :=
        (SimpleGraph.mem_edgeFinset).2 ((SimpleGraph.mem_edgeSet A.1.1).2 hA)
      have hEdge : A.1.1.edgeFinset = B.1.1.edgeFinset :=
        congrArg Subtype.val hAB
      have heB : s(u, v) ∈ B.1.1.edgeFinset := by
        rw [← hEdge]
        exact heA
      exact (SimpleGraph.mem_edgeSet B.1.1).1
        ((SimpleGraph.mem_edgeFinset).1 heB)
    · intro hB
      have heB : s(u, v) ∈ B.1.1.edgeFinset :=
        (SimpleGraph.mem_edgeFinset).2 ((SimpleGraph.mem_edgeSet B.1.1).2 hB)
      have hEdge : A.1.1.edgeFinset = B.1.1.edgeFinset :=
        congrArg Subtype.val hAB
      have heA : s(u, v) ∈ A.1.1.edgeFinset := by
        rw [hEdge]
        exact heB
      exact (SimpleGraph.mem_edgeSet A.1.1).1
        ((SimpleGraph.mem_edgeFinset).1 heA)
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Finset.card_powersetCard] at hcard
  exact hcard

/-- Grouping simple residual profiles by edge count gives the finite binomial majorant. -/
theorem mckayWormaldSimpleGraphSubgraph_sum_pow_le_choose_sum
    {n : ℕ} (G : SimpleGraph (Fin n)) (x : ℝ) (hx : 0 ≤ x) :
    (∑ J : mckayWormaldSimpleGraphSubgraph G,
      x ^ J.1.edgeFinset.card) ≤
      ∑ m ∈ Finset.range (G.edgeFinset.card + 1),
        (Nat.choose G.edgeFinset.card m : ℝ) * x ^ m := by
  let α := mckayWormaldSimpleGraphSubgraph G
  have hmaps :
      ∀ J ∈ (Finset.univ : Finset α),
        J.1.edgeFinset.card ∈ Finset.range (G.edgeFinset.card + 1) := by
    intro J hJ
    apply Finset.mem_range.mpr
    have hsub : J.1.edgeFinset ⊆ G.edgeFinset :=
      SimpleGraph.edgeFinset_mono J.2
    have hle : J.1.edgeFinset.card ≤ G.edgeFinset.card :=
      Finset.card_le_card hsub
    omega
  have hdecomp :=
    Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset α))
      (t := Finset.range (G.edgeFinset.card + 1))
      hmaps
      (fun J : α => x ^ J.1.edgeFinset.card)
  calc
    (∑ J : mckayWormaldSimpleGraphSubgraph G,
        x ^ J.1.edgeFinset.card) =
        ∑ m ∈ Finset.range (G.edgeFinset.card + 1),
          ∑ J ∈ (Finset.univ : Finset α) with
            J.1.edgeFinset.card = m,
            x ^ J.1.edgeFinset.card := by
              symm
              exact hdecomp
    _ ≤ ∑ m ∈ Finset.range (G.edgeFinset.card + 1),
        (Nat.choose G.edgeFinset.card m : ℝ) * x ^ m := by
      apply Finset.sum_le_sum
      intro m hm
      have hcard :
          Fintype.card
              {J : mckayWormaldSimpleGraphSubgraph G //
                J.1.edgeFinset.card = m} ≤
            Nat.choose G.edgeFinset.card m :=
        mckayWormaldSimpleGraphSubgraph_edgeCard_fiber_card_le_choose G m
      have hsum_eq :
          (∑ J ∈ (Finset.univ :
              Finset (mckayWormaldSimpleGraphSubgraph G)) with
              J.1.edgeFinset.card = m,
              x ^ J.1.edgeFinset.card) =
            ∑ J : {J : mckayWormaldSimpleGraphSubgraph G //
              J.1.edgeFinset.card = m}, x ^ m := by
        calc
          (∑ J ∈ (Finset.univ :
              Finset (mckayWormaldSimpleGraphSubgraph G)) with
              J.1.edgeFinset.card = m,
              x ^ J.1.edgeFinset.card) =
              ∑ J : {J : mckayWormaldSimpleGraphSubgraph G //
                J.1.edgeFinset.card = m}, x ^ J.1.1.edgeFinset.card := by
                  apply Finset.sum_subtype
                    (Finset.filter (fun J : mckayWormaldSimpleGraphSubgraph G =>
                      J.1.edgeFinset.card = m) Finset.univ)
                  intro J
                  simp
          _ = ∑ J : {J : mckayWormaldSimpleGraphSubgraph G //
              J.1.edgeFinset.card = m}, x ^ m := by
                apply Fintype.sum_congr
                intro J
                rw [J.2]
      calc
        (∑ J ∈ (Finset.univ :
            Finset (mckayWormaldSimpleGraphSubgraph G)) with
            J.1.edgeFinset.card = m,
            x ^ J.1.edgeFinset.card) =
            ∑ J : {J : mckayWormaldSimpleGraphSubgraph G //
              J.1.edgeFinset.card = m}, x ^ m := hsum_eq
        _ = (Fintype.card {J : mckayWormaldSimpleGraphSubgraph G //
              J.1.edgeFinset.card = m} : ℝ) * x ^ m := by
          simp
        _ ≤ (Nat.choose G.edgeFinset.card m : ℝ) * x ^ m := by
          gcongr

/-- The finite binomial majorant has the required linear bound when `e(G) * x` is small. -/
theorem mckayWormald_choose_sum_sub_one_le_two_mul
    {E : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hEx : (E : ℝ) * x ≤ 1 / 2) :
    (∑ m ∈ Finset.range (E + 1),
      (Nat.choose E m : ℝ) * x ^ m) - 1 ≤
      2 * ((E : ℝ) * x) := by
  have hpowexp : (1 + x) ^ E ≤ Real.exp ((E : ℝ) * x) := by
    have hprod := Real.prod_one_add_le_exp_sum
      (Finset.range E) (f := fun _ : ℕ => x) (by intro i; exact hx)
    simpa [Finset.prod_const, Finset.sum_const, nsmul_eq_mul, mul_comm,
      mul_left_comm, mul_assoc] using hprod
  have hz0 : 0 ≤ (E : ℝ) * x := by positivity
  have hz2 : (E : ℝ) * x < 2 := lt_of_le_of_lt hEx (by norm_num)
  have hexp : Real.exp ((E : ℝ) * x) ≤
      (2 + (E : ℝ) * x) / (2 - (E : ℝ) * x) :=
    Real.exp_le_two_add_div_two_sub hz0 hz2
  have hfrac :
      (2 + (E : ℝ) * x) / (2 - (E : ℝ) * x) - 1 ≤
        2 * ((E : ℝ) * x) := by
    have hden : 0 < 2 - (E : ℝ) * x := by linarith
    calc
      (2 + (E : ℝ) * x) / (2 - (E : ℝ) * x) - 1 =
          (2 * ((E : ℝ) * x)) / (2 - (E : ℝ) * x) := by
            field_simp [ne_of_gt hden]
            ring
      _ ≤ 2 * ((E : ℝ) * x) := by
        apply (div_le_iff₀ hden).2
        nlinarith
  have hbinom :
      (1 + x) ^ E =
        ∑ m ∈ Finset.range (E + 1),
          (Nat.choose E m : ℝ) * x ^ m := by
    rw [show 1 + x = x + 1 by ring, add_pow]
    simp [mul_comm]
  rw [← hbinom]
  calc
    (1 + x) ^ E - 1 ≤ Real.exp ((E : ℝ) * x) - 1 :=
      sub_le_sub_right hpowexp 1
    _ ≤ (2 + (E : ℝ) * x) / (2 - (E : ℝ) * x) - 1 :=
      sub_le_sub_right hexp 1
    _ ≤ 2 * ((E : ℝ) * x) := hfrac

/-- A disjoint simple residual profile has a nonnegative main term. -/
theorem mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_nonneg
    {n d : ℕ} (D J : SimpleGraph (Fin n)) (hDJ : Disjoint D J) :
    0 ≤ mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph D)
      (mckayWormaldSimpleGraphMultigraph J)
      (fun _ : Fin n => d) := by
  rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_eq D J hDJ]
  positivity

/-- The empty residual profile contributes exactly one to the main-term sum. -/
theorem mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_eq_one_of_edgeCard_eq_zero
    {n d : ℕ} (D J : SimpleGraph (Fin n))
    (hJ : J.edgeFinset.card = 0) :
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph D)
      (mckayWormaldSimpleGraphMultigraph J)
      (fun _ : Fin n => d) = 1 := by
  have hJbot : J = ⊥ :=
    SimpleGraph.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hJ)
  rw [hJbot]
  rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_eq
    D (⊥) (by simp)]
  simp [SimpleGraph.edgeFinset, SimpleGraph.edgeSet]

/-- Summing the pointwise McKay--Wormald majorant gives a finite geometric majorant. -/
theorem mckayWormald_fixedD_graphClassMainTerm_sum_le_pow_sum
    {n d Gamma : ℕ}
    (D G : SimpleGraph (Fin n))
    (hDG : Disjoint D G)
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hmassG :
      2 * (2 * D.edgeFinset.card + Gamma + G.edgeFinset.card) ≤
        (∑ _v : Fin n, d) / 2)
    (hGamma :
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma) :
    ∃ x : ℝ,
      x = (Gamma : ℝ) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ∧
      (∑ J : mckayWormaldSimpleGraphSubgraph G,
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph J.1)
          (fun _ : Fin n => d)) ≤
        ∑ J : mckayWormaldSimpleGraphSubgraph G,
          x ^ J.1.edgeFinset.card := by
  let x : ℝ := (Gamma : ℝ) /
    (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)
  have hx : 0 ≤ x := by
    dsimp [x]
    positivity
  have hpointwise :
      ∀ J : mckayWormaldSimpleGraphSubgraph G,
        mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph J.1)
            (fun _ : Fin n => d) ≤ x ^ J.1.edgeFinset.card := by
    intro J
    by_cases hJ : J.1.edgeFinset.card = 0
    · rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_eq_one_of_edgeCard_eq_zero
        D J.1 hJ]
      simp [hJ]
    · have hJpos : 1 ≤ J.1.edgeFinset.card := by omega
      have hDJ : Disjoint D J.1 := Disjoint.mono le_rfl J.2 hDG
      have hJle : J.1.edgeFinset.card ≤ G.edgeFinset.card :=
        Finset.card_le_card (SimpleGraph.edgeFinset_mono J.2)
      have hmassJ :
          2 * (2 * D.edgeFinset.card + Gamma + J.1.edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2 := by
        omega
      have hpoint :=
        mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_le_pow
          D J.1 hDJ hM hmassJ hGamma
      simpa [x] using hpoint
  refine ⟨x, ?_, ?_⟩
  · rfl
  · apply Finset.sum_le_sum
    intro J hJ
    exact hpointwise J

/-- With no available residual edge, the simple-subgraph index has one element. -/
theorem mckayWormald_fixedD_graphClassMainTerm_sum_eq_one_of_edgeCard_eq_zero
    {n d : ℕ} (D G : SimpleGraph (Fin n))
    (hG : G.edgeFinset.card = 0) :
    (∑ J : mckayWormaldSimpleGraphSubgraph G,
      mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph J.1)
        (fun _ : Fin n => d)) = 1 := by
  let α := mckayWormaldSimpleGraphSubgraph G
  let J0 : α := ⟨⊥, by simp⟩
  have huniq : ∀ J : α, J = J0 := by
    intro J
    have hle : J.1.edgeFinset.card ≤ G.edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono J.2)
    have hJcard : J.1.edgeFinset.card = 0 := by
      omega
    have hJbot : J.1 = ⊥ :=
      SimpleGraph.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hJcard)
    apply Subtype.ext
    simpa [J0] using hJbot
  let : Unique α := { default := J0, uniq := huniq }
  rw [Fintype.sum_unique]
  have hJ0 : J0.1.edgeFinset.card = 0 := by
    simp [J0, SimpleGraph.edgeFinset, SimpleGraph.edgeSet]
  change mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph D)
      (mckayWormaldSimpleGraphMultigraph J0.1)
      (fun _ : Fin n => d) = 1
  have hJ0bot : J0.1 = (⊥ : SimpleGraph (Fin n)) := by
    rfl
  rw [hJ0bot]
  exact mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_eq_one_of_edgeCard_eq_zero
    D (⊥) (by simp)

/-- The finite fixed-`D` profile sum has the paper's linear relative-error bound. -/
theorem mckayWormald_fixedD_graphClassMainTerm_sum_exists_relativeError_of_mass
    {n d Gamma : ℕ}
    (D G : SimpleGraph (Fin n))
    (hDG : Disjoint D G)
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hmassG :
      2 * (2 * D.edgeFinset.card + Gamma + G.edgeFinset.card) ≤
        (∑ _v : Fin n, d) / 2)
    (hGamma :
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma)
    (hEx :
      (G.edgeFinset.card : ℝ) *
          ((Gamma : ℝ) /
            (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ≤
        1 / 2) :
    ∃ t : ℝ,
      (∑ J : mckayWormaldSimpleGraphSubgraph G,
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph J.1)
          (fun _ : Fin n => d)) = 1 + t ∧
      0 ≤ t ∧
      |t| ≤
        2 * ((Gamma : ℝ) * (G.edgeFinset.card : ℝ)) /
          (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
  obtain ⟨x, hxval, hsumupper⟩ :=
    mckayWormald_fixedD_graphClassMainTerm_sum_le_pow_sum
      D G hDG hM hmassG hGamma
  have hx : 0 ≤ x := by
    rw [hxval]
    positivity
  have hEx' : (G.edgeFinset.card : ℝ) * x ≤ 1 / 2 := by
    rw [hxval]
    exact hEx
  have hbinom :=
    mckayWormaldSimpleGraphSubgraph_sum_pow_le_choose_sum G x hx
  have hendpoint :=
    mckayWormald_choose_sum_sub_one_le_two_mul hx hEx'
  let J0 : mckayWormaldSimpleGraphSubgraph G := ⟨⊥, by simp⟩
  have hsum_lower :
      1 ≤ ∑ J : mckayWormaldSimpleGraphSubgraph G,
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph J.1)
          (fun _ : Fin n => d) := by
    have hJ0bot : J0.1 = (⊥ : SimpleGraph (Fin n)) := by
      rfl
    have hsingle := Finset.single_le_sum
      (s := (Finset.univ :
        Finset (mckayWormaldSimpleGraphSubgraph G)))
      (f := fun J : mckayWormaldSimpleGraphSubgraph G =>
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph J.1)
          (fun _ : Fin n => d))
      (a := J0)
      (fun J hJ =>
        mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_nonneg
          D J.1 (Disjoint.mono le_rfl J.2 hDG))
      (Finset.mem_univ J0)
    have hsingle' :
        mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph J0.1)
            (fun _ : Fin n => d) ≤
          ∑ J : mckayWormaldSimpleGraphSubgraph G,
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph J.1)
              (fun _ : Fin n => d) := by
      simpa using hsingle
    rw [hJ0bot] at hsingle'
    rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_eq_one_of_edgeCard_eq_zero
      D (⊥) (by simp)] at hsingle'
    exact hsingle'
  let A : ℝ :=
    ∑ J : mckayWormaldSimpleGraphSubgraph G,
      mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph J.1)
        (fun _ : Fin n => d)
  let t : ℝ := A - 1
  have hAupper : A - 1 ≤ 2 * ((G.edgeFinset.card : ℝ) * x) := by
    have hsum : A ≤
        ∑ m ∈ Finset.range (G.edgeFinset.card + 1),
          (Nat.choose G.edgeFinset.card m : ℝ) * x ^ m := by
      dsimp [A]
      exact hsumupper.trans hbinom
    dsimp [A] at hsum ⊢
    nlinarith [hendpoint]
  have htlower : 0 ≤ t := by
    dsimp [t]
    exact sub_nonneg.mpr (by simpa [A] using hsum_lower)
  have htupper : |t| ≤ 2 * ((G.edgeFinset.card : ℝ) * x) := by
    rw [abs_of_nonneg htlower]
    exact hAupper
  refine ⟨t, ?_, htlower, ?_⟩
  · dsimp [t, A]
    ring
  · calc
      |t| ≤ 2 * ((G.edgeFinset.card : ℝ) * x) := htupper
      _ = 2 * ((Gamma : ℝ) * (G.edgeFinset.card : ℝ)) /
          (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
        rw [hxval]
        field_simp

/-- Every residual subgraph in the prescribed support is admissible for the ratio theorem. -/
theorem mckayWormald_fixedD_simpleGraphSubgraph_supportedBy_loopedUnion
    {n : ℕ} (D G : SimpleGraph (Fin n))
    (J : mckayWormaldSimpleGraphSubgraph G) :
    mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph J.1))
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G)) := by
  apply mckayWormaldMultigraphAdd_supportedBy
  · exact mckayWormaldDoubleProfileMultigraph_supportedBy_loopedSimpleGraphSupport
      D (D ⊔ G) (by intro u v h; exact Or.inl h)
  · exact mckayWormaldSimpleGraphMultigraph_supportedBy_loopedSimpleGraphSupport
      J.1 (D ⊔ G) (by
        intro u v h
        exact Or.inr (J.2 u v h))

/-- The graph-class ratio theorem specialized to a simple residual subgraph. -/
theorem mckayWormald_fixedD_graphClassRatio_exists_relativeError_of_mass
    {n d M : ℕ}
    (D G : SimpleGraph (Fin n))
    (J : mckayWormaldSimpleGraphSubgraph G)
    (hsource :
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (mckayWormaldDoubleProfileMultigraph D)
          (fun _ : Fin n => d)))
    (hM : 0 < M)
    (hmassG :
      2 * (2 * D.edgeFinset.card +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) + G.edgeFinset.card) ≤ M)
    (hproductG :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) * G.edgeFinset.card ≤ M)
    (hport :
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d)) :
    ∃ r : ℝ,
      (Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (mckayWormaldMultigraphAdd
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph J.1))
          (fun _ : Fin n => d)) : ℝ) /
        (Fintype.card
          (mckayWormaldGraphClass
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (mckayWormaldDoubleProfileMultigraph D)
            (fun _ : Fin n => d)) : ℝ) =
      mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph J.1)
          (fun _ : Fin n => d) * (1 + r) ∧
      |r| ≤ 4 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) : ℝ) *
        (J.1.edgeFinset.card : ℝ)) / M := by
  have hJle : J.1.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono J.2)
  have hmassJ :
      2 * (2 * D.edgeFinset.card +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) + J.1.edgeFinset.card) ≤ M := by
    omega
  have hproductJ :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) * J.1.edgeFinset.card ≤ M := by
    exact (Nat.mul_le_mul_left
      (2 * mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (fun _ : Fin n => d)) hJle).trans hproductG
  have hratio := mckayWormaldGraphClass_exists_relativeError
    (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
    (fun _ : Fin n => d) M
    (mckayWormaldDoubleProfileMultigraph D)
    (mckayWormaldSimpleGraphMultigraph J.1)
    hport hg
    (mckayWormald_fixedD_simpleGraphSubgraph_supportedBy_loopedUnion D G J)
    hsource hM
      (by simpa only [mckayWormaldDoubleProfileMultigraph_edgeCount_eq,
        mckayWormaldSimpleGraphMultigraph_edgeCount_eq] using hmassJ)
      (by simpa only [mckayWormaldSimpleGraphMultigraph_edgeCount_eq] using hproductJ)
  simpa only [mckayWormaldSimpleGraphMultigraph_edgeCount_eq] using hratio

/-- The finite aggregate of graph-class ratios keeps the signed profile errors. -/
theorem mckayWormald_fixedD_graphClass_sum_ratio_exists_relativeError_of_mass
    {n d : ℕ}
    (D G : SimpleGraph (Fin n))
    (hDG : Disjoint D G)
    (hsource :
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (mckayWormaldDoubleProfileMultigraph D)
          (fun _ : Fin n => d)))
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hmassG :
      2 * (2 * D.edgeFinset.card +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) + G.edgeFinset.card) ≤
        (∑ _v : Fin n, d) / 2)
    (hproductG :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) * G.edgeFinset.card ≤
        (∑ _v : Fin n, d) / 2)
    (hport :
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) =
        2 * ((∑ _v : Fin n, d) / 2))
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d)) :
    ∃ R : ℝ,
      (∑ J : mckayWormaldSimpleGraphSubgraph G,
        (Fintype.card
          (mckayWormaldGraphClass
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (mckayWormaldMultigraphAdd
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph J.1))
            (fun _ : Fin n => d)) : ℝ) /
          (Fintype.card
            (mckayWormaldGraphClass
              (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
              (mckayWormaldDoubleProfileMultigraph D)
              (fun _ : Fin n => d)) : ℝ)) =
        (∑ J : mckayWormaldSimpleGraphSubgraph G,
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph J.1)
            (fun _ : Fin n => d)) * (1 + R) ∧
      |R| ≤ 4 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) : ℝ) *
        (G.edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ∧
      1 ≤ ∑ J : mckayWormaldSimpleGraphSubgraph G,
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph J.1)
          (fun _ : Fin n => d) ∧
      (∑ J : mckayWormaldSimpleGraphSubgraph G,
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph J.1)
          (fun _ : Fin n => d)) - 1 ≤
        2 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) : ℝ) *
        (G.edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
  let α := mckayWormaldSimpleGraphSubgraph G
  let a : α → ℝ := fun J =>
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph D)
      (mckayWormaldSimpleGraphMultigraph J.1)
      (fun _ : Fin n => d)
  let q : α → ℝ := fun J =>
    (Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (mckayWormaldMultigraphAdd
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph J.1))
        (fun _ : Fin n => d)) : ℝ) /
      (Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (mckayWormaldDoubleProfileMultigraph D)
          (fun _ : Fin n => d)) : ℝ)
  let c : ℝ := ((mckayWormaldLoopUpperCollisionScale
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
      (fun _ : Fin n => d) : ℝ) * (G.edgeFinset.card : ℝ)) /
    (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)
  let b : ℝ := 4 * c
  have hGamma :
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) := by
    unfold mckayWormaldLoopUpperCollisionScale
    omega
  have hMreal :
      (0 : ℝ) < (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hM
  have hproductR :
      (2 : ℝ) *
          (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (fun _ : Fin n => d) : ℝ) *
          (G.edgeFinset.card : ℝ) ≤
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hproductG
  have hEx :
      (G.edgeFinset.card : ℝ) *
          ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (fun _ : Fin n => d) : ℝ) /
            (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ≤
        1 / 2 := by
    have hEx' :
        ((G.edgeFinset.card : ℝ) *
          (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (fun _ : Fin n => d) : ℝ)) /
          (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤
        1 / 2 := by
      apply (div_le_iff₀ hMreal).2
      nlinarith [hproductR]
    calc
      (G.edgeFinset.card : ℝ) *
          ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (fun _ : Fin n => d) : ℝ) /
            (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) =
          ((G.edgeFinset.card : ℝ) *
            (mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
              (fun _ : Fin n => d) : ℝ)) /
            (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by ring
      _ ≤ 1 / 2 := hEx'
  obtain ⟨t, ht, ht0, htbound⟩ :=
    mckayWormald_fixedD_graphClassMainTerm_sum_exists_relativeError_of_mass
      D G hDG hM hmassG hGamma hEx
  let A : ℝ := ∑ J : α, a J
  let r : α → ℝ := fun J =>
    Classical.choose
      (mckayWormald_fixedD_graphClassRatio_exists_relativeError_of_mass
        D G J hsource hM hmassG hproductG hport hg)
  have hr (J : α) :
      q J = a J * (1 + r J) ∧
        |r J| ≤ 4 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) : ℝ) * (J.1.edgeFinset.card : ℝ)) /
          (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    dsimp [q, a, r]
    exact Classical.choose_spec
      (mckayWormald_fixedD_graphClassRatio_exists_relativeError_of_mass
        D G J hsource hM hmassG hproductG hport hg)
  have hAeq : A = 1 + t := by
    dsimp [A, a, α]
    exact ht
  have hAone : 1 ≤ A := by
    rw [hAeq]
    linarith
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hAone
  have hGammaRnonneg :
      0 ≤ (mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (fun _ : Fin n => d) : ℝ) := Nat.cast_nonneg _
  have hAupper : A - 1 ≤ 2 * c := by
    have htupper : t ≤
        2 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) : ℝ) * (G.edgeFinset.card : ℝ)) /
          (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
      simpa [abs_of_nonneg ht0] using htbound
    have htupper' : t ≤ 2 * c := by
      calc
        t ≤ 2 * ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (fun _ : Fin n => d) : ℝ) * (G.edgeFinset.card : ℝ)) /
            (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := htupper
        _ = 2 * c := by dsimp [c]; ring
    calc
      A - 1 = t := by rw [hAeq]; ring
      _ ≤ 2 * c := htupper'
  let E : ℝ := ∑ J : α, a J * r J
  let Q : ℝ := ∑ J : α, q J
  have hQeq : Q = A + E := by
    dsimp [Q]
    calc
      (∑ J : α, q J) = ∑ J : α, a J * (1 + r J) := by
        apply Finset.sum_congr rfl
        intro J hJ
        exact (hr J).1
      _ = A + E := by
        dsimp [A, E]
        simp_rw [mul_add, mul_one]
        rw [Finset.sum_add_distrib]
  have hterm_abs (J : α) : |a J * r J| ≤ b * a J := by
    have hDJ : Disjoint D J.1 := Disjoint.mono le_rfl J.2 hDG
    have ha : 0 ≤ a J := by
      dsimp [a]
      exact mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_nonneg
        D J.1 hDJ
    have hJle : J.1.edgeFinset.card ≤ G.edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono J.2)
    have hJleR : (J.1.edgeFinset.card : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
      exact_mod_cast hJle
    have hscale :
        4 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) : ℝ) * (J.1.edgeFinset.card : ℝ)) /
          (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ b := by
      have hnum :
          4 * ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (fun _ : Fin n => d) : ℝ) * (J.1.edgeFinset.card : ℝ)) ≤
          4 * ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (fun _ : Fin n => d) : ℝ) * (G.edgeFinset.card : ℝ)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hJleR hGammaRnonneg) (by norm_num)
      calc
        4 * ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (fun _ : Fin n => d) : ℝ) * (J.1.edgeFinset.card : ℝ)) /
            (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤
            4 * ((mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (fun _ : Fin n => d) : ℝ) * (G.edgeFinset.card : ℝ)) /
              (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
                exact div_le_div_of_nonneg_right hnum (le_of_lt hMreal)
        _ = b := by dsimp [b, c]; ring
    calc
      |a J * r J| = a J * |r J| := by
        rw [abs_mul, abs_of_nonneg ha]
      _ ≤ a J * b := by
        exact mul_le_mul_of_nonneg_left ((hr J).2.trans hscale) ha
      _ = b * a J := by ring
  have hEabs : |E| ≤ b * A := by
    calc
      |E| ≤ ∑ J : α, |a J * r J| := by
        dsimp [E]
        simpa using
          (Finset.abs_sum_le_sum_abs
            (fun J : α => a J * r J) (Finset.univ : Finset α))
      _ ≤ ∑ J : α, b * a J := by
        apply Finset.sum_le_sum
        intro J hJ
        exact hterm_abs J
      _ = b * A := by
        dsimp [A]
        rw [Finset.mul_sum]
  have hQeq' : Q = A * (1 + E / A) := by
    calc
      Q = A + E := hQeq
      _ = A * (1 + E / A) := by
        field_simp [ne_of_gt hApos]
  have hEdiv : |E / A| ≤ b := by
    rw [abs_div, abs_of_pos hApos]
    exact (div_le_iff₀ hApos).2 hEabs
  refine ⟨E / A, ?_, ?_, ?_, ?_⟩
  · change Q = A * (1 + E / A)
    exact hQeq'
  · have hb_eq : b = 4 * ((mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (fun _ : Fin n => d) : ℝ) * (G.edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
      dsimp [b, c]
      ring
    rw [← hb_eq]
    exact hEdiv
  · change 1 ≤ A
    exact hAone
  · have hAupper' := hAupper
    dsimp [A, a, α] at hAupper'
    have hb_eq : 2 * c = 2 * ((mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (fun _ : Fin n => d) : ℝ) * (G.edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
      dsimp [c]
      ring
    rw [hb_eq] at hAupper'
    exact hAupper'

/-- The finite profile sum is the denominator estimate in McKay--Wormald Lemma 3.4. -/
theorem mckayWormald_eventually_fixedD_graphClassMainTerm_sum_exists_relativeError
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (d : ℕ)
    (D G : ∀ i, SimpleGraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ _v : Fin (n i), d) : ℝ)) l atTop)
    (hHsmall :
      (fun i =>
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D i)) : ℝ)) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hJsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i))) : ℝ)) *
          (mckayWormaldMultigraphEdgeCount
            (mckayWormaldSimpleGraphMultigraph (G i)) : ℝ)) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hdisjoint : ∀ᶠ i in l, Disjoint (D i) (G i))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
          (mckayWormaldDoubleProfileMultigraph (D i))
          (fun _ : Fin (n i) => d))) :
    ∀ᶠ i in l, ∃ t : ℝ,
      (∑ J : mckayWormaldSimpleGraphSubgraph (G i),
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph (D i))
          (mckayWormaldSimpleGraphMultigraph J.1)
          (fun _ : Fin (n i) => d)) =
        1 + t ∧
      0 ≤ t ∧
      |t| ≤ 2 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
          (fun _ : Fin (n i) => d) : ℝ) *
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldSimpleGraphMultigraph (G i)) : ℝ)) /
        ((∑ _v : Fin (n i), d) / 2 : ℕ) := by
  have hsmall :=
    mckayWormald_eventually_upperResidual_smallness_pointwise_draft
      l n (fun i => fun _ : Fin (n i) => d)
      (fun i =>
        mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
      (fun i => mckayWormaldDoubleProfileMultigraph (D i))
      (fun i => mckayWormaldSimpleGraphMultigraph (G i))
      hM hHsmall hJsmall hnonempty
  filter_upwards [hsmall, hdisjoint] with i hi hDG
  by_cases hE : (G i).edgeFinset.card = 0
  · have hzero :=
      mckayWormald_fixedD_graphClassMainTerm_sum_eq_one_of_edgeCard_eq_zero
        (d := d) (D i) (G i) hE
    refine ⟨0, ?_, by simp, ?_⟩
    · simpa using hzero
    · simp [hE, mckayWormaldSimpleGraphMultigraph_edgeCount_eq]
  · have hEpos :
        1 ≤ mckayWormaldMultigraphEdgeCount
          (mckayWormaldSimpleGraphMultigraph (G i)) := by
      rw [mckayWormaldSimpleGraphMultigraph_edgeCount_eq]
      omega
    have hsize := hi hEpos
    have hmassG :
        2 * (2 * (D i).edgeFinset.card +
          mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
            (fun _ : Fin (n i) => d) +
          (G i).edgeFinset.card) ≤
          (∑ _v : Fin (n i), d) / 2 := by
      simpa only [mckayWormaldDoubleProfileMultigraph_edgeCount_eq,
        mckayWormaldSimpleGraphMultigraph_edgeCount_eq] using hsize.2.1
    have hprod :
        2 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
            (fun _ : Fin (n i) => d) * (G i).edgeFinset.card ≤
          (∑ _v : Fin (n i), d) / 2 := by
      simpa only [mckayWormaldSimpleGraphMultigraph_edgeCount_eq] using hsize.2.2
    have hGamma :
        mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) ^ 2 ≤
          mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
            (fun _ : Fin (n i) => d) := by
      unfold mckayWormaldLoopUpperCollisionScale
      omega
    have hMposR :
        (0 : ℝ) < (((∑ _v : Fin (n i), d) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hsize.1
    have hprodR :
        (2 : ℝ) *
            (mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
              (fun _ : Fin (n i) => d) : ℝ) *
            ((G i).edgeFinset.card : ℝ) ≤
          (((∑ _v : Fin (n i), d) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hprod
    have hEx0 :
        (((G i).edgeFinset.card : ℝ) *
          (mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
            (fun _ : Fin (n i) => d) : ℝ)) /
            (((∑ _v : Fin (n i), d) / 2 : ℕ) : ℝ) ≤
          1 / 2 := by
      apply (div_le_iff₀ hMposR).2
      nlinarith [hprodR]
    have hEx :
        ((G i).edgeFinset.card : ℝ) *
          ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
            (fun _ : Fin (n i) => d) : ℝ) /
            (((∑ _v : Fin (n i), d) / 2 : ℕ) : ℝ)) ≤
          1 / 2 := by
      rw [← mul_div_assoc]
      exact hEx0
    obtain ⟨t, ht, htnonneg, htbound⟩ :=
      mckayWormald_fixedD_graphClassMainTerm_sum_exists_relativeError_of_mass
        (D i) (G i) hDG hsize.1 hmassG hGamma hEx
    refine ⟨t, ht, htnonneg, ?_⟩
    simpa only [mckayWormaldSimpleGraphMultigraph_edgeCount_eq] using htbound

/-- Dividing the top odds by a finite normalized denominator costs a fixed universal constant. -/
theorem mckayWormald_normalize_graph_probability_relativeError
    {a A r R b : ℝ}
    (hA : 1 ≤ A)
    (hAupper : A - 1 ≤ 2 * b)
    (hbsmall : b ≤ 1 / 32)
    (hr : |r| ≤ 4 * b)
    (hR : |R| ≤ 4 * b) :
    ∃ s : ℝ,
      a * (1 + r) / (A * (1 + R)) = a * (1 + s) ∧
        |s| ≤ 40 * b := by
  have hb : 0 ≤ b := by
    nlinarith [abs_nonneg R]
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have hRlower : -(4 * b) ≤ R := neg_le_of_abs_le hR
  have h1R : 0 < 1 + R := by
    nlinarith
  have h1Rhalf : (1 / 2 : ℝ) ≤ 1 + R := by
    nlinarith
  have hdenpos : 0 < A * (1 + R) := mul_pos hApos h1R
  have hAupper' : A ≤ 2 := by
    nlinarith
  have hdenlower : (1 / 2 : ℝ) ≤ A * (1 + R) := by
    have hmul : A * (1 / 2 : ℝ) ≤ A * (1 + R) := by
      exact mul_le_mul_of_nonneg_left h1Rhalf (le_of_lt hApos)
    nlinarith [hmul]
  have hfirst : |r - (A - 1)| ≤ |r| + |A - 1| := by
    calc
      |r - (A - 1)| = |r + -(A - 1)| := by congr 1
      _ ≤ |r| + |-(A - 1)| := abs_add_le _ _
      _ = |r| + |A - 1| := by rw [abs_neg]
  have hnum : |(1 + r) - A * (1 + R)| ≤ 14 * b := by
    calc
      |(1 + r) - A * (1 + R)| =
          |(r - (A - 1)) + -(A * R)| := by congr 1; ring
      _ ≤ |r - (A - 1)| + |-(A * R)| := abs_add_le _ _
      _ = |r - (A - 1)| + A * |R| := by
        rw [abs_neg, abs_mul, abs_of_nonneg (le_of_lt hApos)]
      _ ≤ (|r| + |A - 1|) + A * (4 * b) := by
        gcongr
      _ ≤ 14 * b := by
        have hAm : 0 ≤ A - 1 := by linarith
        have hAbsAm : |A - 1| = A - 1 := abs_of_nonneg hAm
        rw [hAbsAm]
        nlinarith [mul_le_mul_of_nonneg_left (show |R| ≤ 4 * b from hR)
          (show 0 ≤ A by linarith)]
  let s : ℝ := (1 + r) / (A * (1 + R)) - 1
  refine ⟨s, ?_, ?_⟩
  · dsimp [s]
    field_simp [ne_of_gt hdenpos]
    ring
  · dsimp [s]
    rw [show (1 + r) / (A * (1 + R)) - 1 =
        ((1 + r) - A * (1 + R)) / (A * (1 + R)) by
      field_simp [ne_of_gt hdenpos]]
    rw [abs_div, abs_of_pos hdenpos]
    apply (div_le_iff₀ hdenpos).2
    nlinarith [hnum, hdenlower]

/-- The finite prescribed probability is the normalized top graph-class ratio. -/
theorem mckayWormald_fixedD_prescribedGraph_probability_exists_relativeError_of_mass
    {n d : ℕ}
    (D G : SimpleGraph (Fin n))
    (hDG : Disjoint D G)
    (hsource :
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (mckayWormaldDoubleProfileMultigraph D)
          (fun _ : Fin n => d)))
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hmassG :
      2 * (2 * D.edgeFinset.card +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) + G.edgeFinset.card) ≤
        (∑ _v : Fin n, d) / 2)
    (hproductG :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) * G.edgeFinset.card ≤
        (∑ _v : Fin n, d) / 2)
    (hport :
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) =
        2 * ((∑ _v : Fin n, d) / 2))
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hbsmall :
      ((mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (fun _ : Fin n => d) : ℝ) * (G.edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 / 32) :
    ∃ r : ℝ,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D G) : ℝ) /
        (Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph G)
          (fun _ : Fin n => d) * (1 + r) ∧
      |r| ≤ 40 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) : ℝ) *
        (G.edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
  let α := mckayWormaldSimpleGraphSubgraph G
  let C0 : ℕ := Fintype.card
    (mckayWormaldGraphClass
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
      (mckayWormaldDoubleProfileMultigraph D)
      (fun _ : Fin n => d))
  let C : α → ℕ := fun J => Fintype.card
    (mckayWormaldGraphClass
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
      (mckayWormaldMultigraphAdd
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph J.1))
      (fun _ : Fin n => d))
  let q : α → ℝ := fun J => (C J : ℝ) / (C0 : ℝ)
  let a : α → ℝ := fun J =>
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph D)
      (mckayWormaldSimpleGraphMultigraph J.1)
      (fun _ : Fin n => d)
  let c : ℝ := ((mckayWormaldLoopUpperCollisionScale
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
      (fun _ : Fin n => d) : ℝ) * (G.edgeFinset.card : ℝ)) /
    (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)
  let Jtop : α := mckayWormaldSimpleGraphSubgraph_top G
  let Csum : ℕ := ∑ J : α, C J
  let Ctop : ℕ := C Jtop
  let P : ℕ := Fintype.card
    (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G)
  let Z : ℕ := Fintype.card
    (mckayWormaldCleanResidualGraph (d := d) D)
  let A : ℝ := ∑ J : α, a J
  let Q : ℝ := ∑ J : α, q J
  have hC0pos : 0 < (C0 : ℝ) := by
    dsimp [C0]
    exact_mod_cast hsource
  have hclean_pos : 0 < Z := by
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hsource
    let p0 :
        mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (mckayWormaldMultigraphAdd
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph (⊥ : SimpleGraph (Fin n))))
          (fun _ : Fin n => d) := by
      simpa [mckayWormaldMultigraphAdd, mckayWormaldSimpleGraphMultigraph,
        mckayWormaldRequiredCellMultiplicity] using p
    have hmember :=
      mckayWormaldGraphClass_prescribedGraph_cleanResidual
        D G (⊥ : SimpleGraph (Fin n)) hDG (by simp) p0
    exact Fintype.card_pos_iff.mpr ⟨hmember⟩
  have hZreal : 0 < (Z : ℝ) := by
    exact_mod_cast hclean_pos
  have hGammaRnonneg :
      0 ≤ (mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (fun _ : Fin n => d) : ℝ) := Nat.cast_nonneg _
  have hc : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (mul_nonneg hGammaRnonneg (by positivity))
      (le_of_lt (by exact_mod_cast hM :
        (0 : ℝ) < (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)))
  obtain ⟨R, hQraw, hRraw, hAraw, hAupperraw⟩ :=
    mckayWormald_fixedD_graphClass_sum_ratio_exists_relativeError_of_mass
      D G hDG hsource hM hmassG hproductG hport hg
  have hQmain : Q = A * (1 + R) := by
    simpa only [Q, q, C, C0, A, a, α] using hQraw
  have hR : |R| ≤ 4 * c := by
    calc
      |R| ≤ 4 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) : ℝ) * (G.edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := hRraw
      _ = 4 * c := by dsimp [c]; ring
  have hA : 1 ≤ A := by
    simpa only [A, a, α] using hAraw
  have hAupper : A - 1 ≤ 2 * c := by
    have h := hAupperraw
    dsimp [A, a, α] at h ⊢
    calc
      (∑ J : α, a J) - 1 ≤
          2 * ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (fun _ : Fin n => d) : ℝ) * (G.edgeFinset.card : ℝ)) /
            (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := h
      _ = 2 * c := by dsimp [c]; ring
  have hQpos : 0 < Q := by
    rw [hQmain]
    have hRlower : -(4 * c) ≤ R := neg_le_of_abs_le hR
    have h1R : 0 < 1 + R := by
      nlinarith [hbsmall, hc]
    exact mul_pos (lt_of_lt_of_le (by norm_num) hA) h1R
  have hQratio : Q = (Csum : ℝ) / (C0 : ℝ) := by
    dsimp [Q, q, Csum]
    rw [← Finset.sum_div]
    norm_cast
  have hCsum_ne : (Csum : ℝ) ≠ 0 := by
    intro hzero
    have hQzero : Q = 0 := by rw [hQratio, hzero]; simp
    exact (ne_of_gt hQpos) hQzero
  have hCsum_pos : 0 < (Csum : ℝ) :=
    lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hCsum_ne)
  have hcross :=
    mckayWormaldCleanResidualGraphWithPrescribedGraph_card_mul_graphClassSum_eq_graphClassTop_card_mul_cleanResidualGraph
      (mckayWormaldFixedDClassIndex (d := d) D) D G hDG
      (mckayWormaldFixedDClassIndex_loopCount (d := d) D)
      (mckayWormaldFixedDClassIndex_doubleLinkCount (d := d) D)
      (mckayWormaldFixedDClassIndex_tripleLinkCount (d := d) D)
  have hcrossN : P * Csum = Ctop * Z := by
    dsimp [P, Csum, Ctop, C, Jtop, α]
    exact hcross
  have hcrossR : (P : ℝ) * (Csum : ℝ) =
      (Z : ℝ) * (Ctop : ℝ) := by
    exact_mod_cast (show P * Csum = Z * Ctop by
      simpa [mul_comm] using hcrossN)
  have hprob :
      (P : ℝ) / (Z : ℝ) = q Jtop / Q := by
    have hprob' :
        (P : ℝ) / (Z : ℝ) =
          ((Ctop : ℝ) / (C0 : ℝ)) / ((Csum : ℝ) / (C0 : ℝ)) := by
      field_simp [ne_of_gt hZreal, ne_of_gt hCsum_pos, ne_of_gt hC0pos]
      exact hcrossR
    calc
      (P : ℝ) / (Z : ℝ) =
          ((Ctop : ℝ) / (C0 : ℝ)) / ((Csum : ℝ) / (C0 : ℝ)) := hprob'
      _ = q Jtop / Q := by
        rw [hQratio]
  obtain ⟨rtop, htopEq, htopBound⟩ :=
    mckayWormald_fixedD_graphClassRatio_exists_relativeError_of_mass
      D G Jtop hsource hM hmassG hproductG hport hg
  have htopEq' : q Jtop = a Jtop * (1 + rtop) := by
    dsimp [q, a, C, C0, Jtop, α]
    exact htopEq
  have htopBound' : |rtop| ≤ 4 * c := by
    have hcard : Jtop.1.edgeFinset.card = G.edgeFinset.card := by
      rfl
    calc
      |rtop| ≤ 4 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) : ℝ) *
        (Jtop.1.edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := htopBound
      _ = 4 * c := by rw [hcard]; dsimp [c]; ring
  obtain ⟨s, hsEq, hsBound⟩ :=
    mckayWormald_normalize_graph_probability_relativeError
      hA hAupper hbsmall htopBound' hR
  refine ⟨s, ?_, ?_⟩
  · calc
      ((Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D G) : ℝ) /
          (Fintype.card
            (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
          (P : ℝ) / (Z : ℝ) := by rfl
      _ = q Jtop / Q := hprob
      _ = a Jtop * (1 + s) := by
        rw [hQmain, htopEq']
        exact hsEq
      _ = mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph G)
          (fun _ : Fin n => d) * (1 + s) := by
        rfl
  · have hc40 : 40 * c = 40 * ((mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (fun _ : Fin n => d) : ℝ) * (G.edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
      dsimp [c]
      ring
    rw [← hc40]
    exact hsBound

/-- With no prescribed edge, the prescribed carrier is the clean carrier. -/
theorem mckayWormald_fixedD_prescribedGraph_probability_eq_one_of_edgeCard_eq_zero
    {n d : ℕ} (D G : SimpleGraph (Fin n))
    (hDG : Disjoint D G)
    (hsource :
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (mckayWormaldDoubleProfileMultigraph D)
          (fun _ : Fin n => d)))
    (hG : G.edgeFinset.card = 0) :
    ((Fintype.card
      (mckayWormaldCleanResidualGraphWithPrescribedGraph
        (d := d) D G) : ℝ) /
      (Fintype.card
        (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
      mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph G)
        (fun _ : Fin n => d) := by
  have hGbot : G = ⊥ :=
    SimpleGraph.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hG)
  subst G
  have hclean_pos :
      0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hsource
    let p0 :
        mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ (⊥ : SimpleGraph (Fin n))))
          (mckayWormaldMultigraphAdd
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph (⊥ : SimpleGraph (Fin n))))
          (fun _ : Fin n => d) := by
      simpa [mckayWormaldMultigraphAdd, mckayWormaldSimpleGraphMultigraph,
        mckayWormaldRequiredCellMultiplicity] using p
    exact Fintype.card_pos_iff.mpr ⟨
      mckayWormaldGraphClass_prescribedGraph_cleanResidual
        D (⊥ : SimpleGraph (Fin n)) (⊥ : SimpleGraph (Fin n)) hDG
        (by simp) p0⟩
  let e :
      mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D (⊥ : SimpleGraph (Fin n)) ≃
    mckayWormaldCleanResidualGraph (d := d) D :=
    { toFun := fun S => S.1
      invFun := fun S => ⟨S, by simp⟩
      left_inv := by intro S; rfl
      right_inv := by intro S; rfl }
  have hcard := Fintype.card_congr e
  rw [hcard]
  rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_eq_one_of_edgeCard_eq_zero
    D (⊥) (by simp)]
  have hclean_real : (0 : ℝ) <
      (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) := by
    exact_mod_cast hclean_pos
  exact (div_self (ne_of_gt hclean_real)).trans (by norm_num)


/-- The `1/128` degree-scale estimate implies the `1/64` collision-scale estimate. -/
theorem mckayWormald_real_collisionScale_le_div64_of_nat_bound
    {Gamma q e S : ℕ}
    (hGamma : Gamma ≤ 2 * q)
    (hbound : 128 * q * e ≤ S) :
    (Gamma : ℝ) * (e : ℝ) ≤ (S : ℝ) / 64 := by
  have hGammaR : (Gamma : ℝ) ≤ 2 * (q : ℝ) := by
    exact_mod_cast hGamma
  have hboundR : (128 : ℝ) * (q : ℝ) * (e : ℝ) ≤ (S : ℝ) := by
    exact_mod_cast hbound
  have hGammaE : (Gamma : ℝ) * (e : ℝ) ≤
      (2 * (q : ℝ)) * (e : ℝ) := by
    exact mul_le_mul_of_nonneg_right hGammaR (Nat.cast_nonneg _)
  calc
    (Gamma : ℝ) * (e : ℝ) ≤ (2 * (q : ℝ)) * (e : ℝ) := hGammaE
    _ = (1 / 64 : ℝ) * ((128 : ℝ) * (q : ℝ) * (e : ℝ)) := by ring
    _ ≤ (1 / 64 : ℝ) * (S : ℝ) := by
      exact mul_le_mul_of_nonneg_left hboundR (by norm_num)
    _ = (S : ℝ) / 64 := by ring

theorem mckayWormald_real_nat_div_two_eq_of_even
    {S : ℕ} (hS : 2 ∣ S) :
    (S : ℝ) = 2 * (((S / 2 : ℕ) : ℝ)) := by
  obtain ⟨k, hk⟩ := hS
  have hnat : S = 2 * (S / 2) := by omega
  exact_mod_cast hnat

theorem mckayWormald_real_collisionScale_div_half_le_one32_of_le_div64
    {Gamma e S : ℕ}
    (hM : 0 < (((S / 2 : ℕ) : ℝ)))
    (hScale : (Gamma : ℝ) * (e : ℝ) ≤ (S : ℝ) / 64)
    (hSdiv : (S : ℝ) = 2 * (((S / 2 : ℕ) : ℝ))) :
    (Gamma : ℝ) * (e : ℝ) / (((S / 2 : ℕ) : ℝ)) ≤ 1 / 32 := by
  apply (div_le_iff₀ hM).2
  calc
    (Gamma : ℝ) * (e : ℝ) ≤ (S : ℝ) / 64 := hScale
    _ = (1 / 32 : ℝ) * (((S / 2 : ℕ) : ℝ)) := by
      rw [hSdiv]
      ring


/-- Lemma 3.4 of McKay--Wormald, at the aggregate fixed-`D` level: in the sparse regime, if `G` is
eventually disjoint from `D` and the source class is nonempty, then eventually the probability that
a clean residual graph contains `G` equals `mckayWormaldGraphClassRatioMainTerm` times `1 + r`, with
`|r| ≤ 40 · (collision scale) · e(G) / ((∑ d) / 2)`. -/
theorem mckayWormald_eventually_fixedD_prescribedGraph_probability_exists_relativeError
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (d : ℕ)
    (D G : ∀ i, SimpleGraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ _v : Fin (n i), d) : ℝ)) l atTop)
    (hHsmall :
      (fun i =>
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D i)) : ℝ)) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hJsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i))) : ℝ)) *
          (mckayWormaldMultigraphEdgeCount
            (mckayWormaldSimpleGraphMultigraph (G i)) : ℝ)) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hdisjoint : ∀ᶠ i in l, Disjoint (D i) (G i))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
          (mckayWormaldDoubleProfileMultigraph (D i))
          (fun _ : Fin (n i) => d))) :
    ∀ᶠ i in l, ∃ r : ℝ,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) (D i) (G i)) : ℝ) /
        (Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ)) =
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph (D i))
          (mckayWormaldSimpleGraphMultigraph (G i))
          (fun _ : Fin (n i) => d) * (1 + r) ∧
      |r| ≤ 40 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
          (fun _ : Fin (n i) => d) : ℝ) *
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldSimpleGraphMultigraph (G i)) : ℝ)) /
        ((∑ _v : Fin (n i), d) / 2 : ℕ) := by
  have hsmall :=
    mckayWormald_eventually_upperResidual_smallness_pointwise_draft
      l n (fun i => fun _ : Fin (n i) => d)
      (fun i =>
        mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
      (fun i => mckayWormaldDoubleProfileMultigraph (D i))
      (fun i => mckayWormaldSimpleGraphMultigraph (G i))
      hM hHsmall hJsmall hnonempty
  have hparity : ∀ᶠ i in l, 2 ∣ ∑ _v : Fin (n i), d := by
    filter_upwards [hnonempty] with i hi
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hi
    have hEven : Even (Fintype.card (mckayWormaldPort (fun _ : Fin (n i) => d))) :=
      mckayWormald_finitePairingOn_card_even p.1
    rw [even_iff_two_dvd] at hEven
    simpa [mckayWormaldPort, Fintype.card_sigma] using hEven
  have hJbound := hJsmall.bound (by norm_num : (0 : ℝ) < 1 / 128)
  have hSpos : ∀ᶠ i in l,
      (0 : ℝ) < ((∑ _v : Fin (n i), d) : ℝ) :=
    hM.eventually_gt_atTop 0
  filter_upwards [hsmall, hparity, hJbound, hSpos, hdisjoint, hnonempty] with
    i hi hpar hJb hSp hDG hsource
  by_cases hE : (G i).edgeFinset.card = 0
  · refine ⟨0, ?_, ?_⟩
    · simpa using
        (mckayWormald_fixedD_prescribedGraph_probability_eq_one_of_edgeCard_eq_zero
          (D i) (G i) hDG hsource hE)
    · simp only [abs_zero]
      apply div_nonneg
      · positivity
      · exact Nat.cast_nonneg _
  · have hEpos :
        1 ≤ mckayWormaldMultigraphEdgeCount
          (mckayWormaldSimpleGraphMultigraph (G i)) := by
      rw [mckayWormaldSimpleGraphMultigraph_edgeCount_eq]
      omega
    have hsize := hi hEpos
    have hmassG :
        2 * (2 * (D i).edgeFinset.card +
          mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
            (fun _ : Fin (n i) => d) +
          (G i).edgeFinset.card) ≤
          (∑ _v : Fin (n i), d) / 2 := by
      simpa only [mckayWormaldDoubleProfileMultigraph_edgeCount_eq,
        mckayWormaldSimpleGraphMultigraph_edgeCount_eq] using hsize.2.1
    have hproductG :
        2 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
            (fun _ : Fin (n i) => d) * (G i).edgeFinset.card ≤
          (∑ _v : Fin (n i), d) / 2 := by
      simpa only [mckayWormaldSimpleGraphMultigraph_edgeCount_eq] using hsize.2.2
    have hport :
        Fintype.card (mckayWormaldPort (fun _ : Fin (n i) => d)) =
          2 * ((∑ _v : Fin (n i), d) / 2) := by
      have hcard :
          Fintype.card (mckayWormaldPort (fun _ : Fin (n i) => d)) =
            ∑ _v : Fin (n i), d := by
        simp [mckayWormaldPort, Fintype.card_sigma]
      rw [hcard]
      obtain ⟨k, hk⟩ := hpar
      omega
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
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d)
    let ell : ℕ := mckayWormaldSupportDegreeMaximum
      (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
    let eG : ℕ := (G i).edgeFinset.card
    let q : ℕ := g * (g + ell)
    let Gamma : ℕ := mckayWormaldLoopUpperCollisionScale
      (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
      (fun _ : Fin (n i) => d)
    have hcastS : (S : ℝ) = ∑ _v : Fin (n i), (d : ℝ) := by
      simp [S]
    rw [mckayWormaldSimpleGraphMultigraph_edgeCount_eq] at hJb
    change ‖(g : ℝ) * ((g : ℝ) + (ell : ℝ)) * (eG : ℝ)‖ ≤
      (1 / 128 : ℝ) * ‖∑ _v : Fin (n i), (d : ℝ)‖ at hJb
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ← hcastS] at hJb
    have hqE : 128 * q * eG ≤ S := by
      have hcastq : ((q * eG : ℕ) : ℝ) =
          (g : ℝ) * ((g : ℝ) + (ell : ℝ)) * (eG : ℝ) := by
        simp [q, Nat.cast_mul, Nat.cast_add]
      rw [← hcastq] at hJb
      have hr : (128 : ℝ) * ((q * eG : ℕ) : ℝ) ≤ (S : ℝ) := by
        calc
          (128 : ℝ) * ((q * eG : ℕ) : ℝ) ≤
              (128 : ℝ) * ((1 / 128 : ℝ) * (S : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hJb (by norm_num)
          _ = (S : ℝ) := by ring
      have hrN : 128 * (q * eG) ≤ S := by
        exact_mod_cast hr
      simpa [Nat.mul_assoc] using hrN
    have hGamma : Gamma ≤ 2 * q := by
      dsimp [Gamma, q, g, ell]
      exact mckayWormaldLoopUpperCollisionScale_le_two_mul_degreeScale_draft
        (mckayWormaldLoopedSimpleGraphSupport ((D i) ⊔ (G i)))
        (fun _ : Fin (n i) => d) hg
    have hGammaE' :=
      mckayWormald_real_collisionScale_le_div64_of_nat_bound hGamma hqE
    have hMreal : 0 < (((S / 2 : ℕ) : ℝ)) := by
      dsimp [S]
      exact_mod_cast hsize.1
    have hSdivR : (S : ℝ) = 2 * (((S / 2 : ℕ) : ℝ)) :=
      mckayWormald_real_nat_div_two_eq_of_even hpar
    have hcsmall :=
      mckayWormald_real_collisionScale_div_half_le_one32_of_le_div64
        hMreal hGammaE' hSdivR
    obtain ⟨r, hrEq, hrBound⟩ :=
      mckayWormald_fixedD_prescribedGraph_probability_exists_relativeError_of_mass
        (D i) (G i) hDG hsource hsize.1 hmassG hproductG hport hg hcsmall
    refine ⟨r, ?_, ?_⟩
    · simpa only [mckayWormaldSimpleGraphMultigraph_edgeCount_eq] using hrEq
    · simpa only [mckayWormaldSimpleGraphMultigraph_edgeCount_eq] using hrBound

/-- Weighted reindexing by the residual intersection with a prescribed graph. -/
theorem mckayWormaldCleanResidualGraph_weighted_intersectionFiber_reindex
    {n d : ℕ} (D G : SimpleGraph (Fin n))
    (w : mckayWormaldSimpleGraphSubgraph G → ℕ) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      w (mckayWormaldCleanResidualGraph_intersection D G S)) =
      ∑ J : mckayWormaldSimpleGraphSubgraph G,
        w J *
          Fintype.card
            (mckayWormaldCleanResidualGraph_intersectionFiber (d := d) D G J) := by
  let f := mckayWormaldCleanResidualGraph_intersection (d := d) D G
  let e :
      (Σ J : mckayWormaldSimpleGraphSubgraph G,
        {S : mckayWormaldCleanResidualGraph (d := d) D // f S = J}) ≃
        mckayWormaldCleanResidualGraph (d := d) D :=
    Equiv.sigmaFiberEquiv f
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D, w (f S)) =
        ∑ z :
          (Σ J : mckayWormaldSimpleGraphSubgraph G,
            {S : mckayWormaldCleanResidualGraph (d := d) D // f S = J}),
          w z.1 := by
      symm
      apply Fintype.sum_equiv e
      intro z
      change w z.1 = w (f z.2.1)
      rw [z.2.2]
    _ = ∑ J : mckayWormaldSimpleGraphSubgraph G,
        ∑ S : {S : mckayWormaldCleanResidualGraph (d := d) D // f S = J}, w J := by
      rw [Fintype.sum_sigma]
    _ = ∑ J : mckayWormaldSimpleGraphSubgraph G,
        w J *
          Fintype.card
            (mckayWormaldCleanResidualGraph_intersectionFiber (d := d) D G J) := by
      apply Finset.sum_congr rfl
      intro J hJ
      have hsum :
          (∑ _ : {S : mckayWormaldCleanResidualGraph (d := d) D // f S = J}, w J) =
            Fintype.card
              {S : mckayWormaldCleanResidualGraph (d := d) D // f S = J} * w J := by
        simp
      rw [hsum]
      change Fintype.card {S : mckayWormaldCleanResidualGraph (d := d) D // f S = J} * w J =
        w J * Fintype.card {S : mckayWormaldCleanResidualGraph (d := d) D // f S = J}
      ring

end
end
end Games.FeigeKilian
