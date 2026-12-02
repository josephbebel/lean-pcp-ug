import Games.FeigeKilian.McKayWormald.P1.AdjacentCell

/-!
# McKay--Wormald: the cell count for a cross `P₁` intersection

For the cross intersection `p1p2 ∩ p6p8` of two `P₁` source events (Lemma 4.4 of
McKay--Wormald), a fixed double-link graph `D` and single-link graph `S` give the oriented double
edge `v-u`, the two selected single-link edges `x-x'` and `y-y'`, and the two event edges `x-v`
and `u-y'`. The intersection has exactly twice as many elements as the set of such cell
configurations. The other cross intersection `p2p4 ∩ p5p6` is in bijection with it, so has the
same count.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The cell configurations for the cross intersection `p1p2 ∩ p6p8`: tuples
`((v, u), ((x, x'), (y, y')))` with `v-u` an edge of `D`, `x-x'` and `y-y'` edges of `S`, and
`x-v`, `u-y'` edges of `S`. -/
def mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier
    {n : ℕ} (D S : SimpleGraph (Fin n)) :=
  {t : (Fin n × Fin n) ×
      ((Fin n × Fin n) × (Fin n × Fin n)) //
    D.Adj t.1.1 t.1.2 ∧
      S.Adj t.2.1.1 t.2.1.2 ∧
      S.Adj t.2.2.1 t.2.2.2 ∧
      S.Adj t.2.1.1 t.1.1 ∧
      S.Adj t.1.2 t.2.2.2}

noncomputable instance
    mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrierFintype
    {n : ℕ} (D S : SimpleGraph (Fin n)) :
    Fintype (mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S) := by
  unfold mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier
  infer_instance

/-- The initial choices of the forward d-switching satisfying both source events `p1p2` and
`p6p8`. -/
def mckayWormaldDSwitchingForwardP1_p1p2_p6p8PairCarrier
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :=
  {z : mckayWormaldDSwitchingForwardInitialChoice p //
    mckayWormaldDSwitchingForwardP1_p1p2 p z ∧
      mckayWormaldDSwitchingForwardP1_p6p8 p z}

noncomputable instance
    mckayWormaldDSwitchingForwardP1_p1p2_p6p8PairCarrierFintype
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldDSwitchingForwardP1_p1p2_p6p8PairCarrier p) := by
  unfold mckayWormaldDSwitchingForwardP1_p1p2_p6p8PairCarrier
  infer_instance

set_option linter.constructorNameAsVariable false in
/-- In a fixed `(D, S)` fibre of a class with no loops and no triple links, the cross
intersection `p1p2 ∩ p6p8` has exactly twice as many elements as the set of cell configurations
`mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S`. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p6p8PairCarrier_card_eq_two_mul_cellCarrier_card
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype.card
        (mckayWormaldDSwitchingForwardP1_p1p2_p6p8PairCarrier p.1.1.1.1) =
      2 * Fintype.card
        (mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S) := by
  let q := p.1.1.1.1
  let A := mckayWormaldDSwitchingForwardP1_p1p2_p6p8PairCarrier q
  let T := mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S
  have hprofile (u v : Fin n) :
      pairingCellMultiplicity q u v =
        if D.Adj u v then 2 else if S.Adj u v then 1 else 0 := by
    simpa [q] using
      (mckayWormaldDoubleLinkSingleLinkFiber_cellMultiplicity_eq_profile
        i D S hiell hit p u v)
  have hloop : mckayWormaldLoopPairCount q = 0 := by
    have h := mckayWormaldConfigurationClass_loopCount_eq i p.1.1
    simpa [q] using h.trans hiell
  have hloopZero (v : Fin n) : pairingCellMultiplicity q v v = 0 :=
    mckayWormald_loopCellMultiplicity_eq_zero_of_loopPairCount_eq_zero hloop v
  have hcellNe (u v : Fin n) (hmult : pairingCellMultiplicity q u v = 1) :
      u ≠ v := by
    intro huv
    subst v
    exact Nat.zero_ne_one ((hloopZero u).symm.trans hmult)
  have hSfromOne (u v : Fin n) (hmult : pairingCellMultiplicity q u v = 1) :
      S.Adj u v := by
    rw [← p.2]
    exact (mckayWormaldSingleLinkGraph_adj_iff q u v).mpr
      ⟨hcellNe u v hmult, hmult⟩
  have hDfromTwo (u v : Fin n) (hne : u ≠ v)
      (hmult : pairingCellMultiplicity q u v = 2) : D.Adj u v := by
    rw [← p.1.2]
    exact (mckayWormaldDoubleLinkGraph_adj_iff q u v).mpr ⟨hne, hmult⟩
  have hdisjoint : Disjoint D S :=
    mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D S p
  have hnotD (u v : Fin n) (hS : S.Adj u v) : ¬ D.Adj u v := by
    intro hD
    have hdisjointEdge : Disjoint D.edgeSet S.edgeSet :=
      SimpleGraph.disjoint_edgeSet.mpr hdisjoint
    exact (Set.disjoint_left.mp hdisjointEdge
      ((SimpleGraph.mem_edgeSet D).mpr hD))
      ((SimpleGraph.mem_edgeSet S).mpr hS)
  let cellOf : A → T := fun z =>
    let a := z.1.1
    let b := z.1.2.1
    let c := z.1.2.2
    let h1 : pairingCellMultiplicity q b.1.1 a.1.1 = 1 := by
      simpa [q, mckayWormaldDSwitchingForwardP1_p1p2,
        mckayWormaldDSwitchingForwardP1_p1p2Carrier] using z.2.1
    let h2 : pairingCellMultiplicity q (q.1 a.1).1 (q.1 c.1).1 = 1 := by
      simpa [q, mckayWormaldDSwitchingForwardP1_p6p8,
        mckayWormaldDSwitchingForwardP1_p6p8Carrier] using z.2.2
    ⟨((a.1.1, (q.1 a.1).1),
        ((b.1.1, (q.1 b.1).1), (c.1.1, (q.1 c.1).1))), by
      refine ⟨hDfromTwo a.1.1 (q.1 a.1).1 a.2.1 a.2.2, ?_, ?_, ?_, ?_⟩
      · exact hSfromOne b.1.1 (q.1 b.1).1 b.2.2
      · exact hSfromOne c.1.1 (q.1 c.1).1 c.2.2
      · exact hSfromOne b.1.1 a.1.1 h1
      · exact hSfromOne (q.1 a.1).1 (q.1 c.1).1 h2⟩
  have hcardA (t : T) :
      Fintype.card (pairingCellFiber q t.1.1.1 t.1.1.2) = 2 := by
    change pairingCellMultiplicity q t.1.1.1 t.1.1.2 = 2
    rw [hprofile]
    simp [t.2.1]
  have hcardB (t : T) :
      Fintype.card (pairingCellFiber q t.1.2.1.1 t.1.2.1.2) = 1 := by
    change pairingCellMultiplicity q t.1.2.1.1 t.1.2.1.2 = 1
    rw [hprofile]
    simp [t.2.2.1, hnotD _ _ t.2.2.1]
  have hcardC (t : T) :
      Fintype.card (pairingCellFiber q t.1.2.2.1 t.1.2.2.2) = 1 := by
    change pairingCellMultiplicity q t.1.2.2.1 t.1.2.2.2 = 1
    rw [hprofile]
    simp [t.2.2.2.1, hnotD _ _ t.2.2.2.1]
  let aMem : ∀ z : A,
      pairingCellFiber q (cellOf z).1.1.1 (cellOf z).1.1.2 := fun z => by
    dsimp [cellOf]
    exact ⟨z.1.1.1.2, rfl⟩
  let bMem : ∀ z : A,
      pairingCellFiber q (cellOf z).1.2.1.1 (cellOf z).1.2.1.2 := fun z => by
    dsimp [cellOf]
    exact ⟨z.1.2.1.1.2, rfl⟩
  let cMem : ∀ z : A,
      pairingCellFiber q (cellOf z).1.2.2.1 (cellOf z).1.2.2.2 := fun z => by
    dsimp [cellOf]
    exact ⟨z.1.2.2.1.2, rfl⟩
  let makeA : ∀ t : T,
      pairingCellFiber q t.1.1.1 t.1.1.2 →
        mckayWormaldDoubleLinkEndpoint q := fun t x =>
    ⟨(t.1.1.1, x.1), by
      refine ⟨?_, ?_⟩
      · intro h
        exact (SimpleGraph.ne_of_adj D t.2.1) (h.trans x.2)
      · rw [x.2, hprofile]
        simp [t.2.1]⟩
  let makeB : ∀ t : T,
      pairingCellFiber q t.1.2.1.1 t.1.2.1.2 →
        mckayWormaldSingleLinkEndpoint q := fun t x =>
    ⟨(t.1.2.1.1, x.1), by
      refine ⟨?_, ?_⟩
      · intro h
        exact (SimpleGraph.ne_of_adj S t.2.2.1) (h.trans x.2)
      · rw [x.2, hprofile]
        simp [t.2.2.1, hnotD _ _ t.2.2.1]⟩
  let makeC : ∀ t : T,
      pairingCellFiber q t.1.2.2.1 t.1.2.2.2 →
        mckayWormaldSingleLinkEndpoint q := fun t x =>
    ⟨(t.1.2.2.1, x.1), by
      refine ⟨?_, ?_⟩
      · intro h
        exact (SimpleGraph.ne_of_adj S t.2.2.2.1) (h.trans x.2)
      · rw [x.2, hprofile]
        simp [t.2.2.2.1, hnotD _ _ t.2.2.2.1]⟩
  let C := Σ t : T,
    pairingCellFiber q t.1.1.1 t.1.1.2 ×
      (pairingCellFiber q t.1.2.1.1 t.1.2.1.2 ×
        pairingCellFiber q t.1.2.2.1 t.1.2.2.2)
  let makePair : C → A := fun z => by
    rcases z with ⟨t, ⟨a, ⟨b, c⟩⟩⟩
    refine ⟨⟨makeA t a, (makeB t b, makeC t c)⟩, ?_⟩
    change
      (pairingCellMultiplicity q (makeB t b).1.1 (makeA t a).1.1 = 1) ∧
        (pairingCellMultiplicity q
          (q.1 (makeA t a).1).1 (q.1 (makeC t c).1).1 = 1)
    constructor
    · change pairingCellMultiplicity q t.1.2.1.1 t.1.1.1 = 1
      rw [hprofile]
      simp [t.2.2.2.2.1, hnotD _ _ t.2.2.2.2.1]
    · change pairingCellMultiplicity q
          (q.1 (t.1.1.1, a.1)).1
          (q.1 (t.1.2.2.1, c.1)).1 = 1
      rw [a.2, c.2, hprofile]
      simp [t.2.2.2.2.2, hnotD _ _ t.2.2.2.2.2]
  have hcast_a {s t : T} (h : s = t)
      (u : pairingCellFiber q s.1.1.1 s.1.1.2 ×
        (pairingCellFiber q s.1.2.1.1 s.1.2.1.2 ×
          pairingCellFiber q s.1.2.2.1 s.1.2.2.2)) :
      ((cast
          (congrArg
            (fun r : T => pairingCellFiber q r.1.1.1 r.1.1.2 ×
              (pairingCellFiber q r.1.2.1.1 r.1.2.1.2 ×
                pairingCellFiber q r.1.2.2.1 r.1.2.2.2)) h) u).1).1 = u.1.1 := by
    cases h
    rfl
  have hcast_b {s t : T} (h : s = t)
      (u : pairingCellFiber q s.1.1.1 s.1.1.2 ×
        (pairingCellFiber q s.1.2.1.1 s.1.2.1.2 ×
          pairingCellFiber q s.1.2.2.1 s.1.2.2.2)) :
      ((cast
          (congrArg
            (fun r : T => pairingCellFiber q r.1.1.1 r.1.1.2 ×
              (pairingCellFiber q r.1.2.1.1 r.1.2.1.2 ×
                pairingCellFiber q r.1.2.2.1 r.1.2.2.2)) h) u).2.1).1 =
        u.2.1.1 := by
    cases h
    rfl
  have hcast_c {s t : T} (h : s = t)
      (u : pairingCellFiber q s.1.1.1 s.1.1.2 ×
        (pairingCellFiber q s.1.2.1.1 s.1.2.1.2 ×
          pairingCellFiber q s.1.2.2.1 s.1.2.2.2)) :
      ((cast
          (congrArg
            (fun r : T => pairingCellFiber q r.1.1.1 r.1.1.2 ×
              (pairingCellFiber q r.1.2.1.1 r.1.2.1.2 ×
                pairingCellFiber q r.1.2.2.1 r.1.2.2.2)) h) u).2.2).1 =
        u.2.2.1 := by
    cases h
    rfl
  let e : A ≃ C := by
    refine
      { toFun := fun z => ⟨cellOf z, (aMem z, (bMem z, cMem z))⟩
        invFun := makePair
        left_inv := ?_
        right_inv := ?_ }
    · intro z
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        rfl
      · apply Prod.ext
        · apply Subtype.ext
          rfl
        · apply Subtype.ext
          rfl
    · rintro ⟨t, x⟩
      let z : A := makePair ⟨t, x⟩
      have hcell : cellOf z = t := by
        apply Subtype.ext
        dsimp [z, makePair, cellOf, makeA, makeB, makeC]
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · exact x.1.2
        · apply Prod.ext
          · apply Prod.ext
            · rfl
            · exact x.2.1.2
          · apply Prod.ext
            · rfl
            · exact x.2.2.2
      change (⟨cellOf z, (aMem z, (bMem z, cMem z))⟩ : C) = ⟨t, x⟩
      apply Sigma.ext hcell
      apply heq_of_cast_eq
        (congrArg
          (fun s : T => pairingCellFiber q s.1.1.1 s.1.1.2 ×
            (pairingCellFiber q s.1.2.1.1 s.1.2.1.2 ×
              pairingCellFiber q s.1.2.2.1 s.1.2.2.2)) hcell)
      apply Prod.ext
      · apply Subtype.ext
        calc
          _ = (aMem z).1 := hcast_a hcell _
          _ = x.1.1 := by rfl
      · apply Prod.ext
        · apply Subtype.ext
          calc
            _ = (bMem z).1 := hcast_b hcell _
            _ = x.2.1.1 := by rfl
        · apply Subtype.ext
          calc
            _ = (cMem z).1 := hcast_c hcell _
            _ = x.2.2.1 := by rfl
  have hCcard : Fintype.card C = 2 * Fintype.card T := by
    unfold C
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod]
    calc
      (∑ t : T,
          Fintype.card (pairingCellFiber q t.1.1.1 t.1.1.2) *
            (Fintype.card (pairingCellFiber q t.1.2.1.1 t.1.2.1.2) *
              Fintype.card (pairingCellFiber q t.1.2.2.1 t.1.2.2.2))) =
          ∑ _t : T, 2 * (1 * 1) := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [hcardA, hcardB, hcardC]
      _ = 2 * Fintype.card T := by simp [Nat.mul_comm]
  calc
    Fintype.card A = Fintype.card C := Fintype.card_congr e
    _ = 2 * Fintype.card T := hCcard

/-- The initial choices of the forward d-switching satisfying both source events `p2p4` and
`p5p6`. -/
def mckayWormaldDSwitchingForwardP1_p2p4_p5p6PairCarrier
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :=
  {z : mckayWormaldDSwitchingForwardInitialChoice p //
    mckayWormaldDSwitchingForwardP1_p2p4 p z ∧
      mckayWormaldDSwitchingForwardP1_p5p6 p z}

noncomputable instance
    mckayWormaldDSwitchingForwardP1_p2p4_p5p6PairCarrierFintype
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldDSwitchingForwardP1_p2p4_p5p6PairCarrier p) := by
  unfold mckayWormaldDSwitchingForwardP1_p2p4_p5p6PairCarrier
  infer_instance

/-- Replacing every selected endpoint by its partner is a bijection from the initial choices with
`p2p4 ∧ p5p6` to those with `p1p2 ∧ p6p8`. -/
noncomputable def mckayWormaldDSwitchingForwardP1_p2p4_p5p6PairCarrier_equiv_p1p2_p6p8
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    mckayWormaldDSwitchingForwardP1_p2p4_p5p6PairCarrier p.1.1.1.1 ≃
      mckayWormaldDSwitchingForwardP1_p1p2_p6p8PairCarrier p.1.1.1.1 := by
  let q := p.1.1.1.1
  let eD := mckayWormaldDoubleLinkEndpoint_mateEquiv q
  let eS := mckayWormaldSingleLinkEndpoint_mateEquiv q
  have hD (a : mckayWormaldDoubleLinkEndpoint q) :
      (eD a).1 = q.1 a.1 := by
    rfl
  have hS (b : mckayWormaldSingleLinkEndpoint q) :
      (eS b).1 = q.1 b.1 := by
    rfl
  have hDi (a : mckayWormaldDoubleLinkEndpoint q) :
      (eD.invFun a).1 = q.1 a.1 := by
    rfl
  have hSi (b : mckayWormaldSingleLinkEndpoint q) :
      (eS.invFun b).1 = q.1 b.1 := by
    rfl
  have hmateD (a : mckayWormaldDoubleLinkEndpoint q) :
      q.1 (q.1 a.1) = a.1 := by
    exact q.property.1 a.1
  have hmateS (b : mckayWormaldSingleLinkEndpoint q) :
      q.1 (q.1 b.1) = b.1 := by
    exact q.property.1 b.1
  let e :
      mckayWormaldDSwitchingForwardP1_p2p4_p5p6PairCarrier q ≃
        mckayWormaldDSwitchingForwardP1_p1p2_p6p8PairCarrier q :=
    { toFun := fun z =>
        ⟨⟨eD z.1.1, (eS z.1.2.1, eS z.1.2.2)⟩, by
          constructor
          · simp only [mckayWormaldDSwitchingForwardP1_p1p2,
              mckayWormaldDSwitchingForwardP1_p1p2Carrier]
            rw [hD, hS]
            exact z.2.2
          · simp only [mckayWormaldDSwitchingForwardP1_p6p8,
              mckayWormaldDSwitchingForwardP1_p6p8Carrier]
            rw [hD, hS, hmateD, hmateS]
            exact z.2.1⟩
      invFun := fun z =>
        ⟨⟨eD.invFun z.1.1, (eS.invFun z.1.2.1, eS.invFun z.1.2.2)⟩, by
          constructor
          · simp only [mckayWormaldDSwitchingForwardP1_p2p4,
              mckayWormaldDSwitchingForwardP1_p2p4Carrier]
            rw [hDi, hSi]
            exact z.2.2
          · simp only [mckayWormaldDSwitchingForwardP1_p5p6,
              mckayWormaldDSwitchingForwardP1_p5p6Carrier]
            rw [hDi, hSi, hmateS, hmateD]
            exact z.2.1⟩
      left_inv := by
        intro z
        apply Subtype.ext
        apply Prod.ext
        · exact eD.left_inv z.1.1
        · apply Prod.ext
          · exact eS.left_inv z.1.2.1
          · exact eS.left_inv z.1.2.2
      right_inv := by
        intro z
        apply Subtype.ext
        apply Prod.ext
        · exact eD.right_inv z.1.1
        · apply Prod.ext
          · exact eS.right_inv z.1.2.1
          · exact eS.right_inv z.1.2.2 }
  exact e

/-- The two cross intersections `p2p4 ∩ p5p6` and `p1p2 ∩ p6p8` have the same size. -/
theorem mckayWormaldDSwitchingForwardP1_p2p4_p5p6PairCarrier_card_eq_p1p2_p6p8
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype.card
        (mckayWormaldDSwitchingForwardP1_p2p4_p5p6PairCarrier p.1.1.1.1) =
      Fintype.card
        (mckayWormaldDSwitchingForwardP1_p1p2_p6p8PairCarrier p.1.1.1.1) := by
  exact Fintype.card_congr
    (mckayWormaldDSwitchingForwardP1_p2p4_p5p6PairCarrier_equiv_p1p2_p6p8
      i D S p)

/-- In a fixed `(D, S)` fibre of a class with no loops and no triple links, the cross
intersection `p2p4 ∩ p5p6` has exactly twice as many elements as the set of cell configurations
`mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S`. -/
theorem mckayWormaldDSwitchingForwardP1_p2p4_p5p6PairCarrier_card_eq_two_mul_cellCarrier_card
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype.card
        (mckayWormaldDSwitchingForwardP1_p2p4_p5p6PairCarrier p.1.1.1.1) =
      2 * Fintype.card
        (mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S) := by
  calc
    Fintype.card
          (mckayWormaldDSwitchingForwardP1_p2p4_p5p6PairCarrier p.1.1.1.1) =
        Fintype.card
          (mckayWormaldDSwitchingForwardP1_p1p2_p6p8PairCarrier p.1.1.1.1) :=
      mckayWormaldDSwitchingForwardP1_p2p4_p5p6PairCarrier_card_eq_p1p2_p6p8 i D S p
    _ = 2 * Fintype.card
          (mckayWormaldDSwitchingForwardP1_p1p2_p6p8CellCarrier D S) :=
      mckayWormaldDSwitchingForwardP1_p1p2_p6p8PairCarrier_card_eq_two_mul_cellCarrier_card
        i D S hiell hit p

end
end
end Games.FeigeKilian
