import Games.FeigeKilian.McKayWormald.P1Shared.ThreeSupportCard
import Games.FeigeKilian.McKayWormald.SupportEdges.ThreeIncidence

/-!
# McKay--Wormald: cell reindex for the shared `P₁` pairs

For a fixed double-link graph `D` and residual graph `S`, a `p₁p₂ ∩ p₅p₆` selected pair is
determined at cell level by an oriented double edge `v-u`, an oriented residual edge `x-x'`, and
residual cross-edges `x-v` and `x'-u`.  The double-link endpoint has two point choices in its
cell pair and the single-link endpoint one, so each pairing of the `(D, S)` fibre has exactly twice
as many selected pairs as there are such cell quadruples.  The three `S`-edges of a quadruple are
the support edges to which `Games.FeigeKilian.McKayWormald.P1Shared.ShapeEmbedding` applies the
three-support incidence.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The cell quadruples `((x, x'), (v, u))` with `v-u` an edge of `D` and `x-x'`, `x-v`, `x'-u`
edges of `S`: the cell-level data of the shared `P₁` intersection `p₁p₂ ∩ p₅p₆`. -/
def mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier
    {n : ℕ} (D S : SimpleGraph (Fin n)) :=
  {t : (Fin n × Fin n) × (Fin n × Fin n) //
    D.Adj t.2.1 t.2.2 ∧
      S.Adj t.1.1 t.1.2 ∧
      S.Adj t.1.1 t.2.1 ∧
      S.Adj t.1.2 t.2.2}

noncomputable instance mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrierFintype
    {n : ℕ} (D S : SimpleGraph (Fin n)) :
    Fintype (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S) := by
  unfold mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier
  infer_instance

set_option linter.constructorNameAsVariable false in
/-- For a class with no loops and no triple links, every pairing in the `(D, S)` fibre has exactly
`2 · #(cell quadruples)` selected `p₁p₂ ∩ p₅p₆` pairs. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier_card_eq_two_mul_cellCarrier_card
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D S : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    Fintype.card (mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier p) =
      2 * Fintype.card
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S) := by
  let q := p.1.1.1.1
  let A := mckayWormaldDSwitchingForwardP1_p1p2_p5p6PairCarrier p
  let T := mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S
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
    let b := z.1.2
    let h1 : pairingCellMultiplicity q b.1.1 a.1.1 = 1 := by
      simpa [q, mckayWormaldDSwitchingForwardP1_p1p2Carrier] using z.2.1
    let h2 : pairingCellMultiplicity q (q.1 b.1).1 (q.1 a.1).1 = 1 := by
      simpa [q, mckayWormaldDSwitchingForwardP1_p5p6Carrier] using z.2.2
    ⟨((b.1.1, (q.1 b.1).1), (a.1.1, (q.1 a.1).1)), by
      refine ⟨hDfromTwo a.1.1 (q.1 a.1).1 a.2.1 a.2.2, ?_, ?_, ?_⟩
      · exact hSfromOne b.1.1 (q.1 b.1).1 b.2.2
      · exact hSfromOne b.1.1 a.1.1 h1
      · exact hSfromOne (q.1 b.1).1 (q.1 a.1).1 h2⟩
  have hcardA (t : T) :
      Fintype.card (pairingCellFiber q t.1.2.1 t.1.2.2) = 2 := by
    change pairingCellMultiplicity q t.1.2.1 t.1.2.2 = 2
    rw [hprofile]
    simp [t.2.1]
  have hcardB (t : T) :
      Fintype.card (pairingCellFiber q t.1.1.1 t.1.1.2) = 1 := by
    change pairingCellMultiplicity q t.1.1.1 t.1.1.2 = 1
    rw [hprofile]
    simp [t.2.2.1, hnotD _ _ t.2.2.1]
  let aMem : ∀ z : A,
      pairingCellFiber q (cellOf z).1.2.1 (cellOf z).1.2.2 := fun z => by
    dsimp [cellOf]
    exact ⟨z.1.1.1.2, rfl⟩
  let bMem : ∀ z : A,
      pairingCellFiber q (cellOf z).1.1.1 (cellOf z).1.1.2 := fun z => by
    dsimp [cellOf]
    exact ⟨z.1.2.1.2, rfl⟩
  let makeA : ∀ t : T,
      pairingCellFiber q t.1.2.1 t.1.2.2 →
        mckayWormaldDoubleLinkEndpoint q := fun t x =>
    ⟨(t.1.2.1, x.1), by
      refine ⟨?_, ?_⟩
      · intro h
        exact (SimpleGraph.ne_of_adj D t.2.1) (h.trans x.2)
      · rw [x.2, hprofile]
        simp [t.2.1]⟩
  let makeB : ∀ t : T,
      pairingCellFiber q t.1.1.1 t.1.1.2 →
        mckayWormaldSingleLinkEndpoint q := fun t x =>
    ⟨(t.1.1.1, x.1), by
      refine ⟨?_, ?_⟩
      · intro h
        exact (SimpleGraph.ne_of_adj S t.2.2.1) (h.trans x.2)
      · rw [x.2, hprofile]
        simp [t.2.2.1, hnotD _ _ t.2.2.1]⟩
  let C := Σ t : T,
    pairingCellFiber q t.1.2.1 t.1.2.2 ×
      pairingCellFiber q t.1.1.1 t.1.1.2
  let makePair : C → A := fun z => by
    rcases z with ⟨t, ⟨a, b⟩⟩
    refine ⟨(makeA t a, makeB t b), ?_⟩
    change pairingCellMultiplicity q t.1.1.1 t.1.2.1 = 1 ∧
      pairingCellMultiplicity q
        (q.1 (t.1.1.1, b.1)).1
        (q.1 (t.1.2.1, a.1)).1 = 1
    constructor
    · rw [hprofile]
      simp [t.2.2.2.1, hnotD _ _ t.2.2.2.1]
    · rw [b.2, a.2, hprofile]
      simp [t.2.2.2.2, hnotD _ _ t.2.2.2.2]
  have hcast_fst {s t : T} (h : s = t)
      (u : pairingCellFiber q s.1.2.1 s.1.2.2 ×
        pairingCellFiber q s.1.1.1 s.1.1.2) :
      ((cast
          (congrArg
            (fun r : T =>
              pairingCellFiber q r.1.2.1 r.1.2.2 ×
                pairingCellFiber q r.1.1.1 r.1.1.2) h) u).1).1 =
        u.1.1 := by
    cases h
    rfl
  have hcast_snd {s t : T} (h : s = t)
      (u : pairingCellFiber q s.1.2.1 s.1.2.2 ×
        pairingCellFiber q s.1.1.1 s.1.1.2) :
      ((cast
          (congrArg
            (fun r : T =>
              pairingCellFiber q r.1.2.1 r.1.2.2 ×
                pairingCellFiber q r.1.1.1 r.1.1.2) h) u).2).1 =
        u.2.1 := by
    cases h
    rfl
  let e : A ≃ C := by
    refine
      { toFun := fun z => ⟨cellOf z, (aMem z, bMem z)⟩
        invFun := makePair
        left_inv := ?_
        right_inv := ?_ }
    · intro z
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        apply Prod.ext <;> rfl
      · apply Subtype.ext
        apply Prod.ext <;> rfl
    · rintro ⟨t, x⟩
      let z : A := makePair ⟨t, x⟩
      have hcell : cellOf z = t := by
        apply Subtype.ext
        dsimp [z, makePair, cellOf, makeA, makeB]
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · exact x.2.2
        · apply Prod.ext
          · rfl
          · exact x.1.2
      change (⟨cellOf z, (aMem z, bMem z)⟩ : C) = ⟨t, x⟩
      apply Sigma.ext hcell
      apply heq_of_cast_eq
        (congrArg
          (fun s : T =>
            pairingCellFiber q s.1.2.1 s.1.2.2 ×
              pairingCellFiber q s.1.1.1 s.1.1.2) hcell)
      apply Prod.ext
      · apply Subtype.ext
        calc
          _ = (aMem z).1 := hcast_fst hcell _
          _ = x.1.1 := by rfl
      · apply Subtype.ext
        calc
          _ = (bMem z).1 := hcast_snd hcell _
          _ = x.2.1 := by rfl
  have hCcard : Fintype.card C = 2 * Fintype.card T := by
    unfold C
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod]
    calc
      (∑ t : T,
          Fintype.card (pairingCellFiber q t.1.2.1 t.1.2.2) *
            Fintype.card (pairingCellFiber q t.1.1.1 t.1.1.2)) =
          ∑ _t : T, 2 * 1 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [hcardA, hcardB]
      _ = 2 * Fintype.card T := by simp [Nat.mul_comm]
  calc
    Fintype.card A = Fintype.card C := Fintype.card_congr e
    _ = 2 * Fintype.card T := hCcard

end
end
end Games.FeigeKilian
