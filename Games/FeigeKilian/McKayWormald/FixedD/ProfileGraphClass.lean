import Games.FeigeKilian.McKayWormald.GraphClass
import Games.FeigeKilian.McKayWormald.FixedD.Fiber

/-!
# McKay–Wormald: the graph class of a fixed profile

For the constant degree sequence `k = d`, pairings of the dependent port type
`Σ v, Fin (k v)` are equivalent to pairings of `Fin n × Fin d`. This file uses that equivalence
to identify the McKay–Wormald graph class `𝒞(L, H; k)`, for the complete support graph `L` and the
multigraph `H` with multiplicity `2` on the edges of `D` and `1` on those of `S`, with the fixed
double-link/single-link fiber `mckayWormaldDoubleLinkSingleLinkFiber i D S` of a class with no
loops and no triple links (`mckayWormaldGraphClass_fixedProfileEquiv`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The complete support graph on `Fin n` (every pair adjacent, loops included), which
prescribes the multiplicity of every cell pair. -/
noncomputable def mckayWormaldCompleteSupportGraph (n : ℕ) :
    MckayWormaldSupportGraph (Fin n) where
  Adj _ _ := True
  adj_comm := by intro u v; simp
  loop := by intro v; trivial

/-- The multigraph with multiplicity `2` on the edges of `D`, `1` on the edges of `S` not in
`D`, and `0` elsewhere (in particular on loops). -/
noncomputable def mckayWormaldFixedProfileMultigraph {n : ℕ}
    (D S : SimpleGraph (Fin n)) : MckayWormaldMultigraph (Fin n) := by
  classical
  exact
    { multiplicity := fun u v =>
        if D.Adj u v then 2 else if S.Adj u v then 1 else 0
      multiplicity_comm := by
        intro u v
        by_cases hD : D.Adj u v
        · have hD' : D.Adj v u := (D.adj_comm u v).mp hD
          rw [ite_eq_left hD, ite_eq_left hD']
        · have hD' : ¬ D.Adj v u := by
            intro h
            exact hD ((D.adj_comm u v).mpr h)
          by_cases hS : S.Adj u v
          · have hS' : S.Adj v u := (S.adj_comm u v).mp hS
            rw [ite_eq_right hD, ite_eq_left hS, ite_eq_right hD', ite_eq_left hS']
          · have hS' : ¬ S.Adj v u := by
              intro h
              exact hS ((S.adj_comm u v).mpr h)
            rw [ite_eq_right hD, ite_eq_right hS, ite_eq_right hD', ite_eq_right hS'] }

theorem mckayWormaldFixedProfileMultigraph_required_eq_multiplicity {n : ℕ}
    (D S : SimpleGraph (Fin n)) (u v : Fin n) :
    mckayWormaldRequiredCellMultiplicity (mckayWormaldFixedProfileMultigraph D S) u v =
      (mckayWormaldFixedProfileMultigraph D S).multiplicity u v := by
  classical
  by_cases huv : u = v
  · subst v
    simp [mckayWormaldRequiredCellMultiplicity, mckayWormaldFixedProfileMultigraph]
  · simp only [mckayWormaldRequiredCellMultiplicity, huv, ↓reduceIte]

/-- Pairings of the dependent port type `Σ v, Fin d` are equivalent to pairings of
`Fin n × Fin d`. -/
noncomputable def mckayWormaldConstantDegreePairingEquiv {n d : ℕ} :
    FinitePairingOn (mckayWormaldPort (fun _ : Fin n => d)) ≃
      FinitePairingOn (Fin n × Fin d) where
  toFun := mckayWormaldConstantDegreePairing
  invFun := fun q =>
    mckayWormaldPairingConjugate
      (mckayWormaldConstantDegreePortEquiv n d).symm q
  left_inv p := by
    apply Subtype.ext
    funext x
    simp [mckayWormaldConstantDegreePairing, mckayWormaldPairingConjugate]
  right_inv p := by
    apply Subtype.ext
    funext x
    simp [mckayWormaldConstantDegreePairing, mckayWormaldPairingConjugate]

lemma mckayWormaldConstantDegreePairingEquiv_apply_inv {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    mckayWormaldConstantDegreePairing
        ((mckayWormaldConstantDegreePairingEquiv (n := n) (d := d)).invFun q) = q := by
  change (mckayWormaldConstantDegreePairingEquiv (n := n) (d := d)).toFun
      ((mckayWormaldConstantDegreePairingEquiv (n := n) (d := d)).invFun q) = q
  exact (mckayWormaldConstantDegreePairingEquiv (n := n) (d := d)).right_inv q

lemma mckayWormaldConstantDegreePairingEquiv_inv_apply {n d : ℕ}
    (p : FinitePairingOn (mckayWormaldPort (fun _ : Fin n => d))) :
    (mckayWormaldConstantDegreePairingEquiv (n := n) (d := d)).invFun
        ((mckayWormaldConstantDegreePairingEquiv (n := n) (d := d)).toFun p) = p := by
  exact (mckayWormaldConstantDegreePairingEquiv (n := n) (d := d)).left_inv p

/-- A pairing in the graph class of the profile `(D, S)` lies in the fixed `(D, S)` fiber of a
class with no loops, no triple links and `|E(D)|` double links, when `D` and `S` are disjoint. -/
noncomputable def mckayWormaldGraphClass_to_fixedProfile {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hdisjoint : Disjoint D S)
    (z : mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
      (mckayWormaldFixedProfileMultigraph D S) (fun _ : Fin n => d)) :
      mckayWormaldDoubleLinkSingleLinkFiber i D S := by
  classical
  let q := mckayWormaldConstantDegreePairing z.1
  have hprofile : ∀ u v : Fin n,
      pairingCellMultiplicity q u v =
        if D.Adj u v then 2 else if S.Adj u v then 1 else 0 := by
    intro u v
    calc
      pairingCellMultiplicity q u v =
          mckayWormaldCellMultiplicity (fun _ : Fin n => d) z.1 u v :=
        (mckayWormaldConstantDegreeCellMultiplicity_eq z.1 u v).symm
      _ = mckayWormaldRequiredCellMultiplicity
          (mckayWormaldFixedProfileMultigraph D S) u v := z.2.1 u v trivial
      _ = (mckayWormaldFixedProfileMultigraph D S).multiplicity u v :=
        mckayWormaldFixedProfileMultigraph_required_eq_multiplicity D S u v
      _ = _ := by rfl
  have hbound : ∀ u v : Fin n, pairingCellMultiplicity q u v ≤ 2 := by
    intro u v
    rw [hprofile u v]
    split_ifs <;> omega
  have hdiag : ∀ v : Fin n, pairingCellMultiplicity q v v = 0 := by
    intro v
    rw [hprofile v v]
    simp
  have hloops : mckayWormaldLoopPairCount q = 0 := by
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
  have hSgraph : mckayWormaldSingleLinkGraph q = S := by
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
        have hDmem : s(u, v) ∈ D.edgeSet := (SimpleGraph.mem_edgeSet D).mpr hD
        have hSmem : s(u, v) ∈ S.edgeSet := (SimpleGraph.mem_edgeSet S).mpr hS
        exact (Set.disjoint_left.mp hdisjointEdge hDmem) hSmem
      refine ⟨SimpleGraph.ne_of_adj S hS, ?_⟩
      rw [hprofile u v]
      simp [hD, hS]
  have hdouble : mckayWormaldDoubleLinkCount q = D.edgeFinset.card := by
    rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
    rw [hDgraph]
  let pc : mckayWormaldTruncatedCarrier n d := ⟨q, by
    constructor
    · intro v
      exact hbound v v
    · intro u v huv
      exact hbound u v |>.trans (by omega)⟩
  have hclass : mckayWormaldClassIndexOf pc = i := by
    apply Prod.ext
    · apply Fin.ext
      change mckayWormaldLoopPairCount q = (i.1.1 : ℕ)
      omega
    · apply Prod.ext
      · apply Fin.ext
        change mckayWormaldDoubleLinkCount q = (i.2.1.1 : ℕ)
        exact hdouble.trans hidouble.symm
      · apply Fin.ext
        change mckayWormaldTripleLinkCount q = (i.2.2.1 : ℕ)
        omega
  refine ⟨⟨⟨pc, hclass⟩, ?_⟩, ?_⟩
  · simpa [pc] using hDgraph
  · simpa [pc] using hSgraph

/-- A pairing in the fixed `(D, S)` fiber of a class with no loops and no triple links lies in
the graph class of the profile `(D, S)`. -/
noncomputable def mckayWormaldFixedProfile_to_graphClass {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (z : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
      mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
        (mckayWormaldFixedProfileMultigraph D S) (fun _ : Fin n => d) := by
  classical
  let q :=
    (mckayWormaldConstantDegreePairingEquiv (n := n) (d := d)).invFun z.1.1.1.1
  refine ⟨q, ?_⟩
  constructor
  · intro u v huv
    have hcell :=
      mckayWormaldDoubleLinkSingleLinkFiber_cellMultiplicity_eq_profile
        i D S hiell hit z u v
    calc
      mckayWormaldCellMultiplicity (fun _ : Fin n => d) q u v =
          pairingCellMultiplicity
            (mckayWormaldConstantDegreePairing q) u v :=
        mckayWormaldConstantDegreeCellMultiplicity_eq q u v
      _ = pairingCellMultiplicity z.1.1.1.1 u v := by
        rw [mckayWormaldConstantDegreePairingEquiv_apply_inv]
      _ = if D.Adj u v then 2 else if S.Adj u v then 1 else 0 := hcell
      _ = mckayWormaldRequiredCellMultiplicity
          (mckayWormaldFixedProfileMultigraph D S) u v := by
        symm
        exact mckayWormaldFixedProfileMultigraph_required_eq_multiplicity D S u v
  · intro u v huv
    exact (huv trivial).elim

/-- For disjoint `D, S` and a class with no loops, no triple links and `|E(D)|` double links,
the graph class of the profile `(D, S)` is equivalent to the fixed `(D, S)` fiber. -/
noncomputable def mckayWormaldGraphClass_fixedProfileEquiv {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hdisjoint : Disjoint D S) :
    mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
      (mckayWormaldFixedProfileMultigraph D S) (fun _ : Fin n => d) ≃
        mckayWormaldDoubleLinkSingleLinkFiber i D S where
  toFun := mckayWormaldGraphClass_to_fixedProfile i D S hiell hidouble hit hdisjoint
  invFun := mckayWormaldFixedProfile_to_graphClass i D S hiell hit
  left_inv z := by
    apply Subtype.ext
    change
      (mckayWormaldConstantDegreePairingEquiv (n := n) (d := d)).invFun
          ((mckayWormaldConstantDegreePairingEquiv (n := n) (d := d)).toFun z.1) = z.1
    exact mckayWormaldConstantDegreePairingEquiv_inv_apply z.1
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change
      ((mckayWormaldConstantDegreePairingEquiv (n := n) (d := d)).toFun
        ((mckayWormaldConstantDegreePairingEquiv (n := n) (d := d)).invFun
          z.1.1.1.1)).1 x =
        z.1.1.1.1.1 x
    have hpair :=
      mckayWormaldConstantDegreePairingEquiv_apply_inv z.1.1.1.1
    exact congrFun (congrArg Subtype.val hpair) x

end
end
end Games.FeigeKilian
