import Games.FeigeKilian.McKayWormald.Lemma34.CarrierRatio

/-!
# McKay–Wormald: the configuration class of a fixed double-link graph

The pairings whose double-link graph is a fixed simple graph `D` lie in the configuration class
with no loops, exactly `|E(D)|` double links, and no triple links. This file defines that class
index, `mckayWormaldFixedDClassIndex D`, and records its three counts, so that the results for a
fixed `D` can be applied for every ordered edge without a separate hypothesis on the index.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

theorem mckayWormaldSimpleGraph_edgeFinset_card_lt_classIndexBound
    {n : ℕ} (D : SimpleGraph (Fin n)) :
    D.edgeFinset.card < Fintype.card (Fin n × Fin n) + 1 := by
  classical
  have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := D)
  simp only [Fintype.card_prod, Fintype.card_fin] at h ⊢
  have hchoose : n.choose 2 ≤ n ^ 2 := Nat.choose_le_pow n 2
  have hnn : D.edgeFinset.card ≤ n * n := by
    exact h.trans (by simpa [pow_two] using hchoose)
  omega

/-- The class index with no loops, `|E(D)|` double links and no triple links. -/
def mckayWormaldFixedDClassIndex {n d : ℕ}
    (D : SimpleGraph (Fin n)) : mckayWormaldClassIndex n d :=
  ⟨⟨0, Nat.zero_lt_succ _⟩,
    ⟨⟨D.edgeFinset.card,
      mckayWormaldSimpleGraph_edgeFinset_card_lt_classIndexBound D⟩,
      ⟨0, Nat.zero_lt_succ _⟩⟩⟩

theorem mckayWormaldFixedDClassIndex_loopCount
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    ((mckayWormaldFixedDClassIndex (d := d) D).1.1 : ℕ) = 0 := by
  rfl

theorem mckayWormaldFixedDClassIndex_doubleLinkCount
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    ((mckayWormaldFixedDClassIndex (d := d) D).2.1.1 : ℕ) = D.edgeFinset.card := by
  rfl

theorem mckayWormaldFixedDClassIndex_tripleLinkCount
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    ((mckayWormaldFixedDClassIndex (d := d) D).2.2.1 : ℕ) = 0 := by
  rfl

end
end
end Games.FeigeKilian
