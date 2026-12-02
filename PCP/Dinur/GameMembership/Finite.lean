import UniqueGames.DKKMS.Statements

/-!
# Value one is satisfiability

A bundled game has value one exactly when some finite labeling satisfies every edge.
-/

namespace PCP.Dinur
section

/-- A bundled game has an assignment of value `1` exactly when some assignment satisfies every
edge. -/
theorem bundledGame_yes_one_iff_satisfiable (G : UniqueGames.DKKMS.BundledGame) :
    G.Yes 1 ↔ G.game.IsSatisfiable := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hpos : (0 : ℝ) < G.game.edges.card := by
      exact_mod_cast Finset.card_pos.mpr G.game.edges_nonempty
    change 1 ≤ ((G.game.edges.filter fun e => G.game.satisfies c e).card : ℝ) /
      (G.game.edges.card : ℝ) at hc
    have hge : (G.game.edges.card : ℝ) ≤
        (G.game.edges.filter fun e => G.game.satisfies c e).card := by
      have := (le_div_iff₀ hpos).mp hc
      simpa only [one_mul] using this
    have hcard : (G.game.edges.filter fun e => G.game.satisfies c e).card =
        G.game.edges.card := by
      apply Nat.le_antisymm (Finset.card_filter_le _ _)
      exact_mod_cast hge
    exact Finset.card_filter_eq_iff.mp hcard
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hpos : (0 : ℝ) < G.game.edges.card := by
      exact_mod_cast Finset.card_pos.mpr G.game.edges_nonempty
    have hcard : (G.game.edges.filter fun e => G.game.satisfies c e).card =
        G.game.edges.card := Finset.card_filter_eq_iff.mpr hc
    change 1 ≤ ((G.game.edges.filter fun e => G.game.satisfies c e).card : ℝ) /
      (G.game.edges.card : ℝ)
    rw [hcard]
    simp [ne_of_gt hpos]

end
end PCP.Dinur
