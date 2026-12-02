import Games.General.Basic

/-!
# Relabelling a game along type equivalences

A two-prover game does not care how its question and answer types are *presented*: transporting
`G` along equivalences `X' ≃ X`, `Y' ≃ Y`, `A ≃ A'`, `B ≃ B'` gives a game with the same value.

Relabelling lets a result proved for one indexing of the `k`-fold repetition be
restated for another, for instance moving between `Fin k → X` (`Game.parallelRepeat`) and the
left-associated iterated product used by `Games.Fortification.tensorPow`.

Strategies transport too, in both directions (`pullStrategy` / `pushStrategy`), and the
correspondence preserves winning probability exactly (`winProb_relabel`), which is what makes
`value_relabel` an equality rather than an inequality.
-/

namespace Games

open scoped BigOperators

noncomputable section

namespace Game
open Probability

variable {X Y A B X' Y' A' B' : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B']

/-- **Relabelling.**  Transport `G` along equivalences of the question and answer types.

The question equivalences point *into* `G`'s types and the answer equivalences point *out of*
them, which is the variance that makes strategies compose without any `symm`. -/
def relabel (G : Game X Y A B) (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A ≃ A') (eb : B ≃ B') :
    Game X' Y' A' B' where
  q := G.q.map (fun z => (ex.symm z.1, ey.symm z.2))
  accept := fun x' y' a' b' => G.accept (ex x') (ey y') (ea.symm a') (eb.symm b')

@[simp]
theorem relabel_q (G : Game X Y A B) (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A ≃ A') (eb : B ≃ B') :
    (G.relabel ex ey ea eb).q = G.q.map (fun z => (ex.symm z.1, ey.symm z.2)) := rfl

@[simp]
theorem relabel_wins (G : Game X Y A B) (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A ≃ A') (eb : B ≃ B')
    (x' : X') (y' : Y') (a' : A') (b' : B') :
    (G.relabel ex ey ea eb).wins x' y' a' b' ↔
      G.wins (ex x') (ey y') (ea.symm a') (eb.symm b') := Iff.rfl

/-- Transport a strategy for the relabelled game back to the original. -/
def pullStrategy (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A ≃ A') (eb : B ≃ B')
    (σ' : Strategy X' Y' A' B') : Strategy X Y A B :=
  (fun x => ea.symm (σ'.1 (ex.symm x)), fun y => eb.symm (σ'.2 (ey.symm y)))

/-- Transport a strategy for the original game to the relabelled one. -/
def pushStrategy (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A ≃ A') (eb : B ≃ B')
    (σ : Strategy X Y A B) : Strategy X' Y' A' B' :=
  (fun x' => ea (σ.1 (ex x')), fun y' => eb (σ.2 (ey y')))

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] in
@[simp]
theorem pullStrategy_pushStrategy (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A ≃ A') (eb : B ≃ B')
    (σ : Strategy X Y A B) :
    pullStrategy ex ey ea eb (pushStrategy ex ey ea eb σ) = σ := by
  ext x <;> simp [pullStrategy, pushStrategy]

/-- **Relabelling preserves winning probabilities exactly.** -/
theorem winProb_relabel (G : Game X Y A B) (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A ≃ A')
    (eb : B ≃ B') (σ' : Strategy X' Y' A' B') :
    (G.relabel ex ey ea eb).winProb σ' = G.winProb (pullStrategy ex ey ea eb σ') := by
  classical
  unfold winProb
  rw [relabel_q, FDist.prob_map_preimage]
  refine FDist.prob_congr G.q ?_
  intro z
  simp [relabel, wins, pullStrategy]

/-- **Relabelling preserves the value.** -/
theorem value_relabel (G : Game X Y A B) [Nonempty A] [Nonempty B] [Nonempty A'] [Nonempty B']
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A ≃ A') (eb : B ≃ B') :
    (G.relabel ex ey ea eb).value = G.value := by
  classical
  refine le_antisymm ?_ ?_
  · refine value_le_of_forall_strategy _ ?_
    intro σ'
    rw [winProb_relabel]
    exact G.strategyValue_le_value _
  · refine value_le_of_forall_strategy _ ?_
    intro σ
    have h := (G.relabel ex ey ea eb).strategyValue_le_value (pushStrategy ex ey ea eb σ)
    rwa [winProb_relabel, pullStrategy_pushStrategy] at h

end Game

end

end Games
