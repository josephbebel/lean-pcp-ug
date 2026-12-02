import Probability.FDist.Partition
import Games.General.Basic

/-!
# Tensor (product) of two two-prover games

`G₁.tensor G₂` is the game in which the verifier samples one question pair from each of `G₁` and
`G₂` independently, hands each prover *both* of its questions at once, and accepts iff both
constraints are satisfied.

This is one step of parallel repetition without indices: `G^(k+1)` is `G^k ⊗ G` up to
reindexing.  Stating the fortification induction (`Games.Fortification.TensorPower`) on `tensor`
rather than on `Game.parallelRepeat` keeps `Fin`-vector reindexing out of the mathematical
argument, and matches the shape of the induction step (an already-played game against one fresh
round).
-/

namespace Games

open scoped BigOperators

noncomputable section

namespace Game
open Probability

variable {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]

/-- Rearrange a pair of question pairs into a pair of prover views. -/
def tensorShuffle : ((X₁ × Y₁) × (X₂ × Y₂)) → ((X₁ × X₂) × (Y₁ × Y₂)) :=
  fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))

omit [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂] in
@[simp]
theorem tensorShuffle_apply (w : (X₁ × Y₁) × (X₂ × Y₂)) :
    tensorShuffle w = ((w.1.1, w.2.1), (w.1.2, w.2.2)) := rfl

/-- **The tensor of two games.**  Independent question pairs, both constraints must hold. -/
def tensor (G₁ : Game X₁ Y₁ A₁ B₁) (G₂ : Game X₂ Y₂ A₂ B₂) :
    Game (X₁ × X₂) (Y₁ × Y₂) (A₁ × A₂) (B₁ × B₂) where
  q := (G₁.q.prod G₂.q).map tensorShuffle
  accept := fun x y a b => G₁.accept x.1 y.1 a.1 b.1 ∧ G₂.accept x.2 y.2 a.2 b.2

@[simp]
theorem tensor_q (G₁ : Game X₁ Y₁ A₁ B₁) (G₂ : Game X₂ Y₂ A₂ B₂) :
    (G₁.tensor G₂).q = (G₁.q.prod G₂.q).map tensorShuffle := rfl

@[simp]
theorem tensor_wins (G₁ : Game X₁ Y₁ A₁ B₁) (G₂ : Game X₂ Y₂ A₂ B₂)
    (x : X₁ × X₂) (y : Y₁ × Y₂) (a : A₁ × A₂) (b : B₁ × B₂) :
    (G₁.tensor G₂).wins x y a b ↔
      (G₁.wins x.1 y.1 a.1 b.1 ∧ G₂.wins x.2 y.2 a.2 b.2) := Iff.rfl

/-- The `G₁`-half of the tensor acceptance event under a strategy `σ`: the outer constraint is
satisfied by the `G₁`-components of the two answers. -/
def tensorLeftWins (G₁ : Game X₁ Y₁ A₁ B₁)
    (σ : Strategy (X₁ × X₂) (Y₁ × Y₂) (A₁ × A₂) (B₁ × B₂))
    (w : (X₁ × Y₁) × (X₂ × Y₂)) : Prop :=
  G₁.wins w.1.1 w.1.2 (σ.1 (w.1.1, w.2.1)).1 (σ.2 (w.1.2, w.2.2)).1

/-- The `G₂`-half of the tensor acceptance event under a strategy `σ`. -/
def tensorRightWins (G₂ : Game X₂ Y₂ A₂ B₂)
    (σ : Strategy (X₁ × X₂) (Y₁ × Y₂) (A₁ × A₂) (B₁ × B₂))
    (w : (X₁ × Y₁) × (X₂ × Y₂)) : Prop :=
  G₂.wins w.2.1 w.2.2 (σ.1 (w.1.1, w.2.1)).2 (σ.2 (w.1.2, w.2.2)).2

/-- Winning is an arbitrary predicate; decidability is supplied classically.  Global (not
`local`) so that downstream files synthesise the *same* instance. -/
instance tensorLeftWinsDecidable (G₁ : Game X₁ Y₁ A₁ B₁)
    (σ : Strategy (X₁ × X₂) (Y₁ × Y₂) (A₁ × A₂) (B₁ × B₂)) :
    DecidablePred (tensorLeftWins (X₂ := X₂) (Y₂ := Y₂) (A₂ := A₂) (B₂ := B₂) G₁ σ) := by
  classical
  exact Classical.decPred _

instance tensorRightWinsDecidable (G₂ : Game X₂ Y₂ A₂ B₂)
    (σ : Strategy (X₁ × X₂) (Y₁ × Y₂) (A₁ × A₂) (B₁ × B₂)) :
    DecidablePred (tensorRightWins (X₁ := X₁) (Y₁ := Y₁) (A₁ := A₁) (B₁ := B₁) G₂ σ) := by
  classical
  exact Classical.decPred _

/-- The winning probability of a strategy for `G₁ ⊗ G₂`, computed on the underlying independent
pair of question pairs. -/
theorem winProb_tensor (G₁ : Game X₁ Y₁ A₁ B₁) (G₂ : Game X₂ Y₂ A₂ B₂)
    (σ : Strategy (X₁ × X₂) (Y₁ × Y₂) (A₁ × A₂) (B₁ × B₂)) :
    (G₁.tensor G₂).winProb σ =
      (G₁.q.prod G₂.q).prob (fun w =>
        tensorLeftWins G₁ σ w ∧ tensorRightWins G₂ σ w) := by
  classical
  unfold winProb
  rw [tensor_q, FDist.prob_map_preimage]
  exact FDist.prob_congr _ (fun _ => Iff.rfl)

end Game

end

end Games
