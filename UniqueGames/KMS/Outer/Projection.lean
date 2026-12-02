import UniqueGames.KMS.Outer.BaseGame
import UniqueGames.DKKMS.Soundness.OuterGameSetup
import Games.Projection.Basic

/-!
# Projection encoding of the one-coordinate point game

The equation-versus-variable game `pointBaseGame` is not syntactically a projection game: the
equation prover's answer must satisfy the equation, while the variable prover's answer is checked
only on the retained variables. Swapping the two question sides makes the equation answer the
input of a projection, and repairing that answer at the variable `inst.repr e` when it does not
satisfy `e` (`fixEq`) gives a game `pointBaseProjectionGame` with the same value, also under
parallel repetition. Rao's parallel repetition theorem for projection games then bounds the value
of the repeated point game (`pointBaseGame_parallelRepeat_value_le_exp`).
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open Games
open ConstantRegime
open DKKMS
open UniqueGames.DKKMS.ThreeLin Boolean

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-! ## The swapped projection game -/

/-- The assignment that agrees with `b` on `V` and is `0` off `V`. -/
def pointBaseRestrict (V : Finset ι) (b : Space ι) : Space ι :=
  fun i => if i ∈ V then b i else 0

/-- The projection game obtained from `pointBaseGame` by swapping the question sides: the
variable question comes first, and the projection sends an equation answer `b` to
`fixEq inst e b` restricted to the retained variables. -/
def pointBaseProjectionGame
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ProjectionGame (PointBaseRightQuestion ι q) (PointBaseLeftQuestion ι E q)
      (Space ι) (Space ι) :=
  { q := (pointBaseQuestionDist inst β q hβ0 hβ1).map Prod.swap
    proj := fun y x b => pointBaseRestrict y.1 (fixEq inst x.1 b) }

/-- A `pointBaseGame` strategy viewed in the swapped projection game; the variable answer is
restricted to the retained variables. -/
def pointBaseStrategyToProjection
    {q : ℕ}
    (σ : Strategy (PointBaseLeftQuestion ι E q) (PointBaseRightQuestion ι q)
      (Space ι) (Space ι)) :
    Strategy (PointBaseRightQuestion ι q) (PointBaseLeftQuestion ι E q)
      (Space ι) (Space ι) :=
  (fun y => pointBaseRestrict y.1 (σ.2 y), σ.1)

/-- A strategy of the swapped projection game viewed in `pointBaseGame`; the equation answer is
repaired with `fixEq`. -/
def pointBaseProjectionStrategyToGame
    {inst : ThreeLin ι E} {q : ℕ}
    (τ : Strategy (PointBaseRightQuestion ι q) (PointBaseLeftQuestion ι E q)
      (Space ι) (Space ι)) :
    Strategy (PointBaseLeftQuestion ι E q) (PointBaseRightQuestion ι q)
      (Space ι) (Space ι) :=
  (fun x => fixEq inst x.1 (τ.2 x), τ.1)

/-- The coordinatewise version of `pointBaseStrategyToProjection` for the `k`-fold games. -/
def pointBaseRepeatedStrategyToProjection
    {q k : ℕ}
    (σ : Strategy (Fin k → PointBaseLeftQuestion ι E q)
      (Fin k → PointBaseRightQuestion ι q) (Fin k → Space ι) (Fin k → Space ι)) :
    Strategy (Fin k → PointBaseRightQuestion ι q)
      (Fin k → PointBaseLeftQuestion ι E q) (Fin k → Space ι) (Fin k → Space ι) :=
  (fun ys i => pointBaseRestrict (ys i).1 (σ.2 ys i), σ.1)

/-- The coordinatewise version of `pointBaseProjectionStrategyToGame` for the `k`-fold games. -/
def pointBaseRepeatedProjectionStrategyToGame
    {inst : ThreeLin ι E} {q k : ℕ}
    (τ : Strategy (Fin k → PointBaseRightQuestion ι q)
      (Fin k → PointBaseLeftQuestion ι E q) (Fin k → Space ι) (Fin k → Space ι)) :
    Strategy (Fin k → PointBaseLeftQuestion ι E q)
      (Fin k → PointBaseRightQuestion ι q) (Fin k → Space ι) (Fin k → Space ι) :=
  (fun xs i => fixEq inst (xs i).1 (τ.2 xs i), τ.1)

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- A winning `pointBaseGame` answer pair gives a winning pair in the swapped projection game. -/
theorem pointBaseGame_accept_implies_projection_wins
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : PointBaseLeftQuestion ι E q) (y : PointBaseRightQuestion ι q)
    (a b : Space ι)
    (hacc : (pointBaseGame inst β q hβ0 hβ1).accept x y a b) :
    (pointBaseProjectionGame inst β q hβ0 hβ1).wins y x
      (pointBaseRestrict y.1 b) a := by
  change (∀ i ∈ y.1, a i = b i) ∧ inst.Satisfies a x.1 at hacc
  change pointBaseRestrict y.1 b =
    pointBaseRestrict y.1 (fixEq inst x.1 a)
  funext i
  by_cases hi : i ∈ y.1
  · simp only [pointBaseRestrict, ite_eq_left hi]
    rw [fixEq_eq_self_of_satisfies hacc.2]
    exact (hacc.1 i hi).symm
  · simp only [pointBaseRestrict, ite_eq_right hi]

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- A winning answer pair of the swapped projection game gives a winning `pointBaseGame` pair
after the equation answer is repaired with `fixEq`. -/
theorem pointBaseProjection_wins_implies_game_accept
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x : PointBaseLeftQuestion ι E q) (y : PointBaseRightQuestion ι q)
    (a b : Space ι)
    (hwin : (pointBaseProjectionGame inst β q hβ0 hβ1).wins y x a b) :
    (pointBaseGame inst β q hβ0 hβ1).accept x y (fixEq inst x.1 b) a := by
  change a = pointBaseRestrict y.1 (fixEq inst x.1 b) at hwin
  change (∀ i ∈ y.1, (fixEq inst x.1 b) i = a i) ∧
    inst.Satisfies (fixEq inst x.1 b) x.1
  refine ⟨?_, fixEq_satisfies inst x.1 b⟩
  intro i hi
  simpa [pointBaseRestrict, hi] using (congrFun hwin i).symm

/-! ## Exact strategy transport -/

open Probability Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
theorem pointBaseGame_winProb_le_projection
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (σ : Strategy (PointBaseLeftQuestion ι E q) (PointBaseRightQuestion ι q)
      (Space ι) (Space ι)) :
    (pointBaseGame inst β q hβ0 hβ1).winProb σ ≤
    (pointBaseProjectionGame inst β q hβ0 hβ1).winProb
        (pointBaseStrategyToProjection σ) := by
  unfold Game.winProb ProjectionGame.winProb
  rw [show (pointBaseProjectionGame inst β q hβ0 hβ1).q =
      (pointBaseGame inst β q hβ0 hβ1).q.map Prod.swap by rfl]
  rw [FDist.prob_map_preimage]
  apply (pointBaseQuestionDist inst β q hβ0 hβ1).prob_mono
  intro xy hacc
  exact pointBaseGame_accept_implies_projection_wins inst β q hβ0 hβ1
    xy.1 xy.2 (σ.1 xy.1) (σ.2 xy.2) hacc

open Probability Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
theorem pointBaseProjection_winProb_le_game
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (τ : Strategy (PointBaseRightQuestion ι q) (PointBaseLeftQuestion ι E q)
      (Space ι) (Space ι)) :
    (pointBaseProjectionGame inst β q hβ0 hβ1).winProb τ ≤
      (pointBaseGame inst β q hβ0 hβ1).winProb
        (pointBaseProjectionStrategyToGame (inst := inst) τ) := by
  unfold ProjectionGame.winProb Game.winProb
  rw [show (pointBaseProjectionGame inst β q hβ0 hβ1).q =
      (pointBaseGame inst β q hβ0 hβ1).q.map Prod.swap by rfl]
  rw [FDist.prob_map_preimage]
  apply (pointBaseQuestionDist inst β q hβ0 hβ1).prob_mono
  intro xy hwin
  exact pointBaseProjection_wins_implies_game_accept inst β q hβ0 hβ1
    xy.1 xy.2 (τ.1 xy.2) (τ.2 xy.1) hwin

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- `pointBaseGame` and its swapped projection encoding have the same value. -/
theorem pointBaseGame_value_eq_projection_value
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (pointBaseGame inst β q hβ0 hβ1).value =
      (pointBaseProjectionGame inst β q hβ0 hβ1).value := by
  apply le_antisymm
  · apply (pointBaseGame inst β q hβ0 hβ1).value_le_of_forall_strategy
    intro σ
    exact (pointBaseGame_winProb_le_projection inst β q hβ0 hβ1 σ).trans
      ((pointBaseProjectionGame inst β q hβ0 hβ1).strategyValue_le_value
        (pointBaseStrategyToProjection σ))
  · apply (pointBaseProjectionGame inst β q hβ0 hβ1).value_le_of_forall_strategy
    intro τ
    exact (pointBaseProjection_winProb_le_game inst β q hβ0 hβ1 τ).trans
      ((pointBaseGame inst β q hβ0 hβ1).strategyValue_le_value
        (pointBaseProjectionStrategyToGame (inst := inst) τ))

open Boolean Probability
omit [Module.Finite F2 (Space ι)] in
open Classical in
theorem pointBaseGame_parallelRepeat_winProb_le_projection
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (σ : Strategy (Fin k → PointBaseLeftQuestion ι E q)
      (Fin k → PointBaseRightQuestion ι q) (Fin k → Space ι) (Fin k → Space ι)) :
    ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).winProb σ ≤
      ((pointBaseProjectionGame inst β q hβ0 hβ1).parallelRepeat k).winProb
        (pointBaseRepeatedStrategyToProjection σ) := by
  rw [Game.parallelRepeat_winProb_eq_rawRepeatWinProb,
    ProjectionGame.parallelRepeat_winProb_eq_rawRepeatWinProb]
  unfold Game.rawRepeatWinProb ProjectionGame.rawRepeatWinProb
  rw [show (pointBaseProjectionGame inst β q hβ0 hβ1).q =
      (pointBaseGame inst β q hβ0 hβ1).q.map (Equiv.prodComm _ _) by rfl]
  rw [FDist.iid_map_equiv, FDist.prob_map_preimage]
  apply (FDist.iid (pointBaseGame inst β q hβ0 hβ1).q k).prob_mono
  intro raw hbase
  rw [Game.rawRepeatWins_iff] at hbase
  rw [ProjectionGame.rawRepeatWins_iff]
  intro i
  change (pointBaseProjectionGame inst β q hβ0 hβ1).wins
    (raw i).2 (raw i).1
    (pointBaseRestrict (raw i).2.1
      (σ.2 (fun j => (raw j).2) i))
    (σ.1 (fun j => (raw j).1) i)
  have hacc : (pointBaseGame inst β q hβ0 hβ1).accept
      (raw i).1 (raw i).2
      (σ.1 (fun j => (raw j).1) i)
      (σ.2 (fun j => (raw j).2) i) := hbase i
  exact pointBaseGame_accept_implies_projection_wins inst β q hβ0 hβ1
    (raw i).1 (raw i).2
    (σ.1 (fun j => (raw j).1) i)
    (σ.2 (fun j => (raw j).2) i) hacc

open Probability Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
theorem pointBaseProjection_parallelRepeat_winProb_le_game
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (τ : Strategy (Fin k → PointBaseRightQuestion ι q)
      (Fin k → PointBaseLeftQuestion ι E q) (Fin k → Space ι) (Fin k → Space ι)) :
    ((pointBaseProjectionGame inst β q hβ0 hβ1).parallelRepeat k).winProb τ ≤
      ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).winProb
        (pointBaseRepeatedProjectionStrategyToGame (inst := inst) τ) := by
  rw [ProjectionGame.parallelRepeat_winProb_eq_rawRepeatWinProb,
    Game.parallelRepeat_winProb_eq_rawRepeatWinProb]
  unfold ProjectionGame.rawRepeatWinProb Game.rawRepeatWinProb
  rw [show (pointBaseProjectionGame inst β q hβ0 hβ1).q =
      (pointBaseGame inst β q hβ0 hβ1).q.map (Equiv.prodComm _ _) by rfl]
  rw [FDist.iid_map_equiv, FDist.prob_map_preimage]
  apply (FDist.iid (pointBaseGame inst β q hβ0 hβ1).q k).prob_mono
  intro raw hproj
  rw [ProjectionGame.rawRepeatWins_iff] at hproj
  rw [Game.rawRepeatWins_iff]
  intro i
  change (pointBaseGame inst β q hβ0 hβ1).wins
    (raw i).1 (raw i).2
    (fixEq inst (raw i).1.1
      (τ.2 (fun j => (raw j).1) i))
    (τ.1 (fun j => (raw j).2) i)
  have hwin : (pointBaseProjectionGame inst β q hβ0 hβ1).wins
      (raw i).2 (raw i).1
      (τ.1 (fun j => (raw j).2) i)
      (τ.2 (fun j => (raw j).1) i) := hproj i
  exact pointBaseProjection_wins_implies_game_accept inst β q hβ0 hβ1
    (raw i).1 (raw i).2
    (τ.1 (fun j => (raw j).2) i)
    (τ.2 (fun j => (raw j).1) i) hwin

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
theorem pointBaseGame_parallelRepeat_value_eq_projection
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).value =
      ((pointBaseProjectionGame inst β q hβ0 hβ1).parallelRepeat k).value := by
  apply le_antisymm
  · apply ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).value_le_of_forall_strategy
    intro σ
    exact (pointBaseGame_parallelRepeat_winProb_le_projection
      inst β q k hβ0 hβ1 σ).trans
      (((pointBaseProjectionGame inst β q hβ0 hβ1).parallelRepeat k).strategyValue_le_value
        (pointBaseRepeatedStrategyToProjection σ))
  · apply ((pointBaseProjectionGame inst β q hβ0 hβ1).parallelRepeat k).value_le_of_forall_strategy
    intro τ
    exact (pointBaseProjection_parallelRepeat_winProb_le_game
      inst β q k hβ0 hβ1 τ).trans
      (((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).strategyValue_le_value
        (pointBaseRepeatedProjectionStrategyToGame (inst := inst) τ))

open Boolean Games.Rao
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- If `pointBaseGame` has value at most `1 - ε`, then its `k`-fold repetition has value at most
`exp (-(α * ε ^ 2 / 2) * k)`, where `α = raoTheorem4RealAlpha` is the constant of Rao's parallel
repetition theorem for projection games. -/
theorem pointBaseGame_parallelRepeat_value_le_exp
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hval : (pointBaseGame inst β q hβ0 hβ1).value ≤ 1 - ε) (k : ℕ) :
    ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).value ≤
      Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k) := by
  have hproj : (pointBaseProjectionGame inst β q hβ0 hβ1).value ≤ 1 - ε := by
    rw [← pointBaseGame_value_eq_projection_value inst β q hβ0 hβ1]
    exact hval
  exact (pointBaseGame_parallelRepeat_value_eq_projection
    inst β q k hβ0 hβ1).le.trans
    (rao_parallelRepeat_value_le_exp
      (pointBaseProjectionGame inst β q hβ0 hβ1) hε0 hε1 hproj k)

omit [Module.Finite F2 (Space ι)] in
/-- If the `m`-fold repetition of `pointBaseGame` has value at most `1 - ε₀`, then its `k`-fold
repetition has value at most `exp (-(α * ε₀ ^ 2 / 2) * (k / m))`, with `α = raoTheorem4RealAlpha`:
Rao's bound applied to `k / m` blocks of length `m`. -/
theorem pointBaseGame_parallelRepeat_value_le_exp_of_block_gap
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {ε₀ : ℝ}
    (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1) {m : ℕ}
    (hgap :
      ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat m).value ≤ 1 - ε₀)
    (k : ℕ) :
    ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).value ≤
      Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) * ((k / m : ℕ) : ℝ)) := by
  have hgap' :
      ((pointBaseProjectionGame inst β q hβ0 hβ1).parallelRepeat m).value ≤
        1 - ε₀ := by
    rw [← pointBaseGame_parallelRepeat_value_eq_projection
      inst β q m hβ0 hβ1]
    exact hgap
  have hblock := parallelRepeat_value_le_exp_of_block_gap
    (pointBaseProjectionGame inst β q hβ0 hβ1) hε0 hε1 hgap' k
  rw [pointBaseGame_parallelRepeat_value_eq_projection
    inst β q k hβ0 hβ1]
  exact hblock

end OuterPoints
end UniqueGames.KMS
