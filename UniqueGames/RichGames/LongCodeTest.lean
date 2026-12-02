import Games.Weighted.EdgeSampling
import Probability.FDist.Noise
import Games.Projection.Edge.Basic
import Probability.FDist.BindAssoc
import UniqueGames.RichGames.LongCodeReduction

/-!
# The weighted long-code test of §5

This module expresses the reduction from Rich 2-to-1 Games to Unique Games of Braverman–Khot–
Minzer, *On Rich 2-to-1 Games* (ECCC TR19-141, §5), as a weighted game `longCodeTest`, shows it
equals `UniqueGames.RichGames.ugTest`, and derives its §5.1 completeness estimate
(`longCodeTest_completeness`) from `UniqueGames.RichGames.ugTest_completeness`.

## Sampling law

Given a Rich 2-to-1 instance on `L ∪ R` with alphabets `[2n]` and `[n]`, the
paper samples:

* a right vertex `v`, a uniform `a ∈ [m]^n`, and `b` with correlation `1-ε`
  to `a`;
* two neighbours `u,w` independently, conditioned on `v`;
* the pullbacks `A = π_{(u,v)}⁻¹(a)` and `B = π_{(w,v)}⁻¹(b)`;
* queries `x,y` with correlation `1-ε` to `A,B`, respectively.

The acceptance equation is `F_u(x) = F_w(y)`. `flatTapeLaw` expresses the draws
as nested `bind`s in this order. The parameter is the correlation `ρ ≤ 1`:
using `1-ε` in `NNReal` would truncate at zero and silently admit `ε > 1`.

The noise draws generally have nonuniform weights. `Games.Fortification.EGame`
represents them by an `FDist` on an edge index. Encoding them instead as a
uniform finite edge set would require clearing denominators, restricting the
noise parameter to rational values.

## Folding and the output game

The unfolded equality test has value one under every constant assignment,
as `longCodeTestUnfolded_constant_wins` shows. `longCodeTest` therefore uses
representatives `foldRep x` for the diagonal shift action `x ↦ x + s·1`.
The compensating shifts appear in the constraint, which is a translation
`q = p + (s_x - s_y)` and hence a permutation constraint
(`longCodeTest_isUnique`). The alphabet is `ZMod m`, implementing the paper's
identification of `[m]` with the cyclic group.

`tapeLaw_eq` identifies this flat sampling law with the two-stage
edge-pair/query sampler `UniqueGames.RichGames.tapeLaw` of
`UniqueGames.RichGames.LongCodeReduction`, so that `longCodeTest_completeness` follows from
`UniqueGames.RichGames.ugTest_completeness`. `longCodeTestWeighted_value` shows that the value is
unchanged when the test is converted to a `UniqueGames.DKKMS.WeightedGame`.

## Degenerate parameters

* `n = 0`.  Completeness needs no lower bound on `n`: it is a statement about a given source
  labelling `σ`, and at `n = 0` with `R` nonempty no such `σ` exists, so the hypothesis is
  unsatisfiable rather than the conclusion false.  Soundness is different: at `n = 0` the
  space `[m]^0` is a single point on which the constant assignment wins, which is why
  `UniqueGames.RichGames.ugTest_soundness` assumes `0 < n`. This file states no soundness claim.
* `m = 1`.  `ZMod 1` is trivial, every constraint is satisfied, and the completeness bound
  holds.  `NeZero m` is required only so that `ZMod m` is a finite nonempty alphabet.
* Zero total weight, or a zero-weight edge.  `FDist` has `mass_one` as a field, so the first
  cannot occur; the second is allowed and does not affect either value.
* A source vertex `v` of mass `0`.  `condOnLeft` uses its default distribution there, but such a
  `v` is never drawn (it comes from `qLeft`); this is `UniqueGames.RichGames.edgePairLaw_left_eq`.

## Conditional neighbour sampling

"Two neighbours `u, w` of `v` independently at random" is read here as two independent draws from
`condOnLeft`, the edge law conditioned on the left endpoint being `v`.  For a `v` of mass `0` that
conditional does not exist and `condOnLeft` uses its default distribution; such `v` are never
drawn, since `v` itself comes from `qLeft`.  See the module `Games.Weighted.EdgeSampling`.
-/

namespace Games
open UniqueGames.RichGames
open Probability

open Games UniqueGames Games.Fortification UniqueGames UniqueGames

open scoped BigOperators

noncomputable section

variable {L R Ω : Type*} [Fintype L] [Fintype R] [Fintype Ω]
variable [DecidableEq L] [DecidableEq R] [DecidableEq Ω]
variable {n m : ℕ} [NeZero m]

/-! ## The source: a Rich 2-to-1 game

`Games.EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω` is the edge-sampled projection game of
`Games.Projection.Edge.Basic`: a hidden edge `ω`, its right endpoint `u ∈ L`, its left
endpoint `v ∈ R`, and the projection `π_{(u,v)} : Σ_L → Σ_R`.  A Rich 2-to-1 instance is one of
these whose projections are `2`-to-`1` and satisfy the richness condition; neither property is
needed to state the test, so neither is assumed here. -/

/-- The source game read as a hidden-edge game `EGame` whose acceptance predicate is
`a = π_ω(b)`, so that the marginal and conditioning API of `Games.Weighted.EdgeSampling`
applies to it. -/
def _root_.UniqueGames.RichGames.sourceEGame (game : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) :
    EGame Ω R L (Fin n) (Fin (2 * n)) where
  q := game.q
  left := game.left
  right := game.right
  accept := fun ω a b => a = game.proj ω b

omit [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- `sourceEGame` is `UniqueGames.RichGames.srcE`. -/
@[simp] theorem _root_.UniqueGames.RichGames.sourceEGame_eq_srcE
    (game : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) :
    sourceEGame game = UniqueGames.RichGames.srcE game := rfl

/-- `π_{(u,v)}⁻¹(a)`: the pull-back of a `Σ_R`-indexed word to a `Σ_L`-indexed one. -/
def _root_.UniqueGames.RichGames.pullBack (game : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (ω : Ω)
    (a : LongCodePoint m n) : LongCodePoint m (2 * n) :=
  fun j => a (game.proj ω j)

omit [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- The pull-back is §3's `π⁻¹`, `UniqueGames.RichGames.pullback`. -/
@[simp] theorem _root_.UniqueGames.RichGames.pullBack_eq
    (game : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (ω : Ω)
    (a : LongCodePoint m n) :
    pullBack (m := m) game ω a = UniqueGames.RichGames.pullback (game.proj ω) a := rfl

/-! ## The test -/

/-- The random tape of one test: the two source edges `(u,v)`, `(w,v)`, and the two long-code
positions `x`, `y` actually queried.  The intermediate `a`, `b`, `A`, `B` are integrated out. -/
abbrev _root_.UniqueGames.RichGames.FlatTape (Ω : Type*) (n m : ℕ) [NeZero m] :=
  (Ω × Ω) × (LongCodePoint m (2 * n) × LongCodePoint m (2 * n))

/-- **The law of one test**, clause by clause as in §5: one `bind` per clause, in the paper's
order.  `tapeLaw_eq` identifies it with the two-stage sampler `tapeLaw`. -/
def _root_.UniqueGames.RichGames.flatTapeLaw (game : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1) : Probability.FDist (UniqueGames.RichGames.FlatTape Ω n m) :=
  -- sample `v ∈ R` at random
  (qLeft (sourceEGame game)).bind fun v =>
    -- sample two neighbours `u`, `w` of `v` independently at random
    (condOnLeft (sourceEGame game) v).bind fun e₁ =>
      (condOnLeft (sourceEGame game) v).bind fun e₂ =>
        -- sample `a` at random and `b` that is `1-ε` correlated with `a`
        (FDist.corrPairPi (ι := Fin n) ρ hρ
            (Probability.FDist.uniform (ZMod m))).bind fun ab =>
          -- `A = π_{(u,v)}⁻¹(a)`, and `x` that is `1-ε` correlated with `A`
          (FDist.noisePi (ι := Fin (2 * n)) ρ hρ
              (Probability.FDist.uniform (ZMod m))
              (pullBack game e₁ ab.1)).bind fun x =>
            -- `B = π_{(w,v)}⁻¹(b)`, and `y` that is `1-ε` correlated with `B`
            (FDist.noisePi (ι := Fin (2 * n)) ρ hρ
                (Probability.FDist.uniform (ZMod m))
                (pullBack game e₂ ab.2)).map fun y =>
              ((e₁, e₂), (x, y))

omit [DecidableEq L] [DecidableEq Ω] in
/-- **Agreement of the two samplers.**  The paper's five clauses, read as five nested `bind`s,
give the same law as the two-stage sampler `UniqueGames.RichGames.tapeLaw`, "sample the edge
pair, then sample the queries", which is `(edgePairLaw).bind fun e => (queryLaw e).map (e, ·)`.

The proof is a monad-law computation (`bind_bind`, `map_bind`, `map_map`,
`bind_map_eq_bind_comp`); it lets every theorem proved about one sampler be used about
the other. -/
theorem _root_.UniqueGames.RichGames.tapeLaw_eq (game : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    UniqueGames.RichGames.flatTapeLaw (m := m) game ρ hρ = UniqueGames.RichGames.tapeLaw (m := m) game ρ hρ := by
  rw [UniqueGames.RichGames.flatTapeLaw, UniqueGames.RichGames.tapeLaw, UniqueGames.RichGames.edgePairLaw, sourceEGame_eq_srcE]
  simp only [UniqueGames.RichGames.queryLaw, Probability.FDist.bind_bind,
    Probability.FDist.map_bind, Probability.FDist.map_map,
    Probability.FDist.bind_map_eq_bind_comp, pullBack_eq]

/-- **The Unique Games instance produced by §5.**  Its variables are pairs `(u, x)` — a left
vertex of the source together with a *folded* long-code position, i.e. the representative
`foldRep x` of the class `{x + s·1}` — its alphabet is `Z_m`, and the equation output by a test is
`F_u(x) = F_w(y)`, i.e. `p + s_x = q + s_y` on representatives. -/
def _root_.UniqueGames.RichGames.longCodeTest (game : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    EGame (UniqueGames.RichGames.FlatTape Ω n m) (L × LongCodePoint m (2 * n)) (L × LongCodePoint m (2 * n))
      (ZMod m) (ZMod m) where
  q := UniqueGames.RichGames.flatTapeLaw game ρ hρ
  left := fun t => (game.right t.1.1, UniqueGames.RichGames.foldRep t.2.1)
  right := fun t => (game.right t.1.2, UniqueGames.RichGames.foldRep t.2.2)
  accept := fun t p q => p + UniqueGames.RichGames.foldShift t.2.1 = q + UniqueGames.RichGames.foldShift t.2.2

omit [DecidableEq L] [DecidableEq Ω] in
/-- `longCodeTest` is `UniqueGames.RichGames.ugTest`: the two definitions differ only in how the
sampling law is written, and `tapeLaw_eq` identifies the laws. -/
theorem _root_.UniqueGames.RichGames.longCodeTest_eq_ugTest
    (game : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    longCodeTest (m := m) game ρ hρ = UniqueGames.RichGames.ugTest (m := m) game ρ hρ := by
  rw [longCodeTest, UniqueGames.RichGames.ugTest, tapeLaw_eq]

omit [DecidableEq L] [DecidableEq Ω] in
/-- **The output is a Unique Game.**  Every constraint is a permutation constraint: the
translation `q = p + (s_x - s_y)` of `Z_m`, which is §5's `p = q + s`.

Without folding the constraint is still a permutation constraint (the identity), but the game is
trivial; see `longCodeTestUnfolded_constant_wins`. -/
theorem _root_.UniqueGames.RichGames.longCodeTest_isUnique
    (game : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1) (t : UniqueGames.RichGames.FlatTape Ω n m) (p q : ZMod m) :
    (longCodeTest game ρ hρ).accept t p q ↔
      (Equiv.addRight (UniqueGames.RichGames.foldShift t.2.1 - UniqueGames.RichGames.foldShift t.2.2)) p = q :=
  UniqueGames.RichGames.ugTest_isUnique game ρ hρ t p q

/-! ## Why the test folds

`longCodeTestUnfolded` is the test without folding: variables are queried points rather than
their class representatives, and the equation is the bare `p = q`. The constant assignment wins
it with probability `1`, on every source instance and at every correlation, so no soundness
bound holds for it. -/

/-- The unfolded variant of the test: variables are the queried points themselves and the
equation is `p = q`.  It has value `1` on every source; see
`longCodeTestUnfolded_constant_wins`. -/
def _root_.UniqueGames.RichGames.longCodeTestUnfolded (game : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    EGame (UniqueGames.RichGames.FlatTape Ω n m) (L × LongCodePoint m (2 * n)) (L × LongCodePoint m (2 * n))
      (ZMod m) (ZMod m) where
  q := UniqueGames.RichGames.flatTapeLaw game ρ hρ
  left := fun t => (game.right t.1.1, t.2.1)
  right := fun t => (game.right t.1.2, t.2.2)
  accept := fun _t p q => p = q

omit [DecidableEq L] [DecidableEq Ω] in
/-- **The unfolded test is degenerate.**  The constant assignment `F_u ≡ c` satisfies every
equation `F_u(x) = F_w(y)`, so the unfolded test has acceptance probability `1` on every source
instance, at every correlation `ρ`.  Since `winProb ≤ 1` always, the unfolded game's value is `1`
regardless of the source, and no soundness statement about `longCodeTestUnfolded` can hold. -/
theorem _root_.UniqueGames.RichGames.longCodeTestUnfolded_constant_wins
    (game : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1) (c : ZMod m)
    (σ : Strategy (L × LongCodePoint m (2 * n)) (L × LongCodePoint m (2 * n))
      (ZMod m) (ZMod m))
    (hσ : σ = ((fun _ => c), (fun _ => c))) :
    (longCodeTestUnfolded game ρ hρ).winProb σ = 1 := by
  classical
  have hpred : ∀ t : UniqueGames.RichGames.FlatTape Ω n m,
      ((longCodeTestUnfolded (m := m) game ρ hρ).accept t
          (σ.1 ((longCodeTestUnfolded game ρ hρ).left t))
          (σ.2 ((longCodeTestUnfolded game ρ hρ).right t)))
        ↔ True := by
    intro t
    subst hσ
    exact iff_of_true rfl trivial
  rw [EGame.winProb, Probability.FDist.prob_congr _ hpred, UniqueGames.RichGames.prob_const]
  simp

/-! ## The test as a `UniqueGames.DKKMS.WeightedGame` -/

/-- The test as a `UniqueGames.DKKMS.WeightedGame`, via `toWeightedGame`. -/
def _root_.UniqueGames.RichGames.longCodeTestWeighted (game : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    UniqueGames.DKKMS.WeightedGame (L × LongCodePoint m (2 * n)) (L × LongCodePoint m (2 * n))
      (UniqueGames.RichGames.FlatTape Ω n m) (fun _ => ZMod m) (fun _ => ZMod m) :=
  toWeightedGame (longCodeTest game ρ hρ)

omit [DecidableEq L] [DecidableEq Ω] in
/-- The conversion preserves the value: the `DKKMS` weighted value of `longCodeTestWeighted` at the
assignment induced by a strategy `σ` is the `FDist` acceptance probability of `σ`. -/
theorem _root_.UniqueGames.RichGames.longCodeTestWeighted_value
    (game : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (σ : Strategy (L × LongCodePoint m (2 * n)) (L × LongCodePoint m (2 * n))
      (ZMod m) (ZMod m)) :
    (longCodeTestWeighted game ρ hρ).value
        (toWeightedAssignment (longCodeTest game ρ hρ) σ)
      = (longCodeTest game ρ hρ).winProb σ :=
  value_toWeightedGame _ _

/-! ## §5.1's completeness claim -/

/-- The dictatorship long code of a labelling: `F_u(x) = x_{σ(u)}`.  Because the test folds, this
is read as the assignment `(u, x) ↦ (foldRep x)_{σ(u)}` to representatives; the value at a general
point is recovered as `F_u(x) = F_u(foldRep x) + s_x` (`UniqueGames.RichGames.unfoldStrategy`). -/
def _root_.UniqueGames.RichGames.foldedDictator (σ : L → Fin (2 * n)) : L × LongCodePoint m (2 * n) → ZMod m :=
  fun p => p.2 (σ p.1)

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
theorem _root_.UniqueGames.RichGames.dictator_eq (σ : L → Fin (2 * n)) :
    UniqueGames.RichGames.foldedDictator (m := m) σ = UniqueGames.RichGames.dictator (m := m) σ := rfl

omit [DecidableEq L] in
/-- **§5.1, completeness.**  If a source labelling `(σR, σL)` has value at least `1 - η`, then the
dictatorship long codes of `σL` pass the test with probability at least `1 - 2η - 3ε`,
`ε = 1 - ρ`.

The strategy is the same function on both sides, which is what makes the output instance a
Unique Game with a consistent assignment.

The proof is `UniqueGames.RichGames.ugTest_completeness` transported along
`longCodeTest_eq_ugTest`. That theorem combines the two halves of §5.1:
`UniqueGames.RichGames.edgePairLaw_prob_both` for "the edges `(u,v)`, `(w,v)` are both satisfied
with probability at least `1 - 2η`", and `UniqueGames.RichGames.dictator_test_completeness` (the
paper's three bad events `a ≠ b` at `ρ(v)`, `x ≠ A` at `σ(u)`, `y ≠ B` at `σ(w)`, and their union
bound) for "whenever this happens the test accepts with probability at least `1 - 3ε`".

The hypothesis `h2` is a property of the source (a Rich 2-to-1 instance has 2-to-1 projections)
and is needed because the analytic half is stated for `UniqueGames.RichGames.TwoToOne` maps. -/
theorem _root_.UniqueGames.RichGames.longCodeTest_completeness
    (game : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1) (h2 : ∀ ω, UniqueGames.RichGames.IsDToOne 2 (game.proj ω)) (η : ℝ)
    (σR : R → Fin n) (σL : L → Fin (2 * n))
    (hsource : 1 - η ≤ game.winProb (σR, σL)) :
    1 - 2 * η - 3 * (1 - (ρ : ℝ)) ≤
      (longCodeTest game ρ hρ).winProb
        (UniqueGames.RichGames.foldedDictator (m := m) σL, UniqueGames.RichGames.foldedDictator (m := m) σL) := by
  have hbkm := UniqueGames.RichGames.ugTest_completeness (m := m) game ρ hρ h2 (σR, σL)
  rw [longCodeTest_eq_ugTest, dictator_eq]
  simp only at hbkm
  linarith

omit [DecidableEq L] in
/-- At perfect correlation `ρ = 1` and a source labelling of value `1`, the dictatorship long
codes win the folded test with probability `1`: the lower bound of `longCodeTest_completeness` is
then `1`, and `EGame.winProb_le_one` gives the upper bound. -/
theorem _root_.UniqueGames.RichGames.longCodeTest_completeness_perfect
    (game : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (h2 : ∀ ω, UniqueGames.RichGames.IsDToOne 2 (game.proj ω))
    (σR : R → Fin n) (σL : L → Fin (2 * n)) (hsource : game.winProb (σR, σL) = 1) :
    (longCodeTest (m := m) game 1 le_rfl).winProb
        (UniqueGames.RichGames.foldedDictator (m := m) σL, UniqueGames.RichGames.foldedDictator (m := m) σL) = 1 := by
  have hlow := longCodeTest_completeness (m := m) game 1 le_rfl h2 0 σR σL (by rw [hsource]; norm_num)
  have hup := (longCodeTest (m := m) game 1 le_rfl).winProb_le_one
    (UniqueGames.RichGames.foldedDictator (m := m) σL, UniqueGames.RichGames.foldedDictator (m := m) σL)
  have hone : ((1 : NNReal) : ℝ) = 1 := NNReal.coe_one
  rw [hone] at hlow
  linarith

end

end Games
