import Games.BVY.Substrategy

/-!
# Analytically fortified games and combinatorial fortification

This file defines analytic fortification (Definition 3.1 of Bavarian–Vidick–Yuen, *Parallel
repetition via fortification: analytic view and the quantum case*, arXiv:1603.05349) against
classical substrategies, and proves Claim 3.2: analytic fortification implies combinatorial
fortification.

Moshkovitz and Bhangale–Saptharishi–Varma–Venkat fortify *combinatorially*: they require every
sufficiently large **rectangle** to have small value.  Bavarian–Vidick–Yuen replace this with an
analytic condition on **substrategies**:

`val(G', f, g) ≤ (v + ε) · massSub(f, g) + δ`   for every substrategy pair `(f, g)`,

where `v` is the value of the inner game (weak fortification) or of `G'` itself (strong
fortification).  Since a rectangle together with a strategy on it gives a substrategy
(`Games.BVY.indicatorSub`), the analytic condition implies the combinatorial one; this is Claim 3.2,
proved below as `IsStronglyFortified.isRobustOnHeavy`.

The paper notes that the converse fails, so analytic fortification is strictly stronger (this is
not formalized here).  Its advantage is that substrategies behave well under tensoring without a
case split into "large" and "small" rectangles, which is what gives the repetition theorems an
additive error depending only on the *inner* game's alphabet.

## References

* [BVY] M. Bavarian, T. Vidick, H. Yuen, *Parallel repetition via fortification: analytic view
  and the quantum case*, arXiv:1603.05349.
-/

namespace Games.BVY

open Games
open scoped BigOperators

noncomputable section

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- **Weak `(ε, δ)`-fortification against classical substrategies** (Definition 3.1 of [BVY]), with
`v` the value of the inner game.

Every substrategy pair scores at most `(v + ε)` times its own mass, plus `δ`. -/
def IsWeaklyFortified (G : Game X Y A B) (v ε δ : ℝ) : Prop :=
  ∀ (f : Substrategy X A) (g : Substrategy Y B),
    valSub G f g ≤ (v + ε) * massSub G f g + δ

/-- **Strong `(ε, δ)`-fortification**: weak fortification with `v = val(G)` itself.  For a
neighbourhood concatenation the classical weak and strong notions coincide, because the
concatenated game has the value of its inner game (Proposition 2.6 of [BVY],
`value_concatDataOfIncidence`); they differ only for quantum substrategies,
which are not formalized. -/
def IsStronglyFortified (G : Game X Y A B) [Nonempty A] [Nonempty B] (ε δ : ℝ) : Prop :=
  IsWeaklyFortified G G.value ε δ

theorem IsStronglyFortified.weak {G : Game X Y A B} [Nonempty A] [Nonempty B] {ε δ : ℝ}
    (h : IsStronglyFortified G ε δ) : IsWeaklyFortified G G.value ε δ := h

/-- Fortification weakens as the additive slack grows. -/
theorem IsWeaklyFortified.mono_delta {G : Game X Y A B} {v ε δ δ' : ℝ}
    (h : IsWeaklyFortified G v ε δ) (hle : δ ≤ δ') : IsWeaklyFortified G v ε δ' := by
  intro f g
  exact (h f g).trans (by linarith)

/-! ## Combinatorial fortification: robustness on *heavy* rectangles

The `(δ, ε)`-robustness of Bhangale–Saptharishi–Varma–Venkat (`Games.Game.IsRobust`) measures a
rectangle's size by the **densities of its two sides**.  Moshkovitz's notion, which is the one
Claim 3.2 of [BVY] refers to, measures it by the rectangle's **edge mass** `μ(S × T)`.  These are
different conditions, so the edge-mass version is defined separately here. -/

/-- A rectangle is `δ`-**heavy** when its edge mass is at least `δ`. -/
def IsHeavyRect (G : Game X Y A B) (δ : ℝ) (S : Finset X) (T : Finset Y) : Prop :=
  δ ≤ G.rectMass S T

/-- **Combinatorial fortification**: every `δ`-heavy rectangle has value at most `val(G) + ε`. -/
def IsRobustOnHeavy (G : Game X Y A B) [Nonempty A] [Nonempty B] (δ ε : ℝ) : Prop :=
  ∀ (S : Finset X) (T : Finset Y) (h : G.rectMassNNReal S T ≠ 0),
    IsHeavyRect G δ S T → (G.onRect S T h).value ≤ G.value + ε

/-! ## Claim 3.2: analytic fortification implies combinatorial fortification -/

variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- The win-mass of a rectangle, bounded directly by analytic fortification.

This combines the identity `val(G, f, g) = val(G_{S×T}, p, q) · μ(S × T)` from the proof of
Claim 3.2 of [BVY] with Definition 3.1: an indicator substrategy pair has mass exactly `μ(S × T)`
and value exactly the joint "in the rectangle and winning" mass. -/
theorem winMass_le_of_weaklyFortified {G : Game X Y A B} {v ε δ : ℝ}
    (hfort : IsWeaklyFortified G v ε δ)
    (S : Finset X) (T : Finset Y) (σ : Strategy X Y A B) :
    G.q.prob (fun z => Game.rectEvent S T z ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2)) ≤
      (v + ε) * G.rectMass S T + δ := by
  classical
  have hval := hfort (indicatorSub S σ.1) (indicatorSub T σ.2)
  rwa [valSub_indicator G S T σ, massSub_indicator G S T σ.1 σ.2] at hval

/-- **Claim 3.2 of [BVY].**  Every strongly `(ε, εδ)`-fortified game is `(δ, 2ε)`
combinatorially fortified, that is, robust on `δ`-heavy rectangles with slack `2ε`.

The `δ`-heaviness converts the additive term `εδ` into a second `ε`: dividing by the rectangle's
mass, which is at least `δ`, gives `εδ / μ(S × T) ≤ ε`.  Only `0 ≤ ε` is assumed; heaviness
supplies `δ ≤ μ(S × T)`. -/
theorem IsStronglyFortified.isRobustOnHeavy {G : Game X Y A B} [Nonempty A] [Nonempty B]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hfort : IsStronglyFortified G ε (ε * δ)) :
    IsRobustOnHeavy G δ (2 * ε) := by
  classical
  intro S T hne hheavy
  refine Game.value_le_of_forall_strategy _ ?_
  intro σ
  have hmasspos : 0 < G.rectMass S T := (G.rectMass_pos_iff S T).mpr hne
  have hδle : δ ≤ G.rectMass S T := hheavy
  -- The joint win-mass is controlled by analytic fortification.
  have hwin :
      G.q.prob (fun z => Game.rectEvent S T z ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2)) ≤
        (G.value + ε) * G.rectMass S T + ε * δ :=
    winMass_le_of_weaklyFortified hfort.weak S T σ
  -- Rewrite the left-hand side as `μ(S × T) · winProb`.
  have hfact := G.rectMass_mul_winProb_onRect S T hne σ
  rw [← hfact] at hwin
  -- Divide through by `μ(S × T) ≥ δ > 0`.
  have hslack : ε * δ ≤ ε * G.rectMass S T := by
    exact mul_le_mul_of_nonneg_left hδle hε
  have hstep : (G.onRect S T hne).winProb σ * G.rectMass S T ≤
      (G.value + 2 * ε) * G.rectMass S T := by
    nlinarith [hwin, hslack]
  exact le_of_mul_le_mul_right hstep hmasspos

end

end Games.BVY
