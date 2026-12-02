import Games.BVY.Fortified
import Games.Fortification.TensorPower

/-!
# Parallel repetition of fortified games via heavy rectangles

This file combines Claim 3.2 of Bavarian–Vidick–Yuen, *Parallel repetition via fortification:
analytic view and the quantum case* (arXiv:1603.05349), with the rectangle-control repetition bound
of Moshkovitz, *Parallel Repetition from Fortification*, to obtain gap amplification for a strongly
fortified game (`value_tensorPow_le_of_stronglyFortified`).  Only the classical value is treated.

The chain of implications is

```
analytic fortification  ──(Claim 3.2)──▶  robustness on heavy rectangles
                        ───────────────▶  rectangle control
                        ───────────────▶  val(G^{⊗k}) ≤ (val(G) + 2ε)^k + k·d
```

The middle arrow is `Games.Fortification.isRectControlled_of_heavy`.  With Moshkovitz's notion of
largeness (a rectangle is large when its **edge mass** is at least `δ`), rectangles are controlled
without any bi-regularity hypothesis, because a rectangle that is not `δ`-heavy has mass below `δ`
by definition.  The side-density notion of Bhangale–Saptharishi–Varma–Venkat needs bi-regularity
to supply that implication.

The repetition here is `Games.Fortification.tensorPow`, the `k`-fold tensor power.  The sharper
Theorem 3.4 of the paper, whose additive error depends on the *inner* game's alphabet rather than
the fortified game's, needs the concatenated-game structure; it is `Games.BVY.value_tensorPowE_le`.
-/

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators

noncomputable section

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
/-- Robustness on `δ`-heavy rectangles is a rectangle control at value `val(G) + ε`. -/
theorem isRectControlled_of_robustOnHeavy (G : Game X Y A B) {δ ε : ℝ} (hε : 0 ≤ ε)
    (hrob : IsRobustOnHeavy G δ ε) :
    IsRectControlled G (fun S T => δ ≤ G.rectMass S T) (G.value + ε) δ := by
  refine isRectControlled_of_heavy G ?_ ?_
  · have := G.value_nonneg
    linarith
  · intro S T h hheavy
    exact hrob S T h hheavy

/-- **Parallel repetition for games robust on heavy rectangles** (Moshkovitz's condition).

`val(G^{⊗k}) ≤ (val(G) + ε)^k + k·d`, with `d` any bound on the per-step alphabet term
`δ·(|A|·|B|)^j`.  No bi-regularity hypothesis is needed. -/
theorem value_tensorPow_le_of_robustOnHeavy (G : Game X Y A B) {δ ε d : ℝ}
    (hδ : 0 ≤ δ) (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (hrob : IsRobustOnHeavy G δ ε)
    (hstep : ∀ j : ℕ, δ * (((Fintype.card A : ℝ)) ^ j * ((Fintype.card B : ℝ)) ^ j) ≤ d)
    (k : ℕ) :
    (tensorPow G k).value ≤ (G.value + ε) ^ k + k * d :=
  value_tensorPow_le_of_control G hδ hd (isRectControlled_of_robustOnHeavy G hε hrob) hstep k

variable [DecidableEq X] [DecidableEq Y]

/-- **Gap amplification from analytic fortification.**

If `G` is strongly `(ε, εδ)`-fortified against classical substrategies, with `0 ≤ ε`, `0 ≤ δ`,
`0 ≤ d` and `δ·(|A|·|B|)^j ≤ d` for all `j`, then

`val(G^{⊗k}) ≤ (val(G) + 2ε)^k + k·d`.

Claim 3.2 (`IsStronglyFortified.isRobustOnHeavy`) turns the analytic hypothesis into robustness
on heavy rectangles, which gives rectangle control, which drives the repetition induction. -/
theorem value_tensorPow_le_of_stronglyFortified (G : Game X Y A B) {δ ε d : ℝ}
    (hδ : 0 ≤ δ) (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (hfort : IsStronglyFortified G ε (ε * δ))
    (hstep : ∀ j : ℕ, δ * (((Fintype.card A : ℝ)) ^ j * ((Fintype.card B : ℝ)) ^ j) ≤ d)
    (k : ℕ) :
    (tensorPow G k).value ≤ (G.value + 2 * ε) ^ k + k * d :=
  value_tensorPow_le_of_robustOnHeavy G hδ hd (by linarith)
    (hfort.isRobustOnHeavy hε) hstep k

end

end Games.BVY
