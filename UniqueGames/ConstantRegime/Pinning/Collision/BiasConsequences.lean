import UniqueGames.Walk.CollisionBias
import Mathlib.Tactic.Linarith

/-!
# ConstantRegime: small corollaries from collision-vs-bias bounds

This file records a couple of lightweight consequences of `CollisionBias` that are convenient when
assembling the constant-regime forcing chain.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F2 G]
variable (B : Pairing G) (μ : G → NNReal)

omit [DecidableEq G] in
theorem exists_freq_bias_sq_gt_of_collisionProb_ge
    (hB : B.flip.Nondegenerate)
    (hμ : IsProbDist (G := G) μ)
    {η δ : ℝ}
    (hδ : 0 < δ)
    (hη : η < δ / 2)
    (hcol : (1 : ℝ) - η ≤ collisionProb (μ := μ)) :
    ∃ r : G, (bias (B := B) (μ := μ) r) ^ 2 > (1 : ℝ) - δ := by
  classical
  -- Suppose no such `r` exists. Then all frequencies are "bad", contradicting the `card_bad < |G|/2` bound.
  by_contra hnone
  have hall_bad : ∀ r : G, (bias (B := B) (μ := μ) r) ^ 2 ≤ (1 : ℝ) - δ := by
    intro r
    by_contra hr
    exact hnone ⟨r, lt_of_not_ge hr⟩
  let bad : Finset G :=
    Finset.univ.filter fun r : G => (bias (B := B) (μ := μ) r) ^ 2 ≤ (1 : ℝ) - δ
  have hbad_univ : bad = Finset.univ := by
    ext r
    simp [bad, hall_bad r]
  have hbad_lt :=
    card_bad_lt_half_of_collisionProb_ge (B := B) (μ := μ) hB hμ (η := η) (δ := δ) hδ hη hcol
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast this
  have hcard_lt_half : (Fintype.card G : ℝ) < (Fintype.card G : ℝ) / 2 := by
    -- rewrite `bad.card` using `bad = univ`
    simpa [bad, hbad_univ] using hbad_lt
  -- Contradiction: `c < c/2` forces `c < 0`.
  have : (Fintype.card G : ℝ) < 0 := by linarith
  exact (not_lt_of_ge (le_of_lt hcard_pos)) this

end

end

end UniqueGames.ConstantRegime
