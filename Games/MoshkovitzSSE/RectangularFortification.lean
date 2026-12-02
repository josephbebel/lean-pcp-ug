import Games.Fortification.PartitionBound
import Games.General.Tensor

/-!
# Rectangular non-expansion fortification

Part of the formalization of Moshkovitz, *Strong Parallel Repetition for Unique Games on Small
Set Expanders* (arXiv:2103.08743 / ECCC TR21-042), a paper that has been withdrawn.

The paper's final parallel-repetition section is *logically independent* of the retracted
fortification lemma, but its premise (non-expansion of a single induced set `S ⊆ V`) does not
match the rectangles that conditioning in a repeated game produces, and the step from
"many edges cross from `S_a` to `T_b`" to "the induced sub-game has low value" is unjustified:
low value on *all* internal edges of `S_a ∪ T_b` does not bound the value on the selected
rectangle `E(S_a, T_b)` (entry E103 of `Games/MoshkovitzSSE/ERRATA.md`).

This file formalizes the **corrected** statement: a bipartite, *rectangular* non-expansion
premise, under which the intended conclusion follows (`prob_matched_and_wins_le`).

A game is `(ρ, Δ)`-rectangularly non-expansion fortified (`IsRectFortified`) when every
*edge-heavy* rectangle, one carrying edge mass at least `ρ` times the sum of its two side
marginals, has value at most `1 - Δ`.

The rectangular premise yields a global counting identity that a per-rectangle density
threshold cannot provide: when the rectangles come from a *matched* pair of partitions
`{A_b}_{b ∈ Λ}` of `X` and `{B_b}_{b ∈ Λ}` of `Y` (which is what conditioning on the earlier
coordinates of a projection game produces), the *total* mass of the light rectangles is at most

`ρ · ∑_b (μ_X(A_b) + μ_Y(B_b)) = ρ · (1 + 1) = 2ρ`,

independently of `|Λ|`, hence independently of the alphabet size.  The density-threshold argument
of `Games.Fortification.prob_acc_and_wins_le`, whose error term is `δ · |P| · |Q|`, does not give
this alphabet-independence.
-/

namespace Games.MoshkovitzSSE

open Games Games.Fortification
open scoped BigOperators
open Probability

noncomputable section

variable {X Y A B Λ : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Λ] [DecidableEq Λ]

/-- **`(ρ, Δ)`-rectangular non-expansion fortification.**

Every rectangle whose edge mass is at least `ρ` times the sum of its side marginals has value at
most `1 - Δ`. -/
def IsRectFortified (G : Game X Y A B) [Nonempty A] [Nonempty B] (ρ Δ : ℝ) : Prop :=
  ∀ (S : Finset X) (T : Finset Y) (h : G.rectMassNNReal S T ≠ 0),
    ρ * (G.leftMass S + G.rightMass T) ≤ G.rectMass S T →
      (G.onRect S T h).value ≤ 1 - Δ

variable (G : Game X Y A B)

/-! ## Partitions of unity from a finite statistic -/

/-- The left marginals of the fibres of `f : X → Λ` sum to one. -/
theorem sum_leftMass_fibre (f : X → Λ) :
    ∑ b : Λ, G.leftMass (fibre f b) = 1 := by
  classical
  have hsplit := FDist.prob_split G.q (fun z : X × Y => f z.1) (fun _ => True)
  rw [FDist.prob_true] at hsplit
  rw [hsplit]
  refine Finset.sum_congr rfl ?_
  intro b _hb
  refine FDist.prob_congr G.q ?_
  intro z
  simp [fibre]

/-- The right marginals of the fibres of `g : Y → Λ` sum to one. -/
theorem sum_rightMass_fibre (g : Y → Λ) :
    ∑ b : Λ, G.rightMass (fibre g b) = 1 := by
  classical
  have hsplit := FDist.prob_split G.q (fun z : X × Y => g z.2) (fun _ => True)
  rw [FDist.prob_true] at hsplit
  rw [hsplit]
  refine Finset.sum_congr rfl ?_
  intro b _hb
  refine FDist.prob_congr G.q ?_
  intro z
  simp [fibre]

/-! ## The per-rectangle bound -/

omit [Fintype Λ] in
/-- **One matched rectangle.**  The winning mass on the rectangle `f⁻¹(b) × g⁻¹(b)` is at most
`(1 − Δ)·mass + Δρ·(side marginals)`.  Heavy rectangles are controlled by fortification; a light
rectangle has mass below `ρ` times its two side marginals.  Both cases give the same bound. -/
theorem winMass_matched_fibre_le [Nonempty A] [Nonempty B] {ρ Δ : ℝ}
    (hρ : 0 ≤ ρ) (hΔ0 : 0 ≤ Δ)
    (hfort : IsRectFortified G ρ Δ)
    (f : X → Λ) (g : Y → Λ) (b : Λ) (σ : Strategy X Y A B) :
    G.q.prob (fun z =>
        Game.rectEvent (fibre f b) (fibre g b) z ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2)) ≤
      (1 - Δ) * G.rectMass (fibre f b) (fibre g b) +
        Δ * ρ * (G.leftMass (fibre f b) + G.rightMass (fibre g b)) := by
  classical
  set S := fibre f b with hS
  set T := fibre g b with hT
  have hmass : 0 ≤ G.rectMass S T := G.rectMass_nonneg S T
  have hsides : 0 ≤ G.leftMass S + G.rightMass T := by
    have := G.leftMass_nonneg S
    have := G.rightMass_nonneg T
    linarith
  by_cases hzero : G.rectMassNNReal S T = 0
  · have hz : G.rectMass S T = 0 := by rw [Game.rectMass_eq_coe, hzero]; simp
    have hle := G.winMass_le_rectMass S T σ
    rw [hz] at hle ⊢
    have : 0 ≤ Δ * ρ * (G.leftMass S + G.rightMass T) := by positivity
    linarith
  · by_cases hheavy : ρ * (G.leftMass S + G.rightMass T) ≤ G.rectMass S T
    · -- Heavy rectangle: fortification applies.
      have hval : (G.onRect S T hzero).value ≤ 1 - Δ := hfort S T hzero hheavy
      have hwin : (G.onRect S T hzero).winProb σ ≤ 1 - Δ :=
        le_trans (Game.strategyValue_le_value _ σ) hval
      have hfact := G.rectMass_mul_winProb_onRect S T hzero σ
      have hbudget : 0 ≤ Δ * ρ * (G.leftMass S + G.rightMass T) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hwin hmass]
    · -- Light rectangle: its mass is below `ρ` times its side marginals.
      rw [not_le] at hheavy
      have hle := G.winMass_le_rectMass S T σ
      nlinarith [hle, hheavy, hmass, hΔ0]

/-! ## Summing over the matched partition -/

/-- **The alphabet-independent recursion step.**

For a `(ρ, Δ)`-rectangularly fortified game with `ρ, Δ ≥ 0` and any *matched* pair of finite
statistics `f : X → Λ`, `g : Y → Λ`,

`Pr[f x = g y ∧ win] ≤ (1 − Δ) · Pr[f x = g y] + 2ρΔ`.

The additive error `2ρΔ` does not depend on `|Λ|`; an alphabet-size-indexed density threshold
cannot give this.  This is the corrected recurrence `P_{i+1} ≤ (1−Δ)P_i + 2ρΔ` for Lemma 4.3 of
the paper. -/
theorem prob_matched_and_wins_le [Nonempty A] [Nonempty B] {ρ Δ : ℝ}
    (hρ : 0 ≤ ρ) (hΔ0 : 0 ≤ Δ)
    (hfort : IsRectFortified G ρ Δ)
    (f : X → Λ) (g : Y → Λ) (σ : Strategy X Y A B) :
    G.q.prob (fun z => f z.1 = g z.2 ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2)) ≤
      (1 - Δ) * G.q.prob (fun z => f z.1 = g z.2) + 2 * ρ * Δ := by
  classical
  set u : Λ → ℝ := fun b =>
    G.q.prob (fun z =>
      Game.rectEvent (fibre f b) (fibre g b) z ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2)) with hu
  set m : Λ → ℝ := fun b => G.rectMass (fibre f b) (fibre g b) with hm
  -- Split both sides along the fibres of `f ∘ fst`, using `f x = g y` to force the matched index.
  have hsplitWin :
      G.q.prob (fun z => f z.1 = g z.2 ∧ G.wins z.1 z.2 (σ.1 z.1) (σ.2 z.2)) = ∑ b : Λ, u b := by
    rw [FDist.prob_split G.q (fun z : X × Y => f z.1)]
    refine Finset.sum_congr rfl ?_
    intro b _hb
    refine FDist.prob_congr G.q ?_
    intro z
    constructor
    · rintro ⟨hfb, hmatch, hwin⟩
      exact ⟨⟨by simpa [fibre] using hfb, by simpa [fibre] using hmatch ▸ hfb⟩, hwin⟩
    · rintro ⟨⟨hx, hy⟩, hwin⟩
      have hfx : f z.1 = b := by simpa [fibre] using hx
      have hgy : g z.2 = b := by simpa [fibre] using hy
      exact ⟨hfx, by rw [hfx, hgy], hwin⟩
  have hsplitMatch :
      G.q.prob (fun z => f z.1 = g z.2) = ∑ b : Λ, m b := by
    rw [FDist.prob_split G.q (fun z : X × Y => f z.1)]
    refine Finset.sum_congr rfl ?_
    intro b _hb
    refine FDist.prob_congr G.q ?_
    intro z
    constructor
    · rintro ⟨hfb, hmatch⟩
      exact ⟨by simpa [fibre] using hfb, by simpa [fibre] using hmatch ▸ hfb⟩
    · rintro ⟨hx, hy⟩
      have hfx : f z.1 = b := by simpa [fibre] using hx
      have hgy : g z.2 = b := by simpa [fibre] using hy
      exact ⟨hfx, by rw [hfx, hgy]⟩
  rw [hsplitWin, hsplitMatch]
  -- Bound each matched rectangle, then use the two partitions of unity.
  have hterm : ∀ b : Λ,
      u b ≤ (1 - Δ) * m b + Δ * ρ * (G.leftMass (fibre f b) + G.rightMass (fibre g b)) :=
    fun b => winMass_matched_fibre_le G hρ hΔ0 hfort f g b σ
  have hsum : ∑ b : Λ, u b ≤
      ∑ b : Λ, ((1 - Δ) * m b + Δ * ρ * (G.leftMass (fibre f b) + G.rightMass (fibre g b))) :=
    Finset.sum_le_sum fun b _ => hterm b
  refine hsum.trans ?_
  have hexpand :
      ∑ b : Λ, ((1 - Δ) * m b + Δ * ρ * (G.leftMass (fibre f b) + G.rightMass (fibre g b))) =
        (1 - Δ) * (∑ b : Λ, m b) +
          Δ * ρ * ((∑ b : Λ, G.leftMass (fibre f b)) + (∑ b : Λ, G.rightMass (fibre g b))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hexpand, sum_leftMass_fibre G f, sum_rightMass_fibre G g]
  have : Δ * ρ * ((1 : ℝ) + 1) = 2 * ρ * Δ := by ring
  linarith [this]

end

end Games.MoshkovitzSSE
