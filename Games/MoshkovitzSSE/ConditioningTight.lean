import Games.MoshkovitzSSE.RareEventConditioning

/-!
# The rare-event conditioning bound is tight

This file complements `Games.MoshkovitzSSE.RareEventConditioning`, in the formalization of the
withdrawn paper Moshkovitz, *Strong Parallel Repetition for Unique Games on Small Set Expanders*
(arXiv:2103.08743); see entry E102 of `Games/MoshkovitzSSE/ERRATA.md`.

`Games.MoshkovitzSSE.tv_cond_le` shows that conditioning on an event of mass `Q(A)` can inflate an
additive total-variation error `τ` by a factor `1/(Q(A) − τ)`.  This file shows the inflation is
real, not an artefact of a lossy estimate: for every `0 < γ ≤ 1` there are two distributions at
total-variation distance exactly `γ` whose conditionals on an event of mass exactly `γ` are
mutually singular, i.e. at total-variation distance `1`.

The example lives on three points.  Off `A = {0, 1}` the two laws agree; on `A` all of `Q`'s mass
sits at `0` and all of `P`'s at `1`.

Consequence for the withdrawn argument: an additive Raz-style estimate `d_TV(P, Q) ≤ τ` carries
no information about the conditional laws once `τ` reaches the scale of the event conditioned on.
Since the construction there has `τ = O(δ)` and `Q(A) ≈ γ = δ^{Θ(1/δ)}`, the step "once we have an
approximate embedding we are done" is not merely lossy: it is vacuous.
-/

namespace Games.MoshkovitzSSE

open Games
open scoped BigOperators
open Probability

noncomputable section

/-- The event `{0, 1}` on three points. -/
def tightEvent : Fin 3 → Prop := fun i => i ≠ 2

instance : DecidablePred tightEvent := fun i => inferInstanceAs (Decidable (i ≠ 2))

/-- `Q`: mass `γ` at the point `0`, and `1 − γ` outside the event. -/
def tightQ (γ : NNReal) (hγ : γ ≤ 1) : FDist (Fin 3) where
  p := ![γ, 0, 1 - γ]
  mass_one := by
    simp [Fin.sum_univ_three]
    exact add_tsub_cancel_of_le hγ

/-- `P`: mass `γ` at the point `1`, and `1 − γ` outside the event — the same mass as `Q` outside
the event, and the same total mass `γ` inside it, but concentrated on a different point. -/
def tightP (γ : NNReal) (hγ : γ ≤ 1) : FDist (Fin 3) where
  p := ![0, γ, 1 - γ]
  mass_one := by
    simp [Fin.sum_univ_three]
    exact add_tsub_cancel_of_le hγ

variable {γ : NNReal} (hγ : γ ≤ 1)

@[simp]
theorem tightQ_probNNReal : (tightQ γ hγ).probNNReal tightEvent = γ := by
  simp [FDist.probNNReal, tightQ, tightEvent, Fin.sum_univ_three]

@[simp]
theorem tightP_probNNReal : (tightP γ hγ).probNNReal tightEvent = γ := by
  simp [FDist.probNNReal, tightP, tightEvent, Fin.sum_univ_three]

theorem tightQ_prob : (tightQ γ hγ).prob tightEvent = (γ : ℝ) := by
  simp [FDist.prob]

/-- The two laws are at total-variation distance exactly `γ`. -/
theorem tv_tight : FDist.tv (tightP γ hγ) (tightQ γ hγ) = (γ : ℝ) := by
  simp [FDist.tv, tightP, tightQ, Fin.sum_univ_three, abs_of_nonneg]
  ring

/-- **Tightness.**  The conditionals are mutually singular: total-variation distance `1`,
however small `γ` is. -/
theorem tv_cond_tight (hγ0 : γ ≠ 0) :
    FDist.tv
        ((tightP γ hγ).cond tightEvent (by simpa using hγ0))
        ((tightQ γ hγ).cond tightEvent (by simpa using hγ0)) = 1 := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := by
    exact_mod_cast pos_of_ne_zero hγ0
  have h0 : ((tightP γ hγ).cond tightEvent (by simpa using hγ0)).p 0 = 0 := by
    simp [FDist.cond, tightEvent, tightP]
  have h1 : ((tightP γ hγ).cond tightEvent (by simpa using hγ0)).p 1 = 1 := by
    rw [FDist.cond_apply_of_mem _ _ _ (by simp [tightEvent] : tightEvent 1)]
    rw [tightP_probNNReal hγ]
    simp [tightP, hγ0]
  have h2 : ((tightP γ hγ).cond tightEvent (by simpa using hγ0)).p 2 = 0 := by
    simp [FDist.cond, tightEvent]
  have g0 : ((tightQ γ hγ).cond tightEvent (by simpa using hγ0)).p 0 = 1 := by
    rw [FDist.cond_apply_of_mem _ _ _ (by simp [tightEvent] : tightEvent 0)]
    rw [tightQ_probNNReal hγ]
    simp [tightQ, hγ0]
  have g1 : ((tightQ γ hγ).cond tightEvent (by simpa using hγ0)).p 1 = 0 := by
    simp [FDist.cond, tightEvent, tightQ]
  have g2 : ((tightQ γ hγ).cond tightEvent (by simpa using hγ0)).p 2 = 0 := by
    simp [FDist.cond, tightEvent]
  simp [FDist.tv, Fin.sum_univ_three, h0, h1, h2, g0, g1, g2]
  norm_num

end

end Games.MoshkovitzSSE
