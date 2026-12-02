import Games.Fortification.EdgeGame
import Probability.FDist.Partition
import Games.General.Robust

/-!
# Rectangles, bi-regularity and robustness for hidden-edge games

This file restates, for `EGame` instead of `Game`, the rectangle sub-games, bi-regularity,
`(δ, ε)`-robustness and the rectangle-control hypothesis of `Games.General.Rectangle`,
`Games.General.Biregular`, `Games.General.Robust` and `Games.Fortification.PartitionBound`.

A concatenated game (`Games.Fortification.Concatenation`) is a hidden-edge game: the constraint
depends on the underlying `G`-edge, not only on the question pair `(w, z)`.  So the statement
"`H₁ ∘ G ∘ H₂` is `(δ, ε)`-robust" (Theorem 1.6 of Bhangale–Saptharishi–Varma–Venkat (BSVV),
*On fortification of projection games*) cannot be written at the `Game` level.  Every
definition here is the direct transcription: a rectangle event is now
`E.left ω ∈ S ∧ E.right ω ∈ T`, an event on the hidden edge.

Largeness of a rectangle is unchanged (`Games.Game.IsLargeRect` mentions no game),
so it is reused as is.
-/

namespace Games.Fortification

open Games
open scoped BigOperators
open Probability

noncomputable section

namespace EGame

variable {Ω W Z A B P Q : Type*}
variable [Fintype Ω] [Fintype W] [Fintype Z] [Fintype A] [Fintype B]

/-! ## Rectangle events -/

/-- The rectangle event "Alice's question lies in `S` and Bob's lies in `T`", as an event on the
*hidden edge*. -/
def rectEvent (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z) : Ω → Prop :=
  fun ω => E.left ω ∈ S ∧ E.right ω ∈ T

instance instDecidablePredRectEvent (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z) :
    DecidablePred (E.rectEvent S T) := by
  classical
  exact Classical.decPred _

/-- Membership of Alice's question in a set of questions. -/
instance instDecidablePredMemLeft (E : EGame Ω W Z A B) (S : Finset W) :
    DecidablePred fun ω : Ω => E.left ω ∈ S := by
  classical
  exact Classical.decPred _

/-- Membership of Bob's question in a set of questions. -/
instance instDecidablePredMemRight (E : EGame Ω W Z A B) (T : Finset Z) :
    DecidablePred fun ω : Ω => E.right ω ∈ T := by
  classical
  exact Classical.decPred _

@[simp]
theorem rectEvent_apply (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z) (ω : Ω) :
    E.rectEvent S T ω ↔ E.left ω ∈ S ∧ E.right ω ∈ T := Iff.rfl

theorem rectEvent_univ_univ (E : EGame Ω W Z A B) (ω : Ω) :
    E.rectEvent (Finset.univ : Finset W) (Finset.univ : Finset Z) ω ↔ True := by
  simp [rectEvent]

/-- The `NNReal`-valued mass of the rectangle `S × T` under the verifier's edge law. -/
def rectMassNNReal (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z) : NNReal :=
  E.q.probNNReal (E.rectEvent S T)

/-- The mass of the rectangle `S × T` under the verifier's edge law. -/
def rectMass (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z) : ℝ :=
  E.q.prob (E.rectEvent S T)

theorem rectMass_eq_coe (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z) :
    E.rectMass S T = (E.rectMassNNReal S T : ℝ) := rfl

theorem rectMass_nonneg (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z) :
    0 ≤ E.rectMass S T :=
  E.q.prob_nonneg _

theorem rectMass_le_one (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z) :
    E.rectMass S T ≤ 1 :=
  E.q.prob_le_one _

theorem rectMass_pos_iff (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z) :
    0 < E.rectMass S T ↔ E.rectMassNNReal S T ≠ 0 := by
  rw [rectMass_eq_coe]
  constructor
  · intro h hz
    rw [hz] at h
    simp at h
  · intro h
    exact_mod_cast pos_of_ne_zero h

@[simp]
theorem rectMassNNReal_univ_univ (E : EGame Ω W Z A B) :
    E.rectMassNNReal (Finset.univ : Finset W) (Finset.univ : Finset Z) = 1 := by
  classical
  unfold rectMassNNReal
  rw [E.q.probNNReal_congr (F := fun _ => True) (E.rectEvent_univ_univ)]
  simp

/-- Monotonicity of rectangle mass in both coordinates. -/
theorem rectMassNNReal_mono (E : EGame Ω W Z A B) {S S' : Finset W} {T T' : Finset Z}
    (hS : S ⊆ S') (hT : T ⊆ T') :
    E.rectMassNNReal S T ≤ E.rectMassNNReal S' T' :=
  E.q.probNNReal_mono (by
    rintro ω ⟨hx, hy⟩
    exact ⟨hS hx, hT hy⟩)

theorem rectMass_mono (E : EGame Ω W Z A B) {S S' : Finset W} {T T' : Finset Z}
    (hS : S ⊆ S') (hT : T ⊆ T') :
    E.rectMass S T ≤ E.rectMass S' T' := by
  exact_mod_cast E.rectMassNNReal_mono hS hT

/-! ## The sub-game on a rectangle -/

/-- **The sub-game on a rectangle.**  The verifier samples the hidden edge from `E.q`
conditioned on Alice's question lying in `S` and Bob's in `T`; the constraint is unchanged. -/
def onRect (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z)
    (h : E.rectMassNNReal S T ≠ 0) : EGame Ω W Z A B where
  q := E.q.cond (E.rectEvent S T) h
  left := E.left
  right := E.right
  accept := E.accept

@[simp]
theorem onRect_left (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z)
    (h : E.rectMassNNReal S T ≠ 0) : (E.onRect S T h).left = E.left := rfl

@[simp]
theorem onRect_right (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z)
    (h : E.rectMassNNReal S T ≠ 0) : (E.onRect S T h).right = E.right := rfl

@[simp]
theorem onRect_accept (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z)
    (h : E.rectMassNNReal S T ≠ 0) : (E.onRect S T h).accept = E.accept := rfl

@[simp]
theorem onRect_q (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z)
    (h : E.rectMassNNReal S T ≠ 0) :
    (E.onRect S T h).q = E.q.cond (E.rectEvent S T) h := rfl

/-- The winning probability inside a rectangle is the joint probability of winning *and* landing
in the rectangle, divided by the rectangle's mass. -/
theorem winProb_onRect (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z)
    (h : E.rectMassNNReal S T ≠ 0) (σ : Strategy W Z A B) :
    (E.onRect S T h).winProb σ =
      E.q.prob (fun ω => E.rectEvent S T ω ∧ E.accept ω (σ.1 (E.left ω)) (σ.2 (E.right ω))) /
        E.rectMass S T := by
  classical
  unfold winProb rectMass
  exact FDist.cond_prob_eq E.q (E.rectEvent S T)
    (fun ω => E.accept ω (σ.1 (E.left ω)) (σ.2 (E.right ω))) h

theorem value_onRect_nonneg (E : EGame Ω W Z A B) [Nonempty A] [Nonempty B]
    (S : Finset W) (T : Finset Z) (h : E.rectMassNNReal S T ≠ 0) :
    0 ≤ (E.onRect S T h).value :=
  value_nonneg _

theorem value_onRect_le_one (E : EGame Ω W Z A B) [Nonempty A] [Nonempty B]
    (S : Finset W) (T : Finset Z) (h : E.rectMassNNReal S T ≠ 0) :
    (E.onRect S T h).value ≤ 1 :=
  value_le_one _

/-- The full rectangle recovers the original game. -/
@[simp]
theorem onRect_univ_univ (E : EGame Ω W Z A B)
    (h : E.rectMassNNReal (Finset.univ : Finset W) (Finset.univ : Finset Z) ≠ 0) :
    E.onRect (Finset.univ : Finset W) (Finset.univ : Finset Z) h = E := by
  classical
  have hq : E.q.cond (E.rectEvent (Finset.univ : Finset W) (Finset.univ : Finset Z)) h = E.q := by
    have htrue : E.q.probNNReal (fun _ : Ω => True) ≠ 0 := by simp
    rw [E.q.cond_congr (F := fun _ : Ω => True) (E.rectEvent_univ_univ) h htrue]
    exact E.q.cond_true htrue
  cases E with
  | mk q left right accept => simpa [onRect] using congrArg (fun d => EGame.mk d left right accept) hq

/-! ## Question marginals and bi-regularity -/

/-- The mass of `S ⊆ W` under Alice's question marginal. -/
def leftMass (E : EGame Ω W Z A B) (S : Finset W) : ℝ :=
  E.q.prob (fun ω => E.left ω ∈ S)

/-- The mass of `T ⊆ Z` under Bob's question marginal. -/
def rightMass (E : EGame Ω W Z A B) (T : Finset Z) : ℝ :=
  E.q.prob (fun ω => E.right ω ∈ T)

theorem leftMass_nonneg (E : EGame Ω W Z A B) (S : Finset W) : 0 ≤ E.leftMass S :=
  E.q.prob_nonneg _

theorem rightMass_nonneg (E : EGame Ω W Z A B) (T : Finset Z) : 0 ≤ E.rightMass T :=
  E.q.prob_nonneg _

/-- A rectangle weighs no more than its left side. -/
theorem rectMass_le_leftMass (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z) :
    E.rectMass S T ≤ E.leftMass S := by
  classical
  refine E.q.prob_mono ?_
  rintro ω ⟨hx, -⟩
  exact hx

/-- A rectangle weighs no more than its right side. -/
theorem rectMass_le_rightMass (E : EGame Ω W Z A B) (S : Finset W) (T : Finset Z) :
    E.rectMass S T ≤ E.rightMass T := by
  classical
  refine E.q.prob_mono ?_
  rintro ω ⟨-, hy⟩
  exact hy

/-- **Bi-regularity** of a hidden-edge game: both question marginals are uniform. -/
structure IsBiregular (E : EGame Ω W Z A B) : Prop where
  /-- Alice's question marginal is uniform. -/
  left : ∀ S : Finset W, E.leftMass S = (S.dens : ℝ)
  /-- Bob's question marginal is uniform. -/
  right : ∀ T : Finset Z, E.rightMass T = (T.dens : ℝ)

/-- **Small rectangles are light.**  If a rectangle fails to be `δ`-large then, in a bi-regular
hidden-edge game, it carries mass strictly less than `δ`. -/
theorem IsBiregular.rectMass_lt {E : EGame Ω W Z A B} (hE : E.IsBiregular) {δ : ℝ}
    {S : Finset W} {T : Finset Z} (hsmall : ¬ Game.IsLargeRect (X := W) (Y := Z) δ S T) :
    E.rectMass S T < δ := by
  classical
  rw [Game.IsLargeRect, not_and_or, not_le, not_le] at hsmall
  rcases hsmall with hS | hT
  · calc
      E.rectMass S T ≤ E.leftMass S := E.rectMass_le_leftMass S T
      _ = (S.dens : ℝ) := hE.left S
      _ < δ := hS
  · calc
      E.rectMass S T ≤ E.rightMass T := E.rectMass_le_rightMass S T
      _ = (T.dens : ℝ) := hE.right T
      _ < δ := hT

/-! ## Robustness -/

/-- **`(δ, ε)`-robustness of a hidden-edge game.**  Conditioning on any rectangle of positive
mass whose sides both have density at least `δ` raises the value by at most `ε`.  BSVV
Theorem 1.6 establishes this property for a concatenated game. -/
def IsRobust (E : EGame Ω W Z A B) [Nonempty A] [Nonempty B] (δ ε : ℝ) : Prop :=
  ∀ (S : Finset W) (T : Finset Z) (h : E.rectMassNNReal S T ≠ 0),
    Game.IsLargeRect (X := W) (Y := Z) δ S T → (E.onRect S T h).value ≤ E.value + ε

section Robust

variable [Nonempty A] [Nonempty B]

/-- Robustness weakens as the additive slack grows. -/
theorem IsRobust.mono_eps {E : EGame Ω W Z A B} {δ ε ε' : ℝ}
    (hE : E.IsRobust δ ε) (hle : ε ≤ ε') : E.IsRobust δ ε' := by
  intro S T h hlarge
  exact (hE S T h hlarge).trans (by linarith)

/-- Robustness weakens as the density threshold grows. -/
theorem IsRobust.mono_delta {E : EGame Ω W Z A B} {δ δ' ε : ℝ}
    (hE : E.IsRobust δ ε) (hle : δ ≤ δ') : E.IsRobust δ' ε := by
  intro S T h hlarge
  exact hE S T h (hlarge.mono hle)

/-- Every hidden-edge game is trivially `(δ, 1)`-robust. -/
theorem isRobust_one (E : EGame Ω W Z A B) (δ : ℝ) : E.IsRobust δ 1 := by
  intro S T h _
  have h1 : (E.onRect S T h).value ≤ 1 := value_onRect_le_one E S T h
  have h2 : 0 ≤ E.value := value_nonneg E
  linarith

/-! ## The joint form used by the repetition induction -/

omit [Nonempty A] [Nonempty B] in
/-- On a rectangle of positive mass, the joint probability of landing in the rectangle *and*
winning factors as `rectMass * winProb` of the conditioned sub-game. -/
theorem rectMass_mul_winProb_onRect (E : EGame Ω W Z A B)
    (S : Finset W) (T : Finset Z) (h : E.rectMassNNReal S T ≠ 0) (σ : Strategy W Z A B) :
    E.rectMass S T * (E.onRect S T h).winProb σ =
      E.q.prob (fun ω => E.rectEvent S T ω ∧
        E.accept ω (σ.1 (E.left ω)) (σ.2 (E.right ω))) := by
  classical
  have hpos : 0 < E.rectMass S T := (E.rectMass_pos_iff S T).mpr h
  rw [winProb_onRect]
  field_simp

end Robust

/-- The joint mass of "in the rectangle and winning" is at most the mass of the rectangle. -/
theorem winMass_le_rectMass (E : EGame Ω W Z A B)
    (S : Finset W) (T : Finset Z) (σ : Strategy W Z A B) :
    E.q.prob (fun ω => E.rectEvent S T ω ∧
        E.accept ω (σ.1 (E.left ω)) (σ.2 (E.right ω))) ≤ E.rectMass S T := by
  classical
  refine E.q.prob_mono ?_
  rintro ω ⟨hrect, -⟩
  exact hrect

section Control

variable [Nonempty A] [Nonempty B]

/-- **Rectangle control** at the hidden-edge level, the hypothesis of the rectangle-partition
bound: rectangles satisfying `large` have conditioned value at most `v`, and the others carry
mass at most `δ`. -/
structure IsRectControlled (E : EGame Ω W Z A B)
    (large : Finset W → Finset Z → Prop) (v δ : ℝ) : Prop where
  /-- The controlling value is nonnegative. -/
  bound_nonneg : 0 ≤ v
  /-- Large rectangles have value at most `v`. -/
  controlled : ∀ (S : Finset W) (T : Finset Z) (h : E.rectMassNNReal S T ≠ 0),
    large S T → (E.onRect S T h).value ≤ v
  /-- Small rectangles carry mass at most `δ`. -/
  light : ∀ (S : Finset W) (T : Finset Z), ¬ large S T → E.rectMass S T ≤ δ

/-- `(δ, ε)`-robustness together with bi-regularity is a rectangle control with value
`E.value + ε` and light mass `δ`, where a rectangle is large when both of its sides have density
at least `δ` (BSVV's notion). -/
theorem isRectControlled_of_robust (E : EGame Ω W Z A B) {δ ε : ℝ} (hε : 0 ≤ ε)
    (hbi : E.IsBiregular) (hrob : E.IsRobust δ ε) :
    E.IsRectControlled (Game.IsLargeRect (X := W) (Y := Z) δ) (E.value + ε) δ where
  bound_nonneg := by have := E.value_nonneg; linarith
  controlled := fun S T h hlarge => hrob S T h hlarge
  light := fun S T hsmall => (hbi.rectMass_lt hsmall).le

/-- **Robustness on heavy rectangles is a rectangle control** with Moshkovitz's largeness notion:
if every rectangle of mass at least `δ` has conditioned value at most `v`, then the game is
rectangle-controlled with `large S T := δ ≤ rectMass S T`.  No bi-regularity is needed. -/
theorem isRectControlled_of_heavy (E : EGame Ω W Z A B) {δ v : ℝ} (hv : 0 ≤ v)
    (hheavy : ∀ (S : Finset W) (T : Finset Z) (h : E.rectMassNNReal S T ≠ 0),
      δ ≤ E.rectMass S T → (E.onRect S T h).value ≤ v) :
    E.IsRectControlled (fun S T => δ ≤ E.rectMass S T) v δ where
  bound_nonneg := hv
  controlled := hheavy
  light := fun _ _ hsmall => le_of_not_ge hsmall

/-! ## Per-rectangle bound -/

/-- The win-mass of a controlled rectangle is at most `v` times its mass.

No positivity hypothesis on the rectangle is needed: if it is null then both sides vanish. -/
theorem winMass_le_of_control (E : EGame Ω W Z A B)
    {large : Finset W → Finset Z → Prop} {v δ : ℝ}
    (hctl : E.IsRectControlled large v δ)
    {S : Finset W} {T : Finset Z} (hlarge : large S T) (σ : Strategy W Z A B) :
    E.q.prob (fun ω => E.rectEvent S T ω ∧
        E.accept ω (σ.1 (E.left ω)) (σ.2 (E.right ω))) ≤ v * E.rectMass S T := by
  classical
  by_cases h : E.rectMassNNReal S T = 0
  · have hzero : E.rectMass S T = 0 := by rw [rectMass_eq_coe, h]; simp
    have hle := E.winMass_le_rectMass S T σ
    rw [hzero] at hle ⊢
    simpa using hle
  · have hval : (E.onRect S T h).winProb σ ≤ v :=
      le_trans (strategyValue_le_value _ σ) (hctl.controlled S T h hlarge)
    have hmass : 0 ≤ E.rectMass S T := E.rectMass_nonneg S T
    calc
      E.q.prob (fun ω => E.rectEvent S T ω ∧
          E.accept ω (σ.1 (E.left ω)) (σ.2 (E.right ω)))
          = E.rectMass S T * (E.onRect S T h).winProb σ :=
            (E.rectMass_mul_winProb_onRect S T h σ).symm
      _ ≤ E.rectMass S T * v := mul_le_mul_of_nonneg_left hval hmass
      _ = v * E.rectMass S T := mul_comm _ _

/-- **One rectangle.**  The win-mass of a rectangle is at most `v` times its mass plus `δ`:
either the rectangle is large and controlled by hypothesis, or it is small and its whole mass is
at most `δ`. -/
theorem winMass_rect_le_of_control (E : EGame Ω W Z A B)
    {large : Finset W → Finset Z → Prop} {v δ : ℝ} (hδ : 0 ≤ δ)
    (hctl : E.IsRectControlled large v δ) (S : Finset W) (T : Finset Z)
    (σ : Strategy W Z A B) :
    E.q.prob (fun ω => E.rectEvent S T ω ∧
        E.accept ω (σ.1 (E.left ω)) (σ.2 (E.right ω))) ≤ v * E.rectMass S T + δ := by
  classical
  by_cases hlarge : large S T
  · have := E.winMass_le_of_control hctl hlarge σ
    linarith
  · have hsmall : E.rectMass S T ≤ δ := hctl.light S T hlarge
    have hle := E.winMass_le_rectMass S T σ
    have hnonneg : 0 ≤ v * E.rectMass S T :=
      mul_nonneg hctl.bound_nonneg (E.rectMass_nonneg S T)
    linarith

end Control

end EGame

end

end Games.Fortification
