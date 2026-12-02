import Mathlib.Data.Finset.Density
import Probability.FDist.Conditioning
import Games.General.Basic

/-!
# Sub-games on rectangles

For a finite two-prover game `G` on `(X, Y)` and a *rectangle* `S × T` with `S ⊆ X`, `T ⊆ Y`,
the sub-game `G.onRect S T` is the game in which the verifier samples its question pair from
`G.q` conditioned on landing inside the rectangle.  This is the object underlying the notions of
robustness on large rectangles and fortification in:

* Moshkovitz, *Parallel Repetition from Fortification*;
* Bhangale–Saptharishi–Varma–Venkat, *On Fortification of Projection Games*
  (arXiv:1504.05556), Definition 1.3 (`(δ, ε)`-robust games);
* Bavarian–Vidick–Yuen, *Parallel repetition via fortification* (arXiv:1603.05349).

Rectangles arise in the parallel-repetition analysis because, after fixing a deterministic
strategy pair and the answers on the first `k - 1` coordinates, the set of `k`-th questions
consistent with those answers is a rectangle: the left prover's answer depends only on its own
`k` questions and the right prover's only on its own.

The mass of a rectangle can be zero, so `onRect` takes the nonzero-mass hypothesis as an
explicit argument.  Densities are measured with `Finset.dens` (cast to `ℝ`), and a rectangle is
`δ`-large (`IsLargeRect`) when both sides have density at least `δ`.
-/

namespace Games

open scoped BigOperators

noncomputable section

namespace Game
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The rectangle event `x ∈ S ∧ y ∈ T` on the question space of a two-prover game. -/
def rectEvent (S : Finset X) (T : Finset Y) : X × Y → Prop :=
  fun xy => xy.1 ∈ S ∧ xy.2 ∈ T

instance instDecidablePredRectEvent (S : Finset X) (T : Finset Y) :
    DecidablePred (rectEvent (X := X) (Y := Y) S T) := by
  classical
  exact Classical.decPred _

/-- Membership of Alice's question in a set of questions.  `Finset` membership needs
`DecidableEq X`, which the game model does not assume, so this is supplied classically. -/
instance instDecidablePredMemLeft (S : Finset X) :
    DecidablePred fun xy : X × Y => xy.1 ∈ S := by
  classical
  exact Classical.decPred _

/-- Membership of Bob's question in a set of questions. -/
instance instDecidablePredMemRight (T : Finset Y) :
    DecidablePred fun xy : X × Y => xy.2 ∈ T := by
  classical
  exact Classical.decPred _

/-- Winning is an arbitrary predicate, so decidability is supplied classically.

The instance is global rather than `local` so that every statement about
`fun xy => rectEvent S T xy ∧ G.wins …` uses the same `Decidable` instance; otherwise the
resulting probabilities would not rewrite into one another. -/
instance winsDecidable (G : Game X Y A B) (σ : Strategy X Y A B) :
    DecidablePred fun xy : X × Y => G.wins xy.1 xy.2 (σ.1 xy.1) (σ.2 xy.2) := by
  classical
  exact Classical.decPred _

omit [Fintype X] [Fintype Y] in
@[simp]
theorem rectEvent_apply (S : Finset X) (T : Finset Y) (xy : X × Y) :
    rectEvent S T xy ↔ xy.1 ∈ S ∧ xy.2 ∈ T := Iff.rfl

omit [Fintype A] [Fintype B] in
theorem rectEvent_univ_univ (xy : X × Y) :
    rectEvent (Finset.univ : Finset X) (Finset.univ : Finset Y) xy ↔ True := by
  simp [rectEvent]

/-- The `NNReal`-valued mass of the rectangle `S × T` under the verifier's question
distribution. -/
def rectMassNNReal (G : Game X Y A B) (S : Finset X) (T : Finset Y) : NNReal :=
  G.q.probNNReal (rectEvent S T)

/-- The mass of the rectangle `S × T` under the verifier's question distribution. -/
def rectMass (G : Game X Y A B) (S : Finset X) (T : Finset Y) : ℝ :=
  G.q.prob (rectEvent S T)

theorem rectMass_eq_coe (G : Game X Y A B) (S : Finset X) (T : Finset Y) :
    G.rectMass S T = (G.rectMassNNReal S T : ℝ) := rfl

theorem rectMass_nonneg (G : Game X Y A B) (S : Finset X) (T : Finset Y) :
    0 ≤ G.rectMass S T :=
  G.q.prob_nonneg _

theorem rectMass_le_one (G : Game X Y A B) (S : Finset X) (T : Finset Y) :
    G.rectMass S T ≤ 1 :=
  G.q.prob_le_one _

theorem rectMass_pos_iff (G : Game X Y A B) (S : Finset X) (T : Finset Y) :
    0 < G.rectMass S T ↔ G.rectMassNNReal S T ≠ 0 := by
  rw [rectMass_eq_coe]
  constructor
  · intro h hz
    rw [hz] at h
    simp at h
  · intro h
    exact_mod_cast pos_of_ne_zero h

@[simp]
theorem rectMassNNReal_univ_univ (G : Game X Y A B) :
    G.rectMassNNReal (Finset.univ : Finset X) (Finset.univ : Finset Y) = 1 := by
  classical
  unfold rectMassNNReal
  rw [G.q.probNNReal_congr (F := fun _ => True) rectEvent_univ_univ]
  simp

/-- Monotonicity of rectangle mass in both coordinates. -/
theorem rectMassNNReal_mono (G : Game X Y A B) {S S' : Finset X} {T T' : Finset Y}
    (hS : S ⊆ S') (hT : T ⊆ T') :
    G.rectMassNNReal S T ≤ G.rectMassNNReal S' T' :=
  G.q.probNNReal_mono (by
    rintro xy ⟨hx, hy⟩
    exact ⟨hS hx, hT hy⟩)

theorem rectMass_mono (G : Game X Y A B) {S S' : Finset X} {T T' : Finset Y}
    (hS : S ⊆ S') (hT : T ⊆ T') :
    G.rectMass S T ≤ G.rectMass S' T' := by
  exact_mod_cast G.rectMassNNReal_mono hS hT

/-- **The sub-game on a rectangle.**  The verifier samples `(x, y)` from `G.q` conditioned on
`x ∈ S` and `y ∈ T`; the acceptance predicate is unchanged. -/
def onRect (G : Game X Y A B) (S : Finset X) (T : Finset Y)
    (h : G.rectMassNNReal S T ≠ 0) : Game X Y A B where
  q := G.q.cond (rectEvent S T) h
  accept := G.accept

@[simp]
theorem onRect_accept (G : Game X Y A B) (S : Finset X) (T : Finset Y)
    (h : G.rectMassNNReal S T ≠ 0) :
    (G.onRect S T h).accept = G.accept := rfl

@[simp]
theorem onRect_q (G : Game X Y A B) (S : Finset X) (T : Finset Y)
    (h : G.rectMassNNReal S T ≠ 0) :
    (G.onRect S T h).q = G.q.cond (rectEvent S T) h := rfl

@[simp]
theorem wins_onRect (G : Game X Y A B) (S : Finset X) (T : Finset Y)
    (h : G.rectMassNNReal S T ≠ 0) (x : X) (y : Y) (a : A) (b : B) :
    (G.onRect S T h).wins x y a b ↔ G.wins x y a b := Iff.rfl

/-- The winning probability inside a rectangle is the joint probability of winning *and* landing
in the rectangle, divided by the rectangle's mass. -/
theorem winProb_onRect (G : Game X Y A B) (S : Finset X) (T : Finset Y)
    (h : G.rectMassNNReal S T ≠ 0) (σ : Strategy X Y A B) :
    (G.onRect S T h).winProb σ =
      G.q.prob (fun xy => rectEvent S T xy ∧ G.wins xy.1 xy.2 (σ.1 xy.1) (σ.2 xy.2)) /
        G.rectMass S T := by
  classical
  unfold winProb rectMass
  exact FDist.cond_prob_eq G.q (rectEvent S T)
    (fun xy => G.wins xy.1 xy.2 (σ.1 xy.1) (σ.2 xy.2)) h

theorem value_onRect_nonneg (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (S : Finset X) (T : Finset Y) (h : G.rectMassNNReal S T ≠ 0) :
    0 ≤ (G.onRect S T h).value :=
  value_nonneg _

theorem value_onRect_le_one (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (S : Finset X) (T : Finset Y) (h : G.rectMassNNReal S T ≠ 0) :
    (G.onRect S T h).value ≤ 1 :=
  value_le_one _

/-- The full rectangle recovers the original game. -/
@[simp]
theorem onRect_univ_univ (G : Game X Y A B)
    (h : G.rectMassNNReal (Finset.univ : Finset X) (Finset.univ : Finset Y) ≠ 0) :
    G.onRect (Finset.univ : Finset X) (Finset.univ : Finset Y) h = G := by
  classical
  have hq :
      G.q.cond (rectEvent (Finset.univ : Finset X) (Finset.univ : Finset Y)) h = G.q := by
    have htrue : G.q.probNNReal (fun _ : X × Y => True) ≠ 0 := by simp
    rw [G.q.cond_congr (F := fun _ : X × Y => True) rectEvent_univ_univ h htrue]
    exact G.q.cond_true htrue
  cases G with
  | mk q accept => simpa [onRect] using congrArg (fun d => Game.mk d accept) hq

/-! ## Densities

`Finset.dens` is `ℚ≥0`-valued; the game-theoretic statements quantify over real thresholds, so
we consistently coerce to `ℝ`. -/

/-- A rectangle is `δ`-large when both of its sides have density at least `δ`. -/
def IsLargeRect (δ : ℝ) (S : Finset X) (T : Finset Y) : Prop :=
  δ ≤ (S.dens : ℝ) ∧ δ ≤ (T.dens : ℝ)

theorem IsLargeRect.left {δ : ℝ} {S : Finset X} {T : Finset Y}
    (h : IsLargeRect (X := X) (Y := Y) δ S T) : δ ≤ (S.dens : ℝ) := h.1

theorem IsLargeRect.right {δ : ℝ} {S : Finset X} {T : Finset Y}
    (h : IsLargeRect (X := X) (Y := Y) δ S T) : δ ≤ (T.dens : ℝ) := h.2

theorem isLargeRect_univ_univ {δ : ℝ} (hδ : δ ≤ 1) [Nonempty X] [Nonempty Y] :
    IsLargeRect (X := X) (Y := Y) δ Finset.univ Finset.univ := by
  constructor <;> simpa using hδ

theorem IsLargeRect.mono {δ δ' : ℝ} {S : Finset X} {T : Finset Y}
    (h : IsLargeRect (X := X) (Y := Y) δ S T) (hle : δ' ≤ δ) :
    IsLargeRect (X := X) (Y := Y) δ' S T :=
  ⟨hle.trans h.1, hle.trans h.2⟩

end Game

end

end Games
