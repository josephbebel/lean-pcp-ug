import Games.General.Rectangle

/-!
# Robust games (robustness on large rectangles)

A two-prover game is `(δ, ε)`-**robust** when restricting the verifier's questions to any
rectangle `S × T` whose two sides each have density at least `δ` does not increase the value by
more than `ε`.

This is the hypothesis under which parallel repetition becomes an easy induction:

* Moshkovitz, *Parallel Repetition from Fortification*;
* Bhangale–Saptharishi–Varma–Venkat, *On Fortification of Projection Games*
  (arXiv:1504.05556), Definition 1.3;
* Bavarian–Vidick–Yuen, *Parallel repetition via fortification* (arXiv:1603.05349).

The main consequence, `IsRobust.winMass_le`, converts the value bound on the conditioned sub-game
into a bound on the joint mass of "lands in the rectangle and the provers win".  That joint
form is what the repetition induction uses, and it holds even for null rectangles.
-/

namespace Games

open scoped BigOperators

noncomputable section

namespace Game

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- **`(δ, ε)`-robustness.**  Conditioning on any rectangle of positive mass whose sides both
have density at least `δ` raises the value by at most `ε`. -/
def IsRobust (G : Game X Y A B) [Nonempty A] [Nonempty B] (δ ε : ℝ) : Prop :=
  ∀ (S : Finset X) (T : Finset Y) (h : G.rectMassNNReal S T ≠ 0),
    IsLargeRect (X := X) (Y := Y) δ S T → (G.onRect S T h).value ≤ G.value + ε

variable [Nonempty A] [Nonempty B]

/-- Robustness weakens as the additive slack grows. -/
theorem IsRobust.mono_eps {G : Game X Y A B} {δ ε ε' : ℝ}
    (hG : G.IsRobust δ ε) (hle : ε ≤ ε') : G.IsRobust δ ε' := by
  intro S T h hlarge
  exact (hG S T h hlarge).trans (by linarith)

/-- Robustness weakens as the density threshold grows: fewer rectangles must be controlled. -/
theorem IsRobust.mono_delta {G : Game X Y A B} {δ δ' ε : ℝ}
    (hG : G.IsRobust δ ε) (hle : δ ≤ δ') : G.IsRobust δ' ε := by
  intro S T h hlarge
  exact hG S T h (hlarge.mono hle)

/-- A game of value `1` is robust with no slack at any density threshold: conditioning cannot
push the value above `1`. -/
theorem isRobust_of_value_eq_one {G : Game X Y A B} (hG : G.value = 1) (δ : ℝ) :
    G.IsRobust δ 0 := by
  intro S T h _
  rw [hG, add_zero]
  exact value_onRect_le_one G S T h

/-- Every game is trivially `(δ, 1)`-robust, since values lie in `[0, 1]`. -/
theorem isRobust_one (G : Game X Y A B) (δ : ℝ) : G.IsRobust δ 1 := by
  intro S T h _
  have h1 : (G.onRect S T h).value ≤ 1 := value_onRect_le_one G S T h
  have h2 : 0 ≤ G.value := value_nonneg G
  linarith

/-! ## The joint form used by the repetition induction -/

omit [Nonempty A] [Nonempty B] in
/-- On a rectangle of positive mass, the joint probability of landing in the rectangle *and*
winning factors as `rectMass * winProb` of the conditioned sub-game. -/
theorem rectMass_mul_winProb_onRect (G : Game X Y A B)
    (S : Finset X) (T : Finset Y) (h : G.rectMassNNReal S T ≠ 0) (σ : Strategy X Y A B) :
    G.rectMass S T * (G.onRect S T h).winProb σ =
      G.q.prob (fun xy => rectEvent S T xy ∧ G.wins xy.1 xy.2 (σ.1 xy.1) (σ.2 xy.2)) := by
  classical
  have hpos : 0 < G.rectMass S T := (G.rectMass_pos_iff S T).mpr h
  rw [winProb_onRect]
  field_simp

omit [Nonempty A] [Nonempty B] in
/-- The joint mass of "in the rectangle and winning" is at most the mass of the rectangle.  This
is the degenerate-case bound that makes `IsRobust.winMass_le` unconditional. -/
theorem winMass_le_rectMass (G : Game X Y A B)
    (S : Finset X) (T : Finset Y) (σ : Strategy X Y A B) :
    G.q.prob (fun xy => rectEvent S T xy ∧ G.wins xy.1 xy.2 (σ.1 xy.1) (σ.2 xy.2)) ≤
      G.rectMass S T := by
  classical
  refine G.q.prob_mono ?_
  rintro xy ⟨hrect, -⟩
  exact hrect

/-- **The form of robustness used by the parallel-repetition induction.**

For a `(δ, ε)`-robust game and a `δ`-large rectangle `S × T`, *every* strategy wins inside the
rectangle with joint probability at most `(val(G) + ε) · μ(S × T)`.

No positivity hypothesis on the rectangle is needed: if the rectangle is null then both sides
vanish. -/
theorem IsRobust.winMass_le {G : Game X Y A B} {δ ε : ℝ}
    (hG : G.IsRobust δ ε) {S : Finset X} {T : Finset Y}
    (hlarge : IsLargeRect (X := X) (Y := Y) δ S T) (σ : Strategy X Y A B) :
    G.q.prob (fun xy => rectEvent S T xy ∧ G.wins xy.1 xy.2 (σ.1 xy.1) (σ.2 xy.2)) ≤
      (G.value + ε) * G.rectMass S T := by
  classical
  by_cases h : G.rectMassNNReal S T = 0
  · have hzero : G.rectMass S T = 0 := by
      rw [rectMass_eq_coe, h]; simp
    have hle := G.winMass_le_rectMass S T σ
    rw [hzero] at hle ⊢
    simpa using hle
  · have hval : (G.onRect S T h).winProb σ ≤ G.value + ε :=
      le_trans (strategyValue_le_value _ σ) (hG S T h hlarge)
    have hmass : 0 ≤ G.rectMass S T := G.rectMass_nonneg S T
    calc
      G.q.prob (fun xy => rectEvent S T xy ∧ G.wins xy.1 xy.2 (σ.1 xy.1) (σ.2 xy.2))
          = G.rectMass S T * (G.onRect S T h).winProb σ :=
            (G.rectMass_mul_winProb_onRect S T h σ).symm
      _ ≤ G.rectMass S T * (G.value + ε) := by
            exact mul_le_mul_of_nonneg_left hval hmass
      _ = (G.value + ε) * G.rectMass S T := mul_comm _ _

end Game

end

end Games
