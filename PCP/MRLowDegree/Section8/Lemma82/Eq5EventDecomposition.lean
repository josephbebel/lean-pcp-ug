import Probability.Events.Basic
import PCP.Composition.PaperSoundness

/-!
# §8.2 equation (5): point-agreement-and-explained lower bound

This file formalizes the displayed probability chain of equation (5) in §8.2 of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*: the case split that separates the
list-decoding error from the Schwartz–Zippel error in the Hyperplane vs. Point Lemma
(Lemma 8.2).

In the paper's notation, with `(a, s₁, s₂, x)` drawn uniformly:

* `X`  — point agreement `A(s₁)(x) = A(x) = A(s₂)(x)`;
* `C`  — consistent pair `(s₁, s₂) ∈ E_A`;
* `E`  — explained by some list-decoded polynomial `Qᵢ`.

The displayed chain is
`Pr[X ∧ ¬E] = Pr[C ∧ X ∧ ¬E] + Pr[¬C ∧ X ∧ ¬E]
            ≤ Pr[C ∧ ¬E] + Pr[¬C ∧ X]`
and then `Pr[X ∧ E] ≥ Pr[X] − Pr[X ∧ ¬E]`.

Here `γ` enters through the lower bound `Pr[X] ≥ γ² − 1/|H|`, `δ` through the list-decoding term
`Pr[C ∧ ¬E] ≤ δ + 1/|H|` (from Lemma 7.4's `Pr[¬C ∨ E] ≥ 1 − δ − 1/|H|`), and `szd` is the
Schwartz–Zippel term `Pr[¬C ∧ X] ≤ d/|F|`.

Unlike `lemma82_listDecode_explained`, which combines `X`/`C`/`E` into one composite event
with a single error bound, this file keeps the three events separate and performs the paper's
case split between the two error sources.  The file ends with the arithmetic showing that the
paper's choice `δ = 16 · max{√(d/|F|), 4√(1/|H|)}` is positive and satisfies the slack
condition `2/|H| + d/|F| ≤ δ`.
-/

namespace PCP.MRLowDegree
open Probability

open scoped BigOperators

noncomputable section

/--
**§8.2 eq.(5), event decomposition.**

For the three eq.(5) events `X` (point agreement), `C` (consistent pair), and
`E` (explained by some `Qᵢ`): if `Pr[X] ≥ γ`, the consistent-but-unexplained
mass `Pr[C ∧ ¬E] ≤ δ`, and the inconsistent-agreeing (Schwartz-Zippel) mass
`Pr[¬C ∧ X] ≤ szd`, then the agreeing-and-explained mass
`Pr[X ∧ E] ≥ γ − δ − szd`.

This is exactly the paper's subtraction `Pr[X ∧ E] ≥ Pr[X] − Pr[X ∧ ¬E]` with
`Pr[X ∧ ¬E]` split into its two error sources via
`Pr[X ∧ ¬E] ≤ Pr[C ∧ ¬E] + Pr[¬C ∧ X]`.
-/
theorem eq5_pointAgreementExplained_ge {Ω : Type*} [Fintype Ω]
    (X C E : Ω → Prop) {γ δ szd : ℝ}
    (hX : γ ≤ eventProb X)
    (hCnotE : eventProb (fun ω => C ω ∧ ¬ E ω) ≤ δ)
    (hSZ : eventProb (fun ω => ¬ C ω ∧ X ω) ≤ szd) :
    γ - δ - szd ≤ eventProb (fun ω => X ω ∧ E ω) := by
  classical
  -- `X ⊆ (X ∧ E) ∪ (X ∧ ¬E)`, so `Pr[X] ≤ Pr[X ∧ E] + Pr[X ∧ ¬E]`.
  have hcover :
      eventProb X ≤
        eventProb (fun ω => X ω ∧ E ω) +
          eventProb (fun ω => X ω ∧ ¬ E ω) := by
    have hsub :
        eventProb X ≤
          eventProb (fun ω => (X ω ∧ E ω) ∨ (X ω ∧ ¬ E ω)) := by
      refine eventProb_mono ?_
      intro ω hXω
      by_cases hEω : E ω
      · exact Or.inl ⟨hXω, hEω⟩
      · exact Or.inr ⟨hXω, hEω⟩
    have hor :=
      eventProb_or_le (fun ω => X ω ∧ E ω) (fun ω => X ω ∧ ¬ E ω)
    linarith
  -- `(X ∧ ¬E) ⊆ (C ∧ ¬E) ∪ (¬C ∧ X)`, so `Pr[X ∧ ¬E] ≤ Pr[C ∧ ¬E] + Pr[¬C ∧ X]`.
  have hsplit :
      eventProb (fun ω => X ω ∧ ¬ E ω) ≤
        eventProb (fun ω => C ω ∧ ¬ E ω) +
          eventProb (fun ω => ¬ C ω ∧ X ω) := by
    have hsub :
        eventProb (fun ω => X ω ∧ ¬ E ω) ≤
          eventProb (fun ω => (C ω ∧ ¬ E ω) ∨ (¬ C ω ∧ X ω)) := by
      refine eventProb_mono ?_
      intro ω hω
      obtain ⟨hXω, hnEω⟩ := hω
      by_cases hCω : C ω
      · exact Or.inl ⟨hCω, hnEω⟩
      · exact Or.inr ⟨hCω, hXω⟩
    have hor :=
      eventProb_or_le (fun ω => C ω ∧ ¬ E ω) (fun ω => ¬ C ω ∧ X ω)
    linarith
  linarith

/--
**From the list-decoding cover to the unexplained mass.**  If the list-decoding theorem gives
the paper-form lower bound `Pr[¬C ∨ E] ≥ 1 - δ - 1/|H|`, then the complementary
consistent-but-unexplained event has mass at most `δ + 1/|H|`.

This keeps the paper's three events separate: `C` is hyperplane-pair
consistency and `E` is explanation by one of the list-decoded polynomials.
-/
theorem eventProb_consistentAndUnexplained_le_of_inconsistentOrExplained_ge
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (C E : Ω → Prop) {δ invH : ℝ}
    (h :
      1 - δ - invH ≤ eventProb (fun ω : Ω => ¬ C ω ∨ E ω)) :
    eventProb (fun ω : Ω => C ω ∧ ¬ E ω) ≤ δ + invH := by
  classical
  let G : Ω → Prop := fun ω => ¬ C ω ∨ E ω
  have hcomp := eventProb_not_eq_one_sub G
  have hevent :
      (fun ω : Ω => C ω ∧ ¬ E ω) = fun ω : Ω => ¬ G ω := by
    funext ω
    apply propext
    constructor
    · intro hω hG
      rcases hG with hnC | hE
      · exact hnC hω.1
      · exact hω.2 hE
    · intro hω
      constructor
      · by_contra hC
        exact hω (Or.inl hC)
      · intro hE
        exact hω (Or.inr hE)
  rw [hevent, hcomp]
  linarith

/--
**§8.2 eq.(5) in the paper's `γ² − 2δ` form.**

This is the instantiation of `eq5_pointAgreementExplained_ge` with the paper's input
bounds:

* `Pr[X] ≥ γ² − 1/|H|` (from Lemma 8.1's counting),
* `Pr[C ∧ ¬E] ≤ δ + 1/|H|` (from Lemma 7.4's `Pr[¬C ∨ E] ≥ 1 − δ − 1/|H|`),
* `Pr[¬C ∧ X] ≤ d/|F|` (Schwartz–Zippel, here `szd`),

together with the slack condition `2/|H| + d/|F| ≤ δ` (here `2·invH + szd ≤ δ`),
which the paper's choice `δ = 16 max{√(d/|F|), 4√(1/|H|)}` satisfies.

Then the agreeing-and-explained mass is at least `γ² − 2δ`, the eq.(5) lower bound that the
distributional oracle `Ã` uses.

The arithmetic: `eq5_pointAgreementExplained_ge` gives
`Pr[X ∧ E] ≥ (γ²−1/|H|) − (δ+1/|H|) − d/|F| = γ² − δ − 2/|H| − d/|F|`, and the slack
condition closes `γ² − δ − 2/|H| − d/|F| ≥ γ² − 2δ`. -/
theorem eq5_pointAgreementExplained_ge_paperForm {Ω : Type*} [Fintype Ω]
    (X C E : Ω → Prop) {γ δ invH szd : ℝ}
    (hX : γ ^ 2 - invH ≤ eventProb X)
    (hCnotE : eventProb (fun ω => C ω ∧ ¬ E ω) ≤ δ + invH)
    (hSZ : eventProb (fun ω => ¬ C ω ∧ X ω) ≤ szd)
    (hclose : 2 * invH + szd ≤ δ) :
    γ ^ 2 - 2 * δ ≤ eventProb (fun ω => X ω ∧ E ω) := by
  have h :=
    eq5_pointAgreementExplained_ge X C E
      (γ := γ ^ 2 - invH) (δ := δ + invH) (szd := szd) hX hCnotE hSZ
  linarith

/--
**§8.2 equation (5), direct paper form.**

This combines the paper's list-decoding statement `Pr[¬C ∨ E] ≥ 1 - δ - 1/|H|` with the event
decomposition above, via the complement bound `Pr[C ∧ ¬E] ≤ δ + 1/|H|`.

The hypotheses match the displayed proof:

* `hX`: Lemma 8.1 gives `Pr[X] ≥ γ² - 1/|H|`;
* `hInconsistentOrExplained`: Lemma 7.4 gives `Pr[¬C ∨ E] ≥ 1 - δ - 1/|H|`;
* `hSZ`: Schwartz–Zippel gives `Pr[¬C ∧ X] ≤ d/|F|`;
* `hclose`: the parameter choice gives `2/|H| + d/|F| ≤ δ`.

The conclusion is the equation (5) lower bound `Pr[X ∧ E] ≥ γ² - 2δ`.
-/
theorem eq5_pointAgreementExplained_ge_of_inconsistentOrExplained {Ω : Type*}
    [Fintype Ω] [Nonempty Ω]
    (X C E : Ω → Prop) {γ δ invH szd : ℝ}
    (hX : γ ^ 2 - invH ≤ eventProb X)
    (hInconsistentOrExplained :
      1 - δ - invH ≤ eventProb (fun ω : Ω => ¬ C ω ∨ E ω))
    (hSZ : eventProb (fun ω => ¬ C ω ∧ X ω) ≤ szd)
    (hclose : 2 * invH + szd ≤ δ) :
    γ ^ 2 - 2 * δ ≤ eventProb (fun ω => X ω ∧ E ω) := by
  have hCnotE :
      eventProb (fun ω : Ω => C ω ∧ ¬ E ω) ≤ δ + invH :=
    eventProb_consistentAndUnexplained_le_of_inconsistentOrExplained_ge
      C E hInconsistentOrExplained
  exact eq5_pointAgreementExplained_ge_paperForm X C E hX hCnotE hSZ hclose

/--
**The paper's slack condition for equation (5).**

The paper fixes `δ = 16 · max{√(d/|F|), 4√(1/|H|)}`.  Writing `A = √(d/|F|)` and
`B = √(1/|H|)` (so `A² = d/|F|`, `B² = 1/|H|`), the slack condition `2/|H| + d/|F| ≤ δ`
(the hypothesis `hclose` of `eq5_pointAgreementExplained_ge_paperForm`) becomes
`2·B² + A² ≤ 16 · max A (4B)`.

It holds for `A, B ∈ [0, 1]` (i.e. `d ≤ |F|` and `|H| ≥ 1`): if `4B ≤ A`, then `16·B² ≤ A²`
and `A² ≤ A`; if `A < 4B`, then `A² ≤ 16·B²` and `B² ≤ B`. -/
theorem eq5_slack_le {A B : ℝ}
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1) :
    2 * B ^ 2 + A ^ 2 ≤ 16 * max A (4 * B) := by
  by_cases h : 4 * B ≤ A
  · rw [max_eq_left h]
    have h16 : 16 * B ^ 2 ≤ A ^ 2 := by nlinarith [h, hB, hA]
    nlinarith [h16, hA1, hA]
  · have hlt : A ≤ 4 * B := (not_le.mp h).le
    rw [max_eq_right hlt]
    have h16 : A ^ 2 ≤ 16 * B ^ 2 := by nlinarith [hlt, hB, hA]
    nlinarith [h16, hB1, hB]

/--
**The paper's parameter choice gives the slack of equation (5).**

This is `eq5_slack_le` in the variables of
`eq5_pointAgreementExplained_ge_of_inconsistentOrExplained`: if `A, B ∈ [0, 1]`,
`A² = d/|F|`, `B² = 1/|H|`, and `δ = 16 max A (4B)`, then `2/|H| + d/|F| ≤ δ`.
-/
theorem eq5_close_of_delta_eq_sqrt_terms {A B δ invH szd : ℝ}
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hA_sq : A ^ 2 = szd)
    (hB : 0 ≤ B) (hB1 : B ≤ 1) (hB_sq : B ^ 2 = invH)
    (hδ : δ = 16 * max A (4 * B)) :
    2 * invH + szd ≤ δ := by
  have hslack := eq5_slack_le (A := A) (B := B) hA hA1 hB hB1
  nlinarith

/--
**The paper's `δ` is positive.**

In §8.2, `δ = 16 * max (sqrt (d/|F|)) (4 * sqrt (1/|H|))`.  If `B = sqrt (1/|H|) > 0`, then
`δ = 16 * max A (4 * B) > 0`.
-/
theorem eq5_delta_pos_of_delta_eq_sqrt_terms {A B δ : ℝ}
    (_hA : 0 ≤ A) (hB_pos : 0 < B)
    (hδ : δ = 16 * max A (4 * B)) :
    0 < δ := by
  have hfourB_pos : 0 < 4 * B := by
    nlinarith
  have hmax_pos : 0 < max A (4 * B) := by
    exact lt_of_lt_of_le hfourB_pos (le_max_right A (4 * B))
  rw [hδ]
  nlinarith

/--
**The two numerical side conditions of equation (5).**

From the square-root identities in the paper's definition of `δ`:

* `0 < δ`, needed for the list-size bound `4/δ` and the sampler condition;
* `2 * invH + szd ≤ δ`, the slack that turns the separated equation (5) bound into the
  displayed `γ² - 2δ` lower bound.
-/
theorem eq5_delta_pos_and_close_of_delta_eq_sqrt_terms {A B δ invH szd : ℝ}
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hA_sq : A ^ 2 = szd)
    (hB_pos : 0 < B) (hB1 : B ≤ 1) (hB_sq : B ^ 2 = invH)
    (hδ : δ = 16 * max A (4 * B)) :
    0 < δ ∧ 2 * invH + szd ≤ δ := by
  have hB_nonneg : 0 ≤ B := le_of_lt hB_pos
  constructor
  · exact eq5_delta_pos_of_delta_eq_sqrt_terms hA hB_pos hδ
  · exact
      eq5_close_of_delta_eq_sqrt_terms
        hA hA1 hA_sq hB_nonneg hB1 hB_sq hδ

end

end PCP.MRLowDegree
