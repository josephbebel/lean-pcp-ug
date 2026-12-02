import PCP.Sumcheck.Soundness

/-!
# Sumcheck soundness over an embedded grid

In the sumcheck lemma of Dinur–Harsha–Kindler, *Polynomially low error PCPs with polyloglog n
queries via modular composition* (DHK, arXiv:1505.06362), the sumcheck polynomials are summed over
an interpolation grid `H`, while the polynomial identity tests sample points of the ambient field.
This file keeps the two domains separate: the partial sums telescope over `H^m` (embedded into the
field by a map `embed : H → K`), and the Schwartz–Zippel tests still sample from the full field.

## Main results

* `wrong_identity_of_nonzero_embedded_grid_sum`: a nonzero grid sum forces a false identity.
* `accept_prob_le_initialBad_add_polynomialIdentityChecksOnGrid`: the soundness bound of the DHK
  sumcheck lemma with the summation grid separate from the sampling field.
-/

namespace PCP
namespace Sumcheck
open Probability

open scoped BigOperators

noncomputable section

variable {H K : Type*}

/-- Embed an `H`-valued point into the ambient coordinate type. -/
def embeddedPoint (embed : H → K) {n : ℕ} (x : Fin n → H) : Fin n → K :=
  fun i => embed (x i)

/-- The embedded arity-zero point is the arity-zero point. -/
theorem embeddedPoint_zero (embed : H → K) :
    embeddedPoint embed (Fin.elim0 : Fin 0 → H) = (Fin.elim0 : Fin 0 → K) := by
  funext i
  exact Fin.elim0 i

/-- Embedded points commute with `Fin.snoc`. -/
theorem embeddedPoint_snoc (embed : H → K) {n : ℕ}
    (x : Fin n → H) (a : H) :
    embeddedPoint embed (Fin.snoc x a) =
      (Fin.snoc (embeddedPoint embed x) (embed a) : Fin (n + 1) → K) := by
  funext i
  refine Fin.lastCases ?last ?cast i
  · simp [embeddedPoint]
  · intro j
    simp [embeddedPoint]

/--
Contrapositive sumcheck telescoping over an embedded grid.

If the terminal sum over the grid `H^m` is nonzero and the arity-zero value `Fseq 0` is `0`, then
either the terminal identity `Fseq m = terminal` fails at some grid point, or for some `i < m` the
partial-sum identity `Fseq i x = ∑ a : H, Fseq (i + 1) (snoc x a)` fails at some grid point.
-/
theorem wrong_identity_of_nonzero_embedded_grid_sum
    [Fintype H] [AddCommMonoid K]
    (embed : H → K)
    (Fseq : (n : ℕ) → (Fin n → K) → K)
    (m : ℕ)
    (terminal : (Fin m → K) → K)
    (hterminal_sum :
      (∑ x : Fin m → H, terminal (embeddedPoint embed x)) ≠ 0)
    (hzero : Fseq 0 Fin.elim0 = 0) :
    (¬ ∀ x : Fin m → H,
        Fseq m (embeddedPoint embed x) = terminal (embeddedPoint embed x)) ∨
      ∃ i : Fin m,
        ¬ ∀ x : Fin i.1 → H,
          Fseq i.1 (embeddedPoint embed x) =
            ∑ a : H, Fseq (i.1 + 1) (embeddedPoint embed (Fin.snoc x a)) := by
  classical
  let Fgrid : (n : ℕ) → (Fin n → H) → K :=
    fun n x => Fseq n (embeddedPoint embed x)
  let terminalGrid : (Fin m → H) → K :=
    fun x => terminal (embeddedPoint embed x)
  have hwrong :=
    wrong_identity_of_nonzero_terminal_sum
      (H := H) (K := K) Fgrid m terminalGrid hterminal_sum
      (by
        change Fseq 0 (embeddedPoint embed (Fin.elim0 : Fin 0 → H)) = 0
        rw [embeddedPoint_zero]
        exact hzero)
  simpa [Fgrid, terminalGrid] using hwrong

variable {𝔽 Rand : Type*}

/--
Soundness of the DHK sumcheck lemma with a separate summation grid, for product randomness.

The verifier's randomness is a pair `(ρ, z)` with `ρ : Rand` and the identity-test point
`z : Fin m → 𝔽` uniform over the ambient field, while the telescoping argument runs over the
embedded grid `H`. If acceptance implies the zero, terminal and step checks, the terminal grid sum
is nonzero outside an event `InitialBad` of probability at most `δInitial`, and every false
identity yields two distinct polynomials, with difference of total degree at most `d`, whose
evaluations the check compares, then the acceptance probability is at most
`δInitial + (m + 1) · d / |𝔽|`. This is the form in which the paper states its sumcheck lemma,
with grid and field kept distinct.
-/
theorem accept_prob_le_initialBad_add_polynomialIdentityChecksOnGrid
    [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    [Fintype H] [Fintype Rand] [Nonempty Rand]
    (embed : H → 𝔽)
    (Fseq : Rand → (n : ℕ) → (Fin n → 𝔽) → 𝔽)
    (m d : ℕ)
    (terminal : Rand → (Fin m → 𝔽) → 𝔽)
    (Accept : Rand × (Fin m → 𝔽) → Prop)
    (InitialBad : Rand → Prop)
    (TerminalCheck : Rand → (Fin m → 𝔽) → Prop)
    (StepCheck : Fin m → Rand → (Fin m → 𝔽) → Prop)
    (checkLeft checkRight :
      Option (Fin m) → Rand → MvPolynomial (Fin m) 𝔽)
    {δInitial : ℝ}
    (haccept_checks :
      ∀ (ρ : Rand) (z : Fin m → 𝔽), Accept (ρ, z) →
        Fseq ρ 0 Fin.elim0 = 0 ∧
          TerminalCheck ρ z ∧ ∀ i : Fin m, StepCheck i ρ z)
    (hterminal_grid_sum_ne :
      ∀ ρ : Rand, ¬ InitialBad ρ →
        (∑ x : Fin m → H, terminal ρ (embeddedPoint embed x)) ≠ 0)
    (hInitial : eventProb InitialBad ≤ δInitial)
    (hTerminalCheck_eval :
      ∀ (ρ : Rand) (z : Fin m → 𝔽), TerminalCheck ρ z →
        MvPolynomial.eval z (checkLeft none ρ) =
          MvPolynomial.eval z (checkRight none ρ))
    (hTerminal_poly_ne :
      ∀ ρ : Rand,
        (¬ ∀ x : Fin m → H,
          Fseq ρ m (embeddedPoint embed x) = terminal ρ (embeddedPoint embed x)) →
          checkLeft none ρ ≠ checkRight none ρ)
    (hTerminal_degree :
      ∀ ρ : Rand,
        (¬ ∀ x : Fin m → H,
          Fseq ρ m (embeddedPoint embed x) = terminal ρ (embeddedPoint embed x)) →
          (checkLeft none ρ - checkRight none ρ).totalDegree ≤ d)
    (hStepCheck_eval :
      ∀ (i : Fin m) (ρ : Rand) (z : Fin m → 𝔽), StepCheck i ρ z →
        MvPolynomial.eval z (checkLeft (some i) ρ) =
          MvPolynomial.eval z (checkRight (some i) ρ))
    (hStep_poly_ne :
      ∀ (i : Fin m) (ρ : Rand),
        (¬ ∀ x : Fin i.1 → H,
          Fseq ρ i.1 (embeddedPoint embed x) =
            ∑ a : H, Fseq ρ (i.1 + 1) (embeddedPoint embed (Fin.snoc x a))) →
          checkLeft (some i) ρ ≠ checkRight (some i) ρ)
    (hStep_degree :
      ∀ (i : Fin m) (ρ : Rand),
        (¬ ∀ x : Fin i.1 → H,
          Fseq ρ i.1 (embeddedPoint embed x) =
            ∑ a : H, Fseq ρ (i.1 + 1) (embeddedPoint embed (Fin.snoc x a))) →
          (checkLeft (some i) ρ - checkRight (some i) ρ).totalDegree ≤ d) :
    eventProb Accept ≤
      δInitial +
        (Fintype.card (Option (Fin m)) : ℝ) *
          ((d : ℝ) / (Fintype.card 𝔽 : ℝ)) := by
  classical
  let Challenge := Fin m → 𝔽
  let δCheck : ℝ := (d : ℝ) / (Fintype.card 𝔽 : ℝ)
  let InitialBadProd : Rand × Challenge → Prop := fun sample => InitialBad sample.1
  let ZeroCheckProd : Rand × Challenge → Prop :=
    fun sample => Fseq sample.1 0 Fin.elim0 = 0
  let TerminalCheckProd : Rand × Challenge → Prop :=
    fun sample => TerminalCheck sample.1 sample.2
  let StepCheckProd : Fin m → Rand × Challenge → Prop :=
    fun i sample => StepCheck i sample.1 sample.2
  let Fgrid : Rand × Challenge → (n : ℕ) → (Fin n → H) → 𝔽 :=
    fun sample n x => Fseq sample.1 n (embeddedPoint embed x)
  let terminalGrid : Rand × Challenge → (Fin m → H) → 𝔽 :=
    fun sample x => terminal sample.1 (embeddedPoint embed x)
  have hInitialProd_eq :
      eventProb InitialBadProd = eventProb InitialBad := by
    rw [eventProb_prod_eq_avg_right]
    unfold eventProb Probability.avg
    apply congrArg (fun x : ℝ => x / (Fintype.card Rand : ℝ))
    apply Finset.sum_congr rfl
    intro ρ _hρ
    by_cases hρ : InitialBad ρ
    · have hcard : (Fintype.card Challenge : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_ne_zero (α := Challenge))
      simp [InitialBadProd, Challenge, hρ, Finset.sum_const, nsmul_eq_mul]
    · simp [InitialBadProd, Challenge, hρ]
  have hInitialProd : eventProb InitialBadProd ≤ δInitial := by
    rw [hInitialProd_eq]
    exact hInitial
  have hδCheck_nonneg : 0 ≤ δCheck := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hTerminalCheck :
      eventProb (fun sample : Rand × Challenge =>
        (¬ ∀ x : Fin m → H,
          Fseq sample.1 m (embeddedPoint embed x) =
            terminal sample.1 (embeddedPoint embed x)) ∧
          TerminalCheckProd sample) ≤ δCheck := by
    apply eventProb_prod_le_of_right_fiber_bound
    intro ρ
    by_cases hwrong :
        ¬ ∀ x : Fin m → H,
          Fseq ρ m (embeddedPoint embed x) = terminal ρ (embeddedPoint embed x)
    · have hmono :
          eventProb (fun z : Challenge =>
            (¬ ∀ x : Fin m → H,
              Fseq ρ m (embeddedPoint embed x) = terminal ρ (embeddedPoint embed x)) ∧
              TerminalCheckProd (ρ, z)) ≤
            eventProb (fun z : Challenge =>
              MvPolynomial.eval z (checkLeft none ρ) =
                MvPolynomial.eval z (checkRight none ρ)) := by
        apply eventProb_mono
        intro z hz
        exact hTerminalCheck_eval ρ z hz.2
      exact hmono.trans
        (mvPolynomial_eq_eventProb_le_degree_div_card
          (P := checkLeft none ρ) (Q := checkRight none ρ)
          (hTerminal_poly_ne ρ hwrong) (hTerminal_degree ρ hwrong))
    · have hfalse :
          (fun z : Challenge =>
            (¬ ∀ x : Fin m → H,
              Fseq ρ m (embeddedPoint embed x) = terminal ρ (embeddedPoint embed x)) ∧
              TerminalCheckProd (ρ, z)) = fun _z : Challenge => False := by
        funext z
        simp [hwrong]
      rw [hfalse]
      simpa using hδCheck_nonneg
  have hStepCheck :
      ∀ i : Fin m,
        eventProb (fun sample : Rand × Challenge =>
          (¬ ∀ x : Fin i.1 → H,
            Fseq sample.1 i.1 (embeddedPoint embed x) =
              ∑ a : H,
                Fseq sample.1 (i.1 + 1) (embeddedPoint embed (Fin.snoc x a))) ∧
            StepCheckProd i sample) ≤ δCheck := by
    intro i
    apply eventProb_prod_le_of_right_fiber_bound
    intro ρ
    by_cases hwrong :
        ¬ ∀ x : Fin i.1 → H,
          Fseq ρ i.1 (embeddedPoint embed x) =
            ∑ a : H, Fseq ρ (i.1 + 1) (embeddedPoint embed (Fin.snoc x a))
    · have hmono :
          eventProb (fun z : Challenge =>
            (¬ ∀ x : Fin i.1 → H,
              Fseq ρ i.1 (embeddedPoint embed x) =
                ∑ a : H, Fseq ρ (i.1 + 1) (embeddedPoint embed (Fin.snoc x a))) ∧
              StepCheckProd i (ρ, z)) ≤
            eventProb (fun z : Challenge =>
              MvPolynomial.eval z (checkLeft (some i) ρ) =
                MvPolynomial.eval z (checkRight (some i) ρ)) := by
        apply eventProb_mono
        intro z hz
        exact hStepCheck_eval i ρ z hz.2
      exact hmono.trans
        (mvPolynomial_eq_eventProb_le_degree_div_card
          (P := checkLeft (some i) ρ) (Q := checkRight (some i) ρ)
          (hStep_poly_ne i ρ hwrong) (hStep_degree i ρ hwrong))
    · have hfalse :
          (fun z : Challenge =>
            (¬ ∀ x : Fin i.1 → H,
              Fseq ρ i.1 (embeddedPoint embed x) =
                ∑ a : H, Fseq ρ (i.1 + 1) (embeddedPoint embed (Fin.snoc x a))) ∧
              StepCheckProd i (ρ, z)) = fun _z : Challenge => False := by
        funext z
        simp [hwrong]
      rw [hfalse]
      simpa using hδCheck_nonneg
  exact
    accept_prob_le_initialBad_add_identityChecks
      (H := H) (K := 𝔽) (Ω := Rand × Challenge)
      (Fseq := Fgrid)
      (m := m)
      (terminal := terminalGrid)
      (Accept := Accept)
      (InitialBad := InitialBadProd)
      (ZeroCheck := ZeroCheckProd)
      (TerminalCheck := TerminalCheckProd)
      (StepCheck := StepCheckProd)
      (δInitial := δInitial)
      (δCheck := δCheck)
      (haccept_checks := by
        intro sample haccept
        rcases sample with ⟨ρ, z⟩
        exact haccept_checks ρ z haccept)
      (hzero_of_check := by
        intro sample hzero
        change Fseq sample.1 0 (embeddedPoint embed (Fin.elim0 : Fin 0 → H)) = 0
        rw [embeddedPoint_zero]
        exact hzero)
      (hterminal_sum_ne := by
        intro sample hinitial
        exact hterminal_grid_sum_ne sample.1 hinitial)
      (hInitial := hInitialProd)
      (hTerminalCheck := hTerminalCheck)
      (hStepCheck := hStepCheck)

end

end Sumcheck
end PCP
