import PCP.Sumcheck.Basic
import PCP.Composition.PaperSoundness
import PCP.Polynomial.SchwartzZippel

/-!
# Sumcheck soundness

This file proves the soundness of the sumcheck (Lemma 6.16) of Dinur–Harsha–Kindler,
*Polynomially low error PCPs with polyloglog n queries via modular composition*
(DHK, arXiv:1505.06362).

The argument has two parts:

* the nested partial-sum identities telescope, so if the terminal sum of `p̂ · g` is nonzero and
  the final zero check passes, then at least one checked identity is globally false
  (`terminal_sum_zero_of_chain`, `wrong_identity_of_nonzero_terminal_sum`);
* a globally false identity between polynomials of degree at most `d`, tested at a uniformly
  random point of `𝔽^m`, passes with probability at most `d / |𝔽|` by the Schwartz–Zippel lemma
  (`mvPolynomial_eq_eventProb_le_degree_div_card`).

A union bound over the `m + 1` identities gives the acceptance bound
(`accept_prob_le_initialBad_add_identityChecks`, and its Schwartz–Zippel form
`accept_prob_le_initialBad_add_polynomialIdentityChecks`). The input from the outer verifier, that
an invalid witness makes `p(σ) = 0` only with small probability, is a hypothesis: an initial bad
event of probability at most `δInitial` outside which the terminal sum is nonzero, as in the proof
of Lemma 6.16 in DHK.
-/

namespace PCP
namespace Sumcheck
open Probability

open scoped BigOperators

noncomputable section

variable {H K Ω : Type*}

/--
If the claimed partial-sum tables satisfy every sumcheck recurrence, agree with the terminal table
at arity `m`, and pass the arity-zero zero check, then the terminal table has full sum zero.

This is the telescoping step of the proof of Lemma 6.16 of DHK, with the terminal function kept
separate from the claimed final partial-sum table.
-/
theorem terminal_sum_zero_of_chain
    [Fintype H] [AddCommMonoid K]
    (Fseq : (n : ℕ) → (Fin n → H) → K)
    (m : ℕ)
    (terminal : (Fin m → H) → K)
    (hterminal : ∀ x : Fin m → H, Fseq m x = terminal x)
    (hstep : ∀ ⦃n : ℕ⦄, n < m → ∀ x : Fin n → H,
      Fseq n x = ∑ a : H, Fseq (n + 1) (Fin.snoc x a))
    (hzero : Fseq 0 Fin.elim0 = 0) :
    (∑ x : Fin m → H, terminal x) = 0 := by
  have htelescope := PCP.sumcheck_telescopes (H := H) (K := K) Fseq m hstep hzero
  calc
    (∑ x : Fin m → H, terminal x)
        = ∑ x : Fin m → H, Fseq m x := by
          apply Finset.sum_congr rfl
          intro x _hx
          rw [hterminal x]
    _ = 0 := htelescope

/--
Contrapositive of `terminal_sum_zero_of_chain`: if the terminal sum is nonzero and the final zero
check passes, then either the terminal identity `Fseq m = terminal` or one of the partial-sum
identities `Fseq i x = ∑_a Fseq (i + 1) (x, a)` (for some `i < m`) is globally false.
-/
theorem wrong_identity_of_nonzero_terminal_sum
    [Fintype H] [AddCommMonoid K]
    (Fseq : (n : ℕ) → (Fin n → H) → K)
    (m : ℕ)
    (terminal : (Fin m → H) → K)
    (hterminal_sum : (∑ x : Fin m → H, terminal x) ≠ 0)
    (hzero : Fseq 0 Fin.elim0 = 0) :
    (¬ ∀ x : Fin m → H, Fseq m x = terminal x) ∨
      ∃ i : Fin m,
        ¬ ∀ x : Fin i.1 → H,
          Fseq i.1 x = ∑ a : H, Fseq (i.1 + 1) (Fin.snoc x a) := by
  classical
  by_cases hterminal : ∀ x : Fin m → H, Fseq m x = terminal x
  · right
    by_contra hno_step
    have hstep : ∀ ⦃n : ℕ⦄, n < m → ∀ x : Fin n → H,
        Fseq n x = ∑ a : H, Fseq (n + 1) (Fin.snoc x a) := by
      intro n hn x
      by_contra hbad
      exact hno_step ⟨⟨n, hn⟩, fun hall => hbad (hall x)⟩
    exact hterminal_sum
      (terminal_sum_zero_of_chain
        (H := H) (K := K) Fseq m terminal hterminal hstep hzero)
  · exact Or.inl hterminal

/--
Union bound for the sumcheck verifier. Assume every accepting run passes the zero check (which
forces `Fseq 0 () = 0`), the terminal check and every step check; outside an event `InitialBad`
of probability at most `δInitial` the terminal sum is nonzero; and for each of the `m + 1`
identities (terminal and steps), the probability that it is globally false while its check passes
is at most `δCheck`. Then the acceptance probability is at most `δInitial + (m + 1) · δCheck`
(written with `Fintype.card (Option (Fin m))`).

This is the `O(md/|F|)` part of Lemma 6.16 of DHK, stated so that a root bound for each
individual test can be supplied directly.
-/
theorem accept_prob_le_initialBad_add_identityChecks
    [Fintype Ω] [Fintype H] [AddCommMonoid K]
    (Fseq : Ω → (n : ℕ) → (Fin n → H) → K)
    (m : ℕ)
    (terminal : Ω → (Fin m → H) → K)
    (Accept InitialBad ZeroCheck TerminalCheck : Ω → Prop)
    (StepCheck : Fin m → Ω → Prop)
    {δInitial δCheck : ℝ}
    (haccept_checks :
      ∀ ω : Ω, Accept ω →
        ZeroCheck ω ∧ TerminalCheck ω ∧ ∀ i : Fin m, StepCheck i ω)
    (hzero_of_check :
      ∀ ω : Ω, ZeroCheck ω → Fseq ω 0 Fin.elim0 = 0)
    (hterminal_sum_ne :
      ∀ ω : Ω, ¬ InitialBad ω → (∑ x : Fin m → H, terminal ω x) ≠ 0)
    (hInitial : eventProb InitialBad ≤ δInitial)
    (hTerminalCheck :
      eventProb (fun ω : Ω =>
        (¬ ∀ x : Fin m → H, Fseq ω m x = terminal ω x) ∧ TerminalCheck ω) ≤
          δCheck)
    (hStepCheck :
      ∀ i : Fin m,
        eventProb (fun ω : Ω =>
          (¬ ∀ x : Fin i.1 → H,
            Fseq ω i.1 x = ∑ a : H, Fseq ω (i.1 + 1) (Fin.snoc x a)) ∧
              StepCheck i ω) ≤ δCheck) :
    eventProb Accept ≤
      δInitial + (Fintype.card (Option (Fin m)) : ℝ) * δCheck := by
  classical
  let CheckEvent : Option (Fin m) → Ω → Prop :=
    fun check ω =>
      match check with
      | none =>
          (¬ ∀ x : Fin m → H, Fseq ω m x = terminal ω x) ∧ TerminalCheck ω
      | some i =>
          (¬ ∀ x : Fin i.1 → H,
            Fseq ω i.1 x = ∑ a : H, Fseq ω (i.1 + 1) (Fin.snoc x a)) ∧
              StepCheck i ω
  have hcover :
      ∀ ω : Ω, Accept ω → InitialBad ω ∨ ∃ check : Option (Fin m), CheckEvent check ω := by
    intro ω haccept
    by_cases hinitial : InitialBad ω
    · exact Or.inl hinitial
    · have hchecks := haccept_checks ω haccept
      have hwrong :=
        wrong_identity_of_nonzero_terminal_sum
          (H := H) (K := K) (Fseq ω) m (terminal ω)
          (hterminal_sum_ne ω hinitial) (hzero_of_check ω hchecks.1)
      rcases hwrong with hterminal_wrong | hstep_wrong
      · exact Or.inr ⟨none, hterminal_wrong, hchecks.2.1⟩
      · rcases hstep_wrong with ⟨i, hiwrong⟩
        exact Or.inr ⟨some i, hiwrong, hchecks.2.2 i⟩
  have hmono :
      eventProb Accept ≤
        eventProb (fun ω : Ω => InitialBad ω ∨ ∃ check : Option (Fin m), CheckEvent check ω) :=
    eventProb_mono hcover
  have hor :
      eventProb (fun ω : Ω => InitialBad ω ∨ ∃ check : Option (Fin m), CheckEvent check ω) ≤
        eventProb InitialBad +
          eventProb (fun ω : Ω => ∃ check : Option (Fin m), CheckEvent check ω) :=
    eventProb_or_le InitialBad (fun ω : Ω => ∃ check : Option (Fin m), CheckEvent check ω)
  have hexists :
      eventProb (fun ω : Ω => ∃ check : Option (Fin m), CheckEvent check ω) ≤
        ∑ check : Option (Fin m), eventProb (CheckEvent check) :=
    eventProb_exists_le_sum CheckEvent
  have hcheck_sum :
      (∑ check : Option (Fin m), eventProb (CheckEvent check)) ≤
        ∑ _check : Option (Fin m), δCheck := by
    apply Finset.sum_le_sum
    intro check _hcheck
    cases check with
    | none =>
        exact hTerminalCheck
    | some i =>
        exact hStepCheck i
  calc
    eventProb Accept
        ≤ eventProb
          (fun ω : Ω => InitialBad ω ∨ ∃ check : Option (Fin m), CheckEvent check ω) :=
          hmono
    _ ≤ eventProb InitialBad +
          eventProb (fun ω : Ω => ∃ check : Option (Fin m), CheckEvent check ω) :=
          hor
    _ ≤ δInitial + ∑ check : Option (Fin m), eventProb (CheckEvent check) := by
          nlinarith [hInitial, hexists]
    _ ≤ δInitial + ∑ _check : Option (Fin m), δCheck := by
          linarith [hcheck_sum]
    _ = δInitial + (Fintype.card (Option (Fin m)) : ℝ) * δCheck := by
          simp [Finset.sum_const, nsmul_eq_mul]

/--
Schwartz–Zippel for an identity test: if `P ≠ Q` and `P - Q` has total degree at most `d`, then a
uniformly random point `x ∈ 𝔽^n` satisfies `P(x) = Q(x)` with probability at most `d / |𝔽|`.
This bounds each globally false identity check in Lemma 6.16 of DHK.
-/
theorem mvPolynomial_eq_eventProb_le_degree_div_card
    {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    {n d : ℕ} (P Q : MvPolynomial (Fin n) 𝔽)
    (hne : P ≠ Q)
    (hdeg : (P - Q).totalDegree ≤ d) :
    eventProb (fun x : Fin n → 𝔽 => MvPolynomial.eval x P = MvPolynomial.eval x Q) ≤
      (d : ℝ) / (Fintype.card 𝔽 : ℝ) := by
  classical
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsz :=
    mvPolynomial_zero_eventProb_le_degree_div_card
      (K := 𝔽) (n := n) (d := d) (p := P - Q) hsub_ne hdeg
  have hevent :
      (fun x : Fin n → 𝔽 => MvPolynomial.eval x P = MvPolynomial.eval x Q) =
        (fun x : Fin n → 𝔽 => MvPolynomial.eval x (P - Q) = 0) := by
    funext x
    have heval :
        MvPolynomial.eval x (P - Q) = MvPolynomial.eval x P - MvPolynomial.eval x Q :=
      map_sub (MvPolynomial.eval x) P Q
    rw [heval]
    exact propext sub_eq_zero.symm
  rw [hevent]
  exact hsz

/--
Lemma 6.16 of DHK with the Schwartz–Zippel lemma bounding every identity check, for product
randomness.

The randomness is a pair: an outer part `ρ : Rand` (which chooses the quadratic constraint `p` and
the prover tables) and a uniform point `z : 𝔽^m` used by the sumcheck identity tests. Assume that
outside the event `InitialBad` (probability at most `δInitial`) the terminal sum is nonzero, that an
accepting run passes the zero check, the terminal check and the step checks, and that whenever the
terminal or a step identity is globally false, its check implies `P(z) = Q(z)` for two distinct
polynomials `P = checkLeft`, `Q = checkRight` with `P - Q` of total degree at most `d`. Then the
acceptance probability is at most `δInitial + (m + 1) · d / |𝔽|`.

This is the last paragraph of the proof of Lemma 6.16 of DHK, with the paper's `O(md/|F|)` made
explicit as one term per checked identity.
-/
theorem accept_prob_le_initialBad_add_polynomialIdentityChecks
    {𝔽 Rand : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    [Fintype Rand] [Nonempty Rand]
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
    (hterminal_sum_ne :
      ∀ ρ : Rand, ¬ InitialBad ρ → (∑ x : Fin m → 𝔽, terminal ρ x) ≠ 0)
    (hInitial : eventProb InitialBad ≤ δInitial)
    (hTerminalCheck_eval :
      ∀ (ρ : Rand) (z : Fin m → 𝔽), TerminalCheck ρ z →
        MvPolynomial.eval z (checkLeft none ρ) =
          MvPolynomial.eval z (checkRight none ρ))
    (hTerminal_poly_ne :
      ∀ ρ : Rand,
        (¬ ∀ x : Fin m → 𝔽, Fseq ρ m x = terminal ρ x) →
          checkLeft none ρ ≠ checkRight none ρ)
    (hTerminal_degree :
      ∀ ρ : Rand,
        (¬ ∀ x : Fin m → 𝔽, Fseq ρ m x = terminal ρ x) →
          (checkLeft none ρ - checkRight none ρ).totalDegree ≤ d)
    (hStepCheck_eval :
      ∀ (i : Fin m) (ρ : Rand) (z : Fin m → 𝔽), StepCheck i ρ z →
        MvPolynomial.eval z (checkLeft (some i) ρ) =
          MvPolynomial.eval z (checkRight (some i) ρ))
    (hStep_poly_ne :
      ∀ (i : Fin m) (ρ : Rand),
        (¬ ∀ x : Fin i.1 → 𝔽,
          Fseq ρ i.1 x = ∑ a : 𝔽, Fseq ρ (i.1 + 1) (Fin.snoc x a)) →
          checkLeft (some i) ρ ≠ checkRight (some i) ρ)
    (hStep_degree :
      ∀ (i : Fin m) (ρ : Rand),
        (¬ ∀ x : Fin i.1 → 𝔽,
          Fseq ρ i.1 x = ∑ a : 𝔽, Fseq ρ (i.1 + 1) (Fin.snoc x a)) →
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
        (¬ ∀ x : Fin m → 𝔽, Fseq sample.1 m x = terminal sample.1 x) ∧
          TerminalCheckProd sample) ≤ δCheck := by
    apply eventProb_prod_le_of_right_fiber_bound
    intro ρ
    by_cases hwrong : ¬ ∀ x : Fin m → 𝔽, Fseq ρ m x = terminal ρ x
    · have hmono :
          eventProb (fun z : Challenge =>
            (¬ ∀ x : Fin m → 𝔽, Fseq ρ m x = terminal ρ x) ∧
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
            (¬ ∀ x : Fin m → 𝔽, Fseq ρ m x = terminal ρ x) ∧
              TerminalCheckProd (ρ, z)) = fun _z : Challenge => False := by
        funext z
        simp [hwrong]
      rw [hfalse]
      simpa using hδCheck_nonneg
  have hStepCheck :
      ∀ i : Fin m,
        eventProb (fun sample : Rand × Challenge =>
          (¬ ∀ x : Fin i.1 → 𝔽,
            Fseq sample.1 i.1 x =
              ∑ a : 𝔽, Fseq sample.1 (i.1 + 1) (Fin.snoc x a)) ∧
            StepCheckProd i sample) ≤ δCheck := by
    intro i
    apply eventProb_prod_le_of_right_fiber_bound
    intro ρ
    by_cases hwrong :
        ¬ ∀ x : Fin i.1 → 𝔽,
          Fseq ρ i.1 x = ∑ a : 𝔽, Fseq ρ (i.1 + 1) (Fin.snoc x a)
    · have hmono :
          eventProb (fun z : Challenge =>
            (¬ ∀ x : Fin i.1 → 𝔽,
              Fseq ρ i.1 x = ∑ a : 𝔽, Fseq ρ (i.1 + 1) (Fin.snoc x a)) ∧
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
            (¬ ∀ x : Fin i.1 → 𝔽,
              Fseq ρ i.1 x = ∑ a : 𝔽, Fseq ρ (i.1 + 1) (Fin.snoc x a)) ∧
              StepCheckProd i (ρ, z)) = fun _z : Challenge => False := by
        funext z
        simp [hwrong]
      rw [hfalse]
      simpa using hδCheck_nonneg
  exact
    accept_prob_le_initialBad_add_identityChecks
      (H := 𝔽) (K := 𝔽) (Ω := Rand × Challenge)
      (Fseq := fun sample => Fseq sample.1)
      (m := m)
      (terminal := fun sample => terminal sample.1)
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
        exact hzero)
      (hterminal_sum_ne := by
        intro sample hinitial
        exact hterminal_sum_ne sample.1 hinitial)
      (hInitial := hInitialProd)
      (hTerminalCheck := hTerminalCheck)
      (hStepCheck := hStepCheck)

end

end Sumcheck
end PCP
