import Mathlib.Algebra.BigOperators.Field
import PCP.Composition.DistributionalSoundness

/-!
# Local agreement decoding against a code of small agreement

This file formalizes the local list-decoding argument of Dinur–Harsha–Kindler (DHK), *Polynomially
low error PCPs with polyloglog n queries via modular composition*: the definition of
`τ`-admissible codewords (Definition 2.2), the ambiguity claim (Claim 2.3), and the remark
fixing the parameters (Remark 2.4).

Let `E` be a code whose distinct codewords agree on at most a `μ` fraction of coordinates
(`CodeAgreementAtMost`), and let `w` be an arbitrary received word. A codeword is `τ`-admissible
if it agrees with `w` on at least a `τ` fraction of coordinates. The local decoding of `w` at a
coordinate `j` is the unique admissible codeword agreeing with `w` at `j`, if there is one.

## Main results

* `decodeFailure_prob_le_tau_add_ambiguous`: for any codeword `E y`, the probability that `w`
  agrees with `E y` at `j` but `y` is not the local decoding at `j` is at most `τ` plus the
  probability that `j` is ambiguous (two distinct admissible codewords agree with `w` there).
* `tauAdmissibleSet_card_le_two_div_tau_of_half_inclusionExclusion`: second-order Bonferroni
  bounds the number of admissible codewords by `2 / τ` when `μ ≤ τ² / 4`.
* `decodeFailure_prob_le_tau_add_four_mul_mu_div_tau_sq_paper`: Claim 2.3, failure
  probability at most `τ + 4μ / τ²`.
* `decodeFailure_prob_le_two_mul_tau_of_tau_cube`: with the paper's choice `τ³ = 4μ` the bound
  is `2τ`.
-/

namespace Codes

open scoped BigOperators

noncomputable section

namespace Agreement
open Probability

variable {Message Index Symbol : Type*}
variable [Fintype Index]

/-- The real `0`/`1` indicator of a proposition, decided classically. -/
noncomputable def propIndicator (P : Prop) : ℝ := by
  classical
  exact if P then (1 : ℝ) else 0

/--
Pointwise second-order Bonferroni for ordered off-diagonal pairs:
the number of active elements minus the number of ordered active distinct pairs
is at most `1`.
-/
theorem orderedBonferroniPointwise {α : Type*} [DecidableEq α]
    (s : Finset α) (P : α → Prop) :
    (∑ x ∈ s, propIndicator (P x)) -
        (∑ p ∈ s.offDiag, propIndicator (P p.1 ∧ P p.2)) ≤ 1 := by
  classical
  let A : Finset α := s.filter P
  have hsingle :
      (∑ x ∈ s, propIndicator (P x)) = (A.card : ℝ) := by
    rw [Finset.card_filter]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _hx
    by_cases h : P x <;> simp [propIndicator, h]
  have hfilter :
      s.offDiag.filter (fun p : α × α => P p.1 ∧ P p.2) = A.offDiag := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    simp [A]
    tauto
  have hpair :
      (∑ p ∈ s.offDiag, propIndicator (P p.1 ∧ P p.2)) =
        (A.offDiag.card : ℝ) := by
    rw [← hfilter]
    rw [Finset.card_filter]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p _hp
    by_cases h : P p.1 ∧ P p.2 <;> simp [propIndicator, h]
  have hoff :
      (A.offDiag.card : ℝ) = (A.card : ℝ) * (A.card : ℝ) - (A.card : ℝ) := by
    rw [Finset.offDiag_card]
    rw [Nat.cast_sub]
    · norm_num
    · exact Nat.le_mul_self A.card
  have hsq : 0 ≤ ((A.card : ℝ) - 1) ^ 2 := sq_nonneg _
  rw [hsingle, hpair, hoff]
  nlinarith

/--
Pointwise second-order Bonferroni with the paper's unordered-pair coefficient.
We still sum over ordered off-diagonal pairs, so each collision receives the
factor `1 / 2`.
-/
theorem halfOrderedBonferroniPointwise {α : Type*} [DecidableEq α]
    (s : Finset α) (P : α → Prop) :
    (∑ x ∈ s, propIndicator (P x)) -
        (1 / 2 : ℝ) * (∑ p ∈ s.offDiag, propIndicator (P p.1 ∧ P p.2)) ≤ 1 := by
  classical
  let A : Finset α := s.filter P
  have hsingle :
      (∑ x ∈ s, propIndicator (P x)) = (A.card : ℝ) := by
    rw [Finset.card_filter]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _hx
    by_cases h : P x <;> simp [propIndicator, h]
  have hfilter :
      s.offDiag.filter (fun p : α × α => P p.1 ∧ P p.2) = A.offDiag := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    simp [A]
    tauto
  have hpair :
      (∑ p ∈ s.offDiag, propIndicator (P p.1 ∧ P p.2)) =
        (A.offDiag.card : ℝ) := by
    rw [← hfilter]
    rw [Finset.card_filter]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p _hp
    by_cases h : P p.1 ∧ P p.2 <;> simp [propIndicator, h]
  have hoff :
      (A.offDiag.card : ℝ) = (A.card : ℝ) * ((A.card : ℝ) - 1) := by
    rw [Finset.offDiag_card]
    rw [Nat.cast_sub]
    · rw [Nat.cast_mul]
      ring
    · exact Nat.le_mul_self A.card
  rw [hsingle, hpair, hoff]
  by_cases hn2 : 2 ≤ A.card
  · have hn2r : (2 : ℝ) ≤ A.card := by exact_mod_cast hn2
    nlinarith
  · have hcard0or1 : A.card = 0 ∨ A.card = 1 := by omega
    rcases hcard0or1 with h0 | h1
    · simp [h0]
    · simp [h1]

/--
Finite averaging form of the pointwise Bonferroni inequality: the probabilistic
inclusion-exclusion step of DHK Claim 2.3.
-/
theorem sum_avg_sub_sum_avg_le_one_of_pointwise
    {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (s : Finset α) (f : α → Ω → ℝ) (g : α × α → Ω → ℝ)
    (hpoint : ∀ ω : Ω,
      (∑ x ∈ s, f x ω) - (∑ p ∈ s.offDiag, g p ω) ≤ 1) :
    (∑ x ∈ s, Probability.avg (f x)) - (∑ p ∈ s.offDiag, Probability.avg (g p)) ≤ 1 := by
  classical
  by_cases hΩ : Fintype.card Ω = 0
  · have _hEmpty : IsEmpty Ω := Fintype.card_eq_zero_iff.mp hΩ
    unfold Probability.avg
    simp
  · unfold Probability.avg
    have hrewrite :
        (∑ x ∈ s, (∑ ω : Ω, f x ω) / (Fintype.card Ω : ℝ)) -
            (∑ p ∈ s.offDiag, (∑ ω : Ω, g p ω) / (Fintype.card Ω : ℝ)) =
          (∑ ω : Ω, ((∑ x ∈ s, f x ω) - (∑ p ∈ s.offDiag, g p ω))) /
            (Fintype.card Ω : ℝ) := by
      rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div]
      congr 1
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
    rw [hrewrite]
    have hsum :
        (∑ ω : Ω, ((∑ x ∈ s, f x ω) - (∑ p ∈ s.offDiag, g p ω))) ≤
          ∑ _ω : Ω, (1 : ℝ) := by
      exact Finset.sum_le_sum fun ω _hω => hpoint ω
    calc
      (∑ ω : Ω, ((∑ x ∈ s, f x ω) - ∑ p ∈ s.offDiag, g p ω)) /
          (Fintype.card Ω : ℝ)
          ≤ (∑ _ω : Ω, (1 : ℝ)) / (Fintype.card Ω : ℝ) := by
            exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
      _ = 1 := by
            have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast hΩ
            simpa [Finset.sum_const, nsmul_eq_mul] using div_self hcard

/-- Finite-average scalar multiplication. -/
theorem avg_const_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    Probability.avg (fun ω : Ω => c * f ω) = c * Probability.avg f := by
  unfold Probability.avg
  rw [← Finset.mul_sum]
  ring

/--
Finite averaging form of the Bonferroni inequality with the unordered-pair count, where
ordered off-diagonal pairs carry the factor `1 / 2`.
-/
theorem sum_avg_sub_half_sum_avg_le_one_of_pointwise
    {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (s : Finset α) (f : α → Ω → ℝ) (g : α × α → Ω → ℝ)
    (hpoint : ∀ ω : Ω,
      (∑ x ∈ s, f x ω) - (1 / 2 : ℝ) * (∑ p ∈ s.offDiag, g p ω) ≤ 1) :
    (∑ x ∈ s, Probability.avg (f x)) -
        (1 / 2 : ℝ) * (∑ p ∈ s.offDiag, Probability.avg (g p)) ≤ 1 := by
  classical
  have h := sum_avg_sub_sum_avg_le_one_of_pointwise
    (s := s) (f := f) (g := fun p ω => (1 / 2 : ℝ) * g p ω)
    (by
      intro ω
      rw [← Finset.mul_sum]
      exact hpoint ω)
  have hrewrite :
      (∑ p ∈ s.offDiag, Probability.avg (fun ω : Ω => (1 / 2 : ℝ) * g p ω)) =
        (1 / 2 : ℝ) * (∑ p ∈ s.offDiag, Probability.avg (g p)) := by
    simp [avg_const_mul, Finset.mul_sum]
  rw [hrewrite] at h
  exact h

/--
Second-order Bonferroni for finite uniform probabilities, with ordered
off-diagonal pairs.
-/
theorem orderedBonferroni_eventProb_le_one
    {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (s : Finset α) (P : α → Ω → Prop) :
    (∑ x ∈ s, eventProb (P x)) -
        (∑ p ∈ s.offDiag, eventProb (fun ω : Ω => P p.1 ω ∧ P p.2 ω)) ≤ 1 := by
  change
    (∑ x ∈ s, Probability.avg (fun ω : Ω => propIndicator (P x ω))) -
        (∑ p ∈ s.offDiag,
          Probability.avg (fun ω : Ω => propIndicator (P p.1 ω ∧ P p.2 ω))) ≤ 1
  exact sum_avg_sub_sum_avg_le_one_of_pointwise s
    (fun x ω => propIndicator (P x ω))
    (fun p ω => propIndicator (P p.1 ω ∧ P p.2 ω))
    (fun ω => orderedBonferroniPointwise s (fun x => P x ω))

/--
Second-order Bonferroni for finite uniform probabilities with the paper's
unordered-pair coefficient, represented as half of the ordered off-diagonal
sum.
-/
theorem halfOrderedBonferroni_eventProb_le_one
    {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (s : Finset α) (P : α → Ω → Prop) :
    (∑ x ∈ s, eventProb (P x)) -
        (1 / 2 : ℝ) *
          (∑ p ∈ s.offDiag, eventProb (fun ω : Ω => P p.1 ω ∧ P p.2 ω)) ≤ 1 := by
  change
    (∑ x ∈ s, Probability.avg (fun ω : Ω => propIndicator (P x ω))) -
        (1 / 2 : ℝ) *
          (∑ p ∈ s.offDiag,
            Probability.avg (fun ω : Ω => propIndicator (P p.1 ω ∧ P p.2 ω))) ≤ 1
  exact sum_avg_sub_half_sum_avg_le_one_of_pointwise s
    (fun x ω => propIndicator (P x ω))
    (fun p ω => propIndicator (P p.1 ω ∧ P p.2 ω))
    (fun ω => halfOrderedBonferroniPointwise s (fun x => P x ω))

/-- Agreement probability of two codewords. -/
def codeAgreementProb (E : Message → Index → Symbol) (x y : Message) : ℝ :=
  eventProb fun j : Index => E x j = E y j

/--
The code `E` has relative distance at least `1 - μ`, in agreement form: any two distinct
codewords agree on at most a `μ` fraction of coordinates.
-/
def CodeAgreementAtMost (E : Message → Index → Symbol) (μ : ℝ) : Prop :=
  ∀ ⦃x y : Message⦄, x ≠ y → codeAgreementProb E x y ≤ μ

/-- Agreement probability between a codeword and an arbitrary received word. -/
def wordAgreementProb
    (E : Message → Index → Symbol) (w : Index → Symbol) (x : Message) : ℝ :=
  eventProb fun j : Index => E x j = w j

/-- The `τ`-admissible codewords for a received word `w` (the agreement list `agr_τ(w)` of DHK
Definition 2.2): the messages whose codewords agree with `w` on at least a `τ` fraction of
coordinates. -/
def tauAdmissibleSet [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol) (τ : ℝ) :
    Finset Message :=
  Finset.univ.filter fun x : Message => τ ≤ wordAgreementProb E w x

/-- Membership predicate for `tauAdmissibleSet`. -/
def TauAdmissible [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol) (τ : ℝ)
    (x : Message) : Prop :=
  x ∈ tauAdmissibleSet E w τ

@[simp]
theorem mem_tauAdmissibleSet
    [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol) (τ : ℝ)
    (x : Message) :
    x ∈ tauAdmissibleSet E w τ ↔ τ ≤ wordAgreementProb E w x := by
  classical
  simp [tauAdmissibleSet]

/--
`x` is the local decoding of `w` at coordinate `j`: it is admissible, agrees
with `w` at `j`, and is the unique admissible word that agrees at `j`.
-/
def LocallyDecodesTo [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol) (τ : ℝ)
    (j : Index) (x : Message) : Prop :=
  TauAdmissible E w τ x ∧ E x j = w j ∧
    ∀ y : Message, TauAdmissible E w τ y → E y j = w j → y = x

/-- A coordinate where two distinct admissible codewords both agree with `w`. -/
def AmbiguousPoint [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol) (τ : ℝ)
    (j : Index) : Prop :=
  ∃ x y : Message,
    TauAdmissible E w τ x ∧ TauAdmissible E w τ y ∧ x ≠ y ∧
      E x j = w j ∧ E y j = w j

/--
The bad event in DHK Claim 2.3 for a codeword `E y`: the received
word agrees with `E y` at `j`, but `y` is not the local decoding there.
-/
def DecodeFailureAgainst [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol) (τ : ℝ)
    (y : Message) (j : Index) : Prop :=
  E y j = w j ∧ ¬ LocallyDecodesTo E w τ j y

/-- If `y` is admissible, every decoding failure against `E y` is an ambiguous point. -/
theorem ambiguousPoint_of_decodeFailure_of_admissible
    [Fintype Message]
    {E : Message → Index → Symbol} {w : Index → Symbol}
    {τ : ℝ} {y : Message} {j : Index}
    (hy : TauAdmissible E w τ y)
    (hbad : DecodeFailureAgainst E w τ y j) :
    AmbiguousPoint E w τ j := by
  classical
  rcases hbad with ⟨hmatch, hnot⟩
  have hnot_unique :
      ¬ ∀ z : Message,
        TauAdmissible E w τ z → E z j = w j → z = y := by
    intro huniq
    exact hnot ⟨hy, hmatch, huniq⟩
  push Not at hnot_unique
  rcases hnot_unique with ⟨z, hz_adm, hz_match, hzy⟩
  exact ⟨y, z, hy, hz_adm, by exact fun hyz => hzy hyz.symm, hmatch, hz_match⟩

/--
First step of DHK Claim 2.3: for `0 ≤ τ`, the decoding-failure probability against
`E y` is at most `τ` plus the probability of an ambiguous coordinate.
-/
theorem decodeFailure_prob_le_tau_add_ambiguous
    [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol)
    (τ : ℝ) (y : Message) (hτ : 0 ≤ τ) :
    eventProb (fun j : Index => DecodeFailureAgainst E w τ y j)
      ≤ τ + eventProb (fun j : Index => AmbiguousPoint E w τ j) := by
  classical
  by_cases hy : TauAdmissible E w τ y
  · have hsubset :
        ∀ j : Index,
          DecodeFailureAgainst E w τ y j → AmbiguousPoint E w τ j := by
      intro j hbad
      exact ambiguousPoint_of_decodeFailure_of_admissible hy hbad
    have hle :=
      eventProb_mono (Ω := Index) (E := fun j => DecodeFailureAgainst E w τ y j)
        (F := fun j => AmbiguousPoint E w τ j) hsubset
    have hτambig : eventProb (fun j : Index => AmbiguousPoint E w τ j)
        ≤ τ + eventProb (fun j : Index => AmbiguousPoint E w τ j) := by
      nlinarith
    exact le_trans hle hτambig
  · have hsubset :
        ∀ j : Index,
          DecodeFailureAgainst E w τ y j → E y j = w j := by
      intro j hbad
      exact hbad.1
    have hle_match :
        eventProb (fun j : Index => DecodeFailureAgainst E w τ y j)
          ≤ wordAgreementProb E w y := by
      exact eventProb_mono hsubset
    have hmatch_le : wordAgreementProb E w y ≤ τ := by
      have hnot : ¬ τ ≤ wordAgreementProb E w y := by
        intro hτ
        exact hy ((mem_tauAdmissibleSet E w τ y).2 hτ)
      exact le_of_lt (not_le.mp hnot)
    have hambig_nonneg :
        0 ≤ eventProb (fun j : Index => AmbiguousPoint E w τ j) :=
      eventProb_nonneg _
    nlinarith

/-- A fixed ambiguous pair collides only when the two codewords agree. -/
theorem pair_collision_prob_le_distance
    {E : Message → Index → Symbol} {w : Index → Symbol}
    {μ : ℝ} (hdist : CodeAgreementAtMost E μ)
    {x y : Message} (hxy : x ≠ y) :
    eventProb (fun j : Index => E x j = w j ∧ E y j = w j) ≤ μ := by
  have hsubset :
      ∀ j : Index,
        E x j = w j ∧ E y j = w j → E x j = E y j := by
    intro j h
    exact h.1.trans h.2.symm
  exact (eventProb_mono hsubset).trans (hdist hxy)

/--
Ambiguous coordinates are bounded by the number of ordered admissible pairs
times the codeword-agreement bound.
-/
theorem ambiguousPoint_prob_le_card_sq_mul_distance
    [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol)
    (τ μ : ℝ) (hμ : 0 ≤ μ)
    (hdist : CodeAgreementAtMost E μ) :
    eventProb (fun j : Index => AmbiguousPoint E w τ j)
      ≤ ((tauAdmissibleSet E w τ).card : ℝ) ^ 2 * μ := by
  classical
  let S : Finset Message := tauAdmissibleSet E w τ
  let Pair := {p : Message × Message // p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2}
  let pairEvent : Pair → Index → Prop :=
    fun p j => E p.1.1 j = w j ∧ E p.1.2 j = w j
  have hambig_subset :
      ∀ j : Index,
        AmbiguousPoint E w τ j → ∃ p : Pair, pairEvent p j := by
    intro j h
    rcases h with ⟨x, y, hx, hy, hxy, hxw, hyw⟩
    refine ⟨⟨(x, y), ?_⟩, ?_⟩
    · exact ⟨hx, hy, hxy⟩
    · exact ⟨hxw, hyw⟩
  have hle_exists :
      eventProb (fun j : Index => AmbiguousPoint E w τ j)
        ≤ eventProb (fun j : Index => ∃ p : Pair, pairEvent p j) :=
    eventProb_mono hambig_subset
  have hunion :
      eventProb (fun j : Index => ∃ p : Pair, pairEvent p j)
        ≤ ∑ p : Pair, eventProb (pairEvent p) :=
    eventProb_exists_le_sum pairEvent
  have hpair :
      ∀ p : Pair, eventProb (pairEvent p) ≤ μ := by
    intro p
    exact pair_collision_prob_le_distance (E := E) (w := w) hdist p.2.2.2
  have hsum :
      (∑ p : Pair, eventProb (pairEvent p)) ≤ (Fintype.card Pair : ℝ) * μ := by
    calc
      (∑ p : Pair, eventProb (pairEvent p)) ≤ ∑ _p : Pair, μ := by
        exact Finset.sum_le_sum fun p _hp => hpair p
      _ = (Fintype.card Pair : ℝ) * μ := by
        simp [nsmul_eq_mul]
  have hcard_pair : Fintype.card Pair ≤ S.card * S.card := by
    let f : Pair → S × S := fun p =>
      (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1⟩)
    have hf : Function.Injective f := by
      intro p q hpq
      cases p with
      | mk p hp =>
        cases q with
        | mk q hq =>
          simp [f] at hpq
          rcases hpq with ⟨h1, h2⟩
          cases p
          cases q
          simp at h1 h2
          simp [h1, h2]
    have h := Fintype.card_le_of_injective f hf
    simpa [f] using h
  have hcard_real :
      (Fintype.card Pair : ℝ) * μ ≤ (S.card * S.card : ℕ) * μ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_pair) hμ
  have hpow : ((S.card * S.card : ℕ) : ℝ) * μ = (S.card : ℝ) ^ 2 * μ := by
    norm_num [pow_two]
  have hcard_real' :
      (Fintype.card Pair : ℝ) * μ ≤ (S.card : ℝ) ^ 2 * μ :=
    hcard_real.trans (le_of_eq hpow)
  exact le_trans hle_exists (le_trans hunion (le_trans hsum (by
    simpa [S] using hcard_real')))

/--
DHK Claim 2.3 with the admissible-list size left explicit: the decoding-failure
probability is at most `τ + |agr_τ(w)|² μ`. Substituting the list-size bound
`|agr_τ(w)| ≤ 2 / τ` gives the displayed `τ + 4 μ / τ²` estimate.
-/
theorem decodeFailure_prob_le_tau_add_card_sq_mul_distance
    [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol)
    (τ μ : ℝ) (y : Message) (hτ : 0 ≤ τ) (hμ : 0 ≤ μ)
    (hdist : CodeAgreementAtMost E μ) :
    eventProb (fun j : Index => DecodeFailureAgainst E w τ y j)
      ≤ τ + ((tauAdmissibleSet E w τ).card : ℝ) ^ 2 * μ := by
  have hdecode := decodeFailure_prob_le_tau_add_ambiguous E w τ y hτ
  have hambig := ambiguousPoint_prob_le_card_sq_mul_distance E w τ μ hμ hdist
  nlinarith

/--
DHK Claim 2.3 in the paper's displayed form `τ + 4 μ / τ²`, assuming the list-size
bound `|agr_τ(w)| ≤ 2 / τ` as a hypothesis.
-/
theorem decodeFailure_prob_le_tau_add_four_mul_mu_div_tau_sq_of_card_bound
    [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol)
    (τ μ : ℝ) (y : Message) (hτ : 0 < τ) (hμ : 0 ≤ μ)
    (hdist : CodeAgreementAtMost E μ)
    (hcard : ((tauAdmissibleSet E w τ).card : ℝ) ≤ 2 / τ) :
    eventProb (fun j : Index => DecodeFailureAgainst E w τ y j)
      ≤ τ + 4 * μ / τ ^ 2 := by
  let c : ℝ := (tauAdmissibleSet E w τ).card
  have hdecode :
      eventProb (fun j : Index => DecodeFailureAgainst E w τ y j)
        ≤ τ + c ^ 2 * μ := by
    simpa [c] using
      decodeFailure_prob_le_tau_add_card_sq_mul_distance
        E w τ μ y (le_of_lt hτ) hμ hdist
  have hc_nonneg : 0 ≤ c := by
    exact Nat.cast_nonneg _
  have htwodiv_nonneg : 0 ≤ 2 / τ := by positivity
  have hsq_le : c ^ 2 ≤ (2 / τ) ^ 2 := by
    rw [sq_le_sq]
    rw [abs_of_nonneg hc_nonneg, abs_of_nonneg htwodiv_nonneg]
    simpa [c] using hcard
  have hmul : c ^ 2 * μ ≤ (2 / τ) ^ 2 * μ :=
    mul_le_mul_of_nonneg_right hsq_le hμ
  have hrewrite : (2 / τ) ^ 2 * μ = 4 * μ / τ ^ 2 := by
    field_simp [ne_of_gt hτ]
    ring
  nlinarith

/--
The inclusion-exclusion inequality of DHK Claim 2.3, with ordered pairs: for every
subset `T` of admissible codewords, `|T| τ - |T| (|T| - 1) μ ≤ 1`. It follows from
`CodeAgreementAtMost` (`tauAdmissibleInclusionExclusionBound_of_codeAgreementAtMost`).
-/
def TauAdmissibleInclusionExclusionBound
    [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol)
    (τ μ : ℝ) : Prop :=
  ∀ T : Finset Message,
    T ⊆ tauAdmissibleSet E w τ →
      (T.card : ℝ) * τ - (T.card : ℝ) * ((T.card : ℝ) - 1) * μ ≤ 1

/--
The inclusion-exclusion inequality of DHK Claim 2.3 with the unordered-pair count:
for every subset `T` of admissible codewords, `|T| τ - (1/2) |T| (|T| - 1) μ ≤ 1`, the
finite form of the paper's `binom(ℓ, 2) μ` correction.
-/
def TauAdmissibleHalfInclusionExclusionBound
    [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol)
    (τ μ : ℝ) : Prop :=
  ∀ T : Finset Message,
    T ⊆ tauAdmissibleSet E w τ →
      (T.card : ℝ) * τ -
          (1 / 2 : ℝ) * ((T.card : ℝ) * ((T.card : ℝ) - 1) * μ) ≤ 1

/--
If distinct codewords agree on at most a `μ` fraction of coordinates, the ordered-pair
inclusion-exclusion inequality `TauAdmissibleInclusionExclusionBound` holds: for every subset
`T` of admissible codewords, the sum of single agreements minus the ordered pairwise
intersections is at most one.
-/
theorem tauAdmissibleInclusionExclusionBound_of_codeAgreementAtMost
    [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol)
    (τ μ : ℝ) (hdist : CodeAgreementAtMost E μ) :
    TauAdmissibleInclusionExclusionBound E w τ μ := by
  classical
  intro T hT
  let A : Message → Index → Prop := fun x j => E x j = w j
  have hsingle_lower :
      (T.card : ℝ) * τ ≤ ∑ x ∈ T, eventProb (A x) := by
    calc
      (T.card : ℝ) * τ = ∑ _x ∈ T, τ := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, eventProb (A x) := by
        exact Finset.sum_le_sum fun x hx => by
          have hx_adm : x ∈ tauAdmissibleSet E w τ := hT hx
          simpa [A, wordAgreementProb] using (mem_tauAdmissibleSet E w τ x).1 hx_adm
  have hpair_upper :
      (∑ p ∈ T.offDiag, eventProb (fun j : Index => A p.1 j ∧ A p.2 j))
        ≤ (T.offDiag.card : ℝ) * μ := by
    calc
      (∑ p ∈ T.offDiag, eventProb (fun j : Index => A p.1 j ∧ A p.2 j))
          ≤ ∑ _p ∈ T.offDiag, μ := by
            exact Finset.sum_le_sum fun p hp => by
              have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.1 hp).2.2
              simpa [A] using
                pair_collision_prob_le_distance (E := E) (w := w) hdist hp_ne
      _ = (T.offDiag.card : ℝ) * μ := by
            simp [nsmul_eq_mul]
  have hoff :
      (T.offDiag.card : ℝ) = (T.card : ℝ) * ((T.card : ℝ) - 1) := by
    rw [Finset.offDiag_card]
    rw [Nat.cast_sub]
    · rw [Nat.cast_mul]
      ring
    · exact Nat.le_mul_self T.card
  have hpair_upper' :
      (∑ p ∈ T.offDiag, eventProb (fun j : Index => A p.1 j ∧ A p.2 j))
        ≤ (T.card : ℝ) * ((T.card : ℝ) - 1) * μ := by
    rw [hoff] at hpair_upper
    exact hpair_upper
  have hbonf :
      (∑ x ∈ T, eventProb (A x)) -
          (∑ p ∈ T.offDiag, eventProb (fun j : Index => A p.1 j ∧ A p.2 j)) ≤ 1 := by
    exact orderedBonferroni_eventProb_le_one (s := T) (P := A)
  nlinarith

/--
If distinct codewords agree on at most a `μ` fraction of coordinates, the unordered-pair
inclusion-exclusion inequality `TauAdmissibleHalfInclusionExclusionBound` holds. This is the
version that yields the list-size bound under `μ ≤ τ² / 4`.
-/
theorem tauAdmissibleHalfInclusionExclusionBound_of_codeAgreementAtMost
    [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol)
    (τ μ : ℝ) (hdist : CodeAgreementAtMost E μ) :
    TauAdmissibleHalfInclusionExclusionBound E w τ μ := by
  classical
  intro T hT
  let A : Message → Index → Prop := fun x j => E x j = w j
  have hsingle_lower :
      (T.card : ℝ) * τ ≤ ∑ x ∈ T, eventProb (A x) := by
    calc
      (T.card : ℝ) * τ = ∑ _x ∈ T, τ := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, eventProb (A x) := by
        exact Finset.sum_le_sum fun x hx => by
          have hx_adm : x ∈ tauAdmissibleSet E w τ := hT hx
          simpa [A, wordAgreementProb] using (mem_tauAdmissibleSet E w τ x).1 hx_adm
  have hpair_upper :
      (∑ p ∈ T.offDiag, eventProb (fun j : Index => A p.1 j ∧ A p.2 j))
        ≤ (T.offDiag.card : ℝ) * μ := by
    calc
      (∑ p ∈ T.offDiag, eventProb (fun j : Index => A p.1 j ∧ A p.2 j))
          ≤ ∑ _p ∈ T.offDiag, μ := by
            exact Finset.sum_le_sum fun p hp => by
              have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.1 hp).2.2
              simpa [A] using
                pair_collision_prob_le_distance (E := E) (w := w) hdist hp_ne
      _ = (T.offDiag.card : ℝ) * μ := by
            simp [nsmul_eq_mul]
  have hoff :
      (T.offDiag.card : ℝ) = (T.card : ℝ) * ((T.card : ℝ) - 1) := by
    rw [Finset.offDiag_card]
    rw [Nat.cast_sub]
    · rw [Nat.cast_mul]
      ring
    · exact Nat.le_mul_self T.card
  have hpair_upper' :
      (∑ p ∈ T.offDiag, eventProb (fun j : Index => A p.1 j ∧ A p.2 j))
        ≤ (T.card : ℝ) * ((T.card : ℝ) - 1) * μ := by
    rw [hoff] at hpair_upper
    exact hpair_upper
  have hbonf :
      (∑ x ∈ T, eventProb (A x)) -
          (1 / 2 : ℝ) *
            (∑ p ∈ T.offDiag, eventProb (fun j : Index => A p.1 j ∧ A p.2 j)) ≤ 1 := by
    exact halfOrderedBonferroni_eventProb_le_one (s := T) (P := A)
  nlinarith

/--
List-size half of DHK Claim 2.3 with the ordered-pair count: if `0 < τ ≤ 1`,
`0 ≤ μ ≤ τ² / 8` and the inclusion-exclusion inequality holds, there are at most `2 / τ`
admissible codewords.
-/
theorem tauAdmissibleSet_card_le_two_div_tau_of_inclusionExclusion
    [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol)
    (τ μ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hμ0 : 0 ≤ μ) (hμsmall : μ ≤ τ ^ 2 / 8)
    (hIE : TauAdmissibleInclusionExclusionBound E w τ μ) :
    ((tauAdmissibleSet E w τ).card : ℝ) ≤ 2 / τ := by
  classical
  let S : Finset Message := tauAdmissibleSet E w τ
  by_contra hnot
  have hgt : 2 / τ < (S.card : ℝ) := by
    exact not_le.mp (by simpa [S] using hnot)
  let l : ℕ := Nat.floor (2 / τ) + 1
  have htwo_nonneg : 0 ≤ 2 / τ := by positivity
  have hfloor_lt : Nat.floor (2 / τ) < S.card := by
    exact (Nat.floor_lt htwo_nonneg).2 hgt
  have hl_le : l ≤ S.card := Nat.succ_le_of_lt hfloor_lt
  rcases Finset.exists_subset_card_eq hl_le with ⟨T, hTS, hTcard⟩
  have hT_IE :
      (T.card : ℝ) * τ - (T.card : ℝ) * ((T.card : ℝ) - 1) * μ ≤ 1 := by
    exact hIE T (by simpa [S] using hTS)
  have hl_cast_card : (T.card : ℝ) = (l : ℝ) := by
    exact_mod_cast hTcard
  have hl_gt_two_div : 2 / τ < (l : ℝ) := by
    have hfloor_self : (2 / τ : ℝ) < (Nat.floor (2 / τ) : ℕ) + 1 :=
      Nat.lt_floor_add_one (2 / τ)
    simpa [l] using hfloor_self
  have hl_le_two_div_add_one : (l : ℝ) ≤ 2 / τ + 1 := by
    have hfloor_le : ((Nat.floor (2 / τ) : ℕ) : ℝ) ≤ 2 / τ :=
      Nat.floor_le htwo_nonneg
    have hfloor_le_add :
        ((Nat.floor (2 / τ) : ℝ) + 1) ≤ 2 / τ + 1 :=
      by nlinarith [add_le_add_right hfloor_le (1 : ℝ)]
    simpa [l] using hfloor_le_add
  let x : ℝ := (l : ℝ) * τ
  have hx_gt_two : 2 < x := by
    have hmul := mul_lt_mul_of_pos_right hl_gt_two_div hτ0
    have hcancel : (2 / τ) * τ = 2 := by
      field_simp [ne_of_gt hτ0]
    have hlt : 2 < (l : ℝ) * τ := by
      nlinarith
    simpa [x] using hlt
  have hx_le_three : x ≤ 3 := by
    have hmul := mul_le_mul_of_nonneg_right hl_le_two_div_add_one (le_of_lt hτ0)
    have : (2 / τ + 1) * τ ≤ 3 := by
      field_simp [ne_of_gt hτ0]
      nlinarith
    exact le_trans (by simpa [x, mul_comm, mul_left_comm, mul_assoc] using hmul) this
  have hx_pos : 0 < x := lt_trans (by norm_num) hx_gt_two
  have hx_lt_four : x < 4 := lt_of_le_of_lt hx_le_three (by norm_num)
  have hx_sq_lt : x ^ 2 < 4 * x := by
    nlinarith [mul_pos hx_pos (sub_pos.mpr hx_lt_four)]
  have hx_quad_gt_one : 1 < x - x ^ 2 / 8 := by
    have hx_half_gt : 1 < x / 2 := by nlinarith
    have hx_sq_div_lt : x ^ 2 / 8 < x / 2 := by nlinarith
    nlinarith
  have hterm :
      (l : ℝ) * ((l : ℝ) - 1) * μ ≤ x ^ 2 / 8 := by
    have hl_nonneg : 0 ≤ (l : ℝ) := by positivity
    have hlm1_le_l : (l : ℝ) - 1 ≤ (l : ℝ) := by nlinarith
    have hcoeff_nonneg : 0 ≤ (l : ℝ) * ((l : ℝ) - 1) := by
      have hl_pos : 0 < (l : ℝ) := by
        dsimp [l]
        positivity
      have hlm1_nonneg : 0 ≤ (l : ℝ) - 1 := by
        dsimp [l]
        norm_num
      exact mul_nonneg (le_of_lt hl_pos) hlm1_nonneg
    have hcoeff_le : (l : ℝ) * ((l : ℝ) - 1) ≤ (l : ℝ) ^ 2 := by
      nlinarith
    calc
      (l : ℝ) * ((l : ℝ) - 1) * μ
          ≤ (l : ℝ) ^ 2 * μ := by
            exact mul_le_mul_of_nonneg_right hcoeff_le hμ0
      _ ≤ (l : ℝ) ^ 2 * (τ ^ 2 / 8) := by
            exact mul_le_mul_of_nonneg_left hμsmall (sq_nonneg (l : ℝ))
      _ = x ^ 2 / 8 := by
            dsimp [x]
            ring
  have hquad_le_one : x - x ^ 2 / 8 ≤ 1 := by
    have hT_IE_l :
        (l : ℝ) * τ - (l : ℝ) * ((l : ℝ) - 1) * μ ≤ 1 := by
      simpa [hl_cast_card] using hT_IE
    have hx_def : x = (l : ℝ) * τ := rfl
    nlinarith
  nlinarith

/--
List-size half of DHK Claim 2.3 with the unordered-pair count: if `0 < τ ≤ 1`,
`0 ≤ μ ≤ τ² / 4` and the inclusion-exclusion inequality holds, there are at most `2 / τ`
admissible codewords.
-/
theorem tauAdmissibleSet_card_le_two_div_tau_of_half_inclusionExclusion
    [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol)
    (τ μ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hμ0 : 0 ≤ μ) (hμsmall : μ ≤ τ ^ 2 / 4)
    (hIE : TauAdmissibleHalfInclusionExclusionBound E w τ μ) :
    ((tauAdmissibleSet E w τ).card : ℝ) ≤ 2 / τ := by
  classical
  let S : Finset Message := tauAdmissibleSet E w τ
  by_contra hnot
  have hgt : 2 / τ < (S.card : ℝ) := by
    exact not_le.mp (by simpa [S] using hnot)
  let l : ℕ := Nat.floor (2 / τ) + 1
  have htwo_nonneg : 0 ≤ 2 / τ := by positivity
  have hfloor_lt : Nat.floor (2 / τ) < S.card := by
    exact (Nat.floor_lt htwo_nonneg).2 hgt
  have hl_le : l ≤ S.card := Nat.succ_le_of_lt hfloor_lt
  rcases Finset.exists_subset_card_eq hl_le with ⟨T, hTS, hTcard⟩
  have hT_IE :
      (T.card : ℝ) * τ -
          (1 / 2 : ℝ) * ((T.card : ℝ) * ((T.card : ℝ) - 1) * μ) ≤ 1 := by
    exact hIE T (by simpa [S] using hTS)
  have hl_cast_card : (T.card : ℝ) = (l : ℝ) := by
    exact_mod_cast hTcard
  have hl_gt_two_div : 2 / τ < (l : ℝ) := by
    have hfloor_self : (2 / τ : ℝ) < (Nat.floor (2 / τ) : ℕ) + 1 :=
      Nat.lt_floor_add_one (2 / τ)
    simpa [l] using hfloor_self
  have hl_le_two_div_add_one : (l : ℝ) ≤ 2 / τ + 1 := by
    have hfloor_le : ((Nat.floor (2 / τ) : ℕ) : ℝ) ≤ 2 / τ :=
      Nat.floor_le htwo_nonneg
    have hfloor_le_add :
        ((Nat.floor (2 / τ) : ℝ) + 1) ≤ 2 / τ + 1 :=
      by nlinarith [add_le_add_right hfloor_le (1 : ℝ)]
    simpa [l] using hfloor_le_add
  let x : ℝ := (l : ℝ) * τ
  have hx_gt_two : 2 < x := by
    have hmul := mul_lt_mul_of_pos_right hl_gt_two_div hτ0
    have hcancel : (2 / τ) * τ = 2 := by
      field_simp [ne_of_gt hτ0]
    have hlt : 2 < (l : ℝ) * τ := by
      nlinarith
    simpa [x] using hlt
  have hx_le_three : x ≤ 3 := by
    have hmul := mul_le_mul_of_nonneg_right hl_le_two_div_add_one (le_of_lt hτ0)
    have : (2 / τ + 1) * τ ≤ 3 := by
      field_simp [ne_of_gt hτ0]
      nlinarith
    exact le_trans (by simpa [x, mul_comm, mul_left_comm, mul_assoc] using hmul) this
  have hx_pos : 0 < x := lt_trans (by norm_num) hx_gt_two
  have hx_lt_four : x < 4 := lt_of_le_of_lt hx_le_three (by norm_num)
  have hx_sq_lt : x ^ 2 < 4 * x := by
    nlinarith [mul_pos hx_pos (sub_pos.mpr hx_lt_four)]
  have hx_quad_gt_one : 1 < x - x ^ 2 / 8 := by
    have hx_half_gt : 1 < x / 2 := by nlinarith
    have hx_sq_div_lt : x ^ 2 / 8 < x / 2 := by nlinarith
    nlinarith
  have hterm :
      (1 / 2 : ℝ) * ((l : ℝ) * ((l : ℝ) - 1) * μ) ≤ x ^ 2 / 8 := by
    have hcoeff_nonneg : 0 ≤ (l : ℝ) * ((l : ℝ) - 1) := by
      have hl_pos : 0 < (l : ℝ) := by
        dsimp [l]
        positivity
      have hlm1_nonneg : 0 ≤ (l : ℝ) - 1 := by
        dsimp [l]
        norm_num
      exact mul_nonneg (le_of_lt hl_pos) hlm1_nonneg
    have hcoeff_le : (l : ℝ) * ((l : ℝ) - 1) ≤ (l : ℝ) ^ 2 := by
      nlinarith
    calc
      (1 / 2 : ℝ) * ((l : ℝ) * ((l : ℝ) - 1) * μ)
          ≤ (1 / 2 : ℝ) * ((l : ℝ) ^ 2 * μ) := by
            nlinarith [mul_le_mul_of_nonneg_right hcoeff_le hμ0]
      _ ≤ (1 / 2 : ℝ) * ((l : ℝ) ^ 2 * (τ ^ 2 / 4)) := by
            have hm := mul_le_mul_of_nonneg_left hμsmall (sq_nonneg (l : ℝ))
            nlinarith
      _ = x ^ 2 / 8 := by
            dsimp [x]
            ring
  have hquad_le_one : x - x ^ 2 / 8 ≤ 1 := by
    have hT_IE_l :
        (l : ℝ) * τ -
            (1 / 2 : ℝ) * ((l : ℝ) * ((l : ℝ) - 1) * μ) ≤ 1 := by
      simpa [hl_cast_card] using hT_IE
    have hx_def : x = (l : ℝ) * τ := rfl
    nlinarith
  nlinarith

/--
DHK Claim 2.3 from the ordered-pair inclusion-exclusion inequality: for
`0 < τ ≤ 1` and `0 ≤ μ ≤ τ² / 8`, the decoding-failure probability is at most `τ + 4 μ / τ²`.
-/
theorem decodeFailure_prob_le_tau_add_four_mul_mu_div_tau_sq_of_inclusionExclusion
    [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol)
    (τ μ : ℝ) (y : Message) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hμ0 : 0 ≤ μ) (hμsmall : μ ≤ τ ^ 2 / 8)
    (hdist : CodeAgreementAtMost E μ)
    (hIE : TauAdmissibleInclusionExclusionBound E w τ μ) :
    eventProb (fun j : Index => DecodeFailureAgainst E w τ y j)
      ≤ τ + 4 * μ / τ ^ 2 := by
  exact decodeFailure_prob_le_tau_add_four_mul_mu_div_tau_sq_of_card_bound
    E w τ μ y hτ0 hμ0 hdist
    (tauAdmissibleSet_card_le_two_div_tau_of_inclusionExclusion
      E w τ μ hτ0 hτ1 hμ0 hμsmall hIE)

/--
DHK Claim 2.3 from the unordered-pair inclusion-exclusion inequality: for
`0 < τ ≤ 1` and `0 ≤ μ ≤ τ² / 4`, the decoding-failure probability is at most `τ + 4 μ / τ²`.
-/
theorem decodeFailure_prob_le_tau_add_four_mul_mu_div_tau_sq_of_half_inclusionExclusion
    [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol)
    (τ μ : ℝ) (y : Message) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hμ0 : 0 ≤ μ) (hμsmall : μ ≤ τ ^ 2 / 4)
    (hdist : CodeAgreementAtMost E μ)
    (hIE : TauAdmissibleHalfInclusionExclusionBound E w τ μ) :
    eventProb (fun j : Index => DecodeFailureAgainst E w τ y j)
      ≤ τ + 4 * μ / τ ^ 2 := by
  exact decodeFailure_prob_le_tau_add_four_mul_mu_div_tau_sq_of_card_bound
    E w τ μ y hτ0 hμ0 hdist
    (tauAdmissibleSet_card_le_two_div_tau_of_half_inclusionExclusion
      E w τ μ hτ0 hτ1 hμ0 hμsmall hIE)

/--
DHK Claim 2.3: if distinct codewords agree on at most a `μ` fraction of coordinates,
`0 < τ ≤ 1` and `0 ≤ μ ≤ τ² / 8`, then local decoding fails against any codeword with
probability at most `τ + 4 μ / τ²`.
-/
theorem decodeFailure_prob_le_tau_add_four_mul_mu_div_tau_sq
    [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol)
    (τ μ : ℝ) (y : Message) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hμ0 : 0 ≤ μ) (hμsmall : μ ≤ τ ^ 2 / 8)
    (hdist : CodeAgreementAtMost E μ) :
    eventProb (fun j : Index => DecodeFailureAgainst E w τ y j)
      ≤ τ + 4 * μ / τ ^ 2 := by
  exact decodeFailure_prob_le_tau_add_four_mul_mu_div_tau_sq_of_inclusionExclusion
    E w τ μ y hτ0 hτ1 hμ0 hμsmall hdist
    (tauAdmissibleInclusionExclusionBound_of_codeAgreementAtMost E w τ μ hdist)

/--
DHK Claim 2.3 under the paper's hypothesis `μ ≤ τ² / 4` (using the unordered-pair
inclusion-exclusion count): for `0 < τ ≤ 1` and `0 ≤ μ`, local decoding fails against any
codeword with probability at most `τ + 4 μ / τ²`.
-/
theorem decodeFailure_prob_le_tau_add_four_mul_mu_div_tau_sq_paper
    [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol)
    (τ μ : ℝ) (y : Message) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hμ0 : 0 ≤ μ) (hμsmall : μ ≤ τ ^ 2 / 4)
    (hdist : CodeAgreementAtMost E μ) :
    eventProb (fun j : Index => DecodeFailureAgainst E w τ y j)
      ≤ τ + 4 * μ / τ ^ 2 := by
  exact decodeFailure_prob_le_tau_add_four_mul_mu_div_tau_sq_of_half_inclusionExclusion
    E w τ μ y hτ0 hτ1 hμ0 hμsmall hdist
    (tauAdmissibleHalfInclusionExclusionBound_of_codeAgreementAtMost E w τ μ hdist)

/-- The error expression `τ + 4 μ / τ²` of DHK Claim 2.3. -/
def agreementError (τ μ : ℝ) : ℝ :=
  τ + 4 * μ / τ ^ 2

/-- If `τ^3 = 4 μ` and `τ ≥ 0`, then the code-agreement parameter is nonnegative. -/
theorem mu_nonneg_of_tau_cube {τ μ : ℝ} (hτ0 : 0 ≤ τ) (hcube : τ ^ 3 = 4 * μ) :
    0 ≤ μ := by
  have hτcube_nonneg : 0 ≤ τ ^ 3 := by positivity
  nlinarith

/--
The side condition `τ ≥ 2 √μ` of DHK Claim 2.3, in the form `μ ≤ τ² / 4`, follows from
`τ³ = 4 μ` and `τ ≤ 1`.
-/
theorem mu_le_tau_sq_div_four_of_tau_cube {τ μ : ℝ}
    (hτ1 : τ ≤ 1) (hcube : τ ^ 3 = 4 * μ) :
    μ ≤ τ ^ 2 / 4 := by
  have hτsq_nonneg : 0 ≤ τ ^ 2 := sq_nonneg τ
  have hτcube_le_sq : τ ^ 3 ≤ τ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hτ1 hτsq_nonneg]
  nlinarith

/--
DHK Remark 2.4: if `τ > 0` and `τ³ = 4 μ`, then `τ + 4 μ / τ²` is exactly `2τ`.
-/
theorem agreementError_eq_two_mul_tau_of_tau_cube {τ μ : ℝ}
    (hτ0 : 0 < τ) (hcube : τ ^ 3 = 4 * μ) :
    agreementError τ μ = 2 * τ := by
  unfold agreementError
  field_simp [ne_of_gt hτ0]
  nlinarith

/--
DHK Claim 2.3 with the parameter choice of Remark 2.4: if distinct codewords agree on at most
a `μ` fraction of coordinates, `0 < τ ≤ 1` and `τ³ = 4 μ`, then local decoding fails against
any codeword with probability at most `2τ`.
-/
theorem decodeFailure_prob_le_two_mul_tau_of_tau_cube
    [Fintype Message]
    (E : Message → Index → Symbol) (w : Index → Symbol)
    (τ μ : ℝ) (y : Message) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hcube : τ ^ 3 = 4 * μ)
    (hdist : CodeAgreementAtMost E μ) :
    eventProb (fun j : Index => DecodeFailureAgainst E w τ y j)
      ≤ 2 * τ := by
  have hμ0 : 0 ≤ μ := mu_nonneg_of_tau_cube (le_of_lt hτ0) hcube
  have hμsmall : μ ≤ τ ^ 2 / 4 := mu_le_tau_sq_div_four_of_tau_cube hτ1 hcube
  have hmain := decodeFailure_prob_le_tau_add_four_mul_mu_div_tau_sq_paper
    E w τ μ y hτ0 hτ1 hμ0 hμsmall hdist
  have hrewrite : τ + 4 * μ / τ ^ 2 = 2 * τ := by
    simpa [agreementError] using agreementError_eq_two_mul_tau_of_tau_cube hτ0 hcube
  nlinarith

end Agreement

end

end Codes
