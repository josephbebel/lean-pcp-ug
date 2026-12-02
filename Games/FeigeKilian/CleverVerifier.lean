import Mathlib
import Probability.FDist.Basic

/-!
# Feige--Kilian: the clever verifier and the Section-4 success bound

Section 4 of Feige--Kilian analyzes a clever verifier for a two-prover game with support
`S ⊆ X × Y`.  Each prover receives an ordered list of at most `ell` questions from `X ⊕ Y` and
runs a shrink process on the set of surviving random seeds.  At each stage it either keeps the
heavy top set of `Y`-questions as its cover (option 1) or, when the question lies outside that top
set, conditions on it, which shrinks the surviving seed set by a factor `k` (option 2); Lemma 12
takes `k = n^ε/(2ℓ)`.  This file formalizes:

* Lemma 12 (`feigeKilian_lemma12_option_two_count_le`): option 2 is used at most `c / (ε - φ)`
  times when the initial seed set has at most `n^c` elements;
* the advice and response guess: guessing the option-2 positions and the responses at them
  succeeds with probability at least `1 / (∑_{j ≤ K} C(m, j)) * (1 / (d ℓ))^K`
  (`feigeKilian_advice_success_probability_lower_bound` and its seed-averaged forms);
* Lemma 11 (`feigeKilian_seed_lemma11_of_y_soft_extension` and its variants): on a seed matching
  the guess, the two provers' covers agree and a `Y`-soft extension (`YSoftExtension`) wins every
  checked edge;
* the resulting Section-4 bound for one common prover strategy,
  `feigeKilian_canonical_visible_common_strategy_success_mass_lower_bound_of_seed_bits`, for seeds
  in `Fin b → Bool` with `b ≤ c log₂ n`.

## Implementation notes

The verifier's stages are indexed by `Fin m` (source coordinates); declarations named
`...Source...` follow the paper's process on these coordinates, with full knowledge of the seed.
A prover sees only its own questions, as an ordered list (`FeigeKilianCleverQuestionSet`), sorted
canonically (`FeigeKilianCleverQuestionSet.ofCanonicalPhase`).  Declarations named `...Visible...`
or `...Local...` describe the process a prover computes from that list, indexed by visible slots;
the canonical slot maps (`feigeKilianCanonicalVisibleRawIndex`) relate the two.
-/

namespace Games.FeigeKilian

noncomputable section

section
open Probability

open Classical

/-- `ShrinkChain ρ current steps final`: a chain of seed carriers starting at `current` and ending
at `final`, where each step `(next, optionTwo)` has `next` contained in the previous carrier and,
when `optionTwo = true`, satisfies `ρ * |next| ≤ |previous|`. -/
def ShrinkChain {Ω : Type*} (ρ : ℝ) :
    Finset Ω → List (Finset Ω × Bool) → Finset Ω → Prop
  | current, [], final => final = current
  | current, (next, optionTwo) :: rest, final =>
      next ⊆ current ∧
        (optionTwo = true → ρ * (next.card : ℝ) ≤ (current.card : ℝ)) ∧
          ShrinkChain ρ next rest final

/-- Multiplying the shrink factor over the option-2 transitions gives a finite cardinality bound. -/
theorem shrinkChain_pow_card_le
    {Ω : Type*} (ρ : ℝ) (current final : Finset Ω)
    (steps : List (Finset Ω × Bool))
    (hchain : ShrinkChain ρ current steps final)
    (hfinal : final.Nonempty) (hρ : 0 ≤ ρ) :
    ρ ^ (steps.countP (fun step => step.2)) * (final.card : ℝ) ≤
      (current.card : ℝ) := by
  induction steps generalizing current final with
  | nil =>
      change final = current at hchain
      subst final
      have hcard : (1 : ℝ) ≤ (current.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr hfinal)
      simp
  | cons head rest ih =>
      rcases head with ⟨next, optionTwo⟩
      change next ⊆ current ∧
        (optionTwo = true → ρ * (next.card : ℝ) ≤ (current.card : ℝ)) ∧
          ShrinkChain ρ next rest final at hchain
      have hrest := ih (current := next) (final := final) hchain.2.2 hfinal
      have hsubset : (next.card : ℝ) ≤ (current.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hchain.1
      by_cases hb : optionTwo = true
      · rw [List.countP_cons_of_pos hb, pow_succ]
        have hmul := mul_le_mul_of_nonneg_left hrest hρ
        calc
          ρ ^ (rest.countP (fun step => step.2)) * ρ * (final.card : ℝ) =
              ρ * (ρ ^ (rest.countP (fun step => step.2)) * (final.card : ℝ)) := by
            ring
          _ ≤ ρ * (next.card : ℝ) := hmul
          _ ≤ (current.card : ℝ) := hchain.2.1 hb
      · have hcount :
            (List.countP (fun step => step.2) ((next, optionTwo) :: rest)) =
              rest.countP (fun step => step.2) := by
          rw [List.countP_cons]
          simp [hb]
        rw [hcount]
        exact hrest.trans hsubset

/-- The paper's exponent `φ = (1 + log₂ ℓ) / log₂ n` satisfies
`log (n^ε / (2ℓ)) = (ε - φ) log n`. -/
lemma feigeKilian_log_shrink_factor_eq
    {n ell ε φ : ℝ} (hn : 1 < n) (hell : 0 < ell)
    (hphi : φ = (1 + log2 ell) / log2 n) :
    Real.log (n ^ ε / (2 * ell)) = (ε - φ) * Real.log n := by
  have hnpos : 0 < n := lt_trans zero_lt_one hn
  have hlogn : Real.log n ≠ 0 := ne_of_gt (Real.log_pos hn)
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  have hellpos : 0 < 2 * ell := by positivity
  rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hnpos ε)) (ne_of_gt hellpos)]
  rw [Real.log_rpow hnpos]
  rw [Real.log_mul (by norm_num) (ne_of_gt hell)]
  rw [hphi]
  unfold log2
  field_simp [hlogn, hlog2]

/-- Lemma 12 of Feige--Kilian: a seed chain whose option-2 transitions shrink by the factor
`n^ε/(2ℓ)` uses that option at most `c / (ε - φ)` times.  The paper's equality `|R₀| = n^c` for
the initial carrier is assumed only as the upper bound `|R₀| ≤ n^c`. -/
theorem feigeKilian_lemma12_option_two_count_le
    {Ω : Type*} (ρ n ell c ε φ : ℝ)
    (current final : Finset Ω)
    (steps : List (Finset Ω × Bool))
    (hchain : ShrinkChain ρ current steps final)
    (hfinal : final.Nonempty) (hcurrent : current.Nonempty) (hn : 1 < n) (hell : 0 < ell)
    (hfactor : ρ = n ^ ε / (2 * ell))
    (hcard : (current.card : ℝ) ≤ (n : ℝ) ^ c)
    (hphi : φ = (1 + log2 ell) / log2 n) (hφ : φ < ε) :
    (steps.countP (fun step => step.2) : ℝ) ≤ c / (ε - φ) := by
  have hlogρ : Real.log ρ = (ε - φ) * Real.log n := by
    rw [hfactor]
    exact feigeKilian_log_shrink_factor_eq hn hell hphi
  have hρpos : 0 ≤ ρ := by
    rw [hfactor]
    positivity
  have hρ : 1 < ρ := by
    apply (Real.log_pos_iff hρpos).mp
    rw [hlogρ]
    exact mul_pos (sub_pos.mpr hφ) (Real.log_pos hn)
  have hpow := shrinkChain_pow_card_le ρ current final steps hchain hfinal (by linarith)
  have hfinal_card : (1 : ℝ) ≤ (final.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hfinal)
  have hpow_le : ρ ^ (steps.countP (fun step => step.2)) ≤
      (current.card : ℝ) := by
    calc
      ρ ^ (steps.countP (fun step => step.2)) =
          ρ ^ (steps.countP (fun step => step.2)) * 1 := by ring
      _ ≤ ρ ^ (steps.countP (fun step => step.2)) * (final.card : ℝ) := by
        gcongr
      _ ≤ (current.card : ℝ) := hpow
  have hcurrent_pos : 0 < (current.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hcurrent)
  have hcurrent_log : Real.log (current.card : ℝ) ≤ c * Real.log n := by
    have hlog := Real.log_le_log hcurrent_pos hcard
    rw [Real.log_rpow (by linarith [hn]) c] at hlog
    exact hlog
  have hlogpow :
      Real.log (ρ ^ (steps.countP (fun step => step.2))) ≤
        Real.log (current.card : ℝ) := by
    apply Real.log_le_log
    · positivity
    · exact hpow_le
  rw [Real.log_pow] at hlogpow
  have hcount_log :
      (steps.countP (fun step => step.2) : ℝ) * Real.log ρ ≤ c * Real.log n :=
    hlogpow.trans hcurrent_log
  rw [hlogρ] at hcount_log
  have hlogn : 0 < Real.log n := Real.log_pos hn
  have hscaled :
      (steps.countP (fun step => step.2) : ℝ) * (ε - φ) ≤ c := by
    apply le_of_mul_le_mul_right
    · calc
      (steps.countP (fun step => step.2) : ℝ) * (ε - φ) * Real.log n =
          (steps.countP (fun step => step.2) : ℝ) * ((ε - φ) * Real.log n) := by
            ring
      _ ≤ c * Real.log n := hcount_log
    · exact hlogn
  exact (le_div_iff₀ (sub_pos.mpr hφ)).2 hscaled

/-- The real-valued bound of Lemma 12 gives the natural-number budget `⌊c / (ε - φ)⌋₊` on option-2
uses, which bounds the advice alphabet. -/
theorem feigeKilian_lemma12_option_two_count_le_natFloor
    {Ω : Type*} (ρ n ell c ε φ : ℝ)
    (current final : Finset Ω)
    (steps : List (Finset Ω × Bool))
    (hchain : ShrinkChain ρ current steps final)
    (hfinal : final.Nonempty) (hcurrent : current.Nonempty) (hn : 1 < n) (hell : 0 < ell)
    (hfactor : ρ = n ^ ε / (2 * ell))
    (hcard : (current.card : ℝ) ≤ (n : ℝ) ^ c)
    (hphi : φ = (1 + log2 ell) / log2 n) (hφ : φ < ε) :
    steps.countP (fun step => step.2) ≤ ⌊c / (ε - φ)⌋₊ := by
  apply Nat.le_floor
  exact feigeKilian_lemma12_option_two_count_le ρ n ell c ε φ current final steps hchain hfinal
    hcurrent hn hell hfactor hcard hphi hφ

/-- The finite advice patterns that announce `option 2` at most `K` times among `m` stages. -/
def AdvicePattern (m K : ℕ) :=
  {A : Finset (Fin m) // A.card ≤ K}

noncomputable instance advicePatternFintype (m K : ℕ) : Fintype (AdvicePattern m K) :=
  Fintype.subtype
    ((Finset.univ : Finset (Finset (Fin m))).filter (fun A => A.card ≤ K))
    (by simp)

/-- The number of advice strings is bounded by the sum of the cardinalities of the exact slices. -/
theorem feigeKilian_advice_pattern_card_le (m K : ℕ) :
    Fintype.card (AdvicePattern m K) ≤
      ∑ j ∈ Finset.range (K + 1), Nat.choose m j := by
  classical
  let patterns : Finset (Finset (Fin m)) :=
    (Finset.univ : Finset (Finset (Fin m))).filter (fun A => A.card ≤ K)
  let slices : Finset (Finset (Fin m)) :=
    (Finset.range (K + 1)).biUnion
      (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin m)))
  have hcover : patterns ⊆ slices := by
    intro A hA
    have hA' := Finset.mem_filter.mp hA
    apply Finset.mem_biUnion.mpr
    refine ⟨A.card, ?_, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hA'.2)
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
  have hpatterns : patterns.card = Fintype.card (AdvicePattern m K) := by
    change
      ((Finset.univ : Finset (Finset (Fin m))).filter (fun A => A.card ≤ K)).card =
        Fintype.card {A : Finset (Fin m) // A.card ≤ K}
    rw [Fintype.card_subtype]
  calc
    Fintype.card (AdvicePattern m K) = patterns.card := hpatterns.symm
    _ ≤ slices.card := Finset.card_le_card hcover
    _ ≤ ∑ j ∈ Finset.range (K + 1),
        (Finset.powersetCard j (Finset.univ : Finset (Fin m))).card := by
      simpa [slices] using
        (Finset.card_biUnion_le (s := Finset.range (K + 1))
          (t := fun j => Finset.powersetCard j (Finset.univ : Finset (Fin m))))
    _ = ∑ j ∈ Finset.range (K + 1), Nat.choose m j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.card_powersetCard]
      simp

/-- Uniformly guessing an admissible advice pattern succeeds with probability at least the
reciprocal of the paper's bound `∑_{j ≤ K} C(m, j)`. -/
theorem feigeKilian_advice_guess_probability_lower_bound (m K : ℕ) :
    (1 : ℝ) /
        (∑ j ∈ Finset.range (K + 1), Nat.choose m j) ≤
      1 / (Fintype.card (AdvicePattern m K) : ℝ) := by
  classical
  have hnonempty : Nonempty (AdvicePattern m K) :=
    ⟨⟨∅, by simp⟩⟩
  have hpatterns := feigeKilian_advice_pattern_card_le m K
  have hpattern_pos : 0 < Fintype.card (AdvicePattern m K) :=
    Fintype.card_pos_iff.mpr hnonempty
  have hpatterns_real :
      (Fintype.card (AdvicePattern m K) : ℝ) ≤
        (∑ j ∈ Finset.range (K + 1), Nat.choose m j : ℕ) := by
    exact_mod_cast hpatterns
  exact one_div_le_one_div_of_le (by exact_mod_cast hpattern_pos) hpatterns_real

/-- The advice-pattern guess followed by one response guess, of probability `1 / (d ℓ)`, at each of
the `r ≤ K` announced positions succeeds with probability at least
`1 / (∑_{j ≤ K} C(m, j)) * (1 / (d ℓ))^K`. -/
theorem feigeKilian_advice_success_probability_lower_bound
    (m K r d ell : ℕ) (hr : r ≤ K) (hd : 0 < d) (hell : 0 < ell) :
    (1 : ℝ) /
        (∑ j ∈ Finset.range (K + 1), Nat.choose m j) *
        (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
      1 / (Fintype.card (AdvicePattern m K) : ℝ) *
        (1 / ((d * ell : ℕ) : ℝ)) ^ r := by
  have hq := feigeKilian_advice_guess_probability_lower_bound m K
  have hnonempty : Nonempty (AdvicePattern m K) :=
    ⟨⟨∅, by simp⟩⟩
  have hcard_pos : 0 < Fintype.card (AdvicePattern m K) :=
    Fintype.card_pos_iff.mpr hnonempty
  have hbase_nonneg : 0 ≤ 1 / ((d * ell : ℕ) : ℝ) := by
    positivity
  have hbase_le_one : 1 / ((d * ell : ℕ) : ℝ) ≤ (1 : ℝ) := by
    have hden : (1 : ℝ) ≤ ((d * ell : ℕ) : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (Nat.ne_of_gt hd) (Nat.ne_of_gt hell)))
    have h := one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hden
    simpa using h
  have hpows :
      (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
        (1 / ((d * ell : ℕ) : ℝ)) ^ r :=
    pow_le_pow_of_le_one hbase_nonneg hbase_le_one hr
  calc
    (1 : ℝ) /
          (∑ j ∈ Finset.range (K + 1), Nat.choose m j) *
          (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
        1 / (Fintype.card (AdvicePattern m K) : ℝ) *
          (1 / ((d * ell : ℕ) : ℝ)) ^ K := by
      exact mul_le_mul_of_nonneg_right hq (by positivity)
    _ ≤ 1 / (Fintype.card (AdvicePattern m K) : ℝ) *
          (1 / ((d * ell : ℕ) : ℝ)) ^ r := by
      exact mul_le_mul_of_nonneg_left hpows (by positivity)

/-- The response maps on the announced positions of `A` that agree with `target`.  The response
guess is made only at the positions announced by the advice pattern: the paper pays one factor
`1 / (d * ell)` per announced position, rather than paying for guesses at all `2 * ell`
stages. -/
def responseMatches {m K b : ℕ} (A : AdvicePattern m K)
    (target : (↥A.1) → Fin b) : Finset ((↥A.1) → Fin b) :=
  Finset.univ.filter (fun g => ∀ i, g i = target i)

/-- For a fixed advice pattern and target responses, exactly one response map is successful. -/
theorem responseMatches_card {m K b : ℕ} (A : AdvicePattern m K)
    (target : (↥A.1) → Fin b) :
    (responseMatches A target).card = 1 := by
  have hsingleton : responseMatches A target = {target} := by
    ext g
    simp only [responseMatches, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro h
      funext i
      exact h i
    · intro h
      subst g
      intro i
      rfl
  rw [hsingleton]
  simp

/-- The response space for a pattern with `r` announced positions has cardinality `b^r`. -/
theorem response_space_card {m K b : ℕ} (A : AdvicePattern m K) :
    Fintype.card ((↥A.1) → Fin b) = b ^ A.1.card := by
  rw [Fintype.card_fun, Fintype.card_fin]
  simp

/-- The paper's advice guess followed by its conditional response guesses, at finite cardinality.

The right-hand side is the exact mass of matching the target response map after guessing `A`:
`1 / |AdvicePattern|` for the advice and `1 / b^|A|` for the response.  The left-hand side
replaces the pattern cardinality by the paper's choose-sum bound and the response exponent by the
budget `K`. -/
theorem feigeKilian_advice_response_guess_mass_lower_bound
    (m K b : ℕ) (A : AdvicePattern m K)
    (target : (↥A.1) → Fin b) (hb : 0 < b) :
    (1 : ℝ) /
        (∑ j ∈ Finset.range (K + 1), Nat.choose m j) *
        (1 / (b : ℝ)) ^ K ≤
      1 / (Fintype.card (AdvicePattern m K) : ℝ) *
        (responseMatches A target).card /
          (Fintype.card ((↥A.1) → Fin b) : ℝ) := by
  have hr : A.1.card ≤ K := A.2
  have hscalar := feigeKilian_advice_success_probability_lower_bound
    m K A.1.card b 1 hr hb (by omega)
  have hmatch := responseMatches_card A target
  have hspace := response_space_card (b := b) A
  convert hscalar using 1
  · norm_num
  · rw [hmatch, hspace]
    push_cast
    rw [one_div_pow]
    ring

/-- The response choices available to a prover holding question set `Z`: the edges of `S` whose
`X` endpoint lies in `Z`. -/
def feigeKilianSourceResponseChoices
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y)) (Z : Finset (X ⊕ Y)) : Finset (X × Y) :=
  S.filter (fun p => Sum.inl p.1 ∈ Z)

/-- The response-choice set `feigeKilianSourceResponseChoices S Z` has at most `d * ell`
elements. -/
theorem feigeKilian_source_response_choices_card_le
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y)) (Z : Finset (X ⊕ Y)) (d ell : ℕ)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hZ : Z.card ≤ ell) :
    (feigeKilianSourceResponseChoices S Z).card ≤ d * ell := by
  let fiber : (X ⊕ Y) → Finset (X × Y) := fun q =>
    match q with
    | Sum.inl x => S.filter (fun p => p.1 = x)
    | Sum.inr _ => ∅
  have hcover :
      feigeKilianSourceResponseChoices S Z ⊆ Z.biUnion fiber := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    apply Finset.mem_biUnion.mpr
    refine ⟨Sum.inl p.1, hp'.2, ?_⟩
    simpa [fiber] using (Finset.mem_filter.mpr ⟨hp'.1, rfl⟩)
  have hcard :
      (Z.biUnion fiber).card ≤ ∑ q ∈ Z, (fiber q).card := by
    simpa using (Finset.card_biUnion_le (s := Z) (t := fiber))
  have hfiber : ∀ q, (fiber q).card ≤ d := by
    intro q
    cases q with
    | inl x => exact hdegree x
    | inr y => simp [fiber]
  calc
    (feigeKilianSourceResponseChoices S Z).card ≤ (Z.biUnion fiber).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ q ∈ Z, (fiber q).card := hcard
    _ ≤ ∑ q ∈ Z, d := by
      apply Finset.sum_le_sum
      intro q hq
      exact hfiber q
    _ = Z.card * d := by simp
    _ ≤ ell * d := Nat.mul_le_mul_right d hZ
    _ = d * ell := Nat.mul_comm _ _

/-- Every edge `(x, y) ∈ S` with `x` in the question set `Z` is a response choice with `Y`
endpoint `y`. -/
theorem feigeKilian_source_response_choices_covers
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y)) (Z : Finset (X ⊕ Y)) (y : Y)
    (hy : ∃ x, Sum.inl x ∈ Z ∧ (x, y) ∈ S) :
    ∃ p ∈ feigeKilianSourceResponseChoices S Z, p.2 = y := by
  rcases hy with ⟨x, hxZ, hxy⟩
  refine ⟨(x, y), ?_, rfl⟩
  exact Finset.mem_filter.mpr ⟨hxy, hxZ⟩

/-- Enumeration of a nonempty finite type `α` by a coin in `Fin b`: the coin value is reduced modulo
`Fintype.card α`. -/
noncomputable def feigeKilianFiniteChoiceSampler
    {α : Type*} [Fintype α] [Nonempty α] (b : ℕ) : Fin b → α :=
  fun u =>
    (Fintype.equivFin α).symm
      ⟨u.1 % Fintype.card α,
        Nat.mod_lt _ (Fintype.card_pos_iff.mpr inferInstance)⟩

/-- The fixed-coin enumeration is surjective whenever the coin space is at least as large as the
enumerated finite response space. -/
theorem feigeKilianFiniteChoiceSampler_surjective
    {α : Type*} [Fintype α] [Nonempty α] (b : ℕ)
    (hcard : Fintype.card α ≤ b) :
    Function.Surjective (feigeKilianFiniteChoiceSampler (α := α) b) := by
  intro a
  refine ⟨⟨(Fintype.equivFin α a).1,
    lt_of_lt_of_le (Fintype.equivFin α a).2 hcard⟩, ?_⟩
  apply (Fintype.equivFin α).injective
  simp only [feigeKilianFiniteChoiceSampler, Equiv.apply_symm_apply]
  apply Fin.ext
  exact Nat.mod_eq_of_lt (Fintype.equivFin α a).2

/-- The response sampler that replaces each finite choice space `choices i` by the common coin
space `Fin b`, through `feigeKilianFiniteChoiceSampler`. -/
noncomputable def feigeKilianSourceResponseCoinSampler
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {m K b : ℕ}
    (A : AdvicePattern m K)
    (choices : (↥A.1) → Finset (X × Y))
    (hchoices : ∀ i, (choices i).Nonempty) :
    (i : ↥A.1) → Fin b → ↥(choices i) :=
  fun i =>
    let : Nonempty (↥(choices i)) :=
      ⟨⟨Classical.choose (hchoices i), Classical.choose_spec (hchoices i)⟩⟩
    feigeKilianFiniteChoiceSampler b

/-- The coin realizations whose sampled edges have `Y` endpoint `target i` at every announced
position `i`: the event behind the paper's `1/(d*ell)` response guesses. -/
def feigeKilianSourceResponseCoinMatches
    {X Y : Type*} {m K b : ℕ} [DecidableEq X] [DecidableEq Y]
    (A : AdvicePattern m K)
    (choices : (↥A.1) → Finset (X × Y))
    (sampler : (i : ↥A.1) → Fin b → ↥(choices i))
    (target : (↥A.1) → Y) :
    Finset ((i : ↥A.1) → Fin b) :=
  Finset.univ.filter (fun g => ∀ i, (sampler i (g i)).1.2 = target i)

/-- The `Y`-valued response produced at each announced position by one coin realization. -/
def feigeKilianSourceResponseCoinTarget
    {X Y : Type*} {m K b : ℕ} [DecidableEq X] [DecidableEq Y]
    (A : AdvicePattern m K)
    (choices : (↥A.1) → Finset (X × Y))
    (sampler : (i : ↥A.1) → Fin b → ↥(choices i))
    (g : (i : ↥A.1) → Fin b) : (↥A.1) → Y :=
  fun i => (sampler i (g i)).1.2

/-- Membership in the fixed-coin event is exactly agreement with its sampled `Y` targets. -/
theorem feigeKilian_source_response_coin_matches_iff
    {X Y : Type*} {m K b : ℕ} [DecidableEq X] [DecidableEq Y]
    (A : AdvicePattern m K)
    (choices : (↥A.1) → Finset (X × Y))
    (sampler : (i : ↥A.1) → Fin b → ↥(choices i))
    (g : (i : ↥A.1) → Fin b)
    (target : (↥A.1) → Y) :
    g ∈ feigeKilianSourceResponseCoinMatches A choices sampler target ↔
      ∀ i, feigeKilianSourceResponseCoinTarget A choices sampler g i = target i := by
  simp [feigeKilianSourceResponseCoinMatches, feigeKilianSourceResponseCoinTarget]

/-- A total target `Fin m → Y` may replace the target on announced positions in the coin event
when the two agree on every announced position. -/
theorem feigeKilian_source_response_coin_matches_of_target_extension
    {X Y : Type*} {m K b : ℕ} [DecidableEq X] [DecidableEq Y]
    (A : AdvicePattern m K)
    (choices : (↥A.1) → Finset (X × Y))
    (sampler : (i : ↥A.1) → Fin b → ↥(choices i))
    (g : (i : ↥A.1) → Fin b)
    (target₀ : (↥A.1) → Y) (target : Fin m → Y)
    (hext : ∀ i : ↥A.1, target i.1 = target₀ i)
    (hcoin : g ∈ feigeKilianSourceResponseCoinMatches A choices sampler target₀) :
    g ∈ feigeKilianSourceResponseCoinMatches A choices sampler (fun i => target i.1) := by
  rw [feigeKilian_source_response_coin_matches_iff] at hcoin ⊢
  intro i
  exact (hcoin i).trans (hext i).symm

/-- Replace the seed-dependent response products by a common `Fin b` coin space while retaining
the paper's per-option lower bound. -/
theorem feigeKilian_source_response_coin_experiment
    {X Y : Type*} {m K b : ℕ} [DecidableEq X] [DecidableEq Y]
    (A : AdvicePattern m K)
    (choices : (↥A.1) → Finset (X × Y))
    (target : (↥A.1) → Y)
    (hchoices : ∀ i, (choices i).Nonempty)
    (hcard : ∀ i, (choices i).card ≤ b)
    (hcover : ∀ i, ∃ p ∈ choices i, p.2 = target i)
    (hb : 0 < b) :
    (∀ i, Function.Surjective
      (feigeKilianSourceResponseCoinSampler (b := b) A choices hchoices i)) ∧
      (1 / (b : ℝ)) ^ K ≤
        (feigeKilianSourceResponseCoinMatches A choices
          (feigeKilianSourceResponseCoinSampler (b := b) A choices hchoices) target).card /
          (Fintype.card ((i : ↥A.1) → Fin b) : ℝ) := by
  let sampler : (i : ↥A.1) → Fin b → ↥(choices i) :=
    feigeKilianSourceResponseCoinSampler A choices hchoices
  have hsurjective : ∀ i, Function.Surjective (sampler i) := by
    intro i
    let : Nonempty (↥(choices i)) :=
      ⟨⟨Classical.choose (hchoices i), Classical.choose_spec (hchoices i)⟩⟩
    have hcard' : Fintype.card (↥(choices i)) ≤ b := by
      simpa using hcard i
    simpa [sampler, feigeKilianSourceResponseCoinSampler] using
      (feigeKilianFiniteChoiceSampler_surjective
        (α := ↥(choices i)) b hcard')
  have hgood : ∀ i : ↥A.1, ∃ u : Fin b,
      (sampler i u).1.2 = target i := by
    intro i
    rcases hcover i with ⟨p, hp, htarget⟩
    rcases hsurjective i ⟨p, hp⟩ with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [hu]
    exact htarget
  let g₀ : (i : ↥A.1) → Fin b := fun i => Classical.choose (hgood i)
  have hg₀ : g₀ ∈ feigeKilianSourceResponseCoinMatches A choices sampler target := by
    simp only [feigeKilianSourceResponseCoinMatches, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    exact Classical.choose_spec (hgood i)
  have hmatch_pos :
      0 < (feigeKilianSourceResponseCoinMatches A choices sampler target).card :=
    Finset.card_pos.mpr ⟨g₀, hg₀⟩
  have hspace_pos :
      0 < Fintype.card ((i : ↥A.1) → Fin b) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨g₀⟩)
  have hspace_nat :
      Fintype.card ((i : ↥A.1) → Fin b) = b ^ A.1.card := by
    rw [Fintype.card_pi]
    simp
  have hspace_real :
      (Fintype.card ((i : ↥A.1) → Fin b) : ℝ) =
        (b : ℝ) ^ A.1.card := by
    exact_mod_cast hspace_nat
  have hbase_nonneg : 0 ≤ 1 / (b : ℝ) := by positivity
  have hbase_le_one : 1 / (b : ℝ) ≤ (1 : ℝ) := by
    have hbreal : (1 : ℝ) ≤ b := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hb))
    simpa using (one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hbreal)
  have hpow :
      (1 / (b : ℝ)) ^ K ≤ (1 / (b : ℝ)) ^ A.1.card :=
    pow_le_pow_of_le_one hbase_nonneg hbase_le_one A.2
  have hrecip :
      (1 / (b : ℝ)) ^ A.1.card ≤
        1 / (Fintype.card ((i : ↥A.1) → Fin b) : ℝ) := by
    rw [one_div_pow, hspace_real]
  have hratio :
      1 / (Fintype.card ((i : ↥A.1) → Fin b) : ℝ) ≤
        (feigeKilianSourceResponseCoinMatches A choices sampler target).card /
          (Fintype.card ((i : ↥A.1) → Fin b) : ℝ) := by
    apply (div_le_div_iff_of_pos_right (by exact_mod_cast hspace_pos)).2
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hmatch_pos))
  have hmass := hpow.trans (hrecip.trans hratio)
  simpa [sampler] using And.intro hsurjective hmass

/-- The seeds of `R` whose advice pattern is `A` and whose response event holds for the coin
realization `g`; pigeonholing over `(A, g)` makes one such pair common to many seeds. -/
noncomputable def feigeKilianSourceCommonGuessCarrier
    {Ω : Type*} [DecidableEq Ω]
    {m K b : ℕ}
    (R : Finset Ω)
    (patternOf : Ω → AdvicePattern m K)
    (responseEvent : Ω → (A : AdvicePattern m K) →
      ((i : ↥A.1) → Fin b) → Prop)
    (A : AdvicePattern m K)
    (g : (i : ↥A.1) → Fin b) : Finset Ω :=
  R.filter (fun r => patternOf r = A ∧ responseEvent r A g)

/-- The finite pigeonhole bound for a relation with at least one witness per seed. -/
theorem feigeKilian_finset_relation_pigeonhole_ratio
    {Ω α : Type*} [DecidableEq Ω] [Fintype α]
    (R : Finset Ω) (rel : Ω → α → Prop)
    (hR : R.Nonempty) (hrel : ∀ r ∈ R, ∃ a, rel r a) :
    ∃ a, (1 : ℝ) / Fintype.card α ≤
      (R.filter (fun r => rel r a)).card / R.card := by
  classical
  have hRpos : (0 : ℝ) < R.card := by
    exact_mod_cast (Finset.card_pos.mpr hR)
  obtain ⟨r₀, hr₀⟩ := hR
  obtain ⟨a₀, ha₀⟩ := hrel r₀ hr₀
  have hαpos : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨a₀⟩)
  have hpoint : ∀ r ∈ R,
      (1 : ℝ) ≤ ∑ a : α, if rel r a then 1 else 0 := by
    intro r hr
    obtain ⟨a, ha⟩ := hrel r hr
    calc
      (1 : ℝ) = if rel r a then 1 else 0 := by simp [ha]
      _ ≤ ∑ a : α, if rel r a then 1 else 0 := by
        exact Finset.single_le_sum
          (f := fun a : α => if rel r a then (1 : ℝ) else 0)
          (fun a _ => by positivity) (Finset.mem_univ a)
  have hsum :
      (R.card : ℝ) ≤ ∑ a : α, ((R.filter (fun r => rel r a)).card : ℝ) := by
    calc
      (R.card : ℝ) = ∑ r ∈ R, (1 : ℝ) := by simp
      _ ≤ ∑ r ∈ R, ∑ a : α, if rel r a then 1 else 0 := by
        exact Finset.sum_le_sum (fun r hr => hpoint r hr)
      _ = ∑ a : α, ∑ r ∈ R, if rel r a then 1 else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ a : α, ((R.filter (fun r => rel r a)).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_boole]
  have hexists :
      ∃ a, (R.card : ℝ) / Fintype.card α ≤
        (R.filter (fun r => rel r a)).card := by
    by_contra hnone
    push Not at hnone
    have hlt :
        ∀ a : α, ((R.filter (fun r => rel r a)).card : ℝ) <
          (R.card : ℝ) / Fintype.card α := by
      intro a
      exact hnone a
    have hsumlt :
        ∑ a : α, ((R.filter (fun r => rel r a)).card : ℝ) <
          ∑ _a : α, (R.card : ℝ) / Fintype.card α := by
      apply Finset.sum_lt_sum
      · intro a ha
        exact le_of_lt (hlt a)
      · have huniv : (Finset.univ : Finset α).Nonempty :=
          ⟨a₀, Finset.mem_univ _⟩
        obtain ⟨a, ha⟩ := huniv
        exact ⟨a, ha, hlt a⟩
    have hcancel :
        (∑ _a : α, (R.card : ℝ) / Fintype.card α) = R.card := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      field_simp [hαpos.ne']
    linarith
  obtain ⟨a, ha⟩ := hexists
  refine ⟨a, ?_⟩
  calc
    (1 : ℝ) / Fintype.card α =
        ((R.card : ℝ) / Fintype.card α) / R.card := by
      field_simp [hRpos.ne']
    _ ≤ (R.filter (fun r => rel r a)).card / R.card :=
      (div_le_div_iff_of_pos_right hRpos).2 ha

/-- Some advice pattern and coin realization are shared by a fraction at least
`1 / (∑_{j ≤ K} C(m, j)) * (1 / b)^K` of the seeds, when each seed has a successful coin
realization for its own pattern.  The sampled target may depend on the seed. -/
theorem feigeKilian_source_common_advice_coin_mass_lower_bound
    {Ω : Type*} [DecidableEq Ω]
    {m K b : ℕ}
    (R : Finset Ω)
    (patternOf : Ω → AdvicePattern m K)
    (responseEvent : Ω → (A : AdvicePattern m K) →
      ((i : ↥A.1) → Fin b) → Prop)
    (hR : R.Nonempty) (hb : 0 < b)
    (hresponse : ∀ r ∈ R, ∃ g : (i : ↥(patternOf r).1) → Fin b,
      responseEvent r (patternOf r) g) :
    ∃ (A : AdvicePattern m K) (g : (i : ↥A.1) → Fin b),
      (1 : ℝ) /
          (∑ j ∈ Finset.range (K + 1), Nat.choose m j) *
          (1 / (b : ℝ)) ^ K ≤
        (feigeKilianSourceCommonGuessCarrier R patternOf responseEvent A g).card /
          R.card := by
  classical
  let P := AdvicePattern m K
  have hP : Nonempty P := ⟨⟨∅, by simp⟩⟩
  have hpattern :
      ∃ A : P, (1 : ℝ) / Fintype.card P ≤
        (R.filter (fun r => patternOf r = A)).card / R.card := by
    apply feigeKilian_finset_relation_pigeonhole_ratio
    · exact hR
    · intro r hr
      exact ⟨patternOf r, rfl⟩
  obtain ⟨A, hA⟩ := hpattern
  let RA : Finset Ω := R.filter (fun r => patternOf r = A)
  have hRA : RA.Nonempty := by
    have hRpos : (0 : ℝ) < R.card := by
      exact_mod_cast (Finset.card_pos.mpr hR)
    have hPpos : (0 : ℝ) < Fintype.card P := by
      exact_mod_cast (Fintype.card_pos_iff.mpr hP)
    have hRApos : (0 : ℝ) < RA.card := by
      have hA_abs : (R.card : ℝ) / Fintype.card P ≤ RA.card := by
        have h := mul_le_mul_of_nonneg_right hA (le_of_lt hRpos)
        calc
          (R.card : ℝ) / Fintype.card P =
              (1 / (Fintype.card P : ℝ)) * R.card := by ring
          _ ≤ (RA.card / R.card) * R.card := h
          _ = RA.card := by field_simp [hRpos.ne']
      have h' : (0 : ℝ) < (R.card : ℝ) / Fintype.card P := by positivity
      exact h'.trans_le hA_abs
    exact Finset.card_pos.mp (by exact_mod_cast hRApos)
  have hresponseA :
      ∀ r ∈ RA, ∃ g : (i : ↥A.1) → Fin b, responseEvent r A g := by
    intro r hr
    have hrR : r ∈ R := (Finset.mem_filter.mp hr).1
    have hpat : patternOf r = A := (Finset.mem_filter.mp hr).2
    obtain ⟨g, hg⟩ := hresponse r hrR
    cases hpat
    exact ⟨g, hg⟩
  have hcoin :
      ∃ g : (i : ↥A.1) → Fin b,
        (1 : ℝ) / Fintype.card ((i : ↥A.1) → Fin b) ≤
          (RA.filter (fun r => responseEvent r A g)).card / RA.card := by
    apply feigeKilian_finset_relation_pigeonhole_ratio
    · exact hRA
    · exact hresponseA
  obtain ⟨g, hg⟩ := hcoin
  have hRpos : (0 : ℝ) < R.card := by
    exact_mod_cast (Finset.card_pos.mpr hR)
  have hRApos : (0 : ℝ) < RA.card := by
    exact_mod_cast (Finset.card_pos.mpr hRA)
  have hcarrier_set :
      feigeKilianSourceCommonGuessCarrier R patternOf responseEvent A g =
        RA.filter (fun r => responseEvent r A g) := by
    ext r
    simp [feigeKilianSourceCommonGuessCarrier, RA, and_comm, and_left_comm]
  have hcarrier :
      (feigeKilianSourceCommonGuessCarrier R patternOf responseEvent A g).card =
        (RA.filter (fun r => responseEvent r A g)).card :=
    congrArg Finset.card hcarrier_set
  have hPpos : (0 : ℝ) < Fintype.card P := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hP)
  have hmain :
      (1 / (Fintype.card P : ℝ)) *
          (1 / Fintype.card ((i : ↥A.1) → Fin b) : ℝ) ≤
        (feigeKilianSourceCommonGuessCarrier R patternOf responseEvent A g).card /
          R.card := by
    have hleft :
        (1 / (Fintype.card P : ℝ)) *
            (1 / Fintype.card ((i : ↥A.1) → Fin b) : ℝ) ≤
          (RA.card / R.card) *
            (1 / Fintype.card ((i : ↥A.1) → Fin b) : ℝ) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    have hright :
        (RA.card / R.card) *
            (1 / Fintype.card ((i : ↥A.1) → Fin b) : ℝ) ≤
          (RA.card / R.card) *
            ((RA.filter (fun r => responseEvent r A g)).card / RA.card) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    calc
      (1 / (Fintype.card P : ℝ)) *
            (1 / Fintype.card ((i : ↥A.1) → Fin b) : ℝ) ≤
          (RA.card / R.card) *
            (1 / Fintype.card ((i : ↥A.1) → Fin b) : ℝ) := hleft
      _ ≤ (RA.card / R.card) *
            ((RA.filter (fun r => responseEvent r A g)).card / RA.card) := hright
      _ = (feigeKilianSourceCommonGuessCarrier R patternOf responseEvent A g).card /
            R.card := by
        rw [hcarrier]
        field_simp [hRApos.ne']
  have hbase_nonneg : 0 ≤ 1 / (b : ℝ) := by positivity
  have hbase_le_one : 1 / (b : ℝ) ≤ (1 : ℝ) := by
    have hb₁ : (1 : ℝ) ≤ b := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hb))
    simpa using (one_div_le_one_div_of_le (by norm_num) hb₁)
  have hpow :
      (1 / (b : ℝ)) ^ K ≤
        1 / Fintype.card ((i : ↥A.1) → Fin b) := by
    have hpow' :
        (1 / (b : ℝ)) ^ K ≤ (1 / (b : ℝ)) ^ A.1.card :=
      pow_le_pow_of_le_one hbase_nonneg hbase_le_one A.2
    calc
      (1 / (b : ℝ)) ^ K ≤ (1 / (b : ℝ)) ^ A.1.card := hpow'
      _ = 1 / ((b : ℝ) ^ A.1.card) := by rw [one_div_pow]
      _ = 1 / Fintype.card ((i : ↥A.1) → Fin b) := by
        rw [response_space_card A]
        norm_num
  have hpattern_mass :
      (1 : ℝ) /
          (∑ j ∈ Finset.range (K + 1), Nat.choose m j) ≤
        1 / Fintype.card P := by
    simpa [P] using feigeKilian_advice_guess_probability_lower_bound m K
  refine ⟨A, g, ?_⟩
  calc
    (1 : ℝ) /
          (∑ j ∈ Finset.range (K + 1), Nat.choose m j) *
          (1 / (b : ℝ)) ^ K ≤
        (1 / Fintype.card P) *
          (1 / Fintype.card ((i : ↥A.1) → Fin b) : ℝ) := by
      exact mul_le_mul hpattern_mass hpow (by positivity) (by positivity)
    _ ≤ (feigeKilianSourceCommonGuessCarrier R patternOf responseEvent A g).card /
          R.card := hmain

/-- The success mass at seed `r` of guessing its advice pattern uniformly and then a common
`Fin b` coin for each announced response. -/
def feigeKilianSourceSeedFixedCoinGuessMass
    {Ω X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {m K b : ℕ}
    (AOf : Ω → AdvicePattern m K)
    (choicesOf : ∀ r, (↥(AOf r).1) → Finset (X × Y))
    (samplerOf : ∀ r, (i : ↥(AOf r).1) → Fin b → ↥(choicesOf r i))
    (targetOf : ∀ r, (↥(AOf r).1) → Y) (r : Ω) : ℝ :=
  1 / (Fintype.card (AdvicePattern m K) : ℝ) *
    ((feigeKilianSourceResponseCoinMatches
        (AOf r) (choicesOf r) (samplerOf r) (targetOf r)).card /
      (Fintype.card ((i : ↥(AOf r).1) → Fin b) : ℝ))

/-- Dependent response guesses, choosing one edge from the role support at each announced stage. -/
def feigeKilianSourceResponseMatches
    {X Y : Type*} {m K : ℕ} [DecidableEq X] [DecidableEq Y]
    (A : AdvicePattern m K)
    (choices : (↥A.1) → Finset (X × Y))
    (target : (↥A.1) → Y) :
    Finset ((i : ↥A.1) → ↥(choices i)) :=
  Finset.univ.filter (fun g => ∀ i, (g i).1.2 = target i)

/-- The dependent response experiment has at least the paper's per-option mass `(1 / b)^K` when
every choice space has at most `b` elements and contains the target. -/
theorem feigeKilian_source_response_guess_mass_lower_bound
    {X Y : Type*} {m K b : ℕ} [DecidableEq X] [DecidableEq Y]
    (A : AdvicePattern m K)
    (choices : (↥A.1) → Finset (X × Y))
    (target : (↥A.1) → Y)
    (hcard : ∀ i, (choices i).card ≤ b)
    (hcover : ∀ i, ∃ p ∈ choices i, p.2 = target i)
    (hb : 0 < b) :
    (1 / (b : ℝ)) ^ K ≤
      (feigeKilianSourceResponseMatches A choices target).card /
        (Fintype.card ((i : ↥A.1) → ↥(choices i)) : ℝ) := by
  let g0 : (i : ↥A.1) → ↥(choices i) := fun i =>
    ⟨Classical.choose (hcover i), (Classical.choose_spec (hcover i)).1⟩
  have hg0 : g0 ∈ feigeKilianSourceResponseMatches A choices target := by
    simp only [feigeKilianSourceResponseMatches, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    exact (Classical.choose_spec (hcover i)).2
  have hmatch_pos : 0 < (feigeKilianSourceResponseMatches A choices target).card :=
    Finset.card_pos.mpr ⟨g0, hg0⟩
  have hspace_pos : 0 < Fintype.card ((i : ↥A.1) → ↥(choices i)) :=
    Fintype.card_pos_iff.mpr ⟨g0⟩
  have hspace_nat :
      Fintype.card ((i : ↥A.1) → ↥(choices i)) ≤ b ^ A.1.card := by
    rw [Fintype.card_pi]
    calc
      (∏ i : ↥A.1, Fintype.card (↥(choices i))) ≤
          ∏ _i : ↥A.1, b := by
        apply Finset.prod_le_prod
        intro i hi
        simpa [Fintype.card_coe] using hcard i
      _ = b ^ Fintype.card (↥A.1) := by simp
      _ = b ^ A.1.card := by rw [Fintype.card_coe]
  have hspace_bound :
      (Fintype.card ((i : ↥A.1) → ↥(choices i)) : ℝ) ≤
        (b : ℝ) ^ A.1.card := by
    exact_mod_cast hspace_nat
  have hspace_real_pos :
      (0 : ℝ) < Fintype.card ((i : ↥A.1) → ↥(choices i)) := by
    exact_mod_cast hspace_pos
  have hbase_nonneg : 0 ≤ 1 / (b : ℝ) := by positivity
  have hbase_le_one : 1 / (b : ℝ) ≤ (1 : ℝ) := by
    have hbreal : (1 : ℝ) ≤ b := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hb))
    simpa using (one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hbreal)
  have hpow :
      (1 / (b : ℝ)) ^ K ≤ (1 / (b : ℝ)) ^ A.1.card :=
    pow_le_pow_of_le_one hbase_nonneg hbase_le_one A.2
  have hrecip :
      (1 / (b : ℝ)) ^ A.1.card ≤
        1 / (Fintype.card ((i : ↥A.1) → ↥(choices i)) : ℝ) := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le hspace_real_pos hspace_bound
  have hratio :
      (1 : ℝ) / Fintype.card ((i : ↥A.1) → ↥(choices i)) ≤
        (feigeKilianSourceResponseMatches A choices target).card /
          Fintype.card ((i : ↥A.1) → ↥(choices i)) := by
    apply (div_le_div_iff_of_pos_right hspace_real_pos).2
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hmatch_pos))
  calc
    (1 / (b : ℝ)) ^ K ≤ (1 / (b : ℝ)) ^ A.1.card := hpow
    _ ≤ 1 / (Fintype.card ((i : ↥A.1) → ↥(choices i)) : ℝ) := hrecip
    _ ≤ (feigeKilianSourceResponseMatches A choices target).card /
          (Fintype.card ((i : ↥A.1) → ↥(choices i)) : ℝ) := hratio

/-- The conditional advice/response success mass at one finite verifier seed. -/
def feigeKilianSourceSeedGuessMass
    {Ω X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {m K : ℕ}
    (AOf : Ω → AdvicePattern m K)
    (choicesOf : ∀ r, (↥(AOf r).1) → Finset (X × Y))
    (targetOf : ∀ r, (↥(AOf r).1) → Y) (r : Ω) : ℝ :=
  1 / (Fintype.card (AdvicePattern m K) : ℝ) *
    ((feigeKilianSourceResponseMatches (AOf r) (choicesOf r) (targetOf r)).card /
      (Fintype.card ((i : ↥(AOf r).1) → ↥(choicesOf r i)) : ℝ))

/-- Averaging the seed-indexed conditional experiment preserves its fixed-seed lower bound. -/
theorem feigeKilian_source_seed_guess_mass_average_lower_bound
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    {m K d ell : ℕ}
    (R : Finset Ω)
    (AOf : Ω → AdvicePattern m K)
    (choicesOf : ∀ r, (↥(AOf r).1) → Finset (X × Y))
    (targetOf : ∀ r, (↥(AOf r).1) → Y)
    (hR : R.Nonempty)
    (hbound : ∀ r ∈ R,
      (1 : ℝ) / (∑ j ∈ Finset.range (K + 1), Nat.choose m j) *
          (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
        feigeKilianSourceSeedGuessMass AOf choicesOf targetOf r) :
    (1 : ℝ) / (∑ j ∈ Finset.range (K + 1), Nat.choose m j) *
        (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
      1 / (R.card : ℝ) *
        ∑ r ∈ R, feigeKilianSourceSeedGuessMass AOf choicesOf targetOf r := by
  have hRreal_pos : (0 : ℝ) < R.card := by
    exact_mod_cast (Finset.card_pos.mpr hR)
  let lower : ℝ :=
    (1 : ℝ) / (∑ j ∈ Finset.range (K + 1), Nat.choose m j) *
      (1 / ((d * ell : ℕ) : ℝ)) ^ K
  have hsum : (∑ r ∈ R, lower) ≤
      ∑ r ∈ R, feigeKilianSourceSeedGuessMass AOf choicesOf targetOf r := by
    apply Finset.sum_le_sum
    intro r hr
    exact hbound r hr
  change lower ≤ 1 / (R.card : ℝ) *
    ∑ r ∈ R, feigeKilianSourceSeedGuessMass AOf choicesOf targetOf r
  calc
    lower = 1 / (R.card : ℝ) * (∑ r ∈ R, lower) := by
      simp [hRreal_pos.ne']
    _ ≤ 1 / (R.card : ℝ) *
          ∑ r ∈ R, feigeKilianSourceSeedGuessMass AOf choicesOf targetOf r := by
      exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Seeds compatible with one guessed advice pattern and its response map.

The first conjunct is the paper's advice condition: the guessed option-2 positions are exactly the
positions where the seed chooses option 2.  The second conjunct records the response guesses only
at those positions.  This is the finite carrier from which the paper's `R_hat` is obtained after
the Lemma-11 edge condition is proved. -/
def seedGuessMatchCarrier
    {Ω X Y : Type*} [DecidableEq Ω] {m K : ℕ}
    (initial : Finset Ω) (A : AdvicePattern m K)
    (option : Ω → Fin m → Bool) (question : Ω → Fin m → X ⊕ Y)
    (target : (↥A.1) → Y) : Finset Ω :=
  initial.filter (fun r =>
    (∀ i : Fin m, i ∈ A.1 ↔ option r i = true) ∧
      (∀ i : ↥A.1, question r i.1 = Sum.inr (target i)))

/-- A seed whose actual options and responses match the guesses remains in the guessed carrier. -/
theorem seed_mem_seedGuessMatchCarrier
    {Ω X Y : Type*} [DecidableEq Ω] {m K : ℕ}
    (initial : Finset Ω) (A : AdvicePattern m K)
    (option : Ω → Fin m → Bool) (question : Ω → Fin m → X ⊕ Y)
    (target : (↥A.1) → Y) (r : Ω)
    (hr : r ∈ initial)
    (hoption : ∀ i : Fin m, i ∈ A.1 ↔ option r i = true)
    (hresponse : ∀ i : ↥A.1, question r i.1 = Sum.inr (target i)) :
    r ∈ seedGuessMatchCarrier initial A option question target := by
  simp only [seedGuessMatchCarrier, Finset.mem_filter]
  exact ⟨hr, hoption, hresponse⟩

/-- Union of the finite stage covers for an arbitrary number of stages. -/
def feigeKilianStageUnion
    {Y : Type*} [DecidableEq Y] {m : ℕ} (Ys : Fin m → Finset Y) : Finset Y :=
  (Finset.univ : Finset (Fin m)).biUnion Ys

/-- The paper's option-2 condition at stage `i` for seed `r`: the question is some `y ∈ Y` outside
the current top set `top r i` that is adjacent in `S` to an `X`-question of `Zx r`. -/
def feigeKilianSourceOptionTwo
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] {m : ℕ}
    (S : Finset (X × Y)) (Zx : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y) (top : Ω → Fin m → Finset Y)
    (r : Ω) (i : Fin m) : Prop :=
  ∃ y, question r i = Sum.inr y ∧ y ∉ top r i ∧
    ∃ x, Sum.inl x ∈ Zx r ∧ (x, y) ∈ S

/-- The deterministic option string prescribed by the paper's two-phase process.

The first phase has priority on an overlapping input, but the paper's phases are disjoint.  The
second phase is therefore used exactly on its own indices; the disjointness hypothesis in
`feigeKilian_source_stage_data` records this. -/
def feigeKilianSourceOption
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] {m : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (top₁ top₂ : Ω → Fin m → Finset Y) : Ω → Fin m → Bool :=
  fun r i =>
    if i ∈ phase₁ then
      decide (feigeKilianSourceOptionTwo S Z₁ question top₁ r i)
    else if i ∈ phase₂ then
      decide (feigeKilianSourceOptionTwo S Z₂ question top₂ r i)
    else
      false

/-- The finite `Y_i` cover dictated by a guessed option pattern.

At an announced option-2 stage the cover is the observed `Y` question; at option 1 it is the
phase's top set.  If a guessed option-2 position is not actually `Y`-valued, the cover falls back
to the top set; matching seeds rule out that case through the question equality in
`seedGuessMatchCarrier`. -/
def feigeKilianSourceStageCovers
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] {m : ℕ}
    (A : Finset (Fin m)) (question : Ω → Fin m → X ⊕ Y)
    (phase₁ _phase₂ : Finset (Fin m))
    (top₁ top₂ : Ω → Fin m → Finset Y) : Ω → Fin m → Finset Y :=
  fun r i =>
    let top := if i ∈ phase₁ then top₁ r i else top₂ r i
    match question r i with
    | Sum.inl _ => top
    | Sum.inr y => if i ∈ A then {y} else top

/-- The set of questions appearing in one ordered phase list. -/
def feigeKilianSourceQuestionSet
    {Ω Q : Type*} [DecidableEq Q] {m : ℕ}
    (question : Ω → Fin m → Q) (phase : Finset (Fin m)) : Ω → Finset Q :=
  fun r => phase.image (question r)

/-- An ordered phase list covers its image and the image is no larger than the list. -/
theorem feigeKilian_source_question_set_coverage_and_card
    {Ω Q : Type*} [DecidableEq Q] {m : ℕ}
    (question : Ω → Fin m → Q) (phase : Finset (Fin m)) (r : Ω) (ell : ℕ)
    (hphase : phase.card ≤ ell) :
    (∀ q, q ∈ feigeKilianSourceQuestionSet question phase r →
      ∃ i ∈ phase, question r i = q) ∧
      (feigeKilianSourceQuestionSet question phase r).card ≤ ell := by
  constructor
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, hi, hqi⟩
    exact ⟨i, hi, hqi⟩
  · exact (Finset.card_image_le.trans hphase)

/-- The current-carrier fiber of one `Y`-valued stage question. -/
def feigeKilianConditionalFiber
    {Ω Y : Type*} [DecidableEq Ω] [DecidableEq Y] {m : ℕ}
    (current : Finset Ω) (question : Ω → Fin m → Y) (i : Fin m) (y : Y) : Finset Ω :=
  current.filter (fun r => question r i = y)

/-- The finite support of a conditional stage question on the current carrier. -/
def feigeKilianConditionalSupport
    {Ω Y : Type*} [DecidableEq Ω] [DecidableEq Y] {m : ℕ}
    (current : Finset Ω) (question : Ω → Fin m → Y) (i : Fin m) : Finset Y :=
  current.image (question · i)

/-- The heavy top set: the values `y` of the stage-`i` question whose fiber in `current` has more
than `totalCard / k` seeds. -/
def feigeKilianHeavyTop
    {Ω Y : Type*} [DecidableEq Ω] [DecidableEq Y] {m : ℕ}
    (current : Finset Ω) (question : Ω → Fin m → Y) (i : Fin m)
    (k totalCard : ℕ) : Finset Y :=
  (feigeKilianConditionalSupport current question i).filter
    (fun y => totalCard < k * (feigeKilianConditionalFiber current question i y).card)

/-- The heavy conditional fibers occupy at most the top-set budget.

The proof is the paper's finite counting step: fibers over the image of the current carrier sum to
the carrier cardinality, while every heavy value contributes strictly more than `totalCard / k`.
The parameter `totalCard` is allowed to dominate the current carrier so the theorem can be applied
to the `Y`-valued part of an `X ⊕ Y` question carrier. -/
theorem feigeKilian_heavy_top_card_le
    {Ω Y : Type*} [DecidableEq Ω] [DecidableEq Y] {m : ℕ}
    (current : Finset Ω) (question : Ω → Fin m → Y) (i : Fin m)
    (k totalCard : ℕ) (hmass : current.card ≤ totalCard) (htotal_pos : 0 < totalCard)
    (hk : 0 < k) :
    (feigeKilianHeavyTop current question i k totalCard).card ≤ k := by
  have hmaps : Set.MapsTo (question · i) (↑current)
      (↑(feigeKilianConditionalSupport current question i)) := by
    intro r hr
    exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
  have hsum :
      current.card =
        ∑ y ∈ feigeKilianConditionalSupport current question i,
          (feigeKilianConditionalFiber current question i y).card := by
    calc
      current.card =
          ∑ y ∈ feigeKilianConditionalSupport current question i,
            (current.filter (fun r => question r i = y)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      _ =
          ∑ y ∈ feigeKilianConditionalSupport current question i,
            (feigeKilianConditionalFiber current question i y).card := by
        apply Finset.sum_congr rfl
        intro y hy
        congr 1
  apply (Finset.card_filter_le_iff _ _ k).2
  intro s hs hks
  by_contra hno
  have hheavy : ∀ y ∈ s, y ∈ feigeKilianHeavyTop current question i k totalCard := by
    intro y hy
    by_contra hny
    have hpred : ¬ totalCard <
        k * (feigeKilianConditionalFiber current question i y).card := by
      intro hp
      exact hny (Finset.mem_filter.mpr ⟨hs hy, hp⟩)
    exact hno ⟨y, hy, hpred⟩
  have hstrict : ∀ y ∈ s, totalCard <
      k * (feigeKilianConditionalFiber current question i y).card := by
    intro y hy
    exact (Finset.mem_filter.mp (hheavy y hy)).2
  have hsnonempty : s.Nonempty :=
    Finset.card_pos.mp (lt_trans hk hks)
  have hsumlt :
      ∑ y ∈ s, totalCard <
        ∑ y ∈ s, k * (feigeKilianConditionalFiber current question i y).card := by
    apply Finset.sum_lt_sum
    · intro y hy
      exact Nat.le_of_lt (hstrict y hy)
    · rcases hsnonempty with ⟨y, hy⟩
      exact ⟨y, hy, hstrict y hy⟩
  have hsumle :
      ∑ y ∈ s, k * (feigeKilianConditionalFiber current question i y).card ≤
        k * totalCard := by
    calc
      ∑ y ∈ s, k * (feigeKilianConditionalFiber current question i y).card ≤
          k * (∑ y ∈ s, (feigeKilianConditionalFiber current question i y).card) := by
            exact le_of_eq
              (Finset.mul_sum s
                (fun y => (feigeKilianConditionalFiber current question i y).card) k).symm
      _ ≤ k * (∑ y ∈ feigeKilianConditionalSupport current question i,
          (feigeKilianConditionalFiber current question i y).card) := by
        exact Nat.mul_le_mul_left k
          (Finset.sum_le_sum_of_subset_of_nonneg hs (by
            intro y hy hys
            exact Nat.zero_le _))
      _ ≤ k * totalCard := by
        apply Nat.mul_le_mul_left k
        rw [← hsum]
        exact hmass
  have hsumlt' : s.card * totalCard <
      k * (∑ y ∈ s, (feigeKilianConditionalFiber current question i y).card) := by
    calc
      s.card * totalCard = ∑ y ∈ s, totalCard := by simp
      _ < ∑ y ∈ s, k * (feigeKilianConditionalFiber current question i y).card := hsumlt
      _ = k * (∑ y ∈ s, (feigeKilianConditionalFiber current question i y).card) := by
        exact (Finset.mul_sum s
          (fun y => (feigeKilianConditionalFiber current question i y).card) k).symm
  have hsumle' : k * (∑ y ∈ s,
      (feigeKilianConditionalFiber current question i y).card) ≤ k * totalCard := by
    rw [Finset.mul_sum]
    exact hsumle
  have hbound : s.card * totalCard < k * totalCard :=
    hsumlt'.trans_le hsumle'
  have hreverse : k * totalCard < s.card * totalCard :=
    (Nat.mul_lt_mul_right htotal_pos).2 hks
  exact (Nat.lt_asymm hreverse hbound).elim

/-- A supported value outside the heavy top set has a fiber of at most `totalCard / k` seeds. -/
theorem feigeKilian_heavy_top_outside_fiber_le
    {Ω Y : Type*} [DecidableEq Ω] [DecidableEq Y] {m : ℕ}
    (current : Finset Ω) (question : Ω → Fin m → Y) (i : Fin m)
    (k totalCard : ℕ) (y : Y)
    (hySupport : y ∈ feigeKilianConditionalSupport current question i)
    (hyTop : y ∉ feigeKilianHeavyTop current question i k totalCard) :
    k * (feigeKilianConditionalFiber current question i y).card ≤ totalCard := by
  have hnot : ¬ totalCard <
      k * (feigeKilianConditionalFiber current question i y).card := by
    intro h
    exact hyTop (Finset.mem_filter.mpr ⟨hySupport, h⟩)
  exact Nat.le_of_not_gt hnot

/-- The seeds of `current` whose stage-`i` question is `Y`-valued. -/
def feigeKilianSourceYCarrier
    {Ω X Y : Type*} [DecidableEq Ω] {m : ℕ}
    (current : Finset Ω) (question : Ω → Fin m → X ⊕ Y) (i : Fin m) : Finset Ω :=
  current.filter (fun r => ∃ y, question r i = Sum.inr y)

/-- A total projection `X ⊕ Y → Y`, used only on `Y`-valued questions. -/
noncomputable def feigeKilianSourceYValue
    {X Y : Type*} [Nonempty Y] : X ⊕ Y → Y
  | Sum.inl _ => Classical.choice (inferInstance : Nonempty Y)
  | Sum.inr y => y

/-- The `Y`-valued question map obtained from an `X ⊕ Y` question map by
`feigeKilianSourceYValue`. -/
def feigeKilianSourceYQuestion
    {Ω X Y : Type*} [Nonempty Y] {m : ℕ}
    (question : Ω → Fin m → X ⊕ Y) : Ω → Fin m → Y :=
  fun r i => feigeKilianSourceYValue (question r i)

/-- On the `Y`-valued carrier, fibers of the projected question are exactly the `Sum.inr` fibers of
the original question. -/
theorem feigeKilian_source_y_fiber_eq
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq Y] [Nonempty Y] {m : ℕ}
    (current : Finset Ω) (question : Ω → Fin m → X ⊕ Y) (i : Fin m) (y : Y) :
    feigeKilianConditionalFiber
        (feigeKilianSourceYCarrier current question i)
        (feigeKilianSourceYQuestion question) i y =
      current.filter (fun r => question r i = Sum.inr y) := by
  ext r
  cases hq : question r i with
  | inl x =>
      constructor
      · intro hr
        have hr' := Finset.mem_filter.mp hr
        have hc := Finset.mem_filter.mp hr'.1
        have hbad := hc.2
        rcases hbad with ⟨y', hbad⟩
        rw [hq] at hbad
        cases hbad
      · intro hr
        have hr' := Finset.mem_filter.mp hr
        have hbad := hr'.2
        rw [hq] at hbad
        cases hbad
  | inr y' =>
      constructor
      · intro hr
        have hr' := Finset.mem_filter.mp hr
        have hc := Finset.mem_filter.mp hr'.1
        apply Finset.mem_filter.mpr
        refine ⟨hc.1, ?_⟩
        rw [hq]
        have hv := hr'.2
        change feigeKilianSourceYValue (question r i) = y at hv
        rw [hq] at hv
        simpa [feigeKilianSourceYValue] using hv
      · intro hr
        have hr' := Finset.mem_filter.mp hr
        have hy : y' = y := Sum.inr.inj (hq.symm.trans hr'.2)
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_filter.mpr ⟨hr'.1, ?_⟩, ?_⟩
        · rw [hq]
          exact ⟨y', rfl⟩
        · change feigeKilianSourceYValue (question r i) = y
          rw [hq]
          exact hy

/-- The paper's top set at stage `i`: the heavy values of the `Y`-valued question on `current`,
with threshold `current.card / k`. -/
def feigeKilianSourceConditionalTop
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq Y] [Nonempty Y] {m : ℕ}
    (current : Finset Ω) (question : Ω → Fin m → X ⊕ Y) (i : Fin m)
    (k : ℕ) : Finset Y :=
  feigeKilianHeavyTop
    (feigeKilianSourceYCarrier current question i)
    (feigeKilianSourceYQuestion question) i k current.card

/-- The conditional top set has at most `k` elements. -/
theorem feigeKilian_source_conditional_top_card_le
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq Y] [Nonempty Y] {m : ℕ}
    (current : Finset Ω) (question : Ω → Fin m → X ⊕ Y) (i : Fin m)
    (k : ℕ) (hcurrent : current.Nonempty) (hk : 0 < k) :
    (feigeKilianSourceConditionalTop current question i k).card ≤ k := by
  unfold feigeKilianSourceConditionalTop
  apply feigeKilian_heavy_top_card_le
  · exact Finset.card_filter_le _ _
  · exact Finset.card_pos.mpr hcurrent
  · exact hk

/-- An option-2 question outside the top set shrinks the current carrier by the factor `k`. -/
theorem feigeKilian_source_conditional_option_two_shrink
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq Y] [Nonempty Y] {m : ℕ}
    (current : Finset Ω) (question : Ω → Fin m → X ⊕ Y) (i : Fin m)
    (k : ℕ) (r : Ω) (y : Y)
    (hr : r ∈ current) (hquestion : question r i = Sum.inr y)
    (hyTop : y ∉ feigeKilianSourceConditionalTop current question i k) :
    k * (current.filter (fun r => question r i = Sum.inr y)).card ≤ current.card := by
  have hry : r ∈ feigeKilianSourceYCarrier current question i := by
    exact Finset.mem_filter.mpr ⟨hr, ⟨y, hquestion⟩⟩
  have hySupport : y ∈ feigeKilianConditionalSupport
      (feigeKilianSourceYCarrier current question i)
      (feigeKilianSourceYQuestion question) i := by
    apply Finset.mem_image.mpr
    refine ⟨r, hry, ?_⟩
    change feigeKilianSourceYValue (question r i) = y
    rw [hquestion]
    rfl
  have hfiber := feigeKilian_heavy_top_outside_fiber_le
    (feigeKilianSourceYCarrier current question i)
    (feigeKilianSourceYQuestion question) i k current.card y hySupport ?_
  · rw [feigeKilian_source_y_fiber_eq] at hfiber
    exact hfiber
  · exact hyTop

/-- The top-set map recomputed from one current carrier at every stage. -/
def feigeKilianSourceRunTop
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq Y] [Nonempty Y] {m : ℕ}
    (current : Finset Ω) (question : Ω → Fin m → X ⊕ Y) (k : ℕ) :
    Ω → Fin m → Finset Y :=
  fun _ i => feigeKilianSourceConditionalTop current question i k

/-- The option bit of seed `r` at stage `i`, computed from the top sets of the current carrier;
stages outside both phases get option 1. -/
def feigeKilianSourceRunOption
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y] {m : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (current : Finset Ω) (k : ℕ) (r : Ω) (i : Fin m) : Bool :=
  if i ∈ phase₁ then
    decide (feigeKilianSourceOptionTwo S Z₁ question
      (feigeKilianSourceRunTop current question k) r i)
  else if i ∈ phase₂ then
    decide (feigeKilianSourceOptionTwo S Z₂ question
      (feigeKilianSourceRunTop current question k) r i)
  else
    false

/-- The surviving carrier after one stage: on option 2 the seeds sharing the stage question of `r`,
on option 1 the whole current carrier. -/
def feigeKilianSourceRunNext
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y] {m : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (current : Finset Ω) (k : ℕ) (r : Ω) (i : Fin m) : Finset Ω :=
  let optionTwo := feigeKilianSourceRunOption S Z₁ Z₂ question phase₁ phase₂ current k r i
  if optionTwo = true then
    current.filter (fun r' => question r' i = question r i)
  else
    current

/-- The finite surviving-carrier run, recording each next carrier and source option bit. -/
def feigeKilianSourceRun
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y] {m : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (r : Ω) (current : Finset Ω) :
    List (Fin m) → Finset Ω × List (Finset Ω × Bool)
  | [] => (current, [])
  | i :: rest =>
      let optionTwo := feigeKilianSourceRunOption
        S Z₁ Z₂ question phase₁ phase₂ current k r i
      let next := feigeKilianSourceRunNext
        S Z₁ Z₂ question phase₁ phase₂ current k r i
      let tail := feigeKilianSourceRun
        S Z₁ Z₂ question phase₁ phase₂ k r next rest
      (tail.1, (next, optionTwo) :: tail.2)

/-- The next carrier driven by a fixed advice pattern and response target: at an announced stage,
the seeds whose question is `Sum.inr (target i)`. -/
def feigeKilianSourcePublicRunNext
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    {m K : ℕ} (A : AdvicePattern m K)
    (question : Ω → Fin m → X ⊕ Y) (target : Fin m → Y)
    (current : Finset Ω) (i : Fin m) : Finset Ω :=
  if i ∈ A.1 then
    current.filter (fun r => question r i = Sum.inr (target i))
  else
    current

/-- The public guessed run has no seed argument: its option pattern and response target are
fixed. -/
def feigeKilianSourcePublicRun
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    {m K : ℕ} (A : AdvicePattern m K)
    (question : Ω → Fin m → X ⊕ Y) (target : Fin m → Y)
    (current : Finset Ω) :
    List (Fin m) → Finset Ω × List (Finset Ω × Bool)
  | [] => (current, [])
  | i :: rest =>
      let next := feigeKilianSourcePublicRunNext A question target current i
      let tail := feigeKilianSourcePublicRun A question target next rest
      (tail.1, (next, decide (i ∈ A.1)) :: tail.2)

/-- The public `Y_i` cover at one ordered stage. -/
def feigeKilianSourcePublicStageCover
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [Nonempty Y] {m K : ℕ} (A : AdvicePattern m K)
    (question : Ω → Fin m → X ⊕ Y) (target : Fin m → Y)
    (k : ℕ) (current : Finset Ω) (i : Fin m) : Finset Y :=
  if i ∈ A.1 then
    {target i}
  else
    feigeKilianSourceConditionalTop current question i k

/-- Every public stage cover respects the heavy-top budget. -/
theorem feigeKilian_source_public_stage_cover_card_le
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [Nonempty Y] {m K : ℕ} (A : AdvicePattern m K)
    (question : Ω → Fin m → X ⊕ Y) (target : Fin m → Y)
    (k : ℕ) (current : Finset Ω) (i : Fin m) (hk : 0 < k) :
    (feigeKilianSourcePublicStageCover A question target k current i).card ≤ k := by
  by_cases hi : i ∈ A.1
  · simpa [feigeKilianSourcePublicStageCover, hi] using (Nat.succ_le_iff.mpr hk)
  · by_cases hcurrent : current.Nonempty
    · simpa [feigeKilianSourcePublicStageCover, hi] using
        (feigeKilian_source_conditional_top_card_le current question i k hcurrent hk)
    · have hcurrent_empty : current = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hcurrent
      simp [feigeKilianSourcePublicStageCover, hi, hcurrent_empty,
        feigeKilianSourceConditionalTop, feigeKilianHeavyTop,
        feigeKilianSourceYCarrier,
        feigeKilianConditionalFiber]

/-- The public stage-cover map, updated along the public guessed run. -/
def feigeKilianSourcePublicStageCovers
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [Nonempty Y] {m K : ℕ} (A : AdvicePattern m K)
    (question : Ω → Fin m → X ⊕ Y) (target : Fin m → Y)
    (k : ℕ) (current : Finset Ω) : List (Fin m) → Fin m → Finset Y
  | [] => fun _ => ∅
  | i :: rest =>
      let next := feigeKilianSourcePublicRunNext A question target current i
      Function.update
        (feigeKilianSourcePublicStageCovers A question target k next rest) i
        (feigeKilianSourcePublicStageCover A question target k current i)

/-- The union of the stage covers along an ordered list of stages, updating the carrier by the
public guessed run: the paper's complete `Y` cover. -/
def feigeKilianSourcePublicStageCoverUnion
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [Nonempty Y] {m K : ℕ}
    (A : AdvicePattern m K) (question : Ω → Fin m → X ⊕ Y)
    (target : Fin m → Y) (k : ℕ) (current : Finset Ω) :
    List (Fin m) → Finset Y
  | [] => ∅
  | i :: rest =>
      feigeKilianSourcePublicStageCover A question target k current i ∪
        feigeKilianSourcePublicStageCoverUnion A question target k
          (feigeKilianSourcePublicRunNext A question target current i) rest

theorem feigeKilian_source_public_stage_covers_eq_empty_of_not_mem
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [Nonempty Y] {m K : ℕ}
    (A : AdvicePattern m K) (question : Ω → Fin m → X ⊕ Y)
    (target : Fin m → Y) (k : ℕ) (current : Finset Ω)
    (indices : List (Fin m)) (i : Fin m) (hi : i ∉ indices) :
    feigeKilianSourcePublicStageCovers A question target k current indices i = ∅ := by
  induction indices generalizing current with
  | nil =>
      simp [feigeKilianSourcePublicStageCovers]
  | cons j rest ih =>
      by_cases hji : i = j
      · exact False.elim (hi (List.mem_cons.mpr (Or.inl hji)))
      · have hrest : i ∉ rest := by
          intro hmem
          exact hi (List.mem_cons.mpr (Or.inr hmem))
        let next := feigeKilianSourcePublicRunNext A question target current j
        change Function.update
            (feigeKilianSourcePublicStageCovers A question target k next rest) j
            (feigeKilianSourcePublicStageCover A question target k current j) i = ∅
        simp [hji, ih (current := next) hrest]

theorem feigeKilian_source_public_stage_cover_union_eq_stage_union
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [Nonempty Y] {m K : ℕ}
    (A : AdvicePattern m K) (question : Ω → Fin m → X ⊕ Y)
    (target : Fin m → Y) (k : ℕ) (current : Finset Ω)
    (indices : List (Fin m)) (hnodup : indices.Nodup) :
    feigeKilianSourcePublicStageCoverUnion A question target k current indices =
      feigeKilianStageUnion
        (fun i => feigeKilianSourcePublicStageCovers A question target k current indices i) := by
  induction indices generalizing current with
  | nil =>
      ext y
      simp [feigeKilianSourcePublicStageCoverUnion, feigeKilianStageUnion,
        feigeKilianSourcePublicStageCovers]
  | cons i rest ih =>
      have hne : i ∉ rest := by
        intro hi
        exact (List.nodup_cons.mp hnodup).1 hi
      have hhead :
          feigeKilianSourcePublicStageCovers A question target k current (i :: rest) i =
            feigeKilianSourcePublicStageCover A question target k current i := by
        simp [feigeKilianSourcePublicStageCovers]
      have hdecomp :
          feigeKilianStageUnion
              (fun j => feigeKilianSourcePublicStageCovers A question target k
                current (i :: rest) j) =
            feigeKilianSourcePublicStageCover A question target k current i ∪
              feigeKilianStageUnion
                (fun j => feigeKilianSourcePublicStageCovers A question target k
                  (feigeKilianSourcePublicRunNext A question target current i) rest j) := by
        ext y
        constructor
        · intro hy
          rcases Finset.mem_biUnion.mp hy with ⟨j, hj, hyj⟩
          by_cases hji : j = i
          · subst j
            exact Finset.mem_union.mpr (Or.inl (by simpa [hhead] using hyj))
          · have hjrest : j ∈ rest := by
              by_contra hjnot
              have hempty :=
                feigeKilian_source_public_stage_covers_eq_empty_of_not_mem
                  A question target k
                    (feigeKilianSourcePublicRunNext A question target current i)
                    rest j hjnot
              have htail :
                  feigeKilianSourcePublicStageCovers A question target k current (i :: rest) j =
                    feigeKilianSourcePublicStageCovers A question target k
                      (feigeKilianSourcePublicRunNext A question target current i) rest j := by
                simp [feigeKilianSourcePublicStageCovers, hji]
              rw [htail, hempty] at hyj
              simp at hyj
            have htail :
                feigeKilianSourcePublicStageCovers A question target k current (i :: rest) j =
                  feigeKilianSourcePublicStageCovers A question target k
                    (feigeKilianSourcePublicRunNext A question target current i) rest j := by
              simp [feigeKilianSourcePublicStageCovers, hji]
            rw [htail] at hyj
            apply Finset.mem_union.mpr
            exact Or.inr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hyj⟩)
        · intro hy
          rcases Finset.mem_union.mp hy with hyhead | hyrest
          · apply Finset.mem_biUnion.mpr
            exact ⟨i, Finset.mem_univ i, by
              rw [hhead]
              exact hyhead⟩
          · rcases Finset.mem_biUnion.mp hyrest with ⟨j, hj, hyj⟩
            have hjrest : j ∈ rest := by
              by_contra hjnot
              have hempty :=
                feigeKilian_source_public_stage_covers_eq_empty_of_not_mem
                  A question target k
                    (feigeKilianSourcePublicRunNext A question target current i)
                    rest j hjnot
              rw [hempty] at hyj
              simp at hyj
            have hjne : j ≠ i := by
              intro hji
              exact hne (hji ▸ hjrest)
            have htail :
                feigeKilianSourcePublicStageCovers A question target k current (i :: rest) j =
                  feigeKilianSourcePublicStageCovers A question target k
                    (feigeKilianSourcePublicRunNext A question target current i) rest j := by
              simp [feigeKilianSourcePublicStageCovers, hjne]
            apply Finset.mem_biUnion.mpr
            exact ⟨j, Finset.mem_univ j, by
              rw [htail]
              exact hyj⟩
      change
        feigeKilianSourcePublicStageCover A question target k current i ∪
            feigeKilianSourcePublicStageCoverUnion A question target k
              (feigeKilianSourcePublicRunNext A question target current i) rest =
          feigeKilianStageUnion
            (fun j => feigeKilianSourcePublicStageCovers A question target k current (i :: rest) j)
      rw [hdecomp, ih (current := feigeKilianSourcePublicRunNext A question target current i)
        (List.nodup_cons.mp hnodup).2]

/-- Every value of the public stage-cover map respects the per-stage budget. -/
theorem feigeKilian_source_public_stage_covers_card_le
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [Nonempty Y] {m K : ℕ} (A : AdvicePattern m K)
    (question : Ω → Fin m → X ⊕ Y) (target : Fin m → Y)
    (k : ℕ) (current : Finset Ω) (indices : List (Fin m)) (hk : 0 < k) :
    ∀ i, (feigeKilianSourcePublicStageCovers A question target k current indices i).card ≤ k := by
  induction indices generalizing current with
  | nil =>
      intro i
      simp [feigeKilianSourcePublicStageCovers]
  | cons j rest ih =>
      let next := feigeKilianSourcePublicRunNext A question target current j
      intro i
      by_cases hji : i = j
      · subst i
        simpa [feigeKilianSourcePublicStageCovers] using
          (feigeKilian_source_public_stage_cover_card_le A question target k current j hk)
      · have htail := ih (current := next) i
        simpa [feigeKilianSourcePublicStageCovers, hji] using htail

/-- The recursive source run is a shrinking chain and keeps its distinguished seed. -/
theorem feigeKilian_source_run_shrink_chain_and_seed
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y] {m : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (r : Ω) (current : Finset Ω)
    (indices : List (Fin m)) (hr : r ∈ current) :
    ShrinkChain (k : ℝ) current
      (feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r current indices).2
      (feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r current indices).1 ∧
      r ∈ (feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r current indices).1 := by
  induction indices generalizing current with
  | nil =>
      change current = current ∧ r ∈ current
      exact ⟨rfl, hr⟩
  | cons i rest ih =>
      let optionTwo := feigeKilianSourceRunOption
        S Z₁ Z₂ question phase₁ phase₂ current k r i
      let next := feigeKilianSourceRunNext
        S Z₁ Z₂ question phase₁ phase₂ current k r i
      let tail := feigeKilianSourceRun
        S Z₁ Z₂ question phase₁ phase₂ k r next rest
      have hnext_subset : next ⊆ current := by
        dsimp [next, feigeKilianSourceRunNext, optionTwo]
        split
        · exact Finset.filter_subset _ _
        · exact Finset.Subset.rfl
      have hnext_seed : r ∈ next := by
        dsimp [next, feigeKilianSourceRunNext, optionTwo]
        split
        · exact Finset.mem_filter.mpr ⟨hr, rfl⟩
        · exact hr
      have htail := ih (current := next) hnext_seed
      have hshrink :
          optionTwo = true →
            (k : ℝ) * (next.card : ℝ) ≤ (current.card : ℝ) := by
        intro hopt
        by_cases hi1 : i ∈ phase₁
        · have hcond : feigeKilianSourceOptionTwo S Z₁ question
              (feigeKilianSourceRunTop current question k) r i := by
            simpa [optionTwo, feigeKilianSourceRunOption, hi1] using hopt
          rcases hcond with ⟨y, hquestion, hyTop, _hx⟩
          have hyTop' : y ∉ feigeKilianSourceConditionalTop current question i k := by
            simpa [feigeKilianSourceRunTop] using hyTop
          have hnat := feigeKilian_source_conditional_option_two_shrink
            current question i k r y hr hquestion hyTop'
          have hnext_eq :
              next = current.filter (fun r' => question r' i = Sum.inr y) := by
            simp [next, feigeKilianSourceRunNext, optionTwo, hopt, hquestion]
          have hnat' : k * next.card ≤ current.card := by
            rw [hnext_eq]
            convert hnat using 1
            apply congrArg (fun n : ℕ => k * n)
            apply congrArg Finset.card
            ext u
            simp
          exact_mod_cast hnat'
        · by_cases hi2 : i ∈ phase₂
          · have hcond : feigeKilianSourceOptionTwo S Z₂ question
                (feigeKilianSourceRunTop current question k) r i := by
              simpa [optionTwo, feigeKilianSourceRunOption, hi1, hi2] using hopt
            rcases hcond with ⟨y, hquestion, hyTop, _hx⟩
            have hyTop' : y ∉ feigeKilianSourceConditionalTop current question i k := by
              simpa [feigeKilianSourceRunTop] using hyTop
            have hnat := feigeKilian_source_conditional_option_two_shrink
              current question i k r y hr hquestion hyTop'
            have hnext_eq :
                next = current.filter (fun r' => question r' i = Sum.inr y) := by
              simp [next, feigeKilianSourceRunNext, optionTwo, hopt, hquestion]
            have hnat' : k * next.card ≤ current.card := by
              rw [hnext_eq]
              convert hnat using 1
              apply congrArg (fun n : ℕ => k * n)
              apply congrArg Finset.card
              ext u
              simp
            exact_mod_cast hnat'
          · exfalso
            simp [optionTwo, feigeKilianSourceRunOption, hi1, hi2] at hopt
      have hchain :
          ShrinkChain (k : ℝ) current
            (feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest)).2
            (feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest)).1 := by
        change next ⊆ current ∧
          (optionTwo = true → (k : ℝ) * (next.card : ℝ) ≤ (current.card : ℝ)) ∧
          ShrinkChain (k : ℝ) next tail.2 tail.1
        exact ⟨hnext_subset, hshrink, htail.1⟩
      have hseed :
          r ∈ (feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest)).1 := by
        change r ∈ tail.1
        exact htail.2
      exact ⟨hchain, hseed⟩

/-- Lemma 12 applied to the option bits recorded by a run: the number of option-2 stages is at most
`c / (ε - φ)`.  The final carrier is nonempty because the distinguished seed survives every
stage. -/
theorem feigeKilian_source_run_option_count_le_of_lemma12
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m : ℕ}
    (S : Finset (X × Y))
    (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (r : Ω) (current : Finset Ω)
    (indices : List (Fin m))
    (K : ℕ) (n ellR c ε φ : ℝ)
    (hcurrent : current.Nonempty) (hr : r ∈ current)
    (hn : 1 < n) (hellR : 0 < ellR)
    (hfactor : (k : ℝ) = n ^ ε / (2 * ellR))
    (hcard : (current.card : ℝ) ≤ n ^ c)
    (hphi : φ = (1 + log2 ellR) / log2 n) (hφ : φ < ε)
    (hK : Nat.floor (c / (ε - φ)) ≤ K) :
    (feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r current indices).2.countP
      (fun step => step.2) ≤ K := by
  have hrun := feigeKilian_source_run_shrink_chain_and_seed
    S Z₁ Z₂ question phase₁ phase₂ k r current indices hr
  have hfinal :
      (feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r current indices).1.Nonempty := by
    exact ⟨r, hrun.2⟩
  have hfloor := feigeKilian_lemma12_option_two_count_le_natFloor
    (k : ℝ) n ellR c ε φ current
    (feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r current indices).1
    (feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r current indices).2
    hrun.1 hfinal hcurrent hn hellR hfactor hcard hphi hφ
  exact hfloor.trans hK

/-- The common top map accumulated along an ordered source run. -/
def feigeKilianSourceRunTopMap
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y] {m : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (r : Ω) (current : Finset Ω) :
    List (Fin m) → Fin m → Finset Y
  | [] => fun _ => ∅
  | i :: rest =>
      let next := feigeKilianSourceRunNext
        S Z₁ Z₂ question phase₁ phase₂ current k r i
      Function.update
        (feigeKilianSourceRunTopMap S Z₁ Z₂ question phase₁ phase₂ k r next rest) i
        (feigeKilianSourceRunTop current question k r i)

/-- The option map accumulated along an ordered source run. -/
def feigeKilianSourceRunOptionMap
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y] {m : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (r : Ω) (current : Finset Ω) :
    List (Fin m) → Fin m → Bool
  | [] => fun _ => false
  | i :: rest =>
      let next := feigeKilianSourceRunNext
        S Z₁ Z₂ question phase₁ phase₂ current k r i
      Function.update
        (feigeKilianSourceRunOptionMap S Z₁ Z₂ question phase₁ phase₂ k r next rest) i
        (feigeKilianSourceRunOption S Z₁ Z₂ question phase₁ phase₂ current k r i)

/-- A seed-matched actual run is the public guessed run at every ordered stage. -/
theorem feigeKilian_source_run_eq_public_run_of_matching
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (r : Ω) (current : Finset Ω)
    (indices : List (Fin m)) (A : AdvicePattern m K)
    (target : Fin m → Y) (hnodup : indices.Nodup)
    (hpattern : ∀ i, i ∈ indices →
      (i ∈ A.1 ↔
        feigeKilianSourceRunOptionMap
          S Z₁ Z₂ question phase₁ phase₂ k r current indices i = true))
    (hresponse : ∀ i : ↥A.1,
      question r i.1 = Sum.inr (target i.1)) :
    feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r current indices =
      feigeKilianSourcePublicRun A question target current indices := by
  induction indices generalizing current with
  | nil =>
      rfl
  | cons i rest ih =>
      let optionTwo := feigeKilianSourceRunOption
        S Z₁ Z₂ question phase₁ phase₂ current k r i
      let next := feigeKilianSourceRunNext
        S Z₁ Z₂ question phase₁ phase₂ current k r i
      let publicNext := feigeKilianSourcePublicRunNext
        A question target current i
      have hhead :
          feigeKilianSourceRunOptionMap
              S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) i =
            optionTwo := by
        simp [feigeKilianSourceRunOptionMap, optionTwo]
      have hoption : i ∈ A.1 ↔ optionTwo = true := by
        have h := hpattern i (List.mem_cons.mpr (Or.inl rfl))
        rw [hhead] at h
        exact h
      have hnext : next = publicNext := by
        by_cases hi : i ∈ A.1
        · have hopt : optionTwo = true := hoption.mp hi
          have htarget : question r i = Sum.inr (target i) :=
            hresponse ⟨i, hi⟩
          simp [next, publicNext, feigeKilianSourceRunNext,
            feigeKilianSourcePublicRunNext, optionTwo,
            hopt, hi, htarget]
        · have hopt : optionTwo ≠ true := by
            intro h
            exact hi (hoption.mpr h)
          simp [next, publicNext, feigeKilianSourceRunNext,
            feigeKilianSourcePublicRunNext, optionTwo,
            hopt, hi]
      have htailpattern : ∀ j, j ∈ rest →
          (j ∈ A.1 ↔
            feigeKilianSourceRunOptionMap
              S Z₁ Z₂ question phase₁ phase₂ k r next rest j = true) := by
        intro j hj
        have hne : j ≠ i := by
          intro hji
          exact (List.nodup_cons.mp hnodup).1 (hji ▸ hj)
        have hfull := hpattern j (List.mem_cons.mpr (Or.inr hj))
        change j ∈ A.1 ↔
          Function.update
              (feigeKilianSourceRunOptionMap
                S Z₁ Z₂ question phase₁ phase₂ k r next rest)
              i optionTwo j = true at hfull
        simpa [hne] using hfull
      have htail := ih (current := next) (List.nodup_cons.mp hnodup).2
        htailpattern
      have hoptdecide : optionTwo = decide (i ∈ A.1) := by
        by_cases hi : i ∈ A.1
        · have hopt : optionTwo = true := hoption.mp hi
          simp [hopt, hi]
        · have hopt : optionTwo ≠ true := by
            intro h
            exact hi (hoption.mpr h)
          simp [hopt, hi]
      change
        ((feigeKilianSourceRun
          S Z₁ Z₂ question phase₁ phase₂ k r next rest).1,
          (next, optionTwo) ::
            (feigeKilianSourceRun
              S Z₁ Z₂ question phase₁ phase₂ k r next rest).2) =
          ((feigeKilianSourcePublicRun A question target publicNext rest).1,
            (publicNext, decide (i ∈ A.1)) ::
              (feigeKilianSourcePublicRun A question target publicNext rest).2)
      rw [htail, hnext, hoptdecide]

/-- A matching seed sees the public stage cover at every ordered stage. -/
theorem feigeKilian_source_stage_covers_eq_public_of_matching
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (r : Ω) (current : Finset Ω)
    (indices : List (Fin m)) (A : AdvicePattern m K)
    (target : Fin m → Y) (hnodup : indices.Nodup)
    (hpattern : ∀ i, i ∈ indices →
      (i ∈ A.1 ↔
        feigeKilianSourceRunOptionMap
          S Z₁ Z₂ question phase₁ phase₂ k r current indices i = true))
    (hresponse : ∀ i : ↥A.1,
      question r i.1 = Sum.inr (target i.1)) :
    ∀ i ∈ indices,
      feigeKilianSourceStageCovers A.1 question phase₁ phase₂
          (fun _ q => feigeKilianSourceRunTopMap
            S Z₁ Z₂ question phase₁ phase₂ k r current indices q)
          (fun _ q => feigeKilianSourceRunTopMap
            S Z₁ Z₂ question phase₁ phase₂ k r current indices q) r i =
        feigeKilianSourcePublicStageCovers A question target k current indices i := by
  induction indices generalizing current with
  | nil =>
      intro i hi
      exact (List.not_mem_nil hi).elim
  | cons i rest ih =>
      let optionTwo := feigeKilianSourceRunOption
        S Z₁ Z₂ question phase₁ phase₂ current k r i
      let next := feigeKilianSourceRunNext
        S Z₁ Z₂ question phase₁ phase₂ current k r i
      let publicNext := feigeKilianSourcePublicRunNext
        A question target current i
      have hhead :
          feigeKilianSourceRunOptionMap
              S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) i =
            optionTwo := by
        simp [feigeKilianSourceRunOptionMap, optionTwo]
      have hoption : i ∈ A.1 ↔ optionTwo = true := by
        have h := hpattern i (List.mem_cons.mpr (Or.inl rfl))
        rw [hhead] at h
        exact h
      have hnext : next = publicNext := by
        by_cases hi : i ∈ A.1
        · have hopt : optionTwo = true := hoption.mp hi
          have htarget : question r i = Sum.inr (target i) :=
            hresponse ⟨i, hi⟩
          simp [next, publicNext, feigeKilianSourceRunNext,
            feigeKilianSourcePublicRunNext, optionTwo, hopt, hi, htarget]
        · have hopt : optionTwo ≠ true := by
            intro h
            exact hi (hoption.mpr h)
          simp [next, publicNext, feigeKilianSourceRunNext,
            feigeKilianSourcePublicRunNext, optionTwo, hopt, hi]
      have htailpattern : ∀ j, j ∈ rest →
          (j ∈ A.1 ↔
            feigeKilianSourceRunOptionMap
              S Z₁ Z₂ question phase₁ phase₂ k r next rest j = true) := by
        intro j hj
        have hne : j ≠ i := by
          intro hji
          exact (List.nodup_cons.mp hnodup).1 (hji ▸ hj)
        have hfull := hpattern j (List.mem_cons.mpr (Or.inr hj))
        change j ∈ A.1 ↔
          Function.update
              (feigeKilianSourceRunOptionMap
                S Z₁ Z₂ question phase₁ phase₂ k r next rest)
              i optionTwo j = true at hfull
        simpa [hne] using hfull
      have htail := ih (current := next) (List.nodup_cons.mp hnodup).2
        htailpattern
      intro j hj
      rcases List.mem_cons.mp hj with hji | hj
      · subst j
        by_cases hi : i ∈ A.1
        · have htarget : question r i = Sum.inr (target i) :=
            hresponse ⟨i, hi⟩
          simp [feigeKilianSourceStageCovers,
            feigeKilianSourcePublicStageCovers,
            feigeKilianSourcePublicStageCover,
            htarget, hi]
        · cases hq : question r i <;>
            simp [feigeKilianSourceStageCovers,
              feigeKilianSourcePublicStageCovers,
              feigeKilianSourcePublicStageCover,
              feigeKilianSourceRunTopMap, feigeKilianSourceRunTop, hi, hq]
      · have hne : j ≠ i := by
          intro hji
          exact (List.nodup_cons.mp hnodup).1 (hji ▸ hj)
        have htop :
            feigeKilianSourceRunTopMap
                S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) j =
              feigeKilianSourceRunTopMap
                S Z₁ Z₂ question phase₁ phase₂ k r next rest j := by
          change Function.update
              (feigeKilianSourceRunTopMap
                S Z₁ Z₂ question phase₁ phase₂ k r next rest) i
              (feigeKilianSourceRunTop current question k r i) j =
            feigeKilianSourceRunTopMap
              S Z₁ Z₂ question phase₁ phase₂ k r next rest j
          simp [hne]
        simpa [feigeKilianSourceStageCovers,
          feigeKilianSourcePublicStageCovers, hne, htop, hnext] using htail j hj

/-- With no repeated stage index, the run option map is the option string
`feigeKilianSourceOption` for the run's top sets. -/
theorem feigeKilian_source_run_option_map_eq_source_option
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y] {m : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (r : Ω) (current : Finset Ω)
    (indices : List (Fin m)) (hnodup : indices.Nodup) :
    ∀ j ∈ indices,
      feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂
        (fun _ q => feigeKilianSourceRunTopMap
          S Z₁ Z₂ question phase₁ phase₂ k r current indices q)
        (fun _ q => feigeKilianSourceRunTopMap
          S Z₁ Z₂ question phase₁ phase₂ k r current indices q) r j =
      feigeKilianSourceRunOptionMap
        S Z₁ Z₂ question phase₁ phase₂ k r current indices j := by
  classical
  induction indices generalizing current with
  | nil =>
      simp
  | cons i rest ih =>
      let next := feigeKilianSourceRunNext
        S Z₁ Z₂ question phase₁ phase₂ current k r i
      intro j hj
      rcases List.mem_cons.mp hj with hji | hj
      · subst j
        have htop :
            feigeKilianSourceRunTopMap
                S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) i =
              feigeKilianSourceRunTop current question k r i := by
          change Function.update
              (feigeKilianSourceRunTopMap
                S Z₁ Z₂ question phase₁ phase₂ k r next rest) i
              (feigeKilianSourceRunTop current question k r i) i =
            feigeKilianSourceRunTop current question k r i
          simp
        have hopt :
            feigeKilianSourceRunOptionMap
                S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) i =
              feigeKilianSourceRunOption
                S Z₁ Z₂ question phase₁ phase₂ current k r i := by
          change Function.update
              (feigeKilianSourceRunOptionMap
                S Z₁ Z₂ question phase₁ phase₂ k r next rest) i
              (feigeKilianSourceRunOption
                S Z₁ Z₂ question phase₁ phase₂ current k r i) i =
            feigeKilianSourceRunOption
              S Z₁ Z₂ question phase₁ phase₂ current k r i
          simp
        have hprop₁ :
            feigeKilianSourceOptionTwo S Z₁ question
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) q) r i =
              feigeKilianSourceOptionTwo S Z₁ question
                (feigeKilianSourceRunTop current question k) r i := by
          simp [feigeKilianSourceOptionTwo, htop]
        have hprop₂ :
            feigeKilianSourceOptionTwo S Z₂ question
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) q) r i =
              feigeKilianSourceOptionTwo S Z₂ question
                (feigeKilianSourceRunTop current question k) r i := by
          simp [feigeKilianSourceOptionTwo, htop]
        have hdecide₁ :
            decide (feigeKilianSourceOptionTwo S Z₁ question
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) q) r i) =
              decide (feigeKilianSourceOptionTwo S Z₁ question
                (feigeKilianSourceRunTop current question k) r i) := by
          by_cases hp : feigeKilianSourceOptionTwo S Z₁ question
              (fun _ q => feigeKilianSourceRunTopMap
                S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) q) r i
          · have hq := hprop₁ ▸ hp
            simp [hp, hq]
          · have hq : ¬ feigeKilianSourceOptionTwo S Z₁ question
                (feigeKilianSourceRunTop current question k) r i := by
              intro hq
              apply hp
              exact hprop₁.symm ▸ hq
            simp [hp, hq]
        have hdecide₂ :
            decide (feigeKilianSourceOptionTwo S Z₂ question
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) q) r i) =
              decide (feigeKilianSourceOptionTwo S Z₂ question
                (feigeKilianSourceRunTop current question k) r i) := by
          by_cases hp : feigeKilianSourceOptionTwo S Z₂ question
              (fun _ q => feigeKilianSourceRunTopMap
                S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) q) r i
          · have hq := hprop₂ ▸ hp
            simp [hp, hq]
          · have hq : ¬ feigeKilianSourceOptionTwo S Z₂ question
                (feigeKilianSourceRunTop current question k) r i := by
              intro hq
              apply hp
              exact hprop₂.symm ▸ hq
            simp [hp, hq]
        have hsource :
            feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) q)
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) q) r i =
              feigeKilianSourceRunOption
                S Z₁ Z₂ question phase₁ phase₂ current k r i := by
          simp [feigeKilianSourceOption, feigeKilianSourceRunOption,
            hdecide₁, hdecide₂]
        exact hsource.trans hopt.symm
      · have hnot : i ∉ rest := (List.nodup_cons.mp hnodup).1
        have hne : j ≠ i := by
          intro hji
          apply hnot
          simpa [hji] using hj
        have htop :
            feigeKilianSourceRunTopMap
                S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) j =
              feigeKilianSourceRunTopMap
                S Z₁ Z₂ question phase₁ phase₂ k r next rest j := by
          change Function.update
              (feigeKilianSourceRunTopMap
                S Z₁ Z₂ question phase₁ phase₂ k r next rest) i
              (feigeKilianSourceRunTop current question k r i) j =
            feigeKilianSourceRunTopMap
              S Z₁ Z₂ question phase₁ phase₂ k r next rest j
          simp [hne]
        have hopt :
            feigeKilianSourceRunOptionMap
                S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) j =
              feigeKilianSourceRunOptionMap
                S Z₁ Z₂ question phase₁ phase₂ k r next rest j := by
          change Function.update
              (feigeKilianSourceRunOptionMap
                S Z₁ Z₂ question phase₁ phase₂ k r next rest) i
              (feigeKilianSourceRunOption
                S Z₁ Z₂ question phase₁ phase₂ current k r i) j =
            feigeKilianSourceRunOptionMap
              S Z₁ Z₂ question phase₁ phase₂ k r next rest j
          simp [hne]
        have hprop₁ :
            feigeKilianSourceOptionTwo S Z₁ question
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) q) r j =
              feigeKilianSourceOptionTwo S Z₁ question
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r next rest q) r j := by
          simp [feigeKilianSourceOptionTwo, htop]
        have hprop₂ :
            feigeKilianSourceOptionTwo S Z₂ question
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) q) r j =
              feigeKilianSourceOptionTwo S Z₂ question
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r next rest q) r j := by
          simp [feigeKilianSourceOptionTwo, htop]
        have hdecide₁ :
            decide (feigeKilianSourceOptionTwo S Z₁ question
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) q) r j) =
              decide (feigeKilianSourceOptionTwo S Z₁ question
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r next rest q) r j) := by
          by_cases hp : feigeKilianSourceOptionTwo S Z₁ question
              (fun _ q => feigeKilianSourceRunTopMap
                S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) q) r j
          · have hq := hprop₁ ▸ hp
            simp [hp, hq]
          · have hq : ¬ feigeKilianSourceOptionTwo S Z₁ question
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r next rest q) r j := by
              intro hq
              apply hp
              exact hprop₁.symm ▸ hq
            simp [hp, hq]
        have hdecide₂ :
            decide (feigeKilianSourceOptionTwo S Z₂ question
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) q) r j) =
              decide (feigeKilianSourceOptionTwo S Z₂ question
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r next rest q) r j) := by
          by_cases hp : feigeKilianSourceOptionTwo S Z₂ question
              (fun _ q => feigeKilianSourceRunTopMap
                S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) q) r j
          · have hq := hprop₂ ▸ hp
            simp [hp, hq]
          · have hq : ¬ feigeKilianSourceOptionTwo S Z₂ question
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r next rest q) r j := by
              intro hq
              apply hp
              exact hprop₂.symm ▸ hq
            simp [hp, hq]
        have hsource :
            feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) q)
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) q) r j =
              feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r next rest q)
                (fun _ q => feigeKilianSourceRunTopMap
                  S Z₁ Z₂ question phase₁ phase₂ k r next rest q) r j := by
          simp [feigeKilianSourceOption, hdecide₁, hdecide₂]
        have htail := ih (current := next) (List.nodup_cons.mp hnodup).2 j hj
        exact hsource.trans (htail.trans hopt.symm)

/-- The run option map is false at every stage absent from its ordered list. -/
theorem feigeKilian_source_run_option_map_eq_false_of_not_mem
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y] {m : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (r : Ω) (current : Finset Ω)
    (indices : List (Fin m)) (i : Fin m) (hi : i ∉ indices) :
    feigeKilianSourceRunOptionMap
      S Z₁ Z₂ question phase₁ phase₂ k r current indices i = false := by
  induction indices generalizing current with
  | nil =>
      rfl
  | cons j rest ih =>
      let next := feigeKilianSourceRunNext
        S Z₁ Z₂ question phase₁ phase₂ current k r j
      have hne : i ≠ j := by
        intro hji
        apply hi
        exact List.mem_cons.mpr (Or.inl hji)
      have hrest : i ∉ rest := by
        intro hir
        apply hi
        exact List.mem_cons.mpr (Or.inr hir)
      change Function.update
          (feigeKilianSourceRunOptionMap
            S Z₁ Z₂ question phase₁ phase₂ k r next rest) j
          (feigeKilianSourceRunOption
            S Z₁ Z₂ question phase₁ phase₂ current k r j) i = false
      simp [hne, ih (current := next) hrest]

/-- The actual option-2 positions recorded by an ordered source run. -/
def feigeKilianSourceRunOptionPattern
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y] {m : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (r : Ω) (current : Finset Ω)
    (indices : List (Fin m)) : Finset (Fin m) :=
  indices.toFinset.filter (fun i =>
    feigeKilianSourceRunOptionMap
      S Z₁ Z₂ question phase₁ phase₂ k r current indices i = true)

/-- The actual run pattern is exactly the recorded true-option count. -/
theorem feigeKilian_source_run_option_pattern_spec
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (r : Ω) (current : Finset Ω)
    (indices : List (Fin m)) (hnodup : indices.Nodup) :
    (∀ i : Fin m, i ∈ feigeKilianSourceRunOptionPattern
        S Z₁ Z₂ question phase₁ phase₂ k r current indices ↔
      feigeKilianSourceRunOptionMap
        S Z₁ Z₂ question phase₁ phase₂ k r current indices i = true) ∧
      (feigeKilianSourceRunOptionPattern
        S Z₁ Z₂ question phase₁ phase₂ k r current indices).card =
        (feigeKilianSourceRun
          S Z₁ Z₂ question phase₁ phase₂ k r current indices).2.countP
          (fun step => step.2) := by
  have hcard :
      (indices.toFinset.filter (fun i =>
        feigeKilianSourceRunOptionMap
          S Z₁ Z₂ question phase₁ phase₂ k r current indices i = true)).card =
        (feigeKilianSourceRun
          S Z₁ Z₂ question phase₁ phase₂ k r current indices).2.countP
          (fun step => step.2) := by
    induction indices generalizing current with
    | nil =>
        simp [feigeKilianSourceRunOptionMap, feigeKilianSourceRun]
    | cons i rest ih =>
        let optionTwo := feigeKilianSourceRunOption
          S Z₁ Z₂ question phase₁ phase₂ current k r i
        let next := feigeKilianSourceRunNext
          S Z₁ Z₂ question phase₁ phase₂ current k r i
        have hnot : i ∉ rest := (List.nodup_cons.mp hnodup).1
        have hhead :
            feigeKilianSourceRunOptionMap
                S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) i =
              optionTwo := by
          simp [feigeKilianSourceRunOptionMap, optionTwo]
        have htailmap : ∀ j ∈ rest,
            feigeKilianSourceRunOptionMap
                S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) j =
              feigeKilianSourceRunOptionMap
                S Z₁ Z₂ question phase₁ phase₂ k r next rest j := by
          intro j hj
          have hne : j ≠ i := by
            intro hji
            apply hnot
            simpa [hji] using hj
          change Function.update
              (feigeKilianSourceRunOptionMap
                S Z₁ Z₂ question phase₁ phase₂ k r next rest) i
              (feigeKilianSourceRunOption
                S Z₁ Z₂ question phase₁ phase₂ current k r i) j =
            feigeKilianSourceRunOptionMap
              S Z₁ Z₂ question phase₁ phase₂ k r next rest j
          simp [hne]
        have htail_set :
            (rest.toFinset.filter (fun j =>
              feigeKilianSourceRunOptionMap
                S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) j = true)) =
              (rest.toFinset.filter (fun j =>
                feigeKilianSourceRunOptionMap
                  S Z₁ Z₂ question phase₁ phase₂ k r next rest j = true)) := by
          ext j
          simp only [Finset.mem_filter]
          by_cases hj : j ∈ rest
          · rw [htailmap j hj]
          · simp [hj]
        have hrest := ih (current := next) (List.nodup_cons.mp hnodup).2
        simp only [feigeKilianSourceRun]
        change
          ((i :: rest).toFinset.filter (fun j =>
            feigeKilianSourceRunOptionMap
              S Z₁ Z₂ question phase₁ phase₂ k r current (i :: rest) j = true)).card =
            ((next, optionTwo) :: (feigeKilianSourceRun
              S Z₁ Z₂ question phase₁ phase₂ k r next rest).2).countP
                (fun step => step.2)
        by_cases hopt : optionTwo = true
        · simp [List.toFinset_cons, Finset.filter_insert,
            hhead, hopt, htail_set, hrest, hnot]
        · simp [List.toFinset_cons, Finset.filter_insert,
            hhead, hopt, htail_set, hrest]
  have hspec : ∀ i : Fin m, i ∈ feigeKilianSourceRunOptionPattern
      S Z₁ Z₂ question phase₁ phase₂ k r current indices ↔
      feigeKilianSourceRunOptionMap
        S Z₁ Z₂ question phase₁ phase₂ k r current indices i = true := by
    intro i
    by_cases hi : i ∈ indices
    · simp [feigeKilianSourceRunOptionPattern, hi]
    · have hfalse := feigeKilian_source_run_option_map_eq_false_of_not_mem
        S Z₁ Z₂ question phase₁ phase₂ k r current indices i hi
      simp [feigeKilianSourceRunOptionPattern, hi, hfalse]
  exact ⟨hspec, hcard⟩

/-- The run supplies an admissible advice pattern and a `Y`-valued target at every announced
stage. -/
theorem feigeKilian_source_run_advice_target_binding
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (r : Ω) (current : Finset Ω)
    (indices : List (Fin m)) (hnodup : indices.Nodup)
    (hcount :
      (feigeKilianSourceRun
        S Z₁ Z₂ question phase₁ phase₂ k r current indices).2.countP
        (fun step => step.2) ≤ K) :
    ∃ A : AdvicePattern m K, ∃ target : (↥A.1) → Y,
      (∀ i : Fin m, i ∈ A.1 ↔
        feigeKilianSourceRunOptionMap
          S Z₁ Z₂ question phase₁ phase₂ k r current indices i = true) ∧
      (∀ i : ↥A.1, question r i.1 = Sum.inr (target i)) := by
  have hpattern := feigeKilian_source_run_option_pattern_spec
    S Z₁ Z₂ question phase₁ phase₂ k r current indices hnodup
  let A : AdvicePattern m K := ⟨
    feigeKilianSourceRunOptionPattern
      S Z₁ Z₂ question phase₁ phase₂ k r current indices,
    by rw [hpattern.2]; exact hcount⟩
  have hsource_exists : ∀ i : ↥A.1, ∃ y, question r i.1 = Sum.inr y := by
    intro i
    have hiList : i.1 ∈ indices := by
      by_contra hnot
      have hfalse := feigeKilian_source_run_option_map_eq_false_of_not_mem
        S Z₁ Z₂ question phase₁ phase₂ k r current indices i.1 hnot
      have htrue := (hpattern.1 i.1).mp i.2
      rw [hfalse] at htrue
      cases htrue
    have hmap := feigeKilian_source_run_option_map_eq_source_option
      S Z₁ Z₂ question phase₁ phase₂ k r current indices hnodup i.1 hiList
    have hsource :
        feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂
            (fun _ q => feigeKilianSourceRunTopMap
              S Z₁ Z₂ question phase₁ phase₂ k r current indices q)
            (fun _ q => feigeKilianSourceRunTopMap
              S Z₁ Z₂ question phase₁ phase₂ k r current indices q) r i.1 = true := by
      rw [hmap]
      exact (hpattern.1 i.1).mp i.2
    by_cases hi₁ : i.1 ∈ phase₁
    · simp [feigeKilianSourceOption, hi₁] at hsource
      rcases hsource with ⟨y, hq, _hyTop, _hxy⟩
      exact ⟨y, hq⟩
    · by_cases hi₂ : i.1 ∈ phase₂
      · simp [feigeKilianSourceOption, hi₁, hi₂] at hsource
        rcases hsource with ⟨y, hq, _hyTop, _hxy⟩
        exact ⟨y, hq⟩
      · exfalso
        simp [feigeKilianSourceOption, hi₁, hi₂] at hsource
  let target : (↥A.1) → Y := fun i => Classical.choose (hsource_exists i)
  refine ⟨A, target, hpattern.1, ?_⟩
  intro i
  exact Classical.choose_spec (hsource_exists i)

/-- The recursive source run produces the matching seed event for its actual source option. -/
theorem feigeKilian_source_run_matching_seed_event
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y] {m K : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (r : Ω) (initial : Finset Ω)
    (indices : List (Fin m)) (A : AdvicePattern m K)
    (target : (↥A.1) → Y)
    (hinitial : r ∈ initial)
    (hnodup : indices.Nodup)
    (hphase : phase₁ ∪ phase₂ ⊆ indices.toFinset)
    (hpattern : ∀ i : Fin m, i ∈ A.1 ↔
      feigeKilianSourceRunOptionMap
        S Z₁ Z₂ question phase₁ phase₂ k r initial indices i = true)
    (hresponse : ∀ i : ↥A.1, question r i.1 = Sum.inr (target i)) :
    ShrinkChain (k : ℝ) initial
        (feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r initial indices).2
        (feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r initial indices).1 ∧
      r ∈ (feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r initial indices).1 ∧
      r ∈ seedGuessMatchCarrier initial A
        (feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂
          (fun _ q => feigeKilianSourceRunTopMap
            S Z₁ Z₂ question phase₁ phase₂ k r initial indices q)
          (fun _ q => feigeKilianSourceRunTopMap
            S Z₁ Z₂ question phase₁ phase₂ k r initial indices q))
        question target := by
  have hrun := feigeKilian_source_run_shrink_chain_and_seed
    S Z₁ Z₂ question phase₁ phase₂ k r initial indices hinitial
  have hoption : ∀ i : Fin m, i ∈ A.1 ↔
      feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂
        (fun _ q => feigeKilianSourceRunTopMap
          S Z₁ Z₂ question phase₁ phase₂ k r initial indices q)
        (fun _ q => feigeKilianSourceRunTopMap
          S Z₁ Z₂ question phase₁ phase₂ k r initial indices q) r i = true := by
    intro i
    by_cases hi : i ∈ indices
    · have hmap := feigeKilian_source_run_option_map_eq_source_option
        S Z₁ Z₂ question phase₁ phase₂ k r initial indices hnodup i hi
      rw [hmap]
      exact hpattern i
    · have hfalse := feigeKilian_source_run_option_map_eq_false_of_not_mem
        S Z₁ Z₂ question phase₁ phase₂ k r initial indices i hi
      have hnot₁ : i ∉ phase₁ := by
        intro hi₁
        apply hi
        have h := hphase (Finset.mem_union.mpr (Or.inl hi₁))
        simpa using h
      have hnot₂ : i ∉ phase₂ := by
        intro hi₂
        apply hi
        have h := hphase (Finset.mem_union.mpr (Or.inr hi₂))
        simpa using h
      have hsourcefalse :
          feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂
              (fun _ q => feigeKilianSourceRunTopMap
                S Z₁ Z₂ question phase₁ phase₂ k r initial indices q)
              (fun _ q => feigeKilianSourceRunTopMap
                S Z₁ Z₂ question phase₁ phase₂ k r initial indices q) r i = false := by
        simp [feigeKilianSourceOption, hnot₁, hnot₂]
      simpa [hfalse, hsourcefalse] using hpattern i
  have hseed := seed_mem_seedGuessMatchCarrier initial A
    (feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂
      (fun _ q => feigeKilianSourceRunTopMap
        S Z₁ Z₂ question phase₁ phase₂ k r initial indices q)
      (fun _ q => feigeKilianSourceRunTopMap
        S Z₁ Z₂ question phase₁ phase₂ k r initial indices q))
    question target r hinitial hoption hresponse
  exact ⟨hrun.1, hrun.2, hseed⟩

/-- The finite response-choice map attached to the announced positions of a run.

The map uses the support of the phase that announced the position.  Positions outside both
phases receive no choices; the matching-event hypotheses prove that such a position cannot belong
to the announced advice pattern. -/
def feigeKilianSourceRunResponseChoices
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] {m K : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (phase₁ phase₂ : Finset (Fin m)) (r : Ω)
    (A : AdvicePattern m K) : (↥A.1) → Finset (X × Y) :=
  fun i =>
    if i.1 ∈ phase₁ then
      feigeKilianSourceResponseChoices S (Z₁ r)
    else if i.1 ∈ phase₂ then
      feigeKilianSourceResponseChoices S (Z₂ r)
    else
      ∅

/-- The run's role-specific response spaces have the paper's cardinality and cover its targets. -/
theorem feigeKilian_source_run_response_choice_mass
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (r : Ω) (initial : Finset Ω)
    (indices : List (Fin m)) (A : AdvicePattern m K)
    (target : (↥A.1) → Y)
    (hnodup : indices.Nodup)
    (hpattern : ∀ i : Fin m, i ∈ A.1 ↔
      feigeKilianSourceRunOptionMap
        S Z₁ Z₂ question phase₁ phase₂ k r initial indices i = true)
    (hresponse : ∀ i : ↥A.1, question r i.1 = Sum.inr (target i))
    (d ell : ℕ)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hZ₁ : (Z₁ r).card ≤ ell) (hZ₂ : (Z₂ r).card ≤ ell)
    (hd : 0 < d) (hell : 0 < ell) :
    (∀ i : ↥A.1,
      (feigeKilianSourceRunResponseChoices S Z₁ Z₂ phase₁ phase₂ r A i).card ≤ d * ell) ∧
      (∀ i : ↥A.1,
        ∃ p ∈ feigeKilianSourceRunResponseChoices S Z₁ Z₂ phase₁ phase₂ r A i,
          p.2 = target i) ∧
      (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
        (feigeKilianSourceResponseMatches
          A (feigeKilianSourceRunResponseChoices S Z₁ Z₂ phase₁ phase₂ r A) target).card /
          (Fintype.card
            ((i : ↥A.1) →
              ↥(feigeKilianSourceRunResponseChoices S Z₁ Z₂ phase₁ phase₂ r A i)) : ℝ) := by
  have hcard : ∀ i : ↥A.1,
      (feigeKilianSourceRunResponseChoices S Z₁ Z₂ phase₁ phase₂ r A i).card ≤ d * ell := by
    intro i
    by_cases hi₁ : i.1 ∈ phase₁
    · simpa [feigeKilianSourceRunResponseChoices, hi₁] using
        (feigeKilian_source_response_choices_card_le S (Z₁ r) d ell hdegree hZ₁)
    · by_cases hi₂ : i.1 ∈ phase₂
      · simpa [feigeKilianSourceRunResponseChoices, hi₁, hi₂] using
          (feigeKilian_source_response_choices_card_le S (Z₂ r) d ell hdegree hZ₂)
      · simp [feigeKilianSourceRunResponseChoices, hi₁, hi₂]
  have hcover : ∀ i : ↥A.1,
      ∃ p ∈ feigeKilianSourceRunResponseChoices S Z₁ Z₂ phase₁ phase₂ r A i,
        p.2 = target i := by
    intro i
    have hiList : i.1 ∈ indices := by
      by_contra hnot
      have hfalse := feigeKilian_source_run_option_map_eq_false_of_not_mem
        S Z₁ Z₂ question phase₁ phase₂ k r initial indices i.1 hnot
      have htrue := (hpattern i.1).mp i.2
      rw [hfalse] at htrue
      cases htrue
    have hmap := feigeKilian_source_run_option_map_eq_source_option
      S Z₁ Z₂ question phase₁ phase₂ k r initial indices hnodup i.1 hiList
    have hsource :
        feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂
            (fun _ q => feigeKilianSourceRunTopMap
              S Z₁ Z₂ question phase₁ phase₂ k r initial indices q)
            (fun _ q => feigeKilianSourceRunTopMap
              S Z₁ Z₂ question phase₁ phase₂ k r initial indices q) r i.1 = true := by
      rw [hmap]
      exact (hpattern i.1).mp i.2
    by_cases hi₁ : i.1 ∈ phase₁
    · have htwo : feigeKilianSourceOptionTwo S Z₁ question
          (fun _ q => feigeKilianSourceRunTopMap
            S Z₁ Z₂ question phase₁ phase₂ k r initial indices q) r i.1 := by
        simpa [feigeKilianSourceOption, hi₁] using hsource
      rcases htwo with ⟨y, hq, hyTop, ⟨x, hxZ, hxy⟩⟩
      have htarget : target i = y :=
        Sum.inr.inj ((hresponse i).symm.trans hq)
      rcases feigeKilian_source_response_choices_covers S (Z₁ r) y
          ⟨x, hxZ, hxy⟩ with ⟨p, hp, hpy⟩
      refine ⟨p, ?_, hpy.trans htarget.symm⟩
      simpa [feigeKilianSourceRunResponseChoices, hi₁] using hp
    · by_cases hi₂ : i.1 ∈ phase₂
      · simp [feigeKilianSourceOption, hi₁, hi₂] at hsource
        rcases hsource with ⟨y, hq, hyTop, ⟨x, hxZ, hxy⟩⟩
        have htarget : target i = y :=
          Sum.inr.inj ((hresponse i).symm.trans hq)
        rcases feigeKilian_source_response_choices_covers S (Z₂ r) y
            ⟨x, hxZ, hxy⟩ with ⟨p, hp, hpy⟩
        refine ⟨p, ?_, hpy.trans htarget.symm⟩
        simpa [feigeKilianSourceRunResponseChoices, hi₁, hi₂] using hp
      · exfalso
        simp [feigeKilianSourceOption, hi₁, hi₂] at hsource
  have hmass := feigeKilian_source_response_guess_mass_lower_bound
    A (feigeKilianSourceRunResponseChoices S Z₁ Z₂ phase₁ phase₂ r A) target hcard hcover
      (Nat.mul_pos hd hell)
  exact ⟨hcard, hcover, hmass⟩

/-- A successful fixed response-coin realization can replace the run's actual target in the seed
matching event. -/
theorem feigeKilian_source_run_coin_match_implies_matching_seed_event
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K b : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (r : Ω) (initial : Finset Ω)
    (indices : List (Fin m)) (A : AdvicePattern m K)
    (choices : (↥A.1) → Finset (X × Y))
    (sampler : (i : ↥A.1) → Fin b → ↥(choices i))
    (g : (i : ↥A.1) → Fin b) (target : (↥A.1) → Y)
    (hinitial : r ∈ initial)
    (hnodup : indices.Nodup)
    (hphase : phase₁ ∪ phase₂ ⊆ indices.toFinset)
    (hpattern : ∀ i : Fin m, i ∈ A.1 ↔
      feigeKilianSourceRunOptionMap
        S Z₁ Z₂ question phase₁ phase₂ k r initial indices i = true)
    (hresponse : ∀ i : ↥A.1, question r i.1 = Sum.inr (target i))
    (hcoin : g ∈ feigeKilianSourceResponseCoinMatches A choices sampler target) :
    ShrinkChain (k : ℝ) initial
        (feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r initial indices).2
        (feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r initial indices).1 ∧
      r ∈ (feigeKilianSourceRun S Z₁ Z₂ question phase₁ phase₂ k r initial indices).1 ∧
      r ∈ seedGuessMatchCarrier initial A
        (feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂
          (fun _ q => feigeKilianSourceRunTopMap
            S Z₁ Z₂ question phase₁ phase₂ k r initial indices q)
          (fun _ q => feigeKilianSourceRunTopMap
            S Z₁ Z₂ question phase₁ phase₂ k r initial indices q))
        question (feigeKilianSourceResponseCoinTarget A choices sampler g) := by
  have hcoin' := (feigeKilian_source_response_coin_matches_iff
    A choices sampler g target).mp hcoin
  have hresponse' : ∀ i : ↥A.1,
      question r i.1 = Sum.inr
        (feigeKilianSourceResponseCoinTarget A choices sampler g i) := by
    intro i
    calc
      question r i.1 = Sum.inr (target i) := hresponse i
      _ = Sum.inr (feigeKilianSourceResponseCoinTarget A choices sampler g i) :=
        congrArg Sum.inr (hcoin' i).symm
  exact feigeKilian_source_run_matching_seed_event
    S Z₁ Z₂ question phase₁ phase₂ k r initial indices A
      (feigeKilianSourceResponseCoinTarget A choices sampler g)
      hinitial hnodup hphase hpattern hresponse'

/-- The advice and run-specific response guesses have the paper's joint finite mass. -/
theorem feigeKilian_source_run_advice_response_mass
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (r : Ω) (initial : Finset Ω)
    (indices : List (Fin m)) (A : AdvicePattern m K)
    (target : (↥A.1) → Y)
    (hnodup : indices.Nodup)
    (hpattern : ∀ i : Fin m, i ∈ A.1 ↔
      feigeKilianSourceRunOptionMap
        S Z₁ Z₂ question phase₁ phase₂ k r initial indices i = true)
    (hresponse : ∀ i : ↥A.1, question r i.1 = Sum.inr (target i))
    (d ell : ℕ)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hZ₁ : (Z₁ r).card ≤ ell) (hZ₂ : (Z₂ r).card ≤ ell)
    (hd : 0 < d) (hell : 0 < ell) :
    (1 : ℝ) / (∑ j ∈ Finset.range (K + 1), Nat.choose m j) *
        (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
      1 / (Fintype.card (AdvicePattern m K) : ℝ) *
        ((feigeKilianSourceResponseMatches
          A (feigeKilianSourceRunResponseChoices S Z₁ Z₂ phase₁ phase₂ r A) target).card /
              (Fintype.card
              ((i : ↥A.1) →
                ↥(feigeKilianSourceRunResponseChoices S Z₁ Z₂ phase₁ phase₂ r A i)) : ℝ)) := by
  have hrun := feigeKilian_source_run_response_choice_mass
    S Z₁ Z₂ question phase₁ phase₂ k r initial indices A target hnodup hpattern hresponse
      d ell hdegree hZ₁ hZ₂ hd hell
  have hmass := hrun.2.2
  have hq := feigeKilian_advice_guess_probability_lower_bound m K
  have hnonempty : Nonempty (AdvicePattern m K) :=
    ⟨⟨∅, by simp⟩⟩
  have hcard_pos : 0 < Fintype.card (AdvicePattern m K) :=
    Fintype.card_pos_iff.mpr hnonempty
  have hcard_real_pos : (0 : ℝ) < Fintype.card (AdvicePattern m K) := by
    exact_mod_cast hcard_pos
  have hbase_nonneg : 0 ≤ (1 / ((d * ell : ℕ) : ℝ)) ^ K := by
    positivity
  have hcard_nonneg : 0 ≤ 1 / (Fintype.card (AdvicePattern m K) : ℝ) := by
    positivity
  calc
    (1 : ℝ) / (∑ j ∈ Finset.range (K + 1), Nat.choose m j) *
          (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
        1 / (Fintype.card (AdvicePattern m K) : ℝ) *
          (1 / ((d * ell : ℕ) : ℝ)) ^ K := by
      exact mul_le_mul_of_nonneg_right hq hbase_nonneg
    _ ≤ 1 / (Fintype.card (AdvicePattern m K) : ℝ) *
          ((feigeKilianSourceResponseMatches
            A (feigeKilianSourceRunResponseChoices S Z₁ Z₂ phase₁ phase₂ r A) target).card /
            (Fintype.card
              ((i : ↥A.1) →
                ↥(feigeKilianSourceRunResponseChoices S Z₁ Z₂ phase₁ phase₂ r A i)) : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hmass hcard_nonneg

/-- The actual ordered runs give a seed-indexed conditional experiment with the paper's average
mass.  The advice pattern and target are chosen from each run, while the response choices remain
the run's finite response spaces. -/
theorem feigeKilian_source_run_seed_guess_mass_average_lower_bound
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (R : Finset Ω) (indices : List (Fin m))
    (d ell : ℕ)
    (hR : R.Nonempty)
    (hnodup : indices.Nodup)
    (hcount : ∀ r ∈ R,
      (feigeKilianSourceRun
        S Z₁ Z₂ question phase₁ phase₂ k r R indices).2.countP
        (fun step => step.2) ≤ K)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hZ₁ : ∀ r ∈ R, (Z₁ r).card ≤ ell)
    (hZ₂ : ∀ r ∈ R, (Z₂ r).card ≤ ell)
    (hd : 0 < d) (hell : 0 < ell) :
    ∃ AOf : (↥R) → AdvicePattern m K,
      ∃ targetOf : ∀ r : ↥R, (↥(AOf r).1) → Y,
        (1 : ℝ) / (∑ j ∈ Finset.range (K + 1), Nat.choose m j) *
            (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
          1 / (Fintype.card (↥R) : ℝ) *
            ∑ r : ↥R,
              feigeKilianSourceSeedGuessMass AOf
                (fun r i =>
                  feigeKilianSourceRunResponseChoices
                    S Z₁ Z₂ phase₁ phase₂ r.1 (AOf r) i)
                targetOf r := by
  have hbinding : ∀ r : ↥R, ∃ A : AdvicePattern m K, ∃ target : (↥A.1) → Y,
      (∀ i : Fin m, i ∈ A.1 ↔
        feigeKilianSourceRunOptionMap
          S Z₁ Z₂ question phase₁ phase₂ k r.1 R indices i = true) ∧
      (∀ i : ↥A.1, question r.1 i.1 = Sum.inr (target i)) := by
    intro r
    exact feigeKilian_source_run_advice_target_binding
      S Z₁ Z₂ question phase₁ phase₂ k r.1 R indices hnodup (hcount r.1 r.2)
  let AOf : (↥R) → AdvicePattern m K := fun r => Classical.choose (hbinding r)
  have htarget_binding : ∀ r : ↥R,
      ∃ target : (↥(AOf r).1) → Y,
        (∀ i : Fin m, i ∈ (AOf r).1 ↔
          feigeKilianSourceRunOptionMap
            S Z₁ Z₂ question phase₁ phase₂ k r.1 R indices i = true) ∧
        (∀ i : ↥(AOf r).1, question r.1 i.1 = Sum.inr (target i)) := by
    intro r
    simpa [AOf] using (Classical.choose_spec (hbinding r))
  let targetOf : ∀ r : ↥R, (↥(AOf r).1) → Y :=
    fun r => Classical.choose (htarget_binding r)
  have htarget_spec : ∀ r : ↥R,
      (∀ i : Fin m, i ∈ (AOf r).1 ↔
        feigeKilianSourceRunOptionMap
          S Z₁ Z₂ question phase₁ phase₂ k r.1 R indices i = true) ∧
      (∀ i : ↥(AOf r).1, question r.1 i.1 = Sum.inr (targetOf r i)) := by
    intro r
    constructor
    · exact (Classical.choose_spec (htarget_binding r)).1
    · intro i
      rcases i with ⟨i, hi⟩
      change question r.1 i =
        Sum.inr (Classical.choose (htarget_binding r) ⟨i, hi⟩)
      exact (Classical.choose_spec (htarget_binding r)).2 ⟨i, hi⟩
  let choicesOf : ∀ r : ↥R, (↥(AOf r).1) → Finset (X × Y) :=
    fun r i =>
      feigeKilianSourceRunResponseChoices
        S Z₁ Z₂ phase₁ phase₂ r.1 (AOf r) i
  let lower : ℝ :=
    (1 : ℝ) / (∑ j ∈ Finset.range (K + 1), Nat.choose m j) *
      (1 / ((d * ell : ℕ) : ℝ)) ^ K
  have hbound : ∀ r : ↥R,
      lower ≤ feigeKilianSourceSeedGuessMass AOf choicesOf targetOf r := by
    intro r
    have hmass := feigeKilian_source_run_advice_response_mass
      S Z₁ Z₂ question phase₁ phase₂ k r.1 R indices (AOf r) (targetOf r)
      hnodup (htarget_spec r).1 (htarget_spec r).2 d ell hdegree
      (hZ₁ r.1 r.2) (hZ₂ r.1 r.2) hd hell
    simpa [lower, feigeKilianSourceSeedGuessMass, choicesOf] using hmass
  have hsubtype_nonempty : Nonempty (↥R) := by
    rcases hR with ⟨r, hr⟩
    exact ⟨⟨r, hr⟩⟩
  have huniv : (Finset.univ : Finset (↥R)).Nonempty :=
    Finset.univ_nonempty
  have haverage := feigeKilian_source_seed_guess_mass_average_lower_bound
    (R := (Finset.univ : Finset (↥R))) AOf choicesOf targetOf huniv (by
      intro r hr
      simpa [lower] using hbound r)
  refine ⟨AOf, targetOf, ?_⟩
  simpa [choicesOf] using haverage

/-- The actual ordered runs admit the paper's common `Fin (d * ell)` response-coin experiment.
The advice is still sampled before the seed, while each seed's observed support determines the
surjective enumeration used by its local response coins. -/
theorem feigeKilian_source_run_fixed_coin_mass_average_lower_bound
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K : ℕ}
    (S : Finset (X × Y)) (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (k : ℕ) (R : Finset Ω) (indices : List (Fin m))
    (d ell : ℕ)
    (hR : R.Nonempty)
    (hnodup : indices.Nodup)
    (hcount : ∀ r ∈ R,
      (feigeKilianSourceRun
        S Z₁ Z₂ question phase₁ phase₂ k r R indices).2.countP
        (fun step => step.2) ≤ K)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hZ₁ : ∀ r ∈ R, (Z₁ r).card ≤ ell)
    (hZ₂ : ∀ r ∈ R, (Z₂ r).card ≤ ell)
    (hd : 0 < d) (hell : 0 < ell) :
    ∃ AOf : (↥R) → AdvicePattern m K,
      ∃ targetOf : ∀ r : ↥R, (↥(AOf r).1) → Y,
        ∃ samplerOf : ∀ r : ↥R,
          (i : ↥(AOf r).1) → Fin (d * ell) →
            ↥(feigeKilianSourceRunResponseChoices
              S Z₁ Z₂ phase₁ phase₂ r.1 (AOf r) i),
          (∀ r i, Function.Surjective (samplerOf r i)) ∧
          (1 : ℝ) / (∑ j ∈ Finset.range (K + 1), Nat.choose m j) *
              (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
            1 / (Fintype.card (↥R) : ℝ) *
              ∑ r : ↥R,
                feigeKilianSourceSeedFixedCoinGuessMass
                  (b := d * ell) AOf
                  (fun r i =>
                    feigeKilianSourceRunResponseChoices
                      S Z₁ Z₂ phase₁ phase₂ r.1 (AOf r) i)
                  samplerOf targetOf r := by
  have hbinding : ∀ r : ↥R, ∃ A : AdvicePattern m K, ∃ target : (↥A.1) → Y,
      (∀ i : Fin m, i ∈ A.1 ↔
        feigeKilianSourceRunOptionMap
          S Z₁ Z₂ question phase₁ phase₂ k r.1 R indices i = true) ∧
      (∀ i : ↥A.1, question r.1 i.1 = Sum.inr (target i)) := by
    intro r
    exact feigeKilian_source_run_advice_target_binding
      S Z₁ Z₂ question phase₁ phase₂ k r.1 R indices hnodup (hcount r.1 r.2)
  let AOf : (↥R) → AdvicePattern m K := fun r => Classical.choose (hbinding r)
  have htarget_binding : ∀ r : ↥R,
      ∃ target : (↥(AOf r).1) → Y,
        (∀ i : Fin m, i ∈ (AOf r).1 ↔
          feigeKilianSourceRunOptionMap
            S Z₁ Z₂ question phase₁ phase₂ k r.1 R indices i = true) ∧
        (∀ i : ↥(AOf r).1, question r.1 i.1 = Sum.inr (target i)) := by
    intro r
    simpa [AOf] using (Classical.choose_spec (hbinding r))
  let targetOf : ∀ r : ↥R, (↥(AOf r).1) → Y :=
    fun r => Classical.choose (htarget_binding r)
  have htarget_spec : ∀ r : ↥R,
      (∀ i : Fin m, i ∈ (AOf r).1 ↔
        feigeKilianSourceRunOptionMap
          S Z₁ Z₂ question phase₁ phase₂ k r.1 R indices i = true) ∧
      (∀ i : ↥(AOf r).1, question r.1 i.1 = Sum.inr (targetOf r i)) := by
    intro r
    constructor
    · exact (Classical.choose_spec (htarget_binding r)).1
    · intro i
      rcases i with ⟨i, hi⟩
      change question r.1 i =
        Sum.inr (Classical.choose (htarget_binding r) ⟨i, hi⟩)
      exact (Classical.choose_spec (htarget_binding r)).2 ⟨i, hi⟩
  let choicesOf : ∀ r : ↥R, (↥(AOf r).1) → Finset (X × Y) :=
    fun r i =>
      feigeKilianSourceRunResponseChoices
        S Z₁ Z₂ phase₁ phase₂ r.1 (AOf r) i
  have hchoice_data : ∀ r : ↥R,
      (∀ i, (choicesOf r i).card ≤ d * ell) ∧
        (∀ i, ∃ p ∈ choicesOf r i, p.2 = targetOf r i) := by
    intro r
    have hrun := feigeKilian_source_run_response_choice_mass
      S Z₁ Z₂ question phase₁ phase₂ k r.1 R indices (AOf r) (targetOf r)
      hnodup (htarget_spec r).1 (htarget_spec r).2 d ell hdegree
      (hZ₁ r.1 r.2) (hZ₂ r.1 r.2) hd hell
    exact ⟨by simpa [choicesOf] using hrun.1,
      by simpa [choicesOf] using hrun.2.1⟩
  have hchoicesOf : ∀ r : ↥R, ∀ i, (choicesOf r i).Nonempty := by
    intro r i
    rcases (hchoice_data r).2 i with ⟨p, hp, _⟩
    exact ⟨p, hp⟩
  let samplerOf : ∀ r : ↥R,
      (i : ↥(AOf r).1) → Fin (d * ell) → ↥(choicesOf r i) :=
    fun r =>
      feigeKilianSourceResponseCoinSampler
        (b := d * ell) (AOf r) (choicesOf r) (hchoicesOf r)
  have hsampler_spec : ∀ r : ↥R,
      (∀ i, Function.Surjective (samplerOf r i)) ∧
        (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
          (feigeKilianSourceResponseCoinMatches
            (AOf r) (choicesOf r) (samplerOf r) (targetOf r)).card /
            (Fintype.card ((i : ↥(AOf r).1) → Fin (d * ell)) : ℝ) := by
    intro r
    have hcoin := feigeKilian_source_response_coin_experiment
      (AOf r) (choicesOf r) (targetOf r) (hchoicesOf r)
      (hchoice_data r).1 (hchoice_data r).2 (Nat.mul_pos hd hell)
    simpa [samplerOf, choicesOf] using hcoin
  let lower : ℝ :=
    (1 : ℝ) / (∑ j ∈ Finset.range (K + 1), Nat.choose m j) *
      (1 / ((d * ell : ℕ) : ℝ)) ^ K
  have hbound : ∀ r : ↥R,
      lower ≤ feigeKilianSourceSeedFixedCoinGuessMass
        (b := d * ell) AOf choicesOf samplerOf targetOf r := by
    intro r
    change lower ≤
      1 / (Fintype.card (AdvicePattern m K) : ℝ) *
        ((feigeKilianSourceResponseCoinMatches
          (AOf r) (choicesOf r) (samplerOf r) (targetOf r)).card /
          (Fintype.card ((i : ↥(AOf r).1) → Fin (d * ell)) : ℝ))
    have hq := feigeKilian_advice_guess_probability_lower_bound m K
    calc
      lower ≤ 1 / (Fintype.card (AdvicePattern m K) : ℝ) *
          (1 / ((d * ell : ℕ) : ℝ)) ^ K := by
        dsimp [lower]
        exact mul_le_mul_of_nonneg_right hq (by positivity)
      _ ≤ 1 / (Fintype.card (AdvicePattern m K) : ℝ) *
          ((feigeKilianSourceResponseCoinMatches
            (AOf r) (choicesOf r) (samplerOf r) (targetOf r)).card /
            (Fintype.card ((i : ↥(AOf r).1) → Fin (d * ell)) : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (hsampler_spec r).2 (by positivity)
  have hsubtype_nonempty : Nonempty (↥R) := by
    rcases hR with ⟨r, hr⟩
    exact ⟨⟨r, hr⟩⟩
  have hRreal_pos : (0 : ℝ) < Fintype.card (↥R) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hsubtype_nonempty)
  have hRcard_real_pos : (0 : ℝ) < R.card := by
    exact_mod_cast (Finset.card_pos.mpr hR)
  have hsum :
      (∑ r : ↥R, lower) ≤
        ∑ r : ↥R, feigeKilianSourceSeedFixedCoinGuessMass
          (b := d * ell) AOf choicesOf samplerOf targetOf r := by
    apply Finset.sum_le_sum
    intro r hr
    exact hbound r
  have haverage :
      lower ≤ 1 / (Fintype.card (↥R) : ℝ) *
          ∑ r : ↥R, feigeKilianSourceSeedFixedCoinGuessMass
            (b := d * ell) AOf choicesOf samplerOf targetOf r := by
    calc
      lower = 1 / (Fintype.card (↥R) : ℝ) * (∑ r : ↥R, lower) := by
        simp [hRcard_real_pos.ne']
      _ ≤ 1 / (Fintype.card (↥R) : ℝ) *
          ∑ r : ↥R, feigeKilianSourceSeedFixedCoinGuessMass
            (b := d * ell) AOf choicesOf samplerOf targetOf r := by
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
  refine ⟨AOf, targetOf, ?_⟩
  refine ⟨samplerOf, ?_, ?_⟩
  · intro r i
    exact (hsampler_spec r).1 i
  · simpa [lower, choicesOf] using haverage

/-- The paper's option and stage definitions discharge the hypotheses of the seed form of
Lemma 11.

The theorem keeps the `X ⊕ Y` question and derives the option rule, singleton option-2 covers and
top-set option-1 covers from the definitions.  The question-list coverage and cardinality bounds
remain hypotheses because they come from the clever verifier's ordered lists and the shrink-chain
argument, respectively. -/
theorem feigeKilian_source_stage_data
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    (m K : ℕ) (S : Finset (X × Y)) (initial : Finset Ω)
    (pattern : AdvicePattern m K)
    (question : Ω → Fin m → X ⊕ Y)
    (target : (↥pattern.1) → Y)
    (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (phase₁ phase₂ : Finset (Fin m))
    (top₁ top₂ : Ω → Fin m → Finset Y) (r : Ω)
    (hdisjoint : Disjoint phase₁ phase₂)
    (hseed : r ∈ seedGuessMatchCarrier initial pattern
      (feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂ top₁ top₂) question target) :
    (∀ i : ↥pattern.1, i.1 ∈ phase₁ →
        target i ∈ feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂ top₁ top₂ r i.1) ∧
      (∀ i : ↥pattern.1, i.1 ∈ phase₂ →
        target i ∈ feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂ top₁ top₂ r i.1) ∧
    (∀ i : Fin m, i ∈ phase₁ → i ∉ pattern.1 →
        feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂ top₁ top₂ r i =
          top₁ r i) ∧
      (∀ i : Fin m, i ∈ phase₂ → i ∉ pattern.1 →
        feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂ top₁ top₂ r i =
          top₂ r i) ∧
      (∀ i : Fin m, i ∈ phase₁ →
        (feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂ top₁ top₂ r i = true ↔
          feigeKilianSourceOptionTwo S Z₁ question top₁ r i)) ∧
      (∀ i : Fin m, i ∈ phase₂ →
        (feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂ top₁ top₂ r i = true ↔
          feigeKilianSourceOptionTwo S Z₂ question top₂ r i)) := by
  have hseed' : r ∈ initial ∧
      (∀ i : Fin m, i ∈ pattern.1 ↔
        feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂ top₁ top₂ r i = true) ∧
        (∀ i : ↥pattern.1, question r i.1 = Sum.inr (target i)) := by
    simpa only [seedGuessMatchCarrier, Finset.mem_filter] using hseed
  have htop₁' : ∀ i : Fin m, i ∈ phase₁ → i ∉ pattern.1 →
      feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂ top₁ top₂ r i =
        top₁ r i := by
    intro i hi hnot
    cases hq : question r i <;> simp [feigeKilianSourceStageCovers, hi, hnot, hq]
  have htop₂' : ∀ i : Fin m, i ∈ phase₂ → i ∉ pattern.1 →
      feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂ top₁ top₂ r i =
        top₂ r i := by
    intro i hi hnot
    have hnot₁ : i ∉ phase₁ := by
      intro hi₁
      exact Finset.disjoint_left.1 hdisjoint hi₁ hi
    cases hq : question r i <;> simp [feigeKilianSourceStageCovers, hnot, hnot₁, hq]
  have hA₁ : ∀ i : ↥pattern.1, i.1 ∈ phase₁ →
      target i ∈ feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂ top₁ top₂ r i.1 := by
    intro i hi
    have hq := hseed'.2.2 i
    simp [feigeKilianSourceStageCovers, hq, i.2]
  have hA₂ : ∀ i : ↥pattern.1, i.1 ∈ phase₂ →
      target i ∈ feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂ top₁ top₂ r i.1 := by
    intro i hi
    have hq := hseed'.2.2 i
    simp [feigeKilianSourceStageCovers, hq, i.2]
  have hoption₁ : ∀ i : Fin m, i ∈ phase₁ →
      (feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂ top₁ top₂ r i = true ↔
        feigeKilianSourceOptionTwo S Z₁ question top₁ r i) := by
    intro i hi
    simp [feigeKilianSourceOption, hi]
  have hoption₂ : ∀ i : Fin m, i ∈ phase₂ →
      (feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂ top₁ top₂ r i = true ↔
        feigeKilianSourceOptionTwo S Z₂ question top₂ r i) := by
    intro i hi
    have hnot₁ : i ∉ phase₁ := by
      intro hi₁
      exact Finset.disjoint_left.1 hdisjoint hi₁ hi
    simp [feigeKilianSourceOption, hi, hnot₁]
  exact ⟨hA₁, hA₂, htop₁', htop₂', hoption₁, hoption₂⟩

/-- One phase of the seed-dependent Lemma-11 cover argument.

Every visible right question is represented by one stage of the ordered list.  At an announced
option-2 stage the matching response puts that question in the stage cover.  At an unannounced
option-1 stage, the paper's top-set rule puts it in the cover whenever it participates in a
checked edge.  Thus every checked cross-edge has its right question in the union of the announced
stage covers. -/
theorem feigeKilian_seed_phase_cross_edge_covered
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    (m K : ℕ) (S : Finset (X × Y)) (initial : Finset Ω)
    (A : AdvicePattern m K)
    (option : Ω → Fin m → Bool)
    (question : Ω → Fin m → X ⊕ Y)
    (target : (↥A.1) → Y)
    (Zx : Ω → Finset (X ⊕ Y)) (Zy : Ω → Finset (X ⊕ Y))
    (phase : Finset (Fin m))
    (top : Ω → Fin m → Finset Y)
    (Ys : Ω → Fin m → Finset Y) (r : Ω)
    (hseed : r ∈ seedGuessMatchCarrier initial A option question target)
    (hzcover : ∀ y, Sum.inr y ∈ Zy r → ∃ i ∈ phase, question r i = Sum.inr y)
    (hA : ∀ i : ↥A.1, i.1 ∈ phase → target i ∈ Ys r i.1)
    (htop : ∀ i : Fin m, i ∈ phase → i ∉ A.1 → Ys r i = top r i)
    (hoption : ∀ i : Fin m, i ∈ phase →
      (option r i = true ↔
        ∃ y, question r i = Sum.inr y ∧ y ∉ top r i ∧
          ∃ x, Sum.inl x ∈ Zx r ∧ (x, y) ∈ S)) :
    ∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Zx r → Sum.inr p.2 ∈ Zy r →
      p.2 ∈ feigeKilianStageUnion (Ys r) := by
  have hseed' : r ∈ initial ∧
      (∀ i : Fin m, i ∈ A.1 ↔ option r i = true) ∧
        (∀ i : ↥A.1, question r i.1 = Sum.inr (target i)) := by
    simpa only [seedGuessMatchCarrier, Finset.mem_filter] using hseed
  intro p hp hpX hpY
  obtain ⟨i, hphase, hi⟩ := hzcover p.2 hpY
  by_cases hAi : i ∈ A.1
  · have hresp : question r i = Sum.inr (target ⟨i, hAi⟩) :=
      hseed'.2.2 ⟨i, hAi⟩
    have htarget : target ⟨i, hAi⟩ = p.2 := by
      exact Sum.inr.inj (hresp.symm.trans hi)
    have hstage : p.2 ∈ Ys r i := by
      rw [← htarget]
      exact hA ⟨i, hAi⟩ hphase
    change p.2 ∈ (Finset.univ : Finset (Fin m)).biUnion (Ys r)
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ i, ?_⟩
    exact hstage
  · have hnottrue : ¬ option r i = true := by
      intro htrue
      exact hAi ((hseed'.2.1 i).mpr htrue)
    have hnotTop : p.2 ∈ top r i := by
      by_contra hnotTop
      apply hnottrue
      exact ((hoption i hphase).2) ⟨p.2, hi, hnotTop, p.1, hpX, by simpa [hi] using hp⟩
    have hstage : p.2 ∈ Ys r i := by
      rw [htop i hphase hAi]
      exact hnotTop
    change p.2 ∈ (Finset.univ : Finset (Fin m)).biUnion (Ys r)
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ i, ?_⟩
    exact hstage

/-- The two role orientations of the seed-dependent Lemma-11 cover argument. -/
theorem feigeKilian_seed_two_phase_uncovered
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    (m K : ℕ) (S : Finset (X × Y)) (initial : Finset Ω)
    (A : AdvicePattern m K)
    (option : Ω → Fin m → Bool)
    (question : Ω → Fin m → X ⊕ Y)
    (target : (↥A.1) → Y)
    (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (phase₁ phase₂ : Finset (Fin m))
    (top₁ top₂ : Ω → Fin m → Finset Y)
    (Ys : Ω → Fin m → Finset Y) (r : Ω)
    (hseed : r ∈ seedGuessMatchCarrier initial A option question target)
    (hcover₁ : ∀ y, Sum.inr y ∈ Z₂ r → ∃ i ∈ phase₁, question r i = Sum.inr y)
    (hcover₂ : ∀ y, Sum.inr y ∈ Z₁ r → ∃ i ∈ phase₂, question r i = Sum.inr y)
    (hA₁ : ∀ i : ↥A.1, i.1 ∈ phase₁ → target i ∈ Ys r i.1)
    (hA₂ : ∀ i : ↥A.1, i.1 ∈ phase₂ → target i ∈ Ys r i.1)
    (htop₁ : ∀ i : Fin m, i ∈ phase₁ → i ∉ A.1 → Ys r i = top₁ r i)
    (htop₂ : ∀ i : Fin m, i ∈ phase₂ → i ∉ A.1 → Ys r i = top₂ r i)
    (hoption₁ : ∀ i : Fin m, i ∈ phase₁ →
      (option r i = true ↔
        ∃ y, question r i = Sum.inr y ∧ y ∉ top₁ r i ∧
          ∃ x, Sum.inl x ∈ Z₁ r ∧ (x, y) ∈ S))
    (hoption₂ : ∀ i : Fin m, i ∈ phase₂ →
      (option r i = true ↔
        ∃ y, question r i = Sum.inr y ∧ y ∉ top₂ r i ∧
          ∃ x, Sum.inl x ∈ Z₂ r ∧ (x, y) ∈ S)) :
    (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₁ r → Sum.inr p.2 ∈ Z₂ r →
        p.2 ∉ feigeKilianStageUnion (Ys r) → False) ∧
      (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₂ r → Sum.inr p.2 ∈ Z₁ r →
        p.2 ∉ feigeKilianStageUnion (Ys r) → False) := by
  have hcover₁' := feigeKilian_seed_phase_cross_edge_covered
    m K S initial A option question target Z₁ Z₂ phase₁ top₁ Ys r
      hseed hcover₁ hA₁ htop₁ hoption₁
  have hcover₂' := feigeKilian_seed_phase_cross_edge_covered
    m K S initial A option question target Z₂ Z₁ phase₂ top₂ Ys r
      hseed hcover₂ hA₂ htop₂ hoption₂
  constructor
  · intro p hp hp₁ hp₂ hnot
    exact hnot (hcover₁' hp hp₁ hp₂)
  · intro p hp hp₂ hp₁ hnot
    exact hnot (hcover₂' hp hp₂ hp₁)

/--
The one-phase finite case split underlying Feige--Kilian's Lemma 11.  A checked support pair whose
second visible question is outside the announced cover is ruled out by the seed condition; a pair
inside the cover is accepted by the perfect/extended strategy.  The reversed verifier phase uses
the same theorem with its two visible sets exchanged.
-/
theorem feigeKilian_lemma11_cross_edge_no_failure
    {Q A B : Type*} [DecidableEq Q]
    (S : Finset (Q × Q)) (Z₁ Z₂ C : Finset Q)
    (a₁ : Q → A) (a₂ : Q → B)
    (accept : Q → Q → A → B → Prop)
    (hcovered : ∀ ⦃p : Q × Q⦄, p ∈ S → p.1 ∈ Z₁ → p.2 ∈ Z₂ → p.2 ∈ C →
      accept p.1 p.2 (a₁ p.1) (a₂ p.2))
    (huncovered : ∀ ⦃p : Q × Q⦄, p ∈ S → p.1 ∈ Z₁ → p.2 ∈ Z₂ → p.2 ∉ C → False) :
    ∀ ⦃p : Q × Q⦄, p ∈ S → p.1 ∈ Z₁ → p.2 ∈ Z₂ →
      accept p.1 p.2 (a₁ p.1) (a₂ p.2) := by
  intro p hp hp₁ hp₂
  by_cases hpC : p.2 ∈ C
  · exact hcovered hp hp₁ hp₂ hpC
  · exact False.elim (huncovered hp hp₁ hp₂ hpC)

/--
The explicit mixed-question extension property needed by Feige--Kilian's clever verifier.  A
partial answer pair is fixed on a finite cover `C`; for every finite checked support `T`, a full
pair of answer maps must agree with that partial pair and win every edge in `T`.  The predicate
states both the agreement and the winning condition explicitly.
-/
def MixedPartialExtension
    {Q A B : Type*} [DecidableEq Q]
    (S : Finset (Q × Q)) (accept : Q → Q → A → B → Prop) (t : ℕ) : Prop :=
  ∀ C : Finset Q, C.card ≤ t →
    ∃ f : C → A × B,
      ∀ T : Finset (Q × Q), T ⊆ S → T.card ≤ t →
        ∃ σ : (Q → A) × (Q → B),
          (∀ q : C, σ.1 q.1 = (f q).1 ∧ σ.2 q.1 = (f q).2) ∧
            ∀ p ∈ T, accept p.1 p.2 (σ.1 p.1) (σ.2 p.2)

/-- The support carrier checked in either orientation of the clever verifier. -/
def feigeKilianCheckedCarrier
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset ((X ⊕ Y) × (X ⊕ Y)))
    (Z₁ Z₂ cover₁ cover₂ : Finset (X ⊕ Y)) :
    Finset ((X ⊕ Y) × (X ⊕ Y)) :=
  S.filter (fun p =>
    (p.1 ∈ Z₁ ∧ p.2 ∈ Z₂ ∧ p.2 ∈ cover₁) ∨
      (p.1 ∈ Z₂ ∧ p.2 ∈ Z₁ ∧ p.2 ∈ cover₂))

/-- The checked carrier has at most `2 * d * ell` edges under the paper's `X`-degree bound. -/
theorem feigeKilian_checked_carrier_card_le
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset ((X ⊕ Y) × (X ⊕ Y)))
    (Z₁ Z₂ cover₁ cover₂ : Finset (X ⊕ Y))
    (d ell : ℕ)
    (hsupport : ∀ ⦃p : (X ⊕ Y) × (X ⊕ Y)⦄, p ∈ S →
      ∃ x : X, p.1 = Sum.inl x)
    (hdegree : ∀ x : X,
      (S.filter (fun p => p.1 = Sum.inl x)).card ≤ d)
    (hZ₁ : Z₁.card ≤ ell) (hZ₂ : Z₂.card ≤ ell) :
    (feigeKilianCheckedCarrier S Z₁ Z₂ cover₁ cover₂).card ≤ 2 * d * ell := by
  let U : Finset (X ⊕ Y) := Z₁ ∪ Z₂
  let fiber : (X ⊕ Y) → Finset ((X ⊕ Y) × (X ⊕ Y)) := fun q =>
    match q with
    | Sum.inl x => S.filter (fun p => p.1 = Sum.inl x)
    | Sum.inr _ => ∅
  have hfilter :
      feigeKilianCheckedCarrier S Z₁ Z₂ cover₁ cover₂ ⊆
        S.filter (fun p => p.1 ∈ U) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨hp'.1, ?_⟩
    rcases hp'.2 with hleft | hright
    · exact Finset.mem_union.mpr (Or.inl hleft.1)
    · exact Finset.mem_union.mpr (Or.inr hright.1)
  have hcover :
      S.filter (fun p => p.1 ∈ U) ⊆ U.biUnion fiber := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    obtain ⟨x, hpx⟩ := hsupport hp'.1
    apply Finset.mem_biUnion.mpr
    refine ⟨p.1, hp'.2, ?_⟩
    rw [hpx]
    exact Finset.mem_filter.mpr ⟨hp'.1, hpx⟩
  have hcard :
      (U.biUnion fiber).card ≤ ∑ q ∈ U, (fiber q).card := by
    simpa using (Finset.card_biUnion_le (s := U) (t := fiber))
  have hfiber : ∀ q, (fiber q).card ≤ d := by
    intro q
    cases q with
    | inl x => exact hdegree x
    | inr y => simp [fiber]
  calc
    (feigeKilianCheckedCarrier S Z₁ Z₂ cover₁ cover₂).card ≤
        (S.filter (fun p => p.1 ∈ U)).card := Finset.card_le_card hfilter
    _ ≤ (U.biUnion fiber).card := Finset.card_le_card hcover
    _ ≤ ∑ q ∈ U, (fiber q).card := hcard
    _ ≤ ∑ q ∈ U, d := by
      apply Finset.sum_le_sum
      intro q hq
      exact hfiber q
    _ = U.card * d := by simp
    _ ≤ (Z₁.card + Z₂.card) * d := by
      exact Nat.mul_le_mul_right d (Finset.card_union_le Z₁ Z₂)
    _ ≤ (ell + ell) * d := by
      exact Nat.mul_le_mul_right d (Nat.add_le_add hZ₁ hZ₂)
    _ = 2 * d * ell := by ring

/-- Feed the paper's checked carrier directly into the mixed extension property. -/
theorem feigeKilian_lemma11_of_checked_carrier
    {X Y A B : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset ((X ⊕ Y) × (X ⊕ Y)))
    (Z₁ Z₂ cover₁ cover₂ : Finset (X ⊕ Y))
    (accept : (X ⊕ Y) → (X ⊕ Y) → A → B → Prop)
    (d ell : ℕ)
    (hsoft : MixedPartialExtension S accept (2 * d * ell))
    (hcover : (cover₁ ∪ cover₂).card ≤ 2 * d * ell)
    (hsupport : ∀ ⦃p : (X ⊕ Y) × (X ⊕ Y)⦄, p ∈ S →
      ∃ x : X, p.1 = Sum.inl x)
    (hdegree : ∀ x : X,
      (S.filter (fun p => p.1 = Sum.inl x)).card ≤ d)
    (hZ₁ : Z₁.card ≤ ell) (hZ₂ : Z₂.card ≤ ell)
    (huncovered₁ : ∀ ⦃p : (X ⊕ Y) × (X ⊕ Y)⦄, p ∈ S → p.1 ∈ Z₁ → p.2 ∈ Z₂ →
      p.2 ∉ cover₁ → False)
    (huncovered₂ : ∀ ⦃p : (X ⊕ Y) × (X ⊕ Y)⦄, p ∈ S → p.1 ∈ Z₂ → p.2 ∈ Z₁ →
      p.2 ∉ cover₂ → False) :
    ∃ f : ↥(cover₁ ∪ cover₂) → A × B, ∃ σ : ((X ⊕ Y) → A) × ((X ⊕ Y) → B),
      (∀ q, σ.1 q.1 = (f q).1 ∧ σ.2 q.1 = (f q).2) ∧
        ((∀ ⦃p : (X ⊕ Y) × (X ⊕ Y)⦄, p ∈ S → p.1 ∈ Z₁ → p.2 ∈ Z₂ →
            accept p.1 p.2 (σ.1 p.1) (σ.2 p.2)) ∧
          (∀ ⦃p : (X ⊕ Y) × (X ⊕ Y)⦄, p ∈ S → p.1 ∈ Z₂ → p.2 ∈ Z₁ →
            accept p.1 p.2 (σ.1 p.1) (σ.2 p.2))) := by
  let T := feigeKilianCheckedCarrier S Z₁ Z₂ cover₁ cover₂
  have hTsub : T ⊆ S := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hTcard : T.card ≤ 2 * d * ell := by
    dsimp [T]
    exact feigeKilian_checked_carrier_card_le S Z₁ Z₂ cover₁ cover₂ d ell
      hsupport hdegree hZ₁ hZ₂
  have hT : ∀ ⦃p : (X ⊕ Y) × (X ⊕ Y)⦄, p ∈ S →
      ((p.1 ∈ Z₁ ∧ p.2 ∈ Z₂ ∧ p.2 ∈ cover₁) ∨
        (p.1 ∈ Z₂ ∧ p.2 ∈ Z₁ ∧ p.2 ∈ cover₂)) → p ∈ T := by
    intro p hp hpT
    exact Finset.mem_filter.mpr ⟨hp, hpT⟩
  obtain ⟨f, hf⟩ := hsoft (cover₁ ∪ cover₂) hcover
  obtain ⟨σ, hagree, hwin⟩ := hf T hTsub hTcard
  refine ⟨f, σ, hagree, ?_⟩
  constructor
  · apply feigeKilian_lemma11_cross_edge_no_failure
      S Z₁ Z₂ cover₁ σ.1 σ.2 accept
    · intro p hp hp₁ hp₂ hpC
      exact hwin p (hT hp (Or.inl ⟨hp₁, hp₂, hpC⟩))
    · exact huncovered₁
  · apply feigeKilian_lemma11_cross_edge_no_failure
      S Z₂ Z₁ cover₂ σ.1 σ.2 accept
    · intro p hp hp₂ hp₁ hpC
      exact hwin p (hT hp (Or.inr ⟨hp₂, hp₁, hpC⟩))
    · exact huncovered₂

/-- Apply the mixed partial-extension property in both verifier orientations of Lemma 11. -/
theorem feigeKilian_lemma11_of_mixed_partial_extension
    {Q A B : Type*} [DecidableEq Q]
    (S : Finset (Q × Q)) (Z₁ Z₂ cover₁ cover₂ : Finset Q)
    (accept : Q → Q → A → B → Prop) (t : ℕ)
    (hsoft : MixedPartialExtension S accept t)
    (hcover : (cover₁ ∪ cover₂).card ≤ t)
    (T : Finset (Q × Q)) (hTsub : T ⊆ S) (hTcard : T.card ≤ t)
    (hT : ∀ ⦃p : Q × Q⦄, p ∈ S →
      ((p.1 ∈ Z₁ ∧ p.2 ∈ Z₂ ∧ p.2 ∈ cover₁) ∨
        (p.1 ∈ Z₂ ∧ p.2 ∈ Z₁ ∧ p.2 ∈ cover₂)) → p ∈ T)
    (huncovered₁ : ∀ ⦃p : Q × Q⦄, p ∈ S → p.1 ∈ Z₁ → p.2 ∈ Z₂ →
      p.2 ∉ cover₁ → False)
    (huncovered₂ : ∀ ⦃p : Q × Q⦄, p ∈ S → p.1 ∈ Z₂ → p.2 ∈ Z₁ →
      p.2 ∉ cover₂ → False) :
    ∃ f : ↥(cover₁ ∪ cover₂) → A × B, ∃ σ : (Q → A) × (Q → B),
      (∀ q, σ.1 q.1 = (f q).1 ∧ σ.2 q.1 = (f q).2) ∧
        ((∀ ⦃p : Q × Q⦄, p ∈ S → p.1 ∈ Z₁ → p.2 ∈ Z₂ →
            accept p.1 p.2 (σ.1 p.1) (σ.2 p.2)) ∧
          (∀ ⦃p : Q × Q⦄, p ∈ S → p.1 ∈ Z₂ → p.2 ∈ Z₁ →
            accept p.1 p.2 (σ.1 p.1) (σ.2 p.2))) := by
  obtain ⟨f, hf⟩ := hsoft (cover₁ ∪ cover₂) hcover
  obtain ⟨σ, hagree, hwin⟩ := hf T hTsub hTcard
  refine ⟨f, σ, hagree, ?_⟩
  constructor
  · apply feigeKilian_lemma11_cross_edge_no_failure
      S Z₁ Z₂ cover₁ σ.1 σ.2 accept
    · intro p hp hp₁ hp₂ hpC
      exact hwin p (hT hp (Or.inl ⟨hp₁, hp₂, hpC⟩))
    · exact huncovered₁
  · apply feigeKilian_lemma11_cross_edge_no_failure
      S Z₂ Z₁ cover₂ σ.1 σ.2 accept
    · intro p hp hp₂ hp₁ hpC
      exact hwin p (hT hp (Or.inr ⟨hp₂, hp₁, hpC⟩))
    · exact huncovered₂

/-- The two role orientations in Feige--Kilian's Lemma 11 for disjoint mixed questions. -/
theorem feigeKilian_lemma11_two_phase_no_failure
    {X Y A B : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset ((X ⊕ Y) × (X ⊕ Y)))
    (Z₁ Z₂ cover₁ cover₂ : Finset (X ⊕ Y))
    (a₁ : (X ⊕ Y) → A) (a₂ : (X ⊕ Y) → B)
    (accept : (X ⊕ Y) → (X ⊕ Y) → A → B → Prop)
    (hcovered₁ : ∀ ⦃p : (X ⊕ Y) × (X ⊕ Y)⦄, p ∈ S → p.1 ∈ Z₁ → p.2 ∈ Z₂ →
      p.2 ∈ cover₁ → accept p.1 p.2 (a₁ p.1) (a₂ p.2))
    (huncovered₁ : ∀ ⦃p : (X ⊕ Y) × (X ⊕ Y)⦄, p ∈ S → p.1 ∈ Z₁ → p.2 ∈ Z₂ →
      p.2 ∉ cover₁ → False)
    (hcovered₂ : ∀ ⦃p : (X ⊕ Y) × (X ⊕ Y)⦄, p ∈ S → p.1 ∈ Z₂ → p.2 ∈ Z₁ →
      p.2 ∈ cover₂ → accept p.1 p.2 (a₁ p.1) (a₂ p.2))
    (huncovered₂ : ∀ ⦃p : (X ⊕ Y) × (X ⊕ Y)⦄, p ∈ S → p.1 ∈ Z₂ → p.2 ∈ Z₁ →
      p.2 ∉ cover₂ → False) :
    (∀ ⦃p : (X ⊕ Y) × (X ⊕ Y)⦄, p ∈ S → p.1 ∈ Z₁ → p.2 ∈ Z₂ →
      accept p.1 p.2 (a₁ p.1) (a₂ p.2)) ∧
      (∀ ⦃p : (X ⊕ Y) × (X ⊕ Y)⦄, p ∈ S → p.1 ∈ Z₂ → p.2 ∈ Z₁ →
        accept p.1 p.2 (a₁ p.1) (a₂ p.2)) := by
  constructor
  · exact feigeKilian_lemma11_cross_edge_no_failure S Z₁ Z₂ cover₁ a₁ a₂ accept
      hcovered₁ huncovered₁
  · exact feigeKilian_lemma11_cross_edge_no_failure S Z₂ Z₁ cover₂ a₁ a₂ accept
      hcovered₂ huncovered₂

/-- The finite form of the paper's asymmetric `Y`-softness condition: for every set `C_Y` of at
most `t` right questions there is a partial answer `f` on `C_Y` such that every subset `C ⊆ S` of
at most `t` edges is won by some full strategy agreeing with `f` on `C_Y`. -/
def YSoftExtension
    {X Y A B : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y)) (accept : X → Y → A → B → Prop) (t : ℕ) : Prop :=
  ∀ C_Y : Finset Y, C_Y.card ≤ t →
    ∃ f : C_Y → B,
      ∀ C : Finset (X × Y), C ⊆ S → C.card ≤ t →
        ∃ σ : (X → A) × (Y → B),
          (∀ y : C_Y, σ.2 y.1 = f y) ∧
            ∀ p ∈ C, accept p.1 p.2 (σ.1 p.1) (σ.2 p.2)

/-- A legal ordered question set for one prover in Feige--Kilian's clever verifier.

The paper has each prover order its received questions before running the common shrink process.
Keeping only a `Finset` loses the stage at which a local question is consumed, so this object keeps
the ordered list of question occurrences and derives the deduplicated carrier used by the verifier.
Repeated occurrences are retained because distinct phase indices may produce the same question. -/
structure FeigeKilianCleverQuestionSet (X Y : Type*) (ell : ℕ) where
  questions : List (X ⊕ Y)
  length_le : questions.length ≤ ell

namespace FeigeKilianCleverQuestionSet

/-- The set of distinct questions in an ordered question set. -/
def carrier {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (Z : FeigeKilianCleverQuestionSet X Y ell) : Finset (X ⊕ Y) :=
  Z.questions.toFinset

theorem carrier_card_le {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (Z : FeigeKilianCleverQuestionSet X Y ell) : Z.carrier.card ≤ ell := by
  exact (List.toFinset_card_le Z.questions).trans Z.length_le

/-- The ordered question set listing a finite set of at most `ell` questions in `Finset.toList`
order. -/
def ofFinset {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (Z : Finset (X ⊕ Y)) (hZ : Z.card ≤ ell) :
  FeigeKilianCleverQuestionSet X Y ell :=
  { questions := Z.toList
    length_le := by simpa using hZ }

@[simp] theorem carrier_ofFinset {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (Z : Finset (X ⊕ Y)) (hZ : Z.card ≤ ell) :
    (ofFinset Z hZ).carrier = Z := by
  simp [ofFinset, carrier]

/-- The carrier of an ordered question set equals the phase's question set when its list is the
phase list in `Finset.toList` order. -/
theorem carrier_eq_source_question_set_of_toList
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    {m ell : ℕ}
    (Z : FeigeKilianCleverQuestionSet X Y ell)
    (question : Ω → Fin m → X ⊕ Y)
    (phase : Finset (Fin m)) (r : Ω)
    (hquestions : Z.questions = phase.toList.map (question r)) :
    Z.carrier = feigeKilianSourceQuestionSet question phase r := by
  ext q
  rw [carrier, hquestions]
  simp [feigeKilianSourceQuestionSet]

/-- The carrier of an ordered question set equals the phase's question set when its list is the
image of any ordering of the phase. -/
theorem carrier_eq_source_question_set_of_ordered_phase
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    {m ell : ℕ}
    (Z : FeigeKilianCleverQuestionSet X Y ell)
    (question : Ω → Fin m → X ⊕ Y)
    (phase : Finset (Fin m)) (orderedPhase : List (Fin m)) (r : Ω)
    (hordered : orderedPhase.toFinset = phase)
    (hquestions : Z.questions = orderedPhase.map (question r)) :
    Z.carrier = feigeKilianSourceQuestionSet question phase r := by
  ext q
  rw [carrier, hquestions]
  simp [feigeKilianSourceQuestionSet, ← hordered]

end FeigeKilianCleverQuestionSet

/-- The sort key of a stage: its question value, with the stage index as a tie-breaker so that
repeated question values remain distinct occurrences in the ordered list. -/
def feigeKilianCanonicalPhaseKey
    {Q : Type*} [LinearOrder Q] {m : ℕ}
    (question : Fin m → Q) (i : Fin m) : Lex (Q × Fin m) :=
  (question i, i)

/-- The stages of a phase sorted by `feigeKilianCanonicalPhaseKey`: by question value, ties broken
by stage index. -/
def feigeKilianCanonicalOrderedPhase
    {Q : Type*} [LinearOrder Q] {m : ℕ}
    (question : Fin m → Q) (phase : Finset (Fin m)) : List (Fin m) :=
  ((phase.image (feigeKilianCanonicalPhaseKey question)).sort
      (fun a b : Lex (Q × Fin m) => a ≤ b)).map
    (fun p : Lex (Q × Fin m) => p.2)

theorem feigeKilian_canonical_ordered_phase_toFinset
    {Q : Type*} [LinearOrder Q] {m : ℕ}
    (question : Fin m → Q) (phase : Finset (Fin m)) :
    (feigeKilianCanonicalOrderedPhase question phase).toFinset = phase := by
  ext i
  simp only [feigeKilianCanonicalOrderedPhase, List.mem_toFinset, List.mem_map,
    Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨a, ⟨j, hj, hkey⟩, hbi⟩
    have hji : j = i := by
      have hsecond := congrArg (fun p : Lex (Q × Fin m) => p.2) hkey
      have hsecond' : j = a.2 := by
        simpa [feigeKilianCanonicalPhaseKey] using hsecond
      exact hsecond'.trans hbi
    simpa [hji] using hj
  · intro hi
    refine ⟨feigeKilianCanonicalPhaseKey question i, ⟨i, hi, rfl⟩, rfl⟩

theorem feigeKilian_canonical_ordered_phase_length
    {Q : Type*} [LinearOrder Q] {m : ℕ}
    (question : Fin m → Q) (phase : Finset (Fin m)) :
    (feigeKilianCanonicalOrderedPhase question phase).length = phase.card := by
  unfold feigeKilianCanonicalOrderedPhase
  rw [List.length_map, Finset.length_sort]
  rw [Finset.card_image_of_injective]
  intro i j h
  exact congrArg (fun p : Lex (Q × Fin m) => p.2) h

/-- The ordered question set of a phase at seed `r`, listed in the canonical order.  The list
retains every phase occurrence, while its carrier is the phase's question set. -/
def FeigeKilianCleverQuestionSet.ofCanonicalPhase
    {Ω X Y : Type*} [DecidableEq X] [DecidableEq Y] [LinearOrder (X ⊕ Y)]
    {m ell : ℕ}
    (question : Ω → Fin m → X ⊕ Y) (phase : Finset (Fin m)) (r : Ω)
    (hphase : phase.card ≤ ell) : FeigeKilianCleverQuestionSet X Y ell :=
  { questions :=
      (feigeKilianCanonicalOrderedPhase (question r) phase).map (question r)
    length_le := by
      rw [List.length_map, feigeKilian_canonical_ordered_phase_length]
      exact hphase }

theorem FeigeKilianCleverQuestionSet.carrier_eq_source_question_set_of_canonical_phase
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [LinearOrder (X ⊕ Y)] {m ell : ℕ}
    (question : Ω → Fin m → X ⊕ Y) (phase : Finset (Fin m)) (r : Ω)
    (hphase : phase.card ≤ ell) :
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase question phase r hphase).carrier =
      feigeKilianSourceQuestionSet question phase r := by
  apply FeigeKilianCleverQuestionSet.carrier_eq_source_question_set_of_ordered_phase
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase question phase r hphase)
    question phase (feigeKilianCanonicalOrderedPhase (question r) phase) r
    (feigeKilian_canonical_ordered_phase_toFinset (question r) phase)
  rfl

/-- The question at each slot of an ordered question set is the question at the corresponding
stage of the ordered phase. -/
theorem FeigeKilianCleverQuestionSet.question_getElem_eq_of_ordered_phase
    {Ω X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {m ell : ℕ}
    (Z : FeigeKilianCleverQuestionSet X Y ell)
    (question : Ω → Fin m → X ⊕ Y)
    (r : Ω) (orderedPhase : List (Fin m))
    (hquestions : Z.questions = orderedPhase.map (question r))
    (j : Fin orderedPhase.length) :
    Z.questions[j.1]'(by
      simp only [hquestions, List.length_map]
      exact j.isLt) =
      question r (orderedPhase.get j) := by
  simp only [hquestions]
  exact List.getElem_map (question r) (i := j.1)

/-- The canonical ordered list of a phase has no duplicates, so it is a permutation of the phase's
stages; its slots can serve as coordinates for the prover's local process. -/
theorem feigeKilian_canonical_ordered_phase_nodup
    {Q : Type*} [LinearOrder Q] {m : ℕ}
    (question : Fin m → Q) (phase : Finset (Fin m)) :
    (feigeKilianCanonicalOrderedPhase question phase).Nodup := by
  unfold feigeKilianCanonicalOrderedPhase
  apply List.Nodup.map_on
  · intro x hx y hy hxy
    simp only [Finset.mem_sort] at hx hy
    rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, hjy⟩
    have hix' : i = x.2 := by
      have h := congrArg (fun p : Lex (Q × Fin m) => p.2) hix
      simpa [feigeKilianCanonicalPhaseKey] using h
    have hjy' : j = y.2 := by
      have h := congrArg (fun p : Lex (Q × Fin m) => p.2) hjy
      simpa [feigeKilianCanonicalPhaseKey] using h
    have hij : i = j := hix'.trans (hxy.trans hjy'.symm)
    cases hij
    exact hix.symm.trans hjy
  · exact Finset.sort_nodup _ _

/-- The stage of the phase at a given position of the canonical ordered list. -/
def feigeKilian_canonical_ordered_phase_slot_to_phase
    {Q : Type*} [LinearOrder Q] {m : ℕ}
    (question : Fin m → Q) (phase : Finset (Fin m)) :
    Fin (feigeKilianCanonicalOrderedPhase question phase).length → phase :=
  fun j =>
    ⟨(feigeKilianCanonicalOrderedPhase question phase).get j, by
      have hlist :
          (feigeKilianCanonicalOrderedPhase question phase).get j ∈
            (feigeKilianCanonicalOrderedPhase question phase).toFinset :=
        List.mem_toFinset.mpr (List.get_mem _ j)
      rw [feigeKilian_canonical_ordered_phase_toFinset] at hlist
      exact hlist⟩

theorem feigeKilian_canonical_ordered_phase_slot_to_phase_bijective
    {Q : Type*} [LinearOrder Q] {m : ℕ}
    (question : Fin m → Q) (phase : Finset (Fin m)) :
    Function.Bijective
      (feigeKilian_canonical_ordered_phase_slot_to_phase question phase) := by
  let ordered := feigeKilianCanonicalOrderedPhase question phase
  have hnodup : ordered.Nodup := by
    exact feigeKilian_canonical_ordered_phase_nodup question phase
  constructor
  · intro j₁ j₂ h
    apply hnodup.injective_get
    exact congrArg Subtype.val h
  · intro i
    have hiFin : (i : Fin m) ∈ ordered.toFinset := by
      rw [feigeKilian_canonical_ordered_phase_toFinset]
      exact i.property
    have hiList : (i : Fin m) ∈ ordered := List.mem_toFinset.mp hiFin
    obtain ⟨j, hj⟩ := List.get_of_mem hiList
    refine ⟨j, ?_⟩
    apply Subtype.ext
    exact hj

/-- Positions of the canonical ordered list are in bijection with the stages of the phase. -/
noncomputable def feigeKilian_canonical_ordered_phase_slot_equiv
    {Q : Type*} [LinearOrder Q] {m : ℕ}
    (question : Fin m → Q) (phase : Finset (Fin m)) :
    Fin (feigeKilianCanonicalOrderedPhase question phase).length ≃ phase :=
  Equiv.ofBijective
    (feigeKilian_canonical_ordered_phase_slot_to_phase question phase)
    (feigeKilian_canonical_ordered_phase_slot_to_phase_bijective question phase)

theorem feigeKilian_canonical_ordered_phase_slot_equiv_apply
    {Q : Type*} [LinearOrder Q] {m : ℕ}
    (question : Fin m → Q) (phase : Finset (Fin m))
    (j : Fin (feigeKilianCanonicalOrderedPhase question phase).length) :
    ((feigeKilian_canonical_ordered_phase_slot_equiv question phase) j : Fin m) =
      (feigeKilianCanonicalOrderedPhase question phase).get j := by
  rfl

/-- The stage occupying visible slot `j` of the canonical order at seed `r`.  The number of slots
is `phase.card`, independent of the seed, although the stage at a slot depends on it. -/
noncomputable def feigeKilianCanonicalPhaseSlotIndex
    {Ω Q : Type*} [LinearOrder Q] {m : ℕ}
    (question : Ω → Fin m → Q) (phase : Finset (Fin m)) :
    Ω → Fin phase.card → Fin m :=
  fun r j =>
    ((feigeKilian_canonical_ordered_phase_slot_equiv (question r) phase)
      (Fin.cast (feigeKilian_canonical_ordered_phase_length (question r) phase).symm j) : Fin m)

/-- The question at visible slot `j` of the canonical order at seed `r`. -/
noncomputable def feigeKilianCanonicalPhaseSlotQuestion
    {Ω Q : Type*} [LinearOrder Q] {m : ℕ}
    (question : Ω → Fin m → Q) (phase : Finset (Fin m)) :
    Ω → Fin phase.card → Q :=
  fun r j => question r (feigeKilianCanonicalPhaseSlotIndex question phase r j)

theorem feigeKilian_canonical_phase_slot_index_injective
    {Ω Q : Type*} [LinearOrder Q]
    {m : ℕ} (question : Ω → Fin m → Q) (phase : Finset (Fin m)) (r : Ω) :
    Function.Injective (feigeKilianCanonicalPhaseSlotIndex question phase r) := by
  intro j₁ j₂ h
  let hlen := feigeKilian_canonical_ordered_phase_length (question r) phase
  let e := feigeKilian_canonical_ordered_phase_slot_equiv (question r) phase
  have heq : e (Fin.cast hlen.symm j₁) = e (Fin.cast hlen.symm j₂) := by
    apply Subtype.ext
    exact h
  have hcast : Fin.cast hlen.symm j₁ = Fin.cast hlen.symm j₂ :=
    e.injective heq
  apply Fin.ext
  simpa using congrArg Fin.val hcast

theorem feigeKilian_canonical_phase_slot_question_get
    {Ω X Y : Type*} [DecidableEq X] [DecidableEq Y]
    [LinearOrder (X ⊕ Y)] {m ell : ℕ}
    (question : Ω → Fin m → X ⊕ Y) (phase : Finset (Fin m))
    (r : Ω) (hphase : phase.card ≤ ell) (j : Fin phase.card) :
    let Z := FeigeKilianCleverQuestionSet.ofCanonicalPhase question phase r hphase
    Z.questions[j.1]'(by
      dsimp [Z, FeigeKilianCleverQuestionSet.ofCanonicalPhase]
      rw [List.length_map, feigeKilian_canonical_ordered_phase_length]
      exact j.isLt) =
      feigeKilianCanonicalPhaseSlotQuestion question phase r j := by
  dsimp [feigeKilianCanonicalPhaseSlotQuestion, feigeKilianCanonicalPhaseSlotIndex]
  let ordered := feigeKilianCanonicalOrderedPhase (question r) phase
  let hlen := feigeKilian_canonical_ordered_phase_length (question r) phase
  let j' : Fin ordered.length := Fin.cast hlen.symm j
  have hget := FeigeKilianCleverQuestionSet.question_getElem_eq_of_ordered_phase
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase question phase r hphase)
    question r ordered rfl j'
  have hslot := feigeKilian_canonical_ordered_phase_slot_equiv_apply
    (question r) phase j'
  rw [hslot]
  exact hget

theorem feigeKilian_canonical_phase_questions_eq_finRange_map_slot_question
    {Ω X Y : Type*} [DecidableEq X] [DecidableEq Y]
    [LinearOrder (X ⊕ Y)] {m ell : ℕ}
    (question : Ω → Fin m → X ⊕ Y) (phase : Finset (Fin m))
    (r : Ω) (hphase : phase.card ≤ ell) :
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase question phase r hphase).questions =
      (List.finRange phase.card).map
        (fun j => feigeKilianCanonicalPhaseSlotQuestion question phase r j) := by
  apply List.ext_getElem
  · simp [FeigeKilianCleverQuestionSet.ofCanonicalPhase,
      feigeKilian_canonical_ordered_phase_length]
  · intro i hi₁ hi₂
    let j : Fin phase.card := ⟨i, by simpa using hi₂⟩
    have hget := feigeKilian_canonical_phase_slot_question_get
      question phase r hphase j
    simpa [j, FeigeKilianCleverQuestionSet.ofCanonicalPhase,
      List.getElem_map] using hget

/-- The question at each global visible slot: slots of the first phase, then slots of the second,
in canonical order. -/
noncomputable def feigeKilianCanonicalVisibleQuestion
    {Ω X Y : Type*} [LinearOrder (X ⊕ Y)] {m : ℕ}
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m)) :
    Ω → Fin (phase₁.card + phase₂.card) → X ⊕ Y :=
  fun r i =>
    Fin.addCases
      (fun j => feigeKilianCanonicalPhaseSlotQuestion question phase₁ r j)
      (fun j => feigeKilianCanonicalPhaseSlotQuestion question phase₂ r j) i

/-- The stage occupying each global visible slot.  This map depends on the seed, because the
canonical order is applied to the questions at that seed. -/
noncomputable def feigeKilianCanonicalVisibleRawIndex
    {Ω Q : Type*} [LinearOrder Q] {m : ℕ}
    (question : Ω → Fin m → Q)
    (phase₁ phase₂ : Finset (Fin m)) :
    Ω → Fin (phase₁.card + phase₂.card) → Fin m :=
  fun r i =>
    Fin.addCases
      (fun j => feigeKilianCanonicalPhaseSlotIndex question phase₁ r j)
      (fun j => feigeKilianCanonicalPhaseSlotIndex question phase₂ r j) i

theorem feigeKilian_canonical_visible_raw_index_left
    {Ω Q : Type*} [LinearOrder Q] {m : ℕ}
    (question : Ω → Fin m → Q)
    (phase₁ phase₂ : Finset (Fin m)) (r : Ω) (j : Fin phase₁.card) :
    feigeKilianCanonicalVisibleRawIndex question phase₁ phase₂ r
        (Fin.castAdd phase₂.card j) =
      feigeKilianCanonicalPhaseSlotIndex question phase₁ r j := by
  simp [feigeKilianCanonicalVisibleRawIndex]

theorem feigeKilian_canonical_visible_raw_index_right
    {Ω Q : Type*} [LinearOrder Q] {m : ℕ}
    (question : Ω → Fin m → Q)
    (phase₁ phase₂ : Finset (Fin m)) (r : Ω) (j : Fin phase₂.card) :
    feigeKilianCanonicalVisibleRawIndex question phase₁ phase₂ r
        (Fin.natAdd phase₁.card j) =
      feigeKilianCanonicalPhaseSlotIndex question phase₂ r j := by
  simp [feigeKilianCanonicalVisibleRawIndex]

theorem feigeKilian_canonical_phase_slot_index_mem
    {Ω Q : Type*} [LinearOrder Q] {m : ℕ}
    (question : Ω → Fin m → Q) (phase : Finset (Fin m)) (r : Ω)
    (j : Fin phase.card) :
    feigeKilianCanonicalPhaseSlotIndex question phase r j ∈ phase := by
  change ((feigeKilian_canonical_ordered_phase_slot_equiv (question r) phase)
      (Fin.cast (feigeKilian_canonical_ordered_phase_length (question r) phase).symm j) : Fin m) ∈
        phase
  exact (feigeKilian_canonical_ordered_phase_slot_equiv (question r) phase
    (Fin.cast (feigeKilian_canonical_ordered_phase_length (question r) phase).symm j)).property

theorem feigeKilian_canonical_visible_raw_index_injective
    {Ω Q : Type*} [LinearOrder Q] {m : ℕ}
    (question : Ω → Fin m → Q)
    (phase₁ phase₂ : Finset (Fin m)) (r : Ω)
    (hdisjoint : Disjoint phase₁ phase₂) :
    Function.Injective (feigeKilianCanonicalVisibleRawIndex question phase₁ phase₂ r) := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro i j
    refine Fin.addCases ?_ ?_ j
    · intro j h
      have hslot :
          feigeKilianCanonicalPhaseSlotIndex question phase₁ r i =
            feigeKilianCanonicalPhaseSlotIndex question phase₁ r j := by
        simpa [feigeKilianCanonicalVisibleRawIndex] using h
      exact congrArg (Fin.castAdd phase₂.card)
        (feigeKilian_canonical_phase_slot_index_injective question phase₁ r hslot)
    · intro j h
      have hslot :
          feigeKilianCanonicalPhaseSlotIndex question phase₁ r i =
            feigeKilianCanonicalPhaseSlotIndex question phase₂ r j := by
        simpa [feigeKilianCanonicalVisibleRawIndex] using h
      have hmem₁ := feigeKilian_canonical_phase_slot_index_mem question phase₁ r i
      have hmem₂ := feigeKilian_canonical_phase_slot_index_mem question phase₂ r j
      have hmem : feigeKilianCanonicalPhaseSlotIndex question phase₁ r i ∈ phase₂ := by
        rw [hslot]
        exact hmem₂
      exact False.elim ((Finset.disjoint_left.mp hdisjoint) hmem₁ hmem)
  · intro i j
    refine Fin.addCases ?_ ?_ j
    · intro j h
      have hslot :
          feigeKilianCanonicalPhaseSlotIndex question phase₂ r i =
            feigeKilianCanonicalPhaseSlotIndex question phase₁ r j := by
        simpa [feigeKilianCanonicalVisibleRawIndex] using h
      have hmem₁ := feigeKilian_canonical_phase_slot_index_mem question phase₁ r j
      have hmem₂ := feigeKilian_canonical_phase_slot_index_mem question phase₂ r i
      have hmem : feigeKilianCanonicalPhaseSlotIndex question phase₂ r i ∈ phase₁ := by
        rw [hslot]
        exact hmem₁
      exact False.elim ((Finset.disjoint_left.mp hdisjoint) hmem hmem₂)
    · intro j h
      exact congrArg (Fin.natAdd phase₁.card)
        (feigeKilian_canonical_phase_slot_index_injective question phase₂ r
          (by simpa [feigeKilianCanonicalVisibleRawIndex] using h))

/-- The advice pattern on visible slots obtained by pulling back an advice pattern on stages along
an injective slot map.  The response coin and target are transported separately, in
`feigeKilian_advice_pattern_pullback_coin` and
`feigeKilian_advice_pattern_pullback_response_target`. -/
noncomputable def feigeKilianAdvicePatternPullback
    {n m K : ℕ} (e : Fin n → Fin m) (he : Function.Injective e)
    (A : AdvicePattern m K) : AdvicePattern n K :=
  { val := A.1.preimage e he.injOn
    property := by
      have hcard : (A.1.preimage e he.injOn).card ≤ A.1.card := by
        rw [Finset.card_preimage]
        exact Finset.card_filter_le A.1 (fun x => x ∈ Set.range e)
      exact hcard.trans A.2 }

/-- The announced stage corresponding to an announced visible slot of the pulled-back advice
pattern. -/
noncomputable def feigeKilianAdvicePatternPullbackIndex
    {n m K : ℕ} (e : Fin n → Fin m) (he : Function.Injective e)
    (A : AdvicePattern m K)
    (i : ↥(feigeKilianAdvicePatternPullback e he A).1) : ↥A.1 :=
  ⟨e i.1, (Finset.mem_preimage (s := A.1) (f := e) (hf := he.injOn)).mp i.2⟩

/-- A successful response-coin event survives the pullback of the advice pattern to visible slots.
The theorem also returns the equality of samplers, because the local response target uses the
canonical sampler attached to the pulled-back choice family. -/
theorem feigeKilian_advice_pattern_pullback_coin
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {n m K b : ℕ}
    (e : Fin n → Fin m) (he : Function.Injective e)
    (A : AdvicePattern m K)
    (choices : (↥A.1) → Finset (X × Y))
    (hchoices : ∀ i, (choices i).Nonempty)
    (sampler : (i : ↥A.1) → Fin b → ↥(choices i))
    (g : (i : ↥A.1) → Fin b)
    (target : (↥A.1) → Y)
    (hcoin : g ∈ feigeKilianSourceResponseCoinMatches A choices sampler target)
    (hsampler : sampler = feigeKilianSourceResponseCoinSampler A choices hchoices) :
    let A' := feigeKilianAdvicePatternPullback e he A
    let iOf : (↥A'.1) → ↥A.1 := feigeKilianAdvicePatternPullbackIndex e he A
    let choices' : (↥A'.1) → Finset (X × Y) := fun i => choices (iOf i)
    let hchoices' : ∀ i, (choices' i).Nonempty := fun i => hchoices (iOf i)
    let sampler' : (i : ↥A'.1) → Fin b → ↥(choices' i) :=
      fun i u => sampler (iOf i) u
    let target' : (↥A'.1) → Y := fun i => target (iOf i)
    let g' : (i : ↥A'.1) → Fin b := fun i => g (iOf i)
    g' ∈ feigeKilianSourceResponseCoinMatches A' choices' sampler' target' ∧
      sampler' = feigeKilianSourceResponseCoinSampler A' choices' hchoices' := by
  dsimp
  constructor
  · rw [feigeKilian_source_response_coin_matches_iff]
    intro i
    have hcoin' :=
      (feigeKilian_source_response_coin_matches_iff A choices sampler g target).mp hcoin
    exact hcoin' (feigeKilianAdvicePatternPullbackIndex e he A i)
  · funext i u
    rw [hsampler]
    rfl

theorem feigeKilian_canonical_visible_question_left
    {Ω X Y : Type*} [LinearOrder (X ⊕ Y)] {m : ℕ}
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m)) (r : Ω) (j : Fin phase₁.card) :
    feigeKilianCanonicalVisibleQuestion question phase₁ phase₂ r
        (Fin.castAdd phase₂.card j) =
      feigeKilianCanonicalPhaseSlotQuestion question phase₁ r j := by
  simp [feigeKilianCanonicalVisibleQuestion]

theorem feigeKilian_canonical_visible_question_right
    {Ω X Y : Type*} [LinearOrder (X ⊕ Y)] {m : ℕ}
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m)) (r : Ω) (j : Fin phase₂.card) :
    feigeKilianCanonicalVisibleQuestion question phase₁ phase₂ r
        (Fin.natAdd phase₁.card j) =
      feigeKilianCanonicalPhaseSlotQuestion question phase₂ r j := by
  simp [feigeKilianCanonicalVisibleQuestion]

theorem feigeKilian_canonical_visible_question_eq_raw_index
    {Ω X Y : Type*} [LinearOrder (X ⊕ Y)] {m : ℕ}
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m)) (r : Ω)
    (i : Fin (phase₁.card + phase₂.card)) :
    feigeKilianCanonicalVisibleQuestion question phase₁ phase₂ r i =
      question r (feigeKilianCanonicalVisibleRawIndex question phase₁ phase₂ r i) := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [feigeKilian_canonical_visible_question_left,
      feigeKilian_canonical_visible_raw_index_left]
    rfl
  · intro j
    rw [feigeKilian_canonical_visible_question_right,
      feigeKilian_canonical_visible_raw_index_right]
    rfl

/-- A response target on announced stages becomes a response target on announced visible slots
after the advice pattern is pulled back, by evaluating along the slot map. -/
theorem feigeKilian_advice_pattern_pullback_response_target
    {Ω X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {n m K : ℕ}
    (questionSlot : Ω → Fin n → X ⊕ Y)
    (question : Ω → Fin m → X ⊕ Y)
    (e : Fin n → Fin m) (he : Function.Injective e) (r : Ω)
    (A : AdvicePattern m K) (target : (↥A.1) → Y)
    (hquestion : ∀ j : Fin n, questionSlot r j = question r (e j))
    (hresponse : ∀ i : ↥A.1, question r i.1 = Sum.inr (target i))
    (i : ↥(feigeKilianAdvicePatternPullback e he A).1) :
    questionSlot r i.1 =
      Sum.inr (target (feigeKilianAdvicePatternPullbackIndex e he A i)) := by
  rw [hquestion]
  exact hresponse (feigeKilianAdvicePatternPullbackIndex e he A i)

/-- On a slot of the first phase, the pulled-back response choices are the choices of the first
prover's role.  The next lemma is the second-phase case. -/
theorem feigeKilian_advice_pattern_pullback_choice_eq_phase₁
    {Ω X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {n m K ell : ℕ}
    (S : Finset (X × Y)) (question : Ω → Fin m → X ⊕ Y) (r : Ω)
    (phase₁ phase₂ : Finset (Fin m))
    (Zresponse : FeigeKilianCleverQuestionSet X Y ell)
    (A : AdvicePattern m K)
    (choices : (↥A.1) → Finset (X × Y))
    (e : Fin n → Fin m) (he : Function.Injective e)
    (i : ↥(feigeKilianAdvicePatternPullback e he A).1) (j : Fin n)
    (hslot : j = i.1) (hphase : e j ∈ phase₁)
    (hchoicesDef : choices =
      feigeKilianSourceRunResponseChoices S
        (fun _ => feigeKilianSourceQuestionSet question phase₂ r)
        (fun _ => feigeKilianSourceQuestionSet question phase₁ r)
        phase₁ phase₂ r A)
    (hcarrier : Zresponse.carrier = feigeKilianSourceQuestionSet question phase₂ r) :
    choices (feigeKilianAdvicePatternPullbackIndex e he A i) =
      feigeKilianSourceResponseChoices S Zresponse.carrier := by
  have hi :
      (feigeKilianAdvicePatternPullbackIndex e he A i).1 = e j := by
    rw [hslot]
    rfl
  rw [hchoicesDef]
  have hmem :
      (feigeKilianAdvicePatternPullbackIndex e he A i).1 ∈ phase₁ := by
    rw [hi]
    exact hphase
  simp [feigeKilianSourceRunResponseChoices, hmem, hcarrier]

theorem feigeKilian_advice_pattern_pullback_choice_eq_phase₂
    {Ω X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {n m K ell : ℕ}
    (S : Finset (X × Y)) (question : Ω → Fin m → X ⊕ Y) (r : Ω)
    (phase₁ phase₂ : Finset (Fin m))
    (Zresponse : FeigeKilianCleverQuestionSet X Y ell)
    (A : AdvicePattern m K)
    (choices : (↥A.1) → Finset (X × Y))
    (e : Fin n → Fin m) (he : Function.Injective e)
    (i : ↥(feigeKilianAdvicePatternPullback e he A).1) (j : Fin n)
    (hslot : j = i.1) (hphase : e j ∈ phase₂)
    (hdisjoint : Disjoint phase₁ phase₂)
    (hchoicesDef : choices =
      feigeKilianSourceRunResponseChoices S
        (fun _ => feigeKilianSourceQuestionSet question phase₂ r)
        (fun _ => feigeKilianSourceQuestionSet question phase₁ r)
        phase₁ phase₂ r A)
    (hcarrier : Zresponse.carrier = feigeKilianSourceQuestionSet question phase₁ r) :
    choices (feigeKilianAdvicePatternPullbackIndex e he A i) =
      feigeKilianSourceResponseChoices S Zresponse.carrier := by
  have hi :
      (feigeKilianAdvicePatternPullbackIndex e he A i).1 = e j := by
    rw [hslot]
    rfl
  rw [hchoicesDef]
  have hmem :
      (feigeKilianAdvicePatternPullbackIndex e he A i).1 ∈ phase₂ := by
    rw [hi]
    exact hphase
  have hnot :
      (feigeKilianAdvicePatternPullbackIndex e he A i).1 ∉ phase₁ := by
    intro hmem₁
    exact (Finset.disjoint_left.mp hdisjoint) hmem₁ hmem
  simp [feigeKilianSourceRunResponseChoices, hmem, hnot, hcarrier]

theorem feigeKilian_canonical_phase_questions_eq_visible_left
    {Ω X Y : Type*} [DecidableEq X] [DecidableEq Y]
    [LinearOrder (X ⊕ Y)] {m ell : ℕ}
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m)) (r : Ω)
    (hphase₁ : phase₁.card ≤ ell) :
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase question phase₁ r hphase₁).questions =
      (List.finRange phase₁.card).map
        (fun j => feigeKilianCanonicalVisibleQuestion question phase₁ phase₂ r
          (Fin.castAdd phase₂.card j)) := by
  have hlist := feigeKilian_canonical_phase_questions_eq_finRange_map_slot_question
    question phase₁ r hphase₁
  simpa [feigeKilianCanonicalVisibleQuestion] using hlist

theorem feigeKilian_canonical_phase_questions_eq_visible_right
    {Ω X Y : Type*} [DecidableEq X] [DecidableEq Y]
    [LinearOrder (X ⊕ Y)] {m ell : ℕ}
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m)) (r : Ω)
    (hphase₂ : phase₂.card ≤ ell) :
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase question phase₂ r hphase₂).questions =
      (List.finRange phase₂.card).map
        (fun j => feigeKilianCanonicalVisibleQuestion question phase₁ phase₂ r
          (Fin.natAdd phase₁.card j)) := by
  have hlist := feigeKilian_canonical_phase_questions_eq_finRange_map_slot_question
    question phase₂ r hphase₂
  simpa [feigeKilianCanonicalVisibleQuestion] using hlist

/-- The visible slots of the first phase: the left summand of `Fin (n₁ + n₂)`.  The first phase is
the second prover's list, for which the first prover guesses the missing `Y`-question; the second
phase reverses the roles. -/
def feigeKilianVisiblePhaseOne (n₁ n₂ : ℕ) : Finset (Fin (n₁ + n₂)) :=
  (Finset.univ : Finset (Fin n₁)).image (Fin.castAdd n₂)

/-- The visible slots of the second phase: the right summand of `Fin (n₁ + n₂)`. -/
def feigeKilianVisiblePhaseTwo (n₁ n₂ : ℕ) : Finset (Fin (n₁ + n₂)) :=
  (Finset.univ : Finset (Fin n₂)).image (Fin.natAdd n₁)

/-- All visible slots in order: those of the first phase, then those of the second. -/
def feigeKilianVisibleIndices (n₁ n₂ : ℕ) : List (Fin (n₁ + n₂)) :=
  (List.finRange n₁).map (Fin.castAdd n₂) ++
    (List.finRange n₂).map (Fin.natAdd n₁)

theorem feigeKilian_visible_phase_one_toFinset (n₁ n₂ : ℕ) :
    ((List.finRange n₁).map (Fin.castAdd n₂)).toFinset =
      feigeKilianVisiblePhaseOne n₁ n₂ := by
  ext i
  constructor
  · intro hi
    simp only [List.mem_toFinset, List.mem_map] at hi
    rcases hi with ⟨j, hj, rfl⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, hji⟩
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, hji⟩

theorem feigeKilian_visible_phase_two_toFinset (n₁ n₂ : ℕ) :
    ((List.finRange n₂).map (Fin.natAdd n₁)).toFinset =
      feigeKilianVisiblePhaseTwo n₁ n₂ := by
  ext i
  constructor
  · intro hi
    simp only [List.mem_toFinset, List.mem_map] at hi
    rcases hi with ⟨j, hj, rfl⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, hji⟩
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, hji⟩

theorem feigeKilian_visible_indices_nodup (n₁ n₂ : ℕ) :
    (feigeKilianVisibleIndices n₁ n₂).Nodup := by
  rw [feigeKilianVisibleIndices, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact List.Nodup.map (Fin.castAdd_injective n₁ n₂) (List.nodup_finRange n₁)
  · exact List.Nodup.map (Fin.natAdd_injective n₂ n₁) (List.nodup_finRange n₂)
  · intro i hi₁ j hj₂ h
    rcases List.mem_map.mp hi₁ with ⟨i', hi₁, hleft⟩
    rcases List.mem_map.mp hj₂ with ⟨j', hj₂, hright⟩
    have hEq : Fin.castAdd n₂ i' = Fin.natAdd n₁ j' :=
      hleft.trans (h.trans hright.symm)
    have hval := congrArg Fin.val hEq
    change i'.val = n₁ + j'.val at hval
    omega

theorem feigeKilian_visible_phases_disjoint (n₁ n₂ : ℕ) :
    Disjoint (feigeKilianVisiblePhaseOne n₁ n₂)
      (feigeKilianVisiblePhaseTwo n₁ n₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rcases Finset.mem_image.mp hi₁ with ⟨j, -, hleft⟩
  rcases Finset.mem_image.mp hi₂ with ⟨k, -, hright⟩
  have hEq : Fin.castAdd n₂ j = Fin.natAdd n₁ k :=
    hleft.trans hright.symm
  have hval := congrArg Fin.val hEq
  change j.val = n₁ + k.val at hval
  omega

theorem feigeKilian_visible_phases_subset_indices (n₁ n₂ : ℕ) :
    feigeKilianVisiblePhaseOne n₁ n₂ ∪ feigeKilianVisiblePhaseTwo n₁ n₂ ⊆
      (feigeKilianVisibleIndices n₁ n₂).toFinset := by
  rw [feigeKilianVisibleIndices, List.toFinset_append,
    feigeKilian_visible_phase_one_toFinset, feigeKilian_visible_phase_two_toFinset]

/-- One stage of a prover's local process: the stage index, whether option 2 is announced there,
and the question value used at it. -/
structure FeigeKilianLocalStage (X Y : Type*) (m : ℕ) where
  index : Fin m
  announced : Bool
  value : X ⊕ Y

/-- Two local stages are compatible when they have the same index and announcement bit and, if
announced, the same value. -/
def feigeKilianLocalStageCompatible
    {X Y : Type*} {m : ℕ}
    (stage₁ stage₂ : FeigeKilianLocalStage X Y m) : Prop :=
  stage₁.index = stage₂.index ∧
    stage₁.announced = stage₂.announced ∧
      (stage₁.announced = true → stage₁.value = stage₂.value)

theorem feigeKilian_local_stage_compatible_symm
    {X Y : Type*} {m : ℕ}
    {stage₁ stage₂ : FeigeKilianLocalStage X Y m}
    (hcompatible : feigeKilianLocalStageCompatible stage₁ stage₂) :
    feigeKilianLocalStageCompatible stage₂ stage₁ := by
  rcases hcompatible with ⟨hindex, hannounced, hvalue⟩
  refine ⟨hindex.symm, hannounced.symm, ?_⟩
  intro ha₂
  have ha₁ : stage₁.announced = true := by
    rw [hannounced]
    exact ha₂
  exact (hvalue ha₁).symm

/-- Reindex a stage on visible slots to a stage on source coordinates along a slot map. -/
def feigeKilianLocalStageReindex
    {X Y : Type*} {n m : ℕ}
    (e : Fin n → Fin m) (stage : FeigeKilianLocalStage X Y n) :
    FeigeKilianLocalStage X Y m :=
  { index := e stage.index
    announced := stage.announced
    value := stage.value }

theorem feigeKilian_local_stage_compatible_reindex_iff
    {X Y : Type*} {n m : ℕ}
    (e : Fin n → Fin m) (hinjective : Function.Injective e)
    (stage₁ stage₂ : FeigeKilianLocalStage X Y n) :
    feigeKilianLocalStageCompatible
        (feigeKilianLocalStageReindex e stage₁)
        (feigeKilianLocalStageReindex e stage₂) ↔
      feigeKilianLocalStageCompatible stage₁ stage₂ := by
  unfold feigeKilianLocalStageReindex feigeKilianLocalStageCompatible
  constructor
  · rintro ⟨hindex, hannounced, hvalue⟩
    refine ⟨hinjective hindex, hannounced, ?_⟩
    exact hvalue
  · rintro ⟨hindex, hannounced, hvalue⟩
    refine ⟨congrArg e hindex, hannounced, ?_⟩
    exact hvalue

/-- The carrier after one local stage: at an announced stage, the seeds whose question at the stage
index is the stage's value. -/
def feigeKilianLocalStageNext
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    {m : ℕ} (question : Ω → Fin m → X ⊕ Y) (current : Finset Ω)
    (stage : FeigeKilianLocalStage X Y m) : Finset Ω :=
  if stage.announced = true then
    current.filter (fun r => question r stage.index = stage.value)
  else
    current

theorem feigeKilian_local_stage_next_eq_of_reindex
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [Nonempty Y] {n m : ℕ}
    (questionSlot : Ω → Fin n → X ⊕ Y)
    (questionRaw : Ω → Fin m → X ⊕ Y)
    (e : Fin n → Fin m)
    (hquestion : ∀ (r : Ω) (i : Fin n),
      questionSlot r i = questionRaw r (e i))
    (current : Finset Ω) (stage : FeigeKilianLocalStage X Y n) :
    feigeKilianLocalStageNext questionRaw current
        (feigeKilianLocalStageReindex e stage) =
      feigeKilianLocalStageNext questionSlot current stage := by
  by_cases ha : stage.announced = true
  · simp [feigeKilianLocalStageNext, feigeKilianLocalStageReindex, ha, hquestion]
  · simp [feigeKilianLocalStageNext, feigeKilianLocalStageReindex, ha]

theorem feigeKilian_heavy_top_eq_of_question_eq_at
    {Ω Y : Type*} [DecidableEq Ω] [DecidableEq Y] {m : ℕ}
    (current : Finset Ω) (q₁ q₂ : Ω → Fin m → Y) (i : Fin m)
    (k totalCard : ℕ) (h : ∀ r, q₁ r i = q₂ r i) :
    feigeKilianHeavyTop current q₁ i k totalCard =
      feigeKilianHeavyTop current q₂ i k totalCard := by
  have hsupport :
      feigeKilianConditionalSupport current q₁ i =
        feigeKilianConditionalSupport current q₂ i := by
    apply Finset.image_congr
    intro r hr
    exact h r
  have hfiber :
      ∀ y : Y,
        feigeKilianConditionalFiber current q₁ i y =
          feigeKilianConditionalFiber current q₂ i y := by
    intro y
    ext r
    simp only [feigeKilianConditionalFiber, Finset.mem_filter]
    constructor
    · intro hr
      exact ⟨hr.1, (h r).symm.trans hr.2⟩
    · intro hr
      exact ⟨hr.1, (h r).trans hr.2⟩
  unfold feigeKilianHeavyTop
  rw [hsupport]
  apply Finset.filter_congr
  intro y hy
  rw [hfiber y]

theorem feigeKilian_source_conditional_top_eq_of_question_eq_at
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq Y]
    [Nonempty Y] {m : ℕ}
    (current : Finset Ω) (q₁ q₂ : Ω → Fin m → X ⊕ Y) (i : Fin m)
    (k : ℕ) (h : ∀ r, q₁ r i = q₂ r i) :
    feigeKilianSourceConditionalTop current q₁ i k =
      feigeKilianSourceConditionalTop current q₂ i k := by
  have hcarrier :
      feigeKilianSourceYCarrier current q₁ i =
        feigeKilianSourceYCarrier current q₂ i := by
    ext r
    simp only [feigeKilianSourceYCarrier, Finset.mem_filter]
    constructor
    · rintro ⟨hr, y, hy⟩
      refine ⟨hr, y, ?_⟩
      exact (h r).symm.trans hy
    · rintro ⟨hr, y, hy⟩
      refine ⟨hr, y, ?_⟩
      exact (h r).trans hy
  have hY : ∀ r,
      feigeKilianSourceYQuestion q₁ r i =
        feigeKilianSourceYQuestion q₂ r i := by
    intro r
    change feigeKilianSourceYValue (q₁ r i) =
      feigeKilianSourceYValue (q₂ r i)
    rw [h r]
  unfold feigeKilianSourceConditionalTop
  rw [hcarrier]
  exact feigeKilian_heavy_top_eq_of_question_eq_at
    (feigeKilianSourceYCarrier current q₂ i)
    (feigeKilianSourceYQuestion q₁)
    (feigeKilianSourceYQuestion q₂) i k current.card hY

/-- The cover of a local stage: the singleton `{y}` at an announced stage with `Y`-question `y`,
and the conditional top set otherwise. -/
def feigeKilianLocalStageCover
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m : ℕ} (question : Ω → Fin m → X ⊕ Y) (k : ℕ) (current : Finset Ω)
    (stage : FeigeKilianLocalStage X Y m) : Finset Y :=
  let top := feigeKilianSourceConditionalTop current question stage.index k
  match stage.value with
  | Sum.inl _ => top
  | Sum.inr y => if stage.announced = true then {y} else top

theorem feigeKilian_local_stage_cover_eq_of_reindex
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [Nonempty Y] {n m : ℕ}
    (questionSlot : Ω → Fin n → X ⊕ Y)
    (questionRaw : Ω → Fin m → X ⊕ Y)
    (e : Fin n → Fin m)
    (hquestion : ∀ (r : Ω) (i : Fin n),
      questionSlot r i = questionRaw r (e i))
    (k : ℕ) (current : Finset Ω) (stage : FeigeKilianLocalStage X Y n) :
    feigeKilianLocalStageCover questionRaw k current
        (feigeKilianLocalStageReindex e stage) =
      feigeKilianLocalStageCover questionSlot k current stage := by
  have htop :
      feigeKilianSourceConditionalTop current
          (fun r j => questionRaw r (e j)) stage.index k =
        feigeKilianSourceConditionalTop current questionSlot stage.index k :=
    feigeKilian_source_conditional_top_eq_of_question_eq_at current
      (fun r j => questionRaw r (e j)) questionSlot stage.index k
      (fun r => (hquestion r stage.index).symm)
  have htop' :
      feigeKilianSourceConditionalTop current questionRaw (e stage.index) k =
        feigeKilianSourceConditionalTop current questionSlot stage.index k := by
    change feigeKilianSourceConditionalTop current
        (fun r j => questionRaw r (e j)) stage.index k =
      feigeKilianSourceConditionalTop current questionSlot stage.index k
    exact htop
  by_cases ha : stage.announced = true
  · cases hv : stage.value with
    | inl x =>
        simp only [feigeKilianLocalStageCover, feigeKilianLocalStageReindex, hv, ha]
        exact htop'
    | inr y =>
        simp [feigeKilianLocalStageCover, feigeKilianLocalStageReindex, ha, hv]
  · cases hv : stage.value with
    | inl x =>
        simp only [feigeKilianLocalStageCover, feigeKilianLocalStageReindex, hv, ha]
        exact htop'
    | inr y =>
        simp only [feigeKilianLocalStageCover, feigeKilianLocalStageReindex, hv, ha]
        exact htop'

theorem feigeKilian_local_stage_next_eq_of_compatible
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    {m : ℕ} (question : Ω → Fin m → X ⊕ Y) (current : Finset Ω)
    (stage₁ stage₂ : FeigeKilianLocalStage X Y m)
    (hcompatible : feigeKilianLocalStageCompatible stage₁ stage₂) :
    feigeKilianLocalStageNext question current stage₁ =
      feigeKilianLocalStageNext question current stage₂ := by
  rcases hcompatible with ⟨hindex, hannounced, hvalue⟩
  by_cases ha : stage₁.announced = true
  · have hvalue' := hvalue ha
    have ha₂ : stage₂.announced = true := by
      simpa [← hannounced] using ha
    simp [feigeKilianLocalStageNext, ha, ha₂, hindex, hvalue']
  · have ha₂ : stage₂.announced ≠ true := by
      simpa [← hannounced] using ha
    simp [feigeKilianLocalStageNext, ha, ha₂]

theorem feigeKilian_local_stage_cover_eq_of_compatible
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m : ℕ} (question : Ω → Fin m → X ⊕ Y) (k : ℕ) (current : Finset Ω)
    (stage₁ stage₂ : FeigeKilianLocalStage X Y m)
    (hcompatible : feigeKilianLocalStageCompatible stage₁ stage₂) :
    feigeKilianLocalStageCover question k current stage₁ =
      feigeKilianLocalStageCover question k current stage₂ := by
  rcases hcompatible with ⟨hindex, hannounced, hvalue⟩
  by_cases ha : stage₁.announced = true
  · have hvalue' := hvalue ha
    have hstage : stage₁ = stage₂ := by
      cases stage₁
      cases stage₂
      simp_all
    subst stage₂
    rfl
  · have ha₂ : stage₂.announced ≠ true := by
      simpa [← hannounced] using ha
    cases hv₁ : stage₁.value <;> cases hv₂ : stage₂.value <;>
      simp [feigeKilianLocalStageCover, hv₁, hv₂, ha, ha₂, hindex]

/-- The complete local cover: the union of the stage covers along a list of local stages, updating
the carrier at every stage. -/
def feigeKilianLocalStageCoverUnion
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m : ℕ} (question : Ω → Fin m → X ⊕ Y) (k : ℕ) :
    Finset Ω → List (FeigeKilianLocalStage X Y m) → Finset Y
  | _, [] => ∅
  | current, stage :: rest =>
      feigeKilianLocalStageCover question k current stage ∪
      feigeKilianLocalStageCoverUnion question k
          (feigeKilianLocalStageNext question current stage) rest

/-- A local stage at index `i` agrees with the public guess: it is announced exactly when
`i ∈ A`, and then its value is `target i`. -/
def feigeKilianLocalStageMatchesPublic
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {m K : ℕ} (A : AdvicePattern m K) (target : Fin m → Y)
    (i : Fin m) (stage : FeigeKilianLocalStage X Y m) : Prop :=
  stage.index = i ∧
    stage.announced = decide (i ∈ A.1) ∧
      (i ∈ A.1 → stage.value = Sum.inr (target i))

theorem feigeKilian_observed_stages_match_public_of_question_list
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    {m K : ℕ}
    (A : AdvicePattern m K) (target : Fin m → Y)
    (question : Ω → Fin m → X ⊕ Y) (r : Ω)
    (indices : List (Fin m)) (questions : List (X ⊕ Y))
    (hquestions : questions = indices.map (question r))
    (hresponse : ∀ i : ↥A.1, question r i.1 = Sum.inr (target i.1)) :
    List.Forall₂ (feigeKilianLocalStageMatchesPublic A target) indices
      ((indices.zip questions).map (fun iq =>
        { index := iq.1
          announced := decide (iq.1 ∈ A.1)
          value := iq.2 })) := by
  subst questions
  induction indices with
  | nil =>
      simp
  | cons i rest ih =>
      simp only [List.zip, List.map]
      constructor
      · unfold feigeKilianLocalStageMatchesPublic
        refine ⟨rfl, rfl, ?_⟩
        intro hi
        exact hresponse ⟨i, hi⟩
      · exact ih

theorem feigeKilian_local_stage_matches_public_of_compatible
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {m K : ℕ} (A : AdvicePattern m K) (target : Fin m → Y)
    (indices : List (Fin m))
    (stages₁ stages₂ : List (FeigeKilianLocalStage X Y m))
    (hcompat : List.Forall₂ feigeKilianLocalStageCompatible stages₁ stages₂)
    (hpublic : List.Forall₂
      (feigeKilianLocalStageMatchesPublic A target) indices stages₂) :
    List.Forall₂ (feigeKilianLocalStageMatchesPublic A target) indices stages₁ := by
  induction hcompat generalizing indices with
  | nil =>
      cases hpublic
      exact .nil
  | @cons stage₁ stage₂ rest₁ rest₂ hhead htail ih =>
      cases hpublic with
      | cons hpublicHead hpublicTail =>
          rcases hhead with ⟨hindex, hannounced, hvalue⟩
          rcases hpublicHead with ⟨hpublicIndex, hpublicAnnounced, hpublicValue⟩
          refine List.Forall₂.cons ?_ (ih _ hpublicTail)
          refine ⟨hindex.trans hpublicIndex, hannounced.trans hpublicAnnounced, ?_⟩
          intro hi
          have ha : stage₁.announced = true := by
            rw [hannounced, hpublicAnnounced]
            simp [hi]
          exact (hvalue ha).trans (hpublicValue hi)

theorem feigeKilian_local_stage_cover_union_eq_public
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [Nonempty Y] {m K : ℕ}
    (A : AdvicePattern m K) (question : Ω → Fin m → X ⊕ Y)
    (target : Fin m → Y) (k : ℕ) (current : Finset Ω)
    (indices : List (Fin m))
    (stages : List (FeigeKilianLocalStage X Y m))
    (hmatch : List.Forall₂ (feigeKilianLocalStageMatchesPublic A target) indices stages) :
    feigeKilianLocalStageCoverUnion question k current stages =
      feigeKilianSourcePublicStageCoverUnion A question target k current indices := by
  induction hmatch generalizing current with
  | nil =>
      rfl
  | @cons i stage restIndices restStages hhead htail ih =>
      rcases hhead with ⟨hindex, hannounced, hvalue⟩
      have hcover :
          feigeKilianLocalStageCover question k current stage =
            feigeKilianSourcePublicStageCover A question target k current i := by
        subst i
        by_cases hi : stage.index ∈ A.1
        · have ha : stage.announced = true := by simp [hannounced, hi]
          have hv := hvalue hi
          simp [feigeKilianLocalStageCover, feigeKilianSourcePublicStageCover,
            hi, ha, hv]
        · have ha : stage.announced ≠ true := by simp [hannounced, hi]
          cases hv : stage.value <;>
            simp [feigeKilianLocalStageCover, feigeKilianSourcePublicStageCover,
              hi, ha, hv]
      have hnext :
          feigeKilianLocalStageNext question current stage =
            feigeKilianSourcePublicRunNext A question target current i := by
        subst i
        by_cases hi : stage.index ∈ A.1
        · have ha : stage.announced = true := by simp [hannounced, hi]
          have hv := hvalue hi
          simp [feigeKilianLocalStageNext,
            feigeKilianSourcePublicRunNext, hi, ha, hv]
        · have ha : stage.announced ≠ true := by simp [hannounced, hi]
          simp [feigeKilianLocalStageNext,
            feigeKilianSourcePublicRunNext, hi, ha]
      change
        feigeKilianLocalStageCover question k current stage ∪
            feigeKilianLocalStageCoverUnion question k
              (feigeKilianLocalStageNext question current stage) restStages =
          feigeKilianSourcePublicStageCover A question target k current i ∪
            feigeKilianSourcePublicStageCoverUnion A question target k
              (feigeKilianSourcePublicRunNext A question target current i) restIndices
      rw [hcover, hnext]
      exact congrArg
        (fun C => feigeKilianSourcePublicStageCover A question target k current i ∪ C)
        (ih (current := feigeKilianSourcePublicRunNext A question target current i))

theorem feigeKilian_local_stage_cover_union_eq_of_reindex
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [Nonempty Y] {n m : ℕ}
    (questionSlot : Ω → Fin n → X ⊕ Y)
    (questionRaw : Ω → Fin m → X ⊕ Y)
    (e : Fin n → Fin m)
    (hquestion : ∀ (r : Ω) (i : Fin n),
      questionSlot r i = questionRaw r (e i))
    (k : ℕ) (current : Finset Ω)
    (stages : List (FeigeKilianLocalStage X Y n)) :
    feigeKilianLocalStageCoverUnion questionRaw k current
        (stages.map (feigeKilianLocalStageReindex e)) =
      feigeKilianLocalStageCoverUnion questionSlot k current stages := by
  induction stages generalizing current with
  | nil =>
      rfl
  | cons stage rest ih =>
      rw [List.map_cons]
      change feigeKilianLocalStageCover questionRaw k current
          (feigeKilianLocalStageReindex e stage) ∪
          feigeKilianLocalStageCoverUnion questionRaw k
            (feigeKilianLocalStageNext questionRaw current
              (feigeKilianLocalStageReindex e stage))
            (rest.map (feigeKilianLocalStageReindex e)) =
        feigeKilianLocalStageCover questionSlot k current stage ∪
          feigeKilianLocalStageCoverUnion questionSlot k
            (feigeKilianLocalStageNext questionSlot current stage) rest
      rw [feigeKilian_local_stage_cover_eq_of_reindex
        questionSlot questionRaw e hquestion k current stage]
      rw [feigeKilian_local_stage_next_eq_of_reindex
        questionSlot questionRaw e hquestion current stage]
      exact congrArg
        (fun C => feigeKilianLocalStageCover questionSlot k current stage ∪ C)
        (ih (current := feigeKilianLocalStageNext questionSlot current stage))

/-- Lists of pairwise compatible local stages give equal complete covers. -/
theorem feigeKilian_local_stage_cover_union_eq_of_compatible
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m : ℕ} (question : Ω → Fin m → X ⊕ Y) (k : ℕ) (current : Finset Ω)
    (stages₁ stages₂ : List (FeigeKilianLocalStage X Y m))
    (hcompatible : List.Forall₂ feigeKilianLocalStageCompatible stages₁ stages₂) :
    feigeKilianLocalStageCoverUnion question k current stages₁ =
      feigeKilianLocalStageCoverUnion question k current stages₂ := by
  induction hcompatible generalizing current with
  | nil => rfl
  | cons hhead htail ih =>
      have hcover := feigeKilian_local_stage_cover_eq_of_compatible
        question k current _ _ hhead
      have hnext := feigeKilian_local_stage_next_eq_of_compatible
        question current _ _ hhead
      change feigeKilianLocalStageCover question k current _ ∪
          feigeKilianLocalStageCoverUnion question k
            (feigeKilianLocalStageNext question current _) _ =
        feigeKilianLocalStageCover question k current _ ∪
          feigeKilianLocalStageCoverUnion question k
            (feigeKilianLocalStageNext question current _) _
      rw [hcover, hnext]
      exact congrArg (fun C => feigeKilianLocalStageCover question k current _ ∪ C)
        (ih (current := feigeKilianLocalStageNext question current _))

theorem feigeKilian_local_stage_cover_card_le
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m : ℕ} (question : Ω → Fin m → X ⊕ Y) (k : ℕ) (current : Finset Ω)
    (stage : FeigeKilianLocalStage X Y m) (hk : 0 < k) :
    (feigeKilianLocalStageCover question k current stage).card ≤ k := by
  have htop :
      (feigeKilianSourceConditionalTop current question stage.index k).card ≤ k := by
    by_cases hcurrent : current.Nonempty
    · exact feigeKilian_source_conditional_top_card_le current question stage.index k
        hcurrent hk
    · have hcurrent_empty : current = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hcurrent
      simp [feigeKilianSourceConditionalTop, feigeKilianHeavyTop,
        feigeKilianSourceYCarrier,
        feigeKilianConditionalFiber, hcurrent_empty]
  cases hvalue : stage.value with
  | inl x =>
      simpa [feigeKilianLocalStageCover, hvalue] using htop
  | inr y =>
      by_cases hannounced : stage.announced = true
      · simp [feigeKilianLocalStageCover, hvalue, hannounced,
          Nat.succ_le_iff.mpr hk]
      · simpa [feigeKilianLocalStageCover, hvalue, hannounced] using htop

theorem feigeKilian_local_stage_cover_union_card_le_length
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m : ℕ} (question : Ω → Fin m → X ⊕ Y) (k : ℕ) (current : Finset Ω)
    (stages : List (FeigeKilianLocalStage X Y m)) (hk : 0 < k) :
    (feigeKilianLocalStageCoverUnion question k current stages).card ≤ stages.length * k := by
  induction stages generalizing current with
  | nil => simp [feigeKilianLocalStageCoverUnion]
  | cons stage rest ih =>
      let next := feigeKilianLocalStageNext question current stage
      have hrest := ih (current := next)
      have hhead := feigeKilian_local_stage_cover_card_le question k current stage hk
      calc
        (feigeKilianLocalStageCoverUnion question k current (stage :: rest)).card ≤
            (feigeKilianLocalStageCover question k current stage).card +
              (feigeKilianLocalStageCoverUnion question k next rest).card := by
          simp [feigeKilianLocalStageCoverUnion]
          exact Finset.card_union_le _ _
        _ ≤ k + rest.length * k := Nat.add_le_add hhead hrest
        _ = (stage :: rest).length * k := by
          simp [Nat.add_mul, Nat.add_comm]

/-- The response target computed by a prover from its own response choices and the common coin.
An empty choice set falls back to `fallback`; a successful announced stage always has a nonempty
choice set, so the fallback never enters the matching event. -/
noncomputable def feigeKilianCleverLocalResponseTarget
    {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K b ell : ℕ} (S : Finset (X × Y))
    (Z : FeigeKilianCleverQuestionSet X Y ell) (A : AdvicePattern m K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y) : (i : ↥A.1) → Y :=
  fun i =>
    if hchoices : (feigeKilianSourceResponseChoices S Z.carrier).Nonempty then
      let choices : (↥A.1) → Finset (X × Y) :=
        fun _ => feigeKilianSourceResponseChoices S Z.carrier
      let hchoices' : ∀ j, (choices j).Nonempty := fun _ => hchoices
      feigeKilianSourceResponseCoinTarget A choices
        (feigeKilianSourceResponseCoinSampler A choices hchoices') g i
    else
      fallback

/-- The coin sampler of a choice family takes, at position `i`, the same `Y` value as the sampler of
the constant family `C` when `choices i = C`. -/
theorem feigeKilian_source_response_coin_sampler_value_eq_of_choice_eq
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {m K b : ℕ}
    (A : AdvicePattern m K)
    (choices : (↥A.1) → Finset (X × Y))
    (hchoices : ∀ i, (choices i).Nonempty)
    (C : Finset (X × Y)) (hC : C.Nonempty)
    (i : ↥A.1) (u : Fin b)
    (hi : choices i = C) :
    (feigeKilianSourceResponseCoinSampler A choices hchoices i u).1.2 =
      (feigeKilianSourceResponseCoinSampler A (fun _ => C) (fun _ => hC) i u).1.2 := by
  cases hi
  let h₁ : Nonempty (↥(choices i)) := ⟨⟨Classical.choose (hchoices i),
    Classical.choose_spec (hchoices i)⟩⟩
  let h₂ : Nonempty (↥(choices i)) := ⟨⟨Classical.choose hC,
    Classical.choose_spec hC⟩⟩
  change
    (@feigeKilianFiniteChoiceSampler (↥(choices i)) _ h₁ b u).1.2 =
      (@feigeKilianFiniteChoiceSampler (↥(choices i)) _ h₂ b u).1.2
  have hs :
      @feigeKilianFiniteChoiceSampler (↥(choices i)) _ h₁ b u =
        @feigeKilianFiniteChoiceSampler (↥(choices i)) _ h₂ b u := by
    apply (Fintype.equivFin (↥(choices i))).injective
    simp only [feigeKilianFiniteChoiceSampler, Equiv.apply_symm_apply]
  rw [hs]

/-- A successful common coin makes the local response target equal to the target at every announced
position whose choice set is the prover's local choice set. -/
theorem feigeKilian_clever_local_response_target_eq_of_coin
    {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K b ell : ℕ}
    (S : Finset (X × Y))
    (Z : FeigeKilianCleverQuestionSet X Y ell)
    (A : AdvicePattern m K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (choices : (↥A.1) → Finset (X × Y))
    (hchoices : ∀ i, (choices i).Nonempty)
    (sampler : (i : ↥A.1) → Fin b → ↥(choices i))
    (target : (i : ↥A.1) → Y)
    (hcoin : g ∈ feigeKilianSourceResponseCoinMatches A choices sampler target)
    (hsampler : sampler = feigeKilianSourceResponseCoinSampler A choices hchoices)
    (i : ↥A.1)
    (hchoice : choices i = feigeKilianSourceResponseChoices S Z.carrier) :
    feigeKilianCleverLocalResponseTarget S Z A g fallback i = target i := by
  have hlocal : (feigeKilianSourceResponseChoices S Z.carrier).Nonempty := by
    rw [← hchoice]
    exact hchoices i
  have hcoin' := (feigeKilian_source_response_coin_matches_iff
    A choices sampler g target).mp hcoin
  have hsample :
      (sampler i (g i)).1.2 =
        (feigeKilianSourceResponseCoinSampler A
          (fun _ => feigeKilianSourceResponseChoices S Z.carrier)
          (fun _ => hlocal) i (g i)).1.2 := by
    rw [hsampler]
    exact feigeKilian_source_response_coin_sampler_value_eq_of_choice_eq A choices hchoices
      (feigeKilianSourceResponseChoices S Z.carrier) hlocal i (g i) hchoice
  simp only [feigeKilianCleverLocalResponseTarget, dite_true, hlocal]
  change
    (feigeKilianSourceResponseCoinTarget A
      (fun _ => feigeKilianSourceResponseChoices S Z.carrier)
      (feigeKilianSourceResponseCoinSampler A
        (fun _ => feigeKilianSourceResponseChoices S Z.carrier)
        (fun _ => hlocal)) g i) = target i
  simp only [feigeKilianSourceResponseCoinTarget]
  rw [← hsample]
  exact hcoin' i

/-- The response stage of a prover at index `i`: announced exactly when `i ∈ A`, with the prover's
local response target as its `Y` value (and `fallback` at unannounced indices). -/
def feigeKilianCleverLocalResponseStage
    {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K b ell : ℕ} (S : Finset (X × Y))
    (Z : FeigeKilianCleverQuestionSet X Y ell) (A : AdvicePattern m K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y) (i : Fin m) :
    FeigeKilianLocalStage X Y m :=
  { index := i
    announced := decide (i ∈ A.1)
    value := Sum.inr (if hi : i ∈ A.1 then
      feigeKilianCleverLocalResponseTarget S Z A g fallback ⟨i, hi⟩
    else fallback) }

/-- The observed stage at index `i` with received question `q`, announced exactly when `i ∈ A`. -/
def feigeKilianCleverLocalObservedStage
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {m K : ℕ} (A : AdvicePattern m K) (i : Fin m) (q : X ⊕ Y) :
    FeigeKilianLocalStage X Y m :=
  { index := i
    announced := decide (i ∈ A.1)
    value := q }

/-- The first prover's local stages on visible slots: response stages on the first phase (the left
summand of `Fin (n₁ + n₂)`), then observed stages from its received questions on the second phase
(the right summand). -/
def feigeKilianCleverVisibleLocalStages₁
    {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {n₁ n₂ K b ell : ℕ}
    (S : Finset (X × Y)) (Z : FeigeKilianCleverQuestionSet X Y ell)
    (A : AdvicePattern (n₁ + n₂) K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y) :
    List (FeigeKilianLocalStage X Y (n₁ + n₂)) :=
  (List.finRange n₁).map (fun i =>
      feigeKilianCleverLocalResponseStage S Z A g fallback (Fin.castAdd n₂ i)) ++
    ((List.finRange n₂).zip Z.questions).map (fun iq =>
      feigeKilianCleverLocalObservedStage A (Fin.natAdd n₁ iq.1) iq.2)

/-- The second prover's local stages on visible slots: observed stages from its received questions
on the first phase, then response stages on the second phase. -/
def feigeKilianCleverVisibleLocalStages₂
    {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {n₁ n₂ K b ell : ℕ}
    (S : Finset (X × Y)) (Z : FeigeKilianCleverQuestionSet X Y ell)
    (A : AdvicePattern (n₁ + n₂) K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y) :
    List (FeigeKilianLocalStage X Y (n₁ + n₂)) :=
  ((List.finRange n₁).zip Z.questions).map (fun iq =>
      feigeKilianCleverLocalObservedStage A (Fin.castAdd n₂ iq.1) iq.2) ++
    (List.finRange n₂).map (fun i =>
      feigeKilianCleverLocalResponseStage S Z A g fallback (Fin.natAdd n₁ i))

/-- The first prover's local cover on visible slots: the complete local cover of
`feigeKilianCleverVisibleLocalStages₁`, starting from the initial carrier. -/
noncomputable def feigeKilianCleverVisibleLocalCover₁
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {n₁ n₂ K b ell : ℕ}
    (S : Finset (X × Y)) (initial : Finset Ω)
    (questionSlot : Ω → Fin (n₁ + n₂) → X ⊕ Y) (k : ℕ)
    (A : AdvicePattern (n₁ + n₂) K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y) :
    FeigeKilianCleverQuestionSet X Y ell → Finset Y :=
  fun Z => feigeKilianLocalStageCoverUnion questionSlot k initial
    (feigeKilianCleverVisibleLocalStages₁ S Z A g fallback)

/-- The second prover's local cover on visible slots: the complete local cover of
`feigeKilianCleverVisibleLocalStages₂`, starting from the initial carrier. -/
noncomputable def feigeKilianCleverVisibleLocalCover₂
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {n₁ n₂ K b ell : ℕ}
    (S : Finset (X × Y)) (initial : Finset Ω)
    (questionSlot : Ω → Fin (n₁ + n₂) → X ⊕ Y) (k : ℕ)
    (A : AdvicePattern (n₁ + n₂) K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y) :
    FeigeKilianCleverQuestionSet X Y ell → Finset Y :=
  fun Z => feigeKilianLocalStageCoverUnion questionSlot k initial
    (feigeKilianCleverVisibleLocalStages₂ S Z A g fallback)

/-- The paper's local compatibility step on one phase: under a successful coin, the response stages
of the guessing prover and the observed stages of the other prover are pairwise compatible.  The
response target is checked only at announced slots; the seed-dependent question map is used only
to identify the observed value at the actual seed. -/
theorem feigeKilian_clever_visible_response_observed_compatibility_of_coin
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {n m K b ell : ℕ}
    (S : Finset (X × Y))
    (questionSlot : Ω → Fin m → X ⊕ Y) (embed : Fin n → Fin m) (r : Ω)
    (A : AdvicePattern m K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (Zresponse Zobserved : FeigeKilianCleverQuestionSet X Y ell)
    (choices : (↥A.1) → Finset (X × Y))
    (hchoices : ∀ i, (choices i).Nonempty)
    (sampler : (i : ↥A.1) → Fin b → ↥(choices i))
    (target : (i : ↥A.1) → Y)
    (hcoin : g ∈ feigeKilianSourceResponseCoinMatches A choices sampler target)
    (hsampler : sampler = feigeKilianSourceResponseCoinSampler A choices hchoices)
    (hresponse : ∀ i : ↥A.1,
      questionSlot r i.1 = Sum.inr (target i))
    (hquestions : Zobserved.questions =
      (List.finRange n).map (fun j => questionSlot r (embed j)))
    (hchoice : ∀ (i : ↥A.1) (j : Fin n), embed j = i.1 →
      choices i = feigeKilianSourceResponseChoices S Zresponse.carrier) :
    List.Forall₂ feigeKilianLocalStageCompatible
      ((List.finRange n).map (fun j =>
        feigeKilianCleverLocalResponseStage S Zresponse A g fallback (embed j)))
      (((List.finRange n).zip Zobserved.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A (embed iq.1) iq.2)) := by
  have hfirst_of : ∀ (phase : List (Fin n)),
      List.Forall₂ feigeKilianLocalStageCompatible
        (phase.map (fun j =>
          feigeKilianCleverLocalResponseStage S Zresponse A g fallback (embed j)))
        ((phase.zip (phase.map (fun j => questionSlot r (embed j)))).map
          (fun iq => feigeKilianCleverLocalObservedStage A (embed iq.1) iq.2)) := by
    intro phase
    induction phase with
    | nil =>
        simp
    | cons i rest ih =>
        have hiA : embed i ∈ A.1 ∨ embed i ∉ A.1 :=
          Classical.em (embed i ∈ A.1)
        have hhead : feigeKilianLocalStageCompatible
            (feigeKilianCleverLocalResponseStage S Zresponse A g fallback (embed i))
            (feigeKilianCleverLocalObservedStage A (embed i)
              (questionSlot r (embed i))) := by
          unfold feigeKilianLocalStageCompatible
          refine ⟨rfl, ?_, ?_⟩
          · simp [feigeKilianCleverLocalResponseStage,
              feigeKilianCleverLocalObservedStage]
          · intro ha
            rcases hiA with hAi | hnotAi
            · have htarget := feigeKilian_clever_local_response_target_eq_of_coin
                S Zresponse A g fallback choices hchoices sampler target
                hcoin hsampler ⟨embed i, hAi⟩
                (hchoice ⟨embed i, hAi⟩ i rfl)
              have hv : Sum.inr
                  (feigeKilianCleverLocalResponseTarget S Zresponse A g fallback
                    ⟨embed i, hAi⟩) =
                    questionSlot r (embed i) := by
                rw [htarget, hresponse ⟨embed i, hAi⟩]
              change Sum.inr
                  (if hi : embed i ∈ A.1 then
                    feigeKilianCleverLocalResponseTarget S Zresponse A g fallback
                      ⟨embed i, hi⟩
                  else fallback) =
                questionSlot r (embed i)
              simpa [hAi] using hv
            · have hfalse :
                    (feigeKilianCleverLocalResponseStage S Zresponse A g fallback
                    (embed i)).announced = false := by
                simp [feigeKilianCleverLocalResponseStage, hnotAi]
              rw [hfalse] at ha
              cases ha
        exact List.Forall₂.cons hhead ih
  rw [hquestions]
  exact hfirst_of (List.finRange n)

theorem feigeKilian_clever_visible_local_cover₁_card_le
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {n₁ n₂ K b ell : ℕ}
    (S : Finset (X × Y)) (initial : Finset Ω)
    (questionSlot : Ω → Fin (n₁ + n₂) → X ⊕ Y) (k : ℕ)
    (A : AdvicePattern (n₁ + n₂) K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (Z : FeigeKilianCleverQuestionSet X Y ell)
    (hn₁ : n₁ ≤ ell) (hn₂ : n₂ ≤ ell) (hk : 0 < k) :
    (feigeKilianCleverVisibleLocalCover₁ S initial questionSlot k A g fallback Z).card ≤
      2 * ell * k := by
  have hstage := feigeKilian_local_stage_cover_union_card_le_length
    questionSlot k initial
      (feigeKilianCleverVisibleLocalStages₁ S Z A g fallback) hk
  have hlength :
      (feigeKilianCleverVisibleLocalStages₁ S Z A g fallback).length ≤ 2 * ell := by
    simp only [feigeKilianCleverVisibleLocalStages₁, List.length_append,
      List.length_map, List.length_finRange, List.length_zip]
    omega
  calc
    (feigeKilianCleverVisibleLocalCover₁ S initial questionSlot k A g fallback Z).card ≤
        (feigeKilianCleverVisibleLocalStages₁ S Z A g fallback).length * k := by
      simpa [feigeKilianCleverVisibleLocalCover₁] using hstage
    _ ≤ (2 * ell) * k := Nat.mul_le_mul_right k hlength
    _ = 2 * ell * k := by ring

theorem feigeKilian_clever_visible_local_cover₂_card_le
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {n₁ n₂ K b ell : ℕ}
    (S : Finset (X × Y)) (initial : Finset Ω)
    (questionSlot : Ω → Fin (n₁ + n₂) → X ⊕ Y) (k : ℕ)
    (A : AdvicePattern (n₁ + n₂) K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (Z : FeigeKilianCleverQuestionSet X Y ell)
    (hn₁ : n₁ ≤ ell) (hn₂ : n₂ ≤ ell) (hk : 0 < k) :
    (feigeKilianCleverVisibleLocalCover₂ S initial questionSlot k A g fallback Z).card ≤
      2 * ell * k := by
  have hstage := feigeKilian_local_stage_cover_union_card_le_length
    questionSlot k initial
      (feigeKilianCleverVisibleLocalStages₂ S Z A g fallback) hk
  have hlength :
      (feigeKilianCleverVisibleLocalStages₂ S Z A g fallback).length ≤ 2 * ell := by
    simp only [feigeKilianCleverVisibleLocalStages₂, List.length_append,
      List.length_map, List.length_finRange, List.length_zip]
    omega
  calc
    (feigeKilianCleverVisibleLocalCover₂ S initial questionSlot k A g fallback Z).card ≤
        (feigeKilianCleverVisibleLocalStages₂ S Z A g fallback).length * k := by
      simpa [feigeKilianCleverVisibleLocalCover₂] using hstage
    _ ≤ (2 * ell) * k := Nat.mul_le_mul_right k hlength
    _ = 2 * ell * k := by ring

theorem feigeKilian_clever_visible_local_covers_eq_of_matching
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {n₁ n₂ K b ell : ℕ}
    (S : Finset (X × Y)) (initial : Finset Ω)
    (questionSlot : Ω → Fin (n₁ + n₂) → X ⊕ Y) (k : ℕ)
    (A : AdvicePattern (n₁ + n₂) K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (Z₁ Z₂ : FeigeKilianCleverQuestionSet X Y ell)
    (hfirst : List.Forall₂ feigeKilianLocalStageCompatible
      ((List.finRange n₁).map (fun j =>
        feigeKilianCleverLocalResponseStage S Z₁ A g fallback (Fin.castAdd n₂ j)))
      (((List.finRange n₁).zip Z₂.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A (Fin.castAdd n₂ iq.1) iq.2)))
    (hsecond : List.Forall₂ feigeKilianLocalStageCompatible
      (((List.finRange n₂).zip Z₁.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A (Fin.natAdd n₁ iq.1) iq.2))
      ((List.finRange n₂).map (fun j =>
        feigeKilianCleverLocalResponseStage S Z₂ A g fallback (Fin.natAdd n₁ j)))) :
    feigeKilianCleverVisibleLocalCover₁ S initial questionSlot k A g fallback Z₁ =
      feigeKilianCleverVisibleLocalCover₂ S initial questionSlot k A g fallback Z₂ := by
  unfold feigeKilianCleverVisibleLocalCover₁ feigeKilianCleverVisibleLocalCover₂
  have hconcat : List.Forall₂ feigeKilianLocalStageCompatible
      (feigeKilianCleverVisibleLocalStages₁ S Z₁ A g fallback)
      (feigeKilianCleverVisibleLocalStages₂ S Z₂ A g fallback) := by
    have happend : ∀ {l₁ l₂ r₁ r₂ : List (FeigeKilianLocalStage X Y (n₁ + n₂))},
        List.Forall₂ feigeKilianLocalStageCompatible l₁ r₁ →
        List.Forall₂ feigeKilianLocalStageCompatible l₂ r₂ →
        List.Forall₂ feigeKilianLocalStageCompatible (l₁ ++ l₂) (r₁ ++ r₂) := by
      intro l₁ l₂ r₁ r₂ h₁ h₂
      induction h₁ generalizing l₂ r₂ with
      | nil => exact h₂
      | cons hhead htail ih => exact List.Forall₂.cons hhead (ih h₂)
    simpa only [feigeKilianCleverVisibleLocalStages₁,
      feigeKilianCleverVisibleLocalStages₂] using happend hfirst hsecond
  exact feigeKilian_local_stage_cover_union_eq_of_compatible
    questionSlot k initial _ _ hconcat

/-- The first prover's local stages along ordered phase lists of source coordinates: response
stages on `phase₁`, then observed stages from its received questions on `phase₂`. -/
def feigeKilianCleverLocalStages₁
    {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K b ell : ℕ} (S : Finset (X × Y))
    (Z : FeigeKilianCleverQuestionSet X Y ell) (A : AdvicePattern m K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (phase₁ phase₂ : List (Fin m)) : List (FeigeKilianLocalStage X Y m) :=
  phase₁.map (feigeKilianCleverLocalResponseStage S Z A g fallback) ++
    (phase₂.zip Z.questions).map (fun iq =>
      feigeKilianCleverLocalObservedStage A iq.1 iq.2)

/-- The second prover's local stages along ordered phase lists of source coordinates: observed
stages from its received questions on `phase₁`, then response stages on `phase₂`. -/
def feigeKilianCleverLocalStages₂
    {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K b ell : ℕ} (S : Finset (X × Y))
    (Z : FeigeKilianCleverQuestionSet X Y ell) (A : AdvicePattern m K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (phase₁ phase₂ : List (Fin m)) : List (FeigeKilianLocalStage X Y m) :=
  (phase₁.zip Z.questions).map (fun iq =>
      feigeKilianCleverLocalObservedStage A iq.1 iq.2) ++
    phase₂.map (feigeKilianCleverLocalResponseStage S Z A g fallback)

/-- The first prover's local cover: the complete local cover of `feigeKilianCleverLocalStages₁`,
starting from the initial carrier. -/
noncomputable def feigeKilianCleverLocalCover₁
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K b ell : ℕ} (S : Finset (X × Y)) (initial : Finset Ω)
    (question : Ω → Fin m → X ⊕ Y) (k : ℕ) (A : AdvicePattern m K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (phase₁ phase₂ : List (Fin m)) :
    FeigeKilianCleverQuestionSet X Y ell → Finset Y :=
  fun Z => feigeKilianLocalStageCoverUnion question k initial
    (feigeKilianCleverLocalStages₁ S Z A g fallback phase₁ phase₂)

/-- The second prover's local cover: the complete local cover of `feigeKilianCleverLocalStages₂`,
starting from the initial carrier. -/
noncomputable def feigeKilianCleverLocalCover₂
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K b ell : ℕ} (S : Finset (X × Y)) (initial : Finset Ω)
    (question : Ω → Fin m → X ⊕ Y) (k : ℕ) (A : AdvicePattern m K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (phase₁ phase₂ : List (Fin m)) :
    FeigeKilianCleverQuestionSet X Y ell → Finset Y :=
  fun Z => feigeKilianLocalStageCoverUnion question k initial
    (feigeKilianCleverLocalStages₂ S Z A g fallback phase₁ phase₂)

theorem feigeKilian_clever_local_cover₁_card_le
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K b ell : ℕ} (S : Finset (X × Y)) (initial : Finset Ω)
    (question : Ω → Fin m → X ⊕ Y) (k : ℕ) (A : AdvicePattern m K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (phase₁ phase₂ : List (Fin m)) (Z : FeigeKilianCleverQuestionSet X Y ell)
    (hphase₁ : phase₁.length ≤ ell) (hphase₂ : phase₂.length ≤ ell) (hk : 0 < k) :
    (feigeKilianCleverLocalCover₁ S initial question k A g fallback phase₁ phase₂ Z).card ≤
      2 * ell * k := by
  have hstage := feigeKilian_local_stage_cover_union_card_le_length
    question k initial
      (feigeKilianCleverLocalStages₁ S Z A g fallback phase₁ phase₂) hk
  have hzip : (phase₂.zip Z.questions).length ≤ phase₂.length := by
    rw [List.length_zip]
    exact Nat.min_le_left _ _
  have hlength :
      (feigeKilianCleverLocalStages₁ S Z A g fallback phase₁ phase₂).length ≤ 2 * ell := by
    simp only [feigeKilianCleverLocalStages₁, List.length_append, List.length_map]
    omega
  calc
    (feigeKilianCleverLocalCover₁ S initial question k A g fallback phase₁ phase₂ Z).card ≤
        (feigeKilianCleverLocalStages₁ S Z A g fallback phase₁ phase₂).length * k := by
      simpa [feigeKilianCleverLocalCover₁] using hstage
    _ ≤ (2 * ell) * k := Nat.mul_le_mul_right k hlength
    _ = 2 * ell * k := by ring

theorem feigeKilian_clever_local_cover₂_card_le
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K b ell : ℕ} (S : Finset (X × Y)) (initial : Finset Ω)
    (question : Ω → Fin m → X ⊕ Y) (k : ℕ) (A : AdvicePattern m K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (phase₁ phase₂ : List (Fin m)) (Z : FeigeKilianCleverQuestionSet X Y ell)
    (hphase₁ : phase₁.length ≤ ell) (hphase₂ : phase₂.length ≤ ell) (hk : 0 < k) :
    (feigeKilianCleverLocalCover₂ S initial question k A g fallback phase₁ phase₂ Z).card ≤
      2 * ell * k := by
  have hstage := feigeKilian_local_stage_cover_union_card_le_length
    question k initial
      (feigeKilianCleverLocalStages₂ S Z A g fallback phase₁ phase₂) hk
  have hzip : (phase₁.zip Z.questions).length ≤ phase₁.length := by
    rw [List.length_zip]
    exact Nat.min_le_left _ _
  have hlength :
      (feigeKilianCleverLocalStages₂ S Z A g fallback phase₁ phase₂).length ≤ 2 * ell := by
    simp only [feigeKilianCleverLocalStages₂, List.length_append, List.length_map]
    omega
  calc
    (feigeKilianCleverLocalCover₂ S initial question k A g fallback phase₁ phase₂ Z).card ≤
        (feigeKilianCleverLocalStages₂ S Z A g fallback phase₁ phase₂).length * k := by
      simpa [feigeKilianCleverLocalCover₂] using hstage
    _ ≤ (2 * ell) * k := Nat.mul_le_mul_right k hlength
    _ = 2 * ell * k := by ring

/-- The two provers' local covers are equal on a matching seed.  The two hypotheses are the paper's
two successful response alignments: on the first phase, prover 1's response-coin value is prover
2's received question; on the second phase, prover 2's response-coin value is prover 1's received
question. -/
theorem feigeKilian_clever_local_covers_eq_of_matching
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K b ell : ℕ} (S : Finset (X × Y)) (initial : Finset Ω)
    (question : Ω → Fin m → X ⊕ Y) (k : ℕ) (A : AdvicePattern m K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (phase₁ phase₂ : List (Fin m))
    (Z₁ Z₂ : FeigeKilianCleverQuestionSet X Y ell)
    (hfirst : List.Forall₂ feigeKilianLocalStageCompatible
      (phase₁.map (feigeKilianCleverLocalResponseStage S Z₁ A g fallback))
      ((phase₁.zip Z₂.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A iq.1 iq.2)))
    (hsecond : List.Forall₂ feigeKilianLocalStageCompatible
      ((phase₂.zip Z₁.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A iq.1 iq.2))
      (phase₂.map (feigeKilianCleverLocalResponseStage S Z₂ A g fallback))) :
    feigeKilianCleverLocalCover₁ S initial question k A g fallback phase₁ phase₂ Z₁ =
      feigeKilianCleverLocalCover₂ S initial question k A g fallback phase₁ phase₂ Z₂ := by
  unfold feigeKilianCleverLocalCover₁ feigeKilianCleverLocalCover₂
  have hconcat : List.Forall₂ feigeKilianLocalStageCompatible
      (feigeKilianCleverLocalStages₁ S Z₁ A g fallback phase₁ phase₂)
      (feigeKilianCleverLocalStages₂ S Z₂ A g fallback phase₁ phase₂) := by
    have happend : ∀ {l₁ l₂ r₁ r₂ : List (FeigeKilianLocalStage X Y m)},
        List.Forall₂ feigeKilianLocalStageCompatible l₁ r₁ →
        List.Forall₂ feigeKilianLocalStageCompatible l₂ r₂ →
        List.Forall₂ feigeKilianLocalStageCompatible (l₁ ++ l₂) (r₁ ++ r₂) := by
      intro l₁ l₂ r₁ r₂ h₁ h₂
      induction h₁ generalizing l₂ r₂ with
      | nil => exact h₂
      | cons hhead htail ih => exact List.Forall₂.cons hhead (ih h₂)
    simpa only [feigeKilianCleverLocalStages₁, feigeKilianCleverLocalStages₂] using
      happend hfirst hsecond
  exact feigeKilian_local_stage_cover_union_eq_of_compatible
    question k initial _ _ hconcat

/-- A successful common response coin makes the two provers' ordered stage lists pairwise
compatible, as needed for the equality of local covers.  The two choice families remain
role-specific; only on the phase where a role announces a response is its choice family identified
with its local response choices. -/
theorem feigeKilian_clever_local_process_forall2_of_coin
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K b ell : ℕ}
    (S : Finset (X × Y)) (question : Ω → Fin m → X ⊕ Y) (r : Ω)
    (A : AdvicePattern m K) (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (phase₁ phase₂ : List (Fin m))
    (Z₁ Z₂ : FeigeKilianCleverQuestionSet X Y ell)
    (choices₁ choices₂ : (↥A.1) → Finset (X × Y))
    (hchoices₁ : ∀ i, (choices₁ i).Nonempty)
    (hchoices₂ : ∀ i, (choices₂ i).Nonempty)
    (sampler₁ : (i : ↥A.1) → Fin b → ↥(choices₁ i))
    (sampler₂ : (i : ↥A.1) → Fin b → ↥(choices₂ i))
    (target : (i : ↥A.1) → Y)
    (hcoin₁ : g ∈ feigeKilianSourceResponseCoinMatches A choices₁ sampler₁ target)
    (hcoin₂ : g ∈ feigeKilianSourceResponseCoinMatches A choices₂ sampler₂ target)
    (hsampler₁ :
      sampler₁ = feigeKilianSourceResponseCoinSampler A choices₁ hchoices₁)
    (hsampler₂ :
      sampler₂ = feigeKilianSourceResponseCoinSampler A choices₂ hchoices₂)
    (hresponse : ∀ i : ↥A.1, question r i.1 = Sum.inr (target i))
    (hZ₁ : Z₁.questions = phase₂.map (question r))
    (hZ₂ : Z₂.questions = phase₁.map (question r))
    (hchoice₁ : ∀ i : ↥A.1, i.1 ∈ phase₁ →
      choices₁ i = feigeKilianSourceResponseChoices S Z₁.carrier)
    (hchoice₂ : ∀ i : ↥A.1, i.1 ∈ phase₂ →
      choices₂ i = feigeKilianSourceResponseChoices S Z₂.carrier) :
    List.Forall₂ feigeKilianLocalStageCompatible
      (phase₁.map (feigeKilianCleverLocalResponseStage S Z₁ A g fallback))
      ((phase₁.zip Z₂.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A iq.1 iq.2)) ∧
    List.Forall₂ feigeKilianLocalStageCompatible
      ((phase₂.zip Z₁.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A iq.1 iq.2))
      (phase₂.map (feigeKilianCleverLocalResponseStage S Z₂ A g fallback)) := by
  have hfirst_of : ∀ (phase : List (Fin m)),
      (∀ i : ↥A.1, i.1 ∈ phase →
        choices₁ i = feigeKilianSourceResponseChoices S Z₁.carrier) →
      List.Forall₂ feigeKilianLocalStageCompatible
        (phase.map (feigeKilianCleverLocalResponseStage S Z₁ A g fallback))
        ((phase.zip (phase.map (question r))).map (fun iq =>
          feigeKilianCleverLocalObservedStage A iq.1 iq.2)) := by
    intro phase
    induction phase with
    | nil =>
        intro hchoice
        simp
    | cons i rest ih =>
        intro hchoice
        have hiA : i ∈ A.1 ∨ i ∉ A.1 := Classical.em (i ∈ A.1)
        have hhead : feigeKilianLocalStageCompatible
            (feigeKilianCleverLocalResponseStage S Z₁ A g fallback i)
            (feigeKilianCleverLocalObservedStage A i (question r i)) := by
          unfold feigeKilianLocalStageCompatible
          refine ⟨rfl, ?_, ?_⟩
          · simp [feigeKilianCleverLocalResponseStage,
              feigeKilianCleverLocalObservedStage]
          · intro ha
            rcases hiA with hAi | hAi
            · have htarget := feigeKilian_clever_local_response_target_eq_of_coin
                S Z₁ A g fallback choices₁ hchoices₁ sampler₁ target
                hcoin₁ hsampler₁ ⟨i, hAi⟩ (hchoice ⟨i, hAi⟩ (by simp))
              have hv : Sum.inr
                  (feigeKilianCleverLocalResponseTarget S Z₁ A g fallback ⟨i, hAi⟩) =
                    question r i := by
                rw [htarget, hresponse ⟨i, hAi⟩]
              simpa [feigeKilianCleverLocalResponseStage,
                feigeKilianCleverLocalObservedStage, hAi] using hv
            · simp [feigeKilianCleverLocalResponseStage, hAi] at ha
        have htail := ih (fun j hj => hchoice j (by simp [hj]))
        exact List.Forall₂.cons hhead htail
  have hsecond_of : ∀ (phase : List (Fin m)),
      (∀ i : ↥A.1, i.1 ∈ phase →
        choices₂ i = feigeKilianSourceResponseChoices S Z₂.carrier) →
      List.Forall₂ feigeKilianLocalStageCompatible
        ((phase.zip (phase.map (question r))).map (fun iq =>
          feigeKilianCleverLocalObservedStage A iq.1 iq.2))
        (phase.map (feigeKilianCleverLocalResponseStage S Z₂ A g fallback)) := by
    intro phase
    induction phase with
    | nil =>
        intro hchoice
        simp
    | cons i rest ih =>
        intro hchoice
        have hiA : i ∈ A.1 ∨ i ∉ A.1 := Classical.em (i ∈ A.1)
        have hhead : feigeKilianLocalStageCompatible
            (feigeKilianCleverLocalObservedStage A i (question r i))
            (feigeKilianCleverLocalResponseStage S Z₂ A g fallback i) := by
          unfold feigeKilianLocalStageCompatible
          refine ⟨rfl, ?_, ?_⟩
          · simp [feigeKilianCleverLocalResponseStage,
              feigeKilianCleverLocalObservedStage]
          · intro ha
            rcases hiA with hAi | hAi
            · have htarget := feigeKilian_clever_local_response_target_eq_of_coin
                S Z₂ A g fallback choices₂ hchoices₂ sampler₂ target
                hcoin₂ hsampler₂ ⟨i, hAi⟩ (hchoice ⟨i, hAi⟩ (by simp))
              have hv : question r i =
                  Sum.inr
                    (feigeKilianCleverLocalResponseTarget S Z₂ A g fallback ⟨i, hAi⟩) := by
                rw [hresponse ⟨i, hAi⟩, htarget]
              simpa [feigeKilianCleverLocalResponseStage,
                feigeKilianCleverLocalObservedStage, hAi] using hv
            · simp [feigeKilianCleverLocalObservedStage, hAi] at ha
        have htail := ih (fun j hj => hchoice j (by simp [hj]))
        exact List.Forall₂.cons hhead htail
  constructor
  · rw [hZ₂]
    exact hfirst_of phase₁ hchoice₁
  · rw [hZ₁]
    exact hsecond_of phase₂ hchoice₂

/-- The role-specific response choices of the paper's run instantiate the ordered local process.
The phase lists are kept as occurrence orders, while their carriers are identified with the
phase question sets by
`FeigeKilianCleverQuestionSet.carrier_eq_source_question_set_of_ordered_phase`. -/
theorem feigeKilian_clever_local_process_of_source_coin
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K b ell : ℕ}
    (S : Finset (X × Y)) (question : Ω → Fin m → X ⊕ Y) (r : Ω)
    (A : AdvicePattern m K) (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (phase₁ phase₂ : Finset (Fin m))
    (orderedPhase₁ orderedPhase₂ : List (Fin m))
    (Z₁ Z₂ : FeigeKilianCleverQuestionSet X Y ell)
    (choices : (↥A.1) → Finset (X × Y))
    (hchoices : ∀ i, (choices i).Nonempty)
    (sampler : (i : ↥A.1) → Fin b → ↥(choices i))
    (target : (i : ↥A.1) → Y)
    (hcoin : g ∈ feigeKilianSourceResponseCoinMatches A choices sampler target)
    (hsampler : sampler = feigeKilianSourceResponseCoinSampler A choices hchoices)
    (hresponse : ∀ i : ↥A.1, question r i.1 = Sum.inr (target i))
    (hdisjoint : Disjoint phase₁ phase₂)
    (hordered₁ : orderedPhase₁.toFinset = phase₁)
    (hordered₂ : orderedPhase₂.toFinset = phase₂)
    (hZ₁ : Z₁.questions = orderedPhase₂.map (question r))
    (hZ₂ : Z₂.questions = orderedPhase₁.map (question r))
    (hchoicesDef : choices =
      feigeKilianSourceRunResponseChoices S
        (fun _ => feigeKilianSourceQuestionSet question phase₂ r)
    (fun _ => feigeKilianSourceQuestionSet question phase₁ r)
        phase₁ phase₂ r A) :
    List.Forall₂ feigeKilianLocalStageCompatible
      (orderedPhase₁.map (feigeKilianCleverLocalResponseStage S Z₁ A g fallback))
      ((orderedPhase₁.zip Z₂.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A iq.1 iq.2)) ∧
    List.Forall₂ feigeKilianLocalStageCompatible
      ((orderedPhase₂.zip Z₁.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A iq.1 iq.2))
      (orderedPhase₂.map (feigeKilianCleverLocalResponseStage S Z₂ A g fallback)) := by
  have hcarrier₁ :=
    FeigeKilianCleverQuestionSet.carrier_eq_source_question_set_of_ordered_phase
      Z₁ question phase₂ orderedPhase₂ r hordered₂ hZ₁
  have hcarrier₂ :=
    FeigeKilianCleverQuestionSet.carrier_eq_source_question_set_of_ordered_phase
      Z₂ question phase₁ orderedPhase₁ r hordered₁ hZ₂
  have hchoice₁ : ∀ i : ↥A.1, i.1 ∈ orderedPhase₁ →
      choices i = feigeKilianSourceResponseChoices S Z₁.carrier := by
    intro i hi
    have hi' : i.1 ∈ phase₁ := by
      rw [← hordered₁]
      exact List.mem_toFinset.mpr hi
    rw [hchoicesDef]
    simp [feigeKilianSourceRunResponseChoices, hi', hcarrier₁]
  have hchoice₂ : ∀ i : ↥A.1, i.1 ∈ orderedPhase₂ →
      choices i = feigeKilianSourceResponseChoices S Z₂.carrier := by
    intro i hi
    have hi' : i.1 ∈ phase₂ := by
      rw [← hordered₂]
      exact List.mem_toFinset.mpr hi
    have hi₁ : i.1 ∉ phase₁ :=
      (Finset.disjoint_left.mp hdisjoint.symm) hi'
    rw [hchoicesDef]
    simp [feigeKilianSourceRunResponseChoices, hi₁, hi', hcarrier₂]
  exact feigeKilian_clever_local_process_forall2_of_coin
    S question r A g fallback orderedPhase₁ orderedPhase₂ Z₁ Z₂
    choices choices hchoices hchoices sampler sampler target hcoin hcoin hsampler hsampler
    hresponse hZ₁ hZ₂ hchoice₁ hchoice₂

/-- The local process of `feigeKilian_clever_local_process_of_source_coin`, instantiated with the
canonical phase order and the corresponding ordered question sets. -/
theorem feigeKilian_clever_local_process_of_canonical_source_coin
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [LinearOrder (X ⊕ Y)] [Nonempty Y]
    {m K b ell : ℕ}
    (S : Finset (X × Y)) (question : Ω → Fin m → X ⊕ Y) (r : Ω)
    (A : AdvicePattern m K) (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (phase₁ phase₂ : Finset (Fin m))
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (choices : (↥A.1) → Finset (X × Y))
    (hchoices : ∀ i, (choices i).Nonempty)
    (sampler : (i : ↥A.1) → Fin b → ↥(choices i))
    (target : (i : ↥A.1) → Y)
    (hcoin : g ∈ feigeKilianSourceResponseCoinMatches A choices sampler target)
    (hsampler : sampler = feigeKilianSourceResponseCoinSampler A choices hchoices)
    (hresponse : ∀ i : ↥A.1, question r i.1 = Sum.inr (target i))
    (hdisjoint : Disjoint phase₁ phase₂)
    (hchoicesDef : choices =
      feigeKilianSourceRunResponseChoices S
        (fun _ => feigeKilianSourceQuestionSet question phase₂ r)
        (fun _ => feigeKilianSourceQuestionSet question phase₁ r)
        phase₁ phase₂ r A) :
    let orderedPhase₁ := feigeKilianCanonicalOrderedPhase (question r) phase₁
    let orderedPhase₂ := feigeKilianCanonicalOrderedPhase (question r) phase₂
    let Z₁ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₂ r hphase₂
    let Z₂ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₁ r hphase₁
    List.Forall₂ feigeKilianLocalStageCompatible
      (orderedPhase₁.map (feigeKilianCleverLocalResponseStage S Z₁ A g fallback))
      ((orderedPhase₁.zip Z₂.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A iq.1 iq.2)) ∧
    List.Forall₂ feigeKilianLocalStageCompatible
      ((orderedPhase₂.zip Z₁.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A iq.1 iq.2))
      (orderedPhase₂.map (feigeKilianCleverLocalResponseStage S Z₂ A g fallback)) := by
  dsimp
  exact feigeKilian_clever_local_process_of_source_coin
    S question r A g fallback phase₁ phase₂
    (feigeKilianCanonicalOrderedPhase (question r) phase₁)
    (feigeKilianCanonicalOrderedPhase (question r) phase₂)
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase question phase₂ r hphase₂)
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase question phase₁ r hphase₁)
    choices hchoices sampler target hcoin hsampler hresponse hdisjoint
    (feigeKilian_canonical_ordered_phase_toFinset (question r) phase₁)
    (feigeKilian_canonical_ordered_phase_toFinset (question r) phase₂)
    rfl rfl hchoicesDef


/-- A clever-verifier strategy: for each prover, a map from its received ordered question set to a
pair of answer maps `(X → A) × (Y → B)`. -/
structure FeigeKilianCleverStrategy
    (X Y A B : Type*) (ell : ℕ) where
  prover₁ : FeigeKilianCleverQuestionSet X Y ell → (X → A) × (Y → B)
  prover₂ : FeigeKilianCleverQuestionSet X Y ell → (X → A) × (Y → B)

/-- Acceptance of a pair of local clever-verifier prover strategies on two received sets. -/
def feigeKilianCleverVerifierAccepts
    {X Y A B : Type*} [DecidableEq X] [DecidableEq Y]
    {ell : ℕ} (S : Finset (X × Y))
    (accept : X → Y → A → B → Prop)
    (strategy : FeigeKilianCleverStrategy X Y A B ell)
    (Z₁ Z₂ : FeigeKilianCleverQuestionSet X Y ell) : Prop :=
  ∀ ⦃p : X × Y⦄, p ∈ S →
    ((Sum.inl p.1 ∈ Z₁.carrier ∧ Sum.inr p.2 ∈ Z₂.carrier) →
      accept p.1 p.2
        ((strategy.prover₁ Z₁).1 p.1) ((strategy.prover₂ Z₂).2 p.2)) ∧
    ((Sum.inl p.1 ∈ Z₂.carrier ∧ Sum.inr p.2 ∈ Z₁.carrier) →
      accept p.1 p.2
        ((strategy.prover₂ Z₂).1 p.1) ((strategy.prover₁ Z₁).2 p.2))

/-- The edges from a received question set to a fixed partial `Y`-answer carrier. -/
def feigeKilianYExtensionCarrier
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y)) (Z : Finset (X ⊕ Y)) (C_Y : Finset Y) :
    Finset (X × Y) :=
  S.filter (fun p => Sum.inl p.1 ∈ Z ∧ p.2 ∈ C_Y)

/-- The one-prover extension carrier has at most `d * ell` edges. -/
theorem feigeKilian_y_extension_carrier_card_le
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y)) (Z : Finset (X ⊕ Y)) (C_Y : Finset Y)
    (d ell : ℕ)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hZ : Z.card ≤ ell) :
    (feigeKilianYExtensionCarrier S Z C_Y).card ≤ d * ell := by
  let fiber : (X ⊕ Y) → Finset (X × Y) := fun q =>
    match q with
    | Sum.inl x => S.filter (fun p => p.1 = x)
    | Sum.inr _ => ∅
  have hfilter :
      feigeKilianYExtensionCarrier S Z C_Y ⊆
        S.filter (fun p => Sum.inl p.1 ∈ Z) := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2.1⟩
  have hcover :
      S.filter (fun p => Sum.inl p.1 ∈ Z) ⊆ Z.biUnion fiber := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    apply Finset.mem_biUnion.mpr
    refine ⟨Sum.inl p.1, hp'.2, ?_⟩
    exact Finset.mem_filter.mpr ⟨hp'.1, rfl⟩
  have hcard : (Z.biUnion fiber).card ≤ ∑ q ∈ Z, (fiber q).card := by
    simpa using (Finset.card_biUnion_le (s := Z) (t := fiber))
  have hfiber : ∀ q, (fiber q).card ≤ d := by
    intro q
    cases q with
    | inl x => exact hdegree x
    | inr y => simp [fiber]
  calc
    (feigeKilianYExtensionCarrier S Z C_Y).card ≤
        (S.filter (fun p => Sum.inl p.1 ∈ Z)).card := Finset.card_le_card hfilter
    _ ≤ (Z.biUnion fiber).card := Finset.card_le_card hcover
    _ ≤ ∑ q ∈ Z, (fiber q).card := hcard
    _ ≤ ∑ q ∈ Z, d := by
      apply Finset.sum_le_sum
      intro q hq
      exact hfiber q
    _ = Z.card * d := by simp
    _ ≤ ell * d := Nat.mul_le_mul_right d hZ
    _ = d * ell := by simp [Nat.mul_comm]

/--
Construct the paper's common clever-verifier strategy from one fixed partial `Y`-answer.  Each
prover uses the extension selected from `YSoftExtension` for its own received question set; the
two no-uncovered hypotheses then give both mixed orientations without requiring one
seed-dependent full strategy.
-/
theorem feigeKilian_clever_strategy_of_y_soft_extension
    {X Y A B : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y)) (partialY : Finset Y)
    (accept : X → Y → A → B → Prop)
    (d ell t : ℕ)
    (hysoft : YSoftExtension S accept t)
    (hpartialY : partialY.card ≤ t)
    (hcarrier : d * ell ≤ t)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d) :
    ∃ strategy : FeigeKilianCleverStrategy X Y A B ell,
      ∀ (Z₁ Z₂ : FeigeKilianCleverQuestionSet X Y ell),
        (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₁.carrier →
          Sum.inr p.2 ∈ Z₂.carrier → p.2 ∉ partialY → False) →
        (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₂.carrier →
          Sum.inr p.2 ∈ Z₁.carrier → p.2 ∉ partialY → False) →
        feigeKilianCleverVerifierAccepts S accept strategy Z₁ Z₂ := by
  obtain ⟨f, hf⟩ := hysoft partialY hpartialY
  have hlocal : ∀ Z : FeigeKilianCleverQuestionSet X Y ell,
      ∃ σ : (X → A) × (Y → B),
        (∀ y : partialY, σ.2 y.1 = f y) ∧
          ∀ p ∈ feigeKilianYExtensionCarrier S Z.carrier partialY,
            accept p.1 p.2 (σ.1 p.1) (σ.2 p.2) := by
    intro Z
    let C := feigeKilianYExtensionCarrier S Z.carrier partialY
    have hCsub : C ⊆ S := by
      intro p hp
      exact (Finset.mem_filter.mp hp).1
    have hCcard : C.card ≤ t := by
      dsimp [C]
      exact (feigeKilian_y_extension_carrier_card_le S Z.carrier partialY d ell
        hdegree Z.carrier_card_le).trans hcarrier
    exact hf C hCsub hCcard
  let localStrategy : FeigeKilianCleverQuestionSet X Y ell → (X → A) × (Y → B) :=
    fun Z => Classical.choose (hlocal Z)
  have hlocal_spec : ∀ Z : FeigeKilianCleverQuestionSet X Y ell,
      (∀ y : partialY, (localStrategy Z).2 y.1 = f y) ∧
        ∀ p ∈ feigeKilianYExtensionCarrier S Z.carrier partialY,
          accept p.1 p.2 ((localStrategy Z).1 p.1) ((localStrategy Z).2 p.2) := by
    intro Z
    exact Classical.choose_spec (hlocal Z)
  let strategy : FeigeKilianCleverStrategy X Y A B ell :=
    { prover₁ := localStrategy, prover₂ := localStrategy }
  refine ⟨strategy, ?_⟩
  intro Z₁ Z₂ huncovered₁ huncovered₂ p hp
  constructor
  · intro hrect
    rcases hrect with ⟨hp₁, hp₂⟩
    by_cases hpC : p.2 ∈ partialY
    · have hwin := (hlocal_spec Z₁).2 p
        (Finset.mem_filter.mpr ⟨hp, hp₁, hpC⟩)
      change accept p.1 p.2 ((localStrategy Z₁).1 p.1)
        ((localStrategy Z₂).2 p.2)
      rw [(hlocal_spec Z₂).1 ⟨p.2, hpC⟩,
        ← (hlocal_spec Z₁).1 ⟨p.2, hpC⟩]
      exact hwin
    · exact False.elim (huncovered₁ hp hp₁ hp₂ hpC)
  · intro hrect
    rcases hrect with ⟨hp₂, hp₁⟩
    by_cases hpC : p.2 ∈ partialY
    · have hwin := (hlocal_spec Z₂).2 p
        (Finset.mem_filter.mpr ⟨hp, hp₂, hpC⟩)
      change accept p.1 p.2 ((localStrategy Z₂).1 p.1)
        ((localStrategy Z₁).2 p.2)
      rw [(hlocal_spec Z₁).1 ⟨p.2, hpC⟩,
        ← (hlocal_spec Z₂).1 ⟨p.2, hpC⟩]
      exact hwin
    · exact False.elim (huncovered₂ hp hp₂ hp₁ hpC)

/-- One clever-verifier strategy built from local `Y_i` covers accepts every pair of question sets
whose covers agree and which satisfy the two no-uncovered conditions.  In the paper each prover
computes its cover from its own received question set; the theorem keeps that quantifier order, so
the covers need only agree on a matching pair of question sets rather than being one fixed carrier
for every seed. -/
theorem feigeKilian_clever_strategy_of_local_y_covers
    {X Y A B : Type*} [DecidableEq X] [DecidableEq Y] {ell : ℕ}
    (S : Finset (X × Y))
    (cover₁ cover₂ :
      FeigeKilianCleverQuestionSet X Y ell → Finset Y)
    (accept : X → Y → A → B → Prop)
    (d t : ℕ)
    (hysoft : YSoftExtension S accept t)
    (hcover₁ : ∀ Z, (cover₁ Z).card ≤ t)
    (hcover₂ : ∀ Z, (cover₂ Z).card ≤ t)
    (hcarrier : d * ell ≤ t)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d) :
    ∃ strategy : FeigeKilianCleverStrategy X Y A B ell,
      ∀ (Z₁ Z₂ : FeigeKilianCleverQuestionSet X Y ell),
        cover₁ Z₁ = cover₂ Z₂ →
        (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₁.carrier →
          Sum.inr p.2 ∈ Z₂.carrier → p.2 ∉ cover₁ Z₁ → False) →
        (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₂.carrier →
          Sum.inr p.2 ∈ Z₁.carrier → p.2 ∉ cover₂ Z₂ → False) →
        feigeKilianCleverVerifierAccepts S accept strategy Z₁ Z₂ := by
  let fOf : ∀ C : Finset Y, C.card ≤ t → C → B :=
    fun C hC => Classical.choose (hysoft C hC)
  have hfOf_coherent :
      ∀ {C₁ C₂ : Finset Y} (hC : C₁ = C₂)
        (h₁ : C₁.card ≤ t) (h₂ : C₂.card ≤ t)
        (y₁ : C₁) (y₂ : C₂), y₁.1 = y₂.1 →
          fOf C₁ h₁ y₁ = fOf C₂ h₂ y₂ := by
    intro C₁ C₂ hC h₁ h₂ y₁ y₂ hy
    subst C₂
    have hproof : h₁ = h₂ := Subsingleton.elim _ _
    have hy' : y₁ = y₂ := Subtype.ext hy
    cases hproof
    cases hy'
    rfl
  have hlocal₁ :
      ∀ Z : FeigeKilianCleverQuestionSet X Y ell,
        ∃ σ : (X → A) × (Y → B),
          (∀ y : cover₁ Z, σ.2 y.1 = fOf (cover₁ Z) (hcover₁ Z) y) ∧
            ∀ p ∈ feigeKilianYExtensionCarrier S Z.carrier (cover₁ Z),
              accept p.1 p.2 (σ.1 p.1) (σ.2 p.2) := by
    intro Z
    let C := feigeKilianYExtensionCarrier S Z.carrier (cover₁ Z)
    have hCsub : C ⊆ S := by
      intro p hp
      exact (Finset.mem_filter.mp hp).1
    have hCcard : C.card ≤ t := by
      dsimp [C]
      exact (feigeKilian_y_extension_carrier_card_le S Z.carrier (cover₁ Z) d ell
        hdegree Z.carrier_card_le).trans hcarrier
    simpa only [fOf, C] using
      (Classical.choose_spec (hysoft (cover₁ Z) (hcover₁ Z)) C hCsub hCcard)
  have hlocal₂ :
      ∀ Z : FeigeKilianCleverQuestionSet X Y ell,
        ∃ σ : (X → A) × (Y → B),
          (∀ y : cover₂ Z, σ.2 y.1 = fOf (cover₂ Z) (hcover₂ Z) y) ∧
          ∀ p ∈ feigeKilianYExtensionCarrier S Z.carrier (cover₂ Z),
              accept p.1 p.2 (σ.1 p.1) (σ.2 p.2) := by
    intro Z
    let C := feigeKilianYExtensionCarrier S Z.carrier (cover₂ Z)
    have hCsub : C ⊆ S := by
      intro p hp
      exact (Finset.mem_filter.mp hp).1
    have hCcard : C.card ≤ t := by
      dsimp [C]
      exact (feigeKilian_y_extension_carrier_card_le S Z.carrier (cover₂ Z) d ell
        hdegree Z.carrier_card_le).trans hcarrier
    simpa only [fOf, C] using
      (Classical.choose_spec (hysoft (cover₂ Z) (hcover₂ Z)) C hCsub hCcard)
  let local₁ : FeigeKilianCleverQuestionSet X Y ell → (X → A) × (Y → B) :=
    fun Z => Classical.choose (hlocal₁ Z)
  let local₂ : FeigeKilianCleverQuestionSet X Y ell → (X → A) × (Y → B) :=
    fun Z => Classical.choose (hlocal₂ Z)
  have hlocal₁_spec : ∀ Z,
      (∀ y : cover₁ Z, (local₁ Z).2 y.1 = fOf (cover₁ Z) (hcover₁ Z) y) ∧
        ∀ p ∈ feigeKilianYExtensionCarrier S Z.carrier (cover₁ Z),
          accept p.1 p.2 ((local₁ Z).1 p.1) ((local₁ Z).2 p.2) :=
    fun Z => Classical.choose_spec (hlocal₁ Z)
  have hlocal₂_spec : ∀ Z,
      (∀ y : cover₂ Z, (local₂ Z).2 y.1 = fOf (cover₂ Z) (hcover₂ Z) y) ∧
        ∀ p ∈ feigeKilianYExtensionCarrier S Z.carrier (cover₂ Z),
          accept p.1 p.2 ((local₂ Z).1 p.1) ((local₂ Z).2 p.2) :=
    fun Z => Classical.choose_spec (hlocal₂ Z)
  let strategy : FeigeKilianCleverStrategy X Y A B ell :=
    { prover₁ := local₁, prover₂ := local₂ }
  refine ⟨strategy, ?_⟩
  intro Z₁ Z₂ hcoverEq huncovered₁ huncovered₂ p hp
  constructor
  · intro hrect
    rcases hrect with ⟨hp₁, hp₂⟩
    by_cases hpC : p.2 ∈ cover₁ Z₁
    · have hwin := (hlocal₁_spec Z₁).2 p
        (Finset.mem_filter.mpr ⟨hp, hp₁, hpC⟩)
      have hpC₂ : p.2 ∈ cover₂ Z₂ := by
        rw [← hcoverEq]
        exact hpC
      have hB₂ := (hlocal₂_spec Z₂).1 ⟨p.2, hpC₂⟩
      have hB₁ := (hlocal₁_spec Z₁).1 ⟨p.2, hpC⟩
      have hff :
          fOf (cover₂ Z₂) (hcover₂ Z₂) ⟨p.2, hpC₂⟩ =
            fOf (cover₁ Z₁) (hcover₁ Z₁) ⟨p.2, hpC⟩ :=
        hfOf_coherent hcoverEq.symm (hcover₂ Z₂) (hcover₁ Z₁)
          ⟨p.2, hpC₂⟩ ⟨p.2, hpC⟩ rfl
      change accept p.1 p.2 ((local₁ Z₁).1 p.1) ((local₂ Z₂).2 p.2)
      rw [hB₂, hff, ← hB₁]
      exact hwin
    · exact False.elim (huncovered₁ hp hp₁ hp₂ hpC)
  · intro hrect
    rcases hrect with ⟨hp₂, hp₁⟩
    by_cases hpC : p.2 ∈ cover₂ Z₂
    · have hwin := (hlocal₂_spec Z₂).2 p
        (Finset.mem_filter.mpr ⟨hp, hp₂, hpC⟩)
      have hpC₁ : p.2 ∈ cover₁ Z₁ := by
        rw [hcoverEq]
        exact hpC
      have hB₂ := (hlocal₂_spec Z₂).1 ⟨p.2, hpC⟩
      have hB₁ := (hlocal₁_spec Z₁).1 ⟨p.2, hpC₁⟩
      have hff :
          fOf (cover₁ Z₁) (hcover₁ Z₁) ⟨p.2, hpC₁⟩ =
            fOf (cover₂ Z₂) (hcover₂ Z₂) ⟨p.2, hpC⟩ :=
        hfOf_coherent hcoverEq (hcover₁ Z₁) (hcover₂ Z₂)
          ⟨p.2, hpC₁⟩ ⟨p.2, hpC⟩ rfl
      change accept p.1 p.2 ((local₂ Z₂).1 p.1) ((local₁ Z₁).2 p.2)
      rw [hB₁, hff, ← hB₂]
      exact hwin
    · exact False.elim (huncovered₂ hp hp₂ hp₁ hpC)

/-- The visible two-phase process gives a strategy accepting the pair `Z₁, Z₂`, through
`feigeKilian_clever_strategy_of_local_y_covers`.  All cover functions depend only on the ordered
visible question sets; the paper's process on source coordinates is needed only to establish the
two visible compatibility hypotheses. -/
theorem feigeKilian_clever_strategy_of_visible_matching_local_process
    {Ω X Y A B : Type*}
    [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {n₁ n₂ K b ell : ℕ}
    (S : Finset (X × Y)) (initial : Finset Ω)
    (questionSlot : Ω → Fin (n₁ + n₂) → X ⊕ Y) (k : ℕ)
    (pattern : AdvicePattern (n₁ + n₂) K)
    (g : (i : ↥pattern.1) → Fin b) (fallback : Y)
    (Z₁ Z₂ : FeigeKilianCleverQuestionSet X Y ell)
    (accept : X → Y → A → B → Prop) (d t : ℕ)
    (hysoft : YSoftExtension S accept t)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hn₁ : n₁ ≤ ell) (hn₂ : n₂ ≤ ell) (hk : 0 < k)
    (hpublicCarrier : 2 * ell * k ≤ t)
    (hlocalCarrier : d * ell ≤ t)
    (hfirst : List.Forall₂ feigeKilianLocalStageCompatible
      ((List.finRange n₁).map (fun j =>
        feigeKilianCleverLocalResponseStage S Z₁ pattern g fallback (Fin.castAdd n₂ j)))
      (((List.finRange n₁).zip Z₂.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage pattern (Fin.castAdd n₂ iq.1) iq.2)))
    (hsecond : List.Forall₂ feigeKilianLocalStageCompatible
      (((List.finRange n₂).zip Z₁.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage pattern (Fin.natAdd n₁ iq.1) iq.2))
      ((List.finRange n₂).map (fun j =>
        feigeKilianCleverLocalResponseStage S Z₂ pattern g fallback (Fin.natAdd n₁ j))))
    (huncovered₁ : ∀ ⦃p : X × Y⦄, p ∈ S →
      Sum.inl p.1 ∈ Z₁.carrier → Sum.inr p.2 ∈ Z₂.carrier →
      p.2 ∉ feigeKilianCleverVisibleLocalCover₁ S initial questionSlot k pattern g fallback Z₁ →
      False)
    (huncovered₂ : ∀ ⦃p : X × Y⦄, p ∈ S →
      Sum.inl p.1 ∈ Z₂.carrier → Sum.inr p.2 ∈ Z₁.carrier →
      p.2 ∉ feigeKilianCleverVisibleLocalCover₂ S initial questionSlot k pattern g fallback Z₂ →
      False) :
    ∃ strategy : FeigeKilianCleverStrategy X Y A B ell,
      feigeKilianCleverVerifierAccepts S accept strategy Z₁ Z₂ := by
  let cover₁ : FeigeKilianCleverQuestionSet X Y ell → Finset Y :=
    feigeKilianCleverVisibleLocalCover₁ S initial questionSlot k pattern g fallback
  let cover₂ : FeigeKilianCleverQuestionSet X Y ell → Finset Y :=
    feigeKilianCleverVisibleLocalCover₂ S initial questionSlot k pattern g fallback
  have hcover₁ : ∀ Z, (cover₁ Z).card ≤ t := by
    intro Z
    exact (feigeKilian_clever_visible_local_cover₁_card_le S initial questionSlot k pattern g
      fallback Z hn₁ hn₂ hk).trans hpublicCarrier
  have hcover₂ : ∀ Z, (cover₂ Z).card ≤ t := by
    intro Z
    exact (feigeKilian_clever_visible_local_cover₂_card_le S initial questionSlot k pattern g
      fallback Z hn₁ hn₂ hk).trans hpublicCarrier
  obtain ⟨strategy, hstrategy⟩ := feigeKilian_clever_strategy_of_local_y_covers
    S cover₁ cover₂ accept d t hysoft hcover₁ hcover₂ hlocalCarrier hdegree
  have hcoverEq : cover₁ Z₁ = cover₂ Z₂ := by
    exact feigeKilian_clever_visible_local_covers_eq_of_matching S initial questionSlot k pattern g
      fallback Z₁ Z₂ hfirst hsecond
  exact ⟨strategy, hstrategy Z₁ Z₂ hcoverEq huncovered₁ huncovered₂⟩

/-- The ordered local process gives a strategy accepting the pair `Z₁, Z₂`: the equality of
adaptive covers from the two-phase stage construction is fed into
`feigeKilian_clever_strategy_of_local_y_covers`. -/
theorem feigeKilian_clever_strategy_of_matching_local_process
    {Ω X Y A B : Type*}
    [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {m K b ell : ℕ}
    (S : Finset (X × Y)) (initial : Finset Ω)
    (question : Ω → Fin m → X ⊕ Y) (k : ℕ) (pattern : AdvicePattern m K)
    (g : (i : ↥pattern.1) → Fin b) (fallback : Y)
    (phase₁ phase₂ : List (Fin m))
    (Z₁ Z₂ : FeigeKilianCleverQuestionSet X Y ell)
    (accept : X → Y → A → B → Prop) (d t : ℕ)
    (hysoft : YSoftExtension S accept t)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hk : 0 < k)
    (hpublicCarrier : 2 * ell * k ≤ t)
    (hlocalCarrier : d * ell ≤ t)
    (hfirst : List.Forall₂ feigeKilianLocalStageCompatible
      (phase₁.map (feigeKilianCleverLocalResponseStage S Z₁ pattern g fallback))
      ((phase₁.zip Z₂.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage pattern iq.1 iq.2)))
    (hsecond : List.Forall₂ feigeKilianLocalStageCompatible
      ((phase₂.zip Z₁.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage pattern iq.1 iq.2))
      (phase₂.map (feigeKilianCleverLocalResponseStage S Z₂ pattern g fallback)))
    (hphase₁ : phase₁.length ≤ ell) (hphase₂ : phase₂.length ≤ ell)
    (huncovered₁ : ∀ ⦃p : X × Y⦄, p ∈ S →
      Sum.inl p.1 ∈ Z₁.carrier → Sum.inr p.2 ∈ Z₂.carrier →
      p.2 ∉ feigeKilianCleverLocalCover₁ S initial question k pattern g fallback
        phase₁ phase₂ Z₁ → False)
    (huncovered₂ : ∀ ⦃p : X × Y⦄, p ∈ S →
      Sum.inl p.1 ∈ Z₂.carrier → Sum.inr p.2 ∈ Z₁.carrier →
      p.2 ∉ feigeKilianCleverLocalCover₂ S initial question k pattern g fallback
        phase₁ phase₂ Z₂ → False) :
    ∃ strategy : FeigeKilianCleverStrategy X Y A B ell,
      feigeKilianCleverVerifierAccepts S accept strategy Z₁ Z₂ := by
  let cover₁ : FeigeKilianCleverQuestionSet X Y ell → Finset Y :=
    feigeKilianCleverLocalCover₁ S initial question k pattern g fallback phase₁ phase₂
  let cover₂ : FeigeKilianCleverQuestionSet X Y ell → Finset Y :=
    feigeKilianCleverLocalCover₂ S initial question k pattern g fallback phase₁ phase₂
  have hcover₁ : ∀ Z, (cover₁ Z).card ≤ t := by
    intro Z
    exact (feigeKilian_clever_local_cover₁_card_le S initial question k pattern g fallback
      phase₁ phase₂ Z hphase₁ hphase₂ hk).trans hpublicCarrier
  have hcover₂ : ∀ Z, (cover₂ Z).card ≤ t := by
    intro Z
    exact (feigeKilian_clever_local_cover₂_card_le S initial question k pattern g fallback
      phase₁ phase₂ Z hphase₁ hphase₂ hk).trans hpublicCarrier
  obtain ⟨strategy, hstrategy⟩ := feigeKilian_clever_strategy_of_local_y_covers
    S cover₁ cover₂ accept d t hysoft hcover₁ hcover₂ hlocalCarrier hdegree
  have hcoverEq : cover₁ Z₁ = cover₂ Z₂ := by
    exact feigeKilian_clever_local_covers_eq_of_matching S initial question k pattern g fallback
      phase₁ phase₂ Z₁ Z₂ hfirst hsecond
  exact ⟨strategy, hstrategy Z₁ Z₂ hcoverEq huncovered₁ huncovered₂⟩

/-- The union of the `2 * ell` sets maintained by the clever verifier. -/
def feigeKilianYUnion
    {Y : Type*} [DecidableEq Y]
    (ell : ℕ) (Ys : Fin (2 * ell) → Finset Y) : Finset Y :=
  (Finset.univ : Finset (Fin (2 * ell))).biUnion Ys

/-- The union of the `Y_i` has at most the sum of their individual cardinality budgets. -/
theorem feigeKilian_y_union_card_le
    {Y : Type*} [DecidableEq Y]
    (ell b : ℕ) (Ys : Fin (2 * ell) → Finset Y)
    (hY : ∀ i, (Ys i).card ≤ b) :
    (feigeKilianYUnion ell Ys).card ≤ (2 * ell) * b := by
  have hcard :
      (feigeKilianYUnion ell Ys).card ≤
        ∑ i ∈ (Finset.univ : Finset (Fin (2 * ell))), (Ys i).card := by
    simpa [feigeKilianYUnion] using
      (Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin (2 * ell))))
        (t := Ys))
  calc
    (feigeKilianYUnion ell Ys).card ≤
        ∑ i ∈ (Finset.univ : Finset (Fin (2 * ell))), (Ys i).card := hcard
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin (2 * ell))), b := by
      apply Finset.sum_le_sum
      intro i hi
      exact hY i
    _ = (2 * ell) * b := by simp

/-- The public guessed run produces a common cover with the paper's union budget. -/
theorem feigeKilian_source_public_stage_union_card_le
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [Nonempty Y] {ell K : ℕ} (A : AdvicePattern (2 * ell) K)
    (question : Ω → Fin (2 * ell) → X ⊕ Y) (target : Fin (2 * ell) → Y)
    (k : ℕ) (current : Finset Ω) (indices : List (Fin (2 * ell))) (hk : 0 < k) :
    (feigeKilianYUnion ell (fun i =>
      feigeKilianSourcePublicStageCovers A question target k current indices i)).card ≤
        (2 * ell) * k := by
  apply feigeKilian_y_union_card_le ell k
  intro i
  exact feigeKilian_source_public_stage_covers_card_le
    A question target k current indices hk i

/-- A matching seed satisfies both Lemma-11 no-uncovered conditions for the public cover. -/
theorem feigeKilian_source_public_no_uncovered_of_matching
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [Nonempty Y]
    (S : Finset (X × Y)) (initial : Finset Ω)
    (m K k : ℕ)
    (pattern : AdvicePattern m K)
    (question : Ω → Fin m → X ⊕ Y)
    (target : Fin m → Y)
    (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (phase₁ phase₂ : Finset (Fin m))
    (r : Ω) (hdisjoint : Disjoint phase₁ phase₂)
    (indices : List (Fin m)) (hnodup : indices.Nodup)
    (hphase : phase₁ ∪ phase₂ ⊆ indices.toFinset)
    (hpattern : ∀ i : Fin m, i ∈ pattern.1 ↔
      feigeKilianSourceRunOptionMap
        S Z₁ Z₂ question phase₁ phase₂ k r initial indices i = true)
    (hresponse : ∀ i : ↥pattern.1,
      question r i.1 = Sum.inr (target i.1))
    (hseed : r ∈ seedGuessMatchCarrier initial pattern
      (feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂
        (fun _ q => feigeKilianSourceRunTopMap
          S Z₁ Z₂ question phase₁ phase₂ k r initial indices q)
        (fun _ q => feigeKilianSourceRunTopMap
          S Z₁ Z₂ question phase₁ phase₂ k r initial indices q))
      question (fun i : ↥pattern.1 => target i.1))
    (hcover₁ : ∀ y, Sum.inr y ∈ Z₂ r →
      ∃ i ∈ phase₁, question r i = Sum.inr y)
    (hcover₂ : ∀ y, Sum.inr y ∈ Z₁ r →
      ∃ i ∈ phase₂, question r i = Sum.inr y) :
    (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₁ r → Sum.inr p.2 ∈ Z₂ r →
        p.2 ∉ feigeKilianStageUnion
          (fun i => feigeKilianSourcePublicStageCovers
            pattern question target k initial indices i) → False) ∧
      (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₂ r → Sum.inr p.2 ∈ Z₁ r →
        p.2 ∉ feigeKilianStageUnion
          (fun i => feigeKilianSourcePublicStageCovers
            pattern question target k initial indices i) → False) := by
  let topMap : Ω → Fin m → Finset Y := fun _ q =>
    feigeKilianSourceRunTopMap
      S Z₁ Z₂ question phase₁ phase₂ k r initial indices q
  let option : Ω → Fin m → Bool :=
    feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂ topMap topMap
  let target' : (↥pattern.1) → Y := fun i => target i.1
  have hseed' : r ∈ initial ∧
      (∀ i : Fin m, i ∈ pattern.1 ↔ option r i = true) ∧
        (∀ i : ↥pattern.1, question r i.1 = Sum.inr (target' i)) := by
    simpa only [seedGuessMatchCarrier, Finset.mem_filter] using hseed
  have hpattern_indices : ∀ i : Fin m, i ∈ pattern.1 → i ∈ indices := by
    intro i hi
    by_contra hnot
    have hnot₁ : i ∉ phase₁ := by
      intro hi₁
      apply hnot
      have h := hphase (Finset.mem_union.mpr (Or.inl hi₁))
      simpa using h
    have hnot₂ : i ∉ phase₂ := by
      intro hi₂
      apply hnot
      have h := hphase (Finset.mem_union.mpr (Or.inr hi₂))
      simpa using h
    have hfalse : option r i = false := by
      simp [option, feigeKilianSourceOption, hnot₁, hnot₂]
    have htrue := (hseed'.2.1 i).mp hi
    rw [hfalse] at htrue
    cases htrue
  let Ys : Ω → Fin m → Finset Y := fun _ i =>
    feigeKilianSourcePublicStageCovers pattern question target k initial indices i
  have hstage := feigeKilian_source_stage_covers_eq_public_of_matching
    S Z₁ Z₂ question phase₁ phase₂ k r initial indices pattern target hnodup
    (fun i _ => hpattern i) hresponse
  have hdata := feigeKilian_source_stage_data
    m K S initial pattern question target' Z₁ Z₂ phase₁ phase₂
      topMap topMap r hdisjoint hseed
  have hA₁ : ∀ i : ↥pattern.1, i.1 ∈ phase₁ →
      target' i ∈ Ys r i.1 := by
    intro i hi
    have hiIndices := hpattern_indices i.1 i.2
    have h := hdata.1 i hi
    rw [hstage i.1 hiIndices] at h
    simpa [Ys] using h
  have hA₂ : ∀ i : ↥pattern.1, i.1 ∈ phase₂ →
      target' i ∈ Ys r i.1 := by
    intro i hi
    have hiIndices := hpattern_indices i.1 i.2
    have h := hdata.2.1 i hi
    rw [hstage i.1 hiIndices] at h
    simpa [Ys] using h
  have htop₁ : ∀ i : Fin m, i ∈ phase₁ → i ∉ pattern.1 →
      Ys r i = topMap r i := by
    intro i hi hnot
    have hiIndices : i ∈ indices := by
      have h := hphase (Finset.mem_union.mpr (Or.inl hi))
      simpa using h
    have h := hdata.2.2.1 i hi hnot
    rw [hstage i hiIndices] at h
    simpa [Ys] using h
  have htop₂ : ∀ i : Fin m, i ∈ phase₂ → i ∉ pattern.1 →
      Ys r i = topMap r i := by
    intro i hi hnot
    have hiIndices : i ∈ indices := by
      have h := hphase (Finset.mem_union.mpr (Or.inr hi))
      simpa using h
    have h := hdata.2.2.2.1 i hi hnot
    rw [hstage i hiIndices] at h
    simpa [Ys] using h
  have hoption₁ : ∀ i : Fin m, i ∈ phase₁ →
      (option r i = true ↔
        ∃ y, question r i = Sum.inr y ∧ y ∉ topMap r i ∧
          ∃ x, Sum.inl x ∈ Z₁ r ∧ (x, y) ∈ S) := by
    simpa [option, feigeKilianSourceOptionTwo] using hdata.2.2.2.2.1
  have hoption₂ : ∀ i : Fin m, i ∈ phase₂ →
      (option r i = true ↔
        ∃ y, question r i = Sum.inr y ∧ y ∉ topMap r i ∧
          ∃ x, Sum.inl x ∈ Z₂ r ∧ (x, y) ∈ S) := by
    simpa [option, feigeKilianSourceOptionTwo] using hdata.2.2.2.2.2
  have huncovered := feigeKilian_seed_two_phase_uncovered
    m K S initial pattern option question target' Z₁ Z₂ phase₁ phase₂
      topMap topMap Ys r hseed hcover₁ hcover₂ hA₁ hA₂ htop₁ htop₂
      hoption₁ hoption₂
  simpa [Ys] using huncovered

/-- Lemma 11's no-uncovered conclusion for the public cover, transferred to a local stage list
whose stages match the same advice pattern and target.  The carrier update is preserved by
`feigeKilian_local_stage_cover_union_eq_public`, so the statement is about the local stages rather
than a pointwise replacement of the paper's recursive cover. -/
theorem feigeKilian_source_public_no_uncovered_of_matching_local
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [Nonempty Y]
    (S : Finset (X × Y)) (initial : Finset Ω)
    (m K k : ℕ)
    (pattern : AdvicePattern m K)
    (question : Ω → Fin m → X ⊕ Y)
    (target : Fin m → Y)
    (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (phase₁ phase₂ : Finset (Fin m))
    (r : Ω) (hdisjoint : Disjoint phase₁ phase₂)
    (indices : List (Fin m)) (hnodup : indices.Nodup)
    (hphase : phase₁ ∪ phase₂ ⊆ indices.toFinset)
    (hpattern : ∀ i : Fin m, i ∈ pattern.1 ↔
      feigeKilianSourceRunOptionMap
        S Z₁ Z₂ question phase₁ phase₂ k r initial indices i = true)
    (hresponse : ∀ i : ↥pattern.1,
      question r i.1 = Sum.inr (target i.1))
    (hseed : r ∈ seedGuessMatchCarrier initial pattern
      (feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂
        (fun _ q => feigeKilianSourceRunTopMap
          S Z₁ Z₂ question phase₁ phase₂ k r initial indices q)
        (fun _ q => feigeKilianSourceRunTopMap
          S Z₁ Z₂ question phase₁ phase₂ k r initial indices q))
      question (fun i : ↥pattern.1 => target i.1))
    (hcover₁ : ∀ y, Sum.inr y ∈ Z₂ r →
      ∃ i ∈ phase₁, question r i = Sum.inr y)
    (hcover₂ : ∀ y, Sum.inr y ∈ Z₁ r →
      ∃ i ∈ phase₂, question r i = Sum.inr y)
    (stages₁ stages₂ : List (FeigeKilianLocalStage X Y m))
    (hmatch₁ : List.Forall₂
      (feigeKilianLocalStageMatchesPublic pattern target) indices stages₁)
    (hmatch₂ : List.Forall₂
      (feigeKilianLocalStageMatchesPublic pattern target) indices stages₂) :
    (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₁ r → Sum.inr p.2 ∈ Z₂ r →
        p.2 ∉ feigeKilianLocalStageCoverUnion question k initial stages₁ → False) ∧
      (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₂ r → Sum.inr p.2 ∈ Z₁ r →
        p.2 ∉ feigeKilianLocalStageCoverUnion question k initial stages₂ → False) := by
  have hpublic := feigeKilian_source_public_no_uncovered_of_matching
    S initial m K k pattern question target Z₁ Z₂ phase₁ phase₂ r hdisjoint
    indices hnodup hphase hpattern hresponse hseed hcover₁ hcover₂
  have hunion₁ := feigeKilian_local_stage_cover_union_eq_public
    pattern question target k initial indices stages₁ hmatch₁
  have hunion₂ := feigeKilian_local_stage_cover_union_eq_public
    pattern question target k initial indices stages₂ hmatch₂
  have hstageUnion :=
    feigeKilian_source_public_stage_cover_union_eq_stage_union
      pattern question target k initial indices hnodup
  constructor
  · intro p hp hp₁ hp₂ hnot
    apply hpublic.1 hp hp₁ hp₂
    intro hpublicMem
    apply hnot
    rw [hunion₁, hstageUnion]
    exact hpublicMem
  · intro p hp hp₂ hp₁ hnot
    apply hpublic.2 hp hp₂ hp₁
    intro hpublicMem
    apply hnot
    rw [hunion₂, hstageUnion]
    exact hpublicMem

/-- Lemma 11's no-uncovered conclusion for the visible process.  The paper's run is instantiated at
the canonical visible slot map of each candidate seed; its phases on source coordinates are used
only to define the seed-dependent carriers. -/
theorem feigeKilian_canonical_visible_no_uncovered_of_matching
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [LinearOrder (X ⊕ Y)] [Nonempty Y]
    {m K b ell : ℕ}
    (S : Finset (X × Y)) (initial : Finset Ω)
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (k : ℕ) (r : Ω) :
    let questionSlot := feigeKilianCanonicalVisibleQuestion question phase₁ phase₂
    let phaseSlot₁ := feigeKilianVisiblePhaseOne phase₁.card phase₂.card
    let phaseSlot₂ := feigeKilianVisiblePhaseTwo phase₁.card phase₂.card
    let indices := feigeKilianVisibleIndices phase₁.card phase₂.card
    let Z₁ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₂ r hphase₂
    let Z₂ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₁ r hphase₁
    ∀ (pattern : AdvicePattern (phase₁.card + phase₂.card) K)
      (target : Fin (phase₁.card + phase₂.card) → Y)
      (g : (i : ↥pattern.1) → Fin b) (fallback : Y),
      r ∈ initial →
      (∀ i : Fin (phase₁.card + phase₂.card), i ∈ pattern.1 ↔
        feigeKilianSourceRunOptionMap
          S
          (fun r' =>
            (FeigeKilianCleverQuestionSet.ofCanonicalPhase
              question phase₂ r' hphase₂).carrier)
          (fun r' =>
            (FeigeKilianCleverQuestionSet.ofCanonicalPhase
              question phase₁ r' hphase₁).carrier)
          questionSlot phaseSlot₁ phaseSlot₂ k r initial indices i = true) →
      (∀ i : ↥pattern.1,
        questionSlot r i.1 = Sum.inr (target i.1)) →
      List.Forall₂ (feigeKilianLocalStageMatchesPublic pattern target) indices
        (feigeKilianCleverVisibleLocalStages₁ S Z₁ pattern g fallback) →
      List.Forall₂ (feigeKilianLocalStageMatchesPublic pattern target) indices
        (feigeKilianCleverVisibleLocalStages₂ S Z₂ pattern g fallback) →
      (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₁.carrier →
          Sum.inr p.2 ∈ Z₂.carrier →
          p.2 ∉ feigeKilianCleverVisibleLocalCover₁
            S initial questionSlot k pattern g fallback Z₁ → False) ∧
        (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₂.carrier →
          Sum.inr p.2 ∈ Z₁.carrier →
          p.2 ∉ feigeKilianCleverVisibleLocalCover₂
            S initial questionSlot k pattern g fallback Z₂ → False) := by
  dsimp only
  intro pattern target g fallback hinitial hpattern hresponse hmatch₁ hmatch₂
  let questionSlot := feigeKilianCanonicalVisibleQuestion question phase₁ phase₂
  let phaseSlot₁ := feigeKilianVisiblePhaseOne phase₁.card phase₂.card
  let phaseSlot₂ := feigeKilianVisiblePhaseTwo phase₁.card phase₂.card
  let indices := feigeKilianVisibleIndices phase₁.card phase₂.card
  let Z₁ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
    question phase₂ r hphase₂
  let Z₂ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
    question phase₁ r hphase₁
  let Zsource₁ : Ω → Finset (X ⊕ Y) := fun r' =>
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₂ r' hphase₂).carrier
  let Zsource₂ : Ω → Finset (X ⊕ Y) := fun r' =>
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₁ r' hphase₁).carrier
  have hpattern' : ∀ i : Fin (phase₁.card + phase₂.card), i ∈ pattern.1 ↔
      feigeKilianSourceRunOptionMap
        S Zsource₁ Zsource₂ questionSlot phaseSlot₁ phaseSlot₂ k r initial indices i = true := by
    simpa [questionSlot, phaseSlot₁, phaseSlot₂, indices, Zsource₁, Zsource₂] using hpattern
  have hresponse' : ∀ i : ↥pattern.1,
      questionSlot r i.1 = Sum.inr (target i.1) := by
    simpa [questionSlot] using hresponse
  have hdisjoint : Disjoint phaseSlot₁ phaseSlot₂ := by
    exact feigeKilian_visible_phases_disjoint phase₁.card phase₂.card
  have hnodup : indices.Nodup := by
    exact feigeKilian_visible_indices_nodup phase₁.card phase₂.card
  have hphase : phaseSlot₁ ∪ phaseSlot₂ ⊆ indices.toFinset := by
    exact feigeKilian_visible_phases_subset_indices phase₁.card phase₂.card
  have hseedEvent := feigeKilian_source_run_matching_seed_event
    S Zsource₁ Zsource₂ questionSlot phaseSlot₁ phaseSlot₂ k r initial indices
    pattern (fun i : ↥pattern.1 => target i.1)
    hinitial hnodup hphase hpattern' hresponse'
  have hseed := hseedEvent.2.2
  have hquestions₁ : Z₁.questions =
      (List.finRange phase₂.card).map
        (fun j => questionSlot r (Fin.natAdd phase₁.card j)) := by
    simpa [Z₁, questionSlot] using
      (feigeKilian_canonical_phase_questions_eq_visible_right
        question phase₁ phase₂ r hphase₂)
  have hquestions₂ : Z₂.questions =
      (List.finRange phase₁.card).map
        (fun j => questionSlot r (Fin.castAdd phase₂.card j)) := by
    simpa [Z₂, questionSlot] using
      (feigeKilian_canonical_phase_questions_eq_visible_left
        question phase₁ phase₂ r hphase₁)
  have hcover₁ : ∀ y, Sum.inr y ∈ Zsource₂ r →
      ∃ i ∈ phaseSlot₁, questionSlot r i = Sum.inr y := by
    intro y hy
    have hylist : Sum.inr y ∈ Z₂.questions := by
      have hyfin : Sum.inr y ∈ Z₂.carrier := by
        simpa [Zsource₂, Z₂] using hy
      exact List.mem_toFinset.mp hyfin
    rw [hquestions₂] at hylist
    rcases List.mem_map.mp hylist with ⟨j, hj, hq⟩
    have hjphase : Fin.castAdd phase₂.card j ∈ phaseSlot₁ := by
      change Fin.castAdd phase₂.card j ∈
        feigeKilianVisiblePhaseOne phase₁.card phase₂.card
      rw [← feigeKilian_visible_phase_one_toFinset]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, hj, rfl⟩)
    exact ⟨Fin.castAdd phase₂.card j, hjphase, hq⟩
  have hcover₂ : ∀ y, Sum.inr y ∈ Zsource₁ r →
      ∃ i ∈ phaseSlot₂, questionSlot r i = Sum.inr y := by
    intro y hy
    have hylist : Sum.inr y ∈ Z₁.questions := by
      have hyfin : Sum.inr y ∈ Z₁.carrier := by
        simpa [Zsource₁, Z₁] using hy
      exact List.mem_toFinset.mp hyfin
    rw [hquestions₁] at hylist
    rcases List.mem_map.mp hylist with ⟨j, hj, hq⟩
    have hjphase : Fin.natAdd phase₁.card j ∈ phaseSlot₂ := by
      change Fin.natAdd phase₁.card j ∈
        feigeKilianVisiblePhaseTwo phase₁.card phase₂.card
      rw [← feigeKilian_visible_phase_two_toFinset]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, hj, rfl⟩)
    exact ⟨Fin.natAdd phase₁.card j, hjphase, hq⟩
  have hmatch₁' : List.Forall₂
      (feigeKilianLocalStageMatchesPublic pattern target) indices
      (feigeKilianCleverVisibleLocalStages₁ S Z₁ pattern g fallback) := by
    simpa [indices, Z₁] using hmatch₁
  have hmatch₂' : List.Forall₂
      (feigeKilianLocalStageMatchesPublic pattern target) indices
      (feigeKilianCleverVisibleLocalStages₂ S Z₂ pattern g fallback) := by
    simpa [indices, Z₂] using hmatch₂
  have hlocal := feigeKilian_source_public_no_uncovered_of_matching_local
    S initial (phase₁.card + phase₂.card) K k pattern questionSlot target
    Zsource₁ Zsource₂ phaseSlot₁ phaseSlot₂ r hdisjoint indices hnodup hphase
    hpattern' hresponse' hseed hcover₁ hcover₂
    (feigeKilianCleverVisibleLocalStages₁ S Z₁ pattern g fallback)
    (feigeKilianCleverVisibleLocalStages₂ S Z₂ pattern g fallback)
    hmatch₁' hmatch₂'
  simpa [questionSlot, Z₁, Z₂, feigeKilianCleverVisibleLocalCover₁,
    feigeKilianCleverVisibleLocalCover₂] using hlocal

/-- A successful visible response coin makes the stages of both ordered phases agree with the
public guess.  The cross-phase compatibility is kept at the stage level until both public observed
lists are established. -/
theorem feigeKilian_canonical_visible_stage_matches_of_coin
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [LinearOrder (X ⊕ Y)] [Nonempty Y]
    {m K b ell : ℕ}
    (S : Finset (X × Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (A : AdvicePattern (phase₁.card + phase₂.card) K)
    (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (choices : (↥A.1) → Finset (X × Y))
    (hchoices : ∀ i, (choices i).Nonempty)
    (sampler : (i : ↥A.1) → Fin b → ↥(choices i))
    (target : Fin (phase₁.card + phase₂.card) → Y) (r : Ω)
    (hcoin : g ∈ feigeKilianSourceResponseCoinMatches A choices sampler
      (fun i => target i.1))
    (hsampler : sampler = feigeKilianSourceResponseCoinSampler A choices hchoices)
    (hresponse : ∀ i : ↥A.1,
      feigeKilianCanonicalVisibleQuestion question phase₁ phase₂ r i.1 =
        Sum.inr (target i.1))
    (hchoicesDef : choices =
      feigeKilianSourceRunResponseChoices S
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₂ r' hphase₂).carrier)
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₁ r' hphase₁).carrier)
        (feigeKilianVisiblePhaseOne phase₁.card phase₂.card)
        (feigeKilianVisiblePhaseTwo phase₁.card phase₂.card) r A) :
    let Z₁ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₂ r hphase₂
    let Z₂ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₁ r hphase₁
    let indices := feigeKilianVisibleIndices phase₁.card phase₂.card
    List.Forall₂ (feigeKilianLocalStageMatchesPublic A target) indices
        (feigeKilianCleverVisibleLocalStages₁
          S Z₁ A g fallback) ∧
      List.Forall₂ (feigeKilianLocalStageMatchesPublic A target) indices
        (feigeKilianCleverVisibleLocalStages₂
          S Z₂ A g fallback) := by
  dsimp only
  let questionSlot := feigeKilianCanonicalVisibleQuestion question phase₁ phase₂
  let phaseSlot₁ := feigeKilianVisiblePhaseOne phase₁.card phase₂.card
  let phaseSlot₂ := feigeKilianVisiblePhaseTwo phase₁.card phase₂.card
  let phaseList₁ := (List.finRange phase₁.card).map (Fin.castAdd phase₂.card)
  let phaseList₂ := (List.finRange phase₂.card).map (Fin.natAdd phase₁.card)
  let Z₁ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
    question phase₂ r hphase₂
  let Z₂ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
    question phase₁ r hphase₁
  have hresponse' : ∀ i : ↥A.1,
      questionSlot r i.1 = Sum.inr (target i.1) := by
    simpa [questionSlot] using hresponse
  have hquestions₁ : Z₁.questions = phaseList₂.map (questionSlot r) := by
    simpa [Z₁, phaseList₂, questionSlot, Function.comp_def] using
      (feigeKilian_canonical_phase_questions_eq_visible_right
        question phase₁ phase₂ r hphase₂)
  have hquestions₂ : Z₂.questions = phaseList₁.map (questionSlot r) := by
    simpa [Z₂, phaseList₁, questionSlot, Function.comp_def] using
      (feigeKilian_canonical_phase_questions_eq_visible_left
        question phase₁ phase₂ r hphase₁)
  have hchoice₁ : ∀ i : ↥A.1, i.1 ∈ phaseList₁ →
      choices i = feigeKilianSourceResponseChoices S Z₁.carrier := by
    intro i hi
    have hi' : i.1 ∈ phaseSlot₁ := by
      change i.1 ∈ feigeKilianVisiblePhaseOne phase₁.card phase₂.card
      rw [← feigeKilian_visible_phase_one_toFinset]
      exact List.mem_toFinset.mpr hi
    rw [hchoicesDef]
    simp [feigeKilianSourceRunResponseChoices, phaseSlot₁, Z₁, hi']
  have hchoice₂ : ∀ i : ↥A.1, i.1 ∈ phaseList₂ →
      choices i = feigeKilianSourceResponseChoices S Z₂.carrier := by
    intro i hi
    have hi' : i.1 ∈ phaseSlot₂ := by
      change i.1 ∈ feigeKilianVisiblePhaseTwo phase₁.card phase₂.card
      rw [← feigeKilian_visible_phase_two_toFinset]
      exact List.mem_toFinset.mpr hi
    have hi₁ : i.1 ∉ phaseSlot₁ := by
      intro hi₁
      exact (Finset.disjoint_left.mp
        (feigeKilian_visible_phases_disjoint phase₁.card phase₂.card)) hi₁ hi'
    rw [hchoicesDef]
    simp [feigeKilianSourceRunResponseChoices, phaseSlot₁, phaseSlot₂, Z₂, hi₁, hi']
  have hcompat := feigeKilian_clever_local_process_forall2_of_coin
    S questionSlot r A g fallback phaseList₁ phaseList₂ Z₁ Z₂
    choices choices hchoices hchoices sampler sampler (fun i => target i.1)
    hcoin hcoin hsampler hsampler hresponse' hquestions₁ hquestions₂
    hchoice₁ hchoice₂
  have hpublic₁ := feigeKilian_observed_stages_match_public_of_question_list
    A target questionSlot r phaseList₁ Z₂.questions hquestions₂ hresponse'
  have hpublic₂ := feigeKilian_observed_stages_match_public_of_question_list
    A target questionSlot r phaseList₂ Z₁.questions hquestions₁ hresponse'
  have hresponse₁ : List.Forall₂
      (feigeKilianLocalStageMatchesPublic A target) phaseList₁
      (phaseList₁.map (feigeKilianCleverLocalResponseStage S Z₁ A g fallback)) := by
    exact feigeKilian_local_stage_matches_public_of_compatible
      A target phaseList₁ _ _ hcompat.1 hpublic₁
  have hreverse : ∀ {l₁ l₂ : List (FeigeKilianLocalStage X Y
        (phase₁.card + phase₂.card))},
      List.Forall₂ feigeKilianLocalStageCompatible l₁ l₂ →
      List.Forall₂ feigeKilianLocalStageCompatible l₂ l₁ := by
    intro l₁ l₂ h
    induction h with
    | nil => exact .nil
    | cons hhead htail ih =>
        exact List.Forall₂.cons
          (feigeKilian_local_stage_compatible_symm hhead) ih
  have hcompat₂' : List.Forall₂ feigeKilianLocalStageCompatible
      (phaseList₂.map (feigeKilianCleverLocalResponseStage S Z₂ A g fallback))
      ((phaseList₂.zip Z₁.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A iq.1 iq.2)) := by
    exact hreverse hcompat.2
  have hresponse₂ : List.Forall₂
      (feigeKilianLocalStageMatchesPublic A target) phaseList₂
      (phaseList₂.map (feigeKilianCleverLocalResponseStage S Z₂ A g fallback)) := by
    exact feigeKilian_local_stage_matches_public_of_compatible
      A target phaseList₂ _ _ hcompat₂' hpublic₂
  have happend : ∀ {l₁ l₂ : List (Fin (phase₁.card + phase₂.card))}
      {r₁ r₂ : List (FeigeKilianLocalStage X Y (phase₁.card + phase₂.card))},
      List.Forall₂ (feigeKilianLocalStageMatchesPublic A target) l₁ r₁ →
      List.Forall₂ (feigeKilianLocalStageMatchesPublic A target) l₂ r₂ →
      List.Forall₂ (feigeKilianLocalStageMatchesPublic A target)
        (l₁ ++ l₂) (r₁ ++ r₂) := by
    intro l₁ l₂ r₁ r₂ h₁ h₂
    induction h₁ generalizing l₂ r₂ with
    | nil => exact h₂
    | cons hhead htail ih => exact List.Forall₂.cons hhead (ih h₂)
  have hmatch₁ : List.Forall₂
      (feigeKilianLocalStageMatchesPublic A target)
    (phaseList₁ ++ phaseList₂)
      ((phaseList₁.map (feigeKilianCleverLocalResponseStage S Z₁ A g fallback)) ++
        (phaseList₂.zip Z₁.questions).map (fun iq =>
          feigeKilianCleverLocalObservedStage A iq.1 iq.2)) :=
    happend hresponse₁ hpublic₂
  have hmatch₂ : List.Forall₂
      (feigeKilianLocalStageMatchesPublic A target)
      (phaseList₁ ++ phaseList₂)
      (((phaseList₁.zip Z₂.questions).map (fun iq =>
          feigeKilianCleverLocalObservedStage A iq.1 iq.2)) ++
        phaseList₂.map (feigeKilianCleverLocalResponseStage S Z₂ A g fallback)) :=
    happend hpublic₁ hresponse₂
  have hzip₁ :
      ((phaseList₁.zip Z₂.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A iq.1 iq.2)) =
      (((List.finRange phase₁.card).zip Z₂.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A (Fin.castAdd phase₂.card iq.1) iq.2)) := by
    have hzip₁' : ∀ (l : List (Fin phase₁.card)) (qs : List (X ⊕ Y)),
        ((l.map (Fin.castAdd phase₂.card)).zip qs).map (fun iq =>
          feigeKilianCleverLocalObservedStage A iq.1 iq.2) =
        (l.zip qs).map (fun iq =>
          feigeKilianCleverLocalObservedStage A (Fin.castAdd phase₂.card iq.1) iq.2) := by
      intro l
      induction l with
      | nil => intro qs; simp
      | cons i rest ih =>
          intro qs
          cases qs <;> simp [ih]
    simpa [phaseList₁] using hzip₁' (List.finRange phase₁.card) Z₂.questions
  have hzip₂ :
      ((phaseList₂.zip Z₁.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A iq.1 iq.2)) =
      (((List.finRange phase₂.card).zip Z₁.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A (Fin.natAdd phase₁.card iq.1) iq.2)) := by
    have hzip₂' : ∀ (l : List (Fin phase₂.card)) (qs : List (X ⊕ Y)),
        ((l.map (Fin.natAdd phase₁.card)).zip qs).map (fun iq =>
          feigeKilianCleverLocalObservedStage A iq.1 iq.2) =
        (l.zip qs).map (fun iq =>
          feigeKilianCleverLocalObservedStage A (Fin.natAdd phase₁.card iq.1) iq.2) := by
      intro l
      induction l with
      | nil => intro qs; simp
      | cons i rest ih =>
          intro qs
          cases qs <;> simp [ih]
    simpa [phaseList₂] using hzip₂' (List.finRange phase₂.card) Z₁.questions
  rw [hzip₂] at hmatch₁
  rw [hzip₁] at hmatch₂
  constructor
  · simpa [feigeKilianVisibleIndices, phaseList₁, phaseList₂, Z₁,
      Function.comp_def, feigeKilianCleverVisibleLocalStages₁] using hmatch₁
  · simpa [feigeKilianVisibleIndices, phaseList₁, phaseList₂, Z₂,
      Function.comp_def, feigeKilianCleverVisibleLocalStages₂] using hmatch₂

/-- A successful visible fixed coin on a matching seed `r` gives a strategy accepting the canonical
question sets of `r`.  The matching event and the local public-stage facts are established at the
same seed-dependent visible slots; no seed-independent strategy on source coordinates is used. -/
theorem feigeKilian_canonical_visible_coin_match_implies_strategy
    {Ω X Y P Q : Type*}
    [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    [LinearOrder (X ⊕ Y)]
    {m K b ell : ℕ}
    (S : Finset (X × Y)) (initial : Finset Ω)
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (k : ℕ) (r : Ω)
    (A : AdvicePattern (phase₁.card + phase₂.card) K)
    (choices : (↥A.1) → Finset (X × Y))
    (hchoices : ∀ i, (choices i).Nonempty)
    (sampler : (i : ↥A.1) → Fin b → ↥(choices i))
    (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (target : Fin (phase₁.card + phase₂.card) → Y)
    (accept : X → Y → P → Q → Prop) (d t : ℕ)
    (hysoft : YSoftExtension S accept t)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hk : 0 < k) (hpublicCarrier : 2 * ell * k ≤ t)
    (hlocalCarrier : d * ell ≤ t)
    (hinitial : r ∈ initial)
    (hpattern : ∀ i : Fin (phase₁.card + phase₂.card), i ∈ A.1 ↔
      feigeKilianSourceRunOptionMap
        S
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₂ r' hphase₂).carrier)
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₁ r' hphase₁).carrier)
        (feigeKilianCanonicalVisibleQuestion question phase₁ phase₂)
        (feigeKilianVisiblePhaseOne phase₁.card phase₂.card)
        (feigeKilianVisiblePhaseTwo phase₁.card phase₂.card)
        k r initial (feigeKilianVisibleIndices phase₁.card phase₂.card) i = true)
    (hresponse : ∀ i : ↥A.1,
      feigeKilianCanonicalVisibleQuestion question phase₁ phase₂ r i.1 =
        Sum.inr (target i.1))
    (hcoin : g ∈ feigeKilianSourceResponseCoinMatches A choices sampler
      (fun i => target i.1))
    (hsampler : sampler = feigeKilianSourceResponseCoinSampler A choices hchoices)
    (hchoicesDef : choices =
      feigeKilianSourceRunResponseChoices S
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₂ r' hphase₂).carrier)
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₁ r' hphase₁).carrier)
        (feigeKilianVisiblePhaseOne phase₁.card phase₂.card)
        (feigeKilianVisiblePhaseTwo phase₁.card phase₂.card) r A) :
    let Z₁ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₂ r hphase₂
    let Z₂ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₁ r hphase₁
    ∃ strategy : FeigeKilianCleverStrategy X Y P Q ell,
      feigeKilianCleverVerifierAccepts S accept strategy Z₁ Z₂ := by
  dsimp only
  let questionSlot := feigeKilianCanonicalVisibleQuestion question phase₁ phase₂
  let phaseSlot₁ := feigeKilianVisiblePhaseOne phase₁.card phase₂.card
  let phaseSlot₂ := feigeKilianVisiblePhaseTwo phase₁.card phase₂.card
  let phaseList₁ := (List.finRange phase₁.card).map (Fin.castAdd phase₂.card)
  let phaseList₂ := (List.finRange phase₂.card).map (Fin.natAdd phase₁.card)
  let Z₁ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
    question phase₂ r hphase₂
  let Z₂ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
    question phase₁ r hphase₁
  have hresponse' : ∀ i : ↥A.1,
      questionSlot r i.1 = Sum.inr (target i.1) := by
    simpa [questionSlot] using hresponse
  have hquestions₁ : Z₁.questions = phaseList₂.map (questionSlot r) := by
    simpa [Z₁, phaseList₂, questionSlot, Function.comp_def] using
      (feigeKilian_canonical_phase_questions_eq_visible_right
        question phase₁ phase₂ r hphase₂)
  have hquestions₂ : Z₂.questions = phaseList₁.map (questionSlot r) := by
    simpa [Z₂, phaseList₁, questionSlot, Function.comp_def] using
      (feigeKilian_canonical_phase_questions_eq_visible_left
        question phase₁ phase₂ r hphase₁)
  have hchoice₁ : ∀ i : ↥A.1, i.1 ∈ phaseList₁ →
      choices i = feigeKilianSourceResponseChoices S Z₁.carrier := by
    intro i hi
    have hi' : i.1 ∈ phaseSlot₁ := by
      change i.1 ∈ feigeKilianVisiblePhaseOne phase₁.card phase₂.card
      rw [← feigeKilian_visible_phase_one_toFinset]
      exact List.mem_toFinset.mpr hi
    rw [hchoicesDef]
    simp [feigeKilianSourceRunResponseChoices, phaseSlot₁, Z₁, hi']
  have hchoice₂ : ∀ i : ↥A.1, i.1 ∈ phaseList₂ →
      choices i = feigeKilianSourceResponseChoices S Z₂.carrier := by
    intro i hi
    have hi' : i.1 ∈ phaseSlot₂ := by
      change i.1 ∈ feigeKilianVisiblePhaseTwo phase₁.card phase₂.card
      rw [← feigeKilian_visible_phase_two_toFinset]
      exact List.mem_toFinset.mpr hi
    have hi₁ : i.1 ∉ phaseSlot₁ := by
      intro hi₁
      exact (Finset.disjoint_left.mp
        (feigeKilian_visible_phases_disjoint phase₁.card phase₂.card)) hi₁ hi'
    rw [hchoicesDef]
    simp [feigeKilianSourceRunResponseChoices, phaseSlot₁, phaseSlot₂, Z₂, hi₁, hi']
  have hcompat := feigeKilian_clever_local_process_forall2_of_coin
    S questionSlot r A g fallback phaseList₁ phaseList₂ Z₁ Z₂
    choices choices hchoices hchoices sampler sampler (fun i => target i.1)
    hcoin hcoin hsampler hsampler hresponse' hquestions₁ hquestions₂
    hchoice₁ hchoice₂
  have hzip₁ :
      ((phaseList₁.zip Z₂.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A iq.1 iq.2)) =
      (((List.finRange phase₁.card).zip Z₂.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A (Fin.castAdd phase₂.card iq.1) iq.2)) := by
    have hzip₁' : ∀ (l : List (Fin phase₁.card)) (qs : List (X ⊕ Y)),
        ((l.map (Fin.castAdd phase₂.card)).zip qs).map (fun iq =>
          feigeKilianCleverLocalObservedStage A iq.1 iq.2) =
        (l.zip qs).map (fun iq =>
          feigeKilianCleverLocalObservedStage A (Fin.castAdd phase₂.card iq.1) iq.2) := by
      intro l
      induction l with
      | nil => intro qs; simp
      | cons i rest ih =>
          intro qs
          cases qs <;> simp [ih]
    simpa [phaseList₁] using hzip₁' (List.finRange phase₁.card) Z₂.questions
  have hzip₂ :
      ((phaseList₂.zip Z₁.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A iq.1 iq.2)) =
      (((List.finRange phase₂.card).zip Z₁.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A (Fin.natAdd phase₁.card iq.1) iq.2)) := by
    have hzip₂' : ∀ (l : List (Fin phase₂.card)) (qs : List (X ⊕ Y)),
        ((l.map (Fin.natAdd phase₁.card)).zip qs).map (fun iq =>
          feigeKilianCleverLocalObservedStage A iq.1 iq.2) =
        (l.zip qs).map (fun iq =>
          feigeKilianCleverLocalObservedStage A (Fin.natAdd phase₁.card iq.1) iq.2) := by
      intro l
      induction l with
      | nil => intro qs; simp
      | cons i rest ih =>
          intro qs
          cases qs <;> simp [ih]
    simpa [phaseList₂] using hzip₂' (List.finRange phase₂.card) Z₁.questions
  have hfirst : List.Forall₂ feigeKilianLocalStageCompatible
      ((List.finRange phase₁.card).map (fun j =>
        feigeKilianCleverLocalResponseStage S Z₁ A g fallback
          (Fin.castAdd phase₂.card j)))
      (((List.finRange phase₁.card).zip Z₂.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A (Fin.castAdd phase₂.card iq.1) iq.2)) := by
    rw [hzip₁] at hcompat
    simpa [phaseList₁, Function.comp_def] using hcompat.1
  have hsecond : List.Forall₂ feigeKilianLocalStageCompatible
      (((List.finRange phase₂.card).zip Z₁.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A (Fin.natAdd phase₁.card iq.1) iq.2))
      ((List.finRange phase₂.card).map (fun j =>
        feigeKilianCleverLocalResponseStage S Z₂ A g fallback
          (Fin.natAdd phase₁.card j))) := by
    rw [hzip₂] at hcompat
    simpa [phaseList₂, Function.comp_def] using hcompat.2
  have hmatch := feigeKilian_canonical_visible_stage_matches_of_coin
    S question phase₁ phase₂ hphase₁ hphase₂ A g fallback choices hchoices sampler target r
    hcoin hsampler hresponse hchoicesDef
  have huncovered := feigeKilian_canonical_visible_no_uncovered_of_matching
    S initial question phase₁ phase₂ hphase₁ hphase₂ k r
    A target g fallback hinitial hpattern hresponse
    hmatch.1 hmatch.2
  exact feigeKilian_clever_strategy_of_visible_matching_local_process
    S initial questionSlot k A g fallback Z₁ Z₂ accept d t hysoft hdegree
    hphase₁ hphase₂ hk hpublicCarrier hlocalCarrier hfirst hsecond
    huncovered.1 huncovered.2

/-- The visible run determines an admissible advice pattern and a response target before the
response coin is sampled.  The run gives a target only on announced slots; it is extended to a
total slot map, as the visible stage predicate requires, and the extension is irrelevant off the
announced slots. -/
theorem feigeKilian_canonical_visible_advice_target_binding
    {Ω X Y : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    [LinearOrder (X ⊕ Y)] [Nonempty Y]
    {m K ell : ℕ}
    (S : Finset (X × Y)) (initial : Finset Ω)
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (k : ℕ) (r : Ω)
    (hcount :
      (feigeKilianSourceRun
        S
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₂ r' hphase₂).carrier)
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₁ r' hphase₁).carrier)
        (feigeKilianCanonicalVisibleQuestion question phase₁ phase₂)
        (feigeKilianVisiblePhaseOne phase₁.card phase₂.card)
        (feigeKilianVisiblePhaseTwo phase₁.card phase₂.card)
        k r initial (feigeKilianVisibleIndices phase₁.card phase₂.card)).2.countP
        (fun step => step.2) ≤ K) :
    ∃ pattern : AdvicePattern (phase₁.card + phase₂.card) K,
      ∃ target : Fin (phase₁.card + phase₂.card) → Y,
        (∀ i : Fin (phase₁.card + phase₂.card), i ∈ pattern.1 ↔
          feigeKilianSourceRunOptionMap
            S
            (fun r' =>
              (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                question phase₂ r' hphase₂).carrier)
            (fun r' =>
              (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                question phase₁ r' hphase₁).carrier)
            (feigeKilianCanonicalVisibleQuestion question phase₁ phase₂)
            (feigeKilianVisiblePhaseOne phase₁.card phase₂.card)
            (feigeKilianVisiblePhaseTwo phase₁.card phase₂.card)
            k r initial (feigeKilianVisibleIndices phase₁.card phase₂.card) i = true) ∧
        (∀ i : ↥pattern.1,
          feigeKilianCanonicalVisibleQuestion question phase₁ phase₂ r i.1 =
            Sum.inr (target i.1)) := by
  let questionSlot := feigeKilianCanonicalVisibleQuestion question phase₁ phase₂
  let phaseSlot₁ := feigeKilianVisiblePhaseOne phase₁.card phase₂.card
  let phaseSlot₂ := feigeKilianVisiblePhaseTwo phase₁.card phase₂.card
  let indices := feigeKilianVisibleIndices phase₁.card phase₂.card
  let Zsource₁ : Ω → Finset (X ⊕ Y) := fun r' =>
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₂ r' hphase₂).carrier
  let Zsource₂ : Ω → Finset (X ⊕ Y) := fun r' =>
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₁ r' hphase₁).carrier
  have hnodup : indices.Nodup := by
    exact feigeKilian_visible_indices_nodup phase₁.card phase₂.card
  have hcount' :
      (feigeKilianSourceRun S Zsource₁ Zsource₂ questionSlot
        phaseSlot₁ phaseSlot₂ k r initial indices).2.countP
          (fun step => step.2) ≤ K := by
    simpa [questionSlot, phaseSlot₁, phaseSlot₂, indices, Zsource₁, Zsource₂] using hcount
  obtain ⟨pattern, target₀, hpattern₀, hresponse₀⟩ :=
    feigeKilian_source_run_advice_target_binding
      S Zsource₁ Zsource₂ questionSlot phaseSlot₁ phaseSlot₂ k r initial indices hnodup hcount'
  let target : Fin (phase₁.card + phase₂.card) → Y := fun i =>
    if hi : i ∈ pattern.1 then target₀ ⟨i, hi⟩ else Classical.choice (inferInstance : Nonempty Y)
  refine ⟨pattern, target, ?_, ?_⟩
  · simpa [questionSlot, phaseSlot₁, phaseSlot₂, indices, Zsource₁, Zsource₂] using hpattern₀
  · intro i
    have hresponse := hresponse₀ i
    simpa [target, i.2] using hresponse

/-- The form of `feigeKilian_canonical_visible_coin_match_implies_strategy` for a target defined
only on announced slots: the target is extended to a total visible slot map, and the successful
coin event is preserved. -/
theorem feigeKilian_canonical_visible_coin_match_implies_strategy_of_subtype_target
    {Ω X Y P Q : Type*}
    [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    [LinearOrder (X ⊕ Y)]
    {m K b ell : ℕ}
    (S : Finset (X × Y)) (initial : Finset Ω)
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (k : ℕ) (r : Ω)
    (A : AdvicePattern (phase₁.card + phase₂.card) K)
    (choices : (↥A.1) → Finset (X × Y))
    (hchoices : ∀ i, (choices i).Nonempty)
    (sampler : (i : ↥A.1) → Fin b → ↥(choices i))
    (g : (i : ↥A.1) → Fin b) (fallback : Y)
    (target₀ : (↥A.1) → Y)
    (accept : X → Y → P → Q → Prop) (d t : ℕ)
    (hysoft : YSoftExtension S accept t)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hk : 0 < k) (hpublicCarrier : 2 * ell * k ≤ t)
    (hlocalCarrier : d * ell ≤ t)
    (hinitial : r ∈ initial)
    (hpattern : ∀ i : Fin (phase₁.card + phase₂.card), i ∈ A.1 ↔
      feigeKilianSourceRunOptionMap
        S
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₂ r' hphase₂).carrier)
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₁ r' hphase₁).carrier)
        (feigeKilianCanonicalVisibleQuestion question phase₁ phase₂)
        (feigeKilianVisiblePhaseOne phase₁.card phase₂.card)
        (feigeKilianVisiblePhaseTwo phase₁.card phase₂.card)
        k r initial (feigeKilianVisibleIndices phase₁.card phase₂.card) i = true)
    (hresponse₀ : ∀ i : ↥A.1,
      feigeKilianCanonicalVisibleQuestion question phase₁ phase₂ r i.1 =
        Sum.inr (target₀ i))
    (hcoin₀ : g ∈ feigeKilianSourceResponseCoinMatches A choices sampler target₀)
    (hsampler : sampler = feigeKilianSourceResponseCoinSampler A choices hchoices)
    (hchoicesDef : choices =
      feigeKilianSourceRunResponseChoices S
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₂ r' hphase₂).carrier)
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₁ r' hphase₁).carrier)
        (feigeKilianVisiblePhaseOne phase₁.card phase₂.card)
        (feigeKilianVisiblePhaseTwo phase₁.card phase₂.card) r A) :
    let Z₁ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₂ r hphase₂
    let Z₂ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₁ r hphase₁
    ∃ strategy : FeigeKilianCleverStrategy X Y P Q ell,
      feigeKilianCleverVerifierAccepts S accept strategy Z₁ Z₂ := by
  let target : Fin (phase₁.card + phase₂.card) → Y := fun i =>
    if hi : i ∈ A.1 then target₀ ⟨i, hi⟩ else Classical.choice (inferInstance : Nonempty Y)
  have hext : ∀ i : ↥A.1, target i.1 = target₀ i := by
    intro i
    simp [target, i.2]
  have hresponse : ∀ i : ↥A.1,
      feigeKilianCanonicalVisibleQuestion question phase₁ phase₂ r i.1 =
        Sum.inr (target i.1) := by
    intro i
    calc
      feigeKilianCanonicalVisibleQuestion question phase₁ phase₂ r i.1 =
          Sum.inr (target₀ i) := hresponse₀ i
      _ = Sum.inr (target i.1) := congrArg Sum.inr (hext i).symm
  have hcoin := feigeKilian_source_response_coin_matches_of_target_extension
    A choices sampler g target₀ target hext hcoin₀
  exact feigeKilian_canonical_visible_coin_match_implies_strategy
    S initial question phase₁ phase₂ hphase₁ hphase₂ k r A choices hchoices sampler g fallback
    target accept d t hysoft hdegree hk hpublicCarrier hlocalCarrier hinitial hpattern hresponse
    hcoin hsampler hchoicesDef

/-- The visible run has the same seed-averaged advice-plus-response mass as the paper's ordered run,
`1 / (∑_{j ≤ K} C(N, j)) * (1 / (d ℓ))^K` with `N = phase₁.card + phase₂.card` visible slots.  The
canonical phase objects supply the bounds on the role-specific choice sets. -/
theorem feigeKilian_canonical_visible_run_fixed_coin_mass_average_lower_bound
    {Ω X Y : Type*}
    [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    [LinearOrder (X ⊕ Y)]
    {m K ell : ℕ}
    (S : Finset (X × Y)) (R : Finset Ω)
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (k : ℕ) (d : ℕ) (indices : List (Fin (phase₁.card + phase₂.card)))
    (hR : R.Nonempty) (hnodup : indices.Nodup)
    (hcount : ∀ r ∈ R,
      (feigeKilianSourceRun
        S
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₂ r' hphase₂).carrier)
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₁ r' hphase₁).carrier)
        (feigeKilianCanonicalVisibleQuestion question phase₁ phase₂)
        (feigeKilianVisiblePhaseOne phase₁.card phase₂.card)
        (feigeKilianVisiblePhaseTwo phase₁.card phase₂.card)
        k r R indices).2.countP
        (fun step => step.2) ≤ K)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hd : 0 < d) (hell : 0 < ell) :
    ∃ AOf : (↥R) → AdvicePattern (phase₁.card + phase₂.card) K,
      ∃ targetOf : ∀ r : ↥R, (↥(AOf r).1) → Y,
        ∃ samplerOf : ∀ r : ↥R,
          (i : ↥(AOf r).1) → Fin (d * ell) →
            ↥(feigeKilianSourceRunResponseChoices
              S
              (fun r' =>
                (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                  question phase₂ r' hphase₂).carrier)
              (fun r' =>
                (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                  question phase₁ r' hphase₁).carrier)
              (feigeKilianVisiblePhaseOne phase₁.card phase₂.card)
              (feigeKilianVisiblePhaseTwo phase₁.card phase₂.card) r.1 (AOf r) i),
          (∀ r i, Function.Surjective (samplerOf r i)) ∧
          (1 : ℝ) / (∑ j ∈ Finset.range (K + 1),
              Nat.choose (phase₁.card + phase₂.card) j) *
              (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
            1 / (Fintype.card (↥R) : ℝ) *
              ∑ r : ↥R,
                feigeKilianSourceSeedFixedCoinGuessMass
                  (b := d * ell) AOf
                  (fun r i =>
                    feigeKilianSourceRunResponseChoices
                      S
                      (fun r' =>
                        (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                          question phase₂ r' hphase₂).carrier)
                      (fun r' =>
                        (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                          question phase₁ r' hphase₁).carrier)
                      (feigeKilianVisiblePhaseOne phase₁.card phase₂.card)
                      (feigeKilianVisiblePhaseTwo phase₁.card phase₂.card)
                      r.1 (AOf r) i)
                  samplerOf targetOf r := by
  let questionSlot := feigeKilianCanonicalVisibleQuestion question phase₁ phase₂
  let phaseSlot₁ := feigeKilianVisiblePhaseOne phase₁.card phase₂.card
  let phaseSlot₂ := feigeKilianVisiblePhaseTwo phase₁.card phase₂.card
  let Zsource₁ : Ω → Finset (X ⊕ Y) := fun r' =>
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₂ r' hphase₂).carrier
  let Zsource₂ : Ω → Finset (X ⊕ Y) := fun r' =>
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₁ r' hphase₁).carrier
  have hZ₁ : ∀ r ∈ R, (Zsource₁ r).card ≤ ell := by
    intro r hr
    exact FeigeKilianCleverQuestionSet.carrier_card_le
      (FeigeKilianCleverQuestionSet.ofCanonicalPhase question phase₂ r hphase₂)
  have hZ₂ : ∀ r ∈ R, (Zsource₂ r).card ≤ ell := by
    intro r hr
    exact FeigeKilianCleverQuestionSet.carrier_card_le
      (FeigeKilianCleverQuestionSet.ofCanonicalPhase question phase₁ r hphase₁)
  have hrun : ∀ r ∈ R,
      (feigeKilianSourceRun
        S Zsource₁ Zsource₂ questionSlot phaseSlot₁ phaseSlot₂ k r R indices).2.countP
        (fun step => step.2) ≤ K := by
    simpa [questionSlot, phaseSlot₁, phaseSlot₂, Zsource₁, Zsource₂] using hcount
  obtain ⟨AOf, targetOf, samplerOf, hsurjective, hmass⟩ :=
    feigeKilian_source_run_fixed_coin_mass_average_lower_bound
      S Zsource₁ Zsource₂ questionSlot phaseSlot₁ phaseSlot₂ k R indices d ell hR hnodup hrun
      hdegree hZ₁ hZ₂ hd hell
  refine ⟨AOf, targetOf, samplerOf, ?_⟩
  constructor
  · exact hsurjective
  · simpa [questionSlot, phaseSlot₁, phaseSlot₂, Zsource₁, Zsource₂] using hmass

/-- The response event of seed `r` for advice pattern `A` and coin `g` on the visible run: some
target on the announced slots equals the visible questions at `r`, the response choices are
nonempty, and `g` samples that target.  The target and sampler are bound existentially on the
announced slots only, so the event needs no target map away from them. -/
noncomputable def feigeKilianCanonicalVisibleResponseGuessEvent
    {Ω X Y : Type*}
    [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [LinearOrder (X ⊕ Y)]
    {m K b ell : ℕ}
    (S : Finset (X × Y))
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (r : Ω) (A : AdvicePattern (phase₁.card + phase₂.card) K)
    (g : (i : ↥A.1) → Fin b) : Prop :=
  let choices : (↥A.1) → Finset (X × Y) := fun i =>
    feigeKilianSourceRunResponseChoices S
      (fun r' =>
        (FeigeKilianCleverQuestionSet.ofCanonicalPhase
          question phase₂ r' hphase₂).carrier)
      (fun r' =>
        (FeigeKilianCleverQuestionSet.ofCanonicalPhase
          question phase₁ r' hphase₁).carrier)
      (feigeKilianVisiblePhaseOne phase₁.card phase₂.card)
      (feigeKilianVisiblePhaseTwo phase₁.card phase₂.card) r A
      i
  ∃ target : (↥A.1) → Y,
    ∃ hchoices : ∀ i, (choices i).Nonempty,
      (∀ i : ↥A.1,
        feigeKilianCanonicalVisibleQuestion question phase₁ phase₂ r i.1 =
          Sum.inr (target i)) ∧
        g ∈ feigeKilianSourceResponseCoinMatches A choices
          (feigeKilianSourceResponseCoinSampler (b := b) A choices hchoices) target

/-- The two finite pigeonhole steps of Feige--Kilian's Lemma-12 analysis, applied to the visible
run: some advice pattern `A` and coin `g` have a response event shared by a fraction at least
`1 / (∑_{j ≤ K} C(N, j)) * (1 / (d ℓ))^K` of the seeds, with `N = phase₁.card + phase₂.card`. -/
theorem feigeKilian_canonical_visible_common_advice_coin_mass_lower_bound
    {Ω X Y : Type*}
    [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    [LinearOrder (X ⊕ Y)]
    {m K ell : ℕ}
    (S : Finset (X × Y)) (R : Finset Ω)
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (k : ℕ) (d : ℕ)
    (hR : R.Nonempty)
    (hcount : ∀ r ∈ R,
      (feigeKilianSourceRun
        S
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₂ r' hphase₂).carrier)
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₁ r' hphase₁).carrier)
        (feigeKilianCanonicalVisibleQuestion question phase₁ phase₂)
        (feigeKilianVisiblePhaseOne phase₁.card phase₂.card)
        (feigeKilianVisiblePhaseTwo phase₁.card phase₂.card)
        k r R (feigeKilianVisibleIndices phase₁.card phase₂.card)).2.countP
        (fun step => step.2) ≤ K)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hd : 0 < d) (hell : 0 < ell) :
    ∃ patternOf : (↥R) → AdvicePattern (phase₁.card + phase₂.card) K,
      (∀ r : ↥R, ∀ i : Fin (phase₁.card + phase₂.card), i ∈ (patternOf r).1 ↔
        feigeKilianSourceRunOptionMap
          S
          (fun r' =>
            (FeigeKilianCleverQuestionSet.ofCanonicalPhase
              question phase₂ r' hphase₂).carrier)
          (fun r' =>
            (FeigeKilianCleverQuestionSet.ofCanonicalPhase
              question phase₁ r' hphase₁).carrier)
          (feigeKilianCanonicalVisibleQuestion question phase₁ phase₂)
          (feigeKilianVisiblePhaseOne phase₁.card phase₂.card)
          (feigeKilianVisiblePhaseTwo phase₁.card phase₂.card)
          k r.1 R (feigeKilianVisibleIndices phase₁.card phase₂.card) i = true) ∧
      ∃ A : AdvicePattern (phase₁.card + phase₂.card) K,
        ∃ g : (i : ↥A.1) → Fin (d * ell),
          (1 : ℝ) / (∑ j ∈ Finset.range (K + 1),
              Nat.choose (phase₁.card + phase₂.card) j) *
              (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
            (feigeKilianSourceCommonGuessCarrier
              (Finset.univ : Finset (↥R)) patternOf
              (fun r A g =>
                feigeKilianCanonicalVisibleResponseGuessEvent
                  S question phase₁ phase₂ hphase₁ hphase₂ r.1 A g)
              A g).card /
              (Fintype.card (↥R) : ℝ) := by
  classical
  let questionSlot := feigeKilianCanonicalVisibleQuestion question phase₁ phase₂
  let phaseSlot₁ := feigeKilianVisiblePhaseOne phase₁.card phase₂.card
  let phaseSlot₂ := feigeKilianVisiblePhaseTwo phase₁.card phase₂.card
  let indices' := feigeKilianVisibleIndices phase₁.card phase₂.card
  have hnodup : indices'.Nodup := by
    exact feigeKilian_visible_indices_nodup phase₁.card phase₂.card
  let Zsource₁ : Ω → Finset (X ⊕ Y) := fun r' =>
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₂ r' hphase₂).carrier
  let Zsource₂ : Ω → Finset (X ⊕ Y) := fun r' =>
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₁ r' hphase₁).carrier
  have hZ₁ : ∀ r ∈ R, (Zsource₁ r).card ≤ ell := by
    intro r hr
    exact FeigeKilianCleverQuestionSet.carrier_card_le
      (FeigeKilianCleverQuestionSet.ofCanonicalPhase question phase₂ r hphase₂)
  have hZ₂ : ∀ r ∈ R, (Zsource₂ r).card ≤ ell := by
    intro r hr
    exact FeigeKilianCleverQuestionSet.carrier_card_le
      (FeigeKilianCleverQuestionSet.ofCanonicalPhase question phase₁ r hphase₁)
  have hrun : ∀ r ∈ R,
      (feigeKilianSourceRun
        S Zsource₁ Zsource₂ questionSlot phaseSlot₁ phaseSlot₂ k r R indices').2.countP
        (fun step => step.2) ≤ K := by
    simpa [questionSlot, phaseSlot₁, phaseSlot₂, indices', Zsource₁, Zsource₂] using hcount
  have hbinding : ∀ r : ↥R, ∃ A : AdvicePattern (phase₁.card + phase₂.card) K,
      ∃ target : (↥A.1) → Y,
        (∀ i : Fin (phase₁.card + phase₂.card), i ∈ A.1 ↔
          feigeKilianSourceRunOptionMap
            S Zsource₁ Zsource₂ questionSlot phaseSlot₁ phaseSlot₂ k r.1 R indices' i = true) ∧
        (∀ i : ↥A.1, questionSlot r.1 i.1 = Sum.inr (target i)) := by
    intro r
    exact feigeKilian_source_run_advice_target_binding
      S Zsource₁ Zsource₂ questionSlot phaseSlot₁ phaseSlot₂ k r.1 R indices'
      hnodup (hrun r.1 r.2)
  let patternOf : (↥R) → AdvicePattern (phase₁.card + phase₂.card) K := fun r =>
    Classical.choose (hbinding r)
  have htarget_binding : ∀ r : ↥R,
      ∃ target : (↥(patternOf r).1) → Y,
        (∀ i : Fin (phase₁.card + phase₂.card), i ∈ (patternOf r).1 ↔
          feigeKilianSourceRunOptionMap
            S Zsource₁ Zsource₂ questionSlot phaseSlot₁ phaseSlot₂ k r.1 R indices' i = true) ∧
        (∀ i : ↥(patternOf r).1, questionSlot r.1 i.1 = Sum.inr (target i)) := by
    intro r
    simpa [patternOf] using (Classical.choose_spec (hbinding r))
  let targetOf : ∀ r : ↥R, (↥(patternOf r).1) → Y := fun r =>
    Classical.choose (htarget_binding r)
  have htarget_spec : ∀ r : ↥R,
      (∀ i : Fin (phase₁.card + phase₂.card), i ∈ (patternOf r).1 ↔
        feigeKilianSourceRunOptionMap
          S Zsource₁ Zsource₂ questionSlot phaseSlot₁ phaseSlot₂ k r.1 R indices' i = true) ∧
      (∀ i : ↥(patternOf r).1, questionSlot r.1 i.1 = Sum.inr (targetOf r i)) := by
    intro r
    constructor
    · exact (Classical.choose_spec (htarget_binding r)).1
    · intro i
      rcases i with ⟨i, hi⟩
      change questionSlot r.1 i =
        Sum.inr (Classical.choose (htarget_binding r) ⟨i, hi⟩)
      exact (Classical.choose_spec (htarget_binding r)).2 ⟨i, hi⟩
  let choicesOf : ∀ r : ↥R, (↥(patternOf r).1) → Finset (X × Y) := fun r i =>
    feigeKilianSourceRunResponseChoices
      S Zsource₁ Zsource₂ phaseSlot₁ phaseSlot₂ r.1 (patternOf r) i
  have hchoice_data : ∀ r : ↥R,
      (∀ i, (choicesOf r i).card ≤ d * ell) ∧
        (∀ i, ∃ p ∈ choicesOf r i, p.2 = targetOf r i) := by
    intro r
    have hrunChoice := feigeKilian_source_run_response_choice_mass
      S Zsource₁ Zsource₂ questionSlot phaseSlot₁ phaseSlot₂ k r.1 R indices'
      (patternOf r) (targetOf r) hnodup (htarget_spec r).1 (htarget_spec r).2 d ell hdegree
      (hZ₁ r.1 r.2) (hZ₂ r.1 r.2) hd hell
    exact ⟨by simpa [choicesOf] using hrunChoice.1,
      by simpa [choicesOf] using hrunChoice.2.1⟩
  have hchoicesOf : ∀ r : ↥R, ∀ i, (choicesOf r i).Nonempty := by
    intro r i
    rcases (hchoice_data r).2 i with ⟨p, hp, _⟩
    exact ⟨p, hp⟩
  let samplerOf : ∀ r : ↥R,
      (i : ↥(patternOf r).1) → Fin (d * ell) → ↥(choicesOf r i) := fun r =>
    feigeKilianSourceResponseCoinSampler
      (b := d * ell) (patternOf r) (choicesOf r) (hchoicesOf r)
  let responseEvent : (↥R) →
      (A : AdvicePattern (phase₁.card + phase₂.card) K) →
        ((i : ↥A.1) → Fin (d * ell)) → Prop := fun r A g =>
    feigeKilianCanonicalVisibleResponseGuessEvent
      S question phase₁ phase₂ hphase₁ hphase₂ r.1 A g
  have hresponseEvent : ∀ r : ↥R, ∃ g, responseEvent r (patternOf r) g := by
    intro r
    have hcoin := feigeKilian_source_response_coin_experiment
      (patternOf r) (choicesOf r) (targetOf r) (hchoicesOf r)
      (hchoice_data r).1 (hchoice_data r).2 (Nat.mul_pos hd hell)
    have hsurjective : ∀ i, Function.Surjective (samplerOf r i) := by
      simpa [samplerOf] using hcoin.1
    have hgood : ∀ i : ↥(patternOf r).1, ∃ u : Fin (d * ell),
        (samplerOf r i u).1.2 = targetOf r i := by
      intro i
      rcases (hchoice_data r).2 i with ⟨p, hp, htarget⟩
      rcases hsurjective i ⟨p, hp⟩ with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      rw [hu]
      exact htarget
    let g₀ : (i : ↥(patternOf r).1) → Fin (d * ell) := fun i =>
      Classical.choose (hgood i)
    have hg₀ : g₀ ∈ feigeKilianSourceResponseCoinMatches
        (patternOf r) (choicesOf r) (samplerOf r) (targetOf r) := by
      rw [feigeKilian_source_response_coin_matches_iff]
      intro i
      exact Classical.choose_spec (hgood i)
    refine ⟨g₀, ?_⟩
    refine ⟨targetOf r, hchoicesOf r, ?_, ?_⟩
    · simpa [responseEvent, feigeKilianCanonicalVisibleResponseGuessEvent, questionSlot] using
        (htarget_spec r).2
    · simpa [responseEvent, feigeKilianCanonicalVisibleResponseGuessEvent, choicesOf, samplerOf]
        using hg₀
  obtain ⟨r₀, hr₀⟩ := hR
  have huniv : (Finset.univ : Finset (↥R)).Nonempty := by
    exact ⟨⟨r₀, hr₀⟩, Finset.mem_univ _⟩
  have hcommon := feigeKilian_source_common_advice_coin_mass_lower_bound
    (R := (Finset.univ : Finset (↥R))) patternOf responseEvent huniv
      (Nat.mul_pos hd hell) (by
        intro r hr
        exact hresponseEvent r)
  have hpatternOf : ∀ r : ↥R, ∀ i : Fin (phase₁.card + phase₂.card),
      i ∈ (patternOf r).1 ↔
        feigeKilianSourceRunOptionMap
          S Zsource₁ Zsource₂ questionSlot phaseSlot₁ phaseSlot₂ k r.1 R indices' i = true := by
    intro r i
    exact (htarget_spec r).1 i
  refine ⟨patternOf, ?_, ?_⟩
  · simpa [questionSlot, phaseSlot₁, phaseSlot₂, indices', Zsource₁, Zsource₂] using hpatternOf
  ·
    simpa [responseEvent] using hcommon

/-- One fixed strategy accepts every seed of the common advice/coin carrier.  The target extension
is chosen separately for each seed of the carrier, but the strategy is constructed once from the
common advice pattern and response coin. -/
theorem feigeKilian_canonical_visible_common_strategy_on_matching_carrier
    {Ω X Y P Q : Type*}
    [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    [LinearOrder (X ⊕ Y)]
    {m K ell : ℕ}
    (S : Finset (X × Y)) (R : Finset Ω)
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (k d t : ℕ)
    (A : AdvicePattern (phase₁.card + phase₂.card) K)
    (g : (i : ↥A.1) → Fin (d * ell)) (fallback : Y)
    (patternOf : (↥R) → AdvicePattern (phase₁.card + phase₂.card) K)
    (hpatternOf : ∀ r : ↥R, ∀ i : Fin (phase₁.card + phase₂.card),
      i ∈ (patternOf r).1 ↔
        feigeKilianSourceRunOptionMap
          S
          (fun r' =>
            (FeigeKilianCleverQuestionSet.ofCanonicalPhase
              question phase₂ r' hphase₂).carrier)
          (fun r' =>
            (FeigeKilianCleverQuestionSet.ofCanonicalPhase
              question phase₁ r' hphase₁).carrier)
          (feigeKilianCanonicalVisibleQuestion question phase₁ phase₂)
          (feigeKilianVisiblePhaseOne phase₁.card phase₂.card)
          (feigeKilianVisiblePhaseTwo phase₁.card phase₂.card)
          k r.1 R (feigeKilianVisibleIndices phase₁.card phase₂.card) i = true)
    (accept : X → Y → P → Q → Prop) (hysoft : YSoftExtension S accept t)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hk : 0 < k) (hpublicCarrier : 2 * ell * k ≤ t)
    (hlocalCarrier : d * ell ≤ t) :
    ∃ strategy : FeigeKilianCleverStrategy X Y P Q ell,
      ∀ r : ↥R,
        r ∈ feigeKilianSourceCommonGuessCarrier
          (Finset.univ : Finset (↥R)) patternOf
          (fun r A g =>
            feigeKilianCanonicalVisibleResponseGuessEvent
              S question phase₁ phase₂ hphase₁ hphase₂ r.1 A g)
          A g →
          feigeKilianCleverVerifierAccepts S accept strategy
            (FeigeKilianCleverQuestionSet.ofCanonicalPhase
              question phase₂ r.1 hphase₂)
            (FeigeKilianCleverQuestionSet.ofCanonicalPhase
              question phase₁ r.1 hphase₁) := by
  classical
  let questionSlot := feigeKilianCanonicalVisibleQuestion question phase₁ phase₂
  let phaseSlot₁ := feigeKilianVisiblePhaseOne phase₁.card phase₂.card
  let phaseSlot₂ := feigeKilianVisiblePhaseTwo phase₁.card phase₂.card
  let cover₁ : FeigeKilianCleverQuestionSet X Y ell → Finset Y :=
    feigeKilianCleverVisibleLocalCover₁ S R questionSlot k A g fallback
  let cover₂ : FeigeKilianCleverQuestionSet X Y ell → Finset Y :=
    feigeKilianCleverVisibleLocalCover₂ S R questionSlot k A g fallback
  have hcover₁ : ∀ Z, (cover₁ Z).card ≤ t := by
    intro Z
    exact (feigeKilian_clever_visible_local_cover₁_card_le
      S R questionSlot k A g fallback Z hphase₁ hphase₂ hk).trans hpublicCarrier
  have hcover₂ : ∀ Z, (cover₂ Z).card ≤ t := by
    intro Z
    exact (feigeKilian_clever_visible_local_cover₂_card_le
      S R questionSlot k A g fallback Z hphase₁ hphase₂ hk).trans hpublicCarrier
  obtain ⟨strategy, hstrategy⟩ := feigeKilian_clever_strategy_of_local_y_covers
    S cover₁ cover₂ accept d t hysoft hcover₁ hcover₂ hlocalCarrier hdegree
  refine ⟨strategy, ?_⟩
  intro r hr
  have hrdata : patternOf r = A ∧
      feigeKilianCanonicalVisibleResponseGuessEvent
        S question phase₁ phase₂ hphase₁ hphase₂ r.1 A g := by
    simpa [feigeKilianSourceCommonGuessCarrier] using hr
  have hpattern : ∀ i : Fin (phase₁.card + phase₂.card), i ∈ A.1 ↔
      feigeKilianSourceRunOptionMap
        S
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₂ r' hphase₂).carrier)
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₁ r' hphase₁).carrier)
        questionSlot phaseSlot₁ phaseSlot₂ k r.1 R
          (feigeKilianVisibleIndices phase₁.card phase₂.card) i = true := by
    intro i
    simpa [hrdata.1, questionSlot, phaseSlot₁, phaseSlot₂] using hpatternOf r i
  have hevent := hrdata.2
  dsimp [feigeKilianCanonicalVisibleResponseGuessEvent] at hevent
  rcases hevent with ⟨target₀, hchoices₀, hresponse₀, hcoin₀⟩
  let choices : (↥A.1) → Finset (X × Y) := fun i =>
    feigeKilianSourceRunResponseChoices S
      (fun r' =>
        (FeigeKilianCleverQuestionSet.ofCanonicalPhase
          question phase₂ r' hphase₂).carrier)
      (fun r' =>
        (FeigeKilianCleverQuestionSet.ofCanonicalPhase
          question phase₁ r' hphase₁).carrier)
      phaseSlot₁ phaseSlot₂ r.1 A i
  have hcoin₀' : g ∈ feigeKilianSourceResponseCoinMatches A choices
      (feigeKilianSourceResponseCoinSampler (b := d * ell) A choices hchoices₀)
      target₀ := by
    simpa [choices, phaseSlot₁, phaseSlot₂] using hcoin₀
  let sampler : (i : ↥A.1) → Fin (d * ell) → ↥(choices i) :=
    feigeKilianSourceResponseCoinSampler A choices hchoices₀
  have hsampler : sampler =
      feigeKilianSourceResponseCoinSampler A choices hchoices₀ := by
    rfl
  let target : Fin (phase₁.card + phase₂.card) → Y := fun i =>
    if hi : i ∈ A.1 then target₀ ⟨i, hi⟩ else fallback
  have hext : ∀ i : ↥A.1, target i.1 = target₀ i := by
    intro i
    simp [target, i.2]
  have hcoin : g ∈ feigeKilianSourceResponseCoinMatches A choices sampler
      (fun i => target i.1) := by
    exact feigeKilian_source_response_coin_matches_of_target_extension
      A choices sampler g target₀ target hext hcoin₀'
  have hchoicesDef : choices =
      feigeKilianSourceRunResponseChoices S
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₂ r' hphase₂).carrier)
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₁ r' hphase₁).carrier)
        phaseSlot₁ phaseSlot₂ r.1 A := by
    rfl
  have hresponse : ∀ i : ↥A.1,
      questionSlot r.1 i.1 = Sum.inr (target i.1) := by
    intro i
    calc
      questionSlot r.1 i.1 =
          feigeKilianCanonicalVisibleQuestion question phase₁ phase₂ r.1 i.1 := rfl
      _ = Sum.inr (target₀ i) := hresponse₀ i
      _ = Sum.inr (target i.1) := congrArg Sum.inr (hext i).symm
  let phaseList₁ := (List.finRange phase₁.card).map (Fin.castAdd phase₂.card)
  let phaseList₂ := (List.finRange phase₂.card).map (Fin.natAdd phase₁.card)
  let Z₁ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
    question phase₂ r.1 hphase₂
  let Z₂ := FeigeKilianCleverQuestionSet.ofCanonicalPhase
    question phase₁ r.1 hphase₁
  have hquestions₁ : Z₁.questions = phaseList₂.map (questionSlot r.1) := by
    simpa [Z₁, phaseList₂, questionSlot, Function.comp_def] using
      (feigeKilian_canonical_phase_questions_eq_visible_right
        question phase₁ phase₂ r.1 hphase₂)
  have hquestions₂ : Z₂.questions = phaseList₁.map (questionSlot r.1) := by
    simpa [Z₂, phaseList₁, questionSlot, Function.comp_def] using
      (feigeKilian_canonical_phase_questions_eq_visible_left
        question phase₁ phase₂ r.1 hphase₁)
  have hchoice₁ : ∀ i : ↥A.1, i.1 ∈ phaseList₁ →
      choices i = feigeKilianSourceResponseChoices S Z₁.carrier := by
    intro i hi
    have hi' : i.1 ∈ phaseSlot₁ := by
      change i.1 ∈ feigeKilianVisiblePhaseOne phase₁.card phase₂.card
      rw [← feigeKilian_visible_phase_one_toFinset]
      exact List.mem_toFinset.mpr hi
    rw [hchoicesDef]
    simp [feigeKilianSourceRunResponseChoices, phaseSlot₁, Z₁, hi']
  have hchoice₂ : ∀ i : ↥A.1, i.1 ∈ phaseList₂ →
      choices i = feigeKilianSourceResponseChoices S Z₂.carrier := by
    intro i hi
    have hi' : i.1 ∈ phaseSlot₂ := by
      change i.1 ∈ feigeKilianVisiblePhaseTwo phase₁.card phase₂.card
      rw [← feigeKilian_visible_phase_two_toFinset]
      exact List.mem_toFinset.mpr hi
    have hi₁ : i.1 ∉ phaseSlot₁ := by
      intro hi₁
      exact (Finset.disjoint_left.mp
        (feigeKilian_visible_phases_disjoint phase₁.card phase₂.card)) hi₁ hi'
    rw [hchoicesDef]
    simp [feigeKilianSourceRunResponseChoices, phaseSlot₁, phaseSlot₂, Z₂, hi₁, hi']
  have hcompat := feigeKilian_clever_local_process_forall2_of_coin
    S questionSlot r.1 A g fallback phaseList₁ phaseList₂ Z₁ Z₂
    choices choices hchoices₀ hchoices₀ sampler sampler (fun i => target i.1)
    hcoin hcoin hsampler hsampler hresponse hquestions₁ hquestions₂
    hchoice₁ hchoice₂
  have hzip₁ :
      ((phaseList₁.zip Z₂.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A iq.1 iq.2)) =
      (((List.finRange phase₁.card).zip Z₂.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A (Fin.castAdd phase₂.card iq.1) iq.2)) := by
    have hzip₁' : ∀ (l : List (Fin phase₁.card)) (qs : List (X ⊕ Y)),
        ((l.map (Fin.castAdd phase₂.card)).zip qs).map (fun iq =>
          feigeKilianCleverLocalObservedStage A iq.1 iq.2) =
        (l.zip qs).map (fun iq =>
          feigeKilianCleverLocalObservedStage A (Fin.castAdd phase₂.card iq.1) iq.2) := by
      intro l
      induction l with
      | nil => intro qs; simp
      | cons i rest ih =>
          intro qs
          cases qs <;> simp [ih]
    simpa [phaseList₁] using hzip₁' (List.finRange phase₁.card) Z₂.questions
  have hzip₂ :
      ((phaseList₂.zip Z₁.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A iq.1 iq.2)) =
      (((List.finRange phase₂.card).zip Z₁.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A (Fin.natAdd phase₁.card iq.1) iq.2)) := by
    have hzip₂' : ∀ (l : List (Fin phase₂.card)) (qs : List (X ⊕ Y)),
        ((l.map (Fin.natAdd phase₁.card)).zip qs).map (fun iq =>
          feigeKilianCleverLocalObservedStage A iq.1 iq.2) =
        (l.zip qs).map (fun iq =>
          feigeKilianCleverLocalObservedStage A (Fin.natAdd phase₁.card iq.1) iq.2) := by
      intro l
      induction l with
      | nil => intro qs; simp
      | cons i rest ih =>
          intro qs
          cases qs <;> simp [ih]
    simpa [phaseList₂] using hzip₂' (List.finRange phase₂.card) Z₁.questions
  have hfirst : List.Forall₂ feigeKilianLocalStageCompatible
      ((List.finRange phase₁.card).map (fun j =>
        feigeKilianCleverLocalResponseStage S Z₁ A g fallback
          (Fin.castAdd phase₂.card j)))
      (((List.finRange phase₁.card).zip Z₂.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A (Fin.castAdd phase₂.card iq.1) iq.2)) := by
    rw [hzip₁] at hcompat
    simpa [phaseList₁, Function.comp_def] using hcompat.1
  have hsecond : List.Forall₂ feigeKilianLocalStageCompatible
      (((List.finRange phase₂.card).zip Z₁.questions).map (fun iq =>
        feigeKilianCleverLocalObservedStage A (Fin.natAdd phase₁.card iq.1) iq.2))
      ((List.finRange phase₂.card).map (fun j =>
        feigeKilianCleverLocalResponseStage S Z₂ A g fallback
          (Fin.natAdd phase₁.card j))) := by
    rw [hzip₂] at hcompat
    simpa [phaseList₂, Function.comp_def] using hcompat.2
  have hmatch := feigeKilian_canonical_visible_stage_matches_of_coin
    S question phase₁ phase₂ hphase₁ hphase₂ A g fallback choices hchoices₀ sampler target r.1
    hcoin hsampler hresponse hchoicesDef
  have huncovered := feigeKilian_canonical_visible_no_uncovered_of_matching
    S R question phase₁ phase₂ hphase₁ hphase₂ k r.1
    A target g fallback r.2 hpattern hresponse hmatch.1 hmatch.2
  have hcoverEq : cover₁ Z₁ = cover₂ Z₂ := by
    exact feigeKilian_clever_visible_local_covers_eq_of_matching
      S R questionSlot k A g fallback Z₁ Z₂ hfirst hsecond
  have haccept := hstrategy Z₁ Z₂ hcoverEq huncovered.1 huncovered.2
  simpa [Z₁, Z₂] using haccept

/-- The Section-4 success bound for a finite seed set `R`, assuming the visible run uses option 2
at most `K` times on every seed: one common strategy is accepted on a fraction at least
`1 / (∑_{j ≤ K} C(N, j)) * (1 / (d ℓ))^K` of `R`, with `N = phase₁.card + phase₂.card`.  The
proof shows that the common Lemma-12 carrier is contained in the set of accepted seeds. -/
theorem feigeKilian_canonical_visible_common_strategy_success_mass_lower_bound
    {Ω X Y P Q : Type*}
    [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    [LinearOrder (X ⊕ Y)]
    {m K ell : ℕ}
    (S : Finset (X × Y)) (R : Finset Ω)
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (k d t : ℕ)
    (hR : R.Nonempty)
    (hcount : ∀ r ∈ R,
      (feigeKilianSourceRun
        S
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₂ r' hphase₂).carrier)
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₁ r' hphase₁).carrier)
        (feigeKilianCanonicalVisibleQuestion question phase₁ phase₂)
        (feigeKilianVisiblePhaseOne phase₁.card phase₂.card)
        (feigeKilianVisiblePhaseTwo phase₁.card phase₂.card)
        k r R (feigeKilianVisibleIndices phase₁.card phase₂.card)).2.countP
        (fun step => step.2) ≤ K)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hd : 0 < d) (hell : 0 < ell) (fallback : Y)
    (accept : X → Y → P → Q → Prop) (hysoft : YSoftExtension S accept t)
    (hk : 0 < k) (hpublicCarrier : 2 * ell * k ≤ t)
    (hlocalCarrier : d * ell ≤ t) :
    ∃ strategy : FeigeKilianCleverStrategy X Y P Q ell,
      ∃ A : AdvicePattern (phase₁.card + phase₂.card) K,
        ∃ _g : (i : ↥A.1) → Fin (d * ell),
          (1 : ℝ) / (∑ j ∈ Finset.range (K + 1),
              Nat.choose (phase₁.card + phase₂.card) j) *
              (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
            (Finset.filter (fun r : ↥R =>
              feigeKilianCleverVerifierAccepts S accept strategy
                (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                  question phase₂ r.1 hphase₂)
                (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                  question phase₁ r.1 hphase₁))
              (Finset.univ : Finset (↥R))).card /
              (Fintype.card (↥R) : ℝ) := by
  obtain ⟨patternOf, hpatternOf, A, g, hmass⟩ :=
    feigeKilian_canonical_visible_common_advice_coin_mass_lower_bound
      S R question phase₁ phase₂ hphase₁ hphase₂ k d hR hcount hdegree hd hell
  obtain ⟨strategy, hstrategy⟩ :=
    feigeKilian_canonical_visible_common_strategy_on_matching_carrier
      S R question phase₁ phase₂ hphase₁ hphase₂ k d t A g fallback patternOf
      hpatternOf accept hysoft hdegree hk hpublicCarrier hlocalCarrier
  let commonCarrier : Finset (↥R) :=
    feigeKilianSourceCommonGuessCarrier
      (Finset.univ : Finset (↥R)) patternOf
      (fun r A g =>
        feigeKilianCanonicalVisibleResponseGuessEvent
          S question phase₁ phase₂ hphase₁ hphase₂ r.1 A g) A g
  let acceptedCarrier : Finset (↥R) :=
    (Finset.univ : Finset (↥R)).filter (fun r =>
      feigeKilianCleverVerifierAccepts S accept strategy
        (FeigeKilianCleverQuestionSet.ofCanonicalPhase
          question phase₂ r.1 hphase₂)
        (FeigeKilianCleverQuestionSet.ofCanonicalPhase
          question phase₁ r.1 hphase₁))
  have hsubset : commonCarrier ⊆ acceptedCarrier := by
    intro r hr
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ _
    · apply hstrategy r
      simpa [commonCarrier] using hr
  have hcard : commonCarrier.card ≤ acceptedCarrier.card :=
    Finset.card_le_card hsubset
  have hRsub : Nonempty (↥R) := by
    rcases hR with ⟨r, hr⟩
    exact ⟨⟨r, hr⟩⟩
  have hdenpos : (0 : ℝ) < Fintype.card (↥R) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hRsub
  have hratio :
      (commonCarrier.card : ℝ) / (Fintype.card (↥R) : ℝ) ≤
        (acceptedCarrier.card : ℝ) / (Fintype.card (↥R) : ℝ) := by
    apply (div_le_div_iff_of_pos_right hdenpos).2
    exact_mod_cast hcard
  have hmass' :
      (1 : ℝ) / (∑ j ∈ Finset.range (K + 1),
          Nat.choose (phase₁.card + phase₂.card) j) *
          (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
        (commonCarrier.card : ℝ) / (Fintype.card (↥R) : ℝ) := by
    simpa [commonCarrier] using hmass
  refine ⟨strategy, A, g, ?_⟩
  calc
    (1 : ℝ) / (∑ j ∈ Finset.range (K + 1),
        Nat.choose (phase₁.card + phase₂.card) j) *
        (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
        (commonCarrier.card : ℝ) / (Fintype.card (↥R) : ℝ) := hmass'
    _ ≤ (acceptedCarrier.card : ℝ) / (Fintype.card (↥R) : ℝ) := hratio
    _ = (Finset.filter (fun r : ↥R =>
          feigeKilianCleverVerifierAccepts S accept strategy
            (FeigeKilianCleverQuestionSet.ofCanonicalPhase
              question phase₂ r.1 hphase₂)
            (FeigeKilianCleverQuestionSet.ofCanonicalPhase
              question phase₁ r.1 hphase₁))
        (Finset.univ : Finset (↥R))).card /
          (Fintype.card (↥R) : ℝ) := by
      rfl

/-- The Section-4 success bound under the scale hypotheses of Lemma 12 (`|R| ≤ n^c`,
`k = n^ε/(2ℓ)`, `φ < ε` and `⌊c / (ε - φ)⌋₊ ≤ K`), which bound the option-2 count of the visible
run. -/
theorem feigeKilian_canonical_visible_common_strategy_success_mass_lower_bound_of_lemma12
    {Ω X Y P Q : Type*}
    [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    [LinearOrder (X ⊕ Y)]
    {m K ell : ℕ}
    (S : Finset (X × Y)) (R : Finset Ω)
    (question : Ω → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (k d t : ℕ)
    (hR : R.Nonempty)
    (n c ε φ : ℝ)
    (hn : 1 < n)
    (hfactor : (k : ℝ) = n ^ ε / (2 * (ell : ℝ)))
    (hcard : (R.card : ℝ) ≤ n ^ c)
    (hphi : φ = (1 + log2 (ell : ℝ)) / log2 n) (hφ : φ < ε)
    (hK : Nat.floor (c / (ε - φ)) ≤ K)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hd : 0 < d) (hell : 0 < ell) (fallback : Y)
    (accept : X → Y → P → Q → Prop) (hysoft : YSoftExtension S accept t)
    (hk : 0 < k) (hpublicCarrier : 2 * ell * k ≤ t)
    (hlocalCarrier : d * ell ≤ t) :
    ∃ strategy : FeigeKilianCleverStrategy X Y P Q ell,
      ∃ A : AdvicePattern (phase₁.card + phase₂.card) K,
        ∃ _g : (i : ↥A.1) → Fin (d * ell),
          (1 : ℝ) / (∑ j ∈ Finset.range (K + 1),
              Nat.choose (phase₁.card + phase₂.card) j) *
              (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
            (Finset.filter (fun r : ↥R =>
              feigeKilianCleverVerifierAccepts S accept strategy
                (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                  question phase₂ r.1 hphase₂)
                (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                  question phase₁ r.1 hphase₁))
              (Finset.univ : Finset (↥R))).card /
              (Fintype.card (↥R) : ℝ) := by
  let questionSlot := feigeKilianCanonicalVisibleQuestion question phase₁ phase₂
  let phaseSlot₁ := feigeKilianVisiblePhaseOne phase₁.card phase₂.card
  let phaseSlot₂ := feigeKilianVisiblePhaseTwo phase₁.card phase₂.card
  let indices := feigeKilianVisibleIndices phase₁.card phase₂.card
  let Zsource₁ : Ω → Finset (X ⊕ Y) := fun r' =>
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₂ r' hphase₂).carrier
  let Zsource₂ : Ω → Finset (X ⊕ Y) := fun r' =>
    (FeigeKilianCleverQuestionSet.ofCanonicalPhase
      question phase₁ r' hphase₁).carrier
  have hellR : (0 : ℝ) < (ell : ℝ) := by
    exact_mod_cast hell
  have hcount' : ∀ r ∈ R,
      (feigeKilianSourceRun
        S Zsource₁ Zsource₂ questionSlot phaseSlot₁ phaseSlot₂ k r R indices).2.countP
        (fun step => step.2) ≤ K := by
    intro r hr
    exact feigeKilian_source_run_option_count_le_of_lemma12
      S Zsource₁ Zsource₂ questionSlot phaseSlot₁ phaseSlot₂ k r R indices K n (ell : ℝ) c ε φ
      hR hr hn hellR hfactor hcard hphi hφ hK
  have hcount : ∀ r ∈ R,
      (feigeKilianSourceRun
        S
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₂ r' hphase₂).carrier)
        (fun r' =>
          (FeigeKilianCleverQuestionSet.ofCanonicalPhase
            question phase₁ r' hphase₁).carrier)
        (feigeKilianCanonicalVisibleQuestion question phase₁ phase₂)
        (feigeKilianVisiblePhaseOne phase₁.card phase₂.card)
        (feigeKilianVisiblePhaseTwo phase₁.card phase₂.card)
        k r R (feigeKilianVisibleIndices phase₁.card phase₂.card)).2.countP
        (fun step => step.2) ≤ K := by
    simpa [questionSlot, phaseSlot₁, phaseSlot₂, indices, Zsource₁, Zsource₂] using hcount'
  exact feigeKilian_canonical_visible_common_strategy_success_mass_lower_bound
    S R question phase₁ phase₂ hphase₁ hphase₂ k d t hR hcount hdegree hd hell fallback
    accept hysoft hk hpublicCarrier hlocalCarrier

/-- The Section-4 success bound of Feige--Kilian for random seeds `Fin b → Bool` with
`b ≤ c log₂ n`: one common clever-verifier strategy is accepted with probability at least
`1 / (∑_{j ≤ K} C(N, j)) * (1 / (d ℓ))^K`, where `N = phase₁.card + phase₂.card`.  The
seed set has cardinality `2^b ≤ n^c`, which gives the initial-carrier bound of Lemma 12. -/
theorem feigeKilian_canonical_visible_common_strategy_success_mass_lower_bound_of_seed_bits
    {X Y P Q : Type*}
    [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    [LinearOrder (X ⊕ Y)]
    {m b K ell : ℕ}
    (S : Finset (X × Y))
    (question : (Fin b → Bool) → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (k d t : ℕ)
    (n c ε φ : ℝ)
    (hn : 1 < n)
    (hbits : (b : ℝ) ≤ c * log2 n)
    (hfactor : (k : ℝ) = n ^ ε / (2 * (ell : ℝ)))
    (hphi : φ = (1 + log2 (ell : ℝ)) / log2 n) (hφ : φ < ε)
    (hK : Nat.floor (c / (ε - φ)) ≤ K)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hd : 0 < d) (hell : 0 < ell) (fallback : Y)
    (accept : X → Y → P → Q → Prop)
    (hysoft : YSoftExtension S accept t)
    (hk : 0 < k) (hpublicCarrier : 2 * ell * k ≤ t)
    (hlocalCarrier : d * ell ≤ t) :
    ∃ strategy : FeigeKilianCleverStrategy X Y P Q ell,
      ∃ A : AdvicePattern (phase₁.card + phase₂.card) K,
        ∃ _g : (i : ↥A.1) → Fin (d * ell),
          (1 : ℝ) / (∑ j ∈ Finset.range (K + 1),
              Nat.choose (phase₁.card + phase₂.card) j) *
              (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
            (Finset.filter (fun r : (Fin b → Bool) =>
              feigeKilianCleverVerifierAccepts S accept strategy
                (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                  question phase₂ r hphase₂)
                (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                  question phase₁ r hphase₁))
              (Finset.univ : Finset (Fin b → Bool))).card /
              (Fintype.card (Fin b → Bool) : ℝ) := by
  have hseed : ((Fintype.card (Fin b → Bool) : ℕ) : ℝ) ≤ n ^ c := by
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hbits
    rw [Real.rpow_natCast] at hpow
    have hlogb : (2 : ℝ) ^ log2 n = n := by
      rw [show log2 n = Real.logb 2 n by rfl]
      exact Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    have hrhs : (2 : ℝ) ^ (c * log2 n) = n ^ c := by
      rw [mul_comm, Real.rpow_mul (by norm_num), hlogb]
    have hpow' : (2 : ℝ) ^ b ≤ n ^ c := by
      exact hpow.trans_eq hrhs
    simpa [Fintype.card_fun] using hpow'
  let Ω := Fin b → Bool
  let R : Finset Ω := Finset.univ
  have hR : R.Nonempty := by
    exact Finset.univ_nonempty
  have hcard : (R.card : ℝ) ≤ n ^ c := by
    simpa [R, Ω, Fintype.card_fun] using hseed
  have h :=
    feigeKilian_canonical_visible_common_strategy_success_mass_lower_bound_of_lemma12
      (Ω := Ω) S R question phase₁ phase₂ hphase₁ hphase₂ k d t hR n c ε φ hn
      hfactor hcard hphi hφ hK hdegree hd hell fallback accept hysoft hk
      hpublicCarrier hlocalCarrier
  rcases h with ⟨strategy, A, g, hmass⟩
  let acceptedSubtype : Finset (↥R) :=
    Finset.filter (fun r =>
      feigeKilianCleverVerifierAccepts S accept strategy
        (FeigeKilianCleverQuestionSet.ofCanonicalPhase
          question phase₂ r.1 hphase₂)
        (FeigeKilianCleverQuestionSet.ofCanonicalPhase
          question phase₁ r.1 hphase₁))
      (Finset.univ : Finset (↥R))
  let acceptedRaw : Finset Ω :=
    Finset.filter (fun r =>
      feigeKilianCleverVerifierAccepts S accept strategy
        (FeigeKilianCleverQuestionSet.ofCanonicalPhase
          question phase₂ r hphase₂)
        (FeigeKilianCleverQuestionSet.ofCanonicalPhase
          question phase₁ r hphase₁))
      (Finset.univ : Finset Ω)
  have hcardAccepted : acceptedSubtype.card = acceptedRaw.card := by
    apply Finset.card_bij
      (s := acceptedSubtype) (t := acceptedRaw) (fun r _ => r.1)
    · intro r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mp hr |>.2⟩
    · intro r₁ hr₁ r₂ hr₂ hxy
      exact Subtype.ext hxy
    · intro r hr
      refine ⟨⟨r, Finset.mem_univ r⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mp hr |>.2⟩
  have hmass' :
      (1 : ℝ) / (∑ j ∈ Finset.range (K + 1),
          Nat.choose (phase₁.card + phase₂.card) j) *
          (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
        (acceptedSubtype.card : ℝ) / (Fintype.card (Fin b → Bool) : ℝ) := by
    simpa [acceptedSubtype, R, Ω] using hmass
  refine ⟨strategy, A, g, ?_⟩
  calc
    (1 : ℝ) / (∑ j ∈ Finset.range (K + 1),
        Nat.choose (phase₁.card + phase₂.card) j) *
        (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
        (acceptedSubtype.card : ℝ) / (Fintype.card (Fin b → Bool) : ℝ) := hmass'
    _ = (acceptedRaw.card : ℝ) / (Fintype.card (Fin b → Bool) : ℝ) := by
      rw [hcardAccepted]
    _ = (Finset.filter (fun r : (Fin b → Bool) =>
          feigeKilianCleverVerifierAccepts S accept strategy
            (FeigeKilianCleverQuestionSet.ofCanonicalPhase
              question phase₂ r hphase₂)
            (FeigeKilianCleverQuestionSet.ofCanonicalPhase
              question phase₁ r hphase₁))
        (Finset.univ : Finset (Fin b → Bool))).card /
          (Fintype.card (Fin b → Bool) : ℝ) := by
      rfl

/-- A fixed public experiment gives one common strategy that accepts a matching seed. -/
theorem feigeKilian_source_public_strategy_accepts_of_matching
    {Ω X Y A B : Type*}
    [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    (S : Finset (X × Y)) (initial : Finset Ω)
    (ell K d t k : ℕ)
    (pattern : AdvicePattern (2 * ell) K)
    (question : Ω → Fin (2 * ell) → X ⊕ Y)
    (target : Fin (2 * ell) → Y)
    (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (phase₁ phase₂ : Finset (Fin (2 * ell)))
    (r : Ω) (accept : X → Y → A → B → Prop)
    (hysoft : YSoftExtension S accept t)
    (hdisjoint : Disjoint phase₁ phase₂)
    (hinitial : r ∈ initial)
    (indices : List (Fin (2 * ell)))
    (hnodup : indices.Nodup)
    (hphase : phase₁ ∪ phase₂ ⊆ indices.toFinset)
    (hpattern : ∀ i : Fin (2 * ell), i ∈ pattern.1 ↔
      feigeKilianSourceRunOptionMap
        S Z₁ Z₂ question phase₁ phase₂ k r initial
          indices i = true)
    (hresponse : ∀ i : ↥pattern.1,
      question r i.1 = Sum.inr (target i.1))
    (hcover₁ : ∀ y, Sum.inr y ∈ Z₂ r →
      ∃ i ∈ phase₁, question r i = Sum.inr y)
    (hcover₂ : ∀ y, Sum.inr y ∈ Z₁ r →
      ∃ i ∈ phase₂, question r i = Sum.inr y)
    (hZ₁ : (Z₁ r).card ≤ ell) (hZ₂ : (Z₂ r).card ≤ ell)
    (hk : 0 < k) (hpublicCarrier : 2 * ell * k ≤ t)
    (hlocalCarrier : d * ell ≤ t)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d) :
    ∃ strategy : FeigeKilianCleverStrategy X Y A B ell,
      feigeKilianCleverVerifierAccepts S accept strategy
        (FeigeKilianCleverQuestionSet.ofFinset (Z₁ r) hZ₁)
        (FeigeKilianCleverQuestionSet.ofFinset (Z₂ r) hZ₂) := by
  let topMap : Ω → Fin (2 * ell) → Finset Y := fun _ q =>
    feigeKilianSourceRunTopMap
      S Z₁ Z₂ question phase₁ phase₂ k r initial indices q
  let option : Ω → Fin (2 * ell) → Bool :=
    feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂ topMap topMap
  let target' : (↥pattern.1) → Y := fun i => target i.1
  have hresponse' : ∀ i : ↥pattern.1,
      question r i.1 = Sum.inr (target' i) := by
    intro i
    simpa [target'] using hresponse i
  have hseedEvent := feigeKilian_source_run_matching_seed_event
    S Z₁ Z₂ question phase₁ phase₂ k r initial indices pattern target'
    hinitial hnodup hphase hpattern hresponse'
  have hseed : r ∈ seedGuessMatchCarrier initial pattern option question target' := by
    simpa [option, topMap] using hseedEvent.2.2
  have hseed' : r ∈ initial ∧
      (∀ i : Fin (2 * ell), i ∈ pattern.1 ↔ option r i = true) ∧
        (∀ i : ↥pattern.1, question r i.1 = Sum.inr (target' i)) := by
    simpa only [seedGuessMatchCarrier, Finset.mem_filter] using hseed
  have hpattern_indices : ∀ i : Fin (2 * ell), i ∈ pattern.1 → i ∈ indices := by
    intro i hi
    by_contra hnot
    have hnot₁ : i ∉ phase₁ := by
      intro hi₁
      apply hnot
      have h := hphase (Finset.mem_union.mpr (Or.inl hi₁))
      simpa using h
    have hnot₂ : i ∉ phase₂ := by
      intro hi₂
      apply hnot
      have h := hphase (Finset.mem_union.mpr (Or.inr hi₂))
      simpa using h
    have hfalse : option r i = false := by
      simp [option, feigeKilianSourceOption, hnot₁, hnot₂]
    have htrue := (hseed'.2.1 i).mp hi
    rw [hfalse] at htrue
    cases htrue
  let Ys : Ω → Fin (2 * ell) → Finset Y := fun _ i =>
    feigeKilianSourcePublicStageCovers pattern question target k initial indices i
  let partialY : Finset Y := feigeKilianStageUnion (Ys r)
  have hpartialY : partialY.card ≤ t := by
    have hunion := feigeKilian_source_public_stage_union_card_le
      pattern question target k initial indices hk
    have hbound :
        (feigeKilianYUnion ell (fun i =>
          feigeKilianSourcePublicStageCovers pattern question target k initial indices i)).card ≤
          t := hunion.trans hpublicCarrier
    simpa [partialY, Ys, feigeKilianStageUnion, feigeKilianYUnion] using hbound
  have hstage := feigeKilian_source_stage_covers_eq_public_of_matching
    S Z₁ Z₂ question phase₁ phase₂ k r initial indices pattern target hnodup
    (fun i _ => hpattern i) hresponse
  have hdata := feigeKilian_source_stage_data
    (2 * ell) K S initial pattern question target' Z₁ Z₂ phase₁ phase₂
      topMap topMap r hdisjoint hseed
  have hA₁ : ∀ i : ↥pattern.1, i.1 ∈ phase₁ →
      target' i ∈ Ys r i.1 := by
    intro i hi
    have hiIndices := hpattern_indices i.1 i.2
    have h := hdata.1 i hi
    rw [hstage i.1 hiIndices] at h
    simpa [Ys] using h
  have hA₂ : ∀ i : ↥pattern.1, i.1 ∈ phase₂ →
      target' i ∈ Ys r i.1 := by
    intro i hi
    have hiIndices := hpattern_indices i.1 i.2
    have h := hdata.2.1 i hi
    rw [hstage i.1 hiIndices] at h
    simpa [Ys] using h
  have htop₁ : ∀ i : Fin (2 * ell), i ∈ phase₁ → i ∉ pattern.1 →
      Ys r i = topMap r i := by
    intro i hi hnot
    have hiIndices : i ∈ indices := by
      have h := hphase (Finset.mem_union.mpr (Or.inl hi))
      simpa using h
    have h := hdata.2.2.1 i hi hnot
    rw [hstage i hiIndices] at h
    simpa [Ys] using h
  have htop₂ : ∀ i : Fin (2 * ell), i ∈ phase₂ → i ∉ pattern.1 →
      Ys r i = topMap r i := by
    intro i hi hnot
    have hiIndices : i ∈ indices := by
      have h := hphase (Finset.mem_union.mpr (Or.inr hi))
      simpa using h
    have h := hdata.2.2.2.1 i hi hnot
    rw [hstage i hiIndices] at h
    simpa [Ys] using h
  have hoption₁ : ∀ i : Fin (2 * ell), i ∈ phase₁ →
      (option r i = true ↔
        ∃ y, question r i = Sum.inr y ∧ y ∉ topMap r i ∧
          ∃ x, Sum.inl x ∈ Z₁ r ∧ (x, y) ∈ S) := by
    simpa [option, feigeKilianSourceOptionTwo] using hdata.2.2.2.2.1
  have hoption₂ : ∀ i : Fin (2 * ell), i ∈ phase₂ →
      (option r i = true ↔
        ∃ y, question r i = Sum.inr y ∧ y ∉ topMap r i ∧
          ∃ x, Sum.inl x ∈ Z₂ r ∧ (x, y) ∈ S) := by
    simpa [option, feigeKilianSourceOptionTwo] using hdata.2.2.2.2.2
  have huncovered := feigeKilian_seed_two_phase_uncovered
    (2 * ell) K S initial pattern option question target' Z₁ Z₂ phase₁ phase₂
      topMap topMap Ys r hseed hcover₁ hcover₂ hA₁ hA₂ htop₁ htop₂
      hoption₁ hoption₂
  obtain ⟨strategy, hstrategy⟩ :=
    feigeKilian_clever_strategy_of_y_soft_extension
      S partialY accept d ell t hysoft hpartialY hlocalCarrier hdegree
  let Q₁ : FeigeKilianCleverQuestionSet X Y ell :=
    FeigeKilianCleverQuestionSet.ofFinset (Z₁ r) hZ₁
  let Q₂ : FeigeKilianCleverQuestionSet X Y ell :=
    FeigeKilianCleverQuestionSet.ofFinset (Z₂ r) hZ₂
  refine ⟨strategy, ?_⟩
  have huncovered' :
      (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Q₁.carrier →
        Sum.inr p.2 ∈ Q₂.carrier → p.2 ∉ partialY → False) ∧
      (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Q₂.carrier →
        Sum.inr p.2 ∈ Q₁.carrier → p.2 ∉ partialY → False) := by
    simpa [Q₁, Q₂, partialY, Ys, FeigeKilianCleverQuestionSet.ofFinset,
      FeigeKilianCleverQuestionSet.carrier] using huncovered
  have haccept := hstrategy Q₁ Q₂ huncovered'.1 huncovered'.2
  simpa [Q₁, Q₂, partialY, Ys] using haccept

/-- One public experiment supplies one strategy for every matching seed in a finite event. -/
theorem feigeKilian_source_public_strategy_accepts_on_matching_set
    {Ω X Y A B : Type*}
    [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    (S : Finset (X × Y)) (initial R : Finset Ω)
    (ell K d t k : ℕ)
    (pattern : AdvicePattern (2 * ell) K)
    (question : Ω → Fin (2 * ell) → X ⊕ Y)
    (target : Fin (2 * ell) → Y)
    (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (phase₁ phase₂ : Finset (Fin (2 * ell)))
    (accept : X → Y → A → B → Prop)
    (hysoft : YSoftExtension S accept t)
    (hdisjoint : Disjoint phase₁ phase₂)
    (hinitial : ∀ r ∈ R, r ∈ initial)
    (indices : List (Fin (2 * ell)))
    (hnodup : indices.Nodup)
    (hphase : phase₁ ∪ phase₂ ⊆ indices.toFinset)
    (hpattern : ∀ r ∈ R, ∀ i : Fin (2 * ell), i ∈ pattern.1 ↔
      feigeKilianSourceRunOptionMap
        S Z₁ Z₂ question phase₁ phase₂ k r initial indices i = true)
    (hresponse : ∀ r ∈ R, ∀ i : ↥pattern.1,
      question r i.1 = Sum.inr (target i.1))
    (hcover₁ : ∀ r ∈ R, ∀ y, Sum.inr y ∈ Z₂ r →
      ∃ i ∈ phase₁, question r i = Sum.inr y)
    (hcover₂ : ∀ r ∈ R, ∀ y, Sum.inr y ∈ Z₁ r →
      ∃ i ∈ phase₂, question r i = Sum.inr y)
    (hZ₁ : ∀ r ∈ R, (Z₁ r).card ≤ ell)
    (hZ₂ : ∀ r ∈ R, (Z₂ r).card ≤ ell)
    (hk : 0 < k) (hpublicCarrier : 2 * ell * k ≤ t)
    (hlocalCarrier : d * ell ≤ t)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d) :
    ∃ strategy : FeigeKilianCleverStrategy X Y A B ell,
      ∀ (r : Ω) (hr : r ∈ R),
        feigeKilianCleverVerifierAccepts S accept strategy
          (FeigeKilianCleverQuestionSet.ofFinset (Z₁ r) (hZ₁ r hr))
          (FeigeKilianCleverQuestionSet.ofFinset (Z₂ r) (hZ₂ r hr)) := by
  let partialY : Finset Y := feigeKilianStageUnion (fun i =>
    feigeKilianSourcePublicStageCovers pattern question target k initial indices i)
  have hpartialY : partialY.card ≤ t := by
    have hunion := feigeKilian_source_public_stage_union_card_le
      pattern question target k initial indices hk
    have hbound :
        (feigeKilianYUnion ell (fun i =>
          feigeKilianSourcePublicStageCovers pattern question target k initial indices i)).card ≤
          t := hunion.trans hpublicCarrier
    simpa [partialY, feigeKilianStageUnion, feigeKilianYUnion] using hbound
  obtain ⟨strategy, hstrategy⟩ :=
    feigeKilian_clever_strategy_of_y_soft_extension
      S partialY accept d ell t hysoft hpartialY hlocalCarrier hdegree
  refine ⟨strategy, ?_⟩
  intro r hr
  have hseedEvent := feigeKilian_source_run_matching_seed_event
    S Z₁ Z₂ question phase₁ phase₂ k r initial indices pattern
      (fun i : ↥pattern.1 => target i.1)
      (hinitial r hr) hnodup hphase (hpattern r hr) (hresponse r hr)
  have huncovered := feigeKilian_source_public_no_uncovered_of_matching
    S initial (2 * ell) K k pattern question target Z₁ Z₂ phase₁ phase₂ r hdisjoint indices
      hnodup hphase (hpattern r hr) (hresponse r hr) hseedEvent.2.2
      (hcover₁ r hr) (hcover₂ r hr)
  let Q₁ : FeigeKilianCleverQuestionSet X Y ell :=
    FeigeKilianCleverQuestionSet.ofFinset (Z₁ r) (hZ₁ r hr)
  let Q₂ : FeigeKilianCleverQuestionSet X Y ell :=
    FeigeKilianCleverQuestionSet.ofFinset (Z₂ r) (hZ₂ r hr)
  have huncovered' :
      (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Q₁.carrier →
        Sum.inr p.2 ∈ Q₂.carrier → p.2 ∉ partialY → False) ∧
      (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Q₂.carrier →
        Sum.inr p.2 ∈ Q₁.carrier → p.2 ∉ partialY → False) := by
    simpa [Q₁, Q₂, partialY, FeigeKilianCleverQuestionSet.ofFinset,
      FeigeKilianCleverQuestionSet.carrier] using huncovered
  have haccept := hstrategy Q₁ Q₂ huncovered'.1 huncovered'.2
  simpa [Q₁, Q₂, partialY] using haccept

/-- Real-valued per-set budgets imply the natural-number floor bound for the whole `Y_i` union. -/
theorem feigeKilian_y_union_card_le_floor
    {Y : Type*} [DecidableEq Y]
    (ell : ℕ) (hell : 0 < ell) (r : ℝ)
    (Ys : Fin (2 * ell) → Finset Y)
    (hY : ∀ i, ((Ys i).card : ℝ) ≤ r / (2 * ell)) :
    (feigeKilianYUnion ell Ys).card ≤ Nat.floor r := by
  have hi0 : Fin (2 * ell) := ⟨0, by omega⟩
  have hratio : 0 ≤ r / (2 * ell) := by
    exact (by positivity : 0 ≤ ((Ys hi0).card : ℝ)).trans (hY hi0)
  have hYi : ∀ i, (Ys i).card ≤ Nat.floor (r / (2 * ell)) := by
    intro i
    apply Nat.le_floor
    exact hY i
  have hunion :
      (feigeKilianYUnion ell Ys).card ≤
        (2 * ell) * Nat.floor (r / (2 * ell)) :=
    feigeKilian_y_union_card_le ell (Nat.floor (r / (2 * ell))) Ys hYi
  apply Nat.le_floor
  have hmul : ((2 * ell : ℕ) : ℝ) * Nat.floor (r / (2 * ell)) ≤ r := by
    have hfloor : (Nat.floor (r / (2 * ell)) : ℝ) ≤ r / (2 * ell) :=
      Nat.floor_le hratio
    have hden : (0 : ℝ) < 2 * ell := by positivity
    calc
      ((2 * ell : ℕ) : ℝ) * Nat.floor (r / (2 * ell)) ≤
          ((2 * ell : ℕ) : ℝ) * (r / (2 * ell)) :=
        mul_le_mul_of_nonneg_left hfloor (by positivity)
      _ = r := by
        norm_num [Nat.cast_mul]
        have hellr : (0 : ℝ) < ell := by exact_mod_cast hell
        field_simp [ne_of_gt hellr]
  calc
    ((feigeKilianYUnion ell Ys).card : ℝ) ≤
        ((2 * ell) * Nat.floor (r / (2 * ell)) : ℕ) := by
          exact_mod_cast hunion
    _ = ((2 * ell : ℕ) : ℝ) * Nat.floor (r / (2 * ell)) := by norm_num
    _ ≤ r := hmul

/--
The finite carrier budget under the degree-strengthened form of the paper's scale condition.

The printed hypothesis `ell < r / 2` is not sufficient when the `X`-degree is larger than one.
The condition used here is the exact finite strengthening needed by the checked-carrier bound.
-/
theorem feigeKilian_carrier_budget_le_floor_of_scaled_ell
    (d ell : ℕ) (hd : 0 < d) (r : ℝ)
    (hell : (ell : ℝ) < r / (2 * d)) :
    2 * d * ell ≤ Nat.floor r := by
  apply Nat.le_floor
  have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
  have hscaled : (2 * d : ℝ) * ell < r := by
    calc
      (2 * d : ℝ) * ell < (2 * d : ℝ) * (r / (2 * d)) :=
        mul_lt_mul_of_pos_left hell (by positivity)
      _ = r := by field_simp
  exact_mod_cast hscaled.le

/-- The original-support carrier checked in the two mixed question rectangles. -/
def feigeKilianYCheckedCarrier
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y))
    (Z₁ Z₂ : Finset (X ⊕ Y)) (cover₁ cover₂ : Finset Y) :
    Finset (X × Y) :=
  S.filter (fun p =>
    (Sum.inl p.1 ∈ Z₁ ∧ Sum.inr p.2 ∈ Z₂ ∧ p.2 ∈ cover₁) ∨
      (Sum.inl p.1 ∈ Z₂ ∧ Sum.inr p.2 ∈ Z₁ ∧ p.2 ∈ cover₂))

/-- The original-support checked carrier has at most `2 * d * ell` edges. -/
theorem feigeKilian_y_checked_carrier_card_le
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y))
    (Z₁ Z₂ : Finset (X ⊕ Y)) (cover₁ cover₂ : Finset Y)
    (d ell : ℕ)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hZ₁ : Z₁.card ≤ ell) (hZ₂ : Z₂.card ≤ ell) :
    (feigeKilianYCheckedCarrier S Z₁ Z₂ cover₁ cover₂).card ≤ 2 * d * ell := by
  let U : Finset (X ⊕ Y) := Z₁ ∪ Z₂
  let fiber : (X ⊕ Y) → Finset (X × Y) := fun q =>
    match q with
    | Sum.inl x => S.filter (fun p => p.1 = x)
    | Sum.inr _ => ∅
  have hfilter :
      feigeKilianYCheckedCarrier S Z₁ Z₂ cover₁ cover₂ ⊆
        S.filter (fun p => Sum.inl p.1 ∈ U) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨hp'.1, ?_⟩
    rcases hp'.2 with hleft | hright
    · exact Finset.mem_union.mpr (Or.inl hleft.1)
    · exact Finset.mem_union.mpr (Or.inr hright.1)
  have hcover :
      S.filter (fun p => Sum.inl p.1 ∈ U) ⊆ U.biUnion fiber := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    apply Finset.mem_biUnion.mpr
    refine ⟨Sum.inl p.1, hp'.2, ?_⟩
    exact Finset.mem_filter.mpr ⟨hp'.1, rfl⟩
  have hcard :
      (U.biUnion fiber).card ≤ ∑ q ∈ U, (fiber q).card := by
    simpa using (Finset.card_biUnion_le (s := U) (t := fiber))
  have hfiber : ∀ q, (fiber q).card ≤ d := by
    intro q
    cases q with
    | inl x => exact hdegree x
    | inr y => simp [fiber]
  calc
    (feigeKilianYCheckedCarrier S Z₁ Z₂ cover₁ cover₂).card ≤
        (S.filter (fun p => Sum.inl p.1 ∈ U)).card := Finset.card_le_card hfilter
    _ ≤ (U.biUnion fiber).card := Finset.card_le_card hcover
    _ ≤ ∑ q ∈ U, (fiber q).card := hcard
    _ ≤ ∑ q ∈ U, d := by
      apply Finset.sum_le_sum
      intro q hq
      exact hfiber q
    _ = U.card * d := by simp
    _ ≤ (Z₁.card + Z₂.card) * d := by
      exact Nat.mul_le_mul_right d (Finset.card_union_le Z₁ Z₂)
    _ ≤ (ell + ell) * d := by
      exact Nat.mul_le_mul_right d (Nat.add_le_add hZ₁ hZ₂)
    _ = 2 * d * ell := by ring

/-- Apply the paper's `Y`-soft strategy on the two mixed verifier orientations. -/
theorem feigeKilian_lemma11_of_y_soft_extension
    {X Y A B : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y))
    (Z₁ Z₂ : Finset (X ⊕ Y)) (partialY fullY : Finset Y)
    (accept : X → Y → A → B → Prop)
    (d ell t : ℕ)
    (hysoft : YSoftExtension S accept t)
    (hpartialY : partialY.card ≤ t)
    (hcarrier : 2 * d * ell ≤ t)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hZ₁ : Z₁.card ≤ ell) (hZ₂ : Z₂.card ≤ ell)
    (huncovered₁ : ∀ ⦃p : X × Y⦄, p ∈ S →
      Sum.inl p.1 ∈ Z₁ → Sum.inr p.2 ∈ Z₂ → p.2 ∉ partialY → False)
    (huncovered₂ : ∀ ⦃p : X × Y⦄, p ∈ S →
      Sum.inl p.1 ∈ Z₂ → Sum.inr p.2 ∈ Z₁ → p.2 ∉ fullY → False) :
    ∃ f : ↥partialY → B, ∃ σ : (X → A) × (Y → B),
      (∀ y, σ.2 y.1 = f y) ∧
        ((∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₁ → Sum.inr p.2 ∈ Z₂ →
            accept p.1 p.2 (σ.1 p.1) (σ.2 p.2)) ∧
          (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₂ → Sum.inr p.2 ∈ Z₁ →
            accept p.1 p.2 (σ.1 p.1) (σ.2 p.2))) := by
  let C := feigeKilianYCheckedCarrier S Z₁ Z₂ partialY fullY
  have hCsub : C ⊆ S := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hCcardSmall : C.card ≤ 2 * d * ell := by
    dsimp [C]
    exact feigeKilian_y_checked_carrier_card_le S Z₁ Z₂ partialY fullY d ell
      hdegree hZ₁ hZ₂
  have hCcard : C.card ≤ t := hCcardSmall.trans hcarrier
  obtain ⟨f, hf⟩ := hysoft partialY hpartialY
  obtain ⟨σ, hagree, hwin⟩ := hf C hCsub hCcard
  refine ⟨f, σ, hagree, ?_⟩
  constructor
  · intro p hp hp₁ hp₂
    by_cases hpC : p.2 ∈ partialY
    · exact hwin p (Finset.mem_filter.mpr
        ⟨hp, Or.inl ⟨hp₁, hp₂, hpC⟩⟩)
    · exact False.elim (huncovered₁ hp hp₁ hp₂ hpC)
  · intro p hp hp₂ hp₁
    by_cases hpC : p.2 ∈ fullY
    · exact hwin p (Finset.mem_filter.mpr
        ⟨hp, Or.inr ⟨hp₂, hp₁, hpC⟩⟩)
    · exact False.elim (huncovered₂ hp hp₂ hp₁ hpC)

/-- Feige--Kilian's finite Lemma 11 for one seed and a matched two-phase advice pattern. -/
theorem feigeKilian_seed_lemma11_of_y_soft_extension
    {Ω X Y A B : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y)) (initial : Finset Ω)
    (ell K d t : ℕ)
    (pattern : AdvicePattern (2 * ell) K)
    (option : Ω → Fin (2 * ell) → Bool)
    (question : Ω → Fin (2 * ell) → X ⊕ Y)
    (target : (↥pattern.1) → Y)
    (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (phase₁ phase₂ : Finset (Fin (2 * ell)))
    (top₁ top₂ : Ω → Fin (2 * ell) → Finset Y)
    (Ys : Ω → Fin (2 * ell) → Finset Y) (r : Ω)
    (accept : X → Y → A → B → Prop)
    (hysoft : YSoftExtension S accept t)
    (hseed : r ∈ seedGuessMatchCarrier initial pattern option question target)
    (hcover₁ : ∀ y, Sum.inr y ∈ Z₂ r → ∃ i ∈ phase₁, question r i = Sum.inr y)
    (hcover₂ : ∀ y, Sum.inr y ∈ Z₁ r → ∃ i ∈ phase₂, question r i = Sum.inr y)
    (hA₁ : ∀ i : ↥pattern.1, i.1 ∈ phase₁ → target i ∈ Ys r i.1)
    (hA₂ : ∀ i : ↥pattern.1, i.1 ∈ phase₂ → target i ∈ Ys r i.1)
    (htop₁ : ∀ i : Fin (2 * ell), i ∈ phase₁ → i ∉ pattern.1 → Ys r i = top₁ r i)
    (htop₂ : ∀ i : Fin (2 * ell), i ∈ phase₂ → i ∉ pattern.1 → Ys r i = top₂ r i)
    (hoption₁ : ∀ i : Fin (2 * ell), i ∈ phase₁ →
      (option r i = true ↔
        ∃ y, question r i = Sum.inr y ∧ y ∉ top₁ r i ∧
          ∃ x, Sum.inl x ∈ Z₁ r ∧ (x, y) ∈ S))
    (hoption₂ : ∀ i : Fin (2 * ell), i ∈ phase₂ →
      (option r i = true ↔
        ∃ y, question r i = Sum.inr y ∧ y ∉ top₂ r i ∧
          ∃ x, Sum.inl x ∈ Z₂ r ∧ (x, y) ∈ S))
    (hpartialY : (feigeKilianStageUnion (Ys r)).card ≤ t)
    (hcarrier : 2 * d * ell ≤ t)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hZ₁ : (Z₁ r).card ≤ ell) (hZ₂ : (Z₂ r).card ≤ ell) :
    ∃ f : ↥(feigeKilianStageUnion (Ys r)) → B,
      ∃ σ : (X → A) × (Y → B),
        (∀ y, σ.2 y.1 = f y) ∧
          ((∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₁ r → Sum.inr p.2 ∈ Z₂ r →
              accept p.1 p.2 (σ.1 p.1) (σ.2 p.2)) ∧
            (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₂ r → Sum.inr p.2 ∈ Z₁ r →
              accept p.1 p.2 (σ.1 p.1) (σ.2 p.2))) := by
  have huncovered := feigeKilian_seed_two_phase_uncovered
    (2 * ell) K S initial pattern option question target Z₁ Z₂ phase₁ phase₂ top₁ top₂ Ys r
      hseed hcover₁ hcover₂ hA₁ hA₂ htop₁ htop₂ hoption₁ hoption₂
  exact feigeKilian_lemma11_of_y_soft_extension
    S (Z₁ r) (Z₂ r) (feigeKilianStageUnion (Ys r)) (feigeKilianStageUnion (Ys r))
    accept d ell t hysoft hpartialY hcarrier hdegree hZ₁ hZ₂ huncovered.1 huncovered.2

/-- The finite Lemma 11 theorem in the paper's form, with the paper's option process made
definitional. -/
theorem feigeKilian_source_seed_lemma11_of_y_soft_extension
    {Ω X Y A B : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y)) (initial : Finset Ω)
    (ell K d t : ℕ)
    (pattern : AdvicePattern (2 * ell) K)
    (question : Ω → Fin (2 * ell) → X ⊕ Y)
    (target : (↥pattern.1) → Y)
    (Z₁ Z₂ : Ω → Finset (X ⊕ Y))
    (phase₁ phase₂ : Finset (Fin (2 * ell)))
    (top₁ top₂ : Ω → Fin (2 * ell) → Finset Y) (r : Ω)
    (accept : X → Y → A → B → Prop)
    (hysoft : YSoftExtension S accept t)
    (hdisjoint : Disjoint phase₁ phase₂)
    (hseed : r ∈ seedGuessMatchCarrier initial pattern
      (feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂ top₁ top₂) question target)
    (hcover₁ : ∀ y, Sum.inr y ∈ Z₂ r → ∃ i ∈ phase₁, question r i = Sum.inr y)
    (hcover₂ : ∀ y, Sum.inr y ∈ Z₁ r → ∃ i ∈ phase₂, question r i = Sum.inr y)
    (hpartialY :
      (feigeKilianStageUnion
        (feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂ top₁ top₂ r)).card ≤ t)
    (hcarrier : 2 * d * ell ≤ t)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hZ₁ : (Z₁ r).card ≤ ell) (hZ₂ : (Z₂ r).card ≤ ell) :
    ∃ f : ↥(feigeKilianStageUnion
        (feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂ top₁ top₂ r)) → B,
      ∃ σ : (X → A) × (Y → B),
        (∀ y, σ.2 y.1 = f y) ∧
          ((∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₁ r → Sum.inr p.2 ∈ Z₂ r →
              accept p.1 p.2 (σ.1 p.1) (σ.2 p.2)) ∧
            (∀ ⦃p : X × Y⦄, p ∈ S → Sum.inl p.1 ∈ Z₂ r → Sum.inr p.2 ∈ Z₁ r →
              accept p.1 p.2 (σ.1 p.1) (σ.2 p.2))) := by
  have hdata := feigeKilian_source_stage_data
    (2 * ell) K S initial pattern question target Z₁ Z₂ phase₁ phase₂ top₁ top₂ r hdisjoint hseed
  exact feigeKilian_seed_lemma11_of_y_soft_extension
    S initial ell K d t pattern
    (feigeKilianSourceOption S Z₁ Z₂ question phase₁ phase₂ top₁ top₂)
    question target Z₁ Z₂ phase₁ phase₂ top₁ top₂
    (feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂ top₁ top₂) r accept hysoft
    hseed hcover₁ hcover₂ hdata.1 hdata.2.1 hdata.2.2.1 hdata.2.2.2.1
    hdata.2.2.2.2.1 hdata.2.2.2.2.2
    hpartialY hcarrier hdegree hZ₁ hZ₂

/-- The ordered-list specialization of the finite Lemma 11 theorem. -/
theorem feigeKilian_ordered_source_seed_lemma11_of_y_soft_extension
    {Ω X Y A B : Type*} [DecidableEq Ω] [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y)) (initial : Finset Ω)
    (ell K d t : ℕ)
    (pattern : AdvicePattern (2 * ell) K)
    (question : Ω → Fin (2 * ell) → X ⊕ Y)
    (target : (↥pattern.1) → Y)
    (phase₁ phase₂ : Finset (Fin (2 * ell)))
    (top₁ top₂ : Ω → Fin (2 * ell) → Finset Y) (r : Ω)
    (accept : X → Y → A → B → Prop)
    (hysoft : YSoftExtension S accept t)
    (hdisjoint : Disjoint phase₁ phase₂)
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (hseed : r ∈ seedGuessMatchCarrier initial pattern
      (feigeKilianSourceOption S
        (feigeKilianSourceQuestionSet question phase₂)
        (feigeKilianSourceQuestionSet question phase₁)
        question phase₁ phase₂ top₁ top₂) question target)
    (hpartialY :
      (feigeKilianStageUnion
        (feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂ top₁ top₂ r)).card ≤ t)
    (hcarrier : 2 * d * ell ≤ t)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d) :
    ∃ f : ↥(feigeKilianStageUnion
        (feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂ top₁ top₂ r)) → B,
      ∃ σ : (X → A) × (Y → B),
        (∀ y, σ.2 y.1 = f y) ∧
          ((∀ ⦃p : X × Y⦄, p ∈ S →
              Sum.inl p.1 ∈ feigeKilianSourceQuestionSet question phase₂ r →
              Sum.inr p.2 ∈ feigeKilianSourceQuestionSet question phase₁ r →
              accept p.1 p.2 (σ.1 p.1) (σ.2 p.2)) ∧
            (∀ ⦃p : X × Y⦄, p ∈ S →
              Sum.inl p.1 ∈ feigeKilianSourceQuestionSet question phase₁ r →
              Sum.inr p.2 ∈ feigeKilianSourceQuestionSet question phase₂ r →
              accept p.1 p.2 (σ.1 p.1) (σ.2 p.2))) := by
  have hcoverage₁ := feigeKilian_source_question_set_coverage_and_card
    question phase₁ r ell hphase₁
  have hcoverage₂ := feigeKilian_source_question_set_coverage_and_card
    question phase₂ r ell hphase₂
  have hcover₁ : ∀ y, Sum.inr y ∈ feigeKilianSourceQuestionSet question phase₁ r →
      ∃ i ∈ phase₁, question r i = Sum.inr y := by
    intro y hy
    exact hcoverage₁.1 (Sum.inr y) hy
  have hcover₂ : ∀ y, Sum.inr y ∈ feigeKilianSourceQuestionSet question phase₂ r →
      ∃ i ∈ phase₂, question r i = Sum.inr y := by
    intro y hy
    exact hcoverage₂.1 (Sum.inr y) hy
  exact feigeKilian_source_seed_lemma11_of_y_soft_extension
    S initial ell K d t pattern question target
    (feigeKilianSourceQuestionSet question phase₂)
    (feigeKilianSourceQuestionSet question phase₁)
    phase₁ phase₂ top₁ top₂ r accept hysoft hdisjoint hseed hcover₁ hcover₂
    hpartialY hcarrier hdegree hcoverage₂.2 hcoverage₁.2

/-- The ordered source run yields both the seed-dependent Lemma-11 strategy and its finite mass. -/
theorem feigeKilian_ordered_source_run_lemma11_and_advice_response_mass
    {Ω X Y A B : Type*}
    [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    (S : Finset (X × Y)) (initial : Finset Ω)
    (ell K d t : ℕ)
    (pattern : AdvicePattern (2 * ell) K)
    (question : Ω → Fin (2 * ell) → X ⊕ Y)
    (target : (↥pattern.1) → Y)
    (phase₁ phase₂ : Finset (Fin (2 * ell)))
    (k : ℕ) (r : Ω) (indices : List (Fin (2 * ell)))
    (accept : X → Y → A → B → Prop)
    (hysoft : YSoftExtension S accept t)
    (hdisjoint : Disjoint phase₁ phase₂)
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (hinitial : r ∈ initial)
    (hnodup : indices.Nodup)
    (hphase : phase₁ ∪ phase₂ ⊆ indices.toFinset)
    (hpattern : ∀ i : Fin (2 * ell), i ∈ pattern.1 ↔
      feigeKilianSourceRunOptionMap
        S (feigeKilianSourceQuestionSet question phase₂)
          (feigeKilianSourceQuestionSet question phase₁)
          question phase₁ phase₂ k r initial indices i = true)
    (hresponse : ∀ i : ↥pattern.1, question r i.1 = Sum.inr (target i))
    (hpartialY :
      (feigeKilianStageUnion
        (feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂
          (fun _ q => feigeKilianSourceRunTopMap
            S (feigeKilianSourceQuestionSet question phase₂)
              (feigeKilianSourceQuestionSet question phase₁)
              question phase₁ phase₂ k r initial indices q)
          (fun _ q => feigeKilianSourceRunTopMap
            S (feigeKilianSourceQuestionSet question phase₂)
              (feigeKilianSourceQuestionSet question phase₁)
              question phase₁ phase₂ k r initial indices q)
          r)).card ≤ t)
    (hcarrier : 2 * d * ell ≤ t)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hd : 0 < d) (hell : 0 < ell) :
    (∃ f : ↥(feigeKilianStageUnion
        (feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂
          (fun _ q => feigeKilianSourceRunTopMap
            S (feigeKilianSourceQuestionSet question phase₂)
              (feigeKilianSourceQuestionSet question phase₁)
              question phase₁ phase₂ k r initial indices q)
          (fun _ q => feigeKilianSourceRunTopMap
            S (feigeKilianSourceQuestionSet question phase₂)
              (feigeKilianSourceQuestionSet question phase₁)
              question phase₁ phase₂ k r initial indices q)
          r)) → B,
      ∃ σ : (X → A) × (Y → B),
        (∀ y, σ.2 y.1 = f y) ∧
          ((∀ ⦃p : X × Y⦄, p ∈ S →
              Sum.inl p.1 ∈ feigeKilianSourceQuestionSet question phase₂ r →
              Sum.inr p.2 ∈ feigeKilianSourceQuestionSet question phase₁ r →
              accept p.1 p.2 (σ.1 p.1) (σ.2 p.2)) ∧
            (∀ ⦃p : X × Y⦄, p ∈ S →
              Sum.inl p.1 ∈ feigeKilianSourceQuestionSet question phase₁ r →
              Sum.inr p.2 ∈ feigeKilianSourceQuestionSet question phase₂ r →
              accept p.1 p.2 (σ.1 p.1) (σ.2 p.2)))) ∧
      (1 : ℝ) / (∑ j ∈ Finset.range (K + 1), Nat.choose (2 * ell) j) *
          (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
        1 / (Fintype.card (AdvicePattern (2 * ell) K) : ℝ) *
          ((feigeKilianSourceResponseMatches
            pattern
              (feigeKilianSourceRunResponseChoices
                S (feigeKilianSourceQuestionSet question phase₂)
                  (feigeKilianSourceQuestionSet question phase₁)
                  phase₁ phase₂ r pattern)
            target).card /
            (Fintype.card
              ((i : ↥pattern.1) →
                ↥(feigeKilianSourceRunResponseChoices
                  S (feigeKilianSourceQuestionSet question phase₂)
                    (feigeKilianSourceQuestionSet question phase₁)
                    phase₁ phase₂ r pattern i)) : ℝ)) := by
  let Z₁ := feigeKilianSourceQuestionSet question phase₂
  let Z₂ := feigeKilianSourceQuestionSet question phase₁
  let topMap : Ω → Fin (2 * ell) → Finset Y := fun _ q =>
    feigeKilianSourceRunTopMap
      S Z₁ Z₂ question phase₁ phase₂ k r initial indices q
  have hseed := feigeKilian_source_run_matching_seed_event
    S Z₁ Z₂ question phase₁ phase₂ k r initial indices pattern target
    hinitial hnodup hphase hpattern hresponse
  have hcoverage₁ := feigeKilian_source_question_set_coverage_and_card
    question phase₁ r ell hphase₁
  have hcoverage₂ := feigeKilian_source_question_set_coverage_and_card
    question phase₂ r ell hphase₂
  have hstrategy := feigeKilian_ordered_source_seed_lemma11_of_y_soft_extension
    S initial ell K d t pattern question target phase₁ phase₂ topMap topMap r accept
    hysoft hdisjoint hphase₁ hphase₂ hseed.2.2 hpartialY hcarrier hdegree
  have hmass := feigeKilian_source_run_advice_response_mass
    S Z₁ Z₂ question phase₁ phase₂ k r initial indices pattern target
    hnodup hpattern hresponse d ell hdegree hcoverage₂.2 hcoverage₁.2 hd hell
  exact ⟨hstrategy, hmass⟩

/-- A successful response coin at seed `r` gives the ordered Lemma-11 strategy for `r`, with the
sampled target as the response.  This is the paper's pointwise successful-coin implication; it does
not identify the seed-dependent strategy witnesses with one common prover strategy. -/
theorem feigeKilian_ordered_source_coin_match_implies_lemma11
    {Ω X Y A B : Type*}
    [DecidableEq Ω] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {b : ℕ}
    (S : Finset (X × Y)) (initial : Finset Ω)
    (ell K d t : ℕ)
    (pattern : AdvicePattern (2 * ell) K)
    (question : Ω → Fin (2 * ell) → X ⊕ Y)
    (target : (↥pattern.1) → Y)
    (phase₁ phase₂ : Finset (Fin (2 * ell)))
    (k : ℕ) (r : Ω) (indices : List (Fin (2 * ell)))
    (choices : (↥pattern.1) → Finset (X × Y))
    (sampler : (i : ↥pattern.1) → Fin b → ↥(choices i))
    (g : (i : ↥pattern.1) → Fin b)
    (accept : X → Y → A → B → Prop)
    (hysoft : YSoftExtension S accept t)
    (hdisjoint : Disjoint phase₁ phase₂)
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (hinitial : r ∈ initial)
    (hnodup : indices.Nodup)
    (hphase : phase₁ ∪ phase₂ ⊆ indices.toFinset)
    (hpattern : ∀ i : Fin (2 * ell), i ∈ pattern.1 ↔
      feigeKilianSourceRunOptionMap
        S (feigeKilianSourceQuestionSet question phase₂)
          (feigeKilianSourceQuestionSet question phase₁)
          question phase₁ phase₂ k r initial indices i = true)
    (hresponse : ∀ i : ↥pattern.1, question r i.1 = Sum.inr (target i))
    (hpartialY :
      (feigeKilianStageUnion
        (feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂
          (fun _ q => feigeKilianSourceRunTopMap
            S (feigeKilianSourceQuestionSet question phase₂)
              (feigeKilianSourceQuestionSet question phase₁)
              question phase₁ phase₂ k r initial indices q)
          (fun _ q => feigeKilianSourceRunTopMap
            S (feigeKilianSourceQuestionSet question phase₂)
              (feigeKilianSourceQuestionSet question phase₁)
              question phase₁ phase₂ k r initial indices q)
          r)).card ≤ t)
    (hcarrier : 2 * d * ell ≤ t)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hcoin : g ∈ feigeKilianSourceResponseCoinMatches pattern choices sampler target) :
    ∃ f : ↥(feigeKilianStageUnion
        (feigeKilianSourceStageCovers pattern.1 question phase₁ phase₂
          (fun _ q => feigeKilianSourceRunTopMap
            S (feigeKilianSourceQuestionSet question phase₂)
              (feigeKilianSourceQuestionSet question phase₁)
              question phase₁ phase₂ k r initial indices q)
          (fun _ q => feigeKilianSourceRunTopMap
            S (feigeKilianSourceQuestionSet question phase₂)
              (feigeKilianSourceQuestionSet question phase₁)
              question phase₁ phase₂ k r initial indices q)
          r)) → B,
      ∃ σ : (X → A) × (Y → B),
        (∀ y, σ.2 y.1 = f y) ∧
          ((∀ ⦃p : X × Y⦄, p ∈ S →
              Sum.inl p.1 ∈ feigeKilianSourceQuestionSet question phase₂ r →
              Sum.inr p.2 ∈ feigeKilianSourceQuestionSet question phase₁ r →
              accept p.1 p.2 (σ.1 p.1) (σ.2 p.2)) ∧
            (∀ ⦃p : X × Y⦄, p ∈ S →
              Sum.inl p.1 ∈ feigeKilianSourceQuestionSet question phase₁ r →
              Sum.inr p.2 ∈ feigeKilianSourceQuestionSet question phase₂ r →
              accept p.1 p.2 (σ.1 p.1) (σ.2 p.2))) := by
  let Z₁ := feigeKilianSourceQuestionSet question phase₂
  let Z₂ := feigeKilianSourceQuestionSet question phase₁
  let topMap : Ω → Fin (2 * ell) → Finset Y := fun _ q =>
    feigeKilianSourceRunTopMap
      S Z₁ Z₂ question phase₁ phase₂ k r initial indices q
  have hseed := feigeKilian_source_run_coin_match_implies_matching_seed_event
    S Z₁ Z₂ question phase₁ phase₂ k r initial indices pattern choices sampler g target
    hinitial hnodup hphase hpattern hresponse hcoin
  have hstrategy := feigeKilian_ordered_source_seed_lemma11_of_y_soft_extension
    S initial ell K d t pattern question
    (feigeKilianSourceResponseCoinTarget pattern choices sampler g)
    phase₁ phase₂ topMap topMap r accept hysoft hdisjoint hphase₁ hphase₂ hseed.2.2
    hpartialY hcarrier hdegree
  simpa [Z₁, Z₂, topMap] using hstrategy

end

end

end Games.FeigeKilian
