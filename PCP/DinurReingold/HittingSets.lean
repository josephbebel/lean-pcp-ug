import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import PCP.Repetition.Sequential
import Probability.Events.Card
import Probability.Events.Logic
import PCP.Repetition.ExpanderWalkHitter

/-!
# Hitting sets and derandomized error reduction (Dinur–Reingold, "Assignment Testers", §2.2)

This file formalizes §2.2 of Dinur & Reingold, *Assignment Testers: Towards a Combinatorial Proof
of the PCP Theorem*: the "combined hitter" of Lemma 2.4, and its standard application to
derandomized error reduction, Corollary 2.5.

## Main definitions and results

* `HittingSetFamily` states Lemma 2.4's shape: a family `F = {F_1, …, F_M}` of `k`-tuples
  of `[N]` such that every subset `T ⊆ [N]` of size `≥ μN` intersects `≥ (1-β)M` of the `F_i`'s.
* `exists_hittingSetFamily`: such a family exists for every `N`, `μ > 0` and `0 < β < 1`.
  Lemma 2.4 cites an expander-based "combined hitter" ([LPS88], Corollary C.5 in [Gol97]).
  Here the hitter is `PCP.HitterSampler`, constructed by
  `PCP.goldreich_expanderWalk_hitter_density` from an explicit spectral-expander family
  (Reingold–Vadhan–Wigderson zig-zag product). The proof transports a `HitterSampler` (a sampler
  `queries : Sample → Fin t → Rand` such that for every event `A` of probability `≤ s`, the
  probability that all `t` samples land in `A` is `≤ ε`) into a `HittingSetFamily`, via
  `Rand ≃ Fin N`, `Sample ≃ Fin M`, `s = 1 - μ` (so `A := Tᶜ` has `Pr[A] ≤ s ↔ |T| ≥ μN`) and
  `ε = β`. The statement does not include the paper's size bounds (`M = N · poly(1/β)`,
  `k = O(log(1/β)/μ)`); Corollary 2.5 below does not use them. Quantitative bounds for the
  hitter are stated separately as `PCP.AdditiveRandomBitsBound` and
  `PCP.GoldreichWalkLengthBound`.
* **Corollary 2.5**: given `N` circuits `ψ : Fin N → Z → Bool` over an arbitrary type `Z` of
  assignments, and a hitting-set family for parameters `(μ, β)`, the `M` new circuits
  `aggregateCircuits ψ Fam`, each the AND of the `k` old circuits indexed by one `F_i`, satisfy
  both properties of Corollary 2.5: `aggregateCircuits_true_of_forall` (item 1: an assignment
  satisfying every old circuit satisfies every new one) and `card_accept_aggregateCircuits_le`
  (item 2, contrapositive form: an assignment causing at most `(1-μ)N` old circuits to accept
  causes at most `βM` new circuits to accept). `card_reject_aggregateCircuits_ge` is item 2 in
  the paper's "reject" phrasing.
-/

namespace PCP.DinurReingold
section

open scoped Classical

noncomputable section

/-- **Lemma 2.4** (combined hitter).

A family `F : Fin M → Fin k → Fin N` of `M` many `k`-tuples of `[N]`, such that every subset
`T ⊆ [N]` of size at least `μN` intersects at least `(1-β)M` of the `F_i`'s (i.e. `F_i` contains
some element of `T`). -/
structure HittingSetFamily (N M k : ℕ) (μ β : ℝ) where
  /-- `F i` is the `i`-th `k`-tuple of elements of `[N]`. -/
  F : Fin M → Fin k → Fin N
  /-- The hitting property: every large-enough subset `T` of `[N]` is hit by most `F_i`'s. -/
  hit : ∀ T : Finset (Fin N), (μ * N : ℝ) ≤ (T.card : ℝ) →
      ((1 - β) * M : ℝ) ≤ ((Finset.univ.filter fun i : Fin M => ∃ j, F i j ∈ T).card : ℝ)

/-! ### `eventProb` vs. `Finset.filter`-cardinality

`PCP.HitterSampler` states its hitting guarantee with `Probability.eventProb` (the uniform
probability of an event on a finite type), while `HittingSetFamily.hit` uses a
`Finset.filter`-cardinality. These two lemmas convert between the two. -/

/-- `eventProb E` equals the filter-cardinality ratio `|{ω | E ω}| / |Ω|`, for any
`DecidablePred E` instance, so the filter can match the instance used in a later goal (such as
`HittingSetFamily.hit`). -/
theorem eventProb_eq_filter_card_div {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    Probability.eventProb E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  exact Probability.eventProb_eq_filterCard_div E

/-- The complement rule `Pr[¬E] = 1 - Pr[E]` for `eventProb`, on a nonempty finite sample space
(on the empty space every `eventProb` is `0`). -/
theorem eventProb_compl {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) [DecidablePred E] :
    Probability.eventProb (fun ω => ¬ E ω) = 1 - Probability.eventProb E := by
  exact Probability.eventProb_not_eq_one_sub E

/-- **Lemma 2.4**, existence: for every `N`, `μ > 0` and `0 < β < 1` there are `M`, `k` and a
`HittingSetFamily N M k μ β`. The family comes from the expander-walk hitter
`PCP.goldreich_expanderWalk_hitter_density`.

The proof has three cases:

* `N = 0`: the only `T` is `∅`; the empty family (`M = k = 0`) is a witness.
* `μ > 1`, `N ≥ 1`: no `T ⊆ Fin N` has `T.card ≥ μN > N`, so the hitting condition is vacuous
  and a single tuple is a witness.
* `0 < μ ≤ 1`, `N ≥ 1`: the main case. With base density `s := 1 - μ ∈ [0,1)` and error `β`,
  `PCP.goldreich_expanderWalk_hitter_density` gives a `HitterSampler (Fin N) Sample t s β`. Set
  `M := Fintype.card Sample`, `k := t`, and transport `queries` along
  `Fintype.equivFin Sample : Sample ≃ Fin M`. For `T` with `μN ≤ T.card`, the event
  `A := (· ∉ T)` has `eventProb A ≤ s`, so `HitterSampler.sound` bounds the probability that
  all queries miss `T` by `β`; `eventProb_compl` and `eventProb_eq_filter_card_div` turn this
  into the required count. If `Sample` is empty then `M = 0` and the bound is trivial. -/
theorem exists_hittingSetFamily (N : ℕ) (μ β : ℝ) (hμ : 0 < μ) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ (M k : ℕ), Nonempty (HittingSetFamily N M k μ β) := by
  classical
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · -- `N = 0`: the only `T` is `∅`; take the trivial `Fin 0`-indexed family.
    subst hN0
    refine ⟨0, 0, ⟨⟨fun i => i.elim0, ?_⟩⟩⟩
    intro T _
    simp
  · rcases le_or_gt μ 1 with hμ1 | hμ1
    · -- Main case: `0 < μ ≤ 1`, `N ≥ 1`.
      have hFinNonempty : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
      set s : ℝ := 1 - μ with hs_def
      have hs_nonneg : 0 ≤ s := by rw [hs_def]; linarith
      have hs_lt_one : s < 1 := by rw [hs_def]; linarith
      obtain ⟨t, Sample, sampleFintype, -, -, H, -⟩ :=
        PCP.goldreich_expanderWalk_hitter_density (Fin N) s β hs_nonneg hs_lt_one hβ hβ1.le
      let _ := sampleFintype
      set M : ℕ := Fintype.card Sample with hM_def
      set e : Sample ≃ Fin M := Fintype.equivFin Sample with he_def
      refine ⟨M, t, ⟨⟨fun i j => H.queries (e.symm i) j, ?_⟩⟩⟩
      intro T hT
      by_cases hSample0 : IsEmpty Sample
      · -- `M = 0`: the transported family has no indices, so its hit bound is zero.
        have := hSample0
        have hM0 : M = 0 := by rw [hM_def]; exact Fintype.card_eq_zero
        simp [hM0]
      · have hSampleNonempty : Nonempty Sample := not_isEmpty_iff.mp hSample0
        -- The complement event `A := (· ∉ T)` has `eventProb A ≤ s`.
        have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
        have hTmem : Probability.eventProb (fun r : Fin N => r ∈ T) = (T.card : ℝ) / (N : ℝ) := by
          simpa only [Fintype.card_fin] using Probability.eventProb_mem_finset T
        have hdiv : μ ≤ (T.card : ℝ) / (N : ℝ) := by
          rw [le_div_iff₀ hNposR]
          linarith [hT]
        have hAle : Probability.eventProb (fun r : Fin N => r ∉ T) ≤ s := by
          have hcompl := eventProb_compl (fun r : Fin N => r ∈ T)
          rw [hcompl, hTmem, hs_def]
          linarith [hdiv]
        have hsound := H.sound (fun r : Fin N => r ∉ T) hAle
        -- `hsound : eventProb (fun ω, ∀ j, queries ω j ∉ T) ≤ β`, i.e. "misses `T`" has prob `≤ β`.
        have hmiss_eq : (fun ω : Sample => ∀ j : Fin t, H.queries ω j ∉ T)
            = fun ω : Sample => ¬ ∃ j : Fin t, H.queries ω j ∈ T := by
          funext ω
          simp [not_exists]
        rw [hmiss_eq] at hsound
        have hcompl2 := eventProb_compl (fun ω : Sample => ∃ j : Fin t, H.queries ω j ∈ T)
        rw [hcompl2] at hsound
        have hEge : (1 - β) ≤ Probability.eventProb (fun ω : Sample => ∃ j : Fin t, H.queries ω j ∈ T) := by
          linarith [hsound]
        have hMposR : (0 : ℝ) < (M : ℝ) := by
          rw [hM_def]; exact_mod_cast Fintype.card_pos
        have hMposR' : (Fintype.card Sample : ℝ) ≠ 0 := by
          exact_mod_cast (Fintype.card_pos (α := Sample)).ne'
        have hfilterSample :
            ((Finset.univ.filter fun ω : Sample => ∃ j : Fin t, H.queries ω j ∈ T).card : ℝ)
              = Probability.eventProb (fun ω : Sample => ∃ j : Fin t, H.queries ω j ∈ T) * (M : ℝ) := by
          rw [eventProb_eq_filter_card_div, hM_def, div_mul_cancel₀ _ hMposR']
        have hcard_eq :
            (Finset.univ.filter fun i : Fin M => ∃ j, H.queries (e.symm i) j ∈ T).card
              = (Finset.univ.filter fun ω : Sample => ∃ j : Fin t, H.queries ω j ∈ T).card := by
          rw [Finset.card_filter, Finset.card_filter]
          exact Equiv.sum_comp e.symm
            (fun ω => if (∃ j : Fin t, H.queries ω j ∈ T) then (1 : ℕ) else 0)
        show ((1 - β) * M : ℝ) ≤
            ((Finset.univ.filter fun i : Fin M => ∃ j, H.queries (e.symm i) j ∈ T).card : ℝ)
        have hcard_eqR :
            ((Finset.univ.filter fun i : Fin M => ∃ j, H.queries (e.symm i) j ∈ T).card : ℝ)
              = ((Finset.univ.filter fun ω : Sample => ∃ j : Fin t, H.queries ω j ∈ T).card : ℝ) :=
          by exact_mod_cast hcard_eq
        rw [hcard_eqR, hfilterSample]
        nlinarith [hEge, hMposR]
    · -- `μ > 1`, `N ≥ 1`: `hit`'s hypothesis is always false.
      have hFinNonempty : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
      refine ⟨1, 1, ⟨⟨fun _ _ => ⟨0, hNpos⟩, ?_⟩⟩⟩
      intro T hT
      exfalso
      have hTcard : T.card ≤ N := by simpa using Finset.card_le_univ T
      have hTcardR : (T.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hTcard
      have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      nlinarith [hT, hTcardR, hNposR]

/-! ## Corollary 2.5 (application)

Given `N` circuits `ψ_1, …, ψ_N` over a set of variables (modeled generically as an arbitrary type
`Z`, the space of assignments, so this section applies uniformly whether the circuits are over
`Y` alone, as in the paper's statement, or over `X × Y`, as needed for §4.2's application to
`AssignmentTester`), and a hitting-set family witnessing Lemma 2.4 for parameters `(μ, β)`, we
build `M` new circuits, each the AND of `k` old ones. -/

variable {Z : Type} {N M k : ℕ} {μ β : ℝ}

/-- The new circuits of Corollary 2.5: `ψ'_i` is the AND of the `k` old circuits `ψ_{F_i j}`. -/
def aggregateCircuits (ψ : Fin N → Z → Bool) (Fam : HittingSetFamily N M k μ β) :
    Fin M → Z → Bool :=
  fun i z => decide (∀ j : Fin k, ψ (Fam.F i j) z = true)

@[simp] theorem aggregateCircuits_apply (ψ : Fin N → Z → Bool) (Fam : HittingSetFamily N M k μ β)
    (i : Fin M) (z : Z) :
    aggregateCircuits ψ Fam i z = decide (∀ j : Fin k, ψ (Fam.F i j) z = true) := rfl

/-- **Corollary 2.5, item 1**: every assignment satisfying all old circuits satisfies all new
circuits. -/
theorem aggregateCircuits_true_of_forall (ψ : Fin N → Z → Bool) (Fam : HittingSetFamily N M k μ β)
    (z : Z) (h : ∀ n, ψ n z = true) (i : Fin M) : aggregateCircuits ψ Fam i z = true := by
  simp only [aggregateCircuits_apply, decide_eq_true_eq]
  intro j
  exact h (Fam.F i j)

/-- The set of new circuits that reject `z` is exactly the set of `i` whose tuple `F i j` meets
the reject set of the old circuits. -/
theorem filter_ne_aggregateCircuits_eq (ψ : Fin N → Z → Bool) (Fam : HittingSetFamily N M k μ β)
    (z : Z) :
    (Finset.univ.filter fun i : Fin M => aggregateCircuits ψ Fam i z ≠ true) =
      Finset.univ.filter
        (fun i : Fin M => ∃ j, Fam.F i j ∈ Finset.univ.filter fun n : Fin N => ψ n z ≠ true) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, aggregateCircuits_apply,
    Ne, decide_eq_true_eq, not_forall]

/-- **Corollary 2.5, item 2** (paper's own "reject" phrasing): every assignment causing at least
`μN` of the old circuits to reject causes at least `(1-β)M` of the new circuits to reject. -/
theorem card_reject_aggregateCircuits_ge (ψ : Fin N → Z → Bool) (Fam : HittingSetFamily N M k μ β)
    (z : Z)
    (hrej : (μ * N : ℝ) ≤ ((Finset.univ.filter fun n : Fin N => ψ n z ≠ true).card : ℝ)) :
    ((1 - β) * M : ℝ) ≤
      ((Finset.univ.filter fun i : Fin M => aggregateCircuits ψ Fam i z ≠ true).card : ℝ) := by
  rw [filter_ne_aggregateCircuits_eq]
  exact Fam.hit _ hrej

/-- **Corollary 2.5, item 2**, contrapositive/"accept" form (the shape needed to match
`AssignmentTester.soundness`): every assignment causing at most `(1-μ)N` of the old circuits to
*accept* causes at most `βM` of the new circuits to accept. -/
theorem card_accept_aggregateCircuits_le (ψ : Fin N → Z → Bool) (Fam : HittingSetFamily N M k μ β)
    (z : Z)
    (hacc : ((Finset.univ.filter fun n : Fin N => ψ n z = true).card : ℝ) ≤ (1 - μ) * N) :
    ((Finset.univ.filter fun i : Fin M => aggregateCircuits ψ Fam i z = true).card : ℝ) ≤ β * M := by
  have htot : (Finset.univ.filter fun n : Fin N => ψ n z = true).card +
      (Finset.univ.filter fun n : Fin N => ψ n z ≠ true).card = N := by
    rw [Finset.card_filter_add_card_filter_not]
    simp
  have hrej : (μ * N : ℝ) ≤ ((Finset.univ.filter fun n : Fin N => ψ n z ≠ true).card : ℝ) := by
    have : ((Finset.univ.filter fun n : Fin N => ψ n z ≠ true).card : ℝ)
        = (N : ℝ) - ((Finset.univ.filter fun n : Fin N => ψ n z = true).card : ℝ) := by
      have := htot
      have hc : ((Finset.univ.filter fun n : Fin N => ψ n z = true).card : ℝ) +
          ((Finset.univ.filter fun n : Fin N => ψ n z ≠ true).card : ℝ) = (N : ℝ) := by
        exact_mod_cast this
      linarith
    rw [this]
    linarith
  have hnew := card_reject_aggregateCircuits_ge ψ Fam z hrej
  have htot' : (Finset.univ.filter fun i : Fin M => aggregateCircuits ψ Fam i z = true).card +
      (Finset.univ.filter fun i : Fin M => aggregateCircuits ψ Fam i z ≠ true).card = M := by
    rw [Finset.card_filter_add_card_filter_not]
    simp
  have htot'' : ((Finset.univ.filter fun i : Fin M => aggregateCircuits ψ Fam i z = true).card : ℝ) +
      ((Finset.univ.filter fun i : Fin M => aggregateCircuits ψ Fam i z ≠ true).card : ℝ)
      = (M : ℝ) := by exact_mod_cast htot'
  linarith

end

end
end PCP.DinurReingold
