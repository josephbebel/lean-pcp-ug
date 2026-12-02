import Hardness.FourToOne.Inner.SaturatedCodes
import Hardness.FourToOne.Prelim.ListDecoding

/-!
# The mixed-type shadow distribution and the label-preserving moment argument

This file repairs the proofs of Claim 6.56 and Lemma 6.60 of TR26-179 ("On the Hardness of 4-to-1
Games with Perfect Completeness").  The distribution comparison in the printed proof of
Claim 6.56 fails (`Hardness/FourToOne/ERRATA.md` E90); the shadow distribution defined here
replaces it.

## What is wrong, and what replaces it

Claim 6.56 replaces the actual flag law — `L` a uniform hyperplane of an upper mixed-type space
`L' ∈ MGr_c(ℰ', ℓ+1, ·)` containing `Q` — by "pick `Q* ⊆ Q` of codimension at most one and sample
an otherwise *unconstrained* mixed-type `L ⊇ Q*`".  That comparison is quantitatively false: the
actual law remembers that `L + Q` is again a compatible mixed-type space (the column-space
invariant of `Hardness/FourToOne/ERRATA.md` E90), and the replacement forgets it.

The repair keeps that information in the definition of the sampling family: the **shadow**

  `Sh_c(d; Q, Q*) = { L ∈ Gr(𝒱(ℰ'), d) : L ∩ Q = Q* ∧ L + Q ∈ MGr_c(ℰ', d+b, R/2^{d+b}) }`,

with `b = dim Q - dim Q* ∈ {0,1}` and `R = 2^{2ℓ}s` (Equation (7.1); stated for `d + b ≤ 2ℓ`).
For `b = 1` the comparison becomes an exact identity
(`condProb_flagPair_eq_finsetProb_shadow`); only the case `b = 0` needs an upper-extension
multiplicity calculation, and that one counts extensions of a fixed prefix, rather than forgetting
a direction of the prefix as Claim 6.56's comparison does.

The repair changes only the analysis: no prover is sent `Q`, a critical index or extra advice.
`Game3` (Definition 6.29) and its alphabet repair `gameSq` are unchanged.

## Numbering

The section labels Section 5 to Section 12 (also written §5 to §12) and the equation labels
(5.1), (6.3), (6.5), (7.1)-(7.3), (8.1)-(8.3), (9.1)-(9.7) and (10.1)-(10.4) number the steps of
this repair, not sections or equations of TR26-179; each labelled statement is stated at its
declaration.  Subsection references such as §6.5 and §6.7, and numbered definitions and lemmas
(Definition 6.52, Lemma 3.8), are to TR26-179.  Theorem 4.1, §2 and §§3-4 refer to
`Hardness.FourToOne.Inner.SaturatedCodes`, and the parameter conditions of §12 are the ones
stated there.

## Contents

* Section A — `shadowScale`, `shadowFinset`, `upperShadowFinset`, `flagPairFinset`.
* Section B — `condProb_flagPair_eq_finsetProb_shadow`, the exact `b = 1` identity,
  and `shadowUpperMultiplicity_b_zero`, the `b = 0` multiplicity comparison under the
  hypotheses of Theorem 4.1.
* Section C — `shadowGood`, the corrected goodness predicate (Equation (7.2)).
* Section E — the pair sampler of Equation (9.2).  Its second span uses `h₀ = ⌊ℓ/10⌋`, not `q₀`;
  the manuscript's `q₀` there is an error.
* Section D — the sampler estimates `shadowSampler_S1`, `shadowSampler_S2`, `shadowSampler_S3`
  of Section 9 (Equations (9.4)-(9.6)), and the row-rank failure bound `prob_rowRankFail_le`,
  for the shadow distribution.  The pruning bound does not hold for an arbitrary residual list;
  `Hardness.FourToOne.Inner.Pruning` proves its negation and the erasure step for the full list.
  The quantitative pruning bound is not proved in this file.
* Section F — the abstract moment argument (`prob_exists_of_S1_S2`,
  `labelPreservingMoment_consistentGlobal`, `residualList_card_le`) and its instance
  `shadowSampler_moment` for the shadow sampler, which uses S1-S2.
* Finally, `exists_shadowSamplerParams_of_sunflower` constructs the sampler's parameters
  `ShadowSamplerParams` from the sunflower data available in §6.5.

## Probability layer

The counting probabilities `finsetProb` and `condProb` of
`Hardness.FourToOne.Inner.LowRankGrassmann` are used throughout, with a small toolkit added here
(expectations, union bound, Bayes, Cauchy-Schwarz).  No new distribution type is introduced.
-/

namespace Hardness.FourToOne.Inner

open scoped BigOperators Classical

open Games FourToOne.Outer FourToOne.Middle

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## A finite-probability toolkit

Everything in this section is about the counting probabilities `finsetProb` / `condProb` of
`Hardness.FourToOne.Inner.LowRankGrassmann`; nothing here mentions the shadow. -/

section Toolkit

variable {α β γ : Type*}

/-- Dividing both sides of an inequality by a nonnegative real. -/
theorem div_le_div_of_nonneg_denom {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.2 hc)

/-- `finsetProb` unfolded: the fraction of `S` on which `E` holds.  Stated with an arbitrary
`Decidable` instance on `E`, so that `rw` can use it against a goal whose `Finset.filter` carries
whichever instance the ambient elaboration produced. -/
theorem finsetProb_apply (S : Finset α) (E : α → Prop) [DecidablePred E] :
    finsetProb S E = ((S.filter E).card : ℝ) / (S.card : ℝ) := by
  unfold finsetProb
  congr 3
  exact Finset.filter_congr_decidable S E _

/-- `condProb` unfolded: the uniform probability of `E` on the sub-collection `S.filter C`. -/
theorem condProb_apply (S : Finset α) (C E : α → Prop) [DecidablePred C] :
    condProb S C E = finsetProb (S.filter C) E := by
  unfold condProb
  congr 1
  exact Finset.filter_congr_decidable S C _

/-- The uniform probability on the empty set is `0`, by the convention of `finsetProb`. -/
theorem finsetProb_empty (E : α → Prop) : finsetProb (∅ : Finset α) E = 0 := by
  classical
  unfold finsetProb
  simp

/-- A probability is at most one. -/
theorem finsetProb_le_one (S : Finset α) (E : α → Prop) : finsetProb S E ≤ 1 := by
  rw [finsetProb_apply]
  rcases Nat.eq_zero_or_pos S.card with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_filter_le _ _

/-- Monotonicity of `finsetProb` in the event. -/
theorem finsetProb_mono (S : Finset α) {E E' : α → Prop} (h : ∀ x ∈ S, E x → E' x) :
    finsetProb S E ≤ finsetProb S E' := by
  have hcard : ((S.filter E).card : ℝ) ≤ ((S.filter E').card : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, h x hx.1 hx.2⟩)
  rw [finsetProb_apply, finsetProb_apply]
  exact div_le_div_of_nonneg_denom hcard (Nat.cast_nonneg _)

/-- Two events that agree on `S.filter C` have the same conditional probability. -/
theorem condProb_congr (S : Finset α) (C : α → Prop) {E E' : α → Prop}
    (h : ∀ x ∈ S, C x → (E x ↔ E' x)) : condProb S C E = condProb S C E' := by
  rw [condProb_apply, condProb_apply]
  refine finsetProb_congr _ fun x hx => ?_
  rw [Finset.mem_filter] at hx
  exact h x hx.1 hx.2

/-- Monotonicity of `condProb` in the event. -/
theorem condProb_mono (S : Finset α) (C : α → Prop) {E E' : α → Prop}
    (h : ∀ x ∈ S, C x → E x → E' x) : condProb S C E ≤ condProb S C E' := by
  rw [condProb_apply, condProb_apply]
  refine finsetProb_mono _ fun x hx => ?_
  rw [Finset.mem_filter] at hx
  exact h x hx.1 hx.2

/-- A conditional probability is at most one. -/
theorem condProb_le_one (S : Finset α) (C E : α → Prop) : condProb S C E ≤ 1 :=
  finsetProb_le_one _ _

/-- Transporting a uniform probability along an injection. -/
theorem finsetProb_image_of_injective [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (S : Finset α) (E : β → Prop) :
    finsetProb (S.image f) E = finsetProb S (fun x => E (f x)) := by
  classical
  have himg : (S.image f).filter E = (S.filter fun x => E (f x)).image f := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hy⟩
  rw [finsetProb_apply, finsetProb_apply, himg, Finset.card_image_of_injective _ hf,
    Finset.card_image_of_injective _ hf]

/-- The multiplication rule `P[C ∧ E] = P[C] · P[E | C]`. -/
theorem finsetProb_and (S : Finset α) (C E : α → Prop) :
    finsetProb S (fun x => C x ∧ E x) = finsetProb S C * condProb S C E := by
  classical
  have hff : (S.filter C).filter E = S.filter (fun x => C x ∧ E x) := by
    ext x
    simp only [Finset.mem_filter]
    tauto
  rw [condProb_apply, finsetProb_apply, finsetProb_apply, finsetProb_apply, hff]
  rcases Nat.eq_zero_or_pos (S.filter C).card with h0 | h0
  · have hsub : S.filter (fun x => C x ∧ E x) ⊆ S.filter C := by
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    have hz : (S.filter fun x => C x ∧ E x).card = 0 :=
      Nat.le_zero.1 (h0 ▸ Finset.card_le_card hsub)
    rw [hz, h0]
    norm_num
  · have hne : ((S.filter C).card : ℝ) ≠ 0 := by positivity
    field_simp

/-- Bayes' identity in the counting layer, Equation (9.7):
`P[C | Z] · P[Z] = P[C] · P[Z | C]`.  The two-block calculation of S1 uses it in this form: the
two critical conditions are independent only under the product measure on `V_i ∩ V_j`, not after
conditioning on rows lying in an arbitrary `W`. -/
theorem condProb_bayes (S : Finset α) (C Z : α → Prop) :
    finsetProb S Z * condProb S Z C = finsetProb S C * condProb S C Z := by
  rw [← finsetProb_and S C Z, ← finsetProb_and S Z C]
  exact finsetProb_congr _ fun _ _ => and_comm

/-- Splitting an event on a second event. -/
theorem finsetProb_split (S : Finset α) (Ev M : α → Prop) :
    finsetProb S Ev
      = finsetProb S (fun x => Ev x ∧ ¬ M x) + finsetProb S (fun x => Ev x ∧ M x) := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := S.filter Ev) M
  have h1 : (S.filter Ev).filter M = S.filter (fun x => Ev x ∧ M x) := by
    ext x; simp only [Finset.mem_filter]; tauto
  have h2 : (S.filter Ev).filter (fun x => ¬ M x) = S.filter (fun x => Ev x ∧ ¬ M x) := by
    ext x; simp only [Finset.mem_filter]; tauto
  rw [h1, h2] at h
  have hcast : ((S.filter Ev).card : ℝ)
      = ((S.filter (fun x => Ev x ∧ ¬ M x)).card : ℝ)
        + ((S.filter (fun x => Ev x ∧ M x)).card : ℝ) := by
    rw [← h]
    push_cast
    ring
  rw [finsetProb_apply, finsetProb_apply, finsetProb_apply, ← add_div, hcast]

/-- The union bound over a finite family. -/
theorem finsetProb_le_sum (S : Finset α) (T : Finset γ) (E : α → Prop) (Ev : γ → α → Prop)
    (h : ∀ x ∈ S, E x → ∃ i ∈ T, Ev i x) :
    finsetProb S E ≤ ∑ i ∈ T, finsetProb S (Ev i) := by
  classical
  have hsub : S.filter E ⊆ T.biUnion (fun i => S.filter (Ev i)) := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨i, hi, hix⟩ := h x hx.1 hx.2
    exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨hx.1, hix⟩⟩
  have hcard : ((S.filter E).card : ℝ) ≤ ∑ i ∈ T, ((S.filter (Ev i)).card : ℝ) := by
    have hle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hle
  have hsum : ∑ i ∈ T, finsetProb S (Ev i)
      = (∑ i ∈ T, ((S.filter (Ev i)).card : ℝ)) / (S.card : ℝ) := by
    rw [Finset.sum_div]
    rfl
  rw [finsetProb_apply, hsum]
  exact div_le_div_of_nonneg_denom hcard (Nat.cast_nonneg _)

/-! ### Expectations -/

/-- The mean of `f` under the uniform distribution on `S` (zero when `S` is empty). -/
def finsetExpect (S : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ S, f x) / (S.card : ℝ)

/-- The indicator of a proposition, with one fixed (classical) `Decidable` instance.  Fixing the
instance here is what keeps every `ite` in this file syntactically equal to every other, which
`rw` and `linarith` both require. -/
def ind (P : Prop) : ℝ := @ite ℝ P (Classical.propDecidable P) 1 0

@[simp] theorem ind_pos (P : Prop) (h : P) : ind P = 1 := by
  simp [ind, h]

@[simp] theorem ind_neg (P : Prop) (h : ¬ P) : ind P = 0 := by
  simp [ind, h]

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by
  by_cases h : P
  · rw [ind_pos P h]; norm_num
  · rw [ind_neg P h]

theorem ind_pos_iff (P : Prop) : 0 < ind P ↔ P := by
  by_cases h : P
  · simp [h]
  · simp [h]

theorem ind_mul (P R : Prop) : ind P * ind R = ind (P ∧ R) := by
  by_cases h1 : P <;> by_cases h2 : R <;> simp [ind, h1, h2]

theorem sum_ind (S : Finset α) (E : α → Prop) :
    ∑ x ∈ S, ind (E x) = ((S.filter E).card : ℝ) := by
  classical
  rw [show (fun x => ind (E x)) = (fun x => if E x then (1 : ℝ) else 0) from rfl,
    Finset.sum_boole]

/-- The mean of an indicator is a probability. -/
theorem finsetExpect_indicator (S : Finset α) (E : α → Prop) :
    finsetExpect S (fun x => ind (E x)) = finsetProb S E := by
  rw [finsetExpect, finsetProb_apply, sum_ind]

/-- Linearity of the mean over a finite sum. -/
theorem finsetExpect_sum (S : Finset α) (T : Finset γ) (f : γ → α → ℝ) :
    finsetExpect S (fun x => ∑ i ∈ T, f i x) = ∑ i ∈ T, finsetExpect S (f i) := by
  rw [finsetExpect, Finset.sum_comm, Finset.sum_div]
  rfl

/-- `Z = ∑_{i ∈ T} 1_{Ev i}`, the counting random variable of the moment argument. -/
def indicatorCount (T : Finset γ) (Ev : γ → α → Prop) (x : α) : ℝ :=
  ∑ i ∈ T, ind (Ev i x)

theorem indicatorCount_nonneg (T : Finset γ) (Ev : γ → α → Prop) (x : α) :
    0 ≤ indicatorCount T Ev x :=
  Finset.sum_nonneg fun _ _ => ind_nonneg _

/-- `Z > 0` is exactly "some `Ev i` occurred" — the property the manuscript's `𝒵_j` lacks. -/
theorem indicatorCount_pos_iff (T : Finset γ) (Ev : γ → α → Prop) (x : α) :
    0 < indicatorCount T Ev x ↔ ∃ i ∈ T, Ev i x := by
  classical
  rw [indicatorCount, sum_ind]
  constructor
  · intro h
    have hne : (T.filter (fun i => Ev i x)).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      rw [hc] at h
      simp at h
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩
  · rintro ⟨i, hi, hix⟩
    have hne : (T.filter (fun i => Ev i x)).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hix⟩⟩
    have hpos := Finset.card_pos.2 hne
    exact_mod_cast hpos

/-- The mean of `Z`. -/
theorem finsetExpect_indicatorCount (S : Finset α) (T : Finset γ) (Ev : γ → α → Prop) :
    finsetExpect S (indicatorCount T Ev) = ∑ i ∈ T, finsetProb S (Ev i) := by
  rw [show (indicatorCount T Ev) = (fun x => ∑ i ∈ T, ind (Ev i x)) from rfl, finsetExpect_sum]
  exact Finset.sum_congr rfl fun i _ => finsetExpect_indicator S (Ev i)

/-- The second moment of `Z`. -/
theorem finsetExpect_indicatorCount_sq (S : Finset α) (T : Finset γ) (Ev : γ → α → Prop) :
    finsetExpect S (fun x => (indicatorCount T Ev x) ^ 2)
      = ∑ i ∈ T, ∑ j ∈ T, finsetProb S (fun x => Ev i x ∧ Ev j x) := by
  classical
  have hsq : ∀ x : α, (indicatorCount T Ev x) ^ 2
      = ∑ i ∈ T, ∑ j ∈ T, ind (Ev i x ∧ Ev j x) := by
    intro x
    rw [indicatorCount, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ind_mul _ _
  simp only [hsq]
  rw [finsetExpect_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsetExpect_sum]
  exact Finset.sum_congr rfl fun j _ => finsetExpect_indicator S _

/-! ### Cauchy-Schwarz and Paley-Zygmund -/

/-- Cauchy-Schwarz: `(E f)² ≤ P[f > 0] · E[f²]` for a nonnegative `f`. -/
theorem sq_finsetExpect_le (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    (finsetExpect S f) ^ 2
      ≤ finsetProb S (fun x => 0 < f x) * finsetExpect S (fun x => f x ^ 2) := by
  classical
  have hsplit : ∑ x ∈ S.filter (fun x => 0 < f x), f x = ∑ x ∈ S, f x := by
    refine Finset.sum_filter_of_ne ?_
    intro x hx hne
    rcases lt_or_eq_of_le (hf x hx) with h | h
    · exact h
    · exact absurd h.symm hne
  have hcs : (∑ x ∈ S.filter (fun x => 0 < f x), f x) ^ 2
      ≤ ((S.filter (fun x => 0 < f x)).card : ℝ)
        * ∑ x ∈ S.filter (fun x => 0 < f x), f x ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hmono : ∑ x ∈ S.filter (fun x => 0 < f x), f x ^ 2 ≤ ∑ x ∈ S, f x ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  have hkey : (∑ x ∈ S, f x) ^ 2
      ≤ ((S.filter (fun x => 0 < f x)).card : ℝ) * ∑ x ∈ S, f x ^ 2 := by
    rw [← hsplit]
    refine hcs.trans ?_
    exact mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
  rw [finsetExpect, finsetExpect, finsetProb_apply, div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_denom hkey (by positivity)

/-- `(E f)² ≤ E[f²]`. -/
theorem sq_finsetExpect_le_expect_sq (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    (finsetExpect S f) ^ 2 ≤ finsetExpect S (fun x => f x ^ 2) := by
  refine (sq_finsetExpect_le S f hf).trans ?_
  have h0 : 0 ≤ finsetExpect S (fun x => f x ^ 2) := by
    rw [finsetExpect]
    positivity
  nlinarith [finsetProb_le_one S (fun x => 0 < f x), finsetProb_nonneg S (fun x => 0 < f x)]

/-- **Paley-Zygmund**, in the form used by Section 10: for a nonnegative `f`, `E f ≥ a ≥ 0`
and `E f² ≤ b` with `b > 0` give `P[f > 0] ≥ a²/b`. -/
theorem prob_pos_ge_of_moments (S : Finset α) (f : α → ℝ) (a b : ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (ha : 0 ≤ a) (hb : 0 < b)
    (h1 : a ≤ finsetExpect S f) (h2 : finsetExpect S (fun x => f x ^ 2) ≤ b) :
    a ^ 2 / b ≤ finsetProb S (fun x => 0 < f x) := by
  have hcs := sq_finsetExpect_le S f hf
  have hsq : a ^ 2 ≤ (finsetExpect S f) ^ 2 := by nlinarith
  have hP : 0 ≤ finsetProb S (fun x => 0 < f x) := finsetProb_nonneg _ _
  have hkey : a ^ 2 ≤ finsetProb S (fun x => 0 < f x) * b := by nlinarith
  rw [div_le_iff₀ hb]
  exact hkey

/-! ### Weighted averages against uniform ones

The multiplicative comparison behind Equation (7.3): a law with a *density* in `[c, c⁻¹]` relative
to a uniform one is within total variation `1 - c` of it.  It is stated for a weighted average, so
that the fibre sizes of the flag law can be used as the weights. -/

/-- If the weights `n` on a finite set `S` are positive and satisfy `c·∑_{y ∈ S} n y ≤ n x·|S|`
for every `x ∈ S` — which is what a multiplicative envelope `m ≤ n ≤ M` with `c = m/M` gives —
then the `n`-weighted average of any `[0,1]`-valued function differs from its plain average by at
most `1 - c`. -/
theorem abs_weightedAvg_sub_avg_le (S : Finset α) (n a : α → ℝ) (c : ℝ) (hc1 : c ≤ 1)
    (hpos : ∀ x ∈ S, 0 < n x)
    (hcmp : ∀ x ∈ S, c * (∑ y ∈ S, n y) ≤ n x * (S.card : ℝ))
    (ha0 : ∀ x ∈ S, 0 ≤ a x) (ha1 : ∀ x ∈ S, a x ≤ 1) :
    |(∑ x ∈ S, n x * a x) / (∑ x ∈ S, n x) - (∑ x ∈ S, a x) / (S.card : ℝ)| ≤ 1 - c := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using by linarith
  set K : ℝ := (S.card : ℝ) with hKdef
  set N : ℝ := ∑ y ∈ S, n y with hNdef
  set A : ℝ := ∑ x ∈ S, a x with hAdef
  set B : ℝ := ∑ x ∈ S, n x * a x with hBdef
  have hK : 0 < K := by
    rw [hKdef]; exact_mod_cast Finset.card_pos.2 hS
  have hN : 0 < N := Finset.sum_pos hpos hS
  have hA0 : 0 ≤ A := Finset.sum_nonneg ha0
  have hAK : A ≤ K := by
    calc A ≤ ∑ _x ∈ S, (1 : ℝ) := Finset.sum_le_sum ha1
      _ = K := by simp [hKdef]
  -- the difference of the two averages, cleared of denominators
  have hrw : ∑ x ∈ S, (n x * K - N) * a x = B * K - A * N := by
    have hpt : ∀ x ∈ S, (n x * K - N) * a x = (n x * a x) * K - a x * N :=
      fun x _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  -- upper bound
  have hup : B * K - A * N ≤ (1 - c) * (N * K) := by
    have hstep : ∑ x ∈ S, (n x * K - N) * a x
        ≤ ∑ x ∈ S, ((n x * K - c * N) - (1 - c) * N * a x) := by
      refine Finset.sum_le_sum fun x hx => ?_
      have h1 : 0 ≤ n x * K - c * N := by linarith [hcmp x hx]
      nlinarith [ha1 x hx, ha0 x hx]
    have hsum : ∑ x ∈ S, ((n x * K - c * N) - (1 - c) * N * a x)
        = (N * K - c * N * K) - (1 - c) * N * A := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.sum_mul,
        ← Finset.mul_sum, ← hNdef, ← hAdef, nsmul_eq_mul, ← hKdef]
      ring
    rw [hrw] at hstep
    rw [hsum] at hstep
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - c) hN.le) hA0]
  -- lower bound
  have hlo : -((1 - c) * (N * K)) ≤ B * K - A * N := by
    have hstep : ∑ x ∈ S, ((c * N - N) * a x) ≤ ∑ x ∈ S, (n x * K - N) * a x := by
      refine Finset.sum_le_sum fun x hx => ?_
      have h1 : c * N ≤ n x * K := hcmp x hx
      nlinarith [ha0 x hx]
    have hsum : ∑ x ∈ S, ((c * N - N) * a x) = (c * N - N) * A := by
      rw [← Finset.mul_sum]
    rw [hrw, hsum] at hstep
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - c) hA0, hN.le, hK.le]
  have hdiff : B / N - A / K = (B * K - A * N) / (N * K) := by
    field_simp
  rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N * K),
    div_le_iff₀ (by positivity : (0 : ℝ) < N * K)]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The fibrewise form of Equation (7.3).**  If `f` maps a finite set `T` into `S`, every fibre
`f⁻¹(y)` (`y ∈ S`) is nonempty with size `n y`, and the fibre sizes satisfy the multiplicative
comparison `c·∑ n ≤ n y·|S|`, then the pushforward law of the uniform law on `T` is within
`1 - c` of the uniform law on `S`, event by event. -/
theorem abs_finsetProb_fiber_sub_le {β : Type*} [DecidableEq β] (T : Finset α) (S : Finset β)
    (f : α → β) (n : β → ℕ) (c : ℝ) (hc1 : c ≤ 1)
    (hf : ∀ x ∈ T, f x ∈ S)
    (hn : ∀ y ∈ S, (T.filter fun x => f x = y).card = n y)
    (hpos : ∀ y ∈ S, 0 < n y)
    (hcmp : ∀ y ∈ S, c * (∑ z ∈ S, (n z : ℝ)) ≤ (n y : ℝ) * (S.card : ℝ))
    (Ev : β → Prop) :
    |finsetProb T (fun x => Ev (f x)) - finsetProb S Ev| ≤ 1 - c := by
  classical
  -- the two cardinalities, fibrewise
  have hTcard : (T.card : ℝ) = ∑ y ∈ S, (n y : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ)
      ((Finset.card_eq_sum_card_fiberwise hf).trans (Finset.sum_congr rfl hn))
  have hfib : ∀ y ∈ S, ((T.filter fun x => Ev (f x)).filter fun x => f x = y).card
      = (n y : ℝ) * ind (Ev y) := by
    intro y hy
    by_cases hEy : Ev y
    · have hset : ((T.filter fun x => Ev (f x)).filter fun x => f x = y)
          = T.filter fun x => f x = y := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hx, -⟩, hxy⟩; exact ⟨hx, hxy⟩
        · rintro ⟨hx, hxy⟩; exact ⟨⟨hx, hxy ▸ hEy⟩, hxy⟩
      rw [hset, hn y hy]
      simp [ind, hEy]
    · have hset : ((T.filter fun x => Ev (f x)).filter fun x => f x = y) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        simp only [Finset.mem_filter] at hx
        exact hEy (hx.2 ▸ hx.1.2)
      rw [hset]
      simp [ind, hEy]
  have hTEcard : ((T.filter fun x => Ev (f x)).card : ℝ)
      = ∑ y ∈ S, (n y : ℝ) * ind (Ev y) := by
    have hmap : ∀ x ∈ T.filter (fun x => Ev (f x)), f x ∈ S :=
      fun x hx => hf x (Finset.mem_filter.1 hx).1
    rw [show ((T.filter fun x => Ev (f x)).card : ℝ)
        = ((∑ y ∈ S, ((T.filter fun x => Ev (f x)).filter fun x => f x = y).card : ℕ) : ℝ) from
      congrArg _ (Finset.card_eq_sum_card_fiberwise hmap), Nat.cast_sum]
    exact Finset.sum_congr rfl hfib
  have hSum : finsetProb T (fun x => Ev (f x))
      = (∑ y ∈ S, (n y : ℝ) * ind (Ev y)) / (∑ y ∈ S, (n y : ℝ)) := by
    rw [finsetProb_apply, hTEcard, hTcard]
  have hSum' : finsetProb S Ev = (∑ y ∈ S, ind (Ev y)) / (S.card : ℝ) := by
    rw [finsetProb_apply, sum_ind]
  rw [hSum, hSum']
  exact abs_weightedAvg_sub_avg_le S (fun y => (n y : ℝ)) (fun y => ind (Ev y)) c hc1
    (fun y hy => by exact_mod_cast hpos y hy) hcmp
    (fun y _ => ind_nonneg _) (fun y _ => by unfold ind; split <;> norm_num)

/-- **Multiplicative transfer along a fibration.**  If every fibre weight is at least a fraction
`c` of the average weight, a *lower* bound on the base probability transfers to the total with the
factor `c`.

This is the form Section 7 needs and `abs_finsetProb_fiber_sub_le` does not supply: the additive
comparison `|P_T - P_S| ≤ 1 - c` is useless when the agreeing set has density far below `1 - c`,
which is exactly the regime of the local decoder. -/
theorem le_finsetProb_fiber_of_cmp {β : Type*} [DecidableEq β] (T : Finset α) (S : Finset β)
    (f : α → β) (n : β → ℕ) (c : ℝ)
    (hf : ∀ x ∈ T, f x ∈ S)
    (hn : ∀ y ∈ S, (T.filter fun x => f x = y).card = n y)
    (hpos : ∀ y ∈ S, 0 < n y)
    (hcmp : ∀ y ∈ S, c * (∑ z ∈ S, (n z : ℝ)) ≤ (n y : ℝ) * (S.card : ℝ))
    (Ev : β → Prop) :
    c * finsetProb S Ev ≤ finsetProb T (fun x => Ev (f x)) := by
  classical
  have hTcard : (T.card : ℝ) = ∑ y ∈ S, (n y : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ)
      ((Finset.card_eq_sum_card_fiberwise hf).trans (Finset.sum_congr rfl hn))
  have hfibE : ∀ y ∈ S, ((T.filter fun x => Ev (f x)).filter fun x => f x = y).card
      = (n y : ℝ) * ind (Ev y) := by
    intro y hy
    by_cases hEy : Ev y
    · have hset : ((T.filter fun x => Ev (f x)).filter fun x => f x = y)
          = T.filter fun x => f x = y := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hx, -⟩, hxy⟩; exact ⟨hx, hxy⟩
        · rintro ⟨hx, hxy⟩; exact ⟨⟨hx, hxy ▸ hEy⟩, hxy⟩
      rw [hset, hn y hy]
      simp [ind, hEy]
    · have hset : ((T.filter fun x => Ev (f x)).filter fun x => f x = y) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        simp only [Finset.mem_filter] at hx
        exact hEy (hx.2 ▸ hx.1.2)
      rw [hset]
      simp [ind, hEy]
  have hTEcard : ((T.filter fun x => Ev (f x)).card : ℝ)
      = ∑ y ∈ S, (n y : ℝ) * ind (Ev y) := by
    have hmap : ∀ x ∈ T.filter (fun x => Ev (f x)), f x ∈ S :=
      fun x hx => hf x (Finset.mem_filter.1 hx).1
    rw [show ((T.filter fun x => Ev (f x)).card : ℝ)
        = ((∑ y ∈ S, ((T.filter fun x => Ev (f x)).filter fun x => f x = y).card : ℕ) : ℝ) from
      congrArg _ (Finset.card_eq_sum_card_fiberwise hmap), Nat.cast_sum]
    exact Finset.sum_congr rfl hfibE
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have hT : T = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x hx => absurd (hf x hx) (Finset.notMem_empty _)
    rw [hT]
    simp [finsetProb_empty]
  · have hScard : (0 : ℝ) < (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 hSne
    have hnsum : (0 : ℝ) < ∑ y ∈ S, (n y : ℝ) := by
      obtain ⟨y₀, hy₀⟩ := hSne
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun y => (n y : ℝ))
        (fun y hy => by exact_mod_cast Nat.zero_le (n y)) hy₀)
      exact_mod_cast hpos y₀ hy₀
    rw [finsetProb_apply, finsetProb_apply, hTcard, hTEcard, ← sum_ind]
    rw [mul_div_assoc', div_le_div_iff₀ hScard hnsum]
    have hkey : ∀ y ∈ S, c * (∑ z ∈ S, (n z : ℝ)) * ind (Ev y)
        ≤ (n y : ℝ) * ind (Ev y) * (S.card : ℝ) := by
      intro y hy
      have h1 := hcmp y hy
      have h2 := ind_nonneg (Ev y)
      nlinarith [h1, h2]
    calc c * (∑ y ∈ S, ind (Ev y)) * (∑ y ∈ S, (n y : ℝ))
        = ∑ y ∈ S, c * (∑ z ∈ S, (n z : ℝ)) * ind (Ev y) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ ∑ y ∈ S, (n y : ℝ) * ind (Ev y) * (S.card : ℝ) := Finset.sum_le_sum hkey
      _ = (∑ y ∈ S, (n y : ℝ) * ind (Ev y)) * (S.card : ℝ) := by rw [Finset.sum_mul]

end Toolkit

/-! ## Linear-algebra input: determinacy of the upper space

If `Q*` is a hyperplane of `Q` and `L ∩ Q = Q*`, then `L + Q` is the only subspace of dimension
`dim L + 1` containing `L` and `Q`; this makes the case `b = 1` exact.  The section ends with the
subadditivity of codimension under intersection. -/

section LinAlg

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- If `Q*` is a hyperplane of `Q` and `L ∩ Q = Q*`, then `L + Q` has one more dimension
than `L`. -/
theorem finrank_sup_of_inf_eq {Q Q' L : Submodule K V}
    (hQQ' : Module.finrank K Q = Module.finrank K Q' + 1) (hinf : L ⊓ Q = Q') :
    Module.finrank K ↥(L ⊔ Q) = Module.finrank K L + 1 := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq L Q
  rw [hinf] at hmod
  omega

/-- **Determinacy** (Section 7).  If `Q*` is a hyperplane of `Q`, `L` is a
hyperplane of `L'`, `Q ⊆ L'` and `L ∩ Q = Q*`, then `L' = L + Q` — the upper space is *determined*
by the lower one.  This is what makes conditioning the flag law on `L ∩ Q = Q*` an exact identity
rather than an approximation. -/
theorem sup_eq_of_inf_eq_of_finrank {Q Q' L L' : Submodule K V}
    (hQQ' : Module.finrank K Q = Module.finrank K Q' + 1)
    (hLL' : Module.finrank K L' = Module.finrank K L + 1)
    (hL : L ≤ L') (hQ : Q ≤ L') (hinf : L ⊓ Q = Q') : L ⊔ Q = L' :=
  Submodule.eq_of_le_of_finrank_eq (sup_le hL hQ)
    (by rw [finrank_sup_of_inf_eq hQQ' hinf, hLL'])

/-- With `Q*` a hyperplane of `Q`, a subspace containing `Q*` but **not** `Q` meets `Q` in
exactly `Q*`. -/
theorem inf_eq_of_not_le {Q Q' L : Submodule K V}
    (hQ'Q : Q' ≤ Q) (hQQ' : Module.finrank K Q = Module.finrank K Q' + 1)
    (hQ'L : Q' ≤ L) (hQL : ¬ Q ≤ L) : L ⊓ Q = Q' := by
  have h1 : Q' ≤ L ⊓ Q := le_inf hQ'L hQ'Q
  have h2 : (L ⊓ Q : Submodule K V) ≤ Q := inf_le_right
  have hr1 := Submodule.finrank_mono h1
  have hr2 := Submodule.finrank_mono h2
  rcases Nat.lt_or_ge (Module.finrank K (L ⊓ Q : Submodule K V))
      (Module.finrank K Q' + 1) with hlt | hge
  · exact (Submodule.eq_of_le_of_finrank_eq h1 (by omega)).symm
  · exact absurd (Submodule.eq_of_le_of_finrank_eq h2 (by omega) ▸ inf_le_left) hQL

/-- Codimensions are subadditive under intersection.  This is the shape in which the sunflower
extraction of Section 9 is applied: with `V = 𝒱(ℰ)`, `V_i = 𝒱(ℰ'_i)`, critical
block size `n` and `d₀ = 9k² - n²`, one has `codim_V W_i = d₀ + w`, and distinct critical indices
give `V_i + V_j = V`, so the common span obtained by applying the sunflower lemma **in `V`**
satisfies `codim_V W ≤ codim_V (W_i + W_j) ≤ 2w ≤ 2q₀` (Equation (9.1)).  Repeated `W_i` are
handled separately and have `w' = 0`. -/
theorem relCodim_inf_le (V₀ A B : Submodule K V) (hA : A ≤ V₀) (hB : B ≤ V₀) :
    Module.finrank K V₀ - Module.finrank K ↥(A ⊓ B)
      ≤ (Module.finrank K V₀ - Module.finrank K A)
        + (Module.finrank K V₀ - Module.finrank K B) := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hsup : Module.finrank K ↥(A ⊔ B) ≤ Module.finrank K V₀ :=
    Submodule.finrank_mono (sup_le hA hB)
  have hA' : Module.finrank K A ≤ Module.finrank K V₀ := Submodule.finrank_mono hA
  have hB' : Module.finrank K B ≤ Module.finrank K V₀ := Submodule.finrank_mono hB
  omega

end LinAlg

variable {t : ℕ}

/-! ## (A) The shadow distribution (Section 7, Equation (7.1)) -/

/-- The multiplicity parameter `R / 2^{d+b}` of Equation (7.1), for `R = 2^{2ℓ}s`.  Written
without division: for `d + b ≤ 2ℓ` this is exactly `R / 2^{d+b}`.  At the largest level used by
the pair sampler, `d = D = 2ℓ - h₀`, it is `2^{h₀-b}s`. -/
def shadowScale (ℓ d b s : ℕ) : ℕ := 2 ^ (2 * ℓ - (d + b)) * s

/-- **Equation (7.1)**: the *mixed-type shadow*

`Sh_c(d; Q, Q*) = { L ∈ Gr(𝒱(ℰ'), d) : L ∩ Q = Q* ∧ L + Q ∈ MGr_c(ℰ', d+b, R/2^{d+b}) }`,

carried as a `Finset` (the sample space of the uniform shadow law) and with the zoom-out
condition `L ⊆ W` built in — take `W = ⊤` for the unrestricted family.

For `b = 0` this is the ordinary mixed-type level containing `Q`.  For `b = 1` it *remembers*
that adjoining the omitted direction of `Q` recovers a compatible upper code space; that memory
is precisely the column-space invariant whose loss breaks Claim 6.56's comparison
(`Hardness/FourToOne/ERRATA.md` E90).

This is a new analysis definition, not terminology of TR26-179. -/
def shadowFinset (c : Fin t) (Es : Fin t → Finset ι) (ℓ s d b : ℕ)
    (Q Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) := by
  classical
  exact Finset.univ.filter fun L =>
    L ≤ packetSpace Es ∧ L ≤ W ∧ Module.finrank (ZMod 2) L = d ∧ L ⊓ Q = Q' ∧
      MGr (critOne c) Es (d + b) (shadowScale ℓ d b s) (L ⊔ Q)

theorem mem_shadowFinset {c : Fin t} {Es : Fin t → Finset ι} {ℓ s d b : ℕ}
    {Q Q' W L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} :
    L ∈ shadowFinset c Es ℓ s d b Q Q' W ↔
      (L ≤ packetSpace Es ∧ L ≤ W ∧ Module.finrank (ZMod 2) L = d ∧ L ⊓ Q = Q' ∧
        MGr (critOne c) Es (d + b) (shadowScale ℓ d b s) (L ⊔ Q)) := by
  classical
  simp [shadowFinset]

/-- The eligible *upper* spaces of the actual flag law: the mixed-type spaces of dimension `d+b`
between `Q` and the zoom-out `W`. -/
def upperShadowFinset (c : Fin t) (Es : Fin t → Finset ι) (ℓ s d b : ℕ)
    (Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) := by
  classical
  exact Finset.univ.filter fun L' =>
    Q ≤ L' ∧ L' ≤ W ∧ Module.finrank (ZMod 2) L' = d + b ∧
      MGr (critOne c) Es (d + b) (shadowScale ℓ d b s) L'

theorem mem_upperShadowFinset {c : Fin t} {Es : Fin t → Finset ι} {ℓ s d b : ℕ}
    {Q W L' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} :
    L' ∈ upperShadowFinset c Es ℓ s d b Q W ↔
      (Q ≤ L' ∧ L' ≤ W ∧ Module.finrank (ZMod 2) L' = d + b ∧
        MGr (critOne c) Es (d + b) (shadowScale ℓ d b s) L') := by
  classical
  simp [upperShadowFinset]

/-- The **actual flag law** of Claim 6.56, as a uniform law on pairs `(L', L)`: `L'` an eligible
upper mixed-type space of dimension `d+1` between `Q` and `W`, and `L ⊆ L'` a subspace of
dimension `d`, i.e. a hyperplane of `L'`.

Sampling the *pair* uniformly is the same as sampling `L'` uniformly and then a uniform
hyperplane of it, because every `L'` here has the same dimension `d+1` and therefore the same
number of hyperplanes.  When `Q*` is a hyperplane of `Q`, every eligible `L'` also has the same
number, `2^{d-dim Q*}`, of hyperplanes meeting `Q` in `Q*` (`card_shadowFibre_b_one`), so the law
conditioned on `L ∩ Q = Q*` is uniform on the shadow and not merely supported on it. -/
def flagPairFinset (c : Fin t) (Es : Fin t → Finset ι) (ℓ s d : ℕ)
    (Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))
      × Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) := by
  classical
  exact Finset.univ.filter fun P =>
    P.1 ∈ upperShadowFinset c Es ℓ s d 1 Q W ∧ P.2 ≤ P.1 ∧
      Module.finrank (ZMod 2) P.2 = d

theorem mem_flagPairFinset {c : Fin t} {Es : Fin t → Finset ι} {ℓ s d : ℕ}
    {Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    {P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))
      × Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} :
    P ∈ flagPairFinset c Es ℓ s d Q W ↔
      (P.1 ∈ upperShadowFinset c Es ℓ s d 1 Q W ∧ P.2 ≤ P.1 ∧
        Module.finrank (ZMod 2) P.2 = d) := by
  classical
  simp [flagPairFinset]

/-! ## (B) The exact `b = 1` identity -/

/-- For `b = 1`, a flag pair whose lower space meets `Q` in `Q*` is the
*same data* as a point of the shadow.  The upper space is not extra information — it is `L + Q`. -/
theorem mem_flagPair_and_inf_iff {c : Fin t} {Es : Fin t → Finset ι} {ℓ s d : ℕ}
    {Q Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hQW : Q ≤ W)
    (hQQ' : Module.finrank (ZMod 2) Q = Module.finrank (ZMod 2) Q' + 1)
    (P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))
      × Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    (P ∈ flagPairFinset c Es ℓ s d Q W ∧ P.2 ⊓ Q = Q') ↔
      (P.2 ∈ shadowFinset c Es ℓ s d 1 Q Q' W ∧ P.1 = P.2 ⊔ Q) := by
  constructor
  · rintro ⟨hP, hinf⟩
    rw [mem_flagPairFinset] at hP
    obtain ⟨hup, hle, hrank⟩ := hP
    rw [mem_upperShadowFinset] at hup
    obtain ⟨hQL, hLW, hrank', hMGr⟩ := hup
    have hsup : P.2 ⊔ Q = P.1 :=
      sup_eq_of_inf_eq_of_finrank hQQ' (by omega) hle hQL hinf
    refine ⟨mem_shadowFinset.2 ⟨?_, ?_, hrank, hinf, ?_⟩, hsup.symm⟩
    · exact hle.trans (MGr.le_packetSpace hMGr)
    · exact hle.trans hLW
    · rw [hsup]; exact hMGr
  · rintro ⟨hsh, hP1⟩
    rw [mem_shadowFinset] at hsh
    obtain ⟨hpack, hLW, hrank, hinf, hMGr⟩ := hsh
    refine ⟨mem_flagPairFinset.2 ⟨mem_upperShadowFinset.2 ⟨?_, ?_, ?_, ?_⟩, ?_, hrank⟩, hinf⟩
    · rw [hP1]; exact le_sup_right
    · rw [hP1]; exact sup_le hLW hQW
    · rw [hP1, finrank_sup_of_inf_eq hQQ' hinf, hrank]
    · rw [hP1]; exact hMGr
    · rw [hP1]; exact le_sup_left

/-- The flag pairs whose lower space meets `Q` in `Q*` are exactly the image of the shadow under
`L ↦ (L + Q, L)`. -/
theorem flagPairFinset_filter_eq_image {c : Fin t} {Es : Fin t → Finset ι} {ℓ s d : ℕ}
    {Q Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hQW : Q ≤ W)
    (hQQ' : Module.finrank (ZMod 2) Q = Module.finrank (ZMod 2) Q' + 1) :
    (flagPairFinset c Es ℓ s d Q W).filter (fun P => P.2 ⊓ Q = Q')
      = (shadowFinset c Es ℓ s d 1 Q Q' W).image (fun L => (L ⊔ Q, L)) := by
  classical
  ext P
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨hsh, hP1⟩ := (mem_flagPair_and_inf_iff hQW hQQ' P).1 ⟨h.1, h.2⟩
    exact ⟨P.2, hsh, by rw [← hP1]⟩
  · rintro ⟨L, hL, rfl⟩
    exact (mem_flagPair_and_inf_iff hQW hQQ' _).2 ⟨hL, rfl⟩

/-- **The exact identity (Section 7; the case `b = 1` of the repair of Claim 6.56).**

Conditioning the *actual* flag law — a uniform eligible upper mixed-type space `L'` of dimension
`d+1` with `Q ⊆ L' ⊆ W`, together with a uniform hyperplane `L ⊆ L'` — on the event
`L ∩ Q = Q*`, where `Q*` is a hyperplane of `Q`, gives exactly the uniform law on the
shadow `Sh_c(d; Q, Q*)` with `L ⊆ W`.  The only hypotheses are `Q ⊆ W` and `codim_Q Q* = 1`.

Claim 6.56's replacement law discards the mixed-type information carried by `L + Q` and is far
from the actual one (`Hardness/FourToOne/ERRATA.md` E90); the shadow keeps it, and then the two
laws are equal.

The proof: by `sup_eq_of_inf_eq_of_finrank` the upper space is `L' = L + Q`, so `L ↦ (L + Q, L)`
is a bijection from the shadow onto the support of the conditioned pair law, and a uniform law
transports along a bijection. -/
theorem condProb_flagPair_eq_finsetProb_shadow {c : Fin t} {Es : Fin t → Finset ι} {ℓ s d : ℕ}
    {Q Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hQW : Q ≤ W)
    (hQQ' : Module.finrank (ZMod 2) Q = Module.finrank (ZMod 2) Q' + 1)
    (Ev : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
    condProb (flagPairFinset c Es ℓ s d Q W) (fun P => P.2 ⊓ Q = Q') (fun P => Ev P.2)
      = finsetProb (shadowFinset c Es ℓ s d 1 Q Q' W) Ev := by
  classical
  have hinj : Function.Injective
      (fun L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) => (L ⊔ Q, L)) :=
    fun _ _ h => congrArg Prod.snd h
  have hunfold : condProb (flagPairFinset c Es ℓ s d Q W) (fun P => P.2 ⊓ Q = Q')
        (fun P => Ev P.2)
      = finsetProb ((flagPairFinset c Es ℓ s d Q W).filter (fun P => P.2 ⊓ Q = Q'))
        (fun P => Ev P.2) := rfl
  rw [hunfold, flagPairFinset_filter_eq_image hQW hQQ',
    finsetProb_image_of_injective hinj]

/-- The same identity with no zoom-out, i.e. on all of `𝒱(ℰ')`. -/
theorem condProb_flagPair_eq_finsetProb_shadow_top {c : Fin t} {Es : Fin t → Finset ι}
    {ℓ s d : ℕ} {Q Q' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hQQ' : Module.finrank (ZMod 2) Q = Module.finrank (ZMod 2) Q' + 1)
    (Ev : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
    condProb (flagPairFinset c Es ℓ s d Q ⊤) (fun P => P.2 ⊓ Q = Q') (fun P => Ev P.2)
      = finsetProb (shadowFinset c Es ℓ s d 1 Q Q' ⊤) Ev :=
  condProb_flagPair_eq_finsetProb_shadow le_top hQQ' Ev

/-! ### The case `b = 0`: the shadow as the fixed-mass code family

`shadowFinset`'s multiplicity parameter `shadowScale ℓ d b s = 2^{2ℓ-(d+b)}s` is exactly the
fixed-mass multiplicity `s_{d+b} = R/2^{d+b}` of §2 of `Hardness.FourToOne.Inner.SaturatedCodes`
at total mass `R = 2^{2ℓ}s`.  So the shadow's upper condition *is* membership in `C_c(d+b)`, and
the results of §§3-4 of that file apply to it verbatim. -/

/-- `shadowScale ℓ d b s = s_{d+b}` at total mass `R = 2^{2ℓ}s`. -/
theorem shadowScale_eq_satMult (ℓ d b s : ℕ) (h : d + b ≤ 2 * ℓ) :
    shadowScale ℓ d b s = satMult (2 ^ (2 * ℓ) * s) (d + b) := by
  refine (satMult_of_eq ?_).symm
  simp only [shadowScale, ← mul_assoc, ← pow_add]
  congr 2
  omega

/-- At `b = 0` the shadow `Sh_c(d; Q, Q)` is exactly the set of level-`d` codes squeezed between
`Q` and the zoom-out `W`. -/
theorem mem_shadowFinset_b_zero {c : Fin t} {Es : Fin t → Finset ι} {ℓ s d : ℕ}
    (hd2 : d ≤ 2 * ℓ) {Q W L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} :
    L ∈ shadowFinset c Es ℓ s d 0 Q Q W ↔
      (Q ≤ L ∧ L ≤ W ∧ Module.finrank (ZMod 2) L = d ∧
        CodeAt (critOne c) Es (2 ^ (2 * ℓ) * s) d L) := by
  classical
  have hscale : shadowScale ℓ d 0 s = satMult (2 ^ (2 * ℓ) * s) (d + 0) :=
    shadowScale_eq_satMult ℓ d 0 s (by omega)
  rw [mem_shadowFinset]
  constructor
  · rintro ⟨-, hW, hrank, hinf, hMGr⟩
    have hQL : Q ≤ L := inf_eq_right.1 hinf
    refine ⟨hQL, hW, hrank, ?_⟩
    rw [sup_eq_left.2 hQL, hscale] at hMGr
    exact hMGr
  · rintro ⟨hQL, hW, hrank, hcode⟩
    refine ⟨CodeAt.le_packetSpace hcode, hW, hrank, inf_eq_right.2 hQL, ?_⟩
    rw [sup_eq_left.2 hQL, hscale]
    exact hcode

/-- At `b = 0` a flag pair conditioned on `L ∩ Q = Q` is exactly a pair `Q ≤ L ≤ K ≤ W` with `K`
a level-`d+1` code and `dim L = d`. -/
theorem mem_flagPairFinset_filter_b_zero {c : Fin t} {Es : Fin t → Finset ι} {ℓ s d : ℕ}
    (hd2 : d + 1 ≤ 2 * ℓ) {Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    {P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))
      × Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} :
    (P ∈ flagPairFinset c Es ℓ s d Q W ∧ P.2 ⊓ Q = Q) ↔
      (Q ≤ P.2 ∧ P.2 ≤ P.1 ∧ Module.finrank (ZMod 2) P.2 = d ∧ P.1 ≤ W ∧
        Module.finrank (ZMod 2) P.1 = d + 1 ∧
        CodeAt (critOne c) Es (2 ^ (2 * ℓ) * s) (d + 1) P.1) := by
  classical
  have hscale : shadowScale ℓ d 1 s = satMult (2 ^ (2 * ℓ) * s) (d + 1) :=
    shadowScale_eq_satMult ℓ d 1 s hd2
  rw [mem_flagPairFinset, mem_upperShadowFinset]
  constructor
  · rintro ⟨⟨⟨-, hW, hr1, hMGr⟩, hle, hr2⟩, hinf⟩
    rw [hscale] at hMGr
    exact ⟨inf_eq_right.1 hinf, hle, hr2, hW, hr1, hMGr⟩
  · rintro ⟨hQ2, hle, hr2, hW, hr1, hcode⟩
    refine ⟨⟨⟨hQ2.trans hle, hW, hr1, ?_⟩, hle, hr2⟩, inf_eq_right.2 hQ2⟩
    rw [hscale]
    exact hcode

/-! ### (B') Section 5: the augmentation `L ↦ L + Q` has constant fibres

Section 5 identifies the shadow event with
the ordinary saturated-code condition on the **augmented** row tuple.  At the level of sets that
is the statement that `L ↦ L + Q` maps `Sh_c(d; Q, Q*)` inside a zoom-out `Z` onto the level-`d+b`
code extensions of `Q` inside `Z`, with every fibre of the same size `2^{b(d-q*)}`.

For `b = 0` the map is the identity.  For `b = 1` the fibre over `K` is the set of hyperplanes of
`K` containing `Q*` and **not** containing `Q`, of which there are
`(2^{n}-1) - (2^{n-1}-1) = 2^{n-1}` with `n = d+1-q*`; both counts are `sliceFinset` windows. -/

/-- The fibre of the augmentation `L ↦ L ⊔ Q` of Section 5 over an upper code space `K`. -/
def shadowFibre (Q Q' K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (d : ℕ) :
    Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) := by
  classical
  exact Finset.univ.filter fun L =>
    L ≤ K ∧ Module.finrank (ZMod 2) L = d ∧ L ⊓ Q = Q' ∧ L ⊔ Q = K

theorem mem_shadowFibre {Q Q' K L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {d : ℕ} :
    L ∈ shadowFibre Q Q' K d ↔
      (L ≤ K ∧ Module.finrank (ZMod 2) L = d ∧ L ⊓ Q = Q' ∧ L ⊔ Q = K) := by
  classical
  simp [shadowFibre]

/-- At `b = 0` (`Q* = Q`) the augmentation is the identity: the fibre over `K` is `{K}`. -/
theorem shadowFibre_b_zero {Q K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {d : ℕ}
    (hKrank : Module.finrank (ZMod 2) K = d) (hQK : Q ≤ K) :
    shadowFibre Q Q K d = {K} := by
  classical
  ext L
  rw [mem_shadowFibre, Finset.mem_singleton]
  constructor
  · rintro ⟨hLK, hLrank, -, -⟩
    exact Submodule.eq_of_le_of_finrank_eq hLK (by omega)
  · rintro rfl
    exact ⟨le_rfl, hKrank, inf_eq_right.2 hQK, sup_eq_left.2 hQK⟩

/-- At `b = 1` the fibre over `K` is the difference of two zoom windows: the `d`-spaces between
`Q*` and `K`, minus those that still contain `Q`. -/
theorem shadowFibre_eq_sdiff {Q Q' K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {d q' : ℕ}
    (hQ'Q : Q' ≤ Q) (hQrank : Module.finrank (ZMod 2) Q = q' + 1)
    (hQ'rank : Module.finrank (ZMod 2) Q' = q')
    (hKrank : Module.finrank (ZMod 2) K = d + 1) (hQK : Q ≤ K) :
    shadowFibre Q Q' K d = sliceFinset Q' K d \ sliceFinset Q K d := by
  classical
  ext L
  rw [mem_shadowFibre, Finset.mem_sdiff, mem_sliceFinset, mem_sliceFinset]
  constructor
  · rintro ⟨hLK, hLrank, hinf, hsup⟩
    refine ⟨⟨hinf ▸ inf_le_left, hLK, hLrank⟩, ?_⟩
    rintro ⟨hQL, -, -⟩
    have hQeq : Q = Q' := by rw [← hinf, inf_eq_right.2 hQL]
    rw [hQeq, hQ'rank] at hQrank
    omega
  · rintro ⟨⟨hQ'L, hLK, hLrank⟩, hnot⟩
    have hQL : ¬ Q ≤ L := fun h => hnot ⟨h, hLK, hLrank⟩
    have h1 : Q' ≤ L ⊓ Q := le_inf hQ'L hQ'Q
    have h2 : (L ⊓ Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) ≤ Q := inf_le_right
    have hr1 : Module.finrank (ZMod 2) Q'
        ≤ Module.finrank (ZMod 2) (L ⊓ Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :=
      Submodule.finrank_mono h1
    have hr2 : Module.finrank (ZMod 2) (L ⊓ Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
        ≤ Module.finrank (ZMod 2) Q := Submodule.finrank_mono h2
    have hinf : L ⊓ Q = Q' := by
      rcases Nat.lt_or_ge
          (Module.finrank (ZMod 2) (L ⊓ Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))))
          (q' + 1) with hlt | hge
      · exact (Submodule.eq_of_le_of_finrank_eq h1 (by omega)).symm
      · exfalso
        have hQeq : L ⊓ Q = Q := Submodule.eq_of_le_of_finrank_eq h2 (by omega)
        exact hQL (hQeq ▸ inf_le_left)
    have hQQ' : Module.finrank (ZMod 2) Q = Module.finrank (ZMod 2) Q' + 1 := by
      rw [hQ'rank]; exact hQrank
    exact ⟨hLK, hLrank, hinf,
      sup_eq_of_inf_eq_of_finrank hQQ' (by omega) hLK hQK hinf⟩

/-- **The `b = 1` fibre count**: `2^{d-q*}` hyperplanes of `K` contain `Q*` and avoid `Q`. -/
theorem card_shadowFibre_b_one {Q Q' K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {d q' : ℕ}
    (hQ'Q : Q' ≤ Q) (hQrank : Module.finrank (ZMod 2) Q = q' + 1)
    (hQ'rank : Module.finrank (ZMod 2) Q' = q')
    (hKrank : Module.finrank (ZMod 2) K = d + 1) (hQK : Q ≤ K) (hq'd : q' ≤ d) :
    (shadowFibre Q Q' K d).card = 2 ^ (d - q') := by
  classical
  have hQ'K : Q' ≤ K := le_trans hQ'Q hQK
  have hsub : sliceFinset Q K d ⊆ sliceFinset Q' K d := by
    intro L hL
    rw [mem_sliceFinset] at hL ⊢
    exact ⟨le_trans hQ'Q hL.1, hL.2⟩
  rw [shadowFibre_eq_sdiff hQ'Q hQrank hQ'rank hKrank hQK, Finset.card_sdiff,
    Finset.inter_eq_left.2 hsub, card_sliceFinset_eq_gauss2 hQ'K (by omega), hQ'rank, hKrank]
  rcases Nat.lt_or_ge q' d with hlt | hge
  · rw [card_sliceFinset_eq_gauss2 hQK (by omega), hQrank, hKrank]
    obtain ⟨k, rfl⟩ : ∃ k, d = q' + 1 + k := ⟨d - q' - 1, by omega⟩
    have e1 : q' + 1 + k + 1 - q' = k + 2 := by omega
    have e2 : q' + 1 + k - q' = k + 1 := by omega
    have e3 : q' + 1 + k + 1 - (q' + 1) = k + 1 := by omega
    have e4 : q' + 1 + k - (q' + 1) = k := by omega
    rw [e1, e2, e3, e4]
    have g1 : Grassmann.NonExpanding.gauss2 (k + 2) (k + 1) + 1 = 2 ^ (k + 2) :=
      Grassmann.NonExpanding.gauss2_pred (k + 1)
    have g2 : Grassmann.NonExpanding.gauss2 (k + 1) k + 1 = 2 ^ (k + 1) :=
      Grassmann.NonExpanding.gauss2_pred k
    have hp : (2 : ℕ) ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    omega
  · have hd : d = q' := by omega
    subst hd
    have hempty : sliceFinset Q K d = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun L hL => ?_
      obtain ⟨hQL, -, hLrank⟩ := mem_sliceFinset.1 hL
      have := Submodule.finrank_mono hQL
      omega
    rw [hempty]
    simp

/-- **Section 5 as a fibration.**  Every event on the shadow is summed over the fibres of
`L ↦ L ⊔ Q` above the level-`(d+b)` code extensions of `Q` inside the zoom-out `Z`. -/
theorem card_shadowFinset_filter_eq_sum {c : Fin t} {Es : Fin t → Finset ι} {ℓ s d b : ℕ}
    {Q Q' Z : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hd2 : d + b ≤ 2 * ℓ) (hQZ : Q ≤ Z) (hZ : Z ≤ packetSpace Es)
    (Ev : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
    ((shadowFinset c Es ℓ s d b Q Q' Z).filter Ev).card
      = ∑ K ∈ (codeExt (critOne c) Es (2 ^ (2 * ℓ) * s) (d + b) Q).filter (fun K => K ≤ Z),
          ((shadowFibre Q Q' K d).filter Ev).card := by
  classical
  have hscale : shadowScale ℓ d b s = satMult (2 ^ (2 * ℓ) * s) (d + b) :=
    shadowScale_eq_satMult ℓ d b s hd2
  have hmaps : ∀ L ∈ (shadowFinset c Es ℓ s d b Q Q' Z).filter Ev,
      L ⊔ Q ∈ (codeExt (critOne c) Es (2 ^ (2 * ℓ) * s) (d + b) Q).filter (fun K => K ≤ Z) := by
    intro L hL
    rw [Finset.mem_filter] at hL
    obtain ⟨hLsh, -⟩ := hL
    obtain ⟨-, hLZ, -, -, hMGr⟩ := mem_shadowFinset.1 hLsh
    rw [hscale] at hMGr
    exact Finset.mem_filter.2 ⟨mem_codeExt.2 ⟨hMGr, le_sup_right⟩, sup_le hLZ hQZ⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun K hK => ?_
  congr 1
  rw [Finset.mem_filter] at hK
  obtain ⟨hKcode, hKZ⟩ := hK
  obtain ⟨hKc, hQK⟩ := mem_codeExt.1 hKcode
  ext L
  simp only [Finset.mem_filter, mem_shadowFibre, mem_shadowFinset]
  constructor
  · rintro ⟨⟨⟨-, -, hLrank, hinf, -⟩, hEv⟩, hsup⟩
    exact ⟨⟨hsup ▸ le_sup_left, hLrank, hinf, hsup⟩, hEv⟩
  · rintro ⟨⟨hLK, hLrank, hinf, hsup⟩, hEv⟩
    refine ⟨⟨⟨le_trans hLK (le_trans hKZ hZ), le_trans hLK hKZ, hLrank, hinf, ?_⟩, hEv⟩, hsup⟩
    rw [hsup, hscale]
    exact hKc

/-- **The constant-fibre count of Section 5.**  The shadow inside `Z` is `2^{b(d-q*)}` copies of
the level-`(d+b)` code extensions of `Q` inside `Z`.  The multiplicity does not depend on `Z`, so
it cancels out of every ratio of shadow counts. -/
theorem card_shadowFinset_eq {c : Fin t} {Es : Fin t → Finset ι} {ℓ s d b q' : ℕ}
    {Q Q' Z : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hb : b ≤ 1) (hd2 : d + b ≤ 2 * ℓ) (hdb : 0 < d + b) (hq'd : q' ≤ d)
    (hs : 0 < satMult (2 ^ (2 * ℓ) * s) (d + b))
    (hQ'Q : Q' ≤ Q) (hQrank : Module.finrank (ZMod 2) Q = q' + b)
    (hQ'rank : Module.finrank (ZMod 2) Q' = q')
    (hQZ : Q ≤ Z) (hZ : Z ≤ packetSpace Es) :
    (shadowFinset c Es ℓ s d b Q Q' Z).card
      = 2 ^ (b * (d - q'))
        * ((codeExt (critOne c) Es (2 ^ (2 * ℓ) * s) (d + b) Q).filter (fun K => K ≤ Z)).card := by
  classical
  have hJne : (critOne c).Nonempty := ⟨c, Finset.mem_singleton_self c⟩
  have hsum := card_shadowFinset_filter_eq_sum (c := c) (Es := Es) (ℓ := ℓ) (s := s) (d := d)
    (b := b) (Q := Q) (Q' := Q') (Z := Z) hd2 hQZ hZ (fun _ => True)
  simp at hsum
  rw [hsum]
  have hfib : ∀ K ∈ (codeExt (critOne c) Es (2 ^ (2 * ℓ) * s) (d + b) Q).filter
      (fun K => K ≤ Z), (shadowFibre Q Q' K d).card = 2 ^ (b * (d - q')) := by
    intro K hK
    rw [Finset.mem_filter] at hK
    obtain ⟨hKc, hQK⟩ := mem_codeExt.1 hK.1
    have hKrank : Module.finrank (ZMod 2) K = d + b := CodeAt.finrank_eq hJne hs hdb hKc
    interval_cases b
    · have hQQ' : Q' = Q := Submodule.eq_of_le_of_finrank_eq hQ'Q (by omega)
      rw [hQQ']
      simp only [Nat.zero_mul, pow_zero]
      rw [shadowFibre_b_zero (by omega) hQK, Finset.card_singleton]
    · rw [card_shadowFibre_b_one hQ'Q (by omega) hQ'rank (by omega) hQK hq'd, one_mul]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- `ε_{p,d,w}` of Equation (4.1) is nonnegative. -/
theorem epsExt_nonneg {T : ℕ} (J : Finset (Fin T)) (Es : Fin T → Finset ι) (R p d w : ℕ) :
    0 ≤ epsExt J Es R p d w := by
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d) := by positivity
  have h1 : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d)) ^ (d - p) :=
    one_le_pow₀ (by linarith)
  have h2 : 0 ≤ ((2 : ℝ) ^ w) ^ (d - p) * deltaSat J Es (satMass R d) :=
    mul_nonneg (by positivity) (deltaSat_nonneg _ _ _)
  simp only [epsExt]
  linarith

/-- `ε_{p,d,w}` is monotone in the level gap `d - p`: raising the lower level can only shrink it.
Section 7 needs it because `ShadowSamplerParams.eps_small` is stated at the *pinned* lower level
`q* + b`, while Theorem 4.1 is applied at the lower shadow's level `ℓ + b`. -/
theorem epsExt_mono_lower {T : ℕ} (J : Finset (Fin T)) (Es : Fin T → Finset ι)
    (R p p' d w : ℕ) (h : p' ≤ p) :
    epsExt J Es R p d w ≤ epsExt J Es R p' d w := by
  simp only [epsExt]
  have hx : (0 : ℝ) ≤ (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d) := by positivity
  have h1 : (1 + (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d)) ^ (d - p)
      ≤ (1 + (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d)) ^ (d - p') :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : ((2 : ℝ) ^ w) ^ (d - p) ≤ ((2 : ℝ) ^ w) ^ (d - p') :=
    pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
  have h3 : 0 ≤ deltaSat J Es (satMass R d) := deltaSat_nonneg _ _ _
  nlinarith [h1, h2, h3]

/-- **The case `b = 0`** (Section 7): when `Q* = Q`, the shadow is the ordinary mixed-type level
containing `Q`, and conditioning the flag law on `L ∩ Q = Q` is *not* an exact identity — it
reweights each lower space `L` by the number

`N_W(L) = #{K ∈ C_c(d+1) : L ⊆ K ⊆ W}`

of eligible upper extensions.  Under the hypotheses of Theorem 4.1 (`prob_code_le_bounds`) for the
level pair `(d, d+1)` and a zoom-out `W ⊆ 𝒱(ℰ')` of codimension `w`, with relative error
`ε = ε_{d,d+1,w} < 1`, this density lies in `[(1-ε)/(1+ε), (1+ε)/(1-ε)]` (Equation (7.3)).  Two
consequences are stated, for every event `Ev` on the lower space: the conditioned flag law and the
uniform shadow law differ by at most `2ε` (weaker than the total-variation bound `ε/(1-ε)` the
envelope gives), and `(1 - ε)·P_flag[Ev | L ∩ Q = Q] ≤ (1 + ε)·P_shadow[Ev]`.

This is an extension count for a fixed prefix: the retained prefix is all of `Q`, and one counts
mixed-type extensions of a space that already contains `Q`.  It is not Claim 6.56's replacement
operation (`Hardness/FourToOne/ERRATA.md` E90), which forgets a direction of the prefix; the
forgetting, not the counting, destroys the column-space invariant.  For `b = 1` this lemma is not
needed (`condProb_flagPair_eq_finsetProb_shadow`).

A bound such as `4·2^{-(d+1)}` with no hypotheses beyond `Q ≤ W` is false: the comparison is
governed by Theorem 4.1's relative error `ε`, which is much larger than `4·2^{-(d+1)}` at the
parameters of §12, where `ε < 1/10` while `d = ℓ`. -/
theorem shadowUpperMultiplicity_b_zero {c : Fin t} {Es : Fin t → Finset ι} {ℓ s d w : ℕ}
    {Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hd2 : d + 1 ≤ 2 * ℓ) (hs : 0 < s) (hJuniv : critOne c ≠ Finset.univ)
    (hEs : ∀ j, (Es j).Nonempty)
    (hsw : w ≤ satMult (2 ^ (2 * ℓ) * s) (d + 1))
    (hn : ∀ c' ∈ critOne c, satMass (2 ^ (2 * ℓ) * s) (d + 1) ≤ (Es c').card)
    (heps : epsExt (critOne c) Es (2 ^ (2 * ℓ) * s) d (d + 1) w < 1)
    (hW : W ≤ packetSpace Es)
    (hcodim : Module.finrank (ZMod 2) W + w = Module.finrank (ZMod 2) (packetSpace Es))
    (Ev : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
    |condProb (flagPairFinset c Es ℓ s d Q W) (fun P => P.2 ⊓ Q = Q) (fun P => Ev P.2)
        - finsetProb (shadowFinset c Es ℓ s d 0 Q Q W) Ev|
      ≤ 2 * epsExt (critOne c) Es (2 ^ (2 * ℓ) * s) d (d + 1) w ∧
      (1 - epsExt (critOne c) Es (2 ^ (2 * ℓ) * s) d (d + 1) w) *
        condProb (flagPairFinset c Es ℓ s d Q W) (fun P => P.2 ⊓ Q = Q) (fun P => Ev P.2) ≤
      (1 + epsExt (critOne c) Es (2 ^ (2 * ℓ) * s) d (d + 1) w) *
        finsetProb (shadowFinset c Es ℓ s d 0 Q Q W) Ev := by
  classical
  set R := 2 ^ (2 * ℓ) * s with hRdef
  set J := critOne c with hJdef
  set ε := epsExt J Es R d (d + 1) w with hεdef
  have hεnn : 0 ≤ ε := epsExt_nonneg _ _ _ _ _ _
  have hJne : J.Nonempty := ⟨c, Finset.mem_singleton_self c⟩
  have hdvd : 2 ^ (d + 1) ∣ R := dvd_mul_of_dvd_left (pow_dvd_pow 2 hd2) s
  have hsd : 0 < satMult R (d + 1) := by
    rw [hRdef, ← shadowScale_eq_satMult ℓ d 1 s hd2]
    simp only [shadowScale]
    exact Nat.mul_pos (pow_pos (by norm_num) _) hs
  set Sh := shadowFinset c Es ℓ s d 0 Q Q W with hShdef
  set Tf := (flagPairFinset c Es ℓ s d Q W).filter (fun P => P.2 ⊓ Q = Q) with hTdef
  set nf : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → ℕ :=
    fun L => ((codeExt J Es R (d + 1) L).filter (fun K => K ≤ W)).card with hnfdef
  have hnfL : ∀ L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)),
      nf L = ((codeExt J Es R (d + 1) L).filter (fun K => K ≤ W)).card := fun L => by
    rw [hnfdef]
  have hShmem : ∀ L, L ∈ Sh ↔ (Q ≤ L ∧ L ≤ W ∧ Module.finrank (ZMod 2) L = d ∧
      CodeAt J Es R d L) := fun L => mem_shadowFinset_b_zero (by omega)
  have hTmem : ∀ P, P ∈ Tf ↔ (Q ≤ P.2 ∧ P.2 ≤ P.1 ∧ Module.finrank (ZMod 2) P.2 = d ∧
      P.1 ≤ W ∧ Module.finrank (ZMod 2) P.1 = d + 1 ∧ CodeAt J Es R (d + 1) P.1) := by
    intro P
    rw [hTdef, Finset.mem_filter]
    exact mem_flagPairFinset_filter_b_zero hd2
  -- every flag pair's lower space is a point of the shadow (§2 restriction)
  have hmapT : ∀ P ∈ Tf, P.2 ∈ Sh := by
    intro P hP
    obtain ⟨hQ2, hle, hr2, hW1, -, hc1⟩ := (hTmem P).1 hP
    exact (hShmem P.2).2 ⟨hQ2, hle.trans hW1, hr2,
      code_restrict (Nat.le_succ d) hdvd hJne (Nat.succ_pos d) hsd hc1 hle hr2⟩
  have hcond : condProb (flagPairFinset c Es ℓ s d Q W) (fun P => P.2 ⊓ Q = Q)
      (fun P => Ev P.2) = finsetProb Tf (fun P => Ev P.2) := by
    rw [condProb_eq_finsetProb, ← hTdef]
  rcases Sh.eq_empty_or_nonempty with hSh0 | ⟨L₀, hL₀⟩
  · -- degenerate: no eligible lower space, so both laws are the zero convention
    have hT0 : Tf = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun P hP => ?_
      have hmem := hmapT P hP
      rw [hSh0] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    rw [hcond, hT0, hSh0, finsetProb_empty, finsetProb_empty, sub_zero, abs_zero]
    simp only [mul_zero]
    exact ⟨by linarith, le_rfl⟩
  · have hP₀ : CodeAt J Es R d L₀ := ((hShmem L₀).1 hL₀).2.2.2
    set N := (codeExt J Es R (d + 1) L₀).card with hNdef
    have hNpos : 0 < N := Finset.card_pos.2 (codeExt_nonempty hJne (Nat.le_succ d) hdvd hn hP₀)
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hfilter_eq : ∀ L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)),
        (codeFinset J Es R (d + 1)).filter (fun K => L ≤ K) = codeExt J Es R (d + 1) L := by
      intro L
      ext K
      simp only [Finset.mem_filter, mem_codeFinset, mem_codeExt]
    -- Theorem 4.1: the fibre count has a multiplicative envelope
    have henv : ∀ L ∈ Sh, (1 - ε) * (1 / 2 : ℝ) ^ w * (N : ℝ) ≤ (nf L : ℝ)
        ∧ (nf L : ℝ) ≤ (1 + ε) * (1 / 2 : ℝ) ^ w * (N : ℝ) := by
      intro L hL
      obtain ⟨-, hLW, -, hcode⟩ := (hShmem L).1 hL
      have hb := prob_code_le_bounds hJne hJuniv hEs (Nat.lt_succ_self d) hdvd hsd hsw hn heps
        hcode hW hLW hcodim
      rw [← hεdef, show d + 1 - d = 1 from by omega, mul_one] at hb
      have hcard : (codeExt J Es R (d + 1) L).card = N :=
        card_codeExt_eq hJne (Nat.le_succ d) hsd hdvd hcode hP₀
      have hcpL : condProb (codeFinset J Es R (d + 1)) (fun K => L ≤ K) (fun K => K ≤ W)
          = (nf L : ℝ) / (N : ℝ) := by
        rw [hnfL L, condProb_eq_finsetProb, finsetProb_eq_card_div, hfilter_eq, hcard]
      rw [hcpL] at hb
      refine ⟨?_, ?_⟩
      · have h := hb.1
        rwa [le_div_iff₀ hNR] at h
      · have h := hb.2
        rwa [div_le_iff₀ hNR] at h
    have hnpos : ∀ L ∈ Sh, 0 < nf L := by
      intro L hL
      have hlow : (0 : ℝ) < (1 - ε) * (1 / 2 : ℝ) ^ w * (N : ℝ) :=
        mul_pos (mul_pos (by linarith) (by positivity)) hNR
      have : (0 : ℝ) < (nf L : ℝ) := lt_of_lt_of_le hlow (henv L hL).1
      exact_mod_cast this
    -- the fibres of `(K, L) ↦ L` over the shadow
    have hfib : ∀ L ∈ Sh, (Tf.filter fun P => P.2 = L).card = nf L := by
      intro L hL
      obtain ⟨hQL, -, hrank, -⟩ := (hShmem L).1 hL
      have himg : (Tf.filter fun P => P.2 = L)
          = ((codeExt J Es R (d + 1) L).filter (fun K => K ≤ W)).image (fun K => (K, L)) := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hPT, hP2⟩
          obtain ⟨-, hle, -, hW1, -, hc1⟩ := (hTmem P).1 hPT
          exact ⟨P.1, ⟨mem_codeExt.2 ⟨hc1, hP2 ▸ hle⟩, hW1⟩, by rw [← hP2]⟩
        · rintro ⟨K, ⟨hK, hKW⟩, rfl⟩
          obtain ⟨hKc, hLK⟩ := mem_codeExt.1 hK
          exact ⟨(hTmem _).2 ⟨hQL, hLK, hrank, hKW,
            CodeAt.finrank_eq hJne hsd (Nat.succ_pos d) hKc, hKc⟩, rfl⟩
      rw [himg, Finset.card_image_of_injective _ (fun K K' h => congrArg Prod.fst h)]
    -- the multiplicative comparison of Equation (7.3)
    set cc : ℝ := (1 - ε) / (1 + ε) with hccdef
    have hε1 : (0 : ℝ) < 1 + ε := by linarith
    have hne : (1 + ε) ≠ 0 := ne_of_gt hε1
    have hc1 : cc ≤ 1 := by
      rw [hccdef, div_le_one hε1]
      linarith
    have hcc0 : (0 : ℝ) ≤ cc := by
      rw [hccdef]
      apply div_nonneg <;> linarith
    have hcmp : ∀ L ∈ Sh, cc * (∑ z ∈ Sh, (nf z : ℝ)) ≤ (nf L : ℝ) * (Sh.card : ℝ) := by
      intro L hL
      have hsum : (∑ z ∈ Sh, (nf z : ℝ))
          ≤ (Sh.card : ℝ) * ((1 + ε) * (1 / 2 : ℝ) ^ w * (N : ℝ)) := by
        calc (∑ z ∈ Sh, (nf z : ℝ))
            ≤ ∑ _z ∈ Sh, ((1 + ε) * (1 / 2 : ℝ) ^ w * (N : ℝ)) :=
              Finset.sum_le_sum fun z hz => (henv z hz).2
          _ = (Sh.card : ℝ) * ((1 + ε) * (1 / 2 : ℝ) ^ w * (N : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      calc cc * (∑ z ∈ Sh, (nf z : ℝ))
          ≤ cc * ((Sh.card : ℝ) * ((1 + ε) * (1 / 2 : ℝ) ^ w * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum hcc0
        _ = (Sh.card : ℝ) * ((1 - ε) * (1 / 2 : ℝ) ^ w * (N : ℝ)) := by
            rw [hccdef]
            field_simp
        _ ≤ (Sh.card : ℝ) * (nf L : ℝ) :=
            mul_le_mul_of_nonneg_left (henv L hL).1 (Nat.cast_nonneg _)
        _ = (nf L : ℝ) * (Sh.card : ℝ) := by ring
    have hmain :=
      abs_finsetProb_fiber_sub_le Tf Sh Prod.snd nf cc hc1 hmapT hfib hnpos hcmp Ev
    rw [hcond]
    constructor
    · refine le_trans hmain ?_
      have hrewrite : 1 - cc = 2 * ε / (1 + ε) := by
        rw [hccdef]
        field_simp
        ring
      rw [hrewrite, div_le_iff₀ hε1]
      nlinarith
    · have hTcard : (Tf.card : ℝ) = ∑ L ∈ Sh, (nf L : ℝ) := by
        have hh := Finset.card_eq_sum_card_fiberwise (s := Tf) (t := Sh) (f := Prod.snd) hmapT
        rw [hh, Nat.cast_sum]
        exact Finset.sum_congr rfl fun L hL => congrArg Nat.cast (hfib L hL)
      have hTEcard : ((Tf.filter (fun P => Ev P.2)).card : ℝ) =
          ∑ L ∈ Sh.filter Ev, (nf L : ℝ) := by
        have hh := Finset.card_eq_sum_card_fiberwise (s := Tf.filter (fun P => Ev P.2))
          (t := Sh.filter Ev) (f := Prod.snd) (fun P hP =>
            Finset.mem_filter.mpr ⟨hmapT P (Finset.mem_filter.mp hP).1,
              (Finset.mem_filter.mp hP).2⟩)
        rw [hh, Nat.cast_sum]
        refine Finset.sum_congr rfl fun L hL => ?_
        have hEL := (Finset.mem_filter.mp hL).2
        have hset : ((Tf.filter (fun P => Ev P.2)).filter (fun P => P.2 = L)) =
            Tf.filter (fun P => P.2 = L) := by
          ext P
          simp only [Finset.mem_filter]
          constructor
          · exact fun h => ⟨h.1.1,h.2⟩
          · rintro ⟨hP,hPL⟩
            exact ⟨⟨hP,hPL ▸ hEL⟩,hPL⟩
        rw [hset, hfib L (Finset.mem_filter.mp hL).1]
      have hlow : (Sh.card : ℝ) * ((1 - ε) * (1/2 : ℝ)^w * (N : ℝ)) ≤
          (Tf.card : ℝ) := by
        rw [hTcard]
        calc
          _ = ∑ _L ∈ Sh, ((1 - ε) * (1/2 : ℝ)^w * (N : ℝ)) := by simp
          _ ≤ _ := Finset.sum_le_sum fun L hL => (henv L hL).1
      have hhigh : ((Tf.filter (fun P => Ev P.2)).card : ℝ) ≤
          ((Sh.filter Ev).card : ℝ) * ((1 + ε) * (1/2 : ℝ)^w * (N : ℝ)) := by
        rw [hTEcard]
        calc
          _ ≤ ∑ _L ∈ Sh.filter Ev, ((1 + ε) * (1/2 : ℝ)^w * (N : ℝ)) :=
            Finset.sum_le_sum fun L hL => (henv L (Finset.mem_filter.mp hL).1).2
          _ = _ := by simp
      have hShpos : (0 : ℝ) < (Sh.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨L₀,hL₀⟩
      have hTfpos : (0 : ℝ) < (Tf.card : ℝ) := by
        have hh : 0 < (Tf.filter (fun P => P.2 = L₀)).card := by
          rw [hfib L₀ hL₀]
          exact hnpos L₀ hL₀
        exact_mod_cast lt_of_lt_of_le hh (Finset.card_filter_le _ _)
      rw [finsetProb_apply, finsetProb_apply, ← mul_div_assoc, ← mul_div_assoc,
        div_le_div_iff₀ hTfpos hShpos]
      calc
        _ ≤ (1 - ε) * (((Sh.filter Ev).card : ℝ) *
            ((1 + ε) * (1/2 : ℝ)^w * (N : ℝ))) * (Sh.card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhigh (by linarith))
            (Nat.cast_nonneg _)
        _ = ((1 + ε) * ((Sh.filter Ev).card : ℝ)) *
            ((Sh.card : ℝ) * ((1 - ε) * (1/2 : ℝ)^w * (N : ℝ))) := by ring
        _ ≤ ((1 + ε) * ((Sh.filter Ev).card : ℝ)) * (Tf.card : ℝ) :=
          mul_le_mul_of_nonneg_left hlow (mul_nonneg (by linarith) (Nat.cast_nonneg _))

/-! ## (C) The corrected goodness predicate (Equation (7.2)) -/

/-- `F[L] = f|_L`: the partial table `F` is defined at `L`, `L` lies in the zoom-out `W` carrying
`f`, and the two agree. -/
def TableAgrees {X : Type*} [AddCommGroup X] [Module (ZMod 2) X]
    {W : Submodule (ZMod 2) X}
    (F : (L : Submodule (ZMod 2) X) → Option (L →ₗ[ZMod 2] ZMod 2))
    (f : W →ₗ[ZMod 2] ZMod 2) (L : Submodule (ZMod 2) X) : Prop :=
  ∃ h : L ≤ W, F L = some (restrictFunctional h f)

/-- **Equation (7.2)**: the corrected ("shadow-good") tuple predicate.  The
lower-space measure in the manuscript's definition of a good tuple is replaced by the *shadow*
measure: there are `b ≤ 1` and `Q* ⊆ Q` with `dim Q = dim Q* + b` such that

`P_{L ∈ Sh_c(ℓ; Q, Q*), L ⊆ W}[ F[L] = f|_L ] ≥ η`,

intended at `η = exp(-q₀^6)`.

This changes only the analysis.  `Q`, the critical index and the advice sequence are internal
to the soundness proof; no prover is sent `Q`, the critical index or any extra advice, and the
verifier, the question distribution and both alphabets are exactly as in Definition 6.29 (resp.
its alphabet repair `gameSq`).  What changes is the intermediate decoding predicate used in the
soundness argument. -/
def shadowGood (c : Fin t) (Es : Fin t → Finset ι) (ℓ s : ℕ)
    (Q W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (F : PacketTable t ι)
    (f : W →ₗ[ZMod 2] ZMod 2) (η : ℝ) : Prop :=
  ∃ (Q' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (b : ℕ), b ≤ 1 ∧ Q' ≤ Q ∧
    Module.finrank (ZMod 2) Q = Module.finrank (ZMod 2) Q' + b ∧
    η ≤ finsetProb (shadowFinset c Es ℓ s ℓ b Q Q' W) (TableAgrees F f)

/-- Goodness stated at a fixed `(Q*, b)` implies `shadowGood`, which only asks for *some*
`(Q*, b)`.  The converse fails, which is why `shadowSampler_S2` assumes the pinned form: the `Q*`
of `shadowGood`'s existential need not be the `Q'` to which the sampler pins its prefix, so the
weak form says nothing about the sampler. -/
theorem shadowGood_of_pinned {c : Fin t} {Es : Fin t → Finset ι} {ℓ s b : ℕ}
    {Q Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {F : PacketTable t ι}
    {f : W →ₗ[ZMod 2] ZMod 2} {η : ℝ} (hb : b ≤ 1) (hQ'Q : Q' ≤ Q)
    (hfin : Module.finrank (ZMod 2) Q = Module.finrank (ZMod 2) Q' + b)
    (hη : η ≤ finsetProb (shadowFinset c Es ℓ s ℓ b Q Q' W) (TableAgrees F f)) :
    shadowGood c Es ℓ s Q W F f η :=
  ⟨Q', b, hb, hQ'Q, hfin, hη⟩

/-! ## (E) The pair sampler (Section 9, Equation (9.2)) -/

/-- `h₀ = ⌊ℓ/10⌋`, the intersection dimension of the sampled pair. -/
def shadowH0 (ℓ : ℕ) : ℕ := ℓ / 10

/-- `D = 2ℓ - h₀`, the dimension of the sampled upper span `H = L₁ + L₂`. -/
def shadowD (ℓ : ℕ) : ℕ := 2 * ℓ - shadowH0 ℓ

/-- The row sampler of Section 9: tuples of `D` rows, all in `W`, whose first `q*` rows are the
fixed vectors `pre 0, …, pre (q*-1)` (in use, a basis of `Q*`).  Under the uniform law the
remaining `a = D - q*` rows are uniform and independent in `W` — the common span produced by the
sunflower extraction, not in any `V_i`. -/
def rowSampleFinset (D q' : ℕ) (pre : ℕ → F2Vec (Fin t × ι × ι))
    (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    Finset (Fin D → F2Vec (Fin t × ι × ι)) := by
  classical
  exact Finset.univ.filter fun r =>
    (∀ i, r i ∈ W) ∧ ∀ i : Fin D, (i : ℕ) < q' → r i = pre (i : ℕ)

/-- The span of a set of rows. -/
def rowSpan {D : ℕ} (r : Fin D → F2Vec (Fin t × ι × ι)) (T : Finset (Fin D)) :
    Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) :=
  Submodule.span (ZMod 2) (r '' (T : Set (Fin D)))

/-- Rows `1, …, ℓ`. -/
def lowerRows (ℓ D : ℕ) : Finset (Fin D) := by
  classical
  exact Finset.univ.filter fun i => (i : ℕ) < ℓ

/-- Rows `1, …, h₀` together with rows `ℓ+1, …, D`.  The manuscript writes `q₀` where this
`h₀ = ⌊ℓ/10⌋` belongs, which is an error.  With `h₀` the two spans have the intended
intersection dimension `h₀` (conditional on full row rank), as required by the condition
`σ ≥ 2^{-h₀/8}` of the small-intersection agreement decoder of Corollary E.3. -/
def upperRows (h₀ ℓ D : ℕ) : Finset (Fin D) := by
  classical
  exact Finset.univ.filter fun i => (i : ℕ) < h₀ ∨ ℓ ≤ (i : ℕ)

/-- `L₁ = span(rows 1, …, ℓ)` of Equation (9.2). -/
def pairFst (ℓ : ℕ) {D : ℕ} (r : Fin D → F2Vec (Fin t × ι × ι)) :
    Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) :=
  rowSpan r (lowerRows ℓ D)

/-- `L₂ = span(rows 1, …, h₀, ℓ+1, …, D)` of Equation (9.2). -/
def pairSnd (h₀ ℓ : ℕ) {D : ℕ} (r : Fin D → F2Vec (Fin t × ι × ι)) :
    Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) :=
  rowSpan r (upperRows h₀ ℓ D)

/-- The two endpoints of the sampled pair. -/
def pairEndpoint (h₀ ℓ : ℕ) {D : ℕ} (r : Fin D → F2Vec (Fin t × ι × ι)) (j : Fin 2) :
    Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) :=
  if j = 0 then pairFst ℓ r else pairSnd h₀ ℓ r

/-- `H = L₁ + L₂`, the sampled upper span of Section 9. -/
def pairSpan (h₀ ℓ : ℕ) {D : ℕ} (r : Fin D → F2Vec (Fin t × ι × ι)) :
    Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) :=
  pairFst ℓ r ⊔ pairSnd h₀ ℓ r

omit [Fintype ι] [DecidableEq ι] in
/-- The sampled upper span `H = L₁ + L₂` is the span of *all* `D` rows: `lowerRows` and
`upperRows` cover `Fin D` (`i < ℓ` or `ℓ ≤ i`). -/
theorem pairSpan_eq_span_range (h₀ ℓ : ℕ) {D : ℕ} (r : Fin D → F2Vec (Fin t × ι × ι)) :
    pairSpan h₀ ℓ r = Submodule.span (ZMod 2) (Set.range r) := by
  classical
  have hcover : lowerRows ℓ D ∪ upperRows h₀ ℓ D = Finset.univ := by
    ext i
    simp only [Finset.mem_union, lowerRows, upperRows, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    omega
  rw [pairSpan, pairFst, pairSnd, rowSpan, rowSpan, ← Submodule.span_union, ← Set.image_union,
    ← Finset.coe_union, hcover]
  simp

/-! ### Row spans of index blocks

The elementary facts about `rowSpan` used in the counts of Section 8: spans of index blocks add,
an independent family spans each block in exactly the block's cardinality, and a block whose span
sits inside a subspace of the same dimension spans it. -/

omit [Fintype ι] [DecidableEq ι] in
theorem rowSpan_union {D : ℕ} (r : Fin D → F2Vec (Fin t × ι × ι)) (S S' : Finset (Fin D)) :
    rowSpan r (S ∪ S') = rowSpan r S ⊔ rowSpan r S' := by
  classical
  rw [rowSpan, rowSpan, rowSpan, ← Submodule.span_union, ← Set.image_union, Finset.coe_union]

omit [Fintype ι] [DecidableEq ι] in
theorem rowSpan_univ {D : ℕ} (r : Fin D → F2Vec (Fin t × ι × ι)) :
    rowSpan r Finset.univ = Submodule.span (ZMod 2) (Set.range r) := by
  rw [rowSpan, Finset.coe_univ, Set.image_univ]

omit [Fintype ι] [DecidableEq ι] in
theorem rowSpan_le {D : ℕ} (r : Fin D → F2Vec (Fin t × ι × ι)) (S : Finset (Fin D))
    {M : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (h : ∀ j ∈ S, r j ∈ M) :
    rowSpan r S ≤ M := by
  rw [rowSpan, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  exact h j (Finset.mem_coe.1 hj)

theorem finrank_rowSpan {D : ℕ} {r : Fin D → F2Vec (Fin t × ι × ι)}
    (hLI : LinearIndependent (ZMod 2) r) (S : Finset (Fin D)) :
    Module.finrank (ZMod 2) (rowSpan r S) = S.card := by
  classical
  have hrange : Set.range (fun j : {x // x ∈ S} => r (j : Fin D)) = r '' (S : Set (Fin D)) := by
    rw [show (fun j : {x // x ∈ S} => r (j : Fin D)) = r ∘ (Subtype.val) from rfl,
      Set.range_comp, Subtype.range_coe_subtype]
    rfl
  have hLI' : LinearIndependent (ZMod 2) (fun j : {x // x ∈ S} => r (j : Fin D)) :=
    hLI.comp _ Subtype.val_injective
  rw [rowSpan, ← hrange, finrank_span_eq_card hLI', Fintype.card_coe]

theorem rowSpan_eq_of_le_of_finrank {D : ℕ} {r : Fin D → F2Vec (Fin t × ι × ι)}
    (hLI : LinearIndependent (ZMod 2) r) (S : Finset (Fin D))
    {M : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (h : ∀ j ∈ S, r j ∈ M)
    (hcard : Module.finrank (ZMod 2) M = S.card) : rowSpan r S = M :=
  Submodule.eq_of_le_of_finrank_eq (rowSpan_le r S h) (by rw [finrank_rowSpan hLI S, hcard])

theorem card_filter_fin_lt {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n => (j : ℕ) < k)).card = k := by
  classical
  have h : (Finset.univ.filter (fun j : Fin n => (j : ℕ) < k)).card = (Finset.range k).card := by
    refine Finset.card_bij' (fun j _ => (j : ℕ))
      (fun m hm => (⟨m, lt_of_lt_of_le (Finset.mem_range.1 hm) hk⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter] at hj
      exact Finset.mem_range.2 hj.2
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_range.1 hm
    · intro j _
      exact Fin.ext rfl
    · intro m _
      rfl
  rw [h, Finset.card_range]

theorem card_filter_fin_ge {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n => k ≤ (j : ℕ))).card = n - k := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun j : Fin n => (j : ℕ) < k)
  rw [card_filter_fin_lt k hk, Finset.card_univ, Fintype.card_fin] at h
  have h2 : (Finset.univ.filter (fun j : Fin n => ¬ (j : ℕ) < k))
      = Finset.univ.filter (fun j : Fin n => k ≤ (j : ℕ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [h2] at h
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem lowerRows_eq (ℓ D : ℕ) :
    lowerRows ℓ D = Finset.univ.filter (fun j : Fin D => (j : ℕ) < ℓ) := by
  classical
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem mem_lowerRows {ℓ D : ℕ} {j : Fin D} : j ∈ lowerRows ℓ D ↔ (j : ℕ) < ℓ := by
  classical
  simp [lowerRows]

omit [Fintype ι] [DecidableEq ι] in
theorem mem_upperRows {h₀ ℓ D : ℕ} {j : Fin D} :
    j ∈ upperRows h₀ ℓ D ↔ ((j : ℕ) < h₀ ∨ ℓ ≤ (j : ℕ)) := by
  classical
  simp [upperRows]

theorem card_lowerRows (ℓ D : ℕ) (hℓD : ℓ ≤ D) : (lowerRows ℓ D).card = ℓ := by
  classical
  rw [lowerRows_eq]
  exact card_filter_fin_lt ℓ hℓD

theorem card_upperRows (h₀ ℓ D : ℕ) (hh₀ℓ : h₀ ≤ ℓ) (hℓD : ℓ ≤ D) :
    (upperRows h₀ ℓ D).card = h₀ + (D - ℓ) := by
  classical
  have hsplit : upperRows h₀ ℓ D
      = (Finset.univ.filter (fun j : Fin D => (j : ℕ) < h₀))
        ∪ (Finset.univ.filter (fun j : Fin D => ℓ ≤ (j : ℕ))) := by
    ext j
    simp only [mem_upperRows, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin D => (j : ℕ) < h₀))
      (Finset.univ.filter (fun j : Fin D => ℓ ≤ (j : ℕ))) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, card_filter_fin_lt h₀ (by omega),
    card_filter_fin_ge ℓ hℓD]

/-- The event `A_i` of Section 9: the sampled upper span lies in `W_i` and belongs to the shadow
family at level `D` for the `i`-th critical index.  (`shadowFinset` carries the zoom-out
condition, so this single membership says `H ⊆ W_i ∧ H ∈ Sh_{c_i}(D; Q, Q*)`.) -/
def shadowUpperEvent (cs : ℕ → Fin t) (Es : Fin t → Finset ι) (ℓ s b : ℕ) {D : ℕ}
    (Q Q' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (i : ℕ)
    (r : Fin D → F2Vec (Fin t × ι × ι)) : Prop :=
  pairSpan (shadowH0 ℓ) ℓ r ∈ shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)

/-- The event `E_i` of Section 10: `A_i` *together with the identity of the local decoding* —
both endpoints carry the table label `f_i`.  Recording the label is exactly what the manuscript's
`𝒵_j` fails to do. -/
def shadowLabelEvent (cs : ℕ → Fin t) (Es : Fin t → Finset ι) (ℓ s b : ℕ) {D : ℕ}
    (Q Q' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (F : PacketTable t ι)
    (fs : (i : ℕ) → (Ws i →ₗ[ZMod 2] ZMod 2)) (i : ℕ)
    (r : Fin D → F2Vec (Fin t × ι × ι)) : Prop :=
  shadowUpperEvent cs Es ℓ s b Q Q' Ws i r ∧
    TableAgrees F (fs i) (pairFst ℓ r) ∧ TableAgrees F (fs i) (pairSnd (shadowH0 ℓ) ℓ r)

/-- `u|_L = 0` for a functional `u` on the zoom-out `W_i`. -/
def VanishesOn {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (u : W →ₗ[ZMod 2] ZMod 2)
    (L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) : Prop :=
  ∀ x : W, (x : F2Vec (Fin t × ι × ι)) ∈ L → u x = 0

/-- The kernel of a functional on the zoom-out `W`, as an *ambient* subspace.  This is the
relative hyperplane `ker u` of Section 9, in the form in which Theorem 4.1 takes a zoom-out. -/
def functionalKernel {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (u : W →ₗ[ZMod 2] ZMod 2) : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) :=
  (LinearMap.ker u).map W.subtype

omit [Fintype ι] [DecidableEq ι] in
theorem functionalKernel_le {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (u : W →ₗ[ZMod 2] ZMod 2) : functionalKernel u ≤ W :=
  Submodule.map_subtype_le _ _

omit [Fintype ι] [DecidableEq ι] in
/-- `u` vanishes on a subspace of the zoom-out exactly when that subspace lies in `ker u`. -/
theorem vanishesOn_iff_le_functionalKernel {W L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (u : W →ₗ[ZMod 2] ZMod 2) (hLW : L ≤ W) :
    VanishesOn u L ↔ L ≤ functionalKernel u := by
  constructor
  · intro hvan x hx
    exact Submodule.mem_map.2 ⟨⟨x, hLW hx⟩, LinearMap.mem_ker.2 (hvan ⟨x, hLW hx⟩ hx), rfl⟩
  · intro hle x hx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 (hle hx)
    have : y = x := Subtype.ext hyx
    rw [← this]
    exact LinearMap.mem_ker.1 hy

/-- A nonzero functional has a kernel of codimension exactly one. -/
theorem finrank_functionalKernel {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (u : W →ₗ[ZMod 2] ZMod 2) (hu : u ≠ 0) :
    Module.finrank (ZMod 2) (functionalKernel u) + 1 = Module.finrank (ZMod 2) W := by
  obtain ⟨x₀, hx₀⟩ : ∃ x : W, u x ≠ 0 := by
    by_contra hcon
    exact hu (LinearMap.ext fun x => not_not.1 fun hx => hcon ⟨x, hx⟩)
  have hx₀1 : u x₀ = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hx₀
  have hrange : LinearMap.range u = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y => ⟨y • x₀, ?_⟩
    rw [map_smul, hx₀1, smul_eq_mul, mul_one]
  have h1 := LinearMap.finrank_range_add_finrank_ker u
  rw [hrange] at h1
  have h2 : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (ZMod 2)) = 1 := by
    rw [finrank_top]
    exact Module.finrank_self _
  rw [h2] at h1
  rw [functionalKernel, Submodule.finrank_map_subtype_eq]
  omega

/-- The event that some endpoint of the sampled pair carries a label from the residual global
list `𝓛` (indexed by `gl`). -/
def shadowMatch {γ : Type*} (ℓ : ℕ) {D : ℕ}
    {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (F : PacketTable t ι)
    (𝓛 : Finset γ) (gl : γ → (W →ₗ[ZMod 2] ZMod 2)) (r : Fin D → F2Vec (Fin t × ι × ι)) :
    Prop :=
  ∃ g ∈ 𝓛, ∃ j : Fin 2, TableAgrees F (gl g) (pairEndpoint (shadowH0 ℓ) ℓ r j)

/-- The difference `f_i - g|_{W_i}` of a local decoding and a global list label, which is nonzero
exactly when `g` fails to extend `f_i`. -/
def shadowDiff {γ : Type*} {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    {Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hWi : ∀ i, Ws i ≤ W)
    (fs : (i : ℕ) → (Ws i →ₗ[ZMod 2] ZMod 2)) (gl : γ → (W →ₗ[ZMod 2] ZMod 2))
    (i : ℕ) (g : γ) : Ws i →ₗ[ZMod 2] ZMod 2 :=
  fs i - restrictFunctional (hWi i) (gl g)

omit [Fintype ι] [DecidableEq ι] in
theorem shadowDiff_ne_zero {γ : Type*} {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    {Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hWi : ∀ i, Ws i ≤ W)
    (fs : (i : ℕ) → (Ws i →ₗ[ZMod 2] ZMod 2)) (gl : γ → (W →ₗ[ZMod 2] ZMod 2))
    (i : ℕ) (g : γ) (h : restrictFunctional (hWi i) (gl g) ≠ fs i) :
    shadowDiff hWi fs gl i g ≠ 0 := by
  rw [shadowDiff, Ne, sub_eq_zero]
  exact fun hc => h hc.symm

/-! ### Monotonicity of the mixed-type code family in its critical set

`MGr_{J ∪ J'}(ℰ', ℓ, s) ⊆ MGr_J(ℰ', ℓ, s)`, hence `C_{J ∪ J'}(d) ⊆ C_J(d)`.

S1-S3 assert `Q ∈ C_{c_i}(q)` simultaneously for the *distinct* critical indices `c_i` of the
sunflower pool, and `sigmaAdv` depends on `J`, so it has to be checked that these memberships can
hold together; otherwise S1 would be vacuously true.  By monotonicity they all follow from the
single membership `Q ∈ C_{pool}(q)`, and `exists_codeAt_critOne_of_mem` below exhibits a witness
for that.

The proof is a re-encoding, not a projection: the `Lvec` datum of a block `j ∈ J' \ J` is stored
as the noncritical tensor tuple `b ↦ Lvec(A_j, e_b)`, which reproduces it for every parameter `u`
by linearity of `Lvec` in `u`, and lands in `𝔽₂^{E_j} ⊗ 𝔽₂^{E_j}` because each `A_j` entry lies in
`𝔽₂^{E_j}`. -/

section CritMono

variable {t : ℕ}

/-- `Mvec` in a block-uniform form: on an advice sequence the critical formula and the noncritical
formula may simply be added at *every* index, because the missing one contributes zero. -/
theorem Mvec_eq_sum_block {ℓ q : ℕ} (J : Finset (Fin t)) (s : ℕ) {Es : Fin t → Finset ι}
    {A : MixedAdvice ι t ℓ q} (hA : IsAdvice J Es A) (u : F2Vec (Fin ℓ)) :
    Mvec J s A u
      = ∑ j : Fin t, block j (Lvec ℓ s (A.vec j) u + ∑ b : Fin ℓ, u b • A.tensor j b) := by
  classical
  rw [← Finset.sum_add_sum_compl J
    (fun j => block j (Lvec ℓ s (A.vec j) u + ∑ b : Fin ℓ, u b • A.tensor j b)), Mvec]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c hc => ?_)
    (Finset.sum_congr rfl fun j hj => ?_)
  · have h0 : ∀ b : Fin ℓ, A.tensor c b = 0 := (hA.2 c hc).2
    simp [h0]
  · have h0 : A.vec j = fun _ => 0 := funext fun m => (hA.1 j (Finset.mem_compl.1 hj)).2 m
    rw [h0, Lvec_zero_fun, zero_add]

/-- The re-encoding that demotes every critical block outside `J` to a noncritical one. -/
def demoteAdvice {ℓ q : ℕ} (J : Finset (Fin t)) (s : ℕ) (A : MixedAdvice ι t ℓ q) :
    MixedAdvice ι t ℓ q where
  tensor j b := if j ∈ J then 0 else A.tensor j b + Lvec ℓ s (A.vec j) (stdBasis b)
  vec j m := if j ∈ J then A.vec j m else 0

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem demoteAdvice_vec_of_mem {ℓ q : ℕ} {J : Finset (Fin t)} (s : ℕ)
    (A : MixedAdvice ι t ℓ q) {c : Fin t} (hc : c ∈ J) :
    (demoteAdvice J s A).vec c = A.vec c := by
  funext m; simp [demoteAdvice, hc]

omit [Fintype ι] [DecidableEq ι] in
theorem demoteAdvice_vec_of_notMem {ℓ q : ℕ} {J : Finset (Fin t)} (s : ℕ)
    (A : MixedAdvice ι t ℓ q) {j : Fin t} (hj : j ∉ J) :
    (demoteAdvice J s A).vec j = fun _ => 0 := by
  funext m; simp [demoteAdvice, hj]

omit [Fintype ι] [DecidableEq ι] in
theorem demoteAdvice_tensor_of_notMem {ℓ q : ℕ} {J : Finset (Fin t)} (s : ℕ)
    (A : MixedAdvice ι t ℓ q) {j : Fin t} (hj : j ∉ J) (b : Fin ℓ) :
    (demoteAdvice J s A).tensor j b = A.tensor j b + Lvec ℓ s (A.vec j) (stdBasis b) := by
  simp [demoteAdvice, hj]

omit [Fintype ι] [DecidableEq ι] in
theorem demoteAdvice_tensor_of_mem {ℓ q : ℕ} {J : Finset (Fin t)} (s : ℕ)
    (A : MixedAdvice ι t ℓ q) {c : Fin t} (hc : c ∈ J) (b : Fin ℓ) :
    (demoteAdvice J s A).tensor c b = 0 := by
  simp [demoteAdvice, hc]

theorem isAdvice_demoteAdvice {ℓ q : ℕ} {J J' : Finset (Fin t)} {Es : Fin t → Finset ι}
    (s : ℕ) {A : MixedAdvice ι t ℓ q} (hA : IsAdvice (J ∪ J') Es A) :
    IsAdvice J Es (demoteAdvice J s A) := by
  classical
  constructor
  · refine fun j hj => ⟨fun b => ?_, fun m => by rw [demoteAdvice_vec_of_notMem s A hj]⟩
    rw [demoteAdvice_tensor_of_notMem s A hj b]
    by_cases hj' : j ∈ J ∪ J'
    · rw [(hA.2 j hj').2 b, zero_add]
      exact Lvec_mem_coordSubspace (fun m => advEntry_mem (hA.2 j hj').1 m) _
    · rw [show A.vec j = fun _ => 0 from funext fun m => (hA.1 j hj').2 m, Lvec_zero_fun,
        add_zero]
      exact (hA.1 j hj').1 b
  · refine fun c hc => ⟨fun m => ?_, fun b => demoteAdvice_tensor_of_mem s A hc b⟩
    rw [demoteAdvice_vec_of_mem s A hc]
    exact (hA.2 c (Finset.mem_union_left _ hc)).1 m

theorem Mvec_demoteAdvice {ℓ q : ℕ} {J J' : Finset (Fin t)} {Es : Fin t → Finset ι}
    (s : ℕ) {A : MixedAdvice ι t ℓ q} (hA : IsAdvice (J ∪ J') Es A) (u : F2Vec (Fin ℓ)) :
    Mvec J s (demoteAdvice J s A) u = Mvec (J ∪ J') s A u := by
  classical
  rw [Mvec_eq_sum_block J s (isAdvice_demoteAdvice s hA) u, Mvec_eq_sum_block (J ∪ J') s hA u]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  by_cases hj : j ∈ J
  · rw [demoteAdvice_vec_of_mem s A hj]
    have h0 : ∀ b : Fin ℓ, A.tensor j b = 0 := (hA.2 j (Finset.mem_union_left _ hj)).2
    simp [demoteAdvice, hj, h0]
  · rw [demoteAdvice_vec_of_notMem s A hj, Lvec_zero_fun, zero_add]
    have hsplit : ∑ b : Fin ℓ, u b • (demoteAdvice J s A).tensor j b
        = (∑ b : Fin ℓ, u b • A.tensor j b)
          + ∑ b : Fin ℓ, u b • Lvec ℓ s (A.vec j) (stdBasis b) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by
        rw [demoteAdvice_tensor_of_notMem s A hj b, smul_add]
    have hlin : ∑ b : Fin ℓ, u b • Lvec ℓ s (A.vec j) (stdBasis b) = Lvec ℓ s (A.vec j) u := by
      conv_rhs => rw [eq_sum_smul_stdBasis u]
      rw [← lvecLin_apply, map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [map_smul, lvecLin_apply]
    rw [hsplit, hlin, add_comm]

/-- **`MGr_{J ∪ J'}(ℰ', ℓ, s) ⊆ MGr_J(ℰ', ℓ, s)`.** -/
theorem MGr_of_union {ℓ s : ℕ} {J J' : Finset (Fin t)} {Es : Fin t → Finset ι}
    {L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hL : MGr (J ∪ J') Es ℓ s L) :
    MGr J Es ℓ s L := by
  obtain ⟨A, hA, rfl⟩ := hL
  refine ⟨demoteAdvice J s A, ⟨isAdvice_demoteAdvice s hA.1, fun c hc => ?_⟩, ?_⟩
  · rw [demoteAdvice_vec_of_mem s A hc]
    exact hA.2 c (Finset.mem_union_left _ hc)
  · rw [sigmaAdv, sigmaAdv,
      show mvecLin J s (demoteAdvice J s A) = mvecLin (J ∪ J') s A from
        LinearMap.ext fun u => by
          rw [mvecLin_apply, mvecLin_apply]; exact Mvec_demoteAdvice s hA.1 u]

/-- **`MGr` is antitone in the critical set.** -/
theorem MGr.mono {ℓ s : ℕ} {J J₂ : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J ⊆ J₂) {L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hL : MGr J₂ Es ℓ s L) :
    MGr J Es ℓ s L :=
  MGr_of_union (J' := J₂) (by rwa [Finset.union_eq_right.2 hJ])

/-- **`C_J(d)` is antitone in the critical set.** -/
theorem CodeAt.mono {R d : ℕ} {J J₂ : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J ⊆ J₂) {K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hK : CodeAt J₂ Es R d K) : CodeAt J Es R d K :=
  MGr.mono hJ hK

/-- Two ambient vectors agree as soon as all their blocks do. -/
theorem blockwise_ext {T : ℕ} {Z Z' : F2Vec (Fin T × ι × ι)}
    (h : ∀ k, unblock k Z = unblock k Z') : Z = Z' := by
  funext p
  exact congrFun (h p.1) p.2

/-- **The converse of `MGr_of_union` for a pair of critical blocks**: if `L` lies in both
`MGr_{c}(ℰ', ℓ, s)` and `MGr_{c'}(ℰ', ℓ, s)` (with `0 < s` and `0 < ℓ`), it lies in the
two-critical family `MGr_{c,c'}(ℰ', ℓ, s)`.  This is the statement of Section 5 that the two
conditions can be checked independently on their augmented matrix tuples: the common parameter
basis is retained, and no extra consistency choice between the blocks is needed, since parameter
symmetry makes every ordered basis of a critical code admissible.

`MGr_of_union` is the inclusion `MGr_{J ∪ J'} ⊆ MGr_J`; this is the direction §6.5 needs,
where the two-packet event is `H + Q ∈ MGr_{c_i} ∩ MGr_{c_j}` and has to be recognised as
membership in the two-critical family `MGr_{c_i,c_j}`.

The proof is §2's parameter symmetry.  Both advice sequences parameterize the same `L`
*injectively* (`mvecLin_injective`, which is why `hs` and `hℓ` are needed), so they differ by an
invertible reparameterization `g` of `𝔽₂^ℓ`; `Lvec_reparamVec` turns `u ↦ Lvec(A₂.vec c', g⁻¹u)`
back into `Lvec(B, u)` for a *saturated* `B` (`isSaturated_reparamVec`), and that `B` is exactly
the critical component the pooled advice needs at `c'`.  The case `c = c'` is not excluded: there
`{c, c'} = {c}` and the construction returns `A₁` itself. -/
theorem MGr_inter {ℓ s : ℕ} {Es : Fin t → Finset ι} {c c' : Fin t} (hs : 0 < s) (hℓ : 0 < ℓ)
    {L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (h₁ : MGr (critOne c) Es ℓ s L) (h₂ : MGr (critOne c') Es ℓ s L) :
    MGr ({c, c'} : Finset (Fin t)) Es ℓ s L := by
  classical
  obtain ⟨A₁, hA₁, hL₁⟩ := h₁
  obtain ⟨A₂, hA₂, hL₂⟩ := h₂
  have hcc : c ∈ critOne c := Finset.mem_singleton_self c
  have hcc' : c' ∈ critOne c' := Finset.mem_singleton_self c'
  have hinj₁ : Function.Injective (mvecLin (critOne c) s A₁) :=
    mvecLin_injective ⟨c, hcc⟩ hs hℓ hA₁
  have hinj₂ : Function.Injective (mvecLin (critOne c') s A₂) :=
    mvecLin_injective ⟨c', hcc'⟩ hs hℓ hA₂
  set e₁ : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] ↥L :=
    (LinearEquiv.ofInjective _ hinj₁).trans (LinearEquiv.ofEq _ _ hL₁) with he₁
  set e₂ : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] ↥L :=
    (LinearEquiv.ofInjective _ hinj₂).trans (LinearEquiv.ofEq _ _ hL₂) with he₂
  have he₁v : ∀ u, ((e₁ u : ↥L) : F2Vec (Fin t × ι × ι)) = mvecLin (critOne c) s A₁ u :=
    fun _ => rfl
  have he₂v : ∀ u, ((e₂ u : ↥L) : F2Vec (Fin t × ι × ι)) = mvecLin (critOne c') s A₂ u :=
    fun _ => rfl
  set g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ) := e₂.trans e₁.symm with hgdef
  have hgv : ∀ u, Mvec (critOne c) s A₁ u = Mvec (critOne c') s A₂ (g.symm u) := by
    intro u
    have hsymm : e₂ (g.symm u) = e₁ u := by
      rw [hgdef]
      simp
    have h := congrArg (fun z : ↥L => (z : F2Vec (Fin t × ι × ι))) hsymm
    rw [he₂v, he₁v, mvecLin_apply, mvecLin_apply] at h
    exact h.symm
  -- the pooled advice sequence
  set A₃ : MixedAdvice ι t ℓ (advLength ℓ s) :=
    ⟨fun k b => if k = c then 0 else if k = c' then 0 else A₁.tensor k b,
      fun k => if k = c then A₁.vec c
        else if k = c' then reparamVec s g.symm (A₂.vec c') else 0⟩ with hA₃
  have hvecc : A₃.vec c = A₁.vec c := by rw [hA₃]; simp
  have hvecc' : c ≠ c' → A₃.vec c' = reparamVec s g.symm (A₂.vec c') := by
    intro h; rw [hA₃]; simp [Ne.symm h]
  have hvecother : ∀ k, k ≠ c → k ≠ c' → A₃.vec k = 0 := by
    intro k h1 h2; rw [hA₃]; simp [h1, h2]
  have htenother : ∀ k, k ≠ c → k ≠ c' → ∀ b, A₃.tensor k b = A₁.tensor k b := by
    intro k h1 h2 b; rw [hA₃]; simp [h1, h2]
  have htencrit : ∀ k, k = c ∨ k = c' → ∀ b, A₃.tensor k b = 0 := by
    rintro k (rfl | rfl) b <;> (rw [hA₃]; simp)
  -- the parameterizations agree
  have hMvec : ∀ u, Mvec ({c, c'} : Finset (Fin t)) s A₃ u = Mvec (critOne c) s A₁ u := by
    intro u
    refine blockwise_ext fun k => ?_
    by_cases hk : k ∈ ({c, c'} : Finset (Fin t))
    · rw [unblock_Mvec hk]
      rcases Finset.mem_insert.1 hk with rfl | hk'
      · rw [hvecc, unblock_Mvec hcc]
      · rw [Finset.mem_singleton] at hk'
        subst hk'
        by_cases hcc2 : c = k
        · subst hcc2
          rw [hvecc, unblock_Mvec hcc]
        · rw [hvecc' hcc2, Lvec_reparamVec, ← unblock_Mvec hcc' s A₂, ← hgv u]
    · have h1 : k ≠ c := fun h => hk (by rw [h]; exact Finset.mem_insert_self _ _)
      have h2 : k ≠ c' := fun h => hk (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self c'))
      have h3 : k ∉ critOne c := by simpa using h1
      rw [unblock_Mvec_noncrit hk, unblock_Mvec_noncrit h3]
      exact Finset.sum_congr rfl fun b _ => by rw [htenother k h1 h2 b]
  refine ⟨A₃, ⟨⟨fun k hk => ⟨fun b => ?_, fun m => ?_⟩, fun k hk => ⟨fun m => ?_, fun b => ?_⟩⟩,
    fun k hk => ?_⟩, ?_⟩
  · have h1 : k ≠ c := fun h => hk (by rw [h]; exact Finset.mem_insert_self _ _)
    have h2 : k ≠ c' := fun h => hk (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self c'))
    rw [htenother k h1 h2 b]
    exact (hA₁.1.1 k (by simpa using h1)).1 b
  · have h1 : k ≠ c := fun h => hk (by rw [h]; exact Finset.mem_insert_self _ _)
    have h2 : k ≠ c' := fun h => hk (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self c'))
    rw [hvecother k h1 h2]
    rfl
  · rcases Finset.mem_insert.1 hk with rfl | hk'
    · rw [hvecc]
      exact (hA₁.1.2 k hcc).1 m
    · rw [Finset.mem_singleton] at hk'
      subst hk'
      by_cases hcc2 : c = k
      · subst hcc2
        rw [hvecc]
        exact (hA₁.1.2 c hcc).1 m
      · rw [hvecc' hcc2]
        exact (hA₂.1.2 k hcc').1 _
  · exact htencrit k (by simpa using Finset.mem_insert.1 hk) b
  · rcases Finset.mem_insert.1 hk with rfl | hk'
    · rw [hvecc]; exact hA₁.2 k hcc
    · rw [Finset.mem_singleton] at hk'
      subst hk'
      by_cases hcc2 : c = k
      · subst hcc2; rw [hvecc]; exact hA₁.2 c hcc
      · rw [hvecc' hcc2]
        exact isSaturated_reparamVec g.symm (hA₂.2 k hcc')
  · rw [← hL₁]
    simp only [sigmaAdv]
    congr 1
    exact LinearMap.ext fun u => by rw [mvecLin_apply, mvecLin_apply]; exact hMvec u

/-- **`C_{c}(d) ∩ C_{c'}(d) ⊆ C_{c,c'}(d)`**, the fixed-mass form of `MGr_inter`. -/
theorem CodeAt_pair {R d : ℕ} {Es : Fin t → Finset ι} {c c' : Fin t}
    (hs : 0 < satMult R d) (hd : 0 < d)
    {K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (h₁ : CodeAt (critOne c) Es R d K) (h₂ : CodeAt (critOne c') Es R d K) :
    CodeAt ({c, c'} : Finset (Fin t)) Es R d K :=
  MGr_inter hs hd h₁ h₂

/-- **The constant-fibre count for a two-packet intersection.**  `Sh_{c_i}(Z_i) ∩ Sh_{c_j}(Z_j)`
is again fibred by `L ↦ L + Q`, now over the extensions of `Q` in the *two-critical* family
`C_{c_i,c_j}(d+b)` inside `Z_i ∩ Z_j`, with the same constant multiplicity `2^{b(d-q*)}`.

The only new ingredient beyond `card_shadowFinset_eq` is the identification of the two separate
memberships `K ∈ C_{c_i}(d+b)`, `K ∈ C_{c_j}(d+b)` with the single pooled one — `CodeAt_pair` in
one direction and `CodeAt.mono` in the other.  The second critical condition depends on `L` only
through `L + Q`, so it is constant on each fibre: each fibre is either kept whole or discarded. -/
theorem card_shadowFinset_inter_eq {ci cj : Fin t} {Es : Fin t → Finset ι} {ℓ s d b q' : ℕ}
    {Q Q' Zi Zj : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hd2 : d + b ≤ 2 * ℓ) (hdb : 0 < d + b) (hq'd : q' ≤ d) (hb : b ≤ 1)
    (hs : 0 < satMult (2 ^ (2 * ℓ) * s) (d + b))
    (hQ'Q : Q' ≤ Q) (hQrank : Module.finrank (ZMod 2) Q = q' + b)
    (hQ'rank : Module.finrank (ZMod 2) Q' = q')
    (hQZ : Q ≤ Zi ⊓ Zj) (hZ : Zi ⊓ Zj ≤ packetSpace Es) :
    ((shadowFinset ci Es ℓ s d b Q Q' Zi) ∩ (shadowFinset cj Es ℓ s d b Q Q' Zj)).card
      = 2 ^ (b * (d - q'))
        * ((codeExt ({ci, cj} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (d + b) Q).filter
            (fun K => K ≤ Zi ⊓ Zj)).card := by
  classical
  have hscale : shadowScale ℓ d b s = satMult (2 ^ (2 * ℓ) * s) (d + b) :=
    shadowScale_eq_satMult ℓ d b s hd2
  set Ev : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop :=
    fun L => MGr (critOne cj) Es (d + b) (shadowScale ℓ d b s) (L ⊔ Q) with hEv
  have hsets : (shadowFinset ci Es ℓ s d b Q Q' Zi) ∩ (shadowFinset cj Es ℓ s d b Q Q' Zj)
      = (shadowFinset ci Es ℓ s d b Q Q' (Zi ⊓ Zj)).filter Ev := by
    ext L
    simp only [Finset.mem_inter, Finset.mem_filter, mem_shadowFinset, hEv, le_inf_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, -, h2', -, -, h5'⟩
      exact ⟨⟨h1, ⟨h2, h2'⟩, h3, h4, h5⟩, h5'⟩
    · rintro ⟨⟨h1, ⟨h2, h2'⟩, h3, h4, h5⟩, h5'⟩
      exact ⟨⟨h1, h2, h3, h4, h5⟩, h1, h2', h3, h4, h5'⟩
  rw [hsets, card_shadowFinset_filter_eq_sum hd2 hQZ hZ Ev]
  have hfib : ∀ K ∈ (codeExt (critOne ci) Es (2 ^ (2 * ℓ) * s) (d + b) Q).filter
        (fun K => K ≤ Zi ⊓ Zj),
      ((shadowFibre Q Q' K d).filter Ev).card
        = if CodeAt (critOne cj) Es (2 ^ (2 * ℓ) * s) (d + b) K then 2 ^ (b * (d - q')) else 0 := by
    intro K hK
    rw [Finset.mem_filter] at hK
    obtain ⟨hKc, hQK⟩ := mem_codeExt.1 hK.1
    have hKrank : Module.finrank (ZMod 2) K = d + b :=
      CodeAt.finrank_eq ⟨ci, Finset.mem_singleton_self ci⟩ hs hdb hKc
    have hfibcard : (shadowFibre Q Q' K d).card = 2 ^ (b * (d - q')) := by
      interval_cases b
      · have hQQ' : Q' = Q := Submodule.eq_of_le_of_finrank_eq hQ'Q (by omega)
        rw [hQQ']
        simp only [Nat.zero_mul, pow_zero]
        rw [shadowFibre_b_zero (by omega) hQK, Finset.card_singleton]
      · rw [card_shadowFibre_b_one hQ'Q (by omega) hQ'rank (by omega) hQK hq'd, one_mul]
    by_cases hP : CodeAt (critOne cj) Es (2 ^ (2 * ℓ) * s) (d + b) K
    · rw [if_pos hP, ← hfibcard]
      congr 1
      refine Finset.filter_true_of_mem fun L hL => ?_
      have hLK : L ⊔ Q = K := (mem_shadowFibre.1 hL).2.2.2
      rw [hEv]
      show MGr (critOne cj) Es (d + b) (shadowScale ℓ d b s) (L ⊔ Q)
      rw [hLK, hscale]
      exact hP
    · rw [if_neg hP, Finset.card_eq_zero]
      refine Finset.filter_false_of_mem fun L hL hEvL => hP ?_
      have hLK : L ⊔ Q = K := (mem_shadowFibre.1 hL).2.2.2
      rw [hEv] at hEvL
      rw [← hLK]
      show MGr (critOne cj) Es (d + b) (satMult (2 ^ (2 * ℓ) * s) (d + b)) (L ⊔ Q)
      rw [← hscale]
      exact hEvL
  rw [Finset.sum_congr rfl hfib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 2
  ext K
  simp only [Finset.mem_filter, mem_codeExt]
  constructor
  · rintro ⟨⟨⟨hKi, hQK⟩, hKZ⟩, hKj⟩
    exact ⟨⟨CodeAt_pair hs hdb hKi hKj, hQK⟩, hKZ⟩
  · rintro ⟨⟨hKij, hQK⟩, hKZ⟩
    refine ⟨⟨⟨CodeAt.mono ?_ hKij, hQK⟩, hKZ⟩, CodeAt.mono ?_ hKij⟩
    · intro x hx
      simp only [critOne, Finset.mem_singleton] at hx
      simp [hx]
    · intro x hx
      simp only [critOne, Finset.mem_singleton] at hx
      simp [hx]



/-- **A witness for the S1/S2 hypotheses.**  Under the parameter conditions of Theorem 4.1 at
the trivial prefix (`J` nonempty and proper, every `E_j` nonempty, `0 < d`, `2^d ∣ R`,
`0 < s_d`, `m_d ≤ |E_c|` for `c ∈ J`, and `ε_{0,d,0} < 1`) there is a `Q ∈ C_J(d)`, and any such
`Q` lies in `C_{c}(d)` for every `c ∈ J`.  So the memberships `Q ∈ C_{c_i}(q)` for the distinct
critical indices of the sunflower pool can hold simultaneously, and the hypotheses of S1 and S2
are not vacuous. -/
theorem exists_codeAt_critOne_of_mem {R d : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJne : J.Nonempty) (hJ : J ≠ Finset.univ) (hEs : ∀ j, (Es j).Nonempty)
    (hd : 0 < d) (hdvd : 2 ^ d ∣ R) (hs : 0 < satMult R d)
    (hn : ∀ c ∈ J, satMass R d ≤ (Es c).card) (heps : epsExt J Es R 0 d 0 < 1) :
    ∃ Q, CodeAt J Es R d Q ∧ ∀ c ∈ J, CodeAt (critOne c) Es R d Q := by
  classical
  obtain ⟨K, hK, -, -⟩ := codeExt_inter_nonempty (p := 0) (w := 0) hJne hJ hEs hd hdvd hs
    (Nat.zero_le _) hn heps (codeAt_zero_bot J Es) (le_refl (packetSpace Es)) bot_le (by simp)
  exact ⟨K, hK, fun c hc => CodeAt.mono (by simpa using hc) hK⟩

/-- **The hypotheses of `exists_codeAt_critOne_of_mem` are satisfiable**, with two distinct
critical indices, as the sunflower pool requires; unsatisfiable hypotheses would make S1
vacuously true.

Parameters: `t = 3` blocks over `ι = Fin 6`, `E_j = ι`, total mass `R = 4`, level `d = 1`, so
`s_1 = 2`, `m_1 = 2 ≤ 6 = n_c`, and `ε_{0,1,0} = 1/4 + 2·(2·2²/2⁶) = 1/2 < 1`. -/
theorem exists_codeAt_critOne_witness :
    ∃ Q : Submodule (ZMod 2) (F2Vec (Fin 3 × Fin 6 × Fin 6)),
      CodeAt ({0, 1} : Finset (Fin 3)) (fun _ => (Finset.univ : Finset (Fin 6))) 4 1 Q ∧
        ∀ c ∈ ({0, 1} : Finset (Fin 3)),
          CodeAt (critOne c) (fun _ => (Finset.univ : Finset (Fin 6))) 4 1 Q := by
  refine exists_codeAt_critOne_of_mem ⟨0, by decide⟩ (by decide) (fun _ => ⟨0, by simp⟩)
    one_pos (by norm_num) ?_ ?_ ?_
  · rw [show satMult 4 1 = 2 from rfl]; norm_num
  · intro c _
    rw [show satMass 4 1 = 2 from rfl]
    simp
  · rw [epsExt, deltaSat]
    rw [show satMult 4 1 = 2 from rfl, show satMass 4 1 = 2 from rfl]
    norm_num [Finset.sum_insert, Finset.mem_singleton]

end CritMono

/-! ## (D) The sampler estimates S1-S3 (Section 9, Equations (9.4)-(9.6))

These lemmas derive the probability estimates for the shadow distribution from
`ShadowSamplerParams`. Section F instantiates the abstract moment argument with these estimates. -/

/-- The total mass `R = 2^{2ℓ}s` of §12. For `d + b ≤ 2ℓ` one has
`shadowScale ℓ d b s = satMult R (d+b)` (`shadowScale_eq_satMult`), so the results of
`Hardness.FourToOne.Inner.SaturatedCodes` apply to the shadow families. -/
def shadowTotalMass (ℓ s : ℕ) : ℕ := 2 ^ (2 * ℓ) * s

/-- The sunflower pool `{c_0, …, c_{M-1}}` of critical indices of Section 9. -/
def critPool (cs : ℕ → Fin t) (M : ℕ) : Finset (Fin t) := (Finset.range M).image cs

theorem mem_critPool {cs : ℕ → Fin t} {M i : ℕ} (hi : i ∈ Finset.range M) :
    cs i ∈ critPool cs M := Finset.mem_image_of_mem _ hi

theorem critOne_subset_critPool {cs : ℕ → Fin t} {M i : ℕ} (hi : i ∈ Finset.range M) :
    critOne (cs i) ⊆ critPool cs M := by
  simpa using mem_critPool hi

/-- **The parameters of the shadow sampler of Equation (9.2)** (§12), in the form in which
Theorem 4.1 (`prob_code_le_bounds`, `codeExt_inter_nonempty`) uses them.

Every field is either a numeric parameter condition of §12 or a property of the data supplied by
the sunflower extraction (the pinned prefix `pre`, the pinned space `Q*` = `Q'`, the zoom-outs
`Ws`). None of S1-S3 is assumed; the probability estimates are derived below.

**Why the code membership is stated one critical index at a time.**  §9 needs `Q ∈ C_{c_i}(q)`
*simultaneously* for the distinct critical indices `c_i`, and `sigmaAdv` depends on the critical
set, so joint satisfiability is a real question: if no parameters satisfied this structure, S1
would be vacuously true.  `exists_codeAt_critOne_of_mem` (via `MGr_of_union`) exhibits such a
`Q`, and `shadowSamplerParams_witness` below exhibits an inhabitant of the whole structure.  The
field is the *singleton* family `codeAt_crit`, because that, and not the pooled membership
`Q ∈ C_{pool}(q)`, is what Definition 6.52 provides in §6.5.  The only place the proofs need more
than one index at a time is `card_codeExt_pair_filter_le`, and `MGr_inter` supplies the pair there
(`ShadowSamplerParams.codeAt_pair`).

**Why `pre_mem_W` is here.**  Without it `rowSampleFinset D q' pre W` is empty, `finsetProb` of an
empty space is `0` by convention, and S1's `∃ p > 0, p/4 ≤ P(A_i)` is unsatisfiable as soon as
`M ≥ 1`. -/
structure ShadowSamplerParams {t : ℕ} (cs : ℕ → Fin t) (Es : Fin t → Finset ι)
    (ℓ s b q' D w M : ℕ) (Q Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (pre : ℕ → F2Vec (Fin t × ι × ι)) : Prop where
  /-- `D = 2ℓ - ⌊ℓ/10⌋` (Equation (9.2)). -/
  dim_eq : D = shadowD ℓ
  /-- `b = dim Q - dim Q* ∈ {0,1}` (Equation (5.1)). -/
  b_le_one : b ≤ 1
  /-- All levels used stay at most `2ℓ`, so `shadowScale` is §2's fixed mass `s_{D+b}`. -/
  upper_le : D + b ≤ 2 * ℓ
  /-- `q* < D`: the pinned prefix is a proper part of the sample. -/
  prefix_lt : q' < D
  /-- `q* = dim Q*`. -/
  finrank_Q' : Module.finrank (ZMod 2) Q' = q'
  /-- `dim Q = q* + b`. -/
  finrank_Q : Module.finrank (ZMod 2) Q = q' + b
  /-- `Q* ⊆ Q`. -/
  Q'_le_Q : Q' ≤ Q
  /-- The pinned rows span `Q*`. -/
  pre_span : Submodule.span (ZMod 2) (pre '' {i : ℕ | i < q'}) = Q'
  /-- The pinned rows lie in the zoom-out, so the sample space is nonempty. -/
  pre_mem_W : ∀ j < q', pre j ∈ W
  /-- The pinned rows are an ordered *basis* of `Q*`. -/
  pre_indep : LinearIndependent (ZMod 2) fun i : Fin q' => pre (i : ℕ)
  /-- Every block is nonempty. -/
  Es_nonempty : ∀ j, (Es j).Nonempty
  /-- **Section 6's standing assumption**: "all critical sizes are the same `n`".  This is a
  property of the *input* blocks (the ghost-thinned `E'_j`), not an output of the sampler, and it
  is what makes the reference probability `λ` of Section 6 the same for every petal: the
  homogeneity argument moves the critical block `c_i` to `c_j` by a coordinate permutation, which
  exists exactly when the two blocks have the same size.  Without it the level-`D+b` code families
  `C_{c_i}(D+b)` of two distinct petals can have different cardinalities and
  `card_shadowFinset_le_ratio` is false. Only indexed critical blocks are compared;
  unrelated noncritical block sizes need not agree. -/
  Es_card_eq : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M,
    (Es (cs i)).card = (Es (cs j)).card
  /-- Definition 6.22 needs `J ⊊ [t]`; the pool is a proper subset. -/
  pool_ne_univ : critPool cs M ≠ Finset.univ
  /-- The `M` sunflower petals have pairwise distinct critical indices. -/
  cs_inj : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M, i ≠ j → cs i ≠ cs j
  /-- **The code membership of the zoom-in, one critical index at a time**:
  `Q ∈ C_{c_i}(q)` for every petal.

  This is what Definition 6.52 (`AnswerableBobUsing`) gives in §6.5: its first clause is
  `MGr (critOne c) ℰ' q₀ (2^{2ℓ₁-q₀}s) Q`, one membership per answerable Bob-packet, for the
  *same* `Q`.

  The pooled membership `Q ∈ C_{pool}(q)` would be strictly stronger: a holder of `M` answerable
  packets has `M` singleton memberships, and `MGr_of_union` goes the other way (pooled ⇒
  singleton).  The proofs use only the singleton memberships and, in
  `card_codeExt_pair_filter_le`, the pair membership `Q ∈ C_{c_i,c_j}(q)`, which `MGr_inter`
  recovers from two singletons (`ShadowSamplerParams.codeAt_pair`). -/
  codeAt_crit : ∀ i ∈ Finset.range M,
    CodeAt (critOne (cs i)) Es (shadowTotalMass ℓ s) (q' + b) Q
  /-- `2^{D+b} ∣ R`, so `satMult` is exact at every level used. -/
  mass_dvd : 2 ^ (D + b) ∣ shadowTotalMass ℓ s
  /-- (12.1): every codimension used (`w`, `w+1`, `2w`) is below the multiplicity. -/
  codim_le_mult : 2 * w + 1 ≤ satMult (shadowTotalMass ℓ s) (D + b)
  /-- (12.2): every block is large enough to carry the critical mass. -/
  mass_le_card : ∀ c, satMass (shadowTotalMass ℓ s) (D + b) ≤ (Es c).card
  /-- (12.1)-(12.2) in the form used below: `ε ≤ 1/10` uniformly over the levels and codimensions
  §§6-9 use. -/
  eps_small : ∀ i ∈ Finset.range M, ∀ e w' : ℕ, q' + b < e → e ≤ D + b → w' ≤ 2 * w + 1 →
    epsExt (critOne (cs i)) Es (shadowTotalMass ℓ s) (q' + b) e w' ≤ 1 / 10
  /-- The petals sit inside the common span produced by the sunflower extraction. -/
  Ws_le_W : ∀ i ∈ Finset.range M, Ws i ≤ W
  /-- Each petal is a subspace of `𝒱(ℰ')`. -/
  Ws_le_packet : ∀ i ∈ Finset.range M, Ws i ≤ packetSpace Es
  /-- The pinned space lies in every petal. -/
  Q_le_Ws : ∀ i ∈ Finset.range M, Q ≤ Ws i
  /-- Each petal has codimension `w` in `𝒱(ℰ')`. -/
  Ws_codim : ∀ i ∈ Finset.range M, Module.finrank (ZMod 2) (Ws i) + w
    = Module.finrank (ZMod 2) (packetSpace Es)
  /-- **Section 6's sunflower condition**: "the selected subspaces form a sunflower inside `W`",
  i.e. `codim_W(W_i ∩ W_j) = 2·codim_W(W_i)` for distinct petals, written without truncated
  subtraction.

  It is clause `pair_codim` of Definition 3.7, `Hardness.FourToOne.Sunflower.IsSunflower`,
  alongside `petal_le` (= `Ws_le_W`) and `petal_codim` (= `Ws_codim` read in `W`); and
  `Hardness.FourToOne.Sunflower.exists_sunflower` (Lemma 3.8, proved from
  `UniqueGames.DKKMS.sunflower_codim`) supplies all three.  So the petal geometry the sampler
  assumes is what the sunflower extraction delivers.

  It cannot be dropped: `card_shadowFinset_inter_le` is false without it.  Taking
  `W_i = W_j` (which every other field permits) makes
  `P(A_i ∩ A_j) ≈ 2^{-w(D-q*)}·λ_iλ_j` while `P(A_i)·P(A_j) ≈ 2^{-2w(D-q*)}·λ_iλ_j`, so the ratio
  is `2^{w(D-q*)}`, unbounded.

  The codimension is measured in `W`, not in `𝒱(ℰ')`.  The absolute variant
  `finrank (W_i ⊓ W_j) + 2w = finrank 𝒱(ℰ')`, parallel to `Ws_codim`, would force
  `W = 𝒱(ℰ')`: with `codim_{𝒱(ℰ')} W = c`, subadditivity in `W` (`relCodim_inf_le`) gives
  `2w - c ≤ 2(w - c)`, hence `c = 0`.  That would exclude the case where `W` is a *proper* common
  span produced by the sunflower extraction.  The relative form is strictly weaker, and
  Equation (6.5) still holds: the extra factor `2^{c(D-q*)}` in the two-packet count cancels
  against `|W|^{D-q*} = 2^{(n-c)(D-q*)}`. -/
  Ws_inter_codim : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M, i ≠ j →
    Module.finrank (ZMod 2) ↥(Ws i ⊓ Ws j) + Module.finrank (ZMod 2) W
      = 2 * Module.finrank (ZMod 2) (Ws i)
  /-- The common zoom-out is a subspace of `𝒱(ℰ')`.  Needed by Equation (6.5): the reference
  probability `λ` of Section 6 is computed in the packet space, and a zoom-out *larger* than it
  would deflate `P(A_i)` by one factor of `|W|^{D-q*}` and `P(A_i ∩ A_j)` by the same single
  factor, which breaks the product bound. -/
  W_le_packet : W ≤ packetSpace Es

/-- **Definition 3.7 implies `Ws_inter_codim`.**  If `W` and the petal family `T` form a sunflower
in the sense of `Hardness.FourToOne.Sunflower.IsSunflower W T sfl` (Definition 3.7, produced by
`Hardness.FourToOne.Sunflower.exists_sunflower`, Lemma 3.8), then any two distinct petals
`Wi, Wj ∈ T` satisfy `dim(Wi ⊓ Wj) + dim W = 2·dim Wi`: the clause `pair_codim`, read through
`petal_codim`.

The `relCodim` of Definition 3.7 is truncated subtraction, so `petal_le` (`W_i ≤ W`) is needed to
turn the two clauses into identities between dimensions.  The `Boolean.F2` versus `ZMod 2`
conversions are `rfl` (`F2` is a reducible abbreviation) but are written out because `omega`
treats the two spellings as distinct atoms. -/
theorem isSunflower_imp_Ws_inter_codim
    {T : Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))}
    {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {sfl : ℕ}
    (hsf : FourToOne.Sunflower.IsSunflower W T sfl)
    {Wi Wj : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hi : Wi ∈ T) (hj : Wj ∈ T) (hne : Wi ≠ Wj) :
    Module.finrank (ZMod 2) ↥(Wi ⊓ Wj) + Module.finrank (ZMod 2) ↥W
      = 2 * Module.finrank (ZMod 2) ↥Wi := by
  have hle1 : Module.finrank (ZMod 2) ↥Wi ≤ Module.finrank (ZMod 2) ↥W :=
    Submodule.finrank_mono (hsf.petal_le Wi hi)
  have hle2 : Module.finrank (ZMod 2) ↥(Wi ⊓ Wj) ≤ Module.finrank (ZMod 2) ↥W :=
    Submodule.finrank_mono (le_trans inf_le_left (hsf.petal_le Wi hi))
  have h2 := hsf.petal_codim Wi hi
  have h3 := hsf.pair_codim Wi hi Wj hj hne
  rw [FourToOne.relCodim] at h2 h3
  have b1 : Module.finrank Boolean.F2 ↥W = Module.finrank (ZMod 2) ↥W := rfl
  have b2 : Module.finrank Boolean.F2 ↥Wi = Module.finrank (ZMod 2) ↥Wi := rfl
  have b3 : Module.finrank Boolean.F2 ↥(Wi ⊓ Wj)
      = Module.finrank (ZMod 2) ↥(Wi ⊓ Wj) := rfl
  rw [b1, b2] at h2
  rw [b1, b3] at h3
  omega

/-- **Definition 3.7 implies `Ws_codim`.**  If `IsSunflower W T sfl` and `W` has codimension
`c` in `𝒱(ℰ')`, then every petal `Wi ∈ T` has codimension `sfl + c` in `𝒱(ℰ')`: the clause
`petal_codim`, read in `𝒱(ℰ')`. -/
theorem isSunflower_imp_Ws_codim
    {T : Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))}
    {Es : Fin t → Finset ι} {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {sfl c : ℕ}
    (hsf : FourToOne.Sunflower.IsSunflower W T sfl)
    (hWP : Module.finrank (ZMod 2) ↥W + c = Module.finrank (ZMod 2) (packetSpace Es))
    {Wi : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hi : Wi ∈ T) :
    Module.finrank (ZMod 2) ↥Wi + (sfl + c) = Module.finrank (ZMod 2) (packetSpace Es) := by
  have hle1 : Module.finrank (ZMod 2) ↥Wi ≤ Module.finrank (ZMod 2) ↥W :=
    Submodule.finrank_mono (hsf.petal_le Wi hi)
  have h2 := hsf.petal_codim Wi hi
  rw [FourToOne.relCodim] at h2
  have b1 : Module.finrank Boolean.F2 ↥W = Module.finrank (ZMod 2) ↥W := rfl
  have b2 : Module.finrank Boolean.F2 ↥Wi = Module.finrank (ZMod 2) ↥Wi := rfl
  rw [b1, b2] at h2
  omega

namespace ShadowSamplerParams

variable {cs : ℕ → Fin t} {Es : Fin t → Finset ι} {ℓ s b q' D w M : ℕ}
  {Q Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
  {Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {pre : ℕ → F2Vec (Fin t × ι × ι)}

theorem pos_mult (h : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre) :
    0 < satMult (shadowTotalMass ℓ s) (D + b) :=
  lt_of_lt_of_le (by omega) h.codim_le_mult

theorem critOne_ne_univ (h : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i : ℕ} (hi : i ∈ Finset.range M) : critOne (cs i) ≠ Finset.univ := fun hc =>
  h.pool_ne_univ (Finset.eq_univ_of_forall fun x =>
    critOne_subset_critPool hi (hc ▸ Finset.mem_univ x))

/-- `Q ∈ C_{c_i}(q* + b)` for every petal `i < M`: the field `codeAt_crit`, in the form the
counting proofs below use. -/
theorem codeAt_critOne (h : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i : ℕ} (hi : i ∈ Finset.range M) :
    CodeAt (critOne (cs i)) Es (shadowTotalMass ℓ s) (q' + b) Q :=
  h.codeAt_crit i hi

/-- **The pair membership** `Q ∈ C_{c_i,c_j}(q* + b)` for any two petals, recovered from the two
singleton memberships by `CodeAt_pair` (that is, `MGr_inter`).  This is the only place the proofs
need more than one critical index at a time, which is why `codeAt_crit` can be stated one index at
a time, in the shape Definition 6.52 provides.

The degenerate level `q* + b = 0` is handled separately: there `Q = ⊥` by `finrank_Q`, and
`codeAt_zero_bot` gives the membership for any critical set, while `MGr_inter` needs a positive
level. -/
theorem codeAt_pair (h : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i j : ℕ} (hi : i ∈ Finset.range M) (hj : j ∈ Finset.range M) :
    CodeAt ({cs i, cs j} : Finset (Fin t)) Es (shadowTotalMass ℓ s) (q' + b) Q := by
  rcases Nat.eq_zero_or_pos (q' + b) with hz | hpos
  · have hQbot : Q = ⊥ := by
      refine Submodule.finrank_eq_zero.1 ?_
      rw [h.finrank_Q, hz]
    rw [hQbot, hz]
    exact codeAt_zero_bot _ Es
  · have hsat : 0 < satMult (shadowTotalMass ℓ s) (q' + b) := by
      rw [satMult_of_le (show q' + b ≤ D + b by have := h.prefix_lt; omega) h.mass_dvd]
      exact Nat.mul_pos (Nat.two_pow_pos _) h.pos_mult
    exact CodeAt_pair hsat hpos (h.codeAt_crit i hi) (h.codeAt_crit j hj)

/-- **The nonemptiness half of Theorem 4.1, under `ShadowSamplerParams`**: for each petal `i < M`
there is a code space `K ∈ C_{c_i}(D + b)` with `Q ≤ K ≤ W_i`, i.e. the upper code family that the
augmentation `H ↦ H + Q` of §5 lands in is nonempty inside the petal.  S1's `P(A_i) > 0` rests on
this. -/
theorem exists_upper_code (h : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i : ℕ} (hi : i ∈ Finset.range M) :
    ∃ K, CodeAt (critOne (cs i)) Es (shadowTotalMass ℓ s) (D + b) K ∧ Q ≤ K ∧ K ≤ Ws i := by
  refine codeExt_inter_nonempty ⟨cs i, Finset.mem_singleton_self _⟩ (h.critOne_ne_univ hi)
    h.Es_nonempty (by have := h.prefix_lt; omega) h.mass_dvd h.pos_mult
    (le_trans (by omega) h.codim_le_mult) (fun c _ => h.mass_le_card c) ?_
    (h.codeAt_critOne hi) (h.Ws_le_packet i hi) (h.Q_le_Ws i hi) (h.Ws_codim i hi)
  have := h.eps_small i hi (D + b) w (by have := h.prefix_lt; omega) le_rfl (by omega)
  linarith

end ShadowSamplerParams

/-- Numerical core of `shadowSamplerParams_witness`: at the witness parameters
(`R = 64`, `d = 2`, `p = 1`, `s_d = 16`, `m_d = 48`, `n_c = 60`), Theorem 4.1's error is
`ε_{1,2,w'} = 2^{w'}/2^{16} + 2^{w'}/2^{11} ≤ 1/10` for every `w' ≤ 5` — which covers
`w' ≤ 2w+1` at both `w = 0` (`shadowSamplerParams_witness`) and `w = 2`
(`shadowSamplerParams_witness_nondegenerate`). -/
theorem shadowWitness_eps_le {w' : ℕ} (hw' : w' ≤ 5) :
    ((1 : ℝ) + (2 : ℝ) ^ w' / (2 : ℝ) ^ (16 : ℕ)) ^ (1 : ℕ) - 1
        + ((2 : ℝ) ^ w') ^ (1 : ℕ) * (2 * ((2 : ℝ) ^ (48 : ℕ) / (2 : ℝ) ^ (60 : ℕ)))
      ≤ 1 / 10 := by
  have h2 : (2 : ℝ) ^ w' ≤ 32 := by
    calc (2 : ℝ) ^ w' ≤ (2 : ℝ) ^ (5 : ℕ) := pow_le_pow_right₀ (by norm_num) hw'
      _ = 32 := by norm_num
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ w' := by positivity
  rw [pow_one, pow_one]
  norm_num
  linarith

/-- **`ShadowSamplerParams` is satisfiable**, with `M = 2` petals at *distinct* critical indices.

If it were not, `shadowSampler_S1` would be vacuous. Here joint code membership over distinct
critical indices is supplied by `MGr_of_union` through `exists_codeAt_critOne_of_mem`.

Parameters: `t = 3` blocks over `ι = Fin 60`, `E_j = ι`, `ℓ = 1`, `s = 16`, so `R = 2^{2ℓ}s = 64`,
`h₀ = 0`, `D = 2`, `b = 0`, `q* = 1`, `w = 0`; then `s_2 = 16`, `m_2 = 48 ≤ 60 = n_c`, and
`ε ≤ 1/10` by `shadowWitness_eps_le`. -/
theorem shadowSamplerParams_witness :
    ∃ (cs : ℕ → Fin 3) (Q Q' W : Submodule (ZMod 2) (F2Vec (Fin 3 × Fin 60 × Fin 60)))
      (Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin 3 × Fin 60 × Fin 60)))
      (pre : ℕ → F2Vec (Fin 3 × Fin 60 × Fin 60)),
      ShadowSamplerParams cs (fun _ => (Finset.univ : Finset (Fin 60))) 1 16 0 1 2 0 2
        Q Q' W Ws pre := by
  classical
  set Es : Fin 3 → Finset (Fin 60) := fun _ => Finset.univ with hEs
  set cs : ℕ → Fin 3 := fun i => if i = 0 then 0 else 1 with hcs
  have hpool : critPool cs 2 = ({0, 1} : Finset (Fin 3)) := by decide
  -- the pooled code member `Q`, level `1`, total mass `64`
  obtain ⟨Q, hQ, hQcrit⟩ := exists_codeAt_critOne_of_mem (J := ({0, 1} : Finset (Fin 3))) (Es := Es)
    (R := 64) (d := 1) ⟨0, by decide⟩ (by decide) (fun _ => by simp [hEs]) one_pos (by norm_num)
    (by rw [show satMult 64 1 = 32 from rfl]; norm_num)
    (fun c _ => by rw [show satMass 64 1 = 32 from rfl]; simp [hEs])
    (by
      rw [epsExt, deltaSat, show satMult 64 1 = 32 from rfl, show satMass 64 1 = 32 from rfl]
      simp only [hEs, Finset.card_univ, Fintype.card_fin, Nat.sub_zero]
      norm_num)
  have hQrank : Module.finrank (ZMod 2) Q = 1 :=
    CodeAt.finrank_eq ⟨0, by decide⟩ (by rw [show satMult 64 1 = 32 from rfl]; norm_num) one_pos hQ
  -- a basis vector of the line `Q`
  have hQne : Q ≠ ⊥ := by
    intro h
    rw [h] at hQrank
    simp at hQrank
  obtain ⟨x, hxQ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQne
  have hspanx : Submodule.span (ZMod 2) {x} = Q := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (by simpa using hxQ)) ?_
    rw [finrank_span_singleton hx0, hQrank]
  refine ⟨cs, Q, Q, packetSpace Es, fun _ => packetSpace Es,
    fun i => if i = 0 then x else 0, ?_⟩
  have hQpacket : Q ≤ packetSpace Es := CodeAt.le_packetSpace hQ
  refine
    { dim_eq := rfl
      b_le_one := Nat.zero_le 1
      upper_le := le_rfl
      prefix_lt := one_lt_two
      finrank_Q' := hQrank
      finrank_Q := hQrank
      Q'_le_Q := le_rfl
      pre_span := ?_
      pre_mem_W := ?_
      pre_indep := ?_
      Es_nonempty := fun _ => by simp [hEs]
      Es_card_eq := fun _ _ _ _ => rfl
      pool_ne_univ := by rw [hpool]; decide
      cs_inj := ?_
      codeAt_crit := fun i hi => by
        rw [show shadowTotalMass 1 16 = 64 from rfl]
        refine hQcrit (cs i) ?_
        simp only [Finset.mem_range] at hi
        interval_cases i <;> simp [hcs]
      mass_dvd := by rw [show shadowTotalMass 1 16 = 64 from rfl]; norm_num
      codim_le_mult := by
        rw [show shadowTotalMass 1 16 = 64 from rfl, show satMult 64 (2 + 0) = 16 from rfl]
        norm_num
      mass_le_card := fun c => by
        rw [show shadowTotalMass 1 16 = 64 from rfl, show satMass 64 (2 + 0) = 48 from rfl]
        simp [hEs]
      eps_small := ?_
      Ws_le_W := fun _ _ => le_rfl
      Ws_le_packet := fun _ _ => le_rfl
      Q_le_Ws := fun _ _ => hQpacket
      Ws_codim := fun _ _ => rfl
      Ws_inter_codim := fun _ _ _ _ _ => by rw [inf_idem]; ring
      W_le_packet := le_rfl }
  · rw [show ((fun i => if i = 0 then x else 0) '' {i : ℕ | i < 1}) = {x} from by
      ext z; simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi, hz⟩ => by rw [← hz, if_pos (by omega : i = 0)],
        fun hz => ⟨0, by omega, by simpa using hz.symm⟩⟩]
    exact hspanx
  · intro j hj
    rw [if_pos (by omega : j = 0)]
    exact hQpacket hxQ
  · rw [linearIndependent_subsingleton_index_iff]
    intro i
    have hi0 : (i : ℕ) = 0 := by omega
    simpa [hi0] using hx0
  · intro i hi j hj hij
    simp only [Finset.mem_range] at hi hj
    interval_cases i <;> interval_cases j <;> simp_all [hcs]
  · intro i _ e w' he1 he2 hw'
    rw [show shadowTotalMass 1 16 = 64 from rfl] at *
    have he : e = 2 := by omega
    subst he
    rw [epsExt, deltaSat, show satMult 64 2 = 16 from rfl, show satMass 64 2 = 48 from rfl]
    simp only [hEs, Finset.card_univ, Fintype.card_fin, Finset.sum_singleton,
      show (2 : ℕ) - (1 + 0) = 1 from rfl]
    exact shadowWitness_eps_le (by omega)

/-! ### A non-degenerate inhabitant: `w ≥ 1`, distinct petals, and a *proper* zoom-out

`shadowSamplerParams_witness` inhabits `ShadowSamplerParams` only at `w = 0` with every `W_i`
equal to `𝒱(ℰ')` and `W = 𝒱(ℰ')`.  In that configuration the three petal-geometry fields
(`Ws_codim`, `Ws_inter_codim`, `W_le_packet`) carry no information, so S1-S3 would be exercised
only degenerately.  This section exhibits an inhabitant at `w = 2` with distinct petals and a
zoom-out of codimension `1`. -/

/-- A coordinate functional twisted to kill a prescribed vector: in characteristic two
`z ↦ z_q + x_q·z_p` annihilates `x` as soon as `x_p = 1`. -/
def killFun {κ : Type*} [Fintype κ] [DecidableEq κ] (x : F2Vec κ) (p q : κ) :
    F2Vec κ →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj q) + (x q) • (LinearMap.proj p)

theorem killFun_apply {κ : Type*} [Fintype κ] [DecidableEq κ] (x : F2Vec κ) (p q : κ)
    (z : F2Vec κ) : killFun x p q z = z q + x q * z p := by simp [killFun]

theorem killFun_self {κ : Type*} [Fintype κ] [DecidableEq κ] {x : F2Vec κ} {p : κ}
    (hp : x p = 1) (q : κ) : killFun x p q x = 0 := by
  rw [killFun_apply, hp, mul_one]
  exact CharTwo.add_self_eq_zero (x q)

theorem killFun_stdBasis {κ : Type*} [Fintype κ] [DecidableEq κ] (x : F2Vec κ) {p q r : κ}
    (hrp : r ≠ p) : killFun x p q (stdBasis r) = if q = r then 1 else 0 := by
  rw [killFun_apply, stdBasis_apply, stdBasis_apply,
    if_neg (fun h : p = r => hrp h.symm), mul_zero, add_zero]

/-- The value of a twisted coordinate functional on the combination used for surjectivity. -/
theorem killFun_comb {κ : Type*} [Fintype κ] [DecidableEq κ] (x : F2Vec κ) {p q0 q1 q2 q : κ}
    (h0 : q0 ≠ p) (h1 : q1 ≠ p) (h2 : q2 ≠ p) (y0 y1 y2 : ZMod 2) :
    killFun x p q (y0 • stdBasis q0 + (y1 • stdBasis q1 + y2 • stdBasis q2))
      = (if q = q0 then y0 else 0) + ((if q = q1 then y1 else 0) + (if q = q2 then y2 else 0)) := by
  rw [map_add, map_add, map_smul, map_smul, map_smul, killFun_stdBasis x h0,
    killFun_stdBasis x h1, killFun_stdBasis x h2]
  by_cases a0 : q = q0 <;> by_cases a1 : q = q1 <;> by_cases a2 : q = q2 <;> simp [a0, a1, a2]

/-- Rank-nullity for a surjective linear map `g : V → M`: `dim ker g + dim M = dim V`. -/
theorem finrank_ker_add_of_surj {V M : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] [AddCommGroup M] [Module (ZMod 2) M]
    (g : V →ₗ[ZMod 2] M) (hg : LinearMap.range g = ⊤) :
    Module.finrank (ZMod 2) ↥(LinearMap.ker g) + Module.finrank (ZMod 2) M
      = Module.finrank (ZMod 2) V := by
  have h := LinearMap.finrank_range_add_finrank_ker g
  rw [hg, finrank_top] at h
  omega

/-- **A two-petal sunflower inside a proper common zoom-out, through a prescribed line.**
In ambient dimension at least four a nonzero `x` lies in two subspaces `W₀, W₁` of codimension
`2` whose intersection has codimension `3`, both inside a `W` of codimension `1`; so
`codim_W(W₀ ∩ W₁) = 2 = 2·codim_W(W_i)` — a sunflower with `W ≠ ⊤`.

Pick a coordinate `p` with `x_p = 1` and three further coordinates `q₀, q₁, q₂`.  In
characteristic two `killFun x p q_k` annihilates `x`, and the three are jointly onto `𝔽₂³`
because `killFun x p q_k` sends `e_{q_l}` to `δ_{kl}`.  Take `W = ker f₀`,
`W₀ = ker f₀ ⊓ ker f₁`, `W₁ = ker f₀ ⊓ ker f₂`. -/
theorem exists_petal_sunflower {κ : Type*} [Fintype κ] [DecidableEq κ]
    {x : F2Vec κ} (hx : x ≠ 0) (hcard : 4 ≤ Fintype.card κ) :
    ∃ W W₀ W₁ : Submodule (ZMod 2) (F2Vec κ),
      x ∈ W₀ ∧ x ∈ W₁ ∧ W₀ ≤ W ∧ W₁ ≤ W ∧
      Module.finrank (ZMod 2) ↥W + 1 = Module.finrank (ZMod 2) (F2Vec κ) ∧
      Module.finrank (ZMod 2) ↥W₀ + 2 = Module.finrank (ZMod 2) (F2Vec κ) ∧
      Module.finrank (ZMod 2) ↥W₁ + 2 = Module.finrank (ZMod 2) (F2Vec κ) ∧
      Module.finrank (ZMod 2) ↥(W₀ ⊓ W₁) + 3 = Module.finrank (ZMod 2) (F2Vec κ) := by
  classical
  obtain ⟨p, hp0⟩ : ∃ p, x p ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hx (funext hcon)
  have hp : x p = 1 := by
    have hall : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact hall _ hp0
  obtain ⟨q0, q1, q2, hq0, hq1, hq2, h01, h02, h12⟩ :
      ∃ a b c, a ∈ Finset.univ.erase p ∧ b ∈ Finset.univ.erase p ∧ c ∈ Finset.univ.erase p ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    refine Finset.two_lt_card_iff.1 ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
    omega
  have h0 : q0 ≠ p := Finset.ne_of_mem_erase hq0
  have h1 : q1 ≠ p := Finset.ne_of_mem_erase hq1
  have h2 : q2 ≠ p := Finset.ne_of_mem_erase hq2
  have hs1 : LinearMap.range (killFun x p q0) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y => ?_
    refine ⟨y • stdBasis q0 + ((0 : ZMod 2) • stdBasis q1 + (0 : ZMod 2) • stdBasis q2), ?_⟩
    rw [killFun_comb x h0 h1 h2, if_pos rfl, if_neg h01, if_neg h02]
    simp
  have hs2 : LinearMap.range ((killFun x p q0).prod (killFun x p q1)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y => ?_
    refine ⟨y.1 • stdBasis q0 + (y.2 • stdBasis q1 + (0 : ZMod 2) • stdBasis q2), ?_⟩
    refine Prod.ext ?_ ?_
    · show killFun x p q0 (y.1 • stdBasis q0 + (y.2 • stdBasis q1 + (0 : ZMod 2) • stdBasis q2))
          = y.1
      rw [killFun_comb x h0 h1 h2, if_pos rfl, if_neg h01, if_neg h02]; simp
    · show killFun x p q1 (y.1 • stdBasis q0 + (y.2 • stdBasis q1 + (0 : ZMod 2) • stdBasis q2))
          = y.2
      rw [killFun_comb x h0 h1 h2, if_pos rfl, if_neg (Ne.symm h01), if_neg h12]; simp
  have hs2' : LinearMap.range ((killFun x p q0).prod (killFun x p q2)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y => ?_
    refine ⟨y.1 • stdBasis q0 + ((0 : ZMod 2) • stdBasis q1 + y.2 • stdBasis q2), ?_⟩
    refine Prod.ext ?_ ?_
    · show killFun x p q0 (y.1 • stdBasis q0 + ((0 : ZMod 2) • stdBasis q1 + y.2 • stdBasis q2))
          = y.1
      rw [killFun_comb x h0 h1 h2, if_pos rfl, if_neg h01, if_neg h02]; simp
    · show killFun x p q2 (y.1 • stdBasis q0 + ((0 : ZMod 2) • stdBasis q1 + y.2 • stdBasis q2))
          = y.2
      rw [killFun_comb x h0 h1 h2, if_pos rfl, if_neg (Ne.symm h02), if_neg (Ne.symm h12)]; simp
  have hs3 : LinearMap.range
      ((killFun x p q0).prod ((killFun x p q1).prod (killFun x p q2))) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y => ?_
    refine ⟨y.1 • stdBasis q0 + (y.2.1 • stdBasis q1 + y.2.2 • stdBasis q2), ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show killFun x p q0 (y.1 • stdBasis q0 + (y.2.1 • stdBasis q1 + y.2.2 • stdBasis q2)) = y.1
      rw [killFun_comb x h0 h1 h2, if_pos rfl, if_neg h01, if_neg h02]; simp
    · show killFun x p q1 (y.1 • stdBasis q0 + (y.2.1 • stdBasis q1 + y.2.2 • stdBasis q2)) = y.2.1
      rw [killFun_comb x h0 h1 h2, if_pos rfl, if_neg (Ne.symm h01), if_neg h12]; simp
    · show killFun x p q2 (y.1 • stdBasis q0 + (y.2.1 • stdBasis q1 + y.2.2 • stdBasis q2)) = y.2.2
      rw [killFun_comb x h0 h1 h2, if_pos rfl, if_neg (Ne.symm h02), if_neg (Ne.symm h12)]; simp
  refine ⟨LinearMap.ker (killFun x p q0),
    LinearMap.ker (killFun x p q0) ⊓ LinearMap.ker (killFun x p q1),
    LinearMap.ker (killFun x p q0) ⊓ LinearMap.ker (killFun x p q2),
    ⟨killFun_self hp q0, killFun_self hp q1⟩, ⟨killFun_self hp q0, killFun_self hp q2⟩,
    inf_le_left, inf_le_left, ?_, ?_, ?_, ?_⟩
  · simpa using finrank_ker_add_of_surj _ hs1
  · have h := finrank_ker_add_of_surj _ hs2
    rw [LinearMap.ker_prod] at h
    simpa using h
  · have h := finrank_ker_add_of_surj _ hs2'
    rw [LinearMap.ker_prod] at h
    simpa using h
  · have hlat : (LinearMap.ker (killFun x p q0) ⊓ LinearMap.ker (killFun x p q1))
        ⊓ (LinearMap.ker (killFun x p q0) ⊓ LinearMap.ker (killFun x p q2))
        = LinearMap.ker ((killFun x p q0).prod ((killFun x p q1).prod (killFun x p q2))) := by
      rw [LinearMap.ker_prod, LinearMap.ker_prod]
      ext z
      simp only [Submodule.mem_inf]
      tauto
    rw [hlat]
    simpa using finrank_ker_add_of_surj _ hs3

/-- **`ShadowSamplerParams` is inhabited non-degenerately.**  Same parameters as
`shadowSamplerParams_witness` except `w = 2`, with the petals `W_0 ≠ W_1` of codimension `2` in
`𝒱(ℰ')` meeting in codimension `3`, inside a common zoom-out `W ≠ 𝒱(ℰ')` of codimension `1`.

So `codim_W W_i = 1` and `codim_W(W_0 ∩ W_1) = 2 = 2·codim_W W_i`: `Ws_inter_codim` is a nontrivial
sunflower condition here, and the case `c = codim_{𝒱(ℰ')} W > 0` — excluded by the absolute form
of the field (see `Ws_inter_codim`) and handled by `shadow_codim_pow_eq` — is the one exercised.
`ε ≤ 1/10` still holds for every `w' ≤ 2w + 1 = 5`. -/
theorem shadowSamplerParams_witness_nondegenerate :
    ∃ (cs : ℕ → Fin 3) (Q Q' W : Submodule (ZMod 2) (F2Vec (Fin 3 × Fin 60 × Fin 60)))
      (Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin 3 × Fin 60 × Fin 60)))
      (pre : ℕ → F2Vec (Fin 3 × Fin 60 × Fin 60)),
      Ws 0 ≠ Ws 1 ∧ W ≠ packetSpace (fun _ => (Finset.univ : Finset (Fin 60))) ∧
      ShadowSamplerParams cs (fun _ => (Finset.univ : Finset (Fin 60))) 1 16 0 1 2 2 2
        Q Q' W Ws pre := by
  classical
  set Es : Fin 3 → Finset (Fin 60) := fun _ => Finset.univ with hEs
  set cs : ℕ → Fin 3 := fun i => if i = 0 then 0 else 1 with hcs
  have hpool : critPool cs 2 = ({0, 1} : Finset (Fin 3)) := by decide
  obtain ⟨Q, hQ, hQcrit⟩ := exists_codeAt_critOne_of_mem (J := ({0, 1} : Finset (Fin 3))) (Es := Es)
    (R := 64) (d := 1) ⟨0, by decide⟩ (by decide) (fun _ => by simp [hEs]) one_pos (by norm_num)
    (by rw [show satMult 64 1 = 32 from rfl]; norm_num)
    (fun c _ => by rw [show satMass 64 1 = 32 from rfl]; simp [hEs])
    (by
      rw [epsExt, deltaSat, show satMult 64 1 = 32 from rfl, show satMass 64 1 = 32 from rfl]
      simp only [hEs, Finset.card_univ, Fintype.card_fin, Nat.sub_zero]
      norm_num)
  have hQrank : Module.finrank (ZMod 2) Q = 1 :=
    CodeAt.finrank_eq ⟨0, by decide⟩ (by rw [show satMult 64 1 = 32 from rfl]; norm_num) one_pos hQ
  have hQne : Q ≠ ⊥ := by
    intro h
    rw [h] at hQrank
    simp at hQrank
  obtain ⟨x, hxQ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQne
  have hspanx : Submodule.span (ZMod 2) {x} = Q := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (by simpa using hxQ)) ?_
    rw [finrank_span_singleton hx0, hQrank]
  -- with every block the whole of `ι`, the packet space is everything
  have hpacket : packetSpace Es = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    rw [packetSpace, mem_coordSubspace_iff]
    intro i hi
    exact absurd (mem_packetIndex.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩) hi
  have hrankP : Module.finrank (ZMod 2) (packetSpace Es)
      = Module.finrank (ZMod 2) (F2Vec (Fin 3 × Fin 60 × Fin 60)) := by
    rw [hpacket, finrank_top]
  obtain ⟨W, W₀, W₁, hxW₀, hxW₁, hW₀W, hW₁W, hWr, hW₀r, hW₁r, hIr⟩ :=
    exists_petal_sunflower (x := x) hx0 (by simp)
  set Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin 3 × Fin 60 × Fin 60)) :=
    fun i => if i = 0 then W₀ else W₁ with hWsdef
  have hWs0 : Ws 0 = W₀ := by rw [hWsdef]; simp
  have hWs1 : Ws 1 = W₁ := by rw [hWsdef]; simp
  have hQpacket : Q ≤ packetSpace Es := CodeAt.le_packetSpace hQ
  have hQW₀ : Q ≤ W₀ := by rw [← hspanx]; exact Submodule.span_le.2 (by simpa using hxW₀)
  have hQW₁ : Q ≤ W₁ := by rw [← hspanx]; exact Submodule.span_le.2 (by simpa using hxW₁)
  refine ⟨cs, Q, Q, W, Ws, fun i => if i = 0 then x else 0, ?_, ?_, ?_⟩
  · rw [hWs0, hWs1]
    intro hEq
    rw [hEq, inf_idem] at hIr
    omega
  · rw [hrankP.symm.trans rfl] at hWr
    intro hEq
    rw [hEq, hrankP] at hWr
    omega
  refine
    { dim_eq := rfl
      b_le_one := Nat.zero_le 1
      upper_le := le_rfl
      prefix_lt := one_lt_two
      finrank_Q' := hQrank
      finrank_Q := hQrank
      Q'_le_Q := le_rfl
      pre_span := ?_
      pre_mem_W := ?_
      pre_indep := ?_
      Es_nonempty := fun _ => by simp [hEs]
      Es_card_eq := fun _ _ _ _ => rfl
      pool_ne_univ := by rw [hpool]; decide
      cs_inj := ?_
      codeAt_crit := fun i hi => by
        rw [show shadowTotalMass 1 16 = 64 from rfl]
        refine hQcrit (cs i) ?_
        simp only [Finset.mem_range] at hi
        interval_cases i <;> simp [hcs]
      mass_dvd := by rw [show shadowTotalMass 1 16 = 64 from rfl]; norm_num
      codim_le_mult := by
        rw [show shadowTotalMass 1 16 = 64 from rfl, show satMult 64 (2 + 0) = 16 from rfl]
        norm_num
      mass_le_card := fun c => by
        rw [show shadowTotalMass 1 16 = 64 from rfl, show satMass 64 (2 + 0) = 48 from rfl]
        simp [hEs]
      eps_small := ?_
      Ws_le_W := ?_
      Ws_le_packet := fun i _ => by rw [hpacket]; exact le_top
      Q_le_Ws := ?_
      Ws_codim := ?_
      Ws_inter_codim := ?_
      W_le_packet := by rw [hpacket]; exact le_top }
  · rw [show ((fun i => if i = 0 then x else 0) '' {i : ℕ | i < 1}) = {x} from by
      ext z; simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi, hz⟩ => by rw [← hz, if_pos (by omega : i = 0)],
        fun hz => ⟨0, by omega, by simpa using hz.symm⟩⟩]
    exact hspanx
  · intro j hj
    rw [if_pos (by omega : j = 0)]
    exact hW₀W hxW₀
  · rw [linearIndependent_subsingleton_index_iff]
    intro i
    have hi0 : (i : ℕ) = 0 := by omega
    simpa [hi0] using hx0
  · intro i hi j hj hij
    simp only [Finset.mem_range] at hi hj
    interval_cases i <;> interval_cases j <;> simp_all [hcs]
  · intro i _ e w' he1 he2 hw'
    rw [show shadowTotalMass 1 16 = 64 from rfl] at *
    have he : e = 2 := by omega
    subst he
    rw [epsExt, deltaSat, show satMult 64 2 = 16 from rfl, show satMass 64 2 = 48 from rfl]
    simp only [hEs, Finset.card_univ, Fintype.card_fin, Finset.sum_singleton,
      show (2 : ℕ) - (1 + 0) = 1 from rfl]
    exact shadowWitness_eps_le (by omega)
  · intro i hi
    simp only [Finset.mem_range] at hi
    interval_cases i
    · rw [hWs0]; exact hW₀W
    · rw [hWs1]; exact hW₁W
  · intro i hi
    simp only [Finset.mem_range] at hi
    interval_cases i
    · rw [hWs0]; exact hQW₀
    · rw [hWs1]; exact hQW₁
  · intro i hi
    simp only [Finset.mem_range] at hi
    rw [hrankP]
    interval_cases i
    · rw [hWs0]; exact hW₀r
    · rw [hWs1]; exact hW₁r
  · intro i hi j hj hij
    simp only [Finset.mem_range] at hi hj
    interval_cases i <;> interval_cases j
    · exact absurd rfl hij
    · rw [hWs0, hWs1]; omega
    · rw [hWs0, hWs1, inf_comm]; omega
    · exact absurd rfl hij


/-- The pinned row sampler has a nonempty sample space as soon as the pinned prefix lies in the
zoom-out: pad the prefix with zeros.  Without `hpreW` the space is empty and every `finsetProb`
over it is `0` by convention, which would make S1 and S2 fail. -/
theorem rowSampleFinset_nonempty (D q' : ℕ) (pre : ℕ → F2Vec (Fin t × ι × ι))
    {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hpreW : ∀ j < q', pre j ∈ W) :
    (rowSampleFinset D q' pre W).Nonempty := by
  classical
  refine ⟨fun i => if (i : ℕ) < q' then pre (i : ℕ) else 0, ?_⟩
  simp only [rowSampleFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun i => ?_, fun i hi => by simp [hi]⟩
  by_cases hi : (i : ℕ) < q'
  · simpa [hi] using hpreW _ hi
  · simp [hi]

/-- The number of petals `m = ⌈1/p⌉` of Section 10. -/
def shadowPetals (p : ℝ) : ℕ := ⌈(1 : ℝ) / p⌉₊

/-- `1 ≤ m p ≤ 2` for `m = ⌈1/p⌉` and `0 < p ≤ 1`. -/
theorem shadowPetals_mul_bounds {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    1 ≤ (shadowPetals p : ℝ) * p ∧ (shadowPetals p : ℝ) * p ≤ 2 := by
  have hceil : (1 : ℝ) / p ≤ (shadowPetals p : ℝ) := Nat.le_ceil _
  have hceil' : (shadowPetals p : ℝ) < (1 : ℝ) / p + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  constructor
  · have hmul : (1 / p) * p ≤ (shadowPetals p : ℝ) * p :=
      mul_le_mul_of_nonneg_right hceil hp.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hp)] at hmul
  · have h1 : (shadowPetals p : ℝ) * p ≤ ((1 : ℝ) / p + 1) * p :=
      mul_le_mul_of_nonneg_right hceil'.le hp.le
    have h2 : ((1 : ℝ) / p + 1) * p = 1 + p := by field_simp
    linarith

/-! ### Positivity of the upper-shadow event

The prefix-membership field prevents an empty row sample space. Theorem 4.1's parameter
conditions supply an upper code in each petal. Together these give `P(A_i) > 0` under
`ShadowSamplerParams`. -/

section Nonvacuous

variable {cs : ℕ → Fin t} {Es : Fin t → Finset ι} {ℓ s b q' D w M : ℕ}
  {Q Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
  {Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {pre : ℕ → F2Vec (Fin t × ι × ι)}

/-- Positive probability from one witness. -/
theorem finsetProb_pos {α : Type*} {S : Finset α} {E : α → Prop} {x : α} (hx : x ∈ S)
    (hEx : E x) : 0 < finsetProb S E := by
  classical
  rw [finsetProb_apply]
  have h1 : 0 < (S.filter E).card := Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, hEx⟩⟩
  have h2 : 0 < S.card := Finset.card_pos.2 ⟨x, hx⟩
  positivity

/-- **Section 5, read backwards.**  An upper code space `K ⊇ Q` of dimension
`D + b` is `H + Q` for a shadow member `H`, *and* `H` is spanned by a legal row tuple of the
sampler of Equation (9.2).

Construction: extend the pinned basis of `Q*` to a basis of `Q` (`b` more vectors), then to a
basis of `K` (`D - q*` more), and delete the `b` middle vectors.  Modularity
(`Submodule.sup_inf_assoc_of_le`) together with `LinearIndependent.disjoint_span_image` gives
`H ∩ Q = Q*` exactly — which is why §5 calls the shadow event the *exact* saturated-code condition
on the augmented tuple rather than an approximation. -/
theorem exists_rows_span_shadow
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hKrank : Module.finrank (ZMod 2) K = D + b) (hQK : Q ≤ K) :
    ∃ r : Fin D → F2Vec (Fin t × ι × ι),
      (∀ i, r i ∈ K) ∧ (∀ i : Fin D, (i : ℕ) < q' → r i = pre (i : ℕ)) ∧
        Submodule.span (ZMod 2) (Set.range r) ⊓ Q = Q' ∧
        Submodule.span (ZMod 2) (Set.range r) ⊔ Q = K ∧
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range r)) = D := by
  classical
  have hq'D := hpar.prefix_lt
  -- the pinned prefix, as a family of vectors of `Q*`
  have hpreQ' : ∀ i : Fin q', pre (i : ℕ) ∈ Q' := fun i => by
    rw [← hpar.pre_span]
    exact Submodule.subset_span ⟨(i : ℕ), i.2, rfl⟩
  -- (1) extend it to an ordered basis of `Q`
  obtain ⟨u, hu, huQ, hupre⟩ := exists_fin_extend (m := q') (n := q' + b) (W := Q)
    (Nat.le_add_right _ _) (le_of_eq hpar.finrank_Q.symm) (fun i : Fin q' => pre (i : ℕ))
    hpar.pre_indep (fun i => hpar.Q'_le_Q (hpreQ' i))
  have huspan : Submodule.span (ZMod 2) (Set.range u) = Q := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact huQ i)) ?_
    rw [finrank_span_eq_card hu, hpar.finrank_Q]
    simp
  -- (2) extend that to an ordered basis of `K`
  obtain ⟨ww, hww, hwwK, hwwu⟩ := exists_fin_extend (m := q' + b) (n := D + b) (W := K)
    (by omega) (le_of_eq hKrank.symm) u hu (fun i => hQK (huQ i))
  have hwwspan : Submodule.span (ZMod 2) (Set.range ww) = K := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hwwK i)) ?_
    rw [finrank_span_eq_card hww, hKrank]
    simp
  have hkey : ∀ (n : ℕ) (hn : n < q' + b) (hn' : n < D + b),
      ww ⟨n, hn'⟩ = u ⟨n, hn⟩ := by
    intro n hn hn'
    rw [← hwwu ⟨n, hn⟩]
    exact congrArg ww (Fin.ext rfl)
  have hkeypre : ∀ (n : ℕ) (hn : n < q') (hn' : n < D + b), ww ⟨n, hn'⟩ = pre n := by
    intro n hn hn'
    rw [hkey n (by omega) hn']
    exact hupre ⟨n, hn⟩
  -- the index map that deletes the `b` directions of `Q/Q*`
  set φ : Fin D → Fin (D + b) := fun j =>
    if (j : ℕ) < q' then ⟨(j : ℕ), by omega⟩ else ⟨(j : ℕ) + b, by omega⟩ with hφ
  have hφval : ∀ j : Fin D, ((φ j : ℕ) = (j : ℕ) ∧ (j : ℕ) < q') ∨
      ((φ j : ℕ) = (j : ℕ) + b ∧ ¬ (j : ℕ) < q') := by
    intro j
    by_cases hj : (j : ℕ) < q'
    · exact Or.inl ⟨by simp [hφ, hj], hj⟩
    · exact Or.inr ⟨by simp [hφ, hj], hj⟩
  have hφinj : Function.Injective φ := by
    intro j₁ j₂ h
    rcases hφval j₁ with ⟨hv₁, hlt₁⟩ | ⟨hv₁, hlt₁⟩ <;>
      rcases hφval j₂ with ⟨hv₂, hlt₂⟩ | ⟨hv₂, hlt₂⟩ <;>
      · have := congrArg Fin.val h
        exact Fin.ext (by omega)
  set A : Set (Fin (D + b)) := {k | (k : ℕ) < q'} with hA
  set B : Set (Fin (D + b)) := {k | q' + b ≤ (k : ℕ)} with hB
  set T : Set (Fin (D + b)) := {k | (k : ℕ) < q' + b} with hT
  have hrange : Set.range φ = A ∪ B := by
    ext k
    simp only [Set.mem_range, Set.mem_union, hA, hB, Set.mem_setOf_eq]
    constructor
    · rintro ⟨j, rfl⟩
      rcases hφval j with ⟨hv, hlt⟩ | ⟨hv, hlt⟩
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · rintro (hk | hk)
      · refine ⟨(⟨(k : ℕ), by omega⟩ : Fin D), Fin.ext ?_⟩
        rcases hφval (⟨(k : ℕ), by omega⟩ : Fin D) with ⟨hv, -⟩ | ⟨-, hlt⟩
        · simpa using hv
        · exact absurd hk (by simpa using hlt)
      · refine ⟨(⟨(k : ℕ) - b, by omega⟩ : Fin D), Fin.ext ?_⟩
        rcases hφval (⟨(k : ℕ) - b, by omega⟩ : Fin D) with ⟨-, hlt⟩ | ⟨hv, -⟩
        · simp only at hlt; omega
        · simp only at hv; omega
  -- the three spans
  have hwwA : Submodule.span (ZMod 2) (ww '' A) = Q' := by
    rw [← hpar.pre_span]
    congr 1
    ext z
    simp only [Set.mem_image, hA, Set.mem_setOf_eq]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(k : ℕ), hk, (hkeypre (k : ℕ) hk k.2).symm⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨(⟨n, by omega⟩ : Fin (D + b)), by simpa using hn, hkeypre n hn (by omega)⟩
  have hwwT : Submodule.span (ZMod 2) (ww '' T) = Q := by
    rw [← huspan]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_range, hT, Set.mem_setOf_eq]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨(k : ℕ), hk⟩, (hkey (k : ℕ) hk k.2).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.castLE (by omega) j, by simpa using j.2, hwwu j⟩
  refine ⟨ww ∘ φ, fun i => hwwK _, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 : φ i = (⟨(i : ℕ), by omega⟩ : Fin (D + b)) := by
      apply Fin.ext
      simp [hφ, hi]
    simp only [Function.comp_apply, h1]
    exact hkeypre (i : ℕ) hi (by omega)
  all_goals
    have hspanr : Submodule.span (ZMod 2) (Set.range (ww ∘ φ))
        = Q' ⊔ Submodule.span (ZMod 2) (ww '' B) := by
      rw [Set.range_comp, hrange, Set.image_union, Submodule.span_union, hwwA]
    have hBT : Disjoint B T := by
      rw [Set.disjoint_left]
      intro k hk hk'
      simp only [hB, hT, Set.mem_setOf_eq] at hk hk'
      omega
  · -- `H ∩ Q = Q*`
    rw [hspanr, sup_inf_assoc_of_le _ hpar.Q'_le_Q, ← hwwT,
      (hww.disjoint_span_image hBT).eq_bot, sup_bot_eq]
  · -- `H + Q = K`
    rw [hspanr, sup_assoc, ← hwwT, ← Submodule.span_union, ← Set.image_union,
      show B ∪ T = Set.univ from by
        ext k; simp only [hB, hT, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]; omega,
      Set.image_univ, hwwspan, sup_eq_right.2 (le_trans hpar.Q'_le_Q hQK)]
  · -- `dim H = D`
    rw [finrank_span_eq_card (hww.comp φ hφinj)]
    simp

/-- **The nonemptiness half of S1.**  Under `ShadowSamplerParams` the event `A_i`
has positive probability under the row sampler of Equation (9.2), as S1's conclusion
`∃ p > 0, p/4 ≤ P(A_i)` requires. -/
theorem prob_shadowUpperEvent_pos
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i : ℕ} (hi : i ∈ Finset.range M) :
    0 < finsetProb (rowSampleFinset D q' pre W) (shadowUpperEvent cs Es ℓ s b Q Q' Ws i) := by
  classical
  obtain ⟨K, hK, hQK, hKW⟩ := hpar.exists_upper_code hi
  have hKrank : Module.finrank (ZMod 2) K = D + b :=
    CodeAt.finrank_eq ⟨cs i, Finset.mem_singleton_self _⟩ hpar.pos_mult
      (by have := hpar.prefix_lt; omega) hK
  obtain ⟨r, hrK, hrpre, hinf, hsup, hrank⟩ := exists_rows_span_shadow hpar hKrank hQK
  have hrW : ∀ j, r j ∈ W :=
    fun j => hpar.Ws_le_W i hi (hKW (hrK j))
  have hspanK : Submodule.span (ZMod 2) (Set.range r) ≤ K :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hrK j)
  refine finsetProb_pos (x := r) ?_ ?_
  · simp only [rowSampleFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hrW, hrpre⟩
  · rw [shadowUpperEvent, mem_shadowFinset, pairSpan_eq_span_range]
    refine ⟨le_trans hspanK (le_trans hKW (hpar.Ws_le_packet i hi)),
      le_trans hspanK hKW, hrank, hinf, ?_⟩
    rw [hsup, shadowScale_eq_satMult ℓ D b s hpar.upper_le]
    exact hK

end Nonvacuous

/-- The uniform `ℓ`-dimensional locations between `Q*` and `W`, on which the residual global list
of Section 10 is defined. -/
def midFinset {X : Type*} [AddCommGroup X] [Module (ZMod 2) X] [Finite X]
    (ℓ : ℕ) (Q' W : Submodule (ZMod 2) X) : Finset (Submodule (ZMod 2) X) := by
  classical
  let : Fintype (Submodule (ZMod 2) X) := Fintype.ofFinite _
  exact Finset.univ.filter fun L =>
    Q' ≤ L ∧ L ≤ W ∧ Module.finrank (ZMod 2) L = ℓ

/-! ### Transvection counting for Equation (10.1)

The counting input to the pinned Grassmann collision bound of Section 10, Equation (10.1).
Everything here is elementary finite counting over `𝔽₂` in an arbitrary finite `𝔽₂`-space; it is
stated separately so that the shadow version of Section 9 can reuse it. -/

section Transvection

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

/-- The transvection `x ↦ x + ψ(x)·v` attached to a functional `ψ` and a vector `v`.  For
`ψ v = 0` it is an involution of `V` fixing `ker ψ` pointwise; this is the group used to move the
`ℓ`-spaces of Equation (10.1) around. -/
def dualTransvection (ψ : V →ₗ[ZMod 2] ZMod 2) (v : V) : V →ₗ[ZMod 2] V :=
  LinearMap.id + (LinearMap.toSpanSingleton (ZMod 2) V v).comp ψ

omit [Fintype V] [DecidableEq V] in
@[simp] theorem dualTransvection_apply (ψ : V →ₗ[ZMod 2] ZMod 2) (v x : V) :
    dualTransvection ψ v x = x + ψ x • v := rfl

omit [Fintype V] [DecidableEq V] in
/-- With `ψ v = 0` the transvection is an involution (characteristic two). -/
theorem dualTransvection_involutive (ψ : V →ₗ[ZMod 2] ZMod 2) {v : V} (hv : ψ v = 0) (x : V) :
    dualTransvection ψ v (dualTransvection ψ v x) = x := by
  have h1 : ψ (dualTransvection ψ v x) = ψ x := by simp [hv]
  rw [dualTransvection_apply ψ v (dualTransvection ψ v x), h1, dualTransvection_apply, add_assoc,
    ← add_smul]
  have h2 : ψ x + ψ x = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  rw [h2, zero_smul, add_zero]

/-- The transvection as a linear equivalence. -/
def dualTransvectionEquiv (ψ : V →ₗ[ZMod 2] ZMod 2) {v : V} (hv : ψ v = 0) : V ≃ₗ[ZMod 2] V :=
  LinearEquiv.ofLinearMap (dualTransvection ψ v) (dualTransvection ψ v)
    (by ext x; exact dualTransvection_involutive ψ hv x)
    (by ext x; exact dualTransvection_involutive ψ hv x)

/-- A transvection preserves dimensions. -/
theorem finrank_map_dualTransvection (ψ : V →ₗ[ZMod 2] ZMod 2) {v : V} (hv : ψ v = 0)
    (L : Submodule (ZMod 2) V) :
    Module.finrank (ZMod 2) (L.map (dualTransvection ψ v)) = Module.finrank (ZMod 2) L := by
  rw [show dualTransvection ψ v = ((dualTransvectionEquiv ψ hv : V →ₗ[ZMod 2] V)) from rfl,
    LinearEquiv.finrank_map_eq]

omit [Fintype V] [DecidableEq V] in
/-- A transvection is an involution on subspaces. -/
theorem map_dualTransvection_map_dualTransvection (ψ : V →ₗ[ZMod 2] ZMod 2) {v : V} (hv : ψ v = 0)
    (L : Submodule (ZMod 2) V) :
    (L.map (dualTransvection ψ v)).map (dualTransvection ψ v) = L := by
  rw [← Submodule.map_comp]
  convert Submodule.map_id L using 2
  ext x
  exact dualTransvection_involutive ψ hv x

omit [DecidableEq V] in
/-- The annihilator of a subspace `S` has `2^{dim V - dim S}` elements, in the form
`|Ann S| · 2^{dim S} = 2^{dim V}` (no truncated subtraction). -/
theorem natCard_annihilator_mul_pow (S : Submodule (ZMod 2) V) :
    Nat.card {ψ : V →ₗ[ZMod 2] ZMod 2 // ∀ x ∈ S, ψ x = 0} * 2 ^ Module.finrank (ZMod 2) S
      = 2 ^ Module.finrank (ZMod 2) V := by
  have h1 : Nat.card {ψ : V →ₗ[ZMod 2] ZMod 2 // ∀ x ∈ S, ψ x = 0}
      = 2 ^ Module.finrank (ZMod 2) S.dualAnnihilator := by
    rw [show {ψ : V →ₗ[ZMod 2] ZMod 2 // ∀ x ∈ S, ψ x = 0} = {ψ // ψ ∈ S.dualAnnihilator} from by
      simp [Submodule.mem_dualAnnihilator]]
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2)]
    simp
  rw [h1, ← pow_add, add_comm, Subspace.finrank_add_finrank_dualAnnihilator_eq]

/-- `natCard_annihilator_mul_pow` in `Finset` form. -/
theorem card_annihilator_mul_pow [Fintype (V →ₗ[ZMod 2] ZMod 2)] (S : Submodule (ZMod 2) V) :
    (Finset.univ.filter (fun ψ : V →ₗ[ZMod 2] ZMod 2 => ∀ x ∈ S, ψ x = 0)).card
        * 2 ^ Module.finrank (ZMod 2) S = 2 ^ Module.finrank (ZMod 2) V := by
  rw [← natCard_annihilator_mul_pow S]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [DecidableEq V] in
/-- Adjoining a vector outside `S` raises the dimension by exactly one. -/
theorem finrank_sup_span_singleton_of_notMem {S : Submodule (ZMod 2) V} {v : V} (hv : v ∉ S) :
    Module.finrank (ZMod 2) ↥(S ⊔ Submodule.span (ZMod 2) {v})
      = Module.finrank (ZMod 2) S + 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ S.zero_mem)
  have hinf : S ⊓ Submodule.span (ZMod 2) {v} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    obtain ⟨hxS, hxv⟩ := hx
    rw [Submodule.mem_span_singleton] at hxv
    obtain ⟨c, rfl⟩ := hxv
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
    · simp
    · exact absurd (by simpa using hxS) hv
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span (ZMod 2) {v})
  rw [hinf, finrank_bot, finrank_span_singleton hv0] at hmod
  omega

/-- **The counting half of Equation (10.1).**  Let `mid` be the collection of `ℓ`-dimensional
subspaces between `Q*` and `W`, and let `u` be a functional vanishing on `Q*` but not on `W`
(witnessed by `v ∈ W` with `u v = 1`).  Then the subspaces of `mid` annihilated by `u` are a
`2^{-(ℓ-q*)}` fraction of `mid`:

`#{L ∈ mid : u|_L = 0} · 2^ℓ ≤ #mid · 2^{q*}`.

The proof is a dual incidence count: the transvections `x ↦ x + ψ(x)v` with `ψ`
annihilating `Q* + ⟨v⟩` act on `mid`, and for every image `M` the fibre of the action map over `M`
is a coset of the annihilator of `M + ⟨v⟩`, hence has at most `2^{dim V - ℓ - 1}` elements, while
the acting group has exactly `2^{dim V - q* - 1}`. -/
theorem card_vanishing_mul_pow_le (ℓ q' : ℕ) (Q' W : Submodule (ZMod 2) V)
    (mid : Finset (Submodule (ZMod 2) V))
    (hmem : ∀ L : Submodule (ZMod 2) V,
      L ∈ mid ↔ (Q' ≤ L ∧ L ≤ W ∧ Module.finrank (ZMod 2) L = ℓ))
    (hq' : Module.finrank (ZMod 2) Q' = q')
    (u : V →ₗ[ZMod 2] ZMod 2) (v : V) (hvW : v ∈ W) (huv : u v = 1)
    (huQ' : ∀ x ∈ Q', u x = 0) :
    (mid.filter (fun L => ∀ x ∈ L, u x = 0)).card * 2 ^ ℓ ≤ mid.card * 2 ^ q' := by
  haveI : Finite (V →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (fun f : V →ₗ[ZMod 2] ZMod 2 => (f : V → ZMod 2)) DFunLike.coe_injective
  haveI : Fintype (V →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  set N := Module.finrank (ZMod 2) V with hN
  set Bad := mid.filter (fun L => ∀ x ∈ L, u x = 0) with hBad
  set A := Finset.univ.filter
    (fun ψ : V →ₗ[ZMod 2] ZMod 2 => ∀ x ∈ Q' ⊔ Submodule.span (ZMod 2) {v}, ψ x = 0) with hA
  have memBad : ∀ L : Submodule (ZMod 2) V,
      L ∈ Bad ↔ (L ∈ mid ∧ ∀ x ∈ L, u x = 0) := by
    intro L; rw [hBad, Finset.mem_filter]
  have memA : ∀ ψ : V →ₗ[ZMod 2] ZMod 2, ψ ∈ A ↔ ((∀ x ∈ Q', ψ x = 0) ∧ ψ v = 0) := by
    intro ψ
    rw [hA]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨fun x hx => h x (Submodule.mem_sup_left hx),
        h v (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))⟩
    · rintro ⟨h1, h2⟩ x hx
      have hle : Q' ⊔ Submodule.span (ZMod 2) {v} ≤ LinearMap.ker ψ := by
        refine sup_le (fun y hy => LinearMap.mem_ker.2 (h1 y hy)) ?_
        rw [Submodule.span_le]
        simpa using h2
      exact hle hx
  have hvQ' : v ∉ Q' := by
    intro h
    have h0 := huQ' v h
    rw [huv] at h0
    exact one_ne_zero h0
  have hAcard : A.card * 2 ^ (q' + 1) = 2 ^ N := by
    have h := card_annihilator_mul_pow (V := V) (Q' ⊔ Submodule.span (ZMod 2) {v})
    rwa [finrank_sup_span_singleton_of_notMem hvQ', hq'] at h
  have hmaps : ∀ p ∈ A ×ˢ Bad, p.2.map (dualTransvection p.1 v) ∈ mid := by
    rintro ⟨ψ, L⟩ hp
    rw [Finset.mem_product] at hp
    obtain ⟨hψ, hL⟩ := hp
    obtain ⟨hψQ, hψv⟩ := (memA ψ).1 hψ
    obtain ⟨hLmid, hLvan⟩ := (memBad L).1 hL
    rw [hmem] at hLmid
    obtain ⟨hQL, hLW, hLrank⟩ := hLmid
    rw [hmem]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      refine Submodule.mem_map.2 ⟨x, hQL hx, ?_⟩
      rw [dualTransvection_apply, hψQ x hx, zero_smul, add_zero]
    · intro y hy
      obtain ⟨z, hzL, rfl⟩ := Submodule.mem_map.1 hy
      rw [dualTransvection_apply]
      exact W.add_mem (hLW hzL) (W.smul_mem _ hvW)
    · rw [finrank_map_dualTransvection _ hψv, hLrank]
  have key : ∀ ψ : V →ₗ[ZMod 2] ZMod 2, ∀ L : Submodule (ZMod 2) V, ψ ∈ A → L ∈ Bad →
      ∀ x ∈ L.map (dualTransvection ψ v), ψ x = u x := by
    intro ψ L hψ hL x hx
    obtain ⟨hψQ, hψv⟩ := (memA ψ).1 hψ
    obtain ⟨-, hLvan⟩ := (memBad L).1 hL
    obtain ⟨y, hyL, rfl⟩ := Submodule.mem_map.1 hx
    rw [dualTransvection_apply, map_add, map_smul, map_add, map_smul, hψv, hLvan y hyL, huv]
    simp
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ M ∈ mid,
      ((A ×ˢ Bad).filter (fun p => p.2.map (dualTransvection p.1 v) = M)).card * 2 ^ (ℓ + 1)
        ≤ 2 ^ N := by
    intro M hM
    rcases Finset.eq_empty_or_nonempty
        ((A ×ˢ Bad).filter (fun p => p.2.map (dualTransvection p.1 v) = M)) with hempty | ⟨p₀, hp₀⟩
    · rw [hempty]; simp
    · rw [Finset.mem_filter, Finset.mem_product] at hp₀
      obtain ⟨⟨hψ₀A, hL₀Bad⟩, hmap₀⟩ := hp₀
      obtain ⟨hψ₀Q, hψ₀v⟩ := (memA p₀.1).1 hψ₀A
      have hM_eq : ∀ x ∈ M, p₀.1 x = u x := by
        rw [← hmap₀]; exact key p₀.1 p₀.2 hψ₀A hL₀Bad
      have hvM : v ∉ M := by
        intro hv
        have h0 := hM_eq v hv
        rw [hψ₀v, huv] at h0
        exact zero_ne_one h0
      have hMrank : Module.finrank (ZMod 2) M = ℓ := by
        have h := hM; rw [hmem] at h; exact h.2.2
      have hrank : Module.finrank (ZMod 2) ↥(M ⊔ Submodule.span (ZMod 2) {v}) = ℓ + 1 := by
        rw [finrank_sup_span_singleton_of_notMem hvM, hMrank]
      have hcard : ((A ×ˢ Bad).filter (fun p => p.2.map (dualTransvection p.1 v) = M)).card
          ≤ (Finset.univ.filter (fun φ : V →ₗ[ZMod 2] ZMod 2 =>
              ∀ x ∈ M ⊔ Submodule.span (ZMod 2) {v}, φ x = 0)).card := by
        refine Finset.card_le_card_of_injOn (fun p => p.1 - p₀.1) ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
          obtain ⟨⟨hpA, hpBad⟩, hpmap⟩ := hp
          obtain ⟨hpQ, hpv⟩ := (memA p.1).1 hpA
          have hpM : ∀ x ∈ M, p.1 x = u x := by
            rw [← hpmap]; exact key p.1 p.2 hpA hpBad
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          intro x hx
          have hle : M ⊔ Submodule.span (ZMod 2) {v} ≤ LinearMap.ker (p.1 - p₀.1) := by
            refine sup_le (fun y hy => ?_) ?_
            · rw [LinearMap.mem_ker, LinearMap.sub_apply, hpM y hy, hM_eq y hy, sub_self]
            · rw [Submodule.span_le]
              intro y hy
              rw [Set.mem_singleton_iff] at hy
              subst hy
              simp [LinearMap.mem_ker, hpv, hψ₀v]
          exact hle hx
        · intro p hp p' hp' heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hp'
          obtain ⟨⟨hpA, hpBad⟩, hpmap⟩ := hp
          obtain ⟨⟨hpA', hpBad'⟩, hpmap'⟩ := hp'
          have h1 : p.1 = p'.1 := by
            have h := heq
            simp only [sub_left_inj] at h
            exact h
          have h2 : p.2 = p'.2 := by
            have e1 : p.2 = M.map (dualTransvection p.1 v) := by
              rw [← hpmap, map_dualTransvection_map_dualTransvection _ ((memA p.1).1 hpA).2]
            have e2 : p'.2 = M.map (dualTransvection p'.1 v) := by
              rw [← hpmap', map_dualTransvection_map_dualTransvection _ ((memA p'.1).1 hpA').2]
            rw [e1, e2, h1]
          exact Prod.ext h1 h2
      calc ((A ×ˢ Bad).filter (fun p => p.2.map (dualTransvection p.1 v) = M)).card * 2 ^ (ℓ + 1)
          ≤ (Finset.univ.filter (fun φ : V →ₗ[ZMod 2] ZMod 2 =>
              ∀ x ∈ M ⊔ Submodule.span (ZMod 2) {v}, φ x = 0)).card * 2 ^ (ℓ + 1) :=
            Nat.mul_le_mul_right _ hcard
        _ = 2 ^ N := by rw [← hrank]; exact card_annihilator_mul_pow _
  have hle : (A ×ˢ Bad).card * 2 ^ (ℓ + 1) ≤ mid.card * 2 ^ N := by
    rw [hsum, Finset.sum_mul]
    calc ∑ M ∈ mid,
          ((A ×ˢ Bad).filter (fun p => p.2.map (dualTransvection p.1 v) = M)).card * 2 ^ (ℓ + 1)
        ≤ ∑ _M ∈ mid, 2 ^ N := Finset.sum_le_sum hfib
      _ = mid.card * 2 ^ N := by rw [Finset.sum_const, smul_eq_mul]
  rw [Finset.card_product] at hle
  have key2 : 2 ^ N * (Bad.card * 2 ^ (ℓ + 1)) ≤ 2 ^ N * (mid.card * 2 ^ (q' + 1)) := by
    calc 2 ^ N * (Bad.card * 2 ^ (ℓ + 1))
        = (A.card * 2 ^ (q' + 1)) * (Bad.card * 2 ^ (ℓ + 1)) := by rw [hAcard]
      _ = (A.card * Bad.card * 2 ^ (ℓ + 1)) * 2 ^ (q' + 1) := by ring
      _ ≤ (mid.card * 2 ^ N) * 2 ^ (q' + 1) := Nat.mul_le_mul_right _ hle
      _ = 2 ^ N * (mid.card * 2 ^ (q' + 1)) := by ring
  have key3 := Nat.le_of_mul_le_mul_left key2 (Nat.two_pow_pos N)
  have hfinal : (Bad.card * 2 ^ ℓ) * 2 ≤ (mid.card * 2 ^ q') * 2 := by
    simpa [pow_succ, mul_assoc] using key3
  exact Nat.le_of_mul_le_mul_right hfinal (by norm_num)

end Transvection

/-- **Equation (10.1)** (Section 10, the pinned Grassmann collision bound), in the form used by
`residualList_card_le`: two *distinct* global functionals on `W` agree on a uniform `ℓ`-space
between `Q*` and `W` with probability at most `ξ = 2^{-(ℓ-q*)}`.

Let `u` be an ambient extension of `g - g' ≠ 0`.  If `u|_{Q*} ≠ 0` the collision is impossible;
otherwise the transvection count `card_vanishing_mul_pow_le` gives
`#{L : u|_L = 0} · 2^ℓ ≤ #mid · 2^{q*}`. -/
theorem prob_collide_le (ℓ q' : ℕ) (Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (hq' : Module.finrank (ZMod 2) Q' = q') (_hQ'W : Q' ≤ W)
    (g g' : W →ₗ[ZMod 2] ZMod 2) (hne : g ≠ g') :
    finsetProb (midFinset ℓ Q' W)
        (fun L => ∀ x : W, (x : F2Vec (Fin t × ι × ι)) ∈ L → g x = g' x)
      ≤ (1 / 2 : ℝ) ^ (ℓ - q') := by
  classical
  obtain ⟨u, hu⟩ := LinearMap.exists_extend (g - g')
  have huW : ∀ x : W, u (x : F2Vec (Fin t × ι × ι)) = g x - g' x := by
    intro x
    have h := LinearMap.congr_fun hu x
    simpa using h
  have hmem : ∀ L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)),
      L ∈ midFinset ℓ Q' W ↔ (Q' ≤ L ∧ L ≤ W ∧ Module.finrank (ZMod 2) L = ℓ) := by
    intro L; simp [midFinset]
  have hevent : finsetProb (midFinset ℓ Q' W)
      (fun L => ∀ x : W, (x : F2Vec (Fin t × ι × ι)) ∈ L → g x = g' x)
      ≤ finsetProb (midFinset ℓ Q' W) (fun L => ∀ x ∈ L, u x = 0) := by
    refine finsetProb_mono _ fun L hL h => ?_
    have hLW : L ≤ W := ((hmem L).1 hL).2.1
    intro x hx
    have hxW : x ∈ W := hLW hx
    have hgx := h ⟨x, hxW⟩ hx
    rw [huW ⟨x, hxW⟩, hgx, sub_self]
  refine le_trans hevent ?_
  by_cases hQvan : ∀ x ∈ Q', u x = 0
  · by_cases hqℓ : q' ≤ ℓ
    · obtain ⟨y, hy⟩ : ∃ y : W, (g - g') y ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        refine hne ?_
        ext y
        have h := hcon y
        simp only [LinearMap.sub_apply] at h
        exact sub_eq_zero.1 h
      have huv : u (y : F2Vec (Fin t × ι × ι)) = 1 := by
        have h1 : u (y : F2Vec (Fin t × ι × ι)) = (g - g') y := by
          rw [huW y]; simp
        rw [h1]
        exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hy
      have hcount := card_vanishing_mul_pow_le ℓ q' Q' W (midFinset ℓ Q' W) hmem hq' u
        (y : F2Vec (Fin t × ι × ι)) y.2 huv hQvan
      rw [finsetProb_apply]
      rcases Nat.eq_zero_or_pos (midFinset ℓ Q' W).card with hcard0 | hcardpos
      · rw [hcard0]
        simp only [Nat.cast_zero, div_zero]
        positivity
      · have hcast : (((midFinset ℓ Q' W).filter (fun L => ∀ x ∈ L, u x = 0)).card : ℝ)
            * 2 ^ ℓ ≤ ((midFinset ℓ Q' W).card : ℝ) * 2 ^ q' := by exact_mod_cast hcount
        have hpow : (1 / 2 : ℝ) ^ (ℓ - q') = 2 ^ q' / 2 ^ ℓ := by
          have h2 : (2 : ℝ) ^ ℓ = 2 ^ (ℓ - q') * 2 ^ q' := by
            rw [← pow_add]; congr 1; omega
          rw [h2, one_div, inv_pow]
          field_simp
        rw [hpow, div_le_div_iff₀ (by exact_mod_cast hcardpos) (by positivity)]
        linarith [hcast]
    · have hz : ℓ - q' = 0 := by omega
      rw [hz, pow_zero]
      exact finsetProb_le_one _ _
  · push_neg at hQvan
    obtain ⟨z, hzQ', hz⟩ := hQvan
    have hempty : (midFinset ℓ Q' W).filter (fun L => ∀ x ∈ L, u x = 0) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun L hL => ?_
      rw [Finset.mem_filter] at hL
      exact hz (hL.2 z (((hmem L).1 hL.1).1 hzQ'))
    rw [finsetProb_apply, hempty]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

/-! ### Row-frame counting for Equation (10.2)

The pinned row sampler of Section 10 (pinned row rank and exact pair transport): a fixed prefix
basis followed by `D - q*` independent uniform rows. As with Equation (10.1) the counting is done in
an arbitrary finite `𝔽₂`-space, and `rowSampleFinset` is an instance of it. -/

section RowFrame

/-- The complement rule `P[¬E] = 1 - P[E]` on a nonempty sample space. -/
theorem finsetProb_not_eq_one_sub {α : Type*} (S : Finset α) (E : α → Prop) (hS : S.Nonempty) :
    finsetProb S (fun x => ¬ E x) = 1 - finsetProb S E := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := S) E
  have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hS
  have h' : ((S.filter (fun x => ¬ E x)).card : ℝ) + ((S.filter E).card : ℝ) = (S.card : ℝ) := by
    rw [add_comm]; exact_mod_cast h
  have hne : ((S.card : ℝ)) ≠ 0 := ne_of_gt hcard
  rw [finsetProb_apply, finsetProb_apply, eq_sub_iff_add_eq]
  field_simp
  linarith [h']

/-- **The frame-transport cost of Section 10.**  Conditioning on an event `C` changes the
probability of any event `E` by at most `P[¬C]`: `|P[E | C] - P[E]| ≤ P[¬C]`.  With `C` the event
that the sampled rows are independent, this lets the conditioned law (uniform ordered independent
frames extending the fixed prefix) replace the raw row law at the additive cost `ε_frame` of
Equation (10.2); the error is not divided by the probability of the conditioning event. -/
theorem abs_condProb_sub_finsetProb_le {α : Type*} (S : Finset α) (C E : α → Prop)
    (hS : S.Nonempty) :
    |condProb S C E - finsetProb S E| ≤ finsetProb S (fun x => ¬ C x) := by
  classical
  have hsplit := finsetProb_split S E C
  have hand : finsetProb S (fun x => E x ∧ C x) = finsetProb S C * condProb S C E := by
    rw [← finsetProb_and S C E]
    exact finsetProb_congr _ fun _ _ => and_comm
  have hnot : finsetProb S (fun x => ¬ C x) = 1 - finsetProb S C :=
    finsetProb_not_eq_one_sub S C hS
  have hmono : finsetProb S (fun x => E x ∧ ¬ C x) ≤ finsetProb S (fun x => ¬ C x) :=
    finsetProb_mono S fun x _ h => h.2
  have hnn : 0 ≤ finsetProb S (fun x => E x ∧ ¬ C x) := finsetProb_nonneg _ _
  have hc0 : 0 ≤ condProb S C E := condProb_nonneg _ _ _
  have hc1 : condProb S C E ≤ 1 := condProb_le_one _ _ _
  have hp1 : finsetProb S C ≤ 1 := finsetProb_le_one _ _
  rw [hand] at hsplit
  rw [abs_le]
  constructor
  · nlinarith [hsplit, hnot, hmono, hnn, hc0, hc1, hp1]
  · nlinarith [hsplit, hnot, hmono, hnn, hc0, hc1, hp1]

/-- Weierstrass' product inequality: `1 - ∑ f ≤ ∏ (1 - f)` for `0 ≤ f ≤ 1`. -/
theorem weierstrass_one_sub_sum_le_prod {γ : Type*} (s : Finset γ) (f : γ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hfa1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hsum : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_le_mul_of_nonneg_left hih (by linarith : (0 : ℝ) ≤ 1 - f a),
      mul_nonneg hfa0 hsum]

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

/-- A subspace of a finite `𝔽₂`-space has `2^{dim}` elements. -/
theorem card_filter_mem_eq_two_pow (W : Submodule (ZMod 2) V) :
    (Finset.univ.filter (fun x : V => x ∈ W)).card = 2 ^ Module.finrank (ZMod 2) W := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := ZMod 2)]
  simp

/-- The pinned row sampler of Section 10 in an arbitrary finite `𝔽₂`-space: the first `q*` rows
are the fixed prefix `pre`, the remaining `D - q*` rows range over `W` independently. -/
def rowTuples (D q' : ℕ) (pre : ℕ → V) (W : Submodule (ZMod 2) V) : Finset (Fin D → V) :=
  Finset.univ.filter fun r => (∀ i, r i ∈ W) ∧ ∀ i : Fin D, (i : ℕ) < q' → r i = pre (i : ℕ)

theorem mem_rowTuples {D q' : ℕ} {pre : ℕ → V} {W : Submodule (ZMod 2) V} (r : Fin D → V) :
    r ∈ rowTuples D q' pre W ↔
      ((∀ i, r i ∈ W) ∧ ∀ i : Fin D, (i : ℕ) < q' → r i = pre (i : ℕ)) := by
  simp [rowTuples]

/-- Peeling the last row (which is free, since `q* ≤ D`). -/
theorem mem_rowTuples_succ {D q' : ℕ} (hq'D : q' ≤ D) {pre : ℕ → V}
    {W : Submodule (ZMod 2) V} (r : Fin (D + 1) → V) :
    r ∈ rowTuples (D + 1) q' pre W ↔
      (Fin.init r ∈ rowTuples D q' pre W ∧ r (Fin.last D) ∈ W) := by
  rw [mem_rowTuples, mem_rowTuples]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i => h1 i.castSucc, fun i hi => ?_⟩, h1 (Fin.last D)⟩
    exact h2 i.castSucc (by simpa using hi)
  · rintro ⟨⟨h1, h2⟩, hlast⟩
    refine ⟨Fin.forall_fin_succ'.2 ⟨fun i => h1 i, hlast⟩, fun i hi => ?_⟩
    have hlt : (i : ℕ) < D := lt_of_lt_of_le hi hq'D
    have hi' : i = Fin.castSucc ⟨(i : ℕ), hlt⟩ := by ext; simp
    rw [hi']
    exact h2 ⟨(i : ℕ), hlt⟩ hi

/-- At `D = q*` the sampler is the prefix alone. -/
theorem rowTuples_self (q' : ℕ) (pre : ℕ → V) (W : Submodule (ZMod 2) V)
    (hpre : ∀ i < q', pre i ∈ W) :
    rowTuples q' q' pre W = {fun i : Fin q' => pre (i : ℕ)} := by
  ext r
  rw [mem_rowTuples, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h2⟩
    funext i
    exact h2 i i.2
  · rintro rfl
    exact ⟨fun i => hpre i i.2, fun i _ => rfl⟩

/-- The sample space has `(2^n)^{D-q*}` points. -/
theorem card_rowTuples (q' : ℕ) (pre : ℕ → V) (W : Submodule (ZMod 2) V)
    (hpre : ∀ i < q', pre i ∈ W) (D : ℕ) (hq'D : q' ≤ D) :
    (rowTuples D q' pre W).card = (2 ^ Module.finrank (ZMod 2) W) ^ (D - q') := by
  induction D, hq'D using Nat.le_induction with
  | base => rw [rowTuples_self q' pre W hpre]; simp
  | succ D hD ih =>
    have hmaps : ∀ r ∈ rowTuples (D + 1) q' pre W, Fin.init r ∈ rowTuples D q' pre W :=
      fun r hr => ((mem_rowTuples_succ hD r).1 hr).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ r' ∈ rowTuples D q' pre W,
        ((rowTuples (D + 1) q' pre W).filter (fun r => Fin.init r = r')).card
          = 2 ^ Module.finrank (ZMod 2) W := by
      intro r' hr'
      rw [← card_filter_mem_eq_two_pow W]
      refine Finset.card_bij' (fun r _ => r (Fin.last D)) (fun v _ => Fin.snoc r' v) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter] at hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ((mem_rowTuples_succ hD r).1 hr.1).2
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine Finset.mem_filter.2 ⟨(mem_rowTuples_succ hD _).2 ⟨?_, ?_⟩, ?_⟩
        · rw [Fin.init_snoc]; exact hr'
        · rw [Fin.snoc_last]; exact hv
        · rw [Fin.init_snoc]
      · intro r hr
        simp only [Finset.mem_filter] at hr
        rw [← hr.2]
        exact Fin.snoc_init_self r
      · intro v _
        rw [Fin.snoc_last]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ih]
    have hD' : D + 1 - q' = (D - q') + 1 := by omega
    rw [hD', pow_succ]

/-- **The exact frame count behind Equation (10.2).**  With an independent prefix, the number of
full-rank samples is `∏_{j=q*}^{D-1} (2^n - 2^j)`. -/
theorem card_rowTuples_linearIndependent (q' : ℕ) (pre : ℕ → V) (W : Submodule (ZMod 2) V)
    (hpre : ∀ i < q', pre i ∈ W)
    (hpreLI : LinearIndependent (ZMod 2) (fun i : Fin q' => pre (i : ℕ)))
    (D : ℕ) (hq'D : q' ≤ D) :
    ((rowTuples D q' pre W).filter (fun r => LinearIndependent (ZMod 2) r)).card
      = ∏ j ∈ Finset.Ico q' D, (2 ^ Module.finrank (ZMod 2) W - 2 ^ j) := by
  induction D, hq'D using Nat.le_induction with
  | base =>
    rw [rowTuples_self q' pre W hpre, Finset.Ico_self, Finset.prod_empty,
      Finset.filter_singleton, if_pos hpreLI, Finset.card_singleton]
  | succ D hD ih =>
    have hmaps : ∀ r ∈ (rowTuples (D + 1) q' pre W).filter (fun r => LinearIndependent (ZMod 2) r),
        Fin.init r ∈ (rowTuples D q' pre W).filter (fun r => LinearIndependent (ZMod 2) r) := by
      intro r hr
      rw [Finset.mem_filter] at hr ⊢
      refine ⟨((mem_rowTuples_succ hD r).1 hr.1).1, ?_⟩
      have hli := hr.2
      rw [← Fin.snoc_init_self r] at hli
      exact (linearIndependent_finSnoc.1 hli).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ r' ∈ (rowTuples D q' pre W).filter (fun r => LinearIndependent (ZMod 2) r),
        (((rowTuples (D + 1) q' pre W).filter (fun r => LinearIndependent (ZMod 2) r)).filter
            (fun r => Fin.init r = r')).card
          = 2 ^ Module.finrank (ZMod 2) W - 2 ^ D := by
      intro r' hr'
      rw [Finset.mem_filter] at hr'
      obtain ⟨hr'mem, hr'LI⟩ := hr'
      have hspanW : Submodule.span (ZMod 2) (Set.range r') ≤ W := by
        rw [Submodule.span_le]
        rintro x ⟨i, rfl⟩
        exact ((mem_rowTuples r').1 hr'mem).1 i
      have hsub : (Finset.univ.filter
            (fun x : V => x ∈ Submodule.span (ZMod 2) (Set.range r')))
          ⊆ Finset.univ.filter (fun x : V => x ∈ W) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hspanW hx
      have hcardT : ((Finset.univ.filter (fun x : V => x ∈ W)) \
            (Finset.univ.filter
              (fun x : V => x ∈ Submodule.span (ZMod 2) (Set.range r')))).card
          = 2 ^ Module.finrank (ZMod 2) W - 2 ^ D := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, card_filter_mem_eq_two_pow W,
          card_filter_mem_eq_two_pow _, finrank_span_eq_card hr'LI, Fintype.card_fin]
      rw [← hcardT]
      refine Finset.card_bij' (fun r _ => r (Fin.last D)) (fun v _ => Fin.snoc r' v) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter] at hr
        obtain ⟨⟨hrmem, hrLI⟩, hrinit⟩ := hr
        have hli := hrLI
        rw [← Fin.snoc_init_self r, hrinit] at hli
        refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ((mem_rowTuples_succ hD r).1 hrmem).2
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (linearIndependent_finSnoc.1 hli).2
      · intro v hv
        rw [Finset.mem_sdiff] at hv
        obtain ⟨hvW, hvspan⟩ := hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvW hvspan
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, ?_⟩, ?_⟩
        · refine (mem_rowTuples_succ hD _).2 ⟨?_, ?_⟩
          · rw [Fin.init_snoc]; exact hr'mem
          · rw [Fin.snoc_last]; exact hvW
        · exact linearIndependent_finSnoc.2 ⟨hr'LI, hvspan⟩
        · rw [Fin.init_snoc]
      · intro r hr
        simp only [Finset.mem_filter] at hr
        rw [← hr.2]
        exact Fin.snoc_init_self r
      · intro v _
        rw [Fin.snoc_last]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ih,
      Finset.prod_Ico_succ_top hD]

/-- **The product formula of Equation (10.2)**: `P[full row rank] = ∏_{j=q*}^{D-1}(1 - 2^{j-n})`. -/
theorem prob_rowTuples_linearIndependent (q' : ℕ) (pre : ℕ → V) (W : Submodule (ZMod 2) V)
    (hpre : ∀ i < q', pre i ∈ W)
    (hpreLI : LinearIndependent (ZMod 2) (fun i : Fin q' => pre (i : ℕ)))
    (D : ℕ) (hq'D : q' ≤ D) (hDn : D ≤ Module.finrank (ZMod 2) W) :
    finsetProb (rowTuples D q' pre W) (fun r => LinearIndependent (ZMod 2) r)
      = ∏ j ∈ Finset.Ico q' D, (1 - (2 : ℝ) ^ j / 2 ^ Module.finrank (ZMod 2) W) := by
  classical
  set n := Module.finrank (ZMod 2) W with hn
  rw [finsetProb_apply, card_rowTuples_linearIndependent q' pre W hpre hpreLI D hq'D,
    card_rowTuples q' pre W hpre D hq'D]
  have hnum : ((∏ j ∈ Finset.Ico q' D, (2 ^ n - 2 ^ j) : ℕ) : ℝ)
      = ∏ j ∈ Finset.Ico q' D, ((2 : ℝ) ^ n - 2 ^ j) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hle : (2 : ℕ) ^ j ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hden : (((2 ^ n) ^ (D - q') : ℕ) : ℝ) = ((2 : ℝ) ^ n) ^ (D - q') := by push_cast; ring
  rw [hnum, hden, eq_comm, eq_div_iff (by positivity)]
  have hcard : (Finset.Ico q' D).card = D - q' := Nat.card_Ico q' D
  calc (∏ j ∈ Finset.Ico q' D, (1 - (2 : ℝ) ^ j / 2 ^ n)) * ((2 : ℝ) ^ n) ^ (D - q')
      = (∏ j ∈ Finset.Ico q' D, (1 - (2 : ℝ) ^ j / 2 ^ n))
          * (∏ _j ∈ Finset.Ico q' D, (2 : ℝ) ^ n) := by rw [Finset.prod_const, hcard]
    _ = ∏ j ∈ Finset.Ico q' D, ((1 - (2 : ℝ) ^ j / 2 ^ n) * 2 ^ n) :=
        (Finset.prod_mul_distrib).symm
    _ = ∏ j ∈ Finset.Ico q' D, ((2 : ℝ) ^ n - 2 ^ j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        field_simp

/-- **Equation (10.2)**: the frame error is `ε_frame ≤ ∑_{j=q*}^{D-1} 2^{j-n} ≤ 2^{D-n}` with
`n = dim W`, stated as `≤ (1/2)^{n - D}` (truncated subtraction, so the bound is trivial for
`D > n`). -/
theorem prob_rowTuples_rank_fail_le (q' : ℕ) (pre : ℕ → V) (W : Submodule (ZMod 2) V)
    (hpre : ∀ i < q', pre i ∈ W)
    (hpreLI : LinearIndependent (ZMod 2) (fun i : Fin q' => pre (i : ℕ)))
    (D : ℕ) (hq'D : q' ≤ D) :
    finsetProb (rowTuples D q' pre W) (fun r => ¬ LinearIndependent (ZMod 2) r)
      ≤ (1 / 2 : ℝ) ^ (Module.finrank (ZMod 2) W - D) := by
  classical
  set n := Module.finrank (ZMod 2) W with hn
  by_cases hDn : D ≤ n
  · have hcards : (rowTuples D q' pre W).card = (2 ^ n) ^ (D - q') :=
      card_rowTuples q' pre W hpre D hq'D
    have hne : (rowTuples D q' pre W).Nonempty := by
      rw [← Finset.card_pos, hcards]
      positivity
    rw [finsetProb_not_eq_one_sub _ _ hne,
      prob_rowTuples_linearIndependent q' pre W hpre hpreLI D hq'D hDn]
    have hbound : 1 - ∑ j ∈ Finset.Ico q' D, ((2 : ℝ) ^ j / 2 ^ n)
        ≤ ∏ j ∈ Finset.Ico q' D, (1 - (2 : ℝ) ^ j / 2 ^ n) := by
      refine weierstrass_one_sub_sum_le_prod _ _ (fun j _ => by positivity) (fun j hj => ?_)
      rw [Finset.mem_Ico] at hj
      rw [div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hsum : ∑ j ∈ Finset.Ico q' D, ((2 : ℝ) ^ j / 2 ^ n) ≤ (1 / 2 : ℝ) ^ (n - D) := by
      have hsub : Finset.Ico q' D ⊆ Finset.range D := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        exact Finset.mem_range.2 hj.2
      have h1 : ∑ j ∈ Finset.Ico q' D, ((2 : ℝ) ^ j / 2 ^ n)
          ≤ ∑ j ∈ Finset.range D, ((2 : ℝ) ^ j / 2 ^ n) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
      have h2 : ∑ j ∈ Finset.range D, ((2 : ℝ) ^ j / 2 ^ n)
          = (∑ j ∈ Finset.range D, (2 : ℝ) ^ j) / 2 ^ n := by rw [Finset.sum_div]
      have h3 : ∑ j ∈ Finset.range D, (2 : ℝ) ^ j = 2 ^ D - 1 := by
        rw [geom_sum_eq (by norm_num)]
        norm_num
      have h4 : (1 / 2 : ℝ) ^ (n - D) = 2 ^ D / 2 ^ n := by
        have h5 : (2 : ℝ) ^ n = 2 ^ (n - D) * 2 ^ D := by
          rw [← pow_add]; congr 1; omega
        rw [h5, one_div, inv_pow]
        field_simp
      rw [h4]
      refine le_trans h1 ?_
      rw [h2, h3]
      exact div_le_div_of_nonneg_denom (by linarith) (by positivity)
    linarith [hbound, hsum]
  · have hz : n - D = 0 := by omega
    rw [hz, pow_zero]
    exact finsetProb_le_one _ _

/-- The vectors of a hyperplane `K` of `W` lying outside the span of an independent `m`-tuple of
`W` are at most **half** the vectors of `W` outside that span.  The span meets `K` in codimension
at most one, so the count is `2^{n-1} - 2^d` with `d + 1 ≥ m`, and
`2(2^{n-1} - 2^d) = 2^n - 2^{d+1} ≤ 2^n - 2^m`. -/
theorem two_mul_card_mem_notMem_span_le {W K : Submodule (ZMod 2) V} (hKW : K ≤ W)
    (hKdim : Module.finrank (ZMod 2) K + 1 = Module.finrank (ZMod 2) W)
    {m : ℕ} (r' : Fin m → V) (hr'LI : LinearIndependent (ZMod 2) r')
    (hr'W : ∀ i, r' i ∈ W) :
    2 * (Finset.univ.filter
        (fun v : V => v ∈ K ∧ v ∉ Submodule.span (ZMod 2) (Set.range r'))).card
      ≤ 2 ^ Module.finrank (ZMod 2) W - 2 ^ m := by
  classical
  have hSW : Submodule.span (ZMod 2) (Set.range r') ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hr'W i
  have hSrank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range r')) = m := by
    rw [finrank_span_eq_card hr'LI, Fintype.card_fin]
  have hsub : (Finset.univ.filter
        (fun v : V => v ∈ K ⊓ Submodule.span (ZMod 2) (Set.range r')))
      ⊆ Finset.univ.filter (fun v : V => v ∈ K) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_inf] at hv ⊢
    exact hv.1
  have hset : (Finset.univ.filter
        (fun v : V => v ∈ K ∧ v ∉ Submodule.span (ZMod 2) (Set.range r')))
      = (Finset.univ.filter (fun v : V => v ∈ K)) \
        (Finset.univ.filter (fun v : V => v ∈ K ⊓ Submodule.span (ZMod 2) (Set.range r'))) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Submodule.mem_inf,
      not_and]
    tauto
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span (ZMod 2) (Set.range r'))
  have hsupW : Module.finrank (ZMod 2)
      (K ⊔ Submodule.span (ZMod 2) (Set.range r') : Submodule (ZMod 2) V)
      ≤ Module.finrank (ZMod 2) W := Submodule.finrank_mono (sup_le hKW hSW)
  have hinfK : Module.finrank (ZMod 2)
      (K ⊓ Submodule.span (ZMod 2) (Set.range r') : Submodule (ZMod 2) V)
      ≤ Module.finrank (ZMod 2) K := Submodule.finrank_mono inf_le_left
  rw [hset, Finset.card_sdiff, Finset.inter_eq_left.2 hsub, card_filter_mem_eq_two_pow,
    card_filter_mem_eq_two_pow]
  rw [hSrank] at hmod
  have h1 : (2 : ℕ) ^ Module.finrank (ZMod 2) W = 2 * 2 ^ Module.finrank (ZMod 2) K := by
    rw [← hKdim, pow_succ]; ring
  have h2 : (2 : ℕ) ^ (Module.finrank (ZMod 2)
      (K ⊓ Submodule.span (ZMod 2) (Set.range r') : Submodule (ZMod 2) V) + 1)
      = 2 * 2 ^ Module.finrank (ZMod 2)
        (K ⊓ Submodule.span (ZMod 2) (Set.range r') : Submodule (ZMod 2) V) := by
    rw [pow_succ]; ring
  have h3 : (2 : ℕ) ^ m ≤ 2 ^ (Module.finrank (ZMod 2)
      (K ⊓ Submodule.span (ZMod 2) (Set.range r') : Submodule (ZMod 2) V) + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : (2 : ℕ) ^ Module.finrank (ZMod 2)
      (K ⊓ Submodule.span (ZMod 2) (Set.range r') : Submodule (ZMod 2) V)
      ≤ 2 ^ Module.finrank (ZMod 2) K := Nat.pow_le_pow_right (by norm_num) hinfK
  omega

/-- **The constrained frame count behind Section 9, Equations (9.1)-(9.2).**  Among the full-rank
pinned row tuples of `W`, those whose rows at the index set `{j : P j}` all land in a hyperplane
`K` of `W` are a fraction at most `2^{-#}`, where `#` is the number of *free* constrained indices
`{j ∈ [q*, m) : P j}`: revealing the rows in order, each free constrained index must avoid the
span of its predecessors *inside* `K`, which halves the number of admissible values. -/
theorem card_rowTuples_constrained_le (q' : ℕ) (pre : ℕ → V) {W K : Submodule (ZMod 2) V}
    (hKW : K ≤ W) (hKdim : Module.finrank (ZMod 2) K + 1 = Module.finrank (ZMod 2) W)
    (P : ℕ → Prop) [DecidablePred P] (m : ℕ) (hq'm : q' ≤ m) :
    (((rowTuples m q' pre W).filter
        (fun r => LinearIndependent (ZMod 2) r ∧ ∀ j : Fin m, P (j : ℕ) → r j ∈ K)).card : ℝ)
      ≤ (1 / 2 : ℝ) ^ ((Finset.Ico q' m).filter P).card
        * ∏ j ∈ Finset.Ico q' m, ((2 ^ Module.finrank (ZMod 2) W - 2 ^ j : ℕ) : ℝ) := by
  classical
  induction m, hq'm using Nat.le_induction with
  | base =>
    have hone : ((rowTuples q' q' pre W).filter
        (fun r => LinearIndependent (ZMod 2) r ∧
          ∀ j : Fin q', P (j : ℕ) → r j ∈ K)).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      simp only [Finset.mem_filter, mem_rowTuples] at ha hb
      funext i
      rw [ha.1.2 i i.2, hb.1.2 i i.2]
    simp only [Finset.Ico_self, Finset.filter_empty, Finset.card_empty, pow_zero,
      Finset.prod_empty, mul_one]
    exact_mod_cast hone
  | succ m hm ih =>
    have hmaps : ∀ r ∈ (rowTuples (m + 1) q' pre W).filter
        (fun r => LinearIndependent (ZMod 2) r ∧ ∀ j : Fin (m + 1), P (j : ℕ) → r j ∈ K),
        Fin.init r ∈ (rowTuples m q' pre W).filter
          (fun r => LinearIndependent (ZMod 2) r ∧ ∀ j : Fin m, P (j : ℕ) → r j ∈ K) := by
      intro r hr
      rw [Finset.mem_filter] at hr ⊢
      obtain ⟨hrmem, hrLI, hrK⟩ := hr
      refine ⟨((mem_rowTuples_succ hm r).1 hrmem).1, ?_, ?_⟩
      · have hli := hrLI
        rw [← Fin.snoc_init_self r] at hli
        exact (linearIndependent_finSnoc.1 hli).1
      · intro j hj
        exact hrK j.castSucc (by simpa using hj)
    have hfib : ∀ r' ∈ (rowTuples m q' pre W).filter
        (fun r => LinearIndependent (ZMod 2) r ∧ ∀ j : Fin m, P (j : ℕ) → r j ∈ K),
        ((((rowTuples (m + 1) q' pre W).filter
            (fun r => LinearIndependent (ZMod 2) r ∧
              ∀ j : Fin (m + 1), P (j : ℕ) → r j ∈ K)).filter
            (fun r => Fin.init r = r')).card : ℝ)
          ≤ (if P m then (1 / 2 : ℝ) else 1)
            * ((2 ^ Module.finrank (ZMod 2) W - 2 ^ m : ℕ) : ℝ) := by
      intro r' hr'
      rw [Finset.mem_filter] at hr'
      obtain ⟨hr'mem, hr'LI, hr'K⟩ := hr'
      have hr'W : ∀ i, r' i ∈ W := ((mem_rowTuples r').1 hr'mem).1
      have hspanW : Submodule.span (ZMod 2) (Set.range r') ≤ W := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hr'W i
      have hbij : (((rowTuples (m + 1) q' pre W).filter
            (fun r => LinearIndependent (ZMod 2) r ∧
              ∀ j : Fin (m + 1), P (j : ℕ) → r j ∈ K)).filter
            (fun r => Fin.init r = r')).card
          = (Finset.univ.filter (fun v : V => v ∈ W ∧
              v ∉ Submodule.span (ZMod 2) (Set.range r') ∧ (P m → v ∈ K))).card := by
        refine Finset.card_bij' (fun r _ => r (Fin.last m)) (fun v _ => Fin.snoc r' v) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter] at hr
          obtain ⟨⟨hrmem, hrLI, hrK⟩, hrinit⟩ := hr
          have hli := hrLI
          rw [← Fin.snoc_init_self r, hrinit] at hli
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨((mem_rowTuples_succ hm r).1 hrmem).2, (linearIndependent_finSnoc.1 hli).2, ?_⟩
          intro hPm
          exact hrK (Fin.last m) (by simpa using hPm)
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          obtain ⟨hvW, hvspan, hvK⟩ := hv
          simp only [Finset.mem_filter]
          refine ⟨⟨(mem_rowTuples_succ hm _).2 ⟨by rw [Fin.init_snoc]; exact hr'mem,
            by rw [Fin.snoc_last]; exact hvW⟩, ?_, ?_⟩, by rw [Fin.init_snoc]⟩
          · exact linearIndependent_finSnoc.2 ⟨hr'LI, hvspan⟩
          · intro j hj
            rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
            · rw [Fin.snoc_castSucc]
              exact hr'K i (by simpa using hj)
            · rw [Fin.snoc_last]
              exact hvK (by simpa using hj)
        · intro r hr
          simp only [Finset.mem_filter] at hr
          rw [← hr.2]
          exact Fin.snoc_init_self r
        · intro v _
          rw [Fin.snoc_last]
      rw [hbij]
      by_cases hPm : P m
      · have hifp : (if P m then (1 / 2 : ℝ) else 1) = 1 / 2 := by simp [hPm]
        have hsetK : (Finset.univ.filter (fun v : V => v ∈ W ∧
              v ∉ Submodule.span (ZMod 2) (Set.range r') ∧ (P m → v ∈ K)))
            = Finset.univ.filter (fun v : V => v ∈ K ∧
              v ∉ Submodule.span (ZMod 2) (Set.range r')) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hPm, forall_true_left]
          exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hKW h.1, h.2, h.1⟩⟩
        rw [hsetK, hifp]
        have h2 := two_mul_card_mem_notMem_span_le hKW hKdim r' hr'LI hr'W
        have h3 : (2 : ℝ) * ((Finset.univ.filter (fun v : V => v ∈ K ∧
            v ∉ Submodule.span (ZMod 2) (Set.range r'))).card : ℝ)
            ≤ ((2 ^ Module.finrank (ZMod 2) W - 2 ^ m : ℕ) : ℝ) := by
          exact_mod_cast h2
        linarith
      · have hifn : (if P m then (1 / 2 : ℝ) else 1) = 1 := by simp [hPm]
        rw [hifn, one_mul]
        have hsetW : (Finset.univ.filter (fun v : V => v ∈ W ∧
              v ∉ Submodule.span (ZMod 2) (Set.range r') ∧ (P m → v ∈ K)))
            ⊆ (Finset.univ.filter (fun v : V => v ∈ W)) \
              (Finset.univ.filter
                (fun v : V => v ∈ Submodule.span (ZMod 2) (Set.range r'))) := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hv ⊢
          exact ⟨hv.1, hv.2.1⟩
        have hsub2 : (Finset.univ.filter
              (fun v : V => v ∈ Submodule.span (ZMod 2) (Set.range r')))
            ⊆ Finset.univ.filter (fun v : V => v ∈ W) := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact hspanW hv
        have hcard := Finset.card_le_card hsetW
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub2, card_filter_mem_eq_two_pow,
          card_filter_mem_eq_two_pow, finrank_span_eq_card hr'LI, Fintype.card_fin] at hcard
        exact_mod_cast hcard
    have hsum : ((((rowTuples (m + 1) q' pre W).filter
        (fun r => LinearIndependent (ZMod 2) r ∧
          ∀ j : Fin (m + 1), P (j : ℕ) → r j ∈ K)).card : ℝ))
        ≤ (((rowTuples m q' pre W).filter
            (fun r => LinearIndependent (ZMod 2) r ∧ ∀ j : Fin m, P (j : ℕ) → r j ∈ K)).card : ℝ)
          * ((if P m then (1 / 2 : ℝ) else 1)
            * ((2 ^ Module.finrank (ZMod 2) W - 2 ^ m : ℕ) : ℝ)) := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      push_cast
      refine le_trans (Finset.sum_le_sum hfib) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hIcoins : Finset.Ico q' (m + 1) = insert m (Finset.Ico q' m) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : m ∉ Finset.Ico q' m := by simp
    have hcardIco : ((Finset.Ico q' (m + 1)).filter P).card
        = ((Finset.Ico q' m).filter P).card + (if P m then 1 else 0) := by
      rw [hIcoins]
      by_cases hPm : P m
      · have h1 : (Finset.Ico q' m |> insert m).filter P
            = insert m ((Finset.Ico q' m).filter P) := by
          rw [Finset.filter_insert]
          simp [hPm]
        rw [h1, Finset.card_insert_of_notMem
          (fun h => hnotmem (Finset.mem_of_mem_filter _ h))]
        simp [hPm]
      · have h1 : (Finset.Ico q' m |> insert m).filter P = (Finset.Ico q' m).filter P := by
          rw [Finset.filter_insert]
          simp [hPm]
        rw [h1]
        simp [hPm]
    rw [hcardIco, Finset.prod_Ico_succ_top hm]
    refine le_trans hsum ?_
    have hfac : (0 : ℝ) ≤ (if P m then (1 / 2 : ℝ) else 1)
        * ((2 ^ Module.finrank (ZMod 2) W - 2 ^ m : ℕ) : ℝ) := by
      have h0 : (0 : ℝ) ≤ ((2 ^ Module.finrank (ZMod 2) W - 2 ^ m : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      split <;> nlinarith
    refine le_trans (mul_le_mul_of_nonneg_right ih hfac) ?_
    by_cases hPm : P m
    · simp only [hPm, ite_true, pow_one, pow_add]
      ring_nf
      rfl
    · simp only [hPm, ite_false, add_zero]
      ring_nf
      rfl

/-- **The row-by-row frame count of Section 8.**  Each row `j` is constrained to its own target
subspace `T j` of dimension `dt j`, and the hypothesis `key` says that `T m'` meets the span of any
admissible first `m'` rows in dimension `e m'`.  Then the number of independent pinned row tuples
with every row in its target is `∏_{j=q*}^{m-1} (2^{dt j} - 2^{e j})`; in particular it depends on
the targets only through the two dimension sequences `dt` and `e`. -/
theorem card_rowTuples_staged (q' : ℕ) (pre : ℕ → V) (W : Submodule (ZMod 2) V)
    (T : ℕ → Submodule (ZMod 2) V) (dt e : ℕ → ℕ)
    (hTW : ∀ j, T j ≤ W)
    (hdt : ∀ j, Module.finrank (ZMod 2) (T j) = dt j)
    (hpreT : ∀ j < q', pre j ∈ T j)
    (hpreLI : LinearIndependent (ZMod 2) (fun j : Fin q' => pre (j : ℕ)))
    (key : ∀ m' : ℕ, q' ≤ m' → ∀ r' : Fin m' → V,
      r' ∈ (rowTuples m' q' pre W).filter
        (fun r => LinearIndependent (ZMod 2) r ∧ ∀ j : Fin m', r j ∈ T (j : ℕ)) →
      Module.finrank (ZMod 2)
        (T m' ⊓ Submodule.span (ZMod 2) (Set.range r') : Submodule (ZMod 2) V) = e m')
    (m : ℕ) (hq'm : q' ≤ m) :
    ((rowTuples m q' pre W).filter
        (fun r => LinearIndependent (ZMod 2) r ∧ ∀ j : Fin m, r j ∈ T (j : ℕ))).card
      = ∏ j ∈ Finset.Ico q' m, (2 ^ dt j - 2 ^ e j) := by
  classical
  have hpreW : ∀ j < q', pre j ∈ W := fun j hj => hTW j (hpreT j hj)
  induction m, hq'm using Nat.le_induction with
  | base =>
    rw [rowTuples_self q' pre W hpreW, Finset.Ico_self, Finset.prod_empty,
      Finset.filter_singleton, if_pos ⟨hpreLI, fun j => hpreT (j : ℕ) j.2⟩,
      Finset.card_singleton]
  | succ m hm ih =>
    have hmaps : ∀ r ∈ (rowTuples (m + 1) q' pre W).filter
        (fun r => LinearIndependent (ZMod 2) r ∧ ∀ j : Fin (m + 1), r j ∈ T (j : ℕ)),
        Fin.init r ∈ (rowTuples m q' pre W).filter
          (fun r => LinearIndependent (ZMod 2) r ∧ ∀ j : Fin m, r j ∈ T (j : ℕ)) := by
      intro r hr
      rw [Finset.mem_filter] at hr ⊢
      obtain ⟨hrmem, hrLI, hrT⟩ := hr
      refine ⟨((mem_rowTuples_succ hm r).1 hrmem).1, ?_, ?_⟩
      · have hli := hrLI
        rw [← Fin.snoc_init_self r] at hli
        exact (linearIndependent_finSnoc.1 hli).1
      · intro j
        have h := hrT j.castSucc
        rw [Fin.coe_castSucc] at h
        exact h
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ r' ∈ (rowTuples m q' pre W).filter
        (fun r => LinearIndependent (ZMod 2) r ∧ ∀ j : Fin m, r j ∈ T (j : ℕ)),
        (((rowTuples (m + 1) q' pre W).filter
            (fun r => LinearIndependent (ZMod 2) r ∧
              ∀ j : Fin (m + 1), r j ∈ T (j : ℕ))).filter
            (fun r => Fin.init r = r')).card = 2 ^ dt m - 2 ^ e m := by
      intro r' hr'
      have hkey := key m hm r' hr'
      rw [Finset.mem_filter] at hr'
      obtain ⟨hr'mem, hr'LI, hr'T⟩ := hr'
      have hsub : (Finset.univ.filter (fun v : V =>
            v ∈ (T m ⊓ Submodule.span (ZMod 2) (Set.range r') : Submodule (ZMod 2) V)))
          ⊆ Finset.univ.filter (fun v : V => v ∈ T m) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_inf] at hv ⊢
        exact hv.1
      have hcardT : ((Finset.univ.filter (fun v : V => v ∈ T m)) \
            (Finset.univ.filter (fun v : V =>
              v ∈ (T m ⊓ Submodule.span (ZMod 2) (Set.range r') : Submodule (ZMod 2) V)))).card
          = 2 ^ dt m - 2 ^ e m := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, card_filter_mem_eq_two_pow,
          card_filter_mem_eq_two_pow, hdt m, hkey]
      rw [← hcardT]
      refine Finset.card_bij' (fun r _ => r (Fin.last m)) (fun v _ => Fin.snoc r' v) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter] at hr
        obtain ⟨⟨hrmem, hrLI, hrT⟩, hrinit⟩ := hr
        have hli := hrLI
        rw [← Fin.snoc_init_self r, hrinit] at hli
        refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := hrT (Fin.last m)
          simpa using this
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_inf, not_and]
          exact fun _ => (linearIndependent_finSnoc.1 hli).2
      · intro v hv
        rw [Finset.mem_sdiff] at hv
        obtain ⟨hvT, hvspan⟩ := hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_inf,
          not_and] at hvspan
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, ?_, ?_⟩, ?_⟩
        · refine (mem_rowTuples_succ hm _).2 ⟨?_, ?_⟩
          · rw [Fin.init_snoc]; exact hr'mem
          · rw [Fin.snoc_last]; exact hTW m hvT
        · exact linearIndependent_finSnoc.2 ⟨hr'LI, hvspan hvT⟩
        · intro j
          rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
          · rw [Fin.snoc_castSucc]
            have := hr'T k
            simpa using this
          · rw [Fin.snoc_last]
            simpa using hvT
        · rw [Fin.init_snoc]
      · intro r hr
        simp only [Finset.mem_filter] at hr
        rw [← hr.2]
        exact Fin.snoc_init_self r
      · intro v _
        rw [Fin.snoc_last]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ih,
      Finset.prod_Ico_succ_top hm]

end RowFrame

/-- `rowSampleFinset` is the generic pinned row sampler `rowTuples` in the space
`F2Vec (Fin t × ι × ι)`. -/
theorem rowSampleFinset_eq_rowTuples (D q' : ℕ) (pre : ℕ → F2Vec (Fin t × ι × ι))
    (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    rowSampleFinset D q' pre W = rowTuples D q' pre W := rfl

/-- **Equation (10.2)** (Section 10, pinned row rank and exact pair transport): the frame error
`ε_frame` of Section 10 is the unconditional probability that the sampled rows fail to have full
rank, and it is at most `(1/2)^{dim W - D}`.

The hypotheses: the prefix is a basis of `Q*` inside `W` (`hpreW`, `hpreLI`) and
`q* ≤ D`.  They are needed: with a dependent prefix every sample fails, so the bound is false
without `hpreLI`.  The exact law is the product formula `prob_rowTuples_linearIndependent`,
`P[full row rank] = ∏_{j=q*}^{D-1}(1 - 2^{j-n})`, of which this is the union-bound consequence
`ε_frame ≤ ∑_{j=q*}^{D-1} 2^{j-n} = (2^D - 2^{q*})/2^n ≤ 2^{D-n}`, with `n = dim W`. -/
theorem prob_rowRankFail_le (q' D : ℕ) (hq'D : q' ≤ D) (pre : ℕ → F2Vec (Fin t × ι × ι))
    (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (hpreW : ∀ i < q', pre i ∈ W)
    (hpreLI : LinearIndependent (ZMod 2) (fun i : Fin q' => pre (i : ℕ))) :
    finsetProb (rowSampleFinset D q' pre W) (fun r => ¬ LinearIndependent (ZMod 2) r)
      ≤ (1 / 2 : ℝ) ^ (Module.finrank (ZMod 2) W - D) := by
  rw [rowSampleFinset_eq_rowTuples]
  exact prob_rowTuples_rank_fail_le q' pre W hpreW hpreLI D hq'D

/-- **The frame-to-pair transport of Section 10, total-variation half.**  On a nonempty sample
space, conditioning the row sampler on full row rank (which produces uniform ordered independent
frames extending the fixed prefix) changes the probability of every event by at most
`ε_frame ≤ (1/2)^{dim W - D}`.  The error is additive; it is not divided by the probability of
the conditioning event. -/
theorem abs_condProb_rowRank_sub_finsetProb_le (q' D : ℕ) (hq'D : q' ≤ D)
    (pre : ℕ → F2Vec (Fin t × ι × ι)) (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (hpreW : ∀ i < q', pre i ∈ W)
    (hpreLI : LinearIndependent (ZMod 2) (fun i : Fin q' => pre (i : ℕ)))
    (hne : (rowSampleFinset D q' pre W).Nonempty)
    (E : (Fin D → F2Vec (Fin t × ι × ι)) → Prop) :
    |condProb (rowSampleFinset D q' pre W) (fun r => LinearIndependent (ZMod 2) r) E
        - finsetProb (rowSampleFinset D q' pre W) E|
      ≤ (1 / 2 : ℝ) ^ (Module.finrank (ZMod 2) W - D) :=
  le_trans (abs_condProb_sub_finsetProb_le _ _ _ hne)
    (prob_rowRankFail_le q' D hq'D pre W hpreW hpreLI)

/-! ### The orbit step: the conditioned upper span is *uniform*

Section 10 says that conditioning the pinned row sampler on full row rank "produces uniform ordered
independent frames extending the fixed prefix", whose spans are then uniform Grassmann points
containing `Q*`. That uniformity is not part of `abs_condProb_rowRank_sub_finsetProb_le`, which
bounds only the total-variation cost of the conditioning. It is used by all of S1-S3, and it is
proved here by a constant-fibre count rather than by a group action. -/

/-- The tuples of the pinned row sampler whose span is a *fixed* `D`-dimensional `H ≤ W`
containing the prefix are exactly the independent tuples of the sampler run inside `H`. -/
theorem filter_span_eq_filter_linearIndependent (D q' : ℕ)
    (pre : ℕ → F2Vec (Fin t × ι × ι))
    {W H : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hHW : H ≤ W)
    (hHrank : Module.finrank (ZMod 2) H = D) :
    (rowSampleFinset D q' pre W).filter (fun r => Submodule.span (ZMod 2) (Set.range r) = H)
      = (rowTuples D q' pre H).filter (fun r => LinearIndependent (ZMod 2) r) := by
  classical
  ext r
  simp only [Finset.mem_filter, rowSampleFinset_eq_rowTuples, mem_rowTuples]
  constructor
  · rintro ⟨⟨-, hpref⟩, hspan⟩
    have hmem : ∀ i, r i ∈ H := fun i => hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    refine ⟨⟨hmem, hpref⟩, ?_⟩
    refine linearIndependent_of_le_finrank_span r H (le_of_eq hspan.symm) ?_
    simp [hHrank]
  · rintro ⟨⟨hmem, hpref⟩, hLI⟩
    have hle : Submodule.span (ZMod 2) (Set.range r) ≤ H :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hmem i)
    have hrank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range r)) = D := by
      rw [finrank_span_eq_card hLI]
      simp
    exact ⟨⟨fun i => hHW (hmem i), hpref⟩,
      (Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank, hHrank])).symm ▸ rfl⟩

/-- **The orbit step.**  Conditioned on the sampled upper span landing in *any* family `𝒮` of
`D`-dimensional subspaces of the zoom-out `W` containing the pinned prefix, that span is exactly
uniform on `𝒮`: the conditional probability of every event `Ev` of the span is
`finsetProb 𝒮 Ev`.  The pinned prefix is assumed linearly independent.

The proof is a constant-fibre count: by `filter_span_eq_filter_linearIndependent` the tuples
spanning a fixed `H ∈ 𝒮` are the independent tuples of the sampler inside `H`, and
`card_rowTuples_linearIndependent` counts those as `∏_{j=q*}^{D-1}(2^D - 2^j)`, which does not
depend on `H`.  With this constant weight, `abs_finsetProb_fiber_sub_le` at `c = 1` gives an
error bound `1 - c = 0`, that is, an equality.

S1, S2 and S3 all use this: with `𝒮 = Sh_{c_i}(D; Q, Q*) ∩ {· ⊆ W_i}` the conditioning event is
exactly `A_i`, because membership of the shadow already forces `dim H = D` and hence full row
rank. -/
theorem condProb_pairSpan_mem_eq_finsetProb (ℓ D q' : ℕ) (hq'D : q' ≤ D)
    (pre : ℕ → F2Vec (Fin t × ι × ι)) (W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (hpreLI : LinearIndependent (ZMod 2) (fun i : Fin q' => pre (i : ℕ)))
    (𝒮 : Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))))
    (h𝒮le : ∀ H ∈ 𝒮, H ≤ W) (h𝒮rank : ∀ H ∈ 𝒮, Module.finrank (ZMod 2) H = D)
    (h𝒮pre : ∀ H ∈ 𝒮, ∀ j < q', pre j ∈ H)
    (Ev : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
    condProb (rowSampleFinset D q' pre W) (fun r => pairSpan (shadowH0 ℓ) ℓ r ∈ 𝒮)
        (fun r => Ev (pairSpan (shadowH0 ℓ) ℓ r))
      = finsetProb 𝒮 Ev := by
  classical
  set c₀ : ℕ := ∏ j ∈ Finset.Ico q' D, (2 ^ D - 2 ^ j) with hc₀def
  have hc₀pos : 0 < c₀ := by
    refine Finset.prod_pos fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have : (2 : ℕ) ^ j < 2 ^ D := Nat.pow_lt_pow_right (by norm_num) hj.2
    omega
  set Tf := (rowSampleFinset D q' pre W).filter
    (fun r => pairSpan (shadowH0 ℓ) ℓ r ∈ 𝒮) with hTdef
  have hspan : ∀ r : Fin D → F2Vec (Fin t × ι × ι),
      pairSpan (shadowH0 ℓ) ℓ r = Submodule.span (ZMod 2) (Set.range r) :=
    fun r => pairSpan_eq_span_range _ _ r
  have hf : ∀ r ∈ Tf, pairSpan (shadowH0 ℓ) ℓ r ∈ 𝒮 := fun r hr =>
    (Finset.mem_filter.1 hr).2
  have hn : ∀ H ∈ 𝒮, (Tf.filter fun r => pairSpan (shadowH0 ℓ) ℓ r = H).card = c₀ := by
    intro H hH
    have hset : (Tf.filter fun r => pairSpan (shadowH0 ℓ) ℓ r = H)
        = (rowSampleFinset D q' pre W).filter
            (fun r => Submodule.span (ZMod 2) (Set.range r) = H) := by
      ext r
      simp only [hTdef, Finset.mem_filter, hspan]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hH⟩, h.2⟩⟩
    rw [hset, filter_span_eq_filter_linearIndependent D q' pre (h𝒮le H hH) (h𝒮rank H hH),
      card_rowTuples_linearIndependent q' pre H (h𝒮pre H hH) hpreLI D hq'D, h𝒮rank H hH]
  have hcmp : ∀ H ∈ 𝒮, (1 : ℝ) * (∑ z ∈ 𝒮, (c₀ : ℝ)) ≤ (c₀ : ℝ) * (𝒮.card : ℝ) := by
    intro H _
    rw [Finset.sum_const, nsmul_eq_mul, one_mul]
    exact le_of_eq (by ring)
  have hmain := abs_finsetProb_fiber_sub_le Tf 𝒮 (fun r => pairSpan (shadowH0 ℓ) ℓ r)
    (fun _ => c₀) 1 le_rfl hf hn (fun _ _ => hc₀pos) hcmp Ev
  have hzero : |finsetProb Tf (fun r => Ev (pairSpan (shadowH0 ℓ) ℓ r)) - finsetProb 𝒮 Ev| ≤ 0 := by
    simpa using hmain
  have hsub := abs_nonpos_iff.1 hzero
  rw [condProb_eq_finsetProb, ← hTdef]
  linarith [hsub]


/-! ### The conditional law given the sampled span, as a mixture over the shadow

`condProb_pairSpan_mem_eq_finsetProb` identifies the law of the sampled *span* conditioned on
`A_i`.  S2 and S3 need one level finer — the law of the whole row tuple — because their events
read the two endpoints separately rather than only their sum.  The same constant-fibre count
delivers it: conditioned on the span being a fixed `H`, the tuple is uniform on the full-rank
tuples of the sampler run inside `H`, so the conditional probability of *any* event is the
average over `H ∈ 𝒮` of its probability inside `H`
(`condProb_pairSpan_mem_eq_finsetExpect`).

Unconditionally the same count is an **exact** formula,
`P[H ∈ 𝒮] = |𝒮|·c₀/|W|^{D-q*}` (`finsetProb_pairSpan_mem_eq`), which is what reduces S1 to a
statement about the *cardinalities* of the shadow families — the form in which Section 6 proves it.
-/

section SpanMixture

variable {α : Type*}

/-- Monotonicity of the mean. -/
theorem finsetExpect_mono (S : Finset α) {f g : α → ℝ} (h : ∀ x ∈ S, f x ≤ g x) :
    finsetExpect S f ≤ finsetExpect S g := by
  rw [finsetExpect, finsetExpect]
  exact div_le_div_of_nonneg_denom (Finset.sum_le_sum h) (Nat.cast_nonneg _)

/-- The mean of `f + c` on a nonempty set. -/
theorem finsetExpect_add_const (S : Finset α) (f : α → ℝ) (c : ℝ) (hS : S.Nonempty) :
    finsetExpect S (fun x => f x + c) = finsetExpect S f + c := by
  have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hS
  rw [finsetExpect, finsetExpect, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- The mean of `f - c` on a nonempty set. -/
theorem finsetExpect_sub_const (S : Finset α) (f : α → ℝ) (c : ℝ) (hS : S.Nonempty) :
    finsetExpect S (fun x => f x - c) = finsetExpect S f - c := by
  have h := finsetExpect_add_const S f (-c) hS
  simpa [sub_eq_add_neg] using h

variable {t : ℕ}

/-- The full-rank tuples of the pinned row sampler run inside `H`: the fibre of the span map
over `H`. -/
def indepRowTuples (D q' : ℕ) (pre : ℕ → F2Vec (Fin t × ι × ι))
    (H : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    Finset (Fin D → F2Vec (Fin t × ι × ι)) :=
  (rowTuples D q' pre H).filter fun r => LinearIndependent (ZMod 2) r

/-- The common fibre size `c₀ = ∏_{j=q*}^{D-1}(2^D - 2^j)` of the span map
(`card_rowTuples_linearIndependent`). -/
def rowFibreCard (D q' : ℕ) : ℕ := ∏ j ∈ Finset.Ico q' D, (2 ^ D - 2 ^ j)

theorem rowFibreCard_pos (D q' : ℕ) : 0 < rowFibreCard D q' := by
  refine Finset.prod_pos fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  have : (2 : ℕ) ^ j < 2 ^ D := Nat.pow_lt_pow_right (by norm_num) hj.2
  omega

/-- Every fibre of the span map over a `D`-dimensional `H` containing the pinned prefix has the
same size `c₀`. -/
theorem card_indepRowTuples (D q' : ℕ) (hq'D : q' ≤ D) (pre : ℕ → F2Vec (Fin t × ι × ι))
    {H : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hHrank : Module.finrank (ZMod 2) H = D) (hHpre : ∀ j < q', pre j ∈ H)
    (hpreLI : LinearIndependent (ZMod 2) fun i : Fin q' => pre (i : ℕ)) :
    (indepRowTuples D q' pre H).card = rowFibreCard D q' := by
  rw [indepRowTuples, card_rowTuples_linearIndependent q' pre H hHpre hpreLI D hq'D, hHrank,
    rowFibreCard]

/-- **The per-`H` collision count of Section 9.**  The sampler run inside `H` puts *all* of its
rows at the index set `{j : P j}` inside a fixed hyperplane `K` of `H` with probability at most
`2^{-#}`, where `#` counts the *free* constrained indices `{j ∈ [q*, D) : P j}`.  This is
`card_rowTuples_constrained_le` divided by the constant fibre count. -/
theorem finsetProb_indepRowTuples_mem_le (D q' : ℕ) (hq'D : q' ≤ D)
    (pre : ℕ → F2Vec (Fin t × ι × ι))
    {H K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hKH : K ≤ H)
    (hKdim : Module.finrank (ZMod 2) K + 1 = Module.finrank (ZMod 2) H)
    (hHrank : Module.finrank (ZMod 2) H = D) (hHpre : ∀ j < q', pre j ∈ H)
    (hpreLI : LinearIndependent (ZMod 2) fun i : Fin q' => pre (i : ℕ))
    (P : ℕ → Prop) [DecidablePred P] :
    finsetProb (indepRowTuples D q' pre H) (fun r => ∀ j : Fin D, P (j : ℕ) → r j ∈ K)
      ≤ (1 / 2 : ℝ) ^ ((Finset.Ico q' D).filter P).card := by
  classical
  have hpos : (0 : ℝ) < (rowFibreCard D q' : ℝ) := by
    exact_mod_cast rowFibreCard_pos D q'
  have hkey := card_rowTuples_constrained_le q' pre hKH hKdim P D hq'D
  rw [hHrank] at hkey
  rw [finsetProb_apply, card_indepRowTuples D q' hq'D pre hHrank hHpre hpreLI,
    indepRowTuples, Finset.filter_filter, div_le_iff₀ hpos, rowFibreCard, Nat.cast_prod]
  exact hkey

/-- The fibre of the span map over `H` is the sampler run inside `H`, conditioned on full rank. -/
theorem filter_pairSpan_eq_indepRowTuples (ℓ D q' : ℕ) (pre : ℕ → F2Vec (Fin t × ι × ι))
    {W H : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hHW : H ≤ W)
    (hHrank : Module.finrank (ZMod 2) H = D) :
    (rowSampleFinset D q' pre W).filter (fun r => pairSpan (shadowH0 ℓ) ℓ r = H)
      = indepRowTuples D q' pre H := by
  classical
  simp only [pairSpan_eq_span_range]
  rw [indepRowTuples, ← filter_span_eq_filter_linearIndependent D q' pre hHW hHrank]

/-- The event `{span ∈ 𝒮}` splits into the fibres over `𝒮`, for an arbitrary further event. -/
theorem card_filter_pairSpan_mem_eq_sum (ℓ D q' : ℕ) (pre : ℕ → F2Vec (Fin t × ι × ι))
    {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (𝒮 : Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))))
    (h𝒮le : ∀ H ∈ 𝒮, H ≤ W) (h𝒮rank : ∀ H ∈ 𝒮, Module.finrank (ZMod 2) H = D)
    (Ev : (Fin D → F2Vec (Fin t × ι × ι)) → Prop) :
    (((rowSampleFinset D q' pre W).filter
        (fun r => pairSpan (shadowH0 ℓ) ℓ r ∈ 𝒮)).filter Ev).card
      = ∑ H ∈ 𝒮, ((indepRowTuples D q' pre H).filter Ev).card := by
  classical
  have hmaps : ∀ r ∈ (((rowSampleFinset D q' pre W).filter
      (fun r => pairSpan (shadowH0 ℓ) ℓ r ∈ 𝒮)).filter Ev),
      pairSpan (shadowH0 ℓ) ℓ r ∈ 𝒮 :=
    fun r hr => (Finset.mem_filter.1 (Finset.mem_filter.1 hr).1).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun H hH => ?_
  congr 1
  rw [← filter_pairSpan_eq_indepRowTuples ℓ D q' pre (h𝒮le H hH) (h𝒮rank H hH)]
  ext r
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨hr, -⟩, hEv⟩, heq⟩
    exact ⟨⟨hr, heq⟩, hEv⟩
  · rintro ⟨⟨hr, heq⟩, hEv⟩
    exact ⟨⟨⟨hr, heq ▸ hH⟩, hEv⟩, heq⟩

/-- The exact count of the event `{span ∈ 𝒮}`: `|𝒮|·c₀`. -/
theorem card_filter_pairSpan_mem (ℓ D q' : ℕ) (hq'D : q' ≤ D)
    (pre : ℕ → F2Vec (Fin t × ι × ι))
    {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hpreLI : LinearIndependent (ZMod 2) fun i : Fin q' => pre (i : ℕ))
    (𝒮 : Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))))
    (h𝒮le : ∀ H ∈ 𝒮, H ≤ W) (h𝒮rank : ∀ H ∈ 𝒮, Module.finrank (ZMod 2) H = D)
    (h𝒮pre : ∀ H ∈ 𝒮, ∀ j < q', pre j ∈ H) :
    ((rowSampleFinset D q' pre W).filter (fun r => pairSpan (shadowH0 ℓ) ℓ r ∈ 𝒮)).card
      = 𝒮.card * rowFibreCard D q' := by
  classical
  have hmaps : ∀ r ∈ (rowSampleFinset D q' pre W).filter
      (fun r => pairSpan (shadowH0 ℓ) ℓ r ∈ 𝒮), pairSpan (shadowH0 ℓ) ℓ r ∈ 𝒮 :=
    fun r hr => (Finset.mem_filter.1 hr).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ H ∈ 𝒮, (((rowSampleFinset D q' pre W).filter
        (fun r => pairSpan (shadowH0 ℓ) ℓ r ∈ 𝒮)).filter
        (fun r => pairSpan (shadowH0 ℓ) ℓ r = H)).card = rowFibreCard D q' := by
    intro H hH
    have heq : ((rowSampleFinset D q' pre W).filter
        (fun r => pairSpan (shadowH0 ℓ) ℓ r ∈ 𝒮)).filter
        (fun r => pairSpan (shadowH0 ℓ) ℓ r = H) = indepRowTuples D q' pre H := by
      rw [← filter_pairSpan_eq_indepRowTuples ℓ D q' pre (h𝒮le H hH) (h𝒮rank H hH)]
      ext r
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hH⟩, h.2⟩⟩
    rw [heq, card_indepRowTuples D q' hq'D pre (h𝒮rank H hH) (h𝒮pre H hH) hpreLI]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- **The exact one-packet probability.**  The row sampler puts mass `c₀/|W|^{D-q*}` on each
`D`-dimensional subspace of `W` containing the pinned prefix, so the probability of landing in a
family `𝒮` is exactly `|𝒮|·c₀/|W|^{D-q*}`.  This is what turns S1 into a statement about the
cardinalities of the shadow families. -/
theorem finsetProb_pairSpan_mem_eq (ℓ D q' : ℕ) (hq'D : q' ≤ D)
    (pre : ℕ → F2Vec (Fin t × ι × ι))
    {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hpreW : ∀ j < q', pre j ∈ W)
    (hpreLI : LinearIndependent (ZMod 2) fun i : Fin q' => pre (i : ℕ))
    (𝒮 : Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))))
    (h𝒮le : ∀ H ∈ 𝒮, H ≤ W) (h𝒮rank : ∀ H ∈ 𝒮, Module.finrank (ZMod 2) H = D)
    (h𝒮pre : ∀ H ∈ 𝒮, ∀ j < q', pre j ∈ H) :
    finsetProb (rowSampleFinset D q' pre W) (fun r => pairSpan (shadowH0 ℓ) ℓ r ∈ 𝒮)
      = (𝒮.card : ℝ) * (rowFibreCard D q' : ℝ)
        / (((2 ^ Module.finrank (ZMod 2) W) ^ (D - q') : ℕ) : ℝ) := by
  classical
  rw [finsetProb_apply, card_filter_pairSpan_mem ℓ D q' hq'D pre hpreLI 𝒮 h𝒮le h𝒮rank h𝒮pre,
    rowSampleFinset_eq_rowTuples, card_rowTuples q' pre W hpreW D hq'D]
  push_cast
  ring

/-- **The conditional law as a mixture.**  Conditioned on the sampled span landing in `𝒮`, the
probability of an arbitrary event is the *average*, over a uniform `H ∈ 𝒮`, of its probability
under the sampler run inside `H`.  (Both sides are `0` when `𝒮` is empty.) -/
theorem condProb_pairSpan_mem_eq_finsetExpect (ℓ D q' : ℕ) (hq'D : q' ≤ D)
    (pre : ℕ → F2Vec (Fin t × ι × ι))
    {W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hpreLI : LinearIndependent (ZMod 2) fun i : Fin q' => pre (i : ℕ))
    (𝒮 : Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))))
    (h𝒮le : ∀ H ∈ 𝒮, H ≤ W) (h𝒮rank : ∀ H ∈ 𝒮, Module.finrank (ZMod 2) H = D)
    (h𝒮pre : ∀ H ∈ 𝒮, ∀ j < q', pre j ∈ H)
    (Ev : (Fin D → F2Vec (Fin t × ι × ι)) → Prop) :
    condProb (rowSampleFinset D q' pre W) (fun r => pairSpan (shadowH0 ℓ) ℓ r ∈ 𝒮) Ev
      = finsetExpect 𝒮 (fun H => finsetProb (indepRowTuples D q' pre H) Ev) := by
  classical
  have hc : ∀ H ∈ 𝒮, finsetProb (indepRowTuples D q' pre H) Ev
      = (((indepRowTuples D q' pre H).filter Ev).card : ℝ) / (rowFibreCard D q' : ℝ) := by
    intro H hH
    rw [finsetProb_apply, card_indepRowTuples D q' hq'D pre (h𝒮rank H hH) (h𝒮pre H hH) hpreLI]
  rw [condProb_eq_finsetProb, finsetProb_apply, finsetExpect, Finset.sum_congr rfl hc,
    ← Finset.sum_div, card_filter_pairSpan_mem_eq_sum ℓ D q' pre 𝒮 h𝒮le h𝒮rank Ev,
    card_filter_pairSpan_mem ℓ D q' hq'D pre hpreLI 𝒮 h𝒮le h𝒮rank h𝒮pre]
  have hc₀ : (0 : ℝ) < (rowFibreCard D q' : ℝ) := by
    exact_mod_cast rowFibreCard_pos D q'
  rcases Finset.eq_empty_or_nonempty 𝒮 with rfl | h𝒮ne
  · simp
  · have hcard : (0 : ℝ) < (𝒮.card : ℝ) := by exact_mod_cast Finset.card_pos.2 h𝒮ne
    push_cast
    field_simp

end SpanMixture

/-! ### Section 6, "homogeneity of `λ`": the block-transposition automorphism

Section 6 needs the level-`d` extension count
of a fixed saturated prefix to be the *same* whichever block is critical.  The construction is the
coordinate automorphism

  `Φ(X)(k, x, y) = X(σ⁻¹ k, τ_{σ⁻¹k}⁻¹ x, τ_{σ⁻¹k}⁻¹ y)`

of the ambient space of `𝒱(ℰ')`, built from a permutation `σ` of the blocks together with
per-block permutations `τ_j` of `ι` carrying `E_j` onto `E_{σ j}` — which exist exactly because
the compared critical blocks have the same size (`ShadowSamplerParams.Es_card_eq`). `Φ` transports
`IsAdvice`, `IsSaturated` and `Mvec` blockwise, hence carries `C_J(d)` onto `C_{σ(J)}(d)`.

Nothing in this section is probabilistic; it is pure transport of Definition 6.13/6.22. -/

section BlockShuffle

variable {T : ℕ}

/-- **A coordinate permutation carrying `S` onto `S'`.**  Two finsets of the same cardinality
inside a fintype are carried onto one another by a permutation of the ambient type: match them,
match their complements, and glue along `Equiv.sumCompl`.  Applied to `S = E_c`, `S' = E_{c'}`. -/
theorem exists_coordPerm {S S' : Finset ι} (h : S.card = S'.card) :
    ∃ e : ι ≃ ι, ∀ x, x ∈ S ↔ e x ∈ S' := by
  classical
  have hc : (Sᶜ).card = (S'ᶜ).card := by
    rw [Finset.card_compl, Finset.card_compl, h]
  set e₁ : {a // a ∈ S} ≃ {a // a ∈ S'} := Finset.equivOfCardEq h with he₁
  set e₂ : {a // ¬ a ∈ S} ≃ {a // ¬ a ∈ S'} :=
    (Equiv.subtypeEquivRight fun a => (Finset.mem_compl (s := S) (a := a)).symm).trans
      ((Finset.equivOfCardEq hc).trans
        (Equiv.subtypeEquivRight fun a => Finset.mem_compl (s := S') (a := a))) with he₂
  refine ⟨(Equiv.sumCompl (fun a => a ∈ S)).symm.trans
    ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (fun a => a ∈ S'))), fun x => ?_⟩
  by_cases hx : x ∈ S
  · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact ⟨fun _ => (e₁ ⟨x, hx⟩).2, fun _ => hx⟩
  · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact ⟨fun hh => absurd hh hx, fun hh => absurd hh (e₂ ⟨x, hx⟩).2⟩

/-- The coordinate action of a permutation of the index type: `(permAct e x) i = x (e⁻¹ i)`. -/
def permAct {κ : Type*} (e : κ ≃ κ) : F2Vec κ ≃ₗ[ZMod 2] F2Vec κ where
  toFun x := fun i => x (e.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := fun i => x (e i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

@[simp] theorem permAct_apply {κ : Type*} (e : κ ≃ κ) (x : F2Vec κ) (i : κ) :
    permAct e x i = x (e.symm i) := rfl

/-- `permAct e` carries `𝔽₂^S` into `𝔽₂^{S'}` when `e` carries `S` onto `S'`. -/
theorem permAct_mem_coordSubspace {S S' : Finset ι} {e : ι ≃ ι}
    (he : ∀ x, x ∈ S ↔ e x ∈ S') {x : F2Vec ι} (hx : x ∈ coordSubspace S) :
    permAct e x ∈ coordSubspace S' := by
  rw [mem_coordSubspace_iff] at hx ⊢
  intro i hi
  refine hx (e.symm i) fun hmem => hi ?_
  have h := (he (e.symm i)).1 hmem
  rwa [Equiv.apply_symm_apply] at h

/-- The cross-support form of `tensorAct_mem_coordSubspace`: the tensor action of two maps
carrying `𝔽₂^S` into `𝔽₂^{S'}` carries `𝔽₂^{S×S}` into `𝔽₂^{S'×S'}`. -/
theorem tensorAct_mem_coordSubspace' {S S' : Finset ι} {L R : F2Vec ι →ₗ[ZMod 2] F2Vec ι}
    (hL : ∀ x ∈ coordSubspace S, L x ∈ coordSubspace S')
    (hR : ∀ x ∈ coordSubspace S, R x ∈ coordSubspace S')
    {X : F2Vec (ι × ι)} (hX : X ∈ coordSubspace (S ×ˢ S)) :
    tensorAct L R X ∈ coordSubspace (S' ×ˢ S') := by
  rw [tensorAct_apply]
  refine Submodule.sum_mem _ fun q _ => ?_
  by_cases hq : q ∈ S ×ˢ S
  · rw [Finset.mem_product] at hq
    exact Submodule.smul_mem _ _ (tensorOf_mem_coordSubspace
      (hL _ (stdBasis_mem_coordSubspace hq.1)) (hR _ (stdBasis_mem_coordSubspace hq.2)))
  · rw [mem_coordSubspace_iff] at hX
    rw [hX q hq, zero_smul]
    exact Submodule.zero_mem _

/-- A family of blockwise linear maps applied *through* a permutation of the blocks: the image of
block `j` is placed in block `σ j`. -/
def blockPermActLin (σ : Equiv.Perm (Fin T))
    (θ : Fin T → (F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι))) :
    F2Vec (Fin T × ι × ι) →ₗ[ZMod 2] F2Vec (Fin T × ι × ι) :=
  ∑ j : Fin T, (block (σ j)).comp ((θ j).comp (unblock j))

theorem blockPermActLin_apply (σ : Equiv.Perm (Fin T))
    (θ : Fin T → (F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι))) (Z : F2Vec (Fin T × ι × ι)) :
    blockPermActLin σ θ Z = ∑ j : Fin T, block (σ j) (θ j (unblock j Z)) := by
  simp [blockPermActLin, LinearMap.sum_apply]

theorem unblock_blockPermActLin (σ : Equiv.Perm (Fin T))
    (θ : Fin T → (F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι))) (k : Fin T)
    (Z : F2Vec (Fin T × ι × ι)) :
    unblock k (blockPermActLin σ θ Z) = θ (σ.symm k) (unblock (σ.symm k) Z) := by
  rw [blockPermActLin_apply, map_sum, Finset.sum_eq_single (σ.symm k)]
  · rw [Equiv.apply_symm_apply]
    exact unblock_block_self k _
  · intro j _ hj
    refine unblock_block_of_ne (fun hkj => hj ?_) _
    rw [hkj, Equiv.symm_apply_apply]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The blockwise action of a family of linear **equivalences**, through a permutation of the
blocks. -/
def blockPermAct (σ : Equiv.Perm (Fin T))
    (θ : Fin T → (F2Vec (ι × ι) ≃ₗ[ZMod 2] F2Vec (ι × ι))) :
    F2Vec (Fin T × ι × ι) ≃ₗ[ZMod 2] F2Vec (Fin T × ι × ι) :=
  LinearEquiv.ofLinear
    (blockPermActLin σ fun j => (θ j : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι)))
    (blockPermActLin σ.symm fun m =>
      ((θ (σ.symm m)).symm : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι)))
    (by
      refine LinearMap.ext fun Z => blockwise_ext fun k => ?_
      rw [LinearMap.comp_apply, unblock_blockPermActLin, unblock_blockPermActLin]
      simp)
    (by
      refine LinearMap.ext fun Z => blockwise_ext fun k => ?_
      rw [LinearMap.comp_apply, unblock_blockPermActLin, unblock_blockPermActLin]
      simp)

@[simp] theorem blockPermAct_apply (σ : Equiv.Perm (Fin T))
    (θ : Fin T → (F2Vec (ι × ι) ≃ₗ[ZMod 2] F2Vec (ι × ι))) (Z : F2Vec (Fin T × ι × ι)) :
    blockPermAct σ θ Z
      = blockPermActLin σ (fun j => (θ j : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι))) Z := rfl

/-- **The block-transposition automorphism `Φ` of Section 6**,
`Φ(X)(k, x, y) = X(σ⁻¹ k, τ_{σ⁻¹k}⁻¹ x, τ_{σ⁻¹k}⁻¹ y)`: block `j` is transported by the coordinate
permutation `τ_j` in both factors and placed in block `σ j`. -/
def shuffleAmbient (σ : Equiv.Perm (Fin T)) (τ : Fin T → (ι ≃ ι)) :
    F2Vec (Fin T × ι × ι) ≃ₗ[ZMod 2] F2Vec (Fin T × ι × ι) :=
  blockPermAct σ fun j => tensorActEquiv (permAct (τ j)) (permAct (τ j))

theorem unblock_shuffleAmbient (σ : Equiv.Perm (Fin T)) (τ : Fin T → (ι ≃ ι))
    (k : Fin T) (Z : F2Vec (Fin T × ι × ι)) :
    unblock k (shuffleAmbient σ τ Z)
      = tensorAct (permAct (τ (σ.symm k)) : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
          (permAct (τ (σ.symm k))) (unblock (σ.symm k) Z) := by
  rw [shuffleAmbient, blockPermAct_apply, unblock_blockPermActLin]
  rfl

/-- The advice-level block transposition: move block `σ⁻¹ m`'s data to block `m`, transporting it
by the coordinate permutation. -/
def shuffleAdvice (σ : Equiv.Perm (Fin T)) (τ : Fin T → (ι ≃ ι)) {d q : ℕ}
    (A : MixedAdvice ι T d q) : MixedAdvice ι T d q where
  tensor m b := tensorAct (permAct (τ (σ.symm m)) : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
    (permAct (τ (σ.symm m))) (A.tensor (σ.symm m) b)
  vec m i := permAct (τ (σ.symm m)) (A.vec (σ.symm m) i)

@[simp] theorem shuffleAdvice_vec (σ : Equiv.Perm (Fin T)) (τ : Fin T → (ι ≃ ι)) {d q : ℕ}
    (A : MixedAdvice ι T d q) (m : Fin T) (i : Fin q) :
    (shuffleAdvice σ τ A).vec m i = permAct (τ (σ.symm m)) (A.vec (σ.symm m) i) := rfl

@[simp] theorem shuffleAdvice_tensor (σ : Equiv.Perm (Fin T)) (τ : Fin T → (ι ≃ ι)) {d q : ℕ}
    (A : MixedAdvice ι T d q) (m : Fin T) (b : Fin d) :
    (shuffleAdvice σ τ A).tensor m b
      = tensorAct (permAct (τ (σ.symm m)) : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
          (permAct (τ (σ.symm m))) (A.tensor (σ.symm m) b) := rfl

theorem shuffleAdvice_vec_eq_twistVec (σ : Equiv.Perm (Fin T)) (τ : Fin T → (ι ≃ ι)) {d q : ℕ}
    (A : MixedAdvice ι T d q) (m : Fin T) :
    (shuffleAdvice σ τ A).vec m
      = twistVec (permAct (τ (σ.symm m)) : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
          (permAct (τ (σ.symm m))) (A.vec (σ.symm m)) := by
  funext i
  simp only [twistVec, shuffleAdvice_vec]
  by_cases h : (i : ℕ) % 2 = 0 <;> simp [h]

/-- **`Φ` lifts to advice**: the mixed-code parameterization `Mvec` of the shuffled advice
`shuffleAdvice σ τ A` at the critical set `σ(J)` is `Φ` applied to the parameterization of `A` at
`J`. -/
theorem Mvec_shuffleAdvice (σ : Equiv.Perm (Fin T)) (τ : Fin T → (ι ≃ ι)) {d q : ℕ}
    (J : Finset (Fin T)) (s : ℕ) (A : MixedAdvice ι T d q) (u : F2Vec (Fin d)) :
    Mvec (J.image σ) s (shuffleAdvice σ τ A) u = shuffleAmbient σ τ (Mvec J s A u) := by
  classical
  refine blockwise_ext fun k => ?_
  rw [unblock_shuffleAmbient]
  by_cases hk : σ.symm k ∈ J
  · have hkJ : k ∈ J.image σ :=
      Finset.mem_image.2 ⟨σ.symm k, hk, Equiv.apply_symm_apply σ k⟩
    rw [unblock_Mvec hkJ, unblock_Mvec hk, shuffleAdvice_vec_eq_twistVec, Lvec_twistVec]
  · have hkJ : k ∉ J.image σ := by
      intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      rw [Equiv.symm_apply_apply] at hk
      exact hk ha
    rw [unblock_Mvec_noncrit hkJ, unblock_Mvec_noncrit hk, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul]; rfl

theorem isSatAdvice_shuffleAdvice {Es : Fin T → Finset ι} {σ : Equiv.Perm (Fin T)}
    {τ : Fin T → (ι ≃ ι)} (hτ : ∀ j x, x ∈ Es j ↔ τ j x ∈ Es (σ j))
    {d s q : ℕ} {J : Finset (Fin T)} {A : MixedAdvice ι T d q}
    (hA : IsSatAdvice d s J Es A) :
    IsSatAdvice d s (J.image σ) Es (shuffleAdvice σ τ A) := by
  classical
  have hmem : ∀ m : Fin T, m ∈ J.image σ ↔ σ.symm m ∈ J := by
    intro m
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      rwa [Equiv.symm_apply_apply]
    · intro h
      exact Finset.mem_image.2 ⟨σ.symm m, h, Equiv.apply_symm_apply σ m⟩
  have hEsm : ∀ m : Fin T, Es (σ (σ.symm m)) = Es m := fun m => by rw [Equiv.apply_symm_apply]
  refine ⟨⟨fun m hm => ⟨fun b => ?_, fun i => ?_⟩, fun m hm => ⟨fun i => ?_, fun b => ?_⟩⟩,
    fun m hm => ?_⟩
  · have hk : σ.symm m ∉ J := fun h => hm ((hmem m).2 h)
    have h := tensorAct_mem_coordSubspace' (S := Es (σ.symm m)) (S' := Es (σ (σ.symm m)))
      (L := (permAct (τ (σ.symm m)) : F2Vec ι →ₗ[ZMod 2] F2Vec ι))
      (R := (permAct (τ (σ.symm m)) : F2Vec ι →ₗ[ZMod 2] F2Vec ι))
      (fun _ hx => permAct_mem_coordSubspace (hτ (σ.symm m)) hx)
      (fun _ hx => permAct_mem_coordSubspace (hτ (σ.symm m)) hx)
      ((hA.1.1 (σ.symm m) hk).1 b)
    rw [hEsm m] at h
    exact h
  · have hk : σ.symm m ∉ J := fun h => hm ((hmem m).2 h)
    rw [shuffleAdvice_vec, (hA.1.1 (σ.symm m) hk).2 i, map_zero]
  · have hk : σ.symm m ∈ J := (hmem m).1 hm
    have h := permAct_mem_coordSubspace (hτ (σ.symm m)) ((hA.1.2 (σ.symm m) hk).1 i)
    rw [hEsm m] at h
    exact h
  · have hk : σ.symm m ∈ J := (hmem m).1 hm
    rw [shuffleAdvice_tensor, (hA.1.2 (σ.symm m) hk).2 b, map_zero]
  · have hk : σ.symm m ∈ J := (hmem m).1 hm
    rw [shuffleAdvice_vec_eq_twistVec]
    exact isSaturated_twistVec (L := permAct (τ (σ.symm m))) (R := permAct (τ (σ.symm m)))
      (hA.2 (σ.symm m) hk)

/-- **`Φ` carries `C_J(d)` onto `C_{σ(J)}(d)`**, when each `τ_j` carries `E_j` onto `E_{σ j}`. -/
theorem codeAt_map_shuffle {Es : Fin T → Finset ι} {σ : Equiv.Perm (Fin T)}
    {τ : Fin T → (ι ≃ ι)} (hτ : ∀ j x, x ∈ Es j ↔ τ j x ∈ Es (σ j))
    {R d : ℕ} {J : Finset (Fin T)} {K : Submodule (ZMod 2) (F2Vec (Fin T × ι × ι))}
    (hK : CodeAt J Es R d K) :
    CodeAt (J.image σ) Es R d
      (K.map (shuffleAmbient σ τ : F2Vec (Fin T × ι × ι) →ₗ[ZMod 2] F2Vec (Fin T × ι × ι))) := by
  obtain ⟨A, hA, rfl⟩ := hK
  refine ⟨shuffleAdvice σ τ A, isSatAdvice_shuffleAdvice hτ hA, ?_⟩
  simp only [sigmaAdv]
  rw [← LinearMap.range_comp]
  congr 1
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.comp_apply, mvecLin_apply, mvecLin_apply]
  exact Mvec_shuffleAdvice σ τ J _ A u

/-- When `σ` is an involution and `τ_{σ k}` inverts `τ_k`, the automorphism `Φ` is an
involution. -/
theorem shuffleAmbient_involutive {σ : Equiv.Perm (Fin T)} {τ : Fin T → (ι ≃ ι)}
    (hσ : σ.symm = σ) (hτ2 : ∀ k x, τ (σ k) (τ k x) = x) (Z : F2Vec (Fin T × ι × ι)) :
    shuffleAmbient σ τ (shuffleAmbient σ τ Z) = Z := by
  refine blockwise_ext fun k => ?_
  rw [unblock_shuffleAmbient, unblock_shuffleAmbient, hσ]
  have hσσ : σ (σ k) = k := by
    have h := σ.symm_apply_apply k
    rwa [hσ] at h
  rw [hσσ, ← LinearMap.comp_apply, tensorAct_comp]
  have hid : (permAct (τ (σ k)) : F2Vec ι →ₗ[ZMod 2] F2Vec ι).comp
      (permAct (τ k) : F2Vec ι →ₗ[ZMod 2] F2Vec ι) = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    funext i
    show x ((τ k).symm ((τ (σ k)).symm i)) = x i
    congr 1
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
    exact (hτ2 k i).symm
  rw [hid, tensorAct_id, LinearMap.id_apply]

end BlockShuffle


/-! ### Shadow-family counts for Sections 6-9

The mixture lemma `condProb_pairSpan_mem_eq_finsetExpect` and the exact formula
`finsetProb_pairSpan_mem_eq` reduce S1-S3 to counts and averages over the shadow families. This
section proves those counts and averages, following Sections 6-9. -/

section ShadowSampler

variable {cs : ℕ → Fin t} {Es : Fin t → Finset ι} {ℓ s b q' D w M : ℕ}
  {Q Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
  {Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {pre : ℕ → F2Vec (Fin t × ι × ι)}

/-- The event `A_i` (`shadowUpperEvent`) is the event that the sampled span lies in the `i`-th
shadow family.  It is stated as an equality of functions so that it can be rewritten inside
`finsetProb` and `condProb`, where the event is an argument. -/
theorem shadowUpperEvent_eq (cs : ℕ → Fin t) (Es : Fin t → Finset ι) (ℓ s b : ℕ) {D : ℕ}
    (Q Q' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (i : ℕ) :
    shadowUpperEvent cs Es ℓ s b Q Q' Ws i (D := D)
      = fun r => pairSpan (shadowH0 ℓ) ℓ r ∈ shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i) := rfl

/-- Every member of the `i`-th shadow family lies in the common zoom-out `W`. -/
theorem shadowFinset_le_W (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i : ℕ} (hi : i ∈ Finset.range M) :
    ∀ H ∈ shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i), H ≤ W :=
  fun _ hH => le_trans (mem_shadowFinset.1 hH).2.1 (hpar.Ws_le_W i hi)

/-- Every member of a shadow family at level `D` has dimension `D`. -/
theorem shadowFinset_finrank (c : Fin t) (Es : Fin t → Finset ι) (ℓ s D b : ℕ)
    (Q Q' Z : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    ∀ H ∈ shadowFinset c Es ℓ s D b Q Q' Z, Module.finrank (ZMod 2) H = D :=
  fun _ hH => (mem_shadowFinset.1 hH).2.2.1

/-- Every member of a shadow family contains `Q*`, hence the pinned prefix. -/
theorem shadowFinset_pre_mem (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    (c : Fin t) (Z : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (d : ℕ) :
    ∀ H ∈ shadowFinset c Es ℓ s d b Q Q' Z, ∀ j < q', pre j ∈ H := by
  intro H hH j hj
  have hinf : H ⊓ Q = Q' := (mem_shadowFinset.1 hH).2.2.2.1
  have hmem : pre j ∈ Q' := by
    rw [← hpar.pre_span]
    exact Submodule.subset_span ⟨j, hj, rfl⟩
  rw [← hinf] at hmem
  exact (Submodule.mem_inf.1 hmem).1

/-- **The `i`-th shadow family is nonempty.**  The proof is that of `prob_shadowUpperEvent_pos`:
the nonemptiness half of Theorem 4.1 (`ShadowSamplerParams.exists_upper_code`) produces an upper
code space `K` with `Q ≤ K ≤ W_i`, and §5's deletion construction (`exists_rows_span_shadow`) turns
it into a shadow member. -/
theorem shadowFinset_nonempty (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i : ℕ} (hi : i ∈ Finset.range M) :
    (shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)).Nonempty := by
  obtain ⟨K, hK, hQK, hKW⟩ := hpar.exists_upper_code hi
  have hKrank : Module.finrank (ZMod 2) K = D + b :=
    CodeAt.finrank_eq ⟨cs i, Finset.mem_singleton_self _⟩ hpar.pos_mult
      (by have := hpar.prefix_lt; omega) hK
  obtain ⟨r, hrK, -, hinf, hsup, hrank⟩ := exists_rows_span_shadow hpar hKrank hQK
  have hspanK : Submodule.span (ZMod 2) (Set.range r) ≤ K :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hrK j)
  refine ⟨Submodule.span (ZMod 2) (Set.range r), mem_shadowFinset.2 ⟨?_, ?_, hrank, hinf, ?_⟩⟩
  · exact le_trans hspanK (le_trans hKW (hpar.Ws_le_packet i hi))
  · exact le_trans hspanK hKW
  · rw [hsup, shadowScale_eq_satMult ℓ D b s hpar.upper_le]
    exact hK

/-- **The exact probability of `A_i`**, from the constant-fibre count: `|Sh_i|·c₀/|W|^{D-q*}`. -/
theorem prob_shadowUpperEvent_eq
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i : ℕ} (hi : i ∈ Finset.range M) :
    finsetProb (rowSampleFinset D q' pre W) (shadowUpperEvent cs Es ℓ s b Q Q' Ws i)
      = ((shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)).card : ℝ) * (rowFibreCard D q' : ℝ)
        / (((2 ^ Module.finrank (ZMod 2) W) ^ (D - q') : ℕ) : ℝ) := by
  rw [shadowUpperEvent_eq]
  exact finsetProb_pairSpan_mem_eq ℓ D q' hpar.prefix_lt.le pre hpar.pre_mem_W hpar.pre_indep _
    (shadowFinset_le_W hpar hi) (shadowFinset_finrank _ _ _ _ _ _ _ _ _)
    (shadowFinset_pre_mem hpar _ _ _)

/-- **The exact probability of `A_i ∩ A_j`**: the two-packet event is again a span-membership
event, for the *intersection* of the two shadow families. -/
theorem prob_shadowUpperEvent_pair_eq
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i j : ℕ} (hi : i ∈ Finset.range M) :
    finsetProb (rowSampleFinset D q' pre W)
        (fun r => shadowUpperEvent cs Es ℓ s b Q Q' Ws i r ∧
          shadowUpperEvent cs Es ℓ s b Q Q' Ws j r)
      = (((shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)) ∩
            (shadowFinset (cs j) Es ℓ s D b Q Q' (Ws j))).card : ℝ) * (rowFibreCard D q' : ℝ)
        / (((2 ^ Module.finrank (ZMod 2) W) ^ (D - q') : ℕ) : ℝ) := by
  classical
  rw [finsetProb_congr (rowSampleFinset D q' pre W)
    (E' := fun r => pairSpan (shadowH0 ℓ) ℓ r ∈
      (shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)) ∩
        (shadowFinset (cs j) Es ℓ s D b Q Q' (Ws j)))
    (fun r _ => by rw [Finset.mem_inter]; exact Iff.rfl)]
  refine finsetProb_pairSpan_mem_eq ℓ D q' hpar.prefix_lt.le pre hpar.pre_mem_W hpar.pre_indep _
    (fun H hH => shadowFinset_le_W hpar hi H (Finset.mem_inter.1 hH).1)
    (fun H hH => shadowFinset_finrank _ _ _ _ _ _ _ _ _ H (Finset.mem_inter.1 hH).1)
    (fun H hH => shadowFinset_pre_mem hpar _ _ _ H (Finset.mem_inter.1 hH).1)

/-! #### Section 6: the one- and two-packet counts

These cardinality estimates feed S1 through `prob_shadowUpperEvent_eq`. Equation (6.3) uses
Theorem 4.1, the constant-fibre count and `card_codeExt_crit_congr`; Equation (6.5) also uses
the two-critical count and the product identity `card_codeExt_pair_mul`. -/

/-- **Section 6, "homogeneity of `λ`".**  If `Q` is a level-`p` code both for the critical set
`{c}` and for `{c'}`, and the blocks `E_c`, `E_{c'}` have the same size, then `Q` has the same
number of level-`d` extensions for `{c}` as for `{c'}` (assuming `p ≤ d`, positive saturation
multiplicity and `2^d ∣ R`).

The construction, carried out in the `BlockShuffle` section above: the coordinate automorphism
`Φ = shuffleAmbient σ τ` of `𝒱(ℰ')`'s ambient space built from the transposition `σ = (c c')` of
blocks together with a permutation `ρ : ι ≃ ι` carrying `E_c` onto `E_{c'}` (which exists because
`hEs` makes the two blocks the same size), acting by
`Φ(X)(k, x, y) = X(σ⁻¹ k, τ_{σ⁻¹k}⁻¹ x, τ_{σ⁻¹k}⁻¹ y)` with `τ_c = ρ`, `τ_{c'} = ρ⁻¹` and
`τ_k = id` elsewhere.  It carries codes for `{c}` to codes for `{c'}` (`IsAdvice`, `IsSaturated`
and `Mvec` all transport blockwise, `codeAt_map_shuffle`), and with this `τ` it is an involution
(`shuffleAmbient_involutive`), so `K ↦ Φ(K)` is a bijection from the extensions of `Q` for `{c}`
onto the extensions of `Φ(Q)` for `{c'}`.  Since `Φ(Q)` and `Q` are both level-`p` codes for
`{c'}`, `card_codeExt_eq` (which uses `hpd`, `hs` and `hdvd`) shows that they have the same number
of extensions. -/
theorem card_codeExt_crit_congr {T p d R : ℕ} {Es : Fin T → Finset ι} (c c' : Fin T)
    (hEs : (Es c).card = (Es c').card)
    (hpd : p ≤ d) (hs : 0 < satMult R d) (hdvd : 2 ^ d ∣ R)
    {Q : Submodule (ZMod 2) (F2Vec (Fin T × ι × ι))}
    (hQ : CodeAt (critOne c) Es R p Q) (hQ' : CodeAt (critOne c') Es R p Q) :
    (codeExt (critOne c) Es R d Q).card = (codeExt (critOne c') Es R d Q).card := by
  classical
  rcases eq_or_ne c c' with rfl | hcc
  · rfl
  obtain ⟨ρ, hρ⟩ := exists_coordPerm hEs
  obtain ⟨σ, τ, hσsymm, hσc, hσc', hτ, hτ2⟩ :
      ∃ (σ : Equiv.Perm (Fin T)) (τ : Fin T → (ι ≃ ι)),
        σ.symm = σ ∧ σ c = c' ∧ σ c' = c ∧
          (∀ j x, x ∈ Es j ↔ τ j x ∈ Es (σ j)) ∧ (∀ k x, τ (σ k) (τ k x) = x) := by
    refine ⟨Equiv.swap c c',
      fun k => if k = c then ρ else if k = c' then ρ.symm else Equiv.refl ι,
      Equiv.symm_swap c c', Equiv.swap_apply_left c c', Equiv.swap_apply_right c c', ?_, ?_⟩
    · intro j x
      rcases eq_or_ne j c with rfl | hjc
      · simp only [if_pos rfl, Equiv.swap_apply_left]
        exact hρ x
      rcases eq_or_ne j c' with rfl | hjc'
      · simp only [if_neg hjc, if_pos rfl, Equiv.swap_apply_right]
        constructor
        · intro hx
          exact (hρ (ρ.symm x)).2 (by rwa [Equiv.apply_symm_apply])
        · intro hx
          have h := (hρ (ρ.symm x)).1 hx
          rwa [Equiv.apply_symm_apply] at h
      · simp only [if_neg hjc, if_neg hjc', Equiv.swap_apply_of_ne_of_ne hjc hjc',
          Equiv.refl_apply]
    · intro k x
      rcases eq_or_ne k c with rfl | hkc
      · simp only [if_pos rfl, Equiv.swap_apply_left, if_neg (Ne.symm hcc)]
        exact ρ.symm_apply_apply x
      rcases eq_or_ne k c' with rfl | hkc'
      · simp only [if_neg hkc, if_pos rfl, Equiv.swap_apply_right]
        exact ρ.apply_symm_apply x
      · simp only [if_neg hkc, if_neg hkc', Equiv.swap_apply_of_ne_of_ne hkc hkc',
          Equiv.refl_apply, if_neg hkc, if_neg hkc']
  set Ψ : F2Vec (Fin T × ι × ι) ≃ₗ[ZMod 2] F2Vec (Fin T × ι × ι) := shuffleAmbient σ τ with hΨ
  have hinv : ∀ Z, Ψ (Ψ Z) = Z := fun Z => shuffleAmbient_involutive hσsymm hτ2 Z
  have hcomp : (Ψ : F2Vec (Fin T × ι × ι) →ₗ[ZMod 2] F2Vec (Fin T × ι × ι)).comp
      (Ψ : F2Vec (Fin T × ι × ι) →ₗ[ZMod 2] F2Vec (Fin T × ι × ι)) = LinearMap.id :=
    LinearMap.ext hinv
  have hmapmap : ∀ X : Submodule (ZMod 2) (F2Vec (Fin T × ι × ι)),
      (X.map (Ψ : F2Vec (Fin T × ι × ι) →ₗ[ZMod 2] F2Vec (Fin T × ι × ι))).map
        (Ψ : F2Vec (Fin T × ι × ι) →ₗ[ZMod 2] F2Vec (Fin T × ι × ι)) = X := by
    intro X
    rw [← Submodule.map_comp, hcomp, Submodule.map_id]
  have himg : (critOne c).image σ = critOne c' := by
    rw [critOne, Finset.image_singleton, hσc]
  have himg' : (critOne c').image σ = critOne c := by
    rw [critOne, Finset.image_singleton, hσc']
  have hΨinj : Function.Injective
      (⇑(Ψ : F2Vec (Fin T × ι × ι) →ₗ[ZMod 2] F2Vec (Fin T × ι × ι))) := Ψ.injective
  have hcard1 : (codeExt (critOne c) Es R d Q).card
      = (codeExt (critOne c') Es R d
          (Q.map (Ψ : F2Vec (Fin T × ι × ι) →ₗ[ZMod 2] F2Vec (Fin T × ι × ι)))).card := by
    refine Finset.card_bij
      (fun K _ => K.map (Ψ : F2Vec (Fin T × ι × ι) →ₗ[ZMod 2] F2Vec (Fin T × ι × ι))) ?_ ?_ ?_
    · intro K hK
      rw [mem_codeExt] at hK ⊢
      refine ⟨?_, Submodule.map_mono hK.2⟩
      have h := codeAt_map_shuffle (τ := τ) hτ hK.1
      rwa [himg] at h
    · intro K _ K' _ h
      exact Submodule.map_injective_of_injective hΨinj h
    · intro K' hK'
      rw [mem_codeExt] at hK'
      refine ⟨K'.map (Ψ : F2Vec (Fin T × ι × ι) →ₗ[ZMod 2] F2Vec (Fin T × ι × ι)),
        mem_codeExt.2 ⟨?_, ?_⟩, hmapmap K'⟩
      · have h := codeAt_map_shuffle (τ := τ) hτ hK'.1
        rwa [himg'] at h
      · have h := Submodule.map_mono
          (f := (Ψ : F2Vec (Fin T × ι × ι) →ₗ[ZMod 2] F2Vec (Fin T × ι × ι))) hK'.2
        rwa [hmapmap Q] at h
  rw [hcard1]
  refine card_codeExt_eq ⟨c', Finset.mem_singleton_self _⟩ hpd hs hdvd ?_ hQ'
  have h := codeAt_map_shuffle (τ := τ) hτ hQ
  rwa [himg] at h

/-- **Section 6, "Homogeneity of `λ`" and Equation (6.3).**  The `M` petals have the same
one-packet count up to the relative error `(1+ε)/(1-ε) ≤ 11/9` of Theorem 4.1.

The constant comes from two inputs: (i) the constant-fibre count
`card_shadowFinset_eq` turns `|Sh_i|` into `2^{b(D-q*)}·#{K ∈ C_{c_i}(D+b) : Q ⊆ K ⊆ W_i}`, and
Theorem 4.1 (`prob_code_le_bounds`) puts that count in `[9/10, 11/10]·2^{-w(D-q*)}·N_i` at
`ε ≤ 1/10`; and (ii) *homogeneity*, `N_i = N_j`, is `card_codeExt_crit_congr`.
The ratio of these endpoints is exactly `(11/10)/(9/10) = 11/9`. -/
theorem card_shadowFinset_le_ratio
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i j : ℕ} (hi : i ∈ Finset.range M) (hj : j ∈ Finset.range M) :
    ((shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)).card : ℝ)
      ≤ (11 / 9 : ℝ) * ((shadowFinset (cs j) Es ℓ s D b Q Q' (Ws j)).card : ℝ) := by
  classical
  have hmass : shadowTotalMass ℓ s = 2 ^ (2 * ℓ) * s := rfl
  have hDq : q' < D := hpar.prefix_lt
  have hdvd : 2 ^ (D + b) ∣ 2 ^ (2 * ℓ) * s := by rw [← hmass]; exact hpar.mass_dvd
  have hsat : 0 < satMult (2 ^ (2 * ℓ) * s) (D + b) := by rw [← hmass]; exact hpar.pos_mult
  have hcodimle : 2 * w + 1 ≤ satMult (2 ^ (2 * ℓ) * s) (D + b) := by
    rw [← hmass]; exact hpar.codim_le_mult
  have hmassle : ∀ c : Fin t, satMass (2 ^ (2 * ℓ) * s) (D + b) ≤ (Es c).card := by
    intro c
    rw [← hmass]
    exact hpar.mass_le_card c
  have hQcode : ∀ k ∈ Finset.range M,
      CodeAt (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (q' + b) Q := by
    intro k hk
    rw [← hmass]
    exact hpar.codeAt_critOne hk
  have heps : ∀ k ∈ Finset.range M,
      epsExt (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (q' + b) (D + b) w ≤ 1 / 10 := by
    intro k hk
    rw [← hmass]
    exact hpar.eps_small k hk (D + b) w (by omega) le_rfl (by omega)
  have hexp : D + b - (q' + b) = D - q' := by omega
  -- Theorem 4.1 at each petal, with the code count in the denominator
  have hbnd : ∀ k ∈ Finset.range M,
      (9 / 10 : ℝ) * ((1 / 2 : ℝ) ^ (w * (D - q'))
          * ((codeExt (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ))
        ≤ (((codeExt (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
            (fun K => K ≤ Ws k)).card : ℝ)
      ∧ (((codeExt (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
            (fun K => K ≤ Ws k)).card : ℝ)
        ≤ (11 / 10 : ℝ) * ((1 / 2 : ℝ) ^ (w * (D - q'))
            * ((codeExt (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ)) := by
    intro k hk
    have hJne : (critOne (cs k)).Nonempty := ⟨cs k, Finset.mem_singleton_self _⟩
    have hNpos : 0 < (codeExt (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card :=
      Finset.card_pos.2
        (codeExt_nonempty hJne (by omega) hdvd (fun c _ => hmassle c) (hQcode k hk))
    have hNR : (0 : ℝ)
        < ((codeExt (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ) := by
      exact_mod_cast hNpos
    have hfe : (codeFinset (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (D + b)).filter
        (fun K => Q ≤ K) = codeExt (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (D + b) Q := by
      ext K
      simp only [Finset.mem_filter, mem_codeFinset, mem_codeExt]
    have hb := prob_code_le_bounds hJne (hpar.critOne_ne_univ hk) hpar.Es_nonempty
      (show q' + b < D + b by omega) hdvd hsat (by omega) (fun c _ => hmassle c)
      (by linarith [heps k hk]) (hQcode k hk) (hpar.Ws_le_packet k hk) (hpar.Q_le_Ws k hk)
      (hpar.Ws_codim k hk)
    rw [condProb_eq_finsetProb, finsetProb_eq_card_div, hfe, hexp] at hb
    have hApos : (0 : ℝ) < (1 / 2 : ℝ) ^ (w * (D - q')) := by positivity
    have he0 := epsExt_nonneg (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (q' + b) (D + b) w
    have he1 := heps k hk
    constructor
    · have h := hb.1
      rw [le_div_iff₀ hNR] at h
      nlinarith [h, hApos, hNR]
    · have h := hb.2
      rw [div_le_iff₀ hNR] at h
      nlinarith [h, hApos, hNR]
  -- homogeneity of the extension count across critical blocks
  have hhom : (codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card
      = (codeExt (critOne (cs j)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card :=
    card_codeExt_crit_congr (cs i) (cs j) (hpar.Es_card_eq i hi j hj) (by omega) hsat hdvd
      (hQcode i hi) (hQcode j hj)
  -- the constant-fibre count on both petals
  have hbi : (shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)).card
      = 2 ^ (b * (D - q'))
        * ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
            (fun K => K ≤ Ws i)).card :=
    card_shadowFinset_eq hpar.b_le_one hpar.upper_le (by omega) (by omega) hsat
      hpar.Q'_le_Q hpar.finrank_Q hpar.finrank_Q' (hpar.Q_le_Ws i hi) (hpar.Ws_le_packet i hi)
  have hbj : (shadowFinset (cs j) Es ℓ s D b Q Q' (Ws j)).card
      = 2 ^ (b * (D - q'))
        * ((codeExt (critOne (cs j)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
            (fun K => K ≤ Ws j)).card :=
    card_shadowFinset_eq hpar.b_le_one hpar.upper_le (by omega) (by omega) hsat
      hpar.Q'_le_Q hpar.finrank_Q hpar.finrank_Q' (hpar.Q_le_Ws j hj) (hpar.Ws_le_packet j hj)
  rw [hbi, hbj]
  push_cast
  have hmpos : (0 : ℝ) < (2 : ℝ) ^ (b * (D - q')) := by positivity
  have hAnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (w * (D - q'))
      * ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ) := by positivity
  have hup := (hbnd i hi).2
  have hlo := (hbnd j hj).1
  rw [hhom] at hup hAnn
  nlinarith [hup, hlo, hmpos, hAnn]

/-- **`ε` at a two-element critical set.**  Only the saturation defect `δ_sat` of Equation (4.1)
depends on the critical set, and it is a *sum over `J`*; the extension part is common.  So the
two-critical error is at most the sum of the two one-critical ones — §12's "the saturation part is
at most `1/32`, since there are at most two critical blocks". -/
theorem epsExt_pair_le {T : ℕ} {Es : Fin T → Finset ι} {R p d w : ℕ} {c c' : Fin T} (hcc : c ≠ c')
    {x : ℝ} (h1 : epsExt (critOne c) Es R p d w ≤ x)
    (h2 : epsExt (critOne c') Es R p d w ≤ x) :
    epsExt ({c, c'} : Finset (Fin T)) Es R p d w ≤ 2 * x := by
  classical
  have hdelta : deltaSat ({c, c'} : Finset (Fin T)) Es (satMass R d)
      = deltaSat (critOne c) Es (satMass R d) + deltaSat (critOne c') Es (satMass R d) := by
    simp only [deltaSat, critOne]
    rw [Finset.sum_insert (by simpa using hcc), Finset.sum_singleton, Finset.sum_singleton]
  have hX : (0 : ℝ) ≤ (1 + (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d)) ^ (d - p) - 1 := by
    have hb0 : (0 : ℝ) ≤ (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d) := by positivity
    have h : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d)) ^ (d - p) :=
      one_le_pow₀ (by linarith)
    linarith
  simp only [epsExt, hdelta, mul_add] at h1 h2 ⊢
  linarith

/-- **Theorem 4.1 at one petal, lower half**, as used in Equation (6.5):
`(9/10)·2^{-w(D-q*)}·N_k ≤ #{K ∈ C_{c_k}(D+b) : Q ≤ K ≤ W_k}`, where `N_k` is the number of
`K ∈ C_{c_k}(D+b)` containing `Q`. -/
theorem card_codeExt_filter_ge
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {k : ℕ} (hk : k ∈ Finset.range M) :
    (9 / 10 : ℝ) * ((1 / 2 : ℝ) ^ (w * (D - q'))
        * ((codeExt (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ))
      ≤ (((codeExt (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
          (fun K => K ≤ Ws k)).card : ℝ) := by
  classical
  have hmass : shadowTotalMass ℓ s = 2 ^ (2 * ℓ) * s := rfl
  have hDq : q' < D := hpar.prefix_lt
  have hdvd : 2 ^ (D + b) ∣ 2 ^ (2 * ℓ) * s := by rw [← hmass]; exact hpar.mass_dvd
  have hsat : 0 < satMult (2 ^ (2 * ℓ) * s) (D + b) := by rw [← hmass]; exact hpar.pos_mult
  have hcodimle : 2 * w + 1 ≤ satMult (2 ^ (2 * ℓ) * s) (D + b) := by
    rw [← hmass]; exact hpar.codim_le_mult
  have hmassle : ∀ c : Fin t, satMass (2 ^ (2 * ℓ) * s) (D + b) ≤ (Es c).card := by
    intro c; rw [← hmass]; exact hpar.mass_le_card c
  have hQcode : CodeAt (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (q' + b) Q := by
    rw [← hmass]; exact hpar.codeAt_critOne hk
  have heps : epsExt (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (q' + b) (D + b) w ≤ 1 / 10 := by
    rw [← hmass]; exact hpar.eps_small k hk (D + b) w (by omega) le_rfl (by omega)
  have hexp : D + b - (q' + b) = D - q' := by omega
  have hJne : (critOne (cs k)).Nonempty := ⟨cs k, Finset.mem_singleton_self _⟩
  have hNpos : 0 < (codeExt (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card :=
    Finset.card_pos.2 (codeExt_nonempty hJne (by omega) hdvd (fun c _ => hmassle c) hQcode)
  have hNR : (0 : ℝ) < ((codeExt (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ) := by
    exact_mod_cast hNpos
  have hfe : (codeFinset (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (D + b)).filter
      (fun K => Q ≤ K) = codeExt (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (D + b) Q := by
    ext K
    simp only [Finset.mem_filter, mem_codeFinset, mem_codeExt]
  have hb := prob_code_le_bounds hJne (hpar.critOne_ne_univ hk) hpar.Es_nonempty
    (show q' + b < D + b by omega) hdvd hsat (by omega) (fun c _ => hmassle c)
    (by linarith) hQcode (hpar.Ws_le_packet k hk) (hpar.Q_le_Ws k hk) (hpar.Ws_codim k hk)
  rw [condProb_eq_finsetProb, finsetProb_eq_card_div, hfe, hexp] at hb
  have hApos : (0 : ℝ) < (1 / 2 : ℝ) ^ (w * (D - q')) := by positivity
  have he0 := epsExt_nonneg (critOne (cs k)) Es (2 ^ (2 * ℓ) * s) (q' + b) (D + b) w
  have h := hb.1
  rw [le_div_iff₀ hNR] at h
  nlinarith [h, hApos, hNR]

/-- **Theorem 4.1 at the two-critical family, upper half.**  Applied at `J = {c_i, c_j}` and at
any codimension `w_ij ≤ 2w + 1` of `W_i ∩ W_j` in `𝒱(ℰ')`.  The sunflower condition gives
`w_ij = 2w - codim_{𝒱(ℰ')} W ≤ 2w`, which is why `ShadowSamplerParams.eps_small` is quantified
over every `w' ≤ 2w + 1`.  The error constant is `1/5` rather than `1/10` because `δ_sat` sums over
the two critical blocks (`epsExt_pair_le`); `6/5 ≤ 81/50` still leaves room for the constant `2`
of Equation (6.5). -/
theorem card_codeExt_pair_filter_le
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i j : ℕ} (hi : i ∈ Finset.range M) (hj : j ∈ Finset.range M) (hij : i ≠ j) {wij : ℕ}
    (hwij : Module.finrank (ZMod 2) ↥(Ws i ⊓ Ws j) + wij
      = Module.finrank (ZMod 2) (packetSpace Es))
    (hwijle : wij ≤ 2 * w + 1) :
    (((codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
        (fun K => K ≤ Ws i ⊓ Ws j)).card : ℝ)
      ≤ (6 / 5 : ℝ) * ((1 / 2 : ℝ) ^ (wij * (D - q'))
          * ((codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ)) := by
  classical
  have hmass : shadowTotalMass ℓ s = 2 ^ (2 * ℓ) * s := rfl
  have hDq : q' < D := hpar.prefix_lt
  have hdvd : 2 ^ (D + b) ∣ 2 ^ (2 * ℓ) * s := by rw [← hmass]; exact hpar.mass_dvd
  have hsat : 0 < satMult (2 ^ (2 * ℓ) * s) (D + b) := by rw [← hmass]; exact hpar.pos_mult
  have hcodimle : 2 * w + 1 ≤ satMult (2 ^ (2 * ℓ) * s) (D + b) := by
    rw [← hmass]; exact hpar.codim_le_mult
  have hmassle : ∀ c : Fin t, satMass (2 ^ (2 * ℓ) * s) (D + b) ≤ (Es c).card := by
    intro c; rw [← hmass]; exact hpar.mass_le_card c
  have hcij : cs i ≠ cs j := hpar.cs_inj i hi j hj hij
  have hsub : ({cs i, cs j} : Finset (Fin t)) ⊆ critPool cs M := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact mem_critPool hi
    · rw [Finset.mem_singleton] at hx'
      subst hx'
      exact mem_critPool hj
  have hQpair : CodeAt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (q' + b) Q := by
    rw [← hmass]; exact hpar.codeAt_pair hi hj
  have hpairne : ({cs i, cs j} : Finset (Fin t)) ≠ Finset.univ := fun h =>
    hpar.pool_ne_univ (Finset.eq_univ_of_forall fun x =>
      hsub (by rw [h]; exact Finset.mem_univ x))
  have hJne : ({cs i, cs j} : Finset (Fin t)).Nonempty := ⟨cs i, Finset.mem_insert_self _ _⟩
  have hepsi : epsExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (q' + b) (D + b) wij ≤ 1 / 10 := by
    rw [← hmass]; exact hpar.eps_small i hi (D + b) wij (by omega) le_rfl hwijle
  have hepsj : epsExt (critOne (cs j)) Es (2 ^ (2 * ℓ) * s) (q' + b) (D + b) wij ≤ 1 / 10 := by
    rw [← hmass]; exact hpar.eps_small j hj (D + b) wij (by omega) le_rfl hwijle
  have heps : epsExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (q' + b) (D + b) wij
      ≤ 1 / 5 := by
    have h := epsExt_pair_le (Es := Es) (R := 2 ^ (2 * ℓ) * s) (p := q' + b) (d := D + b)
      (w := wij) hcij hepsi hepsj
    linarith
  have hexp : D + b - (q' + b) = D - q' := by omega
  have hNpos : 0 < (codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card :=
    Finset.card_pos.2 (codeExt_nonempty hJne (by omega) hdvd (fun c _ => hmassle c) hQpair)
  have hNR : (0 : ℝ)
      < ((codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ) := by
    exact_mod_cast hNpos
  have hfe : (codeFinset ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b)).filter
      (fun K => Q ≤ K) = codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q := by
    ext K
    simp only [Finset.mem_filter, mem_codeFinset, mem_codeExt]
  have hZpacket : Ws i ⊓ Ws j ≤ packetSpace Es :=
    le_trans inf_le_left (hpar.Ws_le_packet i hi)
  have hb := prob_code_le_bounds hJne hpairne hpar.Es_nonempty
    (show q' + b < D + b by omega) hdvd hsat (by omega) (fun c _ => hmassle c)
    (by linarith) hQpair hZpacket (le_inf (hpar.Q_le_Ws i hi) (hpar.Q_le_Ws j hj)) hwij
  rw [condProb_eq_finsetProb, finsetProb_eq_card_div, hfe, hexp] at hb
  have he0 := epsExt_nonneg ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (q' + b) (D + b)
    wij
  have hApos : (0 : ℝ) < (1 / 2 : ℝ) ^ (wij * (D - q')) := by positivity
  have h := hb.2
  rw [div_le_iff₀ hNR] at h
  nlinarith [h, hApos, hNR]

/-! #### Section 5 in tuple form, and Section 6's `λ²`

Section 5's "the shadow event is *exactly* the saturated-code condition on the augmented tuple"
says more than the constant-fibre count: read on an ordered tuple, the level-`d` code condition
at a critical block `c` is a condition on the **block-`c` components of the tuple alone**
(`codeAt_span_iff_blockFrame`).  Since the packet space is the direct sum of its blocks, two such
conditions at distinct blocks are independent under uniform sampling, which is Section 6's
`λ²` (`card_codeExt_pair_mul`).

The independence is proved by `card_swap_indep`, a counting lemma that replaces a Fubini
decomposition of the sample space by a *resampling* operation on one component. -/

/-- **Independence from a resampling operation.**  Let `S` be a finite sample space carrying a
component map `π`, and `sw x Y` the operation replacing `x`'s component by `Y`.  Assume that
`sw x Y ∈ S` for `x ∈ S` and `Y ∈ π(S)`, that `π (sw x Y) = Y`, `sw (sw x Y) Y' = sw x Y'` and
`sw x (π x) = x`, and that `E` ignores the component (`E (sw x Y) ↔ E x`).  Then `E` and any event
`G ∘ π` of the component alone are independent:

  `#{E ∧ G∘π}·|S| = #{E}·#{G∘π}`.

This is the counting form of "two events reading disjoint blocks factor"; no product
decomposition of `S` is needed. -/
theorem card_swap_indep {α β : Type*} [DecidableEq β] (S : Finset α) (π : α → β) (E : α → Prop)
    (G : β → Prop) (sw : α → β → α)
    (hsw : ∀ x ∈ S, ∀ Y ∈ S.image π, sw x Y ∈ S)
    (hswπ : ∀ x Y, π (sw x Y) = Y)
    (hswsw : ∀ x Y Y', sw (sw x Y) Y' = sw x Y')
    (hswid : ∀ x, sw x (π x) = x)
    (hE : ∀ x Y, E (sw x Y) ↔ E x) :
    (S.filter (fun x => E x ∧ G (π x))).card * S.card
      = (S.filter E).card * (S.filter (fun x => G (π x))).card := by
  classical
  rcases Finset.eq_empty_or_nonempty S with rfl | hS
  · simp
  obtain ⟨x₀, hx₀⟩ := hS
  set I := S.image π with hI
  have hY₀ : π x₀ ∈ I := Finset.mem_image_of_mem _ hx₀
  have hIpos : 0 < I.card := Finset.card_pos.2 ⟨π x₀, hY₀⟩
  have key : ∀ (p : α → Prop) (hpd : DecidablePred p), (∀ x Y, p (sw x Y) ↔ p x) →
      (@Finset.filter α p hpd S).card * (I.filter G).card
        = (S.filter (fun x => p x ∧ G (π x))).card * I.card := by
    intro p hpd hp
    have hconst : ∀ Y ∈ I, ∀ Y' ∈ I,
        (S.filter (fun x => p x ∧ π x = Y)).card
          = (S.filter (fun x => p x ∧ π x = Y')).card := by
      intro Y hY Y' hY'
      refine Finset.card_bij (fun x _ => sw x Y') ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hsw x hx.1 Y' hY', (hp x Y').2 hx.2.1, hswπ x Y'⟩
      · intro x hx x' hx' h
        rw [Finset.mem_filter] at hx hx'
        have e1 : sw (sw x Y') Y = x := by rw [hswsw, ← hx.2.2, hswid]
        have e2 : sw (sw x' Y') Y = x' := by rw [hswsw, ← hx'.2.2, hswid]
        rw [← e1, ← e2, h]
      · intro z hz
        rw [Finset.mem_filter] at hz
        refine ⟨sw z Y, ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨hsw z hz.1 Y hY, (hp z Y).2 hz.2.1, hswπ z Y⟩
        · rw [hswsw, ← hz.2.2, hswid]
    have hfiber : ∀ (q : α → Prop) (hq : DecidablePred q),
        (@Finset.filter α q hq S).card
          = ∑ Y ∈ I, (S.filter (fun x => q x ∧ π x = Y)).card := by
      intro q hq
      have hmaps : ∀ x ∈ (@Finset.filter α q hq S), π x ∈ I :=
        fun x hx => Finset.mem_image_of_mem _ (Finset.mem_filter.1 hx).1
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun Y _ => ?_
      congr 1
      ext x
      simp only [Finset.mem_filter]
      tauto
    have h1 : (@Finset.filter α p hpd S).card
        = I.card * (S.filter (fun x => p x ∧ π x = π x₀)).card := by
      rw [hfiber p hpd, Finset.sum_congr rfl (fun Y hY => hconst Y hY (π x₀) hY₀),
        Finset.sum_const, smul_eq_mul]
    have h2 : (S.filter (fun x => p x ∧ G (π x))).card
        = (I.filter G).card * (S.filter (fun x => p x ∧ π x = π x₀)).card := by
      rw [hfiber (fun x => p x ∧ G (π x)) _]
      have hstep : ∀ Y ∈ I,
          (S.filter (fun x => (p x ∧ G (π x)) ∧ π x = Y)).card
            = if G Y then (S.filter (fun x => p x ∧ π x = π x₀)).card else 0 := by
        intro Y hY
        by_cases hG : G Y
        · rw [if_pos hG, ← hconst Y hY (π x₀) hY₀]
          congr 1
          ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hx, ⟨hp', -⟩, hπ⟩; exact ⟨hx, hp', hπ⟩
          · rintro ⟨hx, hp', hπ⟩; exact ⟨hx, ⟨hp', hπ ▸ hG⟩, hπ⟩
        · rw [if_neg hG, Finset.card_eq_zero]
          refine Finset.filter_false_of_mem ?_
          rintro x hx ⟨⟨-, hGx⟩, hπ⟩
          exact hG (hπ ▸ hGx)
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [h1, h2]
    ring
  have kE := key E (fun a => Classical.propDecidable (E a)) hE
  have kT := key (fun _ => True) (fun _ => instDecidableTrue) (fun _ _ => Iff.rfl)
  rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at kT
  rw [show (S.filter (fun x => (fun _ : α => True) x ∧ G (π x))) = S.filter (fun x => G (π x))
    from by congr 1; ext x; simp only [true_and]] at kT
  refine Nat.eq_of_mul_eq_mul_right hIpos ?_
  calc (S.filter (fun x => E x ∧ G (π x))).card * S.card * I.card
      = S.card * ((S.filter (fun x => E x ∧ G (π x))).card * I.card) := by ring
    _ = S.card * ((S.filter E).card * (I.filter G).card) := by rw [kE]
    _ = (S.filter E).card * (S.card * (I.filter G).card) := by ring
    _ = (S.filter E).card * ((S.filter (fun x => G (π x))).card * I.card) := by rw [kT]
    _ = (S.filter E).card * (S.filter (fun x => G (π x))).card * I.card := by ring

/-- The linear map `u ↦ ∑_m u_m·T_m` attached to an ordered tuple. -/
def tupleLin {d : ℕ} (T : Fin d → F2Vec (Fin t × ι × ι)) :
    F2Vec (Fin d) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι) :=
  ∑ m : Fin d, (LinearMap.proj m : F2Vec (Fin d) →ₗ[ZMod 2] ZMod 2).smulRight (T m)

theorem tupleLin_apply {d : ℕ} (T : Fin d → F2Vec (Fin t × ι × ι)) (u : F2Vec (Fin d)) :
    tupleLin T u = ∑ m : Fin d, u m • T m := by
  simp [tupleLin, LinearMap.sum_apply]

theorem tupleLin_stdBasis {d : ℕ} (T : Fin d → F2Vec (Fin t × ι × ι)) (m : Fin d) :
    tupleLin T (stdBasis m) = T m := by
  rw [tupleLin_apply, Finset.sum_eq_single m]
  · simp [stdBasis]
  · intro m' _ hm'
    simp [stdBasis, hm']
  · intro h; exact absurd (Finset.mem_univ m) h

theorem range_tupleLin {d : ℕ} (T : Fin d → F2Vec (Fin t × ι × ι)) :
    LinearMap.range (tupleLin T) = Submodule.span (ZMod 2) (Set.range T) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    rw [tupleLin_apply]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact ⟨stdBasis m, tupleLin_stdBasis T m⟩

theorem tupleLin_injective {d : ℕ} {T : Fin d → F2Vec (Fin t × ι × ι)}
    (h : LinearIndependent (ZMod 2) T) : Function.Injective (tupleLin T) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker, tupleLin_apply] at hu
  have hz := (Fintype.linearIndependent_iff.1 h) u hu
  funext m
  exact hz m

/-- The block components of a packet vector lie in the block's coordinate subspace. -/
theorem unblock_mem_of_mem_packetSpace {Es : Fin t → Finset ι} (j : Fin t)
    {z : F2Vec (Fin t × ι × ι)} (hz : z ∈ packetSpace Es) :
    unblock j z ∈ coordSubspace (Es j ×ˢ Es j) := by
  rw [packetSpace, mem_coordSubspace_iff] at hz
  rw [mem_coordSubspace_iff]
  intro p hp
  refine hz (j, p) fun hmem => hp ?_
  exact Finset.mem_product.2 (mem_packetIndex.1 hmem)

/-- **Section 5, tuple form**: the critical-block frame condition.  `BlockFrame c Es d sd X`
asserts that `X m = Lvec d sd V (e_m)` for every `m`, for some saturated level-`d` advice sequence
`V` with entries in `𝔽₂^{E_c}`: the tuple `X` of block-`c` components is the image of the standard
basis under a saturated level-`d` parameterization. -/
def BlockFrame (c : Fin t) (Es : Fin t → Finset ι) (d sd : ℕ)
    (X : Fin d → F2Vec (ι × ι)) : Prop :=
  ∃ V : Fin (advLength d sd) → F2Vec ι, IsSaturated d sd V ∧
    (∀ m, V m ∈ coordSubspace (Es c)) ∧ ∀ m : Fin d, X m = Lvec d sd V (stdBasis m)

/-- **Section 5's tuple form of the code condition.**  For a `d`-tuple `T` (`d > 0`) whose rows
all lie in the packet space, and positive saturation multiplicity, the span of `T` lies in
`C_c(d)` if and only if the block-`c` components of `T` satisfy `BlockFrame`.  Nothing outside the
block `c` enters, which is what makes two such conditions at distinct blocks independent
(`card_codeExt_pair_mul`). -/
theorem codeAt_span_iff_blockFrame {c : Fin t} {Es : Fin t → Finset ι} {R d : ℕ}
    (hd : 0 < d) (hs : 0 < satMult R d)
    {T : Fin d → F2Vec (Fin t × ι × ι)} (hT : ∀ m, T m ∈ packetSpace Es) :
    CodeAt (critOne c) Es R d (Submodule.span (ZMod 2) (Set.range T))
      ↔ BlockFrame c Es d (satMult R d) (fun m => unblock c (T m)) := by
  classical
  have hcJ : c ∈ critOne c := Finset.mem_singleton_self c
  constructor
  · rintro ⟨A, hA, hspan⟩
    have hKrank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range T)) = d := by
      rw [← hspan]
      exact finrank_sigmaAdv ⟨c, hcJ⟩ hs hd hA
    have hTli : LinearIndependent (ZMod 2) T :=
      linearIndependent_of_le_finrank_span T (Submodule.span (ZMod 2) (Set.range T)) le_rfl
        (by rw [hKrank]; simp)
    have hinjT : Function.Injective (tupleLin T) := tupleLin_injective hTli
    have hinjA : Function.Injective (mvecLin (critOne c) (satMult R d) A) :=
      mvecLin_injective ⟨c, hcJ⟩ hs hd hA
    set K := Submodule.span (ZMod 2) (Set.range T) with hK
    have hrangeA : LinearMap.range (mvecLin (critOne c) (satMult R d) A) = K := hspan
    have hrangeT : LinearMap.range (tupleLin T) = K := range_tupleLin T
    set eA : F2Vec (Fin d) ≃ₗ[ZMod 2] ↥K :=
      (LinearEquiv.ofInjective _ hinjA).trans (LinearEquiv.ofEq _ _ hrangeA) with heA
    set eT : F2Vec (Fin d) ≃ₗ[ZMod 2] ↥K :=
      (LinearEquiv.ofInjective _ hinjT).trans (LinearEquiv.ofEq _ _ hrangeT) with heT
    set g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d) := eT.trans eA.symm with hg
    have hAv : ∀ v, ((eA v : ↥K) : F2Vec (Fin t × ι × ι))
        = mvecLin (critOne c) (satMult R d) A v := fun _ => rfl
    have hTv : ∀ u, ((eT u : ↥K) : F2Vec (Fin t × ι × ι)) = tupleLin T u := fun _ => rfl
    have hgv : ∀ u, Mvec (critOne c) (satMult R d) A (g u) = tupleLin T u := by
      intro u
      have hsy : eA (g u) = eT u := by rw [hg]; simp
      have h := congrArg (fun z : ↥K => (z : F2Vec (Fin t × ι × ι))) hsy
      rw [hAv, hTv, mvecLin_apply] at h
      exact h
    refine ⟨reparamVec (satMult R d) g (A.vec c),
      isSaturated_reparamVec g (hA.2 c hcJ), fun m => (hA.1.2 c hcJ).1 _, fun m => ?_⟩
    rw [Lvec_reparamVec, ← unblock_Mvec hcJ (satMult R d) A, hgv, tupleLin_stdBasis]
  · rintro ⟨V, hVsat, hVmem, hVeq⟩
    refine ⟨⟨fun j b => if j = c then 0 else unblock j (T b), fun j => if j = c then V else 0⟩,
      ⟨⟨fun j hj => ⟨fun b => ?_, fun m => ?_⟩, fun j hj => ⟨fun m => ?_, fun b => ?_⟩⟩,
        fun j hj => ?_⟩, ?_⟩
    · have hjc : j ≠ c := by simpa using hj
      show (if j = c then (0 : F2Vec (ι × ι)) else unblock j (T b))
        ∈ coordSubspace (Es j ×ˢ Es j)
      rw [if_neg hjc]
      exact unblock_mem_of_mem_packetSpace j (hT b)
    · have hjc : j ≠ c := by simpa using hj
      show (if j = c then V else 0) m = 0
      rw [if_neg hjc]
      rfl
    · have hjc : j = c := by simpa using hj
      show (if j = c then V else 0) m ∈ coordSubspace (Es j)
      rw [if_pos hjc, hjc]
      exact hVmem m
    · have hjc : j = c := by simpa using hj
      show (if j = c then (0 : F2Vec (ι × ι)) else unblock j (T b)) = 0
      rw [if_pos hjc]
    · have hjc : j = c := by simpa using hj
      show IsSaturated d (satMult R d) (if j = c then V else 0)
      rw [if_pos hjc]
      exact hVsat
    · rw [sigmaAdv_eq_span_rho]
      congr 1
      refine congrArg Set.range (funext fun m => ?_)
      show Mvec (critOne c) (satMult R d)
        (⟨fun j b => if j = c then 0 else unblock j (T b), fun j => if j = c then V else 0⟩ :
          MixedAdvice ι t d (advLength d (satMult R d))) (stdBasis m) = T m
      refine blockwise_ext fun k => ?_
      by_cases hk : k = c
      · subst hk
        rw [unblock_Mvec hcJ]
        show Lvec d (satMult R d) (if k = k then V else 0) (stdBasis m) = unblock k (T m)
        rw [if_pos rfl, ← hVeq m]
      · have hknc : k ∉ critOne c := by simpa using hk
        rw [unblock_Mvec_noncrit hknc]
        have hstep : ∀ b : Fin d,
            (stdBasis m : F2Vec (Fin d)) b •
                (if k = c then (0 : F2Vec (ι × ι)) else unblock k (T b))
              = (stdBasis m : F2Vec (Fin d)) b • unblock k (T b) := by
          intro b; rw [if_neg hk]
        rw [show (∑ b : Fin d, (stdBasis m : F2Vec (Fin d)) b •
              (⟨fun j b => if j = c then 0 else unblock j (T b),
                fun j => if j = c then V else 0⟩ :
                MixedAdvice ι t d (advLength d (satMult R d))).tensor k b)
            = ∑ b : Fin d, (stdBasis m : F2Vec (Fin d)) b • unblock k (T b) from
          Finset.sum_congr rfl fun b _ => hstep b]
        rw [Finset.sum_eq_single m]
        · simp [stdBasis]
        · intro b _ hb; simp [stdBasis, hb]
        · intro h; exact absurd (Finset.mem_univ m) h

/-- The augmented tuple has `b` more rows *and* `b` more pinned rows than the shadow tuple, and
each of its `D - q*` free steps gains a factor `2^b`: `c₁ = 2^{b(D-q*)}·c₀`. -/
theorem rowFibreCard_add (D q' b : ℕ) :
    rowFibreCard (D + b) (q' + b) = 2 ^ (b * (D - q')) * rowFibreCard D q' := by
  rw [rowFibreCard, rowFibreCard, ← Finset.prod_Ico_add' (fun k => 2 ^ (D + b) - 2 ^ k) q' D b]
  have hstep : ∀ k ∈ Finset.Ico q' D, (2 ^ (D + b) - 2 ^ (k + b)) = 2 ^ b * (2 ^ D - 2 ^ k) := by
    intro k _
    rw [pow_add, pow_add, Nat.mul_sub]
    ring_nf
  rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
    ← pow_mul]

/-- **Section 6's `λ²`: the two critical code events are independent in the packet space.**

Reading it as a probability: run the row sampler of Equation (9.2) inside the **whole** packet
space `𝒱(ℰ')` (dimension `n`, so `(2^n)^{D-q*}` free row tuples).  Then
`P(A_i) = 2^{b(D-q*)}·N_i·c₀/(2^n)^{D-q*}` by `card_shadowFinset_eq` and
`finsetProb_pairSpan_mem_eq`, and likewise for `A_j` and, by `card_shadowFinset_inter_eq`, for
`A_i ∩ A_j` with `N_{ij}`.  The identity below is exactly `P(A_i ∩ A_j) = P(A_i)·P(A_j)` after
clearing `2^{b(D-q*)}` and one `c₀`.

The proof runs on the **augmented** tuple: `d = D + b` rows of which the first `p = q* + b` are a
pinned basis of `Q`.  By `codeAt_span_iff_blockFrame` (Section 5) the level-`d` code event at a
critical block `c` reads only the block-`c` components of that tuple, so `card_swap_indep` — with
the resampling operation that replaces block `c_j` of a tuple — factors the two events exactly.
`card_filter_pairSpan_mem` turns each of the three tuple counts into `N_J·c₁`, and
`rowFibreCard_add` converts `c₁` to `2^{b(D-q*)}·c₀`.  The product spaces `V_i` of Section 6 are
needed only to carry the *zoom-outs*; for the unrestricted counts here the full packet space
suffices. -/
theorem card_codeExt_pair_mul
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i j : ℕ} (hi : i ∈ Finset.range M) (hj : j ∈ Finset.range M) (hij : i ≠ j) :
    (codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card
        * (2 ^ Module.finrank (ZMod 2) (packetSpace Es)) ^ (D - q')
      = 2 ^ (b * (D - q'))
          * (codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card
          * (codeExt (critOne (cs j)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card
          * rowFibreCard D q' := by
  classical
  have hmass : shadowTotalMass ℓ s = 2 ^ (2 * ℓ) * s := rfl
  have hDq : q' < D := hpar.prefix_lt
  have hsat : 0 < satMult (2 ^ (2 * ℓ) * s) (D + b) := by rw [← hmass]; exact hpar.pos_mult
  have hcij : cs i ≠ cs j := hpar.cs_inj i hi j hj hij
  have hQP : Q ≤ packetSpace Es := le_trans (hpar.Q_le_Ws i hi) (hpar.Ws_le_packet i hi)
  -- a pinned basis of `Q`, of length `p = q* + b`
  obtain ⟨v, hvli, hvQ, -⟩ := exists_fin_extend (W := Q) (m := 0) (n := q' + b)
    (Nat.zero_le _) (le_of_eq hpar.finrank_Q.symm) Fin.elim0 linearIndependent_empty_type
    (fun k => k.elim0)
  have hvspan : Submodule.span (ZMod 2) (Set.range v) = Q := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨m, rfl⟩; exact hvQ m
    · rw [finrank_span_eq_card hvli, Fintype.card_fin, hpar.finrank_Q]
  set pre₂ : ℕ → F2Vec (Fin t × ι × ι) :=
    fun k => if h : k < q' + b then v ⟨k, h⟩ else 0 with hpre₂def
  have hpre₂v : ∀ m : Fin (q' + b), pre₂ (m : ℕ) = v m := by
    intro m
    rw [hpre₂def]
    simp only [dif_pos m.2]
  have hpre₂li : LinearIndependent (ZMod 2) fun m : Fin (q' + b) => pre₂ (m : ℕ) := by
    rw [funext hpre₂v]
    exact hvli
  have hpre₂Q : ∀ k, k < q' + b → pre₂ k ∈ Q := by
    intro k hk
    rw [hpre₂def]
    simp only [dif_pos hk]
    exact hvQ _
  have hpre₂P : ∀ k, k < q' + b → pre₂ k ∈ packetSpace Es := fun k hk => hQP (hpre₂Q k hk)
  -- the sample space of augmented tuples
  set S := rowSampleFinset (D + b) (q' + b) pre₂ (packetSpace Es) with hS
  have hmemS : ∀ T ∈ S, (∀ m, T m ∈ packetSpace Es) ∧
      ∀ m : Fin (D + b), (m : ℕ) < q' + b → T m = pre₂ (m : ℕ) := by
    intro T hT
    rw [hS, rowSampleFinset_eq_rowTuples, mem_rowTuples] at hT
    exact hT
  have hQspan : ∀ T ∈ S, Q ≤ Submodule.span (ZMod 2) (Set.range T) := by
    intro T hT
    rw [← hvspan, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    have hm : ((⟨(m : ℕ), by omega⟩ : Fin (D + b)) : ℕ) < q' + b := m.2
    have hTm := (hmemS T hT).2 ⟨(m : ℕ), by omega⟩ hm
    rw [show pre₂ (((⟨(m : ℕ), by omega⟩ : Fin (D + b)) : ℕ)) = v m from hpre₂v m] at hTm
    exact Submodule.subset_span ⟨⟨(m : ℕ), by omega⟩, hTm⟩
  have hScard : S.card = (2 ^ Module.finrank (ZMod 2) (packetSpace Es)) ^ (D - q') := by
    rw [hS, rowSampleFinset_eq_rowTuples,
      card_rowTuples (q' + b) pre₂ (packetSpace Es) hpre₂P (D + b) (by omega),
      show D + b - (q' + b) = D - q' from by omega]
  -- each tuple count is `N_J · c₁`
  have hcount : ∀ J : Finset (Fin t), J.Nonempty →
      (S.filter (fun T => CodeAt J Es (2 ^ (2 * ℓ) * s) (D + b)
          (Submodule.span (ZMod 2) (Set.range T)))).card
        = (codeExt J Es (2 ^ (2 * ℓ) * s) (D + b) Q).card * rowFibreCard (D + b) (q' + b) := by
    intro J hJne
    have hfc := card_filter_pairSpan_mem 0 (D + b) (q' + b) (by omega) pre₂
      (W := packetSpace Es) hpre₂li (codeExt J Es (2 ^ (2 * ℓ) * s) (D + b) Q)
      (fun H hH => CodeAt.le_packetSpace (mem_codeExt.1 hH).1)
      (fun H hH => CodeAt.finrank_eq hJne hsat (by omega) (mem_codeExt.1 hH).1)
      (fun H hH k hk => (mem_codeExt.1 hH).2 (hpre₂Q k hk))
    rw [← hfc, ← hS]
    congr 1
    refine Finset.filter_congr fun T hT => ?_
    rw [pairSpan_eq_span_range, mem_codeExt]
    exact ⟨fun h => ⟨h, hQspan T hT⟩, fun h => h.1⟩
  -- the swap-independence at the two critical blocks
  have hind := card_swap_indep S (fun T => fun m => unblock (cs j) (T m))
    (fun T => BlockFrame (cs i) Es (D + b) (satMult (2 ^ (2 * ℓ) * s) (D + b))
      (fun m => unblock (cs i) (T m)))
    (fun X => BlockFrame (cs j) Es (D + b) (satMult (2 ^ (2 * ℓ) * s) (D + b)) X)
    (fun T Y => fun m => T m - block (cs j) (unblock (cs j) (T m)) + block (cs j) (Y m))
    ?_ ?_ ?_ ?_ ?_
  · -- rewrite the three filters into code conditions
    have hE : ∀ T ∈ S,
        (BlockFrame (cs i) Es (D + b) (satMult (2 ^ (2 * ℓ) * s) (D + b))
            (fun m => unblock (cs i) (T m)))
          ↔ CodeAt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b)
              (Submodule.span (ZMod 2) (Set.range T)) :=
      fun T hT => (codeAt_span_iff_blockFrame (by omega) hsat (hmemS T hT).1).symm
    have hG : ∀ T ∈ S,
        (BlockFrame (cs j) Es (D + b) (satMult (2 ^ (2 * ℓ) * s) (D + b))
            (fun m => unblock (cs j) (T m)))
          ↔ CodeAt (critOne (cs j)) Es (2 ^ (2 * ℓ) * s) (D + b)
              (Submodule.span (ZMod 2) (Set.range T)) :=
      fun T hT => (codeAt_span_iff_blockFrame (by omega) hsat (hmemS T hT).1).symm
    have hsubi : critOne (cs i) ⊆ ({cs i, cs j} : Finset (Fin t)) := by
      intro x hx
      simp only [critOne, Finset.mem_singleton] at hx
      simp [hx]
    have hsubj : critOne (cs j) ⊆ ({cs i, cs j} : Finset (Fin t)) := by
      intro x hx
      simp only [critOne, Finset.mem_singleton] at hx
      simp [hx]
    have heq1 : S.filter (fun T =>
          (BlockFrame (cs i) Es (D + b) (satMult (2 ^ (2 * ℓ) * s) (D + b))
            (fun m => unblock (cs i) (T m))) ∧
          BlockFrame (cs j) Es (D + b) (satMult (2 ^ (2 * ℓ) * s) (D + b))
            (fun m => unblock (cs j) (T m)))
        = S.filter (fun T => CodeAt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b)
            (Submodule.span (ZMod 2) (Set.range T))) := by
      refine Finset.filter_congr fun T hT => ?_
      rw [hE T hT, hG T hT]
      exact ⟨fun h => CodeAt_pair hsat (by omega) h.1 h.2,
        fun h => ⟨CodeAt.mono hsubi h, CodeAt.mono hsubj h⟩⟩
    have heq2 : S.filter (fun T =>
          BlockFrame (cs i) Es (D + b) (satMult (2 ^ (2 * ℓ) * s) (D + b))
            (fun m => unblock (cs i) (T m)))
        = S.filter (fun T => CodeAt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b)
            (Submodule.span (ZMod 2) (Set.range T))) := Finset.filter_congr hE
    have heq3 : S.filter (fun T =>
          BlockFrame (cs j) Es (D + b) (satMult (2 ^ (2 * ℓ) * s) (D + b))
            (fun m => unblock (cs j) (T m)))
        = S.filter (fun T => CodeAt (critOne (cs j)) Es (2 ^ (2 * ℓ) * s) (D + b)
            (Submodule.span (ZMod 2) (Set.range T))) := Finset.filter_congr hG
    rw [heq1, heq2, heq3, hcount _ ⟨cs i, Finset.mem_insert_self _ _⟩,
      hcount _ ⟨cs i, Finset.mem_singleton_self _⟩,
      hcount _ ⟨cs j, Finset.mem_singleton_self _⟩, hScard] at hind
    have hc₁ : 0 < rowFibreCard (D + b) (q' + b) := rowFibreCard_pos _ _
    have hcancel := Nat.eq_of_mul_eq_mul_right hc₁ (by
      calc (codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card
              * (2 ^ Module.finrank (ZMod 2) (packetSpace Es)) ^ (D - q')
              * rowFibreCard (D + b) (q' + b)
          = (codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card
              * rowFibreCard (D + b) (q' + b)
              * (2 ^ Module.finrank (ZMod 2) (packetSpace Es)) ^ (D - q') := by ring
        _ = (codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card
              * rowFibreCard (D + b) (q' + b)
              * ((codeExt (critOne (cs j)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card
                  * rowFibreCard (D + b) (q' + b)) := hind
        _ = (codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card
              * (codeExt (critOne (cs j)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card
              * rowFibreCard (D + b) (q' + b)
              * rowFibreCard (D + b) (q' + b) := by ring)
    rw [hcancel, rowFibreCard_add]
    ring
  · -- `sw` lands back in the sample space
    intro T hT Y hY
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hY
    rw [hS, rowSampleFinset_eq_rowTuples, mem_rowTuples]
    refine ⟨fun m => ?_, fun m hm => ?_⟩
    · refine Submodule.add_mem _ (Submodule.sub_mem _ ((hmemS T hT).1 m) ?_) ?_
      · exact block_mem_packetSpace Es (cs j)
          (unblock_mem_of_mem_packetSpace (cs j) ((hmemS T hT).1 m))
      · exact block_mem_packetSpace Es (cs j)
          (unblock_mem_of_mem_packetSpace (cs j) ((hmemS T' hT').1 m))
    · have h1 := (hmemS T hT).2 m hm
      have h2 := (hmemS T' hT').2 m hm
      show T m - block (cs j) (unblock (cs j) (T m)) + block (cs j) (unblock (cs j) (T' m))
          = pre₂ (m : ℕ)
      rw [h1, h2]
      abel
  · intro T Y
    funext m
    show unblock (cs j) (T m - block (cs j) (unblock (cs j) (T m)) + block (cs j) (Y m)) = Y m
    rw [map_add, map_sub, unblock_block_self, unblock_block_self, sub_self, zero_add]
  · intro T Y Y'
    funext m
    show T m - block (cs j) (unblock (cs j) (T m)) + block (cs j) (Y m)
        - block (cs j) (unblock (cs j)
            (T m - block (cs j) (unblock (cs j) (T m)) + block (cs j) (Y m)))
        + block (cs j) (Y' m)
      = T m - block (cs j) (unblock (cs j) (T m)) + block (cs j) (Y' m)
    rw [map_add, map_sub, unblock_block_self, unblock_block_self, sub_self, zero_add]
    abel
  · intro T
    funext m
    show T m - block (cs j) (unblock (cs j) (T m)) + block (cs j) (unblock (cs j) (T m)) = T m
    abel
  · intro T Y
    have hfun : (fun m => unblock (cs i)
        (T m - block (cs j) (unblock (cs j) (T m)) + block (cs j) (Y m)))
        = fun m => unblock (cs i) (T m) := by
      funext m
      rw [map_add, map_sub, unblock_block_of_ne hcij, unblock_block_of_ne hcij, sub_zero, add_zero]
    rw [hfun]

/-- **The sunflower bookkeeping, in the exponent.**  If `w_ij + n = dim W + 2w`, then
`2^{-w_ij·a}·(2^{dim W})^a = 2^{-w·a}·2^{-w·a}·(2^n)^a`.  With `c = codim_{𝒱(ℰ')} W` and
`n = dim 𝒱(ℰ')`, the sunflower condition gives `w_ij = codim_{𝒱(ℰ')}(W_i ∩ W_j) = 2w - c`, which is
the hypothesis; so the weaker two-packet bound `2^{-w_ij·a}` combined with the smaller sample space
`|W|^a` gives back exactly `2^{-2w·a}·|𝒱(ℰ')|^a`.  The factor `2^{c·a}` cancels exactly, which is
why Equation (6.5) does not need `W = 𝒱(ℰ')`. -/
theorem shadow_codim_pow_eq {a dW wij w n : ℕ} (h : wij + n = dW + 2 * w) :
    (1 / 2 : ℝ) ^ (wij * a) * ((2 : ℝ) ^ dW) ^ a
      = ((1 / 2 : ℝ) ^ (w * a) * (1 / 2 : ℝ) ^ (w * a)) * ((2 : ℝ) ^ n) ^ a := by
  have hexp : dW * a + (w * a + w * a) = n * a + wij * a := by
    have h2 : (wij + n) * a = (dW + 2 * w) * a := by rw [h]
    have h3 : 2 * w * a = w * a + w * a := by ring
    simp only [Nat.add_mul] at h2
    omega
  have e1 : (2 : ℝ) ^ (dW * a) * ((2 : ℝ) ^ (w * a) * (2 : ℝ) ^ (w * a))
      = (2 : ℝ) ^ (n * a) * (2 : ℝ) ^ (wij * a) := by
    rw [← pow_add, ← pow_add, ← pow_add, hexp]
  rw [← pow_mul, ← pow_mul, one_div, inv_pow, inv_pow, inv_mul_eq_div,
    show ((2 : ℝ) ^ (w * a))⁻¹ * ((2 : ℝ) ^ (w * a))⁻¹ * (2 : ℝ) ^ (n * a)
      = (2 : ℝ) ^ (n * a) / ((2 : ℝ) ^ (w * a) * (2 : ℝ) ^ (w * a)) from by field_simp,
    div_eq_div_iff (by positivity) (by positivity)]
  exact e1

/-- The numerical core of Equation (6.5): Theorem 4.1's envelope at the pair (`6/5`), the squared
envelope at the two petals (`(9/10)² = 81/100`), and the `λ²` identity `hbridge` combine to
`6/5 ≤ 81/50`, which is below the constant `2`. -/
theorem shadow_pair_arith {A m Ni Nj Nij ni nj nij c₀ N Pn : ℝ}
    (hA : 0 < A) (hm : 0 < m) (hc₀ : 0 ≤ c₀) (hNi : 0 ≤ Ni) (hNj : 0 ≤ Nj)
    (h1 : 9 / 10 * (A * Ni) ≤ ni) (h2 : 9 / 10 * (A * Nj) ≤ nj)
    (h3 : nij * N ≤ 6 / 5 * (A * A * Nij * Pn))
    (hbridge : Nij * Pn = m * Ni * Nj * c₀) :
    m * nij * N ≤ 2 * (m * ni) * (m * nj) * c₀ := by
  have hP0 : 0 ≤ A * A * m * m * Ni * Nj * c₀ := by positivity
  have hkey : m * (6 / 5 * (A * A * Nij * Pn)) = 6 / 5 * (A * A * m * m * Ni * Nj * c₀) := by
    have hre : m * (6 / 5 * (A * A * Nij * Pn)) = 6 / 5 * (A * A * m) * (Nij * Pn) := by ring
    rw [hre, hbridge]; ring
  have hstep1 : m * nij * N ≤ 6 / 5 * (A * A * m * m * Ni * Nj * c₀) := by
    calc m * nij * N = m * (nij * N) := by ring
      _ ≤ m * (6 / 5 * (A * A * Nij * Pn)) := mul_le_mul_of_nonneg_left h3 (le_of_lt hm)
      _ = 6 / 5 * (A * A * m * m * Ni * Nj * c₀) := hkey
  have hni0 : (0 : ℝ) ≤ 9 / 10 * (A * Ni) := by positivity
  have hnj0 : (0 : ℝ) ≤ 9 / 10 * (A * Nj) := by positivity
  have hmul : 9 / 10 * (A * Ni) * (9 / 10 * (A * Nj)) ≤ ni * nj :=
    mul_le_mul h1 h2 hnj0 (le_trans hni0 h1)
  have hstep2 : 81 / 50 * (A * A * m * m * Ni * Nj * c₀) ≤ 2 * (m * ni) * (m * nj) * c₀ := by
    have e : 2 * (m * ni) * (m * nj) * c₀ = 2 * m * m * c₀ * (ni * nj) := by ring
    have e' : 81 / 50 * (A * A * m * m * Ni * Nj * c₀)
        = 2 * m * m * c₀ * (9 / 10 * (A * Ni) * (9 / 10 * (A * Nj))) := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  linarith

/-- **Section 6, Equation (6.5): the two-packet count.**
`|Sh_i ∩ Sh_j|·|W|^{D-q*} ≤ 2·|Sh_i|·|Sh_j|·c₀` for distinct petals `i ≠ j`.  Cleared of
denominators, this says `P(A_i ∩ A_j) ≤ 2·P(A_i)·P(A_j)` (`prob_shadowUpperEvent_pair_le`), with
the constant `2` standing for Section 6's `(1+ε)/(1-ε)² ≤ 1.36`.

The proof uses three ingredients:

* `card_shadowFinset_inter_eq`, the constant-fibre count at the two-critical family.  That
  identification is the converse `MGr_{c_i} ∩ MGr_{c_j} ⊆ MGr_{c_i,c_j}` of `MGr_of_union`
  (`MGr_inter`, proved from §2's parameter symmetry).
* Theorem 4.1 at both petals (`card_codeExt_filter_ge`) and at the intersection
  (`card_codeExt_pair_filter_le`), the latter at the sunflower codimension `2w` supplied by
  `ShadowSamplerParams.Ws_inter_codim`.  Without that field the statement is false: with
  `W_i = W_j` the ratio is `2^{w(D-q*)}`.
* `card_codeExt_pair_mul`, the product identity corresponding to Section 6's `λ²`. -/
theorem card_shadowFinset_inter_le
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i j : ℕ} (hi : i ∈ Finset.range M) (hj : j ∈ Finset.range M) (hij : i ≠ j) :
    (((shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)) ∩
        (shadowFinset (cs j) Es ℓ s D b Q Q' (Ws j))).card : ℝ)
        * (((2 ^ Module.finrank (ZMod 2) W) ^ (D - q') : ℕ) : ℝ)
      ≤ 2 * ((shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)).card : ℝ)
          * ((shadowFinset (cs j) Es ℓ s D b Q Q' (Ws j)).card : ℝ) * (rowFibreCard D q' : ℝ) := by
  classical
  have hmass : shadowTotalMass ℓ s = 2 ^ (2 * ℓ) * s := rfl
  have hDq : q' < D := hpar.prefix_lt
  have hsat : 0 < satMult (2 ^ (2 * ℓ) * s) (D + b) := by rw [← hmass]; exact hpar.pos_mult
  -- the three constant-fibre counts
  have hbi : (shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)).card
      = 2 ^ (b * (D - q'))
        * ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
            (fun K => K ≤ Ws i)).card :=
    card_shadowFinset_eq hpar.b_le_one hpar.upper_le (by omega) (by omega) hsat
      hpar.Q'_le_Q hpar.finrank_Q hpar.finrank_Q' (hpar.Q_le_Ws i hi) (hpar.Ws_le_packet i hi)
  have hbj : (shadowFinset (cs j) Es ℓ s D b Q Q' (Ws j)).card
      = 2 ^ (b * (D - q'))
        * ((codeExt (critOne (cs j)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
            (fun K => K ≤ Ws j)).card :=
    card_shadowFinset_eq hpar.b_le_one hpar.upper_le (by omega) (by omega) hsat
      hpar.Q'_le_Q hpar.finrank_Q hpar.finrank_Q' (hpar.Q_le_Ws j hj) (hpar.Ws_le_packet j hj)
  have hbij : ((shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)) ∩
        (shadowFinset (cs j) Es ℓ s D b Q Q' (Ws j))).card
      = 2 ^ (b * (D - q'))
        * ((codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
            (fun K => K ≤ Ws i ⊓ Ws j)).card :=
    card_shadowFinset_inter_eq hpar.upper_le (by omega) (by omega) hpar.b_le_one hsat
      hpar.Q'_le_Q hpar.finrank_Q hpar.finrank_Q'
      (le_inf (hpar.Q_le_Ws i hi) (hpar.Q_le_Ws j hj))
      (le_trans inf_le_left (hpar.Ws_le_packet i hi))
  -- the codimension `w_ij` of `W_i ∩ W_j`, fixed by the sunflower condition
  have hWfin : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) (packetSpace Es) :=
    Submodule.finrank_mono hpar.W_le_packet
  have hIfin : Module.finrank (ZMod 2) ↥(Ws i ⊓ Ws j)
      ≤ Module.finrank (ZMod 2) (packetSpace Es) :=
    Submodule.finrank_mono (le_trans inf_le_left (hpar.Ws_le_packet i hi))
  have hsun := hpar.Ws_inter_codim i hi j hj hij
  have hcod := hpar.Ws_codim i hi
  set wij : ℕ := Module.finrank (ZMod 2) (packetSpace Es)
      - Module.finrank (ZMod 2) ↥(Ws i ⊓ Ws j) with hwijdef
  have hwij : Module.finrank (ZMod 2) ↥(Ws i ⊓ Ws j) + wij
      = Module.finrank (ZMod 2) (packetSpace Es) := by omega
  have hkey : wij + Module.finrank (ZMod 2) (packetSpace Es)
      = Module.finrank (ZMod 2) W + 2 * w := by omega
  have hwijle : wij ≤ 2 * w + 1 := by omega
  have hpow : (1 / 2 : ℝ) ^ (wij * (D - q'))
        * ((2 : ℝ) ^ Module.finrank (ZMod 2) W) ^ (D - q')
      = ((1 / 2 : ℝ) ^ (w * (D - q')) * (1 / 2 : ℝ) ^ (w * (D - q')))
        * ((2 : ℝ) ^ Module.finrank (ZMod 2) (packetSpace Es)) ^ (D - q') :=
    shadow_codim_pow_eq hkey
  have hbridge := card_codeExt_pair_mul hpar hi hj hij
  have hbridgeR :
      ((codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ)
          * ((2 : ℝ) ^ Module.finrank (ZMod 2) (packetSpace Es)) ^ (D - q')
        = (2 : ℝ) ^ (b * (D - q'))
            * ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ)
            * ((codeExt (critOne (cs j)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ)
            * (rowFibreCard D q' : ℝ) := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) hbridge
  have hpair : (((codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
        (fun K => K ≤ Ws i ⊓ Ws j)).card : ℝ)
        * ((2 : ℝ) ^ Module.finrank (ZMod 2) W) ^ (D - q')
      ≤ (6 / 5 : ℝ) * (((1 / 2 : ℝ) ^ (w * (D - q')) * (1 / 2 : ℝ) ^ (w * (D - q')))
          * ((codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ)
          * ((2 : ℝ) ^ Module.finrank (ZMod 2) (packetSpace Es)) ^ (D - q')) := by
    have hle := card_codeExt_pair_filter_le hpar hi hj hij hwij hwijle
    calc (((codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
            (fun K => K ≤ Ws i ⊓ Ws j)).card : ℝ)
            * ((2 : ℝ) ^ Module.finrank (ZMod 2) W) ^ (D - q')
        ≤ ((6 / 5 : ℝ) * ((1 / 2 : ℝ) ^ (wij * (D - q'))
              * ((codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ)))
            * ((2 : ℝ) ^ Module.finrank (ZMod 2) W) ^ (D - q') :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (6 / 5 : ℝ)
            * ((codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ)
            * ((1 / 2 : ℝ) ^ (wij * (D - q'))
              * ((2 : ℝ) ^ Module.finrank (ZMod 2) W) ^ (D - q')) := by ring
      _ = (6 / 5 : ℝ)
            * ((codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ)
            * (((1 / 2 : ℝ) ^ (w * (D - q')) * (1 / 2 : ℝ) ^ (w * (D - q')))
              * ((2 : ℝ) ^ Module.finrank (ZMod 2) (packetSpace Es)) ^ (D - q')) := by
          rw [hpow]
      _ = (6 / 5 : ℝ) * (((1 / 2 : ℝ) ^ (w * (D - q')) * (1 / 2 : ℝ) ^ (w * (D - q')))
          * ((codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ)
          * ((2 : ℝ) ^ Module.finrank (ZMod 2) (packetSpace Es)) ^ (D - q')) := by ring
  rw [hbi, hbj, hbij]
  push_cast
  exact shadow_pair_arith (A := (1 / 2 : ℝ) ^ (w * (D - q')))
    (m := (2 : ℝ) ^ (b * (D - q')))
    (Ni := ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ))
    (Nj := ((codeExt (critOne (cs j)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ))
    (Nij := ((codeExt ({cs i, cs j} : Finset (Fin t)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ))
    (Pn := ((2 : ℝ) ^ Module.finrank (ZMod 2) (packetSpace Es)) ^ (D - q'))
    (by positivity) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (card_codeExt_filter_ge hpar hi) (card_codeExt_filter_ge hpar hj) hpair hbridgeR

/-- The ratio bound of Equation (6.3), transported to the sampler. -/
theorem prob_shadowUpperEvent_ratio_le
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i j : ℕ} (hi : i ∈ Finset.range M) (hj : j ∈ Finset.range M) :
    finsetProb (rowSampleFinset D q' pre W) (shadowUpperEvent cs Es ℓ s b Q Q' Ws i)
      ≤ (11 / 9 : ℝ)
        * finsetProb (rowSampleFinset D q' pre W) (shadowUpperEvent cs Es ℓ s b Q Q' Ws j) := by
  have hN : (0 : ℝ) ≤ (((2 ^ Module.finrank (ZMod 2) W) ^ (D - q') : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ (rowFibreCard D q' : ℝ) := Nat.cast_nonneg _
  rw [prob_shadowUpperEvent_eq hpar hi, prob_shadowUpperEvent_eq hpar hj,
    show (11 / 9 : ℝ) * (((shadowFinset (cs j) Es ℓ s D b Q Q' (Ws j)).card : ℝ)
        * (rowFibreCard D q' : ℝ)
        / (((2 ^ Module.finrank (ZMod 2) W) ^ (D - q') : ℕ) : ℝ))
      = ((11 / 9 : ℝ) * ((shadowFinset (cs j) Es ℓ s D b Q Q' (Ws j)).card : ℝ))
        * (rowFibreCard D q' : ℝ)
        / (((2 ^ Module.finrank (ZMod 2) W) ^ (D - q') : ℕ) : ℝ) from by ring]
  exact div_le_div_of_nonneg_denom
    (mul_le_mul_of_nonneg_right (card_shadowFinset_le_ratio hpar hi hj) hc) hN

/-- Equation (6.5), transported to the sampler: `P(A_i ∩ A_j) ≤ 2·P(A_i)·P(A_j)`. -/
theorem prob_shadowUpperEvent_pair_le
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i j : ℕ} (hi : i ∈ Finset.range M) (hj : j ∈ Finset.range M) (hij : i ≠ j) :
    finsetProb (rowSampleFinset D q' pre W)
        (fun r => shadowUpperEvent cs Es ℓ s b Q Q' Ws i r ∧
          shadowUpperEvent cs Es ℓ s b Q Q' Ws j r)
      ≤ 2 * finsetProb (rowSampleFinset D q' pre W) (shadowUpperEvent cs Es ℓ s b Q Q' Ws i)
          * finsetProb (rowSampleFinset D q' pre W) (shadowUpperEvent cs Es ℓ s b Q Q' Ws j) := by
  have hN : (0 : ℝ) < (((2 ^ Module.finrank (ZMod 2) W) ^ (D - q') : ℕ) : ℝ) := by
    have h : 0 < (2 ^ Module.finrank (ZMod 2) W) ^ (D - q') := by positivity
    exact_mod_cast h
  have hc : (0 : ℝ) < (rowFibreCard D q' : ℝ) := by
    exact_mod_cast rowFibreCard_pos D q'
  have hbridge := card_shadowFinset_inter_le hpar hi hj hij
  rw [prob_shadowUpperEvent_pair_eq hpar hi, prob_shadowUpperEvent_eq hpar hi,
    prob_shadowUpperEvent_eq hpar hj]
  set X := (((shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)) ∩
    (shadowFinset (cs j) Es ℓ s D b Q Q' (Ws j))).card : ℝ) with hX
  set Y := ((shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)).card : ℝ) with hY
  set Z := ((shadowFinset (cs j) Es ℓ s D b Q Q' (Ws j)).card : ℝ) with hZ
  set c := (rowFibreCard D q' : ℝ) with hcdef
  set N := (((2 ^ Module.finrank (ZMod 2) W) ^ (D - q') : ℕ) : ℝ) with hNdef
  rw [show 2 * (Y * c / N) * (Z * c / N) = (2 * Y * Z * c) * c / (N * N) from by
    field_simp, div_le_div_iff₀ hN (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hbridge (le_of_lt (mul_pos hc hN))]

/-! #### Sections 7-9: the per-`H` estimates

S2 and S3 read the two endpoints of the sampled pair, so the mixture lemma reduces them to
statements about the sampler run inside a *fixed* upper shadow `H`, averaged over `H`. -/

/-- **Section 9, Equations (9.1)-(9.2): the per-`H` endpoint collision.**  Inside a fixed upper
shadow `H` on which `u` does not vanish identically, either endpoint of the sampled pair is
annihilated by `u` with probability at most `2·2^{-(ℓ-q*)}` (the proof gives `2^{-(ℓ-q*)}`; the
factor `2` is slack).

The count: if `u` vanishes on the endpoint, every row of the endpoint lies in the hyperplane
`ker(u|_H)` of `H`.  The endpoint index set has `ℓ` members of which at most `q*` are pinned, so at
least `ℓ - q*` of its rows are free, and `finsetProb_indepRowTuples_mem_le` bounds the probability
that all of them land in a fixed hyperplane by `2^{-(ℓ-q*)}`. -/
theorem finsetProb_indepRowTuples_vanishesOn_le
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i : ℕ} (hi : i ∈ Finset.range M) (u : Ws i →ₗ[ZMod 2] ZMod 2)
    {H : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hH : H ∈ shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)) (hHu : ¬ VanishesOn u H)
    (jj : Fin 2) :
    finsetProb (indepRowTuples D q' pre H)
        (fun r => VanishesOn u (pairEndpoint (shadowH0 ℓ) ℓ r jj))
      ≤ 2 * (1 / 2 : ℝ) ^ (ℓ - q') := by
  classical
  obtain ⟨-, hHW, hHrank, -, -⟩ := mem_shadowFinset.1 hH
  have hHpre : ∀ j < q', pre j ∈ H := shadowFinset_pre_mem hpar (cs i) (Ws i) D H hH
  -- `ker (u|_H)`, a hyperplane of `H`
  set v : H →ₗ[ZMod 2] ZMod 2 := u ∘ₗ Submodule.inclusion hHW with hvdef
  have hvne : ∃ x : H, v x ≠ 0 := by
    by_contra hcon
    have hcon' : ∀ x : H, v x = 0 := fun x => not_not.1 fun hx => hcon ⟨x, hx⟩
    apply hHu
    intro x hx
    have h := hcon' ⟨(x : F2Vec (Fin t × ι × ι)), hx⟩
    rw [hvdef] at h
    simp only [LinearMap.comp_apply] at h
    have hxe : Submodule.inclusion hHW ⟨(x : F2Vec (Fin t × ι × ι)), hx⟩ = x :=
      Subtype.ext rfl
    rwa [hxe] at h
  obtain ⟨x₀, hx₀⟩ := hvne
  have hx₀1 : v x₀ = 1 := by
    have hz : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact hz _ hx₀
  have hrange : LinearMap.range v = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y => ⟨y • x₀, ?_⟩
    rw [map_smul, hx₀1, smul_eq_mul, mul_one]
  set K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) := (LinearMap.ker v).map H.subtype with hKdef
  have hKH : K ≤ H := by
    rw [hKdef]
    exact Submodule.map_subtype_le _ _
  have hKdim : Module.finrank (ZMod 2) K + 1 = Module.finrank (ZMod 2) H := by
    have h1 := LinearMap.finrank_range_add_finrank_ker v
    rw [hrange] at h1
    have h2 : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (ZMod 2)) = 1 := by
      rw [finrank_top]
      exact Module.finrank_self _
    rw [h2] at h1
    rw [hKdef, Submodule.finrank_map_subtype_eq]
    omega
  have hD : D = 2 * ℓ - ℓ / 10 := by
    have h := hpar.dim_eq
    rw [shadowD, shadowH0] at h
    exact h
  by_cases hlq : ℓ ≤ q'
  · have hz : ℓ - q' = 0 := by omega
    rw [hz, pow_zero]
    linarith [finsetProb_le_one (indepRowTuples D q' pre H)
      (fun r => VanishesOn u (pairEndpoint (shadowH0 ℓ) ℓ r jj))]
  -- the generic step: any index family covering `ℓ - q*` free rows
  have hmain : ∀ (T : Finset (Fin D)) (P : ℕ → Prop) [DecidablePred P],
      (∀ j : Fin D, P (j : ℕ) → j ∈ T) → ℓ - q' ≤ ((Finset.Ico q' D).filter P).card →
      finsetProb (indepRowTuples D q' pre H) (fun r => VanishesOn u (rowSpan r T))
        ≤ 2 * (1 / 2 : ℝ) ^ (ℓ - q') := by
    intro T P _ hPT hcount
    have hstep1 : finsetProb (indepRowTuples D q' pre H)
        (fun r => VanishesOn u (rowSpan r T))
        ≤ finsetProb (indepRowTuples D q' pre H)
          (fun r => ∀ j : Fin D, P (j : ℕ) → r j ∈ K) := by
      refine finsetProb_mono _ ?_
      intro r hr hvan j hj
      have hrH : r j ∈ H := ((mem_rowTuples r).1 (Finset.mem_filter.1 hr).1).1 j
      have hmem : r j ∈ rowSpan r T :=
        Submodule.subset_span ⟨j, Finset.mem_coe.2 (hPT j hj), rfl⟩
      have hzero := hvan ⟨r j, hHW hrH⟩ hmem
      exact Submodule.mem_map.2 ⟨⟨r j, hrH⟩, LinearMap.mem_ker.2 hzero, rfl⟩
    refine le_trans hstep1 (le_trans (finsetProb_indepRowTuples_mem_le D q' hpar.prefix_lt.le pre
      hKH hKdim hHrank hHpre hpar.pre_indep P) ?_)
    have h2 : (1 / 2 : ℝ) ^ ((Finset.Ico q' D).filter P).card ≤ (1 / 2 : ℝ) ^ (ℓ - q') :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcount
    have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (ℓ - q') := by positivity
    linarith
  by_cases hj0 : jj = 0
  · have hpe : ∀ r : Fin D → F2Vec (Fin t × ι × ι),
        pairEndpoint (shadowH0 ℓ) ℓ r jj = rowSpan r (lowerRows ℓ D) := by
      intro r
      simp [pairEndpoint, pairFst, hj0]
    simp only [hpe]
    refine hmain (lowerRows ℓ D) (fun j => j < ℓ) ?_ ?_
    · intro j hj
      simp only [lowerRows, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
    · refine le_trans (le_of_eq (Nat.card_Ico q' ℓ).symm) (Finset.card_le_card ?_)
      intro x hx
      simp only [Finset.mem_Ico] at hx
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
  · have hpe : ∀ r : Fin D → F2Vec (Fin t × ι × ι),
        pairEndpoint (shadowH0 ℓ) ℓ r jj = rowSpan r (upperRows (shadowH0 ℓ) ℓ D) := by
      intro r
      simp [pairEndpoint, pairSnd, hj0]
    simp only [hpe]
    refine hmain (upperRows (shadowH0 ℓ) ℓ D) (fun j => j < shadowH0 ℓ ∨ ℓ ≤ j) ?_ ?_
    · intro j hj
      simp only [upperRows, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
    · have hd : Disjoint (Finset.Ico q' (shadowH0 ℓ)) (Finset.Ico ℓ D) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Finset.mem_Ico, shadowH0] at hx hx'
        omega
      refine le_trans ?_ (Finset.card_le_card
        (show Finset.Ico q' (shadowH0 ℓ) ∪ Finset.Ico ℓ D ⊆ _ from ?_))
      · rw [Finset.card_union_of_disjoint hd, Nat.card_Ico, Nat.card_Ico]
        simp only [shadowH0]
        omega
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_Ico, shadowH0] at hx
        refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ?_, ?_⟩
        · omega
        · simp only [shadowH0]
          omega

/-- **Section 9, Equation (9.2): the shadow-marginal collision.**  A nonzero functional on the
petal `W_i` annihilates a uniform member of the level-`D` shadow with probability at most
`2·2^{-(ℓ-q*)}`.

This is Theorem 4.1 applied to `W_i` *and* to its relative hyperplane `ker u`, which is why
`ShadowSamplerParams.eps_small` is quantified over every local codimension `w' ≤ 2w+1` and not
only over `w`: the ratio of the two extension counts is `(1±ε)2^{-(D-q*)}`, and `D ≥ ℓ`. -/
theorem finsetProb_shadowFinset_vanishesOn_le
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i : ℕ} (hi : i ∈ Finset.range M) (u : Ws i →ₗ[ZMod 2] ZMod 2) (hu : u ≠ 0) :
    finsetProb (shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)) (fun H => VanishesOn u H)
      ≤ 2 * (1 / 2 : ℝ) ^ (ℓ - q') := by
  classical
  have hmass : shadowTotalMass ℓ s = 2 ^ (2 * ℓ) * s := rfl
  have hJne : (critOne (cs i)).Nonempty := ⟨cs i, Finset.mem_singleton_self _⟩
  have hJuniv : critOne (cs i) ≠ Finset.univ := hpar.critOne_ne_univ hi
  have hQWs : Q ≤ Ws i := hpar.Q_le_Ws i hi
  have hWsP : Ws i ≤ packetSpace Es := hpar.Ws_le_packet i hi
  have hDq : q' < D := hpar.prefix_lt
  have hDl : ℓ ≤ D := by
    have h := hpar.dim_eq
    rw [shadowD, shadowH0] at h
    omega
  have hdvd : 2 ^ (D + b) ∣ 2 ^ (2 * ℓ) * s := by rw [← hmass]; exact hpar.mass_dvd
  have hsat : 0 < satMult (2 ^ (2 * ℓ) * s) (D + b) := by rw [← hmass]; exact hpar.pos_mult
  have hcodimle : 2 * w + 1 ≤ satMult (2 ^ (2 * ℓ) * s) (D + b) := by
    rw [← hmass]; exact hpar.codim_le_mult
  have hmassle : ∀ c ∈ critOne (cs i), satMass (2 ^ (2 * ℓ) * s) (D + b) ≤ (Es c).card := by
    intro c _
    rw [← hmass]
    exact hpar.mass_le_card c
  have hQcode : CodeAt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (q' + b) Q := by
    rw [← hmass]; exact hpar.codeAt_critOne hi
  have heps : ∀ w' : ℕ, w' ≤ 2 * w + 1 →
      epsExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (q' + b) (D + b) w' ≤ 1 / 10 := by
    intro w' hw'
    rw [← hmass]
    exact hpar.eps_small i hi (D + b) w' (by omega) le_rfl hw'
  set Zu := functionalKernel u with hZudef
  have hZuWs : Zu ≤ Ws i := functionalKernel_le u
  have hZuP : Zu ≤ packetSpace Es := le_trans hZuWs hWsP
  have hZucodim : Module.finrank (ZMod 2) Zu + (w + 1)
      = Module.finrank (ZMod 2) (packetSpace Es) := by
    have h := hpar.Ws_codim i hi
    have h2 := finrank_functionalKernel u hu
    rw [← hZudef] at h2
    omega
  have hbridge0 : (shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)).card
      = 2 ^ (b * (D - q'))
        * ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
            (fun K => K ≤ Ws i)).card :=
    card_shadowFinset_eq hpar.b_le_one hpar.upper_le (by omega) (by omega) hsat
      hpar.Q'_le_Q hpar.finrank_Q hpar.finrank_Q' hQWs hWsP
  have hn0pos : 0 < ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
      (fun K => K ≤ Ws i)).card := by
    have h := Finset.card_pos.2 (shadowFinset_nonempty hpar hi)
    rw [hbridge0] at h
    rcases Nat.eq_zero_or_pos ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
        (fun K => K ≤ Ws i)).card with h0 | h0
    · rw [h0, Nat.mul_zero] at h
      exact absurd h (lt_irrefl 0)
    · exact h0
  by_cases hQZu : Q ≤ Zu
  · -- (9.2): `u` kills `Q`, so the vanishing event is the shadow inside the relative
    -- hyperplane `ker u`, and Theorem 4.1 at codimensions `w` and `w+1` gives the ratio
    have hfilter : (shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)).filter
        (fun H => VanishesOn u H) = shadowFinset (cs i) Es ℓ s D b Q Q' Zu := by
      ext H
      simp only [Finset.mem_filter, mem_shadowFinset]
      constructor
      · rintro ⟨⟨hp, hWsle, hr, hinf, hM⟩, hvan⟩
        exact ⟨hp, (vanishesOn_iff_le_functionalKernel u hWsle).1 hvan, hr, hinf, hM⟩
      · rintro ⟨hp, hZ, hr, hinf, hM⟩
        exact ⟨⟨hp, le_trans hZ hZuWs, hr, hinf, hM⟩,
          (vanishesOn_iff_le_functionalKernel u (le_trans hZ hZuWs)).2 hZ⟩
    have hbridge1 : (shadowFinset (cs i) Es ℓ s D b Q Q' Zu).card
        = 2 ^ (b * (D - q'))
          * ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
              (fun K => K ≤ Zu)).card :=
      card_shadowFinset_eq hpar.b_le_one hpar.upper_le (by omega) (by omega) hsat
        hpar.Q'_le_Q hpar.finrank_Q hpar.finrank_Q' hQZu hZuP
    have hfe : (codeFinset (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b)).filter
        (fun K => Q ≤ K) = codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q := by
      ext K
      simp only [Finset.mem_filter, mem_codeFinset, mem_codeExt]
    have hNpos : 0 < (codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card :=
      Finset.card_pos.2 (codeExt_nonempty hJne (by omega) hdvd hmassle hQcode)
    have hNR : (0 : ℝ) < ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ) := by
      exact_mod_cast hNpos
    have hcp : ∀ Z : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)),
        condProb (codeFinset (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b))
            (fun K => Q ≤ K) (fun K => K ≤ Z)
          = (((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
              (fun K => K ≤ Z)).card : ℝ)
            / ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ) := by
      intro Z
      rw [condProb_eq_finsetProb, finsetProb_eq_card_div, hfe]
    have hbd0 := prob_code_le_bounds hJne hJuniv hpar.Es_nonempty (show q' + b < D + b by omega)
      hdvd hsat (by omega) hmassle (by linarith [heps w (by omega)]) hQcode hWsP hQWs
      (hpar.Ws_codim i hi)
    have hbd1 := prob_code_le_bounds hJne hJuniv hpar.Es_nonempty (show q' + b < D + b by omega)
      hdvd hsat (by omega) hmassle (by linarith [heps (w + 1) (by omega)]) hQcode hZuP hQZu
      hZucodim
    rw [hcp] at hbd0 hbd1
    have hexp : D + b - (q' + b) = D - q' := by omega
    rw [hexp] at hbd0 hbd1
    have he0 := epsExt_nonneg (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (q' + b) (D + b) w
    have he1 := epsExt_nonneg (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (q' + b) (D + b) (w + 1)
    have he0' := heps w (by omega)
    have he1' := heps (w + 1) (by omega)
    have hsplit : (1 / 2 : ℝ) ^ ((w + 1) * (D - q'))
        = (1 / 2 : ℝ) ^ (w * (D - q')) * (1 / 2 : ℝ) ^ (D - q') := by
      rw [← pow_add]
      congr 1
      ring
    rw [hsplit] at hbd1
    have hApos : (0 : ℝ) < (1 / 2 : ℝ) ^ (w * (D - q')) := by positivity
    have hBpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (D - q') := by positivity
    have hstep2 : (9 / 10 : ℝ) * ((1 / 2 : ℝ) ^ (w * (D - q'))
        * ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ))
        ≤ (((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
            (fun K => K ≤ Ws i)).card : ℝ) := by
      have h := hbd0.1
      rw [le_div_iff₀ hNR] at h
      nlinarith [h, hApos, hNR]
    have hstep1 : (((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
            (fun K => K ≤ Zu)).card : ℝ)
        ≤ (11 / 10 : ℝ) * ((1 / 2 : ℝ) ^ (w * (D - q')) * (1 / 2 : ℝ) ^ (D - q')
            * ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).card : ℝ)) := by
      have h := hbd1.2
      rw [div_le_iff₀ hNR] at h
      nlinarith [h, hApos, hBpos, hNR]
    have hn0R : (0 : ℝ) < (((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
        (fun K => K ≤ Ws i)).card : ℝ) := by exact_mod_cast hn0pos
    have hmpos : (0 : ℝ) < (2 : ℝ) ^ (b * (D - q')) := by positivity
    have hBle : (1 / 2 : ℝ) ^ (D - q') ≤ (1 / 2 : ℝ) ^ (ℓ - q') :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hBlnn : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (ℓ - q') := by positivity
    have hmul := mul_le_mul_of_nonneg_left hstep2 hBlnn
    have hkey : (((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
          (fun K => K ≤ Zu)).card : ℝ)
        ≤ 2 * (1 / 2 : ℝ) ^ (ℓ - q')
          * (((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
              (fun K => K ≤ Ws i)).card : ℝ) := by
      refine le_trans hstep1 (le_trans ?_ hmul)
      nlinarith [hBle, hApos, hNR, hBpos, mul_nonneg (le_of_lt hApos) (le_of_lt hNR)]
    rw [finsetProb_apply, hfilter, hbridge0, hbridge1]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hkey (le_of_lt hmpos)]
  · by_cases hQ'Zu : Q' ≤ Zu
    · -- (9.1): `u|_{Q*} = 0` but `u|_Q ≠ 0`, so `b = 1` and each fibre of the augmentation
      -- contains exactly one space annihilated by `u`, namely `ker(u|_K)`
      have hbeq : b = 1 := by
        by_contra hb
        have hb0 : b = 0 := by have := hpar.b_le_one; omega
        have hQQ' : Q' = Q := Submodule.eq_of_le_of_finrank_eq hpar.Q'_le_Q
          (by rw [hpar.finrank_Q', hpar.finrank_Q, hb0, Nat.add_zero])
        exact hQZu (hQQ' ▸ hQ'Zu)
      subst hbeq
      have hsum := card_shadowFinset_filter_eq_sum (c := cs i) (Es := Es) (ℓ := ℓ) (s := s)
        (d := D) (b := 1) (Q := Q) (Q' := Q') (Z := Ws i) hpar.upper_le hQWs hWsP
        (fun H => VanishesOn u H)
      have hle1 : ∀ K ∈ (codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + 1) Q).filter
          (fun K => K ≤ Ws i),
          ((shadowFibre Q Q' K D).filter (fun H => VanishesOn u H)).card ≤ 1 := by
        intro K hK
        rw [Finset.mem_filter] at hK
        obtain ⟨hKc, hQK⟩ := mem_codeExt.1 hK.1
        have hKW : K ≤ Ws i := hK.2
        have hKrank : Module.finrank (ZMod 2) K = D + 1 :=
          CodeAt.finrank_eq hJne hsat (by omega) hKc
        have hKZu : ¬ K ≤ Zu := fun h => hQZu (le_trans hQK h)
        have hinfrank : Module.finrank (ZMod 2)
            (K ⊓ Zu : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) ≤ D := by
          have hle : (K ⊓ Zu : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) ≤ K := inf_le_left
          have hmono := Submodule.finrank_mono hle
          rcases Nat.lt_or_ge (Module.finrank (ZMod 2)
              (K ⊓ Zu : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))) (D + 1) with h | h
          · omega
          · exact absurd (Submodule.eq_of_le_of_finrank_eq hle (by omega) ▸ inf_le_right) hKZu
        have key : ∀ L ∈ (shadowFibre Q Q' K D).filter (fun H => VanishesOn u H),
            L = (K ⊓ Zu : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) := by
          intro L hL
          rw [Finset.mem_filter, mem_shadowFibre] at hL
          obtain ⟨⟨hLK, hLrank, -, -⟩, hvan⟩ := hL
          have hLZu : L ≤ Zu :=
            (vanishesOn_iff_le_functionalKernel u (le_trans hLK hKW)).1 hvan
          have hLle : L ≤ (K ⊓ Zu : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :=
            le_inf hLK hLZu
          exact Submodule.eq_of_le_of_finrank_eq hLle
            (by have := Submodule.finrank_mono hLle; omega)
        exact Finset.card_le_one.2 fun L hL L' hL' => by rw [key L hL, key L' hL']
      have hcardle : ((shadowFinset (cs i) Es ℓ s D 1 Q Q' (Ws i)).filter
          (fun H => VanishesOn u H)).card
          ≤ ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + 1) Q).filter
              (fun K => K ≤ Ws i)).card := by
        rw [hsum]
        calc ∑ K ∈ (codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + 1) Q).filter
              (fun K => K ≤ Ws i), ((shadowFibre Q Q' K D).filter
              (fun H => VanishesOn u H)).card
            ≤ ∑ _K ∈ (codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + 1) Q).filter
                (fun K => K ≤ Ws i), 1 := Finset.sum_le_sum hle1
          _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      have hcardleR : (((shadowFinset (cs i) Es ℓ s D 1 Q Q' (Ws i)).filter
          (fun H => VanishesOn u H)).card : ℝ)
          ≤ (((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + 1) Q).filter
              (fun K => K ≤ Ws i)).card : ℝ) := by exact_mod_cast hcardle
      have hn0R : (0 : ℝ) < (((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + 1) Q).filter
          (fun K => K ≤ Ws i)).card : ℝ) := by exact_mod_cast hn0pos
      have hmono2 : (2 : ℝ) ^ (ℓ - q') ≤ (2 : ℝ) ^ (D - q') :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hone : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (ℓ - q') * (2 : ℝ) ^ (D - q') := by
        rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        simpa using hmono2
      rw [finsetProb_apply, hbridge0]
      push_cast
      simp only [one_mul]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hcardleR, hn0R, hone, mul_le_mul_of_nonneg_right hone (le_of_lt hn0R)]
    · -- `u` does not even kill `Q*`, which every shadow member contains: the event is empty
      have hempty : (shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)).filter
          (fun H => VanishesOn u H) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun H hH => ?_
        rw [Finset.mem_filter] at hH
        obtain ⟨hHsh, hvan⟩ := hH
        obtain ⟨-, hHW, -, hinf, -⟩ := mem_shadowFinset.1 hHsh
        exact hQ'Zu (le_trans (hinf ▸ inf_le_left : Q' ≤ H)
          ((vanishesOn_iff_le_functionalKernel u hHW).1 hvan))
      rw [finsetProb_apply, hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity

/-- `midFinset` is the zoom window `{L : Q* ≤ L ≤ H, dim L = ℓ}`, so its size depends only on the
two dimensions — the "each upper shadow has the same number of such lower subspaces" of
Section 7. -/
theorem midFinset_eq_sliceFinset (ℓ : ℕ)
    (Q' H : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    midFinset ℓ Q' H = sliceFinset Q' H ℓ := by
  classical
  ext L
  rw [mem_sliceFinset]
  simp [midFinset]

/-- The zoom window has `[D-q*, ℓ-q*]₂` members when `Q* ≤ H`, `dim Q* = q*`, `dim H = D` and
`q* ≤ ℓ`. -/
theorem card_midFinset_eq (ℓ q' D : ℕ)
    {Q' H : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hQ'H : Q' ≤ H)
    (hQ'rank : Module.finrank (ZMod 2) Q' = q') (hHrank : Module.finrank (ZMod 2) H = D)
    (hq'ℓ : q' ≤ ℓ) :
    (midFinset ℓ Q' H).card = Grassmann.NonExpanding.gauss2 (D - q') (ℓ - q') := by
  rw [midFinset_eq_sliceFinset, card_sliceFinset_eq_gauss2 hQ'H (by omega), hQ'rank, hHrank]

theorem mem_midFinset {X : Type*} [AddCommGroup X] [Module (ZMod 2) X] [Finite X]
    {ℓ : ℕ} {Q' H L : Submodule (ZMod 2) X} :
    L ∈ midFinset ℓ Q' H ↔ (Q' ≤ L ∧ L ≤ H ∧ Module.finrank (ZMod 2) L = ℓ) := by
  classical
  simp [midFinset]

/-! #### Section 8: the sampled pair against two independent windows -/

/-- The ordered pairs of `ℓ`-windows of `H` containing `Q*` that **span** `H` — the support of
Section 8's sampled pair law. -/
def pairsFinset (ℓ : ℕ) (Q' H : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))
      × Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) := by
  classical
  exact (midFinset ℓ Q' H ×ˢ midFinset ℓ Q' H).filter fun p => p.1 ⊔ p.2 = H

/-- The complementary, *non*-spanning pairs of Equation (8.1). -/
def badPairsFinset (ℓ : ℕ) (Q' H : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))
      × Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) := by
  classical
  exact (midFinset ℓ Q' H ×ˢ midFinset ℓ Q' H).filter fun p => ¬ p.1 ⊔ p.2 = H

theorem card_pairsFinset_add_card_badPairsFinset (ℓ : ℕ)
    (Q' H : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    (pairsFinset ℓ Q' H).card + (badPairsFinset ℓ Q' H).card
      = (midFinset ℓ Q' H).card * (midFinset ℓ Q' H).card := by
  classical
  rw [pairsFinset, badPairsFinset, Finset.card_filter_add_card_filter_not,
    Finset.card_product]

/-- **Equation (8.1).**  Two *independent* uniform `ℓ`-windows of `H` containing `Q*` fail to span
`H` with probability at most `2^{-(h₀-q*)}`, where `dim H = 2ℓ - h₀`.

The proof is the union bound of Section 8, run on hyperplanes rather than on functionals: a
non-spanning pair sits inside a hyperplane `Y` of `H` above `M₁`, of which there are `2^{D-ℓ}-1`,
and each `Y` carries a `[D-1-q*, ℓ-q*]₂` fraction of the windows.  The Gaussian-binomial step
`2^{ℓ-q*}·[D-1-q*, ℓ-q*]₂ ≤ [D-q*, ℓ-q*]₂` (`two_pow_mul_gauss2_le`) then leaves exactly
`(2^{ℓ-h₀}-1)·2^{h₀-q*} ≤ 2^{ℓ-q*}`. -/
theorem card_badPairsFinset_mul_le (ℓ h₀ q' D : ℕ) (hq'h : q' ≤ h₀) (hh₀ℓ : h₀ < ℓ)
    (hD : D + h₀ = 2 * ℓ)
    {Q' H : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hQ'H : Q' ≤ H)
    (hQ'rank : Module.finrank (ZMod 2) Q' = q') (hHrank : Module.finrank (ZMod 2) H = D) :
    (badPairsFinset ℓ Q' H).card * 2 ^ (h₀ - q')
      ≤ (midFinset ℓ Q' H).card * (midFinset ℓ Q' H).card := by
  classical
  have hlD : ℓ < D := by omega
  have hq'l : q' ≤ ℓ := by omega
  have hmidcard : (midFinset ℓ Q' H).card
      = Grassmann.NonExpanding.gauss2 (D - q') (ℓ - q') :=
    card_midFinset_eq ℓ q' D hQ'H hQ'rank hHrank hq'l
  -- the per-`M₁` union bound over the hyperplanes of `H` above `M₁`
  have hrow : ∀ M₁ ∈ midFinset ℓ Q' H,
      ((midFinset ℓ Q' H).filter (fun M₂ => ¬ M₁ ⊔ M₂ = H)).card
        ≤ (2 ^ (D - ℓ) - 1) * Grassmann.NonExpanding.gauss2 (D - 1 - q') (ℓ - q') := by
    intro M₁ hM₁
    obtain ⟨hQ'M₁, hM₁H, hM₁rank⟩ := mem_midFinset.1 hM₁
    have hsub : (midFinset ℓ Q' H).filter (fun M₂ => ¬ M₁ ⊔ M₂ = H)
        ⊆ (sliceFinset M₁ H (D - 1)).biUnion
          (fun Y => (midFinset ℓ Q' H).filter (fun M₂ => M₂ ≤ Y)) := by
      intro M₂ hM₂
      rw [Finset.mem_filter] at hM₂
      obtain ⟨hM₂mid, hne⟩ := hM₂
      obtain ⟨hQ'M₂, hM₂H, hM₂rank⟩ := mem_midFinset.1 hM₂mid
      have hle : (M₁ ⊔ M₂ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) ≤ H := sup_le hM₁H hM₂H
      have hlt : Module.finrank (ZMod 2)
          (M₁ ⊔ M₂ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) ≤ D - 1 := by
        have h1 := Submodule.finrank_mono hle
        rcases Nat.lt_or_ge (Module.finrank (ZMod 2)
            (M₁ ⊔ M₂ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))) D with h | h
        · omega
        · exact absurd (Submodule.eq_of_le_of_finrank_eq hle (by omega)) hne
      obtain ⟨Y, hY⟩ := Finset.card_pos.1
        (lt_of_lt_of_le Nat.zero_lt_one (one_le_card_sliceFinset hle hlt (by omega)))
      obtain ⟨hYlo, hYH, hYrank⟩ := mem_sliceFinset.1 hY
      refine Finset.mem_biUnion.2 ⟨Y, mem_sliceFinset.2
        ⟨le_trans le_sup_left hYlo, hYH, hYrank⟩, ?_⟩
      exact Finset.mem_filter.2 ⟨hM₂mid, le_trans le_sup_right hYlo⟩
    refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
    have hterm : ∀ Y ∈ sliceFinset M₁ H (D - 1),
        ((midFinset ℓ Q' H).filter (fun M₂ => M₂ ≤ Y)).card
          = Grassmann.NonExpanding.gauss2 (D - 1 - q') (ℓ - q') := by
      intro Y hY
      obtain ⟨hM₁Y, hYH, hYrank⟩ := mem_sliceFinset.1 hY
      have hset : (midFinset ℓ Q' H).filter (fun M₂ => M₂ ≤ Y) = sliceFinset Q' Y ℓ := by
        ext L
        simp only [Finset.mem_filter, mem_midFinset, mem_sliceFinset]
        constructor
        · rintro ⟨⟨h1, -, h3⟩, h4⟩
          exact ⟨h1, h4, h3⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨h1, le_trans h2 hYH, h3⟩, h2⟩
      rw [hset, card_sliceFinset_eq_gauss2 (le_trans hQ'M₁ hM₁Y) (by omega), hQ'rank, hYrank]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      card_sliceFinset_eq_gauss2 hM₁H (by omega), hM₁rank, hHrank]
    have hg : Grassmann.NonExpanding.gauss2 (D - ℓ) (D - 1 - ℓ) = 2 ^ (D - ℓ) - 1 := by
      obtain ⟨k, hk⟩ : ∃ k, D - ℓ = k + 1 := ⟨D - ℓ - 1, by omega⟩
      have hk2 : D - 1 - ℓ = k := by omega
      rw [hk, hk2]
      have := Grassmann.NonExpanding.gauss2_pred k
      omega
    rw [hg]
  -- sum over the first coordinate
  have hbadsum : (badPairsFinset ℓ Q' H).card
      = ∑ M₁ ∈ midFinset ℓ Q' H,
          ((midFinset ℓ Q' H).filter (fun M₂ => ¬ M₁ ⊔ M₂ = H)).card := by
    have hmaps : ∀ p ∈ badPairsFinset ℓ Q' H, p.1 ∈ midFinset ℓ Q' H := by
      intro p hp
      rw [badPairsFinset, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun M₁ hM₁ => ?_
    refine Finset.card_bij' (fun p _ => p.2) (fun M₂ _ => (M₁, M₂)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, badPairsFinset, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_filter.2 ⟨hp.1.1.2, by rw [← hp.2]; exact hp.1.2⟩
    · intro M₂ hM₂
      rw [Finset.mem_filter] at hM₂
      exact Finset.mem_filter.2 ⟨by
        rw [badPairsFinset, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hM₁, hM₂.1⟩, hM₂.2⟩, rfl⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Prod.ext hp.2.symm rfl
    · intro M₂ _
      rfl
  -- the Gaussian-binomial arithmetic
  have hkey : (2 ^ (D - ℓ) - 1) * Grassmann.NonExpanding.gauss2 (D - 1 - q') (ℓ - q')
      * 2 ^ (h₀ - q') ≤ Grassmann.NonExpanding.gauss2 (D - q') (ℓ - q') := by
    have h1 : 2 ^ (ℓ - q') * Grassmann.NonExpanding.gauss2 (D - 1 - q') (ℓ - q')
        ≤ Grassmann.NonExpanding.gauss2 (D - 1 - q' + 1) (ℓ - q') :=
      two_pow_mul_gauss2_le _ _
    have h2 : D - 1 - q' + 1 = D - q' := by omega
    rw [h2] at h1
    have h3 : (2 : ℕ) ^ (D - ℓ) * 2 ^ (h₀ - q') = 2 ^ (ℓ - q') := by
      rw [← pow_add]
      congr 1
      omega
    have h4 : (2 ^ (D - ℓ) - 1) * 2 ^ (h₀ - q') ≤ 2 ^ (ℓ - q') := by
      rw [← h3]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    calc (2 ^ (D - ℓ) - 1) * Grassmann.NonExpanding.gauss2 (D - 1 - q') (ℓ - q') * 2 ^ (h₀ - q')
        = ((2 ^ (D - ℓ) - 1) * 2 ^ (h₀ - q'))
            * Grassmann.NonExpanding.gauss2 (D - 1 - q') (ℓ - q') := by ring
      _ ≤ 2 ^ (ℓ - q') * Grassmann.NonExpanding.gauss2 (D - 1 - q') (ℓ - q') :=
          Nat.mul_le_mul_right _ h4
      _ ≤ _ := h1
  calc (badPairsFinset ℓ Q' H).card * 2 ^ (h₀ - q')
      = (∑ M₁ ∈ midFinset ℓ Q' H,
          ((midFinset ℓ Q' H).filter (fun M₂ => ¬ M₁ ⊔ M₂ = H)).card) * 2 ^ (h₀ - q') := by
        rw [hbadsum]
    _ ≤ (∑ _M₁ ∈ midFinset ℓ Q' H,
          (2 ^ (D - ℓ) - 1) * Grassmann.NonExpanding.gauss2 (D - 1 - q') (ℓ - q'))
            * 2 ^ (h₀ - q') :=
        Nat.mul_le_mul_right _ (Finset.sum_le_sum hrow)
    _ = (midFinset ℓ Q' H).card
          * ((2 ^ (D - ℓ) - 1) * Grassmann.NonExpanding.gauss2 (D - 1 - q') (ℓ - q')
            * 2 ^ (h₀ - q')) := by
        rw [Finset.sum_const, smul_eq_mul]
        ring
    _ ≤ (midFinset ℓ Q' H).card * Grassmann.NonExpanding.gauss2 (D - q') (ℓ - q') :=
        Nat.mul_le_mul_left _ hkey
    _ = _ := by rw [hmidcard]

/-- Section 8's per-row target: the first `h₀` rows live in `M₁ ∩ M₂`, the next `ℓ - h₀` in `M₁`,
and the last `D - ℓ` in `M₂`. -/
def pairTarget (h₀ ℓ : ℕ) (M₁ M₂ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (j : ℕ) :
    Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) :=
  if j < h₀ then M₁ ⊓ M₂ else if j < ℓ then M₁ else M₂

/-- The dimension schedule of `pairTarget`. -/
def pairTargetDim (h₀ ℓ : ℕ) (j : ℕ) : ℕ := if j < h₀ then h₀ else ℓ

/-- The overlap schedule: the dimension in which `pairTarget j` meets the span of the rows before
it.  Up to index `ℓ` the span sits inside the target, so the overlap is `j`; from `ℓ` on the span
is `M₁ + X` with `X ≤ M₂`, and the modular law gives `(M₁ ∩ M₂) + X`, of dimension `h₀ + (j-ℓ)`. -/
def pairTargetOverlap (h₀ ℓ : ℕ) (j : ℕ) : ℕ := if j < ℓ then j else h₀ + (j - ℓ)

/-- **The overlap schedule is correct.**  This is the one place the modular law enters Section 8:
for `j ≥ ℓ` the span of the first `j` rows is `M₁ + X` with `X ≤ M₂`, so
`M₂ ∩ (M₁ + X) = (M₁ ∩ M₂) + X`. -/
theorem finrank_pairTarget_inf (h₀ ℓ m' : ℕ) (hh₀ℓ : h₀ ≤ ℓ)
    {M₁ M₂ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hM₁rank : Module.finrank (ZMod 2) M₁ = ℓ)
    (hinfrank : Module.finrank (ZMod 2)
      (M₁ ⊓ M₂ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) = h₀)
    (r' : Fin m' → F2Vec (Fin t × ι × ι))
    (hLI : LinearIndependent (ZMod 2) r')
    (hmem : ∀ j : Fin m', r' j ∈ pairTarget h₀ ℓ M₁ M₂ (j : ℕ)) :
    Module.finrank (ZMod 2)
      (pairTarget h₀ ℓ M₁ M₂ m' ⊓ Submodule.span (ZMod 2) (Set.range r')
        : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
      = pairTargetOverlap h₀ ℓ m' := by
  classical
  have hmemM₁ : ∀ j : Fin m', (j : ℕ) < ℓ → r' j ∈ M₁ := by
    intro j hj
    have h := hmem j
    rw [pairTarget] at h
    by_cases hj0 : (j : ℕ) < h₀
    · rw [if_pos hj0] at h
      exact (Submodule.mem_inf.1 h).1
    · rw [if_neg hj0, if_pos hj] at h
      exact h
  have hmemM₂ : ∀ j : Fin m', ¬ (h₀ ≤ (j : ℕ) ∧ (j : ℕ) < ℓ) → r' j ∈ M₂ := by
    intro j hj
    have h := hmem j
    rw [pairTarget] at h
    by_cases hj0 : (j : ℕ) < h₀
    · rw [if_pos hj0] at h
      exact (Submodule.mem_inf.1 h).2
    · have hjl : ¬ (j : ℕ) < ℓ := by omega
      rw [if_neg hj0, if_neg hjl] at h
      exact h
  rcases Nat.lt_or_ge m' ℓ with hlt | hge
  · -- the span still sits inside the target
    have hspan : rowSpan r' Finset.univ ≤ pairTarget h₀ ℓ M₁ M₂ m' := by
      rw [pairTarget]
      by_cases hm0 : m' < h₀
      · rw [if_pos hm0]
        refine rowSpan_le r' _ fun j _ => ?_
        have h := hmem j
        rw [pairTarget, if_pos (by omega : (j : ℕ) < h₀)] at h
        exact h
      · rw [if_neg hm0, if_pos hlt]
        exact rowSpan_le r' _ fun j _ => hmemM₁ j (by omega)
    rw [← rowSpan_univ, inf_eq_right.2 hspan, finrank_rowSpan hLI, Finset.card_univ,
      Fintype.card_fin, pairTargetOverlap, if_pos hlt]
  · -- the modular-law regime
    have hm0 : ¬ m' < h₀ := by omega
    have hml : ¬ m' < ℓ := by omega
    have hT : pairTarget h₀ ℓ M₁ M₂ m' = M₂ := by
      rw [pairTarget, if_neg hm0, if_neg hml]
    set S₁ : Finset (Fin m') := Finset.univ.filter (fun j : Fin m' => (j : ℕ) < ℓ) with hS₁
    set S₂ : Finset (Fin m') := Finset.univ.filter (fun j : Fin m' => ℓ ≤ (j : ℕ)) with hS₂
    set S₀ : Finset (Fin m') := Finset.univ.filter (fun j : Fin m' => (j : ℕ) < h₀) with hS₀
    have hS₁card : S₁.card = ℓ := card_filter_fin_lt ℓ hge
    have hS₀card : S₀.card = h₀ := card_filter_fin_lt h₀ (by omega)
    have hS₂card : S₂.card = m' - ℓ := card_filter_fin_ge ℓ hge
    have hcover : S₁ ∪ S₂ = Finset.univ := by
      ext j
      simp only [hS₁, hS₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      omega
    have hspan₁ : rowSpan r' S₁ = M₁ :=
      rowSpan_eq_of_le_of_finrank hLI S₁
        (fun j hj => hmemM₁ j (by simpa [hS₁] using hj)) (by rw [hM₁rank, hS₁card])
    have hspan₀ : rowSpan r' S₀ = (M₁ ⊓ M₂ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :=
      rowSpan_eq_of_le_of_finrank hLI S₀
        (fun j hj => by
          have hj' : (j : ℕ) < h₀ := by simpa [hS₀] using hj
          have h := hmem j
          rw [pairTarget, if_pos hj'] at h
          exact h)
        (by rw [hinfrank, hS₀card])
    have hspan₂ : rowSpan r' S₂ ≤ M₂ :=
      rowSpan_le r' S₂ fun j hj => hmemM₂ j (by
        have : ℓ ≤ (j : ℕ) := by simpa [hS₂] using hj
        omega)
    have hdisj : Disjoint S₀ S₂ := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      simp only [hS₀, hS₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
      omega
    have hkey : (pairTarget h₀ ℓ M₁ M₂ m' ⊓ Submodule.span (ZMod 2) (Set.range r')
        : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) = rowSpan r' (S₀ ∪ S₂) := by
      rw [hT, ← rowSpan_univ, ← hcover, rowSpan_union, hspan₁, rowSpan_union, hspan₀]
      rw [show (M₁ ⊔ rowSpan r' S₂ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
          = rowSpan r' S₂ ⊔ M₁ from sup_comm _ _, inf_comm,
        sup_inf_assoc_of_le M₁ hspan₂, sup_comm]
    rw [hkey, finrank_rowSpan hLI, Finset.card_union_of_disjoint hdisj, hS₀card, hS₂card,
      pairTargetOverlap, if_neg hml]

/-- **The sampled pair law is the uniform law on the spanning pairs.**  Conditioned on full row
rank, the row sampler run inside `H` produces the ordered pair
`(span(rows 1..ℓ), span(rows 1..h₀, ℓ+1..D))`, and every spanning ordered pair of `ℓ`-windows of
`H` containing `Q*` arises from the *same* number of row tuples: by independence the fibre over
`(M₁, M₂)` is the set of tuples whose first `h₀` rows are a basis of `M₁ ∩ M₂` extending the
pinned prefix, whose next `ℓ - h₀` rows extend it to a basis of `M₁`, and whose last `D - ℓ` rows
extend it to a basis of `M₂` — a product of three frame counts that depends only on the
dimensions `q*, h₀, ℓ, D`. -/
theorem finsetProb_indepRowTuples_pair_eq (ℓ h₀ q' D : ℕ) (hq'h : q' ≤ h₀) (hh₀ℓ : h₀ < ℓ)
    (hD : D + h₀ = 2 * ℓ)
    (pre : ℕ → F2Vec (Fin t × ι × ι))
    {Q' H : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hQ'H : Q' ≤ H) (hQ'rank : Module.finrank (ZMod 2) Q' = q')
    (hHrank : Module.finrank (ZMod 2) H = D)
    (hpreQ' : Submodule.span (ZMod 2) (pre '' {j : ℕ | j < q'}) = Q')
    (hpreLI : LinearIndependent (ZMod 2) fun j : Fin q' => pre (j : ℕ))
    (Ev : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))
      → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
    finsetProb (indepRowTuples D q' pre H)
        (fun r => Ev (pairFst ℓ r) (pairSnd h₀ ℓ r))
      = finsetProb (pairsFinset ℓ Q' H) (fun p => Ev p.1 p.2) := by
  classical
  have hℓD : ℓ ≤ D := by omega
  have hq'D : q' ≤ D := by omega
  have hpreQ'mem : ∀ j < q', pre j ∈ Q' := by
    intro j hj
    rw [← hpreQ']
    exact Submodule.subset_span ⟨j, hj, rfl⟩
  have hupper : h₀ + (D - ℓ) = ℓ := by omega
  -- the pair map lands in the spanning pairs
  have hmaps : ∀ r ∈ indepRowTuples D q' pre H,
      (pairFst ℓ r, pairSnd h₀ ℓ r) ∈ pairsFinset ℓ Q' H := by
    intro r hr
    rw [indepRowTuples, Finset.mem_filter, mem_rowTuples] at hr
    obtain ⟨⟨hrH, hrpre⟩, hLI⟩ := hr
    have hspanH : Submodule.span (ZMod 2) (Set.range r) = H := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact hrH j
      · rw [finrank_span_eq_card hLI, Fintype.card_fin, hHrank]
    have hQ'sub : ∀ S : Finset (Fin D), (∀ j : Fin D, (j : ℕ) < q' → j ∈ S) →
        Q' ≤ rowSpan r S := by
      intro S hS
      rw [← hpreQ', Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hjD : j < D := by
        have : j < q' := hj
        omega
      have hjeq : pre j = r ⟨j, hjD⟩ := (hrpre ⟨j, hjD⟩ hj).symm
      rw [hjeq]
      exact Submodule.subset_span ⟨⟨j, hjD⟩, Finset.mem_coe.2 (hS ⟨j, hjD⟩ hj), rfl⟩
    rw [pairsFinset, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨mem_midFinset.2 ⟨?_, ?_, ?_⟩, mem_midFinset.2 ⟨?_, ?_, ?_⟩⟩, ?_⟩
    · exact hQ'sub _ fun j hj => mem_lowerRows.2 (by omega)
    · exact rowSpan_le r _ fun j _ => hrH j
    · rw [pairFst, finrank_rowSpan hLI, card_lowerRows ℓ D hℓD]
    · exact hQ'sub _ fun j hj => mem_upperRows.2 (Or.inl (by omega))
    · exact rowSpan_le r _ fun j _ => hrH j
    · rw [pairSnd, finrank_rowSpan hLI, card_upperRows h₀ ℓ D (le_of_lt hh₀ℓ) hℓD, hupper]
    · rw [← pairSpan, pairSpan_eq_span_range, hspanH]
  -- the fibre count, constant by `card_rowTuples_staged`
  set c : ℕ := ∏ j ∈ Finset.Ico q' D,
    (2 ^ pairTargetDim h₀ ℓ j - 2 ^ pairTargetOverlap h₀ ℓ j) with hcdef
  have hcpos : 0 < c := by
    rw [hcdef]
    refine Finset.prod_pos fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [pairTargetDim, pairTargetOverlap]
    by_cases hj0 : j < h₀
    · rw [if_pos hj0, if_pos (by omega : j < ℓ)]
      have : (2 : ℕ) ^ j < 2 ^ h₀ := Nat.pow_lt_pow_right (by norm_num) hj0
      omega
    · rw [if_neg hj0]
      by_cases hjl : j < ℓ
      · rw [if_pos hjl]
        have : (2 : ℕ) ^ j < 2 ^ ℓ := Nat.pow_lt_pow_right (by norm_num) hjl
        omega
      · rw [if_neg hjl]
        have : (2 : ℕ) ^ (h₀ + (j - ℓ)) < 2 ^ ℓ :=
          Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
  have hfib : ∀ p ∈ pairsFinset ℓ Q' H,
      ((indepRowTuples D q' pre H).filter
        (fun r => (pairFst ℓ r, pairSnd h₀ ℓ r) = p)).card = c := by
    intro p hp
    rw [pairsFinset, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, hpsup⟩ := hp
    obtain ⟨hQ'1, h1H, h1rank⟩ := mem_midFinset.1 hp1
    obtain ⟨hQ'2, h2H, h2rank⟩ := mem_midFinset.1 hp2
    have hinfrank : Module.finrank (ZMod 2)
        (p.1 ⊓ p.2 : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) = h₀ := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq p.1 p.2
      rw [hpsup, hHrank, h1rank, h2rank] at hmod
      omega
    have hset : (indepRowTuples D q' pre H).filter
          (fun r => (pairFst ℓ r, pairSnd h₀ ℓ r) = p)
        = (rowTuples D q' pre H).filter (fun r => LinearIndependent (ZMod 2) r ∧
            ∀ j : Fin D, r j ∈ pairTarget h₀ ℓ p.1 p.2 (j : ℕ)) := by
      ext r
      simp only [indepRowTuples, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hmem, hLI⟩, heq⟩
        have h1 : pairFst ℓ r = p.1 := congrArg Prod.fst heq
        have h2 : pairSnd h₀ ℓ r = p.2 := congrArg Prod.snd heq
        refine ⟨hmem, hLI, fun j => ?_⟩
        rw [pairTarget]
        by_cases hj0 : (j : ℕ) < h₀
        · rw [if_pos hj0]
          refine Submodule.mem_inf.2 ⟨?_, ?_⟩
          · rw [← h1, pairFst]
            exact Submodule.subset_span
              ⟨j, Finset.mem_coe.2 (mem_lowerRows.2 (by omega)), rfl⟩
          · rw [← h2, pairSnd]
            exact Submodule.subset_span
              ⟨j, Finset.mem_coe.2 (mem_upperRows.2 (Or.inl hj0)), rfl⟩
        · rw [if_neg hj0]
          by_cases hjl : (j : ℕ) < ℓ
          · rw [if_pos hjl, ← h1, pairFst]
            exact Submodule.subset_span ⟨j, Finset.mem_coe.2 (mem_lowerRows.2 hjl), rfl⟩
          · rw [if_neg hjl, ← h2, pairSnd]
            exact Submodule.subset_span
              ⟨j, Finset.mem_coe.2 (mem_upperRows.2 (Or.inr (by omega))), rfl⟩
      · rintro ⟨hmem, hLI, hT⟩
        refine ⟨⟨hmem, hLI⟩, ?_⟩
        have h1 : pairFst ℓ r = p.1 := by
          rw [pairFst]
          refine rowSpan_eq_of_le_of_finrank hLI _ (fun j hj => ?_)
            (by rw [h1rank, card_lowerRows ℓ D hℓD])
          have hjl : (j : ℕ) < ℓ := mem_lowerRows.1 hj
          have h := hT j
          rw [pairTarget] at h
          by_cases hj0 : (j : ℕ) < h₀
          · rw [if_pos hj0] at h
            exact (Submodule.mem_inf.1 h).1
          · rw [if_neg hj0, if_pos hjl] at h
            exact h
        have h2 : pairSnd h₀ ℓ r = p.2 := by
          rw [pairSnd]
          refine rowSpan_eq_of_le_of_finrank hLI _ (fun j hj => ?_)
            (by rw [h2rank, card_upperRows h₀ ℓ D (le_of_lt hh₀ℓ) hℓD]; omega)
          have h := hT j
          rw [pairTarget] at h
          rcases mem_upperRows.1 hj with hj0 | hjl
          · rw [if_pos hj0] at h
            exact (Submodule.mem_inf.1 h).2
          · rw [if_neg (by omega : ¬ (j : ℕ) < h₀), if_neg (by omega : ¬ (j : ℕ) < ℓ)] at h
            exact h
        exact Prod.ext h1 h2
    rw [hset, hcdef]
    refine card_rowTuples_staged q' pre H (pairTarget h₀ ℓ p.1 p.2) (pairTargetDim h₀ ℓ)
      (pairTargetOverlap h₀ ℓ) ?_ ?_ ?_ hpreLI ?_ D hq'D
    · intro j
      rw [pairTarget]
      by_cases hj0 : j < h₀
      · rw [if_pos hj0]
        exact le_trans inf_le_left h1H
      · rw [if_neg hj0]
        by_cases hjl : j < ℓ
        · rw [if_pos hjl]; exact h1H
        · rw [if_neg hjl]; exact h2H
    · intro j
      rw [pairTarget, pairTargetDim]
      by_cases hj0 : j < h₀
      · rw [if_pos hj0, if_pos hj0]
        exact hinfrank
      · rw [if_neg hj0, if_neg hj0]
        by_cases hjl : j < ℓ
        · rw [if_pos hjl]; exact h1rank
        · rw [if_neg hjl]; exact h2rank
    · intro j hj
      rw [pairTarget, if_pos (by omega : j < h₀)]
      exact Submodule.mem_inf.2 ⟨hQ'1 (hpreQ'mem j hj), hQ'2 (hpreQ'mem j hj)⟩
    · intro m' hm' r' hr'
      rw [Finset.mem_filter] at hr'
      exact finrank_pairTarget_inf h₀ ℓ m' (le_of_lt hh₀ℓ) h1rank hinfrank r' hr'.2.1 hr'.2.2
  -- both cardinalities are `c` times the corresponding pair count
  have hcard1 : (indepRowTuples D q' pre H).card = (pairsFinset ℓ Q' H).card * c := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
      smul_eq_mul]
  have hmaps2 : ∀ r ∈ (indepRowTuples D q' pre H).filter
      (fun r => Ev (pairFst ℓ r) (pairSnd h₀ ℓ r)),
      (pairFst ℓ r, pairSnd h₀ ℓ r) ∈ (pairsFinset ℓ Q' H).filter (fun p => Ev p.1 p.2) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    exact Finset.mem_filter.2 ⟨hmaps r hr.1, hr.2⟩
  have hcard2 : ((indepRowTuples D q' pre H).filter
      (fun r => Ev (pairFst ℓ r) (pairSnd h₀ ℓ r))).card
      = ((pairsFinset ℓ Q' H).filter (fun p => Ev p.1 p.2)).card * c := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps2]
    have hterm : ∀ p ∈ (pairsFinset ℓ Q' H).filter (fun p => Ev p.1 p.2),
        (((indepRowTuples D q' pre H).filter
          (fun r => Ev (pairFst ℓ r) (pairSnd h₀ ℓ r))).filter
          (fun r => (pairFst ℓ r, pairSnd h₀ ℓ r) = p)).card = c := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [← hfib p hp.1]
      congr 1
      ext r
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hr, -⟩, heq⟩
        exact ⟨hr, heq⟩
      · rintro ⟨hr, heq⟩
        have h1 : pairFst ℓ r = p.1 := congrArg Prod.fst heq
        have h2 : pairSnd h₀ ℓ r = p.2 := congrArg Prod.snd heq
        exact ⟨⟨hr, by rw [h1, h2]; exact hp.2⟩, heq⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  rw [finsetProb_apply, finsetProb_apply, hcard1, hcard2]
  have hcR : ((c : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcpos
    exact ne_of_gt this
  push_cast
  rw [mul_div_mul_right _ _ hcR]

/-- **Section 8, Equations (8.1)-(8.2): the sampled pair against two independent windows.**
Let `H` be a level-`D` shadow and `h₀ = shadowH0 ℓ`, so that `dim H = D = 2ℓ - h₀`.  The
probability that both endpoints of the row sampler run inside `H` agree with `f` is at least
`x² - 2^{-(h₀-q*)}`, where `x` is the probability that a uniform member of `midFinset ℓ Q* H`
(an `ℓ`-subspace of `H` containing `Q*`) agrees with `f`.

The sampled ordered pair is uniform on the spanning pairs of such windows
(`finsetProb_indepRowTuples_pair_eq`); two independent uniform windows fail to span `H` with
probability at most `2^{-(h₀-q*)}` (`card_badPairsFinset_mul_le`, Equation (8.1)); and on the
independent pair the two agreement events are independent, which gives the square.  When
`h₀ ≤ q*` the bound is trivial.

The reference law is `midFinset ℓ Q* H` rather than the sampled endpoint marginal because
Section 7's density bound (`endpoint_marginal_agreement_ge`) is stated against the same law, so
the defect `2^{-(h₀-q*)}` enters the bound S2 only once. -/
theorem sq_sub_le_finsetProb_indepRowTuples_pair
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i : ℕ} (hi : i ∈ Finset.range M) (F : PacketTable t ι) (f : Ws i →ₗ[ZMod 2] ZMod 2)
    {H : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hH : H ∈ shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i)) :
    (finsetProb (midFinset ℓ Q' H) (TableAgrees F f)) ^ 2
        - (1 / 2 : ℝ) ^ (shadowH0 ℓ - q')
      ≤ finsetProb (indepRowTuples D q' pre H)
          (fun r => TableAgrees F f (pairFst ℓ r) ∧
            TableAgrees F f (pairSnd (shadowH0 ℓ) ℓ r)) := by
  classical
  by_cases hq'h : shadowH0 ℓ ≤ q'
  · -- `h₀ ≤ q*`: the defect term is `1` and the bound is trivial
    have hz : shadowH0 ℓ - q' = 0 := by omega
    rw [hz, pow_zero]
    have h1 : finsetProb (midFinset ℓ Q' H) (TableAgrees F f) ≤ 1 := finsetProb_le_one _ _
    have h0 : (0 : ℝ) ≤ finsetProb (midFinset ℓ Q' H) (TableAgrees F f) := finsetProb_nonneg _ _
    have h2 : (0 : ℝ) ≤ finsetProb (indepRowTuples D q' pre H)
        (fun r => TableAgrees F f (pairFst ℓ r) ∧
          TableAgrees F f (pairSnd (shadowH0 ℓ) ℓ r)) := finsetProb_nonneg _ _
    nlinarith
  · obtain ⟨-, -, hHrank, hHinf, -⟩ := mem_shadowFinset.1 hH
    have hQ'H : Q' ≤ H := hHinf ▸ inf_le_left
    have hDq : q' < D := hpar.prefix_lt
    have hlpos : 1 ≤ ℓ := by have := hpar.upper_le; omega
    have hDeq : D = 2 * ℓ - ℓ / 10 := by
      have h := hpar.dim_eq
      rw [shadowD, shadowH0] at h
      exact h
    have hD : D + shadowH0 ℓ = 2 * ℓ := by rw [shadowH0]; omega
    have hh₀ℓ : shadowH0 ℓ < ℓ := by rw [shadowH0]; omega
    -- the sampled pair law is uniform on the spanning pairs
    have huni := finsetProb_indepRowTuples_pair_eq ℓ (shadowH0 ℓ) q' D (by omega) hh₀ℓ hD pre
      hQ'H hpar.finrank_Q' hHrank hpar.pre_span hpar.pre_indep
      (fun M₁ M₂ => TableAgrees F f M₁ ∧ TableAgrees F f M₂)
    rw [huni]
    -- each agreeing pair spans `H` or is bad, and the bad pairs are few
    have hsplit := card_pairsFinset_add_card_badPairsFinset ℓ Q' H
    have hbad := card_badPairsFinset_mul_le ℓ (shadowH0 ℓ) q' D (by omega) hh₀ℓ hD hQ'H
      hpar.finrank_Q' hHrank
    have hinc : ((midFinset ℓ Q' H).filter (TableAgrees F f)).card
        * ((midFinset ℓ Q' H).filter (TableAgrees F f)).card
        ≤ ((pairsFinset ℓ Q' H).filter
            (fun p => TableAgrees F f p.1 ∧ TableAgrees F f p.2)).card
          + (badPairsFinset ℓ Q' H).card := by
      have hsub : ((midFinset ℓ Q' H).filter (TableAgrees F f))
            ×ˢ ((midFinset ℓ Q' H).filter (TableAgrees F f))
          ⊆ ((pairsFinset ℓ Q' H).filter
              (fun p => TableAgrees F f p.1 ∧ TableAgrees F f p.2)) ∪ badPairsFinset ℓ Q' H := by
        intro p hp
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
        obtain ⟨⟨h1, ha1⟩, ⟨h2, ha2⟩⟩ := hp
        by_cases hspan : (p.1 ⊔ p.2 : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) = H
        · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨?_, ha1, ha2⟩)
          rw [pairsFinset, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨h1, h2⟩, hspan⟩
        · refine Finset.mem_union_right _ ?_
          rw [badPairsFinset, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨h1, h2⟩, hspan⟩
      have h := Finset.card_le_card hsub
      rw [Finset.card_product] at h
      exact le_trans h (Finset.card_union_le _ _)
    -- the bound from `A² ≤ PA + B` and `B · 2^{h₀-q*} ≤ m²`
    set m := (midFinset ℓ Q' H).card with hmdef
    set A := ((midFinset ℓ Q' H).filter (TableAgrees F f)).card with hAdef
    set P := (pairsFinset ℓ Q' H).card with hPdef
    set B := (badPairsFinset ℓ Q' H).card with hBdef
    set PA := ((pairsFinset ℓ Q' H).filter
      (fun p => TableAgrees F f p.1 ∧ TableAgrees F f p.2)).card with hPAdef
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · -- no windows at all: the reference probability is the `0` convention
      have hA0 : A = 0 := by
        have : A ≤ m := by
          rw [hAdef, hmdef]
          exact Finset.card_filter_le _ _
        omega
      rw [finsetProb_apply, finsetProb_apply, ← hmdef, ← hAdef, ← hPdef, ← hPAdef, hm0, hA0]
      have : (0 : ℝ) ≤ (PA : ℝ) / (P : ℝ) := by positivity
      have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (shadowH0 ℓ - q') := by positivity
      push_cast
      simp only [Nat.cast_zero, zero_div]
      nlinarith
    · have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
      have h2e : 2 ≤ 2 ^ (shadowH0 ℓ - q') := by
        have : (2 : ℕ) ^ 1 ≤ 2 ^ (shadowH0 ℓ - q') :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      have hPpos : 0 < P := by nlinarith [hbad, hsplit, h2e, hmpos]
      have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPpos
      have hPle : (P : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
        have : P ≤ m * m := by omega
        exact_mod_cast this
      have hincR : (A : ℝ) * (A : ℝ) ≤ (PA : ℝ) + (B : ℝ) := by exact_mod_cast hinc
      have hbadR : (B : ℝ) * (2 : ℝ) ^ (shadowH0 ℓ - q') ≤ (m : ℝ) * (m : ℝ) := by
        exact_mod_cast hbad
      have hepow : (1 / 2 : ℝ) ^ (shadowH0 ℓ - q') * (2 : ℝ) ^ (shadowH0 ℓ - q') = 1 := by
        rw [← mul_pow]
        norm_num
      have hepos : (0 : ℝ) < (2 : ℝ) ^ (shadowH0 ℓ - q') := by positivity
      have hBle : (B : ℝ) ≤ (m : ℝ) * (m : ℝ) * (1 / 2 : ℝ) ^ (shadowH0 ℓ - q') := by
        nlinarith [hbadR, hepow, hepos]
      rw [finsetProb_apply, finsetProb_apply, ← hmdef, ← hAdef, ← hPdef, ← hPAdef]
      by_cases hcase : ((A : ℝ) / (m : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ (shadowH0 ℓ - q')
      · have hnn : (0 : ℝ) ≤ (PA : ℝ) / (P : ℝ) := by positivity
        linarith
      · rw [le_div_iff₀ hPR]
        have hgt : (1 / 2 : ℝ) ^ (shadowH0 ℓ - q') < ((A : ℝ) / (m : ℝ)) ^ 2 := not_le.1 hcase
        have hsq : ((A : ℝ) / (m : ℝ)) ^ 2 * ((m : ℝ) * (m : ℝ)) = (A : ℝ) * (A : ℝ) := by
          field_simp
        nlinarith [hincR, hBle, hPle, hPR, hsq, hgt]

/-- **Equation (7.2), case `b = 1`.**  Inside the augmentation fibre over `K` (`dim K = D + 1`),
the upper shadows containing a fixed `L` with `Q* ≤ L ≤ K`, `Q ⊄ L` and `dim L = lo ≤ D` number
exactly `2^{D-lo}`: they are the fibre over `K` of the augmentation `H ↦ H + (L+Q)`, and the count
is `card_shadowFibre_b_one` applied to the pair `(L, L+Q)` instead of `(Q*, Q)`. -/
theorem card_shadowFibre_filter_le_b_one
    {Q Q' K L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {D lo q' : ℕ}
    (hQ'Q : Q' ≤ Q) (hQrank : Module.finrank (ZMod 2) Q = q' + 1)
    (hQ'rank : Module.finrank (ZMod 2) Q' = q')
    (hKrank : Module.finrank (ZMod 2) K = D + 1) (hQK : Q ≤ K)
    (hQ'L : Q' ≤ L) (hLK : L ≤ K) (hLrank : Module.finrank (ZMod 2) L = lo)
    (hLQ : ¬ Q ≤ L) (hloD : lo ≤ D) :
    ((shadowFibre Q Q' K D).filter (fun H => L ≤ H)).card = 2 ^ (D - lo) := by
  classical
  have hinfLQ : L ⊓ Q = Q' :=
    inf_eq_of_not_le hQ'Q (by rw [hQ'rank, hQrank]) hQ'L hLQ
  have hLQrank : Module.finrank (ZMod 2) (L ⊔ Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
      = lo + 1 := by
    rw [finrank_sup_of_inf_eq (by rw [hQ'rank, hQrank]) hinfLQ, hLrank]
  have hLQK : (L ⊔ Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) ≤ K := sup_le hLK hQK
  have hset : (shadowFibre Q Q' K D).filter (fun H => L ≤ H)
      = shadowFibre (L ⊔ Q) L K D := by
    rw [shadowFibre_eq_sdiff hQ'Q hQrank hQ'rank hKrank hQK,
      shadowFibre_eq_sdiff (le_sup_left : L ≤ L ⊔ Q) hLQrank hLrank hKrank hLQK]
    ext H
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_sliceFinset]
    constructor
    · rintro ⟨⟨⟨-, hHK, hHrank⟩, hnot⟩, hLH⟩
      exact ⟨⟨hLH, hHK, hHrank⟩, fun hc => hnot ⟨le_trans le_sup_right hc.1, hHK, hHrank⟩⟩
    · rintro ⟨⟨hLH, hHK, hHrank⟩, hnot⟩
      exact ⟨⟨⟨le_trans hQ'L hLH, hHK, hHrank⟩,
        fun hc => hnot ⟨sup_le hLH hc.1, hHK, hHrank⟩⟩, hLH⟩
  rw [hset, card_shadowFibre_b_one (le_sup_left : L ≤ L ⊔ Q) hLQrank hLrank hKrank hLQK hloD]

/-- **Equation (7.2), case `b = 0`.**  The fibre over `K` is `{K}`, so it has one member containing
`L` when `L ≤ K` and none otherwise. -/
theorem card_shadowFibre_filter_le_b_zero
    {Q K L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {D : ℕ}
    (hKrank : Module.finrank (ZMod 2) K = D) (hQK : Q ≤ K) :
    ((shadowFibre Q Q K D).filter (fun H => L ≤ H)).card = if L ≤ K then 1 else 0 := by
  classical
  rw [shadowFibre_b_zero hKrank hQK, Finset.filter_singleton]
  split <;> simp

omit [DecidableEq ι] in
/-- If `L ∩ Q = Q*` with `dim Q = dim Q* + b` and `b ≤ 1`, then `dim (L + Q) = dim L + b`. -/
theorem finrank_sup_eq_add {Q Q' L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {q' b lo : ℕ}
    (hb : b ≤ 1) (hQ'Q : Q' ≤ Q) (hQrank : Module.finrank (ZMod 2) Q = q' + b)
    (hQ'rank : Module.finrank (ZMod 2) Q' = q') (hLinf : L ⊓ Q = Q')
    (hLrank : Module.finrank (ZMod 2) L = lo) :
    Module.finrank (ZMod 2) (L ⊔ Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) = lo + b := by
  interval_cases b
  · have hQQ' : Q' = Q :=
      Submodule.eq_of_le_of_finrank_eq hQ'Q (by rw [hQ'rank, hQrank, Nat.add_zero])
    have hQL : Q ≤ L := by
      rw [← hQQ', ← hLinf]
      exact inf_le_left
    rw [sup_eq_left.2 hQL, hLrank, Nat.add_zero]
  · rw [finrank_sup_of_inf_eq (by rw [hQ'rank, hQrank]) hLinf, hLrank]

/-- **Equation (7.2).**  For `b ≤ 1`, inside the augmentation fibre over `K` the upper shadows
containing a fixed `L` with `L ∩ Q = Q*`, `L + Q ≤ K` and `dim L = lo ≤ D` number exactly
`2^{b(D-lo)}`. -/
theorem card_shadowFibre_filter_le_eq
    {Q Q' K L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {D lo q' b : ℕ}
    (hb : b ≤ 1) (hQ'Q : Q' ≤ Q) (hQrank : Module.finrank (ZMod 2) Q = q' + b)
    (hQ'rank : Module.finrank (ZMod 2) Q' = q')
    (hKrank : Module.finrank (ZMod 2) K = D + b) (hQK : Q ≤ K)
    (hQ'L : Q' ≤ L) (hLrank : Module.finrank (ZMod 2) L = lo) (hLinf : L ⊓ Q = Q')
    (hloD : lo ≤ D) (hLQK : (L ⊔ Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) ≤ K) :
    ((shadowFibre Q Q' K D).filter (fun H => L ≤ H)).card = 2 ^ (b * (D - lo)) := by
  classical
  interval_cases b
  · have hQQ' : Q' = Q :=
      Submodule.eq_of_le_of_finrank_eq hQ'Q (by rw [hQ'rank, hQrank, Nat.add_zero])
    subst hQQ'
    rw [card_shadowFibre_filter_le_b_zero (by omega) hQK,
      if_pos (le_trans (le_sup_left : L ≤ L ⊔ Q') hLQK)]
    simp
  · have hQL : ¬ Q ≤ L := by
      intro hc
      have : Q = Q' := by rw [← hLinf, inf_eq_right.2 hc]
      rw [this, hQ'rank] at hQrank
      omega
    rw [card_shadowFibre_filter_le_b_one hQ'Q hQrank hQ'rank hKrank hQK hQ'L
      (le_trans (le_sup_left : L ≤ L ⊔ Q) hLQK) hLrank hQL hloD, one_mul]

/-- If the augmented lower shadow does not fit inside `K`, no member of the fibre over `K` sits
above `L`. -/
theorem shadowFibre_filter_le_eq_empty
    {Q Q' K L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {D : ℕ}
    (hLQK : ¬ (L ⊔ Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) ≤ K) :
    (shadowFibre Q Q' K D).filter (fun H => L ≤ H) = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem fun H hH => ?_
  rw [Finset.mem_filter, mem_shadowFibre] at hH
  obtain ⟨⟨hHK, -, -, hsup⟩, hLH⟩ := hH
  exact hLQK (sup_le (le_trans hLH hHK) (hsup ▸ le_sup_right))

/-- **Section 7, Equation (7.3): the endpoint marginal against the lower-shadow law.**  If `η > 0`
and a uniform member of the lower shadow `Sh_{c_i}(ℓ; Q, Q*)` agrees with `f` with probability at
least `η`, then drawing a uniform upper shadow `H` and then a uniform `ℓ`-subspace `L` of `H`
containing `Q*` (a uniform member of `midFinset ℓ Q* H`) gives agreement with probability at least
`(9/11)·η`.

Every such `L` is a lower shadow, by restriction of the saturated augmented code `H+Q`, and the
law of `L` has density in `[(1-ε)/(1+ε), (1+ε)/(1-ε)]` against the uniform lower-shadow law; at
`ε ≤ 1/10` this gives the factor `9/11`.  This is `shadowUpperMultiplicity_b_zero`'s calculation
run at the level pair `(ℓ+b, D+b)` instead of `(d, d+1)`: the number of upper shadows containing a
fixed lower shadow `L` is `2^{b(D-ℓ)}` (Equation (7.2)) times the number of codes of dimension
`D + b` in `W_i` containing `L+Q`, and Theorem 4.1 makes that count uniform in `L` up to
`1 ± ε`. -/
theorem endpoint_marginal_agreement_ge
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    {i : ℕ} (hi : i ∈ Finset.range M) (F : PacketTable t ι) (f : Ws i →ₗ[ZMod 2] ZMod 2)
    (η : ℝ) (hη : 0 < η)
    (hgood : η ≤ finsetProb (shadowFinset (cs i) Es ℓ s ℓ b Q Q' (Ws i)) (TableAgrees F f)) :
    (9 / 11 : ℝ) * η
      ≤ finsetExpect (shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i))
          (fun H => finsetProb (midFinset ℓ Q' H) (TableAgrees F f)) := by
  classical
  have hmass : shadowTotalMass ℓ s = 2 ^ (2 * ℓ) * s := rfl
  have hJne : (critOne (cs i)).Nonempty := ⟨cs i, Finset.mem_singleton_self _⟩
  have hJuniv : critOne (cs i) ≠ Finset.univ := hpar.critOne_ne_univ hi
  have hQWs : Q ≤ Ws i := hpar.Q_le_Ws i hi
  have hWsP : Ws i ≤ packetSpace Es := hpar.Ws_le_packet i hi
  have hDq : q' < D := hpar.prefix_lt
  have hlpos : 1 ≤ ℓ := by have := hpar.upper_le; omega
  have hlD : ℓ < D := by
    have h := hpar.dim_eq
    rw [shadowD, shadowH0] at h
    omega
  have hdvd : 2 ^ (D + b) ∣ 2 ^ (2 * ℓ) * s := by rw [← hmass]; exact hpar.mass_dvd
  have hsat : 0 < satMult (2 ^ (2 * ℓ) * s) (D + b) := by rw [← hmass]; exact hpar.pos_mult
  have hcodimle : 2 * w + 1 ≤ satMult (2 ^ (2 * ℓ) * s) (D + b) := by
    rw [← hmass]; exact hpar.codim_le_mult
  have hmassle : ∀ c ∈ critOne (cs i), satMass (2 ^ (2 * ℓ) * s) (D + b) ≤ (Es c).card := by
    intro c _
    rw [← hmass]
    exact hpar.mass_le_card c
  have hepsq : epsExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (q' + b) (D + b) w ≤ 1 / 10 := by
    rw [← hmass]
    exact hpar.eps_small i hi (D + b) w (by omega) le_rfl (by omega)
  set S := shadowFinset (cs i) Es ℓ s ℓ b Q Q' (Ws i) with hSdef
  set SD := shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i) with hSDdef
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h0 | h
    · rw [h0, finsetProb_empty] at hgood
      linarith
    · exact h
  obtain ⟨L₀, hL₀⟩ := hSne
  have hQ'mem : ∀ L ∈ S, Q' ≤ L := fun L hL => (mem_shadowFinset.1 hL).2.2.2.1 ▸ inf_le_left
  have hq'l : q' ≤ ℓ := by
    have h1 := Submodule.finrank_mono (hQ'mem L₀ hL₀)
    rw [hpar.finrank_Q', (mem_shadowFinset.1 hL₀).2.2.1] at h1
    exact h1
  have hscaleL : shadowScale ℓ ℓ b s = satMult (2 ^ (2 * ℓ) * s) (ℓ + b) :=
    shadowScale_eq_satMult ℓ ℓ b s (by have := hpar.b_le_one; omega)
  have hcodeL : ∀ L ∈ S, CodeAt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (ℓ + b) (L ⊔ Q) := by
    intro L hL
    have h := (mem_shadowFinset.1 hL).2.2.2.2
    rwa [hscaleL] at h
  have hsupLW : ∀ L ∈ S, (L ⊔ Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) ≤ Ws i :=
    fun L hL => sup_le (mem_shadowFinset.1 hL).2.1 hQWs
  -- Equation (7.2): the fibre weight of a lower shadow
  have hnL : ∀ L ∈ S, (SD.filter (fun H => L ≤ H)).card
      = 2 ^ (b * (D - ℓ))
        * ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) (L ⊔ Q)).filter
            (fun K => K ≤ Ws i)).card := by
    intro L hL
    obtain ⟨-, hLW, hLrank, hLinf, -⟩ := mem_shadowFinset.1 hL
    have hsum := card_shadowFinset_filter_eq_sum (c := cs i) (Es := Es) (ℓ := ℓ) (s := s)
      (d := D) (b := b) (Q := Q) (Q' := Q') (Z := Ws i) hpar.upper_le hQWs hWsP
      (fun H => L ≤ H)
    rw [hSDdef, hsum]
    have hterm : ∀ K ∈ (codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) Q).filter
        (fun K => K ≤ Ws i),
        ((shadowFibre Q Q' K D).filter (fun H => L ≤ H)).card
          = if (L ⊔ Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) ≤ K then
              2 ^ (b * (D - ℓ)) else 0 := by
      intro K hK
      rw [Finset.mem_filter] at hK
      obtain ⟨hKc, hQK⟩ := mem_codeExt.1 hK.1
      have hKrank : Module.finrank (ZMod 2) K = D + b :=
        CodeAt.finrank_eq hJne hsat (by omega) hKc
      by_cases hLQK : (L ⊔ Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) ≤ K
      · rw [card_shadowFibre_filter_le_eq hpar.b_le_one hpar.Q'_le_Q hpar.finrank_Q
          hpar.finrank_Q' hKrank hQK (hQ'mem L hL) hLrank hLinf (by omega) hLQK,
          if_pos hLQK]
      · rw [shadowFibre_filter_le_eq_empty hLQK, Finset.card_empty, if_neg hLQK]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    congr 2
    ext K
    simp only [Finset.mem_filter, mem_codeExt]
    constructor
    · rintro ⟨⟨⟨hc, -⟩, hW⟩, hLQ⟩
      exact ⟨⟨hc, hLQ⟩, hW⟩
    · rintro ⟨⟨hc, hLQ⟩, hW⟩
      exact ⟨⟨⟨hc, le_trans le_sup_right hLQ⟩, hW⟩, hLQ⟩
  -- Theorem 4.1 makes the fibre weights uniform up to `(1 ± ε)`
  have hcardN : ∀ L ∈ S,
      (codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) (L ⊔ Q)).card
        = (codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) (L₀ ⊔ Q)).card :=
    fun L hL => card_codeExt_eq hJne (by omega) hsat hdvd (hcodeL L hL) (hcodeL L₀ hL₀)
  have hNcpos : 0 < (codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) (L₀ ⊔ Q)).card :=
    Finset.card_pos.2 (codeExt_nonempty hJne (by omega) hdvd hmassle (hcodeL L₀ hL₀))
  have hNcR : (0 : ℝ)
      < ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) (L₀ ⊔ Q)).card : ℝ) := by
    exact_mod_cast hNcpos
  have hepsl : epsExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (ℓ + b) (D + b) w ≤ 1 / 10 :=
    le_trans (epsExt_mono_lower _ _ _ _ _ _ _ (by omega)) hepsq
  have hepsl0 : 0 ≤ epsExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (ℓ + b) (D + b) w :=
    epsExt_nonneg _ _ _ _ _ _
  have hexpeq : D + b - (ℓ + b) = D - ℓ := by omega
  have hbnds : ∀ L ∈ S,
      (9 / 10 : ℝ) * ((1 / 2 : ℝ) ^ (w * (D - ℓ))
          * ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) (L₀ ⊔ Q)).card : ℝ))
        ≤ (((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) (L ⊔ Q)).filter
            (fun K => K ≤ Ws i)).card : ℝ)
      ∧ (((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) (L ⊔ Q)).filter
            (fun K => K ≤ Ws i)).card : ℝ)
        ≤ (11 / 10 : ℝ) * ((1 / 2 : ℝ) ^ (w * (D - ℓ))
            * ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) (L₀ ⊔ Q)).card : ℝ)) := by
    intro L hL
    have hfe : (codeFinset (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b)).filter
        (fun K => (L ⊔ Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) ≤ K)
        = codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) (L ⊔ Q) := by
      ext K
      simp only [Finset.mem_filter, mem_codeFinset, mem_codeExt]
    have hb := prob_code_le_bounds hJne hJuniv hpar.Es_nonempty (show ℓ + b < D + b by omega)
      hdvd hsat (by omega) hmassle (by linarith) (hcodeL L hL) hWsP (hsupLW L hL)
      (hpar.Ws_codim i hi)
    rw [condProb_eq_finsetProb, finsetProb_eq_card_div, hfe, hexpeq, hcardN L hL] at hb
    have hApos : (0 : ℝ) < (1 / 2 : ℝ) ^ (w * (D - ℓ)) := by positivity
    constructor
    · have h := hb.1
      rw [le_div_iff₀ hNcR] at h
      nlinarith [h, hApos, hNcR, hepsl, hepsl0]
    · have h := hb.2
      rw [div_le_iff₀ hNcR] at h
      nlinarith [h, hApos, hNcR, hepsl, hepsl0]
  -- the pair space of Section 7
  set T := Finset.univ.filter (fun p : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))
      × Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) =>
      p.1 ∈ SD ∧ p.2 ∈ midFinset ℓ Q' p.1) with hTdef
  have hTmem : ∀ p : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))
      × Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)),
      p ∈ T ↔ (p.1 ∈ SD ∧ p.2 ∈ midFinset ℓ Q' p.1) := by
    intro p
    rw [hTdef]
    simp
  have hmid : ∀ H ∈ SD, (midFinset ℓ Q' H).card
      = Grassmann.NonExpanding.gauss2 (D - q') (ℓ - q') := by
    intro H hH
    obtain ⟨-, -, hHrank, hHinf, -⟩ := mem_shadowFinset.1 hH
    exact card_midFinset_eq ℓ q' D (hHinf ▸ inf_le_left) hpar.finrank_Q' hHrank hq'l
  have hfibT : ∀ H ∈ SD, (T.filter (fun p => p.1 = H)).card = (midFinset ℓ Q' H).card := by
    intro H hH
    refine Finset.card_bij' (fun p _ => p.2) (fun L _ => (H, L)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      have h := ((hTmem p).1 hp.1).2
      rwa [hp.2] at h
    · intro L hL
      exact Finset.mem_filter.2 ⟨(hTmem (H, L)).2 ⟨hH, hL⟩, rfl⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Prod.ext hp.2.symm rfl
    · intro L _
      rfl
  have hTcard : T.card = SD.card * Grassmann.NonExpanding.gauss2 (D - q') (ℓ - q') := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := SD)
      (fun p hp => ((hTmem p).1 hp).1)]
    rw [Finset.sum_congr rfl (fun H hH => (hfibT H hH).trans (hmid H hH)), Finset.sum_const,
      smul_eq_mul]
  have hTEcard : (T.filter (fun p => TableAgrees F f p.2)).card
      = ∑ H ∈ SD, ((midFinset ℓ Q' H).filter (TableAgrees F f)).card := by
    have hmaps : ∀ p ∈ T.filter (fun p => TableAgrees F f p.2), p.1 ∈ SD :=
      fun p hp => ((hTmem p).1 (Finset.mem_filter.1 hp).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun H hH => ?_
    refine Finset.card_bij' (fun p _ => p.2) (fun L _ => (H, L)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      refine Finset.mem_filter.2 ⟨?_, hp.1.2⟩
      have h := ((hTmem p).1 hp.1.1).2
      rwa [hp.2] at h
    · intro L hL
      rw [Finset.mem_filter] at hL
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(hTmem (H, L)).2 ⟨hH, hL.1⟩, hL.2⟩, rfl⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Prod.ext hp.2.symm rfl
    · intro L _
      rfl
  have hm1pos : 0 < Grassmann.NonExpanding.gauss2 (D - q') (ℓ - q') :=
    Grassmann.NonExpanding.gauss2_pos (by omega)
  have hm1R : (0 : ℝ) < (Grassmann.NonExpanding.gauss2 (D - q') (ℓ - q') : ℝ) := by
    exact_mod_cast hm1pos
  have hexp : finsetExpect SD (fun H => finsetProb (midFinset ℓ Q' H) (TableAgrees F f))
      = finsetProb T (fun p => TableAgrees F f p.2) := by
    have hg : ∀ H ∈ SD, finsetProb (midFinset ℓ Q' H) (TableAgrees F f)
        = ((((midFinset ℓ Q' H).filter (TableAgrees F f)).card : ℝ)
          / (Grassmann.NonExpanding.gauss2 (D - q') (ℓ - q') : ℝ)) := by
      intro H hH
      rw [finsetProb_apply, hmid H hH]
    rw [finsetExpect, Finset.sum_congr rfl hg, ← Finset.sum_div, finsetProb_apply, hTcard,
      hTEcard]
    push_cast
    rw [div_div, mul_comm]
  -- compare the pair law with the lower-shadow law fibre by fibre
  rw [hexp]
  refine le_trans (mul_le_mul_of_nonneg_left hgood (by norm_num : (0 : ℝ) ≤ 9 / 11)) ?_
  refine le_finsetProb_fiber_of_cmp T S Prod.snd
    (fun L => (SD.filter (fun H => L ≤ H)).card) (9 / 11) ?_ ?_ ?_ ?_ (TableAgrees F f)
  · -- every lower space of an upper shadow is a lower shadow (§2 restriction)
    intro p hp
    obtain ⟨hp1, hp2⟩ := (hTmem p).1 hp
    obtain ⟨hHp, hHW, hHrank, hHinf, hHM⟩ := mem_shadowFinset.1 hp1
    rw [midFinset_eq_sliceFinset, mem_sliceFinset] at hp2
    obtain ⟨hQ'L, hLH, hLrank⟩ := hp2
    have hLinf : p.2 ⊓ Q = Q' := by
      refine le_antisymm ?_ (le_inf hQ'L hpar.Q'_le_Q)
      rw [← hHinf]
      exact inf_le_inf_right Q hLH
    have hsuprank : Module.finrank (ZMod 2)
        (p.2 ⊔ Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) = ℓ + b :=
      finrank_sup_eq_add hpar.b_le_one hpar.Q'_le_Q hpar.finrank_Q hpar.finrank_Q' hLinf hLrank
    have hHcode : CodeAt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) (p.1 ⊔ Q) := by
      rwa [shadowScale_eq_satMult ℓ D b s hpar.upper_le] at hHM
    refine mem_shadowFinset.2 ⟨le_trans hLH hHp, le_trans hLH hHW, hLrank, hLinf, ?_⟩
    rw [hscaleL]
    exact code_restrict (by omega) hdvd hJne (by omega) hsat hHcode
      (sup_le_sup_right hLH Q) hsuprank
  · -- the fibre over `L` is the set of upper shadows containing it
    intro L hL
    refine Finset.card_bij' (fun p _ => p.1) (fun H _ => (H, L)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hp1, hp2⟩ := (hTmem p).1 hp.1
      rw [midFinset_eq_sliceFinset, mem_sliceFinset] at hp2
      exact Finset.mem_filter.2 ⟨hp1, hp.2 ▸ hp2.2.1⟩
    · intro H hH
      rw [Finset.mem_filter] at hH
      refine Finset.mem_filter.2 ⟨(hTmem (H, L)).2 ⟨hH.1, ?_⟩, rfl⟩
      rw [midFinset_eq_sliceFinset, mem_sliceFinset]
      exact ⟨hQ'mem L hL, hH.2, (mem_shadowFinset.1 hL).2.2.1⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Prod.ext rfl hp.2.symm
    · intro H _
      rfl
  · -- the weights are positive
    intro L hL
    have h := (hbnds L hL).1
    rw [hnL L hL]
    have hpos : (0 : ℝ) < (((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) (L ⊔ Q)).filter
        (fun K => K ≤ Ws i)).card : ℝ) := by
      have hApos : (0 : ℝ) < (1 / 2 : ℝ) ^ (w * (D - ℓ)) := by positivity
      nlinarith [h, hApos, hNcR]
    have hpos' : 0 < ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) (L ⊔ Q)).filter
        (fun K => K ≤ Ws i)).card := by exact_mod_cast hpos
    positivity
  · -- the weights are within `9/11` of the average
    intro L hL
    have hApos : (0 : ℝ) < (1 / 2 : ℝ) ^ (w * (D - ℓ)) := by positivity
    have hAA : (0 : ℝ) < (2 : ℝ) ^ (b * (D - ℓ)) := by positivity
    have hsumle : (∑ z ∈ S, ((SD.filter (fun H => z ≤ H)).card : ℝ))
        ≤ (S.card : ℝ) * ((2 : ℝ) ^ (b * (D - ℓ)) * ((11 / 10 : ℝ)
          * ((1 / 2 : ℝ) ^ (w * (D - ℓ))
            * ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) (L₀ ⊔ Q)).card : ℝ)))) := by
      calc (∑ z ∈ S, ((SD.filter (fun H => z ≤ H)).card : ℝ))
          ≤ ∑ _z ∈ S, ((2 : ℝ) ^ (b * (D - ℓ)) * ((11 / 10 : ℝ)
              * ((1 / 2 : ℝ) ^ (w * (D - ℓ))
                * ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) (L₀ ⊔ Q)).card : ℝ)))) := by
            refine Finset.sum_le_sum fun z hz => ?_
            rw [hnL z hz]
            push_cast
            exact mul_le_mul_of_nonneg_left (hbnds z hz).2 (le_of_lt hAA)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlow : (2 : ℝ) ^ (b * (D - ℓ)) * ((9 / 10 : ℝ) * ((1 / 2 : ℝ) ^ (w * (D - ℓ))
          * ((codeExt (critOne (cs i)) Es (2 ^ (2 * ℓ) * s) (D + b) (L₀ ⊔ Q)).card : ℝ)))
        ≤ ((SD.filter (fun H => L ≤ H)).card : ℝ) := by
      rw [hnL L hL]
      push_cast
      exact mul_le_mul_of_nonneg_left (hbnds L hL).1 (le_of_lt hAA)
    have hScardnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith [hsumle, hlow, hScardnn, hAA, hApos, hNcR]

end ShadowSampler

/-- **S1 — one- and two-packet probabilities (Equation (9.4)).**  For the row sampler of
Equation (9.2) there is a reference probability `0 < p ≤ 1` such that, for all petals `i ≠ j`
below `M`,

`p/4 ≤ P(A_i) ≤ 4p`  and  `P(A_i ∩ A_j) ≤ 4p²`,

where `A_i` is `shadowUpperEvent … i`.  The proof takes `p = P(A_0)` (and `p = 1` when `M = 0`),
which is positive by `prob_shadowUpperEvent_pos`.  The bounds are Section 6's estimates
`prob_shadowUpperEvent_ratio_le` (Equation (6.3)) and `prob_shadowUpperEvent_pair_le`
(Equation (6.5)), which come from the counts `card_shadowFinset_le_ratio` and
`card_shadowFinset_inter_le` through the exact probability `prob_shadowUpperEvent_eq`.

Two groups of hypotheses in `ShadowSamplerParams` make `P(A_i)` positive.  `pre_mem_W` puts every
pinned row in `W`, so the sample space `rowSampleFinset D q* pre W` is nonempty
(`rowSampleFinset_nonempty`).  The conditions of the nonemptiness half of Theorem 4.1
(`codeExt_inter_nonempty`) — `n_c ≥ m_{D+b}`, `s_{D+b} ≥ w`, `ε_{q,D+b,w} < 1`, `Q ⊆ W_i`,
`codim W_i = w` and `Q ∈ C_{c_i}(q)` — give an upper code (`ShadowSamplerParams.exists_upper_code`).
The memberships `Q ∈ C_{c_i}(q)` must hold simultaneously for the distinct critical indices `c_i`;
`exists_codeAt_critOne_of_mem` shows that they can, and `shadowSamplerParams_witness` inhabits
`ShadowSamplerParams`.  The structure records one singleton membership per petal, the form
Definition 6.52 provides in §6.5; `ShadowSamplerParams.codeAt_pair` derives the pair form by
`MGr_inter`. -/
theorem shadowSampler_S1 (cs : ℕ → Fin t) (Es : Fin t → Finset ι) (ℓ s b q' D w M : ℕ)
    (pre : ℕ → F2Vec (Fin t × ι × ι))
    (Q Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      (∀ i ∈ Finset.range M,
        p / 4 ≤ finsetProb (rowSampleFinset D q' pre W)
          (shadowUpperEvent cs Es ℓ s b Q Q' Ws i) ∧
        finsetProb (rowSampleFinset D q' pre W)
          (shadowUpperEvent cs Es ℓ s b Q Q' Ws i) ≤ 4 * p) ∧
      (∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M, i ≠ j →
        finsetProb (rowSampleFinset D q' pre W)
          (fun r => shadowUpperEvent cs Es ℓ s b Q Q' Ws i r ∧
            shadowUpperEvent cs Es ℓ s b Q Q' Ws j r) ≤ 4 * p ^ 2) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, one_pos, le_rfl, by simp, by simp⟩
  have h0 : 0 ∈ Finset.range M := Finset.mem_range.2 hM
  refine ⟨finsetProb (rowSampleFinset D q' pre W) (shadowUpperEvent cs Es ℓ s b Q Q' Ws 0),
    prob_shadowUpperEvent_pos hpar h0, finsetProb_le_one _ _, fun i hi => ⟨?_, ?_⟩,
    fun i hi j hj hij => ?_⟩
  · have h := prob_shadowUpperEvent_ratio_le hpar h0 hi
    linarith [prob_shadowUpperEvent_pos hpar h0]
  · have h := prob_shadowUpperEvent_ratio_le hpar hi h0
    linarith [prob_shadowUpperEvent_pos hpar h0]
  · have hpair := prob_shadowUpperEvent_pair_le hpar hi hj hij
    have hii := prob_shadowUpperEvent_ratio_le hpar hi h0
    have hjj := prob_shadowUpperEvent_ratio_le hpar hj h0
    have hin := finsetProb_nonneg (rowSampleFinset D q' pre W)
      (shadowUpperEvent cs Es ℓ s b Q Q' Ws i)
    have hjn := finsetProb_nonneg (rowSampleFinset D q' pre W)
      (shadowUpperEvent cs Es ℓ s b Q Q' Ws j)
    nlinarith [prob_shadowUpperEvent_pos hpar h0]

/-- **S2 — label-preserving pair transfer (Equation (9.5)).**  Let `η > 0` with
`2^{-(h₀-q*)} ≤ η²/4` (`hgen`, Equation (8.3), `h₀ = shadowH0 ℓ`), and suppose that for every
petal `i < M` a uniform member of the level-`ℓ` shadow `Sh_{c_i}(ℓ; Q, Q*)` agrees with the local
decoding `f_i` with probability at least `η` (`hgood`).  Then, conditioned on `A_i`, both
endpoints of the sampled pair agree with the same `f_i` with probability at least `κ = η²/4`.

`hgood` is stated at the sampler's own `Q*` and `b`.  An existential `shadowGood` witness may use a
different `Q*` and `b`, so it does not supply `hgood`; `shadowGood_of_pinned` gives the converse
implication.

Proof: the conditioned law is an average over the upper shadows `H`
(`condProb_pairSpan_mem_eq_finsetExpect`).  On each `H` the pair agreement is at least
`x_H² - 2^{-(h₀-q*)}`, where `x_H` is the agreement probability of a uniform `ℓ`-window of `H`
(`sq_sub_le_finsetProb_indepRowTuples_pair`, Section 8).  Cauchy-Schwarz gives
`E[x²] ≥ (E x)²`, and Section 7's density bound gives `E x ≥ (9/11)η`
(`endpoint_marginal_agreement_ge`), so the probability is at least
`(81/121)η² - η²/4 ≥ η²/4`. -/
theorem shadowSampler_S2 (cs : ℕ → Fin t) (Es : Fin t → Finset ι) (ℓ s b q' D w M : ℕ)
    (pre : ℕ → F2Vec (Fin t × ι × ι))
    (Q Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (F : PacketTable t ι)
    (fs : (i : ℕ) → (Ws i →ₗ[ZMod 2] ZMod 2)) (η : ℝ)
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre)
    (hη : 0 < η)
    (hgen : (1 / 2 : ℝ) ^ (shadowH0 ℓ - q') ≤ η ^ 2 / 4)
    (hgood : ∀ i ∈ Finset.range M,
      η ≤ finsetProb (shadowFinset (cs i) Es ℓ s ℓ b Q Q' (Ws i)) (TableAgrees F (fs i))) :
    ∀ i ∈ Finset.range M,
      η ^ 2 / 4 ≤ condProb (rowSampleFinset D q' pre W)
        (shadowUpperEvent cs Es ℓ s b Q Q' Ws i)
        (fun r => TableAgrees F (fs i) (pairFst ℓ r) ∧
          TableAgrees F (fs i) (pairSnd (shadowH0 ℓ) ℓ r)) := by
  intro i hi
  have hne := shadowFinset_nonempty hpar hi
  have hmix : condProb (rowSampleFinset D q' pre W) (shadowUpperEvent cs Es ℓ s b Q Q' Ws i)
        (fun r => TableAgrees F (fs i) (pairFst ℓ r) ∧
          TableAgrees F (fs i) (pairSnd (shadowH0 ℓ) ℓ r))
      = finsetExpect (shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i))
          (fun H => finsetProb (indepRowTuples D q' pre H)
            (fun r => TableAgrees F (fs i) (pairFst ℓ r) ∧
              TableAgrees F (fs i) (pairSnd (shadowH0 ℓ) ℓ r))) := by
    rw [shadowUpperEvent_eq]
    exact condProb_pairSpan_mem_eq_finsetExpect ℓ D q' hpar.prefix_lt.le pre hpar.pre_indep _
      (shadowFinset_le_W hpar hi) (shadowFinset_finrank _ _ _ _ _ _ _ _ _)
      (shadowFinset_pre_mem hpar _ _ _) _
  rw [hmix]
  have hpt : ∀ H ∈ shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i),
      (finsetProb (midFinset ℓ Q' H) (TableAgrees F (fs i))) ^ 2
          - (1 / 2 : ℝ) ^ (shadowH0 ℓ - q')
        ≤ finsetProb (indepRowTuples D q' pre H)
            (fun r => TableAgrees F (fs i) (pairFst ℓ r) ∧
              TableAgrees F (fs i) (pairSnd (shadowH0 ℓ) ℓ r)) :=
    fun H hH => sq_sub_le_finsetProb_indepRowTuples_pair hpar hi F (fs i) hH
  refine le_trans ?_ (finsetExpect_mono _ hpt)
  rw [finsetExpect_sub_const _ _ _ hne]
  have hcs := sq_finsetExpect_le_expect_sq (shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i))
    (fun H => finsetProb (midFinset ℓ Q' H) (TableAgrees F (fs i)))
    (fun H _ => finsetProb_nonneg _ _)
  have hlow := endpoint_marginal_agreement_ge hpar hi F (fs i) η hη (hgood i hi)
  have hsq : ((9 / 11 : ℝ) * η) ^ 2
      ≤ (finsetExpect (shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i))
          (fun H => finsetProb (midFinset ℓ Q' H) (TableAgrees F (fs i)))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlow 2
  nlinarith [sq_nonneg η]

/-- **S3 — distinct-function collision (Equation (9.6)).**  Conditioned on `A_i`, a nonzero
functional `u` on `W_i` vanishes on a given endpoint `j` of the sampled pair with probability at
most `χ = 32 · 2^{-(ℓ-q*)}`.

Proof: the conditioned law is an average over the upper shadows `H`
(`condProb_pairSpan_mem_eq_finsetExpect`).  On an `H` on which `u` does not vanish identically, the
endpoint vanishes with probability at most `2·2^{-(ℓ-q*)}`
(`finsetProb_indepRowTuples_vanishesOn_le`).  The `H` on which `u` vanishes have probability at
most `2·2^{-(ℓ-q*)}` under the shadow law (`finsetProb_shadowFinset_vanishesOn_le`, which applies
Theorem 4.1 to `W_i` and to the relative hyperplane `ker u`; this is why
`ShadowSamplerParams.eps_small` covers every local codimension `w' ≤ 2w+1`).  Together they give
`4·2^{-(ℓ-q*)} ≤ χ`. -/
theorem shadowSampler_S3 (cs : ℕ → Fin t) (Es : Fin t → Finset ι) (ℓ s b q' D w M : ℕ)
    (pre : ℕ → F2Vec (Fin t × ι × ι))
    (Q Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre) :
    ∀ i ∈ Finset.range M, ∀ u : Ws i →ₗ[ZMod 2] ZMod 2, u ≠ 0 → ∀ j : Fin 2,
      condProb (rowSampleFinset D q' pre W) (shadowUpperEvent cs Es ℓ s b Q Q' Ws i)
          (fun r => VanishesOn u (pairEndpoint (shadowH0 ℓ) ℓ r j))
        ≤ 32 * (1 / 2 : ℝ) ^ (ℓ - q') := by
  intro i hi u hu jj
  have hne := shadowFinset_nonempty hpar hi
  have hmix : condProb (rowSampleFinset D q' pre W) (shadowUpperEvent cs Es ℓ s b Q Q' Ws i)
        (fun r => VanishesOn u (pairEndpoint (shadowH0 ℓ) ℓ r jj))
      = finsetExpect (shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i))
          (fun H => finsetProb (indepRowTuples D q' pre H)
            (fun r => VanishesOn u (pairEndpoint (shadowH0 ℓ) ℓ r jj))) := by
    rw [shadowUpperEvent_eq]
    exact condProb_pairSpan_mem_eq_finsetExpect ℓ D q' hpar.prefix_lt.le pre hpar.pre_indep _
      (shadowFinset_le_W hpar hi) (shadowFinset_finrank _ _ _ _ _ _ _ _ _)
      (shadowFinset_pre_mem hpar _ _ _) _
  rw [hmix]
  have hpt : ∀ H ∈ shadowFinset (cs i) Es ℓ s D b Q Q' (Ws i),
      finsetProb (indepRowTuples D q' pre H)
          (fun r => VanishesOn u (pairEndpoint (shadowH0 ℓ) ℓ r jj))
        ≤ ind (VanishesOn u H) + 2 * (1 / 2 : ℝ) ^ (ℓ - q') := by
    intro H hH
    by_cases hv : VanishesOn u H
    · rw [ind_pos _ hv]
      have h1 := finsetProb_le_one (indepRowTuples D q' pre H)
        (fun r => VanishesOn u (pairEndpoint (shadowH0 ℓ) ℓ r jj))
      have h2 : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (ℓ - q') := by positivity
      linarith
    · rw [ind_neg _ hv, zero_add]
      exact finsetProb_indepRowTuples_vanishesOn_le hpar hi u hH hv jj
  refine le_trans (finsetExpect_mono _ hpt) ?_
  rw [finsetExpect_add_const _ _ _ hne, finsetExpect_indicator]
  have hm := finsetProb_shadowFinset_vanishesOn_le hpar hi u hu
  have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (ℓ - q') := by positivity
  linarith

/-! The pruning bound does not hold for an arbitrary residual list:
`Hardness.FourToOne.Inner.Pruning` proves its negation and constructs the full global list.  The
quantitative bound on the residual pair test is not proved in this file. -/

/-! ## (F) The moment argument

The abstract estimates of Section 10 (`prob_exists_of_S1_S2`, `prob_match_le_of_S1_S3`,
`labelPreservingMoment_consistentGlobal`, `residualList_card_le`), and their instance
`shadowSampler_moment` for the shadow sampler, which uses S1-S2.  The consistency argument that
uses them is in `Hardness.FourToOne.Inner.Soundness`. -/

section Moment

variable {α γ : Type*}

/-- **Section 10: the first two moments and Paley-Zygmund.**

With `E_i ⊆ A_i`, `m` petals such that `1 ≤ mp ≤ 2`, and S1-S2 in the form `p/4 ≤ P(A_i) ≤ 4p`,
`P(A_i ∩ A_j) ≤ 4p²` and `P(E_i | A_i) ≥ κ`, the counting variable `Z = ∑_{i<m} 1_{E_i}` has
`E Z ≥ mκp/4 ≥ κ/4` and `E Z² ≤ E T² ≤ 4mp + 4m(m-1)p² ≤ 24`, whence

`P[Z > 0] ≥ (E Z)²/(E Z²) ≥ κ²/384`.

**`Z > 0` records both the pairwise agreement and the identity of the local decoding
`f_i` producing it**, because `E_i` is defined with the label.  This is exactly what the
manuscript's `𝒵_j` fails to do: `𝒵_j` is defined as pairwise agreement between `F[L₁]` and
`F[L₂]` and is later used as if it gave `F[L₁] = f_{i_j}|_{L₁}`, and pairwise agreement does not
identify the local decoding. -/
theorem prob_exists_of_S1_S2 (S : Finset α) (A E : ℕ → α → Prop) (m : ℕ) (p κ : ℝ)
    (hp : 0 < p) (hκ : 0 ≤ κ) (hmp₁ : 1 ≤ (m : ℝ) * p) (hmp₂ : (m : ℝ) * p ≤ 2)
    (hsub : ∀ i, ∀ x ∈ S, E i x → A i x)
    (hA₁ : ∀ i ∈ Finset.range m, p / 4 ≤ finsetProb S (A i))
    (hA₂ : ∀ i ∈ Finset.range m, finsetProb S (A i) ≤ 4 * p)
    (hA₃ : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i ≠ j →
      finsetProb S (fun x => A i x ∧ A j x) ≤ 4 * p ^ 2)
    (hE : ∀ i ∈ Finset.range m, κ ≤ condProb S (A i) (E i)) :
    κ ^ 2 / 384 ≤ finsetProb S (fun x => ∃ i ∈ Finset.range m, E i x) := by
  classical
  set Z := indicatorCount (Finset.range m) E with hZdef
  -- First moment.
  have hprob : ∀ i ∈ Finset.range m, p / 4 * κ ≤ finsetProb S (E i) := by
    intro i hi
    have hEA : finsetProb S (E i) = finsetProb S (fun x => A i x ∧ E i x) :=
      finsetProb_congr S fun x hx => ⟨fun h => ⟨hsub i x hx h, h⟩, fun h => h.2⟩
    rw [hEA, finsetProb_and]
    exact mul_le_mul (hA₁ i hi) (hE i hi) hκ (finsetProb_nonneg _ _)
  have hfirst : κ / 4 ≤ finsetExpect S Z := by
    rw [hZdef, finsetExpect_indicatorCount]
    have hsum : (m : ℝ) * (p / 4 * κ) ≤ ∑ i ∈ Finset.range m, finsetProb S (E i) := by
      have hs := Finset.sum_le_sum hprob
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hs
    nlinarith [hsum]
  -- Second moment.
  have hdiag : ∀ i ∈ Finset.range m, finsetProb S (fun x => E i x ∧ E i x) ≤ 4 * p := by
    intro i hi
    exact le_trans (finsetProb_mono S fun x hx h => hsub i x hx h.1) (hA₂ i hi)
  have hoff : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i ≠ j →
      finsetProb S (fun x => E i x ∧ E j x) ≤ 4 * p ^ 2 := by
    intro i hi j hj hij
    exact le_trans (finsetProb_mono S fun x hx h => ⟨hsub i x hx h.1, hsub j x hx h.2⟩)
      (hA₃ i hi j hj hij)
  have hinner : ∀ i ∈ Finset.range m,
      ∑ j ∈ Finset.range m, finsetProb S (fun x => E i x ∧ E j x)
        ≤ 4 * p + (m : ℝ) * (4 * p ^ 2) := by
    intro i hi
    have hsplit : ∑ j ∈ Finset.range m, finsetProb S (fun x => E i x ∧ E j x)
        = (∑ j ∈ (Finset.range m).erase i, finsetProb S (fun x => E i x ∧ E j x))
          + finsetProb S (fun x => E i x ∧ E i x) :=
      (Finset.sum_erase_add _ _ hi).symm
    have hbound : ∑ j ∈ (Finset.range m).erase i, finsetProb S (fun x => E i x ∧ E j x)
        ≤ ((Finset.range m).erase i).card • (4 * p ^ 2) := by
      refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
      exact hoff i hi j (Finset.mem_of_mem_erase hj) (Ne.symm (Finset.ne_of_mem_erase hj))
    have hcard : (((Finset.range m).erase i).card : ℝ) ≤ (m : ℝ) := by
      have h2 : ((Finset.range m).erase i).card ≤ m := by
        simpa [Finset.card_range] using
          Finset.card_le_card (Finset.erase_subset i (Finset.range m))
      exact_mod_cast h2
    have hp2 : (0 : ℝ) ≤ 4 * p ^ 2 := by positivity
    have hlt : ∑ j ∈ (Finset.range m).erase i, finsetProb S (fun x => E i x ∧ E j x)
        ≤ (m : ℝ) * (4 * p ^ 2) := by
      refine hbound.trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hp2
    rw [hsplit]
    linarith [hdiag i hi, hlt]
  have hsecond : finsetExpect S (fun x => (Z x) ^ 2) ≤ 24 := by
    rw [hZdef, finsetExpect_indicatorCount_sq]
    have hsum : ∑ i ∈ Finset.range m,
        ∑ j ∈ Finset.range m, finsetProb S (fun x => E i x ∧ E j x)
          ≤ (m : ℝ) * (4 * p + (m : ℝ) * (4 * p ^ 2)) := by
      have hb : ∑ i ∈ Finset.range m,
          ∑ j ∈ Finset.range m, finsetProb S (fun x => E i x ∧ E j x)
            ≤ (Finset.range m).card • (4 * p + (m : ℝ) * (4 * p ^ 2)) :=
        Finset.sum_le_card_nsmul _ _ _ hinner
      rw [Finset.card_range, nsmul_eq_mul] at hb
      exact hb
    have hmp : (0 : ℝ) ≤ (m : ℝ) * p := by positivity
    nlinarith [hsum, hmp₂, hmp]
  -- Paley-Zygmund.
  have hZnn : ∀ x ∈ S, 0 ≤ Z x := fun x _ => indicatorCount_nonneg _ _ x
  have hPZ := prob_pos_ge_of_moments S Z (κ / 4) 24 hZnn (by linarith) (by norm_num)
    hfirst hsecond
  have hev : finsetProb S (fun x => 0 < Z x)
      = finsetProb S (fun x => ∃ i ∈ Finset.range m, E i x) :=
    finsetProb_congr S fun x _ => indicatorCount_pos_iff _ _ x
  rw [hev] at hPZ
  calc κ ^ 2 / 384 = (κ / 4) ^ 2 / 24 := by ring
    _ ≤ _ := hPZ

/-- **The endpoint bound of Section 10.**  If on the event `Ev` one can always exhibit a petal
`i`, a list member `g` and an endpoint `j` at which `A_i` holds and the corresponding functional
vanishes, then S1 and S3 bound `Ev` by `2|𝓛|χ ∑_i P(A_i) ≤ 16|𝓛|χ`. -/
theorem prob_match_le_of_S1_S3 (S : Finset α) (A : ℕ → α → Prop) (m : ℕ) (p χ : ℝ)
    (L : Finset γ) (Van : ℕ → γ → Fin 2 → α → Prop) (Ev : α → Prop)
    (hp : 0 ≤ p) (hχ : 0 ≤ χ) (hmp₂ : (m : ℝ) * p ≤ 2)
    (hA₂ : ∀ i ∈ Finset.range m, finsetProb S (A i) ≤ 4 * p)
    (hS3 : ∀ i ∈ Finset.range m, ∀ g ∈ L, ∀ j : Fin 2, condProb S (A i) (Van i g j) ≤ χ)
    (hcover : ∀ x ∈ S, Ev x →
      ∃ i ∈ Finset.range m, ∃ g ∈ L, ∃ j : Fin 2, A i x ∧ Van i g j x) :
    finsetProb S Ev ≤ 16 * (L.card : ℝ) * χ := by
  classical
  set T : Finset (ℕ × γ × Fin 2) :=
    (Finset.range m) ×ˢ (L ×ˢ (Finset.univ : Finset (Fin 2))) with hTdef
  have hmemT : ∀ q : ℕ × γ × Fin 2,
      q ∈ T ↔ (q.1 ∈ Finset.range m ∧ q.2.1 ∈ L) := by
    intro q
    rw [hTdef]
    simp [Finset.mem_product]
  have hunion : finsetProb S Ev
      ≤ ∑ q ∈ T, finsetProb S (fun x => A q.1 x ∧ Van q.1 q.2.1 q.2.2 x) := by
    refine finsetProb_le_sum S T Ev _ ?_
    intro x hx hEv
    obtain ⟨i, hi, g, hg, j, hAi, hVan⟩ := hcover x hx hEv
    exact ⟨(i, g, j), (hmemT _).2 ⟨hi, hg⟩, ⟨hAi, hVan⟩⟩
  have hterm : ∀ q ∈ T, finsetProb S (fun x => A q.1 x ∧ Van q.1 q.2.1 q.2.2 x)
      ≤ 4 * p * χ := by
    intro q hq
    rw [hmemT] at hq
    rw [finsetProb_and]
    exact mul_le_mul (hA₂ q.1 hq.1) (hS3 q.1 hq.1 q.2.1 hq.2 q.2.2)
      (condProb_nonneg _ _ _) (by positivity)
  have hcardT : (T.card : ℝ) = (m : ℝ) * ((L.card : ℝ) * 2) := by
    rw [hTdef, Finset.card_product, Finset.card_product, Finset.card_range,
      Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  have hsum : ∑ q ∈ T, finsetProb S (fun x => A q.1 x ∧ Van q.1 q.2.1 q.2.2 x)
      ≤ (T.card : ℝ) * (4 * p * χ) := by
    have hb := Finset.sum_le_card_nsmul T _ (4 * p * χ) hterm
    simpa [nsmul_eq_mul] using hb
  refine hunion.trans (hsum.trans ?_)
  rw [hcardT]
  have hLc : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg _
  nlinarith [hmp₂, hχ, hLc, mul_nonneg hLc hχ]

/-- **The abstract consistency theorem of Section 10.**  Assume S1-S2 for events `E_i ⊆ A_i`
(`hA₁`-`hA₃`, `hE`) with `1 ≤ mp ≤ 2`; the pruning bound `σ + ε_frame` for the event that some
`E_i` holds while `Match` fails (`hprune`); and, if `Consistent` fails, S3 (`hS3`) and the fact
that every outcome on which some `E_i` and `Match` hold lies in some `A_i ∩ Van_{i,g,j}`
(`hcover`).  Then the numerical gap `σ + ε_frame + 16|𝓛|χ < κ²/384` of Equation (10.4) forces
`Consistent`.  The proof compares the lower bound `κ²/384` of `prob_exists_of_S1_S2` with the
upper bound `σ + ε_frame + 16|𝓛|χ` from `hprune` and `prob_match_le_of_S1_S3`.

In the application `Consistent` says that some global occurring function extends one of the
local decodings `f_i`.  Extension-preserving maximality (Definition 3.5 as corrected in
`Hardness/FourToOne/ERRATA.md` E91 — the order `(f,W) ≼ (g,Z) ⟺ W ⊆ Z ∧ g|_W = f`) then promotes
the resulting occurring pair to a maximal one without losing the agreement with `f_i`, which is
what excellence requires.  Under the manuscript's order the promotion could drop the decoded
function.  The argument that derives the moment, collision and pruning bounds from the packet
inputs is in `Hardness.FourToOne.Inner.Soundness`. -/
theorem labelPreservingMoment_consistentGlobal (S : Finset α) (A E : ℕ → α → Prop) (m : ℕ)
    (p κ σ εframe χ : ℝ) (L : Finset γ) (Van : ℕ → γ → Fin 2 → α → Prop)
    (Match : α → Prop) (Consistent : Prop)
    (hp : 0 < p) (hκ : 0 ≤ κ) (hχ : 0 ≤ χ)
    (hmp₁ : 1 ≤ (m : ℝ) * p) (hmp₂ : (m : ℝ) * p ≤ 2)
    (hsub : ∀ i, ∀ x ∈ S, E i x → A i x)
    (hA₁ : ∀ i ∈ Finset.range m, p / 4 ≤ finsetProb S (A i))
    (hA₂ : ∀ i ∈ Finset.range m, finsetProb S (A i) ≤ 4 * p)
    (hA₃ : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i ≠ j →
      finsetProb S (fun x => A i x ∧ A j x) ≤ 4 * p ^ 2)
    (hE : ∀ i ∈ Finset.range m, κ ≤ condProb S (A i) (E i))
    (hS3 : ¬ Consistent →
      ∀ i ∈ Finset.range m, ∀ g ∈ L, ∀ j : Fin 2, condProb S (A i) (Van i g j) ≤ χ)
    (hprune : finsetProb S (fun x => (∃ i ∈ Finset.range m, E i x) ∧ ¬ Match x) ≤ σ + εframe)
    (hcover : ¬ Consistent → ∀ x ∈ S, ((∃ i ∈ Finset.range m, E i x) ∧ Match x) →
      ∃ i ∈ Finset.range m, ∃ g ∈ L, ∃ j : Fin 2, A i x ∧ Van i g j x)
    (hgap : σ + εframe + 16 * (L.card : ℝ) * χ < κ ^ 2 / 384) :
    Consistent := by
  by_contra hC
  have hmoment := prob_exists_of_S1_S2 S A E m p κ hp hκ hmp₁ hmp₂ hsub hA₁ hA₂ hA₃ hE
  have hmatch := prob_match_le_of_S1_S3 S A m p χ L Van
    (fun x => (∃ i ∈ Finset.range m, E i x) ∧ Match x) hp.le hχ hmp₂ hA₂ (hS3 hC) (hcover hC)
  have hsplit := finsetProb_split S (fun x => ∃ i ∈ Finset.range m, E i x) Match
  linarith

/-- **The residual list bound of Section 10.**

If every member of `𝓛` agrees at a uniform location with probability at least `a > 0`, and
distinct members agree there simultaneously with probability at most `ξ ≥ 0`, then `a² ≥ 2ξ`
forces `|𝓛| ≤ 2/a`.

Proof: let `Y` count the agreeing list labels at a uniform location and `s = E Y`,
so `s ≥ |𝓛|a`, while pair collisions give `s² ≤ E Y² ≤ s + |𝓛|(|𝓛|-1)ξ`.  If `|𝓛| > 2/a` then
`s > 2`, and monotonicity of `x² - x` for `x ≥ 1/2` gives
`s² - s ≥ |𝓛|²a² - |𝓛|a > |𝓛|²a²/2 ≥ |𝓛|²ξ`, contradicting the collision bound. -/
theorem residualList_card_le (S : Finset α) (L : Finset γ) (Ag : γ → α → Prop) (a ξ : ℝ)
    (ha : 0 < a) (hξ : 0 ≤ ξ) (hlist : ∀ g ∈ L, a ≤ finsetProb S (Ag g))
    (hcoll : ∀ g ∈ L, ∀ g' ∈ L, g ≠ g' → finsetProb S (fun x => Ag g x ∧ Ag g' x) ≤ ξ)
    (hgap : 2 * ξ ≤ a ^ 2) :
    (L.card : ℝ) ≤ 2 / a := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  have hNa : 2 < (L.card : ℝ) * a := by
    have h := (div_lt_iff₀ ha).1 hcon
    linarith
  set Y := indicatorCount L Ag with hYdef
  have hYnn : ∀ x ∈ S, 0 ≤ Y x := fun x _ => indicatorCount_nonneg _ _ x
  set s := finsetExpect S Y with hsdef
  have hs1 : (L.card : ℝ) * a ≤ s := by
    rw [hsdef, hYdef, finsetExpect_indicatorCount]
    have hsum := Finset.sum_le_sum hlist
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  have hsq : s ^ 2 ≤ finsetExpect S (fun x => (Y x) ^ 2) :=
    sq_finsetExpect_le_expect_sq S Y hYnn
  have hsecond : finsetExpect S (fun x => (Y x) ^ 2)
      ≤ s + (L.card : ℝ) * ((L.card : ℝ) * ξ) := by
    rw [hYdef, finsetExpect_indicatorCount_sq]
    have hinner : ∀ g ∈ L, ∑ g' ∈ L, finsetProb S (fun x => Ag g x ∧ Ag g' x)
        ≤ finsetProb S (Ag g) + (L.card : ℝ) * ξ := by
      intro g hg
      have hsplit : ∑ g' ∈ L, finsetProb S (fun x => Ag g x ∧ Ag g' x)
          = (∑ g' ∈ L.erase g, finsetProb S (fun x => Ag g x ∧ Ag g' x))
            + finsetProb S (fun x => Ag g x ∧ Ag g x) :=
        (Finset.sum_erase_add _ _ hg).symm
      have hdiag : finsetProb S (fun x => Ag g x ∧ Ag g x) = finsetProb S (Ag g) :=
        finsetProb_congr S fun _ _ => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      have hbound : ∑ g' ∈ L.erase g, finsetProb S (fun x => Ag g x ∧ Ag g' x)
          ≤ (L.erase g).card • ξ :=
        Finset.sum_le_card_nsmul _ _ _ fun g' hg' =>
          hcoll g hg g' (Finset.mem_of_mem_erase hg') (Ne.symm (Finset.ne_of_mem_erase hg'))
      have hcard : ((L.erase g).card : ℝ) ≤ (L.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.erase_subset g L)
      have hle : ∑ g' ∈ L.erase g, finsetProb S (fun x => Ag g x ∧ Ag g' x)
          ≤ (L.card : ℝ) * ξ := by
        refine hbound.trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard hξ
      rw [hsplit, hdiag]
      linarith
    have hb : ∑ g ∈ L, ∑ g' ∈ L, finsetProb S (fun x => Ag g x ∧ Ag g' x)
        ≤ ∑ g ∈ L, (finsetProb S (Ag g) + (L.card : ℝ) * ξ) := Finset.sum_le_sum hinner
    have hb2 : ∑ g ∈ L, (finsetProb S (Ag g) + (L.card : ℝ) * ξ)
        = (∑ g ∈ L, finsetProb S (Ag g)) + (L.card : ℝ) * ((L.card : ℝ) * ξ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hb3 : (∑ g ∈ L, finsetProb S (Ag g)) = s := by
      rw [hsdef, hYdef, finsetExpect_indicatorCount]
    rw [hb2, hb3] at hb
    exact hb
  have h1 : (1 : ℝ) / 2 ≤ (L.card : ℝ) * a := by linarith
  have hNnn : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg _
  have hmono : ((L.card : ℝ) * a) ^ 2 - (L.card : ℝ) * a ≤ s ^ 2 - s := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (by linarith : (0 : ℝ) ≤ s + (L.card : ℝ) * a - 1)]
  have hstep1 : s ^ 2 - s ≤ (L.card : ℝ) * ((L.card : ℝ) * ξ) := by linarith
  have hstep2 : (L.card : ℝ) * ((L.card : ℝ) * ξ) ≤ ((L.card : ℝ) * a) ^ 2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hgap (sq_nonneg ((L.card : ℝ)))]
  have hstep3 : ((L.card : ℝ) * a) ^ 2 - (L.card : ℝ) * a ≤ ((L.card : ℝ) * a) ^ 2 / 2 := by
    linarith
  nlinarith [hstep3, hNa, mul_pos (by linarith : (0 : ℝ) < (L.card : ℝ) * a - 2)
    (by linarith : (0 : ℝ) < (L.card : ℝ) * a)]

end Moment

/-! ### The moment bound for the shadow sampler

`shadowSampler_moment` applies `prob_exists_of_S1_S2` to the shadow sampler, with S1-S2 supplied
by `shadowSampler_S1` and `shadowSampler_S2`.  S3 (`shadowSampler_S3`) is used by the consistency
argument in `Hardness.FourToOne.Inner.Soundness`. -/

/-- **The moment bound for the shadow sampler.**  Under the hypotheses of `shadowSampler_S2`
there is `p > 0` such that, whenever `M ≥ m = ⌈1/p⌉` (`shadowPetals p`),

`P[ ∃ i < m : A_i holds and both endpoints agree with f_i ] ≥ κ²/384`,  `κ = η²/4`,

for the row sampler of Equation (9.2).  The event is `shadowLabelEvent`, which records the
identity of the local decoding.  The proof applies `prob_exists_of_S1_S2` with `p` the reference
probability of `shadowSampler_S1` and the conditional bound of `shadowSampler_S2`. -/
theorem shadowSampler_moment (cs : ℕ → Fin t) (Es : Fin t → Finset ι) (ℓ s b q' D w M : ℕ)
    (pre : ℕ → F2Vec (Fin t × ι × ι))
    (Q Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (F : PacketTable t ι)
    (fs : (i : ℕ) → (Ws i →ₗ[ZMod 2] ZMod 2)) (η : ℝ)
    (hpar : ShadowSamplerParams cs Es ℓ s b q' D w M Q Q' W Ws pre) (hη : 0 < η)
    (hgen : (1 / 2 : ℝ) ^ (shadowH0 ℓ - q') ≤ η ^ 2 / 4)
    (hgood : ∀ i ∈ Finset.range M,
      η ≤ finsetProb (shadowFinset (cs i) Es ℓ s ℓ b Q Q' (Ws i)) (TableAgrees F (fs i))) :
    ∃ p : ℝ, 0 < p ∧ (shadowPetals p ≤ M →
      (η ^ 2 / 4) ^ 2 / 384
        ≤ finsetProb (rowSampleFinset D q' pre W)
            (fun r => ∃ i ∈ Finset.range (shadowPetals p),
              shadowLabelEvent cs Es ℓ s b Q Q' Ws F fs i r)) := by
  classical
  obtain ⟨p, hp, hp1, hS1a, hS1b⟩ :=
    shadowSampler_S1 cs Es ℓ s b q' D w M pre Q Q' W Ws hpar
  refine ⟨p, hp, fun hmM => ?_⟩
  obtain ⟨hmp₁, hmp₂⟩ := shadowPetals_mul_bounds hp hp1
  have hmem : ∀ i ∈ Finset.range (shadowPetals p), i ∈ Finset.range M := fun i hi =>
    Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hi) hmM)
  have hS2 := shadowSampler_S2 cs Es ℓ s b q' D w M pre Q Q' W Ws F fs η hpar hη hgen hgood
  refine prob_exists_of_S1_S2 (rowSampleFinset D q' pre W)
    (shadowUpperEvent cs Es ℓ s b Q Q' Ws)
    (shadowLabelEvent cs Es ℓ s b Q Q' Ws F fs) (shadowPetals p) p (η ^ 2 / 4)
    hp (by positivity) hmp₁ hmp₂ (fun i x _ h => h.1)
    (fun i hi => (hS1a i (hmem i hi)).1) (fun i hi => (hS1a i (hmem i hi)).2)
    (fun i hi j hj hij => hS1b i (hmem i hi) j (hmem j hj) hij) (fun i hi => ?_)
  refine le_trans (hS2 i (hmem i hi)) ?_
  refine le_of_eq (condProb_congr _ _ fun r _ hAi => ?_)
  exact ⟨fun h => ⟨hAi, h⟩, fun h => h.2⟩


/-! ## From §6.5 data to `ShadowSamplerParams`

`shadowSampler_S1`-`S3` assume `ShadowSamplerParams`.  Claim 6.56 (`prob_isGood3_ge` in
`Hardness.FourToOne.Inner.GoodTuples`), whose printed distribution-comparison proof fails
(`Hardness/FourToOne/ERRATA.md` E90) and is replaced by the shadow argument, has instead the
following data:

* `M` answerable Bob-packets, i.e. `AnswerableBobUsing ℓ₁ s q₀ (c i) G (pb i) Q (f i) (W i)`
  (Definition 6.52), each of whose first clause is a **singleton** mixed-Grassmann membership
  `MGr (critOne (c i)) ℰ' q₀ (2^{2ℓ₁-q₀}s) Q` for one common `Q`;
* a `Q*` with `relCodim Q Q* ≤ 1` (`IsGood3`'s existential);
* the output of the sunflower extraction, `Hardness.FourToOne.Sunflower.exists_sunflower` (Lemma
  3.8), which is a `Finset` `T` of petals, a common span `W`, and `IsSunflower W T sfl`;
* the numeric parameter conditions of §12.

The theorems below derive `ShadowSamplerParams` from that data.  Four points concern how the data
must be prepared:

1. **Code membership is per petal.**  Definition 6.52 gives one singleton membership per packet
   (`MGr_of_union` derives a singleton membership from a pooled one), so the field `codeAt_crit`
   asks for one membership per petal; the pair form the counting proofs use is derived
   (`ShadowSamplerParams.codeAt_pair`).
2. **Codimensions must be bucketed before the extraction.**  Definition 6.52 gives only
   `relCodim (bobPacketSpace pb) (W i) ≤ q₀`, whereas `exists_sunflower` needs all `W i` of the
   same codimension `r`.  The petals are first pigeonholed by their `≤ q₀ + 1` possible
   codimensions, keeping the largest bucket (`exists_sunflower_of_codim_le` below), before
   `exists_shadowSamplerParams_of_sunflower` is applied.  This is why `sfl` and `cW` below are
   arbitrary natural numbers rather than functions of `q₀`.
3. **The petal codimension is measured in two ambient spaces.**  `Ws_codim` is codimension in
   `𝒱(ℰ')` and `Ws_inter_codim` is relative to `W`.  Lemma 3.8 supplies the latter directly
   (`petal_codim`, `pair_codim`); the former is the sum `sfl + cW` of the sunflower's relative
   codimension and the codimension of `W` in `𝒱(ℰ')`, which is `hWcodim` below.  Writing the
   intersection clause in `𝒱(ℰ')` instead would force `cW = 0`, i.e. `W = 𝒱(ℰ')`, which the
   extraction does not produce in general.
4. **`Es_card_eq` is an assumption of Section 6** and is not derivable here: the homogeneity of
   `λ` moves the critical block `c_i` to `c_j` by a coordinate permutation, which exists only when
   the two blocks have equal size.  The blocks must therefore be ghost-thinned to a common size;
   for blocks of different sizes `card_shadowFinset_le_ratio` is false. -/

section ConsumerInterface

variable {cs : ℕ → Fin t} {Es : Fin t → Finset ι} {ℓ s b q' M sfl cW : ℕ}
  {Q Q' W : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
  {Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
  {T : Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))}

/-! ### Bucketing the petals by codimension

Definition 6.52 bounds a petal's codimension, `relCodim (bobPacketSpace pb) (W i) ≤ q₀`, whereas
the field `Ws_codim` of `ShadowSamplerParams` needs an *exact* codimension, and
`Hardness.FourToOne.Sunflower.exists_sunflower` (Lemma 3.8) needs every petal at the *same* exact
codimension. Pigeonholing the `≤ q₀ + 1` possible values and keeping the largest bucket gives
such a family, at a cost of a factor `q₀ + 1` in the petal count. This is applied before
`exists_shadowSamplerParams_of_sunflower`. -/

/-- **Pigeonhole on a bounded `ℕ`-valued statistic.**  If `f` takes values in `[0, q]` on `S`,
some level set carries at least a `1/(q+1)` fraction of `S`.

Stated multiplicatively (`|S| ≤ (q+1)·|fibre|`) rather than as `|S|/(q+1) ≤ |fibre|`, so that no
truncated division appears and `q+1` can be cancelled directly. -/
theorem exists_fiber_card_ge {α : Type*} (S : Finset α) (f : α → ℕ) (q : ℕ)
    (hf : ∀ a ∈ S, f a ≤ q) :
    ∃ r ≤ q, S.card ≤ (q + 1) * (S.filter (fun a => f a = r)).card := by
  classical
  have hsum : S.card = ∑ r ∈ Finset.range (q + 1), (S.filter (fun a => f a = r)).card :=
    Finset.card_eq_sum_card_fiberwise fun a ha =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (hf a ha))
  have hle : ∑ _r ∈ Finset.range (q + 1), S.card
      ≤ ∑ r ∈ Finset.range (q + 1), (q + 1) * (S.filter (fun a => f a = r)).card := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, ← hsum]
  obtain ⟨r, hr, hrle⟩ :=
    Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero q)) hle
  exact ⟨r, Nat.lt_succ_iff.1 (Finset.mem_range.1 hr), hrle⟩

/-- **Codimension is additive along a chain.**  For `U ≤ P`, the ambient codimension of `U` is the
ambient codimension of `P` plus the codimension of `U` *relative to* `P`.

This is the conversion Definition 6.52 needs: it bounds `relCodim (bobPacketSpace pb) (W i)`,
while `exists_sunflower` is stated in the ambient with `submoduleCodim`.  When all the petals sit
in one packet space the two statistics differ by the constant `codim P`, so bucketing by
either gives the same buckets — and a *proper* packet space makes every petal's ambient
codimension at least `1`, which is `exists_sunflower`'s `1 ≤ r`. -/
theorem submoduleCodim_eq_add_relCodim {V : Type*} [AddCommGroup V]
    [Module Boolean.F2 V] [Module.Finite Boolean.F2 V]
    {P U : Submodule Boolean.F2 V} (hUP : U ≤ P) :
    Grassmann.submoduleCodim U
      = Grassmann.submoduleCodim P + FourToOne.relCodim P U := by
  have h1 : Module.finrank Boolean.F2 ↥U ≤ Module.finrank Boolean.F2 ↥P :=
    Submodule.finrank_mono hUP
  have h2 : Module.finrank Boolean.F2 ↥P ≤ Module.finrank Boolean.F2 V :=
    Submodule.finrank_le P
  rw [Grassmann.submoduleCodim, Grassmann.submoduleCodim,
    FourToOne.relCodim]
  omega

/-- **Bucketing by ambient codimension.**  From a family of subspaces of codimension at most `q₀`,
keep the largest exact-codimension bucket: a subfamily at one exact codimension `r ≤ q₀` (measured
by `Grassmann.submoduleCodim`, as in `exists_sunflower`), holding at least a `1/(q₀+1)` fraction
of the family. -/
theorem exists_constant_codim_subfamily {V : Type*} [AddCommGroup V]
    [Module Boolean.F2 V]
    (𝒲 : Finset (Submodule Boolean.F2 V)) (q₀ : ℕ)
    (hle : ∀ Wi ∈ 𝒲, Grassmann.submoduleCodim Wi ≤ q₀) :
    ∃ r ≤ q₀, ∃ 𝒲' ⊆ 𝒲, (∀ Wi ∈ 𝒲', Grassmann.submoduleCodim Wi = r) ∧
      𝒲.card ≤ (q₀ + 1) * 𝒲'.card := by
  classical
  obtain ⟨r, hrq, hcard⟩ := exists_fiber_card_ge 𝒲 Grassmann.submoduleCodim q₀ hle
  exact ⟨r, hrq, 𝒲.filter (fun Wi => Grassmann.submoduleCodim Wi = r),
    Finset.filter_subset _ _, fun Wi hWi => (Finset.mem_filter.1 hWi).2, hcard⟩

/-- Monotonicity of the sunflower count in the codimension: `(m·2^r)^r ≤ (m·2^{q₀})^{q₀}` for
`1 ≤ m` and `r ≤ q₀`. -/
theorem sunflower_count_mono {m r q₀ : ℕ} (hm : 1 ≤ m) (hr : r ≤ q₀) :
    (m * 2 ^ r) ^ r ≤ (m * 2 ^ q₀) ^ q₀ :=
  le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left m (Nat.pow_le_pow_right two_pos hr)) r)
    (Nat.pow_le_pow_right (le_trans hm (Nat.le_mul_of_pos_right m (Nat.two_pow_pos q₀))) hr)

/-- **Lemma 3.8 for petals of bounded codimension.**  If `2 ≤ m` and `𝒲` is a family of
subspaces with `1 ≤ codim W_i ≤ q₀` and `(q₀+1)·(m·2^{q₀})^{q₀} ≤ |𝒲|`, then some `T ⊆ 𝒲` with
`|T| = m` is a sunflower: there are `W`, `1 ≤ r ≤ q₀` and `0 < s ≤ r` with `codim W = r - s` and
`IsSunflower W T s`.

`exists_sunflower` wants all petals at one *exact* codimension `r` with `1 ≤ r`, and needs
`(m·2^r)^r ≤ |T|`.  Bucketing (`exists_constant_codim_subfamily`) supplies the first at a cost of
a factor `q₀ + 1` in the count, and `sunflower_count_mono` replaces the unknown `r` by `q₀`, so
the single uniform bound `hN` suffices.

`hpos` (no petal is the whole space) gives `exists_sunflower`'s `1 ≤ r`.  In the application the
petals sit in a *proper* packet space `P`, and `submoduleCodim_eq_add_relCodim` gives
`codim W_i ≥ codim P ≥ 1`. -/
theorem exists_sunflower_of_codim_le {V : Type*} [AddCommGroup V]
    [Module Boolean.F2 V] [Finite V] [Module.Finite Boolean.F2 V]
    {q₀ m : ℕ} (hm : 2 ≤ m) (𝒲 : Finset (Submodule Boolean.F2 V))
    (hle : ∀ Wi ∈ 𝒲, Grassmann.submoduleCodim Wi ≤ q₀)
    (hpos : ∀ Wi ∈ 𝒲, 1 ≤ Grassmann.submoduleCodim Wi)
    (hN : (q₀ + 1) * (m * 2 ^ q₀) ^ q₀ ≤ 𝒲.card) :
    ∃ T ⊆ 𝒲, T.card = m ∧ ∃ (W : Submodule Boolean.F2 V) (r s : ℕ),
      1 ≤ r ∧ r ≤ q₀ ∧ 0 < s ∧ s ≤ r ∧ Grassmann.submoduleCodim W = r - s ∧
      FourToOne.Sunflower.IsSunflower W T s := by
  classical
  obtain ⟨r, hrq, 𝒲', hsub, hconst, hcard⟩ := exists_constant_codim_subfamily 𝒲 q₀ hle
  -- the bucket is big enough for Lemma 3.8, after cancelling the pigeonhole loss
  have hbig : (m * 2 ^ q₀) ^ q₀ ≤ 𝒲'.card := by
    have h := le_trans hN hcard
    exact Nat.le_of_mul_le_mul_left h (Nat.succ_pos q₀)
  have hbig' : (m * 2 ^ r) ^ r ≤ 𝒲'.card :=
    le_trans (sunflower_count_mono (le_trans one_le_two hm) hrq) hbig
  -- the bucket is nonempty, so its codimension `r` inherits `1 ≤ r` from `hpos`
  have hone : 1 ≤ (m * 2 ^ q₀) ^ q₀ :=
    Nat.one_le_pow _ _ (Nat.mul_pos (lt_of_lt_of_le two_pos hm) (Nat.two_pow_pos q₀))
  obtain ⟨Wi, hWi⟩ : 𝒲'.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le hone hbig)
  have hr1 : 1 ≤ r := (hconst Wi hWi) ▸ hpos Wi (hsub hWi)
  obtain ⟨T, hT𝒲', hTcard, W, s, hs0, hsr, hWcodim, hsf⟩ :=
    FourToOne.Sunflower.exists_sunflower hr1 hm 𝒲' hconst hbig'
  exact ⟨T, le_trans hT𝒲' hsub, hTcard, W, r, s, hr1, hrq, hs0, hsr, hWcodim, hsf⟩

/-- **The pigeonhole loss is affordable.**  For `2 ≤ m`,
`(q₀+1)·(m·2^{q₀})^{q₀} ≤ (m·2^{q₀+1})^{q₀+1}`: the factor `q₀ + 1` the bucketing costs is
absorbed by raising `q₀` to `q₀ + 1` inside Lemma 3.8's counting hypothesis.

So the bucketing does not change the order of the requirement: `exists_sunflower` already asks
for `(m·2^{q₀})^{q₀}` petals, and one extra unit in the exponent dominates a linear factor. -/
theorem sunflower_pigeonhole_loss_affordable {q₀ m : ℕ} (hm : 2 ≤ m) :
    (q₀ + 1) * (m * 2 ^ q₀) ^ q₀ ≤ (m * 2 ^ (q₀ + 1)) ^ (q₀ + 1) := by
  have hbase : 1 ≤ m * 2 ^ q₀ :=
    Nat.mul_pos (by omega) (Nat.two_pow_pos q₀)
  -- `(m·2^{q₀+1})^{q₀+1} = (2·(m·2^{q₀}))^{q₀+1} = 2^{q₀+1} · (m·2^{q₀})^{q₀} · (m·2^{q₀})`
  have hkey : m * 2 ^ (q₀ + 1) = 2 * (m * 2 ^ q₀) := by ring
  have hsplit : (m * 2 ^ (q₀ + 1)) ^ (q₀ + 1)
      = 2 ^ (q₀ + 1) * ((m * 2 ^ q₀) ^ q₀ * (m * 2 ^ q₀)) := by
    rw [hkey, Nat.mul_pow, pow_succ (m * 2 ^ q₀) q₀]
  rw [hsplit]
  -- and `q₀ + 1 ≤ 2^{q₀+1} ≤ 2^{q₀+1} · (m·2^{q₀})`
  have hexp : q₀ + 1 ≤ 2 ^ (q₀ + 1) := Nat.lt_two_pow_self.le
  calc (q₀ + 1) * (m * 2 ^ q₀) ^ q₀
      ≤ 2 ^ (q₀ + 1) * (m * 2 ^ q₀) ^ q₀ := Nat.mul_le_mul_right _ hexp
    _ ≤ 2 ^ (q₀ + 1) * ((m * 2 ^ q₀) ^ q₀ * (m * 2 ^ q₀)) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hbase)

/-- **The bucketing loss is within the loss of Lemma 6.60, step 1.**  For `2 ≤ q₀`,
`2q₀ + 1 ≤ 2^{q₀²}`.

Step 1 of Lemma 6.60 (`exists_consistent_decoding` in `Hardness.FourToOne.Inner.Soundness`)
fixes `Q'` *and* the codimension `w` simultaneously on a `2^{-2q₀²}` fraction of the `m`
Bob-packets; the labels are the subspaces of the `q₀`-dimensional `Q` together with the
codimension, and the paper allows `2^{q₀²}` of them.  Fixing `w` alone, which is all
`exists_sunflower_of_codim_le` needs, has at most `2q₀ + 1` labels (Definition 6.52 gives
`relCodim ≤ q₀`, and §6.7 works with the bound `≤ 2q₀`).  So the pigeonhole factor is no larger
than the loss already incurred in step 1 of §6.7. -/
theorem pigeonhole_loss_le_paper_budget {q₀ : ℕ} (hq : 2 ≤ q₀) :
    2 * q₀ + 1 ≤ 2 ^ (q₀ ^ 2) := by
  have h1 : 2 * q₀ + 1 ≤ 2 ^ (2 * q₀) := Nat.lt_two_pow_self
  have h2 : 2 * q₀ ≤ q₀ ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right q₀ hq
  exact le_trans h1 (Nat.pow_le_pow_right two_pos h2)

/-- **The hypotheses of `exists_sunflower_of_codim_le` can be met**, shown by applying it to
explicit data.

The data are the eight coordinate hyperplanes of `𝔽₂^8`: each is the kernel of a surjective
functional, so each has codimension exactly `1 ≤ q₀ = 1`, they are pairwise distinct because
`e_j ∈ ker(proj j')` exactly when `j' ≠ j`, and `8 = (q₀+1)·(m·2^{q₀})^{q₀}` at `m = 2` — the
count hypothesis is met with nothing to spare. -/
theorem exists_sunflower_of_codim_le_applies :
    ∃ 𝒲 T : Finset (Submodule (ZMod 2) (F2Vec (Fin 8))),
      8 ≤ 𝒲.card ∧ T ⊆ 𝒲 ∧ T.card = 2 ∧
      ∃ (W : Submodule (ZMod 2) (F2Vec (Fin 8))) (s : ℕ),
        0 < s ∧ FourToOne.Sunflower.IsSunflower W T s := by
  classical
  set co : Fin 8 → Submodule (ZMod 2) (F2Vec (Fin 8)) :=
    fun j => LinearMap.ker (LinearMap.proj j) with hco
  have hsurj : ∀ j : Fin 8,
      LinearMap.range (LinearMap.proj j : F2Vec (Fin 8) →ₗ[ZMod 2] ZMod 2) = ⊤ :=
    fun _ => LinearMap.range_eq_top.2 fun y => ⟨fun _ => y, rfl⟩
  have hdim : Module.finrank (ZMod 2) (F2Vec (Fin 8)) = 8 := by simp [F2Vec]
  have hrank : ∀ j : Fin 8, Module.finrank (ZMod 2) ↥(co j) + 1 = 8 := by
    intro j
    have h := finrank_ker_add_of_surj
      (LinearMap.proj j : F2Vec (Fin 8) →ₗ[ZMod 2] ZMod 2) (hsurj j)
    rw [hdim] at h
    simpa using h
  have hcodim : ∀ j : Fin 8, Grassmann.submoduleCodim (co j) = 1 := by
    intro j
    have hb : Module.finrank Boolean.F2 ↥(co j)
        = Module.finrank (ZMod 2) ↥(co j) := rfl
    have hb2 : Module.finrank Boolean.F2 (F2Vec (Fin 8))
        = Module.finrank (ZMod 2) (F2Vec (Fin 8)) := rfl
    rw [Grassmann.submoduleCodim, hb, hb2, hdim]
    have := hrank j
    omega
  have hmem : ∀ j j' : Fin 8, stdBasis j ∈ co j' ↔ j' ≠ j := by
    intro j j'
    rw [hco]
    simp only [LinearMap.mem_ker, LinearMap.proj_apply, stdBasis_apply]
    constructor
    · intro h hEq
      rw [hEq, if_pos rfl] at h
      exact one_ne_zero h
    · intro h
      exact if_neg h
  have hinj : Function.Injective co := by
    intro j j' hEq
    by_contra hne
    have h1 : stdBasis j ∈ co j' := (hmem j j').2 (fun hh => hne hh.symm)
    rw [← hEq] at h1
    exact absurd rfl ((hmem j j).1 h1)
  have hcard : (Finset.image co Finset.univ).card = 8 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨T, hT, hTcard, W, r, s, -, -, hs0, -, -, hsf⟩ :=
    exists_sunflower_of_codim_le (q₀ := 1) (m := 2) le_rfl (Finset.image co Finset.univ)
      (fun Wi hWi => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hWi
        exact le_of_eq (hcodim j))
      (fun Wi hWi => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hWi
        exact (hcodim j).ge)
      (by rw [hcard]; norm_num)
  exact ⟨Finset.image co Finset.univ, T, hcard.ge, hT, hTcard, W, s, hs0, hsf⟩

/-- **An ordered basis of `Q'` as a prefix.**  If `Q'` has rank `q'` and `Q' ≤ W`, there is
`pre : ℕ → 𝔽₂^{t×ι×ι}` whose first `q'` values are linearly independent, lie in `W`, and span
`Q'`.

These are the fields `pre_span`, `pre_mem_W`, `pre_indep` of `ShadowSamplerParams`; the values of
`pre` beyond `q'` play no role.  The proof extends the empty family inside `Q'` to an ordered
basis with `exists_fin_extend`. -/
theorem exists_shadowPrefix
    (hQ'rank : Module.finrank (ZMod 2) Q' = q') (hQ'W : Q' ≤ W) :
    ∃ pre : ℕ → F2Vec (Fin t × ι × ι),
      Submodule.span (ZMod 2) (pre '' {i : ℕ | i < q'}) = Q' ∧
      (∀ j < q', pre j ∈ W) ∧
      LinearIndependent (ZMod 2) (fun i : Fin q' => pre (i : ℕ)) := by
  classical
  obtain ⟨v, hvli, hvQ', -⟩ := exists_fin_extend (W := Q') (m := 0) (n := q')
    (Nat.zero_le _) (le_of_eq hQ'rank.symm) Fin.elim0 linearIndependent_empty_type
    (fun k => k.elim0)
  refine ⟨fun k => if h : k < q' then v ⟨k, h⟩ else 0, ?_, ?_, ?_⟩
  · have himg : (fun k : ℕ => if h : k < q' then v ⟨k, h⟩ else 0) '' {i : ℕ | i < q'}
        = Set.range v := by
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hk' : k < q' := hk
        refine ⟨⟨k, hk'⟩, ?_⟩
        show v ⟨k, hk'⟩ = if h : k < q' then v ⟨k, h⟩ else 0
        rw [dif_pos hk']
      · rintro ⟨m, rfl⟩
        exact ⟨(m : ℕ), m.2, by simp only [dif_pos m.2]⟩
    rw [himg]
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨m, rfl⟩; exact hvQ' m
    · rw [finrank_span_eq_card hvli, Fintype.card_fin, hQ'rank]
  · intro j hj
    simp only [dif_pos hj]
    exact hQ'W (hvQ' _)
  · have heq : (fun i : Fin q' => if h : (i : ℕ) < q' then v ⟨(i : ℕ), h⟩ else 0) = v := by
      funext i
      simp only [dif_pos i.2]
    simpa only [heq] using hvli

/-- **`ShadowSamplerParams` from the data of §6.5.**  Under the hypotheses below there is a prefix
`pre` with `ShadowSamplerParams cs Es ℓ s b q' (shadowD ℓ) (sfl + cW) M Q Q' W Ws pre`.

The hypotheses correspond to the data of §6.5 as follows:

* `hcode` is the first clause of Definition 6.52 (`AnswerableBobUsing`), one membership per
  answerable packet;
* `hsf`, `hWsT`, `hWsinj` are the output of Lemma 3.8
  (`Hardness.FourToOne.Sunflower.exists_sunflower`); `hWsinj` is the paper's
  "`W₁, …, W_m` distinct";
* `hWP`, `hWcodim` place the sunflower's common span `W` inside `𝒱(ℰ')` (`packetSpace Es`) at
  codimension `cW`, and `hQWs` puts `Q` inside every petal;
* `hQ'rank`, `hQrank`, `hQ'Q`, `hb` are `IsGood3`'s `∃ Q' ≤ Q, relCodim Q Q' ≤ 1`, with the
  ranks written without truncated subtraction;
* `hEsne`, `hEscard`, `hpool`, `hcsinj` are the conditions on the blocks and the critical
  indices, and `hdvd`, `hmult`, `hmass`, `heps` (with `hq'`, `hup`) are the numeric conditions
  of §12.

Before this applies, the petals must be bucketed by codimension so that `exists_sunflower`
applies (`exists_sunflower_of_codim_le`). -/
theorem exists_shadowSamplerParams_of_sunflower
    (hM : 0 < M) (hb : b ≤ 1) (hq' : q' < shadowD ℓ) (hup : shadowD ℓ + b ≤ 2 * ℓ)
    (hQ'rank : Module.finrank (ZMod 2) Q' = q')
    (hQrank : Module.finrank (ZMod 2) Q = q' + b)
    (hQ'Q : Q' ≤ Q)
    (hEsne : ∀ j, (Es j).Nonempty) (hEscard : ∀ c₁ c₂, (Es c₁).card = (Es c₂).card)
    (hpool : critPool cs M ≠ Finset.univ)
    (hcsinj : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M, i ≠ j → cs i ≠ cs j)
    (hcode : ∀ i ∈ Finset.range M,
      CodeAt (critOne (cs i)) Es (shadowTotalMass ℓ s) (q' + b) Q)
    (hsf : FourToOne.Sunflower.IsSunflower W T sfl)
    (hWsT : ∀ i ∈ Finset.range M, Ws i ∈ T)
    (hWsinj : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M, i ≠ j → Ws i ≠ Ws j)
    (hWP : W ≤ packetSpace Es)
    (hWcodim : Module.finrank (ZMod 2) ↥W + cW
      = Module.finrank (ZMod 2) (packetSpace Es))
    (hQWs : ∀ i ∈ Finset.range M, Q ≤ Ws i)
    (hdvd : 2 ^ (shadowD ℓ + b) ∣ shadowTotalMass ℓ s)
    (hmult : 2 * (sfl + cW) + 1 ≤ satMult (shadowTotalMass ℓ s) (shadowD ℓ + b))
    (hmass : ∀ c₁, satMass (shadowTotalMass ℓ s) (shadowD ℓ + b) ≤ (Es c₁).card)
    (heps : ∀ i ∈ Finset.range M, ∀ e w' : ℕ, q' + b < e → e ≤ shadowD ℓ + b →
      w' ≤ 2 * (sfl + cW) + 1 →
      epsExt (critOne (cs i)) Es (shadowTotalMass ℓ s) (q' + b) e w' ≤ 1 / 10) :
    ∃ pre : ℕ → F2Vec (Fin t × ι × ι),
      ShadowSamplerParams cs Es ℓ s b q' (shadowD ℓ) (sfl + cW) M Q Q' W Ws pre := by
  have h0 : 0 ∈ Finset.range M := Finset.mem_range.2 hM
  have hQW : Q ≤ W := le_trans (hQWs 0 h0) (hsf.petal_le _ (hWsT 0 h0))
  obtain ⟨pre, hspan, hmem, hindep⟩ :=
    exists_shadowPrefix (Q' := Q') (W := W) hQ'rank (le_trans hQ'Q hQW)
  refine ⟨pre,
    { dim_eq := rfl
      b_le_one := hb
      upper_le := hup
      prefix_lt := hq'
      finrank_Q' := hQ'rank
      finrank_Q := hQrank
      Q'_le_Q := hQ'Q
      pre_span := hspan
      pre_mem_W := hmem
      pre_indep := hindep
      Es_nonempty := hEsne
      Es_card_eq := fun i _ j _ => hEscard (cs i) (cs j)
      pool_ne_univ := hpool
      cs_inj := hcsinj
      codeAt_crit := hcode
      mass_dvd := hdvd
      codim_le_mult := hmult
      mass_le_card := hmass
      eps_small := heps
      Ws_le_W := fun i hi => hsf.petal_le _ (hWsT i hi)
      Ws_le_packet := fun i hi => le_trans (hsf.petal_le _ (hWsT i hi)) hWP
      Q_le_Ws := hQWs
      Ws_codim := fun i hi => isSunflower_imp_Ws_codim hsf hWcodim (hWsT i hi)
      Ws_inter_codim := fun i hi j hj hij =>
        isSunflower_imp_Ws_inter_codim hsf (hWsT i hi) (hWsT j hj) (hWsinj i hi j hj hij)
      W_le_packet := hWP }⟩

/-- **The hypotheses of `exists_shadowSamplerParams_of_sunflower` are jointly satisfiable,
non-degenerately.**  There are data over `Fin 3 × Fin 60 × Fin 60` with two distinct petals and
`W` a proper subspace of the packet space, satisfying `ShadowSamplerParams` with `ℓ = 1`,
`s = 16`, `b = 0`, `q' = 1`, `w = 2` and `M = 2`.

`shadowSamplerParams_witness_nondegenerate` gives an instance of `ShadowSamplerParams` directly;
this theorem instead obtains one by applying `exists_shadowSamplerParams_of_sunflower`, so its
hypotheses are shown satisfiable.  The petal geometry is checked against Definition 3.7:
`exists_petal_sunflower` gives `codim W = 1`, `codim W_i = 2`, `codim(W_0 ∩ W_1) = 3` in the
ambient, hence relative codimensions `1` and `2` inside `W`, i.e. `IsSunflower W {W_0, W_1} 1`,
and `w = sfl + cW = 2`. -/
theorem exists_shadowSamplerParams_of_sunflower_applies :
    ∃ (cs : ℕ → Fin 3) (Q Q' W : Submodule (ZMod 2) (F2Vec (Fin 3 × Fin 60 × Fin 60)))
      (Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin 3 × Fin 60 × Fin 60)))
      (pre : ℕ → F2Vec (Fin 3 × Fin 60 × Fin 60)),
      Ws 0 ≠ Ws 1 ∧ W ≠ packetSpace (fun _ => (Finset.univ : Finset (Fin 60))) ∧
      ShadowSamplerParams cs (fun _ => (Finset.univ : Finset (Fin 60))) 1 16 0 1
        (shadowD 1) (1 + 1) 2 Q Q' W Ws pre := by
  classical
  set Es : Fin 3 → Finset (Fin 60) := fun _ => Finset.univ with hEs
  set cs : ℕ → Fin 3 := fun i => if i = 0 then 0 else 1 with hcs
  have hD1 : shadowD 1 = 2 := rfl
  have hpool : critPool cs 2 = ({0, 1} : Finset (Fin 3)) := by decide
  obtain ⟨Q, hQ, hQcrit⟩ := exists_codeAt_critOne_of_mem (J := ({0, 1} : Finset (Fin 3))) (Es := Es)
    (R := 64) (d := 1) ⟨0, by decide⟩ (by decide) (fun _ => by simp [hEs]) one_pos (by norm_num)
    (by rw [show satMult 64 1 = 32 from rfl]; norm_num)
    (fun c _ => by rw [show satMass 64 1 = 32 from rfl]; simp [hEs])
    (by
      rw [epsExt, deltaSat, show satMult 64 1 = 32 from rfl, show satMass 64 1 = 32 from rfl]
      simp only [hEs, Finset.card_univ, Fintype.card_fin, Nat.sub_zero]
      norm_num)
  have hQrank : Module.finrank (ZMod 2) Q = 1 :=
    CodeAt.finrank_eq ⟨0, by decide⟩ (by rw [show satMult 64 1 = 32 from rfl]; norm_num) one_pos hQ
  have hQne : Q ≠ ⊥ := by
    intro h
    rw [h] at hQrank
    simp at hQrank
  obtain ⟨x, hxQ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQne
  have hspanx : Submodule.span (ZMod 2) {x} = Q := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (by simpa using hxQ)) ?_
    rw [finrank_span_singleton hx0, hQrank]
  have hpacket : packetSpace Es = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    rw [packetSpace, mem_coordSubspace_iff]
    intro i hi
    exact absurd (mem_packetIndex.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩) hi
  have hrankP : Module.finrank (ZMod 2) (packetSpace Es)
      = Module.finrank (ZMod 2) (F2Vec (Fin 3 × Fin 60 × Fin 60)) := by
    rw [hpacket, finrank_top]
  obtain ⟨W, W₀, W₁, hxW₀, hxW₁, hW₀W, hW₁W, hWr, hW₀r, hW₁r, hIr⟩ :=
    exists_petal_sunflower (x := x) hx0 (by simp)
  set Ws : ℕ → Submodule (ZMod 2) (F2Vec (Fin 3 × Fin 60 × Fin 60)) :=
    fun i => if i = 0 then W₀ else W₁ with hWsdef
  have hWs0 : Ws 0 = W₀ := by rw [hWsdef]; simp
  have hWs1 : Ws 1 = W₁ := by rw [hWsdef]; simp
  have hW01 : W₀ ≠ W₁ := by
    intro hEq
    rw [hEq, inf_idem] at hIr
    omega
  have hQW₀ : Q ≤ W₀ := by rw [← hspanx]; exact Submodule.span_le.2 (by simpa using hxW₀)
  have hQW₁ : Q ≤ W₁ := by rw [← hspanx]; exact Submodule.span_le.2 (by simpa using hxW₁)
  -- Definition 3.7 for the two petals inside `W`, read off the ambient codimensions
  have hbr : ∀ U : Submodule (ZMod 2) (F2Vec (Fin 3 × Fin 60 × Fin 60)),
      Module.finrank Boolean.F2 ↥U = Module.finrank (ZMod 2) ↥U := fun _ => rfl
  have hmemT : ∀ U ∈ ({W₀, W₁} : Finset (Submodule (ZMod 2) (F2Vec (Fin 3 × Fin 60 × Fin 60)))),
      U = W₀ ∨ U = W₁ := by
    intro U hU
    rcases Finset.mem_insert.1 hU with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_singleton.1 h)
  have hsf : FourToOne.Sunflower.IsSunflower W
      ({W₀, W₁} : Finset (Submodule (ZMod 2) (F2Vec (Fin 3 × Fin 60 × Fin 60)))) 1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro Wi hWi
      rcases hmemT Wi hWi with rfl | rfl
      · exact hW₀W
      · exact hW₁W
    · intro Wi hWi
      rcases hmemT Wi hWi with rfl | rfl <;>
        · simp only [FourToOne.relCodim, hbr]
          omega
    · intro Wi hWi Wj hWj hne
      rcases hmemT Wi hWi with rfl | rfl <;> rcases hmemT Wj hWj with rfl | rfl
      · exact absurd rfl hne
      · simp only [FourToOne.relCodim, hbr]
        omega
      · rw [inf_comm]
        simp only [FourToOne.relCodim, hbr]
        omega
      · exact absurd rfl hne
  -- the remaining hypotheses of `exists_shadowSamplerParams_of_sunflower`
  have hcsinj : ∀ i ∈ Finset.range 2, ∀ j ∈ Finset.range 2, i ≠ j → cs i ≠ cs j := by
    intro i hi j hj hij
    simp only [Finset.mem_range] at hi hj
    interval_cases i <;> interval_cases j <;> simp_all [hcs]
  have hcode : ∀ i ∈ Finset.range 2,
      CodeAt (critOne (cs i)) Es (shadowTotalMass 1 16) (1 + 0) Q := by
    intro i hi
    rw [show shadowTotalMass 1 16 = 64 from rfl]
    refine hQcrit (cs i) ?_
    simp only [Finset.mem_range] at hi
    interval_cases i <;> simp [hcs]
  have hWsT : ∀ i ∈ Finset.range 2,
      Ws i ∈ ({W₀, W₁} : Finset (Submodule (ZMod 2) (F2Vec (Fin 3 × Fin 60 × Fin 60)))) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    interval_cases i
    · rw [hWs0]; exact Finset.mem_insert_self _ _
    · rw [hWs1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hWsinj : ∀ i ∈ Finset.range 2, ∀ j ∈ Finset.range 2, i ≠ j → Ws i ≠ Ws j := by
    intro i hi j hj hij
    simp only [Finset.mem_range] at hi hj
    interval_cases i <;> interval_cases j
    · exact absurd rfl hij
    · rw [hWs0, hWs1]; exact hW01
    · rw [hWs0, hWs1]; exact fun h => hW01 h.symm
    · exact absurd rfl hij
  have hWcodim : Module.finrank (ZMod 2) ↥W + 1
      = Module.finrank (ZMod 2) (packetSpace Es) := by rw [hrankP]; exact hWr
  have hQWs : ∀ i ∈ Finset.range 2, Q ≤ Ws i := by
    intro i hi
    simp only [Finset.mem_range] at hi
    interval_cases i
    · rw [hWs0]; exact hQW₀
    · rw [hWs1]; exact hQW₁
  have hdvd : 2 ^ (shadowD 1 + 0) ∣ shadowTotalMass 1 16 := by
    rw [hD1, show shadowTotalMass 1 16 = 64 from rfl]; norm_num
  have hmult : 2 * (1 + 1) + 1 ≤ satMult (shadowTotalMass 1 16) (shadowD 1 + 0) := by
    rw [hD1, show shadowTotalMass 1 16 = 64 from rfl, show satMult 64 (2 + 0) = 16 from rfl]
    norm_num
  have hmass : ∀ c₁, satMass (shadowTotalMass 1 16) (shadowD 1 + 0) ≤ (Es c₁).card := by
    intro c
    rw [hD1, show shadowTotalMass 1 16 = 64 from rfl, show satMass 64 (2 + 0) = 48 from rfl]
    simp [hEs]
  have heps : ∀ i ∈ Finset.range 2, ∀ e w' : ℕ, 1 + 0 < e → e ≤ shadowD 1 + 0 →
      w' ≤ 2 * (1 + 1) + 1 →
      epsExt (critOne (cs i)) Es (shadowTotalMass 1 16) (1 + 0) e w' ≤ 1 / 10 := by
    intro i _ e w' he1 he2 hw'
    rw [hD1] at he2
    rw [show shadowTotalMass 1 16 = 64 from rfl]
    have he : e = 2 := by omega
    subst he
    rw [epsExt, deltaSat, show satMult 64 2 = 16 from rfl, show satMass 64 2 = 48 from rfl]
    simp only [hEs, Finset.card_univ, Fintype.card_fin, Finset.sum_singleton,
      show (2 : ℕ) - (1 + 0) = 1 from rfl]
    exact shadowWitness_eps_le (by omega)
  obtain ⟨pre, hpar⟩ := exists_shadowSamplerParams_of_sunflower (Q' := Q) (cW := 1)
    (by norm_num) (Nat.zero_le 1) (by rw [hD1]; norm_num) (by rw [hD1])
    hQrank hQrank le_rfl (fun _ => by simp [hEs]) (fun _ _ => rfl) (by rw [hpool]; decide)
    hcsinj hcode hsf hWsT hWsinj (by rw [hpacket]; exact le_top) hWcodim hQWs
    hdvd hmult hmass heps
  refine ⟨cs, Q, Q, W, Ws, pre, ?_, ?_, hpar⟩
  · rw [hWs0, hWs1]; exact hW01
  · intro hEq
    rw [hEq, hrankP] at hWr
    omega

end ConsumerInterface

end

end Hardness.FourToOne.Inner
