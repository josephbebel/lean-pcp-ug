import PCP.GoldreichSudan.InnerVerifier.Linear
import Probability.Events.Bounds
import Probability.Events.Chernoff
import Probability.Average.Fubini

/-!
# Goldreich–Sudan §5.5 — logarithmic randomness and three-query codeword tests

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

This file formalizes the two propositions of §5.5 ("Additional remarks"):

* **Proposition 5.8**: every codeword tester can be replaced by one that uses randomness
  `O(log(1/ε)) + log₂ n + log₂ log₂|Σ|` while preserving all acceptance probabilities up to `±ε`.
  The proof is the probabilistic method: a random set of `O(ε^{-2} log₂|Σ^n|)` random-tapes
  preserves every acceptance probability up to `ε`, by a Chernoff bound plus a union bound over
  the `|Σ|^n` possible words.
* **Proposition 5.9**: every locally-testable linear code of distance `Ω(n)` has a linear
  `C' : Σ^k → Σ^{O(n log|Σ|)}` of distance at least `d` testable with **three** queries, obtained
  by augmenting each codeword with the running partial sums `∑_{j=1}^{ℓ+1} c_j x_{i_j}` of every
  test's linear combination.

## Structure of the proofs

For Proposition 5.8 (`prop58`), given the per-word deviation estimate, the union bound and the
"an event of probability `< 1` fails somewhere" step are `exists_of_eventProb_lt_one` and
`Probability.eventProb_exists_le_sum`, and the existence of a tape count `t` making the union
bound nontrivial is `exists_tapeCount` (this is the `t = O(ε^{-2} log₂|Σ^n|)` of the proof). The
per-word two-sided deviation estimate, `sampling_deviation_bound`, is
`Probability.Chernoff.eventProb_sampledAvg_abs_gt_le` (the additive two-sided Hoeffding bound
`Pr[|X̄ − μ| > ε] ≤ 2e^{-2ε²t}`) specialized to the `{0,1}`-valued rejection indicator of `T`
on `w`.

Proposition 5.9's construction is concrete and is formalized concretely: the augmented
encoding `augₗ` (an `F`-linear map by construction), its block length `n + |Rand|·(q−1)`
(`card_augIdx`), the distance preservation (`hammingDistance_augₗ_ge`), the three-query tester
`threeQueryTester`, its **perfect completeness** (`threeQueryTester_completeness`), and its
soundness. The soundness proof formalizes GS's footnote 17 by charging erroneous partial-sum
entries to failed path equations with the stated factor-`q` loss.

## Defects in the source (§5.5)

* **The consistency test in the proof of Proposition 5.9 conflates two index names.** It says
  "we decided to check the `j`th query (where `ℓ ∈ [q]`)": the bound variable is introduced as `ℓ`
  and then used as `j` throughout the rest of the paragraph. Worse, `ℓ` is *already* in use two
  sentences earlier as the block-entry index ("the `ℓ`th symbol in the block equals
  `∑_{j=1}^{ℓ+1} c_j x_{i_j}`"), where it ranges over `[q−1]`, not `[q]`. Read the sentence as "we
  decided to check the `j`th query (where `j ∈ [q]`)"; that is what is formalized here.
* **The block length arithmetic in the proof of Proposition 5.9 drops a `log`.** "we obtain a code
  `C'` of length `n + 2^ρ·(q−1) = n + O(n log(|Σ|)`" — besides the unclosed parenthesis, the
  equality needs `ρ = log₂ n + O(1) + log₂ log₂|Σ|` from the first sentence of the proof, i.e.
  `2^ρ = O(n · log₂|Σ|)`. With `q = O(1)` the total is `O(n log|Σ|)`, matching the statement of
  Proposition 5.9. The formal block length is `card_augIdx`, with `|Rand| = 2^ρ`.
* **The `j = 1` case of the consistency test reads three positions, not two.** "For `j = 1` we
  compare the first entry in the block ... to the weighted sum of the answers obtained to queries
  `i₁` and `i₂`" — that is two prefix queries plus one block query. So the `j = 1` and `j = 2`
  branches of the consistency test are *the same test*, and `j ∈ [q]` really indexes `q` branches
  of which two coincide. Formalized as printed (`threeQueryIdx`, `threeRow`): the `j ≤ 1` branch is
  shared.
* **The proof of Proposition 5.9 says `(c₁,…,c_q) ∈ Σ^q`**, treating the alphabet `Σ` as a field.
  Proposition 5.9's hypothesis is only that `C` is *linear*, which already presupposes a field
  structure on `Σ`; here `Σ = F` is a field and words are `Fin n → F`.
* **The proof of Proposition 5.8 writes `O(ε^{-2} log₂|Σ^n|)` tapes and then a randomness
  complexity `O(log(1/ε)) + log₂ n + log₂ log₂|Σ|`.** These agree: `log₂|Σ^n| = n log₂|Σ|`, so
  `log₂(O(ε^{-2} n log₂|Σ|)) = O(log(1/ε)) + log₂ n + log₂ log₂|Σ|` — but only because the
  `log₂ n` inside `log₂|Σ^n|` is *outside* the outer logarithm. The statement is correct as
  written; the two-step reading is easy to get backwards.

## Main definitions

* `subTester` — the tester restricted to a finite set of random-tapes (GS, proof of Proposition
  5.8).
* `SingleCombTester` — a codeword tester checking a single linear combination of its `q` answers,
  which the proof of Proposition 5.9 obtains "by a slight modification of `T`" (footnote 16).
* `partialSumN`, `SingleCombTester.partialSum` — the running partial sums
  `∑_{j=1}^{ℓ+1} c_j x_{i_j}` of the proof of Proposition 5.9 in GS.
* `AugIdx`, `augₗ`, `augEncodeₗ` — the augmented index set and the linear code `C'`
  (GS, proof of Proposition 5.9).
* `threeQueryIdx`, `threeRow`, `threeQueryTester` — the three-query tester of
  the proof of Proposition 5.9 in GS, with the consistency test and the emulation test each chosen
  with probability `½`.

## Main results

* `exists_of_eventProb_lt_one`, `exists_tapeCount`, `sampling_deviation_bound`, `prop58` —
  **Proposition 5.8**.
* `card_augIdx`, `hammingDistance_augₗ_ge`, `threeQueryTester_completeness` — the block length
  `n + 2^ρ(q−1)`, the distance preservation, and perfect completeness of **Proposition 5.9**.
* `threeQueryTester_soundness` — the soundness reduction, with an explicit positive constant.
* `prop59` — **Proposition 5.9**, assembled.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

/-! ## Probabilistic-method plumbing -/

/-- An event of probability `< 1` fails somewhere. This is the "there exists a set of tapes" step
of the proof of Proposition 5.8 in GS. -/
theorem exists_of_eventProb_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop)
    (h : Probability.eventProb E < 1) : ∃ ω, ¬ E ω := by
  classical
  by_contra hcon
  push Not at hcon
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
    have : 0 < Fintype.card Ω := Fintype.card_pos
    positivity
  have hpt : ∀ ω : Ω, (if E ω then (1 : ℝ) else 0) = 1 := fun ω => by simp [hcon ω]
  have hone : Probability.eventProb E = 1 := by
    simp only [Probability.eventProb, Probability.avg, hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    exact div_self hcard
  linarith [hone, h]

/-- **The tape count `t = O(ε^{-2} log₂|Σ^n|)` of the proof of Proposition 5.8 in GS**, in the form
used here: for every finite bound `M` on the number of words and every `ε > 0` there are `t`
tapes making the union bound `M · 2e^{-2ε²t}` smaller than `1`.

Solving `M · 2e^{-2ε²t} < 1` for `t` gives `t > log(2M)/(2ε²)`; with `M = |Σ|^n` this is
`t = O(ε^{-2} log|Σ^n|)`, exactly GS's count. -/
theorem exists_tapeCount {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ t : ℕ, 0 < t ∧ M * (2 * Real.exp (-(2 * ε ^ 2 * (t : ℝ)))) < 1 := by
  obtain ⟨t₀, ht₀⟩ := exists_nat_gt (Real.log (2 * M) / (2 * ε ^ 2))
  refine ⟨t₀ + 1, Nat.succ_pos _, ?_⟩
  have hεsq : (0 : ℝ) < 2 * ε ^ 2 := by positivity
  have hstep : Real.log (2 * M) < 2 * ε ^ 2 * ((t₀ : ℝ) + 1) := by
    rw [div_lt_iff₀ hεsq] at ht₀
    nlinarith [ht₀, hεsq]
  have hMpos : (0 : ℝ) < 2 * M := by linarith
  have hexp : Real.exp (-(2 * ε ^ 2 * ((t₀ : ℝ) + 1))) < Real.exp (-Real.log (2 * M)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hval : Real.exp (-Real.log (2 * M)) = (2 * M)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hMpos]
  rw [hval] at hexp
  have hcast : ((t₀ + 1 : ℕ) : ℝ) = (t₀ : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  calc M * (2 * Real.exp (-(2 * ε ^ 2 * ((t₀ : ℝ) + 1))))
      = (2 * M) * Real.exp (-(2 * ε ^ 2 * ((t₀ : ℝ) + 1))) := by ring
    _ < (2 * M) * (2 * M)⁻¹ := by
        exact mul_lt_mul_of_pos_left hexp hMpos
    _ = 1 := mul_inv_cancel₀ (ne_of_gt hMpos)

/-! ## Proposition 5.8: reducing the randomness of a codeword tester -/

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **The tester restricted to a list of `t` random-tapes** (GS, proof of Proposition 5.8): "if the
tester restricts its choices to this set". -/
def subTester {n ℓ q : ℕ} {Rand : Type} [Fintype Rand]
    (T : LinearCodewordTester F n ℓ q Rand) {t : ℕ} (S : Fin t → Rand) :
    LinearCodewordTester F n ℓ q (Fin t) where
  query := fun i => T.query (S i)
  cond := fun i => T.cond (S i)

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem subTester_accepts {n ℓ q : ℕ} {Rand : Type} [Fintype Rand]
    (T : LinearCodewordTester F n ℓ q Rand) {t : ℕ} (S : Fin t → Rand)
    (w : Fin n → Sym F ℓ) (i : Fin t) :
    (subTester T S).accepts w i ↔ T.accepts w (S i) := Iff.rfl

/-- **The Chernoff estimate of the proof of Proposition 5.8 in GS**: "with probability
`1 − exp(−ε²t)`, a random set of `t` random-tapes approximates the acceptance probability for a
fixed sequence up to `ε`".

This is the standard two-sided Hoeffding bound for the empirical mean of the `{0,1}`-valued
rejection indicator under `t` independent uniform samples, i.e.
`Probability.Chernoff.eventProb_sampledAvg_abs_gt_le` specialized to
`f R = 1` iff `T` rejects `w` on coins `R`. For `t = 0` the right-hand side is `2`, so the
trivial bound `eventProb ≤ 1` suffices. -/
theorem sampling_deviation_bound {n ℓ q : ℕ} {Rand : Type} [Fintype Rand] [Nonempty Rand]
    (T : LinearCodewordTester F n ℓ q Rand) (w : Fin n → Sym F ℓ) {ε : ℝ} (hε : 0 < ε) (t : ℕ) :
    Probability.eventProb (fun S : Fin t → Rand => ε < |(subTester T S).rejProb w - T.rejProb w|)
      ≤ 2 * Real.exp (-(2 * ε ^ 2 * (t : ℝ))) := by
  classical
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    have h1 := Probability.eventProb_le_one
      (fun S : Fin 0 → Rand => ε < |(subTester T S).rejProb w - T.rejProb w|)
    have h2 : (2 : ℝ) * Real.exp (-(2 * ε ^ 2 * ((0 : ℕ) : ℝ))) = 2 := by norm_num
    rw [h2]
    linarith
  · set f : Rand → ℝ := fun R => if ¬ T.accepts w R then (1 : ℝ) else 0 with hfdef
    have hmem : ∀ R, f R ∈ Set.Icc (0 : ℝ) 1 := by
      intro R
      by_cases h : T.accepts w R <;> simp [hfdef, h]
    have hmean : T.rejProb w = Probability.avg f := by
      unfold LinearCodewordTester.rejProb Probability.eventProb
      refine congrArg Probability.avg (funext fun R => ?_)
      simp [hfdef]
    have hsamp : ∀ S : Fin t → Rand,
        (subTester T S).rejProb w = Probability.avg (fun i : Fin t => f (S i)) := by
      intro S
      unfold LinearCodewordTester.rejProb Probability.eventProb
      refine congrArg Probability.avg (funext fun i => ?_)
      simp [hfdef, subTester_accepts]
    have hbound := Probability.Chernoff.eventProb_sampledAvg_abs_gt_le (Q := Rand) (N := t) ht f hmem hε
    calc Probability.eventProb (fun S : Fin t → Rand => ε < |(subTester T S).rejProb w - T.rejProb w|)
        = Probability.eventProb (fun S : Fin t → Rand =>
            ε < |Probability.avg (fun i : Fin t => f (S i)) - Probability.avg f|) := by
          simp only [hsamp, hmean]
      _ ≤ 2 * Real.exp (-(2 * ε ^ 2 * (t : ℝ))) := hbound

/-- **Proposition 5.8**: a codeword tester can be restricted to `t`
random-tapes while preserving every rejection probability — equivalently, every acceptance
probability — up to an additive `ε`, as soon as `t` is large enough that the union bound
`|Σ^n| · 2e^{-2ε²t}` is below `1`.

`exists_tapeCount` supplies such a `t` of size `O(ε^{-2} log₂|Σ^n|)`, whose binary logarithm is
the `O(log(1/ε)) + log₂ n + log₂ log₂|Σ|` of the statement. -/
theorem prop58 {n ℓ q : ℕ} {Rand : Type} [Fintype Rand] [Nonempty Rand]
    (T : LinearCodewordTester F n ℓ q Rand) {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (hsize : (Fintype.card (Fin n → Sym F ℓ) : ℝ) * (2 * Real.exp (-(2 * ε ^ 2 * (t : ℝ)))) < 1) :
    ∃ S : Fin t → Rand, ∀ w : Fin n → Sym F ℓ,
      |(subTester T S).rejProb w - T.rejProb w| ≤ ε := by
  classical
  have hne : Nonempty (Fin t → Rand) := ⟨fun _ => Classical.arbitrary Rand⟩
  set Bad : (Fin n → Sym F ℓ) → (Fin t → Rand) → Prop :=
    fun w S => ε < |(subTester T S).rejProb w - T.rejProb w| with hBad
  have hunion :
      Probability.eventProb (fun S : Fin t → Rand => ∃ w : Fin n → Sym F ℓ, Bad w S)
        ≤ ∑ w : Fin n → Sym F ℓ, Probability.eventProb (Bad w) :=
    Probability.eventProb_exists_le_sum Bad
  have hterm : ∀ w : Fin n → Sym F ℓ,
      Probability.eventProb (Bad w) ≤ 2 * Real.exp (-(2 * ε ^ 2 * (t : ℝ))) :=
    fun w => sampling_deviation_bound T w hε t
  have hsum :
      (∑ w : Fin n → Sym F ℓ, Probability.eventProb (Bad w))
        ≤ (Fintype.card (Fin n → Sym F ℓ) : ℝ) * (2 * Real.exp (-(2 * ε ^ 2 * (t : ℝ)))) := by
    calc (∑ w : Fin n → Sym F ℓ, Probability.eventProb (Bad w))
        ≤ ∑ _w : Fin n → Sym F ℓ, 2 * Real.exp (-(2 * ε ^ 2 * (t : ℝ))) :=
          Finset.sum_le_sum fun w _ => hterm w
      _ = (Fintype.card (Fin n → Sym F ℓ) : ℝ) * (2 * Real.exp (-(2 * ε ^ 2 * (t : ℝ)))) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨S, hS⟩ := exists_of_eventProb_lt_one
    (fun S : Fin t → Rand => ∃ w : Fin n → Sym F ℓ, Bad w S)
    (lt_of_le_of_lt (le_trans hunion hsum) hsize)
  refine ⟨S, fun w => ?_⟩
  by_contra hw
  exact hS ⟨w, not_le.mp hw⟩

/-! ## Proposition 5.9: three-query testers

### Single-linear-combination testers (GS, proof of Proposition 5.9, and footnote 16) -/

/-- **A codeword tester that checks a single linear combination of its `q` answers**
(GS, proof of Proposition 5.9): "By a slight modification of `T` (which only increases `ρ` by an
additive constant), we may assume that `T` checks a single linear combination (determined by its
random-tape) of the oracle answers."

Footnote 16 records the cost of that modification: "In addition, the detection
probability is reduced by a constant factor." -/
structure SingleCombTester (F : Type*) [Field F] (n q : ℕ) (Rand : Type*) [Fintype Rand] where
  /-- The `q` query positions `i₁, …, i_q` on random-tape `r`. -/
  query : Rand → Fin q → Fin n
  /-- The linear combination `(c₁, …, c_q)` checked on random-tape `r`. -/
  coeff : Rand → Fin q → F

namespace SingleCombTester

variable {n q : ℕ} {Rand : Type*} [Fintype Rand]

/-- The value `∑_j c_j x_{i_j}` of the checked linear combination (GS, proof of Proposition 5.9). -/
def value (T : SingleCombTester F n q Rand) (w : Fin n → F) (r : Rand) : F :=
  ∑ j : Fin q, T.coeff r j * w (T.query r j)

/-- `T` accepts `w` on tape `r` iff the checked combination vanishes. The conditions are
homogeneous, as GS §5.1 stipulates throughout. -/
def accepts (T : SingleCombTester F n q Rand) (w : Fin n → F) (r : Rand) : Prop :=
  T.value w r = 0

/-- The rejection probability of `w`. -/
def rejProb (T : SingleCombTester F n q Rand) (w : Fin n → F) : ℝ :=
  Probability.eventProb fun r => ¬ T.accepts w r

/-- **The running partial sum `∑_{j=1}^{k+1} c_j x_{i_j}`** of the proof of Proposition 5.9 in GS,
indexed by a natural number cut-off (`k` here is `0`-indexed, so `partialSumN … k` sums the terms
`j ≤ k`). -/
def partialSumN (T : SingleCombTester F n q Rand) (w : Fin n → F) (r : Rand) (k : ℕ) : F :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin q => (j : ℕ) ≤ k), T.coeff r j * w (T.query r j)

end SingleCombTester

variable {n q : ℕ} {Rand : Type*} [Fintype Rand]

omit [Fintype F] [DecidableEq F] in
/-- One step of the partial sums (GS, proof of Proposition 5.9): passing from cut-off `k` to `k+1`
adds exactly the `(k+1)`-st term. This is what makes the consistency test a *local*
check.
-/
theorem partialSumN_succ (T : SingleCombTester F n q Rand) (w : Fin n → F) (r : Rand)
    {k : ℕ} (hk : k + 1 < q) :
    T.partialSumN w r (k + 1)
      = T.partialSumN w r k
        + T.coeff r ⟨k + 1, hk⟩ * w (T.query r ⟨k + 1, hk⟩) := by
  classical
  set f : Fin q → F := fun j => T.coeff r j * w (T.query r j) with hf
  have hpt : ∀ j : Fin q,
      (if (j : ℕ) ≤ k + 1 then f j else 0)
        = (if (j : ℕ) ≤ k then f j else 0) + (if j = (⟨k + 1, hk⟩ : Fin q) then f j else 0) := by
    intro j
    by_cases h1 : (j : ℕ) ≤ k
    · have hne : j ≠ (⟨k + 1, hk⟩ : Fin q) := by
        intro he; rw [he] at h1; simp at h1
      simp [h1, hne, Nat.le_succ_of_le h1]
    · by_cases h2 : (j : ℕ) ≤ k + 1
      · have hj : j = (⟨k + 1, hk⟩ : Fin q) := Fin.ext (show (j : ℕ) = k + 1 by omega)
        simp [hj]
      · have hne : j ≠ (⟨k + 1, hk⟩ : Fin q) := by
          intro he; rw [he] at h2; simp at h2
        simp [h1, h2, hne]
  simp only [SingleCombTester.partialSumN, Finset.sum_filter, ← hf, hpt,
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨k + 1, hk⟩ : Fin q) f]
  simp [hf]

omit [Fintype F] [DecidableEq F] in
/-- The last partial sum is the whole checked combination (GS, proof of Proposition 5.9: "obtaining
the desired linear combination of the answer bits from the last entry of the block"). -/
theorem partialSumN_last (T : SingleCombTester F n q Rand) (w : Fin n → F) (r : Rand)
    {k : ℕ} (hk : q ≤ k + 1) :
    T.partialSumN w r k = T.value w r := by
  classical
  rw [SingleCombTester.partialSumN, SingleCombTester.value]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  refine Finset.filter_true_of_mem ?_
  intro j _
  have := j.isLt
  omega

omit [Fintype F] [DecidableEq F] in
/-- `partialSumN` is additive in the word: this is why `C'` is linear (GS, proof of Proposition
5.9). -/
theorem partialSumN_add (T : SingleCombTester F n q Rand) (w w' : Fin n → F) (r : Rand) (k : ℕ) :
    T.partialSumN (w + w') r k = T.partialSumN w r k + T.partialSumN w' r k := by
  simp [SingleCombTester.partialSumN, mul_add, Finset.sum_add_distrib]

omit [Fintype F] [DecidableEq F] in
/-- `partialSumN` is homogeneous in the word (GS, proof of Proposition 5.9). -/
theorem partialSumN_smul (T : SingleCombTester F n q Rand) (a : F) (w : Fin n → F) (r : Rand)
    (k : ℕ) : T.partialSumN (a • w) r k = a * T.partialSumN w r k := by
  simp [SingleCombTester.partialSumN, Finset.mul_sum, mul_left_comm]

/-! ### The augmented code `C'` (GS, proof of Proposition 5.9) -/

/-- **The index set of `C'`** (GS, proof of Proposition 5.9): the `n` positions of `C(x)`, augmented
for each random-tape `r` by a block of `q−1` entries holding the running partial sums. -/
abbrev AugIdx (n : ℕ) (Rand : Type*) (q : ℕ) := Fin n ⊕ (Rand × Fin (q - 1))

/-- **The block length of `C'`** (GS, proof of Proposition 5.9): `n + 2^ρ · (q−1)`, where
`2^ρ = |Rand|` is the number of random-tapes of the (randomness-reduced) tester `T`.

With `ρ = log₂ n + O(1) + log₂ log₂|Σ|` from Proposition 5.8 this is `n + O(n log₂|Σ|)`, i.e. the
`O(n log|Σ|)` of Proposition 5.9's statement. -/
theorem card_augIdx (n q : ℕ) (Rand : Type*) [Fintype Rand] :
    Fintype.card (AugIdx n Rand q) = n + Fintype.card Rand * (q - 1) := by
  simp [AugIdx]

/-- **The augmentation map** (GS, proof of Proposition 5.9):
`x ↦ (x, (partial sums of every test))`, an `F`-linear map by construction — this is Proposition
5.9's "there exists a **linear** code `C'`". -/
def augₗ (T : SingleCombTester F n q Rand) : (Fin n → F) →ₗ[F] (AugIdx n Rand q → F) where
  toFun w := Sum.elim w (fun z : Rand × Fin (q - 1) => T.partialSumN w z.1 ((z.2 : ℕ) + 1))
  map_add' w w' := by
    funext i
    cases i with
    | inl i => simp
    | inr z => simpa using partialSumN_add T w w' z.1 ((z.2 : ℕ) + 1)
  map_smul' a w := by
    funext i
    cases i with
    | inl i => simp
    | inr z => simpa [smul_eq_mul] using partialSumN_smul T a w z.1 ((z.2 : ℕ) + 1)

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem augₗ_inl (T : SingleCombTester F n q Rand) (w : Fin n → F) (i : Fin n) :
    augₗ T w (Sum.inl i) = w i := rfl

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem augₗ_inr (T : SingleCombTester F n q Rand) (w : Fin n → F) (z : Rand × Fin (q - 1)) :
    augₗ T w (Sum.inr z) = T.partialSumN w z.1 ((z.2 : ℕ) + 1) := rfl

/-- Hamming distance is invariant under reindexing the positions by an equivalence; used to move
`C'` between its natural index set `AugIdx` and the `Fin`-indexed positions of
`LinearCodewordTester`. -/
theorem hammingDistance_comp_equiv {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq γ] (e : α ≃ β) (f g : α → γ) :
    PCP.RobustLTC.hammingDistance (fun b => f (e.symm b)) (fun b => g (e.symm b))
      = PCP.RobustLTC.hammingDistance f g := by
  classical
  rw [PCP.RobustLTC.hammingDistance, PCP.RobustLTC.hammingDistance]
  refine Finset.card_equiv e.symm ?_
  intro b
  simp

omit [Fintype F] in
/-- **`C'` has distance at least that of `C`** (GS Proposition 5.9, "of distance at least `d`"):
the `n`-symbol prefix of `C'` is `C` itself, so disagreements of `C` survive in `C'`. -/
theorem hammingDistance_augₗ_ge (T : SingleCombTester F n q Rand) (u v : Fin n → F) :
    PCP.RobustLTC.hammingDistance u v
      ≤ PCP.RobustLTC.hammingDistance (augₗ T u) (augₗ T v) := by
  classical
  rw [PCP.RobustLTC.hammingDistance, PCP.RobustLTC.hammingDistance]
  refine Finset.card_le_card_of_injOn Sum.inl ?_ (fun _ _ _ _ h => Sum.inl_injective h)
  intro i hi
  simpa using hi

/-! ### The three-query tester (GS, proof of Proposition 5.9) -/

/-- A block index, clamped so that it is always a legal `Fin (q−1)` (GS, proof of Proposition 5.9).
All uses below fall in range, so the clamp never fires. -/
def blockIdx (q : ℕ) (hq : 2 ≤ q) (k : ℕ) : Fin (q - 1) :=
  ⟨min k (q - 2), by omega⟩

/-- **The coins of the three-query tester** (GS, proof of Proposition 5.9): a bit choosing between
the consistency test and the emulation of `T` — "performs at random (with equal probability) one of
the following two tests" — a random-tape `r` for `T`, and (for the consistency test) a query index
`j ∈ [q]`. -/
abbrev ThreeRand (Rand : Type*) (q : ℕ) := Bool × Rand × Fin q

/-- **The three query positions** (GS, proof of Proposition 5.9).

* `(false, r, j)` with `j ≤ 1` — the paper's `j = 1` case: read `x_{i₁}`, `x_{i₂}` and the first
  block entry.
* `(false, r, j)` with `j ≥ 2` — the paper's `j > 1` case: read `x_{i_j}` and the `j`-th and
  `(j−1)`-st block entries.
* `(true, r, _)` — the emulation test: read the last block entry (three times; the extra two
  queries are ignored by the condition, which is Definition 5.1's padding convention). -/
def threeQueryIdx (T : SingleCombTester F n q Rand) (hq : 2 ≤ q) :
    ThreeRand Rand q → Fin 3 → AugIdx n Rand q :=
  fun R i =>
    if R.1 then Sum.inr (R.2.1, blockIdx q hq (q - 2))
    else
      let r := R.2.1
      let j := R.2.2
      if (j : ℕ) ≤ 1 then
        match i with
        | 0 => Sum.inl (T.query r ⟨0, by omega⟩)
        | 1 => Sum.inl (T.query r ⟨1, by omega⟩)
        | 2 => Sum.inr (r, blockIdx q hq 0)
      else
        match i with
        | 0 => Sum.inl (T.query r j)
        | 1 => Sum.inr (r, blockIdx q hq ((j : ℕ) - 1))
        | 2 => Sum.inr (r, blockIdx q hq ((j : ℕ) - 2))

/-- **The linear combination checked on the three answers** (GS, proof of Proposition 5.9).

* `j ≤ 1`: `c₁·a₀ + c₂·a₁ − a₂ = 0`, i.e. the first block entry equals `c₁x_{i₁} + c₂x_{i₂}`.
* `j ≥ 2`: `c_j·a₀ − a₁ + a₂ = 0`, i.e. `c_j x_{i_j}` equals the difference of the `j`-th and
  `(j−1)`-st block entries.
* emulation: `a₀ = 0`, i.e. the last block entry — which holds `∑_j c_j x_{i_j}` — vanishes. -/
def threeRow (T : SingleCombTester F n q Rand) (hq : 2 ≤ q) :
    ThreeRand Rand q → Fin 3 → F :=
  fun R i =>
    if R.1 then (if i = 0 then 1 else 0)
    else
      let r := R.2.1
      let j := R.2.2
      if (j : ℕ) ≤ 1 then
        match i with
        | 0 => T.coeff r ⟨0, by omega⟩
        | 1 => T.coeff r ⟨1, by omega⟩
        | 2 => -1
      else
        match i with
        | 0 => T.coeff r j
        | 1 => -1
        | 2 => 1

/-- The three-query acceptance predicate, at the level of the augmented index set
(GS, proof of Proposition 5.9). -/
def threeAccepts (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (W : AugIdx n Rand q → F) (R : ThreeRand Rand q) : Prop :=
  ∑ i : Fin 3, threeRow T hq R i * W (threeQueryIdx T hq R i) = 0

/-! ### Perfect completeness of the three-query tester -/

omit [Fintype F] [DecidableEq F] in
/-- The `j ≥ 2` branch of the consistency test passes on an augmented codeword: the
difference of two consecutive partial sums is one term (GS, proof of Proposition 5.9). -/
theorem threeAccepts_consistency_ge_two (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (w : Fin n → F) (r : Rand) (j : Fin q) (hj : ¬ ((j : ℕ) ≤ 1)) :
    threeAccepts T hq (augₗ T w) (false, r, j) := by
  have hjlt : (j : ℕ) < q := j.isLt
  have hstep : ((j : ℕ) - 1) + 1 < q := by omega
  have hkey :
      T.partialSumN w r (((j : ℕ) - 1) + 1)
        = T.partialSumN w r ((j : ℕ) - 1)
          + T.coeff r ⟨((j : ℕ) - 1) + 1, hstep⟩ * w (T.query r ⟨((j : ℕ) - 1) + 1, hstep⟩) :=
    partialSumN_succ T w r hstep
  have hjeq : (⟨((j : ℕ) - 1) + 1, hstep⟩ : Fin q) = j := Fin.ext (by simp; omega)
  rw [hjeq] at hkey
  have hb1 : ((blockIdx q hq ((j : ℕ) - 1) : Fin (q - 1)) : ℕ) + 1 = ((j : ℕ) - 1) + 1 := by
    simp only [blockIdx]
    omega
  have hb2 : ((blockIdx q hq ((j : ℕ) - 2) : Fin (q - 1)) : ℕ) + 1 = (j : ℕ) - 1 := by
    simp only [blockIdx]
    omega
  simp only [threeAccepts, threeQueryIdx, threeRow, hj, Fin.sum_univ_three,
    augₗ_inl, augₗ_inr, Bool.false_eq_true, ite_false]
  rw [hb1, hb2, hkey]
  ring

omit [Fintype F] [DecidableEq F] in
/-- The `j ≤ 1` branch of the consistency test passes on an augmented codeword: the first
block entry is `c₁x_{i₁} + c₂x_{i₂}` (GS, proof of Proposition 5.9, the `j = 1` case). -/
theorem threeAccepts_consistency_le_one (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (w : Fin n → F) (r : Rand) (j : Fin q) (hj : (j : ℕ) ≤ 1) :
    threeAccepts T hq (augₗ T w) (false, r, j) := by
  classical
  have h1 : (0 : ℕ) + 1 < q := by omega
  have hzero : T.partialSumN w r 0
      = T.coeff r ⟨0, by omega⟩ * w (T.query r ⟨0, by omega⟩) := by
    rw [SingleCombTester.partialSumN]
    rw [show (Finset.univ.filter fun j : Fin q => (j : ℕ) ≤ 0) = {(⟨0, by omega⟩ : Fin q)} by
      ext j
      simp [Fin.ext_iff]]
    simp
  have hone := partialSumN_succ T w r h1
  rw [hzero] at hone
  have hb : ((blockIdx q hq 0 : Fin (q - 1)) : ℕ) + 1 = 0 + 1 := by
    simp only [blockIdx]
    omega
  simp only [threeAccepts, threeQueryIdx, threeRow, hj, Fin.sum_univ_three,
    augₗ_inl, augₗ_inr, Bool.false_eq_true, ite_true, ite_false]
  rw [hb, hone]
  ring

omit [Fintype F] [DecidableEq F] in
/-- The emulation test passes on the augmentation of a word `T` accepts (GS, proof of Proposition
5.9). -/
theorem threeAccepts_emulation (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (w : Fin n → F) (r : Rand) (j : Fin q) (hw : T.accepts w r) :
    threeAccepts T hq (augₗ T w) (true, r, j) := by
  have hb : ((blockIdx q hq (q - 2) : Fin (q - 1)) : ℕ) + 1 = (q - 2) + 1 := by
    simp only [blockIdx]
    omega
  have hlast : T.partialSumN w r ((q - 2) + 1) = T.value w r :=
    partialSumN_last T w r (by omega)
  simp only [threeAccepts, threeQueryIdx, threeRow, Fin.sum_univ_three, augₗ_inr, ite_true]
  rw [hb, hlast]
  simpa [SingleCombTester.accepts] using hw

omit [Fintype F] [DecidableEq F] in
/-- **Perfect completeness of the three-query tester** (GS, proof of Proposition 5.9): the
augmentation of any word accepted by `T` on every random-tape is accepted by the three-query tester
on every one of its coins. -/
theorem threeQueryTester_completeness (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (w : Fin n → F) (hw : ∀ r, T.accepts w r) (R : ThreeRand Rand q) :
    threeAccepts T hq (augₗ T w) R := by
  obtain ⟨b, r, j⟩ := R
  cases b with
  | true => exact threeAccepts_emulation T hq w r j (hw r)
  | false =>
      by_cases hj : (j : ℕ) ≤ 1
      · exact threeAccepts_consistency_le_one T hq w r j hj
      · exact threeAccepts_consistency_ge_two T hq w r j hj

/-! ### The three-query tester as a `LinearCodewordTester` -/

/-- A single homogeneous linear condition on `q` answers of length `ℓ' = 1`, i.e. the acceptance
condition of a `q`-query linear tester over the alphabet `Σ = F`. -/
def rowCondOne (F : Type*) [Field F] (q : ℕ) (a : Fin q → F) : LinearConditions F (q * 1) :=
  ⟨fun _ i => a (finProdFinEquiv.symm i).1⟩

theorem rowCondOne_sat_iff {F : Type*} [Field F] {q : ℕ} (a : Fin q → F) (x : Fin (q * 1) → F) :
    (rowCondOne F q a).Sat x ↔ ∑ t : Fin q, a t * x (finProdFinEquiv (t, 0)) = 0 := by
  have hreindex : ∀ r : Fin (q * 1),
      (rowCondOne F q a).matrix.mulVec x r = ∑ t : Fin q, a t * x (finProdFinEquiv (t, 0)) := by
    intro r
    rw [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (finProdFinEquiv (m := q) (n := 1))
      (fun i => (rowCondOne F q a).matrix r i * x i)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro t _
    simp only [rowCondOne, Equiv.symm_apply_apply, Fin.sum_univ_one]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (q * 1) with hm | hm
    · have hq0 : q = 0 := by omega
      subst hq0; simp
    · have := congrFun h ⟨0, hm⟩
      rw [hreindex] at this
      exact this
  · intro h
    funext r
    rw [hreindex]
    exact h

/-- The identification of the augmented index set with `Fin (n + |Rand|(q−1))`, so that `C'` and
its tester can be stated with the `Fin`-indexed `LinearCodewordTester`. -/
def augIdxEquiv (n q : ℕ) (Rand : Type*) [Fintype Rand] :
    AugIdx n Rand q ≃ Fin (n + Fintype.card Rand * (q - 1)) :=
  Fintype.equivFinOfCardEq (card_augIdx n q Rand)

/-- **The code `C'` of Proposition 5.9** (GS, proof of Proposition 5.9), as an `F`-linear map into
`Fin (n + |Rand|(q−1)) → Σ` with `Σ = F^1`. -/
def augEncodeₗ (T : SingleCombTester F n q Rand) :
    (Fin n → F) →ₗ[F] (Fin (n + Fintype.card Rand * (q - 1)) → Sym F 1) where
  toFun w := fun i _ => augₗ T w ((augIdxEquiv n q Rand).symm i)
  map_add' w w' := by funext i u; simp
  map_smul' a w := by funext i u; simp

/-- **The three-query tester for `C'`** (GS, proof of Proposition 5.9), as a
`LinearCodewordTester` on `C'`'s positions. Its randomness is one bit more than `T`'s, plus
`log₂ q = O(1)` bits to pick the query index — the paper's "increases `ρ` by an additive constant".
-/
def threeQueryTester (T : SingleCombTester F n q Rand) (hq : 2 ≤ q) :
    LinearCodewordTester F (n + Fintype.card Rand * (q - 1)) 1 3 (ThreeRand Rand q) where
  query := fun R i => augIdxEquiv n q Rand (threeQueryIdx T hq R i)
  cond := fun R => rowCondOne F 3 (threeRow T hq R)

omit [Fintype F] [DecidableEq F] in
/-- The three-query tester accepts the encoding `augEncodeₗ T w` exactly when `threeAccepts`
holds for `augₗ T w`. -/
theorem threeQueryTester_accepts_iff (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (w : Fin n → F) (R : ThreeRand Rand q) :
    (threeQueryTester T hq).accepts (augEncodeₗ T w) R ↔ threeAccepts T hq (augₗ T w) R := by
  rw [LinearCodewordTester.accepts, threeQueryTester, rowCondOne_sat_iff]
  simp only [threeAccepts, LinearCodewordTester.view, augEncodeₗ, LinearMap.coe_mk,
    AddHom.coe_mk, Equiv.symm_apply_apply]

/-- A word on `Fin (n + |Rand|(q−1))` with length-one symbols, read back as a word on the
prefix/block index set `AugIdx` of the proof of Proposition 5.9. -/
def unpackAug (W : Fin (n + Fintype.card Rand * (q - 1)) → Sym F 1) :
    AugIdx n Rand q → F :=
  fun i => W (augIdxEquiv n q Rand i) 0

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem unpackAug_augEncode (T : SingleCombTester F n q Rand) (w : Fin n → F) :
    unpackAug (augEncodeₗ T w) = augₗ T w := by
  funext i
  simp [unpackAug, augEncodeₗ]

omit [Fintype F] [DecidableEq F] in
/-- On any word `W`, the three-query tester evaluates `threeAccepts` on `unpackAug W`. -/
theorem threeQueryTester_accepts_iff_unpackAug (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (W : Fin (n + Fintype.card Rand * (q - 1)) → Sym F 1) (R : ThreeRand Rand q) :
    (threeQueryTester T hq).accepts W R ↔ threeAccepts T hq (unpackAug W) R := by
  rw [LinearCodewordTester.accepts, threeQueryTester, rowCondOne_sat_iff]
  simp only [threeAccepts, LinearCodewordTester.view, unpackAug, Equiv.symm_apply_apply]

omit [Fintype F] [DecidableEq F] in
/-- **Perfect completeness of `C'`'s three-query tester**, in the `LinearCodewordTester`
vocabulary (GS, proof of Proposition 5.9). -/
theorem threeQueryTester_perfectCompleteness (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (w : Fin n → F) (hw : ∀ r, T.accepts w r) (R : ThreeRand Rand q) :
    (threeQueryTester T hq).accepts (augEncodeₗ T w) R :=
  (threeQueryTester_accepts_iff T hq w R).mpr (threeQueryTester_completeness T hq w hw R)

/-! ### Soundness of the three-query tester -/

/-- The `n`-symbol prefix read from an alleged augmented word. -/
def augPrefix (W : AugIdx n Rand q → F) : Fin n → F := fun i => W (Sum.inl i)

omit [Field F] [Fintype F] [DecidableEq F] [Fintype Rand] in
@[simp]
theorem augPrefix_apply (W : AugIdx n Rand q → F) (i : Fin n) :
    augPrefix W i = W (Sum.inl i) := rfl

omit [Fintype F] [DecidableEq F] in
/-- Below the clamp, `blockIdx` is the original block index. -/
theorem blockIdx_eq (hq : 2 ≤ q) (k : Fin (q - 1)) : blockIdx q hq k = k := by
  apply Fin.ext
  simp only [blockIdx]
  omega

omit [Fintype F] [DecidableEq F] in
/-- The `j ≤ 1` consistency equation is the boundary condition of the partial-sum path: the
first alleged block entry must equal the first two summands. -/
theorem threeAccepts_consistency_le_one_iff (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (W : AugIdx n Rand q → F) (r : Rand) (j : Fin q) (hj : (j : ℕ) ≤ 1) :
    threeAccepts T hq W (false, r, j) ↔
      W (Sum.inr (r, blockIdx q hq 0)) = T.partialSumN (augPrefix W) r 1 := by
  classical
  have hstep : (0 : ℕ) + 1 < q := by omega
  have hzero : T.partialSumN (augPrefix W) r 0 =
      T.coeff r ⟨0, by omega⟩ * augPrefix W (T.query r ⟨0, by omega⟩) := by
    rw [SingleCombTester.partialSumN]
    rw [show (Finset.univ.filter fun i : Fin q => (i : ℕ) ≤ 0) =
        {(⟨0, by omega⟩ : Fin q)} by
      ext i
      simp [Fin.ext_iff]]
    simp
  have hone := partialSumN_succ T (augPrefix W) r hstep
  rw [hzero] at hone
  simp only [augPrefix_apply] at hone
  simp only [threeAccepts, threeQueryIdx, threeRow, hj, Fin.sum_univ_three,
    Bool.false_eq_true, ite_true, ite_false]
  rw [hone]
  constructor <;> intro h <;> linear_combination -h

omit [Fintype F] [DecidableEq F] in
/-- A `j ≥ 2` consistency equation is one edge equation of the partial-sum path. -/
theorem threeAccepts_consistency_ge_two_iff (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (W : AugIdx n Rand q → F) (r : Rand) (j : Fin q) (hj : ¬((j : ℕ) ≤ 1)) :
    threeAccepts T hq W (false, r, j) ↔
      W (Sum.inr (r, blockIdx q hq ((j : ℕ) - 1))) =
        W (Sum.inr (r, blockIdx q hq ((j : ℕ) - 2))) +
          T.coeff r j * augPrefix W (T.query r j) := by
  simp only [threeAccepts, threeQueryIdx, threeRow, hj, Fin.sum_univ_three,
    Bool.false_eq_true, ite_false, augPrefix_apply]
  constructor <;> intro h <;> linear_combination -h

omit [Fintype F] [DecidableEq F] in
/-- If every consistency equation on one tape accepts, that tape's entire alleged block is the
canonical partial-sum block of the alleged word's prefix. -/
theorem block_eq_aug_of_all_consistency (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (W : AugIdx n Rand q → F) (r : Rand)
    (hall : ∀ j : Fin q, threeAccepts T hq W (false, r, j)) :
    ∀ k : Fin (q - 1), W (Sum.inr (r, k)) = augₗ T (augPrefix W) (Sum.inr (r, k)) := by
  intro k
  have hmain : ∀ (t : ℕ) (ht : t < q - 1),
      W (Sum.inr (r, (⟨t, ht⟩ : Fin (q - 1)))) =
        T.partialSumN (augPrefix W) r (t + 1) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
        intro ht
        by_cases ht0 : t = 0
        · subst t
          let j0 : Fin q := ⟨0, by omega⟩
          have hb := (threeAccepts_consistency_le_one_iff T hq W r j0 (by simp [j0])).mp
            (hall j0)
          have hidx : blockIdx q hq 0 = (⟨0, by omega⟩ : Fin (q - 1)) := by
            apply Fin.ext
            simp [blockIdx]
          simpa [hidx] using hb
        · let j : Fin q := ⟨t + 1, by omega⟩
          have hj : ¬((j : ℕ) ≤ 1) := by simp only [j]; omega
          have hedge := (threeAccepts_consistency_ge_two_iff T hq W r j hj).mp (hall j)
          have hcur : blockIdx q hq ((j : ℕ) - 1) =
              (⟨t, ht⟩ : Fin (q - 1)) := by
            apply Fin.ext
            simp only [blockIdx, j]
            omega
          have htprev : t - 1 < q - 1 := by omega
          have hprevIdx : blockIdx q hq ((j : ℕ) - 2) =
              (⟨t - 1, htprev⟩ : Fin (q - 1)) := by
            apply Fin.ext
            simp only [blockIdx, j]
            omega
          rw [hcur, hprevIdx] at hedge
          have hprev := ih (t - 1) (by omega) htprev
          have hprev' : W (Sum.inr (r, (⟨t - 1, htprev⟩ : Fin (q - 1)))) =
              T.partialSumN (augPrefix W) r t := by
            simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ht0)] using hprev
          have hstep := partialSumN_succ T (augPrefix W) r (k := t) (by omega)
          calc
            W (Sum.inr (r, (⟨t, ht⟩ : Fin (q - 1)))) =
                W (Sum.inr (r, (⟨t - 1, htprev⟩ : Fin (q - 1)))) +
                  T.coeff r j * augPrefix W (T.query r j) := hedge
            _ = T.partialSumN (augPrefix W) r t +
                  T.coeff r j * augPrefix W (T.query r j) := by rw [hprev']
            _ = T.partialSumN (augPrefix W) r (t + 1) := hstep.symm
  rw [augₗ_inr]
  exact hmain k k.isLt

/-- Erroneous entries in one alleged partial-sum block, relative to the canonical augmentation of
the alleged word's own prefix. -/
def blockDisagreements (T : SingleCombTester F n q Rand) (W : AugIdx n Rand q → F) (r : Rand) :
    Finset (Fin (q - 1)) :=
  Finset.univ.filter fun k => W (Sum.inr (r, k)) ≠ augₗ T (augPrefix W) (Sum.inr (r, k))

/-- Failed consistency equations on one tape. -/
def consistencyFailures (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (W : AugIdx n Rand q → F) (r : Rand) : Finset (Fin q) :=
  by
    classical
    exact Finset.univ.filter fun j => ¬threeAccepts T hq W (false, r, j)

/-- Rejection mass of the consistency half, before the outer fair coin is applied. -/
def consistencyRejProb (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (W : AugIdx n Rand q → F) : ℝ :=
  Probability.eventProb fun p : Rand × Fin q => ¬threeAccepts T hq W (false, p.1, p.2)

/-- Rejection mass of the emulation half, before the outer fair coin is applied. -/
def emulationRejProb (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (W : AugIdx n Rand q → F) : ℝ :=
  Probability.eventProb fun p : Rand × Fin q => ¬threeAccepts T hq W (true, p.1, p.2)

/-- Relative mass of alleged block entries that disagree with the canonical augmentation of the
alleged prefix. The denominator here is the block-only carrier `Rand × Fin (q-1)`. -/
def blockErrorProb (T : SingleCombTester F n q Rand) (W : AugIdx n Rand q → F) : ℝ :=
  Probability.eventProb fun p : Rand × Fin (q - 1) =>
    W (Sum.inr p) ≠ augₗ T (augPrefix W) (Sum.inr p)

/-- Rejection mass contributed by an erroneous last partial sum on a tape. -/
def lastBlockErrorProb (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (W : AugIdx n Rand q → F) : ℝ :=
  Probability.eventProb fun r : Rand =>
    W (Sum.inr (r, blockIdx q hq (q - 2))) ≠
      augₗ T (augPrefix W) (Sum.inr (r, blockIdx q hq (q - 2)))

omit [Fintype F] [DecidableEq F] in
/-- The fair outer coin splits three-query rejection into the consistency and emulation masses. -/
theorem threeQueryTester_rejProb_eq_half (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    [Nonempty Rand] (W : Fin (n + Fintype.card Rand * (q - 1)) → Sym F 1) :
    (threeQueryTester T hq).rejProb W =
      (consistencyRejProb T hq (unpackAug W) + emulationRejProb T hq (unpackAug W)) / 2 := by
  let _ : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  unfold LinearCodewordTester.rejProb consistencyRejProb emulationRejProb
  rw [Probability.eventProb_prod_eq_avg_right]
  simp only [threeQueryTester_accepts_iff_unpackAug, Probability.avg, Fintype.card_bool,
    Fintype.sum_bool]
  ring

omit [Fintype F] in
/-- **Footnote 17's per-tape path charge.** Every erroneous partial-sum entry is charged to a
failed boundary/edge equation, losing at most the block length `q-1`. -/
theorem card_blockDisagreements_le (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (W : AugIdx n Rand q → F) (r : Rand) :
    (blockDisagreements T W r).card ≤
      (q - 1) * (consistencyFailures T hq W r).card := by
  classical
  by_cases hempty : blockDisagreements T W r = ∅
  · simp [hempty]
  · have hbad : (consistencyFailures T hq W r).Nonempty := by
      by_contra hnone
      have hfailEmpty : consistencyFailures T hq W r = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hnone
      have hall : ∀ j : Fin q, threeAccepts T hq W (false, r, j) := by
        intro j
        by_contra hj
        have hjmem : j ∈ consistencyFailures T hq W r := by
          simp only [consistencyFailures, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hj
        rw [hfailEmpty] at hjmem
        simp at hjmem
      have hblocks := block_eq_aug_of_all_consistency T hq W r hall
      have hblockNonempty : (blockDisagreements T W r).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨k, hk⟩ := hblockNonempty
      have hkneq : W (Sum.inr (r, k)) ≠ augₗ T (augPrefix W) (Sum.inr (r, k)) := by
        simpa only [blockDisagreements, Finset.mem_filter, Finset.mem_univ, true_and] using hk
      exact hkneq (hblocks k)
    calc
      (blockDisagreements T W r).card ≤ Fintype.card (Fin (q - 1)) :=
        Finset.card_le_univ _
      _ = q - 1 := Fintype.card_fin _
      _ ≤ (q - 1) * (consistencyFailures T hq W r).card :=
        Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr hbad)

omit [Fintype F] in
/-- **Footnote 17 after averaging over tapes.** The relative block-error mass is at most `q`
times the consistency-branch rejection mass. -/
theorem blockErrorProb_le_q_mul_consistencyRejProb
    (T : SingleCombTester F n q Rand) (hq : 2 ≤ q) [Nonempty Rand]
    (W : AugIdx n Rand q → F) :
    blockErrorProb T W ≤ q * consistencyRejProb T hq W := by
  classical
  let _ : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let _ : Nonempty (Fin (q - 1)) := ⟨⟨0, by omega⟩⟩
  let blockIndicator : Rand → Fin (q - 1) → ℝ := fun r k =>
    Probability.propIndicator
      (W (Sum.inr (r, k)) ≠ augₗ T (augPrefix W) (Sum.inr (r, k)))
  let failureIndicator : Rand → Fin q → ℝ := fun r j =>
    Probability.propIndicator (¬threeAccepts T hq W (false, r, j))
  unfold blockErrorProb consistencyRejProb Probability.eventProb
  change Probability.avg (fun p : Rand × Fin (q - 1) => blockIndicator p.1 p.2) ≤
    q * Probability.avg (fun p : Rand × Fin q => failureIndicator p.1 p.2)
  rw [Probability.avg_prod_eq_avg_avg, Probability.avg_prod_eq_avg_avg, ← Probability.avg_mul_left]
  apply Probability.avg_le_avg
  intro r
  have hpath := card_blockDisagreements_le T hq W r
  have hpathR : ((blockDisagreements T W r).card : ℝ) ≤
      (q - 1 : ℕ) * (consistencyFailures T hq W r).card := by
    exact_mod_cast hpath
  have hblock : Probability.avg (fun k : Fin (q - 1) =>
      Probability.propIndicator (W (Sum.inr (r, k)) ≠ augₗ T (augPrefix W) (Sum.inr (r, k)))) =
      ((blockDisagreements T W r).card : ℝ) / (q - 1 : ℕ) := by
    unfold Probability.avg
    congr 1
    · unfold blockDisagreements
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : W (Sum.inr (r, k)) = T.partialSumN (augPrefix W) r ((k : ℕ) + 1)
      · simp [Probability.propIndicator, hk]
      · simp [Probability.propIndicator, hk]
    · simp
  have hfail : Probability.avg (fun j : Fin q =>
      Probability.propIndicator (¬threeAccepts T hq W (false, r, j))) =
      ((consistencyFailures T hq W r).card : ℝ) / q := by
    unfold Probability.avg
    congr 1
    · unfold consistencyFailures
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : ¬threeAccepts T hq W (false, r, j)
      · simp [Probability.propIndicator, hj]
      · simp [Probability.propIndicator, hj]
    · simp
  change Probability.avg (blockIndicator r) ≤ q * Probability.avg (failureIndicator r)
  simp only [blockIndicator, failureIndicator]
  rw [hblock, hfail]
  have hqm1 : (0 : ℝ) < (q - 1 : ℕ) := by
    exact_mod_cast (show 0 < q - 1 by omega)
  have hqR : (q : ℝ) ≠ 0 := by positivity
  calc
    ((blockDisagreements T W r).card : ℝ) / (q - 1 : ℕ) ≤
        ((consistencyFailures T hq W r).card : ℝ) := by
      rw [div_le_iff₀ hqm1]
      simpa [Nat.cast_sub (by omega : 1 ≤ q), mul_comm] using hpathR
    _ = (q : ℝ) * (((consistencyFailures T hq W r).card : ℝ) / q) := by
      field_simp

omit [Fintype F] [DecidableEq F] in
/-- The emulation branch reads exactly the alleged last partial sum. -/
theorem threeAccepts_emulation_iff_last_eq_zero
    (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    (W : AugIdx n Rand q → F) (r : Rand) (j : Fin q) :
    threeAccepts T hq W (true, r, j) ↔
      W (Sum.inr (r, blockIdx q hq (q - 2))) = 0 := by
  simp [threeAccepts, threeQueryIdx, threeRow]

omit [Fintype F] in
/-- A rejection of the original tester is either visible to emulation or is explained by an
incorrect alleged last partial sum. -/
theorem singleRejProb_le_emulation_add_lastBlockError
    (T : SingleCombTester F n q Rand) (hq : 2 ≤ q) [Nonempty Rand]
    (W : AugIdx n Rand q → F) :
    T.rejProb (augPrefix W) ≤ emulationRejProb T hq W + lastBlockErrorProb T hq W := by
  classical
  let _ : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  unfold SingleCombTester.rejProb emulationRejProb lastBlockErrorProb Probability.eventProb
  let emulationIndicator : Rand → Fin q → ℝ := fun r j =>
    Probability.propIndicator (¬threeAccepts T hq W (true, r, j))
  let lastErrorIndicator : Rand → ℝ := fun r =>
    Probability.propIndicator
      (W (Sum.inr (r, blockIdx q hq (q - 2))) ≠
        augₗ T (augPrefix W) (Sum.inr (r, blockIdx q hq (q - 2))))
  change Probability.avg (fun r => Probability.propIndicator (¬T.accepts (augPrefix W) r)) ≤
    Probability.avg (fun p : Rand × Fin q => emulationIndicator p.1 p.2) +
      Probability.avg lastErrorIndicator
  rw [Probability.avg_prod_eq_avg_avg, ← Probability.avg_add]
  apply Probability.avg_le_avg
  intro r
  by_cases hrejected : ¬T.accepts (augPrefix W) r
  · have hvalue : T.value (augPrefix W) r ≠ 0 := by
      simpa [SingleCombTester.accepts] using hrejected
    by_cases hlast :
        W (Sum.inr (r, blockIdx q hq (q - 2))) =
          augₗ T (augPrefix W) (Sum.inr (r, blockIdx q hq (q - 2)))
    · have hcanonical :
          augₗ T (augPrefix W) (Sum.inr (r, blockIdx q hq (q - 2))) =
            T.value (augPrefix W) r := by
        rw [augₗ_inr]
        have hidx : ((blockIdx q hq (q - 2) : Fin (q - 1)) : ℕ) + 1 =
            (q - 2) + 1 := by
          simp only [blockIdx]
          omega
        rw [hidx]
        exact partialSumN_last T (augPrefix W) r (by omega)
      have hemulation : ∀ j : Fin q, ¬threeAccepts T hq W (true, r, j) := by
        intro j haccept
        have hzero := (threeAccepts_emulation_iff_last_eq_zero T hq W r j).mp haccept
        apply hvalue
        rw [← hcanonical, ← hlast]
        exact hzero
      simp [Probability.propIndicator, hrejected, hlast, emulationIndicator, lastErrorIndicator,
        hemulation, Probability.avg_const]
    · have hlastIndicator : lastErrorIndicator r = 1 := by
        dsimp only [lastErrorIndicator]
        simp only [Probability.propIndicator]
        split
        · rfl
        · next h => exact (h hlast).elim
      rw [hlastIndicator]
      have havg : 0 ≤ Probability.avg (emulationIndicator r) := by
        apply Probability.avg_nonneg
        intro j
        unfold emulationIndicator
        by_cases h : ¬threeAccepts T hq W (true, r, j) <;> simp [Probability.propIndicator, h]
      simp only [Probability.propIndicator]
      split
      · linarith
      · next h => exact (h hrejected).elim
  · have havg : 0 ≤ Probability.avg (emulationIndicator r) := by
      apply Probability.avg_nonneg
      intro j
      unfold emulationIndicator
      by_cases h : ¬threeAccepts T hq W (true, r, j) <;> simp [Probability.propIndicator, h]
    have hlastNonneg : 0 ≤ lastErrorIndicator r := by
      unfold lastErrorIndicator
      simp only [Probability.propIndicator]
      split <;> norm_num
    simp only [Probability.propIndicator]
    split
    · next h => exact (hrejected h).elim
    · exact add_nonneg havg hlastNonneg

omit [Fintype F] [DecidableEq F] in
/-- A last-entry error is one of the `q-1` block-entry errors. After normalization, selecting that
one coordinate costs at most the block length. -/
theorem lastBlockErrorProb_le_mul_blockErrorProb
    (T : SingleCombTester F n q Rand) (hq : 2 ≤ q) [Nonempty Rand]
    (W : AugIdx n Rand q → F) :
    lastBlockErrorProb T hq W ≤ (q - 1) * blockErrorProb T W := by
  classical
  let _ : Nonempty (Fin (q - 1)) := ⟨⟨0, by omega⟩⟩
  let blockIndicator : Rand → Fin (q - 1) → ℝ := fun r k =>
    Probability.propIndicator
      (W (Sum.inr (r, k)) ≠ augₗ T (augPrefix W) (Sum.inr (r, k)))
  let lastIndicator : Rand → ℝ := fun r =>
    blockIndicator r (blockIdx q hq (q - 2))
  unfold lastBlockErrorProb blockErrorProb Probability.eventProb
  change Probability.avg lastIndicator ≤
    (q - 1) * Probability.avg (fun p : Rand × Fin (q - 1) => blockIndicator p.1 p.2)
  rw [Probability.avg_prod_eq_avg_avg, ← Probability.avg_mul_left]
  apply Probability.avg_le_avg
  intro r
  have hqm1 : ((q - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show q - 1 ≠ 0 by omega)
  have hnormalize : (q - 1 : ℝ) * Probability.avg (blockIndicator r) =
      ∑ k : Fin (q - 1), blockIndicator r k := by
    rw [Probability.avg_fin_eq_sum_div]
    rw [show (q : ℝ) - 1 = ((q - 1 : ℕ) : ℝ) by
      simpa using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ q)).symm]
    exact mul_div_cancel₀ _ hqm1
  rw [hnormalize]
  unfold lastIndicator
  exact Finset.single_le_sum
    (fun k _ => by
      unfold blockIndicator
      simp only [Probability.propIndicator]
      split <;> norm_num)
    (Finset.mem_univ (blockIdx q hq (q - 2)))

omit [Fintype F] in
/-- The complete rejection comparison in footnote 17. The factor is explicit: the outer fair
coin costs `2`, and charging a last-block error through consistency costs `q(q-1)`. -/
theorem singleRejProb_le_threeQueryRejProb_mul
    (T : SingleCombTester F n q Rand) (hq : 2 ≤ q) [Nonempty Rand]
    (W : Fin (n + Fintype.card Rand * (q - 1)) → Sym F 1) :
    T.rejProb (augPrefix (unpackAug W)) ≤
      2 * (1 + q * (q - 1)) * (threeQueryTester T hq).rejProb W := by
  let U := unpackAug W
  let consistency := consistencyRejProb T hq U
  let emulation := emulationRejProb T hq U
  let blockError := blockErrorProb T U
  let lastError := lastBlockErrorProb T hq U
  let rejection := (threeQueryTester T hq).rejProb W
  have hsplit : rejection = (consistency + emulation) / 2 := by
    exact threeQueryTester_rejProb_eq_half T hq W
  have hconsistencyNonneg : 0 ≤ consistency := by
    exact Probability.eventProb_nonneg _
  have hemulationNonneg : 0 ≤ emulation := by
    exact Probability.eventProb_nonneg _
  have hconsistency : consistency ≤ 2 * rejection := by
    rw [hsplit]
    linarith
  have hemulation : emulation ≤ 2 * rejection := by
    rw [hsplit]
    linarith
  have hblock : blockError ≤ 2 * q * rejection := by
    calc
      blockError ≤ q * consistency := blockErrorProb_le_q_mul_consistencyRejProb T hq U
      _ ≤ q * (2 * rejection) :=
        mul_le_mul_of_nonneg_left hconsistency (by positivity)
      _ = 2 * q * rejection := by ring
  have hqm1Nonneg : (0 : ℝ) ≤ q - 1 := by
    norm_num
    exact_mod_cast (show 1 ≤ q by omega)
  have hlast : lastError ≤ 2 * q * (q - 1) * rejection := by
    calc
      lastError ≤ (q - 1) * blockError := lastBlockErrorProb_le_mul_blockErrorProb T hq U
      _ ≤ (q - 1) * (2 * q * rejection) :=
        mul_le_mul_of_nonneg_left hblock hqm1Nonneg
      _ = 2 * q * (q - 1) * rejection := by ring
  have horiginal := singleRejProb_le_emulation_add_lastBlockError T hq U
  dsimp only [U, consistency, emulation, blockError, lastError, rejection] at *
  calc
    T.rejProb (augPrefix (unpackAug W)) ≤
        emulationRejProb T hq (unpackAug W) +
          lastBlockErrorProb T hq (unpackAug W) := horiginal
    _ ≤ 2 * (1 + q * (q - 1)) * (threeQueryTester T hq).rejProb W := by
      nlinarith

omit [Field F] [Fintype F] [DecidableEq F] [Fintype Rand] in
/-- A length-one symbol is determined by its sole coordinate. -/
theorem symOne_eq_iff (x y : Sym F 1) : x = y ↔ x 0 = y 0 := by
  constructor
  · intro h
    simp [h]
  · intro h
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    simpa [hi] using h

omit [Field F] [Fintype F] in
/-- Unpacking preserves Hamming distance exactly: it is only a position reindex and the
length-one alphabet equivalence. -/
theorem hammingDistance_unpackAug
    (W W' : Fin (n + Fintype.card Rand * (q - 1)) → Sym F 1) :
    PCP.RobustLTC.hammingDistance (unpackAug W) (unpackAug W') =
      PCP.RobustLTC.hammingDistance W W' := by
  classical
  have hreindex := hammingDistance_comp_equiv (augIdxEquiv n q Rand)
    (unpackAug W) (unpackAug W')
  have hscalar : PCP.RobustLTC.hammingDistance
      (fun i => W i 0) (fun i => W' i 0) = PCP.RobustLTC.hammingDistance W W' := by
    unfold PCP.RobustLTC.hammingDistance
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_congr (symOne_eq_iff (W i) (W' i)).symm
  rw [← hscalar]
  simpa [unpackAug] using hreindex.symm

omit [Field F] [Fintype F] in
/-- The same unpacking preserves relative Hamming distance, since `augIdxEquiv` also preserves
the exact carrier cardinality. -/
theorem relativeDistance_unpackAug
    (W W' : Fin (n + Fintype.card Rand * (q - 1)) → Sym F 1) :
    PCP.RobustLTC.relativeDistance (unpackAug W) (unpackAug W') =
      PCP.RobustLTC.relativeDistance W W' := by
  unfold PCP.RobustLTC.relativeDistance
  rw [hammingDistance_unpackAug]
  congr 1
  norm_num [card_augIdx]

omit [Fintype F] in
/-- The canonical augmentation agrees on the prefix, so its Hamming distance from an alleged
augmented word is exactly the total number of erroneous block entries. -/
theorem hammingDistance_aug_eq_sum_blockDisagreements
    (T : SingleCombTester F n q Rand) (W : AugIdx n Rand q → F) :
    PCP.RobustLTC.hammingDistance W (augₗ T (augPrefix W)) =
      ∑ r : Rand, (blockDisagreements T W r).card := by
  classical
  unfold PCP.RobustLTC.hammingDistance blockDisagreements
  rw [Finset.card_filter]
  simp_rw [Finset.card_filter]
  rw [Fintype.sum_sum_type]
  rw [Fintype.sum_prod_type]
  simp [augPrefix]

omit [Fintype F] in
/-- The block-error probability is the canonical-augmentation Hamming count normalized by the
block-only carrier size. -/
theorem blockErrorProb_eq_hamming_div
    (T : SingleCombTester F n q Rand) (W : AugIdx n Rand q → F) :
    blockErrorProb T W =
      (PCP.RobustLTC.hammingDistance W (augₗ T (augPrefix W)) : ℝ) /
        (Fintype.card Rand * (q - 1) : ℕ) := by
  classical
  unfold blockErrorProb Probability.eventProb Probability.avg
  rw [Fintype.card_prod]
  simp only [Fintype.card_fin]
  congr 1
  rw [hammingDistance_aug_eq_sum_blockDisagreements]
  push_cast
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  unfold blockDisagreements
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : W (Sum.inr (r, k)) = T.partialSumN (augPrefix W) r ((k : ℕ) + 1)
  · simp [hk]
  · simp [hk]

omit [Fintype F] in
/-- Normalizing the same error count by the full augmented carrier can only decrease it relative
to the block-only normalization. -/
theorem relativeDistance_aug_le_blockErrorProb
    (T : SingleCombTester F n q Rand) (hq : 2 ≤ q) [Nonempty Rand]
    (W : AugIdx n Rand q → F) :
    PCP.RobustLTC.relativeDistance W (augₗ T (augPrefix W)) ≤ blockErrorProb T W := by
  rw [blockErrorProb_eq_hamming_div]
  unfold PCP.RobustLTC.relativeDistance
  rw [card_augIdx]
  have hblockPosNat : 0 < Fintype.card Rand * (q - 1) := by
    exact Nat.mul_pos Fintype.card_pos (by omega)
  have hdenom : ((Fintype.card Rand * (q - 1) : ℕ) : ℝ) ≤
      ((n + Fintype.card Rand * (q - 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_add_left (Fintype.card Rand * (q - 1)) n)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by exact_mod_cast hblockPosNat) hdenom

omit [Fintype F] in
/-- Changing a prefix can change at most all augmented coordinates; if the prefixes differ, their
non-relative Hamming distance is at least one. This is the coarse comparison needed after the
triangle step. -/
theorem relativeDistance_aug_le_hammingDistance_prefix
    (T : SingleCombTester F n q Rand) (hq : 2 ≤ q) [Nonempty Rand]
    (w v : Fin n → F) :
    PCP.RobustLTC.relativeDistance (augₗ T w) (augₗ T v) ≤
      PCP.RobustLTC.hammingDistance w v := by
  classical
  by_cases hwv : w = v
  · subst v
    simp [PCP.RobustLTC.relativeDistance]
  · have hcarrierPos : 0 < Fintype.card (AugIdx n Rand q) := by
      rw [card_augIdx]
      have : 0 < Fintype.card Rand * (q - 1) :=
        Nat.mul_pos Fintype.card_pos (by omega)
      omega
    have hrel : PCP.RobustLTC.relativeDistance (augₗ T w) (augₗ T v) ≤ 1 := by
      unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
      apply (div_le_one (by exact_mod_cast hcarrierPos)).2
      have hcard := Finset.card_le_univ
        (Finset.univ.filter fun x : AugIdx n Rand q => augₗ T w x ≠ augₗ T v x)
      exact_mod_cast hcard
    have hhamNe : PCP.RobustLTC.hammingDistance w v ≠ 0 := by
      intro hzero
      exact hwv (Aux.eq_of_hammingDistance_eq_zero hzero)
    have hham : (1 : ℝ) ≤ PCP.RobustLTC.hammingDistance w v := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hhamNe)
    exact hrel.trans hham

omit [Field F] [Fintype F] in
/-- On a nonempty prefix carrier, non-relative Hamming distance is its length times relative
distance. -/
theorem hammingDistance_eq_card_mul_relativeDistance
    (hn : 0 < n) (w v : Fin n → F) :
    (PCP.RobustLTC.hammingDistance w v : ℝ) =
      n * PCP.RobustLTC.relativeDistance w v := by
  unfold PCP.RobustLTC.relativeDistance
  simp only [Fintype.card_fin]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp

/-- **Soundness of the three-query tester** (GS, proof of Proposition 5.9, footnote 17:
"this consistency test reduces the rejection probability by a factor of `q`").

If `T` rejects every word `w` with probability at least `c` times the relative distance of `w`
from the words `T` accepts on every tape, then for some `c' > 0` the three-query tester rejects
every word `W` with probability at least `c'` times the relative distance of `W` from `C'`.

For every tape, each erroneous alleged partial sum is charged to a failed boundary/edge equation;
averaging gives the paper's factor-`q` loss. A rejection of `T` on the alleged prefix is either
seen by emulation or charged to an erroneous last partial sum. The final triangle argument passes
through the canonical augmentation of the prefix and a closest word accepted by `T`. The proof
uses the explicit constant `c / (2(1 + q(q-1))(c+n))`. -/
theorem threeQueryTester_soundness (T : SingleCombTester F n q Rand) (hq : 2 ≤ q)
    [Nonempty Rand] (c : ℝ) (hc : 0 < c)
    (hT : ∀ w : Fin n → F,
      c * PCP.RobustLTC.distanceToCode {v : Fin n → F | ∀ r, T.accepts v r} w ≤ T.rejProb w) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ W : Fin (n + Fintype.card Rand * (q - 1)) → Sym F 1,
      c' * PCP.RobustLTC.distanceToCode (Set.range (augEncodeₗ T)) W
        ≤ (threeQueryTester T hq).rejProb W := by
  classical
  let rejectionFactor : ℝ := 2 * (1 + q * (q - 1))
  have hrejectionFactor : 0 < rejectionFactor := by
    dsimp only [rejectionFactor]
    have hqOne : (1 : ℝ) ≤ q := by
      exact_mod_cast (show 1 ≤ q by omega)
    nlinarith
  have hn : 0 < n := by
    let r₀ : Rand := Classical.choice inferInstance
    have hi := (T.query r₀ ⟨0, by omega⟩).isLt
    omega
  let C : Set (Fin n → F) := {v | ∀ r, T.accepts v r}
  have hCnonempty : C.Nonempty := by
    refine ⟨0, ?_⟩
    intro r
    simp [SingleCombTester.accepts, SingleCombTester.value]
  refine ⟨c / (rejectionFactor * (c + n)), ?_, ?_⟩
  · exact div_pos hc (mul_pos hrejectionFactor (by positivity))
  · intro W
    let U := unpackAug W
    let w := augPrefix U
    let rejection := (threeQueryTester T hq).rejProb W
    obtain ⟨v, hv, hclosest⟩ :
        ∃ v, v ∈ C ∧ PCP.RobustLTC.distanceToCode C w =
          PCP.RobustLTC.relativeDistance w v := by
      unfold PCP.RobustLTC.distanceToCode
      dsimp
      split
      · next h =>
          obtain ⟨v, hv, heq⟩ :=
            Finset.exists_mem_eq_inf' h (fun v => PCP.RobustLTC.relativeDistance w v)
          have hvC : v ∈ C := by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hv
          exact ⟨v, hvC, heq⟩
      · next h =>
          obtain ⟨v, hv⟩ := hCnonempty
          exact (h ⟨v, by simp [hv]⟩).elim
    have hrelativeTransport :
        PCP.RobustLTC.relativeDistance W (augEncodeₗ T v) =
          PCP.RobustLTC.relativeDistance U (augₗ T v) := by
      dsimp only [U]
      rw [← relativeDistance_unpackAug]
      simp
    have hdistance :
        PCP.RobustLTC.distanceToCode (Set.range (augEncodeₗ T)) W ≤
          blockErrorProb T U + n * PCP.RobustLTC.distanceToCode C w := by
      calc
        PCP.RobustLTC.distanceToCode (Set.range (augEncodeₗ T)) W ≤
            PCP.RobustLTC.relativeDistance W (augEncodeₗ T v) :=
          PCP.RobustLTC.distanceToCode_le ⟨v, rfl⟩
        _ = PCP.RobustLTC.relativeDistance U (augₗ T v) := hrelativeTransport
        _ ≤ PCP.RobustLTC.relativeDistance U (augₗ T w) +
              PCP.RobustLTC.relativeDistance (augₗ T w) (augₗ T v) :=
          PCP.RobustLTC.relativeDistance_triangle U (augₗ T w) (augₗ T v)
        _ ≤ blockErrorProb T U + PCP.RobustLTC.hammingDistance w v :=
          add_le_add (by
            dsimp only [w]
            exact relativeDistance_aug_le_blockErrorProb T hq U)
            (relativeDistance_aug_le_hammingDistance_prefix T hq w v)
        _ = blockErrorProb T U + n * PCP.RobustLTC.distanceToCode C w := by
          rw [hammingDistance_eq_card_mul_relativeDistance hn, ← hclosest]
    have hsplit := threeQueryTester_rejProb_eq_half T hq W
    have hemulationNonneg : 0 ≤ emulationRejProb T hq U := Probability.eventProb_nonneg _
    have hconsistency : consistencyRejProb T hq U ≤ 2 * rejection := by
      dsimp only [U, rejection] at hsplit ⊢
      rw [hsplit]
      linarith
    have hblock : blockErrorProb T U ≤ rejectionFactor * rejection := by
      have hcharge := blockErrorProb_le_q_mul_consistencyRejProb T hq U
      have hqNonneg : (0 : ℝ) ≤ q := by positivity
      have htwoq : (2 : ℝ) * q ≤ rejectionFactor := by
        dsimp only [rejectionFactor]
        norm_num
        nlinarith [show (1 : ℝ) ≤ q by exact_mod_cast (show 1 ≤ q by omega)]
      have hrejectionNonneg : 0 ≤ rejection := by
        exact Probability.eventProb_nonneg _
      calc
        blockErrorProb T U ≤ q * consistencyRejProb T hq U := hcharge
        _ ≤ q * (2 * rejection) :=
          mul_le_mul_of_nonneg_left hconsistency hqNonneg
        _ = (2 * q) * rejection := by ring
        _ ≤ rejectionFactor * rejection :=
          mul_le_mul_of_nonneg_right htwoq hrejectionNonneg
    have horiginal : c * PCP.RobustLTC.distanceToCode C w ≤ T.rejProb w := by
      dsimp only [C]
      exact hT w
    have hrejection : T.rejProb w ≤ rejectionFactor * rejection := by
      dsimp only [rejectionFactor, rejection, w, U]
      exact singleRejProb_le_threeQueryRejProb_mul T hq W
    have hscaled :
        c * PCP.RobustLTC.distanceToCode (Set.range (augEncodeₗ T)) W ≤
          rejectionFactor * (c + n) * rejection := by
      calc
        c * PCP.RobustLTC.distanceToCode (Set.range (augEncodeₗ T)) W ≤
            c * (blockErrorProb T U + n * PCP.RobustLTC.distanceToCode C w) :=
          mul_le_mul_of_nonneg_left hdistance (le_of_lt hc)
        _ = c * blockErrorProb T U + n *
              (c * PCP.RobustLTC.distanceToCode C w) := by ring
        _ ≤ c * (rejectionFactor * rejection) + n * T.rejProb w :=
          add_le_add (mul_le_mul_of_nonneg_left hblock (le_of_lt hc))
            (mul_le_mul_of_nonneg_left horiginal (by positivity))
        _ ≤ c * (rejectionFactor * rejection) +
              n * (rejectionFactor * rejection) :=
          add_le_add (le_refl _)
            (mul_le_mul_of_nonneg_left hrejection (Nat.cast_nonneg n))
        _ = rejectionFactor * (c + n) * rejection := by ring
    have hdenom : 0 < rejectionFactor * (c + n) :=
      mul_pos hrejectionFactor (by positivity)
    calc
      (c / (rejectionFactor * (c + n))) *
          PCP.RobustLTC.distanceToCode (Set.range (augEncodeₗ T)) W =
          (c * PCP.RobustLTC.distanceToCode (Set.range (augEncodeₗ T)) W) /
            (rejectionFactor * (c + n)) := by ring
      _ ≤ (rejectionFactor * (c + n) * (threeQueryTester T hq).rejProb W) /
            (rejectionFactor * (c + n)) :=
        div_le_div_of_nonneg_right hscaled (le_of_lt hdenom)
      _ = (threeQueryTester T hq).rejProb W := by
        field_simp

/-! ## Proposition 5.9 -/

omit [Fintype F] in
/-- **Proposition 5.9**: a locally-testable linear code of distance `d` admits
a linear code `C'` of block length `n + 2^ρ(q−1) = O(n log|Σ|)`, of distance at least `d`, that is
testable with **three** queries.

The existential records the four assertions of the statement: the block length, the linearity of
`C'` (it is a `→ₗ[F]`), the distance preservation, and the existence of a three-query tester with
perfect completeness. Quantitative soundness of that tester is `threeQueryTester_soundness`. -/
theorem prop59 (T : SingleCombTester F n q Rand) (hq : 2 ≤ q) :
    ∃ (m : ℕ) (C' : (Fin n → F) →ₗ[F] (Fin m → Sym F 1))
      (T' : LinearCodewordTester F m 1 3 (ThreeRand Rand q)),
      m = n + Fintype.card Rand * (q - 1) ∧
      (∀ u v : Fin n → F,
        PCP.RobustLTC.hammingDistance u v ≤
          PCP.RobustLTC.hammingDistance (fun i => (C' u i) 0) (fun i => (C' v i) 0)) ∧
      (∀ w : Fin n → F, (∀ r, T.accepts w r) → ∀ R, T'.accepts (C' w) R) := by
  refine ⟨n + Fintype.card Rand * (q - 1), augEncodeₗ T, threeQueryTester T hq, rfl, ?_, ?_⟩
  · intro u v
    refine le_trans (hammingDistance_augₗ_ge T u v) ?_
    exact le_of_eq
      (hammingDistance_comp_equiv (augIdxEquiv n q Rand) (augₗ T u) (augₗ T v)).symm
  · intro w hw R
    exact threeQueryTester_perfectCompleteness T hq w hw R

end

end
end PCP.GoldreichSudan
