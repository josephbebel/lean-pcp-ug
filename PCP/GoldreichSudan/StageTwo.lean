import PCP.GoldreichSudan.ThreeProver
import Probability.Events.Chernoff
import UniqueGames.DKKMS.Reduction.Covering

/-!
# Goldreich–Sudan §4.2.3 — the 3-prover MIP, Stage II

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

This file formalizes Stage II (GS §4.2.3) and Lemma 4.9: the `(S₁, S₂)`-restricted verifier
`W_{S₁,S₂}`, its perfect completeness, and, from the proof of Lemma 4.9, the distributions `A_i`
and `B_i`, the four bad events `BE1`–`BE4`, the displayed soundness chain "no bad event ⇒
soundness ≤ 6ε", **Claim 4.10** and **Claim 4.11**, assembling into **Lemma 4.9**.

All probabilities are finite uniform averages `Probability.eventProb` / `Probability.avg`; no
`PMF`, no measure theory. Statistical distance is
`UniqueGames.DKKMS.statDist`, which is defined on bare weight functions `Ω → ℝ` and therefore
applies directly to `A_i`, `B_i`.

## Modeling choices

* **The restricted coin sets are index-tagged**, exactly as `PCP.GoldreichSudan.TwoIPVerifier`'s
  `sampledCoins`. GS write `S_i ⊆ Q_i` and
  `{r ∈ Ω | q(r) = q ∧ q_i(r) ∈ S_i}`, but `S_i` is *sampled* — it is a multiset of `|S_i|`
  i.i.d. uniform draws from `Q_i` — and reading `{r | q_i(r) ∈ S_i}` as a plain subset of `Ω`
  destroys the multiplicities, the same issue as in the proof of Lemma 4.3
  (`PCP/GoldreichSudan/ERRATA.md` E31). Here `S_i` is an indexed family `Fin N_i → Q_i` and a
  restricted coin is a *pair* `(j, r)` with `q_i r = S_i j`, so that the multiplicity of a coin
  `r` is the number of sampled copies of `q_i r`. All of `A_i`, `B_i`, `W_{S₁,S₂}` are defined
  over these tagged
  spaces.
* **The "empty set ⇒ accept" clause of GS §4.2.3 is kept.** `condAcceptAt` returns `1`
  when the restricted coin set at a question `x` is empty. It is what makes perfect completeness
  (`restrictedAcceptProb_eq_one`) true for *every* `S₁, S₂`, as GS assert in §4.2.3.
  It also means the soundness chain needs the hypothesis that no restricted set is
  empty — see the next item.
* **Nonemptiness of the restricted sets is an explicit hypothesis of the soundness chain.** GS's
  displayed chain (GS, proof of Lemma 4.9) silently assumes `B_i` is a probability distribution,
  i.e. that every set `{r | q(r) = x ∧ q_i(r) ∈ S_i}` is nonempty; with an empty set the verifier
  accepts outright and no `B_i`-probability can bound that. The hypothesis is *implied* by the
  conclusion of Claim 4.10's inner estimate (if `Pr_{A_i}[q(r) = x] ≥ (1-ε)/|Q| > 0` for every
  `x`, no restricted set is empty), so it is a property of the sampled sets and not a hidden
  assumption about the theorem being proved.
* **`Q'` is a universally quantified parameter of the chain**, rather than being extracted from
  `Properties.split` by choice. `Properties.split` delivers `Q'_P` existentially; a caller
  instantiates the chain at whatever `Q'` it obtains.

## Defects in the source

* **The proof of Lemma 4.9 in GS is defective: the displayed chain is truncated.** Its last two
  lines, annotated `[¬BE1 and ¬BE2]` and `[¬BE3 and ¬BE4]`, have *empty right-hand sides* — the
  bounds they are supposed to produce are missing from the text, so `6ε` cannot be read off
  the printed display at all. The intended chain, reconstructed here and formalized as
  `AbstractedVerifier.restrictedAcceptProb_le_six_mul`, is
  `Pr[W accepts] ≤ (Pr_{B₁} + Pr_{B₂}) ≤ (Pr_{A₁} + ε) + (Pr_{A₂} + ε) ≤ (2ε + ε) + (2ε + ε) = 6ε`,
  the `ε`'s coming from `¬BE1`/`¬BE2` and the `2ε`'s from `¬BE3`/`¬BE4`.
* **The proof of Claim 4.10 in GS has an inverted tail.** It reads "with probability at least
  `exp(−ε|S_i|/|Q|)`, this random variable is in `(1±ε)/|Q|`". As printed the claim is vacuous
  (`exp(−ε|S_i|/|Q|)` is *tiny*, and a "probability at least tiny" statement carries no
  information), and the very next sentence — "the probability that `Pr_{r←A_i}[q(r)=q]` is **not**
  in `(1±ε)/|Q|` is at most `1/(20|Q|)`", followed by a union bound — only follows from the
  complementary form. The intended statement is "with probability at least
  `1 − exp(−ε|S_i|/|Q|)`", equivalently "the deviation probability is at most
  `exp(−ε|S_i|/|Q|)`". The corrected form is what is formalized
  (`statDist_le_of_forall_probA_close` takes the *deviation* hypothesis).
* **GS Lemma 4.9 and GS Lemma 4.12 have an unbalanced brace**: they read
  `O(|Q| max{log |A|, log |Q|}` with the closing parenthesis of `O(·)` missing. Read as
  `O(|Q| · max{log |A|, log |Q|})`.
* **The proof of Claim 4.10 in GS misnames the resampling variable.** "select `r_i' ← A_i` …, set
  `q = q(r_i)`, and pick `r_i` uniformly from `{r | (q(r) = q) ∧ (q_i(r) ∈ S_i)}`": the `q` being
  set must be `q(r_i')`, the *primed* sample, since `r_i` is only produced by the following step.
* **The proof of Claim 4.10 in GS writes `1/Q` for `1/|Q|`** in the displayed identity
  `SD(A_i,B_i) = ½ Σ_q |Pr_{A_i}[q(r_i)=q] − 1/Q|`. The formalized identity
  (`statDist_weightA_weightB_eq`) uses `1/|Q|`, the only type-correct reading.
* **The exponent in the proof of Claim 4.10 in GS is missing a square.** A `(1 ± ε)` *relative*
  deviation of a sum of `|S_i|` indicator draws of mean `1/|Q|` costs `exp(−Θ(ε²|S_i|/|Q|))` by
  multiplicative Chernoff, not `exp(−ε|S_i|/|Q|)`; the printed exponent is the one for a
  constant-factor deviation. This is why the same sentence's `|S_i| = c·|Q| log|Q|` needs
  `c = O(1/ε)` — really `O(1/ε²)`. The corrected form is formalized by
  `eventProb_statDist_gt_le_relative`, using the exact sampled-average identity for the
  conditional query masses.
* **The proof of Claim 4.11 in GS asserts `E_{q₁∈Q₁}[ε_{q₁}] = ε`.** Property (4) (GS §4.2.1) only
  gives `< ε/2` for the `Q'`-side term, and only as an *inequality*. The formalized statement is
  `avg_splitEpsilon_le : Probability.avg (V.splitEpsilon P Q') ≤ ε / 2`.
* **The proof of Claim 4.11 in GS writes `≥ 2ε` where `BE3` (GS, proof of Lemma 4.9) writes
  `> 2ε`.** Harmless, but the two displays are not the same event as printed.
* **Claim 4.11's Chernoff step is stated at deviation factor two** ("their average is more than
  twice the expectation", the proof of Claim 4.11 in GS) with bound `exp(−|S₁|)`. The
  multiplicative Chernoff bound used here (`Probability.Chernoff.eventProb_avg_gt_three_halves_le`)
  is stated at factor `3/2` with the explicit constant `1/10`; since `3/2 · μ ≤ 2μ` for `μ ≥ 0`,
  it implies the factor-two statement with exponent `−μ|S₁|/10`, which is what is used here. Note
  also that the paper's bound `exp(−|S₁|)` drops the mean: the multiplicative Chernoff exponent
  at factor two is `Θ(μ|S₁|) = Θ(ε|S₁|)`, not `Θ(|S₁|)`. `eventProb_BE3_le` carries the bound
  `exp(−(1/10)(ε/2)N₁)`.

## Main definitions

* `taggedCoins`, `taggedCoinsAt` — the index-tagged coin sets `{r | q_i(r) ∈ S_i}` and
  `{r | q(r) = x ∧ q_i(r) ∈ S_i}` of GS §4.2.3, proof of Lemma 4.9.
* `probA`, `probB` — GS's distributions `A_i` and `B_i` (GS, proof of Lemma 4.9), as event
  probabilities; `weightA`, `weightB` are the same two distributions as weight functions
  `Ω → ℝ`, so that `UniqueGames.DKKMS.statDist` applies to them.
* `AbstractedVerifier.restrictedAcceptProb` — the verifier `W_{S₁,S₂}` of GS §4.2.3.
* `AbstractedVerifier.BE1`, `BE2`, `BE3`, `BE4` — the four bad events of the proof of Lemma 4.9 in
  GS.
* `AbstractedVerifier.splitEpsilon` — GS's `ε_{q₁}` from the proof of Claim 4.11, for the `Q'`-split
  first component test.

## Main results

* `AbstractedVerifier.restrictedAcceptProb_eq_one` — **perfect completeness of `W_{S₁,S₂}`**
  (GS §4.2.3), for every `S₁, S₂`.
* `AbstractedVerifier.restrictedAcceptProb_le_six_mul` — **the displayed soundness chain**
  (GS, proof of Lemma 4.9), reconstructed; and
  `AbstractedVerifier.restrictedAcceptProb_le_six_mul_of_not_bad`, the same statement phrased
  directly against `¬BE1 ∧ ¬BE2 ∧ ¬BE3 ∧ ¬BE4`.
* `statDist_weightA_weightB_eq` — **Claim 4.10's identity** (GS, proof of Claim 4.10):
  `SD(A_i, B_i) = ½ Σ_q |Pr_{A_i}[q(r) = q] − 1/|Q||`.
* `statDist_le_of_forall_probA_close` — the last sentence of Claim 4.10 (GS, proof of Claim 4.10):
  if no `q` deviates, the statistical difference is at most `ε`.
* `eventProb_statDist_gt_le_relative` — **Claim 4.10's probabilistic half**, with the corrected
  `ε²N/|Q|` exponent, from the uniform-fiber sampled-average identity and the
  two-sided relative Chernoff bound.
* `AbstractedVerifier.probA_le_avg_splitEpsilon` and
  `AbstractedVerifier.avg_splitEpsilon_eq_eventProb` — the two fiber-decomposition identities
  Claim 4.11 rests on (GS, proof of Claim 4.11).
* `AbstractedVerifier.eventProb_BE3_le` — **Claim 4.11** (GS Claim 4.11 and its proof), the union
  bound over the `|A|^{|Q|}` choices of `P` applied to the multiplicative Chernoff bound.
* `AbstractedVerifier.lemma49` — **Lemma 4.9**, with an explicit positive constant in the sample
  sizes; its proof combines the four tail bounds.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

/-! ## Elementary averaging helpers -/

section AvgHelpers

variable {α : Type*} [Fintype α]

/-- Monotonicity of the uniform average. -/
theorem avg_le_avg' {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : Probability.avg f ≤ Probability.avg g := by
  unfold Probability.avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

/-- Additivity of the uniform average. -/
theorem avg_add' (f g : α → ℝ) : Probability.avg (fun x => f x + g x) = Probability.avg f + Probability.avg g := by
  unfold Probability.avg
  rw [Finset.sum_add_distrib, add_div]

/-- The uniform average of the constant `1` over a nonempty finite type. -/
theorem avg_one' [Nonempty α] : Probability.avg (fun _ : α => (1 : ℝ)) = 1 := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Probability.avg, Finset.sum_const, Finset.card_univ, hcard]

/-- `Probability.eventProb` as a sum of indicators over the cardinality. -/
theorem eventProb_eq_sum_propIndicator_div (E : α → Prop) :
    Probability.eventProb E = (∑ x : α, Probability.propIndicator (E x)) / (Fintype.card α : ℝ) := rfl

/-- Congruence for `Probability.eventProb`. -/
theorem eventProb_congr' {E F : α → Prop} (h : ∀ x, E x ↔ F x) :
    Probability.eventProb E = Probability.eventProb F := by
  have : E = F := funext fun x => propext (h x)
  rw [this]

end AvgHelpers

/-! ## The statistical-distance transfer bound -/

/-- The pointwise inequality behind `sum_propIndicator_mul_sub_le_statDist`. -/
theorem propIndicator_mul_le_half (P : Prop) (d : ℝ) :
    Probability.propIndicator P * d ≤ (|d| + d) / 2 := by
  classical
  by_cases hP : P
  · have h : d ≤ |d| := le_abs_self d
    have hval : Probability.propIndicator P * d = d := by simp [Probability.propIndicator, hP]
    rw [hval]
    linarith
  · have h : 0 ≤ |d| := abs_nonneg d
    have h2 : -|d| ≤ d := neg_abs_le d
    have hval : Probability.propIndicator P * d = 0 := by simp [Probability.propIndicator, hP]
    rw [hval]
    linarith

/-- **The transfer bound for `UniqueGames.DKKMS.statDist`.** If `p` and `q` are two weightings of
a finite type, each of total mass one, then the `q`-probability of an event exceeds its
`p`-probability by at most `SD(p, q)`.

This is the step `Pr_{B_i}[E] ≤ Pr_{A_i}[E] + ε` of the chain in the proof of Lemma 4.9 in GS. -/
theorem sum_propIndicator_mul_sub_le_statDist {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) (E : α → Prop) :
    (∑ x, Probability.propIndicator (E x) * q x) - (∑ x, Probability.propIndicator (E x) * p x)
      ≤ UniqueGames.DKKMS.statDist p q := by
  classical
  have hsub : (∑ x, Probability.propIndicator (E x) * q x) - (∑ x, Probability.propIndicator (E x) * p x)
      = ∑ x, Probability.propIndicator (E x) * (q x - p x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hbound : (∑ x, Probability.propIndicator (E x) * (q x - p x))
      ≤ ∑ x, (|q x - p x| + (q x - p x)) / 2 :=
    Finset.sum_le_sum fun x _ => propIndicator_mul_le_half _ _
  have hsplit : (∑ x, (|q x - p x| + (q x - p x)) / 2)
      = (∑ x, |q x - p x|) / 2 + (∑ x, (q x - p x)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, add_div]
  have hzero : (∑ x, (q x - p x)) = 0 := by
    rw [Finset.sum_sub_distrib, hp, hq, sub_self]
  have habs : (∑ x, |q x - p x|) = ∑ x, |p x - q x| :=
    Finset.sum_congr rfl fun x _ => abs_sub_comm _ _
  rw [hsub]
  refine hbound.trans ?_
  rw [hsplit, hzero, habs]
  simp [UniqueGames.DKKMS.statDist]

/-! ## The index-tagged restricted coin spaces (GS §4.2.3, proof of Lemma 4.9) -/

section Tagged

variable {Ω Q Q' : Type*} [Fintype Ω] [DecidableEq Q] [DecidableEq Q']

/-- **The index-tagged set `{r ∈ Ω | q_i(r) ∈ S_i}`** (GS, proof of Lemma 4.9, the support of
`A_i`).

A tagged coin is a pair of an index `j : Fin N` — telling which of the `N` sampled copies of the
question space the coin is being used for — and a coin `r` with `q_i r = S j`. Tagging keeps the
multiplicities of the sampled family `S`; see the module docstring. -/
abbrev taggedCoins (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') : Type _ :=
  {p : Fin N × Ω // qq p.2 = S p.1}

/-- **The index-tagged set `{r ∈ Ω | q(r) = x ∧ q_i(r) ∈ S_i}`** (GS §4.2.3), the set the
restricted verifier `W_{S₁,S₂}` samples `r_i` from, and the support of `B_i` conditioned on the
question `x`. -/
abbrev taggedCoinsAt (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (x : Q) : Type _ :=
  {p : Fin N × Ω // qmap p.2 = x ∧ qq p.2 = S p.1}

/-- The multiplicity of the coin `r` in the tagged set: the number of sampled copies of `q_i r`
in the family `S`. -/
def tagMult (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (r : Ω) : ℕ :=
  (Finset.univ.filter fun j : Fin N => qq r = S j).card

/-- Sums over the index-tagged coin space, unfolded as a multiplicity-weighted sum over `Ω`. -/
theorem sum_taggedCoins (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (f : Ω → ℝ) :
    (∑ p : taggedCoins qq S, f p.val.2) = ∑ r : Ω, (tagMult qq S r : ℝ) * f r := by
  classical
  rw [← Finset.sum_subtype (s := (Finset.univ : Finset (Fin N × Ω)).filter
      fun p => qq p.2 = S p.1) (p := fun p : Fin N × Ω => qq p.2 = S p.1)
    (fun p => by simp) (fun p => f p.2)]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h : ∀ j : Fin N, (if qq (j, r).2 = S (j, r).1 then f (j, r).2 else 0)
      = (if qq r = S j then f r else 0) := fun _ => rfl
  rw [Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => h j, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The same for the coin space restricted to the fiber `q⁻¹(x)`. -/
theorem sum_taggedCoinsAt (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (x : Q)
    (f : Ω → ℝ) :
    (∑ p : taggedCoinsAt qmap qq S x, f p.val.2)
      = ∑ r ∈ Finset.univ.filter fun r : Ω => qmap r = x, (tagMult qq S r : ℝ) * f r := by
  classical
  rw [← Finset.sum_subtype (s := (Finset.univ : Finset (Fin N × Ω)).filter
      fun p => qmap p.2 = x ∧ qq p.2 = S p.1)
    (p := fun p : Fin N × Ω => qmap p.2 = x ∧ qq p.2 = S p.1)
    (fun p => by simp) (fun p => f p.2)]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hx : qmap r = x
  · simp only [hx, true_and]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  · simp [hx]

/-- Sums over the index-tagged coin space, unfolded as a sum over the *sample index* and the
fibers of `q_i`. This is the form the Claim 4.11 analysis uses; it is where the index tagging
pays off, since a repeated element of `S` contributes its fiber once per copy. -/
theorem sum_taggedCoins_index (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (f : Ω → ℝ) :
    (∑ p : taggedCoins qq S, f p.val.2)
      = ∑ j : Fin N, ∑ r ∈ Finset.univ.filter fun r : Ω => qq r = S j, f r := by
  classical
  rw [← Finset.sum_subtype (s := (Finset.univ : Finset (Fin N × Ω)).filter
      fun p => qq p.2 = S p.1) (p := fun p : Fin N × Ω => qq p.2 = S p.1)
    (fun p => by simp) (fun p => f p.2)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_filter]

/-- The cardinality of the tagged coin space, as a sum of fiber sizes over the sample index. -/
theorem card_taggedCoins_eq_sum (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') :
    Fintype.card (taggedCoins qq S)
      = ∑ j : Fin N, (Finset.univ.filter fun r : Ω => qq r = S j).card := by
  classical
  show Fintype.card {p : Fin N × Ω // qq p.2 = S p.1} = _
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.card_filter]

/-- The cardinality of a tagged coin fiber over `x`, decomposed over sample indices. -/
theorem card_taggedCoinsAt_eq_sum (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ}
    (S : Fin N → Q') (x : Q) :
    Fintype.card (taggedCoinsAt qmap qq S x)
      = ∑ j : Fin N,
          (Finset.univ.filter fun r : Ω => qmap r = x ∧ qq r = S j).card := by
  classical
  show Fintype.card {p : Fin N × Ω // qmap p.2 = x ∧ qq p.2 = S p.1} = _
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.card_filter]

/-- The cardinality of the tagged coin space, as a sum of multiplicities. -/
theorem card_taggedCoins (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') :
    (Fintype.card (taggedCoins qq S) : ℝ) = ∑ r : Ω, (tagMult qq S r : ℝ) := by
  classical
  have h : (Fintype.card (taggedCoins qq S) : ℝ) = ∑ _p : taggedCoins qq S, (1 : ℝ) := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [h, sum_taggedCoins qq S (fun _ => (1 : ℝ))]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- **`|{r | q(r) = x ∧ q_i(r) ∈ S_i}|`**, the normalizing constant of the conditional
distribution the restricted verifier samples from (GS §4.2.3). -/
def fiberTotal (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (x : Q) : ℝ :=
  (Fintype.card (taggedCoinsAt qmap qq S x) : ℝ)

theorem fiberTotal_eq_sum (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (x : Q) :
    fiberTotal qmap qq S x
      = ∑ r ∈ Finset.univ.filter fun r : Ω => qmap r = x, (tagMult qq S r : ℝ) := by
  classical
  have h : fiberTotal qmap qq S x = ∑ _p : taggedCoinsAt qmap qq S x, (1 : ℝ) := by
    simp [fiberTotal, Finset.sum_const, Finset.card_univ]
  rw [h, sum_taggedCoinsAt qmap qq S x (fun _ => (1 : ℝ))]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem fiberTotal_nonneg (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (x : Q) :
    0 ≤ fiberTotal qmap qq S x := Nat.cast_nonneg _

theorem fiberTotal_pos_iff (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (x : Q) :
    0 < fiberTotal qmap qq S x ↔ Nonempty (taggedCoinsAt qmap qq S x) := by
  classical
  rw [fiberTotal]
  constructor
  · intro h
    have : 0 < Fintype.card (taggedCoinsAt qmap qq S x) := by exact_mod_cast h
    exact Fintype.card_pos_iff.mp this
  · intro h
    have : 0 < Fintype.card (taggedCoinsAt qmap qq S x) := Fintype.card_pos_iff.mpr h
    exact_mod_cast this

/-! ### The distributions `A_i` and `B_i` (GS, proof of Lemma 4.9) -/

/-- **GS's distribution `A_i`** (GS, proof of Lemma 4.9), as an event probability: pick `r`
uniformly from the index-tagged set `{r | q_i(r) ∈ S_i}`. -/
def probA (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (E : Ω → Prop) : ℝ :=
  Probability.eventProb (fun p : taggedCoins qq S => E p.val.2)

/-- The conditional stage of `B_i` (and of the restricted verifier `W_{S₁,S₂}`): `r_i` uniform in
the index-tagged set `{r | q(r) = x ∧ q_i(r) ∈ S_i}` (GS §4.2.3, proof of Lemma 4.9). Equals `0`
when that set is empty, since `Probability.eventProb` on an empty type is `0/0 = 0`. -/
def condProbAt (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (x : Q) (E : Ω → Prop) : ℝ :=
  Probability.eventProb (fun p : taggedCoinsAt qmap qq S x => E p.val.2)

/-- **GS's distribution `B_i`** (GS, proof of Lemma 4.9), as an event probability: pick `q ∈ Q`
uniformly, then `r_i` uniformly in `{r | q(r) = q ∧ q_i(r) ∈ S_i}`. -/
def probB [Fintype Q] (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (E : Ω → Prop) : ℝ :=
  Probability.avg fun x : Q => condProbAt qmap qq S x E

theorem probA_nonneg (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (E : Ω → Prop) :
    0 ≤ probA qq S E := Probability.eventProb_nonneg _

theorem probA_le_one (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (E : Ω → Prop) :
    probA qq S E ≤ 1 := Probability.eventProb_le_one _

theorem condProbAt_nonneg (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (x : Q)
    (E : Ω → Prop) : 0 ≤ condProbAt qmap qq S x E := Probability.eventProb_nonneg _

theorem condProbAt_le_one (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (x : Q)
    (E : Ω → Prop) : condProbAt qmap qq S x E ≤ 1 := Probability.eventProb_le_one _

theorem probB_nonneg [Fintype Q] [Nonempty Q] (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ}
    (S : Fin N → Q') (E : Ω → Prop) : 0 ≤ probB qmap qq S E :=
  Probability.avg_nonneg fun _ => condProbAt_nonneg _ _ _ _ _

/-- On the tagged fiber over `x`, only the value of the event on `q⁻¹(x)` matters. -/
theorem condProbAt_congr (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (x : Q)
    {E F : Ω → Prop} (h : ∀ r : Ω, qmap r = x → (E r ↔ F r)) :
    condProbAt qmap qq S x E = condProbAt qmap qq S x F :=
  eventProb_congr' fun p => h p.val.2 p.property.1

/-! ### `A_i` and `B_i` as weight functions on `Ω` -/

/-- **`A_i` as a weight function** `Ω → ℝ` (GS, proof of Lemma 4.9), so that
`UniqueGames.DKKMS.statDist` applies. The weight of `r` is its multiplicity in the tagged set,
normalized. -/
def weightA (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') : Ω → ℝ :=
  fun r => (tagMult qq S r : ℝ) / (Fintype.card (taggedCoins qq S) : ℝ)

/-- **`B_i` as a weight function** `Ω → ℝ` (GS, proof of Lemma 4.9): first the uniform `1/|Q|` on
the question `q(r)`, then the conditional uniform weight inside the restricted fiber. -/
def weightB [Fintype Q] (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') : Ω → ℝ :=
  fun r => (tagMult qq S r : ℝ) / ((Fintype.card Q : ℝ) * fiberTotal qmap qq S (qmap r))

theorem weightA_nonneg (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (r : Ω) :
    0 ≤ weightA qq S r :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem weightB_nonneg [Fintype Q] (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q')
    (r : Ω) : 0 ≤ weightB qmap qq S r :=
  div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (fiberTotal_nonneg qmap qq S (qmap r)))

/-- `Pr_{A_i}[E]` as a weighted sum. -/
theorem probA_eq_sum (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (E : Ω → Prop) :
    probA qq S E = ∑ r : Ω, Probability.propIndicator (E r) * weightA qq S r := by
  classical
  unfold probA weightA
  rw [eventProb_eq_sum_propIndicator_div,
    sum_taggedCoins qq S (fun r => Probability.propIndicator (E r)), Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- `Pr_{B_i}[E]` as a weighted sum: the two-stage sampling process of the proof of Lemma 4.9 in GS,
disintegrated over the fibers of `q`. -/
theorem probB_eq_sum [Fintype Q] (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q')
    (E : Ω → Prop) :
    probB qmap qq S E = ∑ r : Ω, Probability.propIndicator (E r) * weightB qmap qq S r := by
  classical
  have hcond : ∀ x : Q, condProbAt qmap qq S x E
      = ∑ r ∈ Finset.univ.filter fun r : Ω => qmap r = x,
          (tagMult qq S r : ℝ) * Probability.propIndicator (E r) / fiberTotal qmap qq S x := by
    intro x
    unfold condProbAt
    rw [eventProb_eq_sum_propIndicator_div,
      sum_taggedCoinsAt qmap qq S x (fun r => Probability.propIndicator (E r))]
    rw [← Finset.sum_div]
    rfl
  have hsplit : (∑ r : Ω, (tagMult qq S r : ℝ) * Probability.propIndicator (E r)
        / fiberTotal qmap qq S (qmap r))
      = ∑ x : Q, ∑ r ∈ Finset.univ.filter fun r : Ω => qmap r = x,
          (tagMult qq S r : ℝ) * Probability.propIndicator (E r) / fiberTotal qmap qq S x := by
    refine (Finset.sum_fiberwise (s := (Finset.univ : Finset Ω)) (g := fun r : Ω => qmap r)
      (f := fun r : Ω => (tagMult qq S r : ℝ) * Probability.propIndicator (E r)
        / fiberTotal qmap qq S (qmap r))).symm.trans ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_filter] at hr
    rw [hr.2]
  unfold probB Probability.avg
  rw [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => hcond x, ← hsplit, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold weightB
  field_simp

/-- `A_i` is a probability distribution as soon as the tagged set is nonempty. -/
theorem sum_weightA_eq_one (qq : Ω → Q') {N : ℕ} (S : Fin N → Q')
    [Nonempty (taggedCoins qq S)] : ∑ r : Ω, weightA qq S r = 1 := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card (taggedCoins qq S) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold weightA
  rw [← Finset.sum_div, ← card_taggedCoins qq S]
  exact div_self (ne_of_gt hpos)

/-- `B_i` is a probability distribution as soon as no restricted set is empty — the hypothesis
that GS's display in the proof of Lemma 4.9 tacitly assumes. -/
theorem sum_weightB_eq_one [Fintype Q] [Nonempty Q] (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ}
    (S : Fin N → Q') (hne : ∀ x : Q, 0 < fiberTotal qmap qq S x) :
    ∑ r : Ω, weightB qmap qq S r = 1 := by
  classical
  have hQ : (0 : ℝ) < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset Ω)) (g := fun r : Ω => qmap r)
    (f := fun r : Ω => weightB qmap qq S r)]
  have hx : ∀ x : Q, (∑ r ∈ Finset.univ.filter fun r : Ω => qmap r = x, weightB qmap qq S r)
      = 1 / (Fintype.card Q : ℝ) := by
    intro x
    have h : (∑ r ∈ Finset.univ.filter fun r : Ω => qmap r = x, weightB qmap qq S r)
        = (∑ r ∈ Finset.univ.filter fun r : Ω => qmap r = x, (tagMult qq S r : ℝ))
            / ((Fintype.card Q : ℝ) * fiberTotal qmap qq S x) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_filter] at hr
      unfold weightB
      rw [hr.2]
    rw [h, ← fiberTotal_eq_sum]
    rw [div_eq_div_iff (ne_of_gt (mul_pos hQ (hne x))) hQ.ne']
    ring
  rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **The transfer step of the chain** (GS, proof of Lemma 4.9): `Pr_{B_i}[E] ≤ Pr_{A_i}[E] + SD`.
-/
theorem probB_le_probA_add_statDist [Fintype Q] [Nonempty Q] (qmap : Ω → Q) (qq : Ω → Q')
    {N : ℕ} (S : Fin N → Q') [Nonempty (taggedCoins qq S)]
    (hne : ∀ x : Q, 0 < fiberTotal qmap qq S x) (E : Ω → Prop) :
    probB qmap qq S E ≤ probA qq S E + UniqueGames.DKKMS.statDist (weightA qq S) (weightB qmap qq S) := by
  have h := sum_propIndicator_mul_sub_le_statDist (weightA qq S) (weightB qmap qq S)
    (sum_weightA_eq_one qq S) (sum_weightB_eq_one qmap qq S hne) E
  rw [← probA_eq_sum, ← probB_eq_sum] at h
  linarith

end Tagged

/-! ## Claim 4.10: the statistical-distance identity (GS, proof of Claim 4.10) -/

section ClaimFourTen

variable {Ω Q Q' : Type*} [Fintype Ω] [DecidableEq Q] [DecidableEq Q'] [Fintype Q]

/-- The conditional mass `Pr[q(r)=x | q'(r)=y]` of one sampled auxiliary question. This is the
single-coordinate observable whose sampled average is GS's `Pr_{A_i}[q(r)=x]`. -/
def conditionalQuestionMass (qmap : Ω → Q) (qq : Ω → Q') (x : Q) (y : Q') : ℝ :=
  ((Finset.univ.filter fun r : Ω => qmap r = x ∧ qq r = y).card : ℝ) /
    ((Finset.univ.filter fun r : Ω => qq r = y).card : ℝ)

/-- A conditional query mass is a `[0,1]`-valued observable. -/
theorem conditionalQuestionMass_mem_Icc (qmap : Ω → Q) (qq : Ω → Q') (x : Q) (y : Q') :
    conditionalQuestionMass qmap qq x y ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hcard :
      (Finset.univ.filter fun r : Ω => qmap r = x ∧ qq r = y).card ≤
        (Finset.univ.filter fun r : Ω => qq r = y).card := by
    apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr.2
  rcases Nat.eq_zero_or_pos
      ((Finset.univ.filter fun r : Ω => qq r = y).card) with hzero | hpos
  · have hnum : (Finset.univ.filter fun r : Ω => qmap r = x ∧ qq r = y).card = 0 :=
      Nat.eq_zero_of_le_zero (hcard.trans_eq hzero)
    simp [conditionalQuestionMass, hzero, hnum]
  · constructor
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · unfold conditionalQuestionMass
      rw [div_le_one (by exact_mod_cast hpos)]
      exact_mod_cast hcard

/-- Uniformity of a finite map is equivalent here to equality of all its fiber cardinalities. -/
theorem filterCard_eq_of_uniform [Fintype Q'] [Nonempty Ω]
    (qq : Ω → Q') (huniform : ∀ y : Q',
      Probability.eventProb (fun r : Ω => qq r = y) = 1 / (Fintype.card Q' : ℝ))
    (y y' : Q') :
    (Finset.univ.filter fun r : Ω => qq r = y).card =
      (Finset.univ.filter fun r : Ω => qq r = y').card := by
  classical
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 := huniform y
  have h2 := huniform y'
  rw [eventProb_eq_card_filter_div] at h1 h2
  have hcast :
      (((Finset.univ.filter fun r : Ω => qq r = y).card : ℕ) : ℝ) =
        (((Finset.univ.filter fun r : Ω => qq r = y').card : ℕ) : ℝ) := by
    apply (div_left_inj' hcard).mp
    rw [h1, h2]
  exact_mod_cast hcast

/-- `Pr_{A_i}[q(r) = x]` is the fiber total over the tagged cardinality. -/
theorem probA_q_eq (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (x : Q) :
    probA qq S (fun r => qmap r = x)
      = fiberTotal qmap qq S x / (Fintype.card (taggedCoins qq S) : ℝ) := by
  classical
  rw [probA_eq_sum]
  unfold weightA
  rw [fiberTotal_eq_sum, Finset.sum_div, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : qmap r = x <;> simp [Probability.propIndicator, h]

/-- **Claim 4.10's sampling identity.** When the auxiliary query `q'` is uniform, the
`A_i`-marginal of a fixed main question is exactly the sampled average of the conditional masses
`Pr[q(r)=x | q'(r)=S(j)]`. -/
theorem probA_q_eq_avg_conditionalQuestionMass [Fintype Q'] [Nonempty Q'] [Nonempty Ω]
    (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (x : Q)
    (huniform : ∀ y : Q',
      Probability.eventProb (fun r : Ω => qq r = y) = 1 / (Fintype.card Q' : ℝ)) :
    probA qq S (fun r => qmap r = x)
      = Probability.avg (fun j : Fin N => conditionalQuestionMass qmap qq x (S j)) := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Q'›
  set k : ℕ := (Finset.univ.filter fun r : Ω => qq r = y₀).card with hk
  have hfiber : ∀ y : Q', (Finset.univ.filter fun r : Ω => qq r = y).card = k := by
    intro y
    rw [hk]
    exact filterCard_eq_of_uniform qq huniform y y₀
  obtain ⟨r₀⟩ := ‹Nonempty Ω›
  have hkpos : 0 < k := by
    rw [← hfiber (qq r₀)]
    apply Finset.card_pos.mpr
    exact ⟨r₀, by simp⟩
  have hnum : fiberTotal qmap qq S x =
      ∑ j : Fin N,
        ((Finset.univ.filter fun r : Ω => qmap r = x ∧ qq r = S j).card : ℝ) := by
    unfold fiberTotal
    rw [card_taggedCoinsAt_eq_sum]
    push_cast
    rfl
  have hden : (Fintype.card (taggedCoins qq S) : ℝ) = (N : ℝ) * (k : ℝ) := by
    rw [card_taggedCoins_eq_sum]
    push_cast
    rw [Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) =>
      congrArg (Nat.cast : ℕ → ℝ) (hfiber (S j))]
    simp [Finset.sum_const, Finset.card_univ]
  have hcond : ∀ y : Q', conditionalQuestionMass qmap qq x y =
      ((Finset.univ.filter fun r : Ω => qmap r = x ∧ qq r = y).card : ℝ) / (k : ℝ) := by
    intro y
    unfold conditionalQuestionMass
    rw [hfiber y]
  rw [probA_q_eq, hnum, hden]
  unfold Probability.avg
  rw [Fintype.card_fin, Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hcond (S j),
    ← Finset.sum_div]
  rw [div_div, mul_comm (k : ℝ) (N : ℝ)]

/-- Under the paper's uniformity hypotheses, the mean of the conditional query-mass observable is
exactly `1 / |Q|`. -/
theorem avg_conditionalQuestionMass_eq_inv_card [Fintype Q'] [Nonempty Q'] [Nonempty Ω]
    (qmap : Ω → Q) (qq : Ω → Q') (x : Q)
    (huniformQ : ∀ z : Q,
      Probability.eventProb (fun r : Ω => qmap r = z) = 1 / (Fintype.card Q : ℝ))
    (huniformQ' : ∀ y : Q',
      Probability.eventProb (fun r : Ω => qq r = y) = 1 / (Fintype.card Q' : ℝ)) :
    Probability.avg (conditionalQuestionMass qmap qq x) = 1 / (Fintype.card Q : ℝ) := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Q'›
  set k : ℕ := (Finset.univ.filter fun r : Ω => qq r = y₀).card with hk
  have hfiber : ∀ y : Q', (Finset.univ.filter fun r : Ω => qq r = y).card = k := by
    intro y
    rw [hk]
    exact filterCard_eq_of_uniform qq huniformQ' y y₀
  have hsumFiber :
      (∑ y : Q', (Finset.univ.filter fun r : Ω => qq r = y).card) = Fintype.card Ω := by
    rw [← Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset Ω))
      (f := qq) (t := (Finset.univ : Finset Q')) (fun r _ => Finset.mem_univ (qq r))]
    simp
  have hkQ' : (k : ℝ) * (Fintype.card Q' : ℝ) = (Fintype.card Ω : ℝ) := by
    rw [← hsumFiber, Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => hfiber y]
    simp [Finset.sum_const, Finset.card_univ, mul_comm]
  have hsumJoint :
      (∑ y : Q',
        (Finset.univ.filter fun r : Ω => qmap r = x ∧ qq r = y).card) =
          (Finset.univ.filter fun r : Ω => qmap r = x).card := by
    calc
      (∑ y : Q',
          (Finset.univ.filter fun r : Ω => qmap r = x ∧ qq r = y).card) =
          ∑ y : Q',
            ((Finset.univ.filter fun r : Ω => qmap r = x).filter fun r => qq r = y).card := by
              refine Finset.sum_congr rfl fun y _ => ?_
              congr 1
              ext r
              simp
      _ = (Finset.univ.filter fun r : Ω => qmap r = x).card := by
        rw [← Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ.filter fun r : Ω => qmap r = x)) (f := qq)
          (t := (Finset.univ : Finset Q')) (fun r _ => Finset.mem_univ (qq r))]
  have hsumJointR :
      (∑ y : Q',
        ((Finset.univ.filter fun r : Ω => qmap r = x ∧ qq r = y).card : ℝ)) =
          ((Finset.univ.filter fun r : Ω => qmap r = x).card : ℝ) := by
    exact_mod_cast hsumJoint
  have hcond : ∀ y : Q', conditionalQuestionMass qmap qq x y =
      ((Finset.univ.filter fun r : Ω => qmap r = x ∧ qq r = y).card : ℝ) / (k : ℝ) := by
    intro y
    unfold conditionalQuestionMass
    rw [hfiber y]
  have hq := huniformQ x
  rw [eventProb_eq_card_filter_div] at hq
  unfold Probability.avg
  rw [Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => hcond y, ← Finset.sum_div,
    hsumJointR, div_div, hkQ']
  exact hq

/-- The fiberwise contribution to `∑_r |A_i(r) − B_i(r)|` (GS, proof of Claim 4.10). -/
theorem sum_abs_weight_sub_fiber (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (S : Fin N → Q') (x : Q)
    (hQ : (0 : ℝ) < (Fintype.card Q : ℝ)) (hx : 0 < fiberTotal qmap qq S x) :
    (∑ r ∈ Finset.univ.filter fun r : Ω => qmap r = x,
        |weightA qq S r - weightB qmap qq S r|)
      = |fiberTotal qmap qq S x / (Fintype.card (taggedCoins qq S) : ℝ)
          - 1 / (Fintype.card Q : ℝ)| := by
  classical
  set C : ℝ := (Fintype.card (taggedCoins qq S) : ℝ) with hC
  set T : ℝ := fiberTotal qmap qq S x with hT
  set c : ℝ := 1 / C - 1 / ((Fintype.card Q : ℝ) * T) with hc
  have hterm : ∀ r ∈ Finset.univ.filter fun r : Ω => qmap r = x,
      |weightA qq S r - weightB qmap qq S r| = (tagMult qq S r : ℝ) * |c| := by
    intro r hr
    simp only [Finset.mem_filter] at hr
    unfold weightA weightB
    rw [hr.2, ← hC, ← hT, div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (tagMult qq S r))]
    congr 1
    rw [hc]
    simp [div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← fiberTotal_eq_sum, ← hT]
  have habs : T * |c| = |T * c| := by rw [abs_mul, abs_of_nonneg (le_of_lt hx)]
  have hTQ : T / ((Fintype.card Q : ℝ) * T) = 1 / (Fintype.card Q : ℝ) := by
    rw [div_eq_div_iff (ne_of_gt (mul_pos hQ hx)) hQ.ne']
    ring
  rw [habs]
  congr 1
  rw [hc, mul_sub, mul_one_div, mul_one_div, hTQ]

/-- **Claim 4.10's identity** (GS, proof of Claim 4.10): the statistical difference between `A_i`
and `B_i` equals `½ Σ_q |Pr_{A_i}[q(r) = q] − 1/|Q||`.

This is a plain fiber decomposition: `B_i` reweights each fiber of `q` to mass exactly `1/|Q|`
while preserving the *shape* of `A_i` inside the fiber, so all of the discrepancy lives in the
`q`-marginal. -/
theorem statDist_weightA_weightB_eq [Nonempty Q] (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ}
    (S : Fin N → Q') (hne : ∀ x : Q, 0 < fiberTotal qmap qq S x) :
    UniqueGames.DKKMS.statDist (weightA qq S) (weightB qmap qq S)
      = (1 / 2) * ∑ x : Q, |probA qq S (fun r => qmap r = x) - 1 / (Fintype.card Q : ℝ)| := by
  classical
  have hQ : (0 : ℝ) < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold UniqueGames.DKKMS.statDist
  rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset Ω)) (g := fun r : Ω => qmap r)
    (f := fun r : Ω => |weightA qq S r - weightB qmap qq S r|)]
  rw [Finset.sum_congr rfl fun x _ => sum_abs_weight_sub_fiber qmap qq S x hQ (hne x)]
  rw [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => congrArg abs
    (congrArg (fun t => t - 1 / (Fintype.card Q : ℝ)) (probA_q_eq qmap qq S x).symm)]
  ring

/-- **The last sentence of Claim 4.10** (GS, proof of Claim 4.10, in its corrected form — see the
module docstring): if no question `q` has `Pr_{A_i}[q(r) = q]` outside `(1 ± ε)/|Q|`, then the
statistical difference between `A_i` and `B_i` is at most `ε`. -/
theorem statDist_le_of_forall_probA_close [Nonempty Q] (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ}
    (S : Fin N → Q') (hne : ∀ x : Q, 0 < fiberTotal qmap qq S x) {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ x : Q, |probA qq S (fun r => qmap r = x) - 1 / (Fintype.card Q : ℝ)|
      ≤ ε / (Fintype.card Q : ℝ)) :
    UniqueGames.DKKMS.statDist (weightA qq S) (weightB qmap qq S) ≤ ε := by
  classical
  have hQ : (0 : ℝ) < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [statDist_weightA_weightB_eq qmap qq S hne]
  have hsum : (∑ x : Q, |probA qq S (fun r => qmap r = x) - 1 / (Fintype.card Q : ℝ)|)
      ≤ ∑ _x : Q, ε / (Fintype.card Q : ℝ) := Finset.sum_le_sum fun x _ => hclose x
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hval : (Fintype.card Q : ℝ) * (ε / (Fintype.card Q : ℝ)) = ε := by
    field_simp
  rw [hval] at hsum
  linarith

/-- The union bound in Claim 4.10: the probability that some main-question marginal
`Pr_{A_i}[q(r) = x]` deviates from `1/|Q|` by more than `δ/|Q|` is at most
`|Q| · 2·exp(−δ²N/(4|Q|))`. -/
theorem eventProb_exists_probA_deviation_le_relative [Nonempty Q] [Fintype Q'] [Nonempty Q']
    [Nonempty Ω] (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (hN : 0 < N) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (huniformQ : ∀ x : Q,
      Probability.eventProb (fun r : Ω => qmap r = x) = 1 / (Fintype.card Q : ℝ))
    (huniformQ' : ∀ y : Q',
      Probability.eventProb (fun r : Ω => qq r = y) = 1 / (Fintype.card Q' : ℝ)) :
    Probability.eventProb (fun S : Fin N → Q' => ∃ x : Q,
        δ / (Fintype.card Q : ℝ) <
          |probA qq S (fun r => qmap r = x) - 1 / (Fintype.card Q : ℝ)|)
      ≤ (Fintype.card Q : ℝ) *
          (2 * Real.exp (-(δ ^ (2 : ℕ) * (1 / (Fintype.card Q : ℝ)) * (N : ℝ) / 4))) := by
  classical
  calc
    Probability.eventProb (fun S : Fin N → Q' => ∃ x : Q,
        δ / (Fintype.card Q : ℝ) <
          |probA qq S (fun r => qmap r = x) - 1 / (Fintype.card Q : ℝ)|)
        ≤ ∑ x : Q, Probability.eventProb (fun S : Fin N → Q' =>
            δ / (Fintype.card Q : ℝ) <
              |probA qq S (fun r => qmap r = x) - 1 / (Fintype.card Q : ℝ)|) :=
          Probability.eventProb_exists_le_sum _
    _ ≤ ∑ _x : Q,
        2 * Real.exp (-(δ ^ (2 : ℕ) * (1 / (Fintype.card Q : ℝ)) * (N : ℝ) / 4)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have htail := Probability.Chernoff.eventProb_sampledAvg_abs_sub_gt_le_relative
        (Q := Q') hN (conditionalQuestionMass qmap qq x)
        (conditionalQuestionMass_mem_Icc qmap qq x) hδ hδ1
        (avg_conditionalQuestionMass_eq_inv_card qmap qq x huniformQ huniformQ')
      have hevent :
          Probability.eventProb (fun S : Fin N → Q' =>
            δ / (Fintype.card Q : ℝ) <
              |probA qq S (fun r => qmap r = x) - 1 / (Fintype.card Q : ℝ)|) =
          Probability.eventProb (fun S : Fin N → Q' =>
            δ * (1 / (Fintype.card Q : ℝ)) <
              |Probability.avg (fun i : Fin N => conditionalQuestionMass qmap qq x (S i)) -
                1 / (Fintype.card Q : ℝ)|) := by
        apply eventProb_congr'
        intro S
        rw [probA_q_eq_avg_conditionalQuestionMass qmap qq S x huniformQ']
        ring_nf
      rw [hevent]
      exact htail
    _ = (Fintype.card Q : ℝ) *
          (2 * Real.exp (-(δ ^ (2 : ℕ) * (1 / (Fintype.card Q : ℝ)) * (N : ℝ) / 4))) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Claim 4.10's concentration estimate.** For a relative tolerance `0 < δ < 1`, the
statistical distance between `A_i` and `B_i` exceeds `δ` with probability at most a union of
`|Q|` multiplicative-Chernoff tails. The exponent is linear in `N / |Q|`, as required by the
paper's `O(|Q| log |Q|)` sample size. -/
theorem eventProb_statDist_gt_le_relative [Nonempty Q] [Fintype Q'] [Nonempty Q'] [Nonempty Ω]
    (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ} (hN : 0 < N) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (huniformQ : ∀ x : Q,
      Probability.eventProb (fun r : Ω => qmap r = x) = 1 / (Fintype.card Q : ℝ))
    (huniformQ' : ∀ y : Q',
      Probability.eventProb (fun r : Ω => qq r = y) = 1 / (Fintype.card Q' : ℝ)) :
    Probability.eventProb (fun S : Fin N → Q' =>
        δ < UniqueGames.DKKMS.statDist (weightA qq S) (weightB qmap qq S))
      ≤ (Fintype.card Q : ℝ) *
          (2 * Real.exp (-(δ ^ (2 : ℕ) * (1 / (Fintype.card Q : ℝ)) * (N : ℝ) / 4))) := by
  classical
  have hQ : (0 : ℝ) < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos
  have hbad : ∀ S : Fin N → Q',
      δ < UniqueGames.DKKMS.statDist (weightA qq S) (weightB qmap qq S) →
        ∃ x : Q,
          δ / (Fintype.card Q : ℝ) <
            |probA qq S (fun r => qmap r = x) - 1 / (Fintype.card Q : ℝ)| := by
    intro S hS
    by_contra hnone
    push Not at hnone
    have hne : ∀ x : Q, 0 < fiberTotal qmap qq S x := by
      intro x
      have hprob : 0 < probA qq S (fun r => qmap r = x) := by
        have habsLower := neg_abs_le
          (probA qq S (fun r => qmap r = x) - 1 / (Fintype.card Q : ℝ))
        have hgap : 0 < (1 - δ) / (Fintype.card Q : ℝ) := div_pos (by linarith) hQ
        have hrewrite :
            1 / (Fintype.card Q : ℝ) - δ / (Fintype.card Q : ℝ) =
              (1 - δ) / (Fintype.card Q : ℝ) := by ring
        linarith [hnone x]
      rw [probA_q_eq qmap qq S x] at hprob
      rcases (div_pos_iff.mp hprob) with hpos | hneg
      · exact hpos.1
      · exact False.elim ((not_lt_of_ge (fiberTotal_nonneg qmap qq S x)) hneg.1)
    have hsd := statDist_le_of_forall_probA_close qmap qq S hne (le_of_lt hδ) hnone
    linarith
  calc
    Probability.eventProb (fun S : Fin N → Q' =>
        δ < UniqueGames.DKKMS.statDist (weightA qq S) (weightB qmap qq S))
        ≤ Probability.eventProb (fun S : Fin N → Q' => ∃ x : Q,
            δ / (Fintype.card Q : ℝ) <
              |probA qq S (fun r => qmap r = x) - 1 / (Fintype.card Q : ℝ)|) :=
          Probability.eventProb_mono hbad
    _ ≤ (Fintype.card Q : ℝ) *
          (2 * Real.exp (-(δ ^ (2 : ℕ) * (1 / (Fintype.card Q : ℝ)) * (N : ℝ) / 4))) :=
      eventProb_exists_probA_deviation_le_relative qmap qq hN hδ (le_of_lt hδ1)
        huniformQ huniformQ'

/-- If every sampled main-question marginal is relatively close and `δ < 1`, then every
restricted fiber is nonempty, the whole tagged coin space is nonempty, and Claim 4.10 gives
statistical distance at most `δ`. -/
theorem consequences_of_forall_probA_close [Nonempty Q] (qmap : Ω → Q) (qq : Ω → Q')
    {N : ℕ} (S : Fin N → Q') {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hclose : ∀ x : Q,
      |probA qq S (fun r => qmap r = x) - 1 / (Fintype.card Q : ℝ)|
        ≤ δ / (Fintype.card Q : ℝ)) :
    (∀ x : Q, Nonempty (taggedCoinsAt qmap qq S x)) ∧
      Nonempty (taggedCoins qq S) ∧
        UniqueGames.DKKMS.statDist (weightA qq S) (weightB qmap qq S) ≤ δ := by
  classical
  have hQ : (0 : ℝ) < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos
  have hne : ∀ x : Q, 0 < fiberTotal qmap qq S x := by
    intro x
    have hprob : 0 < probA qq S (fun r => qmap r = x) := by
      have habsLower := neg_abs_le
        (probA qq S (fun r => qmap r = x) - 1 / (Fintype.card Q : ℝ))
      have hgap : 0 < (1 - δ) / (Fintype.card Q : ℝ) := div_pos (by linarith) hQ
      have hrewrite :
          1 / (Fintype.card Q : ℝ) - δ / (Fintype.card Q : ℝ) =
            (1 - δ) / (Fintype.card Q : ℝ) := by ring
      linarith [hclose x]
    rw [probA_q_eq qmap qq S x] at hprob
    rcases (div_pos_iff.mp hprob) with hpos | hneg
    · exact hpos.1
    · exact False.elim ((not_lt_of_ge (fiberTotal_nonneg qmap qq S x)) hneg.1)
  have hAt : ∀ x : Q, Nonempty (taggedCoinsAt qmap qq S x) :=
    fun x => (fiberTotal_pos_iff qmap qq S x).mp (hne x)
  obtain ⟨x₀⟩ := ‹Nonempty Q›
  obtain ⟨p⟩ := hAt x₀
  have htagged : Nonempty (taggedCoins qq S) :=
    ⟨⟨p.val, p.property.2⟩⟩
  exact ⟨hAt, htagged, statDist_le_of_forall_probA_close qmap qq S hne hδ hclose⟩

end ClaimFourTen

/-! ## The restricted verifier `W_{S₁,S₂}` (GS §4.2.3) -/

namespace AbstractedVerifier

variable {Q Q₁ Q₂ A A₁ A₂ Ω : Type*} [Fintype Ω] [DecidableEq Q] [DecidableEq Q₁]
  [DecidableEq Q₂]

/-- **The conditional acceptance probability of one component of `W_{S₁,S₂}`**
(GS §4.2.3), including GS's clause "if either of the sets is empty, then the verifier
simply accepts": the value is `1` on an empty restricted set. -/
def condAcceptAt {Q' : Type*} [DecidableEq Q'] (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ}
    (S : Fin N → Q') (x : Q) (E : Ω → Prop) : ℝ := by
  classical
  exact if Nonempty (taggedCoinsAt qmap qq S x) then condProbAt qmap qq S x E else 1

theorem condAcceptAt_of_nonempty {Q' : Type*} [DecidableEq Q'] (qmap : Ω → Q) (qq : Ω → Q')
    {N : ℕ} (S : Fin N → Q') (x : Q) (E : Ω → Prop) (h : Nonempty (taggedCoinsAt qmap qq S x)) :
    condAcceptAt qmap qq S x E = condProbAt qmap qq S x E := by
  classical
  simp [condAcceptAt, h]

theorem condAcceptAt_nonneg {Q' : Type*} [DecidableEq Q'] (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ}
    (S : Fin N → Q') (x : Q) (E : Ω → Prop) : 0 ≤ condAcceptAt qmap qq S x E := by
  classical
  unfold condAcceptAt
  split
  · exact condProbAt_nonneg _ _ _ _ _
  · norm_num

theorem condAcceptAt_le_one {Q' : Type*} [DecidableEq Q'] (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ}
    (S : Fin N → Q') (x : Q) (E : Ω → Prop) : condAcceptAt qmap qq S x E ≤ 1 := by
  classical
  unfold condAcceptAt
  split
  · exact condProbAt_le_one _ _ _ _ _
  · norm_num

/-- `condAcceptAt` of a surely-true event is `1`. -/
theorem condAcceptAt_eq_one {Q' : Type*} [DecidableEq Q'] (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ}
    (S : Fin N → Q') (x : Q) (E : Ω → Prop) (hE : ∀ r : Ω, E r) :
    condAcceptAt qmap qq S x E = 1 := by
  classical
  unfold condAcceptAt
  split
  · rename_i h
    have := h
    exact (eventProb_eq_one_iff (fun p : taggedCoinsAt qmap qq S x => E p.val.2)).mpr
      fun p => hE p.val.2
  · rfl

variable [Fintype Q]

/-- **`W_{S₁,S₂}`'s acceptance probability** (GS §4.2.3): pick `q ∈ Q` uniformly, then
`r₁` and `r₂` independently from the two restricted sets (accepting outright when a set is
empty), and accept iff `V₁(r₁, P(q), P₁(q₁(r₁))) ∧ V₂(r₂, P(q), P₂(q₂(r₂)))`.

Conditioned on `q = x` the two coins are independent, so the conditional acceptance probability
is the *product* of the two component probabilities; averaging over `x` gives the acceptance
probability. This is exactly GS's process. -/
def restrictedAcceptProb (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) : ℝ :=
  Probability.avg fun x : Q =>
    condAcceptAt V.q V.q₁ S₁ x (fun r => V.V₁ r (P x) (P₁ (V.q₁ r)))
      * condAcceptAt V.q V.q₂ S₂ x (fun r => V.V₂ r (P x) (P₂ (V.q₂ r)))

/-! ### Perfect completeness (GS §4.2.3) -/

/-- **Perfect completeness of `W_{S₁,S₂}`** (GS §4.2.3, "As usual it is clear that the
verifier `W_{S₁,S₂}` has perfect completeness (for every `S₁` and `S₂`)"): a strategy triple that
makes the original verifier accept on every coin makes `W_{S₁,S₂}` accept with probability one,
for every choice of the sampled families. -/
theorem restrictedAcceptProb_eq_one [Nonempty Q] {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω}
    [Fintype Q₁] [Fintype Q₂] {ε : ℝ} (hV : V.Properties ε) {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁)
    (S₂ : Fin N₂ → Q₂) (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂)
    (hacc : ∀ r : Ω, V.accept r (P (V.q r)) (P₁ (V.q₁ r)) (P₂ (V.q₂ r))) :
    V.restrictedAcceptProb S₁ S₂ P P₁ P₂ = 1 := by
  classical
  have hpt : ∀ x : Q,
      condAcceptAt V.q V.q₁ S₁ x (fun r => V.V₁ r (P x) (P₁ (V.q₁ r)))
        * condAcceptAt V.q V.q₂ S₂ x (fun r => V.V₂ r (P x) (P₂ (V.q₂ r))) = 1 := by
    intro x
    have h1 : condAcceptAt V.q V.q₁ S₁ x (fun r => V.V₁ r (P x) (P₁ (V.q₁ r))) = 1 := by
      classical
      unfold condAcceptAt
      split
      · rename_i h
        have := h
        refine (eventProb_eq_one_iff
          (fun p : taggedCoinsAt V.q V.q₁ S₁ x => V.V₁ p.val.2 (P x) (P₁ (V.q₁ p.val.2)))).mpr ?_
        intro p
        have hq : V.q p.val.2 = x := p.property.1
        have := ((hV.decomposes _ _ _ _).mp (hacc p.val.2)).1
        rwa [hq] at this
      · rfl
    have h2 : condAcceptAt V.q V.q₂ S₂ x (fun r => V.V₂ r (P x) (P₂ (V.q₂ r))) = 1 := by
      classical
      unfold condAcceptAt
      split
      · rename_i h
        have := h
        refine (eventProb_eq_one_iff
          (fun p : taggedCoinsAt V.q V.q₂ S₂ x => V.V₂ p.val.2 (P x) (P₂ (V.q₂ p.val.2)))).mpr ?_
        intro p
        have hq : V.q p.val.2 = x := p.property.1
        have := ((hV.decomposes _ _ _ _).mp (hacc p.val.2)).2
        rwa [hq] at this
      · rfl
    rw [h1, h2, one_mul]
  have hfun : (fun x : Q =>
      condAcceptAt V.q V.q₁ S₁ x (fun r => V.V₁ r (P x) (P₁ (V.q₁ r)))
        * condAcceptAt V.q V.q₂ S₂ x (fun r => V.V₂ r (P x) (P₂ (V.q₂ r))))
      = fun _ : Q => (1 : ℝ) := funext hpt
  unfold restrictedAcceptProb
  rw [hfun]
  exact avg_one'

/-! ### The bad events `BE1`–`BE4` (GS, proof of Lemma 4.9) -/

/-- **`BE1`** (GS, proof of Lemma 4.9): the statistical difference between `A₁` and `B₁` exceeds
`ε`. -/
def BE1 (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ : ℕ} (S₁ : Fin N₁ → Q₁) (ε : ℝ) : Prop :=
  ε < UniqueGames.DKKMS.statDist (weightA V.q₁ S₁) (weightB V.q V.q₁ S₁)

/-- **`BE2`** (GS, proof of Lemma 4.9): the statistical difference between `A₂` and `B₂` exceeds
`ε`. -/
def BE2 (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₂ : ℕ} (S₂ : Fin N₂ → Q₂) (ε : ℝ) : Prop :=
  ε < UniqueGames.DKKMS.statDist (weightA V.q₂ S₂) (weightB V.q V.q₂ S₂)

/-- **`BE3`** (GS, proof of Lemma 4.9): there are `P, P₁` whose `Q'`-side first-component
acceptance under `A₁` exceeds `2ε`. The set `Q'` is supplied by the caller (GS take
`Q' = Q'_P` from property (4); see the module docstring). -/
def BE3 (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ : ℕ} (S₁ : Fin N₁ → Q₁)
    (split : (Q → A) → Set Q) (ε : ℝ) : Prop :=
  ∃ (P : Q → A) (P₁ : Q₁ → A₁),
    2 * ε < probA V.q₁ S₁ (fun r => V.q r ∈ split P ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r)))

/-- **`BE4`** (GS, proof of Lemma 4.9), the mirror image of `BE3` for the second component. -/
def BE4 (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₂ : ℕ} (S₂ : Fin N₂ → Q₂)
    (split : (Q → A) → Set Q) (ε : ℝ) : Prop :=
  ∃ (P : Q → A) (P₂ : Q₂ → A₂),
    2 * ε < probA V.q₂ S₂ (fun r => V.q r ∉ split P ∧ V.V₂ r (P (V.q r)) (P₂ (V.q₂ r)))

/-! ### The soundness chain (GS, proof of Lemma 4.9) -/

section Chain

variable {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {N₁ N₂ : ℕ}

/-- The pointwise step of the chain's first inequality (GS, proof of Lemma 4.9): conditioned on the
question `x`, the product of the two component acceptance probabilities is bounded by the
`Q'`-side term at `x`, according to whether `x ∈ Q'`.

This is the analogue of `stageOneAccept_imp` for the restricted verifier; the case split is on
whether the common question lies in `Q'`. -/
theorem condAccept_mul_le (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (P : Q → A) (P₁ : Q₁ → A₁)
    (P₂ : Q₂ → A₂) (Q' : Set Q) (x : Q)
    (h1 : Nonempty (taggedCoinsAt V.q V.q₁ S₁ x)) (h2 : Nonempty (taggedCoinsAt V.q V.q₂ S₂ x)) :
    condAcceptAt V.q V.q₁ S₁ x (fun r => V.V₁ r (P x) (P₁ (V.q₁ r)))
        * condAcceptAt V.q V.q₂ S₂ x (fun r => V.V₂ r (P x) (P₂ (V.q₂ r)))
      ≤ condProbAt V.q V.q₁ S₁ x (fun r => V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r)))
          + condProbAt V.q V.q₂ S₂ x (fun r => V.q r ∉ Q' ∧ V.V₂ r (P (V.q r)) (P₂ (V.q₂ r))) := by
  classical
  rw [condAcceptAt_of_nonempty _ _ _ _ _ h1, condAcceptAt_of_nonempty _ _ _ _ _ h2]
  set a := condProbAt V.q V.q₁ S₁ x (fun r => V.V₁ r (P x) (P₁ (V.q₁ r))) with ha
  set b := condProbAt V.q V.q₂ S₂ x (fun r => V.V₂ r (P x) (P₂ (V.q₂ r))) with hb
  have ha0 : 0 ≤ a := condProbAt_nonneg _ _ _ _ _
  have hb0 : 0 ≤ b := condProbAt_nonneg _ _ _ _ _
  have ha1 : a ≤ 1 := condProbAt_le_one _ _ _ _ _
  have hb1 : b ≤ 1 := condProbAt_le_one _ _ _ _ _
  have hc0 := condProbAt_nonneg V.q V.q₁ S₁ x
    (fun r => V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r)))
  have hd0 := condProbAt_nonneg V.q V.q₂ S₂ x
    (fun r => V.q r ∉ Q' ∧ V.V₂ r (P (V.q r)) (P₂ (V.q₂ r)))
  by_cases hx : x ∈ Q'
  · have hcong : condProbAt V.q V.q₁ S₁ x
        (fun r => V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r))) = a := by
      rw [ha]
      refine condProbAt_congr _ _ _ _ ?_
      intro r hr
      rw [hr]
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    rw [hcong]
    nlinarith
  · have hcong : condProbAt V.q V.q₂ S₂ x
        (fun r => V.q r ∉ Q' ∧ V.V₂ r (P (V.q r)) (P₂ (V.q₂ r))) = b := by
      rw [hb]
      refine condProbAt_congr _ _ _ _ ?_
      intro r hr
      rw [hr]
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    rw [hcong]
    nlinarith

/-- **The first inequality of the chain** (GS, proof of Lemma 4.9): the acceptance probability of
`W_{S₁,S₂}` is bounded by the sum of the two `Q'`-split `B_i`-probabilities. -/
theorem restrictedAcceptProb_le_probB_add (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (P : Q → A)
    (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) (Q' : Set Q)
    (hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ S₁ x))
    (hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ S₂ x)) :
    V.restrictedAcceptProb S₁ S₂ P P₁ P₂
      ≤ probB V.q V.q₁ S₁ (fun r => V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r)))
        + probB V.q V.q₂ S₂ (fun r => V.q r ∉ Q' ∧ V.V₂ r (P (V.q r)) (P₂ (V.q₂ r))) := by
  unfold restrictedAcceptProb probB
  rw [← avg_add']
  exact avg_le_avg' fun x => condAccept_mul_le S₁ S₂ P P₁ P₂ Q' x (hne₁ x) (hne₂ x)

/-- **"No bad event ⇒ soundness at most `6ε`"** (GS, proof of Lemma 4.9).

The paper's display is truncated: its last two lines have empty right-hand sides, so `6ε` is not
derivable from the printed text (see the module docstring). The chain reconstructed and proved
here is

```
Pr[W_{S₁,S₂} accepts]  ≤  Pr_{B₁}[·] + Pr_{B₂}[·]                       (the Q' split)
                       ≤  (Pr_{A₁}[·] + ε) + (Pr_{A₂}[·] + ε)           (¬BE1, ¬BE2)
                       ≤  (2ε + ε) + (2ε + ε)  =  6ε.                   (¬BE3, ¬BE4)
``` -/
theorem restrictedAcceptProb_le_six_mul [Nonempty Q] (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) (Q' : Set Q) {ε : ℝ}
    [Nonempty (taggedCoins V.q₁ S₁)] [Nonempty (taggedCoins V.q₂ S₂)]
    (hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ S₁ x))
    (hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ S₂ x))
    (hBE1 : UniqueGames.DKKMS.statDist (weightA V.q₁ S₁) (weightB V.q V.q₁ S₁) ≤ ε)
    (hBE2 : UniqueGames.DKKMS.statDist (weightA V.q₂ S₂) (weightB V.q V.q₂ S₂) ≤ ε)
    (hBE3 : probA V.q₁ S₁ (fun r => V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r))) ≤ 2 * ε)
    (hBE4 : probA V.q₂ S₂ (fun r => V.q r ∉ Q' ∧ V.V₂ r (P (V.q r)) (P₂ (V.q₂ r))) ≤ 2 * ε) :
    V.restrictedAcceptProb S₁ S₂ P P₁ P₂ ≤ 6 * ε := by
  have hfib₁ : ∀ x : Q, 0 < fiberTotal V.q V.q₁ S₁ x :=
    fun x => (fiberTotal_pos_iff _ _ _ _).mpr (hne₁ x)
  have hfib₂ : ∀ x : Q, 0 < fiberTotal V.q V.q₂ S₂ x :=
    fun x => (fiberTotal_pos_iff _ _ _ _).mpr (hne₂ x)
  have hstep1 := restrictedAcceptProb_le_probB_add S₁ S₂ P P₁ P₂ Q' hne₁ hne₂
  have htr₁ := probB_le_probA_add_statDist V.q V.q₁ S₁ hfib₁
    (fun r => V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r)))
  have htr₂ := probB_le_probA_add_statDist V.q V.q₂ S₂ hfib₂
    (fun r => V.q r ∉ Q' ∧ V.V₂ r (P (V.q r)) (P₂ (V.q₂ r)))
  linarith

/-- **"If none of the bad events occurs, then the verifier `W_{S₁,S₂}` has small soundness"**
(GS, proof of Lemma 4.9), stated directly against the four bad events `BE1`–`BE4` of
the proof of Lemma 4.9 in GS, under the hypothesis that no restricted coin set is empty (see the
module docstring). -/
theorem restrictedAcceptProb_le_six_mul_of_not_bad [Nonempty Q] (S₁ : Fin N₁ → Q₁)
    (S₂ : Fin N₂ → Q₂) (splitOf : (Q → A) → Set Q) {ε : ℝ}
    [Nonempty (taggedCoins V.q₁ S₁)] [Nonempty (taggedCoins V.q₂ S₂)]
    (hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ S₁ x))
    (hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ S₂ x))
    (h1 : ¬ V.BE1 S₁ ε) (h2 : ¬ V.BE2 S₂ ε) (h3 : ¬ V.BE3 S₁ splitOf ε)
    (h4 : ¬ V.BE4 S₂ splitOf ε) (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) :
    V.restrictedAcceptProb S₁ S₂ P P₁ P₂ ≤ 6 * ε := by
  refine restrictedAcceptProb_le_six_mul S₁ S₂ P P₁ P₂ (splitOf P) hne₁ hne₂
    (not_lt.mp h1) (not_lt.mp h2) ?_ ?_
  · by_contra hcon
    exact h3 ⟨P, P₁, not_le.mp hcon⟩
  · by_contra hcon
    exact h4 ⟨P, P₂, not_le.mp hcon⟩

end Chain

/-! ### Symmetry between the two component provers -/

/-- Exchange the two component provers of an abstracted verifier. -/
def swapComponents (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) :
    AbstractedVerifier Q Q₂ Q₁ A A₂ A₁ Ω where
  q := V.q
  q₁ := V.q₂
  q₂ := V.q₁
  accept := fun r a a₂ a₁ => V.accept r a a₁ a₂
  V₁ := V.V₂
  V₂ := V.V₁

/-- The verifier properties are invariant under exchanging the two components and complementing
the splitting set. -/
theorem swapComponents_properties [Fintype Q₁] [Fintype Q₂]
    {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {ε : ℝ} (hV : V.Properties ε) :
    V.swapComponents.Properties ε := by
  classical
  refine
    { decomposes := ?_
      uniform_q := hV.uniform_q
      uniform_q₁ := hV.uniform_q₂
      uniform_q₂ := hV.uniform_q₁
      split := ?_ }
  · intro r a a₂ a₁
    rw [show V.swapComponents.accept r a a₂ a₁ = V.accept r a a₁ a₂ by rfl,
      hV.decomposes]
    simp [swapComponents, and_comm]
  · intro P
    obtain ⟨Q', hfirst, hsecond⟩ := hV.split P
    refine ⟨Q'ᶜ, ?_, ?_⟩
    · intro P₂ P₁
      simpa [swapComponents] using hsecond P₁ P₂
    · intro P₂ P₁
      simpa [swapComponents] using hfirst P₁ P₂

/-! ## Claim 4.11: the concentration bound for `BE3` (GS Claim 4.11 and its proof) -/

section ClaimFourEleven

variable [Fintype Q₁] [Nonempty Q₁] [Fintype Q₂] [Fintype A] [Fintype A₁] [Nonempty A₁]

/-- The *unnormalized* `Q'`-split acceptance mass of the answer `a₁` to the first component
question `y`, against a fixed `P` (GS, proof of Claim 4.11): the number of coins in the fiber
`q₁⁻¹(y)` on which `q(r) ∈ Q'` and the first component test accepts. -/
def splitMass (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (P : Q → A) (Q' : Set Q) (y : Q₁)
    (a₁ : A₁) : ℝ :=
  ∑ r ∈ Finset.univ.filter fun r : Ω => V.q₁ r = y,
    Probability.propIndicator (V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) a₁)

theorem splitMass_nonneg (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (P : Q → A) (Q' : Set Q)
    (y : Q₁) (a₁ : A₁) : 0 ≤ V.splitMass P Q' y a₁ := by
  classical
  refine Finset.sum_nonneg fun r _ => ?_
  by_cases h : V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) a₁ <;> simp [Probability.propIndicator, h]

/-- The number of coins in the fiber `q₁⁻¹(y)`. -/
def fiberCard₁ (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (y : Q₁) : ℕ :=
  (Finset.univ.filter fun r : Ω => V.q₁ r = y).card

/-- The fibers of `q₁` partition the coin space. -/
theorem sum_fiberCard₁ (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) :
    (∑ y : Q₁, V.fiberCard₁ y) = Fintype.card Ω := by
  classical
  unfold fiberCard₁
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun r : Ω => V.q₁ r)
    (t := (Finset.univ : Finset Q₁)) (fun r _ => Finset.mem_univ _)]
  simp

/-- **Property (3) for `q₁`** (GS §4.2.1) in the form the Claim 4.11 analysis uses: every
fiber of `q₁` has the same size. -/
theorem fiberCard₁_eq_of_uniform [Nonempty Ω] {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω}
    {ε : ℝ} (hV : V.Properties ε) (y y' : Q₁) : V.fiberCard₁ y = V.fiberCard₁ y' := by
  classical
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 := hV.uniform_q₁ y
  have h2 := hV.uniform_q₁ y'
  rw [eventProb_eq_card_filter_div] at h1 h2
  have hQ₁ : (Fintype.card Q₁ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : ((V.fiberCard₁ y : ℝ)) = ((V.fiberCard₁ y' : ℝ)) := by
    unfold fiberCard₁
    field_simp at h1 h2
    apply mul_right_cancel₀ hQ₁
    linear_combination h1 - h2
  exact_mod_cast this

/-- The common `q₁`-fiber size times `|Q₁|` is `|Ω|`. -/
theorem fiberCard₁_mul_card_eq [Nonempty Ω] {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω}
    {ε : ℝ} (hV : V.Properties ε) (y : Q₁) :
    V.fiberCard₁ y * Fintype.card Q₁ = Fintype.card Ω := by
  classical
  rw [← V.sum_fiberCard₁]
  rw [Finset.sum_congr rfl (fun y' _ => fiberCard₁_eq_of_uniform hV y' y)]
  simp [mul_comm]

theorem splitMass_le_fiberCard₁ (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (P : Q → A)
    (Q' : Set Q) (y : Q₁) (a₁ : A₁) : V.splitMass P Q' y a₁ ≤ (V.fiberCard₁ y : ℝ) := by
  classical
  unfold splitMass fiberCard₁
  calc ∑ r ∈ Finset.univ.filter fun r : Ω => V.q₁ r = y,
        Probability.propIndicator (V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) a₁)
      ≤ ∑ _r ∈ Finset.univ.filter fun r : Ω => V.q₁ r = y, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r _ => ?_
        by_cases h : V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) a₁ <;> simp [Probability.propIndicator, h]
    _ = ((Finset.univ.filter fun r : Ω => V.q₁ r = y).card : ℝ) := by simp

/-- The mass of the *best* answer to `y`, i.e. of the optimal `P₁*` of the proof of Claim 4.11 in
GS. -/
def splitBestMass (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (P : Q → A) (Q' : Set Q)
    (y : Q₁) : ℝ :=
  (Finset.univ : Finset A₁).sup' Finset.univ_nonempty (V.splitMass P Q' y)

theorem splitMass_le_splitBestMass (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (P : Q → A)
    (Q' : Set Q) (y : Q₁) (a₁ : A₁) : V.splitMass P Q' y a₁ ≤ V.splitBestMass P Q' y :=
  Finset.le_sup' _ (Finset.mem_univ a₁)

theorem exists_splitMass_eq_splitBestMass (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (P : Q → A)
    (Q' : Set Q) (y : Q₁) : ∃ a₁ : A₁, V.splitMass P Q' y a₁ = V.splitBestMass P Q' y := by
  obtain ⟨a₁, _, ha₁⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := A₁))
    (V.splitMass P Q' y)
  exact ⟨a₁, ha₁.symm⟩

theorem splitBestMass_nonneg (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (P : Q → A)
    (Q' : Set Q) (y : Q₁) : 0 ≤ V.splitBestMass P Q' y :=
  le_trans (V.splitMass_nonneg P Q' y (Classical.arbitrary A₁))
    (V.splitMass_le_splitBestMass P Q' y (Classical.arbitrary A₁))

theorem splitBestMass_le_fiberCard₁ (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (P : Q → A)
    (Q' : Set Q) (y : Q₁) : V.splitBestMass P Q' y ≤ (V.fiberCard₁ y : ℝ) := by
  obtain ⟨a₁, ha₁⟩ := V.exists_splitMass_eq_splitBestMass P Q' y
  exact ha₁ ▸ V.splitMass_le_fiberCard₁ P Q' y a₁

/-- **GS's `ε_{q₁}`** (GS, proof of Claim 4.11): the probability, conditioned on the first component
question being `y`, that `q(r) ∈ Q'` and the first component test accepts, with the first
component prover answering optimally against `P`. -/
def splitEpsilon (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (P : Q → A) (Q' : Set Q)
    (y : Q₁) : ℝ :=
  V.splitBestMass P Q' y / (V.fiberCard₁ y : ℝ)

theorem splitEpsilon_nonneg (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (P : Q → A) (Q' : Set Q)
    (y : Q₁) : 0 ≤ V.splitEpsilon P Q' y :=
  div_nonneg (V.splitBestMass_nonneg P Q' y) (Nat.cast_nonneg _)

theorem splitEpsilon_le_one (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (P : Q → A) (Q' : Set Q)
    (y : Q₁) : V.splitEpsilon P Q' y ≤ 1 := by
  unfold splitEpsilon
  rcases Nat.eq_zero_or_pos (V.fiberCard₁ y) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact V.splitBestMass_le_fiberCard₁ P Q' y

theorem splitEpsilon_mem_Icc (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (P : Q → A) (Q' : Set Q)
    (y : Q₁) : V.splitEpsilon P Q' y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨V.splitEpsilon_nonneg P Q' y, V.splitEpsilon_le_one P Q' y⟩

/-- **The `A₁`-probability is dominated by the sampled average of `ε_{q₁}`**
(GS, proof of Claim 4.11): with the index-tagged coin space, the `Q'`-split acceptance probability
under `A₁` is at most the average of `ε_{q₁}` over the sampled family `S₁`.

The proof is the fiber decomposition of `probA` over `q₁`, together with the fact that all fibers
of `q₁` have the same size (property (3), GS §4.2.1) — the same computation as
`TwoIPVerifier.bestResponseProb_sampledFull_eq_avg_epsilon`. -/
theorem probA_le_avg_splitEpsilon [Nonempty Ω] {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω}
    {ε : ℝ} (hV : V.Properties ε) (P : Q → A) (P₁ : Q₁ → A₁) (Q' : Set Q) {N₁ : ℕ}
    (S₁ : Fin N₁ → Q₁) :
    probA V.q₁ S₁ (fun r => V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r)))
      ≤ Probability.avg fun j : Fin N₁ => V.splitEpsilon P Q' (S₁ j) := by
  classical
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨y₀⟩ := ‹Nonempty Q₁›
  have hkQ : (V.fiberCard₁ y₀ : ℝ) * (Fintype.card Q₁ : ℝ) = (Fintype.card Ω : ℝ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (fiberCard₁_mul_card_eq hV y₀)
  have hkne : (V.fiberCard₁ y₀ : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hkQ
    exact hΩ hkQ.symm
  have hkpos : (0 : ℝ) < (V.fiberCard₁ y₀ : ℝ) :=
    lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hkne)
  have hc : ∀ y : Q₁, (V.fiberCard₁ y : ℝ) = (V.fiberCard₁ y₀ : ℝ) := fun y => by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (fiberCard₁_eq_of_uniform hV y y₀)
  have hnum : (∑ p : taggedCoins V.q₁ S₁,
        Probability.propIndicator (V.q p.val.2 ∈ Q'
          ∧ V.V₁ p.val.2 (P (V.q p.val.2)) (P₁ (V.q₁ p.val.2))))
      ≤ ∑ j : Fin N₁, V.splitBestMass P Q' (S₁ j) := by
    rw [sum_taggedCoins_index V.q₁ S₁ (fun r =>
      Probability.propIndicator (V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r))))]
    refine Finset.sum_le_sum fun j _ => ?_
    have hEq : (∑ r ∈ Finset.univ.filter fun r : Ω => V.q₁ r = S₁ j,
        Probability.propIndicator (V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r))))
        = V.splitMass P Q' (S₁ j) (P₁ (S₁ j)) := by
      unfold splitMass
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_filter] at hr
      rw [hr.2]
    rw [hEq]
    exact V.splitMass_le_splitBestMass P Q' (S₁ j) (P₁ (S₁ j))
  have hden : (Fintype.card (taggedCoins V.q₁ S₁) : ℝ)
      = (N₁ : ℝ) * (V.fiberCard₁ y₀ : ℝ) := by
    have h : Fintype.card (taggedCoins V.q₁ S₁) = ∑ j : Fin N₁, V.fiberCard₁ (S₁ j) :=
      card_taggedCoins_eq_sum V.q₁ S₁
    rw [h]
    push_cast
    rw [Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hc (S₁ j)]
    simp [Finset.sum_const, Finset.card_univ]
  have hrhs : (Probability.avg fun j : Fin N₁ => V.splitEpsilon P Q' (S₁ j))
      = (∑ j : Fin N₁, V.splitBestMass P Q' (S₁ j))
          / ((N₁ : ℝ) * (V.fiberCard₁ y₀ : ℝ)) := by
    unfold Probability.avg splitEpsilon
    rw [Fintype.card_fin]
    rw [Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) =>
      congrArg (fun t : ℝ => V.splitBestMass P Q' (S₁ j) / t) (hc (S₁ j))]
    rw [← Finset.sum_div, div_div, mul_comm (V.fiberCard₁ y₀ : ℝ) (N₁ : ℝ)]
  rw [hrhs]
  show (∑ p : taggedCoins V.q₁ S₁, Probability.propIndicator _)
    / (Fintype.card (taggedCoins V.q₁ S₁) : ℝ) ≤ _
  rw [hden]
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- The `Q'`-split first-component acceptance probability of a fixed `(P, P₁)` is the sum over
`y ∈ Q₁` of the split masses `splitMass P Q' y (P₁ y)`, divided by `|Ω|`: the fiber
decomposition over `q₁` used in the proof of Claim 4.11. -/
theorem eventProb_split_eq_sum_splitMass (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (P : Q → A)
    (Q' : Set Q) (P₁ : Q₁ → A₁) :
    Probability.eventProb (fun r : Ω => V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r)))
      = (∑ y : Q₁, V.splitMass P Q' y (P₁ y)) / (Fintype.card Ω : ℝ) := by
  classical
  rw [eventProb_eq_sum_propIndicator_div]
  congr 1
  unfold splitMass
  rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset Ω)) (g := fun r : Ω => V.q₁ r)
    (f := fun r : Ω => Probability.propIndicator (V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r))))]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [Finset.mem_filter] at hr
  rw [hr.2]

/-- **`E_{q₁}[ε_{q₁}]` is the acceptance probability of the pointwise-optimal `P₁*`**
(GS, proof of Claim 4.11). This is the analogue of
`TwoIPVerifier.bestResponseProb_eq_avg_epsilon`; property (3)
(uniformity of `q₁`) is what makes every fiber contribute with the same weight. -/
theorem avg_splitEpsilon_eq_eventProb [Nonempty Ω] {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω}
    {ε : ℝ} (hV : V.Properties ε) (P : Q → A) (Q' : Set Q) (P₁ : Q₁ → A₁)
    (hP₁ : ∀ y : Q₁, V.splitMass P Q' y (P₁ y) = V.splitBestMass P Q' y) :
    Probability.avg (V.splitEpsilon P Q')
      = Probability.eventProb (fun r : Ω => V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r))) := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Q₁›
  have hkQ : (V.fiberCard₁ y₀ : ℝ) * (Fintype.card Q₁ : ℝ) = (Fintype.card Ω : ℝ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (fiberCard₁_mul_card_eq hV y₀)
  have hc : ∀ y : Q₁, (V.fiberCard₁ y : ℝ) = (V.fiberCard₁ y₀ : ℝ) := fun y => by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (fiberCard₁_eq_of_uniform hV y y₀)
  rw [eventProb_split_eq_sum_splitMass, Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => hP₁ y]
  unfold Probability.avg splitEpsilon
  rw [Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) =>
    congrArg (fun t : ℝ => V.splitBestMass P Q' y / t) (hc y)]
  rw [← Finset.sum_div, div_div, hkQ]

/-- **The mean of `ε_{q₁}` is at most `ε/2`** — property (4) of GS §4.2.1, read through
the optimal first-component prover. GS normalize this as `E_{q₁}[ε_{q₁}] = ε`
(GS, proof of Claim 4.11); with property (4)'s `ε/2` threshold the correct value here is `ε/2`. -/
theorem avg_splitEpsilon_le [Nonempty Ω] {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {ε : ℝ}
    (hV : V.Properties ε) (P : Q → A) {Q' : Set Q}
    (hQ' : ∀ (P₁ : Q₁ → A₁) (_P₂ : Q₂ → A₂),
      Probability.eventProb (fun r : Ω => V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r))) < ε / 2)
    [Nonempty A₂] :
    Probability.avg (V.splitEpsilon P Q') ≤ ε / 2 := by
  classical
  choose P₁ hP₁ using V.exists_splitMass_eq_splitBestMass P Q'
  rw [avg_splitEpsilon_eq_eventProb hV P Q' P₁ hP₁]
  exact le_of_lt (hQ' P₁ (fun _ => Classical.arbitrary A₂))

/-- **Claim 4.11, the inner Chernoff-plus-union bound** (GS Claim 4.11 and its proof, display (5)):
for a random sampled family `S₁` of size `N₁`, the probability that some `(P, P₁)` beats `2ε` under
`A₁` is at most `|A|^{|Q|} · exp(−εN₁/20)`.

The union bound is over the `|A|^{|Q|}` choices of `P` (GS, proof of Claim 4.11,
`Probability.eventProb_exists_le_sum`), and the per-`P` bound is the *multiplicative* Chernoff bound
`Probability.Chernoff.eventProb_avg_gt_three_halves_le` at mean `ε/2`: it gives deviation factor
`3/2`, hence threshold `3ε/4 ≤ 2ε`, with exponent `−(1/10)(ε/2)N₁ = −εN₁/20`. -/
theorem eventProb_BE3_le [Nonempty Ω] [Nonempty A₂] {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω}
    {ε : ℝ} (hε : 0 < ε) (hV : V.Properties ε) (split : (Q → A) → Set Q)
    (hsplit : ∀ P : Q → A, ∀ (P₁ : Q₁ → A₁) (_P₂ : Q₂ → A₂),
      Probability.eventProb (fun r : Ω => V.q r ∈ split P ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r))) < ε / 2)
    {N₁ : ℕ} (hN₁ : 0 < N₁) :
    Probability.eventProb (fun S₁ : Fin N₁ → Q₁ => V.BE3 S₁ split ε)
      ≤ ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ)
          * Real.exp (-((1 / 10) * (ε / 2) * (N₁ : ℝ))) := by
  classical
  have hmono : ∀ S₁ : Fin N₁ → Q₁, V.BE3 S₁ split ε →
      ∃ P : Q → A, (3 / 2) * (ε / 2)
        < Probability.avg fun j : Fin N₁ => V.splitEpsilon P (split P) (S₁ j) := by
    rintro S₁ ⟨P, P₁, hP₁⟩
    refine ⟨P, ?_⟩
    have hle := probA_le_avg_splitEpsilon hV P P₁ (split P) S₁
    have h34 : (3 / 2) * (ε / 2) < 2 * ε := by linarith
    linarith
  calc Probability.eventProb (fun S₁ : Fin N₁ → Q₁ => V.BE3 S₁ split ε)
      ≤ Probability.eventProb (fun S₁ : Fin N₁ → Q₁ => ∃ P : Q → A,
          (3 / 2) * (ε / 2) < Probability.avg fun j : Fin N₁ => V.splitEpsilon P (split P) (S₁ j)) :=
        Probability.eventProb_mono hmono
    _ ≤ ∑ P : Q → A, Probability.eventProb (fun S₁ : Fin N₁ → Q₁ =>
          (3 / 2) * (ε / 2) < Probability.avg fun j : Fin N₁ => V.splitEpsilon P (split P) (S₁ j)) :=
        Probability.eventProb_exists_le_sum _
    _ ≤ ∑ _P : Q → A, Real.exp (-((1 / 10) * (ε / 2) * (N₁ : ℝ))) := by
        refine Finset.sum_le_sum fun P _ => ?_
        exact Probability.Chernoff.eventProb_avg_gt_three_halves_le (Q := Q₁) hN₁
          (V.splitEpsilon P (split P)) (V.splitEpsilon_mem_Icc P (split P))
          (avg_splitEpsilon_le hV P (hsplit P))
    _ = ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ)
          * Real.exp (-((1 / 10) * (ε / 2) * (N₁ : ℝ))) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun]

/-- Claim 4.11 for `BE4`, obtained from the exact component-swap symmetry. -/
theorem eventProb_BE4_le [Nonempty Ω] [Nonempty Q₂] [Fintype A₂] [Nonempty A₂]
    {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {ε : ℝ} (hε : 0 < ε)
    (hV : V.Properties ε) (split : (Q → A) → Set Q)
    (hsplit : ∀ P : Q → A, ∀ (_P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
      Probability.eventProb (fun r : Ω => V.q r ∉ split P ∧
        V.V₂ r (P (V.q r)) (P₂ (V.q₂ r))) < ε / 2)
    {N₂ : ℕ} (hN₂ : 0 < N₂) :
    Probability.eventProb (fun S₂ : Fin N₂ → Q₂ => V.BE4 S₂ split ε)
      ≤ ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ)
          * Real.exp (-((1 / 10) * (ε / 2) * (N₂ : ℝ))) := by
  classical
  let split' : (Q → A) → Set Q := fun P => (split P)ᶜ
  have hswap := eventProb_BE3_le (V := V.swapComponents) hε
    (swapComponents_properties hV) split' (N₁ := N₂) (fun P P₂ P₁ => by
      simpa [swapComponents, split'] using hsplit P P₁ P₂) hN₂
  have hevent :
      Probability.eventProb (fun S₂ : Fin N₂ → Q₂ =>
        V.swapComponents.BE3 S₂ split' ε) =
        Probability.eventProb (fun S₂ : Fin N₂ → Q₂ => V.BE4 S₂ split ε) := by
    apply eventProb_congr'
    intro S₂
    simp [BE3, BE4, swapComponents, split']
  rw [hevent] at hswap
  exact hswap

end ClaimFourEleven

/-! ### Tail arithmetic -/

/-- If `20M ≤ t` then `M · exp(−t) ≤ 1/20`; this coarse estimate suffices for all four `1/20`
bounds in Lemma 4.9. -/
theorem mul_exp_neg_le_one_twentieth {M t : ℝ} (ht : 20 * M ≤ t) :
    M * Real.exp (-t) ≤ 1 / 20 := by
  have hexp : 20 * M ≤ Real.exp t := by
    calc
      20 * M ≤ t := ht
      _ ≤ t + 1 := by linarith
      _ ≤ Real.exp t := Real.add_one_le_exp t
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]
  nlinarith

/-- A product-uniform event depending only on the first coordinate has its original probability. -/
theorem eventProb_prod_fst_eq' {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (E : X → Prop) :
    Probability.eventProb (fun p : X × Y => E p.1) = Probability.eventProb E := by
  rw [Probability.eventProb_prod_eq_avg_right]
  simp_rw [Probability.eventProb_const]
  rfl

/-- A product-uniform event depending only on the second coordinate has its original probability. -/
theorem eventProb_prod_snd_eq' {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (E : Y → Prop) :
    Probability.eventProb (fun p : X × Y => E p.2) = Probability.eventProb E := by
  rw [Probability.eventProb_prod_eq_avg_left]
  simp_rw [Probability.eventProb_const]
  rfl

/-! ## Lemma 4.9 -/

/-- **Lemma 4.9**: "For randomly chosen sets `S₁, S₂` of size
`O(|Q| max{log |A|, log |Q|})`, with probability at least `4/5`, the soundness of the verifier
`W_{S₁,S₂}` is at most `6ε`."

(The paper's statement has an unbalanced brace, `O(|Q| max{log |A|, log |Q|}`; read as
`O(|Q| · max{log |A|, log |Q|})`.)

The assembly is: each of the four bad events has probability at most `1/20`
(Claims 4.10 and 4.11), so by the union bound some bad event occurs with probability at most
`4/20 = 1/5`; and `restrictedAcceptProb_le_six_mul` says that when none of them occurs the soundness
is at most `6ε`.

The sample-size hypothesis is written with `1 + max(log |A|, log |Q|)`: the additive `1` is the
finite exact version of the asymptotic `O(·)` and prevents the bound from degenerating to zero
when `A` and `Q` are singletons. Assuming only `0 < N₁, 0 < N₂` would make the statement much
stronger than the paper's, and false in general. -/
theorem lemma49 [Nonempty Q] [Fintype Q₁] [Fintype Q₂] [Fintype A] [Nonempty A]
    [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] [Nonempty Ω]
    {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {ε : ℝ} (hε : 0 < ε) (hV : V.Properties ε)
    :
    ∃ c : ℝ, 0 < c ∧ ∀ N₁ N₂ : ℕ,
      c * (Fintype.card Q : ℝ) *
          (1 + max (Real.log (Fintype.card A : ℝ)) (Real.log (Fintype.card Q : ℝ))) ≤ N₁ →
      c * (Fintype.card Q : ℝ) *
          (1 + max (Real.log (Fintype.card A : ℝ)) (Real.log (Fintype.card Q : ℝ))) ≤ N₂ →
      4 / 5 ≤ Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
        ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
          V.restrictedAcceptProb SS.1 SS.2 P P₁ P₂ ≤ 6 * ε) := by
  classical
  obtain ⟨r₀⟩ := ‹Nonempty Ω›
  letI : Nonempty Q₁ := ⟨V.q₁ r₀⟩
  letI : Nonempty Q₂ := ⟨V.q₂ r₀⟩
  let splitOf : (Q → A) → Set Q := fun P => Classical.choose (hV.split P)
  have hsplit : ∀ P : Q → A,
      (∀ (P₁ : Q₁ → A₁) (_P₂ : Q₂ → A₂),
        Probability.eventProb (fun r : Ω => V.q r ∈ splitOf P ∧
          V.V₁ r (P (V.q r)) (P₁ (V.q₁ r))) < ε / 2) ∧
      (∀ (_P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
        Probability.eventProb (fun r : Ω => V.q r ∉ splitOf P ∧
          V.V₂ r (P (V.q r)) (P₂ (V.q₂ r))) < ε / 2) := by
    intro P
    exact Classical.choose_spec (hV.split P)
  set δ : ℝ := min ε (1 / 2) with hδdef
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min hε (by norm_num)
  have hδle : δ ≤ ε := by rw [hδdef]; exact min_le_left _ _
  have hδhalf : δ ≤ 1 / 2 := by rw [hδdef]; exact min_le_right _ _
  have hδ1 : δ < 1 := by linarith
  set qR : ℝ := (Fintype.card Q : ℝ) with hqR
  set mR : ℝ := ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) with hmR
  set L : ℝ := 1 + max (Real.log (Fintype.card A : ℝ))
    (Real.log (Fintype.card Q : ℝ)) with hLdef
  have hqpos : 0 < qR := by rw [hqR]; exact_mod_cast Fintype.card_pos
  have hqone : 1 ≤ qR := by rw [hqR]; exact_mod_cast Fintype.card_pos
  have hmnonneg : 0 ≤ mR := by rw [hmR]; positivity
  have hmpos : 0 < mR := by rw [hmR]; positivity
  have hL : 1 ≤ L := by
    have hAcard : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
    have hQcard : (1 : ℝ) ≤ (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [hLdef]
    have hlogA := Real.log_nonneg hAcard
    have hlogQ := Real.log_nonneg hQcard
    linarith [le_max_left (Real.log (Fintype.card A : ℝ))
      (Real.log (Fintype.card Q : ℝ))]
  set c : ℝ := 1 + 160 * qR / δ ^ (2 : ℕ) + 400 * mR / ε with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  have hCherNonneg : 0 ≤ 160 * qR / δ ^ (2 : ℕ) := by positivity
  have hClaimNonneg : 0 ≤ 400 * mR / ε := by positivity
  have hCherTerm : 160 * qR / δ ^ (2 : ℕ) ≤ c := by
    rw [hcdef]
    linarith
  have hClaimTerm : 400 * mR / ε ≤ c := by
    rw [hcdef]
    linarith
  refine ⟨c, hc, ?_⟩
  intro N₁ N₂ hN₁ hN₂
  change c * qR * L ≤ (N₁ : ℝ) at hN₁
  change c * qR * L ≤ (N₂ : ℝ) at hN₂
  have hcq : 0 ≤ c * qR := mul_nonneg (le_of_lt hc) (le_of_lt hqpos)
  have hbase₁ : c * qR ≤ (N₁ : ℝ) :=
    (show c * qR ≤ c * qR * L by
      calc c * qR = c * qR * 1 := by ring
        _ ≤ c * qR * L := mul_le_mul_of_nonneg_left hL hcq).trans hN₁
  have hbase₂ : c * qR ≤ (N₂ : ℝ) :=
    (show c * qR ≤ c * qR * L by
      calc c * qR = c * qR * 1 := by ring
        _ ≤ c * qR * L := mul_le_mul_of_nonneg_left hL hcq).trans hN₂
  have hN₁posR : (0 : ℝ) < (N₁ : ℝ) := lt_of_lt_of_le (mul_pos hc hqpos) hbase₁
  have hN₂posR : (0 : ℝ) < (N₂ : ℝ) := lt_of_lt_of_le (mul_pos hc hqpos) hbase₂
  have hN₁pos : 0 < N₁ := by exact_mod_cast hN₁posR
  have hN₂pos : 0 < N₂ := by exact_mod_cast hN₂posR
  have hchernoffBase₁ : 160 * qR ^ (2 : ℕ) / δ ^ (2 : ℕ) ≤ (N₁ : ℝ) := by
    calc
      160 * qR ^ (2 : ℕ) / δ ^ (2 : ℕ) =
          (160 * qR / δ ^ (2 : ℕ)) * qR := by ring
      _ ≤ c * qR := mul_le_mul_of_nonneg_right hCherTerm (le_of_lt hqpos)
      _ ≤ (N₁ : ℝ) := hbase₁
  have hchernoffBase₂ : 160 * qR ^ (2 : ℕ) / δ ^ (2 : ℕ) ≤ (N₂ : ℝ) := by
    calc
      160 * qR ^ (2 : ℕ) / δ ^ (2 : ℕ) =
          (160 * qR / δ ^ (2 : ℕ)) * qR := by ring
      _ ≤ c * qR := mul_le_mul_of_nonneg_right hCherTerm (le_of_lt hqpos)
      _ ≤ (N₂ : ℝ) := hbase₂
  have hclaimBase₁ : 400 * mR / ε ≤ (N₁ : ℝ) := by
    calc
      400 * mR / ε ≤ (400 * mR / ε) * qR := by
        calc 400 * mR / ε = (400 * mR / ε) * 1 := by ring
          _ ≤ (400 * mR / ε) * qR := mul_le_mul_of_nonneg_left hqone hClaimNonneg
      _ ≤ c * qR := mul_le_mul_of_nonneg_right hClaimTerm (le_of_lt hqpos)
      _ ≤ (N₁ : ℝ) := hbase₁
  have hclaimBase₂ : 400 * mR / ε ≤ (N₂ : ℝ) := by
    calc
      400 * mR / ε ≤ (400 * mR / ε) * qR := by
        calc 400 * mR / ε = (400 * mR / ε) * 1 := by ring
          _ ≤ (400 * mR / ε) * qR := mul_le_mul_of_nonneg_left hqone hClaimNonneg
      _ ≤ c * qR := mul_le_mul_of_nonneg_right hClaimTerm (le_of_lt hqpos)
      _ ≤ (N₂ : ℝ) := hbase₂
  have htMarg₁ : 20 * (2 * qR) ≤
      δ ^ (2 : ℕ) * (1 / qR) * (N₁ : ℝ) / 4 := by
    calc
      20 * (2 * qR) = δ ^ (2 : ℕ) * (1 / qR) *
          (160 * qR ^ (2 : ℕ) / δ ^ (2 : ℕ)) / 4 := by
            field_simp
            <;> ring
      _ ≤ δ ^ (2 : ℕ) * (1 / qR) * (N₁ : ℝ) / 4 := by gcongr
  have htMarg₂ : 20 * (2 * qR) ≤
      δ ^ (2 : ℕ) * (1 / qR) * (N₂ : ℝ) / 4 := by
    calc
      20 * (2 * qR) = δ ^ (2 : ℕ) * (1 / qR) *
          (160 * qR ^ (2 : ℕ) / δ ^ (2 : ℕ)) / 4 := by
            field_simp
            <;> ring
      _ ≤ δ ^ (2 : ℕ) * (1 / qR) * (N₂ : ℝ) / 4 := by gcongr
  have htClaim₁ : 20 * mR ≤ (1 / 10) * (ε / 2) * (N₁ : ℝ) := by
    calc
      20 * mR = (1 / 10) * (ε / 2) * (400 * mR / ε) := by
        field_simp
        <;> ring
      _ ≤ (1 / 10) * (ε / 2) * (N₁ : ℝ) := by gcongr
  have htClaim₂ : 20 * mR ≤ (1 / 10) * (ε / 2) * (N₂ : ℝ) := by
    calc
      20 * mR = (1 / 10) * (ε / 2) * (400 * mR / ε) := by
        field_simp
        <;> ring
      _ ≤ (1 / 10) * (ε / 2) * (N₂ : ℝ) := by gcongr
  let MarginalBad₁ : (Fin N₁ → Q₁) → Prop := fun S₁ => ∃ x : Q,
    δ / qR < |probA V.q₁ S₁ (fun r => V.q r = x) - 1 / qR|
  let MarginalBad₂ : (Fin N₂ → Q₂) → Prop := fun S₂ => ∃ x : Q,
    δ / qR < |probA V.q₂ S₂ (fun r => V.q r = x) - 1 / qR|
  have hmarg₁ : Probability.eventProb MarginalBad₁ ≤ 1 / 20 := by
    have htail := eventProb_exists_probA_deviation_le_relative V.q V.q₁ hN₁pos hδ
      (le_of_lt hδ1) hV.uniform_q hV.uniform_q₁
    rw [← hqR] at htail
    calc
      Probability.eventProb MarginalBad₁ ≤ qR *
          (2 * Real.exp (-(δ ^ (2 : ℕ) * (1 / qR) * (N₁ : ℝ) / 4))) := by
            exact htail
      _ = (2 * qR) * Real.exp (-(δ ^ (2 : ℕ) * (1 / qR) * (N₁ : ℝ) / 4)) := by ring
      _ ≤ 1 / 20 := mul_exp_neg_le_one_twentieth htMarg₁
  have hmarg₂ : Probability.eventProb MarginalBad₂ ≤ 1 / 20 := by
    have htail := eventProb_exists_probA_deviation_le_relative V.q V.q₂ hN₂pos hδ
      (le_of_lt hδ1) hV.uniform_q hV.uniform_q₂
    rw [← hqR] at htail
    calc
      Probability.eventProb MarginalBad₂ ≤ qR *
          (2 * Real.exp (-(δ ^ (2 : ℕ) * (1 / qR) * (N₂ : ℝ) / 4))) := by
            exact htail
      _ = (2 * qR) * Real.exp (-(δ ^ (2 : ℕ) * (1 / qR) * (N₂ : ℝ) / 4)) := by ring
      _ ≤ 1 / 20 := mul_exp_neg_le_one_twentieth htMarg₂
  have hBE3 : Probability.eventProb (fun S₁ : Fin N₁ → Q₁ => V.BE3 S₁ splitOf ε) ≤ 1 / 20 := by
    have htail := eventProb_BE3_le hε hV splitOf (fun P => (hsplit P).1) hN₁pos
    rw [← hmR] at htail
    exact htail.trans (mul_exp_neg_le_one_twentieth htClaim₁)
  have hBE4 : Probability.eventProb (fun S₂ : Fin N₂ → Q₂ => V.BE4 S₂ splitOf ε) ≤ 1 / 20 := by
    have htail := eventProb_BE4_le hε hV splitOf (fun P => (hsplit P).2) hN₂pos
    rw [← hmR] at htail
    exact htail.trans (mul_exp_neg_le_one_twentieth htClaim₂)
  have hmarg₁prod : Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
      MarginalBad₁ SS.1) ≤ 1 / 20 := by
    rw [eventProb_prod_fst_eq']
    exact hmarg₁
  have hmarg₂prod : Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
      MarginalBad₂ SS.2) ≤ 1 / 20 := by
    rw [eventProb_prod_snd_eq']
    exact hmarg₂
  have hBE3prod : Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
      V.BE3 SS.1 splitOf ε) ≤ 1 / 20 := by
    calc
      Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
          V.BE3 SS.1 splitOf ε) =
          Probability.eventProb (fun S₁ : Fin N₁ → Q₁ => V.BE3 S₁ splitOf ε) :=
        eventProb_prod_fst_eq' (X := Fin N₁ → Q₁) (Y := Fin N₂ → Q₂)
          (fun S₁ => V.BE3 S₁ splitOf ε)
      _ ≤ 1 / 20 := hBE3
  have hBE4prod : Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
      V.BE4 SS.2 splitOf ε) ≤ 1 / 20 := by
    calc
      Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
          V.BE4 SS.2 splitOf ε) =
          Probability.eventProb (fun S₂ : Fin N₂ → Q₂ => V.BE4 S₂ splitOf ε) :=
        eventProb_prod_snd_eq' (X := Fin N₁ → Q₁) (Y := Fin N₂ → Q₂)
          (fun S₂ => V.BE4 S₂ splitOf ε)
      _ ≤ 1 / 20 := hBE4
  have hBad : Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
      MarginalBad₁ SS.1 ∨ MarginalBad₂ SS.2 ∨
        V.BE3 SS.1 splitOf ε ∨ V.BE4 SS.2 splitOf ε) ≤ 1 / 5 := by
    have h1 := Probability.eventProb_or_le
      (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => MarginalBad₁ SS.1)
      (fun SS => MarginalBad₂ SS.2 ∨ V.BE3 SS.1 splitOf ε ∨ V.BE4 SS.2 splitOf ε)
    have h2 := Probability.eventProb_or_le
      (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => MarginalBad₂ SS.2)
      (fun SS => V.BE3 SS.1 splitOf ε ∨ V.BE4 SS.2 splitOf ε)
    have h3 := Probability.eventProb_or_le
      (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => V.BE3 SS.1 splitOf ε)
      (fun SS => V.BE4 SS.2 splitOf ε)
    calc
      Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
          MarginalBad₁ SS.1 ∨ MarginalBad₂ SS.2 ∨
            V.BE3 SS.1 splitOf ε ∨ V.BE4 SS.2 splitOf ε)
          ≤ Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => MarginalBad₁ SS.1) +
              Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => MarginalBad₂ SS.2 ∨
                V.BE3 SS.1 splitOf ε ∨ V.BE4 SS.2 splitOf ε) := h1
      _ ≤ 1 / 20 + Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => MarginalBad₂ SS.2 ∨
            V.BE3 SS.1 splitOf ε ∨ V.BE4 SS.2 splitOf ε) :=
          by linarith [hmarg₁prod]
      _ ≤ 1 / 20 + (Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => MarginalBad₂ SS.2) +
            Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
              V.BE3 SS.1 splitOf ε ∨ V.BE4 SS.2 splitOf ε)) :=
          by linarith [h2]
      _ ≤ 1 / 20 + (1 / 20 +
            Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
              V.BE3 SS.1 splitOf ε ∨ V.BE4 SS.2 splitOf ε)) := by
          linarith [hmarg₂prod]
      _ ≤ 1 / 20 + (1 / 20 +
            (Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
                V.BE3 SS.1 splitOf ε) +
              Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
                V.BE4 SS.2 splitOf ε))) := by
          linarith [h3]
      _ ≤ 1 / 20 + (1 / 20 + (1 / 20 + 1 / 20)) := by
          linarith [hBE3prod, hBE4prod]
      _ = 1 / 5 := by norm_num
  have hgood : ∀ SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂),
      ¬ (MarginalBad₁ SS.1 ∨ MarginalBad₂ SS.2 ∨
        V.BE3 SS.1 splitOf ε ∨ V.BE4 SS.2 splitOf ε) →
      ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
        V.restrictedAcceptProb SS.1 SS.2 P P₁ P₂ ≤ 6 * ε := by
    intro SS hnot
    have hnotMarg₁ : ¬ MarginalBad₁ SS.1 := fun h => hnot (Or.inl h)
    have hnotMarg₂ : ¬ MarginalBad₂ SS.2 := fun h => hnot (Or.inr (Or.inl h))
    have hnotBE3 : ¬ V.BE3 SS.1 splitOf ε := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
    have hnotBE4 : ¬ V.BE4 SS.2 splitOf ε := fun h => hnot (Or.inr (Or.inr (Or.inr h)))
    have hclose₁ : ∀ x : Q,
        |probA V.q₁ SS.1 (fun r => V.q r = x) - 1 / qR| ≤ δ / qR := by
      intro x
      apply le_of_not_gt
      intro hx
      exact hnotMarg₁ ⟨x, hx⟩
    have hclose₂ : ∀ x : Q,
        |probA V.q₂ SS.2 (fun r => V.q r = x) - 1 / qR| ≤ δ / qR := by
      intro x
      apply le_of_not_gt
      intro hx
      exact hnotMarg₂ ⟨x, hx⟩
    rw [hqR] at hclose₁ hclose₂
    have hconseq₁ := consequences_of_forall_probA_close V.q V.q₁ SS.1
      (le_of_lt hδ) hδ1 hclose₁
    have hconseq₂ := consequences_of_forall_probA_close V.q V.q₂ SS.2
      (le_of_lt hδ) hδ1 hclose₂
    letI : Nonempty (taggedCoins V.q₁ SS.1) := hconseq₁.2.1
    letI : Nonempty (taggedCoins V.q₂ SS.2) := hconseq₂.2.1
    have hnotBE1 : ¬ V.BE1 SS.1 ε := by
      intro h
      unfold BE1 at h
      linarith [hconseq₁.2.2]
    have hnotBE2 : ¬ V.BE2 SS.2 ε := by
      intro h
      unfold BE2 at h
      linarith [hconseq₂.2.2]
    intro P P₁ P₂
    exact restrictedAcceptProb_le_six_mul_of_not_bad SS.1 SS.2 splitOf
      hconseq₁.1 hconseq₂.1 hnotBE1 hnotBE2 hnotBE3 hnotBE4 P P₁ P₂
  have hnotBad : 4 / 5 ≤ Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
      ¬ (MarginalBad₁ SS.1 ∨ MarginalBad₂ SS.2 ∨
        V.BE3 SS.1 splitOf ε ∨ V.BE4 SS.2 splitOf ε)) := by
    rw [Probability.eventProb_not_eq_one_sub]
    linarith
  exact hnotBad.trans (Probability.eventProb_mono hgood)

end AbstractedVerifier

end

end
end PCP.GoldreichSudan
