import PCP.GoldreichSudan.Basic
import Probability.Events.Bounds
import Probability.Events.ExponentialTail
import Probability.Events.Chernoff
import Probability.Average.Product
import Probability.Average.Sigma

/-!
# Goldreich–Sudan §4.1 — MIP verifiers and random sampling

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

This file formalizes GS §4.1: the combinatorial 2-prover one-round game
(Definition 4.1), the `(S, T)`-sampled verifier obtained by random truncation of the second
prover (Definition 4.2), and Lemma 4.3 (completeness is preserved exactly; soundness is preserved
up to a factor of two with high probability over the sampling).

All probabilities are finite uniform averages `Probability.eventProb` /
`Probability.avg`; no `PMF`, no measure theory.

## Modeling choices

* **`TwoIPVerifier` is defined from scratch, not as a `Games.Game`.** That
  structure's acceptance predicate `accept : X → Y → A → B → Prop` depends only on the *question
  pair*, whereas GS's `Verdict : Ω × A × A → {0,1}` (GS Definition 4.1) depends on the verifier's
  *coin* `r`, and `(q₁, q₂)` need not be jointly injective, so the coin cannot be recovered from
  the questions. A `Game` would therefore be strictly weaker than Definition 4.1.
* **The sampled multisets are indexed families, not `Finset`s.** GS samples "a uniformly selected
  multiset of size `N₁`" (GS Lemma 4.3), which is literally `N₁` i.i.d. uniform draws; the
  uniform distribution on the function type `Fin N₁ → Q₂` *is* that product measure, and
  `Probability.eventProb` over it is exactly the paper's probability. A `Finset` would turn `|S|`
  into a random variable (destroying the `exp(−ε N₁)` Chernoff step) and force `Fintype (Subtype _)`
  gymnastics.
* **The sampled coin space is index-tagged** (`sampledCoins`). GS's identity
  `E_{r ∈ Ω_S}[ε_{q₂(r)}] = E_{q₂ ∈ S}[ε_{q₂}]` (GS, proof of Lemma 4.3) is *false as literally
  stated* when `S` has repeated elements and `Ω_S ⊆ Ω` is a plain subset: the left-hand side then
  loses the multiplicities of `S`. Tagging each sampled coin with the index `j : Fin N₁` of the
  copy of `S` it was drawn for repairs this, and turns the identity into a plain fiber
  decomposition (`bestResponseProb_sampledFull_eq_avg_epsilon`).

## Defects in the source

* **Definition 4.2 contains a typo.** It reads
  `Ω_S = {r ∈ Ω | q₂(r) ∈ Q₁}`; it must be `Ω_S = {r ∈ Ω | q₂(r) ∈ S}`. As printed, `Ω_S` does
  not depend on `S` at all (and `q₂(r) ∈ Q₁` is not even type-correct), which would make the
  whole sampling notion vacuous. The corrected reading is what is formalized here.
* **Lemma 4.3's Chernoff exponent** is stated as `exp(−ε N₁)` (GS, proof of Lemma 4.3), which is the
  multiplicative scale. `eventProb_sampledFull_value_gt_le` uses the multiplicative
  Chernoff bound with exponent `exp(−ε N₁ / 10)`, linear in `ε N₁`.
  The additive Hoeffding companion is separate and gives a quadratic-in-`ε`
  exponent, which would require an extra `1/ε` factor in the sample size here.

## Main definitions

* `TwoIPVerifier` — GS Definition 4.1, with `winProb`, `value`, `Uniform`.
* `TwoIPVerifier.sampledCoins`, `TwoIPVerifier.sampledFull`, `TwoIPVerifier.sampled` — GS
  Definition 4.2, i.e. `V|_{S,Ω_S}` and `V|_{S,T}`.
* `TwoIPVerifier.condMass`, `bestMass`, `bestResponseProb`, `epsilon` — the optimal second prover
  `P₂*` and the conditional acceptance probabilities `ε_{q₂}` of the proof of Lemma 4.3 in GS.

## Main results

* `TwoIPVerifier.value_eq_one_iff`, `TwoIPVerifier.sampled_value_eq_one` — **Lemma 4.3,
  completeness half** (GS Lemma 4.3).
* `TwoIPVerifier.winProb_le_bestResponseProb`, `exists_winProb_eq_bestResponseProb`,
  `value_le_of_forall_bestResponseProb`, `bestResponseProb_le_value` — the **optimal-`P₂`
  characterisation** of the proof of Lemma 4.3 in GS; this is the hinge of the
  soundness argument.
* `TwoIPVerifier.bestResponseProb_eq_avg_epsilon`,
  `TwoIPVerifier.bestResponseProb_sampledFull_eq_avg_epsilon` — the two expectation identities of
  the proof of Lemma 4.3 in GS.
* `PCP.GoldreichSudan.eventProb_sampledAvg_gt_le_exp` — the additive Chernoff bound for the sampled
  average, proved from the product-MGF factorization and the exponential Markov inequality.
  It is used for the `T`-sampling half (footnote 9); the `S`-sampling half uses the
  multiplicative bound instead (see the next item).
* `TwoIPVerifier.eventProb_sampledFull_value_gt_le` — **Lemma 4.3, soundness half, first part**
  (GS, proof of Lemma 4.3): the union bound over the `|A|^{|Q₁|}` first-prover strategies, applied
  to the *multiplicative* Chernoff bound `Probability.Chernoff.eventProb_avg_gt_three_halves_le`,
  with the paper's exponent linear in `ε·N₁`.
* `TwoIPVerifier.eventProb_sampled_value_gt_le` — footnote 9, the `T`-sampling
  half, which the paper itself calls standard and omits; proved here using additive Hoeffding.
* `TwoIPVerifier.eventProb_sampled_value_gt_two_mul` — Lemma 4.3's soundness clause
  (GS Lemma 4.3) assembled over the joint sample space.

## The additive Chernoff bound

`avg_exp_centered_le_exp_sq_div_eight` — Hoeffding's lemma for a single `[0,1]`-valued
   coordinate, i.e. the *additive* one-coordinate MGF bound. It is the only analytic
   ingredient of the additive chain (`avg_exp_sum_eq_prod_avg_exp`, `avg_exp_centeredSum_le`,
   `eventProb_sampledAvg_gt_le_exp`), which is proved from it. The additive chain is used for
   the `T`-sampling half (`eventProb_sampled_value_gt_le`); the `S`-sampling half goes through
   the *multiplicative* Chernoff bound of `Probability.Chernoff`.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

/-! ## Finite-probability helpers -/

section Helpers

variable {Ω : Type*} [Fintype Ω]

/-- `Probability.eventProb` as a ratio of cardinalities. -/
theorem eventProb_eq_card_filter_div (E : Ω → Prop) [DecidablePred E] :
    Probability.eventProb E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  show Probability.avg (fun ω : Ω => Probability.propIndicator (E ω)) = _
  unfold Probability.avg
  congr 1
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [Probability.propIndicator, h]

/-- An event of probability one over a nonempty finite sample space is the sure event. -/
theorem eventProb_eq_one_iff [Nonempty Ω] (E : Ω → Prop) :
    Probability.eventProb E = 1 ↔ ∀ ω, E ω := by
  classical
  constructor
  · intro h ω₀
    by_contra hω₀
    have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hsum : (∑ ω : Ω, Probability.propIndicator (E ω)) < ∑ _ω : Ω, (1 : ℝ) := by
      refine Finset.sum_lt_sum (fun ω _ => ?_) ⟨ω₀, Finset.mem_univ _, ?_⟩
      · by_cases hE : E ω <;> simp [Probability.propIndicator, hE]
      · simp [Probability.propIndicator, hω₀]
    have hone : (∑ ω : Ω, Probability.propIndicator (E ω)) / (Fintype.card Ω : ℝ) = 1 := h
    rw [div_eq_one_iff_eq (ne_of_gt hcard)] at hone
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hsum
    rw [hone] at hsum
    exact lt_irrefl _ hsum
  · intro h
    have : (fun ω : Ω => Probability.propIndicator (E ω)) = fun _ => (1 : ℝ) := by
      funext ω; simp [Probability.propIndicator, h ω]
    show Probability.avg (fun ω : Ω => Probability.propIndicator (E ω)) = 1
    rw [this]
    have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [Probability.avg, Finset.sum_const, nsmul_eq_mul, hcard]

end Helpers

/-! ## Definition 4.1: 2-prover one-round verifiers -/

/-- **GS Definition 4.1**: a `(Q₁, Q₂, Ω, A)`-2IP verifier is given by two
query maps `q₁ : Ω → Q₁`, `q₂ : Ω → Q₂` from the coin space, and a verdict predicate
`Verdict : Ω × A × A → {0,1}` (here a `Prop`-valued predicate on the coin and the two answers). -/
structure TwoIPVerifier (Q₁ Q₂ Ω A : Type*) [Fintype Ω] where
  /-- The query to the first prover. -/
  q₁ : Ω → Q₁
  /-- The query to the second prover. -/
  q₂ : Ω → Q₂
  /-- The verdict, as a function of the coin and both answers. -/
  verdict : Ω → A → A → Prop

namespace TwoIPVerifier

variable {Q₁ Q₂ Ω A : Type*} [Fintype Ω]

/-- The acceptance probability of a fixed pair of prover strategies,
`E_{r ← Ω}[Verdict(r, P₁(q₁(r)), P₂(q₂(r)))]` (GS Definition 4.1). -/
def winProb (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (P₂ : Q₂ → A) : ℝ :=
  Probability.eventProb fun r : Ω => V.verdict r (P₁ (V.q₁ r)) (P₂ (V.q₂ r))

theorem winProb_nonneg (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (P₂ : Q₂ → A) :
    0 ≤ V.winProb P₁ P₂ :=
  Probability.eventProb_nonneg _

theorem winProb_le_one (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (P₂ : Q₂ → A) :
    V.winProb P₁ P₂ ≤ 1 :=
  Probability.eventProb_le_one _

/-- **The value `ω(V)`** (GS Definition 4.1): the maximum of `winProb` over all pairs of prover
strategies. Modeled on `Games.Game.value`, but taken as a `Finset.sup'` over the (finite,
nonempty) type of strategy pairs rather than as `Finset.max'` of an image: the image formulation
needs a `DecidableEq ℝ` instance, and the two available ones (`Classical.decEq` from the ambient
`classical` tactic, and the one baked into the definition) then fight in every downstream
`unfold`. `sup'` needs no such instance. -/
def value (V : TwoIPVerifier Q₁ Q₂ Ω A) [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁]
    [DecidableEq Q₂] [Fintype A] [Nonempty A] : ℝ :=
  (Finset.univ : Finset ((Q₁ → A) × (Q₂ → A))).sup' Finset.univ_nonempty
    fun P => V.winProb P.1 P.2

section Value

variable [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂] [Fintype A] [Nonempty A]

/-- Every strategy pair is bounded by the value (GS Definition 4.1). -/
theorem winProb_le_value (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (P₂ : Q₂ → A) :
    V.winProb P₁ P₂ ≤ V.value :=
  Finset.le_sup' (f := fun P : (Q₁ → A) × (Q₂ → A) => V.winProb P.1 P.2)
    (Finset.mem_univ (P₁, P₂))

/-- The value is the *least* upper bound over strategy pairs (GS Definition 4.1). -/
theorem value_le_of_forall_strategy (V : TwoIPVerifier Q₁ Q₂ Ω A) {c : ℝ}
    (h : ∀ (P₁ : Q₁ → A) (P₂ : Q₂ → A), V.winProb P₁ P₂ ≤ c) : V.value ≤ c :=
  Finset.sup'_le _ _ fun P _ => h P.1 P.2

/-- The value is attained by some strategy pair. -/
theorem exists_strategy_winProb_eq_value (V : TwoIPVerifier Q₁ Q₂ Ω A) :
    ∃ (P₁ : Q₁ → A) (P₂ : Q₂ → A), V.winProb P₁ P₂ = V.value := by
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty (α := (Q₁ → A) × (Q₂ → A)))
    (fun P : (Q₁ → A) × (Q₂ → A) => V.winProb P.1 P.2)
  exact ⟨P.1, P.2, hP.symm⟩

theorem value_nonneg (V : TwoIPVerifier Q₁ Q₂ Ω A) : 0 ≤ V.value := by
  obtain ⟨P₁, P₂, hP⟩ := V.exists_strategy_winProb_eq_value
  exact hP ▸ V.winProb_nonneg P₁ P₂

theorem value_le_one (V : TwoIPVerifier Q₁ Q₂ Ω A) : V.value ≤ 1 :=
  V.value_le_of_forall_strategy fun P₁ P₂ => V.winProb_le_one P₁ P₂

end Value

/-- **Uniformity** (GS Definition 4.1, last sentence): for each `i`, the distribution of `qᵢ(r)`
for a uniform coin `r` is uniform over `Qᵢ`. -/
def Uniform (V : TwoIPVerifier Q₁ Q₂ Ω A) [Fintype Q₁] [Fintype Q₂] : Prop :=
  (∀ x : Q₁, Probability.eventProb (fun r : Ω => V.q₁ r = x) = 1 / (Fintype.card Q₁ : ℝ)) ∧
    (∀ y : Q₂, Probability.eventProb (fun r : Ω => V.q₂ r = y) = 1 / (Fintype.card Q₂ : ℝ))

/-! ### Fibers of the second query map -/

/-- The number of coins `r` with `q₂(r) = y`, i.e. `|q₂⁻¹(y)|` (GS, proof of Lemma 4.3). -/
def fiberCard (V : TwoIPVerifier Q₁ Q₂ Ω A) [DecidableEq Q₂] (y : Q₂) : ℕ :=
  (Finset.univ.filter fun r : Ω => V.q₂ r = y).card

section Fibers

variable [DecidableEq Q₂] [Fintype Q₂]

/-- The fibers of `q₂` partition the coin space. -/
theorem sum_fiberCard (V : TwoIPVerifier Q₁ Q₂ Ω A) :
    (∑ y : Q₂, V.fiberCard y) = Fintype.card Ω := by
  classical
  unfold fiberCard
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun r : Ω => V.q₂ r)
    (t := (Finset.univ : Finset Q₂)) (fun r _ => Finset.mem_univ _)]
  simp

/-- Uniformity of `q₂` in the form used below: every fiber has the same size. -/
theorem fiberCard_eq_of_uniform [Nonempty Ω] {V : TwoIPVerifier Q₁ Q₂ Ω A} [Fintype Q₁]
    (hV : V.Uniform) (y y' : Q₂) : V.fiberCard y = V.fiberCard y' := by
  classical
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 := hV.2 y
  have h2 := hV.2 y'
  rw [eventProb_eq_card_filter_div] at h1 h2
  have : ((V.fiberCard y : ℝ)) = ((V.fiberCard y' : ℝ)) := by
    unfold fiberCard
    field_simp at h1 h2
    rw [h1, h2]
  exact_mod_cast this

/-- The common fiber size times `|Q₂|` is `|Ω|`. -/
theorem fiberCard_mul_card_eq [Nonempty Ω] {V : TwoIPVerifier Q₁ Q₂ Ω A} [Fintype Q₁]
    (hV : V.Uniform) (y : Q₂) : V.fiberCard y * Fintype.card Q₂ = Fintype.card Ω := by
  classical
  rw [← V.sum_fiberCard]
  rw [Finset.sum_congr rfl (fun y' _ => fiberCard_eq_of_uniform hV y' y)]
  simp [mul_comm]

end Fibers

/-! ## Definition 4.2: the sampled verifier -/

/-- **GS's `Ω_S`, index-tagged** (GS Definition 4.2, with the typo `q₂(r) ∈ Q₁` corrected to
`q₂(r) ∈ S`): a sampled coin is a *pair* of an index `j : Fin N₁` — telling which of the `N₁`
sampled copies of `Q₂` the coin is being used for — and a coin `r` with `q₂(r) = S j`.

Tagging is essential: with a plain subset `{r | q₂ r ∈ Set.range S}` the multiplicities of the
sampled multiset `S` would be lost, and GS's identity `E_{r ∈ Ω_S}[ε_{q₂(r)}] = E_{q₂ ∈ S}[ε_{q₂}]`
(GS, proof of Lemma 4.3) would be false.

Declared as an `abbrev` (i.e. `@[reducible] def`) so that the `Fintype`/`DecidableEq` instances of
the underlying subtype apply verbatim and so that subtype coercions stay rewritable. -/
abbrev sampledCoins (V : TwoIPVerifier Q₁ Q₂ Ω A) {N₁ : ℕ} (S : Fin N₁ → Q₂) : Type _ :=
  {p : Fin N₁ × Ω // V.q₂ p.2 = S p.1}

section Sampled

variable [DecidableEq Q₂]

/-- **The `(S, Ω_S)`-sampled verifier `V|_{S,Ω_S}`** (GS Definition 4.2): a
`(Q₁, Fin N₁, Ω_S, A)`-2IP verifier. The second prover's question space is the *index* set
`Fin N₁` of the sampled multiset `S`, not `Set.range S`; see the module docstring. -/
def sampledFull (V : TwoIPVerifier Q₁ Q₂ Ω A) {N₁ : ℕ} (S : Fin N₁ → Q₂) :
    TwoIPVerifier Q₁ (Fin N₁) (V.sampledCoins S) A where
  q₁ := fun p => V.q₁ p.val.2
  q₂ := fun p => p.val.1
  verdict := fun p => V.verdict p.val.2

/-- **The `(S, T)`-sampled verifier `V|_{S,T}`** (GS Definition 4.2), for `T` a sampled multiset
of `N₂` elements of `Ω_S`. -/
def sampled (V : TwoIPVerifier Q₁ Q₂ Ω A) {N₁ : ℕ} (S : Fin N₁ → Q₂) {N₂ : ℕ}
    (T : Fin N₂ → V.sampledCoins S) : TwoIPVerifier Q₁ (Fin N₁) (Fin N₂) A where
  q₁ := fun j => V.q₁ (T j).val.2
  q₂ := fun j => (T j).val.1
  verdict := fun j => V.verdict (T j).val.2

end Sampled

/-! ## Lemma 4.3, completeness half (GS Lemma 4.3) -/

/-- A strategy pair wins with probability one exactly when it is accepted on every coin. -/
theorem winProb_eq_one_iff [Nonempty Ω] (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A)
    (P₂ : Q₂ → A) :
    V.winProb P₁ P₂ = 1 ↔ ∀ r : Ω, V.verdict r (P₁ (V.q₁ r)) (P₂ (V.q₂ r)) :=
  eventProb_eq_one_iff _

/-- `ω(V) = 1` exactly when some strategy pair is accepted on every coin. -/
theorem value_eq_one_iff [Nonempty Ω] (V : TwoIPVerifier Q₁ Q₂ Ω A) [Fintype Q₁] [Fintype Q₂]
    [DecidableEq Q₁] [DecidableEq Q₂] [Fintype A] [Nonempty A] :
    V.value = 1 ↔ ∃ (P₁ : Q₁ → A) (P₂ : Q₂ → A),
      ∀ r : Ω, V.verdict r (P₁ (V.q₁ r)) (P₂ (V.q₂ r)) := by
  constructor
  · intro h
    obtain ⟨P₁, P₂, hP⟩ := V.exists_strategy_winProb_eq_value
    exact ⟨P₁, P₂, (V.winProb_eq_one_iff P₁ P₂).mp (hP.trans h)⟩
  · rintro ⟨P₁, P₂, hP⟩
    refine le_antisymm V.value_le_one ?_
    have := V.winProb_le_value P₁ P₂
    rwa [(V.winProb_eq_one_iff P₁ P₂).mpr hP] at this

/-- **Lemma 4.3, completeness half, strategy level** (GS Lemma 4.3): a strategy pair accepted
on *every* coin of `V` induces one accepted on every coin of the sampled verifier `V|_{S,T}`. The
second prover reads the sampled question through `S`. -/
theorem sampled_verdict_of_forall [DecidableEq Q₂] (V : TwoIPVerifier Q₁ Q₂ Ω A) {N₁ N₂ : ℕ}
    (S : Fin N₁ → Q₂) (T : Fin N₂ → V.sampledCoins S) {P₁ : Q₁ → A} {P₂ : Q₂ → A}
    (hP : ∀ r : Ω, V.verdict r (P₁ (V.q₁ r)) (P₂ (V.q₂ r))) :
    ∀ j : Fin N₂, (V.sampled S T).verdict j (P₁ ((V.sampled S T).q₁ j))
      ((fun i => P₂ (S i)) ((V.sampled S T).q₂ j)) := by
  intro j
  have hq : V.q₂ (T j).val.2 = S (T j).val.1 := (T j).property
  simpa [sampled, hq] using hP (T j).val.2

/-- **Lemma 4.3, completeness half** (GS Lemma 4.3): if `ω(V) = 1`, then `ω(V|_{S,T}) = 1`
for every `S` and every nonempty `T`. -/
theorem sampled_value_eq_one [DecidableEq Q₂] [Fintype Q₂] [Nonempty Ω]
    (V : TwoIPVerifier Q₁ Q₂ Ω A) [Fintype Q₁] [DecidableEq Q₁] [Fintype A] [Nonempty A]
    (hV : V.value = 1) {N₁ N₂ : ℕ} (S : Fin N₁ → Q₂) (T : Fin N₂ → V.sampledCoins S)
    [Nonempty (Fin N₂)] :
    (V.sampled S T).value = 1 := by
  obtain ⟨P₁, P₂, hP⟩ := (V.value_eq_one_iff).mp hV
  exact (value_eq_one_iff (V.sampled S T)).mpr
    ⟨P₁, fun i => P₂ (S i), V.sampled_verdict_of_forall S T hP⟩

/-- The same statement for the intermediate verifier `V|_{S,Ω_S}` (GS Lemma 4.3). -/
theorem sampledFull_value_eq_one [DecidableEq Q₂] [Fintype Q₂] [Nonempty Ω]
    (V : TwoIPVerifier Q₁ Q₂ Ω A) [Fintype Q₁] [DecidableEq Q₁] [Fintype A] [Nonempty A]
    (hV : V.value = 1) {N₁ : ℕ} (S : Fin N₁ → Q₂) [Nonempty (V.sampledCoins S)] :
    (V.sampledFull S).value = 1 := by
  obtain ⟨P₁, P₂, hP⟩ := (V.value_eq_one_iff).mp hV
  refine (value_eq_one_iff (V.sampledFull S)).mpr ⟨P₁, fun i => P₂ (S i), ?_⟩
  intro p
  have hq : V.q₂ p.val.2 = S p.val.1 := p.property
  simpa [sampledFull, hq] using hP p.val.2

/-! ## The optimal second prover (GS, proof of Lemma 4.3) -/

section BestResponse

variable [DecidableEq Q₂] [Fintype Q₂]

/-- The *unnormalized* conditional acceptance mass of the answer `a` to the second question `y`,
against a fixed first-prover strategy `P₁`: the number of coins in the fiber `q₂⁻¹(y)` on which
the verdict accepts (GS, proof of Lemma 4.3). -/
def condMass (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (y : Q₂) (a : A) : ℝ :=
  ∑ r ∈ Finset.univ.filter fun r : Ω => V.q₂ r = y,
    Probability.propIndicator (V.verdict r (P₁ (V.q₁ r)) a)

omit [Fintype Q₂] in
theorem condMass_nonneg (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (y : Q₂) (a : A) :
    0 ≤ V.condMass P₁ y a := by
  classical
  refine Finset.sum_nonneg fun r _ => ?_
  by_cases h : V.verdict r (P₁ (V.q₁ r)) a <;> simp [Probability.propIndicator, h]

omit [Fintype Q₂] in
theorem condMass_le_fiberCard (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (y : Q₂) (a : A) :
    V.condMass P₁ y a ≤ (V.fiberCard y : ℝ) := by
  classical
  unfold condMass fiberCard
  calc ∑ r ∈ Finset.univ.filter fun r : Ω => V.q₂ r = y,
        Probability.propIndicator (V.verdict r (P₁ (V.q₁ r)) a)
      ≤ ∑ _r ∈ Finset.univ.filter fun r : Ω => V.q₂ r = y, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r _ => ?_
        by_cases h : V.verdict r (P₁ (V.q₁ r)) a <;> simp [Probability.propIndicator, h]
    _ = ((Finset.univ.filter fun r : Ω => V.q₂ r = y).card : ℝ) := by simp

omit [Fintype Q₂] in
/-- The mass of the *best* answer to `y`, i.e. of GS's optimal `P₂*(y)` (GS, proof of Lemma 4.3). -/
def bestMass (V : TwoIPVerifier Q₁ Q₂ Ω A) [Fintype A] [Nonempty A] (P₁ : Q₁ → A) (y : Q₂) : ℝ :=
  (Finset.univ : Finset A).sup' Finset.univ_nonempty (V.condMass P₁ y)

variable [Fintype A] [Nonempty A]

omit [Fintype Q₂] in
theorem condMass_le_bestMass (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (y : Q₂) (a : A) :
    V.condMass P₁ y a ≤ V.bestMass P₁ y :=
  Finset.le_sup' _ (Finset.mem_univ a)

omit [Fintype Q₂] in
theorem exists_condMass_eq_bestMass (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (y : Q₂) :
    ∃ a : A, V.condMass P₁ y a = V.bestMass P₁ y := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := A))
    (V.condMass P₁ y)
  exact ⟨a, ha.symm⟩

omit [Fintype Q₂] in
theorem bestMass_nonneg (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (y : Q₂) :
    0 ≤ V.bestMass P₁ y :=
  le_trans (V.condMass_nonneg P₁ y (Classical.arbitrary A))
    (V.condMass_le_bestMass P₁ y (Classical.arbitrary A))

omit [Fintype Q₂] in
theorem bestMass_le_fiberCard (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (y : Q₂) :
    V.bestMass P₁ y ≤ (V.fiberCard y : ℝ) := by
  obtain ⟨a, ha⟩ := V.exists_condMass_eq_bestMass P₁ y
  exact ha ▸ V.condMass_le_fiberCard P₁ y a

/-- The acceptance probability of the *best response* to a fixed `P₁` (GS, proof of Lemma 4.3). -/
def bestResponseProb (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) : ℝ :=
  (∑ y : Q₂, V.bestMass P₁ y) / (Fintype.card Ω : ℝ)

omit [Fintype A] [Nonempty A] in
/-- The acceptance probability, decomposed over the fibers of `q₂`. -/
theorem winProb_eq_sum_condMass (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (P₂ : Q₂ → A) :
    V.winProb P₁ P₂ = (∑ y : Q₂, V.condMass P₁ y (P₂ y)) / (Fintype.card Ω : ℝ) := by
  classical
  show Probability.avg (fun r : Ω => Probability.propIndicator (V.verdict r (P₁ (V.q₁ r)) (P₂ (V.q₂ r)))) = _
  unfold Probability.avg condMass
  congr 1
  rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset Ω)) (g := fun r : Ω => V.q₂ r)
    (f := fun r : Ω => Probability.propIndicator (V.verdict r (P₁ (V.q₁ r)) (P₂ (V.q₂ r))))]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [Finset.mem_filter] at hr
  rw [hr.2]

/-- **The optimal-`P₂` characterisation, upper half** (GS, proof of Lemma 4.3): no second prover
beats the pointwise best response. -/
theorem winProb_le_bestResponseProb (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (P₂ : Q₂ → A) :
    V.winProb P₁ P₂ ≤ V.bestResponseProb P₁ := by
  rw [winProb_eq_sum_condMass]
  unfold bestResponseProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun y _ => V.condMass_le_bestMass P₁ y (P₂ y)

/-- **The optimal-`P₂` characterisation, attainment half** (GS, proof of Lemma 4.3): the pointwise
best response *is* a strategy, so the bound above is achieved. -/
theorem exists_winProb_eq_bestResponseProb (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) :
    ∃ P₂ : Q₂ → A, V.winProb P₁ P₂ = V.bestResponseProb P₁ := by
  classical
  choose P₂ hP₂ using V.exists_condMass_eq_bestMass P₁
  refine ⟨P₂, ?_⟩
  rw [winProb_eq_sum_condMass]
  unfold bestResponseProb
  congr 1
  exact Finset.sum_congr rfl fun y _ => hP₂ y

variable [Fintype Q₁] [DecidableEq Q₁]

/-- The value is bounded by any uniform bound on best responses (GS, proof of Lemma 4.3). -/
theorem value_le_of_forall_bestResponseProb (V : TwoIPVerifier Q₁ Q₂ Ω A) {c : ℝ}
    (h : ∀ P₁ : Q₁ → A, V.bestResponseProb P₁ ≤ c) : V.value ≤ c :=
  V.value_le_of_forall_strategy fun P₁ P₂ => (V.winProb_le_bestResponseProb P₁ P₂).trans (h P₁)

theorem bestResponseProb_le_value (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) :
    V.bestResponseProb P₁ ≤ V.value := by
  obtain ⟨P₂, hP₂⟩ := V.exists_winProb_eq_bestResponseProb P₁
  exact hP₂ ▸ V.winProb_le_value P₁ P₂

/-- Contrapositive form: a large value is witnessed by a first-prover strategy with a large best
response. This is the direction the soundness union bound uses. -/
theorem exists_bestResponseProb_gt (V : TwoIPVerifier Q₁ Q₂ Ω A) {c : ℝ} (h : c < V.value) :
    ∃ P₁ : Q₁ → A, c < V.bestResponseProb P₁ := by
  by_contra hcon
  push Not at hcon
  exact absurd (V.value_le_of_forall_bestResponseProb hcon) (not_le.mpr h)

end BestResponse

/-! ### The conditional acceptance probabilities `ε_{q₂}` -/

section Epsilon

variable [DecidableEq Q₂] [Fintype Q₂] [Fintype A] [Nonempty A]

/-- **GS's `ε_{q₂}`** (GS, proof of Lemma 4.3): the acceptance probability of `V` conditioned on the
second question being `y`, with the second prover answering optimally against `P₁`. -/
def epsilon (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (y : Q₂) : ℝ :=
  V.bestMass P₁ y / (V.fiberCard y : ℝ)

omit [Fintype Q₂] in
theorem epsilon_nonneg (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (y : Q₂) :
    0 ≤ V.epsilon P₁ y :=
  div_nonneg (V.bestMass_nonneg P₁ y) (Nat.cast_nonneg _)

omit [Fintype Q₂] in
theorem epsilon_le_one (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (y : Q₂) :
    V.epsilon P₁ y ≤ 1 := by
  unfold epsilon
  rcases Nat.eq_zero_or_pos (V.fiberCard y) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact V.bestMass_le_fiberCard P₁ y

omit [Fintype Q₂] in
theorem epsilon_mem_Icc (V : TwoIPVerifier Q₁ Q₂ Ω A) (P₁ : Q₁ → A) (y : Q₂) :
    V.epsilon P₁ y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨V.epsilon_nonneg P₁ y, V.epsilon_le_one P₁ y⟩

variable [Fintype Q₁] [Nonempty Ω]

/-- **`E_{q₂ ∈ Q₂}[ε_{q₂}] = E_{r ∈ Ω}[ε_{q₂(r)}]`** (GS, proof of Lemma 4.3, first identity): for a
uniform verifier, the best-response probability against `P₁` is the average of the conditional
acceptance probabilities. -/
theorem bestResponseProb_eq_avg_epsilon {V : TwoIPVerifier Q₁ Q₂ Ω A} (hV : V.Uniform)
    (P₁ : Q₁ → A) : V.bestResponseProb P₁ = Probability.avg (V.epsilon P₁) := by
  classical
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hQ₂ : (Fintype.card Q₂ : ℝ) ≠ 0 := by
    have : Nonempty Q₂ := ⟨V.q₂ (Classical.arbitrary Ω)⟩
    exact_mod_cast Fintype.card_ne_zero
  have hk : ∀ y : Q₂, (V.fiberCard y : ℝ) * (Fintype.card Q₂ : ℝ) = (Fintype.card Ω : ℝ) := by
    intro y
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (fiberCard_mul_card_eq hV y)
  have hterm : ∀ y : Q₂, V.bestMass P₁ y / (V.fiberCard y : ℝ)
      = V.bestMass P₁ y * (Fintype.card Q₂ : ℝ) / (Fintype.card Ω : ℝ) := by
    intro y
    rw [← hk y]
    have hy : (V.fiberCard y : ℝ) ≠ 0 := by
      intro hy0
      have h := hk y
      rw [hy0, zero_mul] at h
      exact hΩ h.symm
    field_simp
  unfold bestResponseProb Probability.avg epsilon
  simp only [hterm]
  rw [← Finset.sum_div, ← Finset.sum_mul]
  field_simp

end Epsilon

end TwoIPVerifier

/-! ## The Chernoff step (GS, proof of Lemma 4.3) -/

section Chernoff

variable {Q : Type*} [Fintype Q] [Nonempty Q]

/-- Product-form factorization of the exponential moment of a sum along a uniformly random
sample `S : Fin N → Q`. This is `Probability.avg_randomFunction_prod_eq_prod_avg`
specialized to exponentials. -/
theorem avg_exp_sum_eq_prod_avg_exp {N : ℕ} (g : Q → ℝ) (lam : ℝ) :
    Probability.avg (fun S : Fin N → Q => Real.exp (lam * ∑ i : Fin N, g (S i)))
      = ∏ _i : Fin N, Probability.avg (fun y : Q => Real.exp (lam * g y)) := by
  classical
  have hpoint : ∀ S : Fin N → Q,
      Real.exp (lam * ∑ i : Fin N, g (S i)) = ∏ i : Fin N, Real.exp (lam * g (S i)) := by
    intro S
    rw [Finset.mul_sum, Real.exp_sum]
  rw [funext hpoint]
  exact Probability.avg_randomFunction_prod_eq_prod_avg
    (V := Fin N) (F := Q) (fun _ y => Real.exp (lam * g y))

/-- **Hoeffding's lemma, one coordinate.** For a `[0,1]`-valued observable on a finite uniform
sample space, the exponential moment of the centered observable is at most `exp(λ²/8)`.

This is the single analytic ingredient of the additive Chernoff bound used in the proof of
Lemma 4.3 ("a straightforward application of Chernoff bounds"); it is
`Probability.Chernoff.avg_exp_centered_le_exp_sq_div_eight`, proved by transporting mathlib's
sub-Gaussian lemma for `Icc`-valued mean-zero variables to the uniform measure on `Q`. -/
theorem avg_exp_centered_le_exp_sq_div_eight (f : Q → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1)
    (lam : ℝ) :
    Probability.avg (fun y : Q => Real.exp (lam * (f y - Probability.avg f))) ≤ Real.exp (lam ^ (2 : ℕ) / 8) :=
  Probability.Chernoff.avg_exp_centered_le_exp_sq_div_eight f hf lam

/-- The product-MGF bound for the centered sum of a uniform sample. -/
theorem avg_exp_centeredSum_le {N : ℕ} (f : Q → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1)
    (lam : ℝ) :
    Probability.avg (fun S : Fin N → Q =>
        Real.exp (lam * ∑ i : Fin N, (f (S i) - Probability.avg f)))
      ≤ Real.exp (lam ^ (2 : ℕ) * (N : ℝ) / 8) := by
  classical
  rw [avg_exp_sum_eq_prod_avg_exp (g := fun y => f y - Probability.avg f) (lam := lam)]
  calc ∏ _i : Fin N, Probability.avg (fun y : Q => Real.exp (lam * (f y - Probability.avg f)))
      ≤ ∏ _i : Fin N, Real.exp (lam ^ (2 : ℕ) / 8) := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
        · exact Probability.avg_nonneg fun y => Real.exp_nonneg _
        · exact avg_exp_centered_le_exp_sq_div_eight f hf lam
    _ = Real.exp (lam ^ (2 : ℕ) * (N : ℝ) / 8) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1
        ring

/-- **The Chernoff step of the proof of Lemma 4.3 in GS**: for `N` i.i.d. uniform samples from `Q`,
the probability that the sample average of a `[0,1]`-valued observable exceeds its mean by `a` is at
most `exp(−2a²N)`.

The paper writes the *multiplicative* Chernoff exponent `exp(−εN₁)`; this is the additive
(Hoeffding) form. -/
theorem eventProb_sampledAvg_gt_le_exp {N : ℕ} (hN : 0 < N) (f : Q → ℝ)
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {a : ℝ} (ha : 0 < a) :
    Probability.eventProb (fun S : Fin N → Q => Probability.avg f + a < Probability.avg (fun i : Fin N => f (S i)))
      ≤ Real.exp (-(2 * a ^ (2 : ℕ) * (N : ℝ))) := by
  classical
  set Sfn : (Fin N → Q) → ℝ := fun S => ∑ i : Fin N, (f (S i) - Probability.avg f) with hSfn
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have himp : ∀ S : Fin N → Q,
      Probability.avg f + a < Probability.avg (fun i : Fin N => f (S i)) → a * (N : ℝ) < Sfn S := by
    intro S hS
    rw [Probability.avg_fin_eq_sum_div] at hS
    have h1 : (Probability.avg f + a) * (N : ℝ) < ∑ i : Fin N, f (S i) := by
      rw [lt_div_iff₀ hNR] at hS
      linarith
    have h2 : Sfn S = (∑ i : Fin N, f (S i)) - (N : ℝ) * Probability.avg f := by
      simp [hSfn, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h2]
    nlinarith
  refine le_trans (Probability.eventProb_mono himp) ?_
  refine Probability.HadLintest.eventProb_centeredSum_gt_le_exp_neg_two_mul_sq Sfn ha ?_
  exact avg_exp_centeredSum_le (N := N) f hf (4 * a)

end Chernoff

namespace TwoIPVerifier

/-! ## Lemma 4.3, soundness half (GS Lemma 4.3 and its proof) -/

variable {Q₁ Q₂ Ω A : Type*} [Fintype Ω] [DecidableEq Q₂] [Fintype Q₂] [Fintype A] [Nonempty A]
  [Fintype Q₁] [DecidableEq Q₁]

omit [Fintype Q₂] [Fintype A] [Nonempty A] [Fintype Q₁] [DecidableEq Q₁] in
/-- Sums over the index-tagged sampled coin space `Ω_S`, unfolded into a double sum over the
sample index and the original coin space. -/
theorem sum_sampledCoins (V : TwoIPVerifier Q₁ Q₂ Ω A) {N₁ : ℕ} (S : Fin N₁ → Q₂)
    (F : Fin N₁ × Ω → ℝ) :
    (∑ p : V.sampledCoins S, F p.val)
      = ∑ i : Fin N₁, ∑ r : Ω, (if V.q₂ r = S i then F (i, r) else 0) := by
  rw [← Finset.sum_subtype (s := (Finset.univ : Finset (Fin N₁ × Ω)).filter
      fun p => V.q₂ p.2 = S p.1) (p := fun p : Fin N₁ × Ω => V.q₂ p.2 = S p.1)
    (fun p => by simp) F]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

omit [Fintype Q₂] [Fintype A] [Nonempty A] [Fintype Q₁] [DecidableEq Q₁] in
/-- The conditional mass of the sampled verifier `V|_{S,Ω_S}` at the sampled index `j` is the
conditional mass of `V` at the sampled question `S j`. This is where the index tagging of
`sampledCoins` pays off. -/
theorem condMass_sampledFull (V : TwoIPVerifier Q₁ Q₂ Ω A) {N₁ : ℕ} (S : Fin N₁ → Q₂)
    (P₁ : Q₁ → A) (j : Fin N₁) (a : A) :
    (V.sampledFull S).condMass P₁ j a = V.condMass P₁ (S j) a := by
  have hL : (V.sampledFull S).condMass P₁ j a
      = ∑ p : V.sampledCoins S, (if p.val.1 = j then
          Probability.propIndicator (V.verdict p.val.2 (P₁ (V.q₁ p.val.2)) a) else 0) := by
    unfold condMass
    rw [Finset.sum_filter]
    rfl
  have hR : V.condMass P₁ (S j) a
      = ∑ r : Ω, (if V.q₂ r = S j then
          Probability.propIndicator (V.verdict r (P₁ (V.q₁ r)) a) else 0) := by
    unfold condMass
    rw [Finset.sum_filter]
  rw [hL, hR, V.sum_sampledCoins S (fun p => if p.1 = j then
      Probability.propIndicator (V.verdict p.2 (P₁ (V.q₁ p.2)) a) else 0)]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : V.q₂ r = S j <;> simp [h]
  · intro i _ hij
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

omit [Fintype Q₂] [Fintype A] [Nonempty A] [Fintype Q₁] [DecidableEq Q₁] in
/-- The cardinality of the sampled coin space `Ω_S`, as a sum of fiber sizes. -/
theorem card_sampledCoins (V : TwoIPVerifier Q₁ Q₂ Ω A) {N₁ : ℕ} (S : Fin N₁ → Q₂) :
    Fintype.card (V.sampledCoins S) = ∑ j : Fin N₁, V.fiberCard (S j) := by
  classical
  show Fintype.card {p : Fin N₁ × Ω // V.q₂ p.2 = S p.1} = _
  rw [Fintype.card_subtype]
  unfold fiberCard
  rw [Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.card_filter]

omit [DecidableEq Q₁] in
/-- **`E_{r ∈ Ω_S}[ε_{q₂(r)}] = E_{q₂ ∈ S}[ε_{q₂}]`** (GS, proof of Lemma 4.3, second identity):
with the index-tagged sampled coin space, the best-response probability of `V|_{S,Ω_S}` is exactly
the average of `ε` over the sampled multiset. -/
theorem bestResponseProb_sampledFull_eq_avg_epsilon [Nonempty Ω]
    {V : TwoIPVerifier Q₁ Q₂ Ω A} (hV : V.Uniform) {N₁ : ℕ} (hN₁ : 0 < N₁) (S : Fin N₁ → Q₂)
    (P₁ : Q₁ → A) :
    (V.sampledFull S).bestResponseProb P₁ = Probability.avg fun j : Fin N₁ => V.epsilon P₁ (S j) := by
  classical
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hQ₂ : (Fintype.card Q₂ : ℝ) ≠ 0 := by
    have : Nonempty Q₂ := ⟨V.q₂ (Classical.arbitrary Ω)⟩
    exact_mod_cast Fintype.card_ne_zero
  have hk : ∀ y : Q₂, (V.fiberCard y : ℝ) * (Fintype.card Q₂ : ℝ) = (Fintype.card Ω : ℝ) := by
    intro y
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (fiberCard_mul_card_eq hV y)
  have hkne : ∀ y : Q₂, (V.fiberCard y : ℝ) ≠ 0 := by
    intro y hy
    have := hk y
    rw [hy, zero_mul] at this
    exact hΩ this.symm
  have hbest : ∀ j : Fin N₁, (V.sampledFull S).bestMass P₁ j = V.bestMass P₁ (S j) := by
    intro j
    unfold bestMass
    exact Finset.sup'_congr _ rfl fun a _ => V.condMass_sampledFull S P₁ j a
  have hcard : (Fintype.card (V.sampledCoins S) : ℝ)
      = (N₁ : ℝ) * (V.fiberCard (S ⟨0, hN₁⟩) : ℝ) := by
    rw [V.card_sampledCoins S]
    push_cast
    rw [Finset.sum_congr rfl fun j _ =>
      congrArg (Nat.cast : ℕ → ℝ) (fiberCard_eq_of_uniform hV (S j) (S ⟨0, hN₁⟩))]
    simp [Finset.sum_const, Finset.card_univ]
  unfold bestResponseProb Probability.avg epsilon
  rw [hcard, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun j _ => hbest j]
  rw [Finset.sum_div]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fiberCard_eq_of_uniform hV (S j) (S ⟨0, hN₁⟩)]
  have hNne : N₁ ≠ 0 := by omega
  have hNR : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNne
  field_simp

/-- **Lemma 4.3, soundness half, first part** (GS, proof of Lemma 4.3): for a uniform verifier of
value at most `ε`, a random sample `S` of size `N₁` leaves the value of `V|_{S,Ω_S}` above
`(3/2)ε` with probability at most `|A|^{|Q₁|} · exp(−εN₁/10)`.

This is the union bound over the `|A|^{|Q₁|}` first-prover strategies applied to the
**multiplicative** Chernoff bound `Probability.Chernoff.eventProb_avg_gt_three_halves_le`, exactly
as in the paper: the exponent is linear in `ε·N₁`, which is what makes the paper's
`N₁ = (c₁/ε)(|Q₁| log|A| + log(1/γ))` work. The additive (Hoeffding) bound
`eventProb_sampledAvg_gt_le_exp` would only give an exponent of order `ε²N₁` here, costing an
extra factor `1/ε` in `N₁`. -/
theorem eventProb_sampledFull_value_gt_le [Nonempty Ω] [Nonempty Q₂]
    {V : TwoIPVerifier Q₁ Q₂ Ω A} (hV : V.Uniform) {ε : ℝ}
    (hval : V.value ≤ ε) {N₁ : ℕ} (hN₁ : 0 < N₁) :
    Probability.eventProb (fun S : Fin N₁ → Q₂ => (3 / 2) * ε < (V.sampledFull S).value)
      ≤ ((Fintype.card A ^ Fintype.card Q₁ : ℕ) : ℝ) *
          Real.exp (-((1 / 10) * ε * (N₁ : ℝ))) := by
  classical
  have hmean : ∀ P₁ : Q₁ → A, Probability.avg (V.epsilon P₁) ≤ ε := by
    intro P₁
    rw [← bestResponseProb_eq_avg_epsilon hV P₁]
    exact (V.bestResponseProb_le_value P₁).trans hval
  have hmono : ∀ S : Fin N₁ → Q₂, (3 / 2) * ε < (V.sampledFull S).value →
      ∃ P₁ : Q₁ → A, (3 / 2) * ε < Probability.avg fun j : Fin N₁ => V.epsilon P₁ (S j) := by
    intro S hS
    obtain ⟨P₁, hP₁⟩ := (V.sampledFull S).exists_bestResponseProb_gt hS
    exact ⟨P₁, by rwa [bestResponseProb_sampledFull_eq_avg_epsilon hV hN₁ S P₁] at hP₁⟩
  calc Probability.eventProb (fun S : Fin N₁ → Q₂ => (3 / 2) * ε < (V.sampledFull S).value)
      ≤ Probability.eventProb (fun S : Fin N₁ → Q₂ => ∃ P₁ : Q₁ → A,
          (3 / 2) * ε < Probability.avg fun j : Fin N₁ => V.epsilon P₁ (S j)) :=
        Probability.eventProb_mono hmono
    _ ≤ ∑ P₁ : Q₁ → A, Probability.eventProb (fun S : Fin N₁ → Q₂ =>
          (3 / 2) * ε < Probability.avg fun j : Fin N₁ => V.epsilon P₁ (S j)) :=
        Probability.eventProb_exists_le_sum _
    _ ≤ ∑ _P₁ : Q₁ → A, Real.exp (-((1 / 10) * ε * (N₁ : ℝ))) := by
        refine Finset.sum_le_sum fun P₁ _ => ?_
        exact Probability.Chernoff.eventProb_avg_gt_three_halves_le (Q := Q₂) hN₁ (V.epsilon P₁)
          (V.epsilon_mem_Icc P₁) (hmean P₁)
    _ = ((Fintype.card A ^ Fintype.card Q₁ : ℕ) : ℝ) *
          Real.exp (-((1 / 10) * ε * (N₁ : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun]

omit [Fintype Q₂] in
/-- **Lemma 4.3, soundness half, second part** — footnote 9: for a fixed `S`,
a random `T` of size `N₂` drawn from `Ω_S` raises the value by more than `ε/2` with probability at
most `|A|^{|Q₁| + N₁} · exp(−ε²N₂/2)`. This is the additive Hoeffding bound
`eventProb_sampledAvg_gt_le_exp` combined with a union bound over strategy pairs of
`V|_{S,Ω_S}`.

The paper explicitly declines to prove this ("really a standard argument which has been observed
before in the context of PCPs", the proof of Lemma 4.3 in GS), sketching it only in footnote 9. -/
theorem eventProb_sampled_value_gt_le [Nonempty Ω] [Nonempty Q₂]
    {V : TwoIPVerifier Q₁ Q₂ Ω A} {ε : ℝ} (hε : 0 < ε) {N₁ : ℕ}
    (S : Fin N₁ → Q₂) [Nonempty (V.sampledCoins S)] {N₂ : ℕ} (hN₂ : 0 < N₂) :
    Probability.eventProb (fun T : Fin N₂ → V.sampledCoins S =>
        (V.sampledFull S).value + ε / 2 < (V.sampled S T).value)
      ≤ ((Fintype.card A ^ (Fintype.card Q₁ + N₁) : ℕ) : ℝ) *
          Real.exp (-(ε ^ (2 : ℕ) * (N₂ : ℝ) / 2)) := by
  classical
  let score : (Q₁ → A) → (Fin N₁ → A) → V.sampledCoins S → ℝ :=
    fun P₁ P₂ r => Probability.propIndicator
      (V.verdict r.val.2 (P₁ (V.q₁ r.val.2)) (P₂ r.val.1))
  have hscore (P₁ : Q₁ → A) (P₂ : Fin N₁ → A) (r : V.sampledCoins S) :
      score P₁ P₂ r ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : V.verdict r.val.2 (P₁ (V.q₁ r.val.2)) (P₂ r.val.1)
    · simp [score, Probability.propIndicator, h]
    · simp [score, Probability.propIndicator, h]
  have hfull (P₁ : Q₁ → A) (P₂ : Fin N₁ → A) :
      (V.sampledFull S).winProb P₁ P₂ = Probability.avg (score P₁ P₂) := by
    rfl
  have hsample (T : Fin N₂ → V.sampledCoins S) (P₁ : Q₁ → A) (P₂ : Fin N₁ → A) :
      (V.sampled S T).winProb P₁ P₂ = Probability.avg fun j : Fin N₂ => score P₁ P₂ (T j) := by
    rfl
  have hmono : ∀ T : Fin N₂ → V.sampledCoins S,
      (V.sampledFull S).value + ε / 2 < (V.sampled S T).value →
        ∃ P : (Q₁ → A) × (Fin N₁ → A),
          Probability.avg (score P.1 P.2) + ε / 2 <
            Probability.avg fun j : Fin N₂ => score P.1 P.2 (T j) := by
    intro T hT
    obtain ⟨P₁, P₂, hP⟩ := (V.sampled S T).exists_strategy_winProb_eq_value
    refine ⟨(P₁, P₂), ?_⟩
    have hle := (V.sampledFull S).winProb_le_value P₁ P₂
    rw [hfull] at hle
    rw [← hP, hsample] at hT
    linarith
  calc
    Probability.eventProb (fun T : Fin N₂ → V.sampledCoins S =>
        (V.sampledFull S).value + ε / 2 < (V.sampled S T).value)
        ≤ Probability.eventProb (fun T : Fin N₂ → V.sampledCoins S =>
            ∃ P : (Q₁ → A) × (Fin N₁ → A),
              Probability.avg (score P.1 P.2) + ε / 2 <
                Probability.avg fun j : Fin N₂ => score P.1 P.2 (T j)) :=
      Probability.eventProb_mono hmono
    _ ≤ ∑ P : (Q₁ → A) × (Fin N₁ → A),
        Probability.eventProb (fun T : Fin N₂ → V.sampledCoins S =>
          Probability.avg (score P.1 P.2) + ε / 2 <
            Probability.avg fun j : Fin N₂ => score P.1 P.2 (T j)) :=
      Probability.eventProb_exists_le_sum _
    _ ≤ ∑ _P : (Q₁ → A) × (Fin N₁ → A),
        Real.exp (-(ε ^ (2 : ℕ) * (N₂ : ℝ) / 2)) := by
      refine Finset.sum_le_sum fun P _ => ?_
      calc
        Probability.eventProb (fun T : Fin N₂ → V.sampledCoins S =>
            Probability.avg (score P.1 P.2) + ε / 2 <
              Probability.avg fun j : Fin N₂ => score P.1 P.2 (T j))
            ≤ Real.exp (-(2 * (ε / 2) ^ (2 : ℕ) * (N₂ : ℝ))) :=
          eventProb_sampledAvg_gt_le_exp hN₂ (score P.1 P.2) (hscore P.1 P.2)
            (half_pos hε)
        _ = Real.exp (-(ε ^ (2 : ℕ) * (N₂ : ℝ) / 2)) := by
          congr 1
          ring
    _ = ((Fintype.card A ^ (Fintype.card Q₁ + N₁) : ℕ) : ℝ) *
        Real.exp (-(ε ^ (2 : ℕ) * (N₂ : ℝ) / 2)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_add]

/-- **Lemma 4.3, soundness half** (GS Lemma 4.3), assembled: for a uniform verifier of value
at most `ε`, a jointly random `(S, T)` leaves `ω(V|_{S,T}) ≤ 2ε` except with probability at most
the sum of the two failure bounds above.

The joint sample space is the sigma type `Σ S, (Fin N₂ → Ω_S)`. Sampling *uniformly* from it is
the paper's two-stage process ("pick `S`, then pick `T` from `Ω_S`") precisely because
`|Ω_S| = N₁ · |Ω| / |Q₂|` does not depend on `S` once `q₂` is uniform (`card_sampledCoins`
together with `fiberCard_eq_of_uniform`); for a non-uniform `q₂` the two processes differ. -/
theorem eventProb_sampled_value_gt_two_mul [Nonempty Ω] [Nonempty Q₂]
    {V : TwoIPVerifier Q₁ Q₂ Ω A} (hV : V.Uniform) {ε : ℝ} (hε : 0 < ε) (hval : V.value ≤ ε)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    [∀ S : Fin N₁ → Q₂, Nonempty (V.sampledCoins S)] :
    Probability.eventProb (fun ST : Σ S : Fin N₁ → Q₂, Fin N₂ → V.sampledCoins S =>
        2 * ε < (V.sampled ST.1 ST.2).value)
      ≤ ((Fintype.card A ^ Fintype.card Q₁ : ℕ) : ℝ) *
            Real.exp (-((1 / 10) * ε * (N₁ : ℝ))) +
          ((Fintype.card A ^ (Fintype.card Q₁ + N₁) : ℕ) : ℝ) *
            Real.exp (-(ε ^ (2 : ℕ) * (N₂ : ℝ) / 2)) := by
  classical
  let coinCard := N₁ * V.fiberCard (Classical.arbitrary Q₂)
  let sampleCard := coinCard ^ N₂
  have hcoinCard (S : Fin N₁ → Q₂) :
      Fintype.card (V.sampledCoins S) = coinCard := by
    rw [V.card_sampledCoins S]
    calc
      (∑ j : Fin N₁, V.fiberCard (S j)) =
          ∑ _j : Fin N₁, V.fiberCard (Classical.arbitrary Q₂) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact fiberCard_eq_of_uniform hV (S j) (Classical.arbitrary Q₂)
      _ = coinCard := by simp [coinCard]
  have hsampleCard (S : Fin N₁ → Q₂) :
      Fintype.card (Fin N₂ → V.sampledCoins S) = sampleCard := by
    simp only [Fintype.card_fun, Fintype.card_fin, hcoinCard, sampleCard]
  have hsampleCard_pos : 0 < sampleCard := by
    let S₀ : Fin N₁ → Q₂ := Classical.arbitrary _
    rw [← hsampleCard S₀]
    exact Fintype.card_pos
  have hfubini (E : (Σ S : Fin N₁ → Q₂, Fin N₂ → V.sampledCoins S) → Prop) :
      Probability.eventProb E = Probability.avg fun S : Fin N₁ → Q₂ =>
        Probability.eventProb fun T : Fin N₂ → V.sampledCoins S => E ⟨S, T⟩ := by
    change Probability.avg (fun ST => Probability.propIndicator (E ST)) =
      Probability.avg fun S : Fin N₁ → Q₂ =>
        Probability.avg fun T : Fin N₂ → V.sampledCoins S => Probability.propIndicator (E ⟨S, T⟩)
    exact Probability.avg_sigma_eq_avg_avg_of_card_eq sampleCard hsampleCard hsampleCard_pos
      (fun S T => Probability.propIndicator (E ⟨S, T⟩))
  let badS : (Fin N₁ → Q₂) → Prop :=
    fun S => (3 / 2) * ε < (V.sampledFull S).value
  let badT : (S : Fin N₁ → Q₂) → (Fin N₂ → V.sampledCoins S) → Prop :=
    fun S T => (V.sampledFull S).value + ε / 2 < (V.sampled S T).value
  have hsplit : ∀ ST : Σ S : Fin N₁ → Q₂, Fin N₂ → V.sampledCoins S,
      2 * ε < (V.sampled ST.1 ST.2).value → badS ST.1 ∨ badT ST.1 ST.2 := by
    intro ST hST
    by_cases hS : badS ST.1
    · exact Or.inl hS
    · right
      have hS' : (V.sampledFull ST.1).value ≤ (3 / 2) * ε := by
        simpa only [badS, not_lt] using hS
      by_contra hT
      have hT' : (V.sampled ST.1 ST.2).value ≤
          (V.sampledFull ST.1).value + ε / 2 := by
        simpa only [badT, not_lt] using hT
      linarith
  let boundS := ((Fintype.card A ^ Fintype.card Q₁ : ℕ) : ℝ) *
    Real.exp (-((1 / 10) * ε * (N₁ : ℝ)))
  let boundT := ((Fintype.card A ^ (Fintype.card Q₁ + N₁) : ℕ) : ℝ) *
    Real.exp (-(ε ^ (2 : ℕ) * (N₂ : ℝ) / 2))
  have hboundS : Probability.eventProb badS ≤ boundS := by
    exact eventProb_sampledFull_value_gt_le hV hval hN₁
  have hboundT (S : Fin N₁ → Q₂) : Probability.eventProb (badT S) ≤ boundT := by
    exact eventProb_sampled_value_gt_le hε S hN₂
  calc
    Probability.eventProb (fun ST : Σ S : Fin N₁ → Q₂, Fin N₂ → V.sampledCoins S =>
        2 * ε < (V.sampled ST.1 ST.2).value)
        ≤ Probability.eventProb (fun ST : Σ S : Fin N₁ → Q₂, Fin N₂ → V.sampledCoins S =>
            badS ST.1 ∨ badT ST.1 ST.2) :=
      Probability.eventProb_mono hsplit
    _ = Probability.avg fun S : Fin N₁ → Q₂ =>
        Probability.eventProb fun T : Fin N₂ → V.sampledCoins S => badS S ∨ badT S T :=
      hfubini _
    _ ≤ Probability.avg fun S : Fin N₁ → Q₂ => Probability.propIndicator (badS S) + boundT := by
      refine Probability.avg_le_avg fun S => ?_
      calc
        Probability.eventProb (fun T : Fin N₂ → V.sampledCoins S => badS S ∨ badT S T)
            ≤ Probability.eventProb (fun _T : Fin N₂ → V.sampledCoins S => badS S) +
                Probability.eventProb (badT S) :=
          Probability.eventProb_or_le _ _
        _ = Probability.propIndicator (badS S) + Probability.eventProb (badT S) := by
          rw [Probability.eventProb_const]
        _ ≤ Probability.propIndicator (badS S) + boundT :=
          add_le_add_right (hboundT S) _
    _ = Probability.eventProb badS + boundT := by
      rw [Probability.avg_add, Probability.avg_const]
      rfl
    _ ≤ boundS + boundT := add_le_add_left hboundS _
    _ = ((Fintype.card A ^ Fintype.card Q₁ : ℕ) : ℝ) *
            Real.exp (-((1 / 10) * ε * (N₁ : ℝ))) +
          ((Fintype.card A ^ (Fintype.card Q₁ + N₁) : ℕ) : ℝ) *
            Real.exp (-(ε ^ (2 : ℕ) * (N₂ : ℝ) / 2)) := by
      rfl

end TwoIPVerifier

end

end
end PCP.GoldreichSudan
