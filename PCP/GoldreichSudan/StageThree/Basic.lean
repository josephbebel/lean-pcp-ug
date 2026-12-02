import PCP.GoldreichSudan.StageTwo
import Probability.Events.Chernoff
import PCP.Verifier.AsymptoticScale
import PCP.Verifier.ThreeSAT
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Goldreich–Sudan §4.2.4 — the 3-prover MIP, Stage III

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

This file formalizes Stage III (GS §4.2.4) together with the facts the proof of Lemma 4.5 takes
from it: the reduced-randomness verifier `W_{S₁,S₂,T}`, its randomness complexity `log₂|T|`, its
perfect completeness, and **Lemma 4.12**. Lemma 4.5 itself and its corollaries are in
`PCP.GoldreichSudan.StageThree.MIP`.

All probabilities are finite uniform averages `Probability.eventProb` / `Probability.avg`; no
`PMF`, no measure theory. Concentration is the *multiplicative* Chernoff bound
`Probability.Chernoff.eventProb_sum_gt_le_exp`, used at the explicit rate `λ = 1/10`; no additive
Hoeffding.

## Modeling choices

* **`T` is index-tagged**, exactly as `S₁, S₂` are in `PCP.GoldreichSudan.StageTwo` and as the
  sampled coin sets are in `TwoIPVerifier.sampledCoins`. GS write `T ⊆ {(r₁,r₂) | …}`, but
  `T` is *sampled* — it is a multiset of `|T|` i.i.d. uniform draws from that set — and reading it
  as a plain subset destroys the multiplicities (recorded as `PCP/GoldreichSudan/ERRATA.md` E31).
  Here `T` is an indexed family `Fin N_T → Ω_{S₁,S₂}` and "pick `(r₁,r₂) ∈ T` uniformly" is
  "pick `k : Fin N_T` uniformly and use `T k`". The verifier's coin space is therefore literally
  `Fin N_T`, so its randomness complexity is `log₂ N_T = log₂|T|` on the nose
  (`stageThreeRandomBits`, GS §4.2.4).
* **The `T`-sample space is `Ω_{S₁,S₂} = {(r₁,r₂) | q(r₁) = q(r₂) ∧ q_i(r_i) ∈ S_i}`, itself
  index-tagged** (`stageThreeSpace`), so a coin `r_i` carries the index `j_i` of the sampled copy
  of `q_i(r_i)` it is being used for. This is the same tagging as `StageTwo.taggedCoins`, applied
  to both coordinates at once and intersected with the coincidence condition `q(r₁) = q(r₂)` of
  `ThreeProverAbstract.coincidingPairs`.
* **Uniform sampling from `Ω_{S₁,S₂}` is *not* the same distribution as `W_{S₁,S₂}`'s
  two-step process.** `StageTwo.restrictedAcceptProb` (GS's `W_{S₁,S₂}`, GS §4.2.3)
  picks the common question `q ∈ Q` *uniformly* and then `r₁, r₂` conditionally independently;
  uniform sampling from `Ω_{S₁,S₂}` instead weights each question `x` by
  `|{r | q(r) = x ∧ q₁(r) ∈ S₁}| · |{r | q(r) = x ∧ q₂(r) ∈ S₂}|`. The two agree exactly when
  those fiber products are the same for every `x`. Claim 4.10's estimate (GS, proof of Claim 4.10)
  controls the discrepancy, and is the reason Lemma 4.12's `7ε` is one `ε` worse than Lemma 4.9's
  `6ε`. The `T`-sampling bound (`eventProb_exists_stageThreeAcceptProb_gt_le`) is stated against
  the *uniform-on-`Ω_{S₁,S₂}`* soundness `hgood`; Lemma 4.12 relates it to `restrictedAcceptProb`
  through the product-fiber comparison below.
* **The union bound is over `|A|^{|Q|} · |A₁|^{|S₁|} · |A₂|^{|S₂|} strategy triples**, exactly as
  GS's parameter `|T| = O(|Q|log|A| + |S₁|log|A₁| + |S₂|log|A₂|)` anticipates. This is only
  correct because `W_{S₁,S₂,T}` never reads `P₁` outside `S₁` nor `P₂` outside `S₂`:
  `stageThreeAccept_iff_idx` proves that factorization, replacing
  `P₁ : Q₁ → A₁` by `P₁ ∘ S₁ : Fin N₁ → A₁`.
* **Lemma 4.5 is a statement about probabilistic polynomial-time, length-preserving reductions,
  and this library has no model of computation for it.** As in `PCP.GoldreichSudan.GapPCS`
  (Lemmas A.2/A.3) and `PCP.GoldreichSudan.ThreeProver` (Definition 4.4), what is
  captured here is the *extensional* content only: `RandomizedReduction` records a family of
  maps from `n`-bit instances to target instances at source index `n`, together with an intrinsic
  target-length function, its `ℓ(n)` upper bound, and the one-sided error guarantee, but says
  **nothing** about polynomial-time computability of that family.

## Defects in the source

* **GS Lemma 4.12 has an unbalanced brace**: it reads
  `O(|Q| max{log |A|, log |Q|}`, with the closing parenthesis of `O(·)` missing. Read as
  `O(|Q| · max{log |A|, log |Q|})`, the same defect as GS Lemma 4.9 (see
  `PCP.GoldreichSudan.StageTwo`).
* **GS §4.2.4 writes `q(r₁) = q(r₁)`** in the definition of the set `T` is drawn from,
  where `q(r₁) = q(r₂)` is meant.
* **GS explicitly decline to prove Lemma 4.12** (GS §4.2.4: "It is also easy to see (as in
  the second part of the proof of Lemma 4.3) that if `T` is chosen randomly of sufficiently large
  size then its soundness remains low. **We skip this proof**"). The `T`-sampling half is
  reconstructed here (`eventProb_exists_stageThreeAcceptProb_gt_le`), and the complete
  lemma is `lemma412`.
* **Footnote 9, which is the missing proof, uses the additive Chernoff bound**
  at deviation `ε/2` with rate `exp(−εN₂)` and union bound `|A|^{|Q₁|+|S|}`. The bound proved
  here is the multiplicative one at rate `exp(−εN_T/30)`, the form provided by
  `Probability.Chernoff`; the union-bound factor is the same up to GS's own conflation of
  `|Q₁|` with `|S₁|` in that footnote.

## Main definitions

* `AbstractedVerifier.stageThreeSpace` — the index-tagged set `Ω_{S₁,S₂}` that `T` samples from
  (GS §4.2.4).
* `AbstractedVerifier.stageThreeAccept`, `stageThreeAcceptProb` — the verifier `W_{S₁,S₂,T}`
  (GS §4.2.4).
* `AbstractedVerifier.stageThreeAcceptIdx` — the same acceptance predicate expressed through the
  *restricted* strategies `Fin N₁ → A₁`, `Fin N₂ → A₂`, which is what the union bound ranges over.
* `AbstractedVerifier.stageThreeRandomBits` — `log₂|T|` (GS §4.2.4).
* `AbstractedVerifier.StageThreeYes`, `StageThreeNo` — the promise problem `Π` of Lemma 4.5's
  proof (GS, proof of Lemma 4.5).
* `RandomizedReduction` — the extensional content of an `ℓ(n)`-length-preserving randomized
  reduction (GS §4.2); see the modeling note above.

## Main results

* `AbstractedVerifier.stageThreeAcceptProb_eq_one` — **perfect completeness of `W_{S₁,S₂,T}`**
  for every `S₁, S₂, T`.
* `AbstractedVerifier.eventProb_exists_stageThreeAcceptProb_gt_le` — **the `T`-sampling half of
  Lemma 4.12**, the half GS skip: the multiplicative Chernoff bound at rate `λ = 1/10` plus the
  union bound over the `|A|^{|Q|}·|A₁|^{N₁}·|A₂|^{N₂}` strategy triples.
* `AbstractedVerifier.lemma412` — **Lemma 4.12**.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

/-! ## The rate-`1/10` multiplicative Chernoff instance

GS's own proof of the `T`-sampling step is footnote 9, which uses an additive
Chernoff bound at deviation `ε/2`. Here concentration comes from the *multiplicative*
bound `Probability.Chernoff.eventProb_sum_gt_le_exp`, whose headline instantiation is at deviation
factor `3/2`. Factor `3/2` is too lossy here — it would turn Lemma 4.9's `6ε` into `9ε`, not `7ε` —
so the general-`λ` form is instantiated directly at `λ = 1/10`, which turns mean `6ε` into threshold
`7ε` at rate `exp(−εN/30)`. -/

section RateOneTenth

/-- `exp(1/10) ≤ 10/9`, by the elementary bound `1 + x ≤ exp x` at `x = -1/10` and inversion.
(Numerically `exp(1/10) = 1.10517…` and `10/9 = 1.1111…`.) This mirrors
`Probability.Chernoff.exp_two_fifths_le`. -/
theorem exp_one_tenth_le : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
  have hlow : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10)) := by
    have h := Real.add_one_le_exp (-(1 / 10) : ℝ)
    linarith
  have hpos : (0 : ℝ) < Real.exp (-(1 / 10)) := Real.exp_pos _
  have hinv : Real.exp (1 / 10 : ℝ) = (Real.exp (-(1 / 10)))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  rw [hinv, inv_le_comm₀ hpos (by norm_num)]
  calc (10 / 9 : ℝ)⁻¹ = 9 / 10 := by norm_num
    _ ≤ Real.exp (-(1 / 10)) := hlow

/-- The exponent arithmetic at rate `λ = 1/10`, mean `m ≤ 6ε` and threshold `7εN`:

`-(1/10)·(7εN) + (E − 1)·m·N ≤ −(εN/30)` whenever `E ≤ 10/9`.

Numerically `−0.7 + (1/9)·6 = −0.7 + 0.666… = −0.0333… = −1/30`. -/
theorem stageThree_exponent_le {E m ε N : ℝ} (hE : E ≤ 10 / 9) (hm0 : 0 ≤ m) (hmε : m ≤ 6 * ε)
    (hN : 0 ≤ N) : -(1 / 10 : ℝ) * (7 * ε * N) + (E - 1) * m * N ≤ -(ε * N / 30) := by
  have hmN : 0 ≤ m * N := mul_nonneg hm0 hN
  have hmNle : m * N ≤ 6 * ε * N := mul_le_mul_of_nonneg_right hmε hN
  nlinarith [mul_nonneg (sub_nonneg.mpr hE) hmN]

variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- **The `T`-sampling concentration bound, sum form.** For `[0,1]`-valued `f` of mean at most
`6ε` and `N` i.i.d. uniform samples, `Pr[∑ f(T k) > 7εN] ≤ exp(−εN/30)`.

This is `Probability.Chernoff.eventProb_sum_gt_le_exp` at `λ = 1/10`, `t = 7εN`, together with
`exp_one_tenth_le` and `stageThree_exponent_le`. -/
theorem eventProb_sum_gt_seven_le {N : ℕ} (f : Y → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hμ : Probability.avg f ≤ 6 * ε) :
    Probability.eventProb (fun T : Fin N → Y => 7 * ε * (N : ℝ) < ∑ k : Fin N, f (T k))
      ≤ Real.exp (-(ε * (N : ℝ) / 30)) := by
  have hm0 : 0 ≤ Probability.avg f := (Probability.Chernoff.avg_mem_Icc f hf).1
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  refine (Probability.Chernoff.eventProb_sum_gt_le_exp (N := N) f hf (lam := 1 / 10)
    (t := 7 * ε * (N : ℝ)) (by norm_num)).trans ?_
  exact Real.exp_le_exp.mpr (stageThree_exponent_le exp_one_tenth_le hm0 hμ hN)

/-- **The `T`-sampling concentration bound, average form**: `Pr[avg_k f(T k) > 7ε] ≤
exp(−εN/30)`. -/
theorem eventProb_avg_gt_seven_le {N : ℕ} (hN : 0 < N) (f : Y → ℝ)
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hμ : Probability.avg f ≤ 6 * ε) :
    Probability.eventProb (fun T : Fin N → Y => 7 * ε < Probability.avg fun k : Fin N => f (T k))
      ≤ Real.exp (-(ε * (N : ℝ) / 30)) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine le_trans (Probability.eventProb_mono (F := fun T : Fin N → Y =>
    7 * ε * (N : ℝ) < ∑ k : Fin N, f (T k)) ?_) (eventProb_sum_gt_seven_le f hf hμ)
  intro T hT
  rw [Probability.avg_fin_eq_sum_div, lt_div_iff₀ hNR] at hT
  exact hT

end RateOneTenth

namespace AbstractedVerifier

variable {Q Q₁ Q₂ A A₁ A₂ Ω : Type*} [Fintype Ω] [DecidableEq Q] [DecidableEq Q₁]
  [DecidableEq Q₂]

/-! ## §4.2.4: the verifier `W_{S₁,S₂,T}` -/

/-- **The set `T` is sampled from** (GS §4.2.4):
`Ω_{S₁,S₂} = {(r₁,r₂) | q(r₁) = q(r₂) ∧ q₁(r₁) ∈ S₁ ∧ q₂(r₂) ∈ S₂}`, index-tagged in both
coordinates so that the multiplicities of the sampled families `S₁, S₂` are kept (see the module
docstring, and `PCP.GoldreichSudan.StageTwo`'s `taggedCoins`).

(The paper prints `q(r₁) = q(r₁)` here; `q(r₁) = q(r₂)` is meant.) -/
abbrev stageThreeSpace (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) : Type _ :=
  {p : (Fin N₁ × Ω) × (Fin N₂ × Ω) //
    (V.q₁ p.1.2 = S₁ p.1.1 ∧ V.q₂ p.2.2 = S₂ p.2.1) ∧ V.q p.1.2 = V.q p.2.2}

/-- **`W_{S₁,S₂,T}`'s acceptance condition, in restricted-strategy form** (GS §4.2.4).

`W_{S₁,S₂,T}` reads `P₁` only at questions of `S₁` and `P₂` only at questions of `S₂`, so its
acceptance depends on the second and third provers only through the *restricted* strategies
`g₁ = P₁ ∘ S₁ : Fin N₁ → A₁` and `g₂ = P₂ ∘ S₂ : Fin N₂ → A₂`. Stating the predicate in this form
is what makes the union bound of Lemma 4.12 range over
`|A|^{|Q|}·|A₁|^{|S₁|}·|A₂|^{|S₂|}` triples rather than over all of `Q₁ → A₁`, `Q₂ → A₂`; the
equivalence with the unrestricted form is `stageThreeAccept_iff_idx`. -/
def stageThreeAcceptIdx (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (P : Q → A) (g₁ : Fin N₁ → A₁) (g₂ : Fin N₂ → A₂)
    (u : V.stageThreeSpace S₁ S₂) : Prop :=
  V.V₁ u.val.1.2 (P (V.q u.val.1.2)) (g₁ u.val.1.1) ∧
    V.V₂ u.val.2.2 (P (V.q u.val.2.2)) (g₂ u.val.2.1)

/-- **`W_{S₁,S₂,T}`** (GS §4.2.4): on coin `k`, take `(r₁,r₂) = T k`, query
`q = q(r₁) = q(r₂)`, `q₁ = q₁(r₁)`, `q₂ = q₂(r₂)`, and accept iff
`V₁(r₁, a, a₁) ∧ V₂(r₂, a, a₂)`.

The coin space is `Fin N_T`, i.e. "pick `(r₁,r₂) ∈ T` uniformly at random". -/
def stageThreeAccept (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ NT : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (T : Fin NT → V.stageThreeSpace S₁ S₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) (k : Fin NT) : Prop :=
  V.V₁ (T k).val.1.2 (P (V.q (T k).val.1.2)) (P₁ (V.q₁ (T k).val.1.2)) ∧
    V.V₂ (T k).val.2.2 (P (V.q (T k).val.2.2)) (P₂ (V.q₂ (T k).val.2.2))

/-- **`W_{S₁,S₂,T}`'s acceptance probability** for a fixed strategy triple. -/
def stageThreeAcceptProb (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ NT : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (T : Fin NT → V.stageThreeSpace S₁ S₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) : ℝ :=
  Probability.eventProb (V.stageThreeAccept S₁ S₂ T P P₁ P₂)

/-- **The randomness complexity of `W_{S₁,S₂,T}`** (GS §4.2.4: "It is obvious that the
verifier uses `log₂|T|` random bits"). The coin space is literally `Fin N_T = T`'s index set, so
this is `log₂` of its cardinality — see `stageThreeRandomBits_eq`. -/
def stageThreeRandomBits (NT : ℕ) : ℝ := Real.logb 2 (NT : ℝ)

/-- GS §4.2.4 on the nose: the randomness complexity is `log₂` of the size of the
verifier's coin space. -/
theorem stageThreeRandomBits_eq (NT : ℕ) :
    stageThreeRandomBits NT = Real.logb 2 (Fintype.card (Fin NT) : ℝ) := by
  rw [stageThreeRandomBits, Fintype.card_fin]

omit [DecidableEq Q] [DecidableEq Q₁] [DecidableEq Q₂] in
/-- **The restriction identity**: `W_{S₁,S₂,T}` only ever reads `P₁` at questions of `S₁` and
`P₂` at questions of `S₂`, so its acceptance predicate factors through `P₁ ∘ S₁` and `P₂ ∘ S₂`.
This is what justifies Lemma 4.12's union bound over
`|A|^{|Q|}·|A₁|^{|S₁|}·|A₂|^{|S₂|}` triples. -/
theorem stageThreeAccept_iff_idx (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ NT : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (T : Fin NT → V.stageThreeSpace S₁ S₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) (k : Fin NT) :
    V.stageThreeAccept S₁ S₂ T P P₁ P₂ k
      ↔ V.stageThreeAcceptIdx S₁ S₂ P (fun j => P₁ (S₁ j)) (fun j => P₂ (S₂ j)) (T k) := by
  unfold stageThreeAccept stageThreeAcceptIdx
  rw [(T k).property.1.1, (T k).property.1.2]

omit [DecidableEq Q] [DecidableEq Q₁] [DecidableEq Q₂] in
/-- The acceptance probability, rewritten through the restricted strategies. -/
theorem stageThreeAcceptProb_eq_idx (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ NT : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (T : Fin NT → V.stageThreeSpace S₁ S₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) :
    V.stageThreeAcceptProb S₁ S₂ T P P₁ P₂
      = Probability.eventProb (fun k : Fin NT =>
          V.stageThreeAcceptIdx S₁ S₂ P (fun j => P₁ (S₁ j)) (fun j => P₂ (S₂ j)) (T k)) := by
  unfold stageThreeAcceptProb
  exact eventProb_congr' (V.stageThreeAccept_iff_idx S₁ S₂ T P P₁ P₂)

/-! ### The product-fiber distribution of the Stage III sample space -/

/-- Reindex the Stage III sample space `Ω_{S₁,S₂}` by its common question. The fiber over `x` is
the product of the two tagged conditional coin spaces used by the restricted verifier. -/
def stageThreeSpaceEquivSigma (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    [Fintype Q] {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) :
    V.stageThreeSpace S₁ S₂ ≃
      Σ x : Q, taggedCoinsAt V.q V.q₁ S₁ x × taggedCoinsAt V.q V.q₂ S₂ x where
  toFun u := ⟨V.q u.val.1.2,
    ⟨⟨u.val.1, rfl, u.property.1.1⟩,
      ⟨u.val.2, u.property.2.symm, u.property.1.2⟩⟩⟩
  invFun z := ⟨(z.2.1.val, z.2.2.val),
    ⟨⟨z.2.1.property.2, z.2.2.property.2⟩,
      z.2.1.property.1.trans z.2.2.property.1.symm⟩⟩
  left_inv u := by
    apply Subtype.ext
    rfl
  right_inv z := by
    rcases z with ⟨x, p₁, p₂⟩
    rcases p₁ with ⟨p₁, hp₁⟩
    rcases hp₁ with ⟨hp₁q, hp₁s⟩
    subst x
    apply Sigma.ext rfl
    rfl

/-- The cardinality identity induced by `stageThreeSpaceEquivSigma`. -/
theorem card_stageThreeSpace_eq_sum_fiber_products [Fintype Q]
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) :
    (Fintype.card (V.stageThreeSpace S₁ S₂) : ℝ) =
      ∑ x : Q, fiberTotal V.q V.q₁ S₁ x * fiberTotal V.q V.q₂ S₂ x := by
  classical
  rw [Fintype.card_congr (stageThreeSpaceEquivSigma V S₁ S₂)]
  simp [fiberTotal]

/-- The unnormalized mass of an event on one tagged conditional fiber is its fiber cardinality
times its conditional probability.  This includes the empty-fiber case. -/
theorem sum_taggedCoinsAt_indicator_eq_fiberTotal_mul_condProbAt
    [Fintype Q] {Q' : Type*} [DecidableEq Q'] (qmap : Ω → Q) (qq : Ω → Q') {N : ℕ}
    (S : Fin N → Q') (x : Q) (E : Ω → Prop) :
    (∑ p : taggedCoinsAt qmap qq S x, Probability.propIndicator (E p.val.2)) =
      fiberTotal qmap qq S x * condProbAt qmap qq S x E := by
  classical
  unfold fiberTotal condProbAt
  rw [eventProb_eq_sum_propIndicator_div]
  by_cases hcard : (Fintype.card (taggedCoinsAt qmap qq S x) : ℝ) = 0
  · have hzero : Fintype.card (taggedCoinsAt qmap qq S x) = 0 := by exact_mod_cast hcard
    haveI : IsEmpty (taggedCoinsAt qmap qq S x) := Fintype.card_eq_zero_iff.mp hzero
    simp [hcard]
  · field_simp

/-- After reindexing by the common question, the Stage III acceptance count is
`∑_x |fiber₁(x)|·|fiber₂(x)|·Pr₁[V₁ | x]·Pr₂[V₂ | x]`: the product of the two conditional
acceptance probabilities, weighted by the product of the fiber cardinalities. -/
theorem sum_stageThreeIndicator_eq_sum_fiber_products_mul [Fintype Q]
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) :
    (∑ u : V.stageThreeSpace S₁ S₂,
        Probability.propIndicator (V.stageThreeAcceptIdx S₁ S₂ P
          (fun j => P₁ (S₁ j)) (fun j => P₂ (S₂ j)) u)) =
      ∑ x : Q,
        fiberTotal V.q V.q₁ S₁ x * fiberTotal V.q V.q₂ S₂ x *
          (condProbAt V.q V.q₁ S₁ x
              (fun r => V.V₁ r (P x) (P₁ (V.q₁ r))) *
            condProbAt V.q V.q₂ S₂ x
              (fun r => V.V₂ r (P x) (P₂ (V.q₂ r)))) := by
  classical
  rw [← Equiv.sum_comp (stageThreeSpaceEquivSigma V S₁ S₂).symm
    (fun u => Probability.propIndicator (V.stageThreeAcceptIdx S₁ S₂ P
      (fun j => P₁ (S₁ j)) (fun j => P₂ (S₂ j)) u))]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have hind : ∀ (p₁ : taggedCoinsAt V.q V.q₁ S₁ x)
      (p₂ : taggedCoinsAt V.q V.q₂ S₂ x),
      Probability.propIndicator
          (V.stageThreeAcceptIdx S₁ S₂ P (fun j => P₁ (S₁ j))
            (fun j => P₂ (S₂ j))
            ((stageThreeSpaceEquivSigma V S₁ S₂).symm ⟨x, p₁, p₂⟩)) =
        Probability.propIndicator (V.V₁ p₁.val.2 (P x) (P₁ (V.q₁ p₁.val.2))) *
          Probability.propIndicator (V.V₂ p₂.val.2 (P x) (P₂ (V.q₂ p₂.val.2))) := by
    intro p₁ p₂
    change Probability.propIndicator
        (V.V₁ p₁.val.2 (P (V.q p₁.val.2)) (P₁ (S₁ p₁.val.1)) ∧
          V.V₂ p₂.val.2 (P (V.q p₂.val.2)) (P₂ (S₂ p₂.val.1))) = _
    rw [← p₁.property.2, ← p₂.property.2, p₁.property.1, p₂.property.1]
    by_cases h₁ : V.V₁ p₁.val.2 (P x) (P₁ (V.q₁ p₁.val.2)) <;>
      by_cases h₂ : V.V₂ p₂.val.2 (P x) (P₂ (V.q₂ p₂.val.2)) <;>
      simp [Probability.propIndicator, h₁, h₂]
  simp_rw [hind]
  calc
    (∑ p₁ : taggedCoinsAt V.q V.q₁ S₁ x,
        ∑ p₂ : taggedCoinsAt V.q V.q₂ S₂ x,
          Probability.propIndicator (V.V₁ p₁.val.2 (P x) (P₁ (V.q₁ p₁.val.2))) *
            Probability.propIndicator (V.V₂ p₂.val.2 (P x) (P₂ (V.q₂ p₂.val.2)))) =
        (∑ p₁ : taggedCoinsAt V.q V.q₁ S₁ x,
            Probability.propIndicator (V.V₁ p₁.val.2 (P x) (P₁ (V.q₁ p₁.val.2)))) *
          (∑ p₂ : taggedCoinsAt V.q V.q₂ S₂ x,
            Probability.propIndicator (V.V₂ p₂.val.2 (P x) (P₂ (V.q₂ p₂.val.2)))) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro p₁ _
          rw [Finset.mul_sum]
    _ = _ := by
      rw [sum_taggedCoinsAt_indicator_eq_fiberTotal_mul_condProbAt V.q V.q₁ S₁ x
          (fun r => V.V₁ r (P x) (P₁ (V.q₁ r))),
        sum_taggedCoinsAt_indicator_eq_fiberTotal_mul_condProbAt V.q V.q₂ S₂ x
          (fun r => V.V₂ r (P x) (P₂ (V.q₂ r)))]
      ring

/-- If two distributions have every atom within relative error `1/4` of uniform, then weighting
an arbitrary nonnegative function by their normalized pointwise product costs at most `25/9`
compared with its uniform average. -/
theorem productWeightedAvg_le_twentyFiveNinth_avg [Fintype Q] [Nonempty Q]
    (p₁ p₂ f : Q → ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hclose₁ : ∀ x : Q, |p₁ x - 1 / (Fintype.card Q : ℝ)| ≤
      δ / (Fintype.card Q : ℝ))
    (hclose₂ : ∀ x : Q, |p₂ x - 1 / (Fintype.card Q : ℝ)| ≤
      δ / (Fintype.card Q : ℝ))
    (hf : ∀ x : Q, 0 ≤ f x) :
    (∑ x : Q, p₁ x * p₂ x * f x) / (∑ x : Q, p₁ x * p₂ x) ≤
      (25 / 9) * Probability.avg f := by
  classical
  set q : ℝ := (Fintype.card Q : ℝ) with hq
  have hqpos : 0 < q := by rw [hq]; exact_mod_cast Fintype.card_pos
  have hu : 0 < 1 / q := one_div_pos.mpr hqpos
  have hδq : δ / q ≤ (1 / 4) * (1 / q) := by
    calc
      δ / q = δ * q⁻¹ := div_eq_mul_inv _ _
      _ ≤ (1 / 4) * q⁻¹ := mul_le_mul_of_nonneg_right hδ (le_of_lt (inv_pos.mpr hqpos))
      _ = (1 / 4) * (1 / q) := by simp [div_eq_mul_inv]
  have hbounds₁ : ∀ x : Q, (3 / 4) * (1 / q) ≤ p₁ x ∧ p₁ x ≤ (5 / 4) * (1 / q) := by
    intro x
    have habs := abs_le.mp (hclose₁ x)
    constructor <;> nlinarith
  have hbounds₂ : ∀ x : Q, (3 / 4) * (1 / q) ≤ p₂ x ∧ p₂ x ≤ (5 / 4) * (1 / q) := by
    intro x
    have habs := abs_le.mp (hclose₂ x)
    constructor <;> nlinarith
  have hprodLower : ∀ x : Q, (9 / 16) * (1 / q) ^ (2 : ℕ) ≤ p₁ x * p₂ x := by
    intro x
    have hlow₁ := (hbounds₁ x).1
    have hlow₂ := (hbounds₂ x).1
    have hnonneg : 0 ≤ (3 / 4 : ℝ) * (1 / q) := by positivity
    calc
      (9 / 16) * (1 / q) ^ (2 : ℕ) =
          ((3 / 4) * (1 / q)) * ((3 / 4) * (1 / q)) := by ring
      _ ≤ p₁ x * p₂ x := mul_le_mul hlow₁ hlow₂ hnonneg
        (hnonneg.trans hlow₁)
  have hprodUpper : ∀ x : Q, p₁ x * p₂ x ≤ (25 / 16) * (1 / q) ^ (2 : ℕ) := by
    intro x
    have hupp₁ := (hbounds₁ x).2
    have hupp₂ := (hbounds₂ x).2
    have hnonneg₁ : 0 ≤ p₁ x := (by positivity : 0 ≤ (3 / 4 : ℝ) * (1 / q)).trans
      (hbounds₁ x).1
    have hnonneg₂ : 0 ≤ p₂ x := (by positivity : 0 ≤ (3 / 4 : ℝ) * (1 / q)).trans
      (hbounds₂ x).1
    have hnonnegUpper : 0 ≤ (5 / 4 : ℝ) * (1 / q) := by positivity
    calc
      p₁ x * p₂ x ≤ ((5 / 4) * (1 / q)) * ((5 / 4) * (1 / q)) :=
        mul_le_mul hupp₁ hupp₂ hnonneg₂ hnonnegUpper
      _ = (25 / 16) * (1 / q) ^ (2 : ℕ) := by ring
  have hdenLower : (9 / 16) * (1 / q) ≤ ∑ x : Q, p₁ x * p₂ x := by
    calc
      (9 / 16) * (1 / q) =
          ∑ _x : Q, (9 / 16) * (1 / q) ^ (2 : ℕ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hq]
            field_simp
            <;> ring
      _ ≤ ∑ x : Q, p₁ x * p₂ x := Finset.sum_le_sum fun x _ => hprodLower x
  have hdenpos : 0 < ∑ x : Q, p₁ x * p₂ x :=
    lt_of_lt_of_le (mul_pos (by norm_num) hu) hdenLower
  have hweight : ∀ x : Q,
      p₁ x * p₂ x / (∑ y : Q, p₁ y * p₂ y) ≤ (25 / 9) * (1 / q) := by
    intro x
    rw [div_le_iff₀ hdenpos]
    calc
      p₁ x * p₂ x ≤ (25 / 16) * (1 / q) ^ (2 : ℕ) := hprodUpper x
      _ = (25 / 9) * (1 / q) * ((9 / 16) * (1 / q)) := by ring
      _ ≤ (25 / 9) * (1 / q) * (∑ y : Q, p₁ y * p₂ y) := by gcongr
  calc
    (∑ x : Q, p₁ x * p₂ x * f x) / (∑ x : Q, p₁ x * p₂ x) =
        ∑ x : Q, (p₁ x * p₂ x / (∑ y : Q, p₁ y * p₂ y)) * f x := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ ≤ ∑ x : Q, ((25 / 9) * (1 / q)) * f x := by
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hweight x) (hf x)
    _ = (25 / 9) * Probability.avg f := by
      unfold Probability.avg
      rw [← hq, ← Finset.mul_sum]
      field_simp
      <;> ring

/-- Uniform acceptance on `stageThreeSpace` is exactly the conditional-acceptance product weighted
by the normalized product of the two `A_i` common-question marginals. -/
theorem eventProb_stageThreeAcceptIdx_eq_productWeighted [Fintype Q] [Nonempty Q]
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ S₁ x))
    (hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ S₂ x))
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) :
    Probability.eventProb (V.stageThreeAcceptIdx S₁ S₂ P
        (fun j => P₁ (S₁ j)) (fun j => P₂ (S₂ j))) =
      (∑ x : Q,
          probA V.q₁ S₁ (fun r => V.q r = x) *
            probA V.q₂ S₂ (fun r => V.q r = x) *
            (condProbAt V.q V.q₁ S₁ x
                (fun r => V.V₁ r (P x) (P₁ (V.q₁ r))) *
              condProbAt V.q V.q₂ S₂ x
                (fun r => V.V₂ r (P x) (P₂ (V.q₂ r))))) /
        (∑ x : Q,
          probA V.q₁ S₁ (fun r => V.q r = x) *
            probA V.q₂ S₂ (fun r => V.q r = x)) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty Q›
  letI : Nonempty (taggedCoins V.q₁ S₁) := by
    obtain ⟨p⟩ := hne₁ x₀
    exact ⟨⟨p.val, p.property.2⟩⟩
  letI : Nonempty (taggedCoins V.q₂ S₂) := by
    obtain ⟨p⟩ := hne₂ x₀
    exact ⟨⟨p.val, p.property.2⟩⟩
  letI : Nonempty (V.stageThreeSpace S₁ S₂) := by
    obtain ⟨p₁⟩ := hne₁ x₀
    obtain ⟨p₂⟩ := hne₂ x₀
    exact ⟨(stageThreeSpaceEquivSigma V S₁ S₂).symm ⟨x₀, p₁, p₂⟩⟩
  have hT₁ : (Fintype.card (taggedCoins V.q₁ S₁) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hT₂ : (Fintype.card (taggedCoins V.q₂ S₂) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hstage : (∑ x : Q,
      fiberTotal V.q V.q₁ S₁ x * fiberTotal V.q V.q₂ S₂ x) ≠ 0 := by
    rw [← card_stageThreeSpace_eq_sum_fiber_products]
    exact_mod_cast Fintype.card_ne_zero
  rw [eventProb_eq_sum_propIndicator_div,
    sum_stageThreeIndicator_eq_sum_fiber_products_mul,
    card_stageThreeSpace_eq_sum_fiber_products]
  simp_rw [probA_q_eq]
  have hnumScale :
      (∑ x : Q,
          (fiberTotal V.q V.q₁ S₁ x / (Fintype.card (taggedCoins V.q₁ S₁) : ℝ)) *
            (fiberTotal V.q V.q₂ S₂ x / (Fintype.card (taggedCoins V.q₂ S₂) : ℝ)) *
            (condProbAt V.q V.q₁ S₁ x
                (fun r => V.V₁ r (P x) (P₁ (V.q₁ r))) *
              condProbAt V.q V.q₂ S₂ x
                (fun r => V.V₂ r (P x) (P₂ (V.q₂ r))))) =
        (∑ x : Q,
          fiberTotal V.q V.q₁ S₁ x * fiberTotal V.q V.q₂ S₂ x *
            (condProbAt V.q V.q₁ S₁ x
                (fun r => V.V₁ r (P x) (P₁ (V.q₁ r))) *
              condProbAt V.q V.q₂ S₂ x
                (fun r => V.V₂ r (P x) (P₂ (V.q₂ r))))) /
          ((Fintype.card (taggedCoins V.q₁ S₁) : ℝ) *
            (Fintype.card (taggedCoins V.q₂ S₂) : ℝ)) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hdenScale :
      (∑ x : Q,
          (fiberTotal V.q V.q₁ S₁ x / (Fintype.card (taggedCoins V.q₁ S₁) : ℝ)) *
            (fiberTotal V.q V.q₂ S₂ x / (Fintype.card (taggedCoins V.q₂ S₂) : ℝ))) =
        (∑ x : Q, fiberTotal V.q V.q₁ S₁ x * fiberTotal V.q V.q₂ S₂ x) /
          ((Fintype.card (taggedCoins V.q₁ S₁) : ℝ) *
            (Fintype.card (taggedCoins V.q₂ S₂) : ℝ)) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hnumScale, hdenScale]
  field_simp [hstage, hT₁, hT₂]

/-- Claim 4.10's relative marginal control bounds the change from the restricted verifier's
uniform common question to the product-fiber weighting of the Stage III sample space. -/
theorem eventProb_stageThreeAcceptIdx_le_twentyFiveNinth_restricted [Fintype Q] [Nonempty Q]
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hclose₁ : ∀ x : Q,
      |probA V.q₁ S₁ (fun r => V.q r = x) - 1 / (Fintype.card Q : ℝ)| ≤
        δ / (Fintype.card Q : ℝ))
    (hclose₂ : ∀ x : Q,
      |probA V.q₂ S₂ (fun r => V.q r = x) - 1 / (Fintype.card Q : ℝ)| ≤
        δ / (Fintype.card Q : ℝ)) :
    Probability.eventProb (V.stageThreeAcceptIdx S₁ S₂ P
        (fun j => P₁ (S₁ j)) (fun j => P₂ (S₂ j))) ≤
      (25 / 9) * V.restrictedAcceptProb S₁ S₂ P P₁ P₂ := by
  classical
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ (by norm_num)
  have hconseq₁ := consequences_of_forall_probA_close V.q V.q₁ S₁ hδ0 hδ1 hclose₁
  have hconseq₂ := consequences_of_forall_probA_close V.q V.q₂ S₂ hδ0 hδ1 hclose₂
  rw [eventProb_stageThreeAcceptIdx_eq_productWeighted V S₁ S₂ hconseq₁.1 hconseq₂.1]
  have hbound := productWeightedAvg_le_twentyFiveNinth_avg
    (fun x => probA V.q₁ S₁ (fun r => V.q r = x))
    (fun x => probA V.q₂ S₂ (fun r => V.q r = x))
    (fun x =>
      condProbAt V.q V.q₁ S₁ x (fun r => V.V₁ r (P x) (P₁ (V.q₁ r))) *
        condProbAt V.q V.q₂ S₂ x (fun r => V.V₂ r (P x) (P₂ (V.q₂ r))))
    hδ0 hδ hclose₁ hclose₂ (fun x => mul_nonneg
      (condProbAt_nonneg V.q V.q₁ S₁ x _) (condProbAt_nonneg V.q V.q₂ S₂ x _))
  refine hbound.trans_eq ?_
  congr 1
  unfold restrictedAcceptProb
  apply congrArg Probability.avg
  funext x
  rw [condAcceptAt_of_nonempty V.q V.q₁ S₁ x _ (hconseq₁.1 x),
    condAcceptAt_of_nonempty V.q V.q₂ S₂ x _ (hconseq₂.1 x)]

/-! ### Perfect completeness -/

omit [DecidableEq Q] [DecidableEq Q₁] [DecidableEq Q₂] in
/-- **Perfect completeness of `W_{S₁,S₂,T}`.** GS assert this implicitly (it is the `W_{S₁,S₂}`
statement of GS §4.2.3 carried through the `T`-restriction, and the proof of Lemma 4.5 uses it:
"an instance is a YES-instance if `W_{S₁,S₂,T}` accepts `φ`
with probability one"). A strategy triple making the original verifier accept on *every* coin makes
`W_{S₁,S₂,T}` accept with probability one, for every `S₁, S₂, T`. -/
theorem stageThreeAcceptProb_eq_one [Fintype Q] [Fintype Q₁] [Fintype Q₂]
    {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {ε : ℝ} (hV : V.Properties ε) {N₁ N₂ NT : ℕ}
    (hNT : 0 < NT) (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (T : Fin NT → V.stageThreeSpace S₁ S₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂)
    (hacc : ∀ r : Ω, V.accept r (P (V.q r)) (P₁ (V.q₁ r)) (P₂ (V.q₂ r))) :
    V.stageThreeAcceptProb S₁ S₂ T P P₁ P₂ = 1 := by
  have : Nonempty (Fin NT) := Fin.pos_iff_nonempty.mp hNT
  refine (eventProb_eq_one_iff _).mpr ?_
  intro k
  exact ⟨((hV.decomposes _ _ _ _).mp (hacc (T k).val.1.2)).1,
    ((hV.decomposes _ _ _ _).mp (hacc (T k).val.2.2)).2⟩

/-! ### The `T`-sampling step of Lemma 4.12 (GS §4.2.4 and footnote 9)

This is the half of Lemma 4.12 that GS explicitly skip. It is the direct analogue of
`AbstractedVerifier.eventProb_BE3_le` (Claim 4.11) in `PCP.GoldreichSudan.StageTwo`: a
multiplicative Chernoff bound per strategy triple, then a union bound over the triples. -/

section TSampling

variable [Fintype Q] [Fintype A] [Fintype A₁] [Fintype A₂]
variable {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {N₁ N₂ : ℕ} {S₁ : Fin N₁ → Q₁}
  {S₂ : Fin N₂ → Q₂}

omit [DecidableEq Q] [DecidableEq Q₁] [DecidableEq Q₂] [Fintype Q] [Fintype A] [Fintype A₁]
  [Fintype A₂] in
/-- The `[0,1]`-valued sample function the Chernoff bound is applied to: the indicator of
`W_{S₁,S₂}`'s acceptance at a point of `Ω_{S₁,S₂}`. -/
theorem stageThreeIndicator_mem_Icc (P : Q → A) (g₁ : Fin N₁ → A₁) (g₂ : Fin N₂ → A₂)
    (u : V.stageThreeSpace S₁ S₂) :
    Probability.propIndicator (V.stageThreeAcceptIdx S₁ S₂ P g₁ g₂ u) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  by_cases h : V.stageThreeAcceptIdx S₁ S₂ P g₁ g₂ u <;>
    simp [Probability.propIndicator, h]

omit [Fintype Q] [Fintype A] [Fintype A₁] [Fintype A₂] in
/-- **The per-triple Chernoff step.** If a fixed restricted strategy triple is accepted with
probability at most `6ε` under the *uniform* distribution on `Ω_{S₁,S₂}`, then a random sample
`T` of size `N_T` makes `W_{S₁,S₂,T}` accept it with probability more than `7ε` only with
probability `exp(−εN_T/30)`. -/
theorem eventProb_stageThreeAcceptIdx_gt_le [Nonempty (V.stageThreeSpace S₁ S₂)] {ε : ℝ}
    {NT : ℕ} (hNT : 0 < NT) (P : Q → A) (g₁ : Fin N₁ → A₁) (g₂ : Fin N₂ → A₂)
    (hgood : Probability.eventProb (V.stageThreeAcceptIdx S₁ S₂ P g₁ g₂) ≤ 6 * ε) :
    Probability.eventProb (fun T : Fin NT → V.stageThreeSpace S₁ S₂ =>
        7 * ε < Probability.eventProb (fun k : Fin NT => V.stageThreeAcceptIdx S₁ S₂ P g₁ g₂ (T k)))
      ≤ Real.exp (-(ε * (NT : ℝ) / 30)) :=
  eventProb_avg_gt_seven_le hNT
    (fun u => Probability.propIndicator (V.stageThreeAcceptIdx S₁ S₂ P g₁ g₂ u))
    (stageThreeIndicator_mem_Icc P g₁ g₂) hgood

/-- The cardinality of the strategy-triple index set of Lemma 4.12's union bound:
`|A|^{|Q|} · |A₁|^{|S₁|} · |A₂|^{|S₂|}` (GS Lemma 4.12, matching the `|T|` budget
`O(|Q|log|A| + |S₁|log|A₁| + |S₂|log|A₂|)`). -/
theorem card_stageThreeStrategies :
    Fintype.card ((Q → A) × (Fin N₁ → A₁) × (Fin N₂ → A₂))
      = Fintype.card A ^ Fintype.card Q
        * (Fintype.card A₁ ^ N₁ * Fintype.card A₂ ^ N₂) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- **The `T`-sampling half of Lemma 4.12** (GS §4.2.4, the proof GS skip; their footnote 9
sketches it).

If *every* restricted strategy triple is accepted with probability at most `6ε` under the uniform
distribution on `Ω_{S₁,S₂}` — which is what Lemma 4.9 buys, modulo the distribution mismatch
recorded in the module docstring — then a random `T` of size `N_T` makes some strategy triple
beat `7ε` with probability at most

`|A|^{|Q|} · |A₁|^{N₁} · |A₂|^{N₂} · exp(−εN_T/30)`,

which is `< 1/6` once `N_T = Ω((|Q|log|A| + N₁log|A₁| + N₂log|A₂|)/ε)` — exactly GS's budget for
`|T|`. -/
theorem eventProb_exists_stageThreeAcceptProb_gt_le [Nonempty (V.stageThreeSpace S₁ S₂)] {ε : ℝ}
    {NT : ℕ} (hNT : 0 < NT)
    (hgood : ∀ (P : Q → A) (g₁ : Fin N₁ → A₁) (g₂ : Fin N₂ → A₂),
      Probability.eventProb (V.stageThreeAcceptIdx S₁ S₂ P g₁ g₂) ≤ 6 * ε) :
    Probability.eventProb (fun T : Fin NT → V.stageThreeSpace S₁ S₂ =>
        ∃ Pg : (Q → A) × (Fin N₁ → A₁) × (Fin N₂ → A₂),
          7 * ε < Probability.eventProb (fun k : Fin NT =>
            V.stageThreeAcceptIdx S₁ S₂ Pg.1 Pg.2.1 Pg.2.2 (T k)))
      ≤ ((Fintype.card A ^ Fintype.card Q
            * (Fintype.card A₁ ^ N₁ * Fintype.card A₂ ^ N₂) : ℕ) : ℝ)
          * Real.exp (-(ε * (NT : ℝ) / 30)) := by
  classical
  calc Probability.eventProb (fun T : Fin NT → V.stageThreeSpace S₁ S₂ =>
        ∃ Pg : (Q → A) × (Fin N₁ → A₁) × (Fin N₂ → A₂),
          7 * ε < Probability.eventProb (fun k : Fin NT =>
            V.stageThreeAcceptIdx S₁ S₂ Pg.1 Pg.2.1 Pg.2.2 (T k)))
      ≤ ∑ _Pg : (Q → A) × (Fin N₁ → A₁) × (Fin N₂ → A₂),
          Probability.eventProb (fun T : Fin NT → V.stageThreeSpace S₁ S₂ =>
            7 * ε < Probability.eventProb (fun k : Fin NT =>
              V.stageThreeAcceptIdx S₁ S₂ _Pg.1 _Pg.2.1 _Pg.2.2 (T k))) :=
        Probability.eventProb_exists_le_sum _
    _ ≤ ∑ _Pg : (Q → A) × (Fin N₁ → A₁) × (Fin N₂ → A₂),
          Real.exp (-(ε * (NT : ℝ) / 30)) := by
        refine Finset.sum_le_sum fun Pg _ => ?_
        exact eventProb_stageThreeAcceptIdx_gt_le hNT Pg.1 Pg.2.1 Pg.2.2
          (hgood Pg.1 Pg.2.1 Pg.2.2)
    _ = ((Fintype.card A ^ Fintype.card Q
            * (Fintype.card A₁ ^ N₁ * Fintype.card A₂ ^ N₂) : ℕ) : ℝ)
          * Real.exp (-(ε * (NT : ℝ) / 30)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_stageThreeStrategies]

/-- The strategy-union bound restricted to answer arrays induced by prover strategies.
This is the form Lemma 4.12 uses: repetitions in `Sᵢ` force equal answers, while the subtype of
such realizable arrays still has cardinality at most `|Aᵢ| ^ Nᵢ`. -/
theorem eventProb_exists_realizable_stageThreeAcceptProb_gt_le
    [Nonempty (V.stageThreeSpace S₁ S₂)] {ε : ℝ} {NT : ℕ} (hNT : 0 < NT)
    (hgood : ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
      Probability.eventProb (V.stageThreeAcceptIdx S₁ S₂ P
        (fun j => P₁ (S₁ j)) (fun j => P₂ (S₂ j))) ≤ 6 * ε) :
    Probability.eventProb (fun T : Fin NT → V.stageThreeSpace S₁ S₂ =>
        ∃ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
          7 * ε < Probability.eventProb (fun k : Fin NT =>
            V.stageThreeAcceptIdx S₁ S₂ P (fun j => P₁ (S₁ j))
              (fun j => P₂ (S₂ j)) (T k)))
      ≤ ((Fintype.card A ^ Fintype.card Q
            * (Fintype.card A₁ ^ N₁ * Fintype.card A₂ ^ N₂) : ℕ) : ℝ)
          * Real.exp (-(ε * (NT : ℝ) / 30)) := by
  classical
  let R₁ := {g : Fin N₁ → A₁ // ∃ P₁ : Q₁ → A₁, g = fun j => P₁ (S₁ j)}
  let R₂ := {g : Fin N₂ → A₂ // ∃ P₂ : Q₂ → A₂, g = fun j => P₂ (S₂ j)}
  let Bad : (Fin NT → V.stageThreeSpace S₁ S₂) → ((Q → A) × R₁ × R₂) → Prop :=
    fun T Pg => 7 * ε < Probability.eventProb (fun k : Fin NT =>
      V.stageThreeAcceptIdx S₁ S₂ Pg.1 Pg.2.1.1 Pg.2.2.1 (T k))
  have hcover : Probability.eventProb (fun T : Fin NT → V.stageThreeSpace S₁ S₂ =>
      ∃ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
        7 * ε < Probability.eventProb (fun k : Fin NT =>
          V.stageThreeAcceptIdx S₁ S₂ P (fun j => P₁ (S₁ j))
            (fun j => P₂ (S₂ j)) (T k))) ≤
      Probability.eventProb (fun T => ∃ Pg : (Q → A) × R₁ × R₂, Bad T Pg) := by
    apply Probability.eventProb_mono
    intro T hT
    obtain ⟨P, P₁, P₂, hacc⟩ := hT
    exact ⟨⟨P, ⟨fun j => P₁ (S₁ j), ⟨P₁, rfl⟩⟩,
      ⟨fun j => P₂ (S₂ j), ⟨P₂, rfl⟩⟩⟩, hacc⟩
  have hsum : Probability.eventProb (fun T : Fin NT → V.stageThreeSpace S₁ S₂ =>
      ∃ Pg : (Q → A) × R₁ × R₂, Bad T Pg) ≤
      ∑ Pg : (Q → A) × R₁ × R₂,
        Real.exp (-(ε * (NT : ℝ) / 30)) := by
    calc
      Probability.eventProb (fun T : Fin NT → V.stageThreeSpace S₁ S₂ =>
          ∃ Pg : (Q → A) × R₁ × R₂, Bad T Pg)
          ≤ ∑ Pg : (Q → A) × R₁ × R₂, Probability.eventProb (fun T => Bad T Pg) :=
            Probability.eventProb_exists_le_sum _
      _ ≤ ∑ _Pg : (Q → A) × R₁ × R₂,
          Real.exp (-(ε * (NT : ℝ) / 30)) := by
        refine Finset.sum_le_sum fun Pg _ => ?_
        obtain ⟨P₁, hg₁⟩ := Pg.2.1.2
        obtain ⟨P₂, hg₂⟩ := Pg.2.2.2
        dsimp [Bad]
        rw [hg₁, hg₂]
        exact eventProb_stageThreeAcceptIdx_gt_le hNT Pg.1 _ _ (hgood Pg.1 P₁ P₂)
  have hcardR₁ : Fintype.card R₁ ≤ Fintype.card A₁ ^ N₁ := by
    calc
      Fintype.card R₁ ≤ Fintype.card (Fin N₁ → A₁) := Fintype.card_subtype_le _
      _ = Fintype.card A₁ ^ N₁ := by rw [Fintype.card_fun, Fintype.card_fin]
  have hcardR₂ : Fintype.card R₂ ≤ Fintype.card A₂ ^ N₂ := by
    calc
      Fintype.card R₂ ≤ Fintype.card (Fin N₂ → A₂) := Fintype.card_subtype_le _
      _ = Fintype.card A₂ ^ N₂ := by rw [Fintype.card_fun, Fintype.card_fin]
  have hcard : Fintype.card ((Q → A) × R₁ × R₂) ≤
      Fintype.card A ^ Fintype.card Q *
        (Fintype.card A₁ ^ N₁ * Fintype.card A₂ ^ N₂) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hcardR₁ hcardR₂)
  refine hcover.trans (hsum.trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_nonneg _)

end TSampling

/-! ## Lemma 4.12 -/

/-- A strengthened Claim 4.11 event needed by Stage III: with the same Chernoff tail as `BE3`,
no first-component split-mass average exceeds `3ε/4`. This is the threshold used inside the proof
of `eventProb_BE3_le`; it is stated separately because Lemma 4.12 needs the slack it leaves. -/
theorem eventProb_exists_avg_splitEpsilon_gt_three_quarters_le
    [Fintype Q] [Fintype Q₁] [Nonempty Q₁] [Fintype Q₂] [Fintype A]
    [Fintype A₁] [Nonempty A₁] [Nonempty A₂] [Nonempty Ω]
    {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {ε : ℝ} (hε : 0 < ε)
    (hV : V.Properties ε) (split : (Q → A) → Set Q)
    (hsplit : ∀ P : Q → A, ∀ (P₁ : Q₁ → A₁) (_P₂ : Q₂ → A₂),
      Probability.eventProb (fun r : Ω => V.q r ∈ split P ∧
        V.V₁ r (P (V.q r)) (P₁ (V.q₁ r))) < ε / 2)
    {N₁ : ℕ} (hN₁ : 0 < N₁) :
    Probability.eventProb (fun S₁ : Fin N₁ → Q₁ => ∃ P : Q → A,
        (3 / 4) * ε < Probability.avg fun j : Fin N₁ => V.splitEpsilon P (split P) (S₁ j))
      ≤ ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
          Real.exp (-((1 / 10) * (ε / 2) * (N₁ : ℝ))) := by
  classical
  calc
    Probability.eventProb (fun S₁ : Fin N₁ → Q₁ => ∃ P : Q → A,
        (3 / 4) * ε < Probability.avg fun j : Fin N₁ => V.splitEpsilon P (split P) (S₁ j))
        ≤ ∑ P : Q → A, Probability.eventProb (fun S₁ : Fin N₁ → Q₁ =>
          (3 / 2) * (ε / 2) <
            Probability.avg fun j : Fin N₁ => V.splitEpsilon P (split P) (S₁ j)) := by
          refine (Probability.eventProb_exists_le_sum _).trans_eq ?_
          apply Finset.sum_congr rfl
          intro P _
          apply eventProb_congr'
          intro S₁
          ring_nf
    _ ≤ ∑ _P : Q → A, Real.exp (-((1 / 10) * (ε / 2) * (N₁ : ℝ))) := by
      refine Finset.sum_le_sum fun P _ => ?_
      exact Probability.Chernoff.eventProb_avg_gt_three_halves_le (Q := Q₁) hN₁
        (V.splitEpsilon P (split P)) (V.splitEpsilon_mem_Icc P (split P))
        (avg_splitEpsilon_le hV P (hsplit P))
    _ = ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
          Real.exp (-((1 / 10) * (ε / 2) * (N₁ : ℝ))) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun]

/-- The deterministic Stage-II-to-Stage-III soundness step.  Relative marginal tolerance
`δ ≤ min(ε/20,1/4)` and the two `3ε/4` split-mass bounds give restricted soundness at most
`8ε/5`; the product-fiber comparison then gives uniform Stage III mean at most `6ε`. -/
theorem stageThreeMean_le_six_of_close
    [Fintype Q] [Nonempty Q] [Fintype Q₁] [Nonempty Q₁] [Fintype Q₂] [Nonempty Q₂]
    [Fintype A] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] [Nonempty Ω]
    {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {ε δ : ℝ} (hε : 0 < ε)
    (hV : V.Properties ε) (split : (Q → A) → Set Q)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε / 20) (hδquarter : δ ≤ 1 / 4)
    (hclose₁ : ∀ x : Q,
      |probA V.q₁ S₁ (fun r => V.q r = x) - 1 / (Fintype.card Q : ℝ)| ≤
        δ / (Fintype.card Q : ℝ))
    (hclose₂ : ∀ x : Q,
      |probA V.q₂ S₂ (fun r => V.q r = x) - 1 / (Fintype.card Q : ℝ)| ≤
        δ / (Fintype.card Q : ℝ))
    (hsplit₁ : ∀ P : Q → A,
      Probability.avg (fun j : Fin N₁ => V.splitEpsilon P (split P) (S₁ j)) ≤ (3 / 4) * ε)
    (hsplit₂ : ∀ P : Q → A,
      Probability.avg (fun j : Fin N₂ => V.swapComponents.splitEpsilon P (split P)ᶜ (S₂ j)) ≤
        (3 / 4) * ε) :
    ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
      Probability.eventProb (V.stageThreeAcceptIdx S₁ S₂ P
        (fun j => P₁ (S₁ j)) (fun j => P₂ (S₂ j))) ≤ 6 * ε := by
  classical
  have hδ1 : δ < 1 := lt_of_le_of_lt hδquarter (by norm_num)
  have hconseq₁ := consequences_of_forall_probA_close V.q V.q₁ S₁ hδ0 hδ1 hclose₁
  have hconseq₂ := consequences_of_forall_probA_close V.q V.q₂ S₂ hδ0 hδ1 hclose₂
  letI : Nonempty (taggedCoins V.q₁ S₁) := hconseq₁.2.1
  letI : Nonempty (taggedCoins V.q₂ S₂) := hconseq₂.2.1
  intro P P₁ P₂
  have hA₁ : probA V.q₁ S₁ (fun r => V.q r ∈ split P ∧
      V.V₁ r (P (V.q r)) (P₁ (V.q₁ r))) ≤ (3 / 4) * ε :=
    (probA_le_avg_splitEpsilon hV P P₁ (split P) S₁).trans (hsplit₁ P)
  have hswapV : V.swapComponents.Properties ε := swapComponents_properties hV
  have hA₂ : probA V.q₂ S₂ (fun r => V.q r ∉ split P ∧
      V.V₂ r (P (V.q r)) (P₂ (V.q₂ r))) ≤ (3 / 4) * ε := by
    have h := probA_le_avg_splitEpsilon (V := V.swapComponents) hswapV P P₂
      (split P)ᶜ S₂
    have hle := h.trans (hsplit₂ P)
    simpa [swapComponents] using hle
  have hrestricted₀ := restrictedAcceptProb_le_probB_add S₁ S₂ P P₁ P₂ (split P)
    hconseq₁.1 hconseq₂.1
  have htransfer₁ := probB_le_probA_add_statDist V.q V.q₁ S₁
    (fun x => (fiberTotal_pos_iff V.q V.q₁ S₁ x).mpr (hconseq₁.1 x))
    (fun r => V.q r ∈ split P ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r)))
  have htransfer₂ := probB_le_probA_add_statDist V.q V.q₂ S₂
    (fun x => (fiberTotal_pos_iff V.q V.q₂ S₂ x).mpr (hconseq₂.1 x))
    (fun r => V.q r ∉ split P ∧ V.V₂ r (P (V.q r)) (P₂ (V.q₂ r)))
  have hrestricted : V.restrictedAcceptProb S₁ S₂ P P₁ P₂ ≤ (8 / 5) * ε := by
    linarith [hconseq₁.2.2, hconseq₂.2.2]
  have hcompare := eventProb_stageThreeAcceptIdx_le_twentyFiveNinth_restricted
    V S₁ S₂ P P₁ P₂ hδ0 hδquarter hclose₁ hclose₂
  have hscaled := mul_le_mul_of_nonneg_left hrestricted (by norm_num : (0 : ℝ) ≤ 25 / 9)
  linarith

/-- The tail of the Stage III strategy union bound: if
`N_T ≥ (180/ε)·(1 + |Q| log|A| + N₁ log|A₁| + N₂ log|A₂|)`, then
`|A|^{|Q|}·|A₁|^{N₁}·|A₂|^{N₂}·exp(−εN_T/30) ≤ 1/6`. -/
theorem stageThree_strategy_union_tail_le_one_sixth
    [Fintype Q] [Fintype A] [Nonempty A] [Fintype A₁] [Nonempty A₁]
    [Fintype A₂] [Nonempty A₂] {N₁ N₂ NT : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hNT : (180 / ε) *
      (1 + (Fintype.card Q : ℝ) * Real.log (Fintype.card A : ℝ)
        + (N₁ : ℝ) * Real.log (Fintype.card A₁ : ℝ)
        + (N₂ : ℝ) * Real.log (Fintype.card A₂ : ℝ)) ≤ (NT : ℝ)) :
    ((Fintype.card A ^ Fintype.card Q *
          (Fintype.card A₁ ^ N₁ * Fintype.card A₂ ^ N₂) : ℕ) : ℝ) *
        Real.exp (-(ε * (NT : ℝ) / 30)) ≤ 1 / 6 := by
  set s : ℝ := (Fintype.card Q : ℝ) * Real.log (Fintype.card A : ℝ)
    + (N₁ : ℝ) * Real.log (Fintype.card A₁ : ℝ)
    + (N₂ : ℝ) * Real.log (Fintype.card A₂ : ℝ) with hs
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hA₁ : (0 : ℝ) < Fintype.card A₁ := by exact_mod_cast Fintype.card_pos
  have hA₂ : (0 : ℝ) < Fintype.card A₂ := by exact_mod_cast Fintype.card_pos
  have hs0 : 0 ≤ s := by
    rw [hs]
    have hAone : (1 : ℝ) ≤ Fintype.card A := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero : 1 ≤ Fintype.card A)
    have hA₁one : (1 : ℝ) ≤ Fintype.card A₁ := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero : 1 ≤ Fintype.card A₁)
    have hA₂one : (1 : ℝ) ≤ Fintype.card A₂ := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero : 1 ≤ Fintype.card A₂)
    have hlogA := Real.log_nonneg hAone
    have hlogA₁ := Real.log_nonneg hA₁one
    have hlogA₂ := Real.log_nonneg hA₂one
    positivity
  have hNTs : (180 / ε) * (1 + s) ≤ (NT : ℝ) := by
    rw [hs]
    ring_nf at hNT ⊢
    exact hNT
  have hsize : 6 * (1 + s) ≤ ε * (NT : ℝ) / 30 := by
    calc
      6 * (1 + s) = ε * ((180 / ε) * (1 + s)) / 30 := by
        field_simp
        <;> ring
      _ ≤ ε * (NT : ℝ) / 30 := by gcongr
  have hlog6 : Real.log 6 ≤ 5 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    norm_num at h ⊢
    exact h
  have hexponent : s - ε * (NT : ℝ) / 30 ≤ -Real.log 6 := by
    linarith
  have hfactor :
      (((Fintype.card A ^ Fintype.card Q *
          (Fintype.card A₁ ^ N₁ * Fintype.card A₂ ^ N₂) : ℕ) : ℝ)) = Real.exp s := by
    push_cast
    rw [hs, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_nat_mul, Real.exp_log hA, Real.exp_log hA₁, Real.exp_log hA₂]
    ring
  rw [hfactor, ← Real.exp_add]
  calc
    Real.exp (s + -(ε * (NT : ℝ) / 30)) ≤ Real.exp (-Real.log 6) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = 1 / 6 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 6)]
      simp [div_eq_mul_inv]

/-! **Lemma 4.12**:

> If `S₁, S₂` are chosen randomly of size `O(|Q| max{log |A|, log |Q|})` and `T` is chosen
> randomly of size `O(|Q| log |A| + |S₁| log |A₁| + |S₂| log |A₂|)`, then with probability at
> least `2/3` that `W_{S₁,S₂,T}` has soundness at most `7ε`.

(The paper's `O(|Q| max{log |A|, log |Q|}` is missing a closing parenthesis; read as
`O(|Q| · max{log |A|, log |Q|})`.)

GS **explicitly decline to prove this** (GS §4.2.4: "We skip this proof"), pointing at
"the second part of the proof of Lemma 4.3" and, for the analogous step, at footnote 9.

**Shape of the statement.** The paper's "with probability at least `2/3`" is over the *joint*
choice of `(S₁, S₂, T)`, but `T`'s sample space `Ω_{S₁,S₂}` depends on `S₁, S₂`, so the joint
distribution is two-stage and is written here as such: with probability at least `4/5`
over `(S₁, S₂)` (the guarantee of Lemma 4.9) it holds with probability at
least `5/6` over `T` that the soundness is at most `7ε`. Since `4/5 · 5/6 = 2/3`, this is exactly
the paper's claim under the natural two-stage sampling, and it avoids silently flattening a
dependent sample space into a product.

**The inner step.** The inner (`T`) step is
`eventProb_exists_stageThreeAcceptProb_gt_le` above: it gives
`Pr_T[some triple beats 7ε] ≤ |A|^{|Q|}|A₁|^{N₁}|A₂|^{N₂}·exp(−εN_T/30)`, which is `≤ 1/6`
exactly at GS's `|T|` budget. -/

/-- The logarithmic form of the elementary exponential-tail bound used in Lemma 4.12: if
`log(20M) ≤ t` then `M · exp(−t) ≤ 1/20`. Unlike the coarser `mul_exp_neg_le_one_twentieth`, it
keeps the logarithm of the union-bound cardinality and hence the paper's randomness exponent. -/
theorem mul_exp_neg_le_one_twentieth_of_log {M t : ℝ} (hM : 0 < M)
    (ht : Real.log (20 * M) ≤ t) :
    M * Real.exp (-t) ≤ 1 / 20 := by
  have htwentyM : 20 * M ≤ Real.exp t := by
    calc
      20 * M = Real.exp (Real.log (20 * M)) := by
        rw [Real.exp_log]
        positivity
      _ ≤ Real.exp t := Real.exp_le_exp.mpr ht
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]
  nlinarith

/-- The explicit sampling constant used in the proof of Lemma 4.12. It depends only on the
soundness parameter, not on the verifier's question or answer cardinalities or on the input
formula. -/
def lemma412Constant (ε : ℝ) : ℝ :=
  let δ := min (ε / 20) (1 / 4)
  1 + 80 / δ ^ (2 : ℕ) + 400 / ε + 180 / ε

theorem lemma412Constant_pos {ε : ℝ} (hε : 0 < ε) : 0 < lemma412Constant ε := by
  have hδ : 0 < min (ε / 20) (1 / 4) :=
    lt_min (div_pos hε (by norm_num)) (by norm_num)
  unfold lemma412Constant
  dsimp only
  positivity

set_option maxHeartbeats 800000 in
/-- Lemma 4.12 with the sampling constant exposed. This is the form used when one verifier
family shares its question and answer spaces across all formulas of a fixed input size. -/
theorem lemma412_explicit [Fintype Q] [Nonempty Q] [Fintype Q₁] [Fintype Q₂] [Fintype A]
    [Fintype A₁]
    [Fintype A₂] [Nonempty A] [Nonempty A₁] [Nonempty A₂] [Nonempty Ω]
    {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {ε : ℝ} (hε : 0 < ε) (hV : V.Properties ε) :
    ∀ N₁ N₂ NT : ℕ,
      lemma412Constant ε * (Fintype.card Q : ℝ)
          * (1 + max (Real.log (Fintype.card A : ℝ))
            (Real.log (Fintype.card Q : ℝ))) ≤ (N₁ : ℝ) →
      lemma412Constant ε * (Fintype.card Q : ℝ)
          * (1 + max (Real.log (Fintype.card A : ℝ))
            (Real.log (Fintype.card Q : ℝ))) ≤ (N₂ : ℝ) →
      lemma412Constant ε *
          (1 + (Fintype.card Q : ℝ) * Real.log (Fintype.card A : ℝ)
            + (N₁ : ℝ) * Real.log (Fintype.card A₁ : ℝ)
            + (N₂ : ℝ) * Real.log (Fintype.card A₂ : ℝ)) ≤ (NT : ℝ) →
      4 / 5 ≤ Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
        5 / 6 ≤ Probability.eventProb (fun T : Fin NT → V.stageThreeSpace SS.1 SS.2 =>
          ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
            V.stageThreeAcceptProb SS.1 SS.2 T P P₁ P₂ ≤ 7 * ε)) := by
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
  let splitSwap : (Q → A) → Set Q := fun P => (splitOf P)ᶜ
  set δ : ℝ := min (ε / 20) (1 / 4) with hδdef
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min (div_pos hε (by norm_num)) (by norm_num)
  have hδε : δ ≤ ε / 20 := by rw [hδdef]; exact min_le_left _ _
  have hδquarter : δ ≤ 1 / 4 := by rw [hδdef]; exact min_le_right _ _
  have hδ1 : δ < 1 := lt_of_le_of_lt hδquarter (by norm_num)
  set qR : ℝ := (Fintype.card Q : ℝ) with hqR
  set mR : ℝ := ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) with hmR
  set L : ℝ := 1 + max (Real.log (Fintype.card A : ℝ))
    (Real.log (Fintype.card Q : ℝ)) with hLdef
  have hqpos : 0 < qR := by rw [hqR]; exact_mod_cast Fintype.card_pos
  have hqone : 1 ≤ qR := by rw [hqR]; exact_mod_cast Fintype.card_pos
  have hmnonneg : 0 ≤ mR := by rw [hmR]; positivity
  have hL : 1 ≤ L := by
    have hAone : (1 : ℝ) ≤ Fintype.card A := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero : 1 ≤ Fintype.card A)
    have hQone : (1 : ℝ) ≤ Fintype.card Q := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero : 1 ≤ Fintype.card Q)
    rw [hLdef]
    have hlogA := Real.log_nonneg hAone
    have hlogQ := Real.log_nonneg hQone
    linarith [le_max_left (Real.log (Fintype.card A : ℝ))
      (Real.log (Fintype.card Q : ℝ))]
  set c : ℝ := lemma412Constant ε with hcdef
  have hc : 0 < c := by rw [hcdef]; exact lemma412Constant_pos hε
  have hCherNonneg : 0 ≤ 80 / δ ^ (2 : ℕ) := by positivity
  have hSplitNonneg : 0 ≤ 400 / ε := by positivity
  have hTailNonneg : 0 ≤ 180 / ε := by positivity
  have hCherTerm : 80 / δ ^ (2 : ℕ) ≤ c := by
    rw [hcdef, lemma412Constant, ← hδdef]
    linarith
  have hSplitTerm : 400 / ε ≤ c := by
    rw [hcdef, lemma412Constant, ← hδdef]
    linarith
  have hTailTerm : 180 / ε ≤ c := by
    rw [hcdef, lemma412Constant, ← hδdef]
    linarith
  intro N₁ N₂ NT hN₁ hN₂ hNT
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
  have hchernoffBase₁ : (80 / δ ^ (2 : ℕ)) * qR * L ≤ (N₁ : ℝ) := by
    calc
      (80 / δ ^ (2 : ℕ)) * qR * L ≤ c * qR * L := by gcongr
      _ ≤ (N₁ : ℝ) := hN₁
  have hchernoffBase₂ : (80 / δ ^ (2 : ℕ)) * qR * L ≤ (N₂ : ℝ) := by
    calc
      (80 / δ ^ (2 : ℕ)) * qR * L ≤ c * qR * L := by gcongr
      _ ≤ (N₂ : ℝ) := hN₂
  have hsplitBase₁ : (400 / ε) * qR * L ≤ (N₁ : ℝ) := by
    calc
      (400 / ε) * qR * L ≤ c * qR * L := by gcongr
      _ ≤ (N₁ : ℝ) := hN₁
  have hsplitBase₂ : (400 / ε) * qR * L ≤ (N₂ : ℝ) := by
    calc
      (400 / ε) * qR * L ≤ c * qR * L := by gcongr
      _ ≤ (N₂ : ℝ) := hN₂
  have htMarg₁ : 20 * L ≤
      δ ^ (2 : ℕ) * (1 / qR) * (N₁ : ℝ) / 4 := by
    calc
      20 * L = δ ^ (2 : ℕ) * (1 / qR) *
          ((80 / δ ^ (2 : ℕ)) * qR * L) / 4 := by
            field_simp
            <;> ring
      _ ≤ δ ^ (2 : ℕ) * (1 / qR) * (N₁ : ℝ) / 4 := by gcongr
  have htMarg₂ : 20 * L ≤
      δ ^ (2 : ℕ) * (1 / qR) * (N₂ : ℝ) / 4 := by
    calc
      20 * L = δ ^ (2 : ℕ) * (1 / qR) *
          ((80 / δ ^ (2 : ℕ)) * qR * L) / 4 := by
            field_simp
            <;> ring
      _ ≤ δ ^ (2 : ℕ) * (1 / qR) * (N₂ : ℝ) / 4 := by gcongr
  have htSplit₁ : 20 * qR * L ≤ (1 / 10) * (ε / 2) * (N₁ : ℝ) := by
    calc
      20 * qR * L = (1 / 10) * (ε / 2) * ((400 / ε) * qR * L) := by
        field_simp
        <;> ring
      _ ≤ (1 / 10) * (ε / 2) * (N₁ : ℝ) := by gcongr
  have htSplit₂ : 20 * qR * L ≤ (1 / 10) * (ε / 2) * (N₂ : ℝ) := by
    calc
      20 * qR * L = (1 / 10) * (ε / 2) * ((400 / ε) * qR * L) := by
        field_simp
        <;> ring
      _ ≤ (1 / 10) * (ε / 2) * (N₂ : ℝ) := by gcongr
  have h20exp : (20 : ℝ) ≤ Real.exp 4 := by
    have hseries := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num) 4
    norm_num [Finset.sum_range_succ] at hseries ⊢
    linarith
  have hlog20 : Real.log 20 ≤ 4 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr h20exp
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlogq : Real.log qR ≤ L := by
    rw [hqR, hLdef]
    linarith [le_max_right (Real.log (Fintype.card A : ℝ))
      (Real.log (Fintype.card Q : ℝ))]
  have hlogMarg : Real.log (20 * (2 * qR)) ≤ 20 * L := by
    rw [Real.log_mul (by norm_num : (20 : ℝ) ≠ 0) (mul_ne_zero (by norm_num) hqpos.ne'),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hqpos.ne']
    linarith
  have hmpos : 0 < mR := by rw [hmR]; positivity
  have hlogm : Real.log mR = qR * Real.log (Fintype.card A : ℝ) := by
    rw [hmR]
    push_cast
    rw [Real.log_pow, hqR]
  have hlogA_le : Real.log (Fintype.card A : ℝ) ≤ L := by
    rw [hLdef]
    linarith [le_max_left (Real.log (Fintype.card A : ℝ))
      (Real.log (Fintype.card Q : ℝ))]
  have hqlogA : qR * Real.log (Fintype.card A : ℝ) ≤ qR * L :=
    mul_le_mul_of_nonneg_left hlogA_le (le_of_lt hqpos)
  have hqLone : 1 ≤ qR * L := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ qR * L := mul_le_mul hqone hL (by norm_num) (le_of_lt hqpos)
  have hlogSplit : Real.log (20 * mR) ≤ 20 * qR * L := by
    rw [Real.log_mul (by norm_num : (20 : ℝ) ≠ 0) hmpos.ne', hlogm]
    nlinarith
  let MarginalBad₁ : (Fin N₁ → Q₁) → Prop := fun S₁ => ∃ x : Q,
    δ / qR < |probA V.q₁ S₁ (fun r => V.q r = x) - 1 / qR|
  let MarginalBad₂ : (Fin N₂ → Q₂) → Prop := fun S₂ => ∃ x : Q,
    δ / qR < |probA V.q₂ S₂ (fun r => V.q r = x) - 1 / qR|
  let SplitBad₁ : (Fin N₁ → Q₁) → Prop := fun S₁ => ∃ P : Q → A,
    (3 / 4) * ε < Probability.avg fun j : Fin N₁ => V.splitEpsilon P (splitOf P) (S₁ j)
  let SplitBad₂ : (Fin N₂ → Q₂) → Prop := fun S₂ => ∃ P : Q → A,
    (3 / 4) * ε < Probability.avg fun j : Fin N₂ =>
      V.swapComponents.splitEpsilon P (splitSwap P) (S₂ j)
  have hmarg₁ : Probability.eventProb MarginalBad₁ ≤ 1 / 20 := by
    have htail := eventProb_exists_probA_deviation_le_relative V.q V.q₁ hN₁pos hδ
      (le_of_lt hδ1) hV.uniform_q hV.uniform_q₁
    rw [← hqR] at htail
    calc
      Probability.eventProb MarginalBad₁ ≤ qR *
          (2 * Real.exp (-(δ ^ (2 : ℕ) * (1 / qR) * (N₁ : ℝ) / 4))) := htail
      _ = (2 * qR) * Real.exp (-(δ ^ (2 : ℕ) * (1 / qR) * (N₁ : ℝ) / 4)) := by ring
      _ ≤ 1 / 20 := mul_exp_neg_le_one_twentieth_of_log (by positivity)
        (hlogMarg.trans htMarg₁)
  have hmarg₂ : Probability.eventProb MarginalBad₂ ≤ 1 / 20 := by
    have htail := eventProb_exists_probA_deviation_le_relative V.q V.q₂ hN₂pos hδ
      (le_of_lt hδ1) hV.uniform_q hV.uniform_q₂
    rw [← hqR] at htail
    calc
      Probability.eventProb MarginalBad₂ ≤ qR *
          (2 * Real.exp (-(δ ^ (2 : ℕ) * (1 / qR) * (N₂ : ℝ) / 4))) := htail
      _ = (2 * qR) * Real.exp (-(δ ^ (2 : ℕ) * (1 / qR) * (N₂ : ℝ) / 4)) := by ring
      _ ≤ 1 / 20 := mul_exp_neg_le_one_twentieth_of_log (by positivity)
        (hlogMarg.trans htMarg₂)
  have hsplitBad₁ : Probability.eventProb SplitBad₁ ≤ 1 / 20 := by
    have htail := eventProb_exists_avg_splitEpsilon_gt_three_quarters_le hε hV splitOf
      (fun P => (hsplit P).1) hN₁pos
    rw [← hmR] at htail
    exact htail.trans (mul_exp_neg_le_one_twentieth_of_log hmpos (hlogSplit.trans htSplit₁))
  have hsplitBad₂ : Probability.eventProb SplitBad₂ ≤ 1 / 20 := by
    have htail := eventProb_exists_avg_splitEpsilon_gt_three_quarters_le
      (V := V.swapComponents) hε (swapComponents_properties hV) splitSwap
      (fun P P₂ P₁ => by simpa [swapComponents, splitSwap] using (hsplit P).2 P₁ P₂) hN₂pos
    rw [← hmR] at htail
    exact htail.trans (mul_exp_neg_le_one_twentieth_of_log hmpos (hlogSplit.trans htSplit₂))
  have hbad : Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
      MarginalBad₁ SS.1 ∨ MarginalBad₂ SS.2 ∨ SplitBad₁ SS.1 ∨ SplitBad₂ SS.2) ≤ 1 / 5 := by
    have h₁ := Probability.eventProb_or_le
      (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => MarginalBad₁ SS.1)
      (fun SS => MarginalBad₂ SS.2 ∨ SplitBad₁ SS.1 ∨ SplitBad₂ SS.2)
    have h₂ := Probability.eventProb_or_le
      (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => MarginalBad₂ SS.2)
      (fun SS => SplitBad₁ SS.1 ∨ SplitBad₂ SS.2)
    have h₃ := Probability.eventProb_or_le
      (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => SplitBad₁ SS.1)
      (fun SS => SplitBad₂ SS.2)
    have hmarg₁prod : Probability.eventProb
        (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => MarginalBad₁ SS.1) ≤ 1 / 20 := by
      rw [eventProb_prod_fst_eq']
      exact hmarg₁
    have hmarg₂prod : Probability.eventProb
        (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => MarginalBad₂ SS.2) ≤ 1 / 20 := by
      rw [eventProb_prod_snd_eq']
      exact hmarg₂
    have hsplitBad₁prod : Probability.eventProb
        (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => SplitBad₁ SS.1) ≤ 1 / 20 := by
      rw [eventProb_prod_fst_eq']
      exact hsplitBad₁
    have hsplitBad₂prod : Probability.eventProb
        (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => SplitBad₂ SS.2) ≤ 1 / 20 := by
      rw [eventProb_prod_snd_eq']
      exact hsplitBad₂
    calc
      Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
          MarginalBad₁ SS.1 ∨ MarginalBad₂ SS.2 ∨ SplitBad₁ SS.1 ∨ SplitBad₂ SS.2)
          ≤ Probability.eventProb
              (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => MarginalBad₁ SS.1) +
            Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
              MarginalBad₂ SS.2 ∨ SplitBad₁ SS.1 ∨ SplitBad₂ SS.2) := h₁
      _ ≤ 1 / 20 + Probability.eventProb
            (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
              MarginalBad₂ SS.2 ∨ SplitBad₁ SS.1 ∨ SplitBad₂ SS.2) := by
          linarith [hmarg₁prod]
      _ ≤ 1 / 20 + (Probability.eventProb
            (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => MarginalBad₂ SS.2) +
            Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
              SplitBad₁ SS.1 ∨ SplitBad₂ SS.2)) := by
          linarith [h₂]
      _ ≤ 1 / 20 + (1 / 20 + Probability.eventProb
            (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
              SplitBad₁ SS.1 ∨ SplitBad₂ SS.2)) := by
          linarith [hmarg₂prod]
      _ ≤ 1 / 20 + (1 / 20 + (Probability.eventProb
            (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => SplitBad₁ SS.1) +
            Probability.eventProb
              (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) => SplitBad₂ SS.2))) := by
          linarith [h₃]
      _ ≤ 1 / 20 + (1 / 20 + (1 / 20 + 1 / 20)) := by
          linarith [hsplitBad₁prod, hsplitBad₂prod]
      _ = 1 / 5 := by norm_num
  have hNTbase : (180 / ε) *
      (1 + (Fintype.card Q : ℝ) * Real.log (Fintype.card A : ℝ)
        + (N₁ : ℝ) * Real.log (Fintype.card A₁ : ℝ)
        + (N₂ : ℝ) * Real.log (Fintype.card A₂ : ℝ)) ≤ (NT : ℝ) := by
    exact (mul_le_mul_of_nonneg_right hTailTerm (by positivity)).trans hNT
  have hNTposR : (0 : ℝ) < NT := by
    have hbasepos : 0 < (180 / ε) * (1 + (Fintype.card Q : ℝ) * Real.log (Fintype.card A : ℝ)
        + (N₁ : ℝ) * Real.log (Fintype.card A₁ : ℝ)
        + (N₂ : ℝ) * Real.log (Fintype.card A₂ : ℝ)) := by positivity
    exact lt_of_lt_of_le hbasepos hNTbase
  have hNTpos : 0 < NT := by exact_mod_cast hNTposR
  have hgood : ∀ SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂),
      ¬ (MarginalBad₁ SS.1 ∨ MarginalBad₂ SS.2 ∨ SplitBad₁ SS.1 ∨ SplitBad₂ SS.2) →
      5 / 6 ≤ Probability.eventProb (fun T : Fin NT → V.stageThreeSpace SS.1 SS.2 =>
        ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
          V.stageThreeAcceptProb SS.1 SS.2 T P P₁ P₂ ≤ 7 * ε) := by
    intro SS hnot
    have hclose₁ : ∀ x : Q,
        |probA V.q₁ SS.1 (fun r => V.q r = x) - 1 / (Fintype.card Q : ℝ)| ≤
          δ / (Fintype.card Q : ℝ) := by
      rw [← hqR]
      intro x
      exact le_of_not_gt fun hx => hnot (Or.inl ⟨x, hx⟩)
    have hclose₂ : ∀ x : Q,
        |probA V.q₂ SS.2 (fun r => V.q r = x) - 1 / (Fintype.card Q : ℝ)| ≤
          δ / (Fintype.card Q : ℝ) := by
      rw [← hqR]
      intro x
      exact le_of_not_gt fun hx => hnot (Or.inr (Or.inl ⟨x, hx⟩))
    have hsplit₁ : ∀ P : Q → A,
        Probability.avg (fun j : Fin N₁ => V.splitEpsilon P (splitOf P) (SS.1 j)) ≤
          (3 / 4) * ε := by
      intro P
      exact le_of_not_gt fun hx => hnot (Or.inr (Or.inr (Or.inl ⟨P, hx⟩)))
    have hsplit₂ : ∀ P : Q → A,
        Probability.avg (fun j : Fin N₂ => V.swapComponents.splitEpsilon P (splitOf P)ᶜ (SS.2 j)) ≤
          (3 / 4) * ε := by
      intro P
      exact le_of_not_gt fun hx => hnot (Or.inr (Or.inr (Or.inr ⟨P, hx⟩)))
    have hmean := stageThreeMean_le_six_of_close hε hV splitOf SS.1 SS.2
      (le_of_lt hδ) hδε hδquarter hclose₁ hclose₂ hsplit₁ hsplit₂
    have hconseq₁ := consequences_of_forall_probA_close V.q V.q₁ SS.1
      (le_of_lt hδ) hδ1 hclose₁
    have hconseq₂ := consequences_of_forall_probA_close V.q V.q₂ SS.2
      (le_of_lt hδ) hδ1 hclose₂
    letI : Nonempty (V.stageThreeSpace SS.1 SS.2) := by
      obtain ⟨x₀⟩ := ‹Nonempty Q›
      obtain ⟨p₁⟩ := hconseq₁.1 x₀
      obtain ⟨p₂⟩ := hconseq₂.1 x₀
      exact ⟨(stageThreeSpaceEquivSigma V SS.1 SS.2).symm ⟨x₀, p₁, p₂⟩⟩
    have htail := eventProb_exists_realizable_stageThreeAcceptProb_gt_le hNTpos hmean
    have htail6 := htail.trans (stageThree_strategy_union_tail_le_one_sixth hε hNTbase)
    have hnotTail : 5 / 6 ≤ Probability.eventProb (fun T : Fin NT → V.stageThreeSpace SS.1 SS.2 =>
        ¬ ∃ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
          7 * ε < Probability.eventProb (fun k : Fin NT =>
            V.stageThreeAcceptIdx SS.1 SS.2 P (fun j => P₁ (SS.1 j))
              (fun j => P₂ (SS.2 j)) (T k))) := by
      rw [Probability.eventProb_not_eq_one_sub]
      linarith
    refine hnotTail.trans (Probability.eventProb_mono ?_)
    intro T hnone P P₁ P₂
    rw [stageThreeAcceptProb_eq_idx]
    apply le_of_not_gt
    intro hgt
    exact hnone ⟨P, P₁, P₂, hgt⟩
  have hnotBad : 4 / 5 ≤ Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
      ¬ (MarginalBad₁ SS.1 ∨ MarginalBad₂ SS.2 ∨ SplitBad₁ SS.1 ∨ SplitBad₂ SS.2)) := by
    rw [Probability.eventProb_not_eq_one_sub]
    linarith
  exact hnotBad.trans (Probability.eventProb_mono hgood)

/-- The common size chosen for the two outer question samples in Lemma 4.12. -/
def lemma412OuterSampleSize (Q A : Type*) [Fintype Q] [Fintype A] (ε : ℝ) : ℕ :=
  Nat.ceil (lemma412Constant ε * (Fintype.card Q : ℝ)
    * (1 + max (Real.log (Fintype.card A : ℝ))
      (Real.log (Fintype.card Q : ℝ))))

/-- The number of conditional `T` samples required after choosing both outer samples. -/
def lemma412InnerSampleCount (Q A A₁ A₂ : Type*) [Fintype Q] [Fintype A] [Fintype A₁]
    [Fintype A₂] (ε : ℝ) : ℕ :=
  let N := lemma412OuterSampleSize Q A ε
  Nat.ceil (lemma412Constant ε *
    (1 + (Fintype.card Q : ℝ) * Real.log (Fintype.card A : ℝ)
      + (N : ℝ) * Real.log (Fintype.card A₁ : ℝ)
      + (N : ℝ) * Real.log (Fintype.card A₂ : ℝ)))

/-- The Stage-III verifier's random-bit count, obtained by padding the required `T` sample count
to the next power of two. -/
def lemma412RandomBits (Q A A₁ A₂ : Type*) [Fintype Q] [Fintype A] [Fintype A₁]
    [Fintype A₂] (ε : ℝ) : ℕ :=
  Nat.clog 2 (lemma412InnerSampleCount Q A A₁ A₂ ε)

theorem lemma412OuterSampleSize_spec [Fintype Q] [Fintype A] (ε : ℝ) :
    lemma412Constant ε * (Fintype.card Q : ℝ)
        * (1 + max (Real.log (Fintype.card A : ℝ))
          (Real.log (Fintype.card Q : ℝ))) ≤
      (lemma412OuterSampleSize Q A ε : ℝ) := by
  exact Nat.le_ceil _

theorem lemma412InnerSampleCount_spec [Fintype Q] [Fintype A] [Fintype A₁] [Fintype A₂]
    (ε : ℝ) :
    lemma412Constant ε *
        (1 + (Fintype.card Q : ℝ) * Real.log (Fintype.card A : ℝ)
          + (lemma412OuterSampleSize Q A ε : ℝ) * Real.log (Fintype.card A₁ : ℝ)
          + (lemma412OuterSampleSize Q A ε : ℝ) * Real.log (Fintype.card A₂ : ℝ)) ≤
      (lemma412InnerSampleCount Q A A₁ A₂ ε : ℝ) := by
  exact Nat.le_ceil _

theorem lemma412InnerSampleCount_le_pow [Fintype Q] [Fintype A] [Fintype A₁] [Fintype A₂]
    (ε : ℝ) :
    lemma412InnerSampleCount Q A A₁ A₂ ε ≤
      2 ^ lemma412RandomBits Q A A₁ A₂ ε := by
  exact Nat.le_pow_clog (by norm_num) _

/-- Lemma 4.12 instantiated at its canonical uniform outer sample size and power-of-two inner
sample size. -/
theorem lemma412_canonical [Fintype Q] [Nonempty Q] [Fintype Q₁] [Fintype Q₂] [Fintype A]
    [Fintype A₁] [Fintype A₂] [Nonempty A] [Nonempty A₁] [Nonempty A₂] [Nonempty Ω]
    {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {ε : ℝ} (hε : 0 < ε)
    (hV : V.Properties ε) :
    4 / 5 ≤ Probability.eventProb
      (fun SS : (Fin (lemma412OuterSampleSize Q A ε) → Q₁) ×
          (Fin (lemma412OuterSampleSize Q A ε) → Q₂) =>
        5 / 6 ≤ Probability.eventProb
          (fun T : Fin (2 ^ lemma412RandomBits Q A A₁ A₂ ε) →
              V.stageThreeSpace SS.1 SS.2 =>
            ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
              V.stageThreeAcceptProb SS.1 SS.2 T P P₁ P₂ ≤ 7 * ε)) := by
  apply lemma412_explicit hε hV
  · exact lemma412OuterSampleSize_spec ε
  · exact lemma412OuterSampleSize_spec ε
  · exact (lemma412InnerSampleCount_spec ε).trans (by
      exact_mod_cast lemma412InnerSampleCount_le_pow (Q := Q) (A := A) (A₁ := A₁) (A₂ := A₂) ε)

/-- **Lemma 4.12**, in the paper's existential-constant form. -/
theorem lemma412 [Fintype Q] [Nonempty Q] [Fintype Q₁] [Fintype Q₂] [Fintype A] [Fintype A₁]
    [Fintype A₂] [Nonempty A] [Nonempty A₁] [Nonempty A₂] [Nonempty Ω]
    {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {ε : ℝ} (hε : 0 < ε) (hV : V.Properties ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ N₁ N₂ NT : ℕ,
      c * (Fintype.card Q : ℝ)
          * (1 + max (Real.log (Fintype.card A : ℝ))
            (Real.log (Fintype.card Q : ℝ))) ≤ (N₁ : ℝ) →
      c * (Fintype.card Q : ℝ)
          * (1 + max (Real.log (Fintype.card A : ℝ))
            (Real.log (Fintype.card Q : ℝ))) ≤ (N₂ : ℝ) →
      c * (1 + (Fintype.card Q : ℝ) * Real.log (Fintype.card A : ℝ)
            + (N₁ : ℝ) * Real.log (Fintype.card A₁ : ℝ)
            + (N₂ : ℝ) * Real.log (Fintype.card A₂ : ℝ)) ≤ (NT : ℝ) →
      4 / 5 ≤ Probability.eventProb (fun SS : (Fin N₁ → Q₁) × (Fin N₂ → Q₂) =>
        5 / 6 ≤ Probability.eventProb (fun T : Fin NT → V.stageThreeSpace SS.1 SS.2 =>
          ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
            V.stageThreeAcceptProb SS.1 SS.2 T P P₁ P₂ ≤ 7 * ε)) := by
  exact ⟨lemma412Constant ε, lemma412Constant_pos hε,
    lemma412_explicit hε hV⟩

/-! ## The promise problem `Π` of the proof of Lemma 4.5 -/

/-- **`Π`'s YES-instances** (GS, proof of Lemma 4.5): "an instance is a YES-instance if
`W_{S₁,S₂,T}` accepts `φ` with probability one". -/
def StageThreeYes (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ NT : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (T : Fin NT → V.stageThreeSpace S₁ S₂) : Prop :=
  ∃ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂), V.stageThreeAcceptProb S₁ S₂ T P P₁ P₂ = 1

/-- **`Π`'s NO-instances** (GS, proof of Lemma 4.5): "the instance is a NO-instance if `W_{S₁,S₂,T}`
accepts with probability at most `ε`". -/
def StageThreeNo (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ NT : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (T : Fin NT → V.stageThreeSpace S₁ S₂) (ε : ℝ) : Prop :=
  ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂), V.stageThreeAcceptProb S₁ S₂ T P P₁ P₂ ≤ ε

end AbstractedVerifier

/-! ## Randomized length-preserving reductions (GS §4.2)

> For a function `ℓ : Z⁺ → Z⁺`, a reduction is `ℓ(n)`-length preserving if it maps instances of
> length `n` to instances of length at most `ℓ(n)`.

**This library has no model of computation for these reductions**, so nothing below says
"probabilistic polynomial time". What `RandomizedReduction` captures is the *extensional*
content: a family of maps from size-`n` source instances and a finite, input-dependent
two-stage coin space to target instances at the same family index `n`, whose intrinsic encoded
lengths are at most `ℓ(n)`, with perfect completeness on YES-instances and error `1/3` on
NO-instances (GS, proof of Lemma 4.5: "This reduction always maps satisfiable instances of SAT to
yes-instances of `Π` and, by Lemma 4.12, with probability at least `2/3`, it maps unsatisfiable
instances of SAT to no-instances of `Π`"). This is the same convention used for Lemma A.2 in
`PCP.GoldreichSudan.GapPCS`. -/

/-- The extensional content of an `ℓ(n)`-length-preserving randomized reduction from the promise
problem `(Src, SrcYes)` to the promise problem `(Tgt, TgtYes, TgtNo)` (GS §4.2, proof of Lemma 4.5).
It carries **no** computability content; see the section docstring. -/
structure RandomizedReduction (Src : ℕ → Type) (SrcYes : ∀ n, Src n → Prop)
    (Tgt : ℕ → Type) (TgtYes TgtNo : ∀ n, Tgt n → Prop)
    (TgtLength : ∀ n, Tgt n → ℕ) (ell : ℕ → ℕ) where
  /-- The reduction's outer coin space at input size `n`, dependent on the source instance. -/
  OuterCoins : ∀ n, Src n → Type
  [outerCoinsFintype : ∀ n x, Fintype (OuterCoins n x)]
  /-- The conditional inner coin space. It depends on the outer coin, which keeps the two-stage
sampling dependent. -/
  InnerCoins : ∀ n (x : Src n), OuterCoins n x → Type
  [innerCoinsFintype : ∀ n x ω, Fintype (InnerCoins n x ω)]
  /-- The reduction map keeps the source-size family index. -/
  map : ∀ n x (ω : OuterCoins n x), InnerCoins n x ω → Tgt n
  /-- The mapped target instance has encoded length at most `ℓ(n)`. -/
  length_le : ∀ (n : ℕ) (x : Src n) (ω : OuterCoins n x) (η : InnerCoins n x ω),
    TgtLength n (map n x ω η) ≤ ell n
  /-- YES-instances always map to YES-instances (GS, proof of Lemma 4.5). -/
  maps_yes : ∀ (n : ℕ) (x : Src n), SrcYes n x →
    ∀ (ω : OuterCoins n x) (η : InnerCoins n x ω), TgtYes n (map n x ω η)
  /-- NO-instances map to NO-instances with probability at least `2/3` (GS, proof of Lemma 4.5). -/
  maps_no : ∀ (n : ℕ) (x : Src n), ¬ SrcYes n x →
    2 / 3 ≤ Probability.avg (fun ω : OuterCoins n x =>
      Probability.eventProb (fun η : InnerCoins n x ω => TgtNo n (map n x ω η)))

attribute [instance] RandomizedReduction.outerCoinsFintype RandomizedReduction.innerCoinsFintype

end

end
end PCP.GoldreichSudan
