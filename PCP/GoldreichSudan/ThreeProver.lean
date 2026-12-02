import PCP.GoldreichSudan.TwoIP
import PCP.BSVW03.ShortPCP

/-!
# Goldreich–Sudan §4.2.1–4.2.2 — the abstracted 3-prover verifier and Stage I

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

This file formalizes GS §4.2–§4.2.2: Definition 4.4 (the class `MIP_{c,s}[p,r,a]`), the
abstraction of the Harsha–Sudan / Corollary A.4 verifier of §4.2.1, the Stage-I verifier `W` of
§4.2.2, and **Claim 4.8**.

All probabilities are finite uniform averages `Probability.eventProb` / `Probability.avg`; no
`PMF`, no measure theory.

## Modeling choices

* **`MIP` reuses `PCP.BSVW03.ProverOneRound`** for the operational part of Definition 4.4, and
  the `Fin (2 ^ ·)` encoding of randomness and answer length used by `PCP.BSVW03.MIPFamily`. What is
  *not* captured is Definition 4.4's requirement that the verifier be a **probabilistic
  polynomial-time machine**: this library has no computability model for such verifiers, so
  `MIP` is the information-theoretic content of GS's complexity class.
* **The four "properties" of §4.2.1 are bundled as `AbstractedVerifier.Properties`, a `Prop`-valued
  structure over an input verifier.** They are *hypotheses about a given verifier*, the one produced
  by Corollary A.4 / Harsha–Sudan (GS reference [15]), with which this construction composes.
  The Stage-I verifier `W` and Claim 4.8 are defined and proved here.
* **Property (2), sampleability, is not captured.** GS's property (2) (GS §4.2.1) says the
  verifier tosses `O(log n)` coins, so that a uniform element of `{r | q(r) = x}` can be generated
  in `poly(n)` time. That is a statement about *algorithmic* sampling, which this library does
  not model. Everything downstream of it here — the Stage-I sample space `coincidingPairs` —
  is defined directly as a finite type and sampled uniformly, which is exactly what property (2)
  provides in the paper. `Properties` has no field for property (2).
* **The Stage-I coin space is `{p : Ω × Ω // q p.1 = q p.2}`, sampled uniformly.** GS's process is
  "pick `q ∈ Q` uniformly, then `r₁, r₂` uniformly and independently from `{r | q(r) = q}`"
  (GS §4.2.2). Uniform sampling from the set of *coinciding pairs* is the same
  distribution precisely because property (3) makes every fiber of `q` the same size — a fiber `F`
  gets weight `|F|²/∑|F'|²`, which equals `1/|Q|` exactly when all `|F'|` agree. For a non-uniform
  `q` the two processes differ; the equality is proved in
  `eventProb_fst_coincidingPairs`.

## Defects in the source

* **The displays (2) and (3) in GS §4.2.1 are garbled.** They read
  `Pr_r[q(r) ∈ Q' ∧ V₁(r, f(Q(r)), P₁(Q₁(r)))]`, mixing up the *question spaces* `Q, Q₁` with the
  *query maps* `q, q₁`, and naming the first prover `f` in one place and `P` in another. The only
  sensible reading — the one formalized here — is
  `Pr_r[q(r) ∈ Q' ∧ V₁(r, P(q(r)), P₁(q₁(r)))] < ε/2` and
  `Pr_r[q(r) ∉ Q' ∧ V₂(r, P(q(r)), P₂(q₂(r)))] < ε/2`.
* **The proof of Claim 4.8 writes `q(r)` in both terms** of the union bound
  where `q(r₁)` and `q(r₂)` are meant. (Harmlessly: `q(r₁) = q(r₂)` on the Stage-I sample space.)

## Main definitions

* `MIP` — GS Definition 4.4, `MIP_{c,s}[p,r,a]`.
* `AbstractedVerifier` — the 3-prover verifier of GS §4.2.1, carrying `q, q₁, q₂`,
  the acceptance predicate `V`, and the two predicates `V₁, V₂` of property (1).
* `AbstractedVerifier.Properties` — properties (1), (3), (4) of GS §4.2.1, as
  hypotheses about the input verifier. Property (2) is deliberately absent; see above.
* `AbstractedVerifier.coincidingPairs`, `stageOneAccept`, `stageOneAcceptProb` — the Stage-I
  verifier `W` of GS §4.2.2.

## Main results

* `AbstractedVerifier.eventProb_fst_coincidingPairs` / `eventProb_snd_coincidingPairs` — the key
  intermediate step of the proof of Claim 4.8: under the Stage-I sampling each
  `rᵢ` is *marginally* uniform on `Ω`, though `r₁` and `r₂` are not independent.
* `AbstractedVerifier.stageOne_completeness` and `AbstractedVerifier.stageOne_soundness` —
  **Claim 4.8**: `W` has perfect completeness and soundness at most `ε`.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

/-! ## Definition 4.4: constant-prover one-round proof systems -/

/-- **GS Definition 4.4**: `L ∈ MIP_{c,s}[p, r, a]` — a `p`-prover one-round
proof system for the promise family `Instance` with YES/NO predicates `Valid`/`Invalid`,
completeness `c`, soundness `s`, randomness complexity `r(n)` and answer length `a(n)`.

The operational part reuses `PCP.BSVW03.ProverOneRound`, and the `Fin (2 ^ ·)` encoding of
`r(n)` and `a(n)` mirrors `PCP.BSVW03.MIPFamily`.

**Not captured:** Definition 4.4 requires the verifier to be a *probabilistic polynomial-time*
machine. This library has no computability model for such verifiers, so this structure is the
information-theoretic content of GS's class: it fixes the randomness and answer lengths and the
completeness/soundness thresholds, but says nothing about the verifier's efficiency. -/
structure MIP (p : ℕ) (c s : ℝ) (rand ans : ℕ → ℕ) (Instance : ℕ → Type)
    (Valid Invalid : ∀ n, Instance n → Prop) where
  /-- The question space at input length `n` (the answers live in `Fin (2 ^ ans n)`). -/
  Question : ℕ → Type
  /-- The question space is finite (used by the Harsha–Sudan truncation step). -/
  questionFintype : ∀ n, Fintype (Question n)
  /-- The verifier at input length `n`, tossing `rand n` coins. -/
  verifier : ∀ n : ℕ, PCP.BSVW03.ProverOneRound p (Instance n) (Fin (2 ^ rand n))
    (Question n) (Fin (2 ^ ans n))
  /-- **Completeness** (GS Definition 4.4): yes-instances admit a strategy accepted with
  probability at least `c`. -/
  completeness : ∀ n : ℕ, (verifier n).CompletenessAtLeast c (Valid n)
  /-- **Soundness** (GS §4.2): promised NO-instances are accepted with probability at
  most `s` by every strategy. Instances outside both sides of the promise impose no obligation. -/
  soundness : ∀ (n : ℕ) (φ : Instance n), Invalid n φ →
    ∀ strat : PCP.BSVW03.ProverOneRound.Strategy p (Question n) (Fin (2 ^ ans n)),
      (verifier n).acceptanceProb φ strat ≤ s

/-! ## §4.2.1: the abstracted verifier of Corollary A.4 -/

/-- **The 3-prover verifier of §4.2.1** (GS §4.2.1): the verifier interacts with provers
`P, P₁, P₂` over question spaces `Q, Q₁, Q₂` and answer spaces `A, A₁, A₂`, querying
`q(r), q₁(r), q₂(r)` on coins `r` and accepting according to `accept r a a₁ a₂` (GS's
`V_x(r, a, a₁, a₂)`). The two predicates `V₁, V₂` of property (1) are carried as data; the
property that they decompose `accept` is `StructuralProperties.decomposes`. -/
structure AbstractedVerifier (Q Q₁ Q₂ A A₁ A₂ Ω : Type*) [Fintype Ω] where
  /-- The query to prover `P`. -/
  q : Ω → Q
  /-- The query to prover `P₁`. -/
  q₁ : Ω → Q₁
  /-- The query to prover `P₂`. -/
  q₂ : Ω → Q₂
  /-- The verifier's acceptance predicate `V(r, a, a₁, a₂)`. -/
  accept : Ω → A → A₁ → A₂ → Prop
  /-- The first component predicate `V₁(r, a, a₁)` of property (1). -/
  V₁ : Ω → A → A₁ → Prop
  /-- The second component predicate `V₂(r, a, a₂)` of property (1). -/
  V₂ : Ω → A → A₂ → Prop

namespace AbstractedVerifier

variable {Q Q₁ Q₂ A A₁ A₂ Ω : Type*} [Fintype Ω]

/-- **Unconditional properties (1) and (3) of GS §4.2.1.**

The decomposition and uniform query marginals are structural facts about the verifier and are
available on both YES and NO instances.  Property (4), the `Q'_P` split, is kept separate below
because the paper introduces it only for a NO instance.

**Property (2) — sampleability — is deliberately absent.** It is algorithmic rather than a
finite proposition in this development. -/
structure StructuralProperties [Fintype Q] [Fintype Q₁] [Fintype Q₂]
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) : Prop where
  /-- **Property (1)** (GS §4.2.1): the acceptance predicate decomposes as
  `V(r, a, a₁, a₂) = V₁(r, a, a₁) ∧ V₂(r, a, a₂)`. -/
  decomposes : ∀ (r : Ω) (a : A) (a₁ : A₁) (a₂ : A₂),
    V.accept r a a₁ a₂ ↔ (V.V₁ r a a₁ ∧ V.V₂ r a a₂)
  /-- **Property (3)** (GS §4.2.1), for prover `P`: `q(r)` is uniform over `Q`. -/
  uniform_q : ∀ x : Q, Probability.eventProb (fun r : Ω => V.q r = x) = 1 / (Fintype.card Q : ℝ)
  /-- **Property (3)** (GS §4.2.1), for prover `P₁`. -/
  uniform_q₁ : ∀ x : Q₁, Probability.eventProb (fun r : Ω => V.q₁ r = x) =
    1 / (Fintype.card Q₁ : ℝ)
  /-- **Property (3)** (GS §4.2.1), for prover `P₂`. -/
  uniform_q₂ : ∀ x : Q₂, Probability.eventProb (fun r : Ω => V.q₂ r = x) =
    1 / (Fintype.card Q₂ : ℝ)

/-- **Properties (1), (3) and (4) of GS §4.2.1.** This extends `StructuralProperties` by the
no-instance split of property (4).

These are *hypotheses about a given verifier*, the one delivered by Corollary A.4
(equivalently, Harsha–Sudan, GS reference [15]), with which this construction composes. The
Stage-I verifier below and Claim 4.8 are constructed and proved from them.

The parameter `ε` is the soundness parameter, and the whole bundle is stated for a *fixed
no-instance* `x` (GS drop the subscript `x` throughout §4.2.1): `V = V_x` here.

**Property (2) — sampleability — is deliberately absent.** It asserts that a uniform element of
`{r | q(r) = x}` can be generated in polynomial time (GS §4.2.1); this library has no model of
computation in which that could be stated, so the bundle has no field for it. -/
structure Properties [Fintype Q] [Fintype Q₁] [Fintype Q₂]
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (ε : ℝ)
    : Prop extends StructuralProperties V where
  /-- **Property (4)** (GS §4.2.1): for every `P`-strategy there is a set `Q'_P ⊆ Q`
  splitting the coins so that each of the two component tests catches all but `ε/2` of the
  acceptance mass on its side of the split.

  This is the *sensible* reading of the paper's garbled display, which writes `f(Q(r))` and
  `P₁(Q₁(r))` where `P(q(r))` and `P₁(q₁(r))` are meant; see the module docstring. -/
  split : ∀ P : Q → A, ∃ Q' : Set Q,
    (∀ (P₁ : Q₁ → A₁) (_P₂ : Q₂ → A₂),
      Probability.eventProb (fun r : Ω => V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r))) < ε / 2) ∧
    (∀ (_P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
      Probability.eventProb (fun r : Ω => V.q r ∉ Q' ∧ V.V₂ r (P (V.q r)) (P₂ (V.q₂ r))) < ε / 2)

/-! ### Fibers of the query map `q` -/

/-- `|q⁻¹(x)|`, the number of coins mapping to the question `x`. -/
def fiberCard (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) [DecidableEq Q] (x : Q) : ℕ :=
  (Finset.univ.filter fun r : Ω => V.q r = x).card

/-- Property (3) in the form the Stage-I analysis uses: all fibers of `q` have the same size. -/
theorem fiberCard_eq_of_uniform [Nonempty Ω] [DecidableEq Q] [Fintype Q] [Fintype Q₁]
    [Fintype Q₂] {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {ε : ℝ} (hV : V.Properties ε)
    (x y : Q) : V.fiberCard x = V.fiberCard y := by
  classical
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 := hV.uniform_q x
  have h2 := hV.uniform_q y
  rw [eventProb_eq_card_filter_div] at h1 h2
  have : ((V.fiberCard x : ℝ)) = ((V.fiberCard y : ℝ)) := by
    unfold fiberCard
    field_simp at h1 h2
    rw [h1, h2]
  exact_mod_cast this

/-- The fiber of `q` containing a coin `r` is nonempty. -/
theorem fiberCard_pos [DecidableEq Q] (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (r : Ω) :
    0 < V.fiberCard (V.q r) := by
  classical
  refine Finset.card_pos.mpr ⟨r, ?_⟩
  simp [Finset.mem_filter]

/-! ## §4.2.2: the Stage-I verifier `W` -/

/-- **The Stage-I sample space** (GS §4.2.2): pairs of coins agreeing on the question sent
to prover `P`. Uniform sampling from this type is GS's "pick `q ∈ Q` uniformly, then `r₁, r₂`
uniformly and independently from `{r | q(r) = q}`", *because* property (3) makes every fiber of
`q` the same size (see `eventProb_fst_coincidingPairs`).

Declared as an `abbrev` so the underlying subtype's `Fintype` instance applies and subtype
coercions stay rewritable. -/
abbrev coincidingPairs (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) : Type _ :=
  {p : Ω × Ω // V.q p.1 = V.q p.2}

/-- The Stage-I sample space is nonempty: it contains the diagonal pairs `(r, r)`. -/
instance instNonemptyCoincidingPairs [Nonempty Ω] (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) :
    Nonempty V.coincidingPairs :=
  ⟨⟨(Classical.arbitrary Ω, Classical.arbitrary Ω), rfl⟩⟩

/-- **`W`'s acceptance condition** (GS §4.2.2): accept iff
`V₁(r₁, a, a₁) ∧ V₂(r₂, a, a₂)`, where `a = P(q)` for the common question `q = q(r₁) = q(r₂)`,
`a₁ = P₁(q₁(r₁))` and `a₂ = P₂(q₂(r₂))`. -/
def stageOneAccept (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (P : Q → A) (P₁ : Q₁ → A₁)
    (P₂ : Q₂ → A₂) (p : V.coincidingPairs) : Prop :=
  V.V₁ p.val.1 (P (V.q p.val.1)) (P₁ (V.q₁ p.val.1)) ∧
    V.V₂ p.val.2 (P (V.q p.val.2)) (P₂ (V.q₂ p.val.2))

/-- The probability that `W` accepts a fixed strategy triple (GS, proof of Claim 4.8, display (4)).
-/
def stageOneAcceptProb [DecidableEq Q] (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (P : Q → A)
    (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) : ℝ :=
  Probability.eventProb (V.stageOneAccept P P₁ P₂)

/-! ### Marginal uniformity of each `rᵢ` (GS, proof of Claim 4.8) -/

section Marginal

variable [DecidableEq Q]

/-- Sums over the Stage-I sample space, unfolded to a double sum over `Ω`. -/
theorem sum_coincidingPairs (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (F : Ω × Ω → ℝ) :
    (∑ p : V.coincidingPairs, F p.val)
      = ∑ r₁ : Ω, ∑ r₂ : Ω, (if V.q r₁ = V.q r₂ then F (r₁, r₂) else 0) := by
  rw [← Finset.sum_subtype (s := (Finset.univ : Finset (Ω × Ω)).filter
      fun p => V.q p.1 = V.q p.2) (p := fun p : Ω × Ω => V.q p.1 = V.q p.2)
    (fun p => by simp) F]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

/-- The inner sum of `sum_coincidingPairs`, evaluated: it is the fiber size times the constant. -/
theorem sum_ite_q_eq (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) (r₁ : Ω) (c : ℝ) :
    (∑ r₂ : Ω, if V.q r₁ = V.q r₂ then c else 0) = (V.fiberCard (V.q r₁) : ℝ) * c := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  unfold fiberCard
  congr 1
  ext r₂
  simp [eq_comm]

variable [Nonempty Ω] [Fintype Q] [Fintype Q₁] [Fintype Q₂]

/-- **The key step of Claim 4.8** (GS, proof of Claim 4.8): "the process of selecting `r₁` and `r₂`
is equivalent to selecting each of them uniformly (though not independently)". Concretely, the first
projection of a uniform coinciding pair is uniform on `Ω`.

This is where property (3) is used: without the equality of the fiber sizes of `q`, uniform
sampling from `coincidingPairs` would bias each fiber by its size. -/
theorem eventProb_fst_coincidingPairs {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {ε : ℝ}
    (hV : V.Properties ε) (E : Ω → Prop) :
    Probability.eventProb (fun p : V.coincidingPairs => E p.val.1) = Probability.eventProb E := by
  classical
  obtain ⟨r₀⟩ := ‹Nonempty Ω›
  set k : ℝ := (V.fiberCard (V.q r₀) : ℝ) with hkdef
  have hkpos : 0 < k := by
    rw [hkdef]
    exact_mod_cast V.fiberCard_pos r₀
  have hfib : ∀ r : Ω, (V.fiberCard (V.q r) : ℝ) = k := by
    intro r
    rw [hkdef]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (fiberCard_eq_of_uniform hV (V.q r) (V.q r₀))
  -- numerator
  have hnum : (∑ p : V.coincidingPairs, Probability.propIndicator (E p.val.1))
      = (∑ r : Ω, Probability.propIndicator (E r)) * k := by
    rw [V.sum_coincidingPairs (fun p => Probability.propIndicator (E p.1))]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [V.sum_ite_q_eq r₁ (Probability.propIndicator (E r₁)), hfib r₁]
    ring
  -- denominator
  have hden : (Fintype.card V.coincidingPairs : ℝ) = (Fintype.card Ω : ℝ) * k := by
    have h1 : (Fintype.card V.coincidingPairs : ℝ) = ∑ _p : V.coincidingPairs, (1 : ℝ) := by
      simp [Finset.sum_const, Finset.card_univ]
    rw [h1, V.sum_coincidingPairs (fun _ => (1 : ℝ))]
    have h2 : ∀ r₁ : Ω, (∑ r₂ : Ω, if V.q r₁ = V.q r₂ then (1 : ℝ) else 0) = k := by
      intro r₁
      rw [V.sum_ite_q_eq r₁ 1, hfib r₁, mul_one]
    rw [Finset.sum_congr rfl fun r₁ _ => h2 r₁]
    simp [Finset.sum_const, Finset.card_univ]
  show Probability.avg (fun p : V.coincidingPairs => Probability.propIndicator (E p.val.1)) = _
  show _ = Probability.avg (fun r : Ω => Probability.propIndicator (E r))
  unfold Probability.avg
  rw [hnum, hden]
  rw [mul_comm ((Fintype.card Ω : ℝ)) k, mul_comm (∑ r : Ω, Probability.propIndicator (E r)) k]
  rw [mul_div_mul_left _ _ (ne_of_gt hkpos)]

/-- The same for the second projection (GS, proof of Claim 4.8), via the swap involution on
coinciding pairs. -/
theorem eventProb_snd_coincidingPairs {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {ε : ℝ}
    (hV : V.Properties ε) (E : Ω → Prop) :
    Probability.eventProb (fun p : V.coincidingPairs => E p.val.2) = Probability.eventProb E := by
  classical
  have hswap : Probability.eventProb (fun p : V.coincidingPairs => E p.val.2)
      = Probability.eventProb (fun p : V.coincidingPairs => E p.val.1) := by
    refine Probability.eventProb_equiv
      (Equiv.subtypeEquiv (Equiv.prodComm Ω Ω) (fun p => by simp [eq_comm]))
      _ _ ?_
    intro p
    rfl
  rw [hswap, eventProb_fst_coincidingPairs hV]

end Marginal

/-! ## Claim 4.8 -/

section ClaimFourEight

variable [DecidableEq Q] [Nonempty Ω] [Fintype Q] [Fintype Q₁] [Fintype Q₂]

/-- **Claim 4.8, completeness** (GS Claim 4.8, "the completeness is obvious"): a strategy
triple that makes the original verifier accept on *every* coin makes `W` accept with probability
one. -/
theorem stageOne_completeness {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {ε : ℝ}
    (hV : V.Properties ε) (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂)
    (hacc : ∀ r : Ω, V.accept r (P (V.q r)) (P₁ (V.q₁ r)) (P₂ (V.q₂ r))) :
    V.stageOneAcceptProb P P₁ P₂ = 1 := by
  refine (eventProb_eq_one_iff _).mpr ?_
  intro p
  exact ⟨((hV.decomposes _ _ _ _).mp (hacc p.val.1)).1,
    ((hV.decomposes _ _ _ _).mp (hacc p.val.2)).2⟩

omit [DecidableEq Q] [Nonempty Ω] [Fintype Q] [Fintype Q₁] [Fintype Q₂] in
/-- The union-bound step of the proof of Claim 4.8: a Stage-I acceptance implies
either the `Q'`-side event at `r₁` or the complementary event at `r₂`. The case split is on
whether the common question `q(r₁) = q(r₂)` lies in `Q'`. -/
theorem stageOneAccept_imp {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} (P : Q → A) (P₁ : Q₁ → A₁)
    (P₂ : Q₂ → A₂) (Q' : Set Q) (p : V.coincidingPairs) (hp : V.stageOneAccept P P₁ P₂ p) :
    (V.q p.val.1 ∈ Q' ∧ V.V₁ p.val.1 (P (V.q p.val.1)) (P₁ (V.q₁ p.val.1))) ∨
      (V.q p.val.2 ∉ Q' ∧ V.V₂ p.val.2 (P (V.q p.val.2)) (P₂ (V.q₂ p.val.2))) := by
  by_cases hmem : V.q p.val.1 ∈ Q'
  · exact Or.inl ⟨hmem, hp.1⟩
  · refine Or.inr ⟨?_, hp.2⟩
    rw [← p.property]
    exact hmem

/-- **Claim 4.8, soundness** (GS Claim 4.8 and its proof): for a no-instance, the
Stage-I verifier `W` accepts every strategy triple with probability at most `ε`.

The proof is exactly the paper's: bound (4) by
`Pr_{r₁}[q(r₁) ∈ Q' ∧ EV₁(r₁)] + Pr_{r₂}[q(r₂) ∉ Q' ∧ EV₂(r₂)]` using `stageOneAccept_imp`, then
replace each term by its marginal on `Ω` (`eventProb_fst_coincidingPairs` /
`eventProb_snd_coincidingPairs`) and apply property (4). -/
theorem stageOne_soundness {V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω} {ε : ℝ}
    (hV : V.Properties ε) (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) :
    V.stageOneAcceptProb P P₁ P₂ ≤ ε := by
  classical
  obtain ⟨Q', hQ'₁, hQ'₂⟩ := hV.split P
  have hunion := Probability.eventProb_union3_le
    (Bad := V.stageOneAccept P P₁ P₂)
    (A := fun p : V.coincidingPairs =>
      V.q p.val.1 ∈ Q' ∧ V.V₁ p.val.1 (P (V.q p.val.1)) (P₁ (V.q₁ p.val.1)))
    (B := fun p : V.coincidingPairs =>
      V.q p.val.2 ∉ Q' ∧ V.V₂ p.val.2 (P (V.q p.val.2)) (P₂ (V.q₂ p.val.2)))
    (C := fun _ : V.coincidingPairs => False)
    (fun p hp => Or.imp id Or.inl (stageOneAccept_imp P P₁ P₂ Q' p hp))
  rw [eventProb_fst_coincidingPairs hV
    (fun r : Ω => V.q r ∈ Q' ∧ V.V₁ r (P (V.q r)) (P₁ (V.q₁ r))),
    eventProb_snd_coincidingPairs hV
      (fun r : Ω => V.q r ∉ Q' ∧ V.V₂ r (P (V.q r)) (P₂ (V.q₂ r))),
    Probability.eventProb_false] at hunion
  have h1 := hQ'₁ P₁ P₂
  have h2 := hQ'₂ P₁ P₂
  unfold stageOneAcceptProb
  linarith

end ClaimFourEight

end AbstractedVerifier

end

end
end PCP.GoldreichSudan
