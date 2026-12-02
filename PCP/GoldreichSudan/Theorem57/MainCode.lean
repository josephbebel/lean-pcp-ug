import PCP.GoldreichSudan.InnerVerifier.Composition
import PCP.GoldreichSudan.InnerVerifier.BalancedProp53
import PCP.GoldreichSudan.InnerVerifier.Hadamard
import PCP.GoldreichSudan.Lemma56.Regular.Parameters
import PCP.GoldreichSudan.Codes.RegularizedTruncatedFS
import PCP.GoldreichSudan.Codes.BinaryCode
import PCP.GoldreichSudan.Codes.BinaryBlockTransport
import PCP.GoldreichSudan.BSVW.Prop53Composition
import PCP.GoldreichSudan.BSVW.LTCFamily
import PCP.BSVW03.LocallyTestableCodes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Goldreich–Sudan §5.4 — combining all the constructions (Theorem 5.7)

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

This file formalizes §5.4 of GS: **Theorem 5.7**, which is Theorem 2.1 restated, together with
the three composition stages of its proof.

The three stages are:

1. **`V₁`**: compose Lemma 5.6's `(p,ℓ) → (p+3, poly log(pℓ))` verifier (`lemma56`) with
   Lemma 5.5's Hadamard verifier (`lemma55`) at `(p+3, poly log(pℓ)) → (3p+10, 1)`, via
   Lemma 5.4. Lemma 5.4 does not hold for arbitrary verifiers as printed (its proof drops the
   query marginals, `PCP/GoldreichSudan/ERRATA.md` E46), so `stageOne` uses the categorywise
   composition theorem for the regular ALMSS (Arora–Lund–Motwani–Sudan–Szegedy) verifiers
   instead.
2. **`V₂`**: compose Lemma 5.6 with `V₁` at `p' = p+3`, `ℓ' = poly(log ℓ)`. Formalized as
   `stageTwo`, with output arity `3p+19`. Footnote 15, which justifies
   `r₁ = poly(log log ℓ) = o(log ℓ)` and `n₁ = ℓ^{o(1)}` at that substitution, is
   `log_polylog_le` / `polylog_polylog_le` below.
3. **The final step**: apply Proposition 5.3 (`LinearInnerVerifier.Prop53`) to the truncated
   FS-code of §3.2 (`TruncatedFS.truncCode`, `truncTester`) and `V₂`. The finite composition and
   transport results are here; the family selection and rate bound are assembled in `theorem57`
   (`PCP.GoldreichSudan.Theorem57.Family`).

## Contents

* `LinearInnerVerifierData.minEpsilon_nonneg`, `LinearInnerVerifier.weakenGamma` — a linear inner
  verifier's soundness constant may be decreased.
* `LinearInnerVerifier.ell'_pos` — a verifier with a nonempty message space has `ℓ' > 0`.
* `polylog_add_two_le`, `log_polylog_le`, `polylog_polylog_le` — footnote 15's arithmetic:
  substituting `ℓ' = poly(log ℓ)` into `poly(log ℓ')` gives `poly(log log ℓ)`.
* `stageOne`, `stageTwo` — the two composition stages. Their verifiers come from the regular
  ALMSS categorywise composition theorem, and the corrected `lemma55` supplies the `3p+1` inner
  query arity.
* `printedExponent57_superpolynomial`, `intendedExponent57_le` — the analysis of Theorem 5.7's
  printed exponent; see below.
* `bsvw_lemma5_1_bridge` — the conclusion of Lemma 5.1 of Ben-Sasson, Sudan, Vadhan and
  Wigderson, derived from the codes of this paper. Its Theorem 5.2 counterpart,
  `bsvw_theorem5_2_bridge`, is in `PCP.GoldreichSudan.BSVW.Theorem52Rate`, after the
  block-length rate calculation its statement needs. `PCP.BSVW03.LTCConstruction` proves
  `PCP.BSVW03.lemma5_1` and `PCP.BSVW03.theorem5_2` from the two.

## Theorem 5.7's printed exponent is wrong — same defect as `PCP/GoldreichSudan/ERRATA.md` E34

The paper states Theorem 5.7 as

> a linear locally-testable binary code mapping `k` bits to `n = k^{O(√log k · log log k)}` bits

but

* Theorem 2.1, which Theorem 5.7 explicitly says it is restating, gives
  `n = exp((log k)^c)·k = k^{1+o(1)}` for every `c > 0.5`;
* §5.4's own derivation ends at `M = K·exp(O(log^c K))`, i.e. `k^{1+o(1)}`;
* `k^{√log k · log log k}` is **superpolynomial** — proved here as
  `printedExponent57_superpolynomial` — so it cannot be a restatement of `k^{1+o(1)}`.

This is the shape of GS Theorem 4.15's defect, recorded as **`PCP/GoldreichSudan/ERRATA.md` E34**
and proved there by `PCP.GoldreichSudan.printedBound_superpolynomial`: a quantity that belongs
inside `exp(·)` beside a *standalone* factor `k` was instead placed in the exponent of `k`
(`PCP/GoldreichSudan/ERRATA.md` E35).
The intended reading is

> `n = k · exp(O(√log k · log log k))`,

which does imply Theorem 2.1 for every `c > 1/2` — proved here as `intendedExponent57_le`. Two
further corroborations of that reading: it is *sharper* than `k·exp((log k)^c)`, which is why GS
would bother printing it; and it is the bound `k · 2^{Õ(√log k)}` that Ben-Sasson,
Sudan, Vadhan and Wigderson attribute to this paper in their Theorem 5.2
(`PCP.BSVW03.theorem5_2`).

## Relation to `PCP.BSVW03.LTCFamily`

`PCP.BSVW03.LTCFamily` is parameterized over a finite nontrivial commutative ring `R`, carries a
*per-coin* acceptance family `accept : ∀ k, Fin (numCoins k) → Set (Word (Fin q) _)` (more general
than a single `PCP.RobustLTC.tannerProduct` local test), has no robustness field, and derives the
per-test characterization `range encode = {w | ∀ R, accept}` as a theorem
(`LTCFamily.range_encode_eq_alwaysAccepted`).

The bridges `bsvw_lemma5_1_bridge` and `bsvw_theorem5_2_bridge` state exactly `lemma5_1`'s and
`theorem5_2`'s conclusions, and `PCP.BSVW03.LTCConstruction` derives both BSVW03 theorems from
them. The bridges live on *this* side of the import edge because `PCP.BSVW03.LocallyTestableCodes`
defines the `LTCFamily` structure this component imports; `PCP.BSVW03.LTCConstruction` imports
both components, so there is no import cycle.

## Main definitions

* `polylog` — `poly(log x)` with an explicit exponent, `(⌊log₂ x⌋ + 1)^c`.
* `LinearInnerVerifier.weakenGamma` — decreasing a verifier's soundness constant.

## Main results

* `stageOne` — the corrected verifier `V₁`, with output arity `3p+10`.
* `stageTwo` — the corrected verifier `V₂`, with output arity `3p+19`.
* `log_polylog_le`, `polylog_polylog_le` — footnote 15.
* `theorem57` (in `PCP.GoldreichSudan.Theorem57.Family`) — **Theorem 5.7** with the additive
  `Omega(epsilon)-o(1)` tester guarantee and the repaired `k · exp(·)` rate.
* `printedExponent57_superpolynomial`, `intendedExponent57_le` — the printed exponent of
  Theorem 5.7.
* `bsvw_lemma5_1_bridge`, `bsvw_theorem5_2_bridge` — the bridges to `PCP.BSVW03`.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

/-! ## `poly(log ·)` with explicit exponents -/

/-- **`poly(log x)` with an explicit exponent** (GS, proof of Theorem 5.7, and footnote 15):
`(⌊log₂ x⌋ + 1)^c`. The `+1` keeps the base at least `1`, so `polylog c x ≥ 1` for every `x`,
including `x = 0, 1`. -/
def polylog (c x : ℕ) : ℕ := (Nat.log 2 x + 1) ^ c

theorem polylog_pos (c x : ℕ) : 0 < polylog c x :=
  Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem polylog_mono_left {c c' : ℕ} (h : c ≤ c') (x : ℕ) : polylog c x ≤ polylog c' x :=
  Nat.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le _)) h

theorem polylog_mono_right (c : ℕ) {x y : ℕ} (h : x ≤ y) : polylog c x ≤ polylog c y :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right h)) c

/-- Bumping the exponent by one leaves room for an additive `2`. -/
theorem polylog_add_two_le (c x : ℕ) (hx : 4 ≤ x) : polylog c x + 2 ≤ polylog (c + 1) x := by
  have hlog : 2 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h1 : 1 ≤ (Nat.log 2 x + 1) ^ c := Nat.one_le_pow _ _ (by omega)
  have hsucc : (Nat.log 2 x + 1) ^ (c + 1) = (Nat.log 2 x + 1) * (Nat.log 2 x + 1) ^ c := by
    rw [pow_succ]; ring
  simp only [polylog, hsucc]
  nlinarith

/-! ### Footnote 15

> Thus, `r₁ = poly(log poly(log ℓ)) = poly(log log ℓ) = o(log ℓ)` and
> `n₁ = exp(poly(log poly(log ℓ))) = exp(poly(log log ℓ)) = ℓ^{o(1)}`.

The content is that `log` of a `poly(log ·)` is `O(log log ·)`, so a second `poly(log ·)` applied
on top lands in `poly(log log ·)`. -/

/-- `log₂` of a `poly(log x)` is `O(log log x)` — the inner step of footnote 15. -/
theorem log_polylog_le (c x : ℕ) :
    Nat.log 2 (polylog c x) ≤ c * (Nat.log 2 (Nat.log 2 x + 1) + 1) := by
  have hb : Nat.log 2 x + 1 < 2 ^ (Nat.log 2 (Nat.log 2 x + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hle : polylog c x ≤ 2 ^ (c * (Nat.log 2 (Nat.log 2 x + 1) + 1)) := by
    have h := Nat.pow_le_pow_left (le_of_lt hb) c
    rw [← pow_mul, Nat.mul_comm] at h
    exact h
  calc Nat.log 2 (polylog c x)
      ≤ Nat.log 2 (2 ^ (c * (Nat.log 2 (Nat.log 2 x + 1) + 1))) := Nat.log_mono_right hle
    _ = c * (Nat.log 2 (Nat.log 2 x + 1) + 1) := Nat.log_pow (by norm_num) _

/-- **Footnote 15** (GS footnote 15): a `poly(log ·)` of a constant multiple of a `poly(log ℓ)`
is a `poly(log log ℓ)`, with the exponents explicit.

This is what makes Stage 2's substitution `ℓ' = poly(log ℓ)` into Stage 1's `r₁ = poly(log ℓ')`
give `r₁ = poly(log log ℓ) = o(log ℓ)`, and likewise `n₁ = exp(poly(log log ℓ)) = ℓ^{o(1)}`. -/
theorem polylog_polylog_le (c c' a x : ℕ) :
    polylog c' (a * polylog c x)
      ≤ (Nat.log 2 a + c * (Nat.log 2 (Nat.log 2 x + 1) + 1) + 2) ^ c' := by
  refine Nat.pow_le_pow_left ?_ c'
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have hmul : Nat.log 2 (a * polylog c x) ≤ Nat.log 2 a + Nat.log 2 (polylog c x) + 1 := by
    have hlt : a * polylog c x
        < 2 ^ (Nat.log 2 a + Nat.log 2 (polylog c x) + 1 + 1) := by
      have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : polylog c x < 2 ^ (Nat.log 2 (polylog c x) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      calc a * polylog c x
          < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 (polylog c x) + 1) :=
            Nat.mul_lt_mul_of_lt_of_lt h1 h2
        _ = 2 ^ (Nat.log 2 a + Nat.log 2 (polylog c x) + 1 + 1) := by
            rw [← pow_add]; ring_nf
    exact Nat.lt_succ_iff.mp
      (Nat.log_lt_of_lt_pow (Nat.mul_pos ha (polylog_pos c x)).ne' hlt)
  have := log_polylog_le c x
  omega

/-! ## Two facts about linear inner verifiers that §5.4 needs

Neither is stated in the paper; both are used silently by Stages 1 and 2 when Lemma 5.4 is
applied to the verifiers Lemmas 5.5 and 5.6 supply. -/

namespace LinearInnerVerifierData

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p ℓ p' ℓ' : ℕ}

/-- `min_{(x₁,…,x_p) ∈ L} ε(…) ≥ 0`, since each `ε(…)` is a maximum of relative distances. -/
theorem minEpsilon_nonneg (V : LinearInnerVerifierData F p ℓ p' ℓ')
    (L : LinearConditions F (p * ℓ)) (X : OracleIdx p V.n V.N → Sym F ℓ') :
    0 ≤ V.minEpsilon L X :=
  (Finset.le_inf'_iff _ _).2 fun x _ => epsilon_nonneg L X x

end LinearInnerVerifierData

namespace LinearInnerVerifier

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p ℓ p' ℓ' : ℕ} {δ γ γ' : ℝ}

/-- **A linear inner verifier's soundness constant may be decreased.**

Definition 5.1's augmented soundness (GS Definition 5.1) reads
`γ · min{δ/2, ε} ≤ rejProb`, and `min{δ/2, ε} ≥ 0`, so any `0 < γ' ≤ γ` works too.

The repaired Lemma 5.4 composition theorem requires `γ₁ ≤ 1` of its *outer* verifier, whereas
Lemmas 5.5 and 5.6 (`lemma55`, `lemma56`) supply only `γ > 0`. Rather than adding `γ ≤ 1` as a
hypothesis, which would assume part of what §5.3 constructs, the constant is shrunk here. -/
def weakenGamma (V : LinearInnerVerifier F p ℓ p' ℓ' δ γ) (hγ' : 0 < γ') (hle : γ' ≤ γ) :
    LinearInnerVerifier F p ℓ p' ℓ' δ γ' where
  toLinearInnerVerifierData := V.toLinearInnerVerifierData
  δ_pos := V.δ_pos
  γ_pos := hγ'
  n_pos := V.n_pos
  E_dist := V.E_dist
  completeness := V.completeness
  augmented_soundness := by
    intro L X
    refine le_trans (mul_le_mul_of_nonneg_right hle ?_) (V.augmented_soundness L X)
    exact le_min (by linarith [V.δ_pos]) (V.toLinearInnerVerifierData.minEpsilon_nonneg L X)

@[simp] theorem weakenGamma_n (V : LinearInnerVerifier F p ℓ p' ℓ' δ γ) (hγ' : 0 < γ')
    (hle : γ' ≤ γ) : (weakenGamma V hγ' hle).n = V.n := rfl

@[simp] theorem weakenGamma_N (V : LinearInnerVerifier F p ℓ p' ℓ' δ γ) (hγ' : 0 < γ')
    (hle : γ' ≤ γ) : (weakenGamma V hγ' hle).N = V.N := rfl

/-- **The answer length of a linear inner verifier is positive** whenever the message space is.

The repaired Lemma 5.4 composition theorem needs `0 < ℓ'` for its middle parameter,
GS's unstated substitute for `δ₂ ≤ 1` (`IVComp.delta_le_one`). At `ℓ' = 0` the answer alphabet
`F^{ℓ'}` is a single point, so `E` is constant, so `E_dist` forces `δ · n ≤ 0`, which is
impossible with `δ > 0` and `n > 0`. Hence `0 < ℓ'` follows from the other axioms. -/
theorem ell'_pos (V : LinearInnerVerifier F p ℓ p' ℓ' δ γ) (hℓ : 0 < ℓ) : 0 < ℓ' := by
  classical
  rcases Nat.eq_zero_or_pos ℓ' with h | h
  · subst h
    have hne : (0 : Fin ℓ → F) ≠ (fun _ => (1 : F)) := by
      intro hcon
      have := congrFun hcon ⟨0, hℓ⟩
      exact one_ne_zero (α := F) this.symm
    have hd := V.E_dist 0 (fun _ => (1 : F)) hne
    have heq : V.E 0 = V.E (fun _ => (1 : F)) := by
      funext j
      funext i
      exact i.elim0
    have hzero : PCP.RobustLTC.hammingDistance (V.E 0) (V.E fun _ => (1 : F)) = 0 := by
      rw [heq]
      simp [PCP.RobustLTC.hammingDistance]
    rw [hzero] at hd
    norm_num at hd
    have hn : (0 : ℝ) < (V.n : ℝ) := by exact_mod_cast V.n_pos
    nlinarith [V.δ_pos]
  · exact h

end LinearInnerVerifier

/-! ## Normalizing Lemma 5.6's answer length

`lemma56`'s concrete construction has answer length at least `2` as well as the required upper
bound, so Stage 2 can feed its output back into Lemma 5.6 without padding an arbitrary verifier.
An unconditional padding statement for arbitrary verifiers would be false, so none is used. -/

/-- **Lemma 5.6, normalized** (GS Lemma 5.6): the same verifier, with the soundness constant
brought below `1` (so that the repaired composition theorem's hypothesis `γ₁ ≤ 1` is met) and the
answer length brought to at least `2` (so that Lemma 5.6 may be applied again to it, as Stage 2
does).

Both normalizations are performed, not assumed: `weakenGamma` for the first, and
the construction-level lower bound from `lemma56` for the second. -/
theorem lemma56_normalized :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ p : ℕ, 2 ≤ p →
      ∃ c₁ c₂ c₃ : ℕ, ∀ ℓ : ℕ, 2 ≤ ℓ →
        ∃ (ℓ' : ℕ) (V : LinearInnerVerifier (ZMod 2) p ℓ (p + 3) ℓ' (1 / 2) γ),
          2 ≤ ℓ' ∧ ℓ' ≤ polylog c₁ (p * ℓ) ∧
          V.n ≤ (p * ℓ) ^ c₂ ∧ V.N ≤ (p * ℓ) ^ c₂ ∧
          Fintype.card V.Rand ≤ 2 ^ (c₃ * p * (Nat.log 2 ℓ + 1)) := by
  obtain ⟨γ, hγ, _hγone, h⟩ := lemma56
  have hpos : (0 : ℝ) < min (γ / 2) 1 := lt_min (by linarith) one_pos
  refine ⟨min (γ / 2) 1, hpos, min_le_right _ _, ?_⟩
  intro p hp
  obtain ⟨c₁, c₂, c₃, hpData⟩ := h p hp
  refine ⟨c₁, c₂, c₃, ?_⟩
  intro ℓ hℓ
  obtain ⟨ℓ₀, V₀, hℓ₀two, hℓ₀, hn, hN, hR, _hcompose⟩ := hpData ℓ hℓ
  have hweak : min (γ / 2) 1 ≤ γ := by
    calc
      min (γ / 2) 1 ≤ γ / 2 := min_le_left _ _
      _ ≤ γ := by linarith
  refine ⟨ℓ₀, V₀.weakenGamma hpos hweak, hℓ₀two, hℓ₀, ?_, ?_, ?_⟩
  · show V₀.n ≤ _
    exact hn
  · show V₀.N ≤ _
    exact hN
  · exact hR

/-! ## Stage 1 (GS, proof of Theorem 5.7): the verifier `V₁`

> Composing (as per Lemma 5.4) the `(F₂, (p,ℓ) → (p+3, poly(log pℓ)), 1/2, γ)`-linear inner
> verifier of Lemma 5.6 with the corrected
> `(F₂, (p+3, poly(log pℓ)) → (3p+10,1), 1/2, γ)`-linear inner
> verifier of Lemma 5.5, we obtain that there exist constants `δ₁, γ₁ > 0` such that for every
> constant `p'` and every `ℓ'`, there exists an
> `(F₂, (p',ℓ') → (3p'+10,1), δ₁, γ₁)`-linear inner
> verifier `V₁`. Furthermore, `V₁` uses `r₁ = O(log p'ℓ') + 2(p'+3)·poly(log p'ℓ') = poly(log ℓ')`
> coins, encoding of length `n₁ = poly(ℓ')·exp(poly(log p'ℓ'))`, and proofs of length
> `m₁ = poly(n₁)`. -/

/-- **Corrected Stage 1** (GS, proof of Theorem 5.7): `V₁`, an
`(F₂, (p,ℓ) → (3p+10, 1), δ₁, γ₁)`-linear inner verifier, with Stage 1's three parameter bounds
made explicit.

Reading the bounds against the paper, with `Λ := polylog c₁ (p·ℓ)` (Lemma 5.6's answer length):

* `n₁ ≤ (pℓ)^{c₂} · 2^Λ` is `poly(ℓ')·exp(poly(log p'ℓ'))`, since Lemma 5.5's Hadamard encoding
  has length `2^{ℓ''}`;
* `m₁ ≤ (pℓ)^{c₂}·2^Λ + 2^{c₃p(log ℓ + 1)}·2^{(p+3)Λ}` is `N₁n₂ + 2^{r₁}N₂` read off `data_N`;
* `2^{r₁} ≤ 2^{c₃p(log ℓ + 1)} · 2^{2(p+3)Λ}` is `r₁ = O(log pℓ) + 2(p+3)·poly(log pℓ)`, the
  second summand being Lemma 5.5's randomness `2p''ℓ''` at `p'' = p+3`, `ℓ'' ≤ Λ`.

The verifier comes from the regular-ALMSS categorywise composition theorem. -/
theorem stageOne :
    ∃ δ γ : ℝ, 0 < δ ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ p : ℕ, 2 ≤ p →
      ∃ c₁ c₂ c₃ : ℕ, ∀ ℓ : ℕ, 2 ≤ ℓ →
        ∃ V : LinearInnerVerifier (ZMod 2) p ℓ (3 * p + 10) 1 δ γ,
          V.n ≤ (p * ℓ) ^ c₂ * 2 ^ polylog c₁ (p * ℓ) ∧
          V.N ≤ (p * ℓ) ^ c₂ * 2 ^ polylog c₁ (p * ℓ)
              + 2 ^ (c₃ * p * (Nat.log 2 ℓ + 1)) * 2 ^ ((p + 3) * polylog c₁ (p * ℓ)) ∧
          Fintype.card V.Rand
            ≤ 2 ^ (c₃ * p * (Nat.log 2 ℓ + 1)) *
              2 ^ (2 * ((p + 3) * polylog c₁ (p * ℓ))) := by
  obtain ⟨γ₆, hγ₆, hγ₆one, h₆⟩ := lemma56
  obtain ⟨γ₅, hγ₅, h₅⟩ := lemma55
  have hprod : (0 : ℝ) < γ₆ * γ₅ * (1 / 2) / 6 := by positivity
  have hmin : (0 : ℝ) < min (γ₆ * γ₅ * (1 / 2) / 6) 1 := lt_min hprod one_pos
  refine ⟨(1 / 2 : ℝ) * (1 / 2), min (γ₆ * γ₅ * (1 / 2) / 6) 1, by norm_num, hmin,
    min_le_right _ _, ?_⟩
  intro p hp
  obtain ⟨c₁, c₂, c₃, hpData⟩ := h₆ p hp
  refine ⟨c₁, c₂, c₃, ?_⟩
  intro ℓ hℓ
  obtain ⟨ℓ₁, V₆, hℓ₁two, hℓ₁, hn₆, hN₆, hR₆, hcompose⟩ := hpData ℓ hℓ
  obtain ⟨V₅, hn₅, hN₅, hR₅⟩ := h₅ (p + 3) ℓ₁
  obtain ⟨W, hnW, hNW, hRW⟩ := hcompose V₅ (by omega)
  refine ⟨W.weakenGamma hmin (min_le_left _ _), ?_, ?_, ?_⟩
  · show W.n ≤ _
    rw [hnW]
    exact Nat.mul_le_mul hn₆ (by rw [hn₅]; exact Nat.pow_le_pow_right (by norm_num) hℓ₁)
  · show W.N ≤ _
    rw [hNW]
    refine Nat.add_le_add (Nat.mul_le_mul hN₆ ?_) (Nat.mul_le_mul hR₆ ?_)
    · rw [hn₅]
      exact Nat.pow_le_pow_right (by norm_num) hℓ₁
    · rw [hN₅]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hℓ₁)
  · show Fintype.card W.Rand ≤ _
    rw [hRW]
    refine Nat.mul_le_mul hR₆ ?_
    rw [hR₅]
    exact Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hℓ₁))

/-! ## Stage 2 (GS, proof of Theorem 5.7): the verifier `V₂`

> Similarly, for any constant `p`, composing the verifier of Lemma 5.6 with `V₁` (while setting
> `p' = p+3` and `ℓ' = poly(log ℓ)`), we get a
> `(F₂, (p,ℓ) → (3p+19,1), δ₂, γ₂)`-linear inner
> verifier `V₂`. Furthermore, `V₂` uses `r₂ = O(log pℓ) + r₁ = O(log ℓ) + poly(log log ℓ)` coins,
> encoding of length `n₂ = poly(ℓ)·n₁ = poly(ℓ)`, and proofs of length `m₂ = poly(n₂)`. -/

/-- **Corrected Stage 2** (GS, proof of Theorem 5.7): `V₂`, an
`(F₂, (p,ℓ) → (3p+19, 1), δ₂, γ₂)`-linear inner verifier.

The bounds are stated in terms of stage 1's bounds *instantiated at* `p' = p+3`,
`ℓ' = ℓ₁ ≤ polylog c₁ (pℓ)`, which is exactly the paper's substitution. Footnote 15 is
what turns them into GS's closed forms: `polylog_polylog_le` above shows that
`polylog c₁' ((p+3)·polylog c₁ (pℓ))` is bounded by a `poly(log log ℓ)`, whence
`r₂ = O(log ℓ) + poly(log log ℓ)` and `n₂ = poly(ℓ)·ℓ^{o(1)} = poly(ℓ)`.

The theorem uses the same regular-ALMSS composition as `stageOne`, with the parameter
substitution `p' = p+3`. -/
theorem stageTwo :
    ∃ δ γ : ℝ, 0 < δ ∧ 0 < γ ∧ γ ≤ 1 ∧
      ∀ p : ℕ, 2 ≤ p → ∃ c₁ c₂ c₃ c₁' c₂' c₃' : ℕ, ∀ ℓ : ℕ, 2 ≤ ℓ →
          ∃ (ℓ₁ : ℕ) (V : LinearInnerVerifier (ZMod 2) p ℓ (3 * p + 19) 1 δ γ),
            2 ≤ ℓ₁ ∧ ℓ₁ ≤ polylog c₁ (p * ℓ) ∧
            V.n ≤ (p * ℓ) ^ c₂
                * (((p + 3) * ℓ₁) ^ c₂' * 2 ^ polylog c₁' ((p + 3) * ℓ₁)) ∧
            V.N ≤ (p * ℓ) ^ c₂
                  * (((p + 3) * ℓ₁) ^ c₂' * 2 ^ polylog c₁' ((p + 3) * ℓ₁))
                + 2 ^ (c₃ * p * (Nat.log 2 ℓ + 1))
                  * ((((p + 3) * ℓ₁) ^ c₂' * 2 ^ polylog c₁' ((p + 3) * ℓ₁))
                    + 2 ^ (c₃' * (p + 3) * (Nat.log 2 ℓ₁ + 1))
                      * 2 ^ ((p + 3 + 3) * polylog c₁' ((p + 3) * ℓ₁))) ∧
            Fintype.card V.Rand
              ≤ 2 ^ (c₃ * p * (Nat.log 2 ℓ + 1))
                    * (2 ^ (c₃' * (p + 3) * (Nat.log 2 ℓ₁ + 1))
                    * 2 ^ (2 * ((p + 3 + 3) * polylog c₁' ((p + 3) * ℓ₁)))) := by
  obtain ⟨δ₁, γ₁, hδ₁, hγ₁, hγ₁one, h₁⟩ := stageOne
  obtain ⟨γ₆, hγ₆, hγ₆one, h₆⟩ := lemma56
  have hprod : (0 : ℝ) < γ₆ * γ₁ * δ₁ / 6 := by positivity
  have hmin : (0 : ℝ) < min (γ₆ * γ₁ * δ₁ / 6) 1 := lt_min hprod one_pos
  refine ⟨(1 / 2 : ℝ) * δ₁, min (γ₆ * γ₁ * δ₁ / 6) 1, by positivity, hmin,
    min_le_right _ _, ?_⟩
  intro p hp
  obtain ⟨c₁, c₂, c₃, hpSix⟩ := h₆ p hp
  obtain ⟨c₁', c₂', c₃', hpOne⟩ := h₁ (p + 3) (by omega)
  refine ⟨c₁, c₂, c₃, c₁', c₂', c₃', ?_⟩
  intro ℓ hℓ
  obtain ⟨ℓ₁, V₆, hℓ₁two, hℓ₁, hn₆, hN₆, hR₆, hcompose⟩ := hpSix ℓ hℓ
  obtain ⟨V₁, hn₁, hN₁, hR₁⟩ := hpOne ℓ₁ hℓ₁two
  obtain ⟨W, hnW, hNW, hRW⟩ := hcompose V₁ (by omega)
  refine ⟨ℓ₁, W.weakenGamma hmin (min_le_left _ _), hℓ₁two, hℓ₁, ?_, ?_, ?_⟩
  · show W.n ≤ _
    rw [hnW]
    exact Nat.mul_le_mul hn₆ hn₁
  · show W.N ≤ _
    rw [hNW]
    exact Nat.add_le_add (Nat.mul_le_mul hN₆ hn₁) (Nat.mul_le_mul hR₆ hN₁)
  · show Fintype.card W.Rand ≤ _
    rw [hRW]
    exact Nat.mul_le_mul hR₆ hR₁

/-! ## The verdict on GS Theorem 5.7's printed exponent -/

/-- **`k^{√log k · log log k}` is superpolynomial.**

The paper prints Theorem 5.7's block length as `n = k^{O(√log k · log log k)}`. For every fixed
exponent `C`, the printed bound eventually exceeds `k^C`, so it is not `k^{1+o(1)}` and therefore
cannot be — as the paper says it is — a restatement of Theorem 2.1, nor can it be the
`K·exp(O(log^c K))` that §5.4's own derivation arrives at.

This is the defect of `PCP.GoldreichSudan.printedBound_superpolynomial`
(`PCP/GoldreichSudan/ERRATA.md` E34) a second time. -/
theorem printedExponent57_superpolynomial (C : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (k : ℝ) ^ C < (k : ℝ) ^ (Real.sqrt (Real.log k) * Real.log (Real.log k)) := by
  have hlog : Filter.Tendsto (fun k : ℕ => Real.log k) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv : Filter.Tendsto
      (fun k : ℕ => Real.sqrt (Real.log k) * Real.log (Real.log k)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp hlog)
      (Real.tendsto_log_atTop.comp hlog)
  have hexp := hdiv.eventually_gt_atTop C
  have hone : ∀ᶠ k : ℕ in Filter.atTop, (1 : ℝ) < (k : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop 1] with k hk
    exact_mod_cast hk
  filter_upwards [hexp, hone] with k hk hk1
  exact (Real.rpow_lt_rpow_left_iff hk1).2 hk

/-- **The repaired reading of Theorem 5.7's bound implies Theorem 2.1.**

Read as `n = k · exp(O(√log k · log log k))` — a standalone factor `k` beside an `exp(·)`, which
is the shape §5.4's derivation produces — Theorem 5.7's bound is at most
Theorem 2.1's `exp((log k)^c)·k` for every `c > 1/2`, because `√t · log t ≤ t^c` for large `t`.

Together with `printedExponent57_superpolynomial` this pins the defect down exactly: the printed
statement is not a weaker or a sharper form of Theorem 2.1, it is a different (and false) claim,
obtained by moving `√log k · log log k` from inside `exp(·)` into the exponent of `k`. -/
theorem intendedExponent57_le (c : ℝ) (hc : 1 / 2 < c) :
    ∀ᶠ k : ℕ in Filter.atTop,
      Real.sqrt (Real.log k) * Real.log (Real.log k) ≤ (Real.log k) ^ c := by
  have hlog : Filter.Tendsto (fun k : ℕ => Real.log k) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbase : ∀ᶠ t : ℝ in Filter.atTop,
      Real.sqrt t * Real.log t ≤ t ^ c := by
    have hlittle := isLittleO_log_rpow_atTop (r := c - 1 / 2) (by linarith)
    filter_upwards [hlittle.eventuallyLE, Filter.eventually_gt_atTop (1 : ℝ)] with t ht ht1
    have ht0 : (0 : ℝ) < t := by linarith
    have hlt : Real.log t ≤ t ^ (c - 1 / 2) := by
      have h1 : ‖Real.log t‖ = Real.log t := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1.le)]
      have h2 : ‖t ^ (c - 1 / 2)‖ = t ^ (c - 1 / 2) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
      rw [h1, h2] at ht
      exact ht
    have hsq : Real.sqrt t = t ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow t
    calc Real.sqrt t * Real.log t ≤ Real.sqrt t * t ^ (c - 1 / 2) :=
          mul_le_mul_of_nonneg_left hlt (Real.sqrt_nonneg t)
      _ = t ^ ((1 : ℝ) / 2) * t ^ (c - 1 / 2) := by rw [hsq]
      _ = t ^ c := by rw [← Real.rpow_add ht0]; ring_nf
  exact hlog.eventually hbase

/-! ### The characteristic-two outer field required by the final composition -/

/-- For all large `m` there is a characteristic-two field `GF(2^kPP)` whose size lies in the window
`8192·m^m ≤ |F| < 16384·m^m` and `|F| < exp(m^m)` required by the truncated FS code at parameter
one. This is the field choice used in the proof of Theorem 5.7 in GS before viewing each
`GF(2^kPP)^(m^m+1)` outer symbol as a binary vector. -/
theorem eventually_galoisField_parameter_one_window :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ kPP : ℕ, kPP ≠ 0 ∧
        8192 * m ^ m ≤ Nat.card (GaloisField 2 kPP) ∧
        Nat.card (GaloisField 2 kPP) < 16384 * m ^ m ∧
        (Nat.card (GaloisField 2 kPP) : ℝ) < Real.exp ((m : ℝ) ^ m) := by
  have hratioTend :
      Filter.Tendsto
        (fun m : ℕ => Real.exp ((m : ℝ) ^ m) / (m : ℝ) ^ m)
        Filter.atTop Filter.atTop := by
    simpa [Function.comp_def] using
      (Real.tendsto_exp_div_pow_atTop 1).comp tendsto_nat_pow_self
  have hratio := hratioTend.eventually_ge_atTop (16384 : ℝ)
  filter_upwards [hratio, Filter.eventually_ge_atTop 2] with m hratio hm2
  let Q : ℕ := 8192 * m ^ m
  have hQ2 : 2 ≤ Q := by
    dsimp [Q]
    have hpow : 1 ≤ m ^ m := Nat.one_le_pow _ _ (by omega)
    omega
  let kPP := Nat.clog 2 Q
  have hkPPpos : 0 < kPP := by
    dsimp [kPP]
    exact Nat.clog_pos (by norm_num) (by omega)
  have hwindow := two_pow_clog_window Q hQ2
  have hlower : 8192 * m ^ m ≤ 2 ^ kPP := by
    simpa [Q, kPP] using hwindow.1
  have hupper : 2 ^ kPP < 16384 * m ^ m := by
    calc
      2 ^ kPP < 2 * Q := by simpa [kPP] using hwindow.2
      _ = 16384 * m ^ m := by simp [Q]; ring
  have hcard : Fintype.card (GaloisField 2 kPP) = 2 ^ kPP := by
    rw [Fintype.card_eq_nat_card]
    exact card_galoisField_two kPP (Nat.ne_of_gt hkPPpos)
  let x : ℝ := (m : ℝ) ^ m
  have hxpos : 0 < x := by
    dsimp [x]
    positivity
  have hExp : (16384 : ℝ) * x ≤ Real.exp x := by
    apply (le_div_iff₀ hxpos).mp
    simpa [x] using hratio
  have hupperReal : ((2 ^ kPP : ℕ) : ℝ) < 16384 * (m : ℝ) ^ m := by
    exact_mod_cast hupper
  have hsize : ((2 ^ kPP : ℕ) : ℝ) < Real.exp ((m : ℝ) ^ m) := by
    calc
      ((2 ^ kPP : ℕ) : ℝ) < 16384 * (m : ℝ) ^ m := hupperReal
      _ ≤ Real.exp ((m : ℝ) ^ m) := by simpa [x] using hExp
  exact ⟨kPP, Nat.ne_of_gt hkPPpos, by simpa [hcard] using hlower,
    by simpa [hcard] using hupper, by simpa [hcard] using hsize⟩

/-- The characteristic-two parameter-one field admits a line family at the paper's
`ceil ((320 / γ) |F|^m log |F|)` scale whose collision-aware regularized tester has the additive
truncated-FS rejection guarantee. The family also satisfies two further conditions: with
`μ = n/|F|^m` and `z(r) = |markedAt R r|/|F|`, the average over all points `r` of `z(r)`
restricted to the points with `z(r) ∉ [μ/2, 3μ/2]` is at most `(γ/10)·μ`, and the truncated
block code has relative distance at least `9/10`. -/
theorem eventually_galoisField_parameter_one_paperScale_good_truncTester
    (γ : ℝ) (hγ : 0 < γ) (hγ34 : γ < 3 / 4) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ kPP : ℕ, ∃ _hkPP : kPP ≠ 0,
        letI : Fintype (GaloisField 2 kPP) := Fintype.ofFinite _
        letI : DecidableEq (GaloisField 2 kPP) := Classical.decEq _
        8192 * m ^ m ≤ Fintype.card (GaloisField 2 kPP) ∧
          Fintype.card (GaloisField 2 kPP) < 16384 * m ^ m ∧
          (Fintype.card (GaloisField 2 kPP) : ℝ) < Real.exp ((m : ℝ) ^ m) ∧
          ∃ n : ℕ, 0 < n ∧
            truncLength (320 / γ) (Fintype.card (GaloisField 2 kPP)) m ≤ (n : ℝ) ∧
            (n : ℝ) ≤
              truncLength (320 / γ) (Fintype.card (GaloisField 2 kPP)) m + 1 ∧
            ∃ R : Fin n → Line (GaloisField 2 kPP) m,
              (paperRegularizedTruncTester (d := m ^ m) R).RejectsFar
                  (truncCodewords (d := m ^ m) R) (1 / 4096) γ ∧
                Probability.avg (fun r : Fin m → GaloisField 2 kPP =>
                  let z := ((markedAt R r).card : ℝ) /
                    Fintype.card (GaloisField 2 kPP)
                  if z < (1 / 2 : ℝ) * (n : ℝ) /
                        (Fintype.card (GaloisField 2 kPP) : ℝ) ^ m ∨
                      (3 / 2 : ℝ) * (n : ℝ) /
                        (Fintype.card (GaloisField 2 kPP) : ℝ) ^ m < z
                    then z else 0) ≤
                  (γ / 10) * ((n : ℝ) /
                    (Fintype.card (GaloisField 2 kPP) : ℝ) ^ m) ∧
                ∀ x y : Fin (Fintype.card (ExpLE m (m ^ m))) → GaloisField 2 kPP,
                  x ≠ y →
                    (9 / 10 : ℝ) ≤ PCP.RobustLTC.relativeDistance
                      ((truncBlockCode (m ^ m) R).encode x)
                      ((truncBlockCode (m ^ m) R).encode y) := by
  let Q₁ : ℕ := ⌈(135 / γ ^ 2 : ℝ)⌉₊
  let Q₂ : ℕ := ⌈Real.exp (γ / 320)⌉₊
  let Q : ℕ := max Q₁ Q₂
  have hQ₁ : (135 / γ ^ 2 : ℝ) ≤ (Q₁ : ℝ) := by
    dsimp [Q₁]
    exact Nat.le_ceil _
  have hQ₂ : Real.exp (γ / 320) ≤ (Q₂ : ℝ) := by
    dsimp [Q₂]
    exact Nat.le_ceil _
  filter_upwards [eventually_galoisField_parameter_one_window,
    eventually_firstStageBudget_parameter_one γ hγ,
    Filter.eventually_ge_atTop 2, Filter.eventually_ge_atTop Q] with
      m hwindow hfirst hm2 hmQ
  obtain ⟨kPP, hkPP, hqLowerNat, hqUpperNat, hqSizeNat⟩ := hwindow
  letI : Fintype (GaloisField 2 kPP) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 2 kPP) := Classical.decEq _
  let q : ℕ := Fintype.card (GaloisField 2 kPP)
  have hqLower : 8192 * m ^ m ≤ q := by
    simpa [q, Nat.card_eq_fintype_card] using hqLowerNat
  have hqUpper : q < 16384 * m ^ m := by
    simpa [q, Nat.card_eq_fintype_card] using hqUpperNat
  have hqSize : (q : ℝ) < Real.exp ((m : ℝ) ^ m) := by
    simpa [q, Nat.card_eq_fintype_card] using hqSizeNat
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Nat.one_le_of_lt hm2)
  have hmlepow : (m : ℝ) ≤ (m : ℝ) ^ m := by
    calc
      (m : ℝ) = (m : ℝ) ^ 1 := by simp
      _ ≤ (m : ℝ) ^ m := pow_le_pow_right₀ hm1R (by omega)
  have hqLowerR : (8192 : ℝ) * (m : ℝ) ^ m ≤ (q : ℝ) := by
    exact_mod_cast hqLower
  have hQq : (Q : ℝ) ≤ (q : ℝ) := by
    have hQm : (Q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmQ
    have hscale : (m : ℝ) ^ m ≤ (8192 : ℝ) * (m : ℝ) ^ m := by
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    exact hQm.trans (hmlepow.trans (hscale.trans hqLowerR))
  have hQqNat : Q ≤ q := by exact_mod_cast hQq
  have hQ₁q : (Q₁ : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast ((le_max_left Q₁ Q₂).trans hQqNat)
  have hQ₂q : (Q₂ : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast ((le_max_right Q₁ Q₂).trans hQqNat)
  have hqLarge : (135 / γ ^ 2 : ℝ) ≤ (q : ℝ) := hQ₁.trans hQ₁q
  have hqExp : Real.exp (γ / 320) ≤ (q : ℝ) := hQ₂.trans hQ₂q
  have hfield : (8192 : ℝ) * (m ^ m : ℕ) ≤
      Fintype.card (GaloisField 2 kPP) := by
    simpa [q] using (show (8192 : ℝ) * (m ^ m : ℕ) ≤ q by
      exact_mod_cast hqLower)
  have hfirst' :
      (Fintype.card (GaloisField 2 kPP) : ℝ) ^ Nat.choose (m + m ^ m) (m ^ m) *
          Real.exp (-((1 / 15 : ℝ) * γ *
            (Fintype.card (GaloisField 2 kPP) : ℝ) ^ m)) ≤ 1 / 2 := by
    simpa [q] using hfirst q hm2 hqLower (Nat.le_of_lt hqUpper)
  obtain ⟨n, hn, hnLower, hnUpper, R, hR, hregular⟩ :=
    paperScale_good_paperRegularizedTruncTester_of_card_bounds
      (F := GaloisField 2 kPP) γ hγ hγ34 m
      (by simpa [q] using hqLarge) (by simpa [q] using hqExp)
      hfield hfirst'
  have houterDistance :
      ∀ x y : Fin (Fintype.card (ExpLE m (m ^ m))) → GaloisField 2 kPP,
        x ≠ y →
          (9 / 10 : ℝ) ≤ PCP.RobustLTC.relativeDistance
            ((truncBlockCode (m ^ m) R).encode x)
            ((truncBlockCode (m ^ m) R).encode y) := by
    intro x y hxy
    have hdistance := truncBlockCode_relativeDistance_ge_of_exceptionalIncidence
      (F := GaloisField 2 kPP) (m := m) (rho := γ / 10) hn hregular hxy
    have hratio : ((m ^ m : ℕ) : ℝ) /
        Fintype.card (GaloisField 2 kPP) ≤ (1 / 8192 : ℝ) := by
      have hqpos : (0 : ℝ) < Fintype.card (GaloisField 2 kPP) := by positivity
      apply (div_le_iff₀ hqpos).2
      have hqLowerR : (8192 : ℝ) * ((m ^ m : ℕ) : ℝ) ≤
          Fintype.card (GaloisField 2 kPP) := by
        exact_mod_cast hqLower
      nlinarith
    nlinarith [hγ34]
  exact ⟨kPP, hkPP, hqLower, hqUpper, hqSize, n, hn, hnLower, hnUpper,
    R, hR, hregular, houterDistance⟩

/-- The final Proposition-5.3 step specialized to the collision-aware regularized truncated-FS
outer tester.  Its two query marginals are exact even in the presence of repeated line
incidences, so the quantitative coefficient and the additive outer slack pass unchanged into the
composed tester. -/
theorem paperRegularized_prop53_quantitative_soundness
    {F : Type} [Fintype F] [Field F] [DecidableEq F]
    {m n d K p a : ℕ} {δ γ : ℝ}
    (C : BlockCode F (d + 1) K n)
    (R : Fin n → Line F m)
    (V : LinearInnerVerifier F 2 (d + 1) p a δ γ)
    (cOut oOut : ℝ) (hcOut : 0 < cOut) (hn : 0 < n)
    (hOut : (paperRegularizedTruncTester d R).RejectsFar
      (Set.range C.encode) cOut oOut)
    (w : Fin (n * V.n +
      Fintype.card (PaperRegularizedTruncRand F n m) * V.N) → Sym F a) :
    let B : ℝ := 2 + 8 / δ + 12 / (cOut * δ)
    let c : ℝ := 1 / B
    c * γ * PCP.RobustLTC.distanceToCode
        (Set.range (Prop53.encode C (paperRegularizedTruncTester d R) V)) w -
      (3 * c * γ / cOut) * oOut ≤
        (Prop53.tester (paperRegularizedTruncTester d R) V).rejProb w := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  letI : Nonempty (Fin (regularizedPaddingWidth F n m)) :=
    Fin.pos_iff_nonempty.mp (regularizedPaddingWidth_pos hn)
  apply Prop53.quantitative_soundness_of_uniform_queries C
    (paperRegularizedTruncTester d R) V cOut oOut hcOut hn hOut
  intro t f
  fin_cases t
  · exact avg_paperRegularizedTruncTester_firstQuery_eq R hn f
  · exact avg_paperRegularizedTruncTester_secondQuery_eq R hn f

/-- The finite characteristic-two composition in the last paragraph of Theorem 5.7.  Basis
decoding transports the regularized truncated-FS block code and its tester to `F₂`; Proposition
5.3 then produces a linear block code with perfect completeness and the paper's explicit
additive soundness bound. -/
theorem paperRegularized_binary_prop53
    {F : Type} [Fintype F] [Field F] [DecidableEq F] [Algebra (ZMod 2) F]
    {m n d k K p a : ℕ} {δ γ cOut oOut : ℝ}
    (b : Module.Basis (Fin k) (ZMod 2) F)
    (R : Fin n → Line F m)
    (V : LinearInnerVerifier (ZMod 2) 2 ((d + 1) * k) p a δ γ)
    (hcOut : 0 < cOut) (hn : 0 < n)
    (hK : K = Fintype.card (ExpLE m d))
    (hOut : (paperRegularizedTruncTester d R).RejectsFar
      (truncCodewords d R) cOut oOut) :
    let C₀ : BlockCode F (d + 1) K n := hK ▸ truncBlockCode d R
    let C : BlockCode (ZMod 2) ((d + 1) * k) (K * k) n := binaryBlockCode b C₀
    let T := binaryLinearCodewordTester b (paperRegularizedTruncTester d R)
    let C' := Prop53.composedBlockCode C T V
    let B : ℝ := 2 + 8 / δ + 12 / (cOut * δ)
    let c : ℝ := 1 / B
    BlockCode.IsBlockLinearCode C' ∧
      (Prop53.tester T V).PerfectCompleteness C'.codewords ∧
      (Prop53.tester T V).RejectsFar C'.codewords
        (c * γ) ((3 * c * γ / cOut) * oOut) := by
  subst K
  let C₀ := truncBlockCode d R
  let C := binaryBlockCode b C₀
  let T := binaryLinearCodewordTester b (paperRegularizedTruncTester d R)
  let C' := Prop53.composedBlockCode C T V
  let B : ℝ := 2 + 8 / δ + 12 / (cOut * δ)
  let c : ℝ := 1 / B
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  letI : Nonempty (Fin (regularizedPaddingWidth F n m)) :=
    Fin.pos_iff_nonempty.mp (regularizedPaddingWidth_pos hn)
  have hOuterWords : C₀.codewords = truncCodewords d R := by
    exact truncBlockCode_codewords_eq d R
  have hComplete₀ :
      (paperRegularizedTruncTester d R).PerfectCompleteness C₀.codewords := by
    rw [hOuterWords]
    exact paperRegularizedTruncTester_perfectCompleteness d R
  have hOut₀ :
      (paperRegularizedTruncTester d R).RejectsFar C₀.codewords cOut oOut := by
    rw [hOuterWords]
    exact hOut
  have hComplete : T.PerfectCompleteness C.codewords := by
    exact binaryLinearCodewordTester_perfectCompleteness b C₀
      (paperRegularizedTruncTester d R) hComplete₀
  have hOutBinary : T.RejectsFar C.codewords cOut oOut := by
    exact binaryLinearCodewordTester_rejectsFar b C₀
      (paperRegularizedTruncTester d R) cOut oOut hOut₀
  have hMarginal : ∀ (t : Fin 2) (f : Fin n → ℝ),
      Probability.avg (fun omega => f (T.query omega t)) = Probability.avg f := by
    intro t f
    fin_cases t
    · simpa [T, binaryLinearCodewordTester] using
        avg_paperRegularizedTruncTester_firstQuery_eq (d := d) R hn f
    · simpa [T, binaryLinearCodewordTester] using
        avg_paperRegularizedTruncTester_secondQuery_eq (d := d) R hn f
  refine ⟨?_, ?_, ?_⟩
  · exact Prop53.composedBlockCode_isBlockLinearCode C T V
      (binaryBlockCode_isBlockLinearCode b C₀ (truncBlockCode_isBlockLinearCode d R)) hComplete
  · intro w hw coins
    obtain ⟨x, rfl⟩ := hw
    exact Prop53.tester_completeness C T V x
      (fun omega => hComplete (C.encode x) ⟨x, rfl⟩ omega) coins
  · intro w
    exact Prop53.quantitative_soundness_of_uniform_queries C T V cOut oOut hcOut hn
      hOutBinary hMarginal w

/-- The finite characteristic-two composition with footnote 13's balancing. In addition to
linearity, perfect completeness, and additive soundness, this keeps the constant outer-code
distance through the replicated data part of the codeword. -/
theorem paperRegularized_binary_balanced_prop53
    {F : Type} [Fintype F] [Field F] [DecidableEq F] [Algebra (ZMod 2) F]
    {m n d k K p a : ℕ} {δ γ cOut oOut rho : ℝ}
    (b : Module.Basis (Fin k) (ZMod 2) F)
    (R : Fin n → Line F m)
    (V : LinearInnerVerifier (ZMod 2) 2 ((d + 1) * k) p a δ γ)
    (t₁ t₂ : Fin p) (ht : t₁ ≠ t₂)
    (hcOut : 0 < cOut) (hn : 0 < n) (hrho : 0 ≤ rho)
    (hK : K = Fintype.card (ExpLE m d))
    (hOut : (paperRegularizedTruncTester d R).RejectsFar
      (truncCodewords d R) cOut oOut)
    (hOuterDistance : ∀ x y : Fin K → F, x ≠ y →
      rho ≤ PCP.RobustLTC.relativeDistance
        ((hK ▸ truncBlockCode d R).encode x) ((hK ▸ truncBlockCode d R).encode y)) :
    let C₀ : BlockCode F (d + 1) K n := hK ▸ truncBlockCode d R
    let C : BlockCode (ZMod 2) ((d + 1) * k) (K * k) n := binaryBlockCode b C₀
    let T := binaryLinearCodewordTester b (paperRegularizedTruncTester d R)
    let replicas := Prop53.balanceReplicas (n * V.n)
      (Fintype.card (PaperRegularizedTruncRand F n m) * V.N)
    let C' := Prop53.balancedComposedBlockCode C T V replicas
    let B : ℝ := 4 * γ + 8 + 16 / δ + 48 / (cOut * δ)
    let c : ℝ := 1 / B
    BlockCode.IsBlockLinearCode C' ∧
      (Prop53.balancedTester T V replicas t₁ t₂).PerfectCompleteness C'.codewords ∧
      (Prop53.balancedTester T V replicas t₁ t₂).RejectsFar C'.codewords
        (c * γ) ((3 * c * γ / cOut) * oOut) ∧
      ∀ x y : Fin (K * k) → ZMod 2, x ≠ y →
        rho * δ / 2 ≤ PCP.RobustLTC.relativeDistance (C'.encode x) (C'.encode y) := by
  subst K
  let C₀ := truncBlockCode d R
  let C := binaryBlockCode b C₀
  let T := binaryLinearCodewordTester b (paperRegularizedTruncTester d R)
  let replicas := Prop53.balanceReplicas (n * V.n)
    (Fintype.card (PaperRegularizedTruncRand F n m) * V.N)
  let C' := Prop53.balancedComposedBlockCode C T V replicas
  let B : ℝ := 4 * γ + 8 + 16 / δ + 48 / (cOut * δ)
  let c : ℝ := 1 / B
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  letI : Nonempty (Fin (regularizedPaddingWidth F n m)) :=
    Fin.pos_iff_nonempty.mp (regularizedPaddingWidth_pos hn)
  have hOuterWords : C₀.codewords = truncCodewords d R := truncBlockCode_codewords_eq d R
  have hComplete₀ :
      (paperRegularizedTruncTester d R).PerfectCompleteness C₀.codewords := by
    rw [hOuterWords]
    exact paperRegularizedTruncTester_perfectCompleteness d R
  have hOut₀ :
      (paperRegularizedTruncTester d R).RejectsFar C₀.codewords cOut oOut := by
    rw [hOuterWords]
    exact hOut
  have hComplete : T.PerfectCompleteness C.codewords := by
    exact binaryLinearCodewordTester_perfectCompleteness b C₀
      (paperRegularizedTruncTester d R) hComplete₀
  have hOutBinary : T.RejectsFar C.codewords cOut oOut := by
    exact binaryLinearCodewordTester_rejectsFar b C₀
      (paperRegularizedTruncTester d R) cOut oOut hOut₀
  have hMarginal : ∀ (t : Fin 2) (f : Fin n → ℝ),
      Probability.avg (fun omega => f (T.query omega t)) = Probability.avg f := by
    intro t f
    fin_cases t
    · simpa [T, binaryLinearCodewordTester] using
        avg_paperRegularizedTruncTester_firstQuery_eq (d := d) R hn f
    · simpa [T, binaryLinearCodewordTester] using
        avg_paperRegularizedTruncTester_secondQuery_eq (d := d) R hn f
  have hreplicas : 0 < replicas := by
    exact Prop53.balanceReplicas_pos _ _
  have hbalance : Fintype.card (PaperRegularizedTruncRand F n m) * V.N ≤
      replicas * (n * V.n) := by
    exact Prop53.proofLength_le_balanceReplicas_mul
      (Nat.mul_pos hn V.n_pos) (Fintype.card (PaperRegularizedTruncRand F n m) * V.N)
  have hOuterBinary : ∀ x y : Fin (Fintype.card (ExpLE m d) * k) → ZMod 2,
      x ≠ y → rho ≤ PCP.RobustLTC.relativeDistance (C.encode x) (C.encode y) := by
    intro x y hxy
    have hdecode : basisDecodeVector b x ≠ basisDecodeVector b y := by
      exact fun h => hxy ((basisDecodeVector_injective b) h)
    calc
      rho ≤ PCP.RobustLTC.relativeDistance
          (C₀.encode (basisDecodeVector b x)) (C₀.encode (basisDecodeVector b y)) := by
        simpa [C₀] using hOuterDistance (basisDecodeVector b x) (basisDecodeVector b y) hdecode
      _ = PCP.RobustLTC.relativeDistance (C.encode x) (C.encode y) := by
        have hx : basisDecodeBlockWord b (C.encode x) =
            C₀.encode (basisDecodeVector b x) := by
          funext i
          simp [C, binaryBlockCode, basisDecodeBlockWord]
        have hy : basisDecodeBlockWord b (C.encode y) =
            C₀.encode (basisDecodeVector b y) := by
          funext i
          simp [C, binaryBlockCode, basisDecodeBlockWord]
        rw [← relativeDistance_basisDecodeBlockWord b (C.encode x) (C.encode y), hx, hy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Prop53.balancedComposedBlockCode_isBlockLinearCode C T V replicas
      (binaryBlockCode_isBlockLinearCode b C₀ (truncBlockCode_isBlockLinearCode d R)) hComplete
  · intro w hw coins
    obtain ⟨x, rfl⟩ := hw
    exact Prop53.balancedTester_completeness C T V replicas t₁ t₂ x
      (fun omega => hComplete (C.encode x) ⟨x, rfl⟩ omega) coins
  · exact Prop53.balanced_quantitative_soundness_of_uniform_queries C T V replicas
      hreplicas hn t₁ t₂ ht cOut oOut hcOut hOutBinary hMarginal
  · intro x y hxy
    exact Prop53.balancedEncode_relativeDistance_ge C T V replicas hreplicas hn hbalance hrho
      (hOuterBinary x y hxy)

/-- The randomness space of the collision-aware regularized sampler stays near-linear.
At the paper-scale outer length `n ≤ C·|F|^m·log|F| + 1`, its padding width is only
`O(C·|F|·log|F|)`, so the number of coins is `n · poly(|F|)` rather than the coarse bound
`O(n²)`, which would destroy the rate.

This replaces the `2^R = N · polylog |F|` estimate in the last paragraph of the proof of
Theorem 5.7 in GS. -/
theorem card_paperRegularizedTruncRand_le
    {F : Type*} [Fintype F] [Field F] [DecidableEq F]
    {n m : ℕ} (C : ℝ) (hC : 0 < C) (hn : 0 < n) (hm : 1 ≤ m)
    (hnUpper :
      (n : ℝ) ≤ truncLength C (Fintype.card F) m + 1) :
    (Fintype.card (PaperRegularizedTruncRand F n m) : ℝ) ≤
      (n : ℝ) * Fintype.card F *
        ((3 / 2 : ℝ) * C * Fintype.card F * Real.log (Fintype.card F) + 5 / 2) := by
  let q : ℕ := Fintype.card F
  have hqNat : 0 < q := Fintype.card_pos
  have hq : (0 : ℝ) < q := by exact_mod_cast hqNat
  have hqOneNat : q ≤ q ^ m := by
    calc
      q = q ^ 1 := by simp
      _ ≤ q ^ m := Nat.pow_le_pow_right (Nat.zero_lt_one.trans_le hqNat) hm
  have hqOne : (q : ℝ) / (q : ℝ) ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hqOneNat
  have hnUpper' : (n : ℝ) ≤ C * (q : ℝ) ^ m * Real.log q + 1 := by
    simpa [q, truncLength] using hnUpper
  have hmean :
      incidenceMeanCard F n m ≤ C * (q : ℝ) * Real.log q + 1 := by
    unfold incidenceMeanCard
    change (n : ℝ) * q / (q : ℝ) ^ m ≤ _
    calc
      (n : ℝ) * q / (q : ℝ) ^ m
          ≤ (C * (q : ℝ) ^ m * Real.log q + 1) * q / (q : ℝ) ^ m := by
            gcongr
      _ = C * q * Real.log q + q / (q : ℝ) ^ m := by
            field_simp
      _ ≤ C * q * Real.log q + 1 := by linarith
  have hincNonneg : 0 ≤ incidenceMeanCard F n m := by
    unfold incidenceMeanCard
    positivity
  have hceil :
      (regularizedPaddingWidth F n m : ℝ) ≤
        (3 / 2 : ℝ) * C * q * Real.log q + 5 / 2 := by
    unfold regularizedPaddingWidth
    calc
      (⌈(3 / 2 : ℝ) * incidenceMeanCard F n m⌉₊ : ℝ)
          ≤ (3 / 2 : ℝ) * incidenceMeanCard F n m + 1 :=
            (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hincNonneg)).le
      _ ≤ (3 / 2 : ℝ) * (C * q * Real.log q + 1) + 1 := by
            gcongr
      _ = (3 / 2 : ℝ) * C * q * Real.log q + 5 / 2 := by ring
  simp only [PaperRegularizedTruncRand, Fintype.card_prod, Fintype.card_fin]
  push_cast
  change (n : ℝ) * q * (regularizedPaddingWidth F n m : ℝ) ≤ _
  exact mul_le_mul_of_nonneg_left hceil (by positivity)

/-- In the characteristic-two field window used by Theorem 5.7, the number of coins of the
regularized outer tester is the outer length times a fixed cubic polynomial in the Stage-2 symbol
width `ell = (m^m+1)k`. This is the form used by the balanced output-length estimate. -/
theorem card_paperRegularizedTruncRand_le_symbolWidthPolynomial
    {F : Type*} [Fintype F] [Field F] [DecidableEq F]
    {n m k : ℕ} (C : ℝ) (hC : 0 < C) (hn : 0 < n) (hm : 1 ≤ m)
    (hk : k ≠ 0)
    (hfield : Fintype.card F < 16384 * m ^ m)
    (hnUpper : (n : ℝ) ≤ truncLength C (Fintype.card F) m + 1) :
    (Fintype.card (PaperRegularizedTruncRand F n m) : ℝ) ≤
      (n : ℝ) * (16384 * ((m ^ m + 1) * k) : ℕ) *
        ((3 / 2 : ℝ) * C * (16384 * ((m ^ m + 1) * k) : ℕ) ^ 2 + 5 / 2) := by
  let q : ℕ := Fintype.card F
  let E : ℕ := 16384 * ((m ^ m + 1) * k)
  have hkOne : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  have hpowLe : m ^ m ≤ (m ^ m + 1) * k := by
    calc
      m ^ m ≤ m ^ m + 1 := Nat.le_succ _
      _ = (m ^ m + 1) * 1 := by simp
      _ ≤ (m ^ m + 1) * k := Nat.mul_le_mul_left _ hkOne
  have hqE : q ≤ E := by
    dsimp [q, E]
    exact (Nat.le_of_lt hfield).trans (Nat.mul_le_mul_left 16384 hpowLe)
  have hqPos : (0 : ℝ) < q := by
    exact_mod_cast (Fintype.card_pos : 0 < q)
  have hlogq : Real.log q ≤ q := by
    have h := Real.log_le_sub_one_of_pos hqPos
    linarith
  have hfactor :
      (3 / 2 : ℝ) * C * q * Real.log q + 5 / 2 ≤
        (3 / 2 : ℝ) * C * E ^ 2 + 5 / 2 := by
    have hqER : (q : ℝ) ≤ E := by exact_mod_cast hqE
    have hqnonneg : (0 : ℝ) ≤ q := hqPos.le
    have hprod : (q : ℝ) * Real.log q ≤ (E : ℝ) ^ 2 := by
      calc
        (q : ℝ) * Real.log q ≤ q * q :=
          mul_le_mul_of_nonneg_left hlogq hqnonneg
        _ ≤ (E : ℝ) * E :=
          mul_le_mul hqER hqER hqnonneg (by positivity)
        _ = (E : ℝ) ^ 2 := by ring
    have hscaled := mul_le_mul_of_nonneg_left hprod
      (show (0 : ℝ) ≤ (3 / 2) * C by positivity)
    nlinarith
  have hcard := card_paperRegularizedTruncRand_le C hC hn hm hnUpper
  calc
    (Fintype.card (PaperRegularizedTruncRand F n m) : ℝ)
        ≤ (n : ℝ) * q *
          ((3 / 2 : ℝ) * C * q * Real.log q + 5 / 2) := by
            simpa [q] using hcard
    _ ≤ (n : ℝ) * E *
          ((3 / 2 : ℝ) * C * E ^ 2 + 5 / 2) := by
            gcongr

/-- The finite family selected in the last paragraph of Theorem 5.7, with the paper's additive
`o(1)` term kept explicitly. It composes the characteristic-two regularized truncated-FS family,
Stage 2 (`stageTwo`), and footnote 13's balancing, and keeps all six Stage-2 resource bounds for
the final asymptotic calculation. -/
theorem eventually_parameter_one_binary_balanced_prop53 :
    ∃ δ γ : ℝ, 0 < δ ∧ 0 < γ ∧ γ ≤ 1 ∧
      ∃ c₁ c₂ c₃ c₁' c₂' c₃' : ℕ,
      ∀ o : ℝ, 0 < o → o < 3 / 4 → ∀ᶠ m : ℕ in Filter.atTop,
        ∃ kPP : ℕ, ∃ hkPP : kPP ≠ 0,
          letI : Fintype (GaloisField 2 kPP) := Fintype.ofFinite _
          letI : DecidableEq (GaloisField 2 kPP) := Classical.decEq _
          ∃ n : ℕ, ∃ _hn : 0 < n,
            ∃ R : Fin n → Line (GaloisField 2 kPP) m,
              ∃ ℓ₁ : ℕ,
                ∃ V : LinearInnerVerifier (ZMod 2) 2 ((m ^ m + 1) * kPP) 25 1 δ γ,
                  8192 * m ^ m ≤ Fintype.card (GaloisField 2 kPP) ∧
                  Fintype.card (GaloisField 2 kPP) < 16384 * m ^ m ∧
                  (Fintype.card (GaloisField 2 kPP) : ℝ) < Real.exp ((m : ℝ) ^ m) ∧
                  truncLength (320 / o) (Fintype.card (GaloisField 2 kPP)) m ≤ (n : ℝ) ∧
                  (n : ℝ) ≤
                    truncLength (320 / o) (Fintype.card (GaloisField 2 kPP)) m + 1 ∧
                  2 ≤ ℓ₁ ∧
                  ℓ₁ ≤ polylog c₁ (2 * ((m ^ m + 1) * kPP)) ∧
                  V.n ≤ (2 * ((m ^ m + 1) * kPP)) ^ c₂ *
                    (((2 + 3) * ℓ₁) ^ c₂' * 2 ^ polylog c₁' ((2 + 3) * ℓ₁)) ∧
                  V.N ≤ (2 * ((m ^ m + 1) * kPP)) ^ c₂ *
                      (((2 + 3) * ℓ₁) ^ c₂' * 2 ^ polylog c₁' ((2 + 3) * ℓ₁))
                    + 2 ^ (c₃ * 2 * (Nat.log 2 ((m ^ m + 1) * kPP) + 1)) *
                      ((((2 + 3) * ℓ₁) ^ c₂' * 2 ^ polylog c₁' ((2 + 3) * ℓ₁))
                        + 2 ^ (c₃' * (2 + 3) * (Nat.log 2 ℓ₁ + 1)) *
                          2 ^ ((2 + 3 + 3) * polylog c₁' ((2 + 3) * ℓ₁))) ∧
                  Fintype.card V.Rand ≤
                    2 ^ (c₃ * 2 * (Nat.log 2 ((m ^ m + 1) * kPP) + 1)) *
                      (2 ^ (c₃' * (2 + 3) * (Nat.log 2 ℓ₁ + 1)) *
                        2 ^ (2 * ((2 + 3 + 3) * polylog c₁' ((2 + 3) * ℓ₁)))) ∧
                  let b := gfBasis kPP hkPP
                  let C₀ := truncBlockCode (m ^ m) R
                  let C := binaryBlockCode b C₀
                  let T := binaryLinearCodewordTester b
                    (paperRegularizedTruncTester (m ^ m) R)
                  let replicas := Prop53.balanceReplicas (n * V.n)
                    (Fintype.card (PaperRegularizedTruncRand
                      (GaloisField 2 kPP) n m) * V.N)
                  let C' := Prop53.balancedComposedBlockCode C T V replicas
                  let t₁ : Fin 25 := ⟨0, by omega⟩
                  let t₂ : Fin 25 := ⟨1, by omega⟩
                  let B : ℝ := 4 * γ + 8 + 16 / δ + 48 / ((1 / 4096) * δ)
                  let c : ℝ := 1 / B
                  0 < c ∧ BlockCode.IsBlockLinearCode C' ∧
                    (Prop53.balancedTester T V replicas t₁ t₂).PerfectCompleteness C'.codewords ∧
                    (Prop53.balancedTester T V replicas t₁ t₂).RejectsFar C'.codewords
                      (c * γ) ((3 * c * γ / (1 / 4096)) * o) ∧
                    ∀ x y : Fin (Fintype.card (ExpLE m (m ^ m)) * kPP) → ZMod 2,
                      x ≠ y → (9 / 10 : ℝ) * δ / 2 ≤
                        PCP.RobustLTC.relativeDistance (C'.encode x) (C'.encode y) := by
  obtain ⟨δ, γ, hδ, hγ, hγone, hstage⟩ := stageTwo
  obtain ⟨c₁, c₂, c₃, c₁', c₂', c₃', hstageTwo⟩ := hstage 2 (by omega)
  refine ⟨δ, γ, hδ, hγ, hγone, c₁, c₂, c₃, c₁', c₂', c₃', ?_⟩
  intro o ho ho34
  filter_upwards
      [eventually_galoisField_parameter_one_paperScale_good_truncTester o ho ho34,
        Filter.eventually_ge_atTop 2] with m hselected hm2
  obtain ⟨kPP, hkPP, hfieldLower, hfieldUpper, hfieldSize,
    n, hn, hnLower, hnUpper, R, hOut, _hregular, hOuterDistance⟩ := hselected
  letI : Fintype (GaloisField 2 kPP) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 2 kPP) := Classical.decEq _
  have hell : 2 ≤ (m ^ m + 1) * kPP := by
    have hpow : 0 < m ^ m := pow_pos (by omega : 0 < m) m
    have hkone : 1 ≤ kPP := Nat.one_le_iff_ne_zero.mpr hkPP
    calc
      2 ≤ m ^ m + 1 := by omega
      _ = (m ^ m + 1) * 1 := by simp
      _ ≤ (m ^ m + 1) * kPP := Nat.mul_le_mul_left _ hkone
  obtain ⟨ℓ₁, V, hℓ₁two, hℓ₁, hnV, hNV, hRandV⟩ :=
    hstageTwo ((m ^ m + 1) * kPP) hell
  refine ⟨kPP, hkPP, n, hn, R, ℓ₁, V,
    hfieldLower, hfieldUpper, hfieldSize, hnLower, hnUpper,
    hℓ₁two, hℓ₁, hnV, hNV, hRandV, ?_⟩
  let t₁ : Fin 25 := ⟨0, by omega⟩
  let t₂ : Fin 25 := ⟨1, by omega⟩
  have ht : t₁ ≠ t₂ := by simp [t₁, t₂]
  dsimp only
  have hc : 0 < (1 : ℝ) /
      (4 * γ + 8 + 16 / δ + 48 / ((1 / 4096) * δ)) := by
    positivity
  refine ⟨hc, ?_⟩
  simpa [t₁, t₂] using
    (paperRegularized_binary_balanced_prop53
      (b := gfBasis kPP hkPP) (R := R) (V := V)
      (t₁ := t₁) (t₂ := t₂) ht
      (cOut := (1 / 4096 : ℝ)) (oOut := o) (rho := (9 / 10 : ℝ))
      (by norm_num) hn (by norm_num) (hK := rfl) hOut hOuterDistance)

/-! ## Codes with one-symbol blocks -/

/-- Evaluate a singleton output block to obtain the plain binary code used in Theorem 5.7. -/
def oneBitCodeOfBlockCode {F : Type*} {K N : ℕ} (C : BlockCode F 1 K N) : Code F K N where
  encode x i := C.encode x i 0

/-- Evaluation at the unique coordinate determines a singleton block. -/
theorem symOne_eval_injective {F : Type*} :
    Function.Injective (fun x : Sym F 1 => x 0) := by
  intro x y h
  funext i
  simpa [Subsingleton.elim i 0] using h

/-- Lift a plain word to singleton blocks. -/
def singletonBlockWord {F : Type*} {N : ℕ} (w : Fin N → F) : Fin N → Sym F 1 :=
  fun i _ => w i

/-- Evaluate every singleton block of a word. -/
def singletonEvalWord {F : Type*} {N : ℕ} (w : Fin N → Sym F 1) : Fin N → F :=
  fun i => w i 0

@[simp]
theorem singletonEvalWord_blockWord {F : Type*} {N : ℕ} (w : Fin N → F) :
    singletonEvalWord (singletonBlockWord w) = w := by
  rfl

@[simp]
theorem singletonBlockWord_evalWord {F : Type*} {N : ℕ} (w : Fin N → Sym F 1) :
    singletonBlockWord (singletonEvalWord w) = w := by
  funext i j
  simpa [singletonBlockWord, singletonEvalWord, Subsingleton.elim j 0]

/-- Evaluation of singleton blocks preserves relative Hamming distance for arbitrary received
words, not only codewords. -/
theorem singletonEvalWord_relativeDistance
    {F : Type*} [Fintype F] [DecidableEq F] {N : ℕ}
    (x y : Fin N → Sym F 1) :
    PCP.RobustLTC.relativeDistance (singletonEvalWord x) (singletonEvalWord y) =
      PCP.RobustLTC.relativeDistance x y := by
  unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
  congr 1
  norm_cast
  apply congrArg Finset.card
  ext i
  simp only [singletonEvalWord, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi hfun
    exact (Finset.mem_filter.mp hi).2 (congrFun hfun 0)
  · intro hfun
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ i, ?_⟩
    exact fun heval => hfun ((symOne_eval_injective (F := F)) heval)

/-- A lifted plain word belongs to the singleton-block code exactly when the plain word belongs
to the evaluated code. -/
theorem singletonBlockWord_mem_oneBitCode_iff
    {F : Type*} {K N : ℕ} (C : BlockCode F 1 K N) (w : Fin N → F) :
    singletonBlockWord w ∈ C.codewords ↔ w ∈ (oneBitCodeOfBlockCode C).codewords := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change singletonEvalWord (C.encode x) = w
    rw [hx, singletonEvalWord_blockWord]
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    change C.encode x = singletonBlockWord (singletonEvalWord (C.encode x))
    exact (singletonBlockWord_evalWord (C.encode x)).symm

/-- Singleton-block evaluation preserves distance to the code for every received word. -/
theorem distanceToCode_oneBitCodeOfBlockCode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {K N : ℕ}
    (C : BlockCode F 1 K N) (w : Fin N → F) :
    PCP.RobustLTC.distanceToCode (oneBitCodeOfBlockCode C).codewords w =
      PCP.RobustLTC.distanceToCode C.codewords (singletonBlockWord w) := by
  let decode : (Fin N → Sym F 1) → Fin N → F := singletonEvalWord
  let encode : (Fin N → F) → Fin N → Sym F 1 := singletonBlockWord
  have hC : C.codewords.Nonempty := ⟨C.encode 0, ⟨0, rfl⟩⟩
  have hCeval : (oneBitCodeOfBlockCode C).codewords.Nonempty :=
    ⟨(oneBitCodeOfBlockCode C).encode 0, ⟨0, rfl⟩⟩
  apply le_antisymm
  · obtain ⟨c, hc, hcmin⟩ :=
      Aux.exists_relativeDistance_eq_distanceToCode (encode w) hC
    have hmem : decode c ∈ (oneBitCodeOfBlockCode C).codewords := by
      rw [← singletonBlockWord_mem_oneBitCode_iff C]
      simpa [decode, encode] using hc
    calc
      PCP.RobustLTC.distanceToCode (oneBitCodeOfBlockCode C).codewords w ≤
          PCP.RobustLTC.relativeDistance w (decode c) :=
        PCP.RobustLTC.distanceToCode_le hmem
      _ = PCP.RobustLTC.relativeDistance (encode w) c := by
        rw [← singletonEvalWord_relativeDistance (encode w) c]
        simp [decode, encode]
      _ = PCP.RobustLTC.distanceToCode C.codewords (encode w) := hcmin
  · obtain ⟨c, hc, hcmin⟩ :=
      Aux.exists_relativeDistance_eq_distanceToCode w hCeval
    have hmem : encode c ∈ C.codewords :=
      (singletonBlockWord_mem_oneBitCode_iff C c).2 hc
    calc
      PCP.RobustLTC.distanceToCode C.codewords (encode w) ≤
          PCP.RobustLTC.relativeDistance (encode w) (encode c) :=
        PCP.RobustLTC.distanceToCode_le hmem
      _ = PCP.RobustLTC.relativeDistance w c := by
        rw [← singletonEvalWord_relativeDistance (encode w) (encode c)]
        simp [decode, encode]
      _ = PCP.RobustLTC.distanceToCode (oneBitCodeOfBlockCode C).codewords w := hcmin

/-- The singleton-block linear tester view is exactly the plain local answer vector, reindexed
by `Fin (q*1)`. -/
theorem linearCodewordTester_view_singletonBlockWord
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N q : ℕ} {Rand : Type*} [Fintype Rand]
    (T : LinearCodewordTester F N 1 q Rand) (w : Fin N → F) (R : Rand) :
    T.view (singletonBlockWord w) R =
      fun z => w (T.query R (finProdFinEquiv.symm z).1) := by
  funext z
  rfl

/-- A linear tester for singleton blocks induces the paper's general codeword tester for the
evaluated code, with exactly the same randomness, queries, rejection event, multiplicative
coefficient, and additive slack. -/
def oneBitCodewordTesterOfLinear
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {K N q : ℕ} {Rand : Type*} [Fintype Rand]
    (C : BlockCode F 1 K N) (T : LinearCodewordTester F N 1 q Rand)
    (c o : ℝ) (hc : 0 ≤ c)
    (hcomplete : T.PerfectCompleteness C.codewords)
    (hfar : T.RejectsFar C.codewords c o) :
    CodewordTester F (oneBitCodeOfBlockCode C).codewords q Rand
      (fun epsilon => c * epsilon - o) where
  query := T.query
  accept R v :=
    (T.cond R).Sat (fun z => v (finProdFinEquiv.symm z).1)
  completeness w hw R := by
    have hwBlock : singletonBlockWord w ∈ C.codewords :=
      (singletonBlockWord_mem_oneBitCode_iff C w).2 hw
    have h := hcomplete (singletonBlockWord w) hwBlock R
    change (T.cond R).Sat (fun z => w (T.query R (finProdFinEquiv.symm z).1))
    rw [← linearCodewordTester_view_singletonBlockWord]
    exact h
  soundness w epsilon hepsilon := by
    have hdistance := distanceToCode_oneBitCodeOfBlockCode C w
    have hscale :
        c * epsilon - o ≤
          c * PCP.RobustLTC.distanceToCode C.codewords (singletonBlockWord w) - o := by
      rw [← hdistance]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hepsilon hc) o
    have hrejection := hfar (singletonBlockWord w)
    have hrejEq :
        T.rejProb (singletonBlockWord w) =
          Probability.eventProb (fun R =>
            ¬(T.cond R).Sat (fun z => w (T.query R (finProdFinEquiv.symm z).1))) := by
      unfold LinearCodewordTester.rejProb LinearCodewordTester.accepts
      congr 1
    exact hscale.trans (hrejection.trans_eq hrejEq)

/-- The singleton-block reindex preserves relative Hamming distance exactly. -/
theorem oneBitCodeOfBlockCode_relativeDistance
    {F : Type*} [Fintype F] [DecidableEq F] {K N : ℕ}
    (C : BlockCode F 1 K N) (x y : Fin K → F) :
    PCP.RobustLTC.relativeDistance
        ((oneBitCodeOfBlockCode C).encode x) ((oneBitCodeOfBlockCode C).encode y) =
      PCP.RobustLTC.relativeDistance (C.encode x) (C.encode y) := by
  unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
  congr 1
  norm_cast
  apply congrArg Finset.card
  ext i
  simp only [oneBitCodeOfBlockCode]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi hfun
    exact (Finset.mem_filter.mp hi).2 (congrFun hfun 0)
  · intro hfun
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ i, ?_⟩
    exact fun heval => hfun ((symOne_eval_injective (F := F)) heval)

/-- Singleton-block evaluation preserves the code's field linearity. -/
theorem oneBitCodeOfBlockCode_isLinear
    {F : Type*} [Field F] {K N : ℕ} (C : BlockCode F 1 K N)
    (hC : BlockCode.IsBlockLinearCode C) :
    IsLinearCode (oneBitCodeOfBlockCode C) := by
  intro a b x y
  have h := hC a b x y
  funext i
  exact congrFun (congrFun h i) 0

/-- A uniform pairwise bound on a singleton-block code gives the same lower bound on the plain
code's `minDistance`.  The explicit distinct-message witness handles the degenerate empty
minimum convention in `Code.minDistance`. -/
theorem oneBitCodeOfBlockCode_minDistance_ge
    {F : Type*} [Fintype F] [DecidableEq F] {K N : ℕ} [Nonempty (Fin K → F)]
    (C : BlockCode F 1 K N) (rho : ℝ)
    (hDistinct : ∃ x y : Fin K → F, x ≠ y)
    (hpair : ∀ x y : Fin K → F, x ≠ y →
      rho ≤ PCP.RobustLTC.relativeDistance (C.encode x) (C.encode y)) :
    rho ≤ (oneBitCodeOfBlockCode C).minDistance := by
  classical
  obtain ⟨x₀, y₀, hxy₀⟩ := hDistinct
  unfold Code.minDistance
  dsimp only
  split
  · next hnonempty =>
      apply Finset.le_inf'
      intro z hz
      have hxy : z.1 ≠ z.2 := by simpa using hz
      rw [oneBitCodeOfBlockCode_relativeDistance]
      exact hpair z.1 z.2 hxy
  · next hempty =>
      have hmem : (x₀, y₀) ∈
          (Finset.univ : Finset ((Fin K → F) × (Fin K → F))).filter
            (fun z => z.1 ≠ z.2) := by simp [hxy₀]
      exact (hempty ⟨(x₀, y₀), hmem⟩).elim

/-! ## Theorem 5.7 (GS Theorem 5.7 and its proof)

The finite composition, Stage-1/Stage-2 arithmetic, singleton-block transport, and final rate
bound are developed in this module and the modules that import it.  The paper's theorem is
`theorem57` in `PCP.GoldreichSudan.Theorem57.Family`; its tester conclusion keeps the paper's
`Omega(epsilon) - o(1)` soundness. An exact finite `LocallyTestable` statement, without the
additive slack, would be stronger than the paper's Definition 2.1, which allows the additive
`o(1)`. -/

/-! ## Bridges to `PCP.BSVW03`

`bsvw_lemma5_1_bridge` below is *verbatim* the conclusion of `PCP.BSVW03.lemma5_1`; its
Theorem 5.2 counterpart, `bsvw_theorem5_2_bridge`, is in
`PCP.GoldreichSudan.BSVW.Theorem52Rate`. `PCP.BSVW03.LTCConstruction` proves
`PCP.BSVW03.lemma5_1` and `PCP.BSVW03.theorem5_2` from them.

They are stated on this side of the import edge because `PCP.BSVW03.LocallyTestableCodes`
defines the `LTCFamily` structure that this component imports (via
`PCP.GoldreichSudan.BSVW.FamilyParameters` and `PCP.GoldreichSudan.BSVW.LTCAdapter`), so that
module cannot import this component. `PCP.BSVW03.LTCConstruction` imports both, so it can
combine them without a cycle.

The `LTCFamily` interface is parameterized over a finite nontrivial commutative ring,
its `accept : ∀ k, Fin (numCoins k) → Set (Word (Fin q) _)` is per-coin (exactly what
`Prop53.tester`'s `V.cond (T.cond ω) R` needs), it has no robustness field, and the per-test
characterization is derived as `LTCFamily.range_encode_eq_alwaysAccepted`. Both theorems
instantiate this finite interface directly: for Lemma 5.1 via the finite soundness of the
augmented canonical-line tester, and for Theorem 5.2 via `bsvw_theorem5_2_exact`. Neither
statement carries an additional loss from the regularized tester. -/

/-- **Bridge to `PCP.BSVW03.lemma5_1`** (BSVW Lemma 5.1): a `GF(2)`-linear locally testable
family mapping `k` bits to `n = k·2^{O(√log k)}` symbols over the alphabet `{0,1}^l` with
`l = 2^{Õ(√log k)}`.

The construction uses the collision-aware canonical-line tester augmented by normalized
projective-origin lines.  `PCP.GoldreichSudan.BSVW.AugmentedTester` supplies its exact two-query
completeness, uniform `2^-45` soundness, linear coefficient-message block code, injectivity, and
constant distance. The bridge chooses `bsvwLTCFamily 6 h6` and applies
`bsvwFamily_blockLength_le` and `bsvwFamily_alphabetBits_le` for the two quantitative
bounds. It uses the corrected characteristic-two family (`PCP/BSVW03/ERRATA.md` E48,
`d = m^(2m)`) and does not use §5's inner verifiers. -/
theorem bsvw_lemma5_1_bridge :
    ∃ q : ℕ, ∃ Fam : PCP.BSVW03.LTCFamily (ZMod 2) q,
      (∃ C : ℝ, 0 < C ∧ ∀ k ∈ Fam.Idx,
        (Fam.blockLength k : ℝ) ≤ (k : ℝ) * Real.rpow 2 (C * PCP.BSVW03.sqrtLog k)) ∧
      (∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∀ k ∈ Fam.Idx,
        (Fam.alphabetBits k : ℝ) ≤
          Real.rpow 2 (C * PCP.BSVW03.sqrtLog k * (Real.log (PCP.BSVW03.sqrtLog k + 2)) ^ c)) := by
  have h6 : 6 ≤ (6 : ℕ) := le_rfl
  refine ⟨2, bsvwLTCFamily 6 h6, ?_, ?_⟩
  · refine ⟨39, by norm_num, ?_⟩
    intro k hk
    change (bsvwFamilyBlockLength 6 h6 k : ℝ) ≤
      (k : ℝ) * Real.rpow 2 (39 * PCP.BSVW03.sqrtLog k)
    simpa using bsvwFamily_blockLength_le h6 hk
  · refine ⟨4 / Real.log 2, 1, by positivity, by norm_num, ?_⟩
    intro k hk
    simp only [bsvwLTCFamily, Real.rpow_one]
    simpa using bsvwFamily_alphabetBits_le h6 hk

end

end
end PCP.GoldreichSudan
