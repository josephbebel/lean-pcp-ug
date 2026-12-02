import PCP.BGHSV05.Theorem26.Chain.Accounting
import PCP.BGHSV05.Theorem26.FamilyParameters
import PCP.BGHSV04.Transform.ProofRepetition

/-! Assemble the Theorem 2.6 composition chain using its level-zero verifier data. -/

namespace PCP.BGHSV05

noncomputable section

open Filter

/-- The level-zero verifier data with the short-PCP randomness bound. -/
def Theorem26BasicVerifierData (language : BinaryPairLanguageFamily) (time : ℕ → ℕ) (δ : ℝ) : Prop :=
  ∃ cq₀ dq₀ cA₀ : ℕ, 0 < cq₀ ∧
    ∀ cIn : ℕ, 0 < cIn →
      ∀ γ ρ : ℕ → ℝ, (∀ m, 0 < γ m ∧ γ m < 1) →
        (∃ A B : ℕ, 0 < A ∧ ∀ m, (1 : ℝ) / A ≤ γ m * ((theorem25LogLog time m : ℝ) + B)) →
        (∀ m, 0 < ρ m ∧ ρ m ≤ 1 / 2) →
        ∃ q₀ r₀ ℓ₀ : ℕ → ℕ,
          (∀ m, 0 < q₀ m) ∧
          (∀ᶠ m in Filter.atTop, q₀ m ≤ cq₀ * theorem25Log time m ^ dq₀) ∧
          (∀ m, 0 < ℓ₀ m ∧ ℓ₀ m ≤ 2 ^ r₀ m * q₀ m) ∧
          (∀ m, Nat.log 2 (time m + 1) ≤ r₀ m) ∧
          (∀ᶠ m in Filter.atTop,
            ((r₀ m - Nat.log 2 (time m + 1) : ℕ) : ℝ) ≤
              (cA₀ : ℝ) * (theorem25LogLog time m : ℝ)) ∧
          (∀ n K : ℕ, 0 < K →
            ∃ V : PresentedRobustVerifierSpec cIn (Fin n → Bool) K (ℓ₀ (n + K)) (q₀ (n + K))
              (Fin (2 ^ r₀ (n + K)))
              (fun x y => language K (List.ofFn x) y) δ (γ (n + K)) (ρ (n + K)) 1 1,
              LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier))

/-- Level-zero data at fixed numerical constants, with the composition chain's randomness bound. -/
def Theorem26ChainBaseData (language : BinaryPairLanguageFamily) (time : ℕ → ℕ)
    (ε : ℕ → ℝ) (δ : ℝ) (cq₀ dq₀ cA₀ : ℕ) : Prop :=
  ∀ cIn : ℕ, 0 < cIn →
  ∀ γ ρ : ℕ → ℝ, (∀ m, 0 < γ m ∧ γ m < 1) →
    (∃ A B : ℕ, 0 < A ∧ ∀ m, (1 : ℝ) / A ≤ γ m * ((theorem25LogLog time m : ℝ) + B)) →
    (∀ m, 0 < ρ m ∧ ρ m ≤ 1 / 2) →
    ∃ q₀ r₀ ℓ₀ : ℕ → ℕ,
      (∀ m, 0 < q₀ m) ∧
      (∀ᶠ m in Filter.atTop, q₀ m ≤ cq₀ * theorem25Log time m ^ dq₀) ∧
      (∀ m, 0 < ℓ₀ m ∧ ℓ₀ m ≤ 2 ^ r₀ m * q₀ m) ∧
      (∀ m, Nat.log 2 (time m + 1) ≤ r₀ m) ∧
      (∀ᶠ m in Filter.atTop,
        ((r₀ m - Nat.log 2 (time m + 1) : ℕ) : ℝ) ≤
          (cA₀ : ℝ) *
            (Real.rpow (theorem25Log time m : ℝ) (2 * ε m) +
              ((1 : ℝ) / ε m + Real.rpow (theorem25Log time m : ℝ) (ε m)) *
                (theorem25LogLog time m : ℝ))) ∧
      (∀ n K : ℕ, 0 < K →
        ∃ V : PresentedRobustVerifierSpec cIn (Fin n → Bool) K (ℓ₀ (n + K)) (q₀ (n + K))
          (Fin (2 ^ r₀ (n + K)))
          (fun x y => language K (List.ofFn x) y) δ (γ (n + K)) (ρ (n + K)) 1 1,
          LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier))

/-- The verifier families and numerical bounds carried by the composition chain. -/
def Theorem26ChainIngredients (language : BinaryPairLanguageFamily) (time : ℕ → ℕ)
    (ε : ℕ → ℝ) (δ s : ℝ) : Prop :=
  ∃ (θ ρ₀ : ℕ → ℝ) (levels q₀ r₀ ℓ₀ : ℕ → ℕ)
    (ℓIn rIn d : ℕ → ℕ → ℕ → ℕ) (cA cq cIn : ℕ),
    0 < cA ∧ 0 < cq ∧
    (∀ m, 0 < θ m ∧ θ m ≤ 1) ∧
    (∀ m, 0 < ρ₀ m) ∧
    (∀ n K : ℕ, 0 < K →
      ∃ V : PresentedRobustVerifierSpec cIn (Fin n → Bool) K (ℓ₀ (n + K)) (q₀ (n + K))
        (Fin (2 ^ r₀ (n + K)))
        (fun x y => language K (List.ofFn x) y) δ (theorem26Gamma s (levels (n + K)))
        (ρ₀ (n + K)) 1 1,
        LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier)) ∧
    (∀ m, InhabitedRobustInnerFamily cIn (ℓIn m) (rIn m) (d m) (θ m)
      (theorem26Gamma s (levels m)) (ρ₀ m) (levels m)) ∧
    (∀ m, 0 < ℓ₀ m ∧ ℓ₀ m ≤ 2 ^ r₀ m * q₀ m) ∧
    (∀ m i x, x + ℓIn m i x ≤ 2 ^ rIn m i x * d m i x) ∧
    (∀ m, 0 < chainQuery (d m) (q₀ m) (levels m)) ∧
    (∀ m, Nat.log 2 (time m + 1) ≤
      chainRand (rIn m) (d m) (q₀ m) (r₀ m) (levels m)) ∧
    (∀ᶠ m in Filter.atTop,
      ((chainRand (rIn m) (d m) (q₀ m) (r₀ m) (levels m) -
          Nat.log 2 (time m + 1) : ℕ) : ℝ) ≤
        (cA : ℝ) *
          (Real.rpow (theorem25Log time m : ℝ) (2 * ε m) +
            ((1 : ℝ) / ε m + Real.rpow (theorem25Log time m : ℝ) (ε m)) *
              (theorem25LogLog time m : ℝ))) ∧
    (∀ᶠ m in Filter.atTop,
      ((chainQuery (d m) (q₀ m) (levels m) : ℕ) : ℝ) ≤ (cq : ℝ) / ε m)

/-- The completed composition chain for every positive implicit input length. -/
def Theorem26PositiveEntries (language : BinaryPairLanguageFamily) (time : ℕ → ℕ)
    (ε : ℕ → ℝ) (δ s : ℝ) : Prop :=
  ∃ (r q proofLen : ℕ → ℕ) (cA cq : ℕ), 0 < cA ∧ 0 < cq ∧
    (∀ m, 0 < q m) ∧ (∀ m, 0 < proofLen m) ∧
    (∀ m, proofLen m ≤ 2 ^ r m * q m) ∧
    (∀ m, Nat.log 2 (time m + 1) ≤ r m) ∧
    (∀ᶠ m in Filter.atTop,
      ((r m - Nat.log 2 (time m + 1) : ℕ) : ℝ) ≤
        (cA : ℝ) *
          (Real.rpow (theorem25Log time m : ℝ) (2 * ε m) +
            ((1 : ℝ) / ε m + Real.rpow (theorem25Log time m : ℝ) (ε m)) *
              (theorem25LogLog time m : ℝ))) ∧
    (∀ᶠ m in Filter.atTop, (q m : ℝ) ≤ (cq : ℝ) / ε m) ∧
    (∀ n K : ℕ, 0 < K →
      Nonempty (VerifierSpecification (Fin n → Bool) K (proofLen (n + K)) 1 (q (n + K))
        (Fin (2 ^ r (n + K))) (fun x y => language K (List.ofFn x) y) δ s 1 1))

/-! ## The chain ingredients from the level-`0` datum -/

/-! ### Proof-side repetition, packaged for the chain

`PCP.BGHSV04.Transform.ProofRepetition` builds the transformation at the verifier level and
proves its three clauses; what is left, and is done here, is the *decision circuit* — the one part
of the datum that is specific to BGHSV04a's presented form. It costs nothing new: the repeated
verifier's local decision language is literally the repetition lift `repLift` that
`PCP.BGHSV05.Theorem26.RepetitionCircuitValue` builds a circuit for. -/

/-- **The repeated verifier's decision language is the repetition lift of the original's.**

`PCP.BGHSV04.compositionInnerLang` of the repeated verifier is "the view is constant on every block
and the block values are accepted", and that is exactly `repLift (k·q)` of the original's decision
language: the blocks are the fibers of `i ↦ i % q`, which is `repEncode`'s own code. -/
theorem compositionInnerLang_repPCPPVerifier {X Rand : Type} [Fintype Rand]
    {K proofLen q k : ℕ} {Lang : PCP.BGHSV04.PairLanguage X K 1} {δ γ : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 q Rand Lang δ γ)
    (hq : 0 < q) (hpl : 0 < proofLen) (hk : 0 < k) :
    PCP.BGHSV04.compositionInnerLang (PCP.BGHSV04.ProofRepetition.repPCPPVerifier V hq hpl hk)
      = repLift (k * q) (PCP.BGHSV04.compositionInnerLang V) := by
  funext p w
  refine propext ⟨?_, ?_⟩
  · rintro ⟨a, ha, hw⟩
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [repEncode_apply hq]
    exact hw i
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a, ha, fun i => ?_⟩
    rw [repEncode_apply hq]
    rfl

/-- **The decision budget absorbs the code's checks.**

`repPresentation` charges `22` gates per code check and there are `k·q − q` of them, against a
budget `cIn·(k·q)·logFactor(k·q)⁴` that grew by a factor `k` from `cIn·q·logFactor(q)⁴`.  The
comparison comes down to `22 ≤ cIn·logFactor(k·q)⁴`, and `logFactor` of anything `≥ 3` is `≥ 3`,
whence `81`.

`3 ≤ k·q` is the sharp hypothesis: at `k·q ≤ 2` the `logFactor` is `2`, `cIn` may be `1`, and
`16 < 22`, so the budget fails.  That is why `exists_padding_chainLandingAt` pads to at least `4`.
-/
theorem decisionBudget_repetition_le {cIn q k gates : ℕ} (hcIn : 0 < cIn) (hk : 2 ≤ k)
    (h3 : 3 ≤ k * q) (hgates : gates ≤ decisionBudget cIn q) :
    gates + (k * q - q) * 22 ≤ decisionBudget cIn (k * q) := by
  have hqle : q ≤ k * q := Nat.le_mul_of_pos_left _ (by omega)
  have hmono : logFactor q ≤ logFactor (k * q) := by
    simp only [logFactor]
    exact Nat.succ_le_succ (Nat.log_mono_right (by omega))
  have h3L : 3 ≤ logFactor (k * q) := by
    have h4 : Nat.log 2 4 ≤ Nat.log 2 (k * q + 1) := Nat.log_mono_right (by omega)
    have hlog4 : Nat.log 2 4 = 2 := by norm_num
    simp only [logFactor]
    omega
  have hL4 : 22 ≤ logFactor (k * q) ^ 4 := by
    have h81 : (3 : ℕ) ^ 4 ≤ logFactor (k * q) ^ 4 := Nat.pow_le_pow_left h3L 4
    norm_num at h81
    omega
  have hpow : logFactor q ^ 4 ≤ logFactor (k * q) ^ 4 := Nat.pow_le_pow_left hmono 4
  have h1 : gates ≤ cIn * q * logFactor (k * q) ^ 4 := by
    refine hgates.trans ?_
    simp only [decisionBudget]
    exact Nat.mul_le_mul_left _ hpow
  have h2 : (k * q - q) * 22 ≤ cIn * (k * q - q) * logFactor (k * q) ^ 4 := by
    calc (k * q - q) * 22 ≤ (k * q - q) * logFactor (k * q) ^ 4 := Nat.mul_le_mul_left _ hL4
      _ ≤ cIn * (k * q - q) * logFactor (k * q) ^ 4 := by
          have : (k * q - q) * logFactor (k * q) ^ 4 ≤ cIn * ((k * q - q) * logFactor (k * q) ^ 4) :=
            Nat.le_mul_of_pos_left _ hcIn
          calc (k * q - q) * logFactor (k * q) ^ 4
              ≤ cIn * ((k * q - q) * logFactor (k * q) ^ 4) := this
            _ = cIn * (k * q - q) * logFactor (k * q) ^ 4 := by ring
  have hsplit : cIn * q * logFactor (k * q) ^ 4 + cIn * (k * q - q) * logFactor (k * q) ^ 4
      = decisionBudget cIn (k * q) := by
    simp only [decisionBudget]
    have hq' : q + (k * q - q) = k * q := by omega
    calc cIn * q * logFactor (k * q) ^ 4 + cIn * (k * q - q) * logFactor (k * q) ^ 4
        = cIn * (q + (k * q - q)) * logFactor (k * q) ^ 4 := by ring
      _ = cIn * (k * q) * logFactor (k * q) ^ 4 := by rw [hq']
  omega

/-- **The decision presentation transports through the repetition**, at the same budget constant. -/
theorem repetition_decisionPresented {cIn q k : ℕ} {Y : Type}
    {Lp : PCP.BGHSV04.PairLanguage Y q 1}
    (hcIn : 0 < cIn) (hq : 0 < q) (hk : 2 ≤ k) (h3 : 3 ≤ k * q)
    (h : CircuitPresentedWithin (decisionBudget cIn) Y q Lp) :
    CircuitPresentedWithin (decisionBudget cIn) Y (k * q) (repLift (k * q) Lp) := by
  obtain ⟨gates, hKg, hgB, ⟨P⟩⟩ := h
  have hqle : q ≤ k * q := Nat.le_mul_of_pos_left _ (by omega)
  have hlt : q < k * q := by
    have h2q : q < 2 * q := by omega
    exact lt_of_lt_of_le h2q (Nat.mul_le_mul_right q hk)
  refine ⟨gates + (k * q - q) * 22, ?_, ?_, ⟨repPresentation P hq hlt⟩⟩
  · have : k * q - q ≤ (k * q - q) * 22 := Nat.le_mul_of_pos_right _ (by norm_num)
    omega
  · exact decisionBudget_repetition_le hcIn hk h3 hgB

/-- **Proof-side repetition of a presented robust verifier: `k` times the queries, half the
robustness.**

Replace every proof position by a block of `k` copies, and have the verifier read the whole block
and accept only when the block is constant and the original predicate holds of the block's value.
Nothing else changes: the same random string selects the same `q` original positions, so the
randomness is untouched; the input oracle is not repeated, so the proximity parameter `δ` is
untouched; the consistency check only rejects more, so the soundness error `γ` is untouched; and an
accepting local view repeats to an accepting local view, so `LangInhabited` survives.

The one cost is the factor `2` in robustness:
`PCP.BGHSV04.ProofRepetition.repPCPPVerifier_robustSoundnessProb`, on top of
`distanceToCode_repCode_le`, says the relative distance to the lifted accepting set is at least half
the relative distance to the original one, for an arbitrary accepting set and with no dependence on
the alphabet.  That is why this takes `2·ρ` in and gives `ρ` out.

The verifier half is `PCP.BGHSV04.Transform.ProofRepetition`, generic in the verifier; the
decision circuit is `repetition_decisionPresented`, which is `PCP.BGHSV05.repPresentation` (the
circuit for `repLift` used for the statement-side repetition) read at the local view instead of at
the implicit input.  The two repetitions meet in `repEncode`: the blocks of the padded local view
are the fibers of `i ↦ i % q`, which is exactly that code.

The inhabitedness hypothesis is not removable: `distanceToCode` is totalized to `0` on the empty
code, so a verifier with no accepting local view would be robustly sound at no `ρ`.  It is the
invariant the chain carries anyway. -/
theorem exists_repeatedPresentedRobustVerifierSpec {cIn K proofLen queryCount rand : ℕ} {X : Type}
    {Lang : PCP.BGHSV04.PairLanguage X K 1} {δ γ ρ : ℝ} {k : ℕ} (hcIn : 0 < cIn) (hq : 0 < queryCount)
    (hpl : 0 < proofLen) (hk : 2 ≤ k) (h3 : 3 ≤ k * queryCount)
    (V : PresentedRobustVerifierSpec cIn X K proofLen queryCount (Fin rand) Lang δ γ (2 * ρ) 1 1)
    (hV : LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier)) :
    ∃ W : PresentedRobustVerifierSpec cIn X K (k * proofLen) (k * queryCount) (Fin rand)
      Lang δ γ ρ 1 1,
      LangInhabited (PCP.BGHSV04.compositionInnerLang W.toSpec.toPCPPVerifier) := by
  have hk0 : 0 < k := by omega
  have hinh : ∀ (x : X) (R : Fin rand),
      ∃ a, V.toSpec.toPCPPVerifier.toQueryVerifier.acceptLocal x R a := fun x R => hV (x, R)
  refine ⟨⟨⟨⟨PCP.BGHSV04.ProofRepetition.repPCPPVerifier V.toSpec.toPCPPVerifier hq hpl hk0⟩, ?_⟩, ?_⟩,
    ?_⟩
  · exact PCP.BGHSV04.ProofRepetition.repPCPPVerifier_robustSoundnessProb V.toSpec.toPCPPVerifier hq hpl
      hk0 hinh V.robust
  · show CircuitPresentedWithin (decisionBudget cIn) (X × Fin rand) (k * queryCount)
      (PCP.BGHSV04.compositionInnerLang
        (PCP.BGHSV04.ProofRepetition.repPCPPVerifier V.toSpec.toPCPPVerifier hq hpl hk0))
    rw [compositionInnerLang_repPCPPVerifier]
    exact repetition_decisionPresented hcIn hq hk h3 V.decisionPresented
  · intro p
    exact PCP.BGHSV04.ProofRepetition.repQueryVerifier_exists_acceptLocal
      V.toSpec.toPCPPVerifier.toQueryVerifier hq k hinh p.1 p.2

/-- **Theorem 2.6's chain ingredients, from the level-`0` Basic-Verifier.**

This is `PCP.BGHSV05.exists_theorem26_chainIngredients` with the level-`0` datum as an explicit
hypothesis `hbase` and the family clause in its inhabited form (see the module docstring for why
both deviations are forced).  Its proof applies the chain-accounting and proof-side repetition
results (`exists_theorem26_chainAccounting_levels_eq` and
`exists_repeatedPresentedRobustVerifierSpec`).  The Basic-Verifier construction itself is
`exists_theorem26_basicVerifierData`.

**The order of the steps.**  The accounting's existential is destructured first, which makes `mm`,
`θ`, `ρ₀` available; `hbase` is then asked for robustness `2·ρ₀` (in range because the accounting
exposes `ρ₀ ≤ 1/4`); `exists_padding_chainLandingAt` chooses a per-`m` padding factor `k m` at the
threshold sequence the accounting exposes; the level-`0` verifier is repeated `k m`-fold, giving
query count `k m · q₀ m`, proof length `k m · ℓ₀ m`, unchanged randomness and robustness `ρ₀ m`;
and only then is the accounting's `∀ q₀` block applied, at the padded sequence.  Parameters →
padding → application, with no cycle.

The side conditions on `hbase` are exactly the ones the accounting uses:

* `0 < q₀`: needed for `0 < chainQuery` at `levels = 0` and for the chain's query recursion;
* the polylog class of `q₀`: the only thing the chain's randomness accounting knows about the
  level-`0` statement size;
* `0 < ℓ₀ ∧ ℓ₀ ≤ 2^{r₀}·q₀`: passed straight through, and used downstream by
  `chainProofLen_pos` / `chainProofLen_le_pow_mul_chainQuery`;
* `log₂(T+1) ≤ r₀`: the chain only adds randomness, so this is the whole content of the clause
  `log₂(T+1) ≤ chainRand`;
* `r₀ − log₂(T+1) ≤ cA₀·(the displayed bracket)`: added to the chain's own added randomness.
  This clause is `ε`-dependent.  The tight form `r₀ − log₂(T+1) = O(log₂log₂T)` (Theorem 2.5's
  short-PCP regime) is stronger than anything the proof uses, and stating it at the bracket shows
  that the level-`0` verifier the theorem needs depends on `ε`: at the smallest admissible `ε` the
  allowance is `Θ((log₂log₂T)²/log₂log₂log₂T)` and only a short PCP will do, while at a constant
  `ε` the bracket contains `Λ^{2ε} = Λ^{Θ(1)}`, so an allowance of `Θ(log₂T)` (a classical PCP,
  `O(log n)` randomness at polynomial proof length) already clears it
  (`theorem25Log_le_theorem26Bracket_of_half`).  The implication from the tight form is
  `basicVerifierRandomness_bracket`, which `exists_theorem26_chainIngredients'` applies.

Two clauses one might expect are not needed.  There is no side condition on `ℓ₀`'s growth: the
proof-length clause of the family is the relative one above, and `chainProofLen`'s own bound is
proved from it downstream.  And there is no upper bound on `r₀` beyond the additive one: `r₀` enters
`chainRand` only additively, and the `∀ᶠ` clause is stated on the truncated difference.

**Every clause of `hbase` survives the padding.**  The padding replaces the level-`0` datum by its
`k`-fold proof-side repetition, `q₀ ↦ k·q₀`, `ℓ₀ ↦ k·ℓ₀`, `r₀` unchanged:

* `0 < q₀` survives;
* the polylog class: `k·q₀ ≤ 2^{3·mm}·q₀^{mm} ≤ 2^{3·mm}·cq₀^{mm}·Λ^{mm·dq₀}`, so the class survives
  with new constants.  The inflated class is asked for by the accounting's own `∀ q₀` block, not
  passed in by the caller, because the inflation factor is bounded by `mm`, which
  `exists_theorem26_chainRandomness` chooses, so a caller cannot inflate `cq₀`, `dq₀` before making
  the call.  There is no circularity: `mm` is fixed by `Lw` (hence by `θ`, hence by `c₀`, `cQ`,
  `κ`) and does not depend on `dq₀`;
* `0 < ℓ₀ ∧ ℓ₀ ≤ 2^{r₀}·q₀` survives exactly: `k·ℓ₀ ≤ k·2^{r₀}·q₀ = 2^{r₀}·(k·q₀)`;
* `log₂(T+1) ≤ r₀` and the excess bound survive untouched, because repetition adds no randomness:
  the padded verifier reads all `k` copies of the same `q₀` positions under the same random string;
* the verifier clause: proximity `δ` is untouched (the padding is proof-side, the input oracle is
  not repeated); soundness `γ` is untouched (the consistency check only rejects more);
  `LangInhabited` survives by repeating an accepting view; and `cIn` may grow, which is harmless
  since it is existential and `decisionBudget cIn` is already superlinear in the query count.

The one clause that costs something is robustness, which is halved
(`PCP.BGHSV04.ProofRepetition.distanceToCode_repCode_le`).  It is paid by asking `hbase` for `2·ρ₀`
instead of `ρ₀`, which is in range because `hbase` accepts any `ρ` with `0 < ρ ≤ 1/2` and the
chain's `ρ₀ M = min (1/4) (c₀·γ_M/c) ≤ 1/4`.  This is the third use of the `1/4` in
`exists_theorem26_chainParameters`, besides `ρ₀ ≤ 1` when `c₀·s > 4c` and `ρ₀/c₀ < 1/2` at
`c₀ = 1`. -/
theorem exists_theorem26_chainIngredients_of_baseData
    (language : BinaryPairLanguageFamily) (time : ℕ → ℕ) (ε : ℕ → ℝ)
    (hε : Theorem26EpsilonAdmissible time ε) (δ s : ℝ)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (cq₀ dq₀ cA₀ : ℕ)
    (hbase : Theorem26ChainBaseData language time ε δ cq₀ dq₀ cA₀) :
    Theorem26ChainIngredients language time ε δ s := by
  obtain ⟨θ, ρ₀, levels, ℓIn, rIn, d, Θ, mm, cA₁, cq, cIn, hlevdef, hcA₁, hcq, hcIn, hmm, hΘstep,
    hΘunb, hθ, hρ₀, hfam, haddr, hacct⟩ :=
    exists_theorem26_chainAccounting_levels_eq time ε hε s hs0 hs1 cq₀ dq₀
  -- `theorem26Gamma s (levels ·)` is in the `loglog` lower-bound class `hbase` asks for, by the
  -- exposed definition of `levels`; `mm, dq₀` are chosen once, before this bound is applied at any
  -- specific `m`.
  have hγclass : ∃ A B : ℕ, 0 < A ∧
      ∀ m, (1 : ℝ) / A ≤ theorem26Gamma s (levels m) * ((theorem25LogLog time m : ℝ) + B) :=
    theorem26Gamma_lowerBoundClass hmm hε hs0 hlevdef
  -- the level-`0` datum at the doubled robustness, which the repetition halves back to `ρ₀`
  obtain ⟨q₀, r₀, ℓ₀, hq₀pos, hq₀poly, hℓ₀, hr₀log, hr₀A, hV⟩ :=
    hbase cIn hcIn (fun m => theorem26Gamma s (levels m)) (fun m => 2 * ρ₀ m)
      (fun m => ⟨(theorem26Gamma_spec hs0 hs1 (levels m)).1,
        (theorem26Gamma_spec hs0 hs1 (levels m)).2.1⟩)
      hγclass
      (fun m => ⟨by have := (hρ₀ m).1; linarith, by have := (hρ₀ m).2; linarith⟩)
  -- the padding factor, chosen at the threshold the accounting's own parameters determine
  choose kp hkp2 hkp3 hkpsize hkpland using fun m =>
    exists_padding_chainLandingAt (mm := mm) hmm (Θ := Θ m) (hΘstep m) (hΘunb m) (hq₀pos m)
  have hkp0 : ∀ m, 0 < kp m := fun m => by have := hkp2 m; omega
  have hq₀'pos : ∀ m, 0 < kp m * q₀ m := fun m => Nat.mul_pos (hkp0 m) (hq₀pos m)
  have hq₀'poly : ∀ᶠ m in Filter.atTop,
      kp m * q₀ m ≤ 2 ^ (3 * mm) * cq₀ ^ mm * theorem25Log time m ^ (mm * dq₀) := by
    filter_upwards [hq₀poly] with m hm
    calc kp m * q₀ m ≤ 2 ^ (3 * mm) * q₀ m ^ mm := hkpsize m
      _ ≤ 2 ^ (3 * mm) * (cq₀ * theorem25Log time m ^ dq₀) ^ mm :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm mm)
      _ = 2 ^ (3 * mm) * cq₀ ^ mm * theorem25Log time m ^ (mm * dq₀) := by ring
  obtain ⟨hchainq, hrand, hquery⟩ := hacct (fun m => kp m * q₀ m) hq₀'pos hq₀'poly hkpland
  -- the padded level-`0` verifier: `kp` times the queries, `kp` times the proof, robustness `ρ₀`
  have hV' : ∀ n K : ℕ, 0 < K →
      ∃ V : PresentedRobustVerifierSpec cIn (Fin n → Bool) K (kp (n + K) * ℓ₀ (n + K))
        (kp (n + K) * q₀ (n + K)) (Fin (2 ^ r₀ (n + K)))
        (fun x y => language K (List.ofFn x) y) δ (theorem26Gamma s (levels (n + K)))
        (ρ₀ (n + K)) 1 1,
        LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
    intro n K hK
    obtain ⟨V, hVinh⟩ := hV n K hK
    exact exists_repeatedPresentedRobustVerifierSpec hcIn (hq₀pos (n + K)) (hℓ₀ (n + K)).1
      (hkp2 (n + K)) (hkp3 (n + K)) V hVinh
  have hℓ₀' : ∀ m, 0 < kp m * ℓ₀ m ∧ kp m * ℓ₀ m ≤ 2 ^ r₀ m * (kp m * q₀ m) := by
    intro m
    refine ⟨Nat.mul_pos (hkp0 m) (hℓ₀ m).1, ?_⟩
    calc kp m * ℓ₀ m ≤ kp m * (2 ^ r₀ m * q₀ m) := Nat.mul_le_mul_left _ (hℓ₀ m).2
      _ = 2 ^ r₀ m * (kp m * q₀ m) := by ring
  refine ⟨θ, ρ₀, levels, fun m => kp m * q₀ m, r₀, fun m => kp m * ℓ₀ m, ℓIn, rIn, d,
    cA₀ + cA₁, cq, cIn, by omega, hcq, hθ, fun m => (hρ₀ m).1, hV', hfam, hℓ₀', haddr, hchainq,
    ?_, ?_, hquery⟩
  · intro m
    rw [chainRand_eq_add_sum]
    exact le_trans (hr₀log m) (Nat.le_add_right _ _)
  · filter_upwards [hr₀A, hrand] with m h1 h2
    have hsplit : chainRand (rIn m) (d m) (kp m * q₀ m) (r₀ m) (levels m) -
        Nat.log 2 (time m + 1)
        = (r₀ m - Nat.log 2 (time m + 1)) +
            chainRand (rIn m) (d m) (kp m * q₀ m) 0 (levels m) := by
      rw [chainRand_eq_add_sum, chainRand_eq_add_sum]
      have := hr₀log m
      omega
    rw [hsplit]
    push_cast
    nlinarith [h1, h2]

/-- **The level-`0` randomness clause, weakened from `O(log₂log₂T)` to the displayed allowance.**

`exists_theorem26_chainIngredients_of_base` asks its level-`0` datum only for
`r₀ − log₂(T+1) ≤ cA₀·(displayed bracket)`, which is what the chain's own randomness clause is
stated against.  The *tight* short-PCP form `r₀ − log₂(T+1) = O(log₂log₂T)` — Theorem 2.5's regime,
which is what `exists_theorem26_basicVerifierData` delivers — implies it at every admissible `ε`,
by `theorem25LogLog_le_theorem26Bracket`.  This lemma is that implication, and it is the only place
the two forms meet. -/
theorem basicVerifierRandomness_bracket {T : ℕ → ℕ} {ε : ℕ → ℝ}
    (hε : Theorem26EpsilonAdmissible T ε) {r₀ : ℕ → ℕ} {cA₀ : ℕ}
    (h : ∀ᶠ m in Filter.atTop,
      ((r₀ m - Nat.log 2 (T m + 1) : ℕ) : ℝ) ≤ (cA₀ : ℝ) * (theorem25LogLog T m : ℝ)) :
    ∀ᶠ m in Filter.atTop,
      ((r₀ m - Nat.log 2 (T m + 1) : ℕ) : ℝ) ≤
        (cA₀ : ℝ) *
          (Real.rpow (theorem25Log T m : ℝ) (2 * ε m) +
            ((1 : ℝ) / ε m + Real.rpow (theorem25Log T m : ℝ) (ε m)) *
              (theorem25LogLog T m : ℝ)) := by
  filter_upwards [h] with m hm
  exact hm.trans (mul_le_mul_of_nonneg_left
    (theorem25LogLog_le_theorem26Bracket (hε m).1 (hε m).2.1) (Nat.cast_nonneg _))

/-- Supply the construction with the level-zero data and run its parameter choice. -/
theorem exists_theorem26_chainIngredients_of_basic
    (language : BinaryPairLanguageFamily) (time : ℕ → ℕ) (ε : ℕ → ℝ)
    (hε : Theorem26EpsilonAdmissible time ε) (δ s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hbasic : Theorem26BasicVerifierData language time δ) :
    Theorem26ChainIngredients language time ε δ s := by
  obtain ⟨cq₀, dq₀, cA₀, _, hbase⟩ := hbasic
  refine exists_theorem26_chainIngredients_of_baseData language time ε hε δ s hs0 hs1 cq₀ dq₀ cA₀ ?_
  intro cIn hcIn γ ρ hγ hγclass hρ
  obtain ⟨q₀, r₀, ℓ₀, h1, h2, h3, h4, h5, h6⟩ := hbase cIn hcIn γ ρ hγ hγclass hρ
  exact ⟨q₀, r₀, ℓ₀, h1, h2, h3, h4, basicVerifierRandomness_bracket hε h5, h6⟩

/-- Iterate composition at the chosen levels and weaken the final soundness to the target. -/
theorem exists_theorem26_positiveK_of_chain
    {language : BinaryPairLanguageFamily} {time : ℕ → ℕ} {ε : ℕ → ℝ} {δ s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hchain : Theorem26ChainIngredients language time ε δ s) :
    Theorem26PositiveEntries language time ε δ s := by
  obtain ⟨θ, ρ₀, levels, q₀, r₀, ℓ₀, ℓIn, rIn, d, cA, cq, cIn, hcA, hcq,
    hθ, hρ₀, hbase, hinner, hℓ₀, hin, hqpos, hrlog, hA, hq⟩ :=
    hchain
  refine ⟨fun m => chainRand (rIn m) (d m) (q₀ m) (r₀ m) (levels m),
    fun m => chainQuery (d m) (q₀ m) (levels m),
    fun m => chainProofLen (ℓIn m) (rIn m) (d m) (q₀ m) (r₀ m) (ℓ₀ m) (levels m),
    cA, cq, hcA, hcq, hqpos, ?_, ?_, hrlog, hA, hq, ?_⟩
  · intro m
    exact chainProofLen_pos (hℓ₀ m).1 (levels m)
  · intro m
    exact chainProofLen_le_pow_mul_chainQuery (hℓ₀ m).2 (hin m) (levels m)
  · intro n K hK
    have hγ := theorem26Gamma_spec hs0 hs1 (levels (n + K))
    obtain ⟨V, _⟩ :=
      iterate_composeRobustInhabited (γ := theorem26Gamma s (levels (n + K)))
        (ρ₀ := ρ₀ (n + K)) (θ := θ (n + K))
        (le_of_lt hγ.1) hγ.2.1 (hbase n K hK) (hinner (n + K))
        (levels (n + K)) le_rfl
    exact ⟨V.toRobustVerifierSpec.toSpec.weakenSoundness
      (theorem26_chain_soundness_le (levels (n + K)) hγ.2.2)⟩

/-- Add the empty implicit input and package the numerical bounds. -/
theorem exists_theorem26_of_positiveK
    {language : BinaryPairLanguageFamily} {time : ℕ → ℕ} {ε : ℕ → ℝ} {δ s : ℝ}
    (htime : ∀ m, 0 < time m) (hδ : 0 < δ) (hs : 0 < s)
    (hpositive : Theorem26PositiveEntries language time ε δ s) :
    ∃ (r q proofLen perQueryTimeBound decisionTimeBound : ℕ → ℕ)
      (timeBound : ℕ → ℕ → ℕ),
      Theorem26ParameterBounds time ε r q proofLen timeBound ∧
        VerifierSpecificationFamily language r q proofLen δ s
          perQueryTimeBound decisionTimeBound timeBound := by
  obtain ⟨r, q, proofLen, cA, cq, hcA, hcq, hqpos, hℓpos, hℓle, hrlog, hA, hq, hfam⟩ :=
    hpositive
  refine ⟨r, q, proofLen, (fun _ => 1), (fun _ => 1), (fun _ _ => 1),
    theorem26_parameterBounds_of_construction time ε r q proofLen cA cq hcA hcq
      htime hqpos hℓpos hℓle hrlog hA hq, ?_⟩
  intro n K
  refine ⟨?_, le_rfl, le_rfl⟩
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    exact theorem26_zero_entry_of_language language δ s hδ hs n (r (n + 0)) (proofLen (n + 0)) (q (n + 0))
      (hℓpos _)
  · exact hfam n K hK

end

end PCP.BGHSV05
