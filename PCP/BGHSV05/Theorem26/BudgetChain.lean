import PCP.BGHSV05.Theorem26.CircuitValueTransport

/-!
# The Stage-I composition chain at a general decision-complexity budget

`PCP.BGHSV05.Theorem26.Composition` runs Stage I of Theorem 3.3 of Ben-Sasson, Goldreich, Harsha,
Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding* (BGHSV04a),
over languages that arrive with a decision circuit inside the budget `decisionBudget cIn`
(`DecisionComplexityPresented cIn`), with a free per-level robustness retention factor `θ`.  Both
features are forced by the paper: Theorem 3.1's conclusion is *decision complexity*
`n^{1/m}·poly(log n, 1/δ)`, so the decision circuit may be a `polylog` factor larger than the query
complexity; and the Circuit-Value presentation of a language with a `B`-gate circuit costs the
factor `K/B` of proximity (`isFarFromLanguage_toCircuitValueInput_budget`), so the ingredient built
from the Main Construct returns robustness `(1-γ)·δ₂·K/B`, not `(1-γ)·δ₂`.

This module is the same chain at an arbitrary gate budget `B : ℕ → ℕ`.
`BudgetRobustVerifierSpec.ofPresented` maps the verifier specification
`PresentedRobustVerifierSpec` of `PCP.BGHSV05.Theorem26.Composition` into it at
`B = decisionBudget cIn`.

## Main definitions

* `DecisionPresentedWithin B V`: the verifier's own decision predicate is presented inside `B`.
* `BudgetRobustVerifierSpec B …`: `PresentedRobustVerifierSpec` at a general budget.
* `BudgetRobustInnerFamily B ℓIn rIn d θ γ ρ₀ levels`: the chain ingredient, with the per-level
  robustness retention factor `θ`.  The Main-Construct ingredient realizes `θ = (1-γ)·K/B(K)`.
  Like `PCP.BGHSV05.RobustInnerFamily` it is indexed by the composition level `i < levels` and asked
  for a witness only at the single proximity parameter `θ^i·ρ₀` that level uses.
* `composeBudgetRobustVerifierSpecs`, `iterate_composeBudgetRobust`: Lemma 7.3 and Stage I, with
  robustness `θ^i·ρ₀` after `i` levels.

The accounting consequences of `θ < 1-γ` are in `PCP.BGHSV05.Theorem26.BudgetAccounting`.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## The verifier's decision predicate, inside a budget -/

/-- **The verifier's decision predicate is presented inside the gate budget `B`.** -/
def DecisionPresentedWithin (B : ℕ → ℕ) {X : Type} {K proofLen queryCount : ℕ} {Rand : Type}
    [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K 1} {δ s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s) : Prop :=
  CircuitPresentedWithin B (X × Rand) queryCount (PCP.BGHSV04.compositionInnerLang V)

/-- A linear decision presentation is a budgeted one. -/
theorem DecisionPresented.toWithin {c : ℕ} {X : Type} {K proofLen queryCount : ℕ} {Rand : Type}
    [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K 1} {δ s : ℝ}
    {V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s} (h : DecisionPresented c V) :
    DecisionPresentedWithin (fun K => c * K) V := h

/-- Relabelling the randomness does not disturb a budgeted decision presentation. -/
theorem DecisionPresentedWithin.reindexRand {B : ℕ → ℕ} {X : Type} {K proofLen queryCount : ℕ}
    {Rand Rand' : Type} [Fintype Rand] [Fintype Rand']
    {L : PCP.BGHSV04.PairLanguage X K 1} {δ s : ℝ}
    {V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s}
    (h : DecisionPresentedWithin B V) (e : Rand' ≃ Rand) :
    DecisionPresentedWithin B (V.reindexRand e) :=
  h.comp fun p : X × Rand' => (p.1, e p.2)

/-- **The composed verifier's budgeted decision presentation is the inner verifier's.** -/
theorem DecisionPresentedWithin.composed {B : ℕ → ℕ} {X : Type} {K proofLen₁ q₁ : ℕ} {Rand₁ : Type}
    [Fintype Rand₁] [Nonempty Rand₁] {L : PCP.BGHSV04.PairLanguage X K 1} {δ₁ s₁ : ℝ}
    {Vout : PCP.BGHSV04.PCPPVerifier X K proofLen₁ 1 q₁ Rand₁ L δ₁ s₁}
    {ρ : ℝ} {hrobust : Vout.RobustSoundnessProb ρ s₁}
    {proofLen₂ q₂ : ℕ} {Rand₂ : Type} [Fintype Rand₂] {δ₂ s₂ : ℝ}
    {V2 : PCP.BGHSV04.PCPPVerifier (X × Rand₁) q₁ proofLen₂ 1 q₂ Rand₂
      (PCP.BGHSV04.compositionInnerLang Vout) δ₂ s₂}
    {hδ₂ : δ₂ ≤ ρ} {hs₂0 : 0 ≤ s₂} {hs₂1 : s₂ ≤ 1}
    (h : DecisionPresentedWithin B V2) :
    DecisionPresentedWithin B (PCP.BGHSV04.composedPCPPVerifier Vout hrobust V2 hδ₂ hs₂0 hs₂1) :=
  h.comp fun p : X × (Rand₁ × Rand₂) => ((p.1, p.2.1), p.2.2)

/-! ## Robust verifier specifications with a budgeted decision circuit -/

/-- A robust verifier specification together with a decision circuit for its own local predicate
**inside the gate budget `B`**. -/
structure BudgetRobustVerifierSpec (B : ℕ → ℕ) (X : Type) (K proofLen queryCount : ℕ)
    (Rand : Type) [Fintype Rand] (L : PCP.BGHSV04.PairLanguage X K 1) (δ s ρ : ℝ)
    (perQueryTimeBound decisionTimeBound : ℕ)
    extends RobustVerifierSpec X K proofLen 1 queryCount Rand L δ s ρ
      perQueryTimeBound decisionTimeBound where
  /-- The verifier's local decision predicate is decided by circuits inside the budget `B`. -/
  decisionPresented : DecisionPresentedWithin B toSpec.toPCPPVerifier

/-- A `PresentedRobustVerifierSpec` (decision circuit inside `decisionBudget cIn`) viewed as a
`BudgetRobustVerifierSpec` at the budget `B = decisionBudget cIn`. -/
def BudgetRobustVerifierSpec.ofPresented {cIn : ℕ} {X : Type} {K proofLen queryCount : ℕ}
    {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K 1} {δ s ρ : ℝ} {perQ dec : ℕ}
    (V : PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ s ρ perQ dec) :
    BudgetRobustVerifierSpec (decisionBudget cIn) X K proofLen queryCount Rand L δ s ρ perQ dec where
  toRobustVerifierSpec := V.toRobustVerifierSpec
  decisionPresented := V.decisionPresented

/-! ## The chain ingredient -/

/-- **The Stage-I ingredient at a general budget and a general robustness retention factor.**

`PCP.BGHSV05.RobustInnerFamily` with the budget `decisionBudget cIn` replaced by an arbitrary `B`:

* the language is only assumed to arrive with a decision circuit inside `B`; at
  `B = decisionBudget cIn` this is the `poly(log n)` slack Theorem 3.1's *decision complexity*
  conclusion permits;
* the returned robustness is `θ·δ₂`.  The Main-Construct ingredient cannot return `(1-γ)·δ₂`:
  presenting the language as Circuit Value at gate budget `B(K)` moves the proximity parameter to
  `δ₂·K/B(K)` (`isFarFromLanguage_toCircuitValueInput_budget`), and
  `exists_restrict_presentedRobustVerifierSpec` transports the robustness *verbatim*, so what comes
  back is `(1-γ)·δ₂·K/B(K)`.  Pinning `θ` at `1-γ` would amount to assuming `B(K) = K`.

Like `PCP.BGHSV05.RobustInnerFamily`, this is indexed by the composition level rather than by a
proximity interval `[δmin, δmax]`: `ℓIn i`, `rIn i` and `d i` may depend on the level, and the
witness is required only at the single value `θ^i·ρ₀` that `iterate_composeBudgetRobust` hands the
ingredient at level `i`.  Holding them fixed across an interval of `δ₂` is not possible, since the
Main Construct's Lemma 2.11 walk length carries a `1/δ²`; see the `RobustInnerFamily` docstring. -/
def BudgetRobustInnerFamily (B : ℕ → ℕ) (ℓIn rIn d : ℕ → ℕ → ℕ) (θ γ ρ₀ : ℝ) (levels : ℕ) : Prop :=
  ∀ i : ℕ, i < levels →
    ∀ (bound : ℕ) (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
      CircuitPresentedWithin B X' bound L' →
        Nonempty (BudgetRobustVerifierSpec B X' bound (ℓIn i bound) (d i bound)
          (Fin (2 ^ rIn i bound)) L' (θ ^ i * ρ₀) γ (θ ^ (i + 1) * ρ₀) 1 1)

/-- The budgeted sibling of `exists_robustInnerFamily_of_levelParams`: a per-level, per-size
existential builds the family, because the level pins the proximity parameter. -/
theorem exists_budgetRobustInnerFamily_of_levelParams {B : ℕ → ℕ} {levels : ℕ} {θ γ ρ₀ : ℝ}
    (h : ∀ i : ℕ, i < levels → ∀ bound : ℕ,
      ∃ pl qc r : ℕ, ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
        CircuitPresentedWithin B X' bound L' →
          Nonempty (BudgetRobustVerifierSpec B X' bound pl qc (Fin (2 ^ r)) L'
            (θ ^ i * ρ₀) γ (θ ^ (i + 1) * ρ₀) 1 1)) :
    ∃ ℓIn rIn d : ℕ → ℕ → ℕ, BudgetRobustInnerFamily B ℓIn rIn d θ γ ρ₀ levels := by
  classical
  have h' : ∀ i bound : ℕ, ∃ pl qc r : ℕ, i < levels →
      ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
        CircuitPresentedWithin B X' bound L' →
          Nonempty (BudgetRobustVerifierSpec B X' bound pl qc (Fin (2 ^ r)) L'
            (θ ^ i * ρ₀) γ (θ ^ (i + 1) * ρ₀) 1 1) := by
    intro i bound
    by_cases hi : i < levels
    · obtain ⟨pl, qc, r, hspec⟩ := h i hi bound
      exact ⟨pl, qc, r, fun _ => hspec⟩
    · exact ⟨0, 0, 0, fun hlt => absurd hlt hi⟩
  choose pl qc r hspec using h'
  exact ⟨pl, r, qc, fun i hi bound => hspec i bound hi⟩

/-- Forgetting robustness and the decision circuit turns the budgeted ingredient into the
restricted form of `PCP.BGHSV04.HasPCPPVerifierOfSize`, as
`hasPCPPVerifierOfSize_of_robustInnerFamily` does for `RobustInnerFamily`. -/
theorem hasPCPPVerifierOfSize_of_budgetRobustInnerFamily {B : ℕ → ℕ} {ℓIn rIn d : ℕ → ℕ → ℕ}
    {θ γ ρ₀ : ℝ} {levels : ℕ} (h : BudgetRobustInnerFamily B ℓIn rIn d θ γ ρ₀ levels)
    (i : ℕ) (hi : i < levels) (bound : ℕ) :
    ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
      CircuitPresentedWithin B X' bound L' →
        ∃ (Rand : Type) (_ : Fintype Rand),
          Nonempty (PCP.BGHSV04.PCPPVerifier X' bound (ℓIn i bound) 1 (d i bound) Rand L'
            (θ ^ i * ρ₀) γ) := by
  intro X' L' hpres
  obtain ⟨V⟩ := h i hi bound X' L' hpres
  exact ⟨Fin (2 ^ rIn i bound), inferInstance, ⟨V.toSpec.toPCPPVerifier⟩⟩

/-! ## Lemma 7.3 at a general budget -/

/-- **Lemma 7.3**, carrying a decision circuit inside a general budget `B`:
`composeRobustVerifierSpecs` with the budget `decisionBudget cIn` replaced by `B`.  The composed
robustness is again the inner verifier's `ρ₂`. -/
theorem composeBudgetRobustVerifierSpecs {B : ℕ → ℕ} {X : Type} {K proofLen₁ q₁ r₁ : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} {δ₁ s₁ ρ₁ : ℝ} {perQ₁ dec₁ : ℕ}
    (Vout : BudgetRobustVerifierSpec B X K proofLen₁ q₁ (Fin (2 ^ r₁)) L δ₁ s₁ ρ₁ perQ₁ dec₁)
    {proofLen₂ q₂ r₂ perQ₂ dec₂ : ℕ} {δ₂ s₂ ρ₂ : ℝ}
    (hVin : ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' q₁ 1),
      CircuitPresentedWithin B X' q₁ L' →
        Nonempty (BudgetRobustVerifierSpec B X' q₁ proofLen₂ q₂ (Fin (2 ^ r₂)) L' δ₂ s₂ ρ₂
          perQ₂ dec₂))
    (hδ₂ : δ₂ ≤ ρ₁) (hs₂0 : 0 ≤ s₂) (hs₂1 : s₂ ≤ 1) :
    Nonempty (BudgetRobustVerifierSpec B X K (proofLen₁ + 2 ^ r₁ * proofLen₂) q₂
      (Fin (2 ^ (r₁ + r₂))) L δ₁ (s₁ + s₂) ρ₂ (perQ₁ + perQ₂) (dec₁ + dec₂)) := by
  classical
  have : Nonempty (Fin (2 ^ r₁)) := ⟨⟨0, Nat.two_pow_pos r₁⟩⟩
  obtain ⟨V2⟩ := hVin (X × Fin (2 ^ r₁))
    (PCP.BGHSV04.compositionInnerLang Vout.toSpec.toPCPPVerifier) Vout.decisionPresented
  have hrob := PCP.BGHSV04.composedPCPPVerifier_robustSoundnessProb
    Vout.toSpec.toPCPPVerifier Vout.robust V2.toSpec.toPCPPVerifier hδ₂ hs₂0 hs₂1 V2.robust
  let e : Fin (2 ^ (r₁ + r₂)) ≃ Fin (2 ^ r₁) × Fin (2 ^ r₂) :=
    (finCongr (pow_add 2 r₁ r₂)).trans finProdFinEquiv.symm
  have hdec : DecisionPresentedWithin B
      ((PCP.BGHSV04.composedPCPPVerifier Vout.toSpec.toPCPPVerifier Vout.robust
        V2.toSpec.toPCPPVerifier hδ₂ hs₂0 hs₂1).reindexRand e) :=
    (DecisionPresentedWithin.composed V2.decisionPresented).reindexRand e
  have hres : Nonempty (BudgetRobustVerifierSpec B X K
      (proofLen₁ + Fintype.card (Fin (2 ^ r₁)) * proofLen₂) q₂
      (Fin (2 ^ (r₁ + r₂))) L δ₁ (s₁ + s₂) ρ₂ (perQ₁ + perQ₂) (dec₁ + dec₂)) :=
    ⟨⟨⟨⟨(PCP.BGHSV04.composedPCPPVerifier Vout.toSpec.toPCPPVerifier Vout.robust
          V2.toSpec.toPCPPVerifier hδ₂ hs₂0 hs₂1).reindexRand e⟩,
      PCP.BGHSV04.PCPPVerifier.reindexRand_robustSoundnessProb _ e hrob⟩, hdec⟩⟩
  simpa using hres

/-! ## Stage I at a general retention factor -/

/-- Every proximity parameter the chain hands its ingredient stays under the ingredient's cap. -/
theorem pow_theta_mul_le_cap {θ ρ₀ δmax : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hρ₀0 : 0 ≤ ρ₀)
    (hcap : ρ₀ ≤ δmax) (i : ℕ) : θ ^ i * ρ₀ ≤ δmax := by
  have hpowle : θ ^ i ≤ 1 := pow_le_one₀ hθ0 hθ1
  nlinarith

/-- The chain's proximity floor is monotone in the level. -/
theorem pow_theta_mul_le_of_le {θ ρ₀ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hρ₀0 : 0 ≤ ρ₀)
    {i levels : ℕ} (hle : i ≤ levels) : θ ^ levels * ρ₀ ≤ θ ^ i * ρ₀ :=
  mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ0 hθ1 hle) hρ₀0

/-- **Stage I of BGHSV04a Theorem 3.3 at a general budget.**

`iterate_composeRobust` is the case `B = decisionBudget cIn`.  The robustness after `i` levels is
`θ^i·ρ₀`, so the chain needs the ingredient at the `levels` proximity values `θ^i·ρ₀`.  When the
ingredient is the Main Construct applied to a Circuit-Value presentation inside the budget `B`,
`θ = (1-γ)·K/B(K)`; see `PCP.BGHSV05.Theorem26.BudgetAccounting` for what `θ < 1-γ` costs the
proximity floor. -/
theorem iterate_composeBudgetRobust {B : ℕ → ℕ} {X : Type} {K q₀ r₀ ℓ₀ : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} {δ s₀ ρ₀ θ γ : ℝ} {ℓIn rIn d : ℕ → ℕ → ℕ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hbase : Nonempty (BudgetRobustVerifierSpec B X K ℓ₀ q₀ (Fin (2 ^ r₀)) L δ s₀ ρ₀ 1 1))
    {levels : ℕ} (hinner : BudgetRobustInnerFamily B ℓIn rIn d θ γ ρ₀ levels) :
    ∀ i : ℕ, i ≤ levels →
      Nonempty (BudgetRobustVerifierSpec B X K (chainProofLen ℓIn rIn d q₀ r₀ ℓ₀ i)
        (chainQuery d q₀ i) (Fin (2 ^ chainRand rIn d q₀ r₀ i)) L δ (s₀ + i * γ)
        (θ ^ i * ρ₀) (i + 1) (i + 1)) := by
  intro i
  induction i with
  | zero =>
      intro _
      have h0 : s₀ + ((0 : ℕ) : ℝ) * γ = s₀ := by norm_num
      have h1 : θ ^ (0 : ℕ) * ρ₀ = ρ₀ := by norm_num
      rw [chainProofLen_zero, chainQuery_zero, chainRand_zero, h0, h1]
      exact hbase
  | succ i ih =>
      intro hle
      obtain ⟨V⟩ := ih (Nat.le_of_succ_le hle)
      have hcomp := composeBudgetRobustVerifierSpecs (r₂ := rIn i (chainQuery d q₀ i)) V
        (hinner i hle (chainQuery d q₀ i))
        (le_refl (θ ^ i * ρ₀)) hγ0 hγ1
      have hs : s₀ + ((i : ℝ) + 1) * γ = s₀ + (i : ℝ) * γ + γ := by ring
      rw [chainProofLen_succ, chainQuery_succ, chainRand_succ]
      push_cast
      rw [hs]
      exact hcomp

/-! ## Normalizing the gate budget -/

/-- **The canonical gate budget at a general `B`.** The general-budget analogue of
`exists_canonicalPad`: padding with trailing dummy gates (`PCP.BGHSV05.Circuit.Pad`) normalizes
an arbitrary in-budget presentation to the single value `B K`, which is what lets the ingredient's
proof length, query count and randomness depend on `K` alone. -/
theorem exists_canonicalPad_within {B : ℕ → ℕ} {X' : Type} {K : ℕ}
    {L' : PCP.BGHSV04.PairLanguage X' K 1} (hK : 0 < K) (h : CircuitPresentedWithin B X' K L') :
    ∃ pad : ℕ, K + pad = B K ∧ Nonempty (CircuitPresentation X' K (K + pad) L') := by
  obtain ⟨gates, hKg, hgB, ⟨P⟩⟩ := h
  refine ⟨B K - K, by omega, ?_⟩
  exact ⟨P.padGates hK (by omega)⟩

end

end
end PCP.BGHSV05
