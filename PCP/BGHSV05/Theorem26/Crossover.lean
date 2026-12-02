import PCP.BGHSV05.MainConstruct.Ingredient

/-!
# The small-`bound` crossover of Theorem 2.6's chain ingredient

`PCP.BGHSV05.RobustInnerFamily` asks for a robust chain ingredient at every statement size
`bound`. The Main Construct serves only the large ones: `exists_mainConstruct_levelParams`
carries Theorem 3.1's size hypothesis

`(c₀·decisionBudget cIn bound)^{1/m} ≥ m^{c·m}/(γ·δ₂/c₀)^4`,

and `generalMainConstruct_size_hypothesis_false_of_small` refutes it once `bound` drops below
`(γδ)^{-4}`. Below the crossover the family falls back on the read-everything verifier
`exists_readAll_presentedRobustVerifierSpec`, which reduces no queries and is therefore usable only
as the chain's terminal ingredient.

This file assembles that switch. The four sections below explain the points it depends on.
"BGHSV04a" is *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*, formalized in
`PCP.BGHSV04`.

## 1. The read-everything fallback needs inhabited fibers

`exists_readAll_presentedRobustVerifierSpec` carries `hne : ∀ x, ∃ y', L' x y'`, which
`RobustInnerFamily`'s hypothesis (a decision-circuit presentation) does not supply. The side
condition is necessary: `not_robustSoundnessProb_of_acceptLocal_empty` below shows that any
verifier whose local accepting sets are empty fails robust soundness at every `ρ ≥ 0` and every
soundness error `< 1`, because `PCP.RobustLTC.distanceToCode` is totalized to `0` on the empty
code. In particular `readAll_not_robustSoundnessProb_of_emptyLanguage` refutes the read-everything
ingredient at the always-false language, so `hne` cannot be dropped from
`exists_readAll_presentedRobustVerifierSpec`.

This file does not show that some language with an empty fiber is presented inside
`decisionBudget cIn` (no constant-false `CircuitPresentation` is constructed), so the refutation is
not a formal counterexample to `RobustInnerFamily` itself. What the crossover uses is the weaker
fact: the decision-circuit hypothesis of `RobustInnerFamily` says nothing about fibers, so the
read-everything ingredient cannot be applied under it, and the property has to be carried instead.

## 2. Inhabited fibers are an invariant of the chain

The property is carried along the chain in the same way as the decision circuit.
`InhabitedRobustInnerFamily` asks the ingredient for a language with inhabited fibers and returns a
verifier whose own local decision language has inhabited fibers, and `composeRobustInhabited`
shows that one composition preserves this (the composed local predicate is the inner one). So at
level `i+1` the hypothesis is discharged by the conclusion at level `i`, exactly as for
`PresentedRobustVerifierSpec.decisionPresented`; `iterate_composeRobustInhabited` carries both. The
property is proved for the Main Construct's own verifier (section 3) and propagated from there.

## 3. Where the Main Construct's own `hlocal` comes from

`exists_mainConstruct_levelParams_inhabited` restates `exists_mainConstruct_levelParams` with the
extra conjunct `LangInhabited (compositionInnerLang V)`. That fact is Lemma 2.11's `hlocal`, proved
at the carrier (`PCP.BGHSV04.bundledPhysicalGeneralBalanced_acceptingBaseCandidates_nonempty`,
`PCP.BGHSV04.exactWeightedMixed_acceptLocal_nonempty_of_base`,
`PCP.BGHSV04.exactWeightedBinaryQueryVerifier_acceptLocal_nonempty`,
`PCP.BGHSV05.binaryPCPPVerifier_reencodedProofSymbols_acceptLocal_nonempty`), and carried through
the construction of `exists_generalMainConstructFixedPresented` and the steps after it:

1. `PCP.BGHSV05.hitterRepeat_langInhabited` carries it across Lemma 2.11's error reduction, so
   `exists_generalMainConstructFixedCarrierPresented` and
   `exists_generalMainConstructFixedPresented` state it;
2. `exists_restrict_budgetVerifier_inhabited` and `exists_repRestrict_budgetVerifier_inhabited`
   carry it across the canonical Circuit-Value pad and the repetition read-back; both only relabel
   the explicit input or the queries, so the local accepting sets are the same sets;
3. `exists_padRandToPowTwo_presented_uniform_inhabited` carries it across the randomness padding,
   whose local predicate is the original one read at `padMap`;
4. `exists_mainConstruct_levelParams_capped` states the result at the level datum.

The generic statement "every robustly sound spec has inhabited local accepting sets" is false: an
empty accepting set at a single random string costs only `1/|Rand|` of the robust-soundness event,
which a constant soundness error `γ` absorbs. Nonemptiness is a property of the constructed
verifier, and it is proved there.

## 4. The query bound through the same steps

The same chain of lemmas keeps BGHSV04a Theorem 3.1's query-complexity conclusion
`q^m < Cst^m·(2^m·(5·(3N+19)))` (`mainConstructLevelQueryCap`), which
`exists_mainConstruct_budgetChainLevel` does not record. Neither post-Main-Construct step costs
anything: the repetition code is exactly distance-preserving (`dvd_decisionBudget`) and reads the
query count back unchanged, and the randomness padding multiplies the randomness carrier, not the
query count. So `exists_crossover_inhabitedRobustInnerFamily` records a bound on `d i bound` at
every level and statement size: `mainConstructLevelQueryCap` above the crossover, `bound` itself
below it (`crossoverBranch_query_le`).
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## The read-everything fallback needs inhabited fibers -/

/-- `PCP.RobustLTC.distanceToCode` is totalized to `0` on the empty code. -/
theorem distanceToCode_eq_zero_of_empty {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
    [DecidableEq Index] [DecidableEq Alphabet]
    {C : Set (RobustLTC.Word Index Alphabet)} (hC : ∀ c, c ∉ C)
    (r : RobustLTC.Word Index Alphabet) : RobustLTC.distanceToCode C r = 0 := by
  classical
  unfold RobustLTC.distanceToCode
  dsimp
  split
  · next hne =>
      obtain ⟨c, hc⟩ := hne
      exact absurd (Finset.mem_filter.mp hc).2 (hC c)
  · rfl

/-- **A verifier with empty local accepting sets is never robustly sound.**

If at the explicit input `x` no local view is accepted, the distance to acceptance is the totalized
`0` at every random string, so the `ρ`-closeness event has probability `1`. This is why
`PCP.BGHSV05.exists_readAll_presentedRobustVerifierSpec`'s `hne` cannot be dropped, and it is
insensitive to `ρ`: the refutation holds at every `ρ ≥ 0`. -/
theorem not_robustSoundnessProb_of_acceptLocal_empty {X : Type} {K proofLen answerBits queryCount : ℕ}
    {Rand : Type} [Fintype Rand] [Nonempty Rand]
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s ρ : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (x : X) (y : PCP.BGHSV04.ImplicitInput K answerBits)
    (hfar : PCP.BGHSV04.IsFarFromLanguage L x y δ)
    (hempty : ∀ (R : Rand) w, ¬ V.toQueryVerifier.acceptLocal x R w)
    (hρ : 0 ≤ ρ) (hs : s < 1) : ¬ V.RobustSoundnessProb ρ s := by
  classical
  intro hrob
  set π : Fin proofLen → Fin (2 ^ answerBits) :=
    fun _ => ⟨0, Nat.two_pow_pos answerBits⟩ with hπ
  have hzero : ∀ R : Rand, V.localDistToAccept x (PCP.BGHSV04.combineProof y π) R ≤ ρ := by
    intro R
    have h0 : V.localDistToAccept x (PCP.BGHSV04.combineProof y π) R = 0 :=
      distanceToCode_eq_zero_of_empty (fun c hc => hempty R c hc) _
    rw [h0]
    exact hρ
  have hone : (1 : ℝ) ≤
      Probability.eventProb (fun R : Rand => V.localDistToAccept x (PCP.BGHSV04.combineProof y π) R ≤ ρ) := by
    have hconst : Probability.eventProb (fun _ : Rand => True) = 1 := by
      rw [Probability.eventProb_const]
      simp [Probability.propIndicator]
    rw [← hconst]
    exact Probability.eventProb_mono fun R _ => hzero R
  have := hone.trans (hrob x y hfar π)
  linarith

/-- **The read-everything ingredient is refuted at the always-false language.**

Every implicit input is vacuously `δ`-far from a language with empty fibers, and the
read-everything verifier's local accepting set is that fiber, so the refutation above applies.
Hence the hypothesis `hne` of `PCP.BGHSV05.exists_readAll_presentedRobustVerifierSpec` cannot be
dropped, and the read-everything verifier cannot serve `PCP.BGHSV05.RobustInnerFamily`, whose only
hypothesis on the language is a decision circuit, without an inhabitedness hypothesis alongside
it. -/
theorem readAll_not_robustSoundnessProb_of_emptyLanguage (X : Type) [Nonempty X]
    (K proofLen : ℕ) (δ s ρ : ℝ) (hδ : 0 < δ) (hs0 : 0 ≤ s) (hρ : 0 ≤ ρ) (hs1 : s < 1) :
    ¬ (readAllPCPPVerifier X K proofLen 1 (fun _ _ => False) δ s hδ hs0).RobustSoundnessProb ρ s := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  refine not_robustSoundnessProb_of_acceptLocal_empty
    (readAllPCPPVerifier X K proofLen 1 (fun _ _ => False) δ s hδ hs0) x
    (fun _ => ⟨0, Nat.two_pow_pos 1⟩) (fun y' hy' => hy'.elim) ?_ hρ hs1
  intro R w hw
  exact hw

/-! ## Weakening a presented robust specification

Both weakenings leave the underlying query verifier alone, so the decision circuit rides through
unchanged. -/

/-- Lowering the robustness parameter of a presented robust verifier specification. -/
def PresentedRobustVerifierSpec.weakenRobustness {cIn : ℕ} {X : Type} {K proofLen queryCount : ℕ}
    {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K 1} {δ s ρ ρ' : ℝ} {perQ dec : ℕ}
    (V : PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ s ρ perQ dec)
    (h : ρ' ≤ ρ) :
    PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ s ρ' perQ dec where
  toRobustVerifierSpec := V.toRobustVerifierSpec.weakenRobustness h
  decisionPresented := V.decisionPresented

/-- Raising the soundness error of a presented robust verifier specification. -/
def PresentedRobustVerifierSpec.weakenSoundnessError {cIn : ℕ} {X : Type}
    {K proofLen queryCount : ℕ} {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K 1}
    {δ s s' ρ : ℝ} {perQ dec perQ' dec' : ℕ}
    (V : PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ s ρ perQ dec)
    (h : s ≤ s') :
    PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ s' ρ perQ' dec' where
  toRobustVerifierSpec := V.toRobustVerifierSpec.weakenSoundnessError h
  decisionPresented := V.decisionPresented

/-- Neither weakening changes the verifier's own decision language. -/
@[simp] theorem weakenRobustness_compositionInnerLang {cIn : ℕ} {X : Type}
    {K proofLen queryCount : ℕ} {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K 1}
    {δ s ρ ρ' : ℝ} {perQ dec : ℕ}
    (V : PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ s ρ perQ dec)
    (h : ρ' ≤ ρ) :
    PCP.BGHSV04.compositionInnerLang (V.weakenRobustness h).toSpec.toPCPPVerifier =
      PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier := rfl

@[simp] theorem weakenSoundnessError_compositionInnerLang {cIn : ℕ} {X : Type}
    {K proofLen queryCount : ℕ} {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K 1}
    {δ s s' ρ : ℝ} {perQ dec perQ' dec' : ℕ}
    (V : PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ s ρ perQ dec)
    (h : s ≤ s') :
    PCP.BGHSV04.compositionInnerLang
        (V.weakenSoundnessError (perQ' := perQ') (dec' := dec') h).toSpec.toPCPPVerifier =
      PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier := rfl

/-! ## The terminal ingredient at the level shape -/

/-- One Main-Construct level retains at most the factor `1-γ`.

`mainConstructRetention c₀ γ = κ·(1-γ)/c₀` with `κ ≤ 1` and `c₀ ≥ 1`. This is the inequality that
lets the read-everything fallback — whose robustness is `(1-γ)·δ₂` — be presented at the chain's
own retention `θ·δ₂`. -/
theorem mainConstructRetention_le_one_sub {c₀ : ℕ} {γ : ℝ} (hc₀ : 0 < c₀) (hγ1 : γ ≤ 1) :
    mainConstructRetention c₀ γ ≤ 1 - γ := by
  have hc₀R : (1 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hc₀
  have hκ0 : 0 < PCP.BGHSV04.spielmanRobustFactorLowerBound := PCP.BGHSV04.spielmanRobustFactorLowerBound_pos
  have hκ1 : PCP.BGHSV04.spielmanRobustFactorLowerBound ≤ 1 := PCP.BGHSV04.spielmanRobustFactorLowerBound_le_one
  rw [mainConstructRetention, div_le_iff₀ (by linarith)]
  nlinarith

/-- **The read-everything ingredient at exactly the level datum the chain uses.**

Its query count is the statement size `bound`: it reduces nothing, so it can only be the chain's
terminal level. Its robustness `(1-γ)·δ₂` is lowered to the `θ·δ₂` the chain records
(`mainConstructRetention_le_one_sub`) and its soundness error `γ` is raised to the `2·γ` the
Main-Construct levels carry, so that the two cases of the crossover deliver the same level
datum.

The `hne` hypothesis is discharged inductively by `iterate_composeRobustInhabited`, whose level-`i`
conclusion supplies the level-`(i+1)` hypothesis; `readAll_not_robustSoundnessProb_of_emptyLanguage`
shows it cannot be dropped. -/
theorem exists_readAll_levelSpec {cIn : ℕ} {θ ρ₀ γ : ℝ} (i bound : ℕ)
    (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1)
    (hpres : DecisionComplexityPresented cIn X' bound L')
    (hne : LangInhabited L') (hγ0 : 0 < γ) (hδ0 : 0 < θ ^ i * ρ₀)
    (hθ : θ ≤ 1 - γ) :
    ∃ V : PresentedRobustVerifierSpec cIn X' bound 0 bound (Fin (2 ^ 0)) L'
        (θ ^ i * ρ₀) (2 * γ) (θ ^ (i + 1) * ρ₀) 1 1,
      LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  classical
  have hlt : (1 - γ) * (θ ^ i * ρ₀) < θ ^ i * ρ₀ := by nlinarith
  have hrob : (readAllPCPPVerifier X' bound 0 1 L' (θ ^ i * ρ₀) γ hδ0 hγ0.le).RobustSoundnessProb
      ((1 - γ) * (θ ^ i * ρ₀)) γ := fun x y hfar π =>
    (readAllPCPPVerifier_robustSoundnessProb X' bound 0 1 L' (θ ^ i * ρ₀) γ
      ((1 - γ) * (θ ^ i * ρ₀)) hδ0 hγ0.le hne hlt x y hfar π).trans hγ0.le
  let V0 : PresentedRobustVerifierSpec cIn X' bound 0 bound (Fin (2 ^ 0)) L'
      (θ ^ i * ρ₀) γ ((1 - γ) * (θ ^ i * ρ₀)) 1 1 :=
    ⟨⟨⟨readAllPCPPVerifier X' bound 0 1 L' (θ ^ i * ρ₀) γ hδ0 hγ0.le⟩, hrob⟩,
      readAll_decisionPresented (decisionBudget cIn) X' bound 0 L' (θ ^ i * ρ₀) γ hδ0 hγ0.le hpres⟩
  have hs : γ ≤ 2 * γ := by linarith
  have hρ : θ ^ (i + 1) * ρ₀ ≤ (1 - γ) * (θ ^ i * ρ₀) := by
    have : θ ^ (i + 1) * ρ₀ = (θ ^ i * ρ₀) * θ := by ring
    nlinarith
  exact ⟨(V0.weakenSoundnessError (perQ' := 1) (dec' := 1) hs).weakenRobustness hρ,
    fun p => hne p.1⟩

/-! ## The chain ingredient with inhabited fibers

The level-indexed sibling of `PCP.BGHSV05.RobustInnerFamily`, carrying the invariant the terminal
ingredient needs. -/

/-- **The chain ingredient, with inhabited local accepting sets carried across levels.**

Compared with `PCP.BGHSV05.RobustInnerFamily` this asks for one extra property of the language it
is applied to (`LangInhabited L'`) and delivers one extra property of the verifier it produces
(`LangInhabited` of that verifier's own decision language). Because the chain applies the ingredient
at level `i+1` to exactly the level-`i` verifier's decision language, the extra hypothesis is
discharged by the extra conclusion; `iterate_composeRobustInhabited` below is that induction. This
is the same self-propagating shape as `PresentedRobustVerifierSpec.decisionPresented`. -/
def InhabitedRobustInnerFamily (cIn : ℕ) (ℓIn rIn d : ℕ → ℕ → ℕ) (θ γ ρ₀ : ℝ) (levels : ℕ) : Prop :=
  ∀ i : ℕ, i < levels → ∀ (bound : ℕ) (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
    DecisionComplexityPresented cIn X' bound L' → LangInhabited L' →
      ∃ V : PresentedRobustVerifierSpec cIn X' bound (ℓIn i bound) (d i bound)
        (Fin (2 ^ rIn i bound)) L' (θ ^ i * ρ₀) γ (θ ^ (i + 1) * ρ₀) 1 1,
        LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier)

/-- A per-level, per-size existential is enough to build the inhabited family; the sibling of
`PCP.BGHSV05.exists_robustInnerFamily_of_levelParams`. -/
theorem exists_inhabitedRobustInnerFamily_of_levelParams {cIn levels : ℕ} {θ γ ρ₀ : ℝ}
    (h : ∀ i : ℕ, i < levels → ∀ bound : ℕ,
      ∃ pl qc r : ℕ, ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
        DecisionComplexityPresented cIn X' bound L' → LangInhabited L' →
          ∃ V : PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
            (θ ^ i * ρ₀) γ (θ ^ (i + 1) * ρ₀) 1 1,
            LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier)) :
    ∃ ℓIn rIn d : ℕ → ℕ → ℕ, InhabitedRobustInnerFamily cIn ℓIn rIn d θ γ ρ₀ levels := by
  classical
  have h' : ∀ i bound : ℕ, ∃ pl qc r : ℕ, i < levels →
      ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
        DecisionComplexityPresented cIn X' bound L' → LangInhabited L' →
          ∃ V : PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
            (θ ^ i * ρ₀) γ (θ ^ (i + 1) * ρ₀) 1 1,
            LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
    intro i bound
    by_cases hi : i < levels
    · obtain ⟨pl, qc, r, hspec⟩ := h i hi bound
      exact ⟨pl, qc, r, fun _ => hspec⟩
    · exact ⟨0, 0, 0, fun hlt => absurd hlt hi⟩
  choose pl qc r hspec using h'
  exact ⟨pl, r, qc, fun i hi bound => hspec i bound hi⟩

/-! ## One composition, with the invariant -/

/-- **Lemma 7.3 with the inhabitedness invariant carried.**

The composed verifier's local decision predicate *is* the inner verifier's
(`PCP.BGHSV04.composedPCPPVerifier_localDistToAccept` records the same identity for the distance),
so the conclusion follows from the inner ingredient's own conclusion. Everything else is
`PCP.BGHSV05.composeRobustVerifierSpecs`'s proof, repeated here only because that theorem hides its
verifier behind `Nonempty`. -/
theorem composeRobustInhabited {cIn : ℕ} {X : Type} {K proofLen₁ q₁ r₁ : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} {δ₁ s₁ ρ₁ : ℝ} {perQ₁ dec₁ : ℕ}
    (Vout : PresentedRobustVerifierSpec cIn X K proofLen₁ q₁ (Fin (2 ^ r₁)) L δ₁ s₁ ρ₁ perQ₁ dec₁)
    (houtNe : LangInhabited (PCP.BGHSV04.compositionInnerLang Vout.toSpec.toPCPPVerifier))
    {proofLen₂ q₂ r₂ perQ₂ dec₂ : ℕ} {δ₂ s₂ ρ₂ : ℝ}
    (hVin : ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' q₁ 1),
      DecisionComplexityPresented cIn X' q₁ L' → LangInhabited L' →
        ∃ V : PresentedRobustVerifierSpec cIn X' q₁ proofLen₂ q₂ (Fin (2 ^ r₂)) L' δ₂ s₂ ρ₂
          perQ₂ dec₂, LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier))
    (hδ₂ : δ₂ ≤ ρ₁) (hs₂0 : 0 ≤ s₂) (hs₂1 : s₂ ≤ 1) :
    ∃ V : PresentedRobustVerifierSpec cIn X K (proofLen₁ + 2 ^ r₁ * proofLen₂) q₂
      (Fin (2 ^ (r₁ + r₂))) L δ₁ (s₁ + s₂) ρ₂ (perQ₁ + perQ₂) (dec₁ + dec₂),
      LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  classical
  have : Nonempty (Fin (2 ^ r₁)) := ⟨⟨0, Nat.two_pow_pos r₁⟩⟩
  obtain ⟨V2, hV2ne⟩ := hVin (X × Fin (2 ^ r₁))
    (PCP.BGHSV04.compositionInnerLang Vout.toSpec.toPCPPVerifier) Vout.decisionPresented houtNe
  have hrob := PCP.BGHSV04.composedPCPPVerifier_robustSoundnessProb
    Vout.toSpec.toPCPPVerifier Vout.robust V2.toSpec.toPCPPVerifier hδ₂ hs₂0 hs₂1 V2.robust
  let e : Fin (2 ^ (r₁ + r₂)) ≃ Fin (2 ^ r₁) × Fin (2 ^ r₂) :=
    (finCongr (pow_add 2 r₁ r₂)).trans finProdFinEquiv.symm
  have hdec : CircuitPresentedWithin (decisionBudget cIn)
      (X × Fin (2 ^ (r₁ + r₂))) q₂
      (PCP.BGHSV04.compositionInnerLang
        ((PCP.BGHSV04.composedPCPPVerifier Vout.toSpec.toPCPPVerifier Vout.robust
          V2.toSpec.toPCPPVerifier hδ₂ hs₂0 hs₂1).reindexRand e)) :=
    V2.decisionPresented.comp fun p : X × Fin (2 ^ (r₁ + r₂)) =>
      ((p.1, (e p.2).1), (e p.2).2)
  rw [show proofLen₁ + 2 ^ r₁ * proofLen₂
      = proofLen₁ + Fintype.card (Fin (2 ^ r₁)) * proofLen₂ from by simp]
  exact ⟨⟨⟨⟨(PCP.BGHSV04.composedPCPPVerifier Vout.toSpec.toPCPPVerifier Vout.robust
          V2.toSpec.toPCPPVerifier hδ₂ hs₂0 hs₂1).reindexRand e⟩,
      PCP.BGHSV04.PCPPVerifier.reindexRand_robustSoundnessProb _ e hrob⟩, hdec⟩,
      fun p => hV2ne ((p.1, (e p.2).1), (e p.2).2)⟩

/-- **Stage I of BGHSV04a Theorem 3.3 with the inhabitedness invariant**, the sibling of
`PCP.BGHSV05.iterate_composeRobust`.

This is where the terminal ingredient's `hne` side condition is discharged: at level `i+1` the
ingredient is applied to the level-`i` verifier's own decision language, and the level-`i`
conclusion says exactly that that language has inhabited fibers. -/
theorem iterate_composeRobustInhabited {cIn : ℕ} {X : Type} {K q₀ r₀ ℓ₀ : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} {δ s₀ ρ₀ θ γ : ℝ} {ℓIn rIn d : ℕ → ℕ → ℕ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hbase : ∃ V : PresentedRobustVerifierSpec cIn X K ℓ₀ q₀ (Fin (2 ^ r₀)) L δ s₀ ρ₀ 1 1,
      LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier))
    {levels : ℕ} (hinner : InhabitedRobustInnerFamily cIn ℓIn rIn d θ γ ρ₀ levels) :
    ∀ i : ℕ, i ≤ levels →
      ∃ V : PresentedRobustVerifierSpec cIn X K (chainProofLen ℓIn rIn d q₀ r₀ ℓ₀ i)
        (chainQuery d q₀ i) (Fin (2 ^ chainRand rIn d q₀ r₀ i)) L δ (s₀ + i * γ)
        (θ ^ i * ρ₀) (i + 1) (i + 1),
        LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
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
      obtain ⟨V, hVne⟩ := ih (Nat.le_of_succ_le hle)
      have hcomp := composeRobustInhabited (r₂ := rIn i (chainQuery d q₀ i)) V hVne
        (hinner i hle (chainQuery d q₀ i))
        (le_refl (θ ^ i * ρ₀)) hγ0 (by linarith)
      rw [chainProofLen_succ, chainQuery_succ, chainRand_succ,
        show s₀ + ((i + 1 : ℕ) : ℝ) * γ = s₀ + (i : ℝ) * γ + γ from by push_cast; ring]
      exact hcomp

/-! ## The crossover

The Main Construct serves a level only where Theorem 3.1's size hypothesis holds at the presented
instance; `generalMainConstruct_size_hypothesis_false_of_small` refutes that hypothesis once the
statement size drops below `(γδ)^{-4}`. Below the crossover the level is served by the
read-everything ingredient instead — at query count `bound`, so no reduction. -/

/-- Theorem 3.1's size hypothesis, at the chain's level-`i` presented instance.

This is the single hypothesis of `exists_mainConstruct_levelParams` that depends on the statement
size, and hence the whole content of the crossover: the other two,
`δ₂/c₀ < 1/2` and `δ₂/c₀ ≤ γ/c`, are implied at every level by their values at `δ₂ = ρ₀`, because
`δ₂ = θ^i·ρ₀ ≤ ρ₀`. -/
def mainConstructLevelSizeHyp (c c₀ cIn m i bound : ℕ) (γ ρ₀ : ℝ) : Prop :=
  Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
    Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) /
      (γ * ((mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ))) ^ 4

/-- **Where the crossover sits.** Below `(γ·δ₂/c₀)^{-4}` the presented instance size
`c₀·decisionBudget cIn bound` cannot satisfy Theorem 3.1's size hypothesis, for any `m`. This is
`generalMainConstruct_size_hypothesis_false_of_small` read at the level parameters. -/
theorem not_mainConstructLevelSizeHyp_of_small {c c₀ cIn m i bound : ℕ} {γ ρ₀ : ℝ}
    (hN : 0 < c₀ * decisionBudget cIn bound) (hm : 1 ≤ m) (hγ0 : 0 < γ)
    (hδ0 : 0 < (mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ))
    (hsmall : ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) <
      1 / (γ * ((mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ))) ^ 4) :
    ¬ mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀ :=
  generalMainConstruct_size_hypothesis_false_of_small (c := c) hN hm hγ0 hδ0 hsmall

/-- **And where it does not.** Above the constant `(m^{c·m}/(γ·δ₂/c₀)^4)^m` the size hypothesis
holds, so every level whose statement is large enough is served by the Main Construct. -/
theorem mainConstructLevelSizeHyp_of_le {c c₀ cIn m i bound : ℕ} {γ ρ₀ : ℝ} (hm : 1 ≤ m)
    (hγ0 : 0 < γ) (hδ0 : 0 < (mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ))
    (hn : (Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) /
        (γ * ((mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ))) ^ 4) ^ m ≤
      ((c₀ * decisionBudget cIn bound : ℕ) : ℝ)) :
    mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀ :=
  generalMainConstruct_size_hypothesis_of_le hm hγ0 hδ0 hn

/-- **The size hypothesis only gets harder as the level index grows.**

At a fixed statement size the level-`i` proximity parameter is `θ^i·ρ₀`, which shrinks
geometrically, and the size hypothesis' right-hand side carries `1/(γδ₂)^4`. So a level that clears
the threshold implies every earlier one does. -/
theorem mainConstructLevelSizeHyp_of_succ {c c₀ cIn m bound i : ℕ} {γ ρ₀ : ℝ}
    (hc₀ : 0 < c₀) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ₀ : 0 < ρ₀)
    (h : mainConstructLevelSizeHyp c c₀ cIn m (i + 1) bound γ ρ₀) :
    mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀ := by
  have hθ0 : 0 < mainConstructRetention c₀ γ := mainConstructRetention_pos hc₀ hγ1
  have hθ1 : mainConstructRetention c₀ γ ≤ 1 := mainConstructRetention_le_one hc₀ hγ0.le
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hpow : 0 < mainConstructRetention c₀ γ ^ i := pow_pos hθ0 i
  have ha0 : 0 < γ * ((mainConstructRetention c₀ γ ^ (i + 1) * ρ₀) / (c₀ : ℝ)) := by
    have : 0 < mainConstructRetention c₀ γ ^ (i + 1) := pow_pos hθ0 (i + 1)
    positivity
  have hab : γ * ((mainConstructRetention c₀ γ ^ (i + 1) * ρ₀) / (c₀ : ℝ)) ≤
      γ * ((mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ)) := by
    have hstep : mainConstructRetention c₀ γ ^ (i + 1) * ρ₀ ≤
        mainConstructRetention c₀ γ ^ i * ρ₀ := by
      have hp := mul_pos hpow hρ₀
      rw [pow_succ]
      nlinarith
    have hdiv : (mainConstructRetention c₀ γ ^ (i + 1) * ρ₀) / (c₀ : ℝ) ≤
        (mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ) := by gcongr
    exact mul_le_mul_of_nonneg_left hdiv hγ0.le
  have hA : (0 : ℝ) ≤ Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hmono : Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) /
        (γ * ((mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ))) ^ 4 ≤
      Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) /
        (γ * ((mainConstructRetention c₀ γ ^ (i + 1) * ρ₀) / (c₀ : ℝ))) ^ 4 := by
    gcongr
  exact hmono.trans h

/-- **The read-everything fallback can only be the chain's last level.**

Once a statement size falls below the crossover, every *later* level — whose proximity parameter is
smaller still — falls below it too. Since the fallback's query count is the statement size itself,
the chain's `chainQuery` is constant from that level on: it never resumes reducing. -/
theorem not_mainConstructLevelSizeHyp_mono {c c₀ cIn m bound : ℕ} {γ ρ₀ : ℝ}
    (hc₀ : 0 < c₀) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ₀ : 0 < ρ₀) {i j : ℕ} (hij : i ≤ j)
    (h : ¬ mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀) :
    ¬ mainConstructLevelSizeHyp c c₀ cIn m j bound γ ρ₀ := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
      intro hj
      exact ih (mainConstructLevelSizeHyp_of_succ hc₀ hγ0 hγ1 hρ₀ hj)

/-- **`exists_mainConstruct_levelParams` with the local accepting sets and the query bound.**

`PCP.BGHSV05.exists_mainConstruct_levelParams` with two extra conjuncts:

* `LangInhabited (PCP.BGHSV04.compositionInnerLang V)`: Lemma 2.11's `hlocal` for the
  general-`m` Main Construct. It is proved at the carrier
  (`PCP.BGHSV04.bundledPhysicalGeneralBalanced_acceptingBaseCandidates_nonempty` and the two
  further steps of `PCP.BGHSV04.General.Balanced.Nonempty`, reaching
  `PCP.BGHSV05.binaryPCPPVerifier_reencodedProofSymbols_acceptLocal_nonempty`), carried across
  Lemma 2.11's error reduction by `PCP.BGHSV05.hitterRepeat_langInhabited`, restated by
  `exists_generalMainConstructFixedCarrierPresented` and
  `exists_generalMainConstructFixedPresented`, and carried through the repetition/Circuit-Value
  read-back (`exists_repetition_budgetVerifier_inhabited`) and the randomness padding
  (`exists_padRandToPowTwo_presented_uniform_inhabited`).
* `qc ^ m < mainConstructLevelQueryCap …`: BGHSV04a Theorem 3.1's query-complexity conclusion at
  the level's presented instance, which `exists_mainConstruct_levelParams` does not record.

The generic statement "every robustly sound specification has nonempty local accepting sets" is
false at these parameters: an empty accepting set at a single random string contributes only
`1/|Rand|` to the robust-soundness event, which a constant soundness error absorbs. The refutation
`not_robustSoundnessProb_of_acceptLocal_empty` needs all random strings to be bad. So nonemptiness
is a property of the constructed verifier and is proved where it is constructed. -/
theorem exists_mainConstruct_levelParams_inhabited :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (bound m i : ℕ), 0 < bound → 2 ≤ m →
        ∀ (γ ρ₀ : ℝ), 0 < γ → γ < 1 / 2 → 0 < ρ₀ →
          (mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ) < 1 / 2 →
          (mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀ →
          ∃ pl qc r : ℕ,
            qc ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ
              (mainConstructRetention c₀ γ ^ i * ρ₀) ∧
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              DecisionComplexityPresented cIn X' bound L' →
                ∃ V : PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
                  (mainConstructRetention c₀ γ ^ i * ρ₀) (2 * γ)
                  (mainConstructRetention c₀ γ ^ (i + 1) * ρ₀) 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) :=
  exists_mainConstruct_levelParams_capped

/-- **The crossover, at one level and one statement size.**

Above the threshold the level is served by the Main Construct; below it — and at `bound = 0` — by
the read-everything verifier, at proof length `0`, query count `bound` and no randomness. The
disjunction records which case occurred, so the query accounting can read off that the fallback
reduces nothing and must therefore be terminal.

Only the size hypothesis is split on: the other two side conditions of
`exists_mainConstruct_levelParams` are supplied once and for all from their values at `δ₂ = ρ₀`,
since the level's proximity parameter `θ^i·ρ₀` never exceeds `ρ₀`.

Both cases record an upper bound on the query count: in the Main-Construct case Theorem 3.1's
own `qc^m < mainConstructLevelQueryCap …`, in the fallback case the exact value `qc = bound`. So
whichever case a level falls in, its query count — the family's `d i bound` — is bounded. -/
theorem exists_crossover_levelParams :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (m : ℕ), 2 ≤ m → ∀ γ ρ₀ : ℝ, 0 < γ → γ < 1 / 2 → 0 < ρ₀ →
        ρ₀ / (c₀ : ℝ) < 1 / 2 → ρ₀ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
        ∀ i bound : ℕ,
          ∃ pl qc r : ℕ,
            ((0 < bound ∧ mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀ ∧
                qc ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ
                  (mainConstructRetention c₀ γ ^ i * ρ₀)) ∨
              (pl = 0 ∧ qc = bound ∧ r = 0)) ∧
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              DecisionComplexityPresented cIn X' bound L' → LangInhabited L' →
                ∃ V : PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
                  (mainConstructRetention c₀ γ ^ i * ρ₀) (2 * γ)
                  (mainConstructRetention c₀ γ ^ (i + 1) * ρ₀) 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  classical
  obtain ⟨c, c₀, cIn, hc, hc₀, hcIn, hlevel⟩ := exists_mainConstruct_levelParams_inhabited
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro m hm γ ρ₀ hγ0 hγ1 hρ₀ hhalf hcap i bound
  have hθ0 : 0 < mainConstructRetention c₀ γ := mainConstructRetention_pos hc₀ (by linarith)
  have hθ1 : mainConstructRetention c₀ γ ≤ 1 := mainConstructRetention_le_one hc₀ hγ0.le
  have hδ0 : 0 < mainConstructRetention c₀ γ ^ i * ρ₀ := mul_pos (pow_pos hθ0 i) hρ₀
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hδle : mainConstructRetention c₀ γ ^ i * ρ₀ ≤ ρ₀ := by
    have hp : mainConstructRetention c₀ γ ^ i ≤ 1 := pow_le_one₀ hθ0.le hθ1
    nlinarith
  have hdiv : (mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ) ≤ ρ₀ / (c₀ : ℝ) := by
    gcongr
  by_cases hb : 0 < bound
  · by_cases hsize : mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀
    · obtain ⟨pl, qc, r, hq, hspec⟩ :=
        hlevel bound m i hb hm γ ρ₀ hγ0 hγ1 hρ₀ (by linarith) (by linarith) hsize
      exact ⟨pl, qc, r, Or.inl ⟨hb, hsize, hq⟩, fun X' L' hpres _ => hspec X' L' hpres⟩
    · refine ⟨0, bound, 0, Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩
      intro X' L' hpres hne
      exact exists_readAll_levelSpec i bound X' L' hpres hne hγ0 hδ0
        (mainConstructRetention_le_one_sub hc₀ (by linarith))
  · refine ⟨0, bound, 0, Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩
    intro X' L' hpres hne
    exact exists_readAll_levelSpec i bound X' L' hpres hne hγ0 hδ0
      (mainConstructRetention_le_one_sub hc₀ (by linarith))

/-- **The crossover as a chain ingredient family.**

The `levels`-fold ingredient the chain uses, at retention `θ = mainConstructRetention c₀ γ` and
soundness error `2·γ`, together with the record of which levels fell back on the read-everything
verifier and, in the Main-Construct case, Theorem 3.1's bound on that level's query count. Every
clause of `InhabitedRobustInnerFamily` is discharged.

The second conjunct is the datum the query accounting needs: it bounds `d i bound` at every level
and statement size, by `mainConstructLevelQueryCap` where the Main Construct serves the level, and
by `bound` itself where the read-everything fallback does. -/
theorem exists_crossover_inhabitedRobustInnerFamily :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (m levels : ℕ), 2 ≤ m → ∀ γ ρ₀ : ℝ, 0 < γ → γ < 1 / 2 → 0 < ρ₀ →
        ρ₀ / (c₀ : ℝ) < 1 / 2 → ρ₀ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
        ∃ ℓIn rIn d : ℕ → ℕ → ℕ,
          InhabitedRobustInnerFamily cIn ℓIn rIn d (mainConstructRetention c₀ γ) (2 * γ) ρ₀
            levels ∧
          ∀ i bound : ℕ,
            (0 < bound ∧ mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀ ∧
                d i bound ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ
                  (mainConstructRetention c₀ γ ^ i * ρ₀)) ∨
              (ℓIn i bound = 0 ∧ d i bound = bound ∧ rIn i bound = 0) := by
  classical
  obtain ⟨c, c₀, cIn, hc, hc₀, hcIn, hcross⟩ := exists_crossover_levelParams
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro m levels hm γ ρ₀ hγ0 hγ1 hρ₀ hhalf hcap
  choose pl qc r hbranch hspec using hcross m hm γ ρ₀ hγ0 hγ1 hρ₀ hhalf hcap
  exact ⟨pl, r, qc, fun i _ bound X' L' hpres hne => hspec i bound X' L' hpres hne,
    fun i bound => hbranch i bound⟩

/-! ## Stage I's proof-length invariant, across the crossover -/

/-- **The crossover at one level and one statement size, carrying Stage I's proof-length
invariant.**

`exists_crossover_levelParams` with the extra clause `bound + pl ≤ 2 ^ r · qc`: the statement plus
the ingredient's proof fit inside the oracle positions the ingredient's verifier can address. This
is the hypothesis `PCP.BGHSV05.chainProofLen_le_pow_mul_chainQuery` needs, and it holds in **both**
cases:

* Main Construct — by `exists_mainConstruct_levelParams_addressable`, which buys it by raising the
  randomness padding exponent to `⌈log₂(bound + pl)⌉`. The density condition
  `|Rand| / 2^r ≤ η` is monotone in `r` (`card_div_two_pow_le_of_padRandExponent_le`), so this
  costs nothing in soundness, robustness, query count or circuit budget;
* read-everything fallback — at `pl = 0`, `qc = bound`, `r = 0` the clause reads
  `bound + 0 ≤ 1 · bound`, which is `le_rfl`. Note this stays true at `bound = 0`, where the query
  count is `0` too; that is why the invariant is stated without a positivity side condition. -/
theorem exists_crossover_levelParams_addressable :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (m : ℕ), 2 ≤ m → ∀ γ ρ₀ : ℝ, 0 < γ → γ < 1 / 2 → 0 < ρ₀ →
        ρ₀ / (c₀ : ℝ) < 1 / 2 → ρ₀ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
        ∀ i bound : ℕ,
          ∃ pl qc r : ℕ,
            ((0 < bound ∧ mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀ ∧
                qc ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ
                  (mainConstructRetention c₀ γ ^ i * ρ₀)) ∨
              (pl = 0 ∧ qc = bound ∧ r = 0)) ∧
            bound + pl ≤ 2 ^ r * qc ∧ (0 < bound → 0 < qc) ∧
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              DecisionComplexityPresented cIn X' bound L' → LangInhabited L' →
                ∃ V : PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
                  (mainConstructRetention c₀ γ ^ i * ρ₀) (2 * γ)
                  (mainConstructRetention c₀ γ ^ (i + 1) * ρ₀) 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  classical
  obtain ⟨c, c₀, cIn, hc, hc₀, hcIn, hlevel⟩ := exists_mainConstruct_levelParams_addressable
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro m hm γ ρ₀ hγ0 hγ1 hρ₀ hhalf hcap i bound
  have hθ0 : 0 < mainConstructRetention c₀ γ := mainConstructRetention_pos hc₀ (by linarith)
  have hθ1 : mainConstructRetention c₀ γ ≤ 1 := mainConstructRetention_le_one hc₀ hγ0.le
  have hδ0 : 0 < mainConstructRetention c₀ γ ^ i * ρ₀ := mul_pos (pow_pos hθ0 i) hρ₀
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hδle : mainConstructRetention c₀ γ ^ i * ρ₀ ≤ ρ₀ := by
    have hp : mainConstructRetention c₀ γ ^ i ≤ 1 := pow_le_one₀ hθ0.le hθ1
    nlinarith
  have hdiv : (mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ) ≤ ρ₀ / (c₀ : ℝ) := by
    gcongr
  have hfallback : bound + 0 ≤ 2 ^ 0 * bound := by simp
  by_cases hb : 0 < bound
  · by_cases hsize : mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀
    · obtain ⟨pl, qc, r, _hqpos, hq, haddr, hspec⟩ :=
        hlevel bound m i hb hm γ ρ₀ hγ0 hγ1 hρ₀ (by linarith) (by linarith) hsize
      exact ⟨pl, qc, r, Or.inl ⟨hb, hsize, hq⟩, haddr, fun _ => _hqpos,
        fun X' L' hpres _ => hspec X' L' hpres⟩
    · refine ⟨0, bound, 0, Or.inr ⟨rfl, rfl, rfl⟩, hfallback, fun h => h, ?_⟩
      intro X' L' hpres hne
      exact exists_readAll_levelSpec i bound X' L' hpres hne hγ0 hδ0
        (mainConstructRetention_le_one_sub hc₀ (by linarith))
  · refine ⟨0, bound, 0, Or.inr ⟨rfl, rfl, rfl⟩, hfallback, fun h => h, ?_⟩
    intro X' L' hpres hne
    exact exists_readAll_levelSpec i bound X' L' hpres hne hγ0 hδ0
      (mainConstructRetention_le_one_sub hc₀ (by linarith))

/-- **The chain ingredient family, with Stage I's proof-length invariant.**

`exists_crossover_inhabitedRobustInnerFamily` with the third conjunct
`∀ i x, x + ℓIn i x ≤ 2 ^ rIn i x · d i x`, which is verbatim the hypothesis `hin` of
`PCP.BGHSV05.chainProofLen_le_pow_mul_chainQuery`, and verbatim the clause
`∀ m i x, x + ℓIn m i x ≤ 2 ^ rIn m i x * d m i x` of
`PCP.BGHSV05.exists_theorem26_chainIngredients`.

This clause is not part of `hbase`, and `exists_generalMainConstructFixedPresented` states no
proof-length bound; in the Main-Construct case it is paid for by the randomness padding, see
`exists_crossover_levelParams_addressable`. -/
theorem exists_crossover_inhabitedRobustInnerFamily_addressable :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (m levels : ℕ), 2 ≤ m → ∀ γ ρ₀ : ℝ, 0 < γ → γ < 1 / 2 → 0 < ρ₀ →
        ρ₀ / (c₀ : ℝ) < 1 / 2 → ρ₀ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
        ∃ ℓIn rIn d : ℕ → ℕ → ℕ,
          InhabitedRobustInnerFamily cIn ℓIn rIn d (mainConstructRetention c₀ γ) (2 * γ) ρ₀
            levels ∧
          (∀ i bound : ℕ,
            (0 < bound ∧ mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀ ∧
                d i bound ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ
                  (mainConstructRetention c₀ γ ^ i * ρ₀)) ∨
              (ℓIn i bound = 0 ∧ d i bound = bound ∧ rIn i bound = 0)) ∧
          (∀ i x : ℕ, x + ℓIn i x ≤ 2 ^ rIn i x * d i x) ∧
          (∀ i x : ℕ, 0 < x → 0 < d i x) := by
  classical
  obtain ⟨c, c₀, cIn, hc, hc₀, hcIn, hcross⟩ := exists_crossover_levelParams_addressable
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro m levels hm γ ρ₀ hγ0 hγ1 hρ₀ hhalf hcap
  choose pl qc r hbranch haddr hqpos hspec using hcross m hm γ ρ₀ hγ0 hγ1 hρ₀ hhalf hcap
  exact ⟨pl, r, qc, fun i _ bound X' L' hpres hne => hspec i bound X' L' hpres hne,
    fun i bound => hbranch i bound, fun i x => haddr i x, fun i x => hqpos i x⟩

/-- **The chain's query count never collapses to zero.**

`exists_theorem26_chainIngredients`' clause `0 < chainQuery (d m) (q₀ m) (levels m)` follows from
`0 < q₀`, a base-verifier fact, and the ingredient's own `0 < x → 0 < d i x`, which
`exists_crossover_inhabitedRobustInnerFamily_addressable` supplies in both cases: the Main
Construct's query count is positive by `generalBaseTiledPackagedQueryCount_pos`, and the
read-everything fallback's is the statement size itself. -/
theorem chainQuery_pos {d : ℕ → ℕ → ℕ} {q₀ : ℕ} (hq₀ : 0 < q₀)
    (hd : ∀ i x : ℕ, 0 < x → 0 < d i x) : ∀ i : ℕ, 0 < chainQuery d q₀ i := by
  intro i
  induction i with
  | zero => simpa using hq₀
  | succ i ih => rw [chainQuery_succ]; exact hd i _ ih

/-! ## Reading the branch record -/

/-- Theorem 3.1 states its query clause in the `m`-th-power form `q^m < cap`; at `m ≥ 1` that
implies the plain bound `q ≤ cap`, since `q ≤ q^m`. -/
theorem le_of_pow_lt_queryCap {q cap m : ℕ} (hm : 1 ≤ m) (h : q ^ m < cap) : q ≤ cap :=
  le_trans (Nat.le_self_pow (by omega) q) h.le

/-- Forgetting the query bound from the crossover's branch record, so that the record still fits
`chainQuery_eq_of_fallback`'s (weaker) hypothesis. -/
theorem crossoverBranch_forget_queryCap {c c₀ cIn m : ℕ} {γ ρ₀ : ℝ} {ℓIn rIn d : ℕ → ℕ → ℕ}
    (hbranch : ∀ i bound : ℕ,
      (0 < bound ∧ mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀ ∧
          d i bound ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ
            (mainConstructRetention c₀ γ ^ i * ρ₀)) ∨
        (ℓIn i bound = 0 ∧ d i bound = bound ∧ rIn i bound = 0)) (i bound : ℕ) :
    (0 < bound ∧ mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀) ∨
      (ℓIn i bound = 0 ∧ d i bound = bound ∧ rIn i bound = 0) :=
  (hbranch i bound).imp (fun h => ⟨h.1, h.2.1⟩) id

/-- **The chain ingredient's query count is bounded at every level and statement size.**

This is the query bound the crossover gives the accounting, and the one
`PCP.BGHSV05.exists_mainConstruct_budgetChainLevel` does not record: in the Main-Construct case
the level's query count obeys Theorem 3.1's cap, and in the fallback case it is the statement
size. -/
theorem crossoverBranch_query_le {c c₀ cIn m : ℕ} {γ ρ₀ : ℝ} {ℓIn rIn d : ℕ → ℕ → ℕ} (hm : 1 ≤ m)
    (hbranch : ∀ i bound : ℕ,
      (0 < bound ∧ mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀ ∧
          d i bound ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ
            (mainConstructRetention c₀ γ ^ i * ρ₀)) ∨
        (ℓIn i bound = 0 ∧ d i bound = bound ∧ rIn i bound = 0)) (i bound : ℕ) :
    d i bound ≤ max bound (mainConstructLevelQueryCap c c₀ cIn m bound γ
      (mainConstructRetention c₀ γ ^ i * ρ₀)) := by
  rcases hbranch i bound with ⟨_, _, hq⟩ | ⟨_, hd, _⟩
  · exact le_max_of_le_right (le_of_pow_lt_queryCap hm hq)
  · exact le_max_of_le_left (le_of_eq hd)

/-- **Once the chain crosses over, its query count is frozen.**

At the level where the statement size first drops below the crossover the ingredient becomes the
read-everything verifier, whose decision complexity is the statement size itself; the next level
therefore sees the same size, at a *smaller* proximity parameter, so it falls below the crossover
too (`not_mainConstructLevelSizeHyp_mono`). By induction `chainQuery` is constant from there on.

This is the precise sense in which the fallback "can only be the terminal ingredient": running the
chain past the crossover buys nothing, so the level count `levels` — and with it the five accounting
clauses of `exists_theorem26_chainIngredients` — is determined by where the crossover is reached,
i.e. by the base verifier's own query count. -/
theorem chainQuery_eq_of_fallback {c c₀ cIn m : ℕ} {γ ρ₀ : ℝ} {ℓIn rIn d : ℕ → ℕ → ℕ} {q₀ : ℕ}
    (hc₀ : 0 < c₀) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ₀ : 0 < ρ₀)
    (hbranch : ∀ i bound : ℕ,
      (0 < bound ∧ mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀) ∨
        (ℓIn i bound = 0 ∧ d i bound = bound ∧ rIn i bound = 0))
    {i : ℕ} (hfall : ¬ mainConstructLevelSizeHyp c c₀ cIn m i (chainQuery d q₀ i) γ ρ₀) :
    ∀ j : ℕ, i ≤ j → chainQuery d q₀ j = chainQuery d q₀ i := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
      have hfallj : ¬ mainConstructLevelSizeHyp c c₀ cIn m j (chainQuery d q₀ j) γ ρ₀ := by
        rw [ih]
        exact not_mainConstructLevelSizeHyp_mono hc₀ hγ0 hγ1 hρ₀ hj hfall
      rcases hbranch j (chainQuery d q₀ j) with ⟨_, hs⟩ | ⟨_, hd, _⟩
      · exact absurd hs hfallj
      · rw [chainQuery_succ, hd, ih]

end

end
end PCP.BGHSV05

namespace PCP.BGHSV05
section

noncomputable section

/-! ## The randomness accounting, across the crossover

`exists_crossover_inhabitedRobustInnerFamily_addressable` bounds the ingredient's query count
`d i x` at every level and statement size but says nothing about its randomness exponent
`rIn i x`, which is what `PCP.BGHSV05.chainRand` sums.  With
`PCP.BGHSV05.mainConstructLevelRandExponent` available in the Main-Construct case — and `rIn = 0`
in the fallback case — the bound is uniform, and `chainRand` becomes an explicit finite sum. -/

/-- **The crossover at one level and one statement size, with its randomness exponent bounded.**

`exists_crossover_levelParams_addressable` with the extra clause
`r ≤ mainConstructLevelRandExponent …`.  It holds in both cases: in the Main-Construct case it
is `exists_mainConstruct_levelParams_addressable_sized`, and in the read-everything case `r = 0`.
-/
theorem exists_crossover_levelParams_addressable_sized :
    ∃ c c₀ cIn B₀ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧ 0 < B₀ ∧
      ∀ (m : ℕ), 2 ≤ m → ∀ γ ρ₀ : ℝ, 0 < γ → γ < 1 / 2 → 0 < ρ₀ →
        ρ₀ / (c₀ : ℝ) < 1 / 2 → ρ₀ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
        ∀ i bound : ℕ,
          ∃ pl qc r : ℕ,
            ((0 < bound ∧ mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀ ∧
                qc ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ
                  (mainConstructRetention c₀ γ ^ i * ρ₀)) ∨
              (pl = 0 ∧ qc = bound ∧ r = 0)) ∧
            bound + pl ≤ 2 ^ r * qc ∧ (0 < bound → 0 < qc) ∧
            r ≤ mainConstructLevelRandExponent B₀ c c₀ cIn m bound γ
              (mainConstructRetention c₀ γ ^ i * ρ₀) 1 ∧
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              DecisionComplexityPresented cIn X' bound L' → LangInhabited L' →
                ∃ V : PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
                  (mainConstructRetention c₀ γ ^ i * ρ₀) (2 * γ)
                  (mainConstructRetention c₀ γ ^ (i + 1) * ρ₀) 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  classical
  obtain ⟨c, c₀, cIn, B₀, hc, hc₀, hcIn, hB₀, hlevel⟩ :=
    exists_mainConstruct_levelParams_addressable_sized
  refine ⟨c, c₀, cIn, B₀, hc, hc₀, hcIn, hB₀, ?_⟩
  intro m hm γ ρ₀ hγ0 hγ1 hρ₀ hhalf hcap i bound
  have hθ0 : 0 < mainConstructRetention c₀ γ := mainConstructRetention_pos hc₀ (by linarith)
  have hθ1 : mainConstructRetention c₀ γ ≤ 1 := mainConstructRetention_le_one hc₀ hγ0.le
  have hδ0 : 0 < mainConstructRetention c₀ γ ^ i * ρ₀ := mul_pos (pow_pos hθ0 i) hρ₀
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hδle : mainConstructRetention c₀ γ ^ i * ρ₀ ≤ ρ₀ := by
    have hp : mainConstructRetention c₀ γ ^ i ≤ 1 := pow_le_one₀ hθ0.le hθ1
    nlinarith
  have hdiv : (mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ) ≤ ρ₀ / (c₀ : ℝ) := by
    gcongr
  have hfallback : bound + 0 ≤ 2 ^ 0 * bound := by simp
  by_cases hb : 0 < bound
  · by_cases hsize : mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀
    · obtain ⟨pl, qc, r, _hqpos, hq, haddr, hrand, hspec⟩ :=
        hlevel bound m i hb hm γ ρ₀ hγ0 hγ1 hρ₀ (by linarith) (by linarith) hsize
      exact ⟨pl, qc, r, Or.inl ⟨hb, hsize, hq⟩, haddr, fun _ => _hqpos, hrand,
        fun X' L' hpres _ => hspec X' L' hpres⟩
    · refine ⟨0, bound, 0, Or.inr ⟨rfl, rfl, rfl⟩, hfallback, fun h => h, Nat.zero_le _, ?_⟩
      intro X' L' hpres hne
      exact exists_readAll_levelSpec i bound X' L' hpres hne hγ0 hδ0
        (mainConstructRetention_le_one_sub hc₀ (by linarith))
  · refine ⟨0, bound, 0, Or.inr ⟨rfl, rfl, rfl⟩, hfallback, fun h => h, Nat.zero_le _, ?_⟩
    intro X' L' hpres hne
    exact exists_readAll_levelSpec i bound X' L' hpres hne hγ0 hδ0
      (mainConstructRetention_le_one_sub hc₀ (by linarith))

/-- **The chain ingredient family, with its per-level randomness exponent bounded.**

`exists_crossover_inhabitedRobustInnerFamily_addressable` with the fifth conjunct
`∀ i x, rIn i x ≤ mainConstructLevelRandExponent …`, which is what
`PCP.BGHSV05.exists_theorem26_chainIngredients`' randomness clause needs: `chainRand` is `r₀` plus
the sum of `rIn i (chainQuery …)` over the levels, so a level-and-size majorant for each summand is
exactly the required datum. -/
theorem exists_crossover_inhabitedRobustInnerFamily_addressable_sized :
    ∃ c c₀ cIn B₀ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧ 0 < B₀ ∧
      ∀ (m levels : ℕ), 2 ≤ m → ∀ γ ρ₀ : ℝ, 0 < γ → γ < 1 / 2 → 0 < ρ₀ →
        ρ₀ / (c₀ : ℝ) < 1 / 2 → ρ₀ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
        ∃ ℓIn rIn d : ℕ → ℕ → ℕ,
          InhabitedRobustInnerFamily cIn ℓIn rIn d (mainConstructRetention c₀ γ) (2 * γ) ρ₀
            levels ∧
          (∀ i bound : ℕ,
            (0 < bound ∧ mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀ ∧
                d i bound ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ
                  (mainConstructRetention c₀ γ ^ i * ρ₀)) ∨
              (ℓIn i bound = 0 ∧ d i bound = bound ∧ rIn i bound = 0)) ∧
          (∀ i x : ℕ, x + ℓIn i x ≤ 2 ^ rIn i x * d i x) ∧
          (∀ i x : ℕ, 0 < x → 0 < d i x) ∧
          (∀ i x : ℕ, rIn i x ≤ mainConstructLevelRandExponent B₀ c c₀ cIn m x γ
            (mainConstructRetention c₀ γ ^ i * ρ₀) 1) := by
  classical
  obtain ⟨c, c₀, cIn, B₀, hc, hc₀, hcIn, hB₀, hcross⟩ :=
    exists_crossover_levelParams_addressable_sized
  refine ⟨c, c₀, cIn, B₀, hc, hc₀, hcIn, hB₀, ?_⟩
  intro m levels hm γ ρ₀ hγ0 hγ1 hρ₀ hhalf hcap
  choose pl qc r hbranch haddr hqpos hrand hspec using hcross m hm γ ρ₀ hγ0 hγ1 hρ₀ hhalf hcap
  exact ⟨pl, r, qc, fun i _ bound X' L' hpres hne => hspec i bound X' L' hpres hne,
    fun i bound => hbranch i bound, fun i x => haddr i x, fun i x => hqpos i x,
    fun i x => hrand i x⟩

/-! ## `chainRand` as a finite sum -/

/-- **The chain's randomness is the base verifier's plus one summand per level.**

`chainRand` is defined by the recursion `r₀`, `rIn i (chainQuery i)`; unrolled, it is a sum. -/
theorem chainRand_eq_add_sum (rIn d : ℕ → ℕ → ℕ) (q₀ r₀ : ℕ) :
    ∀ levels : ℕ, chainRand rIn d q₀ r₀ levels
      = r₀ + ∑ i ∈ Finset.range levels, rIn i (chainQuery d q₀ i) := by
  intro levels
  induction levels with
  | zero => simp
  | succ n ih => rw [chainRand_succ, ih, Finset.sum_range_succ, Nat.add_assoc]

/-- **A level-and-size majorant for `rIn` majorizes `chainRand`.**

The reduction Theorem 2.6's randomness clause needs: with
`exists_crossover_inhabitedRobustInnerFamily_addressable_sized`'s fifth conjunct in hand, the whole
clause is the numeric statement that `r₀` plus this sum stays inside the displayed budget. -/
theorem chainRand_le_of_rIn_le {rIn R d : ℕ → ℕ → ℕ} {q₀ r₀ : ℕ}
    (h : ∀ i x : ℕ, rIn i x ≤ R i x) (levels : ℕ) :
    chainRand rIn d q₀ r₀ levels
      ≤ r₀ + ∑ i ∈ Finset.range levels, R i (chainQuery d q₀ i) := by
  rw [chainRand_eq_add_sum]
  exact Nat.add_le_add_left
    (Finset.sum_le_sum fun i _ => h i (chainQuery d q₀ i)) r₀

/-- **The chain's randomness overhead above the base verifier's.**

The form in which Theorem 2.6's fifth accounting clause uses it: everything above `log₂(T+1)`
splits into the base verifier's own excess `r₀ - log₂(T+1)` — an `hbase` quantity — and the
composition overhead, one `rIn` per level. -/
theorem chainRand_sub_le_of_rIn_le {rIn R d : ℕ → ℕ → ℕ} {q₀ r₀ base : ℕ}
    (h : ∀ i x : ℕ, rIn i x ≤ R i x) (levels : ℕ) :
    chainRand rIn d q₀ r₀ levels - base
      ≤ (r₀ - base) + ∑ i ∈ Finset.range levels, R i (chainQuery d q₀ i) := by
  have := chainRand_le_of_rIn_le (rIn := rIn) (R := R) (d := d) (q₀ := q₀) (r₀ := r₀) h levels
  omega

/-- The sum of a level-and-size majorant is at most `levels` times its largest term. -/
theorem sum_range_le_card_mul_max {R : ℕ → ℕ → ℕ} {d : ℕ → ℕ → ℕ} {q₀ levels M : ℕ}
    (h : ∀ i, i < levels → R i (chainQuery d q₀ i) ≤ M) :
    ∑ i ∈ Finset.range levels, R i (chainQuery d q₀ i) ≤ levels * M := by
  calc ∑ i ∈ Finset.range levels, R i (chainQuery d q₀ i)
      ≤ ∑ _i ∈ Finset.range levels, M :=
        Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)
    _ = levels * M := by simp [Finset.sum_const]

end

end
end PCP.BGHSV05

namespace PCP.BGHSV05
section

noncomputable section

/-! ## The per-level randomness in bits

`mainConstructLevelRandExponent` is stated against the *cardinality* majorants
`presentedMainConstructRandBound` and `mainConstructFixedSizeBound`; Theorem 2.6's clause compares
against a budget in **bits**, so the majorant has to be pushed through `Nat.clog 2`.  The three
summands below are the three things a level's coins pay for, and the sizes of the three are the
whole content of the randomness accounting:

* `⌈log₂(10·m·blockedRouteDimension m N)⌉` — the base tape's index block, `O(log m + log log N)`;
* `6·⌈log₂(size majorant)⌉` — six copies of the merged chain's field power, which by
  `PCP.BGHSV04.clog_mainConstructFixedSizeBound_le` is
  `6·(c·m·⌈log₂ base⌉ + m + ⌈log₂ 5(3N+19)⌉)`, i.e. `6·log₂ N + O(c·m·log(m + log N + 1/γ + 1/δ))`;
* `t·k(s)·⌈log₂ B₀⌉` — Lemma 2.11's walk, which is **not** logarithmic: `t` is
  `goldreichWalkLengthBound = ⌈2/(γρ)⌉ + ⌈18/(γ³ρ²)⌉ + 1` at `ρ = (1-γ/3)²·δ` and `k(s)` is
  `Θ(log(1/δ))`, so this summand is `Θ((1/(γ³δ²))·log(1/δ))` — Lemma 2.11's robustness-*averaging*
  length, not its hitting length.  Across a chain with `δ_i = θ^i·ρ₀` its sum is
  `Θ(θ^{-2·levels})`, which is the `(1/θ)^{p·levels}` shape at `p = 2` that
  `PCP.BGHSV05.constantLoss_row` fits inside the budget once
  `p·log₂(1/θ)·(e + log₂ m) ≤ log₂ B`.  The query clause needs the same fit at `p = 4`, so the
  randomness clause is the *slacker* of the two and is not the binding constraint. -/

/-- `⌈log₂(a + b)⌉ ≤ ⌈log₂ a⌉ + ⌈log₂ b⌉ + 1`. -/
theorem clog_add_le_succ (a b : ℕ) : Nat.clog 2 (a + b) ≤ Nat.clog 2 a + Nat.clog 2 b + 1 := by
  refine Nat.clog_le_of_le_pow ?_
  have ha : a ≤ 2 ^ Nat.clog 2 a := Nat.le_pow_clog (by norm_num) a
  have hb : b ≤ 2 ^ Nat.clog 2 b := Nat.le_pow_clog (by norm_num) b
  have hax : 1 ≤ (2 : ℕ) ^ Nat.clog 2 a := Nat.one_le_two_pow
  have hbx : 1 ≤ (2 : ℕ) ^ Nat.clog 2 b := Nat.one_le_two_pow
  have hpow : (2 : ℕ) ^ (Nat.clog 2 a + Nat.clog 2 b + 1)
      = 2 * (2 ^ Nat.clog 2 a * 2 ^ Nat.clog 2 b) := by
    rw [pow_add, pow_add]; ring
  have h1 : (2 : ℕ) ^ Nat.clog 2 a ≤ 2 ^ Nat.clog 2 a * 2 ^ Nat.clog 2 b :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h2 : (2 : ℕ) ^ Nat.clog 2 b ≤ 2 ^ Nat.clog 2 a * 2 ^ Nat.clog 2 b :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- At padding slack `η = 1` the density condition costs exactly `⌈log₂|Rand|⌉`. -/
theorem padRandExponent_one (N : ℕ) : padRandExponent N 1 = Nat.clog 2 N := by
  simp [padRandExponent]

/-- **Lemma 2.11's walk length at one chain level.**

`spielmanWalkScale` times `goldreichWalkLengthBound` at the level's own base density and deviation
parameter.  This is the factor that makes the per-level randomness *not* logarithmic: it is
`⌈ 2/(γρ)⌉ + ⌈18/(γ³ρ²)⌉ + 1` at `ρ = (1-γ/3)²·δ₂/c₀`. -/
def presentedLevelWalkLength (c₀ : ℕ) (γ δ₂ : ℝ) : ℕ :=
  spielmanWalkScale *
    PCP.BGHSV04.goldreichWalkLengthBound (1 - (1 - γ / 3) ^ 2 * (δ₂ / (c₀ : ℝ))) γ
      (γ * ((1 - γ / 3) ^ 2 * (δ₂ / (c₀ : ℝ))) / 3)

/-- **The three summands of one chain level's randomness, in bits.**

The right-hand side of `PCP.BGHSV04.clog_mainConstructFixedRandBoundOf_le` at the walk length
`presentedLevelWalkLength c₀ γ δ₂` of the presented Main Construct. -/
def mainConstructLevelRandBits (B₀ c c₀ cIn m x : ℕ) (γ δ₂ : ℝ) : ℕ :=
  Nat.clog 2 (10 * m * PCP.BGHSV04.TwoIndex.StraightLineBridge.blockedRouteDimension m (c₀ * decisionBudget cIn x)) +
    6 * Nat.clog 2 (PCP.BGHSV04.mainConstructFixedSizeBound c m (c₀ * decisionBudget cIn x) γ
      (δ₂ / (c₀ : ℝ))) +
    presentedLevelWalkLength c₀ γ δ₂ *
      (PCP.BGHSV04.walkPowerMultiplier (1 - (1 - γ / 3) ^ 2 * (δ₂ / (c₀ : ℝ))) * Nat.clog 2 B₀)

/-- **One chain level's randomness exponent, in bits.**

`mainConstructLevelRandExponent` pushed through `Nat.clog 2`: the three summands of
`mainConstructLevelRandBits`, plus the oracle-addressing arm of the `max`, which costs at most one
further copy of the presented instance size. -/
theorem mainConstructLevelRandExponent_le (B₀ c c₀ cIn m x : ℕ) (γ δ₂ : ℝ) :
    mainConstructLevelRandExponent B₀ c c₀ cIn m x γ δ₂ 1 ≤
      mainConstructLevelRandBits B₀ c c₀ cIn m x γ δ₂ +
        Nat.clog 2 (c₀ * decisionBudget cIn x) + 1 := by
  have hfirst : padRandExponent
      (presentedMainConstructRandBound B₀ c m (c₀ * decisionBudget cIn x) γ
        (δ₂ / (c₀ : ℝ))) 1 ≤ mainConstructLevelRandBits B₀ c c₀ cIn m x γ δ₂ := by
    rw [padRandExponent_one]
    exact PCP.BGHSV04.clog_mainConstructFixedRandBoundOf_le _ _ _ _ _ _ _
  have hsecond : Nat.clog 2
      (c₀ * decisionBudget cIn x +
        PCP.BGHSV04.mainConstructFixedSizeBound c m (c₀ * decisionBudget cIn x) γ (δ₂ / (c₀ : ℝ))) ≤
      mainConstructLevelRandBits B₀ c c₀ cIn m x γ δ₂ +
        Nat.clog 2 (c₀ * decisionBudget cIn x) + 1 := by
    refine (clog_add_le_succ _ _).trans ?_
    unfold mainConstructLevelRandBits
    omega
  rw [mainConstructLevelRandExponent]
  exact max_le (hfirst.trans (by omega)) hsecond

/-- **The size summand, expanded.**

`PCP.BGHSV04.clog_mainConstructFixedSizeBound_le` read at the level's presented instance: the six
copies of the size majorant are `6·log₂ N + 6·m + 6·c·m·⌈log₂(m + log₂ N + ⌈1/γ⌉ + ⌈1/δ⌉ + 2)⌉`. -/
theorem mainConstructLevelRandBits_le (B₀ c c₀ cIn m x : ℕ) (γ δ₂ : ℝ) :
    mainConstructLevelRandBits B₀ c c₀ cIn m x γ δ₂ ≤
      Nat.clog 2 (10 * m * PCP.BGHSV04.TwoIndex.StraightLineBridge.blockedRouteDimension m (c₀ * decisionBudget cIn x)) +
        6 * (c * m * Nat.clog 2 (PCP.BGHSV04.generalMainConstructQueryBase m
                (c₀ * decisionBudget cIn x) γ (δ₂ / (c₀ : ℝ))) + m +
            Nat.clog 2 (5 * (3 * (c₀ * decisionBudget cIn x) + 19))) +
        presentedLevelWalkLength c₀ γ δ₂ *
          (PCP.BGHSV04.walkPowerMultiplier (1 - (1 - γ / 3) ^ 2 * (δ₂ / (c₀ : ℝ))) *
            Nat.clog 2 B₀) := by
  unfold mainConstructLevelRandBits
  have := PCP.BGHSV04.clog_mainConstructFixedSizeBound_le c m (c₀ * decisionBudget cIn x) γ
    (δ₂ / (c₀ : ℝ))
  omega

/-- **Theorem 2.6's fifth accounting clause, reduced to `hbase` data.**

With the crossover family's per-level randomness bound
(`exists_crossover_inhabitedRobustInnerFamily_addressable_sized`), the chain's total randomness
above the base verifier's splits into two pieces:

* `r₀ - base`, entirely an `hbase` quantity;
* one explicit summand per level, in bits, whose three parts are read off in
  `mainConstructLevelRandBits_le`.

The clause then becomes a numeric comparison between this sum and
`cA·((log₂T)^{2ε} + (1/ε + (log₂T)^ε)·log₂log₂T)`, whose inputs (`r₀`, `levels`, and the sizes
`chainQuery d q₀ i`) are all fixed by the level-`0` Basic-Verifier. -/
theorem chainRand_sub_le_randBits {B₀ c c₀ cIn m : ℕ} {γ ρ₀ : ℝ} {rIn d : ℕ → ℕ → ℕ}
    (hrand : ∀ i x : ℕ, rIn i x ≤ mainConstructLevelRandExponent B₀ c c₀ cIn m x γ
      (mainConstructRetention c₀ γ ^ i * ρ₀) 1) (q₀ r₀ base levels : ℕ) :
    chainRand rIn d q₀ r₀ levels - base ≤
      (r₀ - base) + ∑ i ∈ Finset.range levels,
        (mainConstructLevelRandBits B₀ c c₀ cIn m (chainQuery d q₀ i) γ
            (mainConstructRetention c₀ γ ^ i * ρ₀) +
          Nat.clog 2 (c₀ * decisionBudget cIn (chainQuery d q₀ i)) + 1) :=
  chainRand_sub_le_of_rIn_le
    (fun i x => (hrand i x).trans (mainConstructLevelRandExponent_le B₀ c c₀ cIn m x γ _)) levels

end

end
end PCP.BGHSV05
