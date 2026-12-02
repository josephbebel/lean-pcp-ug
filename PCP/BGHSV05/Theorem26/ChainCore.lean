import PCP.BGHSV05.VerifierSpec
import PCP.BGHSV05.Circuit.Presentation

/-! Verifier composition and its parameter recurrences. -/

namespace PCP.BGHSV05

noncomputable section

/-! ## How much randomness overhead Theorem 2.6 allows

`exists_theorem26` is quantified over *every* `Theorem26EpsilonAdmissible` `ε`, so its randomness
clause has to hold in particular at the smallest admissible one, `theorem26EpsilonLowerBound`. The
lemmas here evaluate the displayed `A`-bound there and find it to be `O((log log T)²)` — far below
`log₂ T`. That is what decides which finite control Theorem 2.6 can be built on; see
`exists_bghsv2HatMultiAlgCSP` and `exists_sourceHatMultiAlgCSP`. -/

/-- `theorem25Log` is at least `1`. -/
theorem theorem25Log_pos (T : ℕ → ℕ) (m : ℕ) : 0 < theorem25Log T m := by
  dsimp [theorem25Log]; omega

/-- `theorem25LogLog` is at least `1`. -/
theorem theorem25LogLog_pos (T : ℕ → ℕ) (m : ℕ) : 0 < theorem25LogLog T m := by
  dsimp [theorem25LogLog]; omega

/-- `theorem26LogLogLog` is at least `1`. -/
theorem theorem26LogLogLog_pos (T : ℕ → ℕ) (m : ℕ) : 0 < theorem26LogLogLog T m := by
  dsimp [theorem26LogLogLog]; omega

/-- `log₂ T ≤ 2 ^ (log₂ log₂ T)`, in the regularized logarithms: the defining relation between
`theorem25Log` and `theorem25LogLog`. -/
theorem theorem25Log_le_two_pow_theorem25LogLog (T : ℕ → ℕ) (m : ℕ) :
    theorem25Log T m ≤ 2 ^ theorem25LogLog T m :=
  le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) _)

/-- `2 ^ (log₂ log₂ log₂ T) ≤ 2·(log₂ log₂ T + 1)`, the reverse relation between
`theorem26LogLogLog` and `theorem25LogLog`. -/
theorem two_pow_theorem26LogLogLog_le (T : ℕ → ℕ) (m : ℕ) :
    2 ^ theorem26LogLogLog T m ≤ 2 * (theorem25LogLog T m + 1) := by
  have h : 2 ^ Nat.log 2 (theorem25LogLog T m + 1) ≤ theorem25LogLog T m + 1 :=
    Nat.pow_log_le_self 2 (by omega)
  calc 2 ^ theorem26LogLogLog T m
      = 2 * 2 ^ Nat.log 2 (theorem25LogLog T m + 1) := by
        dsimp [theorem26LogLogLog]; ring
    _ ≤ 2 * (theorem25LogLog T m + 1) := by omega

/-- The smallest admissible `ε` is positive. -/
theorem theorem26EpsilonLowerBound_pos (T : ℕ → ℕ) (m : ℕ) :
    0 < theorem26EpsilonLowerBound T m := by
  have h1 : (0 : ℝ) < (theorem26LogLogLog T m : ℝ) := by
    exact_mod_cast theorem26LogLogLog_pos T m
  have h2 : (0 : ℝ) < (theorem25LogLog T m : ℝ) := by
    exact_mod_cast theorem25LogLog_pos T m
  dsimp [theorem26EpsilonLowerBound]
  positivity

/-- Twice the smallest admissible `ε` is `log₂log₂log₂ T / log₂log₂ T`. -/
theorem two_mul_theorem26EpsilonLowerBound (T : ℕ → ℕ) (m : ℕ) :
    2 * theorem26EpsilonLowerBound T m =
      (theorem26LogLogLog T m : ℝ) / (theorem25LogLog T m : ℝ) := by
  have h2 : (0 : ℝ) < (theorem25LogLog T m : ℝ) := by
    exact_mod_cast theorem25LogLog_pos T m
  dsimp [theorem26EpsilonLowerBound]
  field_simp

/-- **The exponent bound**: at the smallest admissible `ε`, `(log₂ T)^{2ε}` is only
`O(log₂ log₂ T)`, because `log₂ T ≤ 2^{log₂log₂ T}` turns the exponent `log₂log₂log₂ T / log₂log₂ T`
into the exponent `log₂log₂log₂ T` of the base `2`. -/
theorem rpow_theorem25Log_two_mul_epsilonLowerBound_le (T : ℕ → ℕ) (m : ℕ) :
    Real.rpow (theorem25Log T m : ℝ) (2 * theorem26EpsilonLowerBound T m) ≤
      2 * ((theorem25LogLog T m : ℝ) + 1) := by
  set Λ : ℕ := theorem25Log T m with hΛ
  set lam : ℕ := theorem25LogLog T m with hlam
  set mu : ℕ := theorem26LogLogLog T m with hmu
  have hlamR : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast theorem25LogLog_pos T m
  have hbase : (Λ : ℝ) ≤ (2 : ℝ) ^ (lam : ℝ) := by
    have h := theorem25Log_le_two_pow_theorem25LogLog T m
    have h' : (Λ : ℝ) ≤ ((2 ^ lam : ℕ) : ℝ) := by exact_mod_cast h
    simpa [Real.rpow_natCast] using h'
  have hexp : (0 : ℝ) ≤ 2 * theorem26EpsilonLowerBound T m :=
    le_of_lt (by linarith [theorem26EpsilonLowerBound_pos T m])
  have hstep :
      (Λ : ℝ) ^ (2 * theorem26EpsilonLowerBound T m) ≤
        ((2 : ℝ) ^ (lam : ℝ)) ^ (2 * theorem26EpsilonLowerBound T m) :=
    Real.rpow_le_rpow (by positivity) hbase hexp
  have hmul : (lam : ℝ) * (2 * theorem26EpsilonLowerBound T m) = (mu : ℝ) := by
    rw [two_mul_theorem26EpsilonLowerBound T m, ← hlam, ← hmu]
    field_simp
  have hcollapse :
      ((2 : ℝ) ^ (lam : ℝ)) ^ (2 * theorem26EpsilonLowerBound T m) = (2 : ℝ) ^ (mu : ℝ) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hmul]
  have hfinal : (2 : ℝ) ^ (mu : ℝ) ≤ 2 * ((lam : ℝ) + 1) := by
    have h := two_pow_theorem26LogLogLog_le T m
    have h' : ((2 ^ mu : ℕ) : ℝ) ≤ ((2 * (lam + 1) : ℕ) : ℝ) := by exact_mod_cast h
    simpa [Real.rpow_natCast] using h'
  rw [hcollapse] at hstep
  have hres : (Λ : ℝ) ^ (2 * theorem26EpsilonLowerBound T m) ≤ 2 * ((lam : ℝ) + 1) := by
    linarith
  exact hres

/-- The same bound at the un-doubled exponent, by monotonicity of `x ↦ Λ^x` for `Λ ≥ 1`. -/
theorem rpow_theorem25Log_epsilonLowerBound_le (T : ℕ → ℕ) (m : ℕ) :
    Real.rpow (theorem25Log T m : ℝ) (theorem26EpsilonLowerBound T m) ≤
      2 * ((theorem25LogLog T m : ℝ) + 1) := by
  have hΛ1 : (1 : ℝ) ≤ (theorem25Log T m : ℝ) := by
    exact_mod_cast theorem25Log_pos T m
  have hmono :
      Real.rpow (theorem25Log T m : ℝ) (theorem26EpsilonLowerBound T m) ≤
        Real.rpow (theorem25Log T m : ℝ) (2 * theorem26EpsilonLowerBound T m) :=
    Real.rpow_le_rpow_of_exponent_le hΛ1
      (by linarith [theorem26EpsilonLowerBound_pos T m])
  exact hmono.trans (rpow_theorem25Log_two_mul_epsilonLowerBound_le T m)

/-- The reciprocal of the smallest admissible `ε` is at most `2·log₂log₂ T`. -/
theorem one_div_theorem26EpsilonLowerBound_le (T : ℕ → ℕ) (m : ℕ) :
    (1 : ℝ) / theorem26EpsilonLowerBound T m ≤ 2 * (theorem25LogLog T m : ℝ) := by
  have hmu : (1 : ℝ) ≤ (theorem26LogLogLog T m : ℝ) := by
    exact_mod_cast theorem26LogLogLog_pos T m
  have hlam : (0 : ℝ) < (theorem25LogLog T m : ℝ) := by
    exact_mod_cast theorem25LogLog_pos T m
  have hval : (1 : ℝ) / theorem26EpsilonLowerBound T m =
      2 * (theorem25LogLog T m : ℝ) / (theorem26LogLogLog T m : ℝ) := by
    dsimp [theorem26EpsilonLowerBound]
    field_simp
  rw [hval]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The arithmetic step of `theorem26_displayed_overhead_le`. -/
theorem theorem26_overhead_arith {a b c l : ℝ} (hl : 1 ≤ l)
    (ha : a ≤ 2 * (l + 1)) (hb : b ≤ 2 * l) (hc : c ≤ 2 * (l + 1)) :
    a + (b + c) * l ≤ 6 * (l + 1) ^ 2 := by
  nlinarith

/-- **Theorem 2.6's displayed randomness overhead, at the smallest admissible `ε`.**

`Theorem26ParameterBounds` requires
`A m ≤ cA · ((log₂T)^{2ε} + (1/ε + (log₂T)^{ε})·log₂log₂T)` eventually, and `exists_theorem26` is
quantified over every admissible `ε`, hence must satisfy it at `ε = theorem26EpsilonLowerBound`.
There the whole bracket collapses to `O((log₂ log₂ T)²)`:

* `(log₂T)^{2ε} ≤ 2·(log₂log₂T + 1)` (`rpow_theorem25Log_two_mul_epsilonLowerBound_le`);
* `1/ε ≤ 2·log₂log₂T` (`one_div_theorem26EpsilonLowerBound_le`);
* `(log₂T)^{ε} ≤ 2·(log₂log₂T + 1)` (`rpow_theorem25Log_epsilonLowerBound_le`).

**Consequence.** A construction whose randomness overhead is `A = Θ(log₂ T)` cannot satisfy
Theorem 2.6, because `theorem25Log T m` is exponential in `theorem25LogLog T m` and therefore
eventually exceeds `6·cA·(theorem25LogLog T m + 1)²` for every constant `cA`, whenever `T` is
unbounded. That is exactly the overhead the universal hat control incurs, which is why Theorem 2.6
uses `exists_sourceHatMultiAlgCSP` and not `exists_bghsv2HatMultiAlgCSP`. -/
theorem theorem26_displayed_overhead_le (T : ℕ → ℕ) (cA m : ℕ) :
    (cA : ℝ) *
      (Real.rpow (theorem25Log T m : ℝ) (2 * theorem26EpsilonLowerBound T m) +
        ((1 : ℝ) / theorem26EpsilonLowerBound T m +
          Real.rpow (theorem25Log T m : ℝ) (theorem26EpsilonLowerBound T m)) *
          (theorem25LogLog T m : ℝ)) ≤
      6 * (cA : ℝ) * ((theorem25LogLog T m : ℝ) + 1) ^ 2 := by
  have hl : (1 : ℝ) ≤ (theorem25LogLog T m : ℝ) := by
    exact_mod_cast theorem25LogLog_pos T m
  have hbracket := theorem26_overhead_arith hl
    (rpow_theorem25Log_two_mul_epsilonLowerBound_le T m)
    (one_div_theorem26EpsilonLowerBound_le T m)
    (rpow_theorem25Log_epsilonLowerBound_le T m)
  have hcA : (0 : ℝ) ≤ (cA : ℝ) := Nat.cast_nonneg _
  nlinarith

/-! ## Robust verifier specifications

Lemma 7.3 does not take a bare `VerifierSpecification`: as the paper says ("to facilitate
composition, following [BGH+04a] we insist on robust soundness"), the outer object must carry
Definition 2.6 robust soundness, and the composed object must carry it again in order to be
composed further. `PCP.BGHSV04.compositionTheorem` takes the robustness of its outer argument as a
hypothesis but hides its output behind a `Nonempty`, so composition chains need this bundled form
together with `PCP.BGHSV04.composedPCPPVerifier_robustSoundnessProb`, which supplies the robustness
of the composed verifier. -/

/-- A verifier specification together with its Definition-2.6 robust-soundness guarantee.

This is exactly `VerifierSpecification` plus the `RobustSoundnessProb ρ s` property of its
underlying PCPP verifier; it introduces no new assumption, it only keeps the property attached to
the verifier it is about, so that a chain of compositions can keep re-using it. -/
structure RobustVerifierSpec (X : Type) (K proofLen answerBits queryCount : ℕ) (Rand : Type)
    [Fintype Rand] (L : PCP.BGHSV04.PairLanguage X K answerBits) (δ s ρ : ℝ)
    (perQueryTimeBound decisionTimeBound : ℕ) where
  /-- The underlying verifier specification (Definition 7.1). -/
  toSpec : VerifierSpecification X K proofLen answerBits queryCount Rand L δ s
    perQueryTimeBound decisionTimeBound
  /-- Robust soundness (Definition 2.6) of that verifier, at robustness parameter `ρ`. -/
  robust : toSpec.toPCPPVerifier.RobustSoundnessProb ρ s

/-- A robust verifier specification **together with a circuit for its own local decision
predicate inside the paper's decision-complexity budget**.

This is the object the composition chain passes from level to level. The extra field is not an
assumption about the verifier's environment: it is a property of the verifier itself, and every
level's *language* is the previous level's decision predicate
(`PCP.BGHSV04.compositionInnerLang`), so carrying it is exactly what lets the ingredient be applied
at the next level. `DecisionPresented.composed` and `DecisionPresented.reindexRand`
(`PCP.BGHSV05.Circuit.Presentation`) reproduce it across one composition. -/
structure PresentedRobustVerifierSpec (cIn : ℕ) (X : Type) (K proofLen queryCount : ℕ)
    (Rand : Type) [Fintype Rand] (L : PCP.BGHSV04.PairLanguage X K 1) (δ s ρ : ℝ)
    (perQueryTimeBound decisionTimeBound : ℕ)
    extends RobustVerifierSpec X K proofLen 1 queryCount Rand L δ s ρ
      perQueryTimeBound decisionTimeBound where
  /-- The verifier's local decision predicate is decided within
  `decisionBudget cIn queryCount`. -/
  decisionPresented : CircuitPresentedWithin (decisionBudget cIn) (X × Rand) queryCount
    (PCP.BGHSV04.compositionInnerLang toSpec.toPCPPVerifier)

/-- The "inner verifier construction, applicable uniformly at the required size" ingredient of
Stage I, in the robust and size-parameterized form the chain needs.

**Indexed by the composition level, not by a proximity interval.** `ℓIn i`, `rIn i` and `d i` are
the inner construction's proof length, randomness and decision (= query) complexity at level `i`,
as functions of the size of the statement it is applied to; and at level `i` the proximity
parameter is the single value `θ^i·ρ₀`, the robustness the chain has reached after `i`
compositions.  This is the paper's "we will use the largest possible proximity parameter for the
inner verifier in each step", read literally: `iterate_composeRobust` hands the ingredient the
`levels` values `θ^i·ρ₀`, `i < levels`, and nothing else.  The factor `θ` is the robustness retained
by one application of the inner construction; keeping it explicit is necessary because restricting
the Main Construct from Circuit Value to a presented language loses the presentation factor in
addition to the Main Construct's own `1 - γ` factor.

**Why the level index, and not an interval `[δmin, δmax]`.**  A form of this predicate that held
`ℓIn bound`, `rIn bound` and `d bound` fixed while quantifying `δ₂` over an interval `[δmin, δmax]`
would not be witnessable.  `PCP.BGHSV04.exists_generalMainConstructFixed` bounds its query count
only by `(m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2)^c·2^{blockHeight m n}`; concretely its Lemma 2.11 walk
length `goldreichWalkLengthBound s γ (γ·(1-γ/3)²·δ/3) = ⌈2/(γ(1-s))⌉ + ⌈2/(γ·slack²)⌉ + 1`
carries a `1/δ²`, so its `proofLen`, `queryCount` and `Rand` are functions of `bound` **and** `δ₂`,
not of `bound` alone.  Neither monotonicity direction repairs that: running the ingredient at `δmin`
and raising the proximity by `RobustVerifierSpec.weakenProximity` leaves the robustness at
`θ·δmin` where `θ·δ₂` is demanded, and running it at `δ₂` gives the right robustness at a *smaller*
query count, which cannot be padded up without the local-view dilution
`isFarFromLanguage_circuitValueLanguage_le_ratio` measures.  Quantifying over the `levels` values
the chain uses costs nothing, and `exists_robustInnerFamily_of_levelParams` below shows that a
per-level, per-size existential is enough to build the family.

**No proximity floor or cap is needed.**  A floor `δmin` would be needed for a fixed query
complexity, since a robust PCPP with a fixed query complexity cannot have an arbitrarily small
proximity parameter (see
`PCP.BGHSV04.PCPPVerifier.queryCount_mul_coordinateNoiseRadius_ge_farProb_mul_rejection`,
the finite form of the paper's `q > ε·γ/δ'` bound); here the query complexity depends on the level,
and the `levels` proximity values are finitely many, each with its own `d i`.  A cap `δmax` would be
needed because every robust PCPP for Circuit Value in this library carries `δ ≤ γ/c`
(`PCP.BGHSV04.exists_mainConstruct`, `PCP.BGHSV04.exists_generalMainConstruct`), strictly below `1`;
the level form asks for a witness only at `θ^i·ρ₀ ≤ ρ₀`, so whoever proves the family chooses `ρ₀`
inside the window.  Correspondingly the composition side condition `δ₂ ≤ ρ₁` in
`iterate_composeRobust` is `le_rfl`.

**The statement length is `bound` exactly, not `K' ≤ bound`.** `composeRobustVerifierSpecs` applies
the ingredient only at `K' = q₁ = bound`, the outer verifier's decision complexity.  A `K' ≤ bound`
form would ask for strictly more than the chain uses, in a direction that costs: a verifier making
`d bound` queries into a shorter `K'`-coordinate input must repeat queries, and at a general
`K' < bound` the per-coordinate multiplicities differ by one, so the local view's relative distance
can fall to roughly half the input's, which the `(1-γ)` factor in the robustness clause cannot
absorb for small `γ`.  At `bound` exactly the terminal ingredient
`exists_readAll_presentedRobustVerifierSpec` (`PCP.BGHSV05.Theorem26.MultiCSP`) matches the
required query count `d bound = bound`.

**The circuit hypothesis.**  The ingredient is quantified only over pair languages on `bound` bits
that arrive with a decision circuit inside `decisionBudget cIn bound`.  That restriction is forced:
`generalMainConstruct_size_hypothesis_false_of_dilutedProximity`
(`PCP.BGHSV05.Theorem26.MultiCSP`) shows that presenting a *generic* predicate on `K'` bits as
Circuit Value costs a factor `K'/n ≤ K'/2^{K'}` of proximity, and that at such a proximity
parameter the Main Construct's size hypothesis is unsatisfiable for every `m ≥ 1`.  With a
circuit of size `≤ cIn·K'` the same presentation costs only the constant factor `1/cIn`
(`isFarFromLanguage_toCircuitValueInput`, `one_div_le_div_of_le_mul`), and the repetition-coded
presentation of `PCP.BGHSV05.Theorem26.RepetitionCircuitValue` brings the loss at the budget
`decisionBudget cIn` down to a universal constant.

The hypothesis is available along the chain: `composeRobustVerifierSpecs` applies the ingredient
exactly to `PCP.BGHSV04.compositionInnerLang Vout`, the *outer verifier's own decision predicate*,
which is the verifier the previous level produced, and the ingredient hands that verifier back
together with a circuit for its decision predicate
(`PresentedRobustVerifierSpec.decisionPresented`).  So the hypothesis at level `i+1` is discharged
by the conclusion at level `i`; see `iterate_composeRobust`, whose induction carries exactly this
datum.  BGHSV04a Stage I applies its inner verifier to the outer verifier's decision *circuit*
for the same reason. -/
def RobustInnerFamily (cIn : ℕ) (ℓIn rIn d : ℕ → ℕ → ℕ) (θ γ ρ₀ : ℝ) (levels : ℕ) : Prop :=
  ∀ i : ℕ, i < levels →
    ∀ (bound : ℕ) (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
      DecisionComplexityPresented cIn X' bound L' →
        Nonempty (PresentedRobustVerifierSpec cIn X' bound (ℓIn i bound) (d i bound)
          (Fin (2 ^ rIn i bound)) L' (θ ^ i * ρ₀) γ (θ ^ (i + 1) * ρ₀) 1 1)

/-- **A per-level, per-size existential is enough to build the family.**

The ingredient's proof length, query count and randomness carrier may be chosen *after* the level
`i` and the statement size `bound` are known, which is what
`PCP.BGHSV04.exists_generalMainConstructFixed` (and hence
`exists_mainConstruct_budgetChainLevel_powTwoRand`) delivers, since they are functions of the
proximity parameter as well as of `bound`.  The proof is `choose`. -/
theorem exists_robustInnerFamily_of_levelParams {cIn levels : ℕ} {θ γ ρ₀ : ℝ}
    (h : ∀ i : ℕ, i < levels → ∀ bound : ℕ,
      ∃ pl qc r : ℕ, ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
        DecisionComplexityPresented cIn X' bound L' →
          Nonempty (PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
            (θ ^ i * ρ₀) γ (θ ^ (i + 1) * ρ₀) 1 1)) :
    ∃ ℓIn rIn d : ℕ → ℕ → ℕ, RobustInnerFamily cIn ℓIn rIn d θ γ ρ₀ levels := by
  classical
  have h' : ∀ i bound : ℕ, ∃ pl qc r : ℕ, i < levels →
      ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
        DecisionComplexityPresented cIn X' bound L' →
          Nonempty (PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
            (θ ^ i * ρ₀) γ (θ ^ (i + 1) * ρ₀) 1 1) := by
    intro i bound
    by_cases hi : i < levels
    · obtain ⟨pl, qc, r, hspec⟩ := h i hi bound
      exact ⟨pl, qc, r, fun _ => hspec⟩
    · exact ⟨0, 0, 0, fun hlt => absurd hlt hi⟩
  choose pl qc r hspec using h'
  exact ⟨pl, r, qc, fun i hi bound => hspec i bound hi⟩

/-- Forgetting robustness and the decision circuit turns the chain ingredient into
`PCP.BGHSV04.HasPCPPVerifierOfSize`, the shape `PCP.BGHSV04.compositionTheorem` uses, but only on
the circuit-presented languages the family is quantified over, which is why the conclusion is the
*restricted* form of `HasPCPPVerifierOfSize` spelled out here rather than that predicate itself.
`PCP.BGHSV04.compositionTheorem` asks for the unrestricted form, so it is
`composeRobustVerifierSpecs` (which goes through `PCP.BGHSV04.composedPCPPVerifier` directly, at the
single language the composition needs) and not `compositionTheorem` that the chain uses. -/
theorem hasPCPPVerifierOfSize_of_robustInnerFamily {cIn : ℕ} {ℓIn rIn d : ℕ → ℕ → ℕ}
    {θ γ ρ₀ : ℝ} {levels : ℕ} (h : RobustInnerFamily cIn ℓIn rIn d θ γ ρ₀ levels)
    (i : ℕ) (hi : i < levels) (bound : ℕ) :
    ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
      DecisionComplexityPresented cIn X' bound L' →
        ∃ (Rand : Type) (_ : Fintype Rand),
          Nonempty (PCP.BGHSV04.PCPPVerifier X' bound (ℓIn i bound) 1 (d i bound) Rand L'
            (θ ^ i * ρ₀) γ) := by
  intro X' L' hpres
  obtain ⟨V⟩ := h i hi bound X' L' hpres
  exact ⟨Fin (2 ^ rIn i bound), inferInstance, ⟨V.toSpec.toPCPPVerifier⟩⟩

/-! ## Lemma 7.3 at the displayed parameters -/

/-- **Lemma 7.3** (composition of verifier specifications), with the robustness of the *composed*
specification carried, and with the random carrier and proof length at the paper's displayed
parameters.

Compared with `composeVerifierSpecifications`, this adds exactly one thing: the
composed specification is again robustly sound, at the inner verifier's robustness `ρ₂`. That is
the clause of the paper's parameter list ("robustness parameter `ρ'(T) = ρ₂(d₁(T))`") that makes
repeated composition possible at all, and `PCP.BGHSV04.compositionTheorem` — which produces only a
`Nonempty` of the composed verifier — cannot supply it.

The proof therefore goes through `PCP.BGHSV04.composedPCPPVerifier`, the *named* form of the very
verifier `compositionTheorem` builds, and `PCP.BGHSV04.composedPCPPVerifier_robustSoundnessProb`,
which is BGHSV04a Theorem 2.7's robustness clause: on the composed random string `(R₁, R₂)` the
composed local view *is* the inner verifier's local view, so the composed distance to acceptance is
the inner one, and the event that it is `≤ ρ₂` is contained in the union of the outer "bad `R₁`"
event (probability `≤ s₁`, by `Vout.robust` and `hδ₂ : δ₂ ≤ ρ₁`) and, on each good `R₁`, the inner
robust-soundness event (probability `≤ s₂`).

The two displayed-parameter conversions are pure bookkeeping:
`Fintype.card (Fin (2 ^ r₁)) = 2 ^ r₁` for the proof length, and the relabelling
`Fin (2 ^ (r₁ + r₂)) ≃ Fin (2 ^ r₁) × Fin (2 ^ r₂)` for the random carrier
(`PCP.BGHSV04.PCPPVerifier.reindexRand`, which preserves robust soundness). -/
theorem composeRobustVerifierSpecs {cIn : ℕ} {X : Type} {K proofLen₁ q₁ r₁ : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} {δ₁ s₁ ρ₁ : ℝ} {perQ₁ dec₁ : ℕ}
    (Vout : PresentedRobustVerifierSpec cIn X K proofLen₁ q₁ (Fin (2 ^ r₁)) L δ₁ s₁ ρ₁ perQ₁ dec₁)
    {proofLen₂ q₂ r₂ perQ₂ dec₂ : ℕ} {δ₂ s₂ ρ₂ : ℝ}
    (hVin : ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' q₁ 1),
      DecisionComplexityPresented cIn X' q₁ L' →
        Nonempty (PresentedRobustVerifierSpec cIn X' q₁ proofLen₂ q₂ (Fin (2 ^ r₂)) L' δ₂ s₂ ρ₂
          perQ₂ dec₂))
    (hδ₂ : δ₂ ≤ ρ₁) (hs₂0 : 0 ≤ s₂) (hs₂1 : s₂ ≤ 1) :
    Nonempty (PresentedRobustVerifierSpec cIn X K (proofLen₁ + 2 ^ r₁ * proofLen₂) q₂
      (Fin (2 ^ (r₁ + r₂))) L δ₁ (s₁ + s₂) ρ₂ (perQ₁ + perQ₂) (dec₁ + dec₂)) := by
  classical
  have : Nonempty (Fin (2 ^ r₁)) := ⟨⟨0, Nat.two_pow_pos r₁⟩⟩
  obtain ⟨V2⟩ := hVin (X × Fin (2 ^ r₁))
    (PCP.BGHSV04.compositionInnerLang Vout.toSpec.toPCPPVerifier) Vout.decisionPresented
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
  have hres : Nonempty (PresentedRobustVerifierSpec cIn X K
      (proofLen₁ + Fintype.card (Fin (2 ^ r₁)) * proofLen₂) q₂
      (Fin (2 ^ (r₁ + r₂))) L δ₁ (s₁ + s₂) ρ₂ (perQ₁ + perQ₂) (dec₁ + dec₂)) :=
    ⟨⟨⟨⟨(PCP.BGHSV04.composedPCPPVerifier Vout.toSpec.toPCPPVerifier Vout.robust
          V2.toSpec.toPCPPVerifier hδ₂ hs₂0 hs₂1).reindexRand e⟩,
      PCP.BGHSV04.PCPPVerifier.reindexRand_robustSoundnessProb _ e hrob⟩, hdec⟩⟩
  simpa using hres

/-! ## The parameter recursions of the chain -/

/-- Query (= decision) complexity after `i` compositions with an ingredient whose decision
complexity at statement size `b` is `d b`. This is the paper's `d_{i+1}(n) = d₀(d_i(n))`. -/
def chainQuery (d : ℕ → ℕ → ℕ) (q₀ : ℕ) : ℕ → ℕ
  | 0 => q₀
  | i + 1 => d i (chainQuery d q₀ i)

/-- Randomness complexity after `i` compositions: the paper's `r_{i+1}(n) = r_i(n) + r₀(d_i(n))`. -/
def chainRand (rIn d : ℕ → ℕ → ℕ) (q₀ r₀ : ℕ) : ℕ → ℕ
  | 0 => r₀
  | i + 1 => chainRand rIn d q₀ r₀ i + rIn i (chainQuery d q₀ i)

/-- Proof length after `i` compositions: the paper's `ℓ'(T) = ℓ₁(T) + 2^{r₁(T)}·ℓ₂(d₁(T))`. -/
def chainProofLen (ℓIn rIn d : ℕ → ℕ → ℕ) (q₀ r₀ ℓ₀ : ℕ) : ℕ → ℕ
  | 0 => ℓ₀
  | i + 1 => chainProofLen ℓIn rIn d q₀ r₀ ℓ₀ i
      + 2 ^ chainRand rIn d q₀ r₀ i * ℓIn i (chainQuery d q₀ i)

@[simp] theorem chainQuery_zero (d : ℕ → ℕ → ℕ) (q₀ : ℕ) : chainQuery d q₀ 0 = q₀ := rfl

@[simp] theorem chainQuery_succ (d : ℕ → ℕ → ℕ) (q₀ i : ℕ) :
    chainQuery d q₀ (i + 1) = d i (chainQuery d q₀ i) := rfl

@[simp] theorem chainRand_zero (rIn d : ℕ → ℕ → ℕ) (q₀ r₀ : ℕ) :
    chainRand rIn d q₀ r₀ 0 = r₀ := rfl

@[simp] theorem chainRand_succ (rIn d : ℕ → ℕ → ℕ) (q₀ r₀ i : ℕ) :
    chainRand rIn d q₀ r₀ (i + 1) =
      chainRand rIn d q₀ r₀ i + rIn i (chainQuery d q₀ i) := rfl

@[simp] theorem chainProofLen_zero (ℓIn rIn d : ℕ → ℕ → ℕ) (q₀ r₀ ℓ₀ : ℕ) :
    chainProofLen ℓIn rIn d q₀ r₀ ℓ₀ 0 = ℓ₀ := rfl

@[simp] theorem chainProofLen_succ (ℓIn rIn d : ℕ → ℕ → ℕ) (q₀ r₀ ℓ₀ i : ℕ) :
    chainProofLen ℓIn rIn d q₀ r₀ ℓ₀ (i + 1) =
      chainProofLen ℓIn rIn d q₀ r₀ ℓ₀ i
        + 2 ^ chainRand rIn d q₀ r₀ i * ℓIn i (chainQuery d q₀ i) := rfl

/-! ## Running the chain -/

/-- Every proximity parameter the chain hands its ingredient stays under the ingredient's cap.

The chain's level-`i` proximity parameter is `θ^i·ρ₀`, which never exceeds `ρ₀` when
`0 ≤ θ ≤ 1`; so a single inequality `ρ₀ ≤ δmax` on the *base* robustness discharges an
ingredient-side proximity cap `δmax` at every level. -/
theorem pow_retention_mul_le_cap {θ ρ₀ δmax : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hρ₀0 : 0 ≤ ρ₀) (hcap : ρ₀ ≤ δmax) (i : ℕ) : θ ^ i * ρ₀ ≤ δmax := by
  have hpowle : θ ^ i ≤ 1 := pow_le_one₀ hθ0 hθ1
  nlinarith

/-- **Stage I of BGHSV04a Theorem 3.3**, transplanted to verifier specifications.

Composing the base specification with the ingredient family `i` times yields a specification whose
soundness error is `s₀ + i·γ` and whose robustness is `θ^i·ρ₀` (the paper's invariants (3) and
(4)), at the parameters recorded by `chainProofLen`, `chainQuery` and `chainRand`.

At every level the inner verifier's proximity parameter is set to the current outer verifier's
robustness, which is the paper's "largest possible proximity parameter" rule; that is why the
robustness decays by exactly one factor of `θ` per level.  Since `RobustInnerFamily` is indexed by
that level, the composition side condition `δ₂ ≤ ρ₁` is `le_rfl`, and no proximity floor or cap
hypotheses are needed.

**Where the ingredient's circuit hypothesis is discharged.** The induction carries a
`PresentedRobustVerifierSpec`, i.e. a verifier *together with* a circuit presentation of its
decision predicate. At level `i+1` the ingredient is applied to `compositionInnerLang` of the
level-`i` verifier, which is that very decision predicate, so the hypothesis is supplied by the
induction hypothesis; and `composeRobustVerifierSpecs` hands the datum back for the composed
verifier via `DecisionPresented.composed`. Nothing outside the chain is assumed. -/
theorem iterate_composeRobust {cIn : ℕ} {X : Type} {K q₀ r₀ ℓ₀ : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} {δ s₀ ρ₀ θ γ : ℝ} {ℓIn rIn d : ℕ → ℕ → ℕ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hbase : Nonempty (PresentedRobustVerifierSpec cIn X K ℓ₀ q₀ (Fin (2 ^ r₀)) L δ s₀ ρ₀ 1 1))
    {levels : ℕ} (hinner : RobustInnerFamily cIn ℓIn rIn d θ γ ρ₀ levels) :
    ∀ i : ℕ, i ≤ levels →
      Nonempty (PresentedRobustVerifierSpec cIn X K (chainProofLen ℓIn rIn d q₀ r₀ ℓ₀ i)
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
      have hcomp := composeRobustVerifierSpecs (r₂ := rIn i (chainQuery d q₀ i)) V
        (hinner i hle (chainQuery d q₀ i))
        (le_refl (θ ^ i * ρ₀)) hγ0 (by linarith)
      have hs : s₀ + ((i : ℝ) + 1) * γ = s₀ + (i : ℝ) * γ + γ := by ring
      rw [chainProofLen_succ, chainQuery_succ, chainRand_succ]
      push_cast
      rw [hs]
      exact hcomp

/-! ## The parameter accounting

These are the paper's Stage-I invariants, in the form the Theorem 2.6 budget uses. -/

/-- **Invariant (5)**, `2^{r_i}·d_i ≤ b^i·(2^{r₀}·q₀)`.

`b` is the paper's `b(n,m) = 2^{r₀(ℓ)}·d₀(ℓ)/ℓ`: the factor by which one composition can inflate
the product of randomness and decision complexity. It is exactly this telescoping — with the inner
randomness evaluated at the *outer* decision complexity, not at the original instance size — that
keeps the composed randomness inside Theorem 2.6's `log₂ T + A` budget. -/
theorem chainRand_pow_mul_chainQuery_le {rIn d : ℕ → ℕ → ℕ} {q₀ r₀ b : ℕ}
    (hb : ∀ i x, 2 ^ rIn i x * d i x ≤ b * x) :
    ∀ i : ℕ, 2 ^ chainRand rIn d q₀ r₀ i * chainQuery d q₀ i ≤ b ^ i * (2 ^ r₀ * q₀) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
      have hstep :
          2 ^ chainRand rIn d q₀ r₀ (i + 1) * chainQuery d q₀ (i + 1) =
            2 ^ chainRand rIn d q₀ r₀ i *
              (2 ^ rIn i (chainQuery d q₀ i) * d i (chainQuery d q₀ i)) := by
        rw [chainRand_succ, chainQuery_succ, pow_add]
        ring
      rw [hstep]
      calc
        2 ^ chainRand rIn d q₀ r₀ i *
            (2 ^ rIn i (chainQuery d q₀ i) * d i (chainQuery d q₀ i))
            ≤ 2 ^ chainRand rIn d q₀ r₀ i * (b * chainQuery d q₀ i) :=
              Nat.mul_le_mul_left _ (hb _ _)
        _ = b * (2 ^ chainRand rIn d q₀ r₀ i * chainQuery d q₀ i) := by ring
        _ ≤ b * (b ^ i * (2 ^ r₀ * q₀)) := Nat.mul_le_mul_left _ ih
        _ = b ^ (i + 1) * (2 ^ r₀ * q₀) := by ring

/-- The chain's proof length never exceeds `2^{r_i}·q_i`, which is the shape
`Theorem26ParameterBounds` records.

The hypothesis on the ingredient — that its own statement length plus its proof length is at most
its randomness times its decision complexity — is the standard "the proof is at most one block per
random string" bound, and it is what makes the invariant reproduce itself across
`ℓ_{i+1} = ℓ_i + 2^{r_i}·ℓIn(q_i)`. -/
theorem chainProofLen_le_pow_mul_chainQuery {ℓIn rIn d : ℕ → ℕ → ℕ} {q₀ r₀ ℓ₀ : ℕ}
    (hbase : ℓ₀ ≤ 2 ^ r₀ * q₀) (hin : ∀ i x, x + ℓIn i x ≤ 2 ^ rIn i x * d i x) :
    ∀ i : ℕ, chainProofLen ℓIn rIn d q₀ r₀ ℓ₀ i ≤
      2 ^ chainRand rIn d q₀ r₀ i * chainQuery d q₀ i := by
  intro i
  induction i with
  | zero => simpa using hbase
  | succ i ih =>
      have hkey :
          chainQuery d q₀ i + ℓIn i (chainQuery d q₀ i) ≤
            2 ^ rIn i (chainQuery d q₀ i) * d i (chainQuery d q₀ i) := hin _ _
      have hmul :
          2 ^ chainRand rIn d q₀ r₀ i *
              (chainQuery d q₀ i + ℓIn i (chainQuery d q₀ i)) ≤
            2 ^ chainRand rIn d q₀ r₀ i *
              (2 ^ rIn i (chainQuery d q₀ i) * d i (chainQuery d q₀ i)) :=
        Nat.mul_le_mul_left _ hkey
      have hgoal :
          2 ^ chainRand rIn d q₀ r₀ (i + 1) * chainQuery d q₀ (i + 1) =
            2 ^ chainRand rIn d q₀ r₀ i *
              (2 ^ rIn i (chainQuery d q₀ i) * d i (chainQuery d q₀ i)) := by
        rw [chainRand_succ, chainQuery_succ, pow_add]
        ring
      rw [chainProofLen_succ, hgoal]
      have hsplit :
          2 ^ chainRand rIn d q₀ r₀ i *
              (chainQuery d q₀ i + ℓIn i (chainQuery d q₀ i)) =
            2 ^ chainRand rIn d q₀ r₀ i * chainQuery d q₀ i +
              2 ^ chainRand rIn d q₀ r₀ i * ℓIn i (chainQuery d q₀ i) := by
        ring
      omega

/-- **Any admissible chaining ingredient has linear proof length.**

Combining the two Stage-I invariants — `x + ℓIn x ≤ 2^{rIn x}·d x`, the hypothesis of
`chainProofLen_le_pow_mul_chainQuery`, with `2^{rIn x}·d x ≤ b·x`, the hypothesis of
`chainRand_pow_mul_chainQuery_le` — forces `ℓIn x ≤ (b-1)·x`.

This is worth recording because it rules out the *easy* way to get a robust PCPP with small query
complexity for an arbitrary pair language: a brute-force (Hadamard-style) PCPP has constant query
complexity and robustness, but exponential proof length, so it violates this bound for every
constant `b`. Theorem 2.6's composition ingredient therefore has to be a short PCPP —
which is exactly why BGHSV04a Stage I composes with the Main Construct, and why proving
`exists_theorem26_basicIngredients` needs the general-`m` Main Construct rather than any
information-theoretic shortcut. -/
theorem robustInner_proofLen_le_of_invariants {ℓIn rIn d : ℕ → ℕ → ℕ} {b : ℕ}
    (hin : ∀ i x, x + ℓIn i x ≤ 2 ^ rIn i x * d i x)
    (hb : ∀ i x, 2 ^ rIn i x * d i x ≤ b * x) (i x : ℕ) :
    x + ℓIn i x ≤ b * x :=
  (hin i x).trans (hb i x)

/-- Positivity of the chain's proof length, needed by `Theorem26ParameterBounds`. -/
theorem chainProofLen_pos {ℓIn rIn d : ℕ → ℕ → ℕ} {q₀ r₀ ℓ₀ : ℕ} (h : 0 < ℓ₀) :
    ∀ i : ℕ, 0 < chainProofLen ℓIn rIn d q₀ r₀ ℓ₀ i := by
  intro i
  induction i with
  | zero => simpa using h
  | succ i ih => rw [chainProofLen_succ]; omega

/-- The base robustness `(1-γ)·δ` stays a legal proximity parameter, i.e. is at most `1`.

The chain itself does not use this: the level-indexed family asks for a witness only at `θ^i·ρ₀`,
and the base robustness is brought inside the Main Construct's window by
`RobustVerifierSpec.capRobustness`. -/
theorem theorem26_robustness_le_one {γ δ : ℝ} (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) : (1 - γ) * δ ≤ 1 := by
  nlinarith

/-- The chain's endpoint soundness error `γ + i·γ` is the paper's `(i+1)·γ`. -/
theorem theorem26_chain_soundness_le {γ s : ℝ} (i : ℕ) (h : ((i : ℝ) + 1) * γ ≤ s) :
    γ + (i : ℝ) * γ ≤ s := by
  nlinarith

/-- The per-level soundness budget of the chain, at `levels` compositions and target soundness
error `s`.

Soundness composes *additively* here (`s₁ + s₂`, what `PCP.BGHSV04.compositionTheorem` gives), not by
the paper's `1 - (1-γ)^i`, so the `levels + 1` verifiers in the chain must share `s` linearly.

The denominator is `levels + 2`, not the more obvious `levels + 1`: `iterate_composeRobust`
requires `γ < 1` strictly (it needs `(1-γ)^i·ρ₀` to stay a positive proximity parameter), and
`s / (levels + 1)` is exactly `1` at `s = 1, levels = 0`. -/
def theorem26Gamma (s : ℝ) (levels : ℕ) : ℝ := s / ((levels : ℝ) + 2)

/-- `theorem26Gamma` meets all three constraints `iterate_composeRobust` and
`theorem26_chain_soundness_le` place on the per-level soundness budget. -/
theorem theorem26Gamma_spec {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (levels : ℕ) :
    0 < theorem26Gamma s levels ∧ theorem26Gamma s levels < 1 ∧
      ((levels : ℝ) + 1) * theorem26Gamma s levels ≤ s := by
  have hL : (0 : ℝ) ≤ (levels : ℝ) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < (levels : ℝ) + 2 := by linarith
  refine ⟨div_pos hs0 hpos, ?_, ?_⟩
  · rw [theorem26Gamma, div_lt_one hpos]
    linarith
  · have hmul : ((levels : ℝ) + 1) * theorem26Gamma s levels
        = s * (((levels : ℝ) + 1) / ((levels : ℝ) + 2)) := by
      rw [theorem26Gamma]
      ring
    have hr : ((levels : ℝ) + 1) / ((levels : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hpos]
      linarith
    have hr0 : (0 : ℝ) ≤ ((levels : ℝ) + 1) / ((levels : ℝ) + 2) := by positivity
    rw [hmul]
    nlinarith

/-! ## The Main Construct's floor against Theorem 2.6's query budget

`generalMainConstruct_size_hypothesis_false_of_small` (`PCP.BGHSV05.Theorem26.MultiCSP`) makes
the Main Construct inapplicable to statements below `1/(γδ)^4`, and `γ` is the chain's per-level
soundness budget `theorem26Gamma s levels`, which shrinks like `1/levels`. The three lemmas here
evaluate both sides of the resulting comparison exactly, so that the trade-off between the number of
composition levels and Theorem 2.6's `O(1/ε)` query clause can be read off. -/

/-- **The Main Construct's applicability floor, at the chain's per-level soundness budget.**

With `γ = theorem26Gamma s levels = s/(levels+2)` and a presented proximity parameter `δ'`, the
floor `1/(γ·δ')^4` is exactly `(levels+2)^4/(s·δ')^4`. It grows like the *fourth power* of the
number of composition levels, because soundness composes additively here and the `levels + 1`
verifiers of the chain must share the constant `s`. -/
theorem theorem26Gamma_floor_eq (s δ' : ℝ) (hs : s ≠ 0) (hδ' : δ' ≠ 0) (levels : ℕ) :
    1 / (theorem26Gamma s levels * δ') ^ 4 = ((levels : ℝ) + 2) ^ 4 / (s * δ') ^ 4 := by
  have h : ((levels : ℝ) + 2) ≠ 0 := by positivity
  rw [theorem26Gamma]
  field_simp

/-- **The floor fits inside a query budget `B` exactly when the chain is short**: the constraint on
the number of composition levels is `(levels+2)^4 ≤ B·(s·δ')^4`, i.e. `levels = O(B^{1/4})`. -/
theorem theorem26Gamma_floor_le {s δ' B : ℝ} (hs : 0 < s) (hδ' : 0 < δ') (levels : ℕ)
    (h : ((levels : ℝ) + 2) ^ 4 ≤ B * (s * δ') ^ 4) :
    1 / (theorem26Gamma s levels * δ') ^ 4 ≤ B := by
  rw [theorem26Gamma_floor_eq s δ' (ne_of_gt hs) (ne_of_gt hδ') levels,
    div_le_iff₀ (by positivity)]
  exact h

/-- **Theorem 2.6's query budget at the smallest admissible `ε`** is `2·cq·log₂log₂T/log₂log₂log₂T`.

Since `Theorem26EpsilonAdmissible` only bounds `ε` from below by `theorem26EpsilonLowerBound`, this
is the *largest* budget the clause ever offers; at a constant `ε` the budget is the constant `cq/ε`,
which is the regime that forces the chain's terminal ingredient to be query-reducing to `O(1)`. -/
theorem theorem26_budget_eq (T : ℕ → ℕ) (cq m : ℕ) :
    (cq : ℝ) / theorem26EpsilonLowerBound T m =
      2 * (cq : ℝ) * (theorem25LogLog T m : ℝ) / (theorem26LogLogLog T m : ℝ) := by
  have h1 : (0 : ℝ) < (theorem25LogLog T m : ℝ) := by
    exact_mod_cast theorem25LogLog_pos T m
  have h2 : (0 : ℝ) < (theorem26LogLogLog T m : ℝ) := by
    exact_mod_cast theorem26LogLogLog_pos T m
  dsimp [theorem26EpsilonLowerBound]
  field_simp

/-- **`log₂log₂ T` is exponential in `log₂log₂log₂ T`.**

This is the fact that makes the floor affordable. A chain that shrinks the query count by an `m`-th
root per level needs only `Θ(log₂log₂log₂ T)` levels to get from a `polylog T` base query count down
to a `Θ(log₂log₂ T)`-sized statement, so the floor `(levels+2)^4/(s·δ')^4` is only
`Θ((log₂log₂log₂ T)^4)` — polynomially small in the `log₂log₂ T` that this lemma says is available.
-/
theorem two_pow_pred_theorem26LogLogLog_le (T : ℕ → ℕ) (m : ℕ) :
    2 ^ (theorem26LogLogLog T m - 1) ≤ theorem25LogLog T m + 1 := by
  have h : theorem26LogLogLog T m - 1 = Nat.log 2 (theorem25LogLog T m + 1) := by
    dsimp [theorem26LogLogLog]
  rw [h]
  exact Nat.pow_log_le_self 2 (by omega)

/-! ## Forgetting the chain's bookkeeping

The soundness field of `PCP.BGHSV04.PCPPVerifier` is an *upper* bound, and `VerifierSpecification`'s
per-query and decision bounds are nominal type parameters that no field mentions (see the
`PCP.BGHSV05.Basic` module docstring). So the chain's endpoint can be presented at the
soundness error and nominal time bounds the family in Theorem 2.6's statement asks for. -/

/-- Weaken a verifier specification's soundness error, and re-label its nominal per-query and
decision time bounds. -/
def VerifierSpecification.weakenSoundness {X : Type*} {K proofLen answerBits queryCount : ℕ}
    {Rand : Type*} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s s' : ℝ}
    {perQ dec perQ' dec' : ℕ}
    (V : VerifierSpecification X K proofLen answerBits queryCount Rand L δ s perQ dec)
    (h : s ≤ s') :
    VerifierSpecification X K proofLen answerBits queryCount Rand L δ s' perQ' dec' where
  toPCPPVerifier :=
    { toQueryVerifier := V.toPCPPVerifier.toQueryVerifier
      completeness := V.toPCPPVerifier.completeness
      soundness := fun x y hfar π => (V.toPCPPVerifier.soundness x y hfar π).trans h }

end

end PCP.BGHSV05
