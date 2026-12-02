import PCP.BGHSV05.Theorem26.TerminalCrossover

/-!
# The mixed crossover, with its randomness exponent and proof-length invariant retained

The module `PCP.BGHSV05.Theorem26.TerminalCrossover` assembles Theorem 2.6's chain ingredient out
of the Main Construct and `PCP.BGHSV05.exists_constantQueryTerminal_levelSpec`, and keeps only the
*query* bounds of the two cases: the query cap at a Main-Construct level, `terminalQueryCount` at a
terminal level. Both cases also give Stage I's addressability invariant
`bound + proofLen ≤ 2^r · queryCount` and an explicit bound on the randomness exponent `r`
(`PCP.BGHSV05.exists_mainConstruct_budgetChainLevel_powTwoRand_addressable_uniform_sized` and the
third and fourth conjuncts of `exists_constantQueryTerminal_levelSpec`), and Theorem 2.6's
randomness clause needs both. This file keeps them, in `_sized` versions of the crossover
statements.

The Main-Construct statements also have to be made uniform in the decision-budget constant: the
sized, addressable statement is stated at the single `cIn` its own existential produces, while the
terminal serves every `cIn` above an absolute `c₁`, so the mixed family runs at `max cIn₀ c₁` and
needs the Main Construct there. That lift is the same short observation as
`PCP.BGHSV05.exists_mainConstruct_budgetChainLevel_capped_uniform_budget`'s: the constant enters as
a statement parameter everywhere except the conclusion
`DecisionPresentedWithin (decisionBudget cIn)`, which is monotone in it
(`PCP.BGHSV05.DecisionPresentedWithin.monoConst`).
-/

namespace PCP.BGHSV05
section

noncomputable section

set_option maxHeartbeats 1000000 in
/-- **`exists_mainConstruct_budgetChainLevel_capped_uniform_pos_sized`, uniformly in the budget
constant.** For every `cIn ≥ cIn₀`, a single choice of `c, c₀, B₀` gives, at each statement size
`bound` satisfying the Main Construct's size hypothesis, a presented robust verifier specification
for every `cIn`-presented language, with the query cap, a proof-length bound and a bound on the
randomness carrier. -/
theorem exists_mainConstruct_budgetChainLevel_capped_uniform_pos_sized_budget :
    ∃ c c₀ cIn₀ B₀ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn₀ ∧ 0 < B₀ ∧
      ∀ cIn : ℕ, cIn₀ ≤ cIn →
        ∀ (bound m : ℕ), 0 < bound → 2 ≤ m →
          ∀ (δ₂ γ : ℝ), 0 < δ₂ → 0 < γ → γ < 1 / 2 →
            δ₂ / (c₀ : ℝ) < 1 / 2 → δ₂ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
            Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
                Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4 →
            ∃ (proofLen queryCount : ℕ) (Rand : Type) (randFintype : Fintype Rand)
                (_ : Nonempty Rand),
              0 < queryCount ∧
              2 ^ PCP.BGHSV04.TwoIndex.StraightLineBridge.blockHeight m (c₀ * decisionBudget cIn bound) ≤ queryCount ∧
              queryCount ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ δ₂ ∧
              bound + proofLen ≤
                c₀ * decisionBudget cIn bound +
                  PCP.BGHSV04.mainConstructFixedSizeBound c m (c₀ * decisionBudget cIn bound) γ
                    (δ₂ / (c₀ : ℝ)) ∧
              @Fintype.card Rand randFintype ≤
                presentedMainConstructRandBound B₀ c m (c₀ * decisionBudget cIn bound) γ
                  (δ₂ / (c₀ : ℝ)) ∧
              ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
                DecisionComplexityPresented cIn X' bound L' →
                  ∃ V : PresentedRobustVerifierSpec cIn X' bound proofLen queryCount Rand L'
                    δ₂ γ (PCP.BGHSV04.spielmanRobustFactorLowerBound *
                      ((1 - γ) * (δ₂ / (c₀ : ℝ)))) 1 1,
                    LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, cIn₀, B₀, hc, hcIn₀, hB₀, hmain⟩ :=
    exists_generalMainConstructFixedPresentedSized_pos
  obtain ⟨c₀, hc₀, hbridge⟩ := exists_repLift_linearCircuitPresented
  refine ⟨c, c₀, cIn₀, B₀, hc, hc₀, hcIn₀, hB₀, ?_⟩
  intro cIn hcIn bound m hbound hm δ₂ γ hδ₂0 hγ0 hγ1 hδhalf hcap hsize
  have hcInpos : 0 < cIn := lt_of_lt_of_le hcIn₀ hcIn
  have hNpos : 0 < decisionBudget cIn bound := decisionBudget_pos hcInpos hbound
  have hboundN : bound ≤ decisionBudget cIn bound := le_decisionBudget_self hcInpos
  have hNc₀ : decisionBudget cIn bound ≤ c₀ * decisionBudget cIn bound :=
    Nat.le_mul_of_pos_left _ hc₀
  have hpad : decisionBudget cIn bound + (c₀ * decisionBudget cIn bound - decisionBudget cIn bound)
      = c₀ * decisionBudget cIn bound := by omega
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hδ0 : 0 < δ₂ / (c₀ : ℝ) := div_pos hδ₂0 hc₀R
  obtain ⟨proofLen, queryCount, Rand, randFin, randNe, hqpos, hqroot, hproofLen, hrandcard, hq,
      V, hrob, hdec, hinh⟩ :=
    hmain (decisionBudget cIn bound + (c₀ * decisionBudget cIn bound - decisionBudget cIn bound))
      m (by omega) hm (δ₂ / (c₀ : ℝ)) γ hδ0 hδhalf hγ0 hγ1 (by rw [hpad]; exact hsize) hcap
  rw [hpad] at hq hproofLen hrandcard hqroot
  refine ⟨(c₀ * decisionBudget cIn bound - decisionBudget cIn bound) + proofLen, queryCount,
    Rand, randFin, randNe, hqpos, hqroot, hq, by omega, hrandcard, ?_⟩
  intro X' L' hpres
  obtain ⟨gates, hbg, hgN, hP⟩ := hpres
  obtain ⟨gates', hNg', hg'c, ⟨P0⟩⟩ :=
    hbridge X' bound (decisionBudget cIn bound) gates L' hbound hbg hgN hP
  obtain ⟨W, hWrob, hWdec, hWne⟩ :=
    exists_repetition_budgetVerifier_inhabited hbound hboundN (dvd_decisionBudget cIn bound)
      (le_of_eq hpad) (P0.padGates hNpos (by omega)) hδ₂0.le V hrob (hdec.monoConst hcIn) hinh
  exact ⟨⟨⟨⟨W⟩, hWrob⟩, hWdec⟩, hWne⟩

/-- **`exists_mainConstruct_budgetChainLevel_powTwoRand_addressable_uniform_sized`, uniformly in the
budget constant.** The same level datum as
`exists_mainConstruct_budgetChainLevel_capped_uniform_pos_sized_budget`, padded to the carrier
`Fin (2 ^ r)` at soundness error `(1 + η)·γ`, with `bound + proofLen ≤ 2 ^ r · queryCount` and
`r ≤ mainConstructLevelRandExponent`. -/
theorem exists_mainConstruct_budgetChainLevel_powTwoRand_addressable_uniform_sized_budget :
    ∃ c c₀ cIn₀ B₀ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn₀ ∧ 0 < B₀ ∧
      ∀ cIn : ℕ, cIn₀ ≤ cIn →
        ∀ (bound m : ℕ), 0 < bound → 2 ≤ m →
          ∀ (δ₂ γ η : ℝ), 0 < δ₂ → 0 < γ → γ < 1 / 2 → 0 < η →
            δ₂ / (c₀ : ℝ) < 1 / 2 → δ₂ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
            Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
                Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4 →
            ∃ proofLen queryCount r : ℕ,
              0 < queryCount ∧
              2 ^ PCP.BGHSV04.TwoIndex.StraightLineBridge.blockHeight m (c₀ * decisionBudget cIn bound) ≤ queryCount ∧
              queryCount ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ δ₂ ∧
              bound + proofLen ≤ 2 ^ r * queryCount ∧
              r ≤ mainConstructLevelRandExponent B₀ c c₀ cIn m bound γ δ₂ η ∧
              ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
                DecisionComplexityPresented cIn X' bound L' →
                  ∃ V : PresentedRobustVerifierSpec cIn X' bound proofLen queryCount
                    (Fin (2 ^ r)) L' δ₂ ((1 + η) * γ)
                    (PCP.BGHSV04.spielmanRobustFactorLowerBound *
                      ((1 - γ) * (δ₂ / (c₀ : ℝ)))) 1 1,
                    LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, c₀, cIn₀, B₀, hc, hc₀, hcIn₀, hB₀, hlevel⟩ :=
    exists_mainConstruct_budgetChainLevel_capped_uniform_pos_sized_budget
  refine ⟨c, c₀, cIn₀, B₀, hc, hc₀, hcIn₀, hB₀, ?_⟩
  intro cIn hcIn bound m hbound hm δ₂ γ η hδ₂0 hγ0 hγ1 hη hδhalf hcap hsize
  obtain ⟨proofLen, queryCount, Rand, randFin, randNe, hqpos, hqroot, hq, haddr, hrandcard,
      hspec⟩ :=
    hlevel cIn hcIn bound m hbound hm δ₂ γ hδ₂0 hγ0 hγ1 hδhalf hcap hsize
  obtain ⟨r, hrle, hrfloor, hr⟩ :=
    exists_padRandToPowTwo_presented_uniform_inhabited_floor Rand η hη
      (Nat.clog 2 (bound + proofLen)) cIn bound proofLen queryCount 1 1
      δ₂ γ (PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - γ) * (δ₂ / (c₀ : ℝ))))
  refine ⟨proofLen, queryCount, r, hqpos, hqroot, hq, ?_, ?_,
    fun X' L' hpres => hr X' L' (hspec X' L' hpres)⟩
  · calc bound + proofLen ≤ 2 ^ Nat.clog 2 (bound + proofLen) :=
          Nat.le_pow_clog (by norm_num) _
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hrfloor
      _ ≤ 2 ^ r * queryCount := Nat.le_mul_of_pos_right _ hqpos
  · refine hrle.trans (max_le_max (padRandExponent_mono hrandcard η) ?_)
    exact Nat.clog_mono_right _ haddr

/-- **The Main Construct's level datum at any retention below its own, sized and addressable, at
every budget constant above its own.**

`PCP.BGHSV05.exists_mainConstruct_levelParams_theta_budget` with the two clauses Theorem 2.6's
randomness accounting reads: Stage I's proof-length invariant and the explicit randomness exponent
`PCP.BGHSV05.mainConstructLevelRandExponent`. -/
theorem exists_mainConstruct_levelParams_theta_addressable_sized_budget :
    ∃ c c₀ cIn₀ B₀ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn₀ ∧ 0 < B₀ ∧
      ∀ cIn : ℕ, cIn₀ ≤ cIn →
        ∀ (bound m i : ℕ), 0 < bound → 2 ≤ m →
          ∀ (θ γ ρ₀ : ℝ), 0 < γ → γ < 1 / 2 → 0 < ρ₀ → 0 < θ →
            θ ≤ mainConstructRetention c₀ γ →
            (θ ^ i * ρ₀) / (c₀ : ℝ) < 1 / 2 →
            (θ ^ i * ρ₀) / (c₀ : ℝ) ≤ γ / (c : ℝ) →
            mainConstructSizeHypAt c c₀ cIn m bound γ (θ ^ i * ρ₀) →
            ∃ pl qc r : ℕ,
              0 < qc ∧
              2 ^ PCP.BGHSV04.TwoIndex.StraightLineBridge.blockHeight m (c₀ * decisionBudget cIn bound) ≤ qc ∧
              qc ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ (θ ^ i * ρ₀) ∧
              bound + pl ≤ 2 ^ r * qc ∧
              r ≤ mainConstructLevelRandExponent B₀ c c₀ cIn m bound γ (θ ^ i * ρ₀) 1 ∧
              ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
                DecisionComplexityPresented cIn X' bound L' →
                  ∃ V : PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
                    (θ ^ i * ρ₀) (2 * γ) (θ ^ (i + 1) * ρ₀) 1 1,
                    LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, c₀, cIn₀, B₀, hc, hc₀, hcIn₀, hB₀, hlevel⟩ :=
    exists_mainConstruct_budgetChainLevel_powTwoRand_addressable_uniform_sized_budget
  refine ⟨c, c₀, cIn₀, B₀, hc, hc₀, hcIn₀, hB₀, ?_⟩
  intro cIn hcIn bound m i hbound hm θ γ ρ₀ hγ0 hγ1 hρ₀ hθ0 hθret hhalf hcap hsize
  have hδ₂0 : 0 < θ ^ i * ρ₀ := mul_pos (pow_pos hθ0 i) hρ₀
  obtain ⟨pl, qc, r, hqpos, hqroot, hq, haddr, hrand, hspec⟩ :=
    hlevel cIn hcIn bound m hbound hm (θ ^ i * ρ₀) γ 1 hδ₂0 hγ0 hγ1 one_pos hhalf hcap hsize
  have hs : (1 + (1 : ℝ)) * γ = 2 * γ := by ring
  have hrob : PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - γ) * ((θ ^ i * ρ₀) / (c₀ : ℝ)))
      = mainConstructRetention c₀ γ * (θ ^ i * ρ₀) :=
    spielman_mul_eq_retention_mul hc₀ γ (θ ^ i * ρ₀)
  rw [hs, hrob] at hspec
  refine ⟨pl, qc, r, hqpos, hqroot, hq, haddr, hrand, ?_⟩
  intro X' L' hpres
  obtain ⟨V, hV⟩ := hspec X' L' hpres
  have hle : θ ^ (i + 1) * ρ₀ ≤ mainConstructRetention c₀ γ * (θ ^ i * ρ₀) := by
    have heq : θ ^ (i + 1) * ρ₀ = θ * (θ ^ i * ρ₀) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hθret hδ₂0.le
  exact ⟨V.weakenRobustness hle, hV⟩

/-! ## The mixed crossover with the bounds of both cases

The case condition is spelled out rather than existentially hidden: which of the two randomness
bounds applies at a level is exactly the condition `exists_terminalCrossover_levelParams_budget`
splits on, and Theorem 2.6's randomness accounting has to know it — the Main Construct's per-level
cost is logarithmic in the statement size while the terminal's is quadratic, so a bound that took
the maximum of the two would be useless at level `0`. -/

/-- The condition under which the mixed crossover serves level `i` with the Main Construct: the
statement size is positive, `i` is not the last level, and the Main Construct's size hypothesis
(`mainConstructSizeHypAt`) holds at the level-`i` parameter `θ ^ i * ρ₀`. -/
def mainConstructBranch (c c₀ cIn m levels i bound : ℕ) (γ θ ρ₀ : ℝ) : Prop :=
  0 < bound ∧ i + 1 < levels ∧ mainConstructSizeHypAt c c₀ cIn m bound γ (θ ^ i * ρ₀)

/-- **One level of the mixed crossover, with the bounds of both cases.**

`PCP.BGHSV05.exists_terminalCrossover_levelParams_budget` with Stage I's addressability invariant and
the per-level randomness exponent kept: `mainConstructLevelRandExponent` at a Main-Construct
level, `cR·(decisionBudget cIn bound + qc + 1)²` at the terminal.  The last level is always the
terminal's, so it always carries the size-independent query count. -/
theorem exists_terminalCrossover_levelParams_addressable_sized_budget :
    ∃ c c₀ cIn cQ cR B₀ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧ 0 < cQ ∧ 0 < cR ∧ 0 < B₀ ∧
      ∀ (m levels : ℕ), 2 ≤ m →
        ∀ θ γ ρ₀ : ℝ, 0 < γ → γ < 1 / 2 → 0 < ρ₀ → ρ₀ ≤ 1 → 0 < θ →
          θ ≤ mainConstructRetention c₀ γ → θ ≤ 1 / (cQ : ℝ) →
          ρ₀ / (c₀ : ℝ) < 1 / 2 → ρ₀ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          ∀ i bound : ℕ,
            ∃ pl qc r : ℕ,
              0 < qc ∧
              bound + pl ≤ 2 ^ r * qc ∧
              (mainConstructBranch c c₀ cIn m levels i bound γ θ ρ₀ →
                r ≤ mainConstructLevelRandExponent B₀ c c₀ cIn m bound γ (θ ^ i * ρ₀) 1 ∧
                  qc ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ (θ ^ i * ρ₀) ∧
                  2 ^ PCP.BGHSV04.TwoIndex.StraightLineBridge.blockHeight m (c₀ * decisionBudget cIn bound) ≤ qc) ∧
              (¬ mainConstructBranch c c₀ cIn m levels i bound γ θ ρ₀ →
                r ≤ cR * (decisionBudget cIn bound + qc + 1) ^ 2 ∧
                  qc ≤ terminalQueryCount cQ (θ ^ i * ρ₀) γ) ∧
              ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
                DecisionComplexityPresented cIn X' bound L' → LangInhabited L' →
                  ∃ V : PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
                    (θ ^ i * ρ₀) (2 * γ) (θ ^ (i + 1) * ρ₀) 1 1,
                    LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  classical
  obtain ⟨c, c₀, cIn₀, B₀, hc, hc₀, hcIn₀, hB₀, hMC⟩ :=
    exists_mainConstruct_levelParams_theta_addressable_sized_budget
  obtain ⟨cQ, cR, c₁, hcQ, hcR, hc₁, hterm⟩ := exists_constantQueryTerminal_levelSpec
  refine ⟨c, c₀, max cIn₀ c₁, cQ, cR, B₀, hc, hc₀, lt_of_lt_of_le hcIn₀ (le_max_left _ _),
    hcQ, hcR, hB₀, ?_⟩
  intro m levels hm θ γ ρ₀ hγ0 hγ1 hρ₀ hρ₀1 hθ0 hθret hθcQ hhalf hcap i bound
  have hθ1 : θ ≤ 1 := hθret.trans (mainConstructRetention_le_one hc₀ hγ0.le)
  have hδle : θ ^ i * ρ₀ ≤ ρ₀ := by
    have hp : θ ^ i ≤ 1 := pow_le_one₀ hθ0.le hθ1
    nlinarith
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hdiv : (θ ^ i * ρ₀) / (c₀ : ℝ) ≤ ρ₀ / (c₀ : ℝ) := by gcongr
  by_cases hbranch : mainConstructBranch c c₀ (max cIn₀ c₁) m levels i bound γ θ ρ₀
  · obtain ⟨hb, hlt, hsize⟩ := hbranch
    obtain ⟨pl, qc, r, hqpos, hqroot, hq, haddr, hrand, hspec⟩ :=
      hMC (max cIn₀ c₁) (le_max_left _ _) bound m i hb hm θ γ ρ₀ hγ0 hγ1 hρ₀ hθ0 hθret
        (by linarith) (by linarith) hsize
    exact ⟨pl, qc, r, hqpos, haddr, fun _ => ⟨hrand, hq, hqroot⟩,
      fun hne => absurd ⟨hb, hlt, hsize⟩ hne, fun X' L' hpres _ => hspec X' L' hpres⟩
  · obtain ⟨pl, r, q, hqpos, hqle, hrle, haddr, hspec⟩ :=
      hterm (max cIn₀ c₁) (le_max_right _ _) θ ρ₀ γ hγ0 hγ1 hθ0 hθcQ hρ₀ hρ₀1 i bound
    exact ⟨pl, q, r, hqpos, haddr, fun h => absurd h hbranch, fun _ => ⟨hrle, hqle⟩, hspec⟩

/-- **The mixed crossover as a chain ingredient family, with the bounds of both cases.**

This is the datum Theorem 2.6's randomness accounting uses: a
`PCP.BGHSV05.InhabitedRobustInnerFamily` together with Stage I's proof-length invariant, a per-level
randomness bound in each case, and the terminal's size-independent query count at the last
level. -/
theorem exists_terminalCrossover_inhabitedRobustInnerFamily_addressable_sized_budget :
    ∃ c c₀ cIn cQ cR B₀ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧ 0 < cQ ∧ 0 < cR ∧ 0 < B₀ ∧
      ∀ (m levels : ℕ), 2 ≤ m →
        ∀ θ γ ρ₀ : ℝ, 0 < γ → γ < 1 / 2 → 0 < ρ₀ → ρ₀ ≤ 1 → 0 < θ →
          θ ≤ mainConstructRetention c₀ γ → θ ≤ 1 / (cQ : ℝ) →
          ρ₀ / (c₀ : ℝ) < 1 / 2 → ρ₀ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          ∃ ℓIn rIn d : ℕ → ℕ → ℕ,
            InhabitedRobustInnerFamily cIn ℓIn rIn d θ (2 * γ) ρ₀ levels ∧
            (∀ i bound : ℕ, 0 < d i bound) ∧
            (∀ i bound : ℕ, bound + ℓIn i bound ≤ 2 ^ rIn i bound * d i bound) ∧
            (∀ i bound : ℕ, mainConstructBranch c c₀ cIn m levels i bound γ θ ρ₀ →
              rIn i bound ≤ mainConstructLevelRandExponent B₀ c c₀ cIn m bound γ
                  (θ ^ i * ρ₀) 1 ∧
                d i bound ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ (θ ^ i * ρ₀) ∧
                2 ^ PCP.BGHSV04.TwoIndex.StraightLineBridge.blockHeight m (c₀ * decisionBudget cIn bound) ≤ d i bound) ∧
            (∀ i bound : ℕ, ¬ mainConstructBranch c c₀ cIn m levels i bound γ θ ρ₀ →
              rIn i bound ≤ cR * (decisionBudget cIn bound + d i bound + 1) ^ 2 ∧
                d i bound ≤ terminalQueryCount cQ (θ ^ i * ρ₀) γ) := by
  classical
  obtain ⟨c, c₀, cIn, cQ, cR, B₀, hc, hc₀, hcIn, hcQ, hcR, hB₀, hcross⟩ :=
    exists_terminalCrossover_levelParams_addressable_sized_budget
  refine ⟨c, c₀, cIn, cQ, cR, B₀, hc, hc₀, hcIn, hcQ, hcR, hB₀, ?_⟩
  intro m levels hm θ γ ρ₀ hγ0 hγ1 hρ₀ hρ₀1 hθ0 hθret hθcQ hhalf hcap
  choose pl qc r hqpos haddr hMC hterm hspec using
    hcross m levels hm θ γ ρ₀ hγ0 hγ1 hρ₀ hρ₀1 hθ0 hθret hθcQ hhalf hcap
  exact ⟨pl, r, qc, fun i _ bound X' L' hpres hne => hspec i bound X' L' hpres hne,
    fun i bound => hqpos i bound, fun i bound => haddr i bound,
    fun i bound => hMC i bound, fun i bound => hterm i bound⟩

end

end
end PCP.BGHSV05
