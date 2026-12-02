import PCP.BGHSV05.Theorem26.ConstantQuery

/-!
# The composition chain with a constant-query terminal level

Part of the proof of Theorem 2.6 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*. The module `PCP.BGHSV05.Theorem26.Crossover` builds the
per-level verifiers of Theorem 2.6's composition chain from two constructions: the Main Construct
(Theorem 3.1 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*) where its
size hypothesis holds, and `PCP.BGHSV05.exists_readAll_levelSpec`, the verifier that reads the
whole statement, everywhere else. Because the query count of the latter *is* the statement size,
`chainQuery_eq_of_fallback` shows the chain stops shrinking there, and `queryBudget_sq_ge_of_chain`
measures the resulting constraint on Theorem 2.6's query bound, which §6.2's `q₀ = polylog T`
cannot meet at a constant `ε`.

This file repeats the construction with `PCP.BGHSV05.exists_constantQueryTerminal_levelSpec` in
place of the read-everything verifier, and derives the query bound. Two points are settled first.

## 1. A single retention factor for both constructions

`RobustInnerFamily` fixes one retention factor `θ` (the ratio of output to input robustness per
level) for the whole chain. The Main Construct's own retention is `mainConstructRetention c₀ γ`
and the terminal's is `1/cQ`; neither dominates the other a priori, so the family must use some
`θ` below both. On the Main Construct side this is possible because
`PCP.BGHSV05.exists_mainConstruct_budgetChainLevel_powTwoRand_capped_uniform` is quantified over the
proximity parameter `δ₂`: `exists_mainConstruct_levelParams_theta` below is
`PCP.BGHSV05.exists_mainConstruct_levelParams_capped` at an arbitrary
`θ ≤ mainConstructRetention c₀ γ`, obtained by weakening the robustness
`mainConstructRetention c₀ γ · δ₂` to `θ·δ₂`.

## 2. The two decision-circuit constants

The terminal works for every constant `cIn ≥ c₁` of the decision circuit size `decisionBudget cIn`
(its decision predicate has `O(q)` gates, which fits `decisionBudget cIn q` once `cIn` is at least
an absolute constant), while `exists_mainConstruct_budgetChainLevel_powTwoRand_capped_uniform` is
stated at the single `cIn` its own existential provides. `DecisionComplexityPresented` is monotone
in `cIn`, but in the direction that weakens the *hypothesis*, so a common constant cannot be
obtained by weakening: raising `cIn` to `max cIn c₁` admits languages that statement does not cover,
and lowering it breaks the terminal's circuit size bound. The first group of statements below
therefore assumes `c₁ ≤ cIn` explicitly. The last section removes this assumption, using the
version of the Main Construct level that holds for every constant above its own; the `_budget`
statements there have no such assumption.

## Main result

`exists_terminalCrossover_chainQuery_le_div`: the chain's query count is at most `cq/ε` **for every
`q₀`**, under conditions on `levels`, `ρ₀`, `γ`, `ε` and `cq` alone. The costs charged by
`pow_le_mainConstructLevelQueryRoot` and `pow_two_le_mainConstructLevelQueryRoot` (`m^c` per level
and `(1/θ)^{c·i}` at level `i`) are still incurred, but against the query cap of the Main
Construct levels, which need not fit inside the query bound: only the terminal level's count
enters `chainQuery`.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## The Main Construct level at an arbitrary retention factor -/

/-- The size hypothesis of Theorem 3.1 (the Main Construct) at an arbitrary proximity parameter
`δ₂`: `(c₀ · decisionBudget cIn bound)^{1/m} ≥ m^{c·m} / (γ · δ₂/c₀)⁴`.

`PCP.BGHSV05.mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀` is this predicate at
`δ₂ = mainConstructRetention c₀ γ ^ i · ρ₀`; here the retention is left free because the family
uses a retention factor below that of both constructions. -/
def mainConstructSizeHypAt (c c₀ cIn m bound : ℕ) (γ δ₂ : ℝ) : Prop :=
  Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
    Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4

/-- At the Main Construct's own retention this is `PCP.BGHSV05.mainConstructLevelSizeHyp`. -/
theorem mainConstructSizeHypAt_retention (c c₀ cIn m i bound : ℕ) (γ ρ₀ : ℝ) :
    mainConstructSizeHypAt c c₀ cIn m bound γ (mainConstructRetention c₀ γ ^ i * ρ₀) ↔
      mainConstructLevelSizeHyp c c₀ cIn m i bound γ ρ₀ := Iff.rfl

/-- **The Main Construct level at any retention factor below its own.**

`PCP.BGHSV05.exists_mainConstruct_levelParams_capped` gives robustness
`mainConstructRetention c₀ γ ^ (i+1) · ρ₀` because it instantiates the underlying theorem, which is
uniform in `δ₂`, at `δ₂ = mainConstructRetention c₀ γ ^ i · ρ₀`. The same theorem at
`δ₂ = θ^i·ρ₀` for a smaller `θ` gives robustness `mainConstructRetention c₀ γ · (θ^i·ρ₀)`, which
`PresentedRobustVerifierSpec.weakenRobustness` lowers to the `θ^{i+1}·ρ₀` the chain records. The
query cap, the size hypothesis, the decision circuit and the inhabitedness are all read at `δ₂`
and are unaffected. -/
theorem exists_mainConstruct_levelParams_theta :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (bound m i : ℕ), 0 < bound → 2 ≤ m →
        ∀ (θ γ ρ₀ : ℝ), 0 < γ → γ < 1 / 2 → 0 < ρ₀ → 0 < θ →
          θ ≤ mainConstructRetention c₀ γ →
          (θ ^ i * ρ₀) / (c₀ : ℝ) < 1 / 2 →
          (θ ^ i * ρ₀) / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          mainConstructSizeHypAt c c₀ cIn m bound γ (θ ^ i * ρ₀) →
          ∃ pl qc r : ℕ,
            qc ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ (θ ^ i * ρ₀) ∧
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              DecisionComplexityPresented cIn X' bound L' →
                ∃ V : PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
                  (θ ^ i * ρ₀) (2 * γ) (θ ^ (i + 1) * ρ₀) 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, c₀, cIn, hc, hc₀, hcIn, hlevel⟩ :=
    exists_mainConstruct_budgetChainLevel_powTwoRand_capped_uniform
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro bound m i hbound hm θ γ ρ₀ hγ0 hγ1 hρ₀ hθ0 hθret hhalf hcap hsize
  have hδ₂0 : 0 < θ ^ i * ρ₀ := mul_pos (pow_pos hθ0 i) hρ₀
  obtain ⟨pl, qc, r, hq, hspec⟩ :=
    hlevel bound m hbound hm (θ ^ i * ρ₀) γ 1 hδ₂0 hγ0 hγ1 one_pos hhalf hcap hsize
  have hs : (1 + (1 : ℝ)) * γ = 2 * γ := by ring
  have hrob : PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - γ) * ((θ ^ i * ρ₀) / (c₀ : ℝ)))
      = mainConstructRetention c₀ γ * (θ ^ i * ρ₀) :=
    spielman_mul_eq_retention_mul hc₀ γ (θ ^ i * ρ₀)
  rw [hs, hrob] at hspec
  refine ⟨pl, qc, r, hq, ?_⟩
  intro X' L' hpres
  obtain ⟨V, hV⟩ := hspec X' L' hpres
  have hle : θ ^ (i + 1) * ρ₀ ≤ mainConstructRetention c₀ γ * (θ ^ i * ρ₀) := by
    have heq : θ ^ (i + 1) * ρ₀ = θ * (θ ^ i * ρ₀) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hθret hδ₂0.le
  exact ⟨V.weakenRobustness hle, hV⟩

/-! ## The mixed chain: Main Construct levels with a constant-query terminal -/

/-- **One level of the mixed chain.**

The Main Construct is used at the level when the statement is nonempty, the level is not the
last, and Theorem 3.1's size hypothesis holds at the level's own proximity; the constant-query
terminal is used otherwise, in particular always at the last level, which is the case the query
bound depends on.

Both cases record a bound on the query count: Theorem 3.1's cap
`qc^m < mainConstructLevelQueryCap …` in one, and `qc ≤ terminalQueryCount cQ (θ^i·ρ₀) γ` in the
other. Only the second is independent of the size, and only the second enters `chainQuery`. -/
theorem exists_terminalCrossover_levelParams :
    ∃ c c₀ cIn cQ cR c₁ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧ 0 < cQ ∧ 0 < cR ∧ 0 < c₁ ∧
      (c₁ ≤ cIn →
        ∀ (m levels : ℕ), 2 ≤ m →
          ∀ θ γ ρ₀ : ℝ, 0 < γ → γ < 1 / 2 → 0 < ρ₀ → ρ₀ ≤ 1 → 0 < θ →
            θ ≤ mainConstructRetention c₀ γ → θ ≤ 1 / (cQ : ℝ) →
            ρ₀ / (c₀ : ℝ) < 1 / 2 → ρ₀ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
            ∀ i bound : ℕ,
              ∃ pl qc r : ℕ,
                (qc ≤ terminalQueryCount cQ (θ ^ i * ρ₀) γ ∨
                  qc ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ (θ ^ i * ρ₀)) ∧
                (i + 1 = levels → qc ≤ terminalQueryCount cQ (θ ^ i * ρ₀) γ) ∧
                ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
                  DecisionComplexityPresented cIn X' bound L' → LangInhabited L' →
                    ∃ V : PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
                      (θ ^ i * ρ₀) (2 * γ) (θ ^ (i + 1) * ρ₀) 1 1,
                      LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier)) := by
  classical
  obtain ⟨c, c₀, cIn, hc, hc₀, hcIn, hMC⟩ := exists_mainConstruct_levelParams_theta
  obtain ⟨cQ, cR, c₁, hcQ, hcR, hc₁, hterm⟩ := exists_constantQueryTerminal_levelSpec
  refine ⟨c, c₀, cIn, cQ, cR, c₁, hc, hc₀, hcIn, hcQ, hcR, hc₁, ?_⟩
  intro hc₁cIn m levels hm θ γ ρ₀ hγ0 hγ1 hρ₀ hρ₀1 hθ0 hθret hθcQ hhalf hcap i bound
  -- The level's proximity parameter is at most `ρ₀`, so the two scalar side conditions
  -- of the Main Construct at `ρ₀` hold at every level.
  have hθ1 : θ ≤ 1 := hθret.trans (mainConstructRetention_le_one hc₀ hγ0.le)
  have hδle : θ ^ i * ρ₀ ≤ ρ₀ := by
    have hp : θ ^ i ≤ 1 := pow_le_one₀ hθ0.le hθ1
    nlinarith
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hdiv : (θ ^ i * ρ₀) / (c₀ : ℝ) ≤ ρ₀ / (c₀ : ℝ) := by gcongr
  by_cases hbranch :
      0 < bound ∧ i + 1 < levels ∧ mainConstructSizeHypAt c c₀ cIn m bound γ (θ ^ i * ρ₀)
  · obtain ⟨hb, hlt, hsize⟩ := hbranch
    obtain ⟨pl, qc, r, hq, hspec⟩ :=
      hMC bound m i hb hm θ γ ρ₀ hγ0 hγ1 hρ₀ hθ0 hθret (by linarith) (by linarith) hsize
    exact ⟨pl, qc, r, Or.inr hq, fun hlast => absurd hlast (by omega),
      fun X' L' hpres _ => hspec X' L' hpres⟩
  · obtain ⟨pl, r, q, _, hqle, _, _, hspec⟩ :=
      hterm cIn hc₁cIn θ ρ₀ γ hγ0 hγ1 hθ0 hθcQ hρ₀ hρ₀1 i bound
    exact ⟨pl, q, r, Or.inl hqle, fun _ => hqle, hspec⟩

/-- **The mixed chain as a family of per-level verifiers.**

There are positive constants `c, c₀, cIn, cQ, cR, c₁` such that, if `c₁ ≤ cIn`, then for all `θ`,
`γ`, `ρ₀` satisfying the side conditions there are `ℓIn, rIn, d` satisfying
`PCP.BGHSV05.InhabitedRobustInnerFamily`, and the query count of the *last* level is bounded by
`terminalQueryCount cQ (θ^{levels-1}·ρ₀) γ`, which mentions neither the statement size nor `q₀`. -/
theorem exists_terminalCrossover_inhabitedRobustInnerFamily :
    ∃ c c₀ cIn cQ cR c₁ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧ 0 < cQ ∧ 0 < cR ∧ 0 < c₁ ∧
      (c₁ ≤ cIn →
        ∀ (m levels : ℕ), 2 ≤ m →
          ∀ θ γ ρ₀ : ℝ, 0 < γ → γ < 1 / 2 → 0 < ρ₀ → ρ₀ ≤ 1 → 0 < θ →
            θ ≤ mainConstructRetention c₀ γ → θ ≤ 1 / (cQ : ℝ) →
            ρ₀ / (c₀ : ℝ) < 1 / 2 → ρ₀ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
            ∃ ℓIn rIn d : ℕ → ℕ → ℕ,
              InhabitedRobustInnerFamily cIn ℓIn rIn d θ (2 * γ) ρ₀ levels ∧
              (∀ i bound : ℕ,
                d i bound ≤ terminalQueryCount cQ (θ ^ i * ρ₀) γ ∨
                  d i bound ^ m <
                    mainConstructLevelQueryCap c c₀ cIn m bound γ (θ ^ i * ρ₀)) ∧
              (∀ i bound : ℕ,
                i + 1 = levels → d i bound ≤ terminalQueryCount cQ (θ ^ i * ρ₀) γ)) := by
  classical
  obtain ⟨c, c₀, cIn, cQ, cR, c₁, hc, hc₀, hcIn, hcQ, hcR, hc₁, hcross⟩ :=
    exists_terminalCrossover_levelParams
  refine ⟨c, c₀, cIn, cQ, cR, c₁, hc, hc₀, hcIn, hcQ, hcR, hc₁, ?_⟩
  intro hc₁cIn m levels hm θ γ ρ₀ hγ0 hγ1 hρ₀ hρ₀1 hθ0 hθret hθcQ hhalf hcap
  choose pl qc r hcapq hlast hspec using
    hcross hc₁cIn m levels hm θ γ ρ₀ hγ0 hγ1 hρ₀ hρ₀1 hθ0 hθret hθcQ hhalf hcap
  exact ⟨pl, r, qc, fun i _ bound X' L' hpres hne => hspec i bound X' L' hpres hne,
    fun i bound => hcapq i bound, fun i bound => hlast i bound⟩

/-- **The query bound of Theorem 2.6's chain, from the mixed chain, at every `q₀`.**

There are positive constants `c, c₀, cIn, cQ, cR, c₁` such that, assuming `c₁ ≤ cIn`, the side
conditions on `θ, γ, ρ₀`, and the two conditions
`(1/θ)^{levels-1} · terminalSoundnessFactor γ ≤ 1/ε` and
`cQ · (1/ρ₀ + terminalSoundnessFactor γ · ε) ≤ cq`, there is an `InhabitedRobustInnerFamily` whose
chain query count satisfies `chainQuery d q₀ levels ≤ cq/ε` for every `q₀`. The two conditions are
those of `exists_constantQueryTerminal_chainQuery_le_div` and constrain only `levels`, `ρ₀`, `γ`,
`ε` and `cq`; nothing here mentions `q₀`, the statement size, `T` or `m`, which
`PCP.BGHSV05.queryBudget_sq_ge_of_chain` shows is impossible for the read-everything terminal. -/
theorem exists_terminalCrossover_chainQuery_le_div :
    ∃ c c₀ cIn cQ cR c₁ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧ 0 < cQ ∧ 0 < cR ∧ 0 < c₁ ∧
      (c₁ ≤ cIn →
        ∀ (m levels : ℕ), 2 ≤ m → 0 < levels →
          ∀ θ γ ρ₀ : ℝ, 0 < γ → γ < 1 / 2 → 0 < ρ₀ → ρ₀ ≤ 1 → 0 < θ →
            θ ≤ mainConstructRetention c₀ γ → θ ≤ 1 / (cQ : ℝ) →
            ρ₀ / (c₀ : ℝ) < 1 / 2 → ρ₀ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
            ∀ ε : ℝ, 0 < ε →
              (1 / θ) ^ (levels - 1) * (terminalSoundnessFactor γ : ℝ) ≤ 1 / ε →
              ∀ cq : ℕ,
                (cQ : ℝ) * (1 / ρ₀ + (terminalSoundnessFactor γ : ℝ) * ε) ≤ (cq : ℝ) →
                ∃ ℓIn rIn d : ℕ → ℕ → ℕ,
                  InhabitedRobustInnerFamily cIn ℓIn rIn d θ (2 * γ) ρ₀ levels ∧
                  ∀ q₀ : ℕ, ((chainQuery d q₀ levels : ℕ) : ℝ) ≤ (cq : ℝ) / ε) := by
  obtain ⟨c, c₀, cIn, cQ, cR, c₁, hc, hc₀, hcIn, hcQ, hcR, hc₁, hfam⟩ :=
    exists_terminalCrossover_inhabitedRobustInnerFamily
  refine ⟨c, c₀, cIn, cQ, cR, c₁, hc, hc₀, hcIn, hcQ, hcR, hc₁, ?_⟩
  intro hc₁cIn m levels hm hlevels θ γ ρ₀ hγ0 hγ1 hρ₀ hρ₀1 hθ0 hθret hθcQ hhalf hcap ε hε0 hfit
    cq hcq
  obtain ⟨ℓIn, rIn, d, hfamily, _, hlast⟩ :=
    hfam hc₁cIn m levels hm θ γ ρ₀ hγ0 hγ1 hρ₀ hρ₀1 hθ0 hθret hθcQ hhalf hcap
  refine ⟨ℓIn, rIn, d, hfamily, fun q₀ => ?_⟩
  exact chainQuery_le_div_of_terminal hlevels hθ0 hρ₀ hε0
    (fun b => hlast (levels - 1) b (by omega)) hfit hcq

end

end
end PCP.BGHSV05

namespace PCP.BGHSV05
section

noncomputable section

/-! ## Removing the assumption `c₁ ≤ cIn`

`exists_terminalCrossover_levelParams` above assumes `c₁ ≤ cIn`, because the terminal works for
every constant above its own `c₁` while the Main Construct is stated at the single `cIn` its
existential provides. `exists_mainConstruct_budgetChainLevel_capped_uniform_budget` removes the
asymmetry: the Main Construct level holds for *every* constant above its own, since the constant
enters only as a parameter of the statement and through the monotone conclusion
`DecisionPresentedWithin (decisionBudget cIn)`.

So the mixed family may use `cIn = max cIn₀ c₁`, where both constructions are available, and the
assumption disappears from the statement. The `_budget` statements below are the mixed chain at
that constant. -/

/-- **`exists_mainConstruct_levelParams_theta`, uniformly in the decision-circuit constant**: the
same conclusion for every `cIn ≥ cIn₀`. -/
theorem exists_mainConstruct_levelParams_theta_budget :
    ∃ c c₀ cIn₀ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn₀ ∧
      ∀ cIn : ℕ, cIn₀ ≤ cIn →
        ∀ (bound m i : ℕ), 0 < bound → 2 ≤ m →
          ∀ (θ γ ρ₀ : ℝ), 0 < γ → γ < 1 / 2 → 0 < ρ₀ → 0 < θ →
            θ ≤ mainConstructRetention c₀ γ →
            (θ ^ i * ρ₀) / (c₀ : ℝ) < 1 / 2 →
            (θ ^ i * ρ₀) / (c₀ : ℝ) ≤ γ / (c : ℝ) →
            mainConstructSizeHypAt c c₀ cIn m bound γ (θ ^ i * ρ₀) →
            ∃ pl qc r : ℕ,
              qc ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ (θ ^ i * ρ₀) ∧
              ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
                DecisionComplexityPresented cIn X' bound L' →
                  ∃ V : PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
                    (θ ^ i * ρ₀) (2 * γ) (θ ^ (i + 1) * ρ₀) 1 1,
                    LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, c₀, cIn₀, hc, hc₀, hcIn₀, hlevel⟩ :=
    exists_mainConstruct_budgetChainLevel_powTwoRand_capped_uniform_budget
  refine ⟨c, c₀, cIn₀, hc, hc₀, hcIn₀, ?_⟩
  intro cIn hcIn bound m i hbound hm θ γ ρ₀ hγ0 hγ1 hρ₀ hθ0 hθret hhalf hcap hsize
  have hδ₂0 : 0 < θ ^ i * ρ₀ := mul_pos (pow_pos hθ0 i) hρ₀
  obtain ⟨pl, qc, r, hq, hspec⟩ :=
    hlevel cIn hcIn bound m hbound hm (θ ^ i * ρ₀) γ 1 hδ₂0 hγ0 hγ1 one_pos hhalf hcap hsize
  have hs : (1 + (1 : ℝ)) * γ = 2 * γ := by ring
  have hrob : PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - γ) * ((θ ^ i * ρ₀) / (c₀ : ℝ)))
      = mainConstructRetention c₀ γ * (θ ^ i * ρ₀) :=
    spielman_mul_eq_retention_mul hc₀ γ (θ ^ i * ρ₀)
  rw [hs, hrob] at hspec
  refine ⟨pl, qc, r, hq, ?_⟩
  intro X' L' hpres
  obtain ⟨V, hV⟩ := hspec X' L' hpres
  have hle : θ ^ (i + 1) * ρ₀ ≤ mainConstructRetention c₀ γ * (θ ^ i * ρ₀) := by
    have heq : θ ^ (i + 1) * ρ₀ = θ * (θ ^ i * ρ₀) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hθret hδ₂0.le
  exact ⟨V.weakenRobustness hle, hV⟩

/-- **One level of the mixed chain, without the assumption `c₁ ≤ cIn`.**

`exists_terminalCrossover_levelParams` with `c₁ ≤ cIn` discharged: the family uses
`cIn = max cIn₀ c₁`, where the Main Construct is available by
`exists_mainConstruct_levelParams_theta_budget` and the terminal by its uniformity in `cIn`. -/
theorem exists_terminalCrossover_levelParams_budget :
    ∃ c c₀ cIn cQ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧ 0 < cQ ∧
      ∀ (m levels : ℕ), 2 ≤ m →
        ∀ θ γ ρ₀ : ℝ, 0 < γ → γ < 1 / 2 → 0 < ρ₀ → ρ₀ ≤ 1 → 0 < θ →
          θ ≤ mainConstructRetention c₀ γ → θ ≤ 1 / (cQ : ℝ) →
          ρ₀ / (c₀ : ℝ) < 1 / 2 → ρ₀ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          ∀ i bound : ℕ,
            ∃ pl qc r : ℕ,
              (qc ≤ terminalQueryCount cQ (θ ^ i * ρ₀) γ ∨
                qc ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ (θ ^ i * ρ₀)) ∧
              (i + 1 = levels → qc ≤ terminalQueryCount cQ (θ ^ i * ρ₀) γ) ∧
              ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
                DecisionComplexityPresented cIn X' bound L' → LangInhabited L' →
                  ∃ V : PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
                    (θ ^ i * ρ₀) (2 * γ) (θ ^ (i + 1) * ρ₀) 1 1,
                    LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  classical
  obtain ⟨c, c₀, cIn₀, hc, hc₀, hcIn₀, hMC⟩ := exists_mainConstruct_levelParams_theta_budget
  obtain ⟨cQ, cR, c₁, hcQ, hcR, hc₁, hterm⟩ := exists_constantQueryTerminal_levelSpec
  refine ⟨c, c₀, max cIn₀ c₁, cQ, hc, hc₀, lt_of_lt_of_le hcIn₀ (le_max_left _ _), hcQ, ?_⟩
  intro m levels hm θ γ ρ₀ hγ0 hγ1 hρ₀ hρ₀1 hθ0 hθret hθcQ hhalf hcap i bound
  have hθ1 : θ ≤ 1 := hθret.trans (mainConstructRetention_le_one hc₀ hγ0.le)
  have hδle : θ ^ i * ρ₀ ≤ ρ₀ := by
    have hp : θ ^ i ≤ 1 := pow_le_one₀ hθ0.le hθ1
    nlinarith
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hdiv : (θ ^ i * ρ₀) / (c₀ : ℝ) ≤ ρ₀ / (c₀ : ℝ) := by gcongr
  by_cases hbranch :
      0 < bound ∧ i + 1 < levels ∧
        mainConstructSizeHypAt c c₀ (max cIn₀ c₁) m bound γ (θ ^ i * ρ₀)
  · obtain ⟨hb, hlt, hsize⟩ := hbranch
    obtain ⟨pl, qc, r, hq, hspec⟩ :=
      hMC (max cIn₀ c₁) (le_max_left _ _) bound m i hb hm θ γ ρ₀ hγ0 hγ1 hρ₀ hθ0 hθret
        (by linarith) (by linarith) hsize
    exact ⟨pl, qc, r, Or.inr hq, fun hlast => absurd hlast (by omega),
      fun X' L' hpres _ => hspec X' L' hpres⟩
  · obtain ⟨pl, r, q, _, hqle, _, _, hspec⟩ :=
      hterm (max cIn₀ c₁) (le_max_right _ _) θ ρ₀ γ hγ0 hγ1 hθ0 hθcQ hρ₀ hρ₀1 i bound
    exact ⟨pl, q, r, Or.inl hqle, fun _ => hqle, hspec⟩

/-- **The mixed chain as a family of per-level verifiers, without the assumption `c₁ ≤ cIn`.**
The conclusion of `exists_terminalCrossover_inhabitedRobustInnerFamily` at `cIn = max cIn₀ c₁`. -/
theorem exists_terminalCrossover_inhabitedRobustInnerFamily_budget :
    ∃ c c₀ cIn cQ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧ 0 < cQ ∧
      ∀ (m levels : ℕ), 2 ≤ m →
        ∀ θ γ ρ₀ : ℝ, 0 < γ → γ < 1 / 2 → 0 < ρ₀ → ρ₀ ≤ 1 → 0 < θ →
          θ ≤ mainConstructRetention c₀ γ → θ ≤ 1 / (cQ : ℝ) →
          ρ₀ / (c₀ : ℝ) < 1 / 2 → ρ₀ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          ∃ ℓIn rIn d : ℕ → ℕ → ℕ,
            InhabitedRobustInnerFamily cIn ℓIn rIn d θ (2 * γ) ρ₀ levels ∧
            (∀ i bound : ℕ,
              d i bound ≤ terminalQueryCount cQ (θ ^ i * ρ₀) γ ∨
                d i bound ^ m <
                  mainConstructLevelQueryCap c c₀ cIn m bound γ (θ ^ i * ρ₀)) ∧
            (∀ i bound : ℕ,
              i + 1 = levels → d i bound ≤ terminalQueryCount cQ (θ ^ i * ρ₀) γ) := by
  classical
  obtain ⟨c, c₀, cIn, cQ, hc, hc₀, hcIn, hcQ, hcross⟩ :=
    exists_terminalCrossover_levelParams_budget
  refine ⟨c, c₀, cIn, cQ, hc, hc₀, hcIn, hcQ, ?_⟩
  intro m levels hm θ γ ρ₀ hγ0 hγ1 hρ₀ hρ₀1 hθ0 hθret hθcQ hhalf hcap
  choose pl qc r hcapq hlast hspec using
    hcross m levels hm θ γ ρ₀ hγ0 hγ1 hρ₀ hρ₀1 hθ0 hθret hθcQ hhalf hcap
  exact ⟨pl, r, qc, fun i _ bound X' L' hpres hne => hspec i bound X' L' hpres hne,
    fun i bound => hcapq i bound, fun i bound => hlast i bound⟩

/-- **The query bound of Theorem 2.6's chain from the mixed chain, at every `q₀`, without the
assumption `c₁ ≤ cIn`.**

This is `exists_terminalCrossover_chainQuery_le_div` with that assumption discharged. -/
theorem exists_terminalCrossover_chainQuery_le_div_budget :
    ∃ c c₀ cIn cQ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧ 0 < cQ ∧
      ∀ (m levels : ℕ), 2 ≤ m → 0 < levels →
        ∀ θ γ ρ₀ : ℝ, 0 < γ → γ < 1 / 2 → 0 < ρ₀ → ρ₀ ≤ 1 → 0 < θ →
          θ ≤ mainConstructRetention c₀ γ → θ ≤ 1 / (cQ : ℝ) →
          ρ₀ / (c₀ : ℝ) < 1 / 2 → ρ₀ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          ∀ ε : ℝ, 0 < ε →
            (1 / θ) ^ (levels - 1) * (terminalSoundnessFactor γ : ℝ) ≤ 1 / ε →
            ∀ cq : ℕ,
              (cQ : ℝ) * (1 / ρ₀ + (terminalSoundnessFactor γ : ℝ) * ε) ≤ (cq : ℝ) →
              ∃ ℓIn rIn d : ℕ → ℕ → ℕ,
                InhabitedRobustInnerFamily cIn ℓIn rIn d θ (2 * γ) ρ₀ levels ∧
                ∀ q₀ : ℕ, ((chainQuery d q₀ levels : ℕ) : ℝ) ≤ (cq : ℝ) / ε := by
  obtain ⟨c, c₀, cIn, cQ, hc, hc₀, hcIn, hcQ, hfam⟩ :=
    exists_terminalCrossover_inhabitedRobustInnerFamily_budget
  refine ⟨c, c₀, cIn, cQ, hc, hc₀, hcIn, hcQ, ?_⟩
  intro m levels hm hlevels θ γ ρ₀ hγ0 hγ1 hρ₀ hρ₀1 hθ0 hθret hθcQ hhalf hcap ε hε0 hfit cq hcq
  obtain ⟨ℓIn, rIn, d, hfamily, _, hlast⟩ :=
    hfam m levels hm θ γ ρ₀ hγ0 hγ1 hρ₀ hρ₀1 hθ0 hθret hθcQ hhalf hcap
  refine ⟨ℓIn, rIn, d, hfamily, fun q₀ => ?_⟩
  exact chainQuery_le_div_of_terminal hlevels hθ0 hρ₀ hε0
    (fun b => hlast (levels - 1) b (by omega)) hfit hcq

end

end
end PCP.BGHSV05
