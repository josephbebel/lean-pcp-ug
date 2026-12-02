import PCP.BGHSV05.Theorem26.Crossover
import PCP.BGHSV05.Theorem26.TerminalBase
import PCP.BGHSV05.Theorem26.WalkChernoff

/-!
# The constant-query terminal ingredient of Theorem 2.6's chain

The Stage I chain of Theorem 3.3 of *Robust PCPs of Proximity, Shorter PCPs and Applications to
Coding* (BGHSV04a, formalized in `PCP.BGHSV04`), as set up in `PCP.BGHSV05.Theorem26.Composition`
(`PCP.BGHSV05.exists_theorem26_chainIngredients`), can terminate with
`PCP.BGHSV05.exists_readAll_presentedRobustVerifierSpec`, the verifier that reads the whole implicit
input.  Its query count *is* the statement size, so the chain has to drive the statement size
itself down to the query budget, and that is what makes Theorem 2.6's last accounting clause

`∀ᶠ m, chainQuery (d m) (q₀ m) (levels m) ≤ cq / ε m`

unreachable above the crossing point computed in `PCP.BGHSV05.Theorem26.BudgetAccounting`: with
`d i bound = bound` at the terminal, `queryBudget_sq_ge_of_chain` forces the query budget to be at
least `√(log₂(1/θ)·log₂log₂ q₀)` bits, and §6.2's Basic-Verifier starts the chain at
`q₀ = polylog T`, where that quantity diverges.

BGHSV04a finishes instead with a **constant-query PCP of proximity**: query complexity `O(1/δ)` at
the proximity `δ = θ^{levels}·ρ₀` it is applied at, randomness polynomial in the statement size, and
a linear-size decision circuit.  This file

* states that ingredient in exactly the shape `PCP.BGHSV05.InhabitedRobustInnerFamily` uses
  (`exists_constantQueryTerminal_levelSpec`), and assembles it from the base test and its
  randomness-efficient repetition; the base test rests on
  `PCP.BGHSV05.exists_hadamardCircuitInputPCPP`; and
* proves the accounting payoff: once the chain's last level is served by such an ingredient, its
  query count no longer mentions `q₀` or the statement size at all (`chainQuery_le_of_terminal`),
  and the sixth clause reduces to two inequalities in the *parameters* `θ, ρ₀, levels, γ, ε` alone
  (`chainQuery_le_div_of_terminal`).

## Why the obstruction disappears

`chainQuery d q₀ levels = d (levels-1) (chainQuery d q₀ (levels-1))`.  The read-everything terminal
has `d (levels-1) b = b`, so the chain's query count is the *statement size reached after
`levels-1` compositions*, a quantity that starts at `q₀` and can only shrink by the `m`-th-root
rate `mainConstructLevelQueryRoot` measures, at a cost of `m^c` per level and `(1/θ)^{c·levels}` at
the last.  The constant-query terminal has `d (levels-1) b ≤ Q` with `Q` independent of `b`
(`terminalQueryCount`), so `chainQuery d q₀ levels ≤ Q` *whatever* `q₀` is.  Neither cost is
charged, and neither of `queryBudget_sq_ge`, `queryBudget_sq_ge_of_chain`,
`clog_div_le_clog_mainConstructLevelQueryRoot` is contradicted: they remain true statements about
the read-everything terminal.

## The remaining trade-off

`terminalQueryCount cQ δ γ = cQ·⌈1/δ⌉·(⌈log₂⌈1/γ⌉⌉+1)`: the `⌈1/δ⌉` is the number of implicit-input
coordinates a `δ`-proximity test must sample, and the logarithmic factor is the number of
repetitions needed to bring a constant soundness error down to the chain's per-level budget `γ`.
At `δ = θ^{levels-1}·ρ₀` this is `Θ((1/θ)^{levels}·log(1/γ))`, so the clause `chainQuery ≤ cq/ε`
holds as soon as `levels` is chosen with `(1/θ)^{levels-1}·log(1/γ) ≤ 1/ε`, which is the paper's
`levels = log_m(1/ε)` at `1/θ ≤ m`, shifted by the logarithmic factor.  That is
`chainQuery_le_div_of_terminal`'s `hfit`, and it constrains only `levels` and `ε`; the
read-everything terminal's constraint is on the query *budget*, which no choice of `levels` or `m`
can meet.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## The terminal ingredient's query complexity -/

/-- The number of independent repetitions a constant-query test needs to bring a constant soundness
error down to `γ`: `⌈log₂(⌈1/γ⌉ + 1)⌉ + 1`. -/
def terminalSoundnessFactor (γ : ℝ) : ℕ := Nat.clog 2 (⌈(1 : ℝ) / γ⌉₊ + 1) + 1

theorem terminalSoundnessFactor_pos (γ : ℝ) : 0 < terminalSoundnessFactor γ := Nat.succ_pos _

/-- **The query complexity of BGHSV04a's terminal constant-query PCP of proximity**, at proximity
parameter `δ` and soundness error `γ`: `cQ·⌈1/δ⌉·(⌈log₂(⌈1/γ⌉+1)⌉+1)`.

It does not mention the statement size, which is why this ingredient meets Theorem 2.6's query
clause. -/
def terminalQueryCount (cQ : ℕ) (δ γ : ℝ) : ℕ :=
  cQ * ⌈(1 : ℝ) / δ⌉₊ * terminalSoundnessFactor γ

theorem terminalQueryCount_pos {cQ : ℕ} {δ γ : ℝ} (hcQ : 0 < cQ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < terminalQueryCount cQ δ γ := by
  have h1 : 0 < ⌈(1 : ℝ) / δ⌉₊ := by
    have hone : (1 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]; linarith
    exact Nat.ceil_pos.2 (by linarith)
  exact Nat.mul_pos (Nat.mul_pos hcQ h1) (terminalSoundnessFactor_pos γ)

/-- The real-valued bound `terminalQueryCount cQ δ γ ≤ cQ·(1/δ + 1)·Λ`. -/
theorem terminalQueryCount_le {cQ : ℕ} {δ γ : ℝ} (hδ0 : 0 < δ) :
    ((terminalQueryCount cQ δ γ : ℕ) : ℝ) ≤
      (cQ : ℝ) * ((1 : ℝ) / δ + 1) * (terminalSoundnessFactor γ : ℝ) := by
  have hceil : ((⌈(1 : ℝ) / δ⌉₊ : ℕ) : ℝ) ≤ (1 : ℝ) / δ + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hΛ : (0 : ℝ) ≤ (terminalSoundnessFactor γ : ℝ) := Nat.cast_nonneg _
  have hcQ : (0 : ℝ) ≤ (cQ : ℝ) := Nat.cast_nonneg _
  have : ((terminalQueryCount cQ δ γ : ℕ) : ℝ)
      = (cQ : ℝ) * ((⌈(1 : ℝ) / δ⌉₊ : ℕ) : ℝ) * (terminalSoundnessFactor γ : ℝ) := by
    simp [terminalQueryCount]
  rw [this]
  have := mul_le_mul_of_nonneg_left hceil hcQ
  exact mul_le_mul_of_nonneg_right this hΛ

/-! ## Soundness amplification arithmetic -/

/-- **`(1/2)^Λ ≤ γ` at `Λ = terminalSoundnessFactor γ`.**

This is the property of `terminalSoundnessFactor` that `exists_constantQueryTerminal_levelSpec`
uses: `Λ` repetitions of a test with soundness error `1/2` bring the error below `γ`. -/
theorem one_div_two_pow_terminalSoundnessFactor_le {γ : ℝ} (hγ : 0 < γ) :
    ((1 : ℝ) / 2) ^ terminalSoundnessFactor γ ≤ γ := by
  have hceil : (1 : ℝ) / γ ≤ (⌈(1 : ℝ) / γ⌉₊ : ℝ) := Nat.le_ceil _
  have hclog : ⌈(1 : ℝ) / γ⌉₊ + 1 ≤ 2 ^ Nat.clog 2 (⌈(1 : ℝ) / γ⌉₊ + 1) :=
    Nat.le_pow_clog (by norm_num) _
  have hclogR : ((⌈(1 : ℝ) / γ⌉₊ : ℝ) + 1) ≤ (2 : ℝ) ^ Nat.clog 2 (⌈(1 : ℝ) / γ⌉₊ + 1) := by
    exact_mod_cast hclog
  have hposc : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 (⌈(1 : ℝ) / γ⌉₊ + 1) := by positivity
  have hbig : (1 : ℝ) / γ < (2 : ℝ) ^ terminalSoundnessFactor γ := by
    rw [terminalSoundnessFactor, pow_succ]
    nlinarith
  have hpow : (0 : ℝ) < (2 : ℝ) ^ terminalSoundnessFactor γ := by positivity
  rw [div_pow, one_pow, div_le_iff₀ hpow]
  have hmul := mul_lt_mul_of_pos_left hbig hγ
  rw [mul_one_div, div_self (ne_of_gt hγ)] at hmul
  linarith

/-! ## The two ingredients the terminal is assembled from

The construction is split into the two parts of BGHSV04a's terminal PCPP: a
*constant-query base test* at a constant soundness error, and a *randomness-efficient repetition*
that drives the error down while retaining a constant fraction of the robustness. Everything that
joins them to the level datum used by `PCP.BGHSV05.InhabitedRobustInnerFamily` — the query-count
arithmetic, the randomness padding to a power-of-two carrier, Stage I's addressability invariant
`bound + pl ≤ 2^r·q`, the randomness bound `r ≤ cR·(decisionBudget cIn bound + q + 1)²` and the
soundness doubling `γ ↦ 2γ` — is proved in `exists_constantQueryTerminal_levelSpec` below. -/

/-- **The proof length and random-tape size the terminal's Hadamard PCPP charges**, at
decision-budget constant `cIn` and statement size `bound`: `2 ^ (cP·(N+1)²)` for
`N = decisionBudget cIn bound`.

The Hadamard proof is the encoding of a satisfying wire assignment of the decision circuit together
with the encoding of its tensor square, so it has `2^{Θ(N²)}` entries and the verifier needs
`Θ(N²)` coins to index a random point of the tensor table. Both are recorded by the *same* bound
because both enter the assembly the same way, through `⌈log₂ ·⌉`. -/
def terminalSizeBound (cP cIn bound : ℕ) : ℕ :=
  2 ^ (cP * (decisionBudget cIn bound + 1) ^ 2)

theorem terminalSizeBound_pos (cP cIn bound : ℕ) : 0 < terminalSizeBound cP cIn bound :=
  Nat.two_pow_pos _

/-- The randomness bookkeeping of the terminal's assembly: the Hadamard tape `cP·(N+1)²` plus the
repetition's additive `cS·t` coins fit inside `(cP+cS)·(N + t·q₀ + 1)²`, because `t ≤ t·q₀` and
`N + 1 ≤ N + t·q₀ + 1`. -/
theorem terminalRandExponent_le (cP cS cIn bound t q₀ : ℕ) (hq₀ : 0 < q₀) :
    cP * (decisionBudget cIn bound + 1) ^ 2 + cS * t ≤
      (cP + cS) * (decisionBudget cIn bound + t * q₀ + 1) ^ 2 := by
  have h1 : (decisionBudget cIn bound + 1) ^ 2
      ≤ (decisionBudget cIn bound + t * q₀ + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have ht : t ≤ t * q₀ := Nat.le_mul_of_pos_right _ hq₀
  have hsq : decisionBudget cIn bound + t * q₀ + 1
      ≤ (decisionBudget cIn bound + t * q₀ + 1) ^ 2 :=
    Nat.le_self_pow (by norm_num) _
  have h2 : t ≤ (decisionBudget cIn bound + t * q₀ + 1) ^ 2 := by omega
  calc cP * (decisionBudget cIn bound + 1) ^ 2 + cS * t
      ≤ cP * (decisionBudget cIn bound + t * q₀ + 1) ^ 2
        + cS * (decisionBudget cIn bound + t * q₀ + 1) ^ 2 :=
        Nat.add_le_add (Nat.mul_le_mul (le_refl _) h1) (Nat.mul_le_mul (le_refl _) h2)
    _ = (cP + cS) * (decisionBudget cIn bound + t * q₀ + 1) ^ 2 := (Nat.add_mul _ _ _).symm

/-- **The terminal's constant-query base test**, at constant soundness error `1/2`.

Query complexity `cQ₀·⌈1/δ⌉` (the `O(1)` Hadamard tests plus the `⌈1/δ⌉` input-consistency
queries), robustness `δ/cQ₀`, proof length and random tape inside `terminalSizeBound cP cIn bound`,
and the decision circuit and inhabitedness carried through.  Nothing here mentions the statement
size in the query count.

The proof rests on `PCP.BGHSV05.exists_hadamardCircuitInputPCPP`, the Hadamard PCP of proximity
for a circuit read on its input wires.  What the base test bundles *around* that construction is
established here:

* **Robustness** is not an extra clause at these parameters.  With `cQ₀ := 4·cH` the recorded
  robustness `δ/cQ₀` satisfies `ρ·q < 1` (`terminalBaseRobustness_mul_queryCount_lt_one`), less
  than one bit of the local view, so a local view within `ρ` of accepting *is* accepting and
  `RobustSoundnessProb ρ (1/2)` follows from ordinary soundness
  (`robustSoundnessProb_of_granularity`).  Its side condition is the carried inhabitedness, which
  `not_robustSoundnessProb_of_acceptLocal_empty` shows cannot be dropped.
* **The `O(q)` decision circuit** is a corollary of the local predicate's shape: the Hadamard tests
  and the `⌈1/δ⌉` input-consistency triples are a conjunction of `O(q)` constant-width checks
  (`BoundedArityLocalPredicate`), and `decisionComplexityPresented_of_boundedArityLocalPredicate`
  turns that into a presentation inside `decisionBudget cIn q` for every `cIn` above the absolute
  constant `c₁ = 4 + c₀·(2^k·(k+2)+k+4)`.  That constant is this theorem's `c₁`.
* **Inhabitedness** is carried: `LangInhabited L'` supplies an accepted implicit input, whose
  honest proof gives an accepting local view at every random string.
* **The sizes are uniform in the language** because `exists_canonicalDecisionCircuit` pads every
  incoming presentation to the canonical gate budget `decisionBudget cIn bound`, so the Hadamard
  construction is always run at a circuit with exactly `bound + decisionBudget cIn bound`
  variables, and `2^{cP·(bound+N+1)²} ≤ 2^{4cP·(N+1)²} = terminalSizeBound (4cP) cIn bound`. -/
theorem exists_terminalBaseVerifier :
    ∃ cQ₀ cP c₁ : ℕ, 0 < cQ₀ ∧ 0 < cP ∧ 0 < c₁ ∧
      ∀ cIn : ℕ, c₁ ≤ cIn →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∀ bound : ℕ,
            ∃ (pl q : ℕ) (Rand : Type) (randFintype : Fintype Rand) (_ : Nonempty Rand),
              0 < q ∧
              q ≤ cQ₀ * ⌈(1 : ℝ) / δ⌉₊ ∧
              bound + pl ≤ terminalSizeBound cP cIn bound ∧
              @Fintype.card Rand randFintype ≤ terminalSizeBound cP cIn bound ∧
              ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
                DecisionComplexityPresented cIn X' bound L' → LangInhabited L' →
                  ∃ V : PresentedRobustVerifierSpec cIn X' bound pl q Rand L' δ (1 / 2)
                      (δ / (cQ₀ : ℝ)) 1 1,
                    LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  classical
  obtain ⟨cH, cP, c₀, k, hcH, hcP, hc₀, hk, hhad⟩ := exists_hadamardCircuitInputPCPP
  refine ⟨4 * cH, 4 * cP, 4 + c₀ * (2 ^ k * (k + 2) + k + 4), by omega, by omega, by omega, ?_⟩
  intro cIn hcIn δ hδ0 hδ1 bound
  have hcIn1 : 0 < cIn := lt_of_lt_of_le (by omega) hcIn
  have h1d : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hceilpos : 0 < ⌈(1 : ℝ) / δ⌉₊ := Nat.ceil_pos.2 (by linarith)
  have hqpos : 0 < cH * ⌈(1 : ℝ) / δ⌉₊ := Nat.mul_pos hcH hceilpos
  have hboundN : bound ≤ decisionBudget cIn bound :=
    le_trans (Nat.le_mul_of_pos_left bound hcIn1) (le_decisionBudget cIn bound)
  obtain ⟨pl, Rand, rfin, rne, hpl, hcard, hspec⟩ :=
    hhad bound (decisionBudget cIn bound) δ hδ0 hδ1
  have hsize : (2 : ℕ) ^ (cP * (bound + decisionBudget cIn bound + 1) ^ 2)
      ≤ terminalSizeBound (4 * cP) cIn bound := by
    rw [terminalSizeBound]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h1 : bound + decisionBudget cIn bound + 1 ≤ 2 * (decisionBudget cIn bound + 1) := by omega
    have h2 : (bound + decisionBudget cIn bound + 1) ^ 2
        ≤ (2 * (decisionBudget cIn bound + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
    calc cP * (bound + decisionBudget cIn bound + 1) ^ 2
        ≤ cP * (2 * (decisionBudget cIn bound + 1)) ^ 2 := Nat.mul_le_mul_left _ h2
      _ = 4 * cP * (decisionBudget cIn bound + 1) ^ 2 := by ring
  refine ⟨pl, cH * ⌈(1 : ℝ) / δ⌉₊, Rand, rfin, rne, hqpos, ?_, hpl.trans hsize,
    hcard.trans hsize, ?_⟩
  · exact Nat.mul_le_mul_right _ (by omega)
  · intro X' L' hpres hne
    obtain ⟨⟨Cf, hnv, hdec⟩⟩ := exists_canonicalDecisionCircuit hpres
    have hLeq : circuitInputLanguage Cf = L' := by
      funext x y
      exact propext (hdec x y).symm
    refine exists_presentedRobustVerifierSpec_of_langEq hLeq ?_
    have hinh : ∀ x : X', ∃ y : PCP.BGHSV04.ImplicitInput bound 1, circuitInputLanguage Cf x y := by
      intro x
      obtain ⟨y, hy⟩ := hne x
      exact ⟨y, (hdec x y).1 hy⟩
    obtain ⟨V, hba, hinhV⟩ := hspec X' Cf hnv hinh
    have hlocal : ∀ (x : X') (R : Rand), ∃ w, V.toQueryVerifier.acceptLocal x R w :=
      (langInhabited_compositionInnerLang_iff V).1 hinhV
    have hgran : δ / ((4 * cH : ℕ) : ℝ) * ((cH * ⌈(1 : ℝ) / δ⌉₊ : ℕ) : ℝ) < 1 :=
      terminalBaseRobustness_mul_queryCount_lt_one hcH hδ0 hδ1
    exact ⟨⟨⟨⟨V⟩, robustSoundnessProb_of_granularity V hlocal hgran⟩,
      decisionComplexityPresented_of_boundedArityLocalPredicate hba hqpos hk hcIn⟩, hinhV⟩

/-! ## Randomness-efficient repetition

The terminal drives the base test's soundness error down while retaining a constant fraction of
its robustness.

* Soundness error `ε`: run the base test `t` times on the `t` steps of an expander walk on the
  base verifier's random tape, with `t = Θ(log(1/ε))`; that is the
  `t ≤ cT·terminalSoundnessFactor ε` clause, and it is the second factor of `terminalQueryCount`.
  The walk, rather than independent repetition, keeps the *randomness* additive,
  `|Rand'| ≤ |Rand|·2^{cS·t}`, and Theorem 2.6's randomness clause needs that: `t` independent
  copies would cost `t·cP·N²` coins, which exceeds `cR·(N + q + 1)²` whenever `N ≫ q`.
* Robustness `ρ/cB`: `hitterRepeat`'s local view is the concatenation of the `t` local views, and
  `PCP.BGHSV04.PCPPVerifier.hitterRepeat_localDistToAccept_eq_avg` says its local distance to
  acceptance is the *average* of the `t` block distances.  Each block is at distance `> ρ` with
  probability `≥ 1/2`, so all but an exponentially small fraction of walks have a constant fraction
  of their blocks at distance `> ρ`, hence average distance `≥ ρ/cB`.  A union bound would only give
  `ρ/t`, which is not enough: the level datum needs `θ·δ` for a `θ` fixed before `γ`, while `t`
  grows with `1/γ`.

The module `PCP.BGHSV05.Theorem26.WalkChernoff` supplies `PCP.BGHSV05.exists_chernoffWalkHitter`
(the expander-walk hitter at base density `1/2`, walk length `1024·Λ` for any `Λ` with
`(1/2)^Λ ≤ ε`, sample space at most `|Rand|·2^{cS·t}`, together with an *exponential* lower-tail
estimate at the constant fraction `1/8`, for `{0,1}`-valued functions of mean at least `1/2`) and
`PCP.BGHSV05.hitterRepeat_robustSoundnessProb_of_quarter_deviation` (the transfer
`RobustSoundnessProb ρ (1/2) ↦ RobustSoundnessProb (ρ/8) ε`).  That tail is not Gillman's moment
generating function: for a two-valued weight it is one Markov step on the product
`∏ⱼ (2 − f(walkⱼ))`, whose expectation the reweighted operator norm bounds directly.

The threshold is the *constant* `1/8` rather than something proportional to `ρ` because
`RobustVerifierSpec` carries the probabilistic Definition 2.6 robustness, so at soundness error
`1/2` the *bad* randomness set has measure at most `1/2` and the *good* set's indicator has mean at
least `1/2`.  Feeding that indicator, not the local-distance function, to the tail estimate gives
`t = Θ(log(1/ε))` with no `1/ρ` factor, and hence keeps the query count at the logarithmic
`cQ·⌈1/δ⌉·⌈log₂(1/γ)⌉` that `terminalQueryCount` records rather than `cQ·⌈1/δ⌉·⌈1/γ⌉`.  The
second-moment (Chebyshev) estimates of `PCP.BGHSV04.Transform.ErrorReduction`
(`PCP.BGHSV04.IndependentSampler.deviation_eventProb_le`,
`PCP.BGHSV04.PairwiseIndependent.affine_deviation_eventProb_le`) are of the form `1/(t·γ²) ≤ ε`
and would force `t = Θ(1/ε)`; they are not used here. -/

/-! ### The gate budget of the repeated decision circuit

`PCP.BGHSV05.DecisionPresentedWithin.hitterRepeat` builds the repeated verifier's decision circuit
out of `t` disjoint copies of the base one plus a `(t-1)`-gate conjunction tree, so it needs

  `t · decisionBudget cIn q + (t − 1) ≤ decisionBudget cIn (t·q)`.

The `t`-fold copies fit exactly (`decisionBudget` is linear in `K` at fixed `logFactor`), so the
whole content is that the conjunction tree fits in the slack created by the growth of
`logFactor`. That slack is needed and present: at `t = 2`, `q = 1`, `cIn = 1`
the inequality is `2·16 + 1 ≤ 2·16`, which is false — `logFactor 1 = logFactor 2 = 2` leaves no
room. From `t ≥ 3` on, `2(q+1) ≤ t·q + 1` forces `logFactor (t·q) ≥ logFactor q + 1`, which is a
factor of at least `(1 + 1/logFactor q)^4` of slack, far more than the single unit per copy that
the conjunction tree costs. The terminal uses `t = 1024·Λ ≥ 1024`. -/

/-- Tripling the implicit-input length gains at least one `logFactor`. -/
theorem logFactor_add_one_le {q t : ℕ} (hq : 0 < q) (ht : 3 ≤ t) :
    logFactor q + 1 ≤ logFactor (t * q) := by
  have h3q : 3 * q ≤ t * q := Nat.mul_le_mul_right q ht
  have hmul : (q + 1) * 2 ≤ t * q + 1 := by omega
  have hlog : Nat.log 2 (q + 1) + 1 = Nat.log 2 ((q + 1) * 2) :=
    (Nat.log_mul_base (by norm_num) (by omega)).symm
  have hmono : Nat.log 2 ((q + 1) * 2) ≤ Nat.log 2 (t * q + 1) := Nat.log_mono_right hmul
  unfold logFactor
  omega

/-- **The decision-budget inequality for hitter repetition**, from `t ≥ 3`. -/
theorem decisionBudget_hitterRepeat_le {cIn q t : ℕ} (hcIn : 0 < cIn) (hq : 0 < q) (ht : 3 ≤ t) :
    t * decisionBudget cIn q + (t - 1) ≤ decisionBudget cIn (t * q) := by
  have hlog := logFactor_add_one_le hq ht
  have h2 : (logFactor q + 1) ^ 4 ≤ logFactor (t * q) ^ 4 := Nat.pow_le_pow_left hlog 4
  have h3 : logFactor q ^ 4 + 1 ≤ (logFactor q + 1) ^ 4 := by
    have hexp : (logFactor q + 1) ^ 4
        = logFactor q ^ 4 + (4 * logFactor q ^ 3 + 6 * logFactor q ^ 2 + 4 * logFactor q + 1) := by
      ring
    rw [hexp]
    exact Nat.add_le_add_left (Nat.le_add_left 1 _) _
  have hpow : logFactor q ^ 4 + 1 ≤ logFactor (t * q) ^ 4 := le_trans h3 h2
  have hcq : 1 ≤ cIn * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsub : t - 1 ≤ t * (cIn * q) := by
    calc t - 1 ≤ t := Nat.sub_le _ _
      _ = t * 1 := (Nat.mul_one t).symm
      _ ≤ t * (cIn * q) := Nat.mul_le_mul_left t hcq
  have hkey : t * (cIn * q * logFactor q ^ 4) + t * (cIn * q)
      ≤ cIn * (t * q) * logFactor (t * q) ^ 4 := by
    calc t * (cIn * q * logFactor q ^ 4) + t * (cIn * q)
        = t * (cIn * q) * (logFactor q ^ 4 + 1) := by ring
      _ ≤ t * (cIn * q) * logFactor (t * q) ^ 4 := Nat.mul_le_mul_left _ hpow
      _ = cIn * (t * q) * logFactor (t * q) ^ 4 := by ring
  unfold decisionBudget
  exact le_trans (Nat.add_le_add_left hsub _) hkey

/-- **Hitter repetition of a presented robust verifier spec.**

Given a hitter sampler `H` of walk length `t` and error `ε` on the base verifier's random tape, and
*any* robustness already established for the repeated verifier
`PCP.BGHSV04.PCPPVerifier.hitterRepeat`, the repetition is again a **presented** robust verifier
spec: query count `t·q`, the same proof, the sampler's random carrier, soundness error `ε`.

Completeness and soundness are carried by `PCP.BGHSV04.PCPPVerifier.hitterRepeat` itself
(soundness is `PCP.HitterSampler.sound` applied to the base verifier's acceptance event); the
decision circuit is `PCP.BGHSV05.DecisionPresentedWithin.hitterRepeat` at the budget checked by
`decisionBudget_hitterRepeat_le`; and the inhabitedness is
`PCP.BGHSV05.hitterRepeat_langInhabited`.  The inhabitedness is transported from `V`, never derived
from robust soundness, which at these parameters would be unsound
(`PCP.BGHSV05.not_robustSoundnessProb_of_acceptLocal_empty`).

The robustness is a hypothesis here.
`PCP.BGHSV05.hitterRepeat_robustSoundnessProb_of_quarter_deviation` produces it at `ρ' = ρ/8`, and
`exists_terminalSamplerRepeat` below supplies it that way.

The hypothesis `3 ≤ t` is the decision-budget side condition discussed above; it is not a
restriction in context, where `t = 1024·terminalSoundnessFactor ε`. -/
theorem exists_presentedHitterRepeat
    {cIn bound pl q t : ℕ} {Rand Sample : Type} [Fintype Rand] [Fintype Sample] [Nonempty Sample]
    {X' : Type} {L' : PCP.BGHSV04.PairLanguage X' bound 1} {δ ρ ρ' ε : ℝ}
    (ht : 3 ≤ t) (hq : 0 < q)
    (V : PresentedRobustVerifierSpec cIn X' bound pl q Rand L' δ (1 / 2) ρ 1 1)
    (hinh : LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier))
    (H : PCP.HitterSampler Rand Sample t (1 / 2) ε)
    (hrep : (PCP.BGHSV04.PCPPVerifier.hitterRepeat V.toSpec.toPCPPVerifier H).RobustSoundnessProb ρ' ε) :
    ∃ W : PresentedRobustVerifierSpec cIn X' bound pl (t * q) Sample L' δ ε ρ' 1 1,
      LangInhabited (PCP.BGHSV04.compositionInnerLang W.toSpec.toPCPPVerifier) := by
  have htpos : 0 < t := by omega
  -- `cIn = 0` is vacuous: the base verifier's own circuit already needs `q ≤ gates ≤ 0`.
  have hcIn : 0 < cIn := by
    rcases Nat.eq_zero_or_pos cIn with hc | hc
    · exfalso
      obtain ⟨gates, hqg, hgB, _⟩ := V.decisionPresented
      rw [hc] at hgB
      simp only [decisionBudget, Nat.zero_mul] at hgB
      omega
    · exact hc
  refine ⟨⟨⟨⟨PCP.BGHSV04.PCPPVerifier.hitterRepeat V.toSpec.toPCPPVerifier H⟩, hrep⟩, ?_⟩, ?_⟩
  · exact DecisionPresentedWithin.hitterRepeat V.toSpec.toPCPPVerifier H htpos
      V.decisionPresented (decisionBudget_hitterRepeat_le hcIn hq ht)
  · exact hitterRepeat_langInhabited V.toSpec.toPCPPVerifier H hinh

/-- **Randomness-efficient repetition of the terminal's base test.**

From a robust PCPP with soundness error `1/2` and robustness `ρ`, `t = Θ(log(1/ε))` steps of an
expander walk on its random tape give soundness error `ε` at robustness `ρ/cB`, query count `t·q`,
the *same* proof, and a random carrier only `2^{cS·t}` times larger. The three constants
`cT, cS, cB` are absolute. -/
theorem exists_terminalSamplerRepeat :
    ∃ cT cS cB : ℕ, 0 < cT ∧ 0 < cS ∧ 0 < cB ∧
      ∀ (cIn bound pl q : ℕ) (Rand : Type) (randFintype : Fintype Rand),
        Nonempty Rand → 0 < q →
        ∀ δ ρ ε : ℝ, 0 < δ → 0 < ρ → 0 < ε → ε < 1 →
          ∃ (t : ℕ) (Rand' : Type) (randFintype' : Fintype Rand') (_ : Nonempty Rand'),
            0 < t ∧
            t ≤ cT * terminalSoundnessFactor ε ∧
            @Fintype.card Rand' randFintype' ≤
              @Fintype.card Rand randFintype * 2 ^ (cS * t) ∧
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              (∃ V : PresentedRobustVerifierSpec cIn X' bound pl q Rand L' δ (1 / 2) ρ 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier)) →
                ∃ W : PresentedRobustVerifierSpec cIn X' bound pl (t * q) Rand' L' δ ε
                    (ρ / (cB : ℝ)) 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang W.toSpec.toPCPPVerifier) := by
  classical
  obtain ⟨cS, hcS, hsampler⟩ := exists_chernoffWalkHitter
  refine ⟨1024, cS, 8, by norm_num, hcS, by norm_num, ?_⟩
  intro cIn bound pl q Rand randFintype hRand hq δ ρ ε _hδ hρ hε0 _hε1
  have hΛpos : 0 < terminalSoundnessFactor ε := terminalSoundnessFactor_pos ε
  have hεΛ : ((1 : ℝ) / 2) ^ terminalSoundnessFactor ε ≤ ε :=
    one_div_two_pow_terminalSoundnessFactor_le hε0
  obtain ⟨Sample, sampleFintype, hne, hcard, H, hdev⟩ :=
    @hsampler Rand randFintype hRand (terminalSoundnessFactor ε) ε hΛpos hεΛ
  have htpos : 0 < 1024 * terminalSoundnessFactor ε := by omega
  have ht3 : 3 ≤ 1024 * terminalSoundnessFactor ε := by omega
  refine ⟨1024 * terminalSoundnessFactor ε, Sample, sampleFintype, hne, htpos, le_rfl,
    hcard, ?_⟩
  rintro X' L' ⟨V, hinh⟩
  have hlocal : ∀ (x : X') (R : Rand), Set.Nonempty
      {w : Fin q → Fin (2 ^ 1) |
        V.toSpec.toPCPPVerifier.toQueryVerifier.acceptLocal x R w} := by
    intro x R
    obtain ⟨w, hw⟩ := (langInhabited_compositionInnerLang_iff _).1 hinh x R
    exact ⟨w, hw⟩
  have hrep := hitterRepeat_robustSoundnessProb_of_quarter_deviation
    htpos hq V.toSpec.toPCPPVerifier H hlocal hρ V.robust hdev
  have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
  rw [h8]
  exact exists_presentedHitterRepeat ht3 hq V hinh H hrep

/-! ## The ingredient -/

/-- **The constant-query terminal ingredient of BGHSV04a's Stage I chain**, at exactly the level
datum `PCP.BGHSV05.InhabitedRobustInnerFamily` uses.

Compare `PCP.BGHSV05.exists_readAll_levelSpec`: there the query count is the statement size
`bound`; here it is `terminalQueryCount cQ (θ^i·ρ₀) γ`, which does not mention `bound`.  Everything
else (the proximity `θ^i·ρ₀`, the soundness error `2·γ`, the robustness `θ^{i+1}·ρ₀`, the carried
circuit presentation and the carried inhabitedness) has the same shape, so this can take the place
of the read-everything fallback in the crossover family of `PCP.BGHSV05.Theorem26.Crossover`.

The side condition `θ ≤ 1/cQ` is the terminal's robustness retention; the chain can meet it, since
its `θ` may be taken to be `min (mainConstructRetention c₀ γ) (1/cQ)` and the Main Construct
delivers robustness `mainConstructRetention c₀ γ · δ₂` at every proximity `δ₂`
(`PCP.BGHSV05.exists_mainConstruct_budgetChainLevel_powTwoRand_capped_uniform`, which quantifies
over `δ₂` and is therefore available at any retention below `mainConstructRetention c₀ γ`).

The proof assembles the parts: the base test (`exists_terminalBaseVerifier`) is repeated
(`exists_terminalSamplerRepeat`) and the result is padded to a power-of-two random carrier with the
floor `⌈log₂(bound + pl)⌉` (`exists_padRandToPowTwo_presented_uniform_inhabited_floor`), which gives
the soundness doubling `γ ↦ 2γ`, Stage I's addressability invariant `bound + pl ≤ 2^r·q`, and the
randomness bound `r ≤ cR·(decisionBudget cIn bound + q + 1)²` (`terminalRandExponent_le`).  The
chain's constants come out as `cQ = cQ₀·cT·cB` and `cR = cP + cS`. -/
theorem exists_constantQueryTerminal_levelSpec :
    ∃ cQ cR c₁ : ℕ, 0 < cQ ∧ 0 < cR ∧ 0 < c₁ ∧
      ∀ cIn : ℕ, c₁ ≤ cIn →
        ∀ θ ρ₀ γ : ℝ, 0 < γ → γ < 1 / 2 → 0 < θ → θ ≤ 1 / (cQ : ℝ) → 0 < ρ₀ → ρ₀ ≤ 1 →
          ∀ i bound : ℕ,
            ∃ pl r q : ℕ,
              0 < q ∧
              q ≤ terminalQueryCount cQ (θ ^ i * ρ₀) γ ∧
              r ≤ cR * (decisionBudget cIn bound + q + 1) ^ 2 ∧
              bound + pl ≤ 2 ^ r * q ∧
              ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
                DecisionComplexityPresented cIn X' bound L' → LangInhabited L' →
                  ∃ V : PresentedRobustVerifierSpec cIn X' bound pl q (Fin (2 ^ r)) L'
                      (θ ^ i * ρ₀) (2 * γ) (θ ^ (i + 1) * ρ₀) 1 1,
                    LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  classical
  obtain ⟨cQ₀, cP, c₁, hcQ₀, hcP, hc₁, hbase⟩ := exists_terminalBaseVerifier
  obtain ⟨cT, cS, cB, hcT, hcS, hcB, hrep⟩ := exists_terminalSamplerRepeat
  have hcQpos : 0 < cQ₀ * cT * cB := Nat.mul_pos (Nat.mul_pos hcQ₀ hcT) hcB
  refine ⟨cQ₀ * cT * cB, cP + cS, c₁, hcQpos, by omega, hc₁, ?_⟩
  intro cIn hcIn θ ρ₀ γ hγ0 hγ1 hθ0 hθcQ hρ₀0 hρ₀1 i bound
  have hcQR : (1 : ℝ) ≤ ((cQ₀ * cT * cB : ℕ) : ℝ) := by exact_mod_cast hcQpos
  have hcQR0 : (0 : ℝ) < ((cQ₀ * cT * cB : ℕ) : ℝ) := by linarith
  have hθ1 : θ ≤ 1 := hθcQ.trans (by rw [div_le_one hcQR0]; linarith)
  set δ := θ ^ i * ρ₀ with hδdef
  have hδ0 : 0 < δ := mul_pos (pow_pos hθ0 i) hρ₀0
  have hδ1 : δ ≤ 1 := by
    have hp : θ ^ i ≤ 1 := pow_le_one₀ hθ0.le hθ1
    have hp0 : (0 : ℝ) ≤ θ ^ i := (pow_pos hθ0 i).le
    nlinarith
  obtain ⟨pl, q₀, Rand, rfin, rne, hq₀0, hq₀le, hplle, hcardle, hspec⟩ :=
    hbase cIn hcIn δ hδ0 hδ1 bound
  have hcQ₀R : (0 : ℝ) < (cQ₀ : ℝ) := by exact_mod_cast hcQ₀
  have hcBR : (0 : ℝ) < (cB : ℝ) := by exact_mod_cast hcB
  have hcTR : (1 : ℝ) ≤ (cT : ℝ) := by exact_mod_cast hcT
  have hρpos : (0 : ℝ) < δ / (cQ₀ : ℝ) := div_pos hδ0 hcQ₀R
  obtain ⟨t, Rand', rfin', rne', ht0, htle, hcard', hrep'⟩ :=
    hrep cIn bound pl q₀ Rand rfin rne hq₀0 δ (δ / (cQ₀ : ℝ)) γ hδ0 hρpos hγ0 (by linarith)
  obtain ⟨r, hrle, hrfloor, hpad⟩ :=
    exists_padRandToPowTwo_presented_uniform_inhabited_floor Rand' 1 one_pos
      (Nat.clog 2 (bound + pl)) cIn bound pl (t * q₀) 1 1 δ γ ((δ / (cQ₀ : ℝ)) / (cB : ℝ))
  refine ⟨pl, r, t * q₀, Nat.mul_pos ht0 hq₀0, ?_, ?_, ?_, ?_⟩
  · -- the query count: `t·q₀ ≤ (cT·Λ)·(cQ₀·⌈1/δ⌉) ≤ cQ·⌈1/δ⌉·Λ`
    refine (Nat.mul_le_mul htle hq₀le).trans ?_
    rw [terminalQueryCount]
    calc cT * terminalSoundnessFactor γ * (cQ₀ * ⌈(1 : ℝ) / δ⌉₊)
        = cQ₀ * cT * ⌈(1 : ℝ) / δ⌉₊ * terminalSoundnessFactor γ := by ring
      _ ≤ cQ₀ * cT * cB * ⌈(1 : ℝ) / δ⌉₊ * terminalSoundnessFactor γ :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hcB) (le_refl _)) (le_refl _)
  · -- the randomness exponent
    refine hrle.trans ?_
    have hone : ⌈(1 : ℝ) / 1⌉₊ = 1 := by norm_num
    have hpadexp : padRandExponent (Fintype.card Rand') 1 = Nat.clog 2 (Fintype.card Rand') := by
      rw [padRandExponent, hone, Nat.clog_one_right, Nat.add_zero]
    have hcardpow : Fintype.card Rand' ≤
        2 ^ (cP * (decisionBudget cIn bound + 1) ^ 2 + cS * t) := by
      refine hcard'.trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul hcardle (le_refl _)
    have h1 : Nat.clog 2 (Fintype.card Rand') ≤
        cP * (decisionBudget cIn bound + 1) ^ 2 + cS * t := by
      have h := Nat.clog_mono_right 2 hcardpow
      rwa [Nat.clog_pow 2 _ (by norm_num)] at h
    have h2 : Nat.clog 2 (bound + pl) ≤ cP * (decisionBudget cIn bound + 1) ^ 2 := by
      have h := Nat.clog_mono_right 2 hplle
      rwa [terminalSizeBound, Nat.clog_pow 2 _ (by norm_num)] at h
    refine (max_le (by rw [hpadexp]; exact h1) (h2.trans (Nat.le_add_right _ _))).trans ?_
    exact terminalRandExponent_le cP cS cIn bound t q₀ hq₀0
  · -- Stage I's addressability invariant
    calc bound + pl ≤ 2 ^ Nat.clog 2 (bound + pl) := Nat.le_pow_clog (by norm_num) _
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hrfloor
      _ ≤ 2 ^ r * (t * q₀) := Nat.le_mul_of_pos_right _ (Nat.mul_pos ht0 hq₀0)
  · -- the verifier itself
    intro X' L' hpres hne
    have h3 := hpad X' L' (hrep' X' L' (hspec X' L' hpres hne))
    have hs : (1 + (1 : ℝ)) * γ = 2 * γ := by ring
    rw [hs] at h3
    obtain ⟨W, hW⟩ := h3
    have hkeyN : cQ₀ * cB ≤ cQ₀ * cT * cB :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hcT) (le_refl _)
    have hkeyR : (cQ₀ : ℝ) * (cB : ℝ) ≤ ((cQ₀ * cT * cB : ℕ) : ℝ) := by
      exact_mod_cast hkeyN
    have hkey : θ ≤ 1 / ((cQ₀ : ℝ) * (cB : ℝ)) :=
      hθcQ.trans (one_div_le_one_div_of_le (by positivity) hkeyR)
    have hrob : θ ^ (i + 1) * ρ₀ ≤ (δ / (cQ₀ : ℝ)) / (cB : ℝ) := by
      have heq : θ ^ (i + 1) * ρ₀ = θ * δ := by rw [hδdef]; ring
      rw [heq, div_div]
      calc θ * δ ≤ (1 / ((cQ₀ : ℝ) * (cB : ℝ))) * δ := mul_le_mul_of_nonneg_right hkey hδ0.le
        _ = δ / ((cQ₀ : ℝ) * (cB : ℝ)) := by ring
    exact ⟨W.weakenRobustness hrob, hW⟩

/-! ## The chain ingredient assembled from it

`exists_constantQueryTerminal_levelSpec` is stated at one level and one statement size; the family
`PCP.BGHSV05.InhabitedRobustInnerFamily` follows by `choose`, exactly as
`PCP.BGHSV05.exists_inhabitedRobustInnerFamily_of_levelParams` does for the Main Construct, except
that the three bounds are retained rather than discarded, because the accounting uses them. -/

/-- **The constant-query terminal as a chain ingredient family**, together with the three bounds
Theorem 2.6's accounting reads off it: the query count (independent of the statement size), the
randomness exponent (polynomial in the statement size), and Stage I's addressability invariant.

This serves every level, which is more than the chain wants.  Applied at level `0`, i.e. directly
to §6.2's Basic-Verifier at statement size `q₀ = polylog T`, its randomness
`cR·(decisionBudget cIn q₀ + q + 1)²` is `poly(polylog T)`, which exceeds Theorem 2.6's displayed
allowance `cA·((log₂T)^{2ε} + …)` at small `ε`.  That is why BGHSV04a keeps the Main Construct at
levels `0 … levels-2`, where each level costs only logarithmically many coins and shrinks the
statement, and spends the terminal's quadratic randomness only at the last level, where the
statement has already been driven down to `(log₂T)^ε` and `((log₂T)^ε)² = (log₂T)^{2ε}` is the
displayed term.  Assembling that mixed family also requires the Main Construct's level datum at a
retention `θ ≤ min (mainConstructRetention c₀ γ) (1/cQ)` rather than at
`mainConstructRetention c₀ γ` exactly; the underlying
`exists_mainConstruct_budgetChainLevel_powTwoRand_capped_uniform` is quantified over the proximity
parameter `δ₂` and so supports it, while `exists_mainConstruct_levelParams_capped` and
`exists_crossover_levelParams` are stated at that retention. -/
theorem exists_constantQueryTerminal_inhabitedRobustInnerFamily :
    ∃ cQ cR c₁ : ℕ, 0 < cQ ∧ 0 < cR ∧ 0 < c₁ ∧
      ∀ cIn : ℕ, c₁ ≤ cIn →
        ∀ θ ρ₀ γ : ℝ, 0 < γ → γ < 1 / 2 → 0 < θ → θ ≤ 1 / (cQ : ℝ) → 0 < ρ₀ → ρ₀ ≤ 1 →
          ∀ levels : ℕ,
            ∃ ℓIn rIn d : ℕ → ℕ → ℕ,
              InhabitedRobustInnerFamily cIn ℓIn rIn d θ (2 * γ) ρ₀ levels ∧
              (∀ i bound : ℕ, 0 < d i bound) ∧
              (∀ i bound : ℕ, d i bound ≤ terminalQueryCount cQ (θ ^ i * ρ₀) γ) ∧
              (∀ i bound : ℕ,
                rIn i bound ≤ cR * (decisionBudget cIn bound + d i bound + 1) ^ 2) ∧
              (∀ i bound : ℕ, bound + ℓIn i bound ≤ 2 ^ rIn i bound * d i bound) := by
  classical
  obtain ⟨cQ, cR, c₁, hcQ, hcR, hc₁, hlevel⟩ := exists_constantQueryTerminal_levelSpec
  refine ⟨cQ, cR, c₁, hcQ, hcR, hc₁, ?_⟩
  intro cIn hcIn θ ρ₀ γ hγ0 hγ1 hθ0 hθcQ hρ₀0 hρ₀1 levels
  choose pl r q hq0 hqle hrle haddr hspec using
    hlevel cIn hcIn θ ρ₀ γ hγ0 hγ1 hθ0 hθcQ hρ₀0 hρ₀1
  exact ⟨pl, r, q, fun i _ bound X' L' hpres hne => hspec i bound X' L' hpres hne,
    hq0, hqle, hrle, haddr⟩

/-! ## The accounting payoff

Nothing below depends on `exists_constantQueryTerminal_levelSpec`; it is the arithmetic that says
*why* that ingredient meets the sixth clause. -/

/-- **The chain's query count, once its last level is served by a size-independent ingredient.**

`chainQuery d q₀ levels` unfolds to `d (levels-1)` applied to the statement size the chain has
reached, and if `d (levels-1)` is bounded by a constant `Q` uniformly in its argument then that
statement size is irrelevant: `q₀`, `T`, and the rate at which the earlier levels shrink the
statement all drop out.  With the read-everything terminal, `d (levels-1) b = b`
(`chainQuery_eq_of_fallback`), and none of that drops out, which is the content of
`queryBudget_sq_ge_of_chain`. -/
theorem chainQuery_le_of_terminal {d : ℕ → ℕ → ℕ} {q₀ levels Q : ℕ} (hlevels : 0 < levels)
    (hterm : ∀ b, d (levels - 1) b ≤ Q) :
    chainQuery d q₀ levels ≤ Q := by
  obtain ⟨j, rfl⟩ : ∃ j, levels = j + 1 := ⟨levels - 1, by omega⟩
  simpa using hterm (chainQuery d q₀ j)

/-- The terminal's query count at the chain's last proximity value, expanded:
`1/(θ^j·ρ₀) = (1/θ)^j/ρ₀`. -/
theorem one_div_pow_mul {θ ρ₀ : ℝ} (hθ0 : 0 < θ) (hρ₀0 : 0 < ρ₀) (j : ℕ) :
    (1 : ℝ) / (θ ^ j * ρ₀) = (1 / θ) ^ j / ρ₀ := by
  rw [div_pow, one_pow]
  field_simp

/-- **The sixth accounting clause, reduced to two inequalities in the parameters alone.**

With a terminal ingredient whose query count is `terminalQueryCount cQ (θ^{levels-1}·ρ₀) γ`, the
clause `chainQuery ≤ cq/ε` follows from

* `hfit : (1/θ)^{levels-1}·Λ ≤ 1/ε` — the chain is long enough for the target `ε`. This is the
  paper's `levels = log_m(1/ε)` at `1/θ ≤ m`, shifted by the repetition factor
  `Λ = terminalSoundnessFactor γ`; and
* `hcq : cQ·(1/ρ₀ + Λ·ε) ≤ cq` — the query constant. Note `Λ·ε` is bounded whenever `ε` is small
  (`Λ = Θ(log(1/γ)) = Θ(log levels)`), so a single constant `cq` serves the whole small-`ε` range.

Neither mentions `q₀`, the statement size, or `T`. Compare
`PCP.BGHSV05.queryBudget_sq_ge_of_chain`, whose conclusion
`log₂(1/θ)·⌈log₂⌈log₂ q₀⌉⌉ ≤ (log₂ B)² + …` is a constraint on the *budget* `B` in terms of
`q₀`, and which no choice of `levels` or `m` can satisfy once `q₀ = polylog T`. That statement is
untouched: it is about the read-everything terminal, which this ingredient replaces. -/
theorem chainQuery_le_div_of_terminal {d : ℕ → ℕ → ℕ} {q₀ levels cQ cq : ℕ} {θ ρ₀ γ ε : ℝ}
    (hlevels : 0 < levels) (hθ0 : 0 < θ) (hρ₀0 : 0 < ρ₀) (hε0 : 0 < ε)
    (hterm : ∀ b, d (levels - 1) b ≤ terminalQueryCount cQ (θ ^ (levels - 1) * ρ₀) γ)
    (hfit : (1 / θ) ^ (levels - 1) * (terminalSoundnessFactor γ : ℝ) ≤ 1 / ε)
    (hcq : (cQ : ℝ) * (1 / ρ₀ + (terminalSoundnessFactor γ : ℝ) * ε) ≤ (cq : ℝ)) :
    ((chainQuery d q₀ levels : ℕ) : ℝ) ≤ (cq : ℝ) / ε := by
  have hΛ0 : (0 : ℝ) < (terminalSoundnessFactor γ : ℝ) := by
    exact_mod_cast terminalSoundnessFactor_pos γ
  have hcQ0 : (0 : ℝ) ≤ (cQ : ℝ) := Nat.cast_nonneg _
  have hδ0 : 0 < θ ^ (levels - 1) * ρ₀ := mul_pos (pow_pos hθ0 _) hρ₀0
  -- the chain's query count is the terminal's, and mentions neither `q₀` nor the statement size
  have hchain : ((chainQuery d q₀ levels : ℕ) : ℝ) ≤
      ((terminalQueryCount cQ (θ ^ (levels - 1) * ρ₀) γ : ℕ) : ℝ) := by
    exact_mod_cast chainQuery_le_of_terminal
      (Q := terminalQueryCount cQ (θ ^ (levels - 1) * ρ₀) γ) hlevels hterm
  -- expand the terminal's query count
  have hexp := terminalQueryCount_le (cQ := cQ) (γ := γ) hδ0
  rw [one_div_pow_mul hθ0 hρ₀0] at hexp
  -- `ε·((1/θ)^{levels-1}·Λ) ≤ 1`
  have hεA : ε * ((1 / θ) ^ (levels - 1) * (terminalSoundnessFactor γ : ℝ)) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hfit hε0.le
    have hone : ε * (1 / ε) = 1 := by field_simp
    linarith
  -- the whole bound, cleared of `ε`
  have hmain : ε * ((cQ : ℝ) * ((1 / θ) ^ (levels - 1) / ρ₀ + 1)
      * (terminalSoundnessFactor γ : ℝ)) ≤ (cq : ℝ) := by
    have hid : ε * ((cQ : ℝ) * ((1 / θ) ^ (levels - 1) / ρ₀ + 1)
          * (terminalSoundnessFactor γ : ℝ))
        = (cQ : ℝ) * ((ε * ((1 / θ) ^ (levels - 1) * (terminalSoundnessFactor γ : ℝ)))
            * (1 / ρ₀) + (terminalSoundnessFactor γ : ℝ) * ε) := by
      field_simp
    rw [hid]
    have hρnn : (0 : ℝ) ≤ 1 / ρ₀ := div_nonneg zero_le_one hρ₀0.le
    have h1 := mul_le_mul_of_nonneg_right hεA hρnn
    rw [one_mul] at h1
    have h2 : (cQ : ℝ) * ((ε * ((1 / θ) ^ (levels - 1) * (terminalSoundnessFactor γ : ℝ)))
          * (1 / ρ₀) + (terminalSoundnessFactor γ : ℝ) * ε)
        ≤ (cQ : ℝ) * (1 / ρ₀ + (terminalSoundnessFactor γ : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left (by linarith) hcQ0
    linarith
  -- divide back through by `ε`
  rw [le_div_iff₀ hε0]
  have hmul := mul_le_mul_of_nonneg_right (hchain.trans hexp) hε0.le
  rw [mul_comm ((cQ : ℝ) * ((1 / θ) ^ (levels - 1) / ρ₀ + 1)
    * (terminalSoundnessFactor γ : ℝ)) ε] at hmul
  linarith

/-- **Theorem 2.6's sixth accounting clause, from the constant-query terminal, at every `q₀`.**

The conclusion is quantified over `q₀`: *whatever* level-`0` verifier the chain starts from (§6.2's
polylog-query Basic-Verifier included), the chain's query count is at most `cq/ε`, provided only
that the chain is long enough for `ε` (`hfit`) and that `cq` covers the constant (`hcq`).  Neither
side condition mentions `q₀`, the statement size, `T`, or the Main Construct's `m`.

Contrast the read-everything terminal, for which the same conclusion is unreachable:
`PCP.BGHSV05.chainQuery_eq_of_fallback` freezes the chain's query count at the statement size once
the fallback is taken, and `PCP.BGHSV05.queryBudget_sq_ge_of_chain` then forces
`log₂(1/θ)·⌈log₂⌈log₂ q₀⌉⌉ ≤ (log₂ B)² + …` on the query budget `B`, which diverges with
`q₀ = polylog T`. -/
theorem exists_constantQueryTerminal_chainQuery_le_div :
    ∃ cQ cR c₁ : ℕ, 0 < cQ ∧ 0 < cR ∧ 0 < c₁ ∧
      ∀ cIn : ℕ, c₁ ≤ cIn →
        ∀ θ ρ₀ γ : ℝ, 0 < γ → γ < 1 / 2 → 0 < θ → θ ≤ 1 / (cQ : ℝ) → 0 < ρ₀ → ρ₀ ≤ 1 →
          ∀ levels : ℕ, 0 < levels →
            ∀ ε : ℝ, 0 < ε →
              (1 / θ) ^ (levels - 1) * (terminalSoundnessFactor γ : ℝ) ≤ 1 / ε →
              ∀ cq : ℕ,
                (cQ : ℝ) * (1 / ρ₀ + (terminalSoundnessFactor γ : ℝ) * ε) ≤ (cq : ℝ) →
                ∃ ℓIn rIn d : ℕ → ℕ → ℕ,
                  InhabitedRobustInnerFamily cIn ℓIn rIn d θ (2 * γ) ρ₀ levels ∧
                  (∀ i bound : ℕ,
                    rIn i bound ≤ cR * (decisionBudget cIn bound + d i bound + 1) ^ 2) ∧
                  (∀ i bound : ℕ, bound + ℓIn i bound ≤ 2 ^ rIn i bound * d i bound) ∧
                  (∀ q₀ : ℕ, 0 < chainQuery d q₀ levels) ∧
                  ∀ q₀ : ℕ, ((chainQuery d q₀ levels : ℕ) : ℝ) ≤ (cq : ℝ) / ε := by
  obtain ⟨cQ, cR, c₁, hcQ, hcR, hc₁, hfam⟩ :=
    exists_constantQueryTerminal_inhabitedRobustInnerFamily
  refine ⟨cQ, cR, c₁, hcQ, hcR, hc₁, ?_⟩
  intro cIn hcIn θ ρ₀ γ hγ0 hγ1 hθ0 hθcQ hρ₀0 hρ₀1 levels hlevels ε hε0 hfit cq hcq
  obtain ⟨ℓIn, rIn, d, hfamily, hd0, hdle, hrle, haddr⟩ :=
    hfam cIn hcIn θ ρ₀ γ hγ0 hγ1 hθ0 hθcQ hρ₀0 hρ₀1 levels
  refine ⟨ℓIn, rIn, d, hfamily, hrle, haddr, ?_, ?_⟩
  · intro q₀
    obtain ⟨j, hj⟩ : ∃ j, levels = j + 1 := ⟨levels - 1, by omega⟩
    subst hj
    simpa using hd0 j (chainQuery d q₀ j)
  · intro q₀
    exact chainQuery_le_div_of_terminal hlevels hθ0 hρ₀0 hε0
      (fun b => hdle (levels - 1) b) hfit hcq

end

end
end PCP.BGHSV05
