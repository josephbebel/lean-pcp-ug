import PCP.BGHSV04.General.Window.BalancedUniform
import PCP.BGHSV04.General.Parameters.EnlargedSize
import PCP.BGHSV04.General.Parameters.EnlargedNumerics
import PCP.BGHSV04.Transform.BoundedWalkLength
import PCP.BGHSV04.MainConstruct.Assembly
import PCP.BGHSV04.General.Window.BalancedArityCycle
import PCP.BGHSV04.General.Window.RepBound
import PCP.BGHSV04.General.Parameters.WindowChoices
import PCP.BGHSV04.General.Window.QuadraticDelta
import PCP.BGHSV04.General.Window.BundleWidth
import PCP.BGHSV04.General.Window.QueryClause
import PCP.BGHSV04.General.DummyFree.RepBound
import PCP.BGHSV04.General.DummyFree.BalancedUniform
import PCP.BGHSV04.MainConstruct.Selection
import PCP.BGHSV04.General.Parameters.SizeBounds
import PCP.BGHSV04.General.Parameters.AlphaAtExponent
import PCP.BGHSV04.MainConstruct.Fixed

/-!
# Theorem 3.1 at general ambient dimension with a query bound

For ambient dimension `m ≥ 2`, this module proves Theorem 3.1 (the Main Construct) of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*: Circuit Value has a PCP of
proximity with `RobustSoundnessProb ((1 - γ)·δ) γ`.  The verifier samples lines through a general
window of `F^m`, pads the routing network to a block shape, and balances its query arity.  Naming
the circuit's nodes by points of `H^m` gives the `n^{1/m}` scale of the query count; balancing the
arity costs a factor `M · L` in queries and `1/L` in robustness.

## Main results

* `exists_generalMainConstructExpectedRobust`: the verifier before error reduction, with expected
  robustness `(1 - γ/3)²·δ`.
* `exists_generalMainConstructCarrier`: the verifier after the error reduction of Lemma 2.11, with
  its query count in the form `generalWindowPackagedQueryCount m n rep fieldExp width`.
* `exists_generalMainConstruct`: Theorem 3.1 at general `m ≥ 2` with the query bound below.

## Query bound and comparison with the paper

The natural-number bound is
`Q^m < C^m * (2^m * (5 * (3 * n + 19)))`, with
`C = generalMainConstructQueryConstant c m n γ δ =
(m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2)^(c·m)`.
Thus the polynomial exponent in this module depends on `m`, whereas the query bound displayed in
Theorem 3.1 has a fixed exponent.  The dependence comes from charging the repetition of the input
queries against the whole field rather than against the input locations on the sampled line
(section 4 below).

`exists_generalMainConstructFixed` (module `PCP.BGHSV04.MainConstruct.Fixed`) proves the
fixed-exponent theorem, using an input slot tiled to the fixed width `(7|F| + |H|) + w`, which
does not depend on the line or on `rep`.  Its field exponent includes a term `⌈log₂⌈1/γ⌉⌉/m`
required by the density condition.  The case `m = 1` (`exists_mainConstruct`, module
`PCP.BGHSV04.MainConstruct.Assembly`) is a separate statement, with a different ambient space and
an existential query count.

## Size hypothesis and parameter range

The hypothesis is `n^{1/m} ≥ m^{cm}/(γδ)^4`.  The seed space of the small-bias sample space of
Alon–Goldreich–Håstad–Peralta (AGHP) must fit in `F^m`, which requires `4·(N/λ + 1)^2 < |F|^m`,
where `N = m·log₂|F|` and `λ` is the bias of Claim 8.5.  At `m = 2` a third-power size hypothesis
leaves a logarithmic deficit; the fourth power gives the necessary slack.
`exists_seedThreshold_blockExpBsvw` (module `PCP.BGHSV04.MainConstruct.Selection`, with the
estimates of `PCP.BGHSV04.Claim85.SeedThreshold`) proves the corresponding explicit seed bound.

The parameter selection uses a soundness constant that does not depend on the repetition or on
the arity-balancing parameter, and a local view without dummy queries in which the input and proof
queries receive complementary shares of the weight; this permits `δ = O(γ)`.  Section 3 below
describes the construction and its restriction on short inputs.  The arithmetic bounds identify
`generalWindowPackagedQueryCount` with the verifier's query count, including the bounded walk
used to pass from expected to probabilistic robustness.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section


/-! ### 3. The verifier before and after error reduction

The construction uses the enlarged field `blockWindowMainConstructField m n ε`, whose exponent
satisfies `2^fieldExp ≤ (m + ⌈1/ε⌉ + 2)^20`, independently of `n`.  Padding the routing network
makes its dimension divisible by `m` at a cost below `2^m` in the node count.  Balancing the arity
replaces factorial repetition by `M · L` queries and loses at most `1/L` in robustness.

The soundness constant `α` does not depend on the repetition or on `L`.  It is chosen before `ε`,
the field and the repetition parameters; `L = ⌈4/(γδ)⌉` depends on the target errors.  The local
accepting sets are nonempty, as robust composition requires.  The query bound includes the
bounded repetition and the polynomial walk length of Lemma 2.11.  The walk must have length at
least `2/(εγ²)` because of its real-valued tail bound; a logarithmic hitting bound for Boolean
functions alone does not suffice.

The input and proof queries receive complementary shares of the query weight.  This gives an
algebraic requirement independent of the shares and permits `δ = O(γ)`.  Two independently capped
shares would instead force `δ = O(γ²·ε)`, as shown in `PCP.BGHSV04.General.Window.QuadraticDelta`.

The existential constant absorbs the constant of the Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW)
low-degree test and its height threshold; the argument does not give a computable value for it.
For `m ≥ 2` the construction also requires `K / |F|^{m-1} ≥ 5038848/samplingDelta³`, where `K`
is the input length.  This excludes short inputs: the condition fails when
`K = o(n^{(m-1)/m})`, a restriction that does not arise at `m = 1`.
-/

/-- Theorem 3.1's verifier at general ambient dimension `m ≥ 2`, before Lemma 2.11.

There is `c > 0` such that, under the hypotheses of Theorem 3.1, Circuit Value has a PCPP verifier
with expected robustness `(1 - γ/3)²·δ`, base soundness `s < 1`, nonempty local accepting sets,
and query count `generalWindowPackagedQueryCount m n rep fieldExp width`, where
`(8 + rep)·2^{fieldExp}·(width·t)` is at most `generalMainConstructQueryConstant c m n γ δ` for the
walk length `t = goldreichWalkLengthBound s γ (γ·(1 - γ/3)²·δ/3)` of the subsequent error
reduction.

This is `exists_generalMainConstructExpectedRobust_selection`: the verifier of
`exists_uniformBlockPaddedGeneralWindowBaseBalancedVerifierAlphaUniformL` at
`F = blockWindowMainConstructField m n (bsvwEpsilon α)`, `L = ⌈4/(γδ)⌉`,
`samplingDelta = generalWindowSamplingParam (bsvwEpsilon α) (γ/2) δ / 2`,
`bundleBits = blockExpBundleBits m n (blockWindowFieldExponent m (bsvwEpsilon α))`, and `rep` from
`exists_rep_blockWindowMainConstructField_generalWindowBase_atConstant_bounded`, with the seed
bound `exists_seedThreshold_blockExpBsvw` discharged by the fourth-power size hypothesis.  The
exponent of the query constant is `c·m`; `exists_generalMainConstructFixed` proves the
fixed-exponent version. -/
theorem exists_generalMainConstructExpectedRobust :
    ∃ c : ℕ, 0 < c ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen rep fieldExp width : ℕ) (Rand : Type) (_ : Fintype Rand)
              (_ : Nonempty Rand) (s : ℝ),
            0 < width ∧ 0 ≤ s ∧ s < 1 ∧
            (8 + rep) * 2 ^ fieldExp *
                (width * goldreichWalkLengthBound s γ (γ * ((1 - γ / 3) ^ 2 * δ) / 3)) ≤
              generalMainConstructQueryConstant c m n γ δ ∧
            ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1
                (generalWindowPackagedQueryCount m n rep fieldExp width) Rand
                (circuitValueLanguage n) δ s,
              (∀ (x : CircuitValueInput n) (R : Rand), Set.Nonempty
                {w : Fin (generalWindowPackagedQueryCount m n rep fieldExp width) →
                    Fin (2 ^ 1) | V.toQueryVerifier.acceptLocal x R w}) ∧
                V.RobustSoundness ((1 - γ / 3) ^ 2 * δ) := by
  exact exists_generalMainConstructExpectedRobust_selection

/-- Theorem 3.1 at general ambient dimension `m ≥ 2`, with the query count in the form
`generalWindowPackagedQueryCount m n rep fieldExp width`.

There is `c > 0` such that, for circuits of size `n` under the hypotheses of Theorem 3.1, Circuit
Value has a PCP of proximity with proximity parameter `δ`, soundness error `γ` and robust soundness
`(1 - γ)·δ` at error `γ`, whose constant `(8 + rep)·2^{fieldExp}·width` is at most
`generalMainConstructQueryConstant c m n γ δ`.

This is the general-`m` counterpart of `exists_mainConstruct`.  Here `m` is the ambient dimension
of the arithmetization of §6.2 (it enters the query count through `blockHeight m n`), whereas in
`exists_mainConstructExpectedRobust` it enters only the size hypothesis.

The proof applies the paper's second step to `exists_generalMainConstructExpectedRobust`: the
error reduction of Lemma 2.11 at the bounded walk length of
`goldreichPoweredWalkHitterRepeat_of_parameters_le`.  The walk length `t` is absorbed into the
width (`generalWindowPackagedQueryCount_mul`), so the query bound survives the error reduction. -/
theorem exists_generalMainConstructCarrier :
    ∃ c : ℕ, 0 < c ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen rep fieldExp width : ℕ) (Rand : Type) (_ : Fintype Rand)
              (_ : Nonempty Rand),
            0 < width ∧
            (8 + rep) * 2 ^ fieldExp * width ≤ generalMainConstructQueryConstant c m n γ δ ∧
            ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1
                (generalWindowPackagedQueryCount m n rep fieldExp width) Rand
                (circuitValueLanguage n) δ γ,
              V.RobustSoundnessProb ((1 - γ) * δ) γ := by
  obtain ⟨c, hc, hchain⟩ := exists_generalMainConstructExpectedRobust
  refine ⟨c, hc, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  obtain ⟨proofLen, rep, fieldExp, width, Rand, randFintype, randNonempty, s, hw, hs0, hs1,
    hC, V, hlocal, hrobust⟩ := hchain n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  let _ : Fintype Rand := randFintype
  let _ : Nonempty Rand := randNonempty
  have hρpos : 0 < (1 - γ / 3) ^ 2 * δ := mainConstruct_expectedRobustness_pos hδ0 hγ1
  have hslack : 0 < γ * ((1 - γ / 3) ^ 2 * δ) / 3 := by positivity
  obtain ⟨t, Sample, sampleFintype, ht, htle, hcard, _hbits, H, hprob⟩ :=
    goldreichPoweredWalkHitterRepeat_of_parameters_le hs0 hs1 hγ0 hslack
      (generalWindowPackagedQueryCount_pos hw) V hlocal hrobust
  let _ : Fintype Sample := sampleFintype
  have hSampleNonempty : Nonempty Sample := Fintype.card_pos_iff.mp hcard
  have hQ : generalWindowPackagedQueryCount m n rep fieldExp (width * t) =
      t * generalWindowPackagedQueryCount m n rep fieldExp width :=
    generalWindowPackagedQueryCount_mul m n rep fieldExp width t
  refine ⟨proofLen, rep, fieldExp, width * t, Sample, sampleFintype, hSampleNonempty,
    Nat.mul_pos hw ht, ?_, ?_⟩
  · exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htle)) hC
  · rw [hQ]
    exact ⟨PCPPVerifier.hitterRepeat V H,
      PCPPVerifier.robustSoundnessProb_mono _ hprob (mainConstruct_robustness_slack hδ0 hγ1)⟩

/-! ### 4. The query constant is `m^{Θ(m)}`, so the exponent is `c·m`

**Lower bound: a fixed power of the base is not reachable for this query count.**

The constant `(8 + rep)·2^{fieldExp}·width` of `generalWindowPackagedQueryCount` is at least
`(118·m·(m+1) + 1)^m`, i.e. `m^{Θ(m)}`, not a fixed power of `m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2`.
Two lower bounds, both forced by the construction, combine:

* **The field must exceed the interpolation grid by `2^{fieldExp} ≥ 118·m·(m+1) + 1` per axis.**
  The hypothesis `hFsize` of `exists_generalWindowVerifier_atDegrees` reads
  `(118·m·(m+1) + 1)·2^h ≤ ε·|F|` with `|F| = 2^{h + fieldExp}` and `ε ≤ 1/100`
  (`blockWindowMainConstructField_hFsize` proves it for the enlarged field, and
  `blockMainConstructField_generalWindow_rootZero_infeasible` shows it fails for the smaller one).
  So `2^{fieldExp} ≥ 100·(118·m·(m+1) + 1)` for any admissible field.

* **The input queries must be repeated `rep ≳ |F|^m / n` times.**
  The input term of `bundledPhysicalGeneralWindowWeightedRobustThreshold` is
  `(|F|/M/weightTotal)·(inputRepeat·(rep·slotLower/|F|)·(inputFarDelta - samplingDelta/324))` with
  `M = baseGeneralQueryCardDen rep slotUpper nodeCount F
     = bundledPhysicalGeneralQueryCount F nodeCount + |F| + rep·slotUpper`, so reaching
  `(1 - γ/3)²·δ` forces `rep·slotUpper ≳ C/γ` for `C = Θ(|F|)`.  This is the hypothesis
  `hinputShare` of `bundledPhysicalGeneralWindowWeightedRobustThreshold_ge_expectedRobustness`,
  discharged by `exists_rep_baseShares` at `rep = ⌈6·C/(γ·slotUpper)⌉`.  Since
  `slotUpper = ⌊(1 + samplingDelta/648)·(n/|F|^{m-1})⌋` and `2^{m·blockHeight m n} ≥ 5(3n + 19)`,
  `C/slotUpper = Θ(|F|^m/n) = Θ(2^{fieldExp·m})`, independently of `n`.

Hence `(8 + rep)·2^{fieldExp}·width = Ω(2^{fieldExp·(m+1)}/γ) = Ω((118·m·(m+1))^m)`, while at the
tight end of the size hypothesis `log₂ n ≈ c·m²·log₂ m`, so a fixed power of the base is
`Θ((c·m²·log₂ m)^c)`.  For every fixed `c`, a bound by a fixed power of the base therefore fails
for all large `m`: `m^{Θ(m)}` beats `m^{O(1)}`.

**The factor `m` comes from the query accounting, not from the soundness argument.**

`rep` itself is forced: the input locations lie on the `2^h`-per-axis interpolation grid inside
`F^m`, occupy a `2^{-fieldExp·m}` fraction of the cube, and the input queries must be repeated
that many times to receive `1 - γ/6` of the query weight.  What is not forced is multiplying `rep`
by `|F|`.  `bundledPhysicalGeneralFullQueryCountRep rep F h` and `baseGeneralQueryCardDen rep K h F`
are the same expression `(7|F| + h) + rep·K` at two values of `K`
(`bundledPhysicalGeneralFullQueryCountRep_eq_baseGeneralQueryCardDen`, by `rfl`): the shares of
§8.3 are taken at `K ≈ inputN/|F|^{m-1}`, the number of input locations on the sampled line, while
the query count is taken at the worst case `K = |F|`, because `proximityInputSlotRep rep` has a
line-dependent cardinality and a uniform `queryCount` cannot depend on the line.
`packaged_ge_dilution_mul_honest` (module `PCP.BGHSV04.General.Window.RepetitionWidth`) measures
that gap, and the `1/K` dilution inside `rep` is what it cancels against.

The complementary `γ/12` share of the proof queries, returned together with `hinputShare` by
`exists_rep_baseShares`, bounds the local view `C + rep·K` by `12·C/γ` for every admissible `rep`,
with no `K` in the statement (`baseGeneralQueryCardDen_le_of_proofShare`, and `≤ 96·|F|/γ` in
`baseGeneralQueryCardDen_le_field_of_proofShare`).  This matches the paper's accounting: the
weighting paragraph of §8.4 charges the repeated queries a factor `O(1/γ)`, and the paper's `rep`
is `Θ(|F|^m/(γ·n))`, never multiplied by `|F|`.

**The fixed-width tiling** uses the line-independent total input width
`generalWindowInputWidth C γ = ⌈6C/γ⌉` (module `PCP.BGHSV04.General.Window.FixedInputWidth`): the
line's input slot is tiled into a fixed number of positions instead of repeating each position a
fixed number of times.  Both shares of §8.3 then hold exactly on every line, with no sampling
window and no `K` (`generalWindowInputWidth_inputShare`, `generalWindowInputWidth_proofShare`), and
`generalWindowFixedWidth_le_field` gives `≤ 72·|F|/γ`, polynomial in `m`, which is the bound
displayed in Theorem 3.1.

**Upper bound: the exponent `c·m` is reachable.**

Write `B = generalMainConstructQueryBase m n γ δ = m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2`, so `B ≥ 4`
(`four_le_generalMainConstructQueryBase`, using `2 ≤ m`).  Each factor of
`(8 + rep)·2^{fieldExp}·(width·t)` except `rep` is bounded by a fixed power of `B`; `rep` costs
`Θ(m)` powers, and there are `O(1)` factors:

* `2^{fieldExp} ≤ (m + ⌈1/ε⌉ + 2)^20 ≤ B^{c₁}`, by `pow_blockWindowFieldExponent_le_poly` at
  `fieldExp = blockWindowFieldExponent m ε`.  `ε = bsvwEpsilon α` does not depend on `n` (nor does
  the BSVW constant `α`), so `m + ⌈1/ε⌉ + 2 ≤ B^{k}` for a `k` depending only on `α`, and
  `c₁ = 20·k`.
* `8 + rep ≤ B^{c₁·m + c₂}`: `rep = ⌈6·C/(γ·slotUpper)⌉` with `C/slotUpper = Θ(2^{fieldExp·m})`, so
  `rep ≤ (2^{fieldExp})^m · O(⌈1/γ⌉) ≤ (B^{c₁})^m · B^{c₂}`.  This is the only exponent depending on
  `m`, and it is why the exponent is linear in `m`.
* `width·t ≤ B^{c₃}`: `L = ⌈3/ρ⌉` with `ρ = γ·((1-γ/3)²·δ)/3`, `inputRepeat + proofRepeat = Θ(1/γ)`,
  `bundleBits + eccBlockLength bundleBits = poly(m, log n)`, and
  `t ≤ goldreichWalkLengthBound s γ ρ ≤ 2⌈1/ε⌉⌈1/(1-s)⌉ + 2⌈1/ε⌉⌈1/γ⌉² + 1` by
  `goldreichWalkLengthBound_le`; each is a fixed power of `B`, so their product is `B^{c₃}`.

Multiplying, `(8 + rep)·2^{fieldExp}·(width·t) ≤ B^{c₁·m + c₁ + c₂ + c₃}`.  Since `2 ≤ m`, taking
`c ≥ c₁ + (c₁ + c₂ + c₃)` gives `c₁·m + c₁ + c₂ + c₃ ≤ c·m`, and
`pow_le_generalMainConstructQueryConstant` gives the bound.  The universal `c` also absorbs the
`α`-dependence of `c₁` and the second size condition, depending on `α`,
`blockBsvwHeightThreshold m α ≤ blockHeight m n + blockFieldExponent m`.

**The bound is not vacuous.**  The size hypothesis `n^{1/m} ≥ m^{cm}/(γδ)⁴` controls
`m^{Θ(m)}`: it forces `log₂ n ≳ c·m²·log₂ m`, so `B^{c·m} ≤ n^{O(1)/(c·m)}·…` and the bound
`Q^m < C^m·2^m·5(3n+19)` still reads `Q = O(n^{(1 + O(1/c))/m})`.  An unconstrained `∃ C` would be
satisfied by any verifier; `exists_mainConstruct` states no query bound at all.

**Fixed-width accounting.**  The `Θ(m)` in the exponent comes from charging `rep` against `|F|`.
Under the fixed-width tiling the constant becomes `O(|F|/γ)·width`, `c₁·m` becomes a fixed `c₁`,
and the bound can be stated at `base ^ c`, the paper's displayed `n^{1/m}·poly(log n, 1/δ)`.  This
is `exists_generalMainConstructFixed`.
-/

/-! ### 5. Theorem 3.1 at general ambient dimension -/

/-- **Theorem 3.1 (Main Construct) at general ambient dimension `m ≥ 2`, with its query bound.**

There is `c > 0` such that, for `n > 0`, `m ≥ 2`, `0 < δ, γ < 1/2`, `n^{1/m} ≥ m^{cm}/(γδ)⁴` and
`δ ≤ γ/c`, Circuit Value has a PCPP verifier with `RobustSoundnessProb ((1 - γ)·δ) γ` (the
robustness clause of `PCP.BGHSV04.exists_mainConstruct`) whose query count satisfies

`queryCount ^ m < ((m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2) ^ (c·m)) ^ m * (2 ^ m * (5 * (3 * n + 19)))`.

This is the `blockHeight` form of the `n^{1/m}` lemmas of `PCP.BGHSV04.General.Window.QueryCount`.
`5·(3n + 19)` is the node count of the padded routing network (`pow_blockHeight_pow_lt`), so the
second factor is `2^m · |H|^m` and the bound reads `queryCount < 2 · C · (5(3n+19))^{1/m}` for
`C = generalMainConstructQueryConstant c m n γ δ`, i.e.

`queryCount = O(n^{1/m} · m^{Θ(m)} · poly(log n, 1/γ, 1/δ)) = O(n^{(1 + O(1/c))/m})`.

**The exponent is `c·m`.**  Theorem 3.1 displays `n^{1/m}·poly(log n, 1/δ)`, a fixed power.
Section 4 of this file explains the difference: `hFsize` forces `2^{fieldExp} = Ω(m²)` and the
input share forces `rep = Θ(2^{fieldExp·m})`, both independently of `n`.  The exponent `c·m`
absorbs these costs, and the size hypothesis `n^{1/m} ≥ m^{cm}/(γδ)⁴` keeps `m^{Θ(m)}` below
`n^{O(1)/(c·m)}`.  The factor `m` in the exponent comes from the worst-case `|slot| ≤ |F|` query
accounting (`packaged_ge_dilution_mul_honest`), not from the soundness argument;
`exists_generalMainConstructFixed` removes it using the fixed-width tiling
(`generalWindowFixedWidth_le_field`).

**On `2 ≤ m`.**  The proof of Theorem 3.1 fails at `m = 1`, where the paper's step
`m^{cm} ≥ 8000·(c_F m²)^{m-1}` reads `1 ≥ 8000`.  See the section on `m ≥ 2` in
`PCP.BGHSV04.MainConstruct.Assembly` and `PCP/BGHSV04/ERRATA.md` E24, which also shows that no
choice of the internal constants of Claim 8.5 covers `m = 1`.  At `m = 1` the bound above would
be vacuous anyway, since `2^1·5(3n+19)` is itself linear in `n`.

The proof applies `generalWindowPackagedQueryCount_pow_lt_of_le` to
`exists_generalMainConstructCarrier`. -/
theorem exists_generalMainConstruct :
    ∃ c : ℕ, 0 < c ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen queryCount : ℕ) (Rand : Type) (_ : Fintype Rand) (_ : Nonempty Rand),
            queryCount ^ m <
                generalMainConstructQueryConstant c m n γ δ ^ m *
                  (2 ^ m * (5 * (3 * n + 19))) ∧
              ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1 queryCount Rand
                  (circuitValueLanguage n) δ γ,
                V.RobustSoundnessProb ((1 - γ) * δ) γ := by
  obtain ⟨c, hc, hchain⟩ := exists_generalMainConstructCarrier
  refine ⟨c, hc, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  obtain ⟨proofLen, rep, fieldExp, width, Rand, randFintype, randNonempty, hw, hC, V, hrobust⟩ :=
    hchain n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  exact ⟨proofLen, _, Rand, randFintype, randNonempty,
    generalWindowPackagedQueryCount_pow_lt_of_le (by omega) hw hC, V, hrobust⟩

end

end
end PCP.BGHSV04
