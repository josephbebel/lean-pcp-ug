import PCP.BGHSV04.Transform.ErrorReduction
import PCP.BGHSV04.MainConstruct.Parameters

/-!
# Theorem 3.1 (Main Construct): the two-step assembly

Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity*, prove Theorem 3.1
(§8.3, the paragraph beginning "The manner in which the robustness of the verifier is expressed in
Lemma 8.11 differs from that in Theorem 3.1 in two aspects") in two steps:

1. **§8.3 weighting.** Combine the separate proof-oracle and input-oracle robustness bounds of
   Lemma 8.11 into a single expected-robustness bound, by giving weight `1 - γ/3` to the input
   oracle and `γ/3` to the proof oracle (i.e. repeating queries, Remark 7.3).  This yields a PCPP
   verifier for Circuit Value with proximity parameter `δ` and expected robustness
   `ρ = (1 - γ/3)^2 * δ`.
2. **Lemma 2.11.** Move from expected robustness to (probabilistic) robust soundness by error
   reduction on expander neighbourhoods, with slackness `γ' = γ * ρ / 3` and output error `γ`.
   This yields robust-soundness error `γ` with robustness
   `ρ - γ' = (1 - γ/3)^3 * δ ≥ (1 - γ) * δ`.

For step 2, `goldreichPoweredWalkHitterRepeat_of_parameters` is the finite Lemma 2.11 transfer and
`PCPPVerifier.hitterRepeat` is the repeated verifier.  This file composes it with step 1
(`exists_mainConstructExpectedRobust`, which rests on `exists_mainConstructVerifier`) to give
`exists_mainConstruct`.

The parameter `m` is quantified as `2 ≤ m`, the range the paper's proof covers; see the section
"Why Theorem 3.1 is stated here for `m ≥ 2`" below, and `PCP/BGHSV04/ERRATA.md` E24.
-/

namespace PCP.BGHSV04
section

open PCP

noncomputable section

namespace PCPPVerifier

variable {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand : Type*} [Fintype Rand]
  {L : PairLanguage X K answerBits} {δ s : ℝ}

/-- Probabilistic robust soundness is monotone in the robustness parameter: a verifier that
rarely leaves the local view within distance `ρ` also rarely leaves it within any smaller
distance `ρ'`. -/
theorem robustSoundnessProb_mono
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    {ρ ρ' s' : ℝ} (h : V.RobustSoundnessProb ρ s') (hle : ρ' ≤ ρ) :
    V.RobustSoundnessProb ρ' s' := by
  intro x y hfar π
  refine le_trans (Probability.eventProb_mono
    (E := fun R : Rand => V.localDistToAccept x (combineProof y π) R ≤ ρ')
    (F := fun R : Rand => V.localDistToAccept x (combineProof y π) R ≤ ρ)
    (fun R hR => le_trans hR hle)) ?_
  exact h x y hfar π

end PCPPVerifier

/-! ### The §8.3 arithmetic behind the two-step assembly -/

/-- The paper's slackness arithmetic for Theorem 3.1: with expected robustness
`ρ = (1 - γ/3)^2 * δ` and slackness `γ * ρ / 3`, Lemma 2.11's output robustness
`ρ - γ * ρ / 3 = (1 - γ/3)^3 * δ` is at least the claimed `(1 - γ) * δ`. -/
theorem mainConstruct_robustness_slack
    {δ γ : ℝ} (hδ : 0 < δ) (hγ1 : γ < 1 / 2) :
    (1 - γ) * δ ≤ (1 - γ / 3) ^ 2 * δ - γ * ((1 - γ / 3) ^ 2 * δ) / 3 := by
  nlinarith [sq_nonneg γ, sq_nonneg (γ * δ), mul_nonneg (sq_nonneg γ) hδ.le,
    mul_nonneg (mul_nonneg (sq_nonneg γ) hδ.le) hδ.le]

/-- The expected robustness `(1 - γ/3)^2 * δ` used by the Theorem 3.1 assembly is positive. -/
theorem mainConstruct_expectedRobustness_pos
    {δ γ : ℝ} (hδ : 0 < δ) (hγ1 : γ < 1 / 2) :
    0 < (1 - γ / 3) ^ 2 * δ := by
  have h : 0 < 1 - γ / 3 := by linarith
  positivity

/-- A binary field with a `ZMod 2`-basis indexed by `Fin f` has exactly `2 ^ f` elements.

This discharges the hypothesis `Fintype.card F = 2 ^ answerBits` of
`commonTwoIndex_weightedBinaryPCPP_poweredErrorReduction` (and of
`commonTwoIndex_weightedBinaryDistance_avg_ge_of_sixWay`): every field of the construction comes
with such a basis, so the binary answer alphabet can be taken with `answerBits = f`, and then no
queried proof symbol is malformed. -/
theorem card_eq_two_pow_of_zmodTwoBasis
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) :
    Fintype.card F = 2 ^ f := by
  have h : Fintype.card F = Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) F :=
    Module.card_eq_pow_finrank
  rw [Module.finrank_eq_card_basis basis] at h
  simpa using h

/-! ### The size hypothesis as a numeric bound

Theorem 3.1's hypothesis `n^{1/m} ≥ m^{cm} / (γδ)³` is used by the construction only through the
numeric consequence `(γδ)³ · n ≥ (constant)`: the sampling parameter `samplingDelta = Θ(γδ)` of
Claim 8.5 must satisfy `samplingDelta³ · n ≥ 768 · (1 + λ|F|)`.  The three lemmas below extract
that consequence, so that the construction itself never mentions `m` or `Real.rpow`.

They also show where the case `m = 1` fails: there `m^{cm} = 1` for every `c`, so
`mainConstruct_sizeBound_of_hypothesis` needs `2 ≤ m`. -/

/-- `n^{1/m} ≤ n` for `n ≥ 1` and `m ≥ 1`. -/
theorem mainConstruct_rpow_le_self {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Real.rpow (n : ℝ) (1 / (m : ℝ)) ≤ (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hle : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hm1
  calc Real.rpow (n : ℝ) (1 / (m : ℝ)) ≤ Real.rpow (n : ℝ) 1 :=
        Real.rpow_le_rpow_of_exponent_le hn1 hle
    _ = (n : ℝ) := Real.rpow_one _

/-- `m^{cm} ≥ 2^{2c}` for `m ≥ 2`.  This is where a large constant `c` helps; for `m = 1` it does
not. -/
theorem mainConstruct_two_pow_le_rpow {c m : ℕ} (hm : 2 ≤ m) :
    (2 : ℝ) ^ (2 * c) ≤ Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcast : Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) = (m : ℝ) ^ (c * m) :=
    Real.rpow_natCast (m : ℝ) (c * m)
  rw [hcast]
  calc (2 : ℝ) ^ (2 * c) ≤ (m : ℝ) ^ (2 * c) :=
        pow_le_pow_left₀ (by norm_num) hm2 (2 * c)
    _ ≤ (m : ℝ) ^ (c * m) := by
        refine pow_le_pow_right₀ (by linarith) ?_
        calc 2 * c = c * 2 := by ring
          _ ≤ c * m := Nat.mul_le_mul_left c hm

/-- **The size hypothesis, for `m ≥ 2`.**  `n^{1/m} ≥ m^{cm}/(γδ)³` gives `(γδ)³ · n ≥ c`, the
numeric bound the construction needs, because `m^{cm} ≥ 2^{2c} > c`. -/
theorem mainConstruct_sizeBound_of_hypothesis {c n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    {δ γ : ℝ} (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hsize : Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
      Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 3) :
    (c : ℝ) ≤ (γ * δ) ^ 3 * (n : ℝ) := by
  have hcube : (0 : ℝ) < (γ * δ) ^ 3 := by positivity
  have hself := mainConstruct_rpow_le_self (n := n) (m := m) hn (by omega)
  have hdiv : Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 3 ≤ (n : ℝ) :=
    le_trans hsize hself
  have hmul : Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) ≤ (γ * δ) ^ 3 * (n : ℝ) := by
    rw [div_le_iff₀ hcube] at hdiv
    linarith [hdiv]
  have htwo : (2 : ℝ) ^ (2 * c) ≤ Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) :=
    mainConstruct_two_pow_le_rpow hm
  have hcc : (c : ℝ) ≤ (2 : ℝ) ^ (2 * c) := by
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : (2 : ℕ) ^ c ≤ 2 ^ (2 * c) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : (c : ℝ) ≤ ((2 ^ (2 * c) : ℕ) : ℝ) := by exact_mod_cast le_of_lt (lt_of_lt_of_le h1 h2)
    simpa using this
  linarith

/-- **The size hypothesis at `m = 1`.**  It gives only `(γδ)³ · n ≥ 1`, since `1^{c} = 1`.

This is why `exists_mainConstruct` is stated for `m ≥ 2`: at `m = 1` the constant `c` gives
nothing, so the paper's step "`n^{1/m} ≥ m^{cm}/δ³` implies
`n^{1/m} ≥ 8000·(c_F m²)^{m-1}/δ³` for a suitably large `c`" fails.  The construction does not
use this lemma. -/
theorem mainConstruct_sizeBound_one_of_hypothesis {c n : ℕ} {δ γ : ℝ}
    (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hsize : Real.rpow (n : ℝ) (1 / ((1 : ℕ) : ℝ)) ≥
      Real.rpow ((1 : ℕ) : ℝ) ((c * 1 : ℕ) : ℝ) / (γ * δ) ^ 3) :
    (1 : ℝ) ≤ (γ * δ) ^ 3 * (n : ℝ) := by
  have hcube : (0 : ℝ) < (γ * δ) ^ 3 := by positivity
  have h1 : Real.rpow ((1 : ℕ) : ℝ) ((c * 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_one]
    exact Real.one_rpow _
  have h2 : Real.rpow (n : ℝ) (1 / ((1 : ℕ) : ℝ)) = (n : ℝ) := by
    rw [Nat.cast_one, div_one]
    exact Real.rpow_one _
  rw [h1, h2, ge_iff_le, div_le_iff₀ hcube] at hsize
  linarith

/-! ### Step 1: the §8.3 weighted expected-robustness statement -/

/-- **Step 1 of Theorem 3.1, with the size hypothesis reduced to a numeric bound.**

There is `c > 0` such that for every `n > 0`, `0 < δ < 1/2`, `0 < γ < 1/2` with `δ ≤ γ/c` and
`c ≤ (γδ)³ · n`, Circuit Value on circuits of size `n` has a PCPP verifier with proximity parameter
`δ` and expected robustness `(1 - γ/3)² · δ`.  It differs from
`exists_mainConstructExpectedRobust` only in that `m` and `Real.rpow` are gone:
`mainConstruct_sizeBound_of_hypothesis` shows that `(c : ℝ) ≤ (γ δ)³ · n` follows from Theorem
3.1's `n^{1/m} ≥ m^{cm}/(γδ)³` when `m ≥ 2`, and the construction uses the size hypothesis only
through that bound (the sampling condition `samplingDelta³ · n ≥ 768 · (1 + λ|F|)` of Claim 8.5,
with `samplingDelta = Θ(γδ)`).

It is proved by `exists_mainConstructVerifier`.  The verifier has no dummy positions in its local
view (`PCP.BGHSV04.Binary.DummyFreeShare`), which avoids the cap `δ = O(γ²)` of
`bundledPhysicalShortWeightedRobustThresholdValidRep_forces_quadratic_delta`;
`exists_rep_bundledPhysicalShortBaseRobustThreshold_ge_expectedRobustness` proves that its five-term
threshold is at least `(1 - γ/3)² · δ`.

`exists_mainConstructVerifier` instantiates
`exists_uniformBundledPhysicalShort_baseBinaryPCPPVerifier` at `F = GaloisField 2 (B + 14)` with
`B := uniformRouteDimension n`, `assignmentDegree = repairDegree = 2 ^ B`,
`constraintDegree = 117 · 2 ^ B`, `ε = 1/100`, `bundleBits = (B + 14) · 25B`, the nonzero-scalar
direction sampler (bias `1/(|F| - 1)`), `samplingDelta = γδ/2` and the `rep` given by
`exists_rep_bundledPhysicalShortBaseRobustThreshold_ge_expectedRobustness`, and proves every numeric
side condition; `(γδ)³ · n ≥ c` is used once, for the sampling condition `hparam` of Claim 8.5. -/
theorem exists_mainConstructExpectedRobust_of_sizeBound :
    ∃ c : ℕ, 0 < c ∧
      ∀ (n : ℕ), 0 < n →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          δ ≤ γ / (c : ℝ) → (c : ℝ) ≤ (γ * δ) ^ 3 * (n : ℝ) →
          ∃ (proofLen queryCount : ℕ) (Rand : Type) (_ : Fintype Rand) (_ : Nonempty Rand)
              (s : ℝ), 0 < queryCount ∧ 0 ≤ s ∧ s < 1 ∧
            ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1 queryCount Rand
                (circuitValueLanguage n) δ s,
              (∀ (x : CircuitValueInput n) (R : Rand), Set.Nonempty
                {w : Fin queryCount → Fin (2 ^ 1) | V.toQueryVerifier.acceptLocal x R w}) ∧
                V.RobustSoundness ((1 - γ / 3) ^ 2 * δ) := by
  refine ⟨mainConstructConstant, mainConstructConstant_pos, ?_⟩
  intro n hn δ γ hδ0 hδ1 hγ0 hγ1 hδγ hsize
  exact exists_mainConstructVerifier n hn δ γ hδ0 hδ1 hγ0 hγ1 hδγ hsize

/-! ### Why Theorem 3.1 is stated here for `m ≥ 2`

The paper writes Theorem 3.1's quantifier as "for all `n, m ∈ ℤ⁺`", but its proof is valid only
for `m ≥ 2`, and the gap is visible in one line of the paper.  Both the proof of Theorem 7.1 (end
of §7.1) and the proof of Theorem 3.1 (§8.3) discharge the soundness hypothesis of Lemma 7.5 /
Lemma 8.11, which is `n ≥ 8000·|F|^{m-1}/δ³`, equivalently `n^{1/m} ≥ 8000·(c_F m²)^{m-1}/δ³`, by
the single step

> "By hypothesis of Theorem 7.1, `n^{1/m} ≥ m^{cm}/δ³` for a suitably large constant `c`.  This
> implies that `n^{1/m} ≥ 8000·(c_F m²)^{m-1}/δ³`."

That implication needs `m^{cm} ≥ 8000·(c_F m²)^{m-1}`.  For `m ≥ 2` a large enough universal `c`
gives it (`m^{cm} ≥ 2^{2c}`, `mainConstruct_two_pow_le_rpow`).  At `m = 1` it reads `1 ≥ 8000`,
which is false for every `c`: `m^{cm} = 1^{c} = 1`, so the hypothesis degenerates to
`n ≥ 1/(γδ)³` (`mainConstruct_sizeBound_one_of_hypothesis`) and the constant `c` plays no role.
The paper does not use `m = 1` either: its only use of Theorem 3.1, in the proof of Theorem 3.3,
sets `m = (log n)^{1/t} ≥ 2`.  Stating the Lean theorem with `2 ≤ m` therefore matches what the
paper proves.

`PCP.BGHSV04.Bundle.PCPP.RepObstruction` shows that with this construction no choice of the two
numeric constants of Claim 8.5 (`a`, its deviation scale; `b`, the denominator of its failure
probability) covers `m = 1`:

* the regime `γ → 0` forces `a/b ≥ 27` (`sizeBound_forced_of_sampling_general`);
* the regime `γ → 1/2` forces `a²·b ≤ 8`, because every use of Claim 8.5 needs
  `samplingDelta < inputFarDelta` while `inputFarDelta` is Theorem 3.1's own `δ`
  (`aSquaredB_le_inputFarDeltaCubeN_of_samplingDelta_lt`), and
  `mainConstruct_worstCase_deltaCubeN_witness` gives, for every `m ≥ 6`, a witness
  (`γ = (m-1)/(2m)`, `δ = 2/(m-1)`, `n = m³`) meeting the `m = 1` hypothesis with `(γδ)³·n = 1`
  while `δ³·n = 8·(m/(m-1))³ → 8`;
* the two bounds hold together only for `b ≲ 0.21`, `a ≲ 5.6`, a failure probability above `1`,
  which makes the union bound over the three events of Claim 8.5 vacuous.

At the constant used here (`a = 648`), `mainConstruct_a648_infeasible_at_worstCase` shows that the
`m = 1` case fails. -/

/-- **Step 1 of Theorem 3.1** (§8.3 of the paper: Lemma 8.11 with the `(1 - γ/3, γ/3)` oracle
weighting).

There is `c > 0` such that for all `n > 0`, `m ≥ 2`, `0 < δ < 1/2`, `0 < γ < 1/2` with
`n^{1/m} ≥ m^{cm}/(γδ)³` and `δ ≤ γ/c`, Circuit Value on circuits of size `n` has a PCP of
proximity with proximity parameter `δ`, some soundness error `s ∈ [0, 1)` and expected robustness
`(1 - γ/3)^2 * δ`, the quantity the paper obtains by combining Lemma 8.11's input-oracle and
proof-oracle robustness bounds with weights `1 - γ/3` and `γ/3`.

The two further conclusions (`0 < queryCount`, and every local accepting set is nonempty) are
the finite side conditions that the convention of `PCP.RobustLTC.distanceToCode` (the distance to
an empty code is `0`) imposes on the Lemma 2.11 transfer; for the construction see
`commonTwoIndex_mixedAcceptingCode_nonempty`.

The proof combines `exists_mainConstructExpectedRobust_of_sizeBound` with
`mainConstruct_sizeBound_of_hypothesis`, which turns `n^{1/m} ≥ m^{cm}/(γδ)³` into the numeric bound
`(γδ)³·n ≥ c`.  That step is where `2 ≤ m` is used, and it is the paper's own step (see the section
on `m ≥ 2` above).

*The verifier.*  `exists_uniformBundledPhysicalShort_weightedBinaryPCPPVerifierRep` produces a
single `PCPPVerifier (CircuitValueInput n) n proofLen 1 queryCount Rand (circuitValueLanguage n)
inputFarDelta (1 - rho)` with `RobustSoundness rho`, whose `proofLen`, `queryCount` and `Rand`
depend only on `n` (through `B = uniformRouteDimension n`, the route dimension to which every
circuit of size `n` is padded by `inputPaddedTranslatedCircuit_routeDimension_eq`).  After bundling
(Equation (5)) each test reads a constant fraction of the proof side of the local view, so no term
of `bundledPhysicalShortWeightedRobustThresholdValidRep` mentions `l`: the `Θ(1/lm)` loss of §8.2
does not occur.

*Two obstructions*, both proved in `PCP.BGHSV04.Bundle.PCPP.RepObstruction`:

1. **Weighting by repeat blocks forces `δ = O(γ²)`**
   (`bundledPhysicalShortWeightedRobustThresholdValidRep_forces_quadratic_delta`).  The verifier
   `exactWeightedQuery` gives every base query position both an `inputRepeat` block and a
   `proofRepeat` block, the block not matching the position's oracle consisting of unconstrained
   dummy reads.  With `A := inputRepeat/(inputRepeat + proofRepeat)` and
   `B := rep·K/(Aalg + |F| + rep·K)`, the constrained input mass is `A·B` of the local view and the
   constrained proof mass is `(1 - A)·(1 - B)`.  The input term forces `A, B ≥ (1-γ/3)²`, so every
   proof-side term is `O(γ²)`, while it must reach `(1 - γ/3)²·δ` with only `δ ≤ γ/c` available;
   `exists_admissible_parameters_beyond_repWeighting` gives, for every `c`, admissible `(γ, δ)`
   with `δ > γ²/25`.  The paper's Remark 7.3 weighting repeats only each oracle's own queries, so
   the two shares sum to `1`.  The verifier used here follows the paper: it has no repeat blocks
   and no dummies, `bundledPhysicalShort_baseOracleShares` computes the two shares as `rep·K/N` and
   `(Aalg + |F|)/N` with `N = Aalg + |F| + rep·K`, `exists_rep_baseShares` picks one `rep` with
   input share above `1 - γ/6` and proof share above `γ/12`, and
   `exists_rep_bundledPhysicalShortBaseRobustThreshold_ge_expectedRobustness` proves the resulting
   threshold `bundledPhysicalShortBaseRobustThreshold` is at least `(1 - γ/3)² · δ`.
2. **The case `m = 1` of the size hypothesis is incompatible with the sampling of Claim 8.5**, for
   every choice of its constants; see the section on `m ≥ 2` above and `PCP/BGHSV04/ERRATA.md` E24.
   At the deviation scale `a = 648` used here (`a/b = 54`),
   `mainConstruct_a648_infeasible_at_worstCase` shows that the witness family forces
   `δ³·n < 8.001`, far below the `a²b = 5038848` that `hparam` needs.  A trivial verifier does
   not help either: for an unsatisfiable circuit `IsFarFromLanguage` is vacuous, so any
   deterministic verifier reading only input positions has some `y` whose local view lies in the
   (necessarily nonempty) local accepting set, giving `localDistToAccept = 0`. -/
theorem exists_mainConstructExpectedRobust :
    ∃ c : ℕ, 0 < c ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 3 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen queryCount : ℕ) (Rand : Type) (_ : Fintype Rand) (_ : Nonempty Rand)
              (s : ℝ), 0 < queryCount ∧ 0 ≤ s ∧ s < 1 ∧
            ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1 queryCount Rand
                (circuitValueLanguage n) δ s,
              (∀ (x : CircuitValueInput n) (R : Rand), Set.Nonempty
                {w : Fin queryCount → Fin (2 ^ 1) | V.toQueryVerifier.acceptLocal x R w}) ∧
                V.RobustSoundness ((1 - γ / 3) ^ 2 * δ) := by
  obtain ⟨c, hc, hcons⟩ := exists_mainConstructExpectedRobust_of_sizeBound
  refine ⟨c, hc, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  exact hcons n hn δ γ hδ0 hδ1 hγ0 hγ1 hδγ
    (mainConstruct_sizeBound_of_hypothesis hn hm hγ0 hδ0 hsize)

/-! ### Step 2: Lemma 2.11, and the resulting Theorem 3.1 -/

/-- **Theorem 3.1 (Main Construct).**

There is `c > 0` such that for all `n > 0`, `m ≥ 2`, `0 < δ < 1/2`, `0 < γ < 1/2` with
`n^{1/m} ≥ m^{cm}/(γδ)³` and `δ ≤ γ/c`, Circuit Value on circuits of size `n` has a PCP of
proximity with proximity parameter `δ`, robust-soundness error `γ` and robustness `(1 - γ)·δ`.

It is assembled from the §8.3 expected-robustness statement `exists_mainConstructExpectedRobust` and
the finite Lemma 2.11 error reduction `goldreichPoweredWalkHitterRepeat_of_parameters`, as in the
paper's two-step derivation.  The Lemma 2.11 step is applied with output error `γ` and slackness
`γ * ρ / 3` for `ρ = (1 - γ/3)^2 * δ`, giving robustness
`ρ - γ * ρ / 3 = (1 - γ/3)^3 * δ ≥ (1 - γ) * δ`.

The paper's randomness and decision-complexity bounds are not expressed by the query-verifier
interface, so they are not part of this statement.

**On the hypothesis `2 ≤ m`.**  The paper writes the quantifier as `n, m ∈ ℤ⁺`, but its proof
derives Lemma 7.5 / Lemma 8.11's `n ≥ 8000·|F|^{m-1}/δ³` from `n^{1/m} ≥ m^{cm}/δ³` "for a suitably
large constant `c`", a step that is false at `m = 1` for every `c` because `1^{c} = 1`.  The
paper's only use of Theorem 3.1, in the proof of Theorem 3.3, takes `m = (log n)^{1/t} ≥ 2`.
Stating `2 ≤ m` here matches what the paper proves; see the section on `m ≥ 2` above and
`PCP/BGHSV04/ERRATA.md` E24, including why no choice of Claim 8.5's constants covers `m = 1` in
this construction. -/
theorem exists_mainConstruct :
    ∃ c : ℕ, 0 < c ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 3 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen queryCount : ℕ) (Rand : Type) (_ : Fintype Rand) (_ : Nonempty Rand),
            ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1 queryCount Rand
              (circuitValueLanguage n) δ γ,
              V.RobustSoundnessProb ((1 - γ) * δ) γ := by
  obtain ⟨c, hc, hstep1⟩ := exists_mainConstructExpectedRobust
  refine ⟨c, hc, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  obtain ⟨proofLen, queryCount, Rand, randFintype, randNonempty, s, hq, hs0, hs1, V,
    hlocal, hrobust⟩ := hstep1 n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  let _ : Fintype Rand := randFintype
  let _ : Nonempty Rand := randNonempty
  set ρ : ℝ := (1 - γ / 3) ^ 2 * δ with hρdef
  have hρpos : 0 < ρ := mainConstruct_expectedRobustness_pos hδ0 hγ1
  have hslack : 0 < γ * ρ / 3 := by positivity
  obtain ⟨t, Sample, sampleFintype, _ht, hcard, _hbits, H, hprob⟩ :=
    goldreichPoweredWalkHitterRepeat_of_parameters
      (ε := γ) (γ := γ * ρ / 3) hs0 hs1 hγ0 (by linarith) hslack hq V hlocal hrobust
  let _ : Fintype Sample := sampleFintype
  have hSampleNonempty : Nonempty Sample := Fintype.card_pos_iff.mp hcard
  refine ⟨proofLen, t * queryCount, Sample, sampleFintype, hSampleNonempty,
    PCPPVerifier.hitterRepeat V H, ?_⟩
  refine PCPPVerifier.robustSoundnessProb_mono _ hprob ?_
  exact mainConstruct_robustness_slack hδ0 hγ1

end

end
end PCP.BGHSV04
