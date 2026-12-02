import PCP.BGHSV04.MainConstruct.Fixed
import PCP.BGHSV04.Transform.WalkHitterCard

/-!
# Theorem 3.1 at general ambient dimension, with its proof length and randomness

`exists_generalMainConstructFixed` bounds the query count of the Main Construct verifier and
nothing else: its proof length `proofLen` appears only as a type index and its random-string type
`Rand` only as an existential witness.  The randomness accounting in Theorem 2.6 of Ben-Sasson,
Goldreich, Harsha, Sudan and Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*
(`PCP.BGHSV05`), needs bounds on both, because each level of its composition adds
`rIn = max (padRandExponent |Rand| η) ⌈log₂(bound + proofLen)⌉` random bits.

This file proves the strengthening `exists_generalMainConstructFixedSized` that bounds them.  Both
bounds are powers of the quantity that already bounds the query count,

`mainConstructFixedSizeBound c m n γ δ = (m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2)^{c·m} · 2^m · 5(3n+19)`,

and the randomness bound has in addition the walk factor `(B₀^{k(s)})^{t}` of Lemma 2.11 (the
expander-walk hitter used to amplify robust soundness).  The walk length `t` is bounded by
`goldreichWalkLengthBound`, and `B₀` is the constant of `exists_uniformWalkHitterBranching`.  It is
quantified once, before all other parameters: it is a fixed power of the degree of the
Reingold–Vadhan–Wigderson zig-zag expander, and it does not depend on `m`, `n`, `γ`, `δ` or `t`.

## Main definitions

* `mainConstructFixedSizeBound`: the common bound on the proof length and the query count.
* `mainConstructFixedRandBoundOf`, `mainConstructFixedRandBound`: the bound on the size of the
  random-string type, at a given walk length and at the walk length `goldreichWalkLengthBound`.

## Main results

* `clog_mainConstructFixedSizeBound_le`, `clog_mainConstructFixedRandBoundOf_le`: the two bounds
  in bits.
* `exists_generalMainConstructFixedSized`: Theorem 3.1 with the proof-length and randomness
  bounds.

## Relation to `PCP.BGHSV05`

Theorem 2.6 of the polylogarithmic-time paper uses
`PCP.BGHSV05.exists_generalMainConstructFixedPresented`, built from
`exists_generalBaseTiledMainConstructExpectedRobust_structuredPresented_selection`.  Its witnesses
are the same as here: the same proof length
`binaryProofLength (blockExpBundleBits …) (bundledProofLength (blockExpField …) (d+1))`, the same
random-string type `GeneralTestRandom (blockExpField …) Y (5·blockedRouteDimension (d+1) n) d |H|
pivot`, the same `soundness = 1 - (1 - γ/3)²·δ`, and the same constant
`baseTiledMainConstructConstant (bsvwEpsilon α) α c₀`.  So the clauses

```
soundness = 1 - (1 - gamma / 3) ^ 2 * delta ∧
proofLen ≤ mainConstructFixedSizeBound c m n gamma delta ∧
@Fintype.card Rand randFintype ≤
  10 * m * blockedRouteDimension m n * mainConstructFixedSizeBound c m n gamma delta ^ 6 ∧
```

hold there by the same lemmas `baseTiled_proofLen_le` and `baseTiled_randCard_le` as in
`exists_generalBaseTiledMainConstructExpectedRobust_selection`.  Applying
`exists_uniformWalkHitterRepeat_card` in place of
`goldreichPoweredWalkHitterRepeat_of_parameters_le` inside
`exists_generalMainConstructFixedCarrierPresented` gives
`PCP.BGHSV05.exists_generalMainConstructFixedPresentedSized_pos`.  That construction applies Lemma
2.11 with deviation parameter `κ·γρ/3` (from Spielman's code), so its randomness bound is
`mainConstructFixedRandBoundOf B₀ c m n γ δ t` at its own `t`;
`mainConstructFixedRandBoundOf_mono` together with `goldreichWalkLengthBound_spielman_le` bounds
this by the value at `t = spielmanWalkScale * goldreichWalkLengthBound s γ (γρ/3)`.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- The common size bound `(base^c)^m · 2^m · 5(3n+19)`, where `base` is
`generalMainConstructQueryBase m n γ δ`.  It is the right-hand side of the query clause of
`exists_generalMainConstructFixed`, and bounds the proof length and (to the sixth power) the random
tape. -/
def mainConstructFixedSizeBound (c m n : ℕ) (γ δ : ℝ) : ℕ :=
  generalMainConstructFixedQueryConstant c m n γ δ ^ m * (2 ^ m * (5 * (3 * n + 19)))

theorem mainConstructFixedSizeBound_pos {c m n : ℕ} (hm : 2 ≤ m) (γ δ : ℝ) :
    0 < mainConstructFixedSizeBound c m n γ δ := by
  have hbase : 0 < generalMainConstructQueryBase m n γ δ := by
    unfold generalMainConstructQueryBase; omega
  unfold mainConstructFixedSizeBound generalMainConstructFixedQueryConstant
  have h1 : 0 < generalMainConstructQueryBase m n γ δ ^ c := Nat.pow_pos hbase
  have h2 : 0 < (generalMainConstructQueryBase m n γ δ ^ c) ^ m := Nat.pow_pos h1
  have h3 : 0 < (2 : ℕ) ^ m := Nat.two_pow_pos m
  exact Nat.mul_pos h2 (Nat.mul_pos h3 (by omega))

/-- The randomness bound at walk length `t`: the base tape's
`10·m·blockedRouteDimension m n·(mainConstructFixedSizeBound)^6`, times the walk factor
`(B₀^{k(s)})^t` of Lemma 2.11 at the base soundness `s = 1 - (1 - γ/3)²·δ`.

The walk length is a parameter because
`PCP.BGHSV05.exists_generalMainConstructFixedCarrierPresented` applies Lemma 2.11 with deviation
parameter `κ·γρ/3` rather than `γρ/3`, hence at a different walk length. -/
def mainConstructFixedRandBoundOf (B₀ c m n : ℕ) (γ δ : ℝ) (t : ℕ) : ℕ :=
  10 * m * blockedRouteDimension m n * mainConstructFixedSizeBound c m n γ δ ^ 6 *
    (B₀ ^ walkPowerMultiplier (1 - (1 - γ / 3) ^ 2 * δ)) ^ t

/-- The randomness bound is monotone in the walk length. -/
theorem mainConstructFixedRandBoundOf_mono {B₀ c m n : ℕ} (hB : 0 < B₀) {γ δ : ℝ} {t t' : ℕ}
    (h : t ≤ t') :
    mainConstructFixedRandBoundOf B₀ c m n γ δ t ≤ mainConstructFixedRandBoundOf B₀ c m n γ δ t' :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pow_pos hB) h)

/-- The randomness bound: `mainConstructFixedRandBoundOf` at the walk length
`goldreichWalkLengthBound s γ (γ·ρ/3)`, with `s = 1 - (1 - γ/3)²·δ` and `ρ = (1 - γ/3)²·δ`. -/
def mainConstructFixedRandBound (B₀ c m n : ℕ) (γ δ : ℝ) : ℕ :=
  mainConstructFixedRandBoundOf B₀ c m n γ δ
    (goldreichWalkLengthBound (1 - (1 - γ / 3) ^ 2 * δ) γ (γ * ((1 - γ / 3) ^ 2 * δ) / 3))

/-! ### The bounds in bits

Each level of the composition in Theorem 2.6 of `PCP.BGHSV05` adds
`rIn = max (padRandExponent |Rand| η) ⌈log₂(bound + proofLen)⌉` random bits, and
`padRandExponent N η = ⌈log₂ N⌉ + ⌈log₂⌈1/η⌉⌉`, so that theorem needs `Nat.clog 2` of the two
bounds, split into a sum of terms. -/

/-- `⌈log₂(a·b)⌉ ≤ ⌈log₂ a⌉ + ⌈log₂ b⌉`. -/
theorem clog_mul_le_add (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  refine Nat.clog_le_of_le_pow ?_
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) a) (Nat.le_pow_clog (by norm_num) b)

/-- `⌈log₂(a^k)⌉ ≤ k·⌈log₂ a⌉`. -/
theorem clog_pow_le_mul (a k : ℕ) : Nat.clog 2 (a ^ k) ≤ k * Nat.clog 2 a := by
  refine Nat.clog_le_of_le_pow ?_
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) a) k

/-- The size bound in bits: at most `c·m·⌈log₂(base)⌉ + m + ⌈log₂ 5(3n+19)⌉`. -/
theorem clog_mainConstructFixedSizeBound_le (c m n : ℕ) (γ δ : ℝ) :
    Nat.clog 2 (mainConstructFixedSizeBound c m n γ δ) ≤
      c * m * Nat.clog 2 (generalMainConstructQueryBase m n γ δ) + m +
        Nat.clog 2 (5 * (3 * n + 19)) := by
  have h1 : Nat.clog 2 (generalMainConstructFixedQueryConstant c m n γ δ ^ m) ≤
      c * m * Nat.clog 2 (generalMainConstructQueryBase m n γ δ) := by
    rw [generalMainConstructFixedQueryConstant, ← pow_mul]
    have := clog_pow_le_mul (generalMainConstructQueryBase m n γ δ) (c * m)
    simpa [Nat.mul_comm] using this
  have h2 : Nat.clog 2 ((2 : ℕ) ^ m * (5 * (3 * n + 19))) ≤ m + Nat.clog 2 (5 * (3 * n + 19)) := by
    refine le_trans (clog_mul_le_add _ _) ?_
    rw [Nat.clog_pow 2 m (by norm_num)]
  refine le_trans (clog_mul_le_add _ _) ?_
  omega

/-- The randomness bound in bits: at most the bits of the base tape, six times the bits of the size
bound, and the walk cost `t·k(s)·⌈log₂ B₀⌉` of Lemma 2.11. -/
theorem clog_mainConstructFixedRandBoundOf_le (B₀ c m n t : ℕ) (γ δ : ℝ) :
    Nat.clog 2 (mainConstructFixedRandBoundOf B₀ c m n γ δ t) ≤
      Nat.clog 2 (10 * m * blockedRouteDimension m n) +
        6 * Nat.clog 2 (mainConstructFixedSizeBound c m n γ δ) +
        t * (walkPowerMultiplier (1 - (1 - γ / 3) ^ 2 * δ) * Nat.clog 2 B₀) := by
  have hz : Nat.clog 2
      ((B₀ ^ walkPowerMultiplier (1 - (1 - γ / 3) ^ 2 * δ)) ^ t) ≤
      t * (walkPowerMultiplier (1 - (1 - γ / 3) ^ 2 * δ) * Nat.clog 2 B₀) := by
    refine le_trans (clog_pow_le_mul _ t) ?_
    exact Nat.mul_le_mul_left _ (clog_pow_le_mul B₀ _)
  have hy : Nat.clog 2 (mainConstructFixedSizeBound c m n γ δ ^ 6) ≤
      6 * Nat.clog 2 (mainConstructFixedSizeBound c m n γ δ) := clog_pow_le_mul _ 6
  have hxy : Nat.clog 2
      (10 * m * blockedRouteDimension m n * mainConstructFixedSizeBound c m n γ δ ^ 6) ≤
      Nat.clog 2 (10 * m * blockedRouteDimension m n) +
        6 * Nat.clog 2 (mainConstructFixedSizeBound c m n γ δ) :=
    le_trans (clog_mul_le_add _ _) (Nat.add_le_add_left hy _)
  unfold mainConstructFixedRandBoundOf
  refine le_trans (clog_mul_le_add _ _) ?_
  omega

set_option maxHeartbeats 1000000 in
/-- Theorem 3.1 at general ambient dimension, for the verifier obtained by applying Lemma 2.11 to
the verifier of `exists_generalBaseTiledMainConstructExpectedRobust_selection`.  There are
`c, B₀ > 0` such that for `n > 0`, `m ≥ 2`, `0 < δ, γ < 1/2`, `n^{1/m} ≥ m^{cm}/(γδ)⁴` and
`δ ≤ γ/c`, there is a robust PCPP verifier for Circuit Value with robust soundness error
`γ` at robustness `(1-γ)δ`, proof length at most `mainConstructFixedSizeBound`, random-string type
of size at most `mainConstructFixedRandBound B₀`, and query count at most
`generalMainConstructFixedQueryConstant · 2^{blockHeight m n}`.

Lemma 2.11 is applied through `exists_uniformWalkHitterRepeat_card`, whose constant `B₀` is chosen
before the verifier; this is what makes the size of the random-string type bounded. -/
theorem exists_generalMainConstructFixedCarrierSized :
    ∃ c B₀ : ℕ, 0 < c ∧ 0 < B₀ ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen fieldExp w width : ℕ) (Rand : Type) (randFintype : Fintype Rand)
              (_ : Nonempty Rand),
            0 < width ∧
            proofLen ≤ mainConstructFixedSizeBound c m n γ δ ∧
            @Fintype.card Rand randFintype ≤ mainConstructFixedRandBound B₀ c m n γ δ ∧
            generalBaseTiledPackagedQueryCount m n fieldExp w width ≤
              generalMainConstructFixedQueryConstant c m n γ δ * 2 ^ blockHeight m n ∧
            ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1
                (generalBaseTiledPackagedQueryCount m n fieldExp w width) Rand
                (circuitValueLanguage n) δ γ,
              V.RobustSoundnessProb ((1 - γ) * δ) γ := by
  obtain ⟨c, hc, hchain⟩ := exists_generalBaseTiledMainConstructExpectedRobust_selection
  obtain ⟨B₀, hB₀, hhit⟩ := exists_uniformWalkHitterRepeat_card
  refine ⟨c, B₀, hc, hB₀, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  obtain ⟨proofLen, fieldExp, w, width, Rand, randFintype, randNonempty, s, hw, hs0, hs1,
    hseq, hproofLen, hrandcard, hC, V, hlocal, hrobust⟩ :=
    hchain n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  let _ : Fintype Rand := randFintype
  let _ : Nonempty Rand := randNonempty
  have hρpos : 0 < (1 - γ / 3) ^ 2 * δ := mainConstruct_expectedRobustness_pos hδ0 hγ1
  have hslack : 0 < γ * ((1 - γ / 3) ^ 2 * δ) / 3 := by positivity
  obtain ⟨t, Sample, sampleFintype, ht, htle, hcardpos, hcardle, H, hprob⟩ :=
    hhit Rand hs0 hs1 hγ0 hslack (generalBaseTiledPackagedQueryCount_pos hw) V hlocal hrobust
  let _ : Fintype Sample := sampleFintype
  have hSampleNonempty : Nonempty Sample := Fintype.card_pos_iff.mp hcardpos
  refine ⟨proofLen, fieldExp, w, width * t, Sample, sampleFintype, hSampleNonempty,
    Nat.mul_pos hw ht, hproofLen, ?_, ?_, ?_⟩
  · -- the randomness clause: the base tape times Lemma 2.11's walk factor
    have hbpos : 0 < B₀ ^ walkPowerMultiplier s := Nat.pow_pos hB₀
    have hwalk : (B₀ ^ walkPowerMultiplier s) ^ t ≤
        (B₀ ^ walkPowerMultiplier s) ^
          goldreichWalkLengthBound s γ (γ * ((1 - γ / 3) ^ 2 * δ) / 3) :=
      Nat.pow_le_pow_right hbpos htle
    rw [mainConstructFixedRandBound, mainConstructFixedRandBoundOf,
      mainConstructFixedSizeBound, ← hseq]
    exact le_trans hcardle (Nat.mul_le_mul hrandcard hwalk)
  · rw [generalBaseTiledPackagedQueryCount_mul]
    refine le_trans (Nat.mul_le_mul_right _ htle) ?_
    rw [← generalBaseTiledPackagedQueryCount_mul]
    exact hC
  · rw [generalBaseTiledPackagedQueryCount_mul]
    exact ⟨PCPPVerifier.hitterRepeat V H,
      PCPPVerifier.robustSoundnessProb_mono _ hprob (mainConstruct_robustness_slack hδ0 hγ1)⟩

/-- **Theorem 3.1 at general ambient dimension `m ≥ 2`, at the fixed query exponent, with its proof
length and randomness complexity.**

The statement of `exists_generalMainConstructFixed` with two extra clauses: the proof length is at
most `mainConstructFixedSizeBound c m n γ δ` and the random-string type has at most
`mainConstructFixedRandBound B₀ c m n γ δ` elements, for a constant `B₀ > 0` chosen together with
`c`.  The query count satisfies `queryCount ^ m < mainConstructFixedSizeBound c m n γ δ`. -/
theorem exists_generalMainConstructFixedSized :
    ∃ c B₀ : ℕ, 0 < c ∧ 0 < B₀ ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen queryCount : ℕ) (Rand : Type) (randFintype : Fintype Rand)
              (_ : Nonempty Rand),
            proofLen ≤ mainConstructFixedSizeBound c m n γ δ ∧
            @Fintype.card Rand randFintype ≤ mainConstructFixedRandBound B₀ c m n γ δ ∧
            queryCount ^ m < mainConstructFixedSizeBound c m n γ δ ∧
              ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1 queryCount Rand
                  (circuitValueLanguage n) δ γ,
                V.RobustSoundnessProb ((1 - γ) * δ) γ := by
  obtain ⟨c, B₀, hc, hB₀, hchain⟩ := exists_generalMainConstructFixedCarrierSized
  refine ⟨c, B₀, hc, hB₀, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  obtain ⟨proofLen, fieldExp, w, width, Rand, randFintype, randNonempty, hw, hproofLen,
    hrandcard, hC, V, hrobust⟩ := hchain n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  have hCst : 0 < generalMainConstructFixedQueryConstant c m n γ δ :=
    Nat.pow_pos (lt_of_lt_of_le (by norm_num) (four_le_generalMainConstructQueryBase hm n γ δ))
  exact ⟨proofLen, _, Rand, randFintype, randNonempty, hproofLen, hrandcard,
    generalBaseTiledPackagedQueryCount_pow_lt_of_le (by omega) hCst hC, V, hrobust⟩

end

end
end PCP.BGHSV04
