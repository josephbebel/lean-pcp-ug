import PCP.BGHSV04.General.TiledDummyFree.Selection

/-!
# Theorem 3.1 in general ambient dimension, with a query bound of fixed exponent

In the formalization of the Main Construct (Theorem 3.1) of Ben-Sasson, Goldreich, Harsha, Sudan
and Vadhan, *Robust PCPs of Proximity*, `PCP.BGHSV04.exists_generalMainConstruct` states the
general-`m` Main Construct with the query bound
`generalMainConstructQueryConstant c m n γ δ = base ^ (c·m)`.  The factor `m` in that exponent
comes only from the query count: the repeated input queries are counted as `rep·|F|` positions with
`rep = Θ(2^{fieldExp·m}/γ)`, so the constant is `m^{Θ(m)}`.

This file proves the same theorem with Theorem 3.1's displayed exponent,

`generalMainConstructFixedQueryConstant c m n γ δ = (m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2) ^ c`,

by running the parameter selection on the verifier
`exists_uniformBlockPaddedGeneralBaseTiledBalancedVerifierAlphaUniformL`, whose query set
`(7|F| + |H|) + w` does not depend on the line and has no repetition count `rep`.  The size
hypothesis is `n^{1/m} ≥ m^{cm}/(γδ)⁴`, as in `exists_generalMainConstruct`.

## What this verifier needs

Two things, both in the proof rather than in the statement:

* the field exponent must be larger by `⌈baseTiledDensityExponent ε γ / m⌉`, because the density
  condition of this verifier's threshold asks `Cr/slotUpper = Ω(1/(γ·ε·factor))` while
  `Cr/slotUpper` is `Θ(2^{fieldExp·m})`.  `baseTiledDensity_forces_fieldExp` shows that at a field
  exponent independent of `γ` the condition fails for every small enough `γ`, so the field
  `blockWindowMainConstructField m n ε` of the repeated verifier cannot be used.
* the two size conditions that use the size hypothesis (the bound `blockExpSizeConstant` of
  Claim 8.5 and the size of the small-bias index set) have to be proved again at the larger
  exponent.  Both are proved in `PCP.BGHSV04.General.TiledDummyFree.SizeLeaves`, and neither needs
  a fifth power of `1/(γδ)`: the surplus of the fourth power pays for the first, and splitting the
  self-referential `⌈log₂ N⌉` at `1/32` rather than `1/8` pays for the second.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- **Expected robustness at Theorem 3.1's parameters, with the fixed-exponent query bound.**

The analogue of `exists_generalMainConstructExpectedRobust` for the tiled verifier: there is `c > 0`
such that, under the hypotheses of Theorem 3.1 (with size hypothesis `n^{1/m} ≥ m^{cm}/(γδ)⁴`),
there is a PCPP verifier with expected robustness `(1 - γ/3)²·δ` and soundness error `s < 1` whose
query count times the Lemma 2.11 walk length is at most
`generalMainConstructFixedQueryConstant c m n γ δ * 2 ^ blockHeight m n`. -/
theorem exists_generalMainConstructFixedExpectedRobust :
    ∃ c : ℕ, 0 < c ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen fieldExp w width : ℕ) (Rand : Type) (_ : Fintype Rand)
              (_ : Nonempty Rand) (s : ℝ),
            0 < width ∧ 0 ≤ s ∧ s < 1 ∧
            generalBaseTiledPackagedQueryCount m n fieldExp w
                (width * goldreichWalkLengthBound s γ (γ * ((1 - γ / 3) ^ 2 * δ) / 3)) ≤
              generalMainConstructFixedQueryConstant c m n γ δ * 2 ^ blockHeight m n ∧
            ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1
                (generalBaseTiledPackagedQueryCount m n fieldExp w width) Rand
                (circuitValueLanguage n) δ s,
              (∀ (x : CircuitValueInput n) (R : Rand), Set.Nonempty
                {q : Fin (generalBaseTiledPackagedQueryCount m n fieldExp w width) →
                    Fin (2 ^ 1) | V.toQueryVerifier.acceptLocal x R q}) ∧
                V.RobustSoundness ((1 - γ / 3) ^ 2 * δ) := by
  obtain ⟨c, hc, hchain⟩ := exists_generalBaseTiledMainConstructExpectedRobust_selection
  refine ⟨c, hc, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  obtain ⟨proofLen, fieldExp, w, width, Rand, randFintype, randNonempty, s, hw, hs0, hs1,
    -, -, -, hC, hV⟩ := hchain n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  exact ⟨proofLen, fieldExp, w, width, Rand, randFintype, randNonempty, s, hw, hs0, hs1, hC, hV⟩

set_option maxHeartbeats 1000000 in
/-- **The fixed-exponent Main Construct, before the final query-count bound.**

The analogue of `exists_generalMainConstructCarrier` for the tiled verifier: a PCPP verifier with
robust-soundness error `γ` and robustness `(1 - γ)·δ` whose query count is at most
`generalMainConstructFixedQueryConstant c m n γ δ * 2 ^ blockHeight m n`.  Lemma 2.11's repetition
factor `t` is absorbed into `width`, so the fixed-exponent query bound survives the error
reduction. -/
theorem exists_generalMainConstructFixedCarrier :
    ∃ c : ℕ, 0 < c ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen fieldExp w width : ℕ) (Rand : Type) (_ : Fintype Rand)
              (_ : Nonempty Rand),
            0 < width ∧
            generalBaseTiledPackagedQueryCount m n fieldExp w width ≤
              generalMainConstructFixedQueryConstant c m n γ δ * 2 ^ blockHeight m n ∧
            ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1
                (generalBaseTiledPackagedQueryCount m n fieldExp w width) Rand
                (circuitValueLanguage n) δ γ,
              V.RobustSoundnessProb ((1 - γ) * δ) γ := by
  obtain ⟨c, hc, hchain⟩ := exists_generalMainConstructFixedExpectedRobust
  refine ⟨c, hc, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  obtain ⟨proofLen, fieldExp, w, width, Rand, randFintype, randNonempty, s, hw, hs0, hs1,
    hC, V, hlocal, hrobust⟩ := hchain n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  let _ : Fintype Rand := randFintype
  let _ : Nonempty Rand := randNonempty
  have hρpos : 0 < (1 - γ / 3) ^ 2 * δ := mainConstruct_expectedRobustness_pos hδ0 hγ1
  have hslack : 0 < γ * ((1 - γ / 3) ^ 2 * δ) / 3 := by positivity
  obtain ⟨t, Sample, sampleFintype, ht, htle, hcard, _hbits, H, hprob⟩ :=
    goldreichPoweredWalkHitterRepeat_of_parameters_le hs0 hs1 hγ0 hslack
      (generalBaseTiledPackagedQueryCount_pos hw) V hlocal hrobust
  let _ : Fintype Sample := sampleFintype
  have hSampleNonempty : Nonempty Sample := Fintype.card_pos_iff.mp hcard
  refine ⟨proofLen, fieldExp, w, width * t, Sample, sampleFintype, hSampleNonempty,
    Nat.mul_pos hw ht, ?_, ?_⟩
  · rw [generalBaseTiledPackagedQueryCount_mul]
    refine le_trans (Nat.mul_le_mul_right _ htle) ?_
    rw [← generalBaseTiledPackagedQueryCount_mul]
    exact hC
  · rw [generalBaseTiledPackagedQueryCount_mul]
    exact ⟨PCPPVerifier.hitterRepeat V H,
      PCPPVerifier.robustSoundnessProb_mono _ hprob (mainConstruct_robustness_slack hδ0 hγ1)⟩

/-- **Theorem 3.1 (Main Construct) in general ambient dimension `m ≥ 2`, with a query bound of
fixed exponent.**

The same as `exists_generalMainConstruct` except that the query constant is
`(m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2) ^ c` rather than `… ^ (c·m)`: the query count `q` satisfies
`q^m < const^m · 2^m · 5(3n + 19)`, i.e. `q = O(n^{1/m}·poly(m, log n, 1/γ, 1/δ))` with a fixed
power, as displayed in Theorem 3.1.  Both use the size hypothesis `n^{1/m} ≥ m^{cm}/(γδ)⁴`.

The exponent `m` disappears because the query set `(7|F| + |H|) + w` of the tiled verifier does not
depend on the line: there is no repetition count `rep = Θ(2^{fieldExp·m}/γ)` to charge against
`|F|`, which is the source of the `m` in the exponent of `exists_generalMainConstruct`. -/
theorem exists_generalMainConstructFixed :
    ∃ c : ℕ, 0 < c ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen queryCount : ℕ) (Rand : Type) (_ : Fintype Rand) (_ : Nonempty Rand),
            queryCount ^ m <
                generalMainConstructFixedQueryConstant c m n γ δ ^ m *
                  (2 ^ m * (5 * (3 * n + 19))) ∧
              ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1 queryCount Rand
                  (circuitValueLanguage n) δ γ,
                V.RobustSoundnessProb ((1 - γ) * δ) γ := by
  obtain ⟨c, hc, hchain⟩ := exists_generalMainConstructFixedCarrier
  refine ⟨c, hc, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  obtain ⟨proofLen, fieldExp, w, width, Rand, randFintype, randNonempty, hw, hC, V, hrobust⟩ :=
    hchain n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  have hCst : 0 < generalMainConstructFixedQueryConstant c m n γ δ :=
    Nat.pow_pos (lt_of_lt_of_le (by norm_num) (four_le_generalMainConstructQueryBase hm n γ δ))
  exact ⟨proofLen, _, Rand, randFintype, randNonempty,
    generalBaseTiledPackagedQueryCount_pow_lt_of_le (by omega) hCst hC, V, hrobust⟩

end

end
end PCP.BGHSV04
