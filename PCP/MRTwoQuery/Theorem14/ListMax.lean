import PCP.MRTwoQuery.Statements.BalancedProducer

/-!
# Theorem 14: uniform list-max constants and logarithmic budget bounds

This module computes the list-max polynomial constant and exponent of the composed §9.5 output
in the proof of Theorem 14 of Moshkovitz–Raz (MR), *Two Query PCP with Sub-Constant Error*,
and proves the accompanying field-size and scaled-error bounds on the parameter budgets. The
constant and exponent are fixed numerals, independent of the family, the input and the tuple,
which is the uniformity required by `Theorem14BipartiteLDRCConstruction.listMax_bound`.

"MR21" in names refers to the low-degree test of Moshkovitz–Raz (their Theorem 21, used through
Theorem 18) and its regime conditions.
-/

namespace PCP.MRTwoQuery
section

noncomputable section
/-! ### The uniform list-max polynomial constant and exponent for Theorem 14

`Theorem14BipartiteLDRCConstruction.listMax_bound` needs a single pair `(C, p)` bounding the
list-max curve of every tuple, as `theorem14SoundnessConstant` does for soundness. The
per-instance witness `out95.listMax_polynomial` is
`section18ComposedListMaxWithTargetsExp_polynomialWitness pd.composition`, whose `constant` and
`exponent` fields are fixed numerals independent of `family`, `input` and `tuple`
(`pd_composition_inner_list_constant_eq`/`_exponent_eq`,
`pd_composition_outer_list_constant_eq`/`_exponent_eq`, `pd_composition_outer_depth_eq`). These
numerals are the uniform `(listMax_C, listMax_p)`. -/

/-- The composed Theorem 14 list-max exponent: with inner `(c_in, e_in) = (2, 7)`, outer
`(c_out, e_out) = (4·8^15, 510)`, outer depth `2`,
`A := (2·e_in+2)·e_in = 112`, `B := 1+2·e_in+(2·e_in+2)·2^depth = 79`,
`exponent = A + (A+B+1)·e_out = 112 + 192·510 = 98032`. -/
def theorem14ListMaxExponent : ℝ := 98032

/-- The composed Theorem 14 list-max constant:
`(c_in·(c_in+2)^{e_in} + 1)·c_out = (2·4^7+1)·(4·8^15)`. -/
def theorem14ListMaxConstant : ℝ :=
  (2 * Real.rpow (2 + 2 : ℝ) (7 : ℝ) + 1) * (4 * 8 ^ (15 : ℕ))

theorem theorem14ListMaxExponent_nonneg : 0 ≤ theorem14ListMaxExponent := by
  norm_num [theorem14ListMaxExponent]

theorem theorem14ListMaxConstant_ge_one : 1 ≤ theorem14ListMaxConstant := by
  have hrpow : (0 : ℝ) ≤ Real.rpow (2 + 2 : ℝ) (7 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have h1 : (1 : ℝ) ≤ 2 * Real.rpow (2 + 2 : ℝ) (7 : ℝ) + 1 := by linarith
  have h2 : (1 : ℝ) ≤ (4 * 8 ^ (15 : ℕ) : ℝ) := by norm_num
  calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
    _ ≤ (2 * Real.rpow (2 + 2 : ℝ) (7 : ℝ) + 1) * (4 * 8 ^ (15 : ℕ)) :=
        mul_le_mul h1 h2 (by norm_num) (by linarith)

theorem theorem14ListMaxConstant_pos : 0 < theorem14ListMaxConstant :=
  lt_of_lt_of_le one_pos theorem14ListMaxConstant_ge_one

set_option maxHeartbeats 4000000 in
/-- The list-max polynomial of the final composed §9.5 output is the §18 composed witness
`section18ComposedListMaxWithTargetsExp_polynomialWitness` on `pd.composition`. This holds by
`rfl`: `lemma95_output_of_producerData`, `lemma95_of_bridge`,
`lemma95_compositionBridge_concrete`, `lemma95_compositionBridge_of_data`,
`lemma95Realization_concrete` and `section18CompositionOutputOfSection9` are plain definitions
or structure literals. -/
theorem pd_listMax_polynomial_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_output_of_producerData family input
        (lemma95_r2ProducerData_balanced_def family input externals)).listMax_polynomial
      = section18ComposedListMaxWithTargetsExp_polynomialWitness
          (lemma95_r2ProducerData_balanced_def family input externals).composition :=
  rfl

/-- The final composed list-max constant of the balanced Theorem 14 construction is
`theorem14ListMaxConstant`. The proof uses the field accessor
`section18ComposedListMaxWithTargetsExp_polynomialWitness_constant_eq` and the numeral values of
the inner and outer list constants of `.toLemma181Input`. -/
theorem pd_listMax_constant_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_output_of_producerData family input
        (lemma95_r2ProducerData_balanced_def family input externals)).listMax_polynomial.constant
      = theorem14ListMaxConstant := by
  set pd := lemma95_r2ProducerData_balanced_def family input externals with hpd
  rw [pd_listMax_polynomial_eq family input externals,
    section18ComposedListMaxWithTargetsExp_polynomialWitness_constant_eq]
  have hcin : pd.composition.inner_list_polynomial.constant = 2 := by
    rw [show pd.composition.inner_list_polynomial.constant
        = pd.composition.toLemma181Input.inner_list_polynomial.constant from rfl]
    exact pd_composition_inner_list_constant_eq family input externals
  have hein : pd.composition.inner_list_polynomial.exponent = 7 := by
    rw [show pd.composition.inner_list_polynomial.exponent
        = pd.composition.toLemma181Input.inner_list_polynomial.exponent from rfl]
    exact pd_composition_inner_list_exponent_eq family input externals
  have hcout : pd.composition.outer_list_polynomial.constant = 4 * 8 ^ (15 : ℕ) := by
    rw [show pd.composition.outer_list_polynomial.constant
        = pd.composition.toLemma181Input.outer_list_polynomial.constant from rfl]
    exact pd_composition_outer_list_constant_eq family input externals
  rw [hcin, hein, hcout]
  unfold theorem14ListMaxConstant
  norm_num

/-- The final composed list-max exponent of the balanced Theorem 14 construction is
`theorem14ListMaxExponent`, by the field accessor
`section18ComposedListMaxWithTargetsExp_polynomialWitness_exponent_eq`. -/
theorem pd_listMax_exponent_eq
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma95R2Externals_balanced family input) :
    (lemma95_output_of_producerData family input
        (lemma95_r2ProducerData_balanced_def family input externals)).listMax_polynomial.exponent
      = theorem14ListMaxExponent := by
  set pd := lemma95_r2ProducerData_balanced_def family input externals with hpd
  rw [pd_listMax_polynomial_eq family input externals,
    section18ComposedListMaxWithTargetsExp_polynomialWitness_exponent_eq]
  have hein : pd.composition.inner_list_polynomial.exponent = 7 := by
    rw [show pd.composition.inner_list_polynomial.exponent
        = pd.composition.toLemma181Input.inner_list_polynomial.exponent from rfl]
    exact pd_composition_inner_list_exponent_eq family input externals
  have heout : pd.composition.outer_list_polynomial.exponent = 510 := by
    rw [show pd.composition.outer_list_polynomial.exponent
        = pd.composition.toLemma181Input.outer_list_polynomial.exponent from rfl]
    exact pd_composition_outer_list_exponent_eq family input externals
  have hdepth : pd.composition.outer.params.depth = 2 := by
    rw [show pd.composition.outer.params.depth
        = pd.composition.toLemma181Input.outer.params.depth from rfl]
    exact pd_composition_outer_depth_eq family input externals
  rw [hein, heout, hdepth]
  unfold theorem14ListMaxExponent
  norm_num

/-- The ceiling-division curve multiplicity `C = (a + N - 1)/N` (with `N > 0`) satisfies the
two Lemma 10.1 curve-count bounds: `a ≤ N·C` and `N·C ≤ N + a`. -/
theorem curveMultiplicity_ceilDiv_bounds (a N : ℕ) (hN : 0 < N) (ha : 0 < a) :
    0 < (a + N - 1) / N ∧
      a ≤ N * ((a + N - 1) / N) ∧ N * ((a + N - 1) / N) ≤ N + a := by
  have hdm : N * ((a + N - 1) / N) + (a + N - 1) % N = a + N - 1 :=
    Nat.div_add_mod (a + N - 1) N
  have hrlt : (a + N - 1) % N < N := Nat.mod_lt _ hN
  refine ⟨?_, ?_, ?_⟩
  · -- `0 < q`: since `a + N - 1 ≥ N` (as `a ≥ 1`), `q ≥ 1`.
    exact Nat.div_pos (by omega) hN
  · omega
  · omega

/-- The second argument of `rmLeftReaderDeltaMin` dominates the eighth-root term `(1/S)^{1/8}`
(for `m = source.dimension ≥ 1`): `(1/S)^{1/8} ≤ m·((1/S)^{1/8} + (m d'/|F|)^{1/4}) ≤ deltaMin`. -/
theorem oneDivSubfield_rpow_eighth_le_rmLeftReaderDeltaMin
    (source : ReedMullerDomainProfile) (S k : ℕ) (hm : 1 ≤ source.dimension) :
    Real.rpow ((1 : ℝ) / (S : ℝ)) (1 / 8) ≤
      rmLeftReaderDeltaMin source S k := by
  unfold rmLeftReaderDeltaMin
  refine le_trans ?_ (le_max_right _ _)
  have he : (0 : ℝ) ≤ Real.rpow ((1 : ℝ) / (S : ℝ)) (1 / 8) := by
    apply Real.rpow_nonneg; positivity
  have hf : (0 : ℝ) ≤ Real.rpow
      (((source.dimension * source.decodingDegree : ℕ) : ℝ) / (source.fieldCard : ℝ)) (1 / 4) := by
    apply Real.rpow_nonneg; positivity
  have hmR : (1 : ℝ) ≤ (source.dimension : ℝ) := by exact_mod_cast hm
  calc
    Real.rpow ((1 : ℝ) / (S : ℝ)) (1 / 8)
        ≤ 8 * Real.rpow ((1 : ℝ) / (S : ℝ)) (1 / 8) +
            4 * Real.rpow
              (((source.dimension * source.decodingDegree : ℕ) : ℝ) /
                (source.fieldCard : ℝ)) (1 / 4) := by linarith
    _ ≤ (source.dimension : ℝ) *
          (8 * Real.rpow ((1 : ℝ) / (S : ℝ)) (1 / 8) +
            4 * Real.rpow
              (((source.dimension * source.decodingDegree : ℕ) : ℝ) /
                (source.fieldCard : ℝ)) (1 / 4)) := by
          exact one_div_subfield_le_dimension_scaled he hf hmR

/-- `1/|F| ≤ rmLeftReaderDeltaMin source |K| k` whenever `|K| ≤ |F|` and `1 ≤ |F|`:
`1/|F| ≤ (1/|F|)^{1/8} ≤ (1/|K|)^{1/8} ≤ deltaMin`.  This is the balanced-curve error
absorption `ε = 1/|F| ≤ δ_min` (with `balanceConstant = 1`). -/
theorem oneDivFieldCard_le_rmLeftReaderDeltaMin
    (source : ReedMullerDomainProfile) (Kc Fc k : ℕ)
    (hm : 1 ≤ source.dimension) (hKF : Kc ≤ Fc) (hF : 1 ≤ Fc) (hK : 1 ≤ Kc) :
    (1 : ℝ) / (Fc : ℝ) ≤ rmLeftReaderDeltaMin source Kc k := by
  have hFR : (0 : ℝ) < (Fc : ℝ) := by exact_mod_cast hF
  have hKR : (0 : ℝ) < (Kc : ℝ) := by exact_mod_cast hK
  have hinv_le_one : (1 : ℝ) / (Fc : ℝ) ≤ 1 := by rw [div_le_one hFR]; exact_mod_cast hF
  have hinv_pos : (0 : ℝ) < (1 : ℝ) / (Fc : ℝ) := by positivity
  -- `1/|F| = (1/|F|)^1 ≤ (1/|F|)^{1/8}` (decreasing in exponent on `(0,1]`).
  have hstep1 : (1 : ℝ) / (Fc : ℝ) ≤ Real.rpow ((1 : ℝ) / (Fc : ℝ)) (1 / 8) := by
    calc (1 : ℝ) / (Fc : ℝ) = Real.rpow ((1 : ℝ) / (Fc : ℝ)) 1 :=
          (Real.rpow_one _).symm
      _ ≤ Real.rpow ((1 : ℝ) / (Fc : ℝ)) (1 / 8) :=
          Real.rpow_le_rpow_of_exponent_ge hinv_pos hinv_le_one (by norm_num)
  -- `(1/|F|)^{1/8} ≤ (1/|K|)^{1/8}` (increasing base, since `1/|F| ≤ 1/|K|`).
  have hbase_le : (1 : ℝ) / (Fc : ℝ) ≤ (1 : ℝ) / (Kc : ℝ) := by
    apply one_div_le_one_div_of_le hKR
    exact_mod_cast hKF
  have hstep2 : Real.rpow ((1 : ℝ) / (Fc : ℝ)) (1 / 8) ≤
      Real.rpow ((1 : ℝ) / (Kc : ℝ)) (1 / 8) :=
    Real.rpow_le_rpow (by positivity) hbase_le (by norm_num)
  have hstep3 : Real.rpow ((1 : ℝ) / (Kc : ℝ)) (1 / 8) ≤
      rmLeftReaderDeltaMin source Kc k :=
    oneDivSubfield_rpow_eighth_le_rmLeftReaderDeltaMin source Kc k hm
  linarith

/-- **§9.6 subfield-card floor `2^48 ≤ |𝕂|` from the absorption distance budget.**
The selector's `outerDeltaMin_absorb` gives `rmLeftReaderDeltaMin source |𝕂| k < 1/B²`
(`B = 2^3600`); since `(1/|𝕂|)^{1/8} ≤ rmLeftReaderDeltaMin`, raising to the 8th power gives
`1/|𝕂| < 1/B^16`, hence `B^16 < |𝕂|` and so `2^48 ≤ B^16 ≤ |𝕂|`. -/
theorem section96_two_pow_48_le_subfieldCard {c₀ : ℕ}
    {profile : RightDegreeReductionProfile}
    (sel : Section96SelectedParameters c₀ profile) :
    281474976710656 ≤ sel.fieldPrime ^ sel.subfieldDegree := by
  set S : ℕ := sel.fieldPrime ^ sel.subfieldDegree with hS
  have hSpos : 0 < S := by
    have hp : 1 < sel.fieldPrime := sel.fieldPrime_prime.one_lt
    have : 0 < sel.fieldPrime ^ sel.subfieldDegree := pow_pos (by omega) _
    rwa [← hS] at this
  have hSposR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hSpos
  have hm : 1 ≤ sel.source.dimension := by
    have := sel.dimension_gt_four; omega
  -- `(1/S)^{1/8} ≤ deltaMin < 1/B²`.
  have habsorb := sel.outerDeltaMin_absorb
  rw [← hS] at habsorb
  have heighth_le :
      Real.rpow ((1 : ℝ) / (S : ℝ)) (1 / 8) ≤
        rmLeftReaderDeltaMin sel.source S sel.tupleArity :=
    oneDivSubfield_rpow_eighth_le_rmLeftReaderDeltaMin sel.source S sel.tupleArity hm
  have hBpos : (0 : ℝ) < (section96AbsorbBase : ℝ) := by
    have : 0 < section96AbsorbBase := section96AbsorbBase_pos
    exact_mod_cast this
  have hB2pos : (0 : ℝ) < (section96AbsorbBase : ℝ) ^ 2 := by positivity
  have heighth_lt : Real.rpow ((1 : ℝ) / (S : ℝ)) (1 / 8) <
      (1 : ℝ) / (section96AbsorbBase : ℝ) ^ 2 := lt_of_le_of_lt heighth_le habsorb
  -- raise both sides to the 8th power.
  have hrhs_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (section96AbsorbBase : ℝ) ^ 2 := by positivity
  have hlhs_nonneg : (0 : ℝ) ≤ Real.rpow ((1 : ℝ) / (S : ℝ)) (1 / 8) := by
    apply Real.rpow_nonneg; positivity
  have hlhs8 : Real.rpow ((1 : ℝ) / (S : ℝ)) (1 / 8) ^ (8 : ℕ) = (1 : ℝ) / (S : ℝ) := by
    have hSnn : (0 : ℝ) ≤ (1 : ℝ) / (S : ℝ) := by positivity
    have he : (1 : ℝ) / 8 = (((8 : ℕ) : ℝ))⁻¹ := by norm_num
    rw [he]
    exact Real.rpow_inv_natCast_pow hSnn (by norm_num)
  have hpow8 :
      (1 : ℝ) / (S : ℝ) <
        ((1 : ℝ) / (section96AbsorbBase : ℝ) ^ 2) ^ (8 : ℕ) := by
    have h := pow_lt_pow_left₀ heighth_lt hlhs_nonneg (by norm_num : (8 : ℕ) ≠ 0)
    rwa [hlhs8] at h
  -- `((1/B²))^8 = 1/B^16`.
  have hrhs_eq : ((1 : ℝ) / (section96AbsorbBase : ℝ) ^ 2) ^ (8 : ℕ) =
      (1 : ℝ) / (section96AbsorbBase : ℝ) ^ 16 := by
    rw [div_pow, one_pow, ← pow_mul]
  rw [hrhs_eq] at hpow8
  -- `B^16 < S` from `1/S < 1/B^16`.
  have hB16pos : (0 : ℝ) < (section96AbsorbBase : ℝ) ^ 16 := by
    exact_mod_cast (Nat.pow_pos section96AbsorbBase_pos : 0 < section96AbsorbBase ^ 16)
  have hB16_lt_S : (section96AbsorbBase : ℝ) ^ 16 < (S : ℝ) := by
    rw [div_lt_div_iff₀ hSposR hB16pos] at hpow8
    simpa using hpow8
  -- `2^48 ≤ B^16` as naturals, hence `2^48 ≤ S`.
  have h48_le_B16_nat : (281474976710656 : ℕ) ≤ section96AbsorbBase ^ 16 := by
    rw [section96AbsorbBase_eq]
    calc (281474976710656 : ℕ) = 2 ^ 48 := by norm_num
      _ ≤ (2 ^ 12) ^ 16 := by
            rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hB16_lt_S_nat : section96AbsorbBase ^ 16 < S := by
    have : (section96AbsorbBase ^ 16 : ℝ) < (S : ℝ) := hB16_lt_S
    exact_mod_cast this
  omega

/-- The balanced MR21/Theorem 18 regime of the outer low-degree test (an external input), over
the outer realization of the §9.6 selector.

This is the source low-degree-test certificate (`Section10BalancedMR21Regime`, the balanced
regime `𝕂 ⊊ 𝔽` used by `theorem18_exists_candidates_for_all_oracles`), built over the
§9.6-selected tower `GaloisField p τ`.

The balanced-curve multiplicity `C` is a parameter (Lemma 10.1's
`C = ⌈|F|^m/(εCurve²·N)⌉ = ⌈|F|^(m+2)/N⌉` at `εCurve = 1/|F|`), so the curve-count condition
`|F|^m/εCurve² ≤ N·C` holds by the ceiling; the simpler condition `1/εCurve² ≤ N` is false in
general. The four conditions of the MR21 regime come from the selector: `hm3` and `hd0` from the
source profile, `hK : 2^48 ≤ |𝕂|` from `section96_two_pow_48_le_subfieldCard`, `hδ_dominates`
from `mrTheorem21DeltaLowerBound_le_rmLeftReaderDeltaMin`, and `hbalance_absorb` from
`oneDivFieldCard_le_rmLeftReaderDeltaMin` (`1/|F| ≤ δ_min`).

The definition requires `N ≥ 1` (the §9.1 balanced curve construction needs at least one
hardwired tuple): the result type `Lemma82BalancedMaxDegreeMR21Data` has a field
`tupleCount_pos`, so it is empty at `tupleCount = 0`. `theorem14InstanceData_of_chain` assumes
`0 < tupleCount` here and treats `N = 0` separately (an empty tuple collection is a trivial
binary LDRC). -/
noncomputable def theorem14BalancedDataBounded
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hFregF : 1048576 * sel.selected.source.dimension * sel.selected.source.decodingDegree ≤
      sel.selected.source.fieldCard)
    (hMDF : sel.selected.source.fieldCard ^ 2 <
      8 * (sel.selected.fieldPrime ^ sel.selected.subfieldDegree) *
        sel.selected.source.decodingDegree ^ 2)
    (hN : 0 < (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleCount) :
    let outerRealization := lemma91ToLemma82Realization sel.selected.toOuterRealization.snd
    let := outerRealization.fieldK
    let := outerRealization.fieldF
    let := outerRealization.algebraKF
    let := outerRealization.fintypeK
    let := outerRealization.fintypeF
    let := outerRealization.decEqF
    { data : Lemma82BalancedMaxDegreeMR21Data
        (lemma91ToLemma82Input sel.selected.toOuterRealization.fst)
        (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd) //
      data.regime.balanceConstant ≤ 1 } := by
  -- Use the balanced-curve multiplicity from Lemma 10.1:
  -- `C = ⌈|F|^m/(εCurve²·N)⌉ = ⌈|F|^(m+2)/N⌉` at `εCurve = 1/|F|`, so the curve-count condition
  -- is `|F|^m/εCurve² ≤ N·C`, satisfied by the ceiling; `1/εCurve² ≤ N` would be false.
  intro outerR
  let input := lemma91ToLemma82Input sel.selected.toOuterRealization.fst
  let := outerR.fieldK
  let := outerR.fieldF
  let := outerR.algebraKF
  let := outerR.fintypeK
  let := outerR.fintypeF
  let := outerR.decEqF
  -- Field-card identifications.
  have hcardF : Fintype.card outerR.F = input.source.fieldCard := outerR.fieldCard_eq
  have hcardK : Fintype.card outerR.K = input.subfieldCard := outerR.subfieldCard_eq
  -- `|F| ≥ 1`, `|K| ≥ 1`, `|K| ≤ |F|`.
  have hFpos : 0 < Fintype.card outerR.F := Fintype.card_pos
  have hKpos : 0 < Fintype.card outerR.K := Fintype.card_pos
  have hKF : Fintype.card outerR.K ≤ Fintype.card outerR.F :=
    Fintype.card_le_of_injective (algebraMap outerR.K outerR.F)
      (algebraMap outerR.K outerR.F).injective
  have hm1 : 1 ≤ input.source.dimension := by
    have := input.dimension_gt_four; omega
  -- Interpolation nodes `Fin (k+1) ↪ F` from `k+1 ≤ |F|`.
  have hk1_le : input.tupleArity + 1 ≤ Fintype.card outerR.F := by
    rw [hcardF]
    have h := input.tupleArity_lt_fieldCard; omega
  let e : Fin (input.tupleArity + 1) ↪ outerR.F :=
    (Function.Embedding.nonempty_of_card_le
      (α := Fin (input.tupleArity + 1)) (β := outerR.F)
      (by simpa using hk1_le)).some
  let scalars : Fin (input.tupleArity + 1) → outerR.F := (e : Fin _ → _)
  have hscalars : Function.Injective scalars := e.injective
  -- Balanced-curve marginal error `εCurve = 1/|F|`.
  set εCurve : ℝ := (1 : ℝ) / (Fintype.card outerR.F : ℝ) with hεdef
  have hFR : (0 : ℝ) < (Fintype.card outerR.F : ℝ) := by exact_mod_cast hFpos
  have hε_pos : 0 < εCurve := by rw [hεdef]; positivity
  have hε_le_one : εCurve ≤ 1 := by
    rw [hεdef, div_le_one hFR]; exact_mod_cast hFpos
  -- Curve multiplicity `C = ⌈|F|^(m+2)/N⌉ = (|F|^(m+2) + N - 1)/N`.
  set a : ℕ := Fintype.card outerR.F ^ (input.source.dimension + 2) with hadef
  have hapos : 0 < a := by rw [hadef]; positivity
  set N : ℕ := input.tupleCount with hNdef
  have hNpos : 0 < N := hN
  set C : ℕ := (a + N - 1) / N with hCdef
  obtain ⟨hCpos, hClower, hCupper⟩ :=
    curveMultiplicity_ceilDiv_bounds a N hNpos hapos
  -- `|F|^m / εCurve² = |F|^(m+2) = a` (as reals).
  have hcurveCount :
      ((Fintype.card (Fin input.source.dimension → outerR.F) : ℕ) : ℝ) /
          εCurve ^ (2 : ℕ) ≤ ((N * C : ℕ) : ℝ) := by
    have hcardFun : Fintype.card (Fin input.source.dimension → outerR.F) =
        Fintype.card outerR.F ^ input.source.dimension := by
      simp
    rw [hcardFun, hεdef]
    have hlhs :
        ((Fintype.card outerR.F ^ input.source.dimension : ℕ) : ℝ) /
            ((1 : ℝ) / (Fintype.card outerR.F : ℝ)) ^ (2 : ℕ) =
          ((a : ℕ) : ℝ) := by
      rw [hadef]
      push_cast
      rw [div_pow, one_pow, div_div_eq_mul_div, div_one, pow_add]
    rw [hlhs]
    have : (a : ℝ) ≤ ((N * C : ℕ) : ℝ) := by exact_mod_cast hClower
    exact this
  have hcurveUpper : N * C ≤ N + Fintype.card outerR.F ^ (input.source.dimension + 2) := by
    rw [← hadef]; omega
  -- The balanced MR21 regime over `K ⊊ F`.
  let hregime :
      Section10BalancedMR21Regime outerR.K outerR.F input.source input.tupleArity εCurve :=
    { balanceConstant := 1
      balanceConstant_nonneg := by norm_num
      hm3 := by
        have := input.dimension_gt_four; omega
      hd0 := by
        have h1 := input.source.encodingDegree_pos
        have h2 := input.source.encodingDegree_le_decodingDegree
        omega
      hK := by
        rw [hcardK]
        have hsub : input.subfieldCard = sel.selected.fieldPrime ^ sel.selected.subfieldDegree :=
          rfl
        rw [hsub]
        exact section96_two_pow_48_le_subfieldCard sel.selected
      hFreg := by
        -- `1048576·m·d' ≤ |𝔽|`, from the §9.6 grid field-card floor `hFregF` (the §16 outer
        -- degree-root absorption term).  `Fintype.card outerR.F =
        -- input.source.fieldCard` (`hcardF`), and `input.source` is defeq to `sel.selected.source`.
        rw [hcardF]
        exact hFregF
      hMD := by
        -- `|𝔽|² < 8·|𝕂|·d'²` (the balanced `hMD` condition), from `hMDF` (proved by
        -- `section96Aligned_hMD` in the proof of Theorem 14), after rewriting
        -- `card 𝔽 = input.source.fieldCard` (hcardF) and
        -- `card 𝕂 = input.subfieldCard = fieldPrime^subfieldDegree` (hcardK; `input.subfieldCard`
        -- and `input.source.*` are defeq to `sel.selected.fieldPrime^subfieldDegree` /
        -- `sel.selected.source.*` via `toOuterRealization_subfieldCard`/`_source`).
        rw [hcardF, hcardK]
        exact hMDF
      hPatchedStable := by
        -- `Theorem18PatchedStable 𝕂 𝔽 d'`: the plane-oracle stability theorem
        -- `PCP.MRLowDegree.Section9.planePoint_hPatchedStable_unconditional`, whose statement is
        -- binder-for-binder the body of `Theorem18PatchedStable`.
        intro q hq m' s B' A' hdeg hstable
        exact PCP.MRLowDegree.Section9.planePoint_hPatchedStable_unconditional hq s B' A' hdeg
          hstable
      hfield := by
        -- `formalMR21QuarticFieldBudget 𝕂 𝔽 m d'`: the quartic sampler field budget
        -- `64(1/|𝕂|+1/|𝔽|) < (128·δ_paper)^4`.  It holds for all finite fields when `m ≥ 1` and
        -- `d' ≥ 1`: the lower bound `2^40·(1/|𝕂|) + 2^36·(1/|𝔽|)` on `(128·δ)^4` dominates the
        -- coefficient `64` (`formalMR21QuarticFieldBudget_of_pos`); no field-size bound is needed.
        have hd' : 1 ≤ input.source.decodingDegree := by
          have h1 := input.source.encodingDegree_pos
          have h2 := input.source.encodingDegree_le_decodingDegree
          omega
        exact PCP.MRLowDegree.formalMR21QuarticFieldBudget_of_pos
          (K := outerR.K) (F := outerR.F)
          (m := input.source.dimension) (d0 := input.source.decodingDegree)
          hKpos hFpos hm1 hd'
      hδ_dominates := by
        intro δ hδ
        refine le_trans ?_ hδ
        exact mrTheorem21DeltaLowerBound_le_rmLeftReaderDeltaMin
          (K := outerR.K) (F := outerR.F) input.source input.tupleArity hcardF.symm
      hbalance_absorb := by
        intro δ hδ
        rw [one_mul]
        refine le_trans ?_ hδ
        rw [hεdef]
        exact oneDivFieldCard_le_rmLeftReaderDeltaMin input.source
          (Fintype.card outerR.K) (Fintype.card outerR.F) input.tupleArity
          hm1 hKF (by omega) (by omega) }
  exact ⟨lemma82BalancedMaxDegreeMR21Data_of_balancedRegime input outerR
    hNpos scalars hscalars
    εCurve hε_pos hε_le_one C hCpos hcurveCount hcurveUpper hregime,
    by show (1 : ℝ) ≤ 1; norm_num⟩

/-- The balanced MR21/Theorem 18 outer low-degree-test data used in the proof of Theorem 14: the
data of `theorem14BalancedDataBounded`, without its bound `balanceConstant ≤ 1`
(`theorem14BalancedData_balanceConstant_le`). -/
noncomputable def theorem14BalancedData
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hFregF : 1048576 * sel.selected.source.dimension * sel.selected.source.decodingDegree ≤
      sel.selected.source.fieldCard)
    (hMDF : sel.selected.source.fieldCard ^ 2 <
      8 * (sel.selected.fieldPrime ^ sel.selected.subfieldDegree) *
        sel.selected.source.decodingDegree ^ 2)
    (hN : 0 < (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleCount) :
    Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.selected.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.selected.toOuterRealization.snd) :=
  (theorem14BalancedDataBounded family sel hFregF hMDF hN).1

theorem theorem14BalancedData_balanceConstant_le
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hFregF : 1048576 * sel.selected.source.dimension * sel.selected.source.decodingDegree ≤
      sel.selected.source.fieldCard)
    (hMDF : sel.selected.source.fieldCard ^ 2 <
      8 * (sel.selected.fieldPrime ^ sel.selected.subfieldDegree) *
        sel.selected.source.decodingDegree ^ 2)
    (hN : 0 < (lemma91ToLemma82Input sel.selected.toOuterRealization.fst).tupleCount) :
    let outerRealization := lemma91ToLemma82Realization sel.selected.toOuterRealization.snd
    let := outerRealization.fieldK
    let := outerRealization.fieldF
    let := outerRealization.algebraKF
    let := outerRealization.fintypeK
    let := outerRealization.fintypeF
    let := outerRealization.decEqF
    (theorem14BalancedData family sel hFregF hMDF hN).regime.balanceConstant ≤ 1 :=
  (theorem14BalancedDataBounded family sel hFregF hMDF hN).2

set_option maxRecDepth 8000 in
/-- §9.6 field-card floor `2^48 ≤ |𝔽|` from the inner δ_min absorption.
`innerDeltaMin_absorb` gives `rmLeftPointReaderDeltaMin 𝒟₁ j < 1/B²` at the inner dim-4b profile
`𝒟₁ = section96OuterTargetProfile`, whose `fieldCard = |𝔽|`
(`section96OuterTargetProfile_fieldCard`).  The point reader equals the full-field reader
(`rmLeftPointReaderDeltaMin 𝒟₁ j = rmLeftReaderDeltaMin 𝒟₁ |𝔽| j`, defeq) and
`(1/|𝔽|)^{1/8} ≤ rmLeftReaderDeltaMin`, so raising `< 1/B²` to the 8th power gives
`|𝔽| > B^16 = 2^192 ≥ 2^48`.  The bound comes from the inner absorption because
`outerDistance_absorb` carries only the paper's `262144·d'` card floor.

The argument is the same as for `section96_two_pow_48_le_subfieldCard`
(`outerDeltaMin_absorb` → `|𝕂| > B^16`). -/
theorem section96_two_pow_48_le_fieldCard {c₀ : ℕ}
    {profile : RightDegreeReductionProfile}
    (sel : Section96SelectedParameters c₀ profile) :
    281474976710656 ≤ sel.source.fieldCard := by
  set S : ℕ := sel.source.fieldCard with hS
  have hSpos : 0 < S := Nat.zero_lt_of_lt sel.source.one_lt_fieldCard
  have hSposR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hSpos
  -- `1 ≤ P.dimension` (dim-4b: `4·clog₂((k+1)d+1) ≥ 4`).
  have hm : 1 ≤ (section96OuterTargetProfile sel.source sel.tupleArity
      sel.encodingDegree_gap sel.powerReduction_gap).dimension := by
    rw [section96OuterTargetProfile_dimension]
    have hclog : 0 < Nat.clog 2 ((sel.tupleArity + 1) * sel.source.encodingDegree + 1) :=
      Nat.clog_pos (by norm_num)
        (by
          exact Nat.succ_lt_succ
            (Nat.mul_pos (Nat.succ_pos sel.tupleArity) sel.source.encodingDegree_pos))
    omega
  -- `(1/S)^{1/8} ≤ rmLeftReaderDeltaMin P S j = rmLeftPointReaderDeltaMin P j < 1/B²`.
  have heighth_le :
      Real.rpow ((1 : ℝ) / (S : ℝ)) (1 / 8) ≤
        rmLeftReaderDeltaMin
          (section96OuterTargetProfile sel.source sel.tupleArity
            sel.encodingDegree_gap sel.powerReduction_gap)
          S (sel.tupleArity + profile.T sel.Delta) :=
    oneDivSubfield_rpow_eighth_le_rmLeftReaderDeltaMin _ S _ hm
  have habsorb :
      rmLeftReaderDeltaMin
          (section96OuterTargetProfile sel.source sel.tupleArity
            sel.encodingDegree_gap sel.powerReduction_gap)
          S (sel.tupleArity + profile.T sel.Delta) <
        (1 : ℝ) / section96AbsorbBase ^ 2 := sel.innerDeltaMin_absorb
  have heighth_lt : Real.rpow ((1 : ℝ) / (S : ℝ)) (1 / 8) <
      (1 : ℝ) / (section96AbsorbBase : ℝ) ^ 2 := lt_of_le_of_lt heighth_le habsorb
  -- raise both sides to the 8th power → `S > B^16`.
  have hlhs_nonneg : (0 : ℝ) ≤ Real.rpow ((1 : ℝ) / (S : ℝ)) (1 / 8) := by
    apply Real.rpow_nonneg; positivity
  have hlhs8 : Real.rpow ((1 : ℝ) / (S : ℝ)) (1 / 8) ^ (8 : ℕ) = (1 : ℝ) / (S : ℝ) := by
    have hSnn : (0 : ℝ) ≤ (1 : ℝ) / (S : ℝ) := by positivity
    have he : (1 : ℝ) / 8 = (((8 : ℕ) : ℝ))⁻¹ := by norm_num
    rw [he]; exact Real.rpow_inv_natCast_pow hSnn (by norm_num)
  have hpow8 :
      (1 : ℝ) / (S : ℝ) < ((1 : ℝ) / (section96AbsorbBase : ℝ) ^ 2) ^ (8 : ℕ) := by
    have h := pow_lt_pow_left₀ heighth_lt hlhs_nonneg (by norm_num : (8 : ℕ) ≠ 0)
    rwa [hlhs8] at h
  have hrhs_eq : ((1 : ℝ) / (section96AbsorbBase : ℝ) ^ 2) ^ (8 : ℕ) =
      (1 : ℝ) / (section96AbsorbBase : ℝ) ^ 16 := by
    rw [div_pow, one_pow, ← pow_mul]
  rw [hrhs_eq] at hpow8
  have hB16pos : (0 : ℝ) < (section96AbsorbBase : ℝ) ^ 16 := by
    exact_mod_cast (Nat.pow_pos section96AbsorbBase_pos : 0 < section96AbsorbBase ^ 16)
  have hB16_lt_S : (section96AbsorbBase : ℝ) ^ 16 < (S : ℝ) := by
    rw [div_lt_div_iff₀ hSposR hB16pos] at hpow8
    simpa using hpow8
  have h48_le_B16_nat : (281474976710656 : ℕ) ≤ section96AbsorbBase ^ 16 := by
    rw [section96AbsorbBase_eq]
    calc (281474976710656 : ℕ) = 2 ^ 48 := by norm_num
      _ ≤ (2 ^ 12) ^ 16 := by
            rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hB16_lt_S_nat : section96AbsorbBase ^ 16 < S := by
    have : (section96AbsorbBase ^ 16 : ℝ) < (S : ℝ) := hB16_lt_S
    exact_mod_cast this
  omega

/-- Inner exact `K = F` MR21 regime over the §9.6 selector's realization.

The dimension and positive decoding-degree gates come from the dim-4b profile.
The field floor `2^48` follows from `section96_two_pow_48_le_fieldCard`, and
`mrTheorem21DeltaLowerBound_le_rmLeftPointReaderDeltaMin` supplies the conservative
(8,4)-coefficient error bound. The field-regularity estimate is the explicit input
`hFregInner`.

The cover budget uses the subfield-cardinality floor via
`PCP.MRLowDegree.goingUpCoverBudget_of_cardK`. It does not require
`|F|² < 8·|F|·d'²`, which would impose an incompatible upper bound on the
selector's over-provisioned field in this exact regime. -/
theorem theorem14InnerExactRegime
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hFregInner :
      1048576 * sel.selected.toInnerRealization.fst.source.dimension *
          sel.selected.toInnerRealization.fst.source.decodingDegree ≤
        sel.selected.source.fieldCard) :
    let := (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).fieldF
    let := (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).fintypeF
    let := (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).decEqF
    Section10ExactMR21Regime
      (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).F
      (lemma92ToLemma81Input sel.selected.toInnerRealization.fst).source
      (lemma92ToLemma81Input sel.selected.toInnerRealization.fst).tupleArity := by
  let := (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).fieldF
  let := (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).fintypeF
  let := (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).decEqF
  -- `Fintype.card F = source.fieldCard` for the inner realization.
  have hcardF :
      Fintype.card (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).F =
        (lemma92ToLemma81Input sel.selected.toInnerRealization.fst).source.fieldCard :=
    (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).fieldCard_eq
  -- The inner profile's fieldCard equals `sel.source.fieldCard`.
  have hinnerCard :
      (lemma92ToLemma81Input sel.selected.toInnerRealization.fst).source.fieldCard =
        sel.selected.source.fieldCard := rfl
  exact
    { hm3 := by
        -- `3 ≤ 4 < dimension` (the inner dim-4b profile's `dimension_gt_four`).
        have := (lemma92ToLemma81Input sel.selected.toInnerRealization.fst).dimension_gt_four
        omega
      hd0 := by
        -- `1 ≤ decodingDegree`: from `encodingDegree_pos ≤ encodingDegree_le_decodingDegree`.
        have h1 :=
          (lemma92ToLemma81Input
            sel.selected.toInnerRealization.fst).source.encodingDegree_pos
        have h2 :=
          (lemma92ToLemma81Input
            sel.selected.toInnerRealization.fst).source.encodingDegree_le_decodingDegree
        omega
      hK := by
        rw [hcardF, hinnerCard]
        exact section96_two_pow_48_le_fieldCard sel.selected
      hFreg := by
        -- `1048576·m·d' ≤ |𝔽|` for the inner `K = F` dim-4b realization, from the inner
        -- grid field-card floor `hFregInner` (the §16 inner degree-root absorption term).
        rw [hcardF, hinnerCard]
        exact hFregInner
      hPatchedStable := by
        -- `Theorem18PatchedStable 𝔽 𝔽 d'`: the `K = F` instance of
        -- `PCP.MRLowDegree.Section9.planePoint_hPatchedStable_unconditional`.
        intro q hq m' s B' A' hdeg hstable
        exact PCP.MRLowDegree.Section9.planePoint_hPatchedStable_unconditional hq s B' A' hdeg
          hstable
      hfield := by
        -- `formalMR21QuarticFieldBudget 𝔽 𝔽 m d'`: quartic sampler field budget.  It holds for all
        -- finite fields with `m ≥ 1`, `d' ≥ 1` (`formalMR21QuarticFieldBudget_of_pos`).
        have hFpos :
            0 < Fintype.card
              (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).F := by
          rw [hcardF]
          exact Nat.zero_lt_of_lt
            (lemma92ToLemma81Input sel.selected.toInnerRealization.fst).source.one_lt_fieldCard
        have hm1 :
            1 ≤ (lemma92ToLemma81Input sel.selected.toInnerRealization.fst).source.dimension := by
          have := (lemma92ToLemma81Input sel.selected.toInnerRealization.fst).dimension_gt_four
          omega
        have hd' :
            1 ≤ (lemma92ToLemma81Input
              sel.selected.toInnerRealization.fst).source.decodingDegree := by
          have h1 := (lemma92ToLemma81Input
            sel.selected.toInnerRealization.fst).source.encodingDegree_pos
          have h2 := (lemma92ToLemma81Input
            sel.selected.toInnerRealization.fst).source.encodingDegree_le_decodingDegree
          omega
        exact PCP.MRLowDegree.formalMR21QuarticFieldBudget_of_pos
          (K := (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).F)
          (F := (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).F)
          (m := (lemma92ToLemma81Input sel.selected.toInnerRealization.fst).source.dimension)
          (d0 := (lemma92ToLemma81Input sel.selected.toInnerRealization.fst).source.decodingDegree)
          hFpos hFpos hm1 hd'
      hδ_dominates := by
        intro δ hδ
        refine le_trans ?_ hδ
        exact mrTheorem21DeltaLowerBound_le_rmLeftPointReaderDeltaMin
          (F := (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).F)
          (lemma92ToLemma81Input sel.selected.toInnerRealization.fst).source
          (lemma92ToLemma81Input sel.selected.toInnerRealization.fst).tupleArity
          hcardF.symm }

/-- The MR21/Theorem-18 inner exact LDT regime (an external input), over the §9.6 selector's
inner realization: the `K = F` exact RM-LPR list-decoding regime
(`Lemma81RMLPRExactMR21Data`). -/
noncomputable def theorem14LdDataInnerExact
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hFregInner :
      1048576 * sel.selected.toInnerRealization.fst.source.dimension *
          sel.selected.toInnerRealization.fst.source.decodingDegree ≤
        sel.selected.source.fieldCard) :
    { data : Lemma81RMLPRListDecodingData
        (lemma92ToLemma81Input sel.selected.toInnerRealization.fst)
        (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd) //
      data.soundnessConstant = section10ExactSoundnessConstant } := by
  let := (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).fieldF
  let := (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).fintypeF
  let := (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).decEqF
  -- Injective interpolation nodes `Fin (k'+1) → F` from `k'+1 ≤ |F|`.
  have hcardF :
      Fintype.card (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).F =
        (lemma92ToLemma81Input sel.selected.toInnerRealization.fst).source.fieldCard :=
    (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).fieldCard_eq
  have hk1_le :
      (lemma92ToLemma81Input sel.selected.toInnerRealization.fst).tupleArity + 1 ≤
        Fintype.card (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).F := by
    rw [hcardF]
    -- `k'+1 ≤ |F|` from `k' < |F|` (`tupleArity_lt_fieldCard`).
    have h := (lemma92ToLemma81Input sel.selected.toInnerRealization.fst).tupleArity_lt_fieldCard
    omega
  let e : Fin ((lemma92ToLemma81Input sel.selected.toInnerRealization.fst).tupleArity + 1) ↪
      (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).F :=
    (Function.Embedding.nonempty_of_card_le
      (α := Fin ((lemma92ToLemma81Input sel.selected.toInnerRealization.fst).tupleArity + 1))
      (β := (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd).F)
      (by simpa using hk1_le)).some
  let scalars := (e : Fin _ → _)
  have hscalars : Function.Injective scalars := e.injective
  let mr21 :
      Lemma81RMLPRExactMR21Data
        (lemma92ToLemma81Input sel.selected.toInnerRealization.fst)
        (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd) :=
    { tupleCount_pos := by
        -- inner tupleCount is `1`.
        show 0 < (lemma92ToLemma81Input sel.selected.toInnerRealization.fst).tupleCount
        exact Nat.one_pos
      scalars := scalars
      scalars_injective := hscalars
      regime := theorem14InnerExactRegime family sel hFregInner }
  refine ⟨lemma81RMLPRListDecodingData_of_exactMR21
    (lemma92ToLemma81Input sel.selected.toInnerRealization.fst)
    (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd) mr21, ?_⟩
  rfl

/-- The inner exact (`K = F`) MR21/Theorem 18 low-degree-test data used in the proof of
Theorem 14: the data of `theorem14LdDataInnerExact`, without its soundness-constant identity
(`theorem14LdDataInner_soundnessConstant_eq`). -/
noncomputable def theorem14LdDataInner
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hFregInner :
      1048576 * sel.selected.toInnerRealization.fst.source.dimension *
          sel.selected.toInnerRealization.fst.source.decodingDegree ≤
        sel.selected.source.fieldCard) :
    Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.selected.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.selected.toInnerRealization.snd) :=
  (theorem14LdDataInnerExact family sel hFregInner).1

theorem theorem14LdDataInner_soundnessConstant_eq
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hFregInner :
      1048576 * sel.selected.toInnerRealization.fst.source.dimension *
          sel.selected.toInnerRealization.fst.source.decodingDegree ≤
        sel.selected.source.fieldCard) :
    (theorem14LdDataInner family sel hFregInner).soundnessConstant =
      section10ExactSoundnessConstant :=
  (theorem14LdDataInnerExact family sel hFregInner).2

/-- Index reindexing for `BinaryBipartiteLDRC`: transport a binary bipartite LDRC along
arity/count equalities (with the matching tuple `HEq`).  Both index pairs are free variables,
so `subst` applies. -/
def binaryBipartiteLDRC_reindex {n k k' N N' : ℕ} (hk : k = k') (hN : N = N')
    {tuple : Fin N → Fin k → Fin n} {tuple' : Fin N' → Fin k' → Fin n}
    (htuple : HEq tuple tuple')
    (C : BinaryBipartiteLDRC n k N tuple) : BinaryBipartiteLDRC n k' N' tuple' := by
  subst hk; subst hN
  rw [eq_of_heq htuple] at C
  exact C

/-- The cast-transported tuple `(i,j) ↦ tuple (Fin.cast hN i) (Fin.cast hk j)` is `HEq` to
`tuple` once the index equalities hold. -/
theorem tupleBin_heq {n k k' N N' : ℕ} (hk : k' = k) (hN : N' = N)
    (tuple : Fin N → Fin k → Fin n) :
    HEq (fun (i : Fin N') (j : Fin k') => tuple (Fin.cast hN i) (Fin.cast hk j)) tuple := by
  subst hk; subst hN
  apply heq_of_eq
  funext i j
  simp only [Fin.cast_eq_self]

/-- `binaryBipartiteLDRC_reindex` is a pure `subst`/`rw` transport: it preserves `quality`. -/
theorem binaryBipartiteLDRC_reindex_quality {n k k' N N' : ℕ} (hk : k = k') (hN : N = N')
    {tuple : Fin N → Fin k → Fin n} {tuple' : Fin N' → Fin k' → Fin n}
    (htuple : HEq tuple tuple')
    (C : BinaryBipartiteLDRC n k N tuple) :
    (binaryBipartiteLDRC_reindex hk hN htuple C).quality = C.quality := by
  subst hk; subst hN
  have he : tuple = tuple' := eq_of_heq htuple
  subst he
  rfl

/-- `binaryBipartiteLDRC_reindex` is a pure index transport: it preserves the soundness constant. -/
theorem binaryBipartiteLDRC_reindex_soundnessConstant {n k k' N N' : ℕ}
    (hk : k = k') (hN : N = N')
    {tuple : Fin N → Fin k → Fin n} {tuple' : Fin N' → Fin k' → Fin n}
    (htuple : HEq tuple tuple')
    (C : BinaryBipartiteLDRC n k N tuple) :
    (binaryBipartiteLDRC_reindex hk hN htuple C).soundnessConstant =
      C.soundnessConstant := by
  subst hk; subst hN
  have he : tuple = tuple' := eq_of_heq htuple
  subst he
  rfl

/-- `binaryBipartiteLDRC_reindex` is a pure index transport: it preserves graph size. -/
theorem binaryBipartiteLDRC_reindex_graphSize {n k k' N N' : ℕ}
    (hk : k = k') (hN : N = N')
    {tuple : Fin N → Fin k → Fin n} {tuple' : Fin N' → Fin k' → Fin n}
    (htuple : HEq tuple tuple')
    (C : BinaryBipartiteLDRC n k N tuple) :
    BinaryBipartiteLDRC.graphSize (binaryBipartiteLDRC_reindex hk hN htuple C) =
      BinaryBipartiteLDRC.graphSize C := by
  subst hk; subst hN
  have he : tuple = tuple' := eq_of_heq htuple
  subst he
  rfl

/-- `binaryBipartiteLDRC_reindex` preserves the right alphabet cardinality. -/
theorem binaryBipartiteLDRC_reindex_rightAlphabet_card {n k k' N N' : ℕ}
    (hk : k = k') (hN : N = N')
    {tuple : Fin N → Fin k → Fin n} {tuple' : Fin N' → Fin k' → Fin n}
    (htuple : HEq tuple tuple')
    (C : BinaryBipartiteLDRC n k N tuple) :
    @Fintype.card (binaryBipartiteLDRC_reindex hk hN htuple C).SigmaB
        (binaryBipartiteLDRC_reindex hk hN htuple C).fintypeSigmaB =
      @Fintype.card C.SigmaB C.fintypeSigmaB := by
  subst hk; subst hN
  have he : tuple = tuple' := eq_of_heq htuple
  subst he
  rfl

/-- `binaryBipartiteLDRC_reindex` preserves the left alphabet cardinality. -/
theorem binaryBipartiteLDRC_reindex_leftAlphabet_card {n k k' N N' : ℕ}
    (hk : k = k') (hN : N = N')
    {tuple : Fin N → Fin k → Fin n} {tuple' : Fin N' → Fin k' → Fin n}
    (htuple : HEq tuple tuple')
    (C : BinaryBipartiteLDRC n k N tuple) :
    @Fintype.card (binaryBipartiteLDRC_reindex hk hN htuple C).SigmaA
        (binaryBipartiteLDRC_reindex hk hN htuple C).fintypeSigmaA =
      @Fintype.card C.SigmaA C.fintypeSigmaA := by
  subst hk; subst hN
  have he : tuple = tuple' := eq_of_heq htuple
  subst he
  rfl

/-- `binaryBipartiteLDRC_reindex` is a pure index transport: it preserves left degree. -/
theorem binaryBipartiteLDRC_reindex_leftDegree {n k k' N N' : ℕ}
    (hk : k = k') (hN : N = N')
    {tuple : Fin N → Fin k → Fin n} {tuple' : Fin N' → Fin k' → Fin n}
    (htuple : HEq tuple tuple')
    (C : BinaryBipartiteLDRC n k N tuple) :
    (binaryBipartiteLDRC_reindex hk hN htuple C).leftDegree = C.leftDegree := by
  subst hk; subst hN
  have he : tuple = tuple' := eq_of_heq htuple
  subst he
  rfl

/-- `binaryBipartiteLDRC_reindex` is a pure index transport: it preserves right degree. -/
theorem binaryBipartiteLDRC_reindex_rightDegree {n k k' N N' : ℕ}
    (hk : k = k') (hN : N = N')
    {tuple : Fin N → Fin k → Fin n} {tuple' : Fin N' → Fin k' → Fin n}
    (htuple : HEq tuple tuple')
    (C : BinaryBipartiteLDRC n k N tuple) :
    (binaryBipartiteLDRC_reindex hk hN htuple C).rightDegree = C.rightDegree := by
  subst hk; subst hN
  have he : tuple = tuple' := eq_of_heq htuple
  subst he
  rfl

/-- **§9.6 δ_min absorption combiner.**  Given a `FinalRMHadDeltaBoundWitness` for
`deltaMin` and the four §9.6 error-budget inequalities (each term of the `max` bounded by
`ε / constant`), conclude `deltaMin ≤ ε`. -/
theorem finalRMHadDeltaBound_le_of_terms
    {deltaMin : ℝ} {sL d' k Δ F K m : ℕ}
    (w : FinalRMHadDeltaBoundWitness deltaMin sL d' k Δ F K m) {ε : ℝ} (_hε : 0 < ε)
    (h1 : Real.rpow ((1:ℝ)/(sL:ℝ)) w.subfieldLExponent ≤ ε / w.constant)
    (h2 : Real.rpow (m:ℝ) w.dimensionExponentF *
        Real.rpow (((d'*k*Δ:ℕ):ℝ)/(F:ℝ)) w.fieldExponent ≤ ε / w.constant)
    (h3 : Real.rpow (m:ℝ) w.dimensionExponentK *
        Real.rpow ((1:ℝ)/(K:ℝ)) w.subfieldKExponent ≤ ε / w.constant)
    (h4 : Real.rpow ((1:ℝ)/(Δ:ℝ)) w.deltaExponent ≤ ε / w.constant) :
    deltaMin ≤ ε := by
  have hmax : max
      (Real.rpow ((1 : ℝ) / (sL : ℝ)) w.subfieldLExponent)
      (max
        (Real.rpow (m : ℝ) w.dimensionExponentF *
          Real.rpow (((d' * k * Δ : ℕ) : ℝ) / (F : ℝ)) w.fieldExponent)
        (max
          (Real.rpow (m : ℝ) w.dimensionExponentK *
            Real.rpow ((1 : ℝ) / (K : ℝ)) w.subfieldKExponent)
          (Real.rpow ((1 : ℝ) / (Δ : ℝ)) w.deltaExponent))) ≤ ε / w.constant :=
    max_le h1 (max_le h2 (max_le h3 h4))
  calc deltaMin ≤ w.constant * _ := w.bound
    _ ≤ w.constant * (ε / w.constant) := by
        exact mul_le_mul_of_nonneg_left hmax (le_of_lt w.constant_pos)
    _ = ε := by
        rw [mul_div_cancel₀]
        exact ne_of_gt w.constant_pos

set_option maxHeartbeats 1000000 in
/-- The explicit Lemma-18.1 exponent denominator is `787`.

For a §18 composition input whose outer list exponent is `510`, inner list exponent is `7`, and
outer depth is `2` (`Lemma93FinalRMRRConstructionOutput` depth, `outer.params.depth = 2`), the
explicit denominator
`16 + e_out + e_in + 2^depth·(16+e_in) + 2^depth·(e_in+2) + 2·e_in² + 4·e_in`
evaluates to `16 + 510 + 7 + 4·23 + 4·9 + 2·49 + 28 = 787`. -/
theorem lemma181ExplicitExponentDenominator_eq_787
    (input : Lemma181CompositionInput)
    (houter : input.outer_list_polynomial.exponent = 510)
    (hinner : input.inner_list_polynomial.exponent = 7)
    (hdepth : input.outer.params.depth = 2) :
    lemma181ExplicitExponentDenominator input = 787 := by
  unfold lemma181ExplicitExponentDenominator
  rw [houter, hinner, hdepth]
  norm_num

/-- The prime lower bound `⌈(1/ε)^787⌉`, which makes the §18 alphabet term `(1/|L|)^(1/787)` at
most `ε`. -/
noncomputable def theorem14PrimeBudgetMin (ε : ℝ) : ℕ :=
  Nat.ceil (Real.rpow ((1 : ℝ) / ε) (787 : ℕ))

/-- The full-field lower bound `⌈d'·(1/ε)^787⌉`, which makes the §18 field term
`(d'/|F|)^(1/787)` at most `ε`. -/
noncomputable def theorem14FieldBudgetMin (ε : ℝ) (d' : ℕ) : ℕ :=
  Nat.ceil ((d' : ℝ) * Real.rpow ((1 : ℝ) / ε) (787 : ℕ))

/-- The §9.6 subfield floor `⌈(1/ε)^1574⌉` for the Theorem 18 condition `hMD`,
`|𝔽|² < 8·|𝕂|·d'²`. With the §18 field budget `|𝔽| ≈ d'·(1/ε)^787` (`theorem14FieldBudgetMin`),
the condition reduces to `|𝕂| > (1/ε)^1574/8`, hence the floor
`|𝕂| ≥ ⌈(1/ε)^{2·787}⌉ = ⌈(1/ε)^1574⌉`. This is `≤ 2^{O(loglog n)}` for `1/ε ≤ (log n)^α` and is
compatible with the subfield scale in the paper. The estimate also needs a matching upper bound
on `|F|`; the subfield floor alone does not give `hMD`. -/
noncomputable def theorem14SubfieldHMDBudgetMin (ε : ℝ) : ℕ :=
  Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ))

/-- The arithmetic behind `hMD`. From the §18 field upper bound `|𝔽| ≤ d'·(1/ε)^787` and the
subfield floor `|𝕂| ≥ theorem14SubfieldHMDBudgetMin ε` (`≥ (1/ε)^1574`), the Theorem 18
condition `|𝔽|² < 8·|𝕂|·d'²` holds: `|𝔽|² ≤ d'²·(1/ε)^1574 ≤ d'²·|𝕂| < 8·|𝕂|·d'²`. -/
theorem theorem14_hMD_of_budgets
    {ε : ℝ} (hε : 0 < ε) {d' F K : ℕ} (hd' : 0 < d')
    (hF : (F : ℝ) ≤ (d' : ℝ) * Real.rpow ((1 : ℝ) / ε) (787 : ℕ))
    (hK : theorem14SubfieldHMDBudgetMin ε ≤ K) :
    F ^ 2 < 8 * K * d' ^ 2 := by
  have hscale_pos : 0 < (1 : ℝ) / ε := by positivity
  set r : ℝ := Real.rpow ((1 : ℝ) / ε) (787 : ℕ) with hr
  have hrpos : 0 < r := by rw [hr]; exact Real.rpow_pos_of_pos hscale_pos _
  -- `r·r = (1/ε)^1574 ≤ K`.
  have hpow787 : r = ((1 : ℝ) / ε) ^ (787 : ℕ) := by rw [hr]; exact Real.rpow_natCast _ _
  have hpow1574 : Real.rpow ((1 : ℝ) / ε) (1574 : ℕ) = ((1 : ℝ) / ε) ^ (1574 : ℕ) :=
    Real.rpow_natCast _ _
  have hrr : r * r = Real.rpow ((1 : ℝ) / ε) (1574 : ℕ) := by
    rw [hpow787, hpow1574, ← pow_add]
  have hKreal : r * r ≤ (K : ℝ) := by
    rw [hrr]
    have hceil : Real.rpow ((1 : ℝ) / ε) (1574 : ℕ) ≤ (theorem14SubfieldHMDBudgetMin ε : ℝ) := by
      unfold theorem14SubfieldHMDBudgetMin; exact Nat.le_ceil _
    exact hceil.trans (by exact_mod_cast hK)
  have hKpos : 0 < (K : ℝ) := lt_of_lt_of_le (mul_pos hrpos hrpos) hKreal
  have hFnn : (0 : ℝ) ≤ (F : ℝ) := by positivity
  have hd'pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'
  -- `F² ≤ (d'·r)² = d'²·(r·r) ≤ d'²·K < 8·K·d'²`.
  have hF2 : (F : ℝ) ^ 2 ≤ (d' : ℝ) ^ 2 * (r * r) := by
    have hsq : (F : ℝ) ^ 2 ≤ ((d' : ℝ) * r) ^ 2 := by
      apply pow_le_pow_left₀ hFnn hF
    calc (F : ℝ) ^ 2 ≤ ((d' : ℝ) * r) ^ 2 := hsq
      _ = (d' : ℝ) ^ 2 * (r * r) := by ring
  have hgoal : (F : ℝ) ^ 2 < 8 * (K : ℝ) * (d' : ℝ) ^ 2 := by
    calc (F : ℝ) ^ 2 ≤ (d' : ℝ) ^ 2 * (r * r) := hF2
      _ ≤ (d' : ℝ) ^ 2 * (K : ℝ) := by
          apply mul_le_mul_of_nonneg_left hKreal (by positivity)
      _ < 8 * (K : ℝ) * (d' : ℝ) ^ 2 := sq_mul_lt_eight_mul_sq hKpos hd'pos
  exact_mod_cast hgoal

/-- The arithmetic behind `hMD`, with a prime-factor overshoot of the field.

The §9.6 field has `|𝔽| = |𝕂|^{g₂'}`, a power of `p = fieldPrime`, so it cannot equal the field
budget `B_F ≈ d'·(1/ε)^787` exactly and may exceed it by a factor up to `p`. The selector
therefore gives only `|𝔽| ≤ p·d'·(1/ε)^787`, not the bound `|𝔽| ≤ d'·(1/ε)^787` of
`theorem14_hMD_of_budgets`.

The factor `p` is absorbed by a factor `p²` in the subfield floor: from `|𝔽| ≤ p·d'·(1/ε)^787`
and `|𝕂| ≥ p²·(1/ε)^1574`, the condition `|𝔽|² < 8·|𝕂|·d'²` holds:
`|𝔽|² ≤ p²·d'²·(1/ε)^1574 ≤ p²·d'²·(theorem14SubfieldHMDBudgetMin ε) ≤ d'²·|𝕂| < 8·|𝕂|·d'²`. -/
theorem theorem14_hMD_of_budgets_prime
    {ε : ℝ} (hε : 0 < ε) {d' F K p : ℕ} (hd' : 0 < d') (hp : 0 < p)
    (hF : (F : ℝ) ≤ (p : ℝ) * ((d' : ℝ) * Real.rpow ((1 : ℝ) / ε) (787 : ℕ)))
    (hK : p ^ 2 * theorem14SubfieldHMDBudgetMin ε ≤ K) :
    F ^ 2 < 8 * K * d' ^ 2 := by
  have hscale_pos : 0 < (1 : ℝ) / ε := by positivity
  set r : ℝ := Real.rpow ((1 : ℝ) / ε) (787 : ℕ) with hr
  have hrpos : 0 < r := by rw [hr]; exact Real.rpow_pos_of_pos hscale_pos _
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpow787 : r = ((1 : ℝ) / ε) ^ (787 : ℕ) := by rw [hr]; exact Real.rpow_natCast _ _
  have hpow1574 : Real.rpow ((1 : ℝ) / ε) (1574 : ℕ) = ((1 : ℝ) / ε) ^ (1574 : ℕ) :=
    Real.rpow_natCast _ _
  have hrr : r * r = Real.rpow ((1 : ℝ) / ε) (1574 : ℕ) := by
    rw [hpow787, hpow1574, ← pow_add]
  -- `p²·(1/ε)^1574 ≤ p²·⌈(1/ε)^1574⌉ ≤ K`.
  have hKreal : (p : ℝ) ^ 2 * (r * r) ≤ (K : ℝ) := by
    rw [hrr]
    have hceil : Real.rpow ((1 : ℝ) / ε) (1574 : ℕ) ≤ (theorem14SubfieldHMDBudgetMin ε : ℝ) := by
      unfold theorem14SubfieldHMDBudgetMin; exact Nat.le_ceil _
    have hstep : (p : ℝ) ^ 2 * Real.rpow ((1 : ℝ) / ε) (1574 : ℕ) ≤
        (p : ℝ) ^ 2 * (theorem14SubfieldHMDBudgetMin ε : ℝ) :=
      mul_le_mul_of_nonneg_left hceil (by positivity)
    have hKcast : (p : ℝ) ^ 2 * (theorem14SubfieldHMDBudgetMin ε : ℝ) ≤ (K : ℝ) := by
      have heq : ((p ^ 2 * theorem14SubfieldHMDBudgetMin ε : ℕ) : ℝ) =
          (p : ℝ) ^ 2 * (theorem14SubfieldHMDBudgetMin ε : ℝ) := by push_cast; ring
      have : ((p ^ 2 * theorem14SubfieldHMDBudgetMin ε : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      rw [heq] at this; exact this
    linarith [hstep, hKcast]
  have hKpos : 0 < (K : ℝ) :=
    lt_of_lt_of_le (mul_pos (pow_pos hppos 2) (mul_pos hrpos hrpos)) hKreal
  have hd'pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'
  have hFnn : (0 : ℝ) ≤ (F : ℝ) := by positivity
  -- `F² ≤ (p·d'·r)² = p²·d'²·(r·r) ≤ d'²·K < 8·K·d'²`.
  have hF2 : (F : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 * (d' : ℝ) ^ 2 * (r * r) := by
    have hsq : (F : ℝ) ^ 2 ≤ ((p : ℝ) * ((d' : ℝ) * r)) ^ 2 := pow_le_pow_left₀ hFnn hF 2
    calc (F : ℝ) ^ 2 ≤ ((p : ℝ) * ((d' : ℝ) * r)) ^ 2 := hsq
      _ = (p : ℝ) ^ 2 * (d' : ℝ) ^ 2 * (r * r) := by ring
  have hgoal : (F : ℝ) ^ 2 < 8 * (K : ℝ) * (d' : ℝ) ^ 2 := by
    calc (F : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 * (d' : ℝ) ^ 2 * (r * r) := hF2
      _ = (d' : ℝ) ^ 2 * ((p : ℝ) ^ 2 * (r * r)) := by ring
      _ ≤ (d' : ℝ) ^ 2 * (K : ℝ) := by
          apply mul_le_mul_of_nonneg_left hKreal (by positivity)
      _ < 8 * (K : ℝ) * (d' : ℝ) ^ 2 := sq_mul_lt_eight_mul_sq hKpos hd'pos
  exact_mod_cast hgoal

/-- A fixed constant `262144` for the code-small (BAD₂) term of the Theorem 14 `δ_min` bound. For
the balanced §9.4 inner list bound, the scale before taking the root is
`2 * ((2 + 2) * (2 * 4^7)) = 262144`. -/
def theorem14CodeAbsorptionConstant : ℕ := 262144

/-- The stronger prime lower bound `theorem14PrimeBudgetMin (ε / theorem14CodeAbsorptionConstant)`,
used to bound the code-small term by `ε / theorem14CodeAbsorptionConstant`. -/
noncomputable def theorem14PrimeCodeBudgetMin (ε : ℝ) : ℕ :=
  theorem14PrimeBudgetMin (ε / theorem14CodeAbsorptionConstant)

/-- The stronger full-field lower bound used for the field ratio in the code-small term. -/
noncomputable def theorem14FieldCodeBudgetMin (ε : ℝ) (num : ℕ) : ℕ :=
  theorem14FieldBudgetMin (ε / theorem14CodeAbsorptionConstant) num

/-- Reciprocal lower bound used to make `1 / M ≤ ε / theorem14CodeAbsorptionConstant`. -/
noncomputable def theorem14ReciprocalCodeBudgetMin (ε : ℝ) : ℕ :=
  Nat.ceil ((theorem14CodeAbsorptionConstant : ℝ) / ε)

/-- The budget `⌈(C/ε)^(1/e)⌉`. For `e > 0`, every `M` at least this value satisfies
`(1/M)^e ≤ ε / C`. -/
noncomputable def theorem14RealRpowBudgetMin (ε C e : ℝ) : ℕ :=
  Nat.ceil (Real.rpow (C / ε) e⁻¹)

/-- The full-field budget `⌈num·(C/ε)^(1/e)⌉`. For `e > 0`, every `F` at least this value satisfies
`(num/F)^e ≤ ε / C`. -/
noncomputable def theorem14ScaledFieldRealRpowBudgetMin (ε C e : ℝ) (num : ℕ) : ℕ :=
  Nat.ceil ((num : ℝ) * Real.rpow (C / ε) e⁻¹)

/-- Monotonicity of the stabilized logarithmic size for natural parameters. -/
theorem logNatSize_mono {a b : ℕ} (h : a ≤ b) :
    PCP.logNatSize a ≤ PCP.logNatSize b := by
  unfold PCP.logNatSize
  apply Real.log_le_log
  · have h2 : (2 : ℕ) ≤ Nat.max a 2 := le_max_right _ _
    have h2r : (2 : ℝ) ≤ ((Nat.max a 2 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  · exact_mod_cast max_le_max h le_rfl

theorem logNatSize_nat_log_le {a : ℕ} (ha : 1 ≤ a) :
    Real.log (a : ℝ) ≤ PCP.logNatSize a := by
  unfold PCP.logNatSize
  apply Real.log_le_log
  · exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) ha
  · exact_mod_cast le_max_left a 2

/-- Logarithmic size of a maximum is subadditive up to the built-in stabilization. -/
theorem logNatSize_max_le_add (a b : ℕ) :
    PCP.logNatSize (max a b) ≤
      PCP.logNatSize a + PCP.logNatSize b := by
  let A : ℕ := Nat.max a 2
  let B : ℕ := Nat.max b 2
  have hApos : 0 < (A : ℝ) := by
    dsimp [A]
    positivity
  have hBpos : 0 < (B : ℝ) := by
    dsimp [B]
    positivity
  have hABpos : 0 < ((A * B : ℕ) : ℝ) := by
    positivity
  have hAone : 1 ≤ A := by
    dsimp [A]
    exact le_trans (by norm_num : 1 ≤ 2) (le_max_right _ _)
  have hBone : 1 ≤ B := by
    dsimp [B]
    exact le_trans (by norm_num : 1 ≤ 2) (le_max_right _ _)
  have hupper : Nat.max (max a b) 2 ≤ A * B := by
    refine max_le ?_ ?_
    · refine max_le ?_ ?_
      · calc
          a ≤ A := by dsimp [A]; exact le_max_left _ _
          _ ≤ A * B := Nat.le_mul_of_pos_right A (lt_of_lt_of_le Nat.zero_lt_one hBone)
      · calc
          b ≤ B := by dsimp [B]; exact le_max_left _ _
          _ ≤ A * B := Nat.le_mul_of_pos_left B (lt_of_lt_of_le Nat.zero_lt_one hAone)
    · have hAle : 2 ≤ A := by dsimp [A]; exact le_max_right _ _
      calc
        2 ≤ A := hAle
        _ ≤ A * B := Nat.le_mul_of_pos_right A (lt_of_lt_of_le Nat.zero_lt_one hBone)
  unfold PCP.logNatSize
  calc
    Real.log (((Nat.max (max a b) 2 : ℕ) : ℝ))
        ≤ Real.log ((A * B : ℕ) : ℝ) := by
          exact Real.log_le_log (by positivity) (by exact_mod_cast hupper)
    _ = Real.log (A : ℝ) + Real.log (B : ℝ) := by
          rw [Nat.cast_mul, Real.log_mul (ne_of_gt hApos) (ne_of_gt hBpos)]
    _ = Real.log (((Nat.max a 2 : ℕ) : ℝ)) +
          Real.log (((Nat.max b 2 : ℕ) : ℝ)) := by rfl

theorem errorLogScale_pos {ε : ℝ} (hε : 0 < ε) :
    0 < errorLogScale ε := by
  unfold errorLogScale PCP.inverseErrorScale
  apply Real.log_pos
  have hrec : 0 < (1 : ℝ) / ε := by positivity
  linarith

theorem log_two_le_errorLogScale {ε : ℝ} (hε : 0 < ε) :
    Real.log 2 ≤ errorLogScale ε := by
  unfold errorLogScale PCP.inverseErrorScale
  apply Real.log_le_log
  · norm_num
  · have hrec : 0 < (1 : ℝ) / ε := by positivity
    linarith

theorem log_inv_le_errorLogScale {ε : ℝ} (hε : 0 < ε) :
    Real.log ((1 : ℝ) / ε) ≤ errorLogScale ε := by
  unfold errorLogScale PCP.inverseErrorScale
  apply Real.log_le_log
  · positivity
  · linarith

/-- The constant `1 + r·(log C / log 2 + 1)` multiplying `errorLogScale ε` in the bound on the
logarithm of one budget `⌈(C/ε)^r⌉`. -/
noncomputable def theorem14LogBudgetConstant (C r : ℝ) : ℝ :=
  1 + r * (Real.log C / Real.log 2 + 1)

/-- The logarithm of a budget `⌈(C/ε)^r⌉` is at most `theorem14LogBudgetConstant C r` times the
stabilized scale `errorLogScale ε = log(1/ε + 2)`, for `ε ∈ (0,1)`, `C ≥ 1` and `r ≥ 0`. -/
theorem theorem14_logNatSize_ceil_rpow_div_le_errorLogScale
    {ε C r : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hC : 1 ≤ C) (hr : 0 ≤ r) :
    PCP.logNatSize (Nat.ceil (Real.rpow (C / ε) r)) ≤
      theorem14LogBudgetConstant C r * errorLogScale ε := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hbase_pos : 0 < C / ε := div_pos hCpos hε0
  have hbase_one : 1 ≤ C / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  let y : ℝ := Real.rpow (C / ε) r
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hbase_pos r
  have hy_one : 1 ≤ y := by
    dsimp [y]
    exact Real.one_le_rpow hbase_one hr
  have hceil_lt : ((Nat.ceil y : ℕ) : ℝ) < y + 1 :=
    Nat.ceil_lt_add_one (le_of_lt hy_pos)
  have hceil_le_two : ((Nat.ceil y : ℕ) : ℝ) ≤ 2 * y := by
    linarith
  have hmax_le_two : ((Nat.max (Nat.ceil y) 2 : ℕ) : ℝ) ≤ 2 * y := by
    rw [Nat.cast_max]
    refine max_le hceil_le_two ?_
    have htwo : (2 : ℝ) ≤ 2 * y := two_le_two_mul_of_one_le hy_one
    exact htwo
  have hmax_pos : 0 < ((Nat.max (Nat.ceil y) 2 : ℕ) : ℝ) := by
    have h2 : (2 : ℕ) ≤ Nat.max (Nat.ceil y) 2 := le_max_right _ _
    have h2r : (2 : ℝ) ≤ ((Nat.max (Nat.ceil y) 2 : ℕ) : ℝ) := by
      exact_mod_cast h2
    linarith
  have hlog_le :
      PCP.logNatSize (Nat.ceil (Real.rpow (C / ε) r)) ≤
        Real.log 2 + r * (Real.log C + Real.log ((1 : ℝ) / ε)) := by
    unfold PCP.logNatSize
    calc
      Real.log (((Nat.max (Nat.ceil (Real.rpow (C / ε) r)) 2 : ℕ) : ℝ))
          = Real.log (((Nat.max (Nat.ceil y) 2 : ℕ) : ℝ)) := by rfl
      _ ≤ Real.log (2 * y) := by
            exact Real.log_le_log hmax_pos hmax_le_two
      _ = Real.log 2 + r * (Real.log C + Real.log ((1 : ℝ) / ε)) := by
            rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hy_pos)]
            dsimp [y]
            rw [Real.log_rpow hbase_pos r]
            have hbase_eq : C / ε = C * ((1 : ℝ) / ε) := by ring
            rw [hbase_eq, Real.log_mul (ne_of_gt hCpos)
              (ne_of_gt (by positivity : 0 < (1 : ℝ) / ε))]
  have hscale_pos : 0 < errorLogScale ε := errorLogScale_pos hε0
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ errorLogScale ε := log_two_le_errorLogScale hε0
  have hloginv_le : Real.log ((1 : ℝ) / ε) ≤ errorLogScale ε :=
    log_inv_le_errorLogScale hε0
  have hlogC_nonneg : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlogC_le :
      Real.log C ≤ (Real.log C / Real.log 2) * errorLogScale ε := by
    exact log_le_div_log_two_mul_scale hlogC_nonneg hlog2_le hlog2_pos
  have hsum :
      Real.log C + Real.log ((1 : ℝ) / ε) ≤
        (Real.log C / Real.log 2 + 1) * errorLogScale ε := by
    exact log_sum_le_scaled_error hlogC_le hloginv_le
  have hmul :
      r * (Real.log C + Real.log ((1 : ℝ) / ε)) ≤
        r * ((Real.log C / Real.log 2 + 1) * errorLogScale ε) :=
    mul_le_mul_of_nonneg_left hsum hr
  calc
    PCP.logNatSize (Nat.ceil (Real.rpow (C / ε) r))
        ≤ Real.log 2 + r * (Real.log C + Real.log ((1 : ℝ) / ε)) := hlog_le
    _ ≤ errorLogScale ε +
          r * ((Real.log C / Real.log 2 + 1) * errorLogScale ε) :=
        add_le_add hlog2_le hmul
    _ = theorem14LogBudgetConstant C r * errorLogScale ε := by
        unfold theorem14LogBudgetConstant
        ring

theorem theorem14_primeBudget_log_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    PCP.logNatSize (theorem14PrimeBudgetMin ε) ≤
      theorem14LogBudgetConstant 1 787 * errorLogScale ε := by
  unfold theorem14PrimeBudgetMin
  exact theorem14_logNatSize_ceil_rpow_div_le_errorLogScale
    hε0 hε1 (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 787)

theorem theorem14_primeCodeBudget_log_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    PCP.logNatSize (theorem14PrimeCodeBudgetMin ε) ≤
      theorem14LogBudgetConstant theorem14CodeAbsorptionConstant 787 * errorLogScale ε := by
  unfold theorem14PrimeCodeBudgetMin theorem14PrimeBudgetMin theorem14CodeAbsorptionConstant
  change
    PCP.logNatSize (Nat.ceil (Real.rpow ((1 : ℝ) / (ε / 262144)) (787 : ℕ))) ≤
      theorem14LogBudgetConstant (262144 : ℝ) 787 * errorLogScale ε
  have hrewrite : (1 : ℝ) / (ε / 262144) = (262144 : ℝ) / ε := by
    field_simp [ne_of_gt hε0]
  rw [hrewrite]
  exact theorem14_logNatSize_ceil_rpow_div_le_errorLogScale
    hε0 hε1 (by norm_num : (1 : ℝ) ≤ (262144 : ℝ)) (by norm_num : (0 : ℝ) ≤ 787)

theorem theorem14_realRpowBudget_log_le
    {ε C e : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 1 ≤ C) (he : 0 < e) :
    PCP.logNatSize (theorem14RealRpowBudgetMin ε C e) ≤
      theorem14LogBudgetConstant C e⁻¹ * errorLogScale ε := by
  unfold theorem14RealRpowBudgetMin
  exact theorem14_logNatSize_ceil_rpow_div_le_errorLogScale
    hε0 hε1 hC (inv_nonneg.mpr (le_of_lt he))

theorem theorem14_realRpowBudget_log_le_of_pos
    {ε C e : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 0 < C) (he : 0 < e) :
    PCP.logNatSize (theorem14RealRpowBudgetMin ε C e) ≤
      theorem14LogBudgetConstant (max C 1) e⁻¹ * errorLogScale ε := by
  unfold theorem14RealRpowBudgetMin
  have hCmax : 1 ≤ max C 1 := le_max_right _ _
  have hbase_le : C / ε ≤ max C 1 / ε := by
    exact div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hε0)
  have hpow_le :
      Real.rpow (C / ε) e⁻¹ ≤ Real.rpow (max C 1 / ε) e⁻¹ :=
    Real.rpow_le_rpow (le_of_lt (div_pos hC hε0)) hbase_le
      (inv_nonneg.mpr (le_of_lt he))
  exact le_trans (logNatSize_mono (Nat.ceil_mono hpow_le))
    (theorem14_logNatSize_ceil_rpow_div_le_errorLogScale
      hε0 hε1 hCmax (inv_nonneg.mpr (le_of_lt he)))

theorem theorem14_reciprocalCodeBudget_log_le {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    PCP.logNatSize (theorem14ReciprocalCodeBudgetMin ε) ≤
      theorem14LogBudgetConstant theorem14CodeAbsorptionConstant 1 * errorLogScale ε := by
  unfold theorem14ReciprocalCodeBudgetMin
  rw [← Real.rpow_one ((theorem14CodeAbsorptionConstant : ℝ) / ε)]
  exact theorem14_logNatSize_ceil_rpow_div_le_errorLogScale
    hε0 hε1 (by norm_num [theorem14CodeAbsorptionConstant]) (by norm_num)

/-- `logNatSize ⌈num·(C/ε)^{1/e}⌉` is bounded by the same multiple of `errorLogScale ε` as the
budget `⌈(C/ε)^{1/e}⌉`, plus `log num`. This covers the §9.6 outer-absorption subfield and field
budgets, whose `num` is `gridDim^c`. The proof is that of
`theorem14_logNatSize_ceil_rpow_div_le_errorLogScale`, with the factor `num` pulled out of
`log(2·num·y)`. -/
theorem theorem14_scaledFieldBudget_logNatSize_le {ε C e : ℝ} {num : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 1 ≤ C) (he : 0 < e) (hnum : 1 ≤ num) :
    PCP.logNatSize (theorem14ScaledFieldRealRpowBudgetMin ε C e num) ≤
      theorem14LogBudgetConstant C e⁻¹ * errorLogScale ε + Real.log (num : ℝ) := by
  unfold theorem14ScaledFieldRealRpowBudgetMin
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hbase_pos : 0 < C / ε := div_pos hCpos hε0
  have hbase_one : 1 ≤ C / ε := by rw [le_div_iff₀ hε0]; linarith
  have hr : (0 : ℝ) ≤ e⁻¹ := inv_nonneg.mpr he.le
  set y : ℝ := Real.rpow (C / ε) e⁻¹ with hy
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hbase_pos _
  have hy_one : 1 ≤ y := Real.one_le_rpow hbase_one hr
  have hnumR : (1 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum
  have hnumpos : (0 : ℝ) < (num : ℝ) := by linarith
  have hny_one : 1 ≤ (num : ℝ) * y := one_le_mul_of_one_le hnumR hy_one
  have hceil_lt : ((Nat.ceil ((num : ℝ) * y) : ℕ) : ℝ) < (num : ℝ) * y + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hceil_le2 : ((Nat.ceil ((num : ℝ) * y) : ℕ) : ℝ) ≤ 2 * ((num : ℝ) * y) := by
    exact ceil_lt_add_one_le_two_mul_of_one_le hny_one hceil_lt
  have hmax_le2 : ((Nat.max (Nat.ceil ((num : ℝ) * y)) 2 : ℕ) : ℝ) ≤ 2 * ((num : ℝ) * y) := by
    rw [Nat.cast_max]
    refine max_le hceil_le2 ?_
    push_cast
    exact two_le_two_mul_of_one_le hny_one
  have hmax_pos : 0 < ((Nat.max (Nat.ceil ((num : ℝ) * y)) 2 : ℕ) : ℝ) := by
    have h2 : (2 : ℕ) ≤ Nat.max (Nat.ceil ((num : ℝ) * y)) 2 := le_max_right _ _
    have h2r : (2 : ℝ) ≤ ((Nat.max (Nat.ceil ((num : ℝ) * y)) 2 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hlogle : PCP.logNatSize (Nat.ceil ((num : ℝ) * y)) ≤
      Real.log (num : ℝ) + (Real.log 2 + e⁻¹ * (Real.log C + Real.log ((1 : ℝ) / ε))) := by
    unfold PCP.logNatSize
    calc Real.log ((Nat.max (Nat.ceil ((num : ℝ) * y)) 2 : ℕ) : ℝ)
        ≤ Real.log (2 * ((num : ℝ) * y)) := Real.log_le_log hmax_pos hmax_le2
      _ = Real.log (num : ℝ) + (Real.log 2 + e⁻¹ * (Real.log C + Real.log ((1 : ℝ) / ε))) := by
          rw [Real.log_mul (by norm_num) (by positivity),
            Real.log_mul (ne_of_gt hnumpos) (ne_of_gt hy_pos), hy,
            show Real.rpow (C / ε) e⁻¹ = (C / ε) ^ (e⁻¹) from rfl, Real.log_rpow hbase_pos,
            show C / ε = C * (1 / ε) by ring,
            Real.log_mul (ne_of_gt hCpos) (by positivity)]
          ring
  -- Fold `log2 + e⁻¹·(logC + log(1/ε))` into `theorem14LogBudgetConstant C e⁻¹ · errorLogScale ε`.
  have hscale_pos : 0 < errorLogScale ε := errorLogScale_pos hε0
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ errorLogScale ε := log_two_le_errorLogScale hε0
  have hloginv_le : Real.log ((1 : ℝ) / ε) ≤ errorLogScale ε := log_inv_le_errorLogScale hε0
  have hlogC_nonneg : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlogC_le : Real.log C ≤ (Real.log C / Real.log 2) * errorLogScale ε := by
    exact log_le_div_log_two_mul_scale hlogC_nonneg hlog2_le hlog2_pos
  have hsum : Real.log C + Real.log ((1 : ℝ) / ε) ≤
      (Real.log C / Real.log 2 + 1) * errorLogScale ε := by
    exact log_sum_le_scaled_error hlogC_le hloginv_le
  have hmul : e⁻¹ * (Real.log C + Real.log ((1 : ℝ) / ε)) ≤
      e⁻¹ * ((Real.log C / Real.log 2 + 1) * errorLogScale ε) :=
    mul_le_mul_of_nonneg_left hsum hr
  have hfold : Real.log 2 + e⁻¹ * (Real.log C + Real.log ((1 : ℝ) / ε)) ≤
      theorem14LogBudgetConstant C e⁻¹ * errorLogScale ε := by
    have : Real.log 2 + e⁻¹ * (Real.log C + Real.log ((1 : ℝ) / ε)) ≤
        errorLogScale ε + e⁻¹ * ((Real.log C / Real.log 2 + 1) * errorLogScale ε) :=
      add_le_add hlog2_le hmul
    rw [theorem14LogBudgetConstant]
    exact fold_one_add_mul_budget this
  linarith [hlogle, hfold]

/-- The variant of `theorem14_scaledFieldBudget_logNatSize_le` for `0 < C` instead of `1 ≤ C`,
obtained by bounding `C` by `max C 1` (the budget is monotone in `C`), as in
`theorem14_realRpowBudget_log_le_of_pos`. -/
theorem theorem14_scaledFieldBudget_logNatSize_le_of_pos {ε C e : ℝ} {num : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 0 < C) (he : 0 < e) (hnum : 1 ≤ num) :
    PCP.logNatSize (theorem14ScaledFieldRealRpowBudgetMin ε C e num) ≤
      theorem14LogBudgetConstant (max C 1) e⁻¹ * errorLogScale ε + Real.log (num : ℝ) := by
  have hCmax : 1 ≤ max C 1 := le_max_right _ _
  have hbase_le : C / ε ≤ max C 1 / ε :=
    div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hε0)
  have hpow_le : Real.rpow (C / ε) e⁻¹ ≤ Real.rpow (max C 1 / ε) e⁻¹ :=
    Real.rpow_le_rpow (le_of_lt (div_pos hC hε0)) hbase_le (inv_nonneg.mpr (le_of_lt he))
  have hmono : theorem14ScaledFieldRealRpowBudgetMin ε C e num ≤
      theorem14ScaledFieldRealRpowBudgetMin ε (max C 1) e num := by
    unfold theorem14ScaledFieldRealRpowBudgetMin
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  exact le_trans (logNatSize_mono hmono)
    (theorem14_scaledFieldBudget_logNatSize_le hε0 hε1 hCmax he hnum)

/-- The bound on `log (M + 2)` for one budget `M = theorem14ScaledFieldRealRpowBudgetMin ε C e num`
used in fact 2 (`log |F| ≤ KF·loglog n + (log n)^α`): it is at most `2·log 2`, plus
`theorem14LogBudgetConstant (max C 1) e⁻¹ · errorLogScale ε`, plus `log num`. The proof combines
`log(M+2) ≤ 2·log 2 + log M` (`section96_log_add_two_le_of_one_le`), `log M ≤ logNatSize M` and
`theorem14_scaledFieldBudget_logNatSize_le_of_pos`. -/
theorem theorem14_log_scaledFieldBudget_add_two_le {ε C e : ℝ} {num : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 0 < C) (he : 0 < e) (hnum : 1 ≤ num) :
    Real.log ((theorem14ScaledFieldRealRpowBudgetMin ε C e num + 2 : ℕ) : ℝ) ≤
      2 * Real.log 2
        + theorem14LogBudgetConstant (max C 1) e⁻¹ * errorLogScale ε
        + Real.log (num : ℝ) := by
  have h1 : 1 ≤ theorem14ScaledFieldRealRpowBudgetMin ε C e num := by
    unfold theorem14ScaledFieldRealRpowBudgetMin
    rw [Nat.one_le_ceil_iff]
    have hrp : 0 < Real.rpow (C / ε) e⁻¹ := Real.rpow_pos_of_pos (div_pos hC hε0) _
    have hnumpos : (0 : ℝ) < (num : ℝ) := by exact_mod_cast hnum
    exact mul_pos hnumpos hrp
  have hadd := section96_log_add_two_le_of_one_le h1
  have hlogle := logNatSize_nat_log_le h1
  have hbudget := theorem14_scaledFieldBudget_logNatSize_le_of_pos hε0 hε1 hC he hnum
  linarith [hadd, hlogle, hbudget]

/-- `theorem14FieldBudgetMin` is the scaled-field budget at `C = 1`, `e = 1/787`. -/
theorem theorem14_fieldBudgetMin_eq (ε : ℝ) (d' : ℕ) :
    theorem14FieldBudgetMin ε d' = theorem14ScaledFieldRealRpowBudgetMin ε 1 (1 / 787) d' := by
  unfold theorem14FieldBudgetMin theorem14ScaledFieldRealRpowBudgetMin
  rw [show ((787 : ℕ) : ℝ) = ((1 : ℝ) / 787)⁻¹ by norm_num]

/-- Scaled-error bound for `errorLogScale (ε / scale)`.  For `scale ≥ 1` and `ε > 0`, scaling the
error down by a fixed `scale` only adds `log scale` to the stabilized error scale:
`errorLogScale (ε / scale) = log(scale/ε + 2) ≤ log scale + log(1/ε + 2) = log scale + errorLogScale ε`
(using `scale/ε + 2 ≤ scale·(1/ε + 2)` since `scale ≥ 1`). -/
theorem theorem14_errorLogScale_div_le {ε scale : ℝ} (hscale : 1 ≤ scale) (hε0 : 0 < ε) :
    errorLogScale (ε / scale) ≤ Real.log scale + errorLogScale ε := by
  have hscalepos : 0 < scale := lt_of_lt_of_le one_pos hscale
  unfold errorLogScale PCP.inverseErrorScale
  have hinv : (1 : ℝ) / (ε / scale) = scale / ε := one_div_div ε scale
  rw [hinv]
  have hstep : scale / ε + 2 ≤ scale * (1 / ε + 2) := by
    exact div_add_two_le_scale_mul_inv_add_two hscale
  calc Real.log (scale / ε + 2)
      ≤ Real.log (scale * (1 / ε + 2)) :=
        Real.log_le_log (by positivity) hstep
    _ = Real.log scale + Real.log (1 / ε + 2) := by
        rw [Real.log_mul (ne_of_gt hscalepos) (by positivity)]

/-- Nonnegativity of the ceiling-rpow logarithmic budget constant. -/
theorem theorem14LogBudgetConstant_nonneg {C r : ℝ} (hC : 1 ≤ C) (hr : 0 ≤ r) :
    0 ≤ theorem14LogBudgetConstant C r := by
  unfold theorem14LogBudgetConstant
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : 0 ≤ Real.log C / Real.log 2 := div_nonneg hlogC hlog2.le
  exact one_add_mul_nonneg hr hdiv

/-- The bound `log (M + 2) ≤ head + C·loglog n` for one scaled-field budget `M`, given
`errorLogScale ε ≤ ELS·loglog n` and `log num ≤ head + Cnum·loglog n`. It combines
`theorem14_log_scaledFieldBudget_add_two_le` with these bounds, absorbing the `2·log 2` shift
into the coefficient via `loglog n ≥ 1`. This is the bound on one term of the `fieldBudgetT14`
maximum in fact 2. -/
theorem theorem14_log_scaledFieldBudget_loglog_le {ε C e ELS Cnum head : ℝ} {num n : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 0 < C) (he : 0 < e) (hnum : 1 ≤ num) (hn : 16 ≤ n)
    (hErr : errorLogScale ε ≤ ELS * Real.log (Real.log (n : ℝ)))
    (hnumb : Real.log (num : ℝ) ≤ head + Cnum * Real.log (Real.log (n : ℝ))) :
    Real.log ((theorem14ScaledFieldRealRpowBudgetMin ε C e num + 2 : ℕ) : ℝ) ≤
      head + (2 * Real.log 2
          + theorem14LogBudgetConstant (max C 1) e⁻¹ * ELS + Cnum)
        * Real.log (Real.log (n : ℝ)) := by
  have hm := theorem14_log_scaledFieldBudget_add_two_le hε0 hε1 hC he hnum
  have hll1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := section96_loglog_ge_one_nat hn
  have hK : 0 ≤ theorem14LogBudgetConstant (max C 1) e⁻¹ :=
    theorem14LogBudgetConstant_nonneg (le_max_right _ _) (le_of_lt (inv_pos.mpr he))
  have hKErr : theorem14LogBudgetConstant (max C 1) e⁻¹ * errorLogScale ε ≤
      (theorem14LogBudgetConstant (max C 1) e⁻¹ * ELS) * Real.log (Real.log (n : ℝ)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hErr hK
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have h2log2 : 2 * Real.log 2 ≤ 2 * Real.log 2 * Real.log (Real.log (n : ℝ)) :=
    le_mul_of_one_le_right (by linarith) hll1
  have key : head + (2 * Real.log 2
        + theorem14LogBudgetConstant (max C 1) e⁻¹ * ELS + Cnum)
        * Real.log (Real.log (n : ℝ))
      = head + 2 * Real.log 2 * Real.log (Real.log (n : ℝ))
        + (theorem14LogBudgetConstant (max C 1) e⁻¹ * ELS) * Real.log (Real.log (n : ℝ))
        + Cnum * Real.log (Real.log (n : ℝ)) := by ring
  rw [key]
  linarith [hm, hnumb, hKErr, h2log2]

/-! ### Fact 2 (`log |F|`): numerator and scaled-error bounds

The terms of the `fieldBudgetT14` part of the §9.6 field bound are
`theorem14ScaledFieldRealRpowBudgetMin` budgets whose numerators are products of the outer
decoding degree `d'` (of degree 1 in `h`), the arity `k`, the right degree `Δ` or `T Δ`, the
polylogarithmic inner decoding degree `innerDec`, and the polylogarithmic grid dimension
`gridDim`. These lemmas bound the logarithm of each numerator in the form `head + C · loglog n`
(`head = (log 2)^{1-α}·(log n)^α` comes from `d'` via `hlogD` and is absent for `innerDec` and
`gridDim`), and bound the scaled error `errorLogScale (ε / scale)`. They do not depend on the
§9.6 grid and are combined with `theorem14_log_scaledFieldBudget_loglog_le` in the proof of
`theorem14InstanceData_of_chain`. -/

/-- `errorLogScale (ε / scale) ≤ (log scale + ELS)·S`, given `errorLogScale ε ≤ ELS·S`,
`scale ≥ 1` and `S ≥ 1`. The fixed `log scale` is absorbed into the coefficient via `S ≥ 1`. -/
theorem theorem14_errorLogScale_div_scaled_le {ε scale ELS S : ℝ}
    (hε0 : 0 < ε) (hS1 : 1 ≤ S) (hscale : 1 ≤ scale)
    (hErr : errorLogScale ε ≤ ELS * S) :
    errorLogScale (ε / scale) ≤ (Real.log scale + ELS) * S := by
  have hdiv := theorem14_errorLogScale_div_le hscale hε0
  have hlogscale : 0 ≤ Real.log scale := Real.log_nonneg hscale
  exact error_scale_div_loglog_arith hdiv hErr hS1 hlogscale

/-- The `S := loglog n` instance of `theorem14_errorLogScale_div_scaled_le`. -/
theorem theorem14_errorLogScale_div_loglog_le {ε scale ELS : ℝ} {n : ℕ}
    (hε0 : 0 < ε) (hn16 : 16 ≤ n) (hscale : 1 ≤ scale)
    (hErr : errorLogScale ε ≤ ELS * Real.log (Real.log (n : ℝ))) :
    errorLogScale (ε / scale) ≤
      (Real.log scale + ELS) * Real.log (Real.log (n : ℝ)) :=
  theorem14_errorLogScale_div_scaled_le hε0 (section96_loglog_ge_one_nat hn16) hscale hErr


end

end
end PCP.MRTwoQuery
