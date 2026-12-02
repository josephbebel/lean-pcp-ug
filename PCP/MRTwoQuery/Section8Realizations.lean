import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import PCP.MRTwoQuery.HadLRBridge
import PCP.MRTwoQuery.Section10.RMLPRConstruction
import PCP.MRTwoQuery.Section8Arithmetic
import PCP.MRTwoQuery.Theorem14.FiniteFieldTower

/-!
# Concrete domain realizations for the Section 8 reader constructors

Lemmas 8.1, 8.2 and 8.3 of Moshkovitz–Raz are not constructions over arbitrary
opaque `FunctionDomain`s: their source domains are concrete finite-field
Reed-Muller or Hadamard domains.  This module records that realization data (and the
corresponding data for Lemmas 9.1, 9.2 and 9.4), the low-degree-test regime data of §10,
and the §9.6 parameter selection (Corollary 17), without adding the low-degree-test /
linearity-test imports to `PCP.MRTwoQuery.LDRC`.

"MR21" in the names below refers to the low-degree test of Moshkovitz–Raz (their Theorem 21,
used through Theorem 18) and to its regime conditions.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

/--
Concrete source-domain data for Lemma 8.1.

The RM-LPR construction starts from
`D = ⟨F^m, F, RM_{≤d}, RM_{≤d'}⟩`; the abstract `sourceDomain` field in
`Lemma81RMLPRConstructionInput` must be this domain.
-/
structure Lemma81RMLPRDomainRealization
    (input : Lemma81RMLPRConstructionInput) where
  F : Type
  [fieldF : Field F]
  [fintypeF : Fintype F]
  [decEqF : DecidableEq F]
  fieldCard_eq : Fintype.card F = input.source.fieldCard
  sourceDomain_eq :
    input.sourceDomain =
      reedMullerFunctionDomain F input.source.dimension input.source.encodingDegree
        input.source.decodingDegree input.source.encodingDegree_le_decodingDegree

/--
The §10 low-degree-test regime data for Lemma 8.1.

The input of the §10 RM-LPR construction (`section10_lemma81Output`) in the regime of the
low-degree test: the §10 balancing-curve nodes, the soundness constant, and the per-tuple
`Section10ListDecodingData` family.  The latter carries only regime conditions: the field
cardinality floors, patched stability and the quartic field budget of the low-degree test, the
`δ`-threshold domination, the soundness slack, and the Schwartz–Zippel restriction-mismatch
estimate (Proposition 10.0.2, `mismatchBound`).  Proposition 10.0.1 (the outside transfer) is
proved inside the construction (`section10_outsideTransfer_marginal`, from the §10
random-choice marginal and the encoding identity).  The low-degree test itself is Theorem 18
(`theorem18_exists_candidates_for_all_oracles`).  This data is kept separate from the domain
realization so that the realization and its non-vacuity witnesses do not depend on it.
-/
structure Lemma81RMLPRListDecodingData
    (input : Lemma81RMLPRConstructionInput)
    (realization : Lemma81RMLPRDomainRealization input) where
  /-- At least one tuple input (the RM-LPR is built per `k`-tuple; the paper's
  `N ≥ 1`). -/
  tupleCount_pos : 0 < input.tupleCount
  /-- The §10 balancing-curve nodes `q₀,…,q_k` (Construction 1, distinct field
  scalars feeding the degree-`k` interpolating curve). -/
  scalars : Fin (input.tupleArity + 1) → realization.F
  scalars_injective : Function.Injective scalars
  /-- The §10 soundness constant (the `O(δ)` slack in the list-decoding clause). -/
  soundnessConstant : ℝ
  soundnessConstant_pos : 0 < soundnessConstant
  /-- The per-tuple `Section10ListDecodingData` family. -/
  listDecodingData :
    ∀ tuple : Fin input.tupleCount → Fin input.tupleArity →
        (Fin input.source.dimension → realization.F),
      letI := realization.fieldF
      letI := realization.fintypeF
      letI := realization.decEqF
      Section10ListDecodingData
        (F := realization.F) (m := input.source.dimension) (k := input.tupleArity)
        (N := input.tupleCount)
        input.source.encodingDegree input.source.decodingDegree
        input.decodingDegree_condition scalars scalars_injective tuple input.source
        soundnessConstant

/--
Concrete source-domain and subfield data for Lemma 8.2.

The RM-LR construction additionally uses the subfield sampler over `K ⊆ F`.
At this layer we record the finite fields and the `K`-algebra structure on `F`;
the Section 10 proof uses that algebra to build the subspace sampler.
-/
structure Lemma82RMLRDomainRealization
    (input : Lemma82RMLRConstructionInput) where
  K : Type
  F : Type
  [fieldK : Field K]
  [fieldF : Field F]
  [algebraKF : Algebra K F]
  [fintypeK : Fintype K]
  [fintypeF : Fintype F]
  [decEqF : DecidableEq F]
  subfieldCard_eq : Fintype.card K = input.subfieldCard
  fieldCard_eq : Fintype.card F = input.source.fieldCard
  sourceDomain_eq :
    input.sourceDomain =
      reedMullerFunctionDomain F input.source.dimension input.source.encodingDegree
        input.source.decodingDegree input.source.encodingDegree_le_decodingDegree

/--
The §10 low-degree-test regime data for Lemma 8.2.

The analogue of `Lemma81RMLPRListDecodingData`: the §10 RM-LR reader
is the §10 RM-LPR reader (`section10_lemma82Output` reuses `section10RMLPRAlgorithm`,
forgotten down to a left target reader), so its list-decoding data is the same
per-tuple `Section10ListDecodingData` family.  The §10 graph-edge events do not depend on
the field/subfield, and the subfield enters only the `δ_min` threshold, not the list-decoding
clause.  The data carries only regime conditions: those of the low-degree test, the
`δ`-threshold domination, the soundness slack, and the Schwartz–Zippel restriction-mismatch
estimate (Prop 10.0.2); Prop 10.0.1 (the outside transfer) is proved inside the
construction.  The low-degree test itself is Theorem 18
(`theorem18_exists_candidates_for_all_oracles`). -/
structure Lemma82RMLRListDecodingData
    (input : Lemma82RMLRConstructionInput)
    (realization : Lemma82RMLRDomainRealization input) where
  /-- At least one tuple input. -/
  tupleCount_pos : 0 < input.tupleCount
  /-- The §10 balancing-curve nodes `q₀,…,q_k`. -/
  scalars : Fin (input.tupleArity + 1) → realization.F
  scalars_injective : Function.Injective scalars
  /-- The §10 soundness constant. -/
  soundnessConstant : ℝ
  soundnessConstant_pos : 0 < soundnessConstant
  /-- The per-tuple `Section10ListDecodingData` family. -/
  listDecodingData :
    ∀ tuple : Fin input.tupleCount → Fin input.tupleArity →
        (Fin input.source.dimension → realization.F),
      letI := realization.fieldF
      letI := realization.fintypeF
      letI := realization.decEqF
      Section10ListDecodingData
        (F := realization.F) (m := input.source.dimension) (k := input.tupleArity)
        (N := input.tupleCount)
        input.source.encodingDegree input.source.decodingDegree
        input.decodingDegree_condition scalars scalars_injective tuple input.source
        soundnessConstant

/-! ## δ-domination of the low-degree-test threshold -/

/-- The fourth root coincides with the real power `x ^ (1/4)` for `x ≥ 0`. -/
theorem mrFourthRoot_eq_rpow {x : ℝ} (hx : 0 ≤ x) :
    PCP.MRLowDegree.mrFourthRoot x = Real.rpow x (1 / 4) := by
  unfold PCP.MRLowDegree.mrFourthRoot
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

/-- The eighth root coincides with the real power `x ^ (1/8)` for `x ≥ 0`. -/
theorem mrEighthRoot_eq_rpow {x : ℝ} (hx : 0 ≤ x) :
    PCP.MRLowDegree.mrEighthRoot x = Real.rpow x (1 / 8) := by
  unfold PCP.MRLowDegree.mrEighthRoot PCP.MRLowDegree.mrFourthRoot
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hx]
  rw [← Real.rpow_mul hx]
  norm_num

/--
**δ-domination for the conservative threshold (exact `K = F` point reader).**

The conservative (coefficients `8`, `4`) lower bound of the low-degree test (MR Theorem 21)
equals the second `max` branch of `rmLeftPointReaderDeltaMin` (which carries the same
coefficients), hence is `≤` that threshold.  Here the subfield card
coincides with `|F|` (the `K = F` point reader), so the eighth-root term uses
`1/|F|`.
-/
theorem mrTheorem21DeltaLowerBound_le_rmLeftPointReaderDeltaMin
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (source : ReedMullerDomainProfile) (k : ℕ)
    (hsource_fieldCard : source.fieldCard = Fintype.card F) :
    PCP.MRLowDegree.mrTheorem21DeltaLowerBound F F source.dimension
        source.decodingDegree ≤
      rmLeftPointReaderDeltaMin source k := by
  have hFpos : (0 : ℝ) < (source.fieldCard : ℝ) := by
    have : 1 < source.fieldCard := source.one_lt_fieldCard
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_of_lt this)
  have hbranch :
      PCP.MRLowDegree.mrTheorem21DeltaLowerBound F F source.dimension
          source.decodingDegree =
        (source.dimension : ℝ) *
          (8 * Real.rpow ((1 : ℝ) / (source.fieldCard : ℝ)) (1 / 8) +
            4 * Real.rpow
              (((source.dimension * source.decodingDegree : ℕ) : ℝ) /
                (source.fieldCard : ℝ)) (1 / 4)) := by
    unfold PCP.MRLowDegree.mrTheorem21DeltaLowerBound
    have hcardF : (Fintype.card F : ℝ) = (source.fieldCard : ℝ) := by
      rw [hsource_fieldCard]
    have he : PCP.MRLowDegree.mrEighthRoot (1 / (Fintype.card F : ℝ)) =
        Real.rpow ((1 : ℝ) / (source.fieldCard : ℝ)) (1 / 8) := by
      rw [hcardF, mrEighthRoot_eq_rpow (by positivity)]
    have hmd_nonneg :
        (0 : ℝ) ≤ ((source.dimension : ℝ) *
          ((source.decodingDegree : ℝ) / (Fintype.card F : ℝ))) := by positivity
    have hf : PCP.MRLowDegree.mrFourthRoot
          ((source.dimension : ℝ) *
            ((source.decodingDegree : ℝ) / (Fintype.card F : ℝ))) =
        Real.rpow
          (((source.dimension * source.decodingDegree : ℕ) : ℝ) /
            (source.fieldCard : ℝ)) (1 / 4) := by
      rw [mrFourthRoot_eq_rpow hmd_nonneg]
      congr 1
      push_cast
      rw [hcardF]
      ring
    rw [he, hf]
  rw [hbranch]
  exact le_max_right _ _

/-- The same domination for the paper's form `mrTheorem21DeltaLowerBoundPaper` of the threshold,
which is at most the conservative one; a corollary of
`mrTheorem21DeltaLowerBound_le_rmLeftPointReaderDeltaMin`. -/
theorem mrTheorem21DeltaLowerBoundPaper_le_rmLeftPointReaderDeltaMin
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (source : ReedMullerDomainProfile) (k : ℕ)
    (hsource_fieldCard : source.fieldCard = Fintype.card F) :
    PCP.MRLowDegree.mrTheorem21DeltaLowerBoundPaper F F source.dimension
        source.decodingDegree ≤
      rmLeftPointReaderDeltaMin source k :=
  le_trans PCP.MRLowDegree.mrTheorem21DeltaLowerBoundPaper_le
    (mrTheorem21DeltaLowerBound_le_rmLeftPointReaderDeltaMin source k
      hsource_fieldCard)

/--
**δ-domination for the conservative threshold (balanced `K ⊆ F` reader).**

The conservative (coefficients `8`, `4`) MR Theorem 21 lower bound over the
subfield pair `K ⊆ F` equals the second `max` branch of `rmLeftReaderDeltaMin`
evaluated at `subfieldCard = |K|` (same coefficients), hence is `≤` that threshold.
-/
theorem mrTheorem21DeltaLowerBound_le_rmLeftReaderDeltaMin
    {K F : Type} [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] [DecidableEq F]
    (source : ReedMullerDomainProfile) (k : ℕ)
    (hsource_fieldCard : source.fieldCard = Fintype.card F) :
    PCP.MRLowDegree.mrTheorem21DeltaLowerBound K F source.dimension
        source.decodingDegree ≤
      rmLeftReaderDeltaMin source (Fintype.card K) k := by
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hFpos : (0 : ℝ) < (source.fieldCard : ℝ) := by
    have : 1 < source.fieldCard := source.one_lt_fieldCard
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_of_lt this)
  have hbranch :
      PCP.MRLowDegree.mrTheorem21DeltaLowerBound K F source.dimension
          source.decodingDegree =
        (source.dimension : ℝ) *
          (8 * Real.rpow ((1 : ℝ) / (Fintype.card K : ℝ)) (1 / 8) +
            4 * Real.rpow
              (((source.dimension * source.decodingDegree : ℕ) : ℝ) /
                (source.fieldCard : ℝ)) (1 / 4)) := by
    unfold PCP.MRLowDegree.mrTheorem21DeltaLowerBound
    have hcardF : (Fintype.card F : ℝ) = (source.fieldCard : ℝ) := by
      rw [hsource_fieldCard]
    have he : PCP.MRLowDegree.mrEighthRoot (1 / (Fintype.card K : ℝ)) =
        Real.rpow ((1 : ℝ) / (Fintype.card K : ℝ)) (1 / 8) := by
      rw [mrEighthRoot_eq_rpow (by positivity)]
    have hmd_nonneg :
        (0 : ℝ) ≤ ((source.dimension : ℝ) *
          ((source.decodingDegree : ℝ) / (Fintype.card F : ℝ))) := by positivity
    have hf : PCP.MRLowDegree.mrFourthRoot
          ((source.dimension : ℝ) *
            ((source.decodingDegree : ℝ) / (Fintype.card F : ℝ))) =
        Real.rpow
          (((source.dimension * source.decodingDegree : ℕ) : ℝ) /
            (source.fieldCard : ℝ)) (1 / 4) := by
      rw [mrFourthRoot_eq_rpow hmd_nonneg]
      congr 1
      push_cast
      rw [hcardF]
      ring
    rw [he, hf]
  rw [hbranch]
  exact le_max_right _ _

/-- The same domination for the paper's form `mrTheorem21DeltaLowerBoundPaper` of the threshold,
which is at most the conservative one; a corollary of
`mrTheorem21DeltaLowerBound_le_rmLeftReaderDeltaMin`. -/
theorem mrTheorem21DeltaLowerBoundPaper_le_rmLeftReaderDeltaMin
    {K F : Type} [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] [DecidableEq F]
    (source : ReedMullerDomainProfile) (k : ℕ)
    (hsource_fieldCard : source.fieldCard = Fintype.card F) :
    PCP.MRLowDegree.mrTheorem21DeltaLowerBoundPaper K F source.dimension
        source.decodingDegree ≤
      rmLeftReaderDeltaMin source (Fintype.card K) k :=
  le_trans PCP.MRLowDegree.mrTheorem21DeltaLowerBoundPaper_le
    (mrTheorem21DeltaLowerBound_le_rmLeftReaderDeltaMin source k
      hsource_fieldCard)

/-! ## Low-degree-test regime data for Section 10 -/

/--
The canonical soundness constant for the exact §10 RM-LPR/RM-LR list-decoding clause:
Theorem 18 contributes `mrTheorem21ErrorConstant · δ`, and Proposition 10.0.2 contributes
`4 · δ`.
-/
def section10ExactSoundnessConstant : ℝ :=
  PCP.MRLowDegree.mrTheorem21ErrorConstant + 4

theorem section10ExactSoundnessConstant_pos : 0 < section10ExactSoundnessConstant := by
  have hmr := PCP.MRLowDegree.mrTheorem21ErrorConstant_pos
  dsimp [section10ExactSoundnessConstant]
  linarith

/--
The regime conditions of the low-degree test (MR Theorem 21 / Theorem 18) needed by the
exact §10 reader.

The Schwartz-Zippel mismatch constant is fixed to `4`, the soundness constant to
`mrTheorem21ErrorConstant + 4`, and the source profile equalities are supplied by the
concrete Reed-Muller realization.  What remains are the regime conditions of the
low-degree test.
-/
structure Section10ExactMR21Regime
    (F : Type) [Field F] [Fintype F] [DecidableEq F] [Fintype Fˣ]
    (source : ReedMullerDomainProfile) (k : ℕ) where
  /-- MR21 regime: `m ≥ 3`. -/
  hm3 : 3 ≤ source.dimension
  /-- MR21 regime: decoding degree `≥ 1`. -/
  hd0 : 1 ≤ source.decodingDegree
  /-- Field-cardinality floor (`2^48`).  This feeds the Schwartz–Zippel mismatch absorber, not
  the low-degree test. -/
  hK : 281474976710656 ≤ Fintype.card F
  /-- MR21 regime: field-regularity floor. -/
  hFreg : 1048576 * source.dimension * source.decodingDegree ≤ Fintype.card F
  /-- MR21 regime: patched-stability inheritance. -/
  hPatchedStable : Theorem18PatchedStable F F source.decodingDegree
  /-- MR21 regime: quartic field budget. -/
  hfield :
    PCP.MRLowDegree.formalMR21QuarticFieldBudget F F source.dimension source.decodingDegree
  /-- The §10 threshold dominates the MR21 lower bound on the admissible range. -/
  hδ_dominates :
    ∀ δ : ℝ, rmLeftPointReaderDeltaMin source k ≤ δ →
      PCP.MRLowDegree.mrTheorem21DeltaLowerBound F F source.dimension source.decodingDegree ≤ δ

/-- Build the exact §10 per-tuple list-decoding data from the MR21 regime conditions. -/
def section10ListDecodingData_of_exactMR21Regime
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Fˣ]
    {k N d : ℕ}
    (source : ReedMullerDomainProfile)
    (hkdd' : (k + 1) * d ≤ source.decodingDegree)
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin source.dimension → F))
    (hsource_fieldCard : source.fieldCard = Fintype.card F)
    (regime : Section10ExactMR21Regime F source k) :
    Section10ListDecodingData
      (F := F) (m := source.dimension) (k := k) (N := N)
      d source.decodingDegree hkdd' scalars hscalars tuple source
      section10ExactSoundnessConstant where
  mismatchConstant := 4
  hm3 := regime.hm3
  hd0 := regime.hd0
  hK := regime.hK
  hFreg := regime.hFreg
  hPatchedStable := regime.hPatchedStable
  hfield := regime.hfield
  hδ_dominates := regime.hδ_dominates
  hsound := by simp [section10ExactSoundnessConstant]
  hsource_fieldCard := hsource_fieldCard
  hsource_decodingDegree := rfl
  hmismatchConstant := by norm_num

/-- Exact MR21 data sufficient to build `Lemma81RMLPRListDecodingData`. -/
structure Lemma81RMLPRExactMR21Data
    (input : Lemma81RMLPRConstructionInput)
    (realization : Lemma81RMLPRDomainRealization input) where
  /-- The RM-LPR input tuple family is nonempty. -/
  tupleCount_pos : 0 < input.tupleCount
  /-- The interpolation nodes `q₀,…,q_k`. -/
  scalars : Fin (input.tupleArity + 1) → realization.F
  scalars_injective : Function.Injective scalars
  /-- The MR21/Theorem-18 regime conditions for the source profile. -/
  regime :
    letI := realization.fieldF
    letI := realization.fintypeF
    letI := realization.decEqF
    Section10ExactMR21Regime realization.F input.source input.tupleArity

/-- Materialize the Lemma 8.1 list-decoding data from exact MR21 regime data. -/
def lemma81RMLPRListDecodingData_of_exactMR21
    (input : Lemma81RMLPRConstructionInput)
    (realization : Lemma81RMLPRDomainRealization input)
    (data : Lemma81RMLPRExactMR21Data input realization) :
    Lemma81RMLPRListDecodingData input realization where
  tupleCount_pos := data.tupleCount_pos
  scalars := data.scalars
  scalars_injective := data.scalars_injective
  soundnessConstant := section10ExactSoundnessConstant
  soundnessConstant_pos := section10ExactSoundnessConstant_pos
  listDecodingData := by
    intro tuple
    letI := realization.fieldF
    letI := realization.fintypeF
    letI := realization.decEqF
    exact
      section10ListDecodingData_of_exactMR21Regime
        (F := realization.F) (k := input.tupleArity) (N := input.tupleCount)
        (d := input.source.encodingDegree) input.source input.decodingDegree_condition
        data.scalars data.scalars_injective tuple realization.fieldCard_eq.symm data.regime

/-- Exact MR21 data sufficient to build the Lemma 8.2 exact-reader list-decoding data. -/
structure Lemma82RMLRExactMR21Data
    (input : Lemma82RMLRConstructionInput)
    (realization : Lemma82RMLRDomainRealization input) where
  /-- The RM-LR input tuple family is nonempty. -/
  tupleCount_pos : 0 < input.tupleCount
  /-- The interpolation nodes `q₀,…,q_k`. -/
  scalars : Fin (input.tupleArity + 1) → realization.F
  scalars_injective : Function.Injective scalars
  /-- The exact-reader MR21 conditions.  This is the non-balanced `K = F` §10 reader. -/
  regime :
    letI := realization.fieldF
    letI := realization.fintypeF
    letI := realization.decEqF
    Section10ExactMR21Regime realization.F input.source input.tupleArity

/-- Materialize the Lemma 8.2 exact-reader list-decoding data from MR21 regime data. -/
def lemma82RMLRListDecodingData_of_exactMR21
    (input : Lemma82RMLRConstructionInput)
    (realization : Lemma82RMLRDomainRealization input)
    (data : Lemma82RMLRExactMR21Data input realization) :
    Lemma82RMLRListDecodingData input realization where
  tupleCount_pos := data.tupleCount_pos
  scalars := data.scalars
  scalars_injective := data.scalars_injective
  soundnessConstant := section10ExactSoundnessConstant
  soundnessConstant_pos := section10ExactSoundnessConstant_pos
  listDecodingData := by
    intro tuple
    letI := realization.fieldF
    letI := realization.fintypeF
    letI := realization.decEqF
    exact
      section10ListDecodingData_of_exactMR21Regime
        (F := realization.F) (k := input.tupleArity) (N := input.tupleCount)
        (d := input.source.encodingDegree) input.source input.decodingDegree_condition
        data.scalars data.scalars_injective tuple realization.fieldCard_eq.symm data.regime

/--
The canonical soundness constant for the balanced Construction-2 reader.  The three
terms are respectively Theorem 18, Proposition 10.1.2/10.0.2 mismatch, and the
balanced-curve additive marginal error.
-/
def section10BalancedSoundnessConstant (balanceConstant : ℝ) : ℝ :=
  PCP.MRLowDegree.mrTheorem21ErrorConstant + 4 + balanceConstant

theorem section10BalancedSoundnessConstant_pos {balanceConstant : ℝ}
    (hbalance_nonneg : 0 ≤ balanceConstant) :
    0 < section10BalancedSoundnessConstant balanceConstant := by
  have hmr := PCP.MRLowDegree.mrTheorem21ErrorConstant_pos
  dsimp [section10BalancedSoundnessConstant]
  linarith

/--
The MR21/Theorem-18 regime conditions needed by the balanced Construction-2 reader.

Compared with `Section10ExactMR21Regime`, this is over the subfield pair
`K ⊆ F` and includes the explicit balanced-curve absorption
`ε ≤ balanceConstant · δ`.
-/
structure Section10BalancedMR21Regime
    (K F : Type) [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
    (source : ReedMullerDomainProfile) (k : ℕ) (ε : ℝ) where
  /-- The absorbed constant for the balanced-curve additive error. -/
  balanceConstant : ℝ
  balanceConstant_nonneg : 0 ≤ balanceConstant
  /-- MR21 regime: `m ≥ 3`. -/
  hm3 : 3 ≤ source.dimension
  /-- MR21 regime: decoding degree `≥ 1`. -/
  hd0 : 1 ≤ source.decodingDegree
  /-- Subfield-cardinality floor (`2^48`).  This feeds the
  ambient `2^48` floor and the balanced Schwartz–Zippel mismatch absorber. -/
  hK : 281474976710656 ≤ Fintype.card K
  /-- MR21 regime: ambient-field regularity floor. -/
  hFreg : 1048576 * source.dimension * source.decodingDegree ≤ Fintype.card F
  /-- MR21 regime: manifold-degree budget for the `K,F` pair. -/
  hMD : (Fintype.card F) ^ 2 < 8 * Fintype.card K * source.decodingDegree ^ 2
  /-- MR21 regime: patched-stability inheritance. -/
  hPatchedStable : Theorem18PatchedStable K F source.decodingDegree
  /-- MR21 regime: quartic field budget. -/
  hfield :
    PCP.MRLowDegree.formalMR21QuarticFieldBudget K F source.dimension source.decodingDegree
  /-- The balanced §10 threshold dominates the MR21 lower bound on the admissible range. -/
  hδ_dominates :
    ∀ δ : ℝ, rmLeftReaderDeltaMin source (Fintype.card K) k ≤ δ →
      PCP.MRLowDegree.mrTheorem21DeltaLowerBound K F source.dimension source.decodingDegree ≤ δ
  /-- The balanced-curve additive error is absorbed into the displayed `δ` budget. -/
  hbalance_absorb :
    ∀ {δ : ℝ}, rmLeftReaderDeltaMin source (Fintype.card K) k ≤ δ →
      ε ≤ balanceConstant * δ

/-- Build the balanced §10 list-decoding data from the MR21/balancing regime conditions. -/
def section10BalancedListDecodingData_of_mr21Regime
    {K F : Type} [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
    {k d : ℕ} {ε : ℝ}
    (source : ReedMullerDomainProfile)
    (hkdd' : (k + 1) * d ≤ source.decodingDegree)
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (hsource_fieldCard : source.fieldCard = Fintype.card F)
    (regime : Section10BalancedMR21Regime K F source k ε) :
    Section10BalancedListDecodingData
      (K := K) (F := F) (m := source.dimension) (k := k)
      d source.decodingDegree hkdd' scalars hscalars source
      (section10BalancedSoundnessConstant regime.balanceConstant) ε where
  mismatchConstant := 4
  balanceConstant := regime.balanceConstant
  hm3 := regime.hm3
  hd0 := regime.hd0
  hK := regime.hK
  hFreg := regime.hFreg
  hMD := regime.hMD
  hPatchedStable := regime.hPatchedStable
  hfield := regime.hfield
  hδ_dominates := regime.hδ_dominates
  hbalance_absorb := regime.hbalance_absorb
  hsound := by simp [section10BalancedSoundnessConstant]
  hsource_fieldCard := hsource_fieldCard
  hsource_decodingDegree := rfl
  hmismatchConstant := by norm_num
  hbalanceConstant_nonneg := regime.balanceConstant_nonneg

/--
Balanced max-degree Lemma 8.2 data.

The curve-count inequality is the formal form of Lemma 10.1's choice
`C ≥ |F|^m / (ε² N)`, with the curve multiplicity `C` as a field.
-/
structure Lemma82BalancedMaxDegreeMR21Data
    (input : Lemma82RMLRConstructionInput)
    (realization : Lemma82RMLRDomainRealization input) where
  /-- The RM-LR input tuple family is nonempty. -/
  tupleCount_pos : 0 < input.tupleCount
  /-- The interpolation nodes `q₀,…,q_k`. -/
  scalars : Fin (input.tupleArity + 1) → realization.F
  scalars_injective : Function.Injective scalars
  /-- Balanced-curve marginal error. -/
  ε : ℝ
  ε_pos : 0 < ε
  ε_le_one : ε ≤ 1
  /-- The balanced-curve multiplicity `C` (Lemma 10.1's number of curves per tuple).
  The paper chooses `C = ⌈|F|^m/(ε² N)⌉`; the construction only needs `0 < C` and
  the two curve-count inequalities below. -/
  curveMultiplicity : ℕ
  curveMultiplicity_pos : 0 < curveMultiplicity
  /-- Lemma 10.1 curve-count lower condition: `|F|^m/ε² ≤ N·C`. -/
  curveCount :
    letI := realization.fieldF
    letI := realization.fintypeF
    ((Fintype.card (Fin input.source.dimension → realization.F) : ℕ) : ℝ) /
        ε ^ (2 : ℕ) ≤
      ((input.tupleCount * curveMultiplicity : ℕ) : ℝ)
  /-- Lemma 10.1 curve-count upper condition: `N·C ≤ N + |F|^(m+2)` (the graph-size
  control coming from `C = ⌈|F|^m/(ε² N)⌉` with `ε = 1/|F|`). -/
  curveCount_upper :
    letI := realization.fieldF
    letI := realization.fintypeF
    input.tupleCount * curveMultiplicity ≤
      input.tupleCount + Fintype.card realization.F ^ (input.source.dimension + 2)
  /-- The balanced MR21/Theorem-18 regime conditions. -/
  regime :
    letI := realization.fieldK
    letI := realization.fieldF
    letI := realization.algebraKF
    letI := realization.fintypeK
    letI := realization.fintypeF
    letI := realization.decEqF
    Section10BalancedMR21Regime realization.K realization.F input.source input.tupleArity ε

/--
**Balanced Lemma 8.2 data from the low-degree-test regime.**

Assembles the balanced max-degree Lemma 8.2 record `Lemma82BalancedMaxDegreeMR21Data`
from the balanced regime of the low-degree test
(`Section10BalancedMR21Regime`, the `𝕂 ⊊ 𝔽` regime that
`theorem18_exists_candidates_for_all_oracles` uses via
`section10_balancedListDecodingClause_of_theorem18`) together with the balanced-curve
nodes and the Lemma 10.1 curve-count inequality.  The §9.5 construction therefore needs only
the regime conditions of the low-degree test (an external theorem, Theorem 18) and the
balanced-curve count, not the full record.
-/
@[reducible] def lemma82BalancedMaxDegreeMR21Data_of_balancedRegime
    (input : Lemma82RMLRConstructionInput)
    (realization : Lemma82RMLRDomainRealization input)
    (tupleCount_pos : 0 < input.tupleCount)
    (scalars :
      letI := realization.fieldF
      Fin (input.tupleArity + 1) → realization.F)
    (scalars_injective : Function.Injective scalars)
    (ε : ℝ) (ε_pos : 0 < ε) (ε_le_one : ε ≤ 1)
    (curveMultiplicity : ℕ) (curveMultiplicity_pos : 0 < curveMultiplicity)
    (curveCount :
      letI := realization.fieldF
      letI := realization.fintypeF
      ((Fintype.card (Fin input.source.dimension → realization.F) : ℕ) : ℝ) /
          ε ^ (2 : ℕ) ≤
        ((input.tupleCount * curveMultiplicity : ℕ) : ℝ))
    (curveCount_upper :
      letI := realization.fieldF
      letI := realization.fintypeF
      input.tupleCount * curveMultiplicity ≤
        input.tupleCount + Fintype.card realization.F ^ (input.source.dimension + 2))
    (regime :
      letI := realization.fieldK
      letI := realization.fieldF
      letI := realization.algebraKF
      letI := realization.fintypeK
      letI := realization.fintypeF
      letI := realization.decEqF
      Section10BalancedMR21Regime realization.K realization.F input.source input.tupleArity ε) :
    Lemma82BalancedMaxDegreeMR21Data input realization where
  tupleCount_pos := tupleCount_pos
  scalars := scalars
  scalars_injective := scalars_injective
  ε := ε
  ε_pos := ε_pos
  ε_le_one := ε_le_one
  curveMultiplicity := curveMultiplicity
  curveMultiplicity_pos := curveMultiplicity_pos
  curveCount := curveCount
  curveCount_upper := curveCount_upper
  regime := regime

/--
The balanced max-degree Lemma 8.2 output from MR21 regime data and
the balanced-curve count inequality.
-/
theorem lemma82BalancedMaxDegreeOutput_of_mr21Regime
    (input : Lemma82RMLRConstructionInput)
    (realization : Lemma82RMLRDomainRealization input)
    (data : Lemma82BalancedMaxDegreeMR21Data input realization) :
    Nonempty (Σ out : Lemma82MaxDegreeRMLRConstructionOutput input,
      MaxDegreeRMLeftReaderConstructionAlgorithm.UniformEdgeStructure out.algorithm) := by
  classical
  let := realization.fieldK
  let := realization.fieldF
  let := realization.algebraKF
  let := realization.fintypeK
  let := realization.fintypeF
  let := realization.decEqF
  have hk_card : input.tupleArity < Fintype.card realization.F := by
    rw [realization.fieldCard_eq]
    exact input.tupleArity_lt_fieldCard
  obtain ⟨choice⟩ :=
    exists_section10BalancedCurveChoice
      (F := realization.F) (m := input.source.dimension) (k := input.tupleArity)
      (N := input.tupleCount)
      (C := data.curveMultiplicity)
      data.scalars data.scalars_injective hk_card data.ε_pos data.ε_le_one data.curveCount
  let balancedData :=
    section10BalancedListDecodingData_of_mr21Regime
      (K := realization.K) (F := realization.F) (k := input.tupleArity)
      (d := input.source.encodingDegree) (ε := data.ε)
      input.source input.decodingDegree_condition data.scalars data.scalars_injective
      realization.fieldCard_eq.symm data.regime
  exact
    ⟨section10_lemma82BalancedMaxDegreeOutput input
      (K := realization.K) (F := realization.F)
      realization.subfieldCard_eq realization.fieldCard_eq realization.sourceDomain_eq
      data.scalars data.scalars_injective
      (section10BalancedSoundnessConstant data.regime.balanceConstant)
      (section10BalancedSoundnessConstant_pos data.regime.balanceConstant_nonneg)
      data.tupleCount_pos data.curveMultiplicity_pos data.curveCount_upper
      (ldData := balancedData) (choice := choice)⟩

/--
Concrete source-domain data for Lemma 8.3.

The Had-LR construction starts from the Hadamard domain
`D = ⟨F^m, F, Had, Had⟩`.
-/
structure Lemma83HadLRDomainRealization
    (input : Lemma83HadLRConstructionInput) where
  F : Type
  [fieldF : Field F]
  [fintypeF : Fintype F]
  [decEqF : DecidableEq F]
  fieldCard_eq : Fintype.card F = input.source.fieldCard
  sourceDomain_eq :
    input.sourceDomain = hadamardFunctionDomain F input.source.dimension

/-! ## Realizations for the assembled Section 9 inputs -/

/--
Concrete source-domain data for Lemma 9.1.

Lemma 9.1 starts from a Reed-Muller domain over a field `F`, with the
subfield sampler over `K ⊆ F`; it is not a theorem about an arbitrary opaque
`FunctionDomain`.
-/
structure Lemma91OuterRMRRDomainRealization
    {c₀ : ℕ} {profile : RightDegreeReductionProfile}
    (input : Lemma91OuterRMRRConstructionInput c₀ profile) where
  K : Type
  F : Type
  [fieldK : Field K]
  [fieldF : Field F]
  [algebraKF : Algebra K F]
  [fintypeK : Fintype K]
  [fintypeF : Fintype F]
  [decEqF : DecidableEq F]
  subfieldCard_eq : Fintype.card K = input.subfieldCard
  fieldCard_eq : Fintype.card F = input.source.fieldCard
  sourceDomain_eq :
    input.sourceDomain =
      reedMullerFunctionDomain F input.source.dimension input.source.encodingDegree
        input.source.decodingDegree input.source.encodingDegree_le_decodingDegree

/--
Concrete source-domain data for Lemma 9.2.

The point-reader variant uses the base field itself in place of the subfield
parameter, but the source domain is still the concrete Reed-Muller domain.
-/
structure Lemma92InnerRMRPRDomainRealization
    {c₀ : ℕ} {profile : RightDegreeReductionProfile}
    (input : Lemma92InnerRMRPRConstructionInput c₀ profile) where
  F : Type
  [fieldF : Field F]
  [fintypeF : Fintype F]
  [decEqF : DecidableEq F]
  fieldCard_eq : Fintype.card F = input.source.fieldCard
  sourceDomain_eq :
    input.sourceDomain =
      reedMullerFunctionDomain F input.source.dimension input.source.encodingDegree
        input.source.decodingDegree input.source.encodingDegree_le_decodingDegree

/--
Concrete source-domain data for Lemma 9.4.

The first step of Lemma 9.4 applies the Had-LR construction to the associated
Hadamard domain over the subfield `L`; Lemma 8.7 then relabels this reader as
an `RM ⋄ Had` reader through the paper's natural encoded-domain identification.
-/
structure Lemma94InputProfiledDomainRealization
    {profile : RightDegreeReductionProfile}
    (input : Lemma94InputProfiled profile) where
  L : Type
  [fieldL : Field L]
  [fintypeL : Fintype L]
  [decEqL : DecidableEq L]
  fieldCard_eq : Fintype.card L = input.source.subfieldCard
  sourceDomain_eq :
    input.sourceDomain =
      hadamardFunctionDomain L (rmHadAssociatedHadamardDimension input.source)

/-! ## §9.6 parameterized realizations

The §9.6 parameter layer (Corollary 17) selects a prime power `p^k` for the
Reed-Muller field cardinality.  The construction lemmas 9.1/9.2 require their
`sourceDomain` to be realized by a concrete finite field of that cardinality.
This block builds that realization for any explicitly supplied prime-power
decomposition `(p, k)`, generalizing the `GaloisField 11 8` example
`lemma91Input_realized_inhabited`.

The constructions use the canonical
`reedMullerFunctionDomain (GaloisField p k) …`, so that `sourceDomain_eq := rfl`,
and prove the cardinality equalities from `GaloisField.card`.  No
soundness data is carried; the input side conditions, which the §9.6 selection
(Corollary 17) provides, are parameters. -/

/-- The `GaloisField p k` cardinality recipe, generalizing `lemma91WitnessField_card`:
under `Fact (Nat.Prime p)` and `k ≠ 0`, `Fintype.card (GaloisField p k) = p ^ k`. -/
theorem galoisField_fintype_card (p k : ℕ) [Fact (Nat.Prime p)] (hk : k ≠ 0)
    [Fintype (GaloisField p k)] :
    Fintype.card (GaloisField p k) = p ^ k := by
  have hcard : Nat.card (GaloisField p k) = p ^ k := GaloisField.card p k hk
  rwa [Nat.card_eq_fintype_card] at hcard

/--
**§9.6 outer realization (Lemma 9.1).**

Given a §9.6-selected prime-power decomposition `(p, k)` (`Nat.Prime p`, `k ≠ 0`)
and a `ReedMullerDomainProfile source` with `source.fieldCard = p ^ k`, together
with the Lemma 9.1 input side conditions (which the §9.6 selection provides),
this builds the concrete field `F := GaloisField p k`, the
canonical Reed-Muller source domain over `F`, and the matching
`Lemma91OuterRMRRDomainRealization`.

The subfield is taken to be `F` itself (`subfieldCard := source.fieldCard`,
`K := F`), so the subfield sampler runs over the full field.  `sourceDomain_eq := rfl` by
construction, and both card equalities reduce to `galoisField_fintype_card`.
-/
def section96OuterRMRRRealization
    (c₀ : ℕ) (profile : RightDegreeReductionProfile)
    (p k : ℕ) (hp : Nat.Prime p) (hk : k ≠ 0)
    (source : ReedMullerDomainProfile)
    (hcard : source.fieldCard = p ^ k)
    (tupleArity tupleCount Delta : ℕ)
    (dimension_gt_four : 4 < source.dimension)
    (one_le_tupleArity : 1 ≤ tupleArity)
    (Delta_pos : 0 < Delta)
    (tupleArity_le_half_fieldCard : tupleArity ≤ source.fieldCard / 2)
    (decoding_condition :
      (source.decodingDegree : ℝ) ≥
        (c₀ : ℝ) * (((tupleArity + 1) * source.encodingDegree : ℕ) : ℝ) *
          PCP.logNatSize ((tupleArity + 1) * source.encodingDegree))
    (encodingDegree_gap :
      (tupleArity + 1) * source.encodingDegree ≤ source.decodingDegree)
    (powerReduction_gap :
      powerReductionTargetDimension
          { fieldCard := source.fieldCard, dimension := 4
            encodingDegree := (tupleArity + 1) * source.encodingDegree
            decodingDegree := source.decodingDegree
            one_lt_fieldCard := source.one_lt_fieldCard
            encodingDegree_pos :=
              Nat.mul_pos (Nat.succ_pos _) source.encodingDegree_pos
            encodingDegree_le_decodingDegree := encodingDegree_gap
            decodingDegree_lt_fieldCard := source.decodingDegree_lt_fieldCard } *
        ((tupleArity + 1) * source.encodingDegree) ≤
          source.decodingDegree)
    (c0_dimension_bound :
      ((4 * Nat.clog 2 ((tupleArity + 1) * source.encodingDegree + 1) : ℕ) : ℝ) ≤
        (c₀ : ℝ) *
          PCP.logNatSize ((tupleArity + 1) * source.encodingDegree))
    (deltaMin_lt_one :
      rmLeftReaderDeltaMin source source.fieldCard tupleArity < 1)
    (reduced_deltaMin_lt_one :
      rightDegreeReductionDeltaMin profile Delta
        (rmLeftReaderDeltaMin source source.fieldCard tupleArity) < 1) :
    Σ input : Lemma91OuterRMRRConstructionInput c₀ profile,
      Lemma91OuterRMRRDomainRealization input := by
  classical
  have : Fact (Nat.Prime p) := ⟨hp⟩
  letI F : Type := GaloisField p k
  letI : Fintype F := Fintype.ofFinite F
  let : DecidableEq F := Classical.decEq F
  have hFcard : Fintype.card F = source.fieldCard := by
    rw [hcard]; exact galoisField_fintype_card p k hk
  let input : Lemma91OuterRMRRConstructionInput c₀ profile :=
    { sourceDomain :=
        reedMullerFunctionDomain F source.dimension source.encodingDegree
          source.decodingDegree source.encodingDegree_le_decodingDegree
      source := source
      subfieldCard := source.fieldCard
      tupleArity := tupleArity
      tupleCount := tupleCount
      Delta := Delta
      one_lt_subfieldCard := source.one_lt_fieldCard
      subfieldCard_le_fieldCard := le_refl _
      dimension_gt_four := dimension_gt_four
      one_le_tupleArity := one_le_tupleArity
      Delta_pos := Delta_pos
      tupleArity_le_half_fieldCard := tupleArity_le_half_fieldCard
      decoding_condition := decoding_condition
      encodingDegree_gap := encodingDegree_gap
      powerReduction_gap := powerReduction_gap
      c0_dimension_bound := c0_dimension_bound
      deltaMin_lt_one := deltaMin_lt_one
      reduced_deltaMin_lt_one := reduced_deltaMin_lt_one }
  exact
    ⟨input,
      { K := F
        F := F
        fieldK := inferInstance
        fieldF := inferInstance
        algebraKF := inferInstance
        fintypeK := inferInstance
        fintypeF := inferInstance
        decEqF := inferInstance
        subfieldCard_eq := hFcard
        fieldCard_eq := hFcard
        sourceDomain_eq := rfl }⟩

/--
**§9.6 outer realization with a proper subfield tower `𝕂 ⊊ 𝔽` (Lemma 9.1, balanced
regime, Corollary 17).**

The balanced counterpart of `section96OuterRMRRRealization`.  Instead of `K := F`
(`subfieldCard := source.fieldCard`), this uses the finite-field
subfield tower `ZMod p ⊆ 𝕂 ⊊ 𝔽` carried by a `FiniteFieldTower p a b` (the
splitting-field embedding from `nonempty_finiteFieldTower`), so the
produced `Lemma91OuterRMRRDomainRealization` has `K = tower.K`, `F = tower.F`,
`subfieldCard := tower.K`'s card `= p ^ a`, and `algebraKF := tower.algebraKF` the
`𝕂 ↪ 𝔽` embedding.

The `δ_min` threshold input (`deltaMin_lt_one` / `reduced_deltaMin_lt_one`) is stated at
the subfield card `p ^ a = |𝕂|` (the `(1/|𝕂|)^{Ω(1)}` term of Corollary 17),
matching `Lemma91OuterRMRRConstructionInput.subfieldCard`, not at `|𝔽|`.  The §9.6 selector
makes `|𝕂| = p ^ a` large (with `a < b`) so the balanced error term is below `ε`, while
`𝕂 ⊊ 𝔽` is the strict containment the balanced §8.2 clause uses.

The source domain is the canonical `reedMullerFunctionDomain tower.F …`, so
`sourceDomain_eq := rfl`, and the two card equalities come from `tower.cardK` / `tower.cardF`.
-/
def section96OuterRMRRRealization_subfield
    (c₀ : ℕ) (profile : RightDegreeReductionProfile)
    (p a b : ℕ) [Fact (Nat.Prime p)]
    (tower : FiniteFieldTower p a b)
    (source : ReedMullerDomainProfile)
    (hcard : source.fieldCard = p ^ b)
    (tupleArity tupleCount Delta : ℕ)
    (dimension_gt_four : 4 < source.dimension)
    (one_le_tupleArity : 1 ≤ tupleArity)
    (Delta_pos : 0 < Delta)
    (tupleArity_le_half_fieldCard : tupleArity ≤ source.fieldCard / 2)
    (subfieldCard_le_fieldCard : p ^ a ≤ source.fieldCard)
    (one_lt_subfieldCard : 1 < p ^ a)
    (decoding_condition :
      (source.decodingDegree : ℝ) ≥
        (c₀ : ℝ) * (((tupleArity + 1) * source.encodingDegree : ℕ) : ℝ) *
          PCP.logNatSize ((tupleArity + 1) * source.encodingDegree))
    (encodingDegree_gap :
      (tupleArity + 1) * source.encodingDegree ≤ source.decodingDegree)
    (powerReduction_gap :
      powerReductionTargetDimension
          { fieldCard := source.fieldCard, dimension := 4
            encodingDegree := (tupleArity + 1) * source.encodingDegree
            decodingDegree := source.decodingDegree
            one_lt_fieldCard := source.one_lt_fieldCard
            encodingDegree_pos :=
              Nat.mul_pos (Nat.succ_pos _) source.encodingDegree_pos
            encodingDegree_le_decodingDegree := encodingDegree_gap
            decodingDegree_lt_fieldCard := source.decodingDegree_lt_fieldCard } *
        ((tupleArity + 1) * source.encodingDegree) ≤
          source.decodingDegree)
    (c0_dimension_bound :
      ((4 * Nat.clog 2 ((tupleArity + 1) * source.encodingDegree + 1) : ℕ) : ℝ) ≤
        (c₀ : ℝ) *
          PCP.logNatSize ((tupleArity + 1) * source.encodingDegree))
    (deltaMin_lt_one :
      rmLeftReaderDeltaMin source (p ^ a) tupleArity < 1)
    (reduced_deltaMin_lt_one :
      rightDegreeReductionDeltaMin profile Delta
        (rmLeftReaderDeltaMin source (p ^ a) tupleArity) < 1) :
    Σ input : Lemma91OuterRMRRConstructionInput c₀ profile,
      Lemma91OuterRMRRDomainRealization input := by
  classical
  have hKcard : Fintype.card tower.K = p ^ a := tower.cardK
  have hFcard : Fintype.card tower.F = source.fieldCard := by
    rw [tower.cardF, hcard]
  let input : Lemma91OuterRMRRConstructionInput c₀ profile :=
    { sourceDomain :=
        reedMullerFunctionDomain tower.F source.dimension source.encodingDegree
          source.decodingDegree source.encodingDegree_le_decodingDegree
      source := source
      subfieldCard := p ^ a
      tupleArity := tupleArity
      tupleCount := tupleCount
      Delta := Delta
      one_lt_subfieldCard := one_lt_subfieldCard
      subfieldCard_le_fieldCard := subfieldCard_le_fieldCard
      dimension_gt_four := dimension_gt_four
      one_le_tupleArity := one_le_tupleArity
      Delta_pos := Delta_pos
      tupleArity_le_half_fieldCard := tupleArity_le_half_fieldCard
      decoding_condition := decoding_condition
      encodingDegree_gap := encodingDegree_gap
      powerReduction_gap := powerReduction_gap
      c0_dimension_bound := c0_dimension_bound
      deltaMin_lt_one := deltaMin_lt_one
      reduced_deltaMin_lt_one := reduced_deltaMin_lt_one }
  exact
    ⟨input,
      { K := tower.K
        F := tower.F
        fieldK := tower.fieldK
        fieldF := tower.fieldF
        algebraKF := tower.algebraKF
        fintypeK := tower.fintypeK
        fintypeF := tower.fintypeF
        decEqF := tower.decEqF
        subfieldCard_eq := hKcard
        fieldCard_eq := hFcard
        sourceDomain_eq := rfl }⟩

/--
**§9.6 inner realization (Lemma 9.2).**

The point-reader counterpart of `section96OuterRMRRRealization`: no subfield, and the `δ_min`
threshold uses `rmLeftPointReaderDeltaMin` (i.e. `|F|` in place of `|K|`).
Builds `F := GaloisField p k`, the canonical Reed-Muller source domain over
`F`, and the matching `Lemma92InnerRMRPRDomainRealization`.
-/
def section96InnerRMRPRRealization
    (c₀ : ℕ) (profile : RightDegreeReductionProfile)
    (p k : ℕ) (hp : Nat.Prime p) (hk : k ≠ 0)
    (source : ReedMullerDomainProfile)
    (hcard : source.fieldCard = p ^ k)
    (tupleArity tupleCount Delta : ℕ)
    (dimension_gt_four : 4 < source.dimension)
    (one_le_tupleArity : 1 ≤ tupleArity)
    (Delta_pos : 0 < Delta)
    (tupleArity_le_half_fieldCard : tupleArity ≤ source.fieldCard / 2)
    (decoding_condition :
      (source.decodingDegree : ℝ) ≥
        (c₀ : ℝ) * (((tupleArity + 1) * source.encodingDegree : ℕ) : ℝ) *
          PCP.logNatSize ((tupleArity + 1) * source.encodingDegree))
    (encodingDegree_gap :
      (tupleArity + 1) * source.encodingDegree ≤ source.decodingDegree)
    (powerReduction_gap :
      powerReductionTargetDimension
          { fieldCard := source.fieldCard, dimension := 4
            encodingDegree := (tupleArity + 1) * source.encodingDegree
            decodingDegree := source.decodingDegree
            one_lt_fieldCard := source.one_lt_fieldCard
            encodingDegree_pos :=
              Nat.mul_pos (Nat.succ_pos _) source.encodingDegree_pos
            encodingDegree_le_decodingDegree := encodingDegree_gap
            decodingDegree_lt_fieldCard := source.decodingDegree_lt_fieldCard } *
        ((tupleArity + 1) * source.encodingDegree) ≤
          source.decodingDegree)
    (c0_dimension_bound :
      ((4 * Nat.clog 2 ((tupleArity + 1) * source.encodingDegree + 1) : ℕ) : ℝ) ≤
        (c₀ : ℝ) *
          PCP.logNatSize ((tupleArity + 1) * source.encodingDegree))
    (deltaMin_lt_one :
      rmLeftPointReaderDeltaMin source tupleArity < 1)
    (reduced_deltaMin_lt_one :
      rightDegreeReductionDeltaMin profile Delta
        (rmLeftPointReaderDeltaMin source tupleArity) < 1) :
    Σ input : Lemma92InnerRMRPRConstructionInput c₀ profile,
      Lemma92InnerRMRPRDomainRealization input := by
  classical
  have : Fact (Nat.Prime p) := ⟨hp⟩
  letI F : Type := GaloisField p k
  letI : Fintype F := Fintype.ofFinite F
  let : DecidableEq F := Classical.decEq F
  have hFcard : Fintype.card F = source.fieldCard := by
    rw [hcard]; exact galoisField_fintype_card p k hk
  let input : Lemma92InnerRMRPRConstructionInput c₀ profile :=
    { sourceDomain :=
        reedMullerFunctionDomain F source.dimension source.encodingDegree
          source.decodingDegree source.encodingDegree_le_decodingDegree
      source := source
      tupleArity := tupleArity
      tupleCount := tupleCount
      Delta := Delta
      dimension_gt_four := dimension_gt_four
      one_le_tupleArity := one_le_tupleArity
      Delta_pos := Delta_pos
      tupleArity_le_half_fieldCard := tupleArity_le_half_fieldCard
      decoding_condition := decoding_condition
      encodingDegree_gap := encodingDegree_gap
      powerReduction_gap := powerReduction_gap
      c0_dimension_bound := c0_dimension_bound
      deltaMin_lt_one := deltaMin_lt_one
      reduced_deltaMin_lt_one := reduced_deltaMin_lt_one }
  exact
    ⟨input,
      { F := F
        fieldF := inferInstance
        fintypeF := inferInstance
        decEqF := inferInstance
        fieldCard_eq := hFcard
        sourceDomain_eq := rfl }⟩

/--
**§9.6 outer-target Reed-Muller profile `𝒟₁` (dim-4b power-reduced domain).**

The paper invokes Lemma 9.2 on the §9.1 outer output domain `𝒟₁` (proof of Lemma 9.3),
which is the dim-`4b` power-reduced Reed-Muller domain
`RM(F, 4b, 4b, ⌊d'/((k+1)d)⌋)` with `b = ⌈log₂((k+1)d+1)⌉`, i.e.
`powerReductionTarget` of the `{dim 4, encDeg (k+1)d, decDeg d'}` profile.  This is the
B-vertex alphabet of the §9.1 RM-RR (Def 7.5), and it equals the §9.1 construction's
`targetDomain` (dim-4b by `lemma91_outerRMRR_targetDomain_eq_rmCode`).

The four `ReedMullerDomainProfile` constraints follow from the §9.6-selected source
fields and the `powerReduction_gap` side condition (`4b·(k+1)d ≤ d'`).  Using this as the
source of the §9.2 inner construction makes `inner.sourceDomain = outer.targetDomain` (both
dim-4b RM domains), which inhabits the §16 `innerSourceEquiv`. -/
noncomputable def section96OuterTargetProfile
    (source : ReedMullerDomainProfile) (tupleArity : ℕ)
    (encodingDegree_gap :
      (tupleArity + 1) * source.encodingDegree ≤ source.decodingDegree)
    (powerReduction_gap :
      powerReductionTargetDimension
          { fieldCard := source.fieldCard, dimension := 4
            encodingDegree := (tupleArity + 1) * source.encodingDegree
            decodingDegree := source.decodingDegree
            one_lt_fieldCard := source.one_lt_fieldCard
            encodingDegree_pos :=
              Nat.mul_pos (Nat.succ_pos _) source.encodingDegree_pos
            encodingDegree_le_decodingDegree := encodingDegree_gap
            decodingDegree_lt_fieldCard := source.decodingDegree_lt_fieldCard } *
        ((tupleArity + 1) * source.encodingDegree) ≤
          source.decodingDegree) :
    ReedMullerDomainProfile where
  fieldCard := source.fieldCard
  dimension := 4 * Nat.clog 2 ((tupleArity + 1) * source.encodingDegree + 1)
  encodingDegree := 4 * Nat.clog 2 ((tupleArity + 1) * source.encodingDegree + 1)
  decodingDegree :=
    source.decodingDegree / ((tupleArity + 1) * source.encodingDegree)
  one_lt_fieldCard := source.one_lt_fieldCard
  encodingDegree_pos := by
    have hkd : 0 < (tupleArity + 1) * source.encodingDegree :=
      Nat.mul_pos (Nat.succ_pos _) source.encodingDegree_pos
    have hclog : 0 < Nat.clog 2 ((tupleArity + 1) * source.encodingDegree + 1) := by
      apply Nat.clog_pos (by norm_num)
      omega
    omega
  encodingDegree_le_decodingDegree := by
    have hkd : 0 < (tupleArity + 1) * source.encodingDegree :=
      Nat.mul_pos (Nat.succ_pos _) source.encodingDegree_pos
    have hpr : powerReductionTargetDimension
          { fieldCard := source.fieldCard, dimension := 4
            encodingDegree := (tupleArity + 1) * source.encodingDegree
            decodingDegree := source.decodingDegree
            one_lt_fieldCard := source.one_lt_fieldCard
            encodingDegree_pos :=
              Nat.mul_pos (Nat.succ_pos _) source.encodingDegree_pos
            encodingDegree_le_decodingDegree := encodingDegree_gap
            decodingDegree_lt_fieldCard := source.decodingDegree_lt_fieldCard } =
        4 * Nat.clog 2 ((tupleArity + 1) * source.encodingDegree + 1) := by
      simp [powerReductionTargetDimension]
    rw [Nat.le_div_iff_mul_le hkd, ← hpr]
    exact powerReduction_gap
  decodingDegree_lt_fieldCard := by
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) source.decodingDegree_lt_fieldCard

/-- The dim-4b outer-target profile keeps the original field cardinality. -/
@[simp] theorem section96OuterTargetProfile_fieldCard
    (source : ReedMullerDomainProfile) (tupleArity : ℕ)
    (encodingDegree_gap :
      (tupleArity + 1) * source.encodingDegree ≤ source.decodingDegree)
    (powerReduction_gap :
      powerReductionTargetDimension
          { fieldCard := source.fieldCard, dimension := 4
            encodingDegree := (tupleArity + 1) * source.encodingDegree
            decodingDegree := source.decodingDegree
            one_lt_fieldCard := source.one_lt_fieldCard
            encodingDegree_pos :=
              Nat.mul_pos (Nat.succ_pos _) source.encodingDegree_pos
            encodingDegree_le_decodingDegree := encodingDegree_gap
            decodingDegree_lt_fieldCard := source.decodingDegree_lt_fieldCard } *
        ((tupleArity + 1) * source.encodingDegree) ≤
          source.decodingDegree) :
    (section96OuterTargetProfile source tupleArity encodingDegree_gap powerReduction_gap).fieldCard =
      source.fieldCard := rfl

/-- The dim-4b outer-target profile has dimension `4b = 4·⌈log₂((k+1)d+1)⌉`. -/
@[simp] theorem section96OuterTargetProfile_dimension
    (source : ReedMullerDomainProfile) (tupleArity : ℕ)
    (encodingDegree_gap :
      (tupleArity + 1) * source.encodingDegree ≤ source.decodingDegree)
    (powerReduction_gap :
      powerReductionTargetDimension
          { fieldCard := source.fieldCard, dimension := 4
            encodingDegree := (tupleArity + 1) * source.encodingDegree
            decodingDegree := source.decodingDegree
            one_lt_fieldCard := source.one_lt_fieldCard
            encodingDegree_pos :=
              Nat.mul_pos (Nat.succ_pos _) source.encodingDegree_pos
            encodingDegree_le_decodingDegree := encodingDegree_gap
            decodingDegree_lt_fieldCard := source.decodingDegree_lt_fieldCard } *
        ((tupleArity + 1) * source.encodingDegree) ≤
          source.decodingDegree) :
    (section96OuterTargetProfile source tupleArity encodingDegree_gap powerReduction_gap).dimension =
      4 * Nat.clog 2 ((tupleArity + 1) * source.encodingDegree + 1) := rfl

/-- The dim-4b outer-target profile has encoding degree `4b = 4·⌈log₂((k+1)d+1)⌉`. -/
@[simp] theorem section96OuterTargetProfile_encodingDegree
    (source : ReedMullerDomainProfile) (tupleArity : ℕ)
    (encodingDegree_gap :
      (tupleArity + 1) * source.encodingDegree ≤ source.decodingDegree)
    (powerReduction_gap :
      powerReductionTargetDimension
          { fieldCard := source.fieldCard, dimension := 4
            encodingDegree := (tupleArity + 1) * source.encodingDegree
            decodingDegree := source.decodingDegree
            one_lt_fieldCard := source.one_lt_fieldCard
            encodingDegree_pos :=
              Nat.mul_pos (Nat.succ_pos _) source.encodingDegree_pos
            encodingDegree_le_decodingDegree := encodingDegree_gap
            decodingDegree_lt_fieldCard := source.decodingDegree_lt_fieldCard } *
        ((tupleArity + 1) * source.encodingDegree) ≤
          source.decodingDegree) :
    (section96OuterTargetProfile source tupleArity encodingDegree_gap
        powerReduction_gap).encodingDegree =
      4 * Nat.clog 2 ((tupleArity + 1) * source.encodingDegree + 1) := rfl

/-- **§9.6 absorption base constant `B = 2^12` (Corollary 17).**

`B` is a fixed `O(1)` absorption constant.  It has two roles, both satisfied by
`B = 2^12 = 4096`:
* the §16 composed-outer budget `8·δ_min,out < 1` (`section96_composed_outerDeltaMin_budget_of_absorb`,
  which weakens the selector's `δ₀ < (1/B)²`, `τ < 1/B` fields to `1/4096`-strength), and
* the fixed `2^48` field/subfield floors of the inner Theorem-18/MR21 regime
  (`section96_two_pow_48_le_{subfield,field}Card`, needing only `B¹⁶ ≥ 2^48`).

The §18 list-size factor is carried by the soundness constant in `l_max` (Lemma 8.9), not by
the field size, so no larger `B` is needed. -/
def section96AbsorbBase : ℕ := 2 ^ 12

/-- `section96AbsorbBase = 2^12` (the only place the exponent is exposed). -/
theorem section96AbsorbBase_eq : section96AbsorbBase = 2 ^ 12 := rfl

theorem section96AbsorbBase_pos : 0 < section96AbsorbBase := by
  unfold section96AbsorbBase; positivity

theorem four_le_section96AbsorbBase : 4 ≤ section96AbsorbBase := by
  rw [section96AbsorbBase_eq]
  calc (4 : ℕ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by norm_num)

/-- `4096 ≤ section96AbsorbBase`, used to weaken the `1/B`-strength absorption fields to the
`1/4096`-strength required by `rightDegreeReductionDeltaMin_chain_lt_eighth`. -/
theorem section96AbsorbBase_ge_4096 : (4096 : ℝ) ≤ (section96AbsorbBase : ℝ) := by
  have hnat : (4096 : ℕ) ≤ section96AbsorbBase := by
    rw [section96AbsorbBase_eq]; norm_num
  exact_mod_cast hnat

-- Treat the base as an opaque positive constant from here on, so that `positivity`,
-- arithmetic, `norm_num`, and `isDefEq` checks never expand the `2^12` literal (which would
-- otherwise blow the heartbeat budget).  The numeric facts above are the only places it unfolds.
attribute [irreducible] section96AbsorbBase

/--
**§9.6 Corollary 17 selected parameters.**

The prime-power field/dimension selection of Corollary 17 (§9.6): given parameters
`(α, n, k, ε)`, the paper sets
`𝔽 = GF(p^τ)` (`τ = g₁·g₂`), dimension `m ≈ (log n)^{1-α}`, encoding degree
`d = (h-1)m` with `h = 2^{(log n)^α}`, decoding degree `d' = d·q(k, log d, Δ)`, and a
right-degree-reduction parameter `Δ ≤ poly(1/ε)`.

This record bundles the output of that selection: a prime `p`, exponent
`k` (the field's degree, `k ≠ 0`), a `ReedMullerDomainProfile source` realizing the
selected `⟨|F| = p^k, m, d, d'⟩`, and the side conditions that both the §9.1 outer
(`section96OuterRMRRRealization`) and §9.2 inner (`section96InnerRMRPRRealization`)
realizations use.

The prime-power conditions (`fieldPrime`, `degree_ne_zero`, `fieldCard_eq`) let the
realizations instantiate `F := GaloisField p k` with `Fintype.card F = source.fieldCard`.
The remaining fields are the Lemma 9.1/9.2 input side conditions; the analytic ones (the
`δ_min` thresholds and the `tupleArity ≤ |F|/2` budget) are the analytic part of
Corollary 17. -/
structure Section96SelectedParameters
    (c₀ : ℕ) (profile : RightDegreeReductionProfile) where
  /-- The selected characteristic prime `p ≤ poly(1/ε)` (Corollary 17). -/
  fieldPrime : ℕ
  /-- The selected field degree `τ = g₁·g₂` (Corollary 17); `|𝔽| = p^τ`. -/
  fieldDegree : ℕ
  /-- The selected subfield degree `g₁` (Corollary 17); `|𝕂| = p^{g₁}`.  The proper
  containment `𝕂 ⊊ 𝔽` of the balanced MR21 regime is `g₁ < τ` (with `g₁ ∣ τ`); the `K = F`
  case takes `g₁ = τ`. -/
  subfieldDegree : ℕ
  /-- Tower condition: `g₁ ∣ τ` (needed for the `𝕂 ↪ 𝔽` splitting-field embedding). -/
  subfieldDegree_dvd : subfieldDegree ∣ fieldDegree
  /-- Tower condition: `g₁ > 0` (so `|𝕂| = p^{g₁} > 1`). -/
  subfieldDegree_pos : 0 < subfieldDegree
  /-- Prime-power condition: `p` is prime. -/
  fieldPrime_prime : Nat.Prime fieldPrime
  /-- Prime-power condition: the field degree is nonzero. -/
  degree_ne_zero : fieldDegree ≠ 0
  /-- The selected Reed-Muller source profile `⟨|F| = p^τ, m, d, d'⟩`. -/
  source : ReedMullerDomainProfile
  /-- Prime-power condition: `|F| = p^τ`, the realization's `hcard`. -/
  fieldCard_eq : source.fieldCard = fieldPrime ^ fieldDegree
  /-- The tuple arity `k` (`1 ≤ k ≤ (log n)^α`). -/
  tupleArity : ℕ
  /-- The number of hard-wired tuples `N`. -/
  tupleCount : ℕ
  /-- The right-degree-reduction parameter `Δ ≤ poly(1/ε)`. -/
  Delta : ℕ
  /-- Selection condition: `m > 4` (`m ≈ (log n)^{1-α}`, `n` large). -/
  dimension_gt_four : 4 < source.dimension
  /-- Input condition: `1 ≤ k`. -/
  one_le_tupleArity : 1 ≤ tupleArity
  /-- Selection condition: `Δ > 0`. -/
  Delta_pos : 0 < Delta
  /-- Corollary-17 analytic budget: `k ≤ |F|/2` (the paper's `k ≤ |F|/2 - T(Δ)`). -/
  tupleArity_le_half_fieldCard : tupleArity ≤ source.fieldCard / 2
  /-- Corollary-17 analytic budget for the §16 inner one-tuple construction, which runs at
  arity `k + degright_out·depth_out = k + T(Δ)` (§16, `depth_out = 1`):
  `k + T(Δ) ≤ |F|/2` (the paper's `k ≤ |F|/2 - T(Δ)`). -/
  innerTupleArity_le_half_fieldCard :
    tupleArity + profile.T Delta ≤ source.fieldCard / 2
  /-- Selection condition: `d' ≥ c₀·(k+1)·d·log((k+1)d)` (`d'` chosen large). -/
  decoding_condition :
    (source.decodingDegree : ℝ) ≥
      (c₀ : ℝ) * (((tupleArity + 1) * source.encodingDegree : ℕ) : ℝ) *
        PCP.logNatSize ((tupleArity + 1) * source.encodingDegree)
  /-- Selection condition: `(k+1)·d ≤ d'`. -/
  encodingDegree_gap :
    (tupleArity + 1) * source.encodingDegree ≤ source.decodingDegree
  /-- Selection condition: power-reduction gap `m̃·(k+1)d ≤ d'`. -/
  powerReduction_gap :
    powerReductionTargetDimension
        { fieldCard := source.fieldCard, dimension := 4
          encodingDegree := (tupleArity + 1) * source.encodingDegree
          decodingDegree := source.decodingDegree
          one_lt_fieldCard := source.one_lt_fieldCard
          encodingDegree_pos :=
            Nat.mul_pos (Nat.succ_pos _) source.encodingDegree_pos
          encodingDegree_le_decodingDegree := encodingDegree_gap
          decodingDegree_lt_fieldCard := source.decodingDegree_lt_fieldCard } *
      ((tupleArity + 1) * source.encodingDegree) ≤
        source.decodingDegree
  /-- Selection condition: `m̃ ≤ c₀·log((k+1)d)`. -/
  c0_dimension_bound :
    ((4 * Nat.clog 2 ((tupleArity + 1) * source.encodingDegree + 1) : ℕ) : ℝ) ≤
      (c₀ : ℝ) *
        PCP.logNatSize ((tupleArity + 1) * source.encodingDegree)
  /-- Corollary-17 analytic threshold: the §9.1 RM-LR `δ_min < 1`, stated at the subfield card
  `|𝕂| = p^{g₁}` (the `(1/|𝕂|)^{Ω(1)}` term of the balanced regime, Corollary 17). -/
  outerDeltaMin_lt_one :
    rmLeftReaderDeltaMin source (fieldPrime ^ subfieldDegree) tupleArity < 1
  /-- Corollary-17 analytic threshold: the reduced §9.1 `δ_min < 1`, at the subfield card. -/
  outerReducedDeltaMin_lt_one :
    rightDegreeReductionDeltaMin profile Delta
      (rmLeftReaderDeltaMin source (fieldPrime ^ subfieldDegree) tupleArity) < 1
  /-- **Corollary-17 absorption-strength outer error (Corollary 17, Lemma 16.1).**
  The §9.1 outer RM-LR threshold `δ₀ = rmLeftReaderDeltaMin` is `< 1/4096² = ((1/8)^4)²`, i.e.
  the selector chose `|𝕂|,|𝔽|,d',Δ` large enough so the `(1/|𝕂|)^{Ω(1)} + (m·d'/|𝔽|)^{Ω(1)}` term
  is below the Corollary-17 absorption floor.  Stronger than `outerDeltaMin_lt_one`;
  needed so that the §16 composed threshold
  `(2·b₁²·δ_min,out)^{1/(2b₂+3)} < 1` (`b₁ = 2`, i.e. `8·δ_min,out < 1`) follows through the
  `rdr_T(√(rdr_T(·)))` chain (`rightDegreeReductionDeltaMin_chain_lt_eighth`). -/
  outerDeltaMin_absorb :
    rmLeftReaderDeltaMin source (fieldPrime ^ subfieldDegree) tupleArity <
      (1 : ℝ) / section96AbsorbBase ^ 2
  /-- **Corollary-17 absorption-strength right-degree-reduction error (Corollary 17).**  The
  `τ = 1/T(Δ)^{1-α}` term is `< 1/4096`, i.e. the selector chose
  `Δ` large enough so `T(Δ)^{1-α} > 4096` (the paper's "`Δ ≤ (1/ε)^{O(1)}` large enough so the
  `(1/Δ)^{Ω(1)}` term `≤ ε`").  Combined with `outerDeltaMin_absorb`, this gives the §16 outer
  absorption via `rightDegreeReductionDeltaMin_chain_lt_eighth`. -/
  outerReducedTau_absorb :
    (1 : ℝ) / Real.rpow (profile.T Delta : ℝ) (1 - profile.alpha) <
      (1 : ℝ) / section96AbsorbBase
  /-- Corollary-17 analytic: the §9.2 inner construction's decoding condition, stated on the
  dim-4b outer-target profile `𝒟₁` it runs on.  The selection chooses `d'` large enough,
  as for the outer `decoding_condition`. -/
  innerDecoding_condition :
    ((section96OuterTargetProfile source tupleArity encodingDegree_gap
        powerReduction_gap).decodingDegree : ℝ) ≥
      (c₀ : ℝ) *
        (((tupleArity + profile.T Delta + 1) *
          (section96OuterTargetProfile source tupleArity encodingDegree_gap
            powerReduction_gap).encodingDegree : ℕ) : ℝ) *
        PCP.logNatSize
          ((tupleArity + profile.T Delta + 1) *
            (section96OuterTargetProfile source tupleArity encodingDegree_gap
              powerReduction_gap).encodingDegree)
  /-- Corollary-17 analytic: `(k+1)·(4b) ≤ d'/((k+1)d)` on the dim-4b profile. -/
  innerEncodingDegree_gap :
    (tupleArity + profile.T Delta + 1) *
        (section96OuterTargetProfile source tupleArity encodingDegree_gap
          powerReduction_gap).encodingDegree ≤
      (section96OuterTargetProfile source tupleArity encodingDegree_gap
        powerReduction_gap).decodingDegree
  /-- Corollary-17 analytic: the §9.2 power-reduction gap on the dim-4b profile. -/
  innerPowerReduction_gap :
    powerReductionTargetDimension
        { fieldCard :=
            (section96OuterTargetProfile source tupleArity encodingDegree_gap
              powerReduction_gap).fieldCard
          dimension := 4
          encodingDegree :=
            (tupleArity + profile.T Delta + 1) *
              (section96OuterTargetProfile source tupleArity encodingDegree_gap
                powerReduction_gap).encodingDegree
          decodingDegree :=
            (section96OuterTargetProfile source tupleArity encodingDegree_gap
              powerReduction_gap).decodingDegree
          one_lt_fieldCard :=
            (section96OuterTargetProfile source tupleArity encodingDegree_gap
              powerReduction_gap).one_lt_fieldCard
          encodingDegree_pos :=
            Nat.mul_pos (Nat.succ_pos _)
              (section96OuterTargetProfile source tupleArity encodingDegree_gap
                powerReduction_gap).encodingDegree_pos
          encodingDegree_le_decodingDegree := innerEncodingDegree_gap
          decodingDegree_lt_fieldCard :=
            (section96OuterTargetProfile source tupleArity encodingDegree_gap
              powerReduction_gap).decodingDegree_lt_fieldCard } *
      ((tupleArity + profile.T Delta + 1) *
        (section96OuterTargetProfile source tupleArity encodingDegree_gap
          powerReduction_gap).encodingDegree) ≤
        (section96OuterTargetProfile source tupleArity encodingDegree_gap
          powerReduction_gap).decodingDegree
  /-- Corollary-17 analytic: the §9.2 `m̃ ≤ c₀·log((k+1)·4b)` dimension bound on dim-4b. -/
  innerC0_dimension_bound :
    ((4 * Nat.clog 2 ((tupleArity + profile.T Delta + 1) *
        (section96OuterTargetProfile source tupleArity encodingDegree_gap
          powerReduction_gap).encodingDegree + 1) : ℕ) : ℝ) ≤
      (c₀ : ℝ) *
        PCP.logNatSize
          ((tupleArity + profile.T Delta + 1) *
            (section96OuterTargetProfile source tupleArity encodingDegree_gap
              powerReduction_gap).encodingDegree)
  /-- Corollary-17 analytic threshold: the §9.2 RM-LPR point-reader `δ_min < 1`, on the
  dim-4b outer-target profile the inner construction runs on. -/
  innerDeltaMin_lt_one :
    rmLeftPointReaderDeltaMin
      (section96OuterTargetProfile source tupleArity encodingDegree_gap powerReduction_gap)
      (tupleArity + profile.T Delta) < 1
  /-- Corollary-17 analytic threshold: the reduced §9.2 `δ_min < 1`, on the dim-4b profile. -/
  innerReducedDeltaMin_lt_one :
    rightDegreeReductionDeltaMin profile Delta
      (rmLeftPointReaderDeltaMin
        (section96OuterTargetProfile source tupleArity encodingDegree_gap powerReduction_gap)
        (tupleArity + profile.T Delta)) < 1
  /-- **Corollary-17 absorption-strength inner error (Corollary 17, Lemma 16.1).**
  The §9.2 inner RM-LPR point-reader threshold `δ_in,0 = rmLeftPointReaderDeltaMin 𝒟₁ j` (read at
  the full field `|F|`, since the point reader has no separate subfield) is `< 1/B²`, the same
  absorption floor the outer side uses (`outerDeltaMin_absorb`).  Stronger
  than `innerDeltaMin_lt_one`; needed so the §9.2 inner construction's composed `δ_in` (the same
  `rdr_T(√(rdr_T(·)))` chain as the outer, `lemma92_innerRMRPR_construction_for_deltaMin_chain_eq`)
  satisfies `S·δ_in < 1` for the §16 list scale `S ≤ 2^27` via
  `rightDegreeReductionDeltaMin_chain_scale_lt_one` (`S⁴ ≤ B`), together with the shared
  `outerReducedTau_absorb` (the τ term is identical: same profile, same Δ). -/
  innerDeltaMin_absorb :
    rmLeftPointReaderDeltaMin
      (section96OuterTargetProfile source tupleArity encodingDegree_gap powerReduction_gap)
      (tupleArity + profile.T Delta) < (1 : ℝ) / section96AbsorbBase ^ 2
  /-- **§9.6 inner-code distance card floor `262144·d' + 1 ≤ |𝔽|` (Lemma 9.5).**  The §9.4
  inner-code term enters `δ_min` only through the card
  ratio `d'/|𝔽|`; bounding `(d'/|𝔽| + 1/p)·131072 < 1` (`innerCode_small`) needs only the fixed
  `O(1)·d'` field floor `262144·d' + 1 ≤ |𝔽|` (so `d'/|𝔽| < 1/262144`).  The inner list-scale
  constant lives in `l_max` (the soundness constant), not in a `B^k` field floor.  Used by
  `innerCode_small`. -/
  outerDistance_absorb :
    262144 * source.decodingDegree + 1 ≤ source.fieldCard
  /-- **Corollary-17 field-largeness budget for the §9.4 inner code-distance smallness
  (Corollary 17).**  The §18 composition's `inner_code_small` side condition asks the
  §9.4 RM ⋄ Had inner output's code-distance term `d_in/|F_in| + 1/|L_in|`, scaled by the inner
  list-size factor `(C+2)·(C·(C+2)^E) = 4·(2·4^7) = 131072` (`C = 2`, `E = 7`), to be `< 1`.  On
  the §9.5 chain `d_in = d'`, `|F_in| = |𝔽|`, `|L_in| = p` (the §9.3-output target = the selected
  RM source; subfield = the prime `p`), so this is `(d'/|𝔽| + 1/p)·131072 < 1`.  It holds on the
  grid selector from the field/prime-largeness choices (`262144·d'+1 ≤ |𝔽|`, `p` large), the same
  budget as `outerDistance_absorb`.  The helper `section96_innerCode_small_of_floors`
  also gives this estimate from the stronger `16·B^32·d'+1` floor. -/
  innerCode_small :
    ((source.decodingDegree : ℝ) / (source.fieldCard : ℝ)
        + 1 / (fieldPrime : ℝ)) * 131072 < 1
  /-- **Corollary-17 field-largeness budget for the §9.4 inner `δ_min` smallness
  (Corollary 17).**  The §18 composition's `inner_deltaMin_small` side condition asks the
  §9.4 RM ⋄ Had inner output's `δ_min,94`, scaled by `C+2 = 4`, to be `< 1`.  The §9.4
  construction has `δ_min,94 ≤ Cval · max((1/p)^{1/12}, (1/Δ)^{1-α})` (`rmHadInnerDeltaWitness`,
  `Cval = max(√2, (1/c_T)^{1-α})`, `c_T = profile.T_theta_linear.choose`), so it suffices that this
  upper bound be `< 1/4`.  It holds on the grid selector by making `p` and `Δ` large enough
  relative to the field-independent constant `Cval`. -/
  innerDeltaMin_small :
    (max (Real.sqrt 2)
        (Real.rpow (1 / profile.T_theta_linear.choose) (1 - profile.alpha))) *
      max (Real.rpow (1 / (fieldPrime : ℝ)) (1 / 12))
          (Real.rpow (1 / (Delta : ℝ)) (1 - profile.alpha)) < 1 / 4

namespace Section96SelectedParameters

variable {c₀ : ℕ} {profile : RightDegreeReductionProfile}

/-- The §9.6 finite-field subfield tower `ZMod p ⊆ 𝕂 = GF(p^{g₁}) ⊆ 𝔽 = GF(p^τ)` carried by
the selected parameters.  Built once from `nonempty_finiteFieldTower` (the
splitting-field embedding), and shared by the §9.1 outer
realization (`toOuterRealization`) and the §9.5 R2 input, so the `algebraKF` embedding and the
§15 basis are the same identification.  Proper containment `𝕂 ⊊ 𝔽` holds when `g₁ < τ`. -/
noncomputable def toFieldTower (sel : Section96SelectedParameters c₀ profile) :
    have : Fact (Nat.Prime sel.fieldPrime) := ⟨sel.fieldPrime_prime⟩
    FiniteFieldTower sel.fieldPrime sel.subfieldDegree sel.fieldDegree :=
  have : Fact (Nat.Prime sel.fieldPrime) := ⟨sel.fieldPrime_prime⟩
  buildFiniteFieldTower sel.fieldPrime sel.subfieldDegree sel.fieldDegree
    (Nat.pos_iff_ne_zero.mp sel.subfieldDegree_pos) sel.degree_ne_zero
    sel.subfieldDegree_dvd

/-- Instantiate the §9.1 outer realization at the selected parameters, using the proper
subfield tower `𝕂 = GF(p^{g₁}) ⊊ 𝔽 = GF(p^τ)` (the balanced regime of
Corollary 17): produces the admissible `Lemma91OuterRMRRConstructionInput` together
with its field realization `F := tower.F`, `K := tower.K`, `subfieldCard := |𝕂| = p^{g₁}`.
The prime-power condition (`fieldCard_eq`) gives the realization's `hcard`; the analytic
thresholds (at the subfield card `p^{g₁}`) are fields of the record. -/
noncomputable def toOuterRealization (sel : Section96SelectedParameters c₀ profile) :
    Σ input : Lemma91OuterRMRRConstructionInput c₀ profile,
      Lemma91OuterRMRRDomainRealization input :=
  have : Fact (Nat.Prime sel.fieldPrime) := ⟨sel.fieldPrime_prime⟩
  section96OuterRMRRRealization_subfield c₀ profile
    sel.fieldPrime sel.subfieldDegree sel.fieldDegree
    sel.toFieldTower sel.source
    (by rw [sel.fieldCard_eq])
    sel.tupleArity sel.tupleCount sel.Delta
    sel.dimension_gt_four sel.one_le_tupleArity sel.Delta_pos
    sel.tupleArity_le_half_fieldCard
    (by
      -- `|𝕂| = p^{g₁} ≤ p^τ = |𝔽| = source.fieldCard`.
      rw [sel.fieldCard_eq]
      exact Nat.pow_le_pow_right sel.fieldPrime_prime.one_le
        (Nat.le_of_dvd (Nat.pos_of_ne_zero sel.degree_ne_zero) sel.subfieldDegree_dvd))
    (by
      -- `1 < |𝕂| = p^{g₁}` since `p ≥ 2`, `g₁ ≥ 1`.
      calc 1 < sel.fieldPrime := sel.fieldPrime_prime.one_lt
        _ = sel.fieldPrime ^ 1 := (pow_one _).symm
        _ ≤ sel.fieldPrime ^ sel.subfieldDegree :=
            Nat.pow_le_pow_right sel.fieldPrime_prime.one_le sel.subfieldDegree_pos)
    sel.decoding_condition sel.encodingDegree_gap sel.powerReduction_gap
    sel.c0_dimension_bound sel.outerDeltaMin_lt_one sel.outerReducedDeltaMin_lt_one

/-- Instantiate the §9.2 inner realization at the selected parameters: produces the
admissible `Lemma92InnerRMRPRConstructionInput` together with its field realization
`F := GaloisField p k`. -/
def toInnerRealization (sel : Section96SelectedParameters c₀ profile) :
    Σ input : Lemma92InnerRMRPRConstructionInput c₀ profile,
      Lemma92InnerRMRPRDomainRealization input :=
  -- The §9.2 inner construction runs on the §9.1 outer-target profile `𝒟₁` (the power-reduced
  -- Reed–Muller domain of dimension `4b`), not on `sel.source` (dimension `m`), so that
  -- `inner.sourceDomain = outer.targetDomain`, as the §16 `innerSourceEquiv` requires. The
  -- dimension-`4b` profile keeps the field (`fieldCard := source.fieldCard`), so the prime-power
  -- condition `fieldCard_eq` and the budget `tupleArity ≤ |F|/2` carry over by `rfl`;
  -- `dimension_gt_four` (`4 < 4b`) is proved below, and the remaining analytic conditions are
  -- the `inner*` fields of `sel`.
  -- One-tuple shape (§16): the inner RM-RPR runs at arity `k + degright_out·depth_out = k + T(Δ)`
  -- (`depth_out = 1`) with tuple count `N_in = 1`; its source profile is `𝒟₁`, parametrized by
  -- the outer arity `sel.tupleArity`.
  section96InnerRMRPRRealization c₀ profile sel.fieldPrime sel.fieldDegree
    sel.fieldPrime_prime sel.degree_ne_zero
    (section96OuterTargetProfile sel.source sel.tupleArity sel.encodingDegree_gap
      sel.powerReduction_gap)
    sel.fieldCard_eq
    (sel.tupleArity + profile.T sel.Delta) 1 sel.Delta
    (by
      -- `4 < 4b = 4 · ⌈log₂((k+1)d+1)⌉`: since `(k+1)d ≥ 2`, `⌈log₂(·+1)⌉ ≥ ⌈log₂ 3⌉ = 2`.
      show 4 < 4 * Nat.clog 2 ((sel.tupleArity + 1) * sel.source.encodingDegree + 1)
      have hkd : 2 ≤ (sel.tupleArity + 1) * sel.source.encodingDegree := by
        have h1 : 1 ≤ sel.tupleArity := sel.one_le_tupleArity
        have h2 : 1 ≤ sel.source.encodingDegree := sel.source.encodingDegree_pos
        calc 2 = 2 * 1 := by norm_num
          _ ≤ (sel.tupleArity + 1) * sel.source.encodingDegree :=
              Nat.mul_le_mul (by omega) h2
      have hclog : 2 ≤ Nat.clog 2 ((sel.tupleArity + 1) * sel.source.encodingDegree + 1) := by
        calc 2 = Nat.clog 2 3 := by decide
          _ ≤ Nat.clog 2 ((sel.tupleArity + 1) * sel.source.encodingDegree + 1) :=
              Nat.clog_mono_right 2 (by omega)
      omega)
    (le_trans sel.one_le_tupleArity (Nat.le_add_right _ _)) sel.Delta_pos
    sel.innerTupleArity_le_half_fieldCard
    sel.innerDecoding_condition sel.innerEncodingDegree_gap sel.innerPowerReduction_gap
    sel.innerC0_dimension_bound sel.innerDeltaMin_lt_one sel.innerReducedDeltaMin_lt_one

/-- The §16 one-tuple inner arity: `sel.toInnerRealization.fst.tupleArity = k + T(Δ)`
(§16, `depth_out = 1`). -/
@[simp] theorem toInnerRealization_tupleArity (sel : Section96SelectedParameters c₀ profile) :
    sel.toInnerRealization.fst.tupleArity = sel.tupleArity + profile.T sel.Delta := rfl

/-- The §16 one-tuple inner count: `sel.toInnerRealization.fst.tupleCount = 1`. -/
@[simp] theorem toInnerRealization_tupleCount (sel : Section96SelectedParameters c₀ profile) :
    sel.toInnerRealization.fst.tupleCount = 1 := rfl

/-- The §9.1 outer arity is the selected `tupleArity`. -/
@[simp] theorem toOuterRealization_tupleArity (sel : Section96SelectedParameters c₀ profile) :
    sel.toOuterRealization.fst.tupleArity = sel.tupleArity := rfl

/-- The §9.1 outer `Delta` is the selected `Delta`. -/
@[simp] theorem toOuterRealization_Delta (sel : Section96SelectedParameters c₀ profile) :
    sel.toOuterRealization.fst.Delta = sel.Delta := rfl

/-- The §9.1 outer source profile is the selected `source`. -/
@[simp] theorem toOuterRealization_source (sel : Section96SelectedParameters c₀ profile) :
    sel.toOuterRealization.fst.source = sel.source := rfl

/-- The §9.1 outer subfield card is `|𝕂| = p^{g₁}` (the proper subfield `𝕂 ⊊ 𝔽` of the
balanced MR21 regime), not the full field. -/
@[simp] theorem toOuterRealization_subfieldCard (sel : Section96SelectedParameters c₀ profile) :
    sel.toOuterRealization.fst.subfieldCard = sel.fieldPrime ^ sel.subfieldDegree := rfl

/-- The §9.1 outer tuple count is the selected `tupleCount`. -/
@[simp] theorem toOuterRealization_tupleCount (sel : Section96SelectedParameters c₀ profile) :
    sel.toOuterRealization.fst.tupleCount = sel.tupleCount := rfl

/-- The §9.2 inner `Delta` is the selected `Delta`. -/
@[simp] theorem toInnerRealization_Delta (sel : Section96SelectedParameters c₀ profile) :
    sel.toInnerRealization.fst.Delta = sel.Delta := rfl

/-- The §9.2 inner source profile is the dim-4b outer-target profile `𝒟₁`. -/
@[simp] theorem toInnerRealization_source (sel : Section96SelectedParameters c₀ profile) :
    sel.toInnerRealization.fst.source =
      section96OuterTargetProfile sel.source sel.tupleArity sel.encodingDegree_gap
        sel.powerReduction_gap := rfl

end Section96SelectedParameters

/-- **§9.6 source profile.** Builds the concrete Reed-Muller
source profile `⟨|F| = p^τ, m, d, d'⟩` of Corollary 17 from a prime-power choice,
with the four `ReedMullerDomainProfile` side conditions as hypotheses.

The numeric field/degree choices follow Corollary 17; the asymptotic
shape (`m ≈ (log n)^{1-α}`, `d ≈ (h-1)m`) is supplied by the caller, and the
well-formedness side conditions are hypotheses (each is `norm_num`/`omega`
on concrete prime-power parameters). -/
def section96SelectedSource
    (fieldCard dimension encodingDegree decodingDegree : ℕ)
    (h_one_lt : 1 < fieldCard)
    (h_enc_pos : 0 < encodingDegree)
    (h_enc_le_dec : encodingDegree ≤ decodingDegree)
    (h_dec_lt : decodingDegree < fieldCard) :
    ReedMullerDomainProfile where
  fieldCard := fieldCard
  dimension := dimension
  encodingDegree := encodingDegree
  decodingDegree := decodingDegree
  one_lt_fieldCard := h_one_lt
  encodingDegree_pos := h_enc_pos
  encodingDegree_le_decodingDegree := h_enc_le_dec
  decodingDegree_lt_fieldCard := h_dec_lt


/-! ### §9.6 Corollary 17 parameter selection, general `n`-dependent shape

The §9.6/Theorem 14 parameter range is stated here because `PCP.MRTwoQuery.Theorem10.Statement`,
where `theorem14ParameterRange` lives, imports this module.  The range has the same shape as
`theorem14ParameterRange`, with the paper's extra global hypotheses `0 < α < 1/2` and nonzero
tuple arity kept as explicit inputs to the selector. -/

/-- The tuple-arity scale `(log n)^α` used in Corollary 17/Theorem 14. -/
def section96TupleScale (α : ℝ) (n : ℕ) : ℝ :=
  Real.rpow (PCP.logInputSize n) α

/-- The lower error threshold `1 / (log n)^α` used in Corollary 17/Theorem 14. -/
def section96ErrorLowerBound (α : ℝ) (n : ℕ) : ℝ :=
  1 / section96TupleScale α n

/-- The §9.6/Theorem 14 parameter range (the shape of `theorem14ParameterRange`). -/
def section96ParameterRange (α : ℝ) (n k : ℕ) (ε : ℝ) : Prop :=
  2 ≤ n ∧
    1 ≤ k ∧
      (k : ℝ) ≤ section96TupleScale α n ∧
        0 < ε ∧ section96ErrorLowerBound α n ≤ ε ∧ ε < 1

/-- **The §9.6 parameter range without the error floor.**

`section96ParameterRange`'s floor `1/(log n)^α ≤ ε` is used only by the two asymptotic size
estimates (the field-budget cap comparison and the almost-linear size bound).  Everything
else in the §9.6 selector and in `theorem14InstanceData_of_chain` needs only the four
conjuncts below.  Isolating them lets the selector be shared between the
Theorem 14 high regime (`section96ParameterRange`) and the band H of the Theorem 5 low regime
(`section96ScaledParameterRange`, which caps `errorLogScale ε` instead of flooring `ε` and so does
not imply the floor). -/
def section96CoreParameterRange (α : ℝ) (n k : ℕ) (ε : ℝ) : Prop :=
  2 ≤ n ∧
    1 ≤ k ∧
      (k : ℝ) ≤ section96TupleScale α n ∧
        0 < ε ∧ ε < 1

/-- The full §9.6 range subsumes its floor-free core. -/
theorem section96ParameterRange.toCore {α : ℝ} {n k : ℕ} {ε : ℝ}
    (h : section96ParameterRange α n k ε) : section96CoreParameterRange α n k ε :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- The dim-`4b` inner reader dimension on the §9.1 outer-target profile `𝒟₁`:
`4b = 4·⌈log₂((k+1)d+1)⌉` with `d = 1`, i.e. `4·⌈log₂(k+2)⌉`. -/
def section96InnerDim (k : ℕ) : ℕ :=
  4 * Nat.clog 2 (k + 2)

/-- The explicit decoding degree used by the finite arbitrary-`k` §9.6 selector.

The first three `max` terms are the outer (dim-`5`) requirements (encoding gap,
power-reduction gap, decoding log-bound).  The last two terms are the inner
(dim-`4b`) requirements, pre-multiplied by `(k+1)` so that the inner decoding degree
`D₁ = ⌊d'/(k+1)⌋` still dominates the dim-`4b` decoding log-bound and power-reduction
gap after the floor division. -/
def section96GenericDecodingDegree (k j : ℕ) : ℕ :=
  max (k + 1)
    (max ((4 * Nat.clog 2 ((k + 1) + 1)) * (k + 1))
      (max
        (Nat.ceil
          ((12 : ℝ) * ((k + 1 : ℕ) : ℝ) * PCP.logNatSize (k + 1)))
        (max
          ((k + 1) *
            Nat.ceil
              ((12 : ℝ) * (((j + 1) * section96InnerDim k : ℕ) : ℝ) *
                PCP.logNatSize ((j + 1) * section96InnerDim k)))
          ((k + 1) *
            ((4 * Nat.clog 2 ((j + 1) * section96InnerDim k + 1)) *
              ((j + 1) * section96InnerDim k))))))

/-- A finite field-size lower bound sufficient for the arbitrary-`k` selector. -/
def section96GenericFieldBound (k decodingDegree : ℕ) : ℕ :=
  max (decodingDegree + 1)
    (max (2 * k + 2)
      (max (decodingDegree * (k + 1) + k + 1)
        (max (160 ^ 8) (5 * decodingDegree * 160 ^ 4))))

/-- A finite field-size lower bound sufficient for the **inner** dim-`4b` reader on the
§9.1 outer-target profile `𝒟₁` (dimension `m₁ = 4b`, decoding `D₁ = ⌊d'/(k+1)⌋`).

The three terms are the dim-`4b` `δ_min` requirements: the first-branch numerator gap
`D₁·(k+1) < |F| - k`, and the two second-branch root bounds
`(32m₁)^8 ≤ |F|` (so `(1/|F|)^{1/8} ≤ 1/(32m₁)`) and
`m₁·D₁·(32m₁)^4 ≤ |F|` (so `(m₁·D₁/|F|)^{1/4} ≤ 1/(32m₁)`), against the
conservative `(8,4)` branch coefficients. -/
def section96GenericInnerFieldBound (j innerDim innerDecodingDegree : ℕ) : ℕ :=
  max (2 * j + 2)
    (max (innerDecodingDegree * (j + 1) + j + 1)
      (max ((32 * innerDim) ^ 8)
        (innerDim * innerDecodingDegree * (32 * innerDim) ^ 4)))

/-! Max-projection lemmas for the generic field bounds.  With the `160^8` root floor,
proving these by `unfold …; omega` makes `omega`'s numeral evaluation hit kernel deep
recursion, while the projections stay symbolic. -/

theorem section96GenericFieldBound_decSucc_le (k D : ℕ) :
    D + 1 ≤ section96GenericFieldBound k D := le_max_left _ _

theorem section96GenericFieldBound_twoK_le (k D : ℕ) :
    2 * k + 2 ≤ section96GenericFieldBound k D :=
  le_max_of_le_right (le_max_left _ _)

theorem section96GenericFieldBound_gap_le (k D : ℕ) :
    D * (k + 1) + k + 1 ≤ section96GenericFieldBound k D :=
  le_max_of_le_right (le_max_of_le_right (le_max_left _ _))

theorem section96GenericFieldBound_root1_le (k D : ℕ) :
    160 ^ 8 ≤ section96GenericFieldBound k D :=
  le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))

theorem section96GenericFieldBound_root2_le (k D : ℕ) :
    5 * D * 160 ^ 4 ≤ section96GenericFieldBound k D :=
  le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

theorem section96GenericInnerFieldBound_twoJ_le (j iD iDec : ℕ) :
    2 * j + 2 ≤ section96GenericInnerFieldBound j iD iDec := le_max_left _ _

theorem section96GenericInnerFieldBound_gap_le (j iD iDec : ℕ) :
    iDec * (j + 1) + j + 1 ≤ section96GenericInnerFieldBound j iD iDec :=
  le_max_of_le_right (le_max_left _ _)

theorem section96GenericInnerFieldBound_root1_le (j iD iDec : ℕ) :
    (32 * iD) ^ 8 ≤ section96GenericInnerFieldBound j iD iDec :=
  le_max_of_le_right (le_max_of_le_right (le_max_left _ _))

theorem section96GenericInnerFieldBound_root2_le (j iD iDec : ℕ) :
    iD * iDec * (32 * iD) ^ 4 ≤ section96GenericInnerFieldBound j iD iDec :=
  le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

/-- Powers of two are eventually above every natural threshold, with positive exponent. -/
theorem section96_exists_pow_two_gt (B : ℕ) :
    ∃ τ : ℕ, 0 < τ ∧ B < 2 ^ τ := by
  let τ := Nat.clog 2 (B + 2)
  refine ⟨τ, ?_, ?_⟩
  · exact Nat.clog_pos (by norm_num : 1 < (2 : ℕ)) (by omega : 1 < B + 2)
  · have hle : B + 2 ≤ 2 ^ τ :=
      Nat.le_pow_clog (by norm_num : 1 < (2 : ℕ)) (B + 2)
    omega

/-- Powers of any base `p ≥ 2` are eventually above every natural threshold, with positive
exponent.  Reuses the base-`2` lemma since `2 ^ τ ≤ p ^ τ`. -/
theorem section96_exists_pow_gt (p B : ℕ) (hp : 2 ≤ p) :
    ∃ τ : ℕ, 0 < τ ∧ B < p ^ τ := by
  rcases section96_exists_pow_two_gt B with ⟨τ, hτ_pos, hτ⟩
  exact ⟨τ, hτ_pos, lt_of_lt_of_le hτ (Nat.pow_le_pow_left hp τ)⟩

/--
Choose a positive exponent whose `p`-power is just above `B`, with the standard
ceiling upper bound `p^τ ≤ p · (B + 2)`.

This is the quantitative form needed for Theorem 14's §9.6 size analysis: the selector
must not merely make `|K|` and `|F|` large enough for the error budgets, it must choose
them within one base-`p` step of the requested lower bound so the final graph size stays
almost linear.
-/
theorem section96_exists_pow_gt_le_mul_add_two (p B : ℕ) (hp : 2 ≤ p) :
    ∃ τ : ℕ, 0 < τ ∧ B < p ^ τ ∧ p ^ τ ≤ p * (B + 2) := by
  let τ := Nat.clog p (B + 2)
  have hp_lt : 1 < p := by omega
  have hτ_pos : 0 < τ :=
    Nat.clog_pos hp_lt (by omega : 1 < B + 2)
  have hle : B + 2 ≤ p ^ τ :=
    Nat.le_pow_clog hp_lt (B + 2)
  have hgt : B < p ^ τ := by omega
  have hpred : p ^ (τ - 1) < B + 2 := by
    simpa [τ] using Nat.pow_pred_clog_lt_self p (x := B + 2) (by omega)
  have hupper : p ^ τ ≤ p * (B + 2) := by
    calc
      p ^ τ = p ^ ((τ - 1) + 1) := by
        rw [Nat.sub_add_cancel hτ_pos]
      _ = p ^ (τ - 1) * p := by
        rw [pow_succ]
      _ ≤ (B + 2) * p := Nat.mul_le_mul_right p (le_of_lt hpred)
      _ = p * (B + 2) := by ring
  exact ⟨τ, hτ_pos, hgt, hupper⟩

/--
Upper bound for the §9.6 field card after the `g₂' = max 2 (max g₂ Bᵟ)` bump.

`|F| = K ^ g₂'` where `K = |𝕂|` and `g₂' = max 2 (max g₂ Bᵟ)`.  Since `max a b ≤ a + b`
for naturals, `g₂' ≤ 2 + g₂ + Bᵟ`, hence `K ^ g₂' ≤ K^2 · K^{g₂} · K^{Bᵟ}`.  Feeding the
two-sided `g₂` bound `K^{g₂} ≤ K · (B_F + 2)` gives the explicit paper-size bound

`|F| ≤ K^2 · (K · (B_F + 2)) · K^{Bᵟ}`,

which is `poly(K, B_F)` for the fixed Δ-budget exponent `Bᵟ`. -/
theorem section96_fieldCard_upper_of_g2bump
    (K Bd g₂ Bf : ℕ) (hK : 1 ≤ K)
    (hg₂_le : K ^ g₂ ≤ K * (Bf + 2)) :
    K ^ (max 2 (max g₂ Bd)) ≤ K ^ 2 * (K * (Bf + 2)) * K ^ Bd := by
  have hg₂'_le : max 2 (max g₂ Bd) ≤ 2 + g₂ + Bd := by omega
  calc
    K ^ (max 2 (max g₂ Bd)) ≤ K ^ (2 + g₂ + Bd) :=
      Nat.pow_le_pow_right hK hg₂'_le
    _ = K ^ 2 * K ^ g₂ * K ^ Bd := by
      rw [pow_add, pow_add]
    _ ≤ K ^ 2 * (K * (Bf + 2)) * K ^ Bd := by
      apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul_left _ hg₂_le

/-- The `c₀ = 12` target-dimension/log bound used by the §9.6 selector. -/
theorem section96_c0_dimension_bound_of_two_le (X : ℕ) (hX : 2 ≤ X) :
    ((4 * Nat.clog 2 (X + 1) : ℕ) : ℝ) ≤
      (12 : ℝ) * PCP.logNatSize X := by
  let c := Nat.clog 2 (X + 1)
  have hpowlt : 2 ^ 1 < X + 1 := by omega
  have hc_gt_one : 1 < c := by
    simpa [c] using
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < (2 : ℕ))).2 hpowlt
  have hc2 : 2 ≤ c := by omega
  have hX1 : 1 < X + 1 := by omega
  have hpred_lt : 2 ^ (c - 1) < X + 1 := by
    simpa [c] using Nat.pow_pred_clog_lt_self 2 hX1
  have hpow_le_X : 2 ^ (c - 1) ≤ X := by omega
  have hlog_mono :
      Real.log (((2 ^ (c - 1) : ℕ) : ℝ)) ≤ Real.log ((X : ℕ) : ℝ) := by
    apply Real.log_le_log
    · positivity
    · exact_mod_cast hpow_le_X
  have hlog_pow :
      Real.log (((2 ^ (c - 1) : ℕ) : ℝ)) =
        ((c - 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hlogX_ge :
      ((c - 1 : ℕ) : ℝ) * Real.log 2 ≤ PCP.logNatSize X := by
    unfold PCP.logNatSize
    rw [show X.max 2 = X from Nat.max_eq_left hX]
    simpa [hlog_pow] using hlog_mono
  have hlog2 : (8 : ℝ) ≤ 12 * Real.log 2 := section8_eight_le_twelve_log_two
  have hc_real : (4 : ℝ) * (c : ℝ) ≤ 8 * ((c - 1 : ℕ) : ℝ) := by
    have hcsub : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
    rw [hcsub]
    exact section8_four_mul_le_eight_mul_pred_of_two_le
      (show (2 : ℝ) ≤ (c : ℝ) by exact_mod_cast hc2)
  calc
    ((4 * Nat.clog 2 (X + 1) : ℕ) : ℝ)
        = 4 * (c : ℝ) := by simp [c]
    _ ≤ 8 * ((c - 1 : ℕ) : ℝ) := hc_real
    _ ≤ (12 * Real.log 2) * ((c - 1 : ℕ) : ℝ) := by
      exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    _ = 12 * (((c - 1 : ℕ) : ℝ) * Real.log 2) := by ring
    _ ≤ 12 * PCP.logNatSize X :=
        section8_twelve_mul_le_twelve_mul hlogX_ge

/-- The explicit decoding degree satisfies the §9.6 log lower bound. -/
theorem section96GenericDecodingDegree_decoding_condition (k j : ℕ) :
    ((section96GenericDecodingDegree k j : ℕ) : ℝ) ≥
      (12 : ℝ) * (((k + 1) * 1 : ℕ) : ℝ) *
        PCP.logNatSize ((k + 1) * 1) := by
  have hceil :
      (12 : ℝ) * ((k + 1 : ℕ) : ℝ) * PCP.logNatSize (k + 1) ≤
        (Nat.ceil
          ((12 : ℝ) * ((k + 1 : ℕ) : ℝ) * PCP.logNatSize (k + 1)) : ℝ) :=
    Nat.le_ceil _
  have hD :
      Nat.ceil
          ((12 : ℝ) * ((k + 1 : ℕ) : ℝ) * PCP.logNatSize (k + 1)) ≤
        section96GenericDecodingDegree k j := by
    unfold section96GenericDecodingDegree
    omega
  have hDreal :
      (Nat.ceil
          ((12 : ℝ) * ((k + 1 : ℕ) : ℝ) * PCP.logNatSize (k + 1)) : ℝ) ≤
        (section96GenericDecodingDegree k j : ℝ) := by
    exact_mod_cast hD
  simpa [Nat.mul_one, ge_iff_le] using hceil.trans hDreal

/-- The explicit decoding degree dominates the §12 power-reduction gap. -/
theorem section96GenericDecodingDegree_power_gap (k j : ℕ) :
    (4 * Nat.clog 2 (((k + 1) * 1) + 1)) * ((k + 1) * 1) ≤
      section96GenericDecodingDegree k j := by
  have h : (4 * Nat.clog 2 ((k + 1) + 1)) * (k + 1) ≤
      section96GenericDecodingDegree k j := by
    unfold section96GenericDecodingDegree
    exact le_max_of_le_right (le_max_left _ _)
  simpa [Nat.mul_one] using h

/-- The explicit decoding degree dominates the unreduced encoding degree. -/
theorem section96GenericDecodingDegree_encoding_gap (k j : ℕ) :
    (k + 1) * 1 ≤ section96GenericDecodingDegree k j := by
  unfold section96GenericDecodingDegree
  omega

/-- The dim-`4b` inner reader dimension is at least `8` once `1 ≤ k`
(`k + 2 ≥ 3`, so `⌈log₂(k+2)⌉ ≥ ⌈log₂ 3⌉ = 2`, hence `4·2 = 8 ≤ 4b`). -/
theorem section96InnerDim_ge_eight {k : ℕ} (hk : 1 ≤ k) :
    8 ≤ section96InnerDim k := by
  unfold section96InnerDim
  have hclog : 2 ≤ Nat.clog 2 (k + 2) := by
    calc 2 = Nat.clog 2 3 := by decide
      _ ≤ Nat.clog 2 (k + 2) := Nat.clog_mono_right 2 (by omega)
  omega

/-- `2 ≤ (k+1)·(4b)` once `1 ≤ k` (the inner "`(k+1)d`" analog, used as the `c₀`
dimension-bound input `X` and as a `Nat.le_div` numerator). -/
theorem section96_two_le_kPlusOne_mul_innerDim {k j : ℕ} (hk : 1 ≤ k) :
    2 ≤ (j + 1) * section96InnerDim k := by
  have h8 := section96InnerDim_ge_eight hk
  calc
    2 ≤ 1 * section96InnerDim k := by omega
    _ ≤ (j + 1) * section96InnerDim k :=
      Nat.mul_le_mul_right _ (by omega : 1 ≤ j + 1)

/-- The selected decoding degree dominates the `(k+1)`-scaled dim-`4b` decoding
log-bound: `(k+1)·⌈12·(k+1)·(4b)·log((k+1)·(4b))⌉ ≤ d'`. -/
theorem section96GenericDecodingDegree_inner_scaled_decoding (k j : ℕ) :
    (k + 1) *
        Nat.ceil
          ((12 : ℝ) * (((j + 1) * section96InnerDim k : ℕ) : ℝ) *
            PCP.logNatSize ((j + 1) * section96InnerDim k)) ≤
      section96GenericDecodingDegree k j := by
  unfold section96GenericDecodingDegree
  exact le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))

/-- The selected decoding degree dominates the `(k+1)`-scaled dim-`4b`
power-reduction gap. -/
theorem section96GenericDecodingDegree_inner_scaled_power (k j : ℕ) :
    (k + 1) *
        ((4 * Nat.clog 2 ((j + 1) * section96InnerDim k + 1)) *
          ((j + 1) * section96InnerDim k)) ≤
      section96GenericDecodingDegree k j := by
  unfold section96GenericDecodingDegree
  exact le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

/-- The dim-`4b` inner decoding degree `D₁ = ⌊d'/(k+1)⌋` satisfies the inner
decoding log-bound `D₁ ≥ 12·(j+1)·(4b)·log((j+1)·(4b))` (inner arity `j = k + T(Δ)`). -/
theorem section96GenericDecodingDegree_inner_decoding_condition (k j : ℕ) :
    ((section96GenericDecodingDegree k j / (k + 1) : ℕ) : ℝ) ≥
      (12 : ℝ) * (((j + 1) * section96InnerDim k : ℕ) : ℝ) *
        PCP.logNatSize ((j + 1) * section96InnerDim k) := by
  set Q : ℕ :=
    Nat.ceil
      ((12 : ℝ) * (((j + 1) * section96InnerDim k : ℕ) : ℝ) *
        PCP.logNatSize ((j + 1) * section96InnerDim k)) with hQ
  have hQdiv : Q ≤ section96GenericDecodingDegree k j / (k + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < k + 1)]
    rw [Nat.mul_comm]
    exact section96GenericDecodingDegree_inner_scaled_decoding k j
  have hceil :
      (12 : ℝ) * (((j + 1) * section96InnerDim k : ℕ) : ℝ) *
          PCP.logNatSize ((j + 1) * section96InnerDim k) ≤ (Q : ℝ) :=
    Nat.le_ceil _
  have hQreal : (Q : ℝ) ≤ ((section96GenericDecodingDegree k j / (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast hQdiv
  exact ge_iff_le.mpr (hceil.trans hQreal)

/-- The dim-`4b` inner decoding degree dominates the inner power-reduction gap. -/
theorem section96GenericDecodingDegree_inner_power_gap (k j : ℕ) :
    (4 * Nat.clog 2 ((j + 1) * section96InnerDim k + 1)) *
        ((j + 1) * section96InnerDim k) ≤
      section96GenericDecodingDegree k j / (k + 1) := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < k + 1), Nat.mul_comm]
  exact section96GenericDecodingDegree_inner_scaled_power k j

/-- The dim-`4b` inner decoding degree dominates the inner encoding gap
`(j+1)·(4b) ≤ D₁` (since `4·⌈log₂(·+1)⌉ ≥ 1`, this is dominated by the power gap). -/
theorem section96GenericDecodingDegree_inner_encoding_gap (k j : ℕ) :
    (j + 1) * section96InnerDim k ≤
      section96GenericDecodingDegree k j / (k + 1) := by
  have hpow := section96GenericDecodingDegree_inner_power_gap k j
  have hInnerPos : 0 < section96InnerDim k := by
    unfold section96InnerDim
    have : 0 < Nat.clog 2 (k + 2) := Nat.clog_pos (by norm_num) (by omega)
    omega
  have h1 : 1 ≤ 4 * Nat.clog 2 ((j + 1) * section96InnerDim k + 1) := by
    have : 1 ≤ Nat.clog 2 ((j + 1) * section96InnerDim k + 1) := by
      apply Nat.clog_pos (by norm_num)
      have : 0 < (j + 1) * section96InnerDim k := by
        apply Nat.mul_pos (by omega) hInnerPos
      omega
    omega
  calc (j + 1) * section96InnerDim k
      = 1 * ((j + 1) * section96InnerDim k) := by ring
    _ ≤ (4 * Nat.clog 2 ((j + 1) * section96InnerDim k + 1)) *
          ((j + 1) * section96InnerDim k) := Nat.mul_le_mul_right _ h1
    _ ≤ section96GenericDecodingDegree k j / (k + 1) := hpow

/-- Explicit capped `Δ` selector for §9.6.  It is the prescribed lower budget together with
one fixed family-dependent threshold from the linear lower bound `c·Δ ≤ T(Δ)`.  This gives the
paper's `Δ ≤ poly(1/ε)`: once `DeltaMin` is polynomial in `1/ε`, this selected `Δ` is too, up to
the fixed profile constant. -/
noncomputable def section96DeltaChoice (profile : RightDegreeReductionProfile) (DeltaMin : ℕ) :
    ℕ :=
  max (max DeltaMin (Nat.ceil ((1 : ℝ) / profile.T_theta_linear.choose) + 1))
    -- τ-absorption floor (Corollary 17): `Δ ≥ (1/c)·B^{1/(1-α)}` so the linear lower
    -- bound `T(Δ) ≥ c·Δ ≥ B^{1/(1-α)}` forces `T(Δ)^{1-α} ≥ B`, i.e. `τ = 1/T^{1-α} ≤ 1/B`,
    -- the §16 outer-absorption floor at base `B = section96AbsorbBase`.
    (Nat.ceil ((1 : ℝ) / profile.T_theta_linear.choose *
      Real.rpow (2 * section96AbsorbBase) (1 / (1 - profile.alpha))) + 1)

/-- The §9.6 `Δ` choice forces the τ-absorption floor `Real.rpow (2B) (1/(1-α)) ≤ T(Δ)`, hence
`τ = 1/T(Δ)^{1-α} ≤ 1/(2B) < 1/B` at base `B = section96AbsorbBase` (Corollary 17). -/
theorem section96DeltaChoice_T_rpow_ge
    (profile : RightDegreeReductionProfile) (DeltaMin : ℕ) :
    Real.rpow (2 * section96AbsorbBase) (1 / (1 - profile.alpha)) ≤
      (profile.T (section96DeltaChoice profile DeltaMin) : ℝ) := by
  classical
  set c : ℝ := profile.T_theta_linear.choose with hcdef
  obtain ⟨hc, _hC, hlin⟩ := profile.T_theta_linear.choose_spec.choose_spec
  have hc_pos : 0 < c := by rw [hcdef]; exact hc
  set M : ℝ := Real.rpow (2 * section96AbsorbBase) (1 / (1 - profile.alpha)) with hMdef
  have hMpos : 0 < M := Real.rpow_pos_of_pos (by
    have := section96AbsorbBase_pos; positivity) _
  -- Δ ≥ ⌈(1/c)·M⌉ + 1 > (1/c)·M
  have hfloor_le : Nat.ceil ((1 : ℝ) / c * M) + 1 ≤ section96DeltaChoice profile DeltaMin := by
    unfold section96DeltaChoice; rw [hcdef]; exact le_max_right _ _
  have hDelta_gt : (1 : ℝ) / c * M < (section96DeltaChoice profile DeltaMin : ℝ) := by
    have h1 : (1 : ℝ) / c * M ≤ (Nat.ceil ((1 : ℝ) / c * M) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil ((1 : ℝ) / c * M) : ℕ) : ℝ) <
        ((Nat.ceil ((1 : ℝ) / c * M) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    have h3 : ((Nat.ceil ((1 : ℝ) / c * M) + 1 : ℕ) : ℝ) ≤
        (section96DeltaChoice profile DeltaMin : ℝ) := by exact_mod_cast hfloor_le
    linarith
  have hDelta_one : 1 ≤ section96DeltaChoice profile DeltaMin := by
    have : 1 ≤ Nat.ceil ((1 : ℝ) / c * M) + 1 := Nat.succ_le_succ (Nat.zero_le _)
    rw [hcdef] at this
    exact le_trans this hfloor_le
  -- T(Δ) ≥ c·Δ > c·(1/c·M) = M
  have hTreal : c * (section96DeltaChoice profile DeltaMin : ℝ) ≤
      (profile.T (section96DeltaChoice profile DeltaMin) : ℝ) := by
    rw [hcdef]; exact (hlin (section96DeltaChoice profile DeltaMin) hDelta_one).1
  have hMlt : M < c * (section96DeltaChoice profile DeltaMin : ℝ) := by
    have := mul_lt_mul_of_pos_left hDelta_gt hc_pos
    rw [show c * ((1 : ℝ) / c * M) = M by field_simp] at this
    exact this
  linarith

/-- **§9.6 τ-absorption from the `Δ` choice (Corollary 17).**  The `Δ`-floor in
`section96DeltaChoice` forces `T(Δ)^{1-α} ≥ 2B` (`B = section96AbsorbBase`), hence
`τ = 1/T(Δ)^{1-α} ≤ 1/(2B) < 1/B`.  Stated separately from the grid selector so the
cast/arithmetic steps elaborate in a small lemma. -/
theorem section96_tau_absorb_of_DeltaChoice
    (profile : RightDegreeReductionProfile) (DeltaMin : ℕ)
    (hT_pos : 0 < profile.T (section96DeltaChoice profile DeltaMin)) :
    (1 : ℝ) / Real.rpow (profile.T (section96DeltaChoice profile DeltaMin) : ℝ)
        (1 - profile.alpha) <
      (1 : ℝ) / section96AbsorbBase := by
  set Delta : ℕ := section96DeltaChoice profile DeltaMin with hDeltaDef
  have hBaseR : (1 : ℝ) ≤ (section96AbsorbBase : ℝ) := by
    have := four_le_section96AbsorbBase
    exact_mod_cast (by omega : 1 ≤ section96AbsorbBase)
  have hBposR : (0 : ℝ) < (section96AbsorbBase : ℝ) := by linarith
  have h2BR : (1 : ℝ) ≤ (2 : ℝ) * (section96AbsorbBase : ℝ) := by linarith
  have hle2 : (1 : ℝ) / Real.rpow (profile.T Delta : ℝ) (1 - profile.alpha) ≤
      (1 : ℝ) / ((2 : ℝ) * (section96AbsorbBase : ℝ)) :=
    rightDegreeReduction_invT_le_of_T_large profile Delta ((2 : ℝ) * (section96AbsorbBase : ℝ))
      h2BR hT_pos (section96DeltaChoice_T_rpow_ge profile DeltaMin)
  have hstrict :
      (1 : ℝ) / ((2 : ℝ) * (section96AbsorbBase : ℝ)) < (1 : ℝ) / section96AbsorbBase := by
    exact section8_inv_two_mul_lt_inv hBposR
  linarith

/-- The explicit §9.6 `Δ` choice meets the lower budget, is positive, and makes `T Δ > 1`. -/
theorem section96DeltaChoice_bounds
    (profile : RightDegreeReductionProfile) (DeltaMin : ℕ) :
    DeltaMin ≤ section96DeltaChoice profile DeltaMin ∧
      0 < section96DeltaChoice profile DeltaMin ∧
      1 < profile.T (section96DeltaChoice profile DeltaMin) := by
  classical
  set c : ℝ := profile.T_theta_linear.choose with hcdef
  obtain ⟨hc, _hC, hlin⟩ := profile.T_theta_linear.choose_spec.choose_spec
  have hc_pos : 0 < c := by
    rw [hcdef]
    exact hc
  have hDelta_min : DeltaMin ≤ section96DeltaChoice profile DeltaMin := by
    unfold section96DeltaChoice
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hthreshold_pos :
      0 < Nat.ceil ((1 : ℝ) / profile.T_theta_linear.choose) + 1 := Nat.succ_pos _
  have hDelta_pos : 0 < section96DeltaChoice profile DeltaMin := by
    unfold section96DeltaChoice
    exact lt_of_lt_of_le hthreshold_pos (le_trans (le_max_right _ _) (le_max_left _ _))
  have hDelta_one : 1 ≤ section96DeltaChoice profile DeltaMin :=
    Nat.succ_le_of_lt hDelta_pos
  have hceil_lt :
      ((Nat.ceil ((1 : ℝ) / c) : ℕ) : ℝ) <
        ((Nat.ceil ((1 : ℝ) / c) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_succ_self (Nat.ceil ((1 : ℝ) / c))
  have hthreshold_lt :
      (1 : ℝ) / c < ((Nat.ceil ((1 : ℝ) / c) + 1 : ℕ) : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) hceil_lt
  have hchoice_ge_threshold :
      Nat.ceil ((1 : ℝ) / profile.T_theta_linear.choose) + 1 ≤
        section96DeltaChoice profile DeltaMin := by
    unfold section96DeltaChoice
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hchoice_ge_threshold_real :
      ((Nat.ceil ((1 : ℝ) / c) + 1 : ℕ) : ℝ) ≤
        (section96DeltaChoice profile DeltaMin : ℝ) := by
    rw [hcdef]
    exact_mod_cast hchoice_ge_threshold
  have hDelta_inv : (1 : ℝ) / c < (section96DeltaChoice profile DeltaMin : ℝ) :=
    lt_of_lt_of_le hthreshold_lt hchoice_ge_threshold_real
  have hmul : (1 : ℝ) < c * (section96DeltaChoice profile DeltaMin : ℝ) := by
    calc
      (1 : ℝ) = c * ((1 : ℝ) / c) := by field_simp [ne_of_gt hc_pos]
      _ < c * (section96DeltaChoice profile DeltaMin : ℝ) :=
          mul_lt_mul_of_pos_left hDelta_inv hc_pos
  have hTreal :
      c * (section96DeltaChoice profile DeltaMin : ℝ) ≤
        (profile.T (section96DeltaChoice profile DeltaMin) : ℝ) :=
    by
      rw [hcdef]
      exact (hlin (section96DeltaChoice profile DeltaMin) hDelta_one).1
  exact ⟨hDelta_min, hDelta_pos, by exact_mod_cast lt_of_lt_of_le hmul hTreal⟩

/-- A bounded prime selector for §9.6.  Bertrand's postulate supplies a prime above the
requested lower bound but at most twice `max 1 pmin`; this gives the paper's
`|L| = p ≤ poly(1/ε)` for the right-alphabet bound. -/
theorem section96_exists_bounded_prime_ge (pmin : ℕ) :
    ∃ p : ℕ, pmin ≤ p ∧ p ≤ 2 * max 1 pmin ∧ Nat.Prime p := by
  let pmin' : ℕ := max 1 pmin
  have hpmin'_ne : pmin' ≠ 0 := by
    dsimp [pmin']
    omega
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul pmin' hpmin'_ne
  refine ⟨p, ?_, hp_le, hp_prime⟩
  have hpmin_le : pmin ≤ pmin' := by
    dsimp [pmin']
    exact le_max_right _ _
  exact le_trans hpmin_le (le_of_lt hp_gt)

/-- Linear growth of a right-degree-reduction profile lets us choose `Δ` above any prescribed
natural lower bound while still satisfying `1 < T Δ`. -/
theorem section96_exists_Delta_ge_T_gt_one
    (profile : RightDegreeReductionProfile) (DeltaMin : ℕ) :
    ∃ Delta : ℕ, DeltaMin ≤ Delta ∧ 0 < Delta ∧ 1 < profile.T Delta := by
  rcases profile.T_theta_linear with ⟨c, _, hc, _, hlin⟩
  rcases exists_nat_gt (max (DeltaMin : ℝ) (1 / c)) with ⟨Delta, hDelta⟩
  have hDelta_min_real : (DeltaMin : ℝ) < Delta :=
    lt_of_le_of_lt (le_max_left _ _) hDelta
  have hDelta_min : DeltaMin ≤ Delta := by
    exact_mod_cast le_of_lt hDelta_min_real
  have hDelta_pos_real : (0 : ℝ) < Delta := by
    have hmin_nonneg : (0 : ℝ) ≤ DeltaMin := by positivity
    exact lt_of_le_of_lt (le_trans hmin_nonneg (le_max_left _ _)) hDelta
  have hDelta_pos : 0 < Delta := by exact_mod_cast hDelta_pos_real
  have hDelta_one : 1 ≤ Delta := Nat.succ_le_of_lt hDelta_pos
  have hDelta_inv : (1 : ℝ) / c < Delta :=
    lt_of_le_of_lt (le_max_right _ _) hDelta
  have hmul : (1 : ℝ) < c * (Delta : ℝ) := by
    have hmul' := mul_lt_mul_of_pos_left hDelta_inv hc
    field_simp [ne_of_gt hc] at hmul'
    exact hmul'
  have hTreal : c * (Delta : ℝ) ≤ (profile.T Delta : ℝ) := (hlin Delta hDelta_one).1
  exact ⟨Delta, hDelta_min, hDelta_pos, by exact_mod_cast lt_of_lt_of_le hmul hTreal⟩

/-- Reduced `δ_min` is `< 1` once the base threshold is `< 1` and `T Δ > 1`. -/
theorem section96_rightDegreeReductionDeltaMin_lt_one
    (profile : RightDegreeReductionProfile) {Delta : ℕ} (hT : 1 < profile.T Delta)
    {deltaMin : ℝ} (hdelta_nonneg : 0 ≤ deltaMin) (hdelta_lt : deltaMin < 1) :
    rightDegreeReductionDeltaMin profile Delta deltaMin < 1 := by
  rw [rightDegreeReductionDeltaMin]
  refine max_lt ?_ ?_
  · rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hdelta_nonneg hdelta_lt
  · have hα : (0 : ℝ) < 1 - profile.alpha := by linarith [profile.alpha_lt_one]
    have h1lt : (1 : ℝ) < Real.rpow (profile.T Delta : ℝ) (1 - profile.alpha) :=
      Real.one_lt_rpow (by exact_mod_cast hT) hα
    exact (div_lt_one (lt_trans one_pos h1lt)).mpr h1lt

/-- Casted natural quotient bound used by the finite §9.6 selector. -/
theorem section96_nat_div_le_inv_of_mul_le {a b c : ℕ}
    (hb : 0 < b) (hc : 0 < c) (h : a * c ≤ b) :
    ((a : ℝ) / (b : ℝ)) ≤ (1 : ℝ) / (c : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hR : (a : ℝ) * (c : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  field_simp [ne_of_gt hbR, ne_of_gt hcR]
  linarith

/-- Coefficient-branch absorber for the conservative `(8,4)` threshold: if both
second-branch roots are `≤ 1/(32m)` then `m·(8r₁ + 4r₂) ≤ 3/8`. -/
theorem section96_coeff_branch_le_three_eighths {m r1 r2 : ℝ} (hm : 1 ≤ m)
    (h1 : r1 ≤ 1 / (32 * m)) (h2 : r2 ≤ 1 / (32 * m)) :
    m * (8 * r1 + 4 * r2) ≤ 3 / 8 := by
  have hm0 : (0 : ℝ) < m := by linarith
  have hsum : 8 * r1 + 4 * r2 ≤ 12 * (1 / (32 * m)) := by linarith
  calc m * (8 * r1 + 4 * r2) ≤ m * (12 * (1 / (32 * m))) :=
        mul_le_mul_of_nonneg_left hsum hm0.le
    _ = 3 / 8 := by field_simp; ring

/-- **Inner dim-`4b` `δ_min < 1`.** For a Reed-Muller profile `p` with
dimension `m₁ ≥ 1`, decoding degree `D₁`, and field size large enough
(`section96GenericInnerFieldBound`-style: `D₁(k+1) < |F| - k`, `(32m₁)^8 ≤ |F|`, and
`m₁·D₁·(32m₁)^4 ≤ |F|`), the RM-LPR point-reader threshold `rmLeftPointReaderDeltaMin p k`
is `< 1`.  Both second-branch roots are bounded by `1/(32m₁)`, so the conservative
`(8,4)`-weighted bracketed sum gives second branch `≤ 3/8 < 1`; the first branch is `< 1`
by the gap. -/
theorem section96_innerDeltaMin_lt_one
    (p : ReedMullerDomainProfile) (k m₁ D₁ : ℕ)
    (hdim : p.dimension = m₁) (hdec : p.decodingDegree = D₁)
    (hm₁ : 1 ≤ m₁)
    (hfirst : D₁ * (k + 1) + k < p.fieldCard)
    (hroot1 : (32 * m₁) ^ 8 ≤ p.fieldCard)
    (hroot2 : m₁ * D₁ * (32 * m₁) ^ 4 ≤ p.fieldCard) :
    rmLeftPointReaderDeltaMin p k < 1 := by
  have hFpos : 0 < p.fieldCard := Nat.zero_lt_of_lt p.one_lt_fieldCard
  have hm₁pos : 0 < (32 * m₁) := by omega
  unfold rmLeftPointReaderDeltaMin
  rw [hdim, hdec]
  apply max_lt
  · -- first branch: √(D₁(k+1)/(|F|-k)) < 1
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    apply Real.sqrt_lt_sqrt (by positivity)
    have hden : 0 < ((p.fieldCard - k : ℕ) : ℝ) := by
      have : 0 < p.fieldCard - k := by omega
      exact_mod_cast this
    rw [div_lt_one hden]
    have : (D₁ * (k + 1) : ℕ) < (p.fieldCard - k : ℕ) := by omega
    exact_mod_cast this
  · -- second branch: m₁·(8·(1/|F|)^{1/8} + 4·(m₁·D₁/|F|)^{1/4}) ≤ 3/8 < 1
    have hroot1' :
        Real.rpow ((1 : ℝ) / (p.fieldCard : ℝ)) (1 / 8) ≤ 1 / (32 * (m₁ : ℝ)) := by
      rw [show (1 / 8 : ℝ) = (1 : ℝ) / ((8 : ℕ) : ℝ) from by norm_num]
      have hb : (0 : ℝ) < 32 * (m₁ : ℝ) := by positivity
      apply rpow_one_div_le_of_le _ (by positivity) (32 * (m₁ : ℝ)) hb 8 (by norm_num)
      have hbase := section96_nat_div_le_inv_of_mul_le
        (a := 1) (b := p.fieldCard) (c := (32 * m₁) ^ 8)
        hFpos (by positivity) (by simpa using hroot1)
      have hcast : (((32 * m₁) ^ 8 : ℕ) : ℝ) = (32 * (m₁ : ℝ)) ^ 8 := by push_cast; ring
      rw [hcast] at hbase
      simpa using hbase
    have hroot2' :
        Real.rpow (((m₁ * D₁ : ℕ) : ℝ) / (p.fieldCard : ℝ)) (1 / 4) ≤
          1 / (32 * (m₁ : ℝ)) := by
      rw [show (1 / 4 : ℝ) = (1 : ℝ) / ((4 : ℕ) : ℝ) from by norm_num]
      have hb : (0 : ℝ) < 32 * (m₁ : ℝ) := by positivity
      apply rpow_one_div_le_of_le _ (by positivity) (32 * (m₁ : ℝ)) hb 4 (by norm_num)
      have hbase := section96_nat_div_le_inv_of_mul_le
        (a := m₁ * D₁) (b := p.fieldCard) (c := (32 * m₁) ^ 4)
        hFpos (by positivity) (by simpa [Nat.mul_assoc] using hroot2)
      have hcast : (((32 * m₁) ^ 4 : ℕ) : ℝ) = (32 * (m₁ : ℝ)) ^ 4 := by push_cast; ring
      rw [hcast] at hbase
      simpa using hbase
    have hm₁R : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
    calc (m₁ : ℝ) *
            (8 * Real.rpow ((1 : ℝ) / (p.fieldCard : ℝ)) (1 / 8) +
              4 * Real.rpow (((m₁ * D₁ : ℕ) : ℝ) / (p.fieldCard : ℝ)) (1 / 4))
          ≤ 3 / 8 :=
            section96_coeff_branch_le_three_eighths hm₁R hroot1' hroot2'
      _ < 1 := by norm_num

/--
The §9.6 selected parameters coupled to a concrete Theorem 14 instance.

`Section96SelectedParameters` is the record the realizations use; this structure records the
two equalities needed to run the §9.1/§9.2 constructions for a specified tuple arity
`k` and tuple count `N`, rather than for an anonymous selected pair. -/
structure Section96SelectedParametersFor
    (profile : RightDegreeReductionProfile)
    (α : ℝ) (n k N : ℕ) (ε : ℝ) where
  selected : Section96SelectedParameters 12 profile
  tupleArity_eq : selected.tupleArity = k
  tupleCount_eq : selected.tupleCount = N

namespace Section96SelectedParametersFor

variable {profile : RightDegreeReductionProfile}
variable {α ε : ℝ} {n k N : ℕ}

@[simp] theorem selected_tupleArity
    (sel : Section96SelectedParametersFor profile α n k N ε) :
    sel.selected.tupleArity = k :=
  sel.tupleArity_eq

@[simp] theorem selected_tupleCount
    (sel : Section96SelectedParametersFor profile α n k N ε) :
    sel.selected.tupleCount = N :=
  sel.tupleCount_eq

/-- Forget the Theorem 14 coupling and build the §9.1 outer input. -/
def toOuterRealization (sel : Section96SelectedParametersFor profile α n k N ε) :
    Σ input : Lemma91OuterRMRRConstructionInput 12 profile,
      Lemma91OuterRMRRDomainRealization input :=
  sel.selected.toOuterRealization

/-- Forget the Theorem 14 coupling and build the §9.2 inner input. -/
def toInnerRealization (sel : Section96SelectedParametersFor profile α n k N ε) :
    Σ input : Lemma92InnerRMRPRConstructionInput 12 profile,
      Lemma92InnerRMRPRDomainRealization input :=
  sel.selected.toInnerRealization

end Section96SelectedParametersFor


/-! ### §9.6 grid decoding degree (paper `d = (h-1)m`)

The §9.6 grid selector runs the §9.1/§9.2 constructions on a Reed–Muller source whose encoding
degree is the paper's grid degree `d = m·(h-1)` rather than `d = 1`.  Every degree
budget (the §9.5 decoding `q`-condition, the §12 power-reduction gap, and the two inner dim-`4b`
analogues) is a lower bound on the decoding degree `d'` that scales with `d`.  The definition
below is a single `d'` that dominates all of them, so the budgets follow from `le_max`
monotonicity as for `section96GenericDecodingDegree` at `d = 1`.

`section96GridInnerDim k d = 4·⌈log₂((k+1)d+1)⌉` is the dim-`4b` inner reader dimension on the
grid outer-target profile `𝒟₁` (at grid encoding degree `d`); it specializes to
`section96InnerDim k` at `d = 1`. -/

/-- The dim-`4b` inner reader dimension on the grid outer-target profile `𝒟₁` (at grid encoding
degree `d`): `4b = 4·⌈log₂((k+1)d+1)⌉`.  Specializes to `section96InnerDim k` at `d = 1`. -/
def section96GridInnerDim (k d : ℕ) : ℕ :=
  4 * Nat.clog 2 ((k + 1) * d + 1)

/-- The grid decoding degree `d'`, a `max` of every degree budget the §9.6 grid selector needs,
with grid encoding degree `d = m·(h-1)` and inner arity `j = k + T(Δ)`.

The outermost `max` term is the §9.5 `lemma93PolyQ` product bound at grid degree
`d`: `d · (1+k+⌈log₂(d+2)⌉+Δ)^4` (the `decoding_condition` of Lemma 9.5).  The next
three terms are the outer (dim-`5`/dim-`m`) requirements at grid degree `d`: the encoding gap
`(k+1)d`, the power-reduction gap `(4·⌈log₂((k+1)d+1)⌉)·(k+1)d`, and the §9.5 decoding log-bound
`⌈12·(k+1)d·log((k+1)d)⌉`.  The last two terms are the inner (dim-`4b`) requirements,
pre-multiplied by `(k+1)d` so that the inner decoding degree `D₁ = ⌊d'/((k+1)d)⌋` still dominates
the dim-`4b` decoding log-bound and power-reduction gap after the floor division. -/
def section96GridDecodingDegree (k j d Delta : ℕ) : ℕ :=
  max (d * (1 + k + Nat.clog 2 (d + 2) + Delta) ^ 4)
  (max ((k + 1) * d)
    (max ((4 * Nat.clog 2 ((k + 1) * d + 1)) * ((k + 1) * d))
      (max
        (Nat.ceil
          ((12 : ℝ) * (((k + 1) * d : ℕ) : ℝ) * PCP.logNatSize ((k + 1) * d)))
        (max
          (((k + 1) * d) *
            Nat.ceil
              ((12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ) *
                PCP.logNatSize ((j + 1) * section96GridInnerDim k d)))
          (((k + 1) * d) *
            ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1)) *
              ((j + 1) * section96GridInnerDim k d)))))))

/-- The grid decoding degree dominates the §9.5 `lemma93PolyQ` product bound at grid degree `d`:
`d · (1+k+⌈log₂(d+2)⌉+Δ)^4 ≤ d'`.  This is the outermost `max` term. -/
theorem section96GridDecodingDegree_poly_product (k j d Delta : ℕ) :
    d * (1 + k + Nat.clog 2 (d + 2) + Delta) ^ 4 ≤
      section96GridDecodingDegree k j d Delta := by
  unfold section96GridDecodingDegree
  exact le_max_left _ _

/-- The grid decoding degree dominates the §9.5 decoding log-bound at grid degree `d`. -/
theorem section96GridDecodingDegree_decoding_condition (k j d Delta : ℕ) :
    ((section96GridDecodingDegree k j d Delta : ℕ) : ℝ) ≥
      (12 : ℝ) * (((k + 1) * d : ℕ) : ℝ) *
        PCP.logNatSize ((k + 1) * d) := by
  have hceil :
      (12 : ℝ) * (((k + 1) * d : ℕ) : ℝ) * PCP.logNatSize ((k + 1) * d) ≤
        (Nat.ceil
          ((12 : ℝ) * (((k + 1) * d : ℕ) : ℝ) * PCP.logNatSize ((k + 1) * d)) : ℝ) :=
    Nat.le_ceil _
  have hD :
      Nat.ceil
          ((12 : ℝ) * (((k + 1) * d : ℕ) : ℝ) * PCP.logNatSize ((k + 1) * d)) ≤
        section96GridDecodingDegree k j d Delta := by
    unfold section96GridDecodingDegree
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hDreal :
      (Nat.ceil
          ((12 : ℝ) * (((k + 1) * d : ℕ) : ℝ) * PCP.logNatSize ((k + 1) * d)) : ℝ) ≤
        (section96GridDecodingDegree k j d Delta : ℝ) := by
    exact_mod_cast hD
  exact ge_iff_le.mpr (hceil.trans hDreal)

/-- The grid decoding degree dominates the §12 power-reduction gap at grid degree `d`. -/
theorem section96GridDecodingDegree_power_gap (k j d Delta : ℕ) :
    (4 * Nat.clog 2 ((k + 1) * d + 1)) * ((k + 1) * d) ≤
      section96GridDecodingDegree k j d Delta := by
  unfold section96GridDecodingDegree
  exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))

/-- The grid decoding degree dominates the (unreduced) grid encoding degree `(k+1)d`. -/
theorem section96GridDecodingDegree_encoding_gap (k j d Delta : ℕ) :
    (k + 1) * d ≤ section96GridDecodingDegree k j d Delta := by
  unfold section96GridDecodingDegree
  exact le_max_of_le_right (le_max_left _ _)

/-- The grid decoding degree dominates the `(k+1)d`-scaled dim-`4b` decoding log-bound. -/
theorem section96GridDecodingDegree_inner_scaled_decoding (k j d Delta : ℕ) :
    ((k + 1) * d) *
        Nat.ceil
          ((12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ) *
            PCP.logNatSize ((j + 1) * section96GridInnerDim k d)) ≤
      section96GridDecodingDegree k j d Delta := by
  unfold section96GridDecodingDegree
  exact le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))

/-- The grid decoding degree dominates the `(k+1)d`-scaled dim-`4b` power-reduction gap. -/
theorem section96GridDecodingDegree_inner_scaled_power (k j d Delta : ℕ) :
    ((k + 1) * d) *
        ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1)) *
          ((j + 1) * section96GridInnerDim k d)) ≤
      section96GridDecodingDegree k j d Delta := by
  unfold section96GridDecodingDegree
  exact le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))

/-- The grid inner decoding degree `D₁ = ⌊d'/((k+1)d)⌋` satisfies the inner decoding log-bound. -/
theorem section96GridDecodingDegree_inner_decoding_condition {k d : ℕ} (j Delta : ℕ)
    (hkd : 0 < (k + 1) * d) :
    ((section96GridDecodingDegree k j d Delta / ((k + 1) * d) : ℕ) : ℝ) ≥
      (12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ) *
        PCP.logNatSize ((j + 1) * section96GridInnerDim k d) := by
  set Q : ℕ :=
    Nat.ceil
      ((12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ) *
        PCP.logNatSize ((j + 1) * section96GridInnerDim k d)) with hQ
  have hQdiv : Q ≤ section96GridDecodingDegree k j d Delta / ((k + 1) * d) := by
    rw [Nat.le_div_iff_mul_le hkd, Nat.mul_comm]
    exact section96GridDecodingDegree_inner_scaled_decoding k j d Delta
  have hceil :
      (12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ) *
          PCP.logNatSize ((j + 1) * section96GridInnerDim k d) ≤ (Q : ℝ) :=
    Nat.le_ceil _
  have hQreal :
      (Q : ℝ) ≤ ((section96GridDecodingDegree k j d Delta / ((k + 1) * d) : ℕ) : ℝ) := by
    exact_mod_cast hQdiv
  exact ge_iff_le.mpr (hceil.trans hQreal)

/-- The grid inner decoding degree dominates the inner power-reduction gap. -/
theorem section96GridDecodingDegree_inner_power_gap {k d : ℕ} (j Delta : ℕ)
    (hkd : 0 < (k + 1) * d) :
    (4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1)) *
        ((j + 1) * section96GridInnerDim k d) ≤
      section96GridDecodingDegree k j d Delta / ((k + 1) * d) := by
  rw [Nat.le_div_iff_mul_le hkd, Nat.mul_comm]
  exact section96GridDecodingDegree_inner_scaled_power k j d Delta

/-- The grid inner dimension is positive (`(k+1)d ≥ 1 ⇒ ⌈log₂(·+1)⌉ ≥ 1`). -/
theorem section96GridInnerDim_pos {k d : ℕ} (hkd : 0 < (k + 1) * d) :
    0 < section96GridInnerDim k d := by
  unfold section96GridInnerDim
  have : 0 < Nat.clog 2 ((k + 1) * d + 1) := Nat.clog_pos (by norm_num) (by omega)
  omega

/-- The grid inner dimension `4b = 4·⌈log₂((k+1)d+1)⌉` is at least `4` (since `⌈log₂(·+1)⌉ ≥ 1`
whenever `(k+1)d ≥ 1`). -/
theorem section96GridInnerDim_ge_four {k d : ℕ} (hkd : 0 < (k + 1) * d) :
    4 ≤ section96GridInnerDim k d := by
  unfold section96GridInnerDim
  have : 1 ≤ Nat.clog 2 ((k + 1) * d + 1) := Nat.clog_pos (by norm_num) (by omega)
  omega

/-- **Grid inner-dimension lower bound `4a ≤ 4b` from the grid alphabet exponent `a`.**
If `2^a ≤ d + 1` (the grid encoding degree `d = m·(h−1)` satisfies `d + 1 ≥ h = 2^a`), then
`4·a ≤ section96GridInnerDim k d = 4·⌈log₂((k+1)d+1)⌉`, because
`(k+1)d + 1 ≥ d + 1 ≥ 2^a`, so `⌈log₂((k+1)d+1)⌉ ≥ ⌈log₂(2^a)⌉ = a`. -/
theorem section96GridInnerDim_ge_four_mul {k d a : ℕ} (hk : 1 ≤ k) (hd : 2 ^ a ≤ d + 1) :
    4 * a ≤ section96GridInnerDim k d := by
  unfold section96GridInnerDim
  have hge : 2 ^ a ≤ (k + 1) * d + 1 := by
    have hkd : d ≤ (k + 1) * d := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hclog : a ≤ Nat.clog 2 ((k + 1) * d + 1) := by
    have h := Nat.clog_mono_right 2 hge
    rwa [Nat.clog_pow 2 a (by norm_num)] at h
  omega

/-- **Grid inner dimension dominates the arity `k`** (`k ≤ 4b`), used for the §9.4
Hadamard-arity bound.  From `k ≤ a` (the grid alphabet exponent) and `2^a ≤ d + 1`:
`k ≤ a ≤ 4a ≤ 4b`. -/
theorem section96GridInnerDim_ge_arity {k d a : ℕ} (hk : 1 ≤ k) (hka : k ≤ a)
    (hd : 2 ^ a ≤ d + 1) :
    k ≤ section96GridInnerDim k d :=
  le_trans (le_trans hka (by omega)) (section96GridInnerDim_ge_four_mul hk hd)

/-- **The §9.4 Hadamard-arity numeric bound (Lemma 9.5).**
Given `k ≤ B` (the grid inner dimension dominates the arity) and `4 ≤ B`, `1 ≤ T`, `1 ≤ k`:
`T^4·k + 5 ≤ ((k + T + 1)·B + 1)^4`.  The exponential `2^w` (with `w = 4·⌈log₂((k+T+1)·B+1)⌉`)
dominates `T^4·k` because the inner dimension `B` carries the `k` factor (`B^4 ≥ 64·k`) and the
arity `k+T+1 ≥ T` carries the `T^4` factor, so the bound holds for all parameters, not only
asymptotically. -/
theorem section96_hadArity_pow_budget {k T B : ℕ}
    (hk : 1 ≤ k) (hT : 1 ≤ T) (hB4 : 4 ≤ B) (hkB : k ≤ B) :
    T ^ 4 * k + 5 ≤ ((k + T + 1) * B + 1) ^ 4 := by
  set A : ℕ := (k + T + 1) * B with hA
  have hAge : (k + T + 1) * B ≤ A := le_of_eq rfl
  -- `((k+T+1)·B+1)^4 ≥ ((k+T+1)·B)^4`.
  have hstep1 : ((k + T + 1) * B) ^ 4 ≤ (A + 1) ^ 4 := by
    apply Nat.pow_le_pow_left; omega
  -- `((k+T+1)·B)^4 = (k+T+1)^4 · B^4 ≥ T^4 · B^4`.
  have hstep2 : T ^ 4 * B ^ 4 ≤ ((k + T + 1) * B) ^ 4 := by
    rw [Nat.mul_pow]
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_left; omega
  -- `B^4 ≥ 64·k` (since `B ≥ 4` and `B ≥ k`: `B^4 = B·B^3 ≥ k·4^3 = 64k`).
  have hB4k : 64 * k ≤ B ^ 4 := by
    have h1 : k * 4 ^ 3 ≤ B * B ^ 3 := by
      apply Nat.mul_le_mul hkB
      apply Nat.pow_le_pow_left hB4
    calc 64 * k = k * 4 ^ 3 := by ring
      _ ≤ B * B ^ 3 := h1
      _ = B ^ 4 := by ring
  -- `T^4·B^4 ≥ T^4·64·k ≥ T^4·k + 5`.
  have hstep3 : T ^ 4 * (64 * k) ≤ T ^ 4 * B ^ 4 := Nat.mul_le_mul_left _ hB4k
  have hT4 : 1 ≤ T ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hfin : T ^ 4 * k + 5 ≤ T ^ 4 * (64 * k) := by
    have : 5 ≤ 63 * (T ^ 4 * k) := by
      have : 1 ≤ T ^ 4 * k := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    exact section8_hadArity_final_step this
  calc T ^ 4 * k + 5 ≤ T ^ 4 * (64 * k) := hfin
    _ ≤ T ^ 4 * B ^ 4 := hstep3
    _ ≤ ((k + T + 1) * B) ^ 4 := hstep2
    _ ≤ (A + 1) ^ 4 := hstep1

/-- The grid inner decoding degree dominates the inner encoding gap
`(j+1)·(4b) ≤ D₁` (dominated by the inner power gap since `4·⌈log₂(·+1)⌉ ≥ 1`). -/
theorem section96GridDecodingDegree_inner_encoding_gap {k d : ℕ} (j Delta : ℕ)
    (hkd : 0 < (k + 1) * d) :
    (j + 1) * section96GridInnerDim k d ≤
      section96GridDecodingDegree k j d Delta / ((k + 1) * d) := by
  have hpow := section96GridDecodingDegree_inner_power_gap (k := k) (d := d) j Delta hkd
  have hInnerPos : 0 < section96GridInnerDim k d := section96GridInnerDim_pos hkd
  have h1 : 1 ≤ 4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) := by
    have : 1 ≤ Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1) := by
      apply Nat.clog_pos (by norm_num)
      have : 0 < (j + 1) * section96GridInnerDim k d :=
        Nat.mul_pos (by omega) hInnerPos
      omega
    omega
  calc (j + 1) * section96GridInnerDim k d
      = 1 * ((j + 1) * section96GridInnerDim k d) := by ring
    _ ≤ (4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1)) *
          ((j + 1) * section96GridInnerDim k d) := Nat.mul_le_mul_right _ h1
    _ ≤ section96GridDecodingDegree k j d Delta / ((k + 1) * d) := hpow

/-- `2 ≤ (k+1)d` once `1 ≤ k` and `1 ≤ d` (the `c₀` dimension-bound numerator input). -/
theorem section96_two_le_kPlusOne_mul_gridDeg {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    2 ≤ (k + 1) * d := by
  calc 2 = 2 * 1 := by norm_num
    _ ≤ (k + 1) * d := Nat.mul_le_mul (by omega) hd

/-- `2 ≤ (j+1)·(4b)` once the grid inner dimension is positive (`4b ≥ 4 ≥ 2`). -/
theorem section96_two_le_jPlusOne_mul_gridInnerDim {k d : ℕ} (j : ℕ)
    (hkd : 0 < (k + 1) * d) :
    2 ≤ (j + 1) * section96GridInnerDim k d := by
  have hpos := section96GridInnerDim_pos (k := k) (d := d) hkd
  have h4 : 4 ≤ section96GridInnerDim k d := by
    unfold section96GridInnerDim
    have : 1 ≤ Nat.clog 2 ((k + 1) * d + 1) := Nat.clog_pos (by norm_num) (by omega)
    omega
  calc
    2 ≤ 1 * section96GridInnerDim k d := by omega
    _ ≤ (j + 1) * section96GridInnerDim k d :=
      Nat.mul_le_mul_right _ (by omega : 1 ≤ j + 1)

/-! ### §9.6 grid field-largeness sizing (subfield `|𝕂| = p^{g₁}`)

The grid `outerDeltaMin_lt_one` budget is stated at the subfield card `|𝕂| = p^{g₁}` (the
balanced regime of Corollary 17).  Unlike the `K = F` selectors, the second-branch
`(1/|𝕂|)^{1/8}` term reads the subfield card, while the `(m·d'/|F|)^{1/4}` term reads the full
field card `|F| = p^{τ}`.  The lemma below gives `rmLeftReaderDeltaMin < 1` from a `32m`-root
field/subfield largeness (`(32m)^8 ≤ |𝕂|`, `m·d'·(32m)^4 ≤ |F|`) plus the first-branch gap
`d'(k+1) < |F| - k`.  Both roots are bounded by `1/(32m)`, so the conservative
`(8,4)`-weighted bracketed sum is at most `3/8 < 1`
(as in `section96_innerDeltaMin_lt_one`). -/

/-- **§9.6 grid subfield `δ_min < 1`.**  For a source profile of dimension `m ≥ 1`, decoding
degree `d'`, with the subfield card `|𝕂|` and full field card `|F|` both large
(`(32m)^8 ≤ |𝕂|`, `m·d'·(32m)^4 ≤ |F|`, and the first-branch gap `d'(k+1) + k < |F|`), the
RM-LR subfield threshold `rmLeftReaderDeltaMin source |𝕂| k < 1`. -/
theorem section96_outerDeltaMin_lt_one
    (source : ReedMullerDomainProfile) (subfieldCard k : ℕ)
    (hm : 1 ≤ source.dimension)
    (hfirst : source.decodingDegree * (k + 1) + k < source.fieldCard)
    (hroot1 : (32 * source.dimension) ^ 8 ≤ subfieldCard)
    (hroot2 : source.dimension * source.decodingDegree * (32 * source.dimension) ^ 4 ≤
      source.fieldCard) :
    rmLeftReaderDeltaMin source subfieldCard k < 1 := by
  have hFpos : 0 < source.fieldCard := Nat.zero_lt_of_lt source.one_lt_fieldCard
  have hKpos : 0 < subfieldCard := by
    have : 0 < (32 * source.dimension) ^ 8 := by positivity
    omega
  set m := source.dimension with hmdef
  set D := source.decodingDegree with hDdef
  apply rmLeftReaderDeltaMin_lt_one
  · -- first branch gap: D·(k+1) < |F| - k
    have : (D * (k + 1) : ℕ) < (source.fieldCard - k : ℕ) := by omega
    exact_mod_cast this
  · -- second branch: m·(8·(1/|𝕂|)^{1/8} + 4·(m·D/|F|)^{1/4}) ≤ 3/8 < 1
    have hroot1' :
        Real.rpow ((1 : ℝ) / (subfieldCard : ℝ)) (1 / 8) ≤ 1 / (32 * (m : ℝ)) := by
      rw [show (1 / 8 : ℝ) = (1 : ℝ) / ((8 : ℕ) : ℝ) from by norm_num]
      have hb : (0 : ℝ) < 32 * (m : ℝ) := by
        have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        positivity
      apply rpow_one_div_le_of_le _ (by positivity) (32 * (m : ℝ)) hb 8 (by norm_num)
      have hbase := section96_nat_div_le_inv_of_mul_le
        (a := 1) (b := subfieldCard) (c := (32 * m) ^ 8)
        hKpos (by positivity) (by simpa using hroot1)
      have hcast : (((32 * m) ^ 8 : ℕ) : ℝ) = (32 * (m : ℝ)) ^ 8 := by push_cast; ring
      rw [hcast] at hbase
      simpa using hbase
    have hroot2' :
        Real.rpow (((m * D : ℕ) : ℝ) / (source.fieldCard : ℝ)) (1 / 4) ≤
          1 / (32 * (m : ℝ)) := by
      rw [show (1 / 4 : ℝ) = (1 : ℝ) / ((4 : ℕ) : ℝ) from by norm_num]
      have hb : (0 : ℝ) < 32 * (m : ℝ) := by
        have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        positivity
      apply rpow_one_div_le_of_le _ (by positivity) (32 * (m : ℝ)) hb 4 (by norm_num)
      have hbase := section96_nat_div_le_inv_of_mul_le
        (a := m * D) (b := source.fieldCard) (c := (32 * m) ^ 4)
        hFpos (by positivity) (by simpa [Nat.mul_assoc] using hroot2)
      have hcast : (((32 * m) ^ 4 : ℕ) : ℝ) = (32 * (m : ℝ)) ^ 4 := by push_cast; ring
      rw [hcast] at hbase
      simpa using hbase
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    calc (m : ℝ) *
            (8 * Real.rpow ((1 : ℝ) / (subfieldCard : ℝ)) (1 / 8) +
              4 * Real.rpow (((m * D : ℕ) : ℝ) / (source.fieldCard : ℝ)) (1 / 4))
          ≤ 3 / 8 :=
            section96_coeff_branch_le_three_eighths hmR hroot1' hroot2'
      _ < 1 := by norm_num

/-- **§9.6 grid subfield absorption-strength `δ_min < 1/B²` (Corollary 17).**
The Corollary 17 strengthening of `section96_outerDeltaMin_lt_one`: with the
absorption-strength field/subfield largeness
(`(32·B²·m)^8 ≤ |𝕂|`, `m·d'·(32·B²·m)^4 ≤ |F|`, and the strong first-branch gap
`4·B⁴·d'·(k+1)+k ≤ |F|`), the RM-LR subfield threshold `rmLeftReaderDeltaMin source |𝕂| k`
is `< 1/B²`.  This is the §16 outer-absorption floor: combined with `τ < 1/B`
it gives `S·δ_min,out < 1` through the `rdr_T(√(rdr_T(·)))` chain.  The constants `32·B²`,
`4·B⁴` are `O(1)`, so the strengthened bounds preserve `|𝕂| ≤ poly(loglog)`, `|F| ≤ h^{1+o(1)}`. -/
theorem section96_outerDeltaMin_absorb
    (source : ReedMullerDomainProfile) (subfieldCard k Base : ℕ)
    (hBase : 1 ≤ Base)
    (hm : 1 ≤ source.dimension)
    (hfirst : 4 * Base ^ 4 * (source.decodingDegree * (k + 1)) + k ≤ source.fieldCard)
    (hroot1 : (32 * Base ^ 2 * source.dimension) ^ 8 ≤ subfieldCard)
    (hroot2 :
      source.dimension * source.decodingDegree * (32 * Base ^ 2 * source.dimension) ^ 4 ≤
        source.fieldCard) :
    rmLeftReaderDeltaMin source subfieldCard k < (1 : ℝ) / Base ^ 2 := by
  have hBaseR : (1 : ℝ) ≤ (Base : ℝ) := by exact_mod_cast hBase
  have hBasePosR : (0 : ℝ) < (Base : ℝ) := by linarith
  have hFpos : 0 < source.fieldCard := Nat.zero_lt_of_lt source.one_lt_fieldCard
  have hKpos : 0 < subfieldCard := by
    have : 0 < (32 * Base ^ 2 * source.dimension) ^ 8 := by positivity
    omega
  have hmR : (0 : ℝ) < (source.dimension : ℝ) := by exact_mod_cast (by omega : 0 < source.dimension)
  -- Prove `≤ B` with `B = 1/(2·Base²)` then conclude `< 1/Base²` (since `B < 1/Base²`).
  set B : ℝ := (1 : ℝ) / (2 * (Base : ℝ) ^ 2) with hBdef
  have hB : 0 < B := by rw [hBdef]; positivity
  have hBhalf : B / (16 * (source.dimension : ℝ))
      = 1 / (32 * (Base : ℝ) ^ 2 * (source.dimension : ℝ)) := by
    rw [hBdef]; field_simp; ring
  have hle : rmLeftReaderDeltaMin source subfieldCard k ≤ B := by
    refine rmLeftReaderDeltaMin_le_bound source subfieldCard k B hB (by omega) ?_ (by omega) ?_ ?_
    · -- first branch: d'(k+1) ≤ B²·(|F|-k)
      have hFk : (k : ℝ) ≤ (source.fieldCard : ℝ) := by
        have : k ≤ source.fieldCard := le_trans (Nat.le_add_left _ _) hfirst
        exact_mod_cast this
      have hsub_cast : ((source.fieldCard - k : ℕ) : ℝ)
          = (source.fieldCard : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub]; exact le_trans (Nat.le_add_left _ _) hfirst
      rw [hsub_cast]
      have hBsq : B ^ 2 = 1 / (4 * (Base : ℝ) ^ 4) := by rw [hBdef]; field_simp; ring
      rw [hBsq]
      have hkey : 4 * Base ^ 4 * (source.decodingDegree * (k + 1)) + k ≤ source.fieldCard := hfirst
      have hkeyR : (4 * (Base : ℝ) ^ 4) * ((source.decodingDegree * (k + 1) : ℕ) : ℝ) + (k : ℝ)
          ≤ (source.fieldCard : ℝ) := by exact_mod_cast hkey
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      push_cast at hkeyR ⊢
      simpa only [one_mul] using section8_absorb_first_branch_real hkeyR
    · -- subfield root
      rw [hBhalf]
      have hbase := section96_nat_div_le_inv_of_mul_le
        (a := 1) (b := subfieldCard) (c := (32 * Base ^ 2 * source.dimension) ^ 8)
        hKpos (by positivity) (by simpa using hroot1)
      have hcast : (((32 * Base ^ 2 * source.dimension) ^ 8 : ℕ) : ℝ)
          = (32 * (Base : ℝ) ^ 2 * (source.dimension : ℝ)) ^ 8 := by push_cast; ring
      rw [hcast] at hbase
      calc (1 : ℝ) / (subfieldCard : ℝ)
          ≤ 1 / (32 * (Base : ℝ) ^ 2 * (source.dimension : ℝ)) ^ 8 := by simpa using hbase
        _ = (1 / (32 * (Base : ℝ) ^ 2 * (source.dimension : ℝ))) ^ 8 := by rw [one_div_pow]
    · -- degree root
      rw [hBhalf]
      have hbase := section96_nat_div_le_inv_of_mul_le
        (a := source.dimension * source.decodingDegree) (b := source.fieldCard)
        (c := (32 * Base ^ 2 * source.dimension) ^ 4)
        hFpos (by positivity) (by simpa [Nat.mul_assoc] using hroot2)
      have hcast : (((32 * Base ^ 2 * source.dimension) ^ 4 : ℕ) : ℝ)
          = (32 * (Base : ℝ) ^ 2 * (source.dimension : ℝ)) ^ 4 := by push_cast; ring
      rw [hcast] at hbase
      calc (((source.dimension * source.decodingDegree : ℕ) : ℝ) / (source.fieldCard : ℝ))
          ≤ 1 / (32 * (Base : ℝ) ^ 2 * (source.dimension : ℝ)) ^ 4 := hbase
        _ = (1 / (32 * (Base : ℝ) ^ 2 * (source.dimension : ℝ))) ^ 4 := by rw [one_div_pow]
  calc rmLeftReaderDeltaMin source subfieldCard k ≤ B := hle
    _ < (1 : ℝ) / (Base : ℝ) ^ 2 := by
        rw [hBdef]
        exact section8_inv_two_sq_lt_inv_sq hBasePosR

/-- **§9.6 subfield-size lower bound** `B_K`: the requirements that read the subfield card
`|𝕂| = p^{g₁}` (Corollary 17: `p = |L|` is bounded, and only the extension makes `|F|`
large; the `(1/|𝕂|)^{Ω(1)}` outer δ_min root must beat `|𝕂|`).  The only `|𝕂|`-reading term is
the outer RM-LR eighth root `(32m)^8`.  The grid selector chooses `g₁` with `p^{g₁} > B_K`, so
`|𝕂| = p^{g₁} > B_K`. -/
def section96GridSubfieldBound (m : ℕ) : ℕ :=
  (32 * section96AbsorbBase ^ 2 * m) ^ 8

/-- **§9.6 full-field-size lower bound** `B_F`: the requirements that read the full field card
`|F| = p^{g₁·g₂}` (Corollary 17: `F` large enough to contain the grid `H` via the
extension degree).  `B_F` dominates: the grid alphabet `h` (so `h ≤ |F|`), the half-field arity
`2j+2` (`j = k + T Δ`), the first-branch gaps `d'(k+1)+k+1` (outer) and `D₁(j+1)+j+1` (inner), the
`32m`-root `m·d'·(32m)^4` (outer), the inner `32·(4b)`-roots `(32·innerDim)^8` and
`innerDim·D₁·(32·innerDim)^4`, and the inner-code distance floor `262144·d'+1`.  The grid selector
chooses `g₂ ≥ 2` with `|F| = p^{g₁·g₂} ≥ B_F` (so `𝕂 ⊊ F` is proper). -/
def section96GridFieldBound
    (gridAlpha k j m d' innerDim innerDecodingDegree : ℕ) : ℕ :=
  max gridAlpha
    (max (2 * j + 2)
      (max (4 * section96AbsorbBase ^ 4 * (d' * (k + 1)) + k + 1)
        (max (m * d' * (32 * section96AbsorbBase ^ 2 * m) ^ 4)
          (max (4 * section96AbsorbBase ^ 4 * (innerDecodingDegree * (j + 1)) + j + 1)
            (max ((32 * section96AbsorbBase ^ 2 * innerDim) ^ 8)
              (max (innerDim * innerDecodingDegree *
                (32 * section96AbsorbBase ^ 2 * innerDim) ^ 4)
                -- §9.4 inner-code distance card floor `262144·d'+1 ≤ |𝔽|` (`outerDistance_absorb`).
                (262144 * d' + 1)))))))

/-- The grid alphabet floor is one of the full-field lower-bound terms. -/
theorem section96GridFieldBound_gridAlpha_le
    (gridAlpha k j m d' innerDim innerDecodingDegree : ℕ) :
    gridAlpha ≤
      section96GridFieldBound gridAlpha k j m d' innerDim innerDecodingDegree :=
  le_max_left _ _

/-- The outer/inner tuple-arity half-field floor is one of the full-field lower-bound terms. -/
theorem section96GridFieldBound_two_j_add_two_le
    (gridAlpha k j m d' innerDim innerDecodingDegree : ℕ) :
    2 * j + 2 ≤
      section96GridFieldBound gridAlpha k j m d' innerDim innerDecodingDegree :=
  le_max_of_le_right (le_max_left _ _)

/-- The outer first-branch absorption floor is one of the full-field lower-bound terms. -/
theorem section96GridFieldBound_outerFirst_le
    (gridAlpha k j m d' innerDim innerDecodingDegree : ℕ) :
    4 * section96AbsorbBase ^ 4 * (d' * (k + 1)) + k + 1 ≤
      section96GridFieldBound gridAlpha k j m d' innerDim innerDecodingDegree :=
  le_max_of_le_right (le_max_of_le_right (le_max_left _ _))

/-- The outer degree-root absorption floor is one of the full-field lower-bound terms. -/
theorem section96GridFieldBound_outerRoot_le
    (gridAlpha k j m d' innerDim innerDecodingDegree : ℕ) :
    m * d' * (32 * section96AbsorbBase ^ 2 * m) ^ 4 ≤
      section96GridFieldBound gridAlpha k j m d' innerDim innerDecodingDegree :=
  le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))

/-- The inner first-branch absorption floor is one of the full-field lower-bound terms. -/
theorem section96GridFieldBound_innerFirst_le
    (gridAlpha k j m d' innerDim innerDecodingDegree : ℕ) :
    4 * section96AbsorbBase ^ 4 * (innerDecodingDegree * (j + 1)) + j + 1 ≤
      section96GridFieldBound gridAlpha k j m d' innerDim innerDecodingDegree :=
  le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))

/-- The inner eighth-root absorption floor is one of the full-field lower-bound terms. -/
theorem section96GridFieldBound_innerRoot1_le
    (gridAlpha k j m d' innerDim innerDecodingDegree : ℕ) :
    (32 * section96AbsorbBase ^ 2 * innerDim) ^ 8 ≤
      section96GridFieldBound gridAlpha k j m d' innerDim innerDecodingDegree :=
  le_max_of_le_right
    (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))

/-- The inner degree-root absorption floor is one of the full-field lower-bound terms. -/
theorem section96GridFieldBound_innerRoot2_le
    (gridAlpha k j m d' innerDim innerDecodingDegree : ℕ) :
    innerDim * innerDecodingDegree * (32 * section96AbsorbBase ^ 2 * innerDim) ^ 4 ≤
      section96GridFieldBound gridAlpha k j m d' innerDim innerDecodingDegree :=
  le_max_of_le_right
    (le_max_of_le_right
      (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))))

/-- The §9.4 inner-code distance card floor is one of the full-field lower-bound terms. -/
theorem section96GridFieldBound_distance_le
    (gridAlpha k j m d' innerDim innerDecodingDegree : ℕ) :
    262144 * d' + 1 ≤
      section96GridFieldBound gridAlpha k j m d' innerDim innerDecodingDegree :=
  le_max_of_le_right
    (le_max_of_le_right
      (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))))

/--
All concrete lower-bound consequences of the §9.6 full-field floor.

This keeps the large grid selector theorem from repeatedly unfolding the nested
`section96GridFieldBound` max tree and re-solving the same arithmetic projections.
-/
theorem section96GridFieldBound_lt_consequences
    {gridAlpha k j m d' innerDim innerDecodingDegree fieldCard : ℕ}
    (hF :
      section96GridFieldBound gridAlpha k j m d' innerDim innerDecodingDegree < fieldCard) :
    gridAlpha < fieldCard ∧
      2 * j + 2 < fieldCard ∧
      4 * section96AbsorbBase ^ 4 * (d' * (k + 1)) + k + 1 < fieldCard ∧
      m * d' * (32 * section96AbsorbBase ^ 2 * m) ^ 4 ≤ fieldCard ∧
      4 * section96AbsorbBase ^ 4 * (innerDecodingDegree * (j + 1)) + j < fieldCard ∧
      (32 * section96AbsorbBase ^ 2 * innerDim) ^ 8 ≤ fieldCard ∧
      innerDim * innerDecodingDegree * (32 * section96AbsorbBase ^ 2 * innerDim) ^ 4 ≤
        fieldCard ∧
      262144 * d' + 1 ≤ fieldCard := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt
      (section96GridFieldBound_gridAlpha_le gridAlpha k j m d' innerDim innerDecodingDegree) hF
  · exact lt_of_le_of_lt
      (section96GridFieldBound_two_j_add_two_le gridAlpha k j m d' innerDim
        innerDecodingDegree) hF
  · exact lt_of_le_of_lt
      (section96GridFieldBound_outerFirst_le gridAlpha k j m d' innerDim innerDecodingDegree)
      hF
  · exact le_of_lt <| lt_of_le_of_lt
      (section96GridFieldBound_outerRoot_le gridAlpha k j m d' innerDim innerDecodingDegree)
      hF
  · have hstrict :
        4 * section96AbsorbBase ^ 4 * (innerDecodingDegree * (j + 1)) + j + 1 <
          fieldCard :=
      lt_of_le_of_lt
        (section96GridFieldBound_innerFirst_le gridAlpha k j m d' innerDim
          innerDecodingDegree)
        hF
    omega
  · exact le_of_lt <| lt_of_le_of_lt
      (section96GridFieldBound_innerRoot1_le gridAlpha k j m d' innerDim innerDecodingDegree)
      hF
  · exact le_of_lt <| lt_of_le_of_lt
      (section96GridFieldBound_innerRoot2_le gridAlpha k j m d' innerDim innerDecodingDegree)
      hF
  · exact le_of_lt <| lt_of_le_of_lt
      (section96GridFieldBound_distance_le gridAlpha k j m d' innerDim innerDecodingDegree)
      hF

/-- **§9.6 field scale `C`** for the decoding degree aligned to the field size.

The scale that dominates every §16 field floor that is linear in the decoding degree
`d'`.  Concretely `C = max` of the five linear coefficients of `section96GridFieldBound`:
* `(k+1)·(4B⁴+1)`: the outer first-branch gap `4B⁴·(k+1)·d' + (k+1)`;
* `m·(32B²m)⁴`: the outer degree-root `m·(32B²m)⁴·d'`;
* `262145`: the §9.4 code-distance floor `262144·d'+1`;
* `(j+1)·(4B⁴+1)`: the inner first-branch gap (via `innerDec ≤ d'`);
* `innerDim·(32B²·innerDim)⁴`: the inner degree-root (via `innerDec ≤ d'`).

`log C = O(loglog n)` (each factor is a fixed `B`-power times a `poly(k,m,Δ)` term whose log is
`O(loglog n)`), so choosing `|F| ≈ C·d'` keeps `|F| ≈ 2^{(log n)^α + O(loglog n)}`, the paper's
size. -/
def section96FieldScale (k j m innerDim : ℕ) : ℕ :=
  max ((k + 1) * (4 * section96AbsorbBase ^ 4 + 1))
    (max (m * (32 * section96AbsorbBase ^ 2 * m) ^ 4)
      (max 262145
        (max ((j + 1) * (4 * section96AbsorbBase ^ 4 + 1))
          (innerDim * (32 * section96AbsorbBase ^ 2 * innerDim) ^ 4))))

/-- **§9.6 field-floor domination by the scale `C`.**

Every linear-in-`d'` term of `section96GridFieldBound` is bounded by `C·d'`
(`C = section96FieldScale …`), and the three `d'`-independent terms (grid alphabet, half-field
arity, inner eighth root) collect into `Bindep`.  Hence the whole field floor is
`≤ max Bindep (C·d')`.  Choosing
`|F|` a `|K|`-power above `max Bindep (C·(D0+1))` and setting `d' := |F|/C` then gives every field
floor from `C·d' ≤ |F|`, with no `|K|`-granularity loss in the `|F|`-to-`d'` ratio. -/
theorem section96GridFieldBound_le_scale
    (gridAlpha k j m d' innerDim innerDec : ℕ)
    (hd' : 1 ≤ d') (hinner : innerDec ≤ d') :
    section96GridFieldBound gridAlpha k j m d' innerDim innerDec ≤
      max (max gridAlpha (max (2 * j + 2) ((32 * section96AbsorbBase ^ 2 * innerDim) ^ 8)))
        (section96FieldScale k j m innerDim * d') := by
  set B := section96AbsorbBase with hB
  set C := section96FieldScale k j m innerDim with hC
  -- `k+1 ≤ (k+1)·d'`, `j+1 ≤ (j+1)·d'` from `d' ≥ 1`.
  have hkd : k + 1 ≤ (k + 1) * d' := by
    calc k + 1 = (k + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (k + 1) * d' := Nat.mul_le_mul_left _ hd'
  have hjd : j + 1 ≤ (j + 1) * d' := by
    calc j + 1 = (j + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (j + 1) * d' := Nat.mul_le_mul_left _ hd'
  -- Coefficient projections out of `C`.
  have hC1 : (k + 1) * (4 * B ^ 4 + 1) ≤ C := by rw [hC, section96FieldScale]; exact le_max_left _ _
  have hC2 : m * (32 * B ^ 2 * m) ^ 4 ≤ C := by
    rw [hC, section96FieldScale]; exact le_max_of_le_right (le_max_left _ _)
  have hC5 : 262145 ≤ C := by
    rw [hC, section96FieldScale]; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hC3 : (j + 1) * (4 * B ^ 4 + 1) ≤ C := by
    rw [hC, section96FieldScale]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hC4 : innerDim * (32 * B ^ 2 * innerDim) ^ 4 ≤ C := by
    rw [hC, section96FieldScale]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  -- Each linear floor `≤ C·d'`.
  have hA : 4 * B ^ 4 * (d' * (k + 1)) + k + 1 ≤ C * d' := by
    have hstep : 4 * B ^ 4 * (d' * (k + 1)) + k + 1 ≤ (k + 1) * (4 * B ^ 4 + 1) * d' := by
      have heq : (k + 1) * (4 * B ^ 4 + 1) * d' =
          4 * B ^ 4 * (d' * (k + 1)) + (k + 1) * d' := by ring
      rw [heq, Nat.add_assoc]; exact Nat.add_le_add_left hkd _
    exact hstep.trans (Nat.mul_le_mul_right _ hC1)
  have hR : m * d' * (32 * B ^ 2 * m) ^ 4 ≤ C * d' := by
    have heq : m * d' * (32 * B ^ 2 * m) ^ 4 = m * (32 * B ^ 2 * m) ^ 4 * d' := by ring
    rw [heq]; exact Nat.mul_le_mul_right _ hC2
  have hIF : 4 * B ^ 4 * (innerDec * (j + 1)) + j + 1 ≤ C * d' := by
    have hstep1 : 4 * B ^ 4 * (innerDec * (j + 1)) + j + 1 ≤
        4 * B ^ 4 * (d' * (j + 1)) + (j + 1) * d' := by
      have hmono : 4 * B ^ 4 * (innerDec * (j + 1)) ≤ 4 * B ^ 4 * (d' * (j + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hinner)
      have := hjd
      omega
    have hstep2 : 4 * B ^ 4 * (d' * (j + 1)) + (j + 1) * d' = (j + 1) * (4 * B ^ 4 + 1) * d' := by
      ring
    rw [hstep2] at hstep1
    exact hstep1.trans (Nat.mul_le_mul_right _ hC3)
  have hIR2 : innerDim * innerDec * (32 * B ^ 2 * innerDim) ^ 4 ≤ C * d' := by
    have hmono : innerDim * innerDec * (32 * B ^ 2 * innerDim) ^ 4 ≤
        innerDim * d' * (32 * B ^ 2 * innerDim) ^ 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hinner)
    have heq : innerDim * d' * (32 * B ^ 2 * innerDim) ^ 4 =
        innerDim * (32 * B ^ 2 * innerDim) ^ 4 * d' := by ring
    rw [heq] at hmono
    exact hmono.trans (Nat.mul_le_mul_right _ hC4)
  have hD : 262144 * d' + 1 ≤ C * d' := by
    have hstep : 262144 * d' + 1 ≤ 262145 * d' := by omega
    exact hstep.trans (Nat.mul_le_mul_right _ hC5)
  -- Assemble: every term is `≤ Bindep` or `≤ C·d'`.
  rw [section96GridFieldBound]
  refine max_le (le_max_of_le_left (le_max_left _ _))
    (max_le (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))
      (max_le (le_max_of_le_right hA)
        (max_le (le_max_of_le_right hR)
          (max_le (le_max_of_le_right hIF)
            (max_le (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))
              (max_le (le_max_of_le_right hIR2) (le_max_of_le_right hD)))))))

/-! ### §9.6 grid parameters of the paper's shape (`m ≈ (log n)^{1-α}`, `h ≈ 2^{(log n)^α}`)

The paper picks the grid dimension `m ≈ (log n)^{1-α}` and alphabet size `h ≈ 2^{(log n)^α}`
(Corollary 17).  We realize these as `gridDim = max 5 ⌈ℓ^{1-α}⌉₊` (the `max 5` keeps
`m > 4`) and `gridAlpha = 2^⌈ℓ^α⌉₊`, where `ℓ = logb 2 n`.  The main obligation is the grid
capacity `n ≤ h^m`; the helpers below establish it from the real exponent inequality
`ℓ ≤ ⌈ℓ^α⌉₊ · m`. -/

/-- **The manifold-degree condition `hMD` with the decoding degree aligned to the field.**

The condition `|𝔽|² < 8|𝕂|d'²` cannot be met if `d'` is fixed first and `|𝔽|` is then chosen as
the next `|𝕂|`-power above the field budget: `|𝔽|` can overshoot by a factor `|𝕂|`.  Instead
`|𝔽|` (a `|𝕂|`-power) is chosen first and `d' := |𝔽| / C` (with `C` the field-budget scale).
Then the `|𝔽|`-to-`d'` ratio is `C`, and `|𝕂| ≥ 4C²` gives `hMD`.  From `C·(D0+1) ≤ |𝔽|`
and `d' = |𝔽|/C`:
* `D0 ≤ d'`: the decoding-degree floor `D0 = section96GridDecodingDegree …` holds;
* `C·d' ≤ |𝔽|`: the linear field budgets hold;
* `|𝔽| < C·(d'+1) ≤ 2C·d'`: the upper bound;
* `|𝔽|² < (2C·d')² = 4C²·d'² ≤ |𝕂|·d'² < 8·|𝕂|·d'²`: `hMD`, since `|𝕂| ≥ 4C²`. -/
theorem theorem14_hMD_aligned {C D0 K F : ℕ}
    (hC : 1 ≤ C) (hFtarget : C * (D0 + 1) ≤ F) (hK : 4 * C ^ 2 ≤ K) :
    D0 ≤ F / C ∧ C * (F / C) ≤ F ∧ F < C * (F / C + 1) ∧
      F ^ 2 < 8 * K * (F / C) ^ 2 := by
  have hCpos : 0 < C := hC
  have h1 : D0 + 1 ≤ F / C := by
    rw [Nat.le_div_iff_mul_le hCpos]; nlinarith [hFtarget]
  have hD0 : D0 ≤ F / C := by omega
  have hd'1 : 1 ≤ F / C := by omega
  have hCd'_le : C * (F / C) ≤ F := Nat.mul_div_le F C
  have hF_lt : F < C * (F / C + 1) := by
    have hmod := Nat.div_add_mod F C
    have hmodlt := Nat.mod_lt F hCpos
    set cq := C * (F / C) with hcq
    have hgoal : C * (F / C + 1) = cq + C := by rw [hcq]; ring
    omega
  refine ⟨hD0, hCd'_le, hF_lt, ?_⟩
  set d' := F / C with hd'def
  have hF2 : F < 2 * C * d' := by
    have hCd1 : C * (d' + 1) ≤ 2 * C * d' := by nlinarith [hd'1, hCpos]
    exact lt_of_lt_of_le hF_lt hCd1
  have hFsq : F ^ 2 < (2 * C * d') ^ 2 := by
    apply Nat.pow_lt_pow_left hF2; norm_num
  have hKle : (2 * C * d') ^ 2 ≤ K * d' ^ 2 := by nlinarith [hK, hd'1]
  have hlt8 : K * d' ^ 2 < 8 * K * d' ^ 2 := by nlinarith [hK, hd'1, hCpos]
  calc F ^ 2 < (2 * C * d') ^ 2 := hFsq
    _ ≤ K * d' ^ 2 := hKle
    _ < 8 * K * d' ^ 2 := hlt8

/-- **§9.6 aligned field coverage for Theorem 14.**

The generic selector takes an arbitrary field budget `fieldBudgetOfDecodingDelta d' …`; with
`d' := |𝔽|/C`, the coverage `budget(|𝔽|/C) ≤ |𝔽|` is circular for an arbitrary budget.
For the concrete §9.6 budget `section96GridFieldBound … d' …` it is not: the field-floor
domination `section96GridFieldBound_le_scale` gives `budget(d') ≤ max Bindep (C·d')`, and the aligned
window `C·(F/C) ≤ F` (from `theorem14_hMD_aligned`, given `F ≥ C·(D0+1)`) together with `Bindep ≤ F`
reduces it to `≤ F`.  So choosing `|𝔽|` a `|𝕂|`-power above the target `max Bindep (C·(D0+1))` and
setting `d' := |𝔽|/C` gives the whole field floor, the decoding-degree floor `D0 ≤ d'`, and `hMD`
(`|𝕂| ≥ 4C²`) at once.  Here `C = section96FieldScale …` and
`Bindep = max gridAlpha (max (2j+2) ((32B²·innerDim)^8))` are the three `d'`-independent field
terms. -/
theorem section96GridFieldBound_aligned_le
    {gridAlpha k j m innerDim innerDec D0 K F : ℕ}
    (hC1 : 1 ≤ section96FieldScale k j m innerDim)
    (hK : 4 * section96FieldScale k j m innerDim ^ 2 ≤ K)
    (hFtarget : section96FieldScale k j m innerDim * (D0 + 1) ≤ F)
    (hBindep :
      max gridAlpha (max (2 * j + 2) ((32 * section96AbsorbBase ^ 2 * innerDim) ^ 8)) ≤ F)
    (hinner : innerDec ≤ F / section96FieldScale k j m innerDim) :
    D0 ≤ F / section96FieldScale k j m innerDim ∧
      section96GridFieldBound gridAlpha k j m
          (F / section96FieldScale k j m innerDim) innerDim innerDec ≤ F ∧
      F ^ 2 < 8 * K * (F / section96FieldScale k j m innerDim) ^ 2 := by
  obtain ⟨hD0, hCd'le, _hFlt, hMD⟩ := theorem14_hMD_aligned hC1 hFtarget hK
  have hCpos : 0 < section96FieldScale k j m innerDim := hC1
  have hCF : section96FieldScale k j m innerDim ≤ F := by
    have h1 : section96FieldScale k j m innerDim * 1 ≤
        section96FieldScale k j m innerDim * (D0 + 1) := Nat.mul_le_mul (le_refl _) (by omega)
    simpa using le_trans h1 hFtarget
  have hd'1 : 1 ≤ F / section96FieldScale k j m innerDim := (Nat.one_le_div_iff hCpos).mpr hCF
  refine ⟨hD0, ?_, hMD⟩
  have hscale :=
    section96GridFieldBound_le_scale gridAlpha k j m
      (F / section96FieldScale k j m innerDim) innerDim innerDec hd'1 hinner
  exact hscale.trans (max_le hBindep hCd'le)

/-- For `ℓ ≥ 1` and `0 < α < 1`, the integer ceilings of the paper's split exponents multiply
to at least `ℓ`: `ℓ = ℓ^α · ℓ^{1-α} ≤ ⌈ℓ^α⌉₊ · ⌈ℓ^{1-α}⌉₊`. -/
theorem paperGrid_exp_lower (ℓ α : ℝ) (hℓ : 1 ≤ ℓ) (hα0 : 0 < α) (hα1 : α < 1) :
    ℓ ≤ (⌈Real.rpow ℓ α⌉₊ : ℝ) * (⌈Real.rpow ℓ (1 - α)⌉₊ : ℝ) := by
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hra : Real.rpow ℓ α ≤ (⌈Real.rpow ℓ α⌉₊ : ℝ) := Nat.le_ceil _
  have hrb : Real.rpow ℓ (1 - α) ≤ (⌈Real.rpow ℓ (1 - α)⌉₊ : ℝ) := Nat.le_ceil _
  have hra0 : (0 : ℝ) ≤ Real.rpow ℓ α := le_of_lt (Real.rpow_pos_of_pos hℓ0 α)
  have hrb0 : (0 : ℝ) ≤ Real.rpow ℓ (1 - α) := le_of_lt (Real.rpow_pos_of_pos hℓ0 (1 - α))
  have hprod : Real.rpow ℓ α * Real.rpow ℓ (1 - α) = ℓ := by
    have h2 : α + (1 - α) = (1 : ℝ) := by ring
    calc Real.rpow ℓ α * Real.rpow ℓ (1 - α)
        = Real.rpow ℓ (α + (1 - α)) := (Real.rpow_add hℓ0 α (1 - α)).symm
      _ = Real.rpow ℓ (1 : ℝ) := by rw [h2]
      _ = ℓ := Real.rpow_one ℓ
  calc ℓ = Real.rpow ℓ α * Real.rpow ℓ (1 - α) := hprod.symm
    _ ≤ (⌈Real.rpow ℓ α⌉₊ : ℝ) * (⌈Real.rpow ℓ (1 - α)⌉₊ : ℝ) :=
        mul_le_mul hra hrb hrb0 (le_trans hra0 hra)

/-- **§9.6 grid capacity (paper shape).**  With `ℓ = logb 2 n`, the paper grid
`h = 2^⌈ℓ^α⌉₊`, `m = max 5 ⌈ℓ^{1-α}⌉₊` has `n ≤ h^m`: the `n` instance points embed into `H^m`. -/
theorem paperGrid_capacity (n : ℕ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hn : 2 ≤ n) :
    n ≤ (2 ^ ⌈Real.rpow (Real.logb 2 n) α⌉₊) ^
          (max 5 ⌈Real.rpow (Real.logb 2 n) (1 - α)⌉₊) := by
  set ℓ : ℝ := Real.logb 2 n with hℓdef
  set a : ℕ := ⌈Real.rpow ℓ α⌉₊ with hadef
  set m : ℕ := max 5 ⌈Real.rpow ℓ (1 - α)⌉₊ with hmdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn
  -- ℓ ≥ 1 since n ≥ 2 and logb 2 2 = 1.
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓdef]
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 n :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  -- The real exponent inequality ℓ ≤ a · m.
  have hexp : ℓ ≤ (a : ℝ) * (m : ℝ) := by
    have hbase := paperGrid_exp_lower ℓ α hℓ1 hα0 hα1
    have hmge : (⌈Real.rpow ℓ (1 - α)⌉₊ : ℝ) ≤ (m : ℝ) := by
      rw [hmdef]; exact_mod_cast le_max_right _ _
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
    calc ℓ ≤ (a : ℝ) * (⌈Real.rpow ℓ (1 - α)⌉₊ : ℝ) := hbase
      _ ≤ (a : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hmge ha0
  -- Convert the exponent inequality to n ≤ 2^(a*m) via logb_le_iff_le_rpow.
  have hcast : (n : ℝ) ≤ ((2 ^ (a * m) : ℕ) : ℝ) := by
    have hkey : Real.logb 2 (n : ℝ) ≤ ((a * m : ℕ) : ℝ) := by
      push_cast; rw [← hℓdef] at *; exact hexp
    have := (Real.logb_le_iff_le_rpow (by norm_num) hn0).mp hkey
    calc (n : ℝ) ≤ (2 : ℝ) ^ ((a * m : ℕ) : ℝ) := this
      _ = ((2 ^ (a * m) : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; push_cast; ring
  have : n ≤ 2 ^ (a * m) := by exact_mod_cast hcast
  calc n ≤ 2 ^ (a * m) := this
    _ = (2 ^ a) ^ m := by rw [pow_mul]

/-- The paper grid alphabet `h = 2^⌈ℓ^α⌉₊` is nontrivial (`h ≥ 2`): for `n ≥ 2` we have
`ℓ = logb 2 n ≥ 1`, so `ℓ^α ≥ 1` and `⌈ℓ^α⌉₊ ≥ 1`, whence `2^⌈ℓ^α⌉₊ ≥ 2`. -/
theorem two_le_paperGridAlpha (n : ℕ) (α : ℝ) (hα0 : 0 < α) (hn : 2 ≤ n) :
    2 ≤ (2 : ℕ) ^ ⌈Real.rpow (Real.logb 2 n) α⌉₊ := by
  set ℓ : ℝ := Real.logb 2 n with hℓdef
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓdef]
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 n :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hra1 : (1 : ℝ) ≤ Real.rpow ℓ α := Real.one_le_rpow hℓ1 (le_of_lt hα0)
  have hceil1 : 1 ≤ ⌈Real.rpow ℓ α⌉₊ := by
    have : (1 : ℝ) ≤ (⌈Real.rpow ℓ α⌉₊ : ℝ) := le_trans hra1 (Nat.le_ceil _)
    exact_mod_cast this
  calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ ⌈Real.rpow ℓ α⌉₊ := Nat.pow_le_pow_right (by norm_num) hceil1

/-! ### §9.6 grid subpower-log witness (`log(k·d) ≤ m^{o(1)}`)

The §9.5 `log_kd_subpower` witness asks for an exponent `e ∈ (0,1)` with
`log(max 2 (k·d)) ≤ (max 2 m)^e`, where on the grid `m = max 5 ⌈ℓ^{1-α}⌉`, `d = m·(h-1)`,
`h = 2^⌈ℓ^α⌉`, and the parameter range forces `k ≤ ℓ^α` (`ℓ = logb 2 n`).  The algebraic
reduction is `log(k·d) ≤ log k + log m + ⌈ℓ^α⌉·log 2 ≤ (β+1)log m + (m^β+1)log2`
with `β = α/(1-α)` (using `ℓ^{1-α} ≤ m`, so `α log ℓ ≤ β log m` and `ℓ^α ≤ m^β`).  The final
purely-`m` power comparison `(β+1)log m + (m^β+1)log2 ≤ m^{9/10}` (for `m ≥ 5`, `β ≤ 1/3`) is a
transcendental inequality with about 5% numeric slack at `m = 5`; it is
`gridSubpower_m_bound`. -/

/-- Floor fact for the subpower comparison: `5^{9/10} ≥ 4`.  Equivalent to `5^9 ≥ 4^{10}`
(`1953125 ≥ 1048576`), obtained by raising both sides to the 10th power. -/
private theorem gridSubpower_five_rpow_ge_four :
    (4 : ℝ) ≤ Real.rpow (5 : ℝ) (9 / 10) := by
  show (4 : ℝ) ≤ (5 : ℝ) ^ ((9 : ℝ) / 10)
  rw [show (9 : ℝ) / 10 = (9 * (1 / 10)) by ring, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
  rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [show (4 : ℝ) = ((4 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) by
    rw [← Real.rpow_natCast (4 : ℝ) 10, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num]
  exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)

/-- Sub-bound (1), the log-versus-power comparison: `log M ≤ (2/5)·M^{9/10}` for `M ≥ 5`.

Proof avoids calculus: substitute `y = M^{9/10} ≥ 4` so `log M = (10/9)·log y`, then bound
`log y = log 3 + log(y/3) ≤ log 3 + (y/3 - 1)` via `Real.log_le_sub_one_of_pos` and the mathlib
numeric bound `log 3 < 11/10` (`Real.log_three_lt_d9`).  The residual linear inequality in `y`
is valid for `y ≥ 4`. -/
private theorem gridSubpower_log_le {M : ℝ} (hM : 5 ≤ M) :
    Real.log M ≤ (2 / 5) * Real.rpow M (9 / 10) := by
  have hM0 : (0 : ℝ) < M := by linarith
  show Real.log M ≤ (2 / 5) * (M ^ ((9 : ℝ) / 10))
  set y : ℝ := M ^ ((9 : ℝ) / 10) with hy
  have hy0 : (0 : ℝ) < y := Real.rpow_pos_of_pos hM0 _
  -- `y ≥ 4` (monotone base, `5^{9/10} ≥ 4`).
  have hy4 : (4 : ℝ) ≤ y := by
    rw [hy]
    exact le_trans gridSubpower_five_rpow_ge_four
      (Real.rpow_le_rpow (by norm_num) hM (by norm_num))
  -- `log y = (9/10)·log M`, so `log M = (10/9)·log y`.
  have hlogy : Real.log y = (9 / 10) * Real.log M := by
    rw [hy, Real.log_rpow hM0]
  -- `log y ≤ log 3 + (y/3 - 1)`.
  have hy3pos : (0 : ℝ) < y / 3 := by positivity
  have hsub : Real.log (y / 3) ≤ y / 3 - 1 := Real.log_le_sub_one_of_pos hy3pos
  have hsplit : Real.log y = Real.log 3 + Real.log (y / 3) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have hlog3 : Real.log 3 < 11 / 10 := lt_trans Real.log_three_lt_d9 (by norm_num)
  -- Combine: `log M = (10/9)·log y ≤ (10/9)·(11/10 + y/3 - 1) = 1/9 + (10/27)·y ≤ (2/5)·y`.
  have hlogybound : Real.log y ≤ 11 / 10 + (y / 3 - 1) := by
    rw [hsplit]; linarith [hlog3, hsub]
  have hlogMbound : Real.log M = (10 / 9) * Real.log y := by linarith [hlogy]
  rw [hlogMbound]
  linarith [hlogybound, hy4]

/-- Sub-bound (2): `M^{1/3} ≤ (21/50)·M^{9/10}` for `M ≥ 5`.

Write `M^{1/3} = M^{9/10}·M^{-17/30}` (`Real.rpow_add`), and bound the antitone-exponent factor
`M^{-17/30} ≤ 5^{-17/30} ≤ 21/50` (`Real.rpow_le_rpow_of_nonpos`; the numeric `5^{-17/30} ≤ 21/50`
reduces to the integer inequality `50^{30} ≤ 21^{30}·5^{17}`). -/
private theorem gridSubpower_cbrt_le {M : ℝ} (hM : 5 ≤ M) :
    Real.rpow M (1 / 3) ≤ (21 / 50) * Real.rpow M (9 / 10) := by
  have hM0 : (0 : ℝ) < M := by linarith
  show M ^ ((1 : ℝ) / 3) ≤ (21 / 50) * (M ^ ((9 : ℝ) / 10))
  have h9 : (0 : ℝ) < M ^ ((9 : ℝ) / 10) := Real.rpow_pos_of_pos hM0 _
  -- `M^{1/3} = M^{9/10} * M^{-17/30}`.
  have hsplit : M ^ ((1 : ℝ) / 3) = M ^ ((9 : ℝ) / 10) * M ^ ((-17 : ℝ) / 30) := by
    rw [← Real.rpow_add hM0]; norm_num
  rw [hsplit]
  -- It suffices `M^{-17/30} ≤ 21/50`.
  have hfac : M ^ ((-17 : ℝ) / 30) ≤ 21 / 50 := by
    have hanti : M ^ ((-17 : ℝ) / 30) ≤ (5 : ℝ) ^ ((-17 : ℝ) / 30) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hM (by norm_num)
    have hnum : (5 : ℝ) ^ ((-17 : ℝ) / 30) ≤ 21 / 50 := by
      -- raise both (positive) sides to the 30th power: `5^{-17} ≤ (21/50)^{30}`.
      have hbase : ((5 : ℝ) ^ ((-17 : ℝ) / 30)) ^ (30 : ℕ) = (5 : ℝ) ^ (-17 : ℤ) := by
        rw [← Real.rpow_natCast ((5 : ℝ) ^ ((-17 : ℝ) / 30)) 30,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5),
          show (-17 : ℝ) / 30 * (30 : ℕ) = ((-17 : ℤ) : ℝ) by push_cast; ring,
          Real.rpow_intCast]
      have hpow : ((5 : ℝ) ^ ((-17 : ℝ) / 30)) ^ (30 : ℕ) ≤ ((21 : ℝ) / 50) ^ (30 : ℕ) := by
        rw [hbase, zpow_neg, inv_le_iff_one_le_mul₀ (by positivity)]
        rw [show (5 : ℝ) ^ (17 : ℤ) = (5 : ℝ) ^ (17 : ℕ) by norm_num]
        norm_num
      have hrpos : (0 : ℝ) ≤ (5 : ℝ) ^ ((-17 : ℝ) / 30) :=
        le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
    linarith [hanti, hnum]
  calc M ^ ((9 : ℝ) / 10) * M ^ ((-17 : ℝ) / 30)
      ≤ M ^ ((9 : ℝ) / 10) * (21 / 50) :=
        mul_le_mul_of_nonneg_left hfac (le_of_lt h9)
    _ = (21 / 50) * M ^ ((9 : ℝ) / 10) := by ring

/-- The purely-`m` power comparison underlying the grid subpower-log witness:
`(β+1)·log m + (m^β + 1)·log 2 ≤ m^{9/10}` for `m ≥ 5` and `0 ≤ β ≤ 1/3`.

A real-analysis inequality between two power-of-`m` functions, with about 5% numeric slack at
`m = 5`.  Term-decomposition split (each LHS term ≤ a rational fraction of `m^{9/10}`,
fractions summing `< 1`):
* `(β+1)·log m ≤ (4/3)·(2/5)·m^{9/10}` (sub-bound `gridSubpower_log_le`, `β ≤ 1/3`);
* `m^β·log 2 ≤ m^{1/3}·log 2 ≤ (21/50)·m^{9/10}·log 2` (`gridSubpower_cbrt_le`, `β ≤ 1/3`);
* `1·log 2 ≤ (347/2000)·m^{9/10}` (`5^{9/10} ≥ 4`, `log 2 < 347/500`).
The three rational coefficients `8/15 + (21/50)·(347/500) + 347/2000 ≈ 0.998` sum to `< 1`, with
`log 2 < 347/500` (`Real.log_two_lt_d9`) the only remaining numeric constant. -/
theorem gridSubpower_m_bound {m : ℕ} {β : ℝ} (hm : 5 ≤ m) (hβ : β ≤ 1/3) :
    ((β + 1) * Real.log m + (Real.rpow (m : ℝ) β + 1) * Real.log 2) ≤
      Real.rpow (m : ℝ) (9/10) := by
  set M : ℝ := (m : ℝ) with hMdef
  have hM : (5 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hm
  have hM0 : (0 : ℝ) < M := by linarith
  have hM1 : (1 : ℝ) ≤ M := by linarith
  -- Work with the witness power `Y = M^{9/10}` as a single atom.
  set Y : ℝ := Real.rpow M (9 / 10) with hYdef
  have h9pos : (0 : ℝ) < Y := Real.rpow_pos_of_pos hM0 _
  have h9ge4 : (4 : ℝ) ≤ Y := by
    rw [hYdef]
    exact le_trans gridSubpower_five_rpow_ge_four (Real.rpow_le_rpow (by norm_num) hM (by norm_num))
  -- Sub-bound (1): `log M ≤ (2/5)·Y`.
  have hlog : Real.log M ≤ (2 / 5) * Y := gridSubpower_log_le hM
  -- Sub-bound (2): `M^β ≤ M^{1/3} ≤ (21/50)·Y`.
  have hmβ_cbrt : Real.rpow M β ≤ Real.rpow M (1 / 3) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hcbrt : Real.rpow M (1 / 3) ≤ (21 / 50) * Y := gridSubpower_cbrt_le hM
  have hmβ : Real.rpow M β ≤ (21 / 50) * Y := le_trans hmβ_cbrt hcbrt
  -- Numeric: `log 2 < 347/500` (clean rational above `0.6931471808`).
  have hlog2 : Real.log 2 < 347 / 500 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogM_nn : (0 : ℝ) ≤ Real.log M := Real.log_nonneg hM1
  have hmβ_nn : (0 : ℝ) ≤ Real.rpow M β := le_of_lt (Real.rpow_pos_of_pos hM0 _)
  -- term1: `(β+1)·log M ≤ (4/3)·(2/5)·Y` (using `β+1 ≤ 4/3`).
  have hterm1 : (β + 1) * Real.log M ≤ (4 / 3) * ((2 / 5) * Y) := by
    have hβ1 : β + 1 ≤ 4 / 3 := by linarith
    calc (β + 1) * Real.log M
        ≤ (4 / 3) * Real.log M := mul_le_mul_of_nonneg_right hβ1 hlogM_nn
      _ ≤ (4 / 3) * ((2 / 5) * Y) := mul_le_mul_of_nonneg_left hlog (by norm_num)
  -- term2: `(M^β + 1)·log 2 = M^β·log2 + log2`.
  --   `M^β·log2 ≤ (21/50)·Y·log2`, and `log2 < 347/500`, `Y ≥ 4` so `log2 ≤ (347/2000)·Y`.
  have hterm2a : Real.rpow M β * Real.log 2 ≤ ((21 / 50) * Y) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hmβ hlog2nn
  have hterm2b : Real.log 2 ≤ (347 / 2000) * Y := by
    linarith [hlog2, h9ge4]
  have hterm2 :
      (Real.rpow M β + 1) * Real.log 2 ≤
        ((21 / 50) * Y) * Real.log 2 + (347 / 2000) * Y := by
    calc (Real.rpow M β + 1) * Real.log 2
        = Real.rpow M β * Real.log 2 + Real.log 2 := by ring
      _ ≤ ((21 / 50) * Y) * Real.log 2 + (347 / 2000) * Y :=
          add_le_add hterm2a hterm2b
  have hlog2Y :
      ((21 / 50) * Y) * Real.log 2 ≤ ((21 / 50) * Y) * (347 / 500) := by
    exact mul_le_mul_of_nonneg_left (le_of_lt hlog2) (mul_nonneg (by norm_num) h9pos.le)
  -- Final assembly: sum of coefficients `(4/3)(2/5) + (21/50)(347/500) + 347/2000 < 1`.
  calc (β + 1) * Real.log M + (Real.rpow M β + 1) * Real.log 2
      ≤ (4 / 3) * ((2 / 5) * Y) +
          (((21 / 50) * Y) * Real.log 2 + (347 / 2000) * Y) :=
        add_le_add hterm1 hterm2
    _ ≤ (4 / 3) * ((2 / 5) * Y) +
          (((21 / 50) * Y) * (347 / 500) + (347 / 2000) * Y) := by
        exact add_le_add (le_refl _) (add_le_add hlog2Y (le_refl _))
    _ ≤ Y := by
        ring_nf
        linarith [h9pos]

/-- **§9.6 grid subpower-log witness.**

Exhibits the witness exponent `e = 9/10 ∈ (0,1)` and the bound
`log(max 2 (k·encDeg)) ≤ (max 2 m)^{9/10}` for the grid shape, reducing it to the purely-`m`
inequality `gridSubpower_m_bound`.  Hypotheses: `ℓ ≥ 1`, `0 < α ≤ 1/4`, `1 ≤ k`,
`(k:ℝ) ≤ ℓ^α`, `5 ≤ m`, `ℓ^{1-α} ≤ m` (the grid floor/dimension relation), `1 ≤ a`
(`a = ⌈ℓ^α⌉` the alphabet exponent), `(a:ℝ) ≤ ℓ^α + 1`, and `encDeg = m·(2^a - 1)`. -/
theorem gridSubpowerWitness_bound
    {ℓ α : ℝ} {k m a encDeg : ℕ}
    (hℓ : 1 ≤ ℓ) (hα0 : 0 < α) (hα : α ≤ 1/4)
    (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ Real.rpow ℓ α)
    (hm5 : 5 ≤ m) (hℓm : Real.rpow ℓ (1 - α) ≤ (m : ℝ))
    (ha1 : 1 ≤ a) (ha : (a : ℝ) ≤ Real.rpow ℓ α + 1)
    (hd : encDeg = m * (2 ^ a - 1)) :
    PCP.logNatSize (Nat.max 2 (k * encDeg)) ≤ Real.rpow (m : ℝ) (9/10) := by
  have hℓ0 : (0 : ℝ) < ℓ := lt_of_lt_of_le one_pos hℓ
  have h1mα_pos : (0 : ℝ) < 1 - α := by linarith
  set β : ℝ := α / (1 - α) with hβdef
  have hβ0 : 0 ≤ β := by rw [hβdef]; positivity
  have hβ13 : β ≤ 1/3 := by
    rw [hβdef, div_le_iff₀ h1mα_pos]; linarith
  -- `m ≥ 5 ⟹ max 2 m = m`, `m ≥ 1`.
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
  -- `2^a - 1 ≥ 1` (a ≥ 1), `m·(2^a-1) ≥ 5`, so `k·encDeg ≥ 5 ≥ 2` and `max 2 (k·encDeg) = k·encDeg`.
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
  have hsub1 : 1 ≤ 2 ^ a - 1 := by omega
  have hencPos : 1 ≤ encDeg := by
    rw [hd]
    have : 1 * 1 ≤ m * (2^a - 1) := Nat.mul_le_mul (by omega) hsub1
    omega
  have hkd5 : 5 ≤ k * encDeg := by
    rw [hd]
    calc 5 ≤ m * 1 := by omega
      _ ≤ m * (2^a - 1) := Nat.mul_le_mul_left _ hsub1
      _ ≤ k * (m * (2^a-1)) := Nat.le_mul_of_pos_left _ (by omega)
  have hmaxkd : Nat.max 2 (k * encDeg) = k * encDeg := max_eq_right (by omega)
  have hmaxm : Nat.max 2 m = m := max_eq_right (by omega)
  -- `logNatSize (max 2 (k·encDeg)) = log (k·encDeg)`.
  have hlogNat : PCP.logNatSize (Nat.max 2 (k * encDeg)) = Real.log ((k * encDeg : ℕ) : ℝ) := by
    unfold PCP.logNatSize
    rw [hmaxkd]
    congr 1
    exact_mod_cast max_eq_left (show (2:ℕ) ≤ k * encDeg by omega)
  rw [hlogNat]
  -- `(max 2 m)^{9/10} = m^{9/10}`.
  have hrhs : Real.rpow (Nat.max 2 m : ℝ) (9/10) = Real.rpow (m : ℝ) (9/10) := by
    rw [hmaxm]
  -- Split: `log (k·encDeg) = log k + log m + log (2^a - 1) ≤ log k + log m + a·log2`.
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hencR : (0:ℝ) < (encDeg:ℝ) := by exact_mod_cast (by omega : 0 < encDeg)
  have hlog_split : Real.log ((k * encDeg : ℕ) : ℝ) = Real.log (k:ℝ) + Real.log (encDeg:ℝ) := by
    push_cast
    rw [Real.log_mul (ne_of_gt hkR) (ne_of_gt hencR)]
  -- `log encDeg = log m + log (2^a - 1) ≤ log m + a log 2`.
  have hsubR : (0:ℝ) < ((2^a - 1 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < 2^a - 1)
  have hlog_enc : Real.log (encDeg:ℝ) ≤ Real.log (m:ℝ) + (a:ℝ) * Real.log 2 := by
    rw [hd]
    push_cast
    rw [Real.log_mul (ne_of_gt hm0) (ne_of_gt hsubR)]
    have hle : ((2^a - 1 : ℕ):ℝ) ≤ ((2^a : ℕ):ℝ) := by exact_mod_cast Nat.sub_le _ _
    have hlog2a : Real.log ((2^a:ℕ):ℝ) = (a:ℝ) * Real.log 2 := by
      push_cast
      rw [Real.log_pow]
    have : Real.log (((2^a - 1 : ℕ):ℝ)) ≤ Real.log ((2^a:ℕ):ℝ) :=
      Real.log_le_log hsubR hle
    rw [hlog2a] at this
    linarith
  -- `log k ≤ α log ℓ ≤ β log m` (from `k ≤ ℓ^α` and `ℓ^{1-α} ≤ m`).
  have hlogk : Real.log (k:ℝ) ≤ α * Real.log ℓ := by
    have h1 : Real.log (k:ℝ) ≤ Real.log (Real.rpow ℓ α) :=
      Real.log_le_log hkR hk
    have e : Real.log (Real.rpow ℓ α) = α * Real.log ℓ := Real.log_rpow hℓ0 α
    rwa [e] at h1
  have hlogm_nonneg : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg hm1
  have hlogℓ_nonneg : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ
  have hαlogℓ : α * Real.log ℓ ≤ β * Real.log (m:ℝ) := by
    -- from `(1-α) log ℓ ≤ log m` (i.e. `log (ℓ^{1-α}) ≤ log m`), multiply by `α/(1-α) > 0`.
    have hstep : (1 - α) * Real.log ℓ ≤ Real.log (m:ℝ) := by
      have h2 : Real.log (Real.rpow ℓ (1-α)) ≤ Real.log (m:ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos hℓ0 _) hℓm
      have e : Real.log (Real.rpow ℓ (1-α)) = (1-α) * Real.log ℓ := Real.log_rpow hℓ0 (1-α)
      rwa [e] at h2
    rw [hβdef]
    have hmul : α * ((1 - α) * Real.log ℓ) ≤ α * Real.log (m : ℝ) :=
      mul_le_mul_of_nonneg_left hstep hα0.le
    calc α * Real.log ℓ
        = α * ((1 - α) * Real.log ℓ) / (1 - α) := by
          field_simp [ne_of_gt h1mα_pos]
      _ ≤ α * Real.log (m : ℝ) / (1 - α) :=
          div_le_div_of_nonneg_right hmul h1mα_pos.le
      _ = α / (1 - α) * Real.log (m : ℝ) := by ring
  -- `a ≤ ℓ^α + 1 ≤ m^β + 1` (from `ℓ^α ≤ m^β`).
  have hℓα_le_mβ : Real.rpow ℓ α ≤ Real.rpow (m:ℝ) β := by
    -- `ℓ^α = (ℓ^{1-α})^β ≤ m^β`.
    have hbase : (0:ℝ) ≤ Real.rpow ℓ (1-α) := le_of_lt (Real.rpow_pos_of_pos hℓ0 _)
    have hpow : Real.rpow (Real.rpow ℓ (1-α)) β ≤ Real.rpow (m:ℝ) β :=
      Real.rpow_le_rpow hbase hℓm hβ0
    have hexp : (1 - α) * β = α := by
      rw [hβdef]; field_simp
    have heq : Real.rpow (Real.rpow ℓ (1-α)) β = Real.rpow ℓ α := by
      have := Real.rpow_mul (le_of_lt hℓ0) (1-α) β
      rw [hexp] at this
      exact this.symm
    rw [heq] at hpow; exact hpow
  have haR : (a:ℝ) ≤ Real.rpow (m:ℝ) β + 1 := le_trans ha (by linarith [hℓα_le_mβ])
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hstep1 : Real.log (k:ℝ) + Real.log (encDeg:ℝ) ≤
      α * Real.log ℓ + (Real.log (m:ℝ) + (a:ℝ) * Real.log 2) := by
    have := add_le_add hlogk hlog_enc
    linarith [this]
  have hstep2 : α * Real.log ℓ + (Real.log (m:ℝ) + (a:ℝ) * Real.log 2) ≤
      (β + 1) * Real.log (m:ℝ) + (Real.rpow (m:ℝ) β + 1) * Real.log 2 := by
    have hmul : (a:ℝ) * Real.log 2 ≤ (Real.rpow (m:ℝ) β + 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_right haR hlog2_nonneg
    calc α * Real.log ℓ + (Real.log (m : ℝ) + (a : ℝ) * Real.log 2)
        ≤ β * Real.log (m : ℝ) + (Real.log (m : ℝ) + (a : ℝ) * Real.log 2) :=
          add_le_add_left hαlogℓ _
      _ = (β + 1) * Real.log (m : ℝ) + (a : ℝ) * Real.log 2 := by ring
      _ ≤ (β + 1) * Real.log (m : ℝ) +
          (Real.rpow (m : ℝ) β + 1) * Real.log 2 :=
        add_le_add (le_refl _) hmul
  calc Real.log ((k * encDeg : ℕ) : ℝ)
      = Real.log (k:ℝ) + Real.log (encDeg:ℝ) := hlog_split
    _ ≤ α * Real.log ℓ + (Real.log (m:ℝ) + (a:ℝ) * Real.log 2) := hstep1
    _ ≤ (β + 1) * Real.log (m:ℝ) + (Real.rpow (m:ℝ) β + 1) * Real.log 2 := hstep2
    _ ≤ Real.rpow (m:ℝ) (9/10) := gridSubpower_m_bound hm5 hβ13

/-! ### §9.6 grid selector (paper `d = (h-1)m`, dimension `m`)

The selectors above fix the §9.6 source to `dimension = 5`, `encodingDegree = 1`, which is a
valid realization but not the paper's grid shape (Corollary 17).  The paper
chooses a grid `H ⊆ F` with `|H| = h`, embeds the `n` instance points into `H^m`
(`h^m ≥ n`), and reads off a Reed–Muller code of total degree `d = (h-1)·m`, i.e. dimension
`m` and encoding degree `m·(h-1)`.

`Section96SelectedGridParametersFor` bundles the ordinary selector output `toSel` with the
extra grid numerics `(gridDim, gridAlpha)` (the paper's `(m, h)`) and the grid
side conditions: the source has `dimension = m` and `encodingDegree = m·(h-1)`, the alphabet
fits in the field (`h ≤ |F|`), and the grid has enough capacity (`n ≤ h^m`).  These are the
data `section96Selected_binaryAssociatedDomain` uses to build the per-instance
binary domain over the §9.5 source. -/
structure Section96SelectedGridParametersFor
    (profile : RightDegreeReductionProfile)
    (α : ℝ) (n k N : ℕ) (ε : ℝ) where
  /-- The underlying ordinary §9.6 selector output (for Theorem 14). -/
  toSel : Section96SelectedParametersFor profile α n k N ε
  /-- The paper's grid dimension `m` (`m ≈ (log n)^{1-α}`). -/
  gridDim : ℕ
  /-- The paper's grid alphabet size `h = |H|` (`h ≈ 2^{(log n)^α}`). -/
  gridAlpha : ℕ
  /-- Grid shape: the source dimension is `m`. -/
  dimension_eq : toSel.selected.source.dimension = gridDim
  /-- Grid shape: the source encoding degree is the paper's `d = (h-1)·m`. -/
  encodingDegree_eq : toSel.selected.source.encodingDegree = gridDim * (gridAlpha - 1)
  /-- The grid alphabet fits in the field (`H ⊆ F`, `|H| = h ≤ |F|`). -/
  gridAlpha_le_fieldCard : gridAlpha ≤ toSel.selected.source.fieldCard
  /-- **§9.6 MR21 field-regularity floor** (the condition `hFreg` of Theorem 18).
  The §16 outer degree-root absorption term `m·d'·(32·B²·m)^4 ≤ |F|` of `section96GridFieldBound`
  dominates `1048576·m·d'` (since `(32·B²·m)^4 ≥ 2^20 = 1048576` for `m ≥ 1`,
  `B = section96AbsorbBase`; see `section96_1048576_le_absorb_pow`).  This exposes the field-card
  lower bound, not visible on `Section96SelectedParametersFor`, that gives the MR21 regime
  condition `hFreg`. -/
  hFregFloor :
    1048576 * toSel.selected.source.dimension * toSel.selected.source.decodingDegree ≤
      toSel.selected.source.fieldCard
  /-- **§9.6 MR21 field-regularity floor for the inner dim-`4b` realization** (`hFreg` for the
  inner exact `K = F` use of Theorem 18).  The §16 inner degree-root absorption term
  `innerDim·innerDec·(32·B²·innerDim)^4 ≤ |F|` of `section96GridFieldBound` dominates
  `1048576·innerDim·innerDec` for `innerDim ≥ 1`.
  Stated over the inner outer-target profile `𝒟₁ = sel.toInnerRealization.fst.source`. -/
  hFregInnerFloor :
    1048576 * toSel.selected.toInnerRealization.fst.source.dimension *
        toSel.selected.toInnerRealization.fst.source.decodingDegree ≤
      toSel.selected.source.fieldCard
  /-- **§9.6 subfield (`|𝕂|`) floor for the manifold-degree condition** (`hK` for Theorem 18).
  The manifold-degree window `|𝔽|² < 8·|𝕂|·d'²` reduces (with the granularity
  overshoot `|𝔽| ≤ p·d'·(1/ε)^787`) to the `p²`-scaled subfield floor
  `p² · ⌈(1/ε)^1574⌉ ≤ |𝕂| = p^{g₁}`.  The ceiling term
  is `theorem14SubfieldHMDBudgetMin ε` (`PCP.MRTwoQuery.Theorem14.ListMax`); it is inlined
  here as `Nat.ceil (Real.rpow (1/ε) 1574)` so the field can be stated in this module. -/
  hHMDSubfieldFloor :
    toSel.selected.fieldPrime ^ 2 *
        Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ)) ≤
      toSel.selected.fieldPrime ^ toSel.selected.subfieldDegree
  /-- Grid capacity: `n ≤ h^m`, so the `n` instance points embed injectively into `H^m`. -/
  gridCapacity : n ≤ gridAlpha ^ gridDim
  /-- The grid alphabet is nontrivial (`h ≥ 2`, so `h - 1 ≥ 1`). -/
  two_le_gridAlpha : 2 ≤ gridAlpha
  /-- The §9.5 `lemma93PolyQ` product bound at grid degree `d = m·(h-1)`:
  `d · (1+k+⌈log₂(d+2)⌉+Δ)^4 ≤ d'`.  It follows from `section96GridDecodingDegree`
  (whose outermost `max` term is exactly this product).  This is the data the §9.5
  `decoding_condition` field uses (after unfolding `lemma93PolyQ`). -/
  decoding_condition_poly :
    toSel.selected.source.encodingDegree *
        (1 + k + Nat.clog 2 (toSel.selected.source.encodingDegree + 2) +
          toSel.selected.Delta) ^ 4 ≤
      toSel.selected.source.decodingDegree
  /-- The subpower exponent for the §9.5 `log_kd_subpower` witness (`log(k·d) ≤ m^e`). -/
  subpower_exponent : ℝ
  subpower_exponent_pos : 0 < subpower_exponent
  subpower_exponent_lt_one : subpower_exponent < 1
  /-- The §9.5 `log_kd_subpower` bound at grid shape: `log(max 2 (k·d)) ≤ (max 2 m)^e`.
  A §9.6 selection numeric, proved from the grid shape `m = max 5 ⌈ℓ^{1-α}⌉`,
  `d = m·(h-1)`, `h = 2^⌈ℓ^α⌉`, `k ≤ ℓ^α` (`ℓ = logb 2 n`). -/
  subpower_bound :
    PCP.logNatSize (Nat.max 2 (k * toSel.selected.source.encodingDegree)) ≤
      Real.rpow (Nat.max 2 gridDim : ℝ) subpower_exponent
  /-- **§9.4 Hadamard-arity budget (Lemma 9.5), numeric.**
  `T(Δ)^4·k + 5 ≤ ((k+T(Δ)+1)·4b+1)^4` with `4b = section96GridInnerDim k d` the §9.3-output
  inner dimension's power-reduction base.  The §9.4 Hadamard dimension is `M·τ ≥ 2^w` with
  `w = 4·⌈log₂((k+T(Δ)+1)·4b+1)⌉`, so `2^w ≥ ((k+T(Δ)+1)·4b+1)^4` (by `Nat.le_pow_clog`); this
  field is the inequality that gives `T(Δ)^4·k+5 ≤ 2^w`.  Proved from the grid range
  (`k ≤ ℓ^α ≤ 4b`, so the inner dimension `4b` carries the `k` factor, `B^4 ≥ 64·k`, and the
  arity `k+T(Δ)+1 ≥ T(Δ)` carries `T(Δ)^4`).  No largeness precondition beyond the
  range is needed: `2^w` dominates `T(Δ)^4·k` for all valid grid parameters. -/
  hadArity_pow_budget :
    profile.T toSel.selected.Delta ^ (4 : ℕ) * k + 5 ≤
      ((k + profile.T toSel.selected.Delta + 1) *
          section96GridInnerDim k toSel.selected.source.encodingDegree + 1) ^ (4 : ℕ)
  /-- The §9.6 budget lower bound on `|𝕂|` (`B_K = subfieldBound`), exposed so the size bound
  can read off the chosen subfield card range. -/
  subfieldBound : ℕ
  /-- The §9.6 budget lower-bound on `|F|` (`B_F = fieldBound`). -/
  fieldBound : ℕ
  /-- The fixed Δ-extension-degree budget exponent `Bᵟ` appearing in `fieldCard_le`. -/
  deltaFieldDegreeBudget : ℕ
  /-- **Upper bound on `|𝕂| = p^{g₁}`** (for the paper's size bound): the selector chooses the
  subfield card within one base-`p` step of `B_K`, so `|𝕂| ≤ p · (B_K + 2)`. -/
  subfieldCard_le :
    toSel.selected.fieldPrime ^ toSel.selected.subfieldDegree ≤
      toSel.selected.fieldPrime * (subfieldBound + 2)
  /-- **Upper bound on `|F| = (p^{g₁})^{g₂'}`** (for the almost-linear graph-size bound).  With
  `g₂' = max 2 (max g₂ Bᵟ)`,
  `|F| ≤ |𝕂|² · (|𝕂|·(B_F + 2)) · |𝕂|^{Bᵟ}` where `|𝕂| = p^{g₁}` and `Bᵟ` is the
  fixed Δ-extension-degree budget.  This is `poly(|𝕂|, B_F)` for the fixed exponent `Bᵟ`. -/
  fieldCard_le :
    toSel.selected.source.fieldCard ≤
      (toSel.selected.fieldPrime ^ toSel.selected.subfieldDegree) ^ 2 *
        ((toSel.selected.fieldPrime ^ toSel.selected.subfieldDegree) * (fieldBound + 2)) *
        (toSel.selected.fieldPrime ^ toSel.selected.subfieldDegree) ^ deltaFieldDegreeBudget
  /-- **Grid logarithmic near-tightness (Corollary 17).**  The dominant size factor of
  Theorem 14 is `|F|^m`; its `b0` budget needs `m·log h ≈ log n` (`h = gridAlpha`,
  `m = gridDim`).  This is the grid capacity near-tightness in logarithmic form.  Exact
  minimality `h^{m-1} < n` fails here, because of the `max 5` floor in
  `m = max 5 ⌈ℓ^{1-α}⌉`.  With `ℓ = logb 2 n`,
  `log₂ gridAlpha = ⌈ℓ^α⌉ ≤ ℓ^α + 1` and `gridDim = max 5 ⌈ℓ^{1-α}⌉ ≤ ℓ^{1-α} + 6`, so
  `gridDim·log₂ gridAlpha ≤ (ℓ^{1-α}+6)(ℓ^α+1) = ℓ + ℓ^{1-α} + 6·ℓ^α + 6`.  The `o(log n)`
  excess `ℓ^{1-α} + 6·ℓ^α + 6` is absorbed into the `(ov/6)·log R` margin of the `b0` budget
  (and the small-`n` regime into the family-level `sizeC`). -/
  grid_log_near_tight :
    (gridDim : ℝ) * Real.logb 2 (gridAlpha : ℝ) ≤
      Real.logb 2 (n : ℝ) +
        (Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) +
          6 * Real.rpow (Real.logb 2 (n : ℝ)) α + 6)

/-- `2 * 131072 = 262144 ≤ 16 * section96AbsorbBase ^ 32` (`B = 2^12`). -/
theorem section96AbsorbBase_ge_innerCodeScale :
    (262144 : ℕ) ≤ 16 * section96AbsorbBase ^ 32 := by
  have hB : (4 : ℕ) ≤ section96AbsorbBase := four_le_section96AbsorbBase
  calc (262144 : ℕ) ≤ 16 * 4 ^ 32 := by norm_num
    _ ≤ 16 * section96AbsorbBase ^ 32 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB 32)

/-- The §16 outer degree-root absorption factor `(32·B²·m)^4` dominates `1048576 = 2^20`
for every `m ≥ 1`.  With `B = section96AbsorbBase ≥ 4`, even the crude bound
`32·B²·m ≥ 32·4²·1 = 512` gives `(32·B²·m)^4 ≥ 512^4 = 2^36 ≥ 2^20`.  This is the arithmetic
behind the §9.6 MR21 field-regularity floor `1048576·m·d' ≤ |𝔽|` (`hFregFloor`). -/
theorem section96_1048576_le_absorb_pow (m : ℕ) (hm : 1 ≤ m) :
    (1048576 : ℕ) ≤ (32 * section96AbsorbBase ^ 2 * m) ^ 4 := by
  have hB : (4 : ℕ) ≤ section96AbsorbBase := four_le_section96AbsorbBase
  have h512 : (512 : ℕ) ≤ 32 * section96AbsorbBase ^ 2 * m := by
    calc (512 : ℕ) = 32 * 4 ^ 2 * 1 := by norm_num
      _ ≤ 32 * section96AbsorbBase ^ 2 * m :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB 2)) hm
  calc (1048576 : ℕ) ≤ 512 ^ 4 := by norm_num
    _ ≤ (32 * section96AbsorbBase ^ 2 * m) ^ 4 := Nat.pow_le_pow_left h512 4

/-- **§9.4 inner code-distance smallness from the §9.6 field/prime floors (Corollary 17).**
Given the §16 distance-absorption floor `16·B^32·d'+1 ≤ |𝔽|` (`B = section96AbsorbBase`) and a
prime floor `262145 ≤ p`, the §9.4 inner code term `(d'/|𝔽| + 1/p)·131072` is `< 1`.  The first
ratio is `< 1/(16·B^32) ≤ 1/262144` and the second is `≤ 1/262145 < 1/262144`. -/
theorem section96_innerCode_small_of_floors
    (decodingDegree fieldCard p : ℕ)
    (hF : 1 < fieldCard) (hp : 262145 ≤ p)
    (hdist : 16 * section96AbsorbBase ^ 32 * decodingDegree + 1 ≤ fieldCard) :
    ((decodingDegree : ℝ) / (fieldCard : ℝ) + 1 / (p : ℝ)) * 131072 < 1 := by
  have hFpos : (0 : ℝ) < (fieldCard : ℝ) := by
    have : 0 < fieldCard := Nat.zero_lt_of_lt hF
    exact_mod_cast this
  have hppos : (0 : ℝ) < (p : ℝ) := by
    have : 0 < p := by omega
    exact_mod_cast this
  -- `1/p ≤ 1/262145 < 1/262144`.
  have hp_ratio : (1 : ℝ) / (p : ℝ) < 1 / 262144 := by
    rw [div_lt_div_iff₀ hppos (by norm_num)]
    have : (262144 : ℝ) < (p : ℝ) := by
      have : (262145 : ℕ) ≤ p := hp
      have : (262145 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
      linarith
    linarith
  -- `d'/|𝔽| < 1/262144`: either `d' = 0` (ratio `0`) or `d' ≥ 1` (ratio `< 1/(16·B^32) ≤ 1/262144`).
  have hd_ratio : (decodingDegree : ℝ) / (fieldCard : ℝ) ≤ 1 / 262144 := by
    rcases Nat.eq_zero_or_pos decodingDegree with hd0 | hdpos
    · subst hd0
      rw [Nat.cast_zero, zero_div]; norm_num
    · have hBscale : (262144 : ℕ) ≤ 16 * section96AbsorbBase ^ 32 :=
        section96AbsorbBase_ge_innerCodeScale
      -- `262144 * d' ≤ 16·B^32·d' < |𝔽|`, so `d'/|𝔽| ≤ d'/(262144·d') = 1/262144`.
      have hkey : (262144 : ℕ) * decodingDegree ≤ fieldCard := by
        have h1 : 262144 * decodingDegree ≤ 16 * section96AbsorbBase ^ 32 * decodingDegree :=
          Nat.mul_le_mul_right _ hBscale
        omega
      have hkeyR : (262144 : ℝ) * (decodingDegree : ℝ) ≤ (fieldCard : ℝ) := by
        exact_mod_cast hkey
      exact section8_div_le_inv_of_scaled_le hFpos (by norm_num) hkeyR
  have hsum : (decodingDegree : ℝ) / (fieldCard : ℝ) + 1 / (p : ℝ) < 1 / 131072 := by
    have : (1 : ℝ) / 262144 + 1 / 262144 = 1 / 131072 := by norm_num
    linarith [hd_ratio, hp_ratio]
  exact section8_mul_lt_one_of_lt_inv_131072 hsum

/-- **§9.4 inner code-distance smallness from a fixed-constant card floor.**

Variant of `section96_innerCode_small_of_floors` that needs only the fixed `O(1)·d'` card floor
`262144·d' + 1 ≤ |𝔽|`, instead of the larger `16·B^32·d' ≈ 2^388·d'` floor.  As in Lemma 9.5,
the inner-code distance term enters `δ_min` only through
the card ratio `d'/|𝔽|`, so a fixed `O(1)·d'` field floor suffices; the inner list-scale constant
lives in `l_max` (the soundness constant), not in a `B^k` field floor.

Same argument as `section96_innerCode_small_of_floors`, without the `262144 ≤ 16·B^32`
(`section96AbsorbBase_ge_innerCodeScale`) step. -/
theorem section96_innerCode_small_of_small_floor
    (decodingDegree fieldCard p : ℕ)
    (hF : 1 < fieldCard) (hp : 262145 ≤ p)
    (hdist : 262144 * decodingDegree + 1 ≤ fieldCard) :
    ((decodingDegree : ℝ) / (fieldCard : ℝ) + 1 / (p : ℝ)) * 131072 < 1 := by
  have hFpos : (0 : ℝ) < (fieldCard : ℝ) := by
    have : 0 < fieldCard := Nat.zero_lt_of_lt hF
    exact_mod_cast this
  have hppos : (0 : ℝ) < (p : ℝ) := by
    have : 0 < p := by omega
    exact_mod_cast this
  -- `1/p ≤ 1/262145 < 1/262144`.
  have hp_ratio : (1 : ℝ) / (p : ℝ) < 1 / 262144 := by
    rw [div_lt_div_iff₀ hppos (by norm_num)]
    have : (262144 : ℝ) < (p : ℝ) := by
      have : (262145 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    linarith
  -- `d'/|𝔽| ≤ 1/262144`: either `d' = 0` (ratio `0`) or `262144·d' ≤ |𝔽|` directly from the floor.
  have hd_ratio : (decodingDegree : ℝ) / (fieldCard : ℝ) ≤ 1 / 262144 := by
    rcases Nat.eq_zero_or_pos decodingDegree with hd0 | hdpos
    · subst hd0
      rw [Nat.cast_zero, zero_div]; norm_num
    · have hkeyR : (262144 : ℝ) * (decodingDegree : ℝ) ≤ (fieldCard : ℝ) := by
        have : (262144 : ℕ) * decodingDegree ≤ fieldCard := by omega
        exact_mod_cast this
      exact section8_div_le_inv_of_scaled_le hFpos (by norm_num) hkeyR
  have hsum : (decodingDegree : ℝ) / (fieldCard : ℝ) + 1 / (p : ℝ) < 1 / 131072 := by
    have : (1 : ℝ) / 262144 + 1 / 262144 = 1 / 131072 := by norm_num
    linarith [hd_ratio, hp_ratio]
  exact section8_mul_lt_one_of_lt_inv_131072 hsum

/-- Base-monotone lift of a positive-exponent reciprocal rpow: if `1 ≤ a ≤ b` and `0 ≤ e`, then
`(1/b)^e ≤ (1/a)^e`. -/
theorem section96_rpow_inv_antitone_nat (a b : ℕ) (e : ℝ)
    (ha : 1 ≤ a) (hab : a ≤ b) (he : 0 ≤ e) :
    Real.rpow (1 / (b : ℝ)) e ≤ Real.rpow (1 / (a : ℝ)) e := by
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hle : (1 : ℝ) / (b : ℝ) ≤ 1 / (a : ℝ) := by
    apply one_div_le_one_div_of_le hapos
    exact_mod_cast hab
  exact Real.rpow_le_rpow (by positivity) hle he

/-- **§9.4 inner `δ_min` smallness from the §9.6 prime/Δ floors (Corollary 17).**
Given a nonnegative constant `Cval` (the §9.4 witness constant `max(√2,(1/c_T)^{1-α})`) and prime/Δ
floors `pmin ≤ p`, `DeltaMin ≤ Δ` at which both scaled branches are `< 1/4`, the §9.4 inner
`δ_min` upper bound `Cval·max((1/p)^{1/12},(1/Δ)^{1-α})` is `< 1/4`. -/
theorem section96_innerDeltaMin_small_of_floors
    (Cval : ℝ) (hCval : 0 ≤ Cval) (alpha : ℝ) (halpha : alpha < 1)
    (pmin p DeltaMin Delta : ℕ)
    (hpmin : 1 ≤ pmin) (hp : pmin ≤ p)
    (hDeltaMin : 1 ≤ DeltaMin) (hDelta : DeltaMin ≤ Delta)
    (hpmin_branch : Cval * Real.rpow (1 / (pmin : ℝ)) (1 / 12) < 1 / 4)
    (hDeltaMin_branch : Cval * Real.rpow (1 / (DeltaMin : ℝ)) (1 - alpha) < 1 / 4) :
    Cval *
        max (Real.rpow (1 / (p : ℝ)) (1 / 12))
          (Real.rpow (1 / (Delta : ℝ)) (1 - alpha)) < 1 / 4 := by
  have hαpos : (0 : ℝ) ≤ 1 - alpha := by linarith
  -- Lift each branch from the floor to the chosen value.
  have hpbranch : Cval * Real.rpow (1 / (p : ℝ)) (1 / 12) < 1 / 4 := by
    apply lt_of_le_of_lt _ hpmin_branch
    apply mul_le_mul_of_nonneg_left _ hCval
    exact section96_rpow_inv_antitone_nat pmin p (1 / 12) hpmin hp (by norm_num)
  have hDbranch : Cval * Real.rpow (1 / (Delta : ℝ)) (1 - alpha) < 1 / 4 := by
    apply lt_of_le_of_lt _ hDeltaMin_branch
    apply mul_le_mul_of_nonneg_left _ hCval
    exact section96_rpow_inv_antitone_nat DeltaMin Delta (1 - alpha) hDeltaMin hDelta hαpos
  -- `Cval·max(a,b) = max(Cval·a, Cval·b) < 1/4`.
  rw [mul_max_of_nonneg _ _ hCval]
  exact max_lt hpbranch hDbranch

/-- **Grid logarithmic near-tightness algebra (Corollary 17).**

The real-arithmetic core of the `grid_log_near_tight` field.  With `ℓ ≥ 1`, the grid dimension
`m = max 5 ⌈ℓ^{1-α}⌉` and alphabet-log `a = ⌈ℓ^α⌉`, given `(a : ℝ) ≤ ℓ^α + 1` and
`m ≤ ℓ^{1-α} + 6` (the `max 5` floor folded into the `+6`), we get
`m·a ≤ (ℓ^{1-α}+6)(ℓ^α+1) = ℓ + ℓ^{1-α} + 6·ℓ^α + 6` using `ℓ^α·ℓ^{1-α} = ℓ`.

The `+6` covers both branches: on the `⌈ℓ^{1-α}⌉ ≥ 5` branch `m = ⌈ℓ^{1-α}⌉ ≤ ℓ^{1-α}+1 ≤ ℓ^{1-α}+6`;
on the floor branch `m = 5 ≤ ℓ^{1-α}+6` (`ℓ^{1-α} ≥ 1`). -/
theorem grid_log_near_tight_algebra
    {ℓ α mR aR : ℝ}
    (hℓ1 : 1 ≤ ℓ)
    (haR_le : aR ≤ Real.rpow ℓ α + 1)
    (haR_nonneg : 0 ≤ aR)
    (hmR_le : mR ≤ Real.rpow ℓ (1 - α) + 6) :
    mR * aR ≤ ℓ + (Real.rpow ℓ (1 - α) + 6 * Real.rpow ℓ α + 6) := by
  have hℓpos : (0 : ℝ) < ℓ := lt_of_lt_of_le one_pos hℓ1
  have hα_rpow_pos : 0 < Real.rpow ℓ α := Real.rpow_pos_of_pos hℓpos α
  have h1α_rpow_pos : 0 < Real.rpow ℓ (1 - α) := Real.rpow_pos_of_pos hℓpos (1 - α)
  -- `ℓ^α · ℓ^{1-α} = ℓ^1 = ℓ`.
  have hsplit : Real.rpow ℓ α * Real.rpow ℓ (1 - α) = ℓ := by
    show ℓ ^ α * ℓ ^ (1 - α) = ℓ
    rw [← Real.rpow_add hℓpos]
    have heq : α + (1 - α) = 1 := by ring
    rw [heq, Real.rpow_one]
  -- `mR·aR ≤ (ℓ^{1-α}+6)(ℓ^α+1)` by monotonicity (both factors nonneg).
  have hprod : mR * aR ≤ (Real.rpow ℓ (1 - α) + 6) * (Real.rpow ℓ α + 1) := by
    apply mul_le_mul hmR_le haR_le haR_nonneg
    exact section8_nonneg_add_six_of_nonneg h1α_rpow_pos.le
  refine le_trans hprod ?_
  -- `(ℓ^{1-α}+6)(ℓ^α+1) = ℓ + ℓ^{1-α} + 6ℓ^α + 6` using `ℓ^α·ℓ^{1-α} = ℓ`.
  have heq2 : (Real.rpow ℓ (1 - α) + 6) * (Real.rpow ℓ α + 1) =
      ℓ + (Real.rpow ℓ (1 - α) + 6 * Real.rpow ℓ α + 6) := by
    linear_combination hsplit
  rw [heq2]

end

end
end PCP.MRTwoQuery
