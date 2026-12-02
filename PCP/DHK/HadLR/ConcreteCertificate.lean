import PCP.DHK.HadLR.ConcreteListSoundness

/-!
# Had-LR list soundness for read-coherent edges

Had-LR is the Hadamard-based bipartite construction analysed in Section 11 of Moshkovitz–Raz
(MR): a left vertex carries a local linear answer on a subspace through a tuple of points, and a
right vertex reads the Hadamard word `f`. This file bounds the probability of the event that an
edge is satisfied, the left answer reads the right value at the queried point
(`hadLRIndexedLeftReadMatchesRight`), and the left answer is not the restriction of any heavy
global linear candidate of `f`. The bound is `3δ + C · δInside`, combining the folded Hadamard
linearity-test bound of `PCP.DHK.HadLintest.FoldedCertificate` with the collision bound for
restrictions of distinct linear functions. As a consequence, the same bound holds for the event
that the tuple decoded from the left answer is not explained by any heavy candidate
(`eventProb_hadLRIndexedReadCoherentDecodeMisses_heavyLinearCandidates_le`).
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

variable {F : Type*} {m k : ℕ}

section ConcreteReadCertificate

variable [Field F] [Fintype F] [DecidableEq F]
variable [Nonempty (HadAmbient F m)]
variable [Fintype (HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadAmbient F m →ₗ[F] F)]
variable [Fintype Fˣ]

/--
The read equality of Had-LR for an indexed left vertex and an outgoing edge: the local left
linear answer, evaluated at the full outgoing parameter, equals the right Hadamard word `f` at the
queried ambient point.
-/
def hadLRIndexedLeftReadMatchesRight {ι : Type*}
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    (sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k) : Prop :=
  leftLinear sample.1 (hadLREdgeParamAsFullNonzero sample.2).1 =
    f (hadLREdgeQuery (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2)

/--
The bad Had-LR event: the edge passes the folded line-test view, the local left answer reads
the right value at the queried point, and the local left answer is not the restriction of any of
the heavy global linear candidates `heavyLinearCandidates f (δ³)`.
-/
def hadLRIndexedReadCoherentCanonicalLeftOutside {ι : Type*}
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F)
    (Oracle : LinTestOracle F m)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    (δ : ℝ)
    (sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k) : Prop :=
  hadLREdgeSatisfied f Oracle (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2 ∧
    (hadLRIndexedLeftReadMatchesRight
        (F := F) (m := m) (k := k) tuple f leftLinear sample ∧
      hadLRLeftOutsideLinearList
        (F := F) (m := m) (k := k) tuple
        (heavyLinearCandidates f (δ ^ (3 : ℕ))) leftLinear sample)

omit [Fintype F] [DecidableEq F] [Nonempty (HadAmbient F m)]
  [Fintype (HadAmbient F m →ₗ[F] F)]
  [DecidableEq (HadAmbient F m →ₗ[F] F)] [Fintype Fˣ] in
/-- The left-parameter point `(0, e_j, 0)`, at which the left subspace map evaluates to the
`j`-th tuple point. -/
def hadLRTupleEvalParam (j : Fin k) : HadLRLinTestParam F k :=
  (0, (Pi.single j 1, 0))

omit [Fintype F] [DecidableEq F] [Nonempty (HadAmbient F m)]
  [Fintype (HadAmbient F m →ₗ[F] F)]
  [DecidableEq (HadAmbient F m →ₗ[F] F)] [Fintype Fˣ] in
@[simp]
theorem hadLRLeftSubspaceLinearMap_tupleEvalParam {ι : Type*}
    (tuple : ι → Fin k → HadAmbient F m)
    (a : HadLRIndexedLeft F m ι) (j : Fin k) :
    hadLRLeftSubspaceLinearMap (F := F) (m := m) (k := k) tuple a
        (hadLRTupleEvalParam (F := F) j) = tuple a.1 j := by
  ext r
  simp [hadLRTupleEvalParam, hadLRLeftSubspaceLinearMap, HadLRLinTestParam.alpha,
    HadLRLinTestParam.coeff, HadLRLinTestParam.beta, Pi.single_apply]

omit [Fintype F] [DecidableEq F] [Nonempty (HadAmbient F m)]
  [Fintype (HadAmbient F m →ₗ[F] F)]
  [DecidableEq (HadAmbient F m →ₗ[F] F)] [Fintype Fˣ] in
theorem hadLR_decodesTuple_of_globalCandidateRestriction_eq {ι : Type*}
    (tuple : ι → Fin k → HadAmbient F m)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    (a : HadLRIndexedLeft F m ι)
    (candidate : HadAmbient F m →ₗ[F] F)
    (h :
      leftLinear a =
        hadLRGlobalCandidateRestriction
          (F := F) (m := m) (k := k) tuple a candidate) :
    (fun j : Fin k => leftLinear a (hadLRTupleEvalParam (F := F) j)) =
      fun j : Fin k => candidate (tuple a.1 j) := by
  funext j
  rw [h]
  change candidate
      (hadLRLeftSubspaceLinearMap (F := F) (m := m) (k := k) tuple a
        (hadLRTupleEvalParam (F := F) j)) =
    candidate (tuple a.1 j)
  rw [hadLRLeftSubspaceLinearMap_tupleEvalParam]

/--
The decode-failure event: the edge is satisfied, the left answer reads the right value, and the
tuple obtained by evaluating the local left answer at the parameters `hadLRTupleEvalParam j`
differs from the values of every heavy global candidate on the tuple points.
-/
def hadLRIndexedReadCoherentDecodeMisses {ι : Type*}
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F)
    (Oracle : LinTestOracle F m)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    (δ : ℝ)
    (sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k) : Prop :=
  hadLREdgeSatisfied f Oracle (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2 ∧
    hadLRIndexedLeftReadMatchesRight
      (F := F) (m := m) (k := k) tuple f leftLinear sample ∧
      ∀ candidate :
          {candidate : HadAmbient F m →ₗ[F] F //
            candidate ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))},
        (fun j : Fin k =>
            leftLinear sample.1 (hadLRTupleEvalParam (F := F) j)) ≠
          fun j : Fin k => candidate.1 (tuple sample.1.1 j)

/--
The probability of `hadLRIndexedReadCoherentCanonicalLeftOutside` is at most
`3δ + C · δInside`, for a homogeneous word `f`, `0 < δ ≤ 1`, and field-size conditions
`1/|F| ≤ δ⁶/4`, `1/|F| ≤ δ³`, `1/√|F| ≤ δ³`, `m |F| log |F| ≤ |CoordinateDirection F m|`, and
`(2/δ³)(2/|F|) ≤ C · δInside`.
-/
theorem eventProb_hadLRIndexedReadCoherentCanonicalLeftOutsideSatisfied_le_three_delta_add_restrictionBudget_foldedConcrete
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    {δ C δInside : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 4)
    (hcard_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hsqrt_delta : 1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hbudget :
      (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) ≤ C * δInside) :
    eventProb
        (hadLRIndexedReadCoherentCanonicalLeftOutside
          (F := F) (m := m) (k := k) tuple f Oracle leftLinear δ) ≤
      3 * δ + C * δInside := by
  classical
  let candidates : Finset (HadAmbient F m →ₗ[F] F) :=
    heavyLinearCandidates f (δ ^ (3 : ℕ))
  let Candidate := {candidate : HadAmbient F m →ₗ[F] F // candidate ∈ candidates}
  let Good : HadLRIndexedLeft F m ι → Finset Candidate :=
    hadLRLeftGoodRestrictions
      (F := F) (m := m) (k := k) tuple candidates leftLinear
  let candidateLinear :
      HadLRIndexedLeft F m ι → Candidate → HadLRLinTestParam F k →ₗ[F] F :=
    fun a candidate =>
      hadLRGlobalCandidateRestriction
        (F := F) (m := m) (k := k) tuple a candidate.1
  let LeftOutside : HadLRIndexedLeft F m ι × HadLREdgeParam F k → Prop :=
    fun sample =>
      hadLRIndexedLeftReadMatchesRight
          (F := F) (m := m) (k := k) tuple f leftLinear sample ∧
        hadLRLeftOutsideLinearList
          (F := F) (m := m) (k := k) tuple candidates leftLinear sample
  have hcandidate_card :
      (Fintype.card Candidate : ℝ) ≤ 2 / δ ^ (3 : ℕ) := by
    have hheavy :
        ((heavyLinearCandidates f (δ ^ (3 : ℕ))).card : ℝ) ≤
          2 / δ ^ (3 : ℕ) :=
      heavyLinearCandidates_card_le_two_div_delta_cube_finiteField
        (K := F) (V := HadAmbient F m) f hδ_pos hfield_delta
    have hcard_eq :
        Fintype.card Candidate = (heavyLinearCandidates f (δ ^ (3 : ℕ))).card := by
      dsimp [Candidate, candidates]
      exact Fintype.card_coe (heavyLinearCandidates f (δ ^ (3 : ℕ)))
    simp [hcard_eq] at hheavy ⊢
    exact hheavy
  change
    eventProb (fun sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k =>
      hadLREdgeSatisfied f Oracle (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2 ∧
        LeftOutside sample) ≤
      3 * δ + C * δInside
  refine
    eventProb_hadLRIndexedLeftOutsideSatisfied_le_three_delta_add_linearCandidateBudget_foldedConcrete
      (F := F) (m := m) (k := k) (ι := ι) (Candidate := Candidate)
      tuple f Oracle Good leftLinear candidateLinear LeftOutside
      (δ := δ) (L := 2 / δ ^ (3 : ℕ)) (C := C) (δInside := δInside)
      hf hm hδ_pos hδ_le_one hcard_delta hsqrt_delta hDir ?_ ?_ ?_ hbudget
  · intro a p _hsatisfied hleft hright
    have hread :
        leftLinear a (hadLREdgeParamAsFullNonzero p).1 =
          f (hadLREdgeQuery (tuple a.1) a.2.1 a.2.2 p) := hleft.1
    have hleftOutside :
        hadLRLeftOutsideLinearList
          (F := F) (m := m) (k := k) tuple candidates leftLinear (a, p) := hleft.2
    have hmatch :
        ∃ candidate : HadAmbient F m →ₗ[F] F,
          candidate ∈ candidates ∧
            f (hadLREdgeQuery (tuple a.1) a.2.1 a.2.2 p) =
              candidate (hadLREdgeQuery (tuple a.1) a.2.1 a.2.2 p) := by
      by_contra hnone
      exact hright (by
        intro candidate hcandidate hvalue
        exact hnone ⟨candidate, hcandidate, hvalue⟩)
    rcases hmatch with ⟨candidate, hcandidate, hvalue⟩
    refine ⟨⟨candidate, hcandidate⟩, ?_, ?_⟩
    · change ⟨candidate, hcandidate⟩ ∈
        (Finset.univ.filter fun candidate : Candidate =>
          leftLinear a ≠
            hadLRGlobalCandidateRestriction
              (F := F) (m := m) (k := k) tuple a candidate.1)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hleftOutside ⟨candidate, hcandidate⟩⟩
    · calc
        leftLinear a (hadLREdgeParamAsFullNonzero p).1
            = f (hadLREdgeQuery (tuple a.1) a.2.1 a.2.2 p) := hread
        _ = candidate (hadLREdgeQuery (tuple a.1) a.2.1 a.2.2 p) := hvalue
        _ = candidateLinear a ⟨candidate, hcandidate⟩
              (hadLREdgeParamAsFullNonzero p).1 := by
            change candidate (hadLREdgeQuery (tuple a.1) a.2.1 a.2.2 p) =
              candidate
                (hadLRLeftSubspaceLinearMap
                  (F := F) (m := m) (k := k) tuple a
                  (hadLREdgeParamAsFullNonzero p).1)
            rw [hadLRLeftSubspaceLinearMap_fullNonzero_eq_hadLREdgeQuery]
  · intro a candidate hcandidate
    change leftLinear a ≠
      hadLRGlobalCandidateRestriction
        (F := F) (m := m) (k := k) tuple a candidate.1
    change candidate ∈
      (Finset.univ.filter fun candidate : Candidate =>
        leftLinear a ≠
          hadLRGlobalCandidateRestriction
            (F := F) (m := m) (k := k) tuple a candidate.1) at hcandidate
    exact (Finset.mem_filter.mp hcandidate).2
  · intro a
    have hle_univ :
        ((Good a).card : ℝ) ≤ (Fintype.card Candidate : ℝ) := by
      exact_mod_cast Finset.card_le_univ (s := Good a)
    exact hle_univ.trans hcandidate_card

/--
Had-LR list soundness, the form of MR Propositions 11.0.3 and 11.0.4 used here: for a
homogeneous word `f`, `0 < δ ≤ 1`, `1/|F| ≤ δ⁸/16`, `m |F| log |F| ≤ |CoordinateDirection F m|`
and `(2/δ³)(2/|F|) ≤ C · δInside`, the probability that an edge is satisfied, the left answer
reads the right Hadamard value at the edge query, and the left answer is outside the
restrictions of the heavy global list is at most `3δ + C · δInside`.

Unlike
`eventProb_hadLRIndexedCanonicalLeftOutsideSatisfied_le_three_delta_add_restrictionBudget_foldedConcrete_fieldPowerBudget`,
the read equality is part of the event rather than a hypothesis.
-/
theorem eventProb_hadLRIndexedReadCoherentCanonicalLeftOutsideSatisfied_le_three_delta_add_restrictionBudget_foldedConcrete_fieldPowerBudget
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    {δ C δInside : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hbudget :
      (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) ≤ C * δInside) :
    eventProb
        (hadLRIndexedReadCoherentCanonicalLeftOutside
          (F := F) (m := m) (k := k) tuple f Oracle leftLinear δ) ≤
      3 * δ + C * δInside := by
  classical
  let candidates : Finset (HadAmbient F m →ₗ[F] F) :=
    heavyLinearCandidates f (δ ^ (3 : ℕ))
  let Candidate := {candidate : HadAmbient F m →ₗ[F] F // candidate ∈ candidates}
  let Good : HadLRIndexedLeft F m ι → Finset Candidate :=
    hadLRLeftGoodRestrictions
      (F := F) (m := m) (k := k) tuple candidates leftLinear
  let candidateLinear :
      HadLRIndexedLeft F m ι → Candidate → HadLRLinTestParam F k →ₗ[F] F :=
    fun a candidate =>
      hadLRGlobalCandidateRestriction
        (F := F) (m := m) (k := k) tuple a candidate.1
  let LeftOutside : HadLRIndexedLeft F m ι × HadLREdgeParam F k → Prop :=
    fun sample =>
      hadLRIndexedLeftReadMatchesRight
          (F := F) (m := m) (k := k) tuple f leftLinear sample ∧
        hadLRLeftOutsideLinearList
          (F := F) (m := m) (k := k) tuple candidates leftLinear sample
  rcases fieldLosses_of_inv_card_le_delta_eight_div_sixteen
      (F := F) hδ_pos hδ_le_one hfield_power with
    ⟨hfield_delta, _hcard_delta, _hsqrt_delta⟩
  have hcandidate_card :
      (Fintype.card Candidate : ℝ) ≤ 2 / δ ^ (3 : ℕ) := by
    have hheavy :
        ((heavyLinearCandidates f (δ ^ (3 : ℕ))).card : ℝ) ≤
          2 / δ ^ (3 : ℕ) :=
      heavyLinearCandidates_card_le_two_div_delta_cube_finiteField
        (K := F) (V := HadAmbient F m) f hδ_pos hfield_delta
    have hcard_eq :
        Fintype.card Candidate = (heavyLinearCandidates f (δ ^ (3 : ℕ))).card := by
      dsimp [Candidate, candidates]
      exact Fintype.card_coe (heavyLinearCandidates f (δ ^ (3 : ℕ)))
    simp [hcard_eq] at hheavy ⊢
    exact hheavy
  change
    eventProb (fun sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k =>
      hadLREdgeSatisfied f Oracle (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2 ∧
        LeftOutside sample) ≤
      3 * δ + C * δInside
  refine
    eventProb_hadLRIndexedLeftOutsideSatisfied_le_three_delta_add_linearCandidateBudget_foldedConcrete_fieldPowerBudget
      (F := F) (m := m) (k := k) (ι := ι) (Candidate := Candidate)
      tuple f Oracle Good leftLinear candidateLinear LeftOutside
      (δ := δ) (L := 2 / δ ^ (3 : ℕ)) (C := C) (δInside := δInside)
      hf hm hδ_pos hδ_le_one hfield_power hDir ?_ ?_ ?_ hbudget
  · intro a p _hsatisfied hleft hright
    have hread :
        leftLinear a (hadLREdgeParamAsFullNonzero p).1 =
          f (hadLREdgeQuery (tuple a.1) a.2.1 a.2.2 p) := hleft.1
    have hleftOutside :
        hadLRLeftOutsideLinearList
          (F := F) (m := m) (k := k) tuple candidates leftLinear (a, p) := hleft.2
    have hmatch :
        ∃ candidate : HadAmbient F m →ₗ[F] F,
          candidate ∈ candidates ∧
            f (hadLREdgeQuery (tuple a.1) a.2.1 a.2.2 p) =
              candidate (hadLREdgeQuery (tuple a.1) a.2.1 a.2.2 p) := by
      by_contra hnone
      exact hright (by
        intro candidate hcandidate hvalue
        exact hnone ⟨candidate, hcandidate, hvalue⟩)
    rcases hmatch with ⟨candidate, hcandidate, hvalue⟩
    refine ⟨⟨candidate, hcandidate⟩, ?_, ?_⟩
    · change ⟨candidate, hcandidate⟩ ∈
        (Finset.univ.filter fun candidate : Candidate =>
          leftLinear a ≠
            hadLRGlobalCandidateRestriction
              (F := F) (m := m) (k := k) tuple a candidate.1)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hleftOutside ⟨candidate, hcandidate⟩⟩
    · calc
        leftLinear a (hadLREdgeParamAsFullNonzero p).1
            = f (hadLREdgeQuery (tuple a.1) a.2.1 a.2.2 p) := hread
        _ = candidate (hadLREdgeQuery (tuple a.1) a.2.1 a.2.2 p) := hvalue
        _ = candidateLinear a ⟨candidate, hcandidate⟩
              (hadLREdgeParamAsFullNonzero p).1 := by
            change candidate (hadLREdgeQuery (tuple a.1) a.2.1 a.2.2 p) =
              candidate
                (hadLRLeftSubspaceLinearMap
                  (F := F) (m := m) (k := k) tuple a
                  (hadLREdgeParamAsFullNonzero p).1)
            rw [hadLRLeftSubspaceLinearMap_fullNonzero_eq_hadLREdgeQuery]
  · intro a candidate hcandidate
    change leftLinear a ≠
      hadLRGlobalCandidateRestriction
        (F := F) (m := m) (k := k) tuple a candidate.1
    change candidate ∈
      (Finset.univ.filter fun candidate : Candidate =>
        leftLinear a ≠
          hadLRGlobalCandidateRestriction
            (F := F) (m := m) (k := k) tuple a candidate.1) at hcandidate
    exact (Finset.mem_filter.mp hcandidate).2
  · intro a
    have hle_univ :
        ((Good a).card : ℝ) ≤ (Fintype.card Candidate : ℝ) := by
      exact_mod_cast Finset.card_le_univ (s := Good a)
    exact hle_univ.trans hcandidate_card

/--
The decode-failure event `hadLRIndexedReadCoherentDecodeMisses` has probability at most
`3δ + C · δInside`, under the hypotheses of
`eventProb_hadLRIndexedReadCoherentCanonicalLeftOutsideSatisfied_le_three_delta_add_restrictionBudget_foldedConcrete`.
-/
theorem eventProb_hadLRIndexedReadCoherentDecodeMisses_heavyLinearCandidates_le_foldedConcrete
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    {δ C δInside : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 4)
    (hcard_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hsqrt_delta : 1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hbudget :
      (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) ≤ C * δInside) :
    eventProb
        (hadLRIndexedReadCoherentDecodeMisses
          (F := F) (m := m) (k := k) tuple f Oracle leftLinear δ) ≤
      3 * δ + C * δInside := by
  classical
  refine (eventProb_mono ?_).trans
    (eventProb_hadLRIndexedReadCoherentCanonicalLeftOutsideSatisfied_le_three_delta_add_restrictionBudget_foldedConcrete
      (F := F) (m := m) (k := k) (ι := ι)
      tuple f Oracle leftLinear hf hm hδ_pos hδ_le_one
      hfield_delta hcard_delta hsqrt_delta hDir hbudget)
  intro sample hsample
  rcases hsample with ⟨hsatisfied, hread, hmiss⟩
  refine ⟨hsatisfied, hread, ?_⟩
  intro candidate heq
  exact hmiss candidate
    (hadLR_decodesTuple_of_globalCandidateRestriction_eq
      (F := F) (m := m) (k := k) tuple leftLinear sample.1 candidate.1 heq)

/--
Had-LR decode-failure bound: under the hypotheses of the field-power list-soundness bound
(`1/|F| ≤ δ⁸/16` and the others), the decode-failure event has probability at most
`3δ + C · δInside`. If the decoded tuple of a read-coherent accepted edge is not explained by any
heavy global candidate, then the local left answer is not the restriction of any heavy
candidate, so the list-soundness bound applies.
-/
theorem eventProb_hadLRIndexedReadCoherentDecodeMisses_heavyLinearCandidates_le
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    {δ C δInside : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hbudget :
      (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) ≤ C * δInside) :
    eventProb
        (hadLRIndexedReadCoherentDecodeMisses
          (F := F) (m := m) (k := k) tuple f Oracle leftLinear δ) ≤
      3 * δ + C * δInside := by
  classical
  refine (eventProb_mono ?_).trans
    (eventProb_hadLRIndexedReadCoherentCanonicalLeftOutsideSatisfied_le_three_delta_add_restrictionBudget_foldedConcrete_fieldPowerBudget
      (F := F) (m := m) (k := k) (ι := ι)
      tuple f Oracle leftLinear hf hm hδ_pos hδ_le_one hfield_power hDir hbudget)
  intro sample hsample
  rcases hsample with ⟨hsatisfied, hread, hmiss⟩
  refine ⟨hsatisfied, hread, ?_⟩
  intro candidate heq
  exact hmiss candidate
    (hadLR_decodesTuple_of_globalCandidateRestriction_eq
      (F := F) (m := m) (k := k) tuple leftLinear sample.1 candidate.1 heq)

end ConcreteReadCertificate

end HadLintest

end

end PCP.DHK
