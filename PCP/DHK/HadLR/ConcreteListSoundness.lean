import PCP.DHK.HadLR.FromHadLintest
import PCP.DHK.HadLR.LinearAgreement

/-!
# Had-LR list soundness

Had-LR is the Hadamard-based bipartite construction analysed in Section 11 of Moshkovitz–Raz
(MR): a left vertex `(i, z, y)` carries a local linear answer on the subspace spanned by the
tuple `tuple i` and the base vectors `z, y`, and a right vertex reads the Hadamard word `f`. This
file combines the two ingredients of MR's list-soundness argument:

* Proposition 11.0.3, a folded Hadamard linearity-test bound on satisfied edges whose right
  endpoint is outside the global list of heavy linear candidates;
* Proposition 11.0.4, a collision bound, for each fixed left vertex, between the left answer and
  the restrictions of distinct linear candidates.

The result bounds by `3δ + C · δInside` the probability that an edge is satisfied while the
left answer is outside the list of restrictions of heavy candidates.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

variable {F : Type*} {m k : ℕ}

section ConcreteAssembly

variable [Field F] [Fintype F] [DecidableEq F]
variable [Nonempty (HadAmbient F m)]
variable [Fintype (HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadAmbient F m →ₗ[F] F)]
variable [Fintype Fˣ]

/-- Indexed Had-LR left vertices: a tuple index together with the two base vectors. -/
abbrev HadLRIndexedLeft (F : Type*) [Zero F] (m : ℕ) (ι : Type*) :=
  ι × (HadAmbient F m × HadAmbient F m)

/-- The reassociation of `(left vertex, edge parameter)` samples as `HadLRIndexedEdgeSample`. -/
def hadLRIndexedLeftSampleEquiv {ι : Type*} :
    HadLRIndexedLeft F m ι × HadLREdgeParam F k ≃
      HadLRIndexedEdgeSample F m k ι where
  toFun sample := (sample.1.1, (sample.1.2, sample.2))
  invFun sample := ((sample.1, sample.2.1), sample.2.2)
  left_inv sample := by
    rcases sample with ⟨⟨i, zy⟩, p⟩
    rfl
  right_inv sample := by
    rcases sample with ⟨i, zyp⟩
    rcases zyp with ⟨zy, p⟩
    rfl

/-- The linear map `(α, t, β) ↦ ∑ⱼ tⱼ xⱼ + α z + β y` parametrizing the subspace of the left
vertex `(i, z, y)`, where `x = tuple i`. -/
def hadLRLeftSubspaceLinearMap {ι : Type*}
    (tuple : ι → Fin k → HadAmbient F m)
    (a : HadLRIndexedLeft F m ι) :
    HadLRLinTestParam F k →ₗ[F] HadAmbient F m where
  toFun q :=
    (∑ j : Fin k, q.coeff j • tuple a.1 j) +
      q.alpha • a.2.1 + q.beta • a.2.2
  map_add' q r := by
    ext i
    simp [HadLRLinTestParam.alpha, HadLRLinTestParam.coeff,
      HadLRLinTestParam.beta, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib,
      add_smul]
    ring
  map_smul' c q := by
    ext i
    simp [HadLRLinTestParam.alpha, HadLRLinTestParam.coeff,
      HadLRLinTestParam.beta, Pi.smul_apply, mul_smul]
    rw [mul_add, mul_add, Finset.mul_sum]

omit [Fintype F] [DecidableEq F] [Nonempty (HadAmbient F m)]
  [Fintype (HadAmbient F m →ₗ[F] F)]
  [DecidableEq (HadAmbient F m →ₗ[F] F)] [Fintype Fˣ] in
@[simp]
theorem hadLRLeftSubspaceLinearMap_apply {ι : Type*}
    (tuple : ι → Fin k → HadAmbient F m)
    (a : HadLRIndexedLeft F m ι) (q : HadLRLinTestParam F k) :
    hadLRLeftSubspaceLinearMap (F := F) (m := m) (k := k) tuple a q =
      (∑ j : Fin k, q.coeff j • tuple a.1 j) +
        q.alpha • a.2.1 + q.beta • a.2.2 := rfl

omit [Fintype F] [DecidableEq F] [Nonempty (HadAmbient F m)]
  [Fintype (HadAmbient F m →ₗ[F] F)]
  [DecidableEq (HadAmbient F m →ₗ[F] F)] [Fintype Fˣ] in
theorem hadLRLeftSubspaceLinearMap_fullNonzero_eq_hadLREdgeQuery {ι : Type*}
    (tuple : ι → Fin k → HadAmbient F m)
    (a : HadLRIndexedLeft F m ι) (p : HadLREdgeParam F k) :
    hadLRLeftSubspaceLinearMap (F := F) (m := m) (k := k) tuple a
        (hadLREdgeParamAsFullNonzero p).1 =
      hadLREdgeQuery (tuple a.1) a.2.1 a.2.2 p := by
  ext i
  simp [hadLRLeftSubspaceLinearMap, hadLREdgeParamAsFullNonzero,
    hadLREdgeQuery, HadLRLinTestParam.alpha, HadLRLinTestParam.coeff,
    HadLRLinTestParam.beta, HadLREdgeParam.alpha, HadLREdgeParam.coeff,
    HadLREdgeParam.beta, Pi.add_apply, Pi.smul_apply]

/-- Restriction of a global Hadamard linear candidate to a Had-LR left vertex. -/
def hadLRGlobalCandidateRestriction {ι : Type*}
    (tuple : ι → Fin k → HadAmbient F m)
    (a : HadLRIndexedLeft F m ι)
    (candidate : HadAmbient F m →ₗ[F] F) :
    HadLRLinTestParam F k →ₗ[F] F :=
  candidate.comp (hadLRLeftSubspaceLinearMap (F := F) (m := m) (k := k) tuple a)

/--
The candidates at a Had-LR left vertex whose restriction differs from the local left answer
(despite the name, this is the list of candidates the left answer is *not* equal to).
-/
def hadLRLeftGoodRestrictions {ι : Type*}
    (tuple : ι → Fin k → HadAmbient F m)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    (a : HadLRIndexedLeft F m ι) :
    Finset {candidate : HadAmbient F m →ₗ[F] F // candidate ∈ candidates} := by
  classical
  exact Finset.univ.filter fun candidate =>
    leftLinear a ≠ hadLRGlobalCandidateRestriction
      (F := F) (m := m) (k := k) tuple a candidate.1

omit [Fintype F] [DecidableEq F] [Nonempty (HadAmbient F m)]
  [Fintype (HadAmbient F m →ₗ[F] F)]
  [DecidableEq (HadAmbient F m →ₗ[F] F)] [Fintype Fˣ] in
/-- A candidate lies in `hadLRLeftGoodRestrictions` if and only if its restriction differs
from the local left answer. -/
theorem mem_hadLRLeftGoodRestrictions {ι : Type*}
    (tuple : ι → Fin k → HadAmbient F m)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    (a : HadLRIndexedLeft F m ι)
    (candidate : {candidate : HadAmbient F m →ₗ[F] F // candidate ∈ candidates}) :
    candidate ∈ hadLRLeftGoodRestrictions (F := F) (m := m) (k := k)
        tuple candidates leftLinear a ↔
      leftLinear a ≠ hadLRGlobalCandidateRestriction
        (F := F) (m := m) (k := k) tuple a candidate.1 := by
  classical
  simp only [hadLRLeftGoodRestrictions, Finset.mem_filter, Finset.mem_univ, true_and]

/--
The Had-LR left answer at the sampled left vertex differs from the restriction of every
candidate in the list.
-/
def hadLRLeftOutsideLinearList {ι : Type*}
    (tuple : ι → Fin k → HadAmbient F m)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    (sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k) : Prop :=
  ∀ candidate : {candidate : HadAmbient F m →ₗ[F] F // candidate ∈ candidates},
    leftLinear sample.1 ≠
      hadLRGlobalCandidateRestriction
        (F := F) (m := m) (k := k) tuple sample.1 candidate.1

/--
Had-LR list soundness with an explicit fixed-left list: for a homogeneous word `f`,
`0 < δ ≤ 1`, `1/|F| ≤ δ³`, `1/√|F| ≤ δ³` and `m |F| log |F| ≤ |CoordinateDirection F m|`, suppose
that whenever an edge is satisfied, `LeftOutside` holds and the right endpoint is inside the
heavy global list, the left answer agrees at the edge parameter with some `candidateLinear a c`
with `c ∈ Good a`; that each of these differs from the left answer; that `|Good a| ≤ L`; and
that `L · (2/|F|) ≤ C · δInside`. Then the probability that an edge is satisfied and
`LeftOutside` holds is at most `3δ + C · δInside`.
-/
theorem eventProb_hadLRIndexedLeftOutsideSatisfied_le_three_delta_add_linearCandidateBudget_foldedConcrete
    {ι Candidate : Type*} [Fintype ι] [Nonempty ι]
    [Fintype Candidate] [DecidableEq Candidate]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (Good : HadLRIndexedLeft F m ι → Finset Candidate)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    (candidateLinear :
      HadLRIndexedLeft F m ι → Candidate → HadLRLinTestParam F k →ₗ[F] F)
    (LeftOutside : HadLRIndexedLeft F m ι × HadLREdgeParam F k → Prop)
    {δ L C δInside : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hcard_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hsqrt_delta : 1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hread :
      ∀ (a : HadLRIndexedLeft F m ι) (p : HadLREdgeParam F k),
        hadLREdgeSatisfied f Oracle (tuple a.1) a.2.1 a.2.2 p →
          LeftOutside (a, p) →
            ¬ hadLREdgeRightOutsideLinearList f
                (heavyLinearCandidates f (δ ^ (3 : ℕ)))
                (tuple a.1) a.2.1 a.2.2 p →
              ∃ c : Candidate, c ∈ Good a ∧
                leftLinear a (hadLREdgeParamAsFullNonzero p).1 =
                  candidateLinear a c (hadLREdgeParamAsFullNonzero p).1)
    (hdistinct :
      ∀ (a : HadLRIndexedLeft F m ι) (c : Candidate), c ∈ Good a →
        leftLinear a ≠ candidateLinear a c)
    (hcard : ∀ a : HadLRIndexedLeft F m ι, ((Good a).card : ℝ) ≤ L)
    (hbudget : L * (2 / (Fintype.card F : ℝ)) ≤ C * δInside) :
    eventProb (fun sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k =>
      hadLREdgeSatisfied f Oracle (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2 ∧
        LeftOutside sample) ≤
      3 * δ + C * δInside := by
  classical
  let candidates : Finset (HadAmbient F m →ₗ[F] F) :=
    heavyLinearCandidates f (δ ^ (3 : ℕ))
  let Satisfied : HadLRIndexedLeft F m ι × HadLREdgeParam F k → Prop :=
    fun sample =>
      hadLREdgeSatisfied f Oracle (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2
  let RightInside : HadLRIndexedLeft F m ι × HadLREdgeParam F k → Prop :=
    fun sample =>
      ¬ hadLREdgeRightOutsideLinearList f candidates
        (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2
  have houtsideIndexed :
      eventProb (hadLRIndexedEdgeOutsideListSatisfied
        (F := F) (m := m) (k := k) tuple f Oracle candidates) ≤
          3 * δ := by
    simpa [candidates] using
      eventProb_hadLRIndexedOutside_heavyLinearCandidates_le_three_delta_foldedConcrete
        (F := F) (m := m) (k := k) tuple f Oracle
        hf hm hδ_pos hδ_le_one hcard_delta hsqrt_delta hDir
  have houtsideProduct :
      eventProb (fun sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k =>
        Satisfied sample ∧ ¬ RightInside sample) ≤ 3 * δ := by
    have heq :
        eventProb (fun sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k =>
          Satisfied sample ∧ ¬ RightInside sample) =
            eventProb (hadLRIndexedEdgeOutsideListSatisfied
              (F := F) (m := m) (k := k) tuple f Oracle candidates) := by
      refine eventProb_equiv
        (hadLRIndexedLeftSampleEquiv (F := F) (m := m) (k := k) (ι := ι))
        (fun sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k =>
          Satisfied sample ∧ ¬ RightInside sample)
        (hadLRIndexedEdgeOutsideListSatisfied
          (F := F) (m := m) (k := k) tuple f Oracle candidates)
        ?_
      intro sample
      rcases sample with ⟨⟨i, zy⟩, p⟩
      constructor
      · intro hsample
        exact ⟨hsample.1, by
          by_contra hnot
          exact hsample.2 hnot⟩
      · intro hsample
        exact ⟨hsample.1, by
          intro hinside
          exact hinside hsample.2⟩
    rw [heq]
    exact houtsideIndexed
  exact
    eventProb_hadLR_leftOutsideSatisfied_le_rightOutside_add_linearCandidateBudget
      (F := F) (Left := HadLRIndexedLeft F m ι) (Candidate := Candidate) (k := k)
      Good leftLinear candidateLinear Satisfied LeftOutside RightInside
      (L := L) (C := C) (δOutside := 3 * δ) (δInside := δInside)
      houtsideProduct
      (by
        intro a p hsatisfied hleft hright
        exact hread a p hsatisfied hleft hright)
      hdistinct hcard hbudget

/--
The same bound as
`eventProb_hadLRIndexedLeftOutsideSatisfied_le_three_delta_add_linearCandidateBudget_foldedConcrete`,
with the field-size conditions replaced by the single condition `1/|F| ≤ δ⁸/16`.
-/
theorem eventProb_hadLRIndexedLeftOutsideSatisfied_le_three_delta_add_linearCandidateBudget_foldedConcrete_fieldPowerBudget
    {ι Candidate : Type*} [Fintype ι] [Nonempty ι]
    [Fintype Candidate] [DecidableEq Candidate]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (Good : HadLRIndexedLeft F m ι → Finset Candidate)
    (leftLinear : HadLRIndexedLeft F m ι → HadLRLinTestParam F k →ₗ[F] F)
    (candidateLinear :
      HadLRIndexedLeft F m ι → Candidate → HadLRLinTestParam F k →ₗ[F] F)
    (LeftOutside : HadLRIndexedLeft F m ι × HadLREdgeParam F k → Prop)
    {δ L C δInside : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hread :
      ∀ (a : HadLRIndexedLeft F m ι) (p : HadLREdgeParam F k),
        hadLREdgeSatisfied f Oracle (tuple a.1) a.2.1 a.2.2 p →
          LeftOutside (a, p) →
            ¬ hadLREdgeRightOutsideLinearList f
                (heavyLinearCandidates f (δ ^ (3 : ℕ)))
                (tuple a.1) a.2.1 a.2.2 p →
              ∃ c : Candidate, c ∈ Good a ∧
                leftLinear a (hadLREdgeParamAsFullNonzero p).1 =
                  candidateLinear a c (hadLREdgeParamAsFullNonzero p).1)
    (hdistinct :
      ∀ (a : HadLRIndexedLeft F m ι) (c : Candidate), c ∈ Good a →
        leftLinear a ≠ candidateLinear a c)
    (hcard : ∀ a : HadLRIndexedLeft F m ι, ((Good a).card : ℝ) ≤ L)
    (hbudget : L * (2 / (Fintype.card F : ℝ)) ≤ C * δInside) :
    eventProb (fun sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k =>
      hadLREdgeSatisfied f Oracle (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2 ∧
        LeftOutside sample) ≤
      3 * δ + C * δInside := by
  classical
  let candidates : Finset (HadAmbient F m →ₗ[F] F) :=
    heavyLinearCandidates f (δ ^ (3 : ℕ))
  let Satisfied : HadLRIndexedLeft F m ι × HadLREdgeParam F k → Prop :=
    fun sample =>
      hadLREdgeSatisfied f Oracle (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2
  let RightInside : HadLRIndexedLeft F m ι × HadLREdgeParam F k → Prop :=
    fun sample =>
      ¬ hadLREdgeRightOutsideLinearList f candidates
        (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2
  have houtsideIndexed :
      eventProb (hadLRIndexedEdgeOutsideListSatisfied
        (F := F) (m := m) (k := k) tuple f Oracle candidates) ≤
          3 * δ := by
    simpa [candidates] using
      eventProb_hadLRIndexedOutside_heavyLinearCandidates_le_three_delta_foldedConcrete_fieldPowerBudget
        (F := F) (m := m) (k := k) tuple f Oracle
        hf hm hδ_pos hδ_le_one hfield_power hDir
  have houtsideProduct :
      eventProb (fun sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k =>
        Satisfied sample ∧ ¬ RightInside sample) ≤ 3 * δ := by
    have heq :
        eventProb (fun sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k =>
          Satisfied sample ∧ ¬ RightInside sample) =
            eventProb (hadLRIndexedEdgeOutsideListSatisfied
              (F := F) (m := m) (k := k) tuple f Oracle candidates) := by
      refine eventProb_equiv
        (hadLRIndexedLeftSampleEquiv (F := F) (m := m) (k := k) (ι := ι))
        (fun sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k =>
          Satisfied sample ∧ ¬ RightInside sample)
        (hadLRIndexedEdgeOutsideListSatisfied
          (F := F) (m := m) (k := k) tuple f Oracle candidates)
        ?_
      intro sample
      rcases sample with ⟨⟨i, zy⟩, p⟩
      constructor
      · intro hsample
        exact ⟨hsample.1, by
          by_contra hnot
          exact hsample.2 hnot⟩
      · intro hsample
        exact ⟨hsample.1, by
          intro hinside
          exact hinside hsample.2⟩
    rw [heq]
    exact houtsideIndexed
  exact
    eventProb_hadLR_leftOutsideSatisfied_le_rightOutside_add_linearCandidateBudget
      (F := F) (Left := HadLRIndexedLeft F m ι) (Candidate := Candidate) (k := k)
      Good leftLinear candidateLinear Satisfied LeftOutside RightInside
      (L := L) (C := C) (δOutside := 3 * δ) (δInside := δInside)
      houtsideProduct
      (by
        intro a p hsatisfied hleft hright
        exact hread a p hsatisfied hleft hright)
      hdistinct hcard hbudget

/--
Had-LR list soundness with the list of restrictions of the heavy candidates
`heavyLinearCandidates f (δ³)`: for a homogeneous word `f`, `0 < δ ≤ 1`, `1/|F| ≤ δ⁶/4`,
`1/|F| ≤ δ³`, `1/√|F| ≤ δ³`, `m |F| log |F| ≤ |CoordinateDirection F m|`, the read identity
`hleftRead` on satisfied edges, and `(2/δ³)(2/|F|) ≤ C · δInside`, the probability that an edge
is satisfied while the left answer is outside the restriction list is at most
`3δ + C · δInside`.
-/
theorem eventProb_hadLRIndexedCanonicalLeftOutsideSatisfied_le_three_delta_add_restrictionBudget_foldedConcrete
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
    (hleftRead :
      ∀ (a : HadLRIndexedLeft F m ι) (p : HadLREdgeParam F k),
        hadLREdgeSatisfied f Oracle (tuple a.1) a.2.1 a.2.2 p →
          leftLinear a (hadLREdgeParamAsFullNonzero p).1 =
            f (hadLREdgeQuery (tuple a.1) a.2.1 a.2.2 p))
    (hbudget :
      (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) ≤ C * δInside) :
    eventProb (fun sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k =>
      hadLREdgeSatisfied f Oracle (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2 ∧
        hadLRLeftOutsideLinearList
          (F := F) (m := m) (k := k) tuple
          (heavyLinearCandidates f (δ ^ (3 : ℕ))) leftLinear sample) ≤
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
    hadLRLeftOutsideLinearList
      (F := F) (m := m) (k := k) tuple candidates leftLinear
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
    simpa [hcard_eq]
      using hheavy
  refine
    eventProb_hadLRIndexedLeftOutsideSatisfied_le_three_delta_add_linearCandidateBudget_foldedConcrete
      (F := F) (m := m) (k := k) (ι := ι) (Candidate := Candidate)
      tuple f Oracle Good leftLinear candidateLinear LeftOutside
      (δ := δ) (L := 2 / δ ^ (3 : ℕ)) (C := C) (δInside := δInside)
      hf hm hδ_pos hδ_le_one hcard_delta hsqrt_delta hDir ?_ ?_ ?_ hbudget
  · intro a p hsatisfied hleft hright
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
          leftLinear a ≠ candidateLinear a candidate)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          change leftLinear a ≠
            hadLRGlobalCandidateRestriction
              (F := F) (m := m) (k := k) tuple a candidate
          exact hleft ⟨candidate, hcandidate⟩⟩
    · rw [hleftRead a p hsatisfied, hvalue]
      exact (hadLRLeftSubspaceLinearMap_fullNonzero_eq_hadLREdgeQuery
        (F := F) (m := m) (k := k) tuple a p).symm ▸ rfl
  · intro a c hc
    simpa [Good, candidateLinear] using (Finset.mem_filter.mp hc).2
  · intro a
    calc
      ((Good a).card : ℝ) ≤ Fintype.card Candidate := by
        exact_mod_cast Finset.card_le_univ (Good a)
      _ ≤ 2 / δ ^ (3 : ℕ) := hcandidate_card

/--
The bound of
`eventProb_hadLRIndexedCanonicalLeftOutsideSatisfied_le_three_delta_add_restrictionBudget_foldedConcrete`
under the single field-size condition `1/|F| ≤ δ⁸/16`. The only hypothesis on the left answers is
the read identity `hleftRead`: on a satisfied edge, the local left linear answer equals the right
value at the queried point.
-/
theorem eventProb_hadLRIndexedCanonicalLeftOutsideSatisfied_le_three_delta_add_restrictionBudget_foldedConcrete_fieldPowerBudget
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
    (hleftRead :
      ∀ (a : HadLRIndexedLeft F m ι) (p : HadLREdgeParam F k),
        hadLREdgeSatisfied f Oracle (tuple a.1) a.2.1 a.2.2 p →
          leftLinear a (hadLREdgeParamAsFullNonzero p).1 =
            f (hadLREdgeQuery (tuple a.1) a.2.1 a.2.2 p))
    (hbudget :
      (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) ≤ C * δInside) :
    eventProb (fun sample : HadLRIndexedLeft F m ι × HadLREdgeParam F k =>
      hadLREdgeSatisfied f Oracle (tuple sample.1.1) sample.1.2.1 sample.1.2.2 sample.2 ∧
        hadLRLeftOutsideLinearList
          (F := F) (m := m) (k := k) tuple
          (heavyLinearCandidates f (δ ^ (3 : ℕ))) leftLinear sample) ≤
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
    hadLRLeftOutsideLinearList
      (F := F) (m := m) (k := k) tuple candidates leftLinear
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
    simpa [hcard_eq]
      using hheavy
  refine
    eventProb_hadLRIndexedLeftOutsideSatisfied_le_three_delta_add_linearCandidateBudget_foldedConcrete_fieldPowerBudget
      (F := F) (m := m) (k := k) (ι := ι) (Candidate := Candidate)
      tuple f Oracle Good leftLinear candidateLinear LeftOutside
      (δ := δ) (L := 2 / δ ^ (3 : ℕ)) (C := C) (δInside := δInside)
      hf hm hδ_pos hδ_le_one hfield_power hDir ?_ ?_ ?_ hbudget
  · intro a p hsatisfied hleft hright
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
        ⟨Finset.mem_univ _, hleft ⟨candidate, hcandidate⟩⟩
    · calc
        leftLinear a (hadLREdgeParamAsFullNonzero p).1
            = f (hadLREdgeQuery (tuple a.1) a.2.1 a.2.2 p) :=
              hleftRead a p hsatisfied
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

end ConcreteAssembly

end HadLintest

end

end PCP.DHK
