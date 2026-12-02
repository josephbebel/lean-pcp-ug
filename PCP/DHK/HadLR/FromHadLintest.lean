import PCP.DHK.HadLR.ChangeVariables
import Codes.ListDecoding.LocalDecoding
import PCP.DHK.HadLintest.FoldedCertificate

/-!
# Had-LR outside-list bound from the Hadamard linearity test

This file proves Proposition 11.0.3 of Moshkovitz–Raz (MR) for the Had-LR construction: the
outgoing Had-LR edge sampler is the linearity-test (`HadLintest`) parameter sampler conditioned
on a distinguished scalar being nonzero. Therefore the probability that an edge is satisfied
while its right value is outside the global list of linear candidates is at most the
linearity-test outside-list probability plus the conditioning loss `1 / |F|`. With the folded
linearity-test bound this gives `2δ + 1/|F|`, and `3δ` when `1/|F| ≤ δ`.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability Codes

variable {F : Type*} {m k : ℕ}

section FiniteProbability

/-- Uniform probability of a constant finite event. -/
theorem eventProb_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Prop) :
    eventProb (fun _ : Ω => P) = Agreement.propIndicator P := by
  classical
  by_cases h : P
  · simp [eventProb, Probability.avg, Agreement.propIndicator, h, Finset.sum_const, nsmul_eq_mul]
  · simp [eventProb, Probability.avg, Agreement.propIndicator, h]

/-- Product probability is unchanged by adjoining an unused left coordinate. -/
theorem eventProb_prod_snd_eq {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (E : B → Prop) :
    eventProb (fun p : A × B => E p.2) = eventProb E := by
  classical
  rw [eventProb_prod_eq_avg_left]
  change Probability.avg (fun b : B => eventProb (fun _a : A => E b)) = eventProb E
  have hconst :
      (fun b : B => eventProb (fun _a : A => E b)) =
        fun b : B => Agreement.propIndicator (E b) := by
    funext b
    rw [eventProb_const (Ω := A) (P := E b)]
  rw [hconst]
  rfl

end FiniteProbability

section Samples

variable [Field F]

/-- The plane parameter `(α, β)` of a full Had-LR parameter `(α, t, β)`. -/
def hadLRPlaneParamOfLinTestParam (p : HadLRLinTestParam F k) : HadPlaneParam F :=
  fun i => if i = 0 then p.alpha else p.beta

omit [Field F] in
@[simp]
theorem hadLRPlaneParamOfLinTestParam_zero (p : HadLRLinTestParam F k) :
    hadLRPlaneParamOfLinTestParam p 0 = p.alpha := by
  simp [hadLRPlaneParamOfLinTestParam]

omit [Field F] in
@[simp]
theorem hadLRPlaneParamOfLinTestParam_one (p : HadLRLinTestParam F k) :
    hadLRPlaneParamOfLinTestParam p 1 = p.beta := by
  simp [hadLRPlaneParamOfLinTestParam]

/--
The linearity-test sample `(z + ∑ⱼ tⱼ xⱼ, y, (α, β))` attached to the left vertex `(x, z, y)`
and a full parameter `(α, t, β)`, before conditioning on the distinguished scalar.
-/
def hadLRShiftedLinTestSample
    (x : Fin k → HadAmbient F m) (z y : HadAmbient F m)
    (p : HadLRLinTestParam F k) : LinTestSample F m where
  z := z + ∑ j : Fin k, p.coeff j • x j
  y := y
  t := hadLRPlaneParamOfLinTestParam p

@[simp]
theorem hadLRShiftedLinTestSample_query_eq_shiftedLinTestQuery
    (x : Fin k → HadAmbient F m) (z y : HadAmbient F m)
    (p : HadLRLinTestParam F k) :
    (hadLRShiftedLinTestSample x z y p).query =
      hadLRShiftedLinTestQuery x z y p := by
  rfl

/-- The linearity-test sample attached to an outgoing Had-LR edge with parameter `p`. -/
def hadLREdgeLinTestSample
    (x : Fin k → HadAmbient F m) (z y : HadAmbient F m)
    (p : HadLREdgeParam F k) : LinTestSample F m :=
  hadLRShiftedLinTestSample x z y (hadLRLinTestNonzeroOfEdgeParam p).1

/-- The query of the attached linearity-test sample is the Had-LR right endpoint. -/
theorem hadLREdgeLinTestSample_query_eq_hadLREdgeQuery
    (x : Fin k → HadAmbient F m) (z y : HadAmbient F m)
    (p : HadLREdgeParam F k) :
    (hadLREdgeLinTestSample x z y p).query = hadLREdgeQuery x z y p := by
  have hquery :=
    hadLREdgeQuery_of_lintestNonzero_eq_shiftedLinTestQuery
      (F := F) (m := m) (k := k) x z y (hadLRLinTestNonzeroOfEdgeParam p)
  have hp :
      hadLREdgeParamOfLinTestNonzero (hadLRLinTestNonzeroOfEdgeParam p) = p :=
    (hadLRLinTestNonzeroEquivEdgeParam (F := F) (k := k)).right_inv p
  have hpParam :
      hadLRLinTestNonzeroOfEdgeParam
          (hadLREdgeParamOfLinTestNonzero (hadLRLinTestNonzeroOfEdgeParam p)) =
        hadLRLinTestNonzeroOfEdgeParam p :=
    (hadLRLinTestNonzeroEquivEdgeParam (F := F) (k := k)).left_inv
      (hadLRLinTestNonzeroOfEdgeParam p)
  rw [← hp]
  rw [hadLREdgeLinTestSample, hpParam, hadLRShiftedLinTestSample_query_eq_shiftedLinTestQuery]
  exact hquery.symm

/-- A Had-LR edge is satisfied when the linearity test accepts the attached sample. -/
def hadLREdgeSatisfied
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (x : Fin k → HadAmbient F m) (z y : HadAmbient F m)
    (p : HadLREdgeParam F k) : Prop :=
  linTestAccepts f Oracle (hadLREdgeLinTestSample x z y p)

/-- The value of `f` at the Had-LR right endpoint differs from the value of every linear
function in `candidates`. -/
def hadLREdgeRightOutsideLinearList
    (f : HadAmbient F m → F)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (x : Fin k → HadAmbient F m) (z y : HadAmbient F m)
    (p : HadLREdgeParam F k) : Prop :=
  outsideLinearValueList f candidates (hadLREdgeQuery x z y p)

/-- The Proposition 11.0.3 bad event: the edge is satisfied but reads outside the list. -/
def hadLREdgeOutsideListSatisfied
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (x : Fin k → HadAmbient F m) (z y : HadAmbient F m)
    (p : HadLREdgeParam F k) : Prop :=
  hadLREdgeSatisfied f Oracle x z y p ∧
    hadLREdgeRightOutsideLinearList f candidates x z y p

theorem hadLREdgeOutsideListSatisfied_iff_lintestOutsideListAccepts
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (x : Fin k → HadAmbient F m) (z y : HadAmbient F m)
    (p : HadLREdgeParam F k) :
    hadLREdgeOutsideListSatisfied f Oracle candidates x z y p ↔
      linTestOutsideListAccepts f Oracle candidates (hadLREdgeLinTestSample x z y p) := by
  rw [hadLREdgeOutsideListSatisfied, hadLREdgeSatisfied, hadLREdgeRightOutsideLinearList,
    linTestOutsideListAccepts]
  rw [hadLREdgeLinTestSample_query_eq_hadLREdgeQuery]

/--
The equivalence between the samples `((z, y), (α, t, β))` and linearity-test samples paired with
the unused coefficient block `t`, for a fixed tuple `x`.
-/
def hadLRShiftedLinTestSampleEquiv
    (x : Fin k → HadAmbient F m) :
    ((HadAmbient F m × HadAmbient F m) × HadLRLinTestParam F k) ≃
      ((Fin k → F) × LinTestSample F m) where
  toFun sample :=
    (sample.2.coeff, hadLRShiftedLinTestSample x sample.1.1 sample.1.2 sample.2)
  invFun sample :=
    (((sample.2.z - ∑ j : Fin k, sample.1 j • x j), sample.2.y),
      (sample.2.t 0, (sample.1, sample.2.t 1)))
  left_inv sample := by
    rcases sample with ⟨⟨z, y⟩, p⟩
    rcases p with ⟨alpha, coeff, beta⟩
    simp [hadLRShiftedLinTestSample, HadLRLinTestParam.alpha,
      HadLRLinTestParam.coeff, HadLRLinTestParam.beta]
  right_inv sample := by
    rcases sample with ⟨coeff, R⟩
    cases R with
    | mk z y t =>
      simp [hadLRShiftedLinTestSample, HadLRLinTestParam.coeff]
      ext i
      fin_cases i <;>
        simp [hadLRPlaneParamOfLinTestParam, HadLRLinTestParam.alpha,
          HadLRLinTestParam.beta]

/--
Averaging an event of the shifted linearity-test sample over `z`, `y` and the full parameter
gives its probability under the ordinary linearity-test sampler.
-/
theorem eventProb_hadLRShiftedLinTestSample_eq
    [Fintype F]
    (x : Fin k → HadAmbient F m) (E : LinTestSample F m → Prop) :
    eventProb (fun sample : (HadAmbient F m × HadAmbient F m) × HadLRLinTestParam F k =>
      E (hadLRShiftedLinTestSample x sample.1.1 sample.1.2 sample.2)) =
        eventProb E := by
  classical
  have : Nonempty (Fin k → F) := ⟨fun _ => 0⟩
  have hequiv :
      eventProb (fun sample : (HadAmbient F m × HadAmbient F m) × HadLRLinTestParam F k =>
        E (hadLRShiftedLinTestSample x sample.1.1 sample.1.2 sample.2)) =
          eventProb (fun sample : (Fin k → F) × LinTestSample F m => E sample.2) := by
    exact eventProb_equiv (hadLRShiftedLinTestSampleEquiv (F := F) (m := m) (k := k) x)
      (fun sample : (HadAmbient F m × HadAmbient F m) × HadLRLinTestParam F k =>
        E (hadLRShiftedLinTestSample x sample.1.1 sample.1.2 sample.2))
      (fun sample : (Fin k → F) × LinTestSample F m => E sample.2)
      (fun _sample => Iff.rfl)
  rw [hequiv]
  exact eventProb_prod_snd_eq (A := Fin k → F) (B := LinTestSample F m) E

end Samples

section Conditioning

variable [Field F] [Fintype F] [DecidableEq F]

/--
For any event `E` of the full parameter, its probability under the Had-LR edge sampler is at
most its probability under the full parameter sampler plus `1 / |F|`. Unlike the query-only
statement in `PCP.DHK.HadLR.ChangeVariables`, `E` may depend on the whole parameter.
-/
theorem eventProb_hadLREdgeParam_le_lintestParam_add_inv_card
    (E : HadLRLinTestParam F k → Prop) :
    eventProb (fun p : HadLREdgeParam F k => E (hadLRLinTestNonzeroOfEdgeParam p).1) ≤
      eventProb E + 1 / (Fintype.card F : ℝ) := by
  rw [eventProb_hadLREdgeParam_lintestNonzero_eq_nonzero (F := F) (k := k) E]
  exact eventProb_hadLRLinTestParam_nonzero_le_full_add_inv_card
    (F := F) (k := k) E

/-- `eventProb_hadLREdgeParam_le_lintestParam_add_inv_card` with an additional independent
uniform coordinate `Z`. -/
theorem eventProb_hadLREdgeParamProduct_le_lintestParamProduct_add_inv_card
    {Z : Type*} [Fintype Z] [Nonempty Z]
    (E : Z → HadLRLinTestParam F k → Prop) :
    eventProb (fun sample : Z × HadLREdgeParam F k =>
      E sample.1 (hadLRLinTestNonzeroOfEdgeParam sample.2).1) ≤
        eventProb (fun sample : Z × HadLRLinTestParam F k => E sample.1 sample.2) +
          1 / (Fintype.card F : ℝ) := by
  rw [eventProb_prod_eq_avg_right, eventProb_prod_eq_avg_right]
  have havg :
      Probability.avg (fun z : Z =>
        eventProb (fun p : HadLREdgeParam F k =>
          E z (hadLRLinTestNonzeroOfEdgeParam p).1)) ≤
        Probability.avg (fun z : Z =>
          eventProb (fun p : HadLRLinTestParam F k => E z p) +
            1 / (Fintype.card F : ℝ)) :=
    Probability.avg_le_avg' fun z =>
      eventProb_hadLREdgeParam_le_lintestParam_add_inv_card
        (F := F) (k := k) (E z)
  rw [avg_add_const] at havg
  exact havg

end Conditioning

section Proposition1103

variable [Field F] [Fintype F] [DecidableEq F]

/--
MR Proposition 11.0.3 for one tuple of queried Hadamard positions: the probability that a
Had-LR edge is satisfied with right value outside the list is at most the linearity-test
outside-list acceptance probability plus `1 / |F|`, the loss from conditioning the
distinguished scalar to be nonzero.
-/
theorem eventProb_hadLREdgeOutsideListSatisfied_le_lintestOutside_add_inv_card
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (x : Fin k → HadAmbient F m) :
    eventProb (fun sample : (HadAmbient F m × HadAmbient F m) × HadLREdgeParam F k =>
      hadLREdgeOutsideListSatisfied f Oracle candidates x sample.1.1 sample.1.2 sample.2) ≤
        linTestOutsideListAcceptProb f Oracle candidates +
          1 / (Fintype.card F : ℝ) := by
  have hcond :=
    eventProb_hadLREdgeParamProduct_le_lintestParamProduct_add_inv_card
      (F := F) (k := k) (Z := HadAmbient F m × HadAmbient F m)
      (fun zy p => linTestOutsideListAccepts f Oracle candidates
        (hadLRShiftedLinTestSample x zy.1 zy.2 p))
  have huniform :=
    eventProb_hadLRShiftedLinTestSample_eq (F := F) (m := m) (k := k) x
      (fun R : LinTestSample F m => linTestOutsideListAccepts f Oracle candidates R)
  have hedge :
      eventProb (fun sample : (HadAmbient F m × HadAmbient F m) × HadLREdgeParam F k =>
        hadLREdgeOutsideListSatisfied f Oracle candidates x sample.1.1 sample.1.2 sample.2) =
          eventProb (fun sample : (HadAmbient F m × HadAmbient F m) × HadLREdgeParam F k =>
            linTestOutsideListAccepts f Oracle candidates
              (hadLREdgeLinTestSample x sample.1.1 sample.1.2 sample.2)) := by
    apply congrArg eventProb
    funext sample
    exact propext
      (hadLREdgeOutsideListSatisfied_iff_lintestOutsideListAccepts
        (F := F) (m := m) (k := k) f Oracle candidates x sample.1.1 sample.1.2 sample.2)
  rw [hedge]
  rw [huniform] at hcond
  simpa [hadLREdgeLinTestSample, linTestOutsideListAcceptProb] using hcond

/-- Indexed Had-LR edge samples: a tuple index, the two base vectors, and an edge parameter. -/
abbrev HadLRIndexedEdgeSample (F : Type*) [Zero F] (m k : ℕ) (ι : Type*) :=
  ι × ((HadAmbient F m × HadAmbient F m) × HadLREdgeParam F k)

/-- Indexed version of the Proposition 11.0.3 outside-list edge event. -/
def hadLRIndexedEdgeOutsideListSatisfied
    {ι : Type*} (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (candidates : Finset (HadAmbient F m →ₗ[F] F))
    (sample : HadLRIndexedEdgeSample F m k ι) : Prop :=
  hadLREdgeOutsideListSatisfied f Oracle candidates (tuple sample.1)
    sample.2.1.1 sample.2.1.2 sample.2.2

/--
MR Proposition 11.0.3 with a uniformly sampled tuple index, that is, for a random Had-LR left
vertex followed by a random outgoing edge.
-/
theorem eventProb_hadLRIndexedEdgeOutsideListSatisfied_le_lintestOutside_add_inv_card
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    (candidates : Finset (HadAmbient F m →ₗ[F] F)) :
    eventProb (hadLRIndexedEdgeOutsideListSatisfied
      (F := F) (m := m) (k := k) tuple f Oracle candidates) ≤
        linTestOutsideListAcceptProb f Oracle candidates +
          1 / (Fintype.card F : ℝ) := by
  exact eventProb_prod_le_of_right_fiber_bound
    (A := ι) (B := (HadAmbient F m × HadAmbient F m) × HadLREdgeParam F k)
    (fun sample : HadLRIndexedEdgeSample F m k ι =>
      hadLRIndexedEdgeOutsideListSatisfied
        (F := F) (m := m) (k := k) tuple f Oracle candidates sample)
    (fun i =>
      eventProb_hadLREdgeOutsideListSatisfied_le_lintestOutside_add_inv_card
        (F := F) (m := m) (k := k) f Oracle candidates (tuple i))

end Proposition1103

section ConcreteFolded

variable [Field F] [Fintype F] [DecidableEq F]
variable [Nonempty (HadAmbient F m)]
variable [Fintype (HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadAmbient F m →ₗ[F] F)]
variable [Fintype Fˣ]

/--
Proposition 11.0.3 for Had-LR with the folded linearity-test bound: for a homogeneous word `f`,
`δ > 0`, `1/|F| ≤ δ³`, `1/√|F| ≤ δ³` and `m |F| log |F| ≤ |CoordinateDirection F m|`, the
probability that an edge is satisfied with right value outside `heavyLinearCandidates f (δ³)` is
at most `2δ + 1/|F|`.
-/
theorem eventProb_hadLRIndexedOutside_heavyLinearCandidates_le_two_delta_add_inv_card_foldedConcrete
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hcard_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hsqrt_delta : 1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ)) :
    eventProb (hadLRIndexedEdgeOutsideListSatisfied
      (F := F) (m := m) (k := k) tuple f Oracle
      (heavyLinearCandidates f (δ ^ (3 : ℕ)))) ≤
        2 * δ + 1 / (Fintype.card F : ℝ) := by
  have hprop :=
    eventProb_hadLRIndexedEdgeOutsideListSatisfied_le_lintestOutside_add_inv_card
      (F := F) (m := m) (k := k) tuple f Oracle
      (heavyLinearCandidates f (δ ^ (3 : ℕ)))
  have hlin :=
    linTestOutside_heavyLinearCandidates_prob_le_two_delta_foldedConcrete_coordinateHomogeneousRandomFiller
      (F := F) (m := m) f hf hm hδ_pos hcard_delta hsqrt_delta hDir Oracle
  nlinarith

/--
Under the hypotheses of
`eventProb_hadLRIndexedOutside_heavyLinearCandidates_le_two_delta_add_inv_card_foldedConcrete`
and `δ ≤ 1`, the same probability is at most `3δ`.
-/
theorem eventProb_hadLRIndexedOutside_heavyLinearCandidates_le_three_delta_foldedConcrete
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hcard_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hsqrt_delta : 1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ)) :
    eventProb (hadLRIndexedEdgeOutsideListSatisfied
      (F := F) (m := m) (k := k) tuple f Oracle
        (heavyLinearCandidates f (δ ^ (3 : ℕ)))) ≤
        3 * δ := by
  have hzero : 1 / (Fintype.card F : ℝ) ≤ δ := by
    have hδ_cube_le : δ ^ (3 : ℕ) ≤ δ := by
      have hδ_sq_le_one : δ ^ (2 : ℕ) ≤ 1 := by
        nlinarith
      calc
        δ ^ (3 : ℕ) = δ * δ ^ (2 : ℕ) := by ring
        _ ≤ δ * 1 :=
            mul_le_mul_of_nonneg_left hδ_sq_le_one hδ_pos.le
        _ = δ := by ring
    exact hcard_delta.trans hδ_cube_le
  have hbase :=
    eventProb_hadLRIndexedOutside_heavyLinearCandidates_le_two_delta_add_inv_card_foldedConcrete
      (F := F) (m := m) (k := k) tuple f Oracle
      hf hm hδ_pos hcard_delta hsqrt_delta hDir
  nlinarith

/--
Proposition 11.0.3 for Had-LR under the field-size condition `1/|F| ≤ δ⁸/16` (with `0 < δ ≤ 1`):
the probability that an edge is satisfied with right value outside
`heavyLinearCandidates f (δ³)` is at most `2δ + 1/|F|`.
-/
theorem eventProb_hadLRIndexedOutside_heavyLinearCandidates_le_two_delta_add_inv_card_foldedConcrete_fieldPowerBudget
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ)) :
    eventProb (hadLRIndexedEdgeOutsideListSatisfied
      (F := F) (m := m) (k := k) tuple f Oracle
      (heavyLinearCandidates f (δ ^ (3 : ℕ)))) ≤
        2 * δ + 1 / (Fintype.card F : ℝ) := by
  have hprop :=
    eventProb_hadLRIndexedEdgeOutsideListSatisfied_le_lintestOutside_add_inv_card
      (F := F) (m := m) (k := k) tuple f Oracle
      (heavyLinearCandidates f (δ ^ (3 : ℕ)))
  have hlin :=
    linTestOutside_heavyLinearCandidates_prob_le_two_delta_foldedConcrete_coordinateHomogeneousRandomFiller_fieldPowerBudget
      (F := F) (m := m) f hf hm hδ_pos hδ_le_one hfield_power hDir Oracle
  nlinarith

/--
Under `1/|F| ≤ δ⁸/16` and `0 < δ ≤ 1`, the same probability is at most `3δ`.
-/
theorem eventProb_hadLRIndexedOutside_heavyLinearCandidates_le_three_delta_foldedConcrete_fieldPowerBudget
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (tuple : ι → Fin k → HadAmbient F m)
    (f : HadAmbient F m → F) (Oracle : LinTestOracle F m)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ)) :
    eventProb (hadLRIndexedEdgeOutsideListSatisfied
      (F := F) (m := m) (k := k) tuple f Oracle
        (heavyLinearCandidates f (δ ^ (3 : ℕ)))) ≤
        3 * δ := by
  have hzero : 1 / (Fintype.card F : ℝ) ≤ δ :=
    inv_card_le_delta_of_inv_card_le_delta_eight_div_sixteen
      (F := F) hδ_pos hδ_le_one hfield_power
  have hbase :=
    eventProb_hadLRIndexedOutside_heavyLinearCandidates_le_two_delta_add_inv_card_foldedConcrete_fieldPowerBudget
      (F := F) (m := m) (k := k) tuple f Oracle
      hf hm hδ_pos hδ_le_one hfield_power hDir
  nlinarith

end ConcreteFolded

end HadLintest

end

end PCP.DHK
