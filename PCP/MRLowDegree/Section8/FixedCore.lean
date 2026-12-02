import PCP.MRLowDegree.DimensionInduction.HyperplaneRestriction
import PCP.MRLowDegree.DimensionInduction.GoingUp.Theorem21Budget
import PCP.MRLowDegree.Section7.ListDecoding.HyperplanePairsDegree

/-!
# Section 8 data for the fixed-core hyperplane sampler

Section 8 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
turns local decoders on hyperplanes into a short list of global polynomials. The generic
hypotheses of that argument are collected in `MRLemma9Section8FlatIndexedInstance`. This file
specializes them to the sampler over represented hyperplanes of `F^(k+1)` with a fixed core
(`Section8.FixedCore.FlatIndexed.Data`): the sampler identity and the pointwise density lower
bound are proved for this sampler, and the remaining fields (the hyperplane-pair list
certificate, the nonedge classification, the bad-event bounds, the variance bound and the
numerical condition) are the inputs supplied by the paper's argument.

The constructors `Data.ofComponentGraphPartitionResult`, `Data.ofAlmostTransitive` and
`Data.ofAlmostTransitiveMRTheorem21Budget` build these data from the graph partition of
Section 7 (MR Lemma 7.4) and degree-bounded polynomials explaining the large components.

Each sample also carries an independent ambient subfield-line direction in its core
coordinate; the success predicate of a hyperplane does not depend on it.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k d0 : ℕ}

namespace Section8.FixedCore.FlatIndexed

/-- The degree bound `totalDegree P ≤ 2 * k * d0` required of the candidate polynomials
explaining large components. -/
def CandidateDegreeBound (k d0 : ℕ)
    (P : MvPolynomial (Fin (k + 1)) F) : Prop :=
  P.totalDegree ≤ 2 * k * d0

/--
Section 8 data for the fixed-core represented hyperplane sampler and one family of local
decoders: a consistency graph `E` with a hyperplane-pair list certificate `cert` of loss
`δPair`, bad events `BadGeom`, `BadPoly` of probability at most `βGeom`, `ζ` (every successful
nonedge sample lies in `BadPoly`), a density bounded below by `level` on explained successful
samples, the variance bound `1 / |K|` of each candidate's density around its global point
agreement, the numerical condition `budget`, and the degree bound `2 * k * d0` on candidates.
-/
structure Data
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (lower τ : ℝ) where
  E :
    PlowDimRepresentedHyperplaneIndex K F k →
      PlowDimRepresentedHyperplaneIndex K F k → Prop
  δPair : ℝ
  cert :
    HyperplanePairListCertificate E
      (plowDimFixedCoreSection8PairExplains
        (K := K) (F := F) (k := k) localPolynomial) δPair
  BadGeom :
    (PlowDimFixedCoreSection8LineCore K k × ManifoldAmbient F k) ×
      (PlowDimRepresentedHyperplaneIndex K F k ×
        PlowDimRepresentedHyperplaneIndex K F k) → Prop
  BadPoly :
    (PlowDimFixedCoreSection8LineCore K k × ManifoldAmbient F k) ×
      (PlowDimRepresentedHyperplaneIndex K F k ×
        PlowDimRepresentedHyperplaneIndex K F k) → Prop
  eps : ℝ
  βGeom : ℝ
  ζ : ℝ
  /-- The lower bound of the density on explained successful samples. For the line sampler that
  compares `B` with `P` it is `1 / |F|`; for the distributional oracle `Ã` of MR §8.2 it is a
  value close to `lower`, so that `eps ≤ level - τ` holds with `eps > 0`. -/
  level : ℝ
  /-- The agreement density of a candidate `P` at a sample. For the line sampler comparing `B`
  with `P` it is `plowDimFixedCoreSection8LeftLineDensity`; with the oracle `Ã` it is the
  density of the distributional oracle. -/
  density :
    MvPolynomial (Fin (k + 1)) F →
      (PlowDimFixedCoreSection8LineCore K k × ManifoldAmbient F k) ×
        (PlowDimRepresentedHyperplaneIndex K F k ×
          PlowDimRepresentedHyperplaneIndex K F k) → ℝ
  hε_pos : 0 < eps
  hδPair_pos : 0 < δPair
  hε_le : eps ≤ level - τ
  explains_success_le_density :
    ∀ (P : MvPolynomial (Fin (k + 1)) F)
      (sample : PlowDimFixedCoreSection8LineSample K F k),
      twoHyperplaneSuccessEvent
        (plowDimFixedCoreSection8LinePointSuccess
          (K := K) (F := F) (k := k) B localPolynomial) sample →
        pairSampleExplains
          (Core := PlowDimFixedCoreSection8LineCore K k)
          (Point := ManifoldAmbient F k)
          (plowDimFixedCoreSection8PairExplains
            (K := K) (F := F) (k := k) localPolynomial) P sample →
          level ≤ density P sample
  variance :
    ∀ P : MvPolynomial (Fin (k + 1)) F, P ∈ cert.candidates →
      Probability.avg (fun sample : PlowDimFixedCoreSection8LineSample K F k =>
        (density P sample -
          (plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c).pointAgreement P)
            ^ (2 : ℕ)) ≤
        1 / (Fintype.card K : ℝ)
  nonedge_bad :
    ∀ sample : PlowDimFixedCoreSection8LineSample K F k,
      twoHyperplaneSuccessEvent
        (plowDimFixedCoreSection8LinePointSuccess
          (K := K) (F := F) (k := k) B localPolynomial) sample →
        ¬ E sample.2.1 sample.2.2 → BadPoly sample
  badGeom_bound : eventProb BadGeom ≤ βGeom
  badPoly_bound : eventProb BadPoly ≤ ζ
  budget :
    (4 / δPair) * (1 / ((Fintype.card K : ℝ) * eps ^ (2 : ℕ))) <
      lower ^ (2 : ℕ) - ((δPair + βGeom) + ζ)
  candidate_degree :
    ∀ P : MvPolynomial (Fin (k + 1)) F, P ∈ cert.candidates →
      P.totalDegree ≤ 2 * k * d0

namespace Data

/--
The generic Section 8 hypotheses `MRLemma9Section8FlatIndexedInstance` given by the fixed-core
data.
-/
def toFlatIndexedInstance
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    {hk : 2 ≤ k}
    {B : ManifoldAmbient F (k + 1) → F}
    {A : DeterministicSpacePointOracle K F (k + 1) d0}
    {c : PlanePointFixedCore F}
    [Nonempty
      (plowDimFixedCoreHyperplaneRestrictionData
        (K := K) (F := F) (d0 := d0) hk B A c).Hyperplane]
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {lower τ : ℝ}
    (data : Data hk B A c localPolynomial lower τ) :
    MRLemma9Section8FlatIndexedInstance
      (F := F) (k := k) (d := d0)
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)
      (plowDimFixedCoreHyperplaneRestrictionData
        (K := K) (F := F) (d0 := d0) hk B A c)
      localPolynomial lower τ where
  Core := PlowDimFixedCoreSection8LineCore K k
  Point := ManifoldAmbient F k
  coreFintype := inferInstance
  coreNonempty := inferInstance
  pointFintype := inferInstance
  pointNonempty := inferInstance
  E := data.E
  pairExplains :=
    plowDimFixedCoreSection8PairExplains
      (K := K) (F := F) (k := k) localPolynomial
  δPair := data.δPair
  cert := data.cert
  success :=
    plowDimFixedCoreSection8LinePointSuccess
      (K := K) (F := F) (k := k) B localPolynomial
  density := data.density
  BadGeom := data.BadGeom
  BadPoly := data.BadPoly
  level := data.level
  eps := data.eps
  βGeom := data.βGeom
  ζ := data.ζ
  varianceScale := Fintype.card K
  hε_pos := data.hε_pos
  hδPair_pos := data.hδPair_pos
  hH_pos := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  hε_le := data.hε_le
  one_success_eq :=
    eventProb_plowDimFixedCoreSection8LinePointSuccess_eq_localAgreementAvg
      (K := K) (F := F) (k := k) (d0 := d0) hk B A c localPolynomial
  explains_success_le_density := data.explains_success_le_density
  nonedge_bad := data.nonedge_bad
  badGeom_bound := data.badGeom_bound
  badPoly_bound := data.badPoly_bound
  budget := data.budget
  variance := by
    intro P hP
    exact data.variance P hP
  candidate_degree := data.candidate_degree

/--
Fixed-core Section 8 data, with `level = 1 / |F|`, from a graph partition `R` of `E` (MR Lemma
7.4) in which every large component of the final graph `Efinal` is explained by a polynomial of
total degree at most `2 * k * d0`, given `8 * α ≤ δPair`, the bad-event bounds, and the numerical
condition.
-/
def ofComponentGraphPartitionResult
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    [DecidableEq (MvPolynomial (Fin (k + 1)) F)]
    {hk : 2 ≤ k}
    {B : ManifoldAmbient F (k + 1) → F}
    {A : DeterministicSpacePointOracle K F (k + 1) d0}
    {c : PlanePointFixedCore F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {lower τ α δPair eps βGeom ζ : ℝ}
    {E Efinal :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop}
    (R : ComponentGraphPartitionResult E Efinal α)
    (hα_nonneg : 0 ≤ α)
    (hδPair_pos : 0 < δPair)
    (hδPair : 8 * α ≤ δPair)
    (hlarge :
      ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F k),
        i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
          ∃ P : MvPolynomial (Fin (k + 1)) F,
            CandidateDegreeBound (F := F) k d0 P ∧
              ∀ v : PlowDimRepresentedHyperplaneIndex K F k,
                graphComponentPart Efinal v = i →
                  plowDimFixedCoreSection8PairExplains
                    (K := K) (F := F) (k := k) localPolynomial P v)
    (BadGeom BadPoly : PlowDimFixedCoreSection8LineSample K F k → Prop)
    (hε_pos : 0 < eps)
    (hε_le : eps ≤ 1 / (Fintype.card F : ℝ) - τ)
    (hnonedge_bad :
      ∀ sample : PlowDimFixedCoreSection8LineSample K F k,
        twoHyperplaneSuccessEvent
          (plowDimFixedCoreSection8LinePointSuccess
            (K := K) (F := F) (k := k) B localPolynomial) sample →
          ¬ E sample.2.1 sample.2.2 → BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζ)
    (hbudget :
      (4 / δPair) * (1 / ((Fintype.card K : ℝ) * eps ^ (2 : ℕ))) <
        lower ^ (2 : ℕ) - ((δPair + βGeom) + ζ)) :
    Data
      (K := K) (F := F) (d0 := d0)
      hk B A c localPolynomial lower τ := by
  classical
  let hcertExists :=
    exists_hyperplanePairListCertificateOfComponentGraphPartitionResult_with_property
        (V := PlowDimRepresentedHyperplaneIndex K F k)
        (Candidate := MvPolynomial (Fin (k + 1)) F)
        (E₀ := E) (Efinal := Efinal) (α := α) (δ := δPair)
        R
        (plowDimFixedCoreSection8PairExplains
          (K := K) (F := F) (k := k) localPolynomial)
        (CandidateDegreeBound (F := F) k d0)
        hα_nonneg hδPair_pos hδPair hlarge
  let cert : HyperplanePairListCertificate E
      (plowDimFixedCoreSection8PairExplains
        (K := K) (F := F) (k := k) localPolynomial) δPair :=
    Classical.choose hcertExists
  have hcert_degree :
      ∀ P : MvPolynomial (Fin (k + 1)) F,
        P ∈ cert.candidates →
          CandidateDegreeBound (F := F) k d0 P :=
    Classical.choose_spec hcertExists
  exact
    { E := E
      δPair := δPair
      cert := cert
      BadGeom := BadGeom
      BadPoly := BadPoly
      eps := eps
      βGeom := βGeom
      ζ := ζ
      level := 1 / (Fintype.card F : ℝ)
      density :=
        plowDimFixedCoreSection8LeftLineDensity
          (K := K) (F := F) (k := k) B
      hε_pos := hε_pos
      hδPair_pos := hδPair_pos
      hε_le := hε_le
      explains_success_le_density := by
        intro P sample hsuccess hexplains
        exact
          plowDimFixedCoreSection8LeftLineDensity_ge_inv_card_of_success_of_pairExplains
            (K := K) (F := F) (k := k)
            B localPolynomial P sample hsuccess hexplains
      variance := by
        intro P _hP
        exact
          plowDimFixedCoreSection8LeftLineDensity_variance_le_inv_card
            (K := K) (F := F) (k := k) B P
      nonedge_bad := hnonedge_bad
      badGeom_bound := hBadGeom
      badPoly_bound := hBadPoly
      budget := hbudget
      candidate_degree := by
        intro P hP
        exact hcert_degree P hP }

/--
Fixed-core Section 8 data from an almost-transitive, symmetric, loopless consistency graph `E`
(with almost-transitivity parameter `εAT ≤ α²`): the graph partition is obtained from MR
Section 7, and the hypothesis `hlarge` provides, for every possible final graph of that
partition, a degree-bounded polynomial explaining each large component.
-/
def ofAlmostTransitive
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    [DecidableEq (MvPolynomial (Fin (k + 1)) F)]
    {hk : 2 ≤ k}
    {B : ManifoldAmbient F (k + 1) → F}
    {A : DeterministicSpacePointOracle K F (k + 1) d0}
    {c : PlanePointFixedCore F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {lower τ εAT α δPair eps βGeom ζ : ℝ}
    {E :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop}
    (hAT : AlmostTransitive E εAT)
    (hsymm : GraphSymmetric E)
    (hloop : GraphAdjLoopless E)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget : εAT ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair)
    (hδPair : 8 * α ≤ δPair)
    (hlarge :
      ∀ Efinal :
          PlowDimRepresentedHyperplaneIndex K F k →
            PlowDimRepresentedHyperplaneIndex K F k → Prop,
        ConcreteGraphDeletionDescendant α E Efinal →
        ComponentGraphPartitionResult E Efinal α →
          ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F k),
            i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
              ∃ P : MvPolynomial (Fin (k + 1)) F,
                CandidateDegreeBound (F := F) k d0 P ∧
                  ∀ v : PlowDimRepresentedHyperplaneIndex K F k,
                    graphComponentPart Efinal v = i →
                      plowDimFixedCoreSection8PairExplains
                        (K := K) (F := F) (k := k) localPolynomial P v)
    (BadGeom BadPoly : PlowDimFixedCoreSection8LineSample K F k → Prop)
    (hε_pos : 0 < eps)
    (hε_le : eps ≤ 1 / (Fintype.card F : ℝ) - τ)
    (hnonedge_bad :
      ∀ sample : PlowDimFixedCoreSection8LineSample K F k,
        twoHyperplaneSuccessEvent
          (plowDimFixedCoreSection8LinePointSuccess
            (K := K) (F := F) (k := k) B localPolynomial) sample →
          ¬ E sample.2.1 sample.2.2 → BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζ)
    (hbudget :
      (4 / δPair) * (1 / ((Fintype.card K : ℝ) * eps ^ (2 : ℕ))) <
        lower ^ (2 : ℕ) - ((δPair + βGeom) + ζ)) :
    Data
      (K := K) (F := F) (d0 := d0)
      hk B A c localPolynomial lower τ := by
  classical
  let hpartition :=
    FiniteConcreteDeletionTrace.exists_componentGraphPartitionResult_of_almostTransitive
      (V := PlowDimRepresentedHyperplaneIndex K F k)
      E hAT hsymm hloop hα_nonneg hAT_budget
  let Efinal :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop :=
    Classical.choose hpartition
  have hpartition_spec :
      ConcreteGraphDeletionDescendant α E Efinal ∧
        ComponentGraphPartitionResult E Efinal α := by
    simpa [Efinal] using Classical.choose_spec hpartition
  exact
    ofComponentGraphPartitionResult
      (K := K) (F := F) (d0 := d0) (k := k)
      (hk := hk) (B := B) (A := A) (c := c)
      (localPolynomial := localPolynomial)
      (lower := lower) (τ := τ) (α := α) (δPair := δPair)
      (eps := eps) (βGeom := βGeom) (ζ := ζ)
      (E := E) (Efinal := Efinal)
      hpartition_spec.2 hα_nonneg hδPair_pos hδPair
      (hlarge Efinal hpartition_spec.1 hpartition_spec.2)
      BadGeom BadPoly hε_pos hε_le hnonedge_bad hBadGeom hBadPoly hbudget

/--
The version of `ofAlmostTransitive` with the numerical condition in the form
`(4 / δPair) * (2δ / eps²) < lower² - (δPair + βGeom + ζ)`. Under the lower bound on `δ` from
MR Theorem 21 (`mrTheorem21DeltaLowerBound`), the sampler term `1 / (|K| * eps²)` is at most
`2δ / eps²`.
-/
def ofAlmostTransitiveMRTheorem21Budget
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    [DecidableEq (MvPolynomial (Fin (k + 1)) F)]
    {hk : 2 ≤ k}
    {B : ManifoldAmbient F (k + 1) → F}
    {A : DeterministicSpacePointOracle K F (k + 1) d0}
    {c : PlanePointFixedCore F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {lower τ εAT α δPair eps βGeom ζ δ : ℝ}
    {E :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop}
    (hδ_bound : mrTheorem21DeltaLowerBound K F (k + 1) d0 ≤ δ)
    (hAT : AlmostTransitive E εAT)
    (hsymm : GraphSymmetric E)
    (hloop : GraphAdjLoopless E)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget : εAT ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair)
    (hδPair : 8 * α ≤ δPair)
    (hlarge :
      ∀ Efinal :
          PlowDimRepresentedHyperplaneIndex K F k →
            PlowDimRepresentedHyperplaneIndex K F k → Prop,
        ConcreteGraphDeletionDescendant α E Efinal →
        ComponentGraphPartitionResult E Efinal α →
          ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F k),
            i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
              ∃ P : MvPolynomial (Fin (k + 1)) F,
                CandidateDegreeBound (F := F) k d0 P ∧
                  ∀ v : PlowDimRepresentedHyperplaneIndex K F k,
                    graphComponentPart Efinal v = i →
                      plowDimFixedCoreSection8PairExplains
                        (K := K) (F := F) (k := k) localPolynomial P v)
    (BadGeom BadPoly : PlowDimFixedCoreSection8LineSample K F k → Prop)
    (hε_pos : 0 < eps)
    (hε_le : eps ≤ 1 / (Fintype.card F : ℝ) - τ)
    (hnonedge_bad :
      ∀ sample : PlowDimFixedCoreSection8LineSample K F k,
        twoHyperplaneSuccessEvent
          (plowDimFixedCoreSection8LinePointSuccess
            (K := K) (F := F) (k := k) B localPolynomial) sample →
          ¬ E sample.2.1 sample.2.2 → BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζ)
    (hbudget :
      (4 / δPair) * (2 * δ / eps ^ (2 : ℕ)) <
        lower ^ (2 : ℕ) - ((δPair + βGeom) + ζ)) :
    Data
      (K := K) (F := F) (d0 := d0)
      hk B A c localPolynomial lower τ := by
  classical
  have hrawBudget :
      (4 / δPair) * (1 / ((Fintype.card K : ℝ) * eps ^ (2 : ℕ))) <
        lower ^ (2 : ℕ) - ((δPair + βGeom) + ζ) := by
    have hbudget_le :=
      subfieldLineSamplerBudget_le_two_delta_div_eps_sq_of_mrTheorem21
        (K := K) (F := F) (m := k + 1) (d := d0)
        (Nat.succ_pos k) hδ_bound hε_pos
    have hfactor_nonneg : 0 ≤ 4 / δPair := by
      positivity
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hbudget_le hfactor_nonneg) hbudget
  exact
    ofAlmostTransitive
      (K := K) (F := F) (d0 := d0) (k := k)
      (hk := hk) (B := B) (A := A) (c := c)
      (localPolynomial := localPolynomial)
      (lower := lower) (τ := τ) (εAT := εAT) (α := α)
      (δPair := δPair) (eps := eps) (βGeom := βGeom) (ζ := ζ)
      (E := E)
      hAT hsymm hloop hα_nonneg hAT_budget hδPair_pos hδPair
      hlarge BadGeom BadPoly hε_pos hε_le hnonedge_bad hBadGeom hBadPoly
      hrawBudget

end Data

end Section8.FixedCore.FlatIndexed

end

end
end PCP.MRLowDegree
