import PCP.MRLowDegree.DimensionInduction.GoingUp.Conversion
import PCP.MRLowDegree.DimensionInduction.GoingUp.SuccessDensity

/-!
# Flat-indexed instances of the going-up step

The going-up step of Section 8 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, in the form used by the dimension induction of Lemma 9.1. The finite
Section 8 argument (via
`exists_heavy_candidate_of_hyperplanePairCertificate_goingUp_mrSampler_onSuccess`) turns a
family of local decoders on hyperplanes into one global polynomial; this file packages its
hypotheses as the structure `MRLemma9Section8FlatIndexedInstance`:

* a one-hyperplane success event whose probability is the average local decoder agreement;
* a list certificate for pairs of hyperplanes;
* a classification of the failures into bad geometry and nonedge (polynomial) failures;
* a lower bound on the local density over successful explained pairs;
* the variance bound of Corollary 5.6 and the numeric condition `budget`; and
* a degree bound for the listed candidates.

From such instances for every local decoder family it builds
`MRLemma9Section8ConsolidationData` (`ofFlatIndexedInstances`), and from instances for one
fixed family of hyperplane restrictions the statement `GoingUpFor`
(`toGoingUpForRestriction`).
-/

namespace PCP.MRLowDegree
section
open DHK PCP.MRLowDegree.Section9

noncomputable section

open scoped BigOperators
open Probability

variable {K F : Type*} [Fintype K] [Field K] [Field F] [Algebra K F]
variable [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k d : ℕ}

/-- The average, over the restricted hyperplanes `h`, of the point agreement of the local
polynomial `localPolynomial h` with the restricted surface on `h`. -/
def mrLemma9Section8LocalAgreementAvg
    {surfaceNext : Surface F (k + 1)}
    (hRestrict : HyperplaneRestrictions F surfaceNext d)
    (localPolynomial : hRestrict.Hyperplane → MvPolynomial (Fin k) F) : ℝ :=
  letI := hRestrict.hyperplaneFintype
  Probability.avg (fun h : hRestrict.Hyperplane =>
    (hRestrict.restrictedSurface h).pointAgreement (localPolynomial h))

/--
The hypotheses of the finite Section 8 argument
`exists_heavy_candidate_of_hyperplanePairCertificate_goingUp_mrSampler_onSuccess` for one family
`localPolynomial` of local hyperplane decoders.

`lower` is the average local agreement left after the Claim 2 loss of the previous dimension,
and `τ` is the global point-agreement threshold to reach. The fields give finite sample spaces
`Core` and `Point`, a success event `success` whose probability is the average local agreement
(`one_success_eq`), a hyperplane-pair list certificate `cert` with edge relation `E`, a density
`density P` bounded below by `level` on successful pairs explained by `P`, bad events `BadGeom`
and `BadPoly` of probability at most `βGeom` and `ζ` (every successful nonedge pair lies in
`BadPoly`), the variance bound `variance` of each listed candidate's density around its global
agreement, the numeric condition `budget`, and the degree bound `2kd` for listed candidates.
-/
structure MRLemma9Section8FlatIndexedInstance
    (surfaceNext : Surface F (k + 1))
    (hRestrict : HyperplaneRestrictions F surfaceNext d)
    [Nonempty hRestrict.Hyperplane]
    (localPolynomial : hRestrict.Hyperplane → MvPolynomial (Fin k) F)
    (lower τ : ℝ) where
  Core : Type*
  Point : Type*
  coreFintype : Fintype Core
  coreNonempty : Nonempty Core
  pointFintype : Fintype Point
  pointNonempty : Nonempty Point
  E : hRestrict.Hyperplane → hRestrict.Hyperplane → Prop
  pairExplains : MvPolynomial (Fin (k + 1)) F → hRestrict.Hyperplane → Prop
  δPair : ℝ
  cert :
    letI := hRestrict.hyperplaneFintype
    HyperplanePairListCertificate E pairExplains δPair
  success : Core → hRestrict.Hyperplane → Point → Prop
  density :
    MvPolynomial (Fin (k + 1)) F →
      (Core × Point) × (hRestrict.Hyperplane × hRestrict.Hyperplane) → ℝ
  BadGeom :
    (Core × Point) × (hRestrict.Hyperplane × hRestrict.Hyperplane) → Prop
  BadPoly :
    (Core × Point) × (hRestrict.Hyperplane × hRestrict.Hyperplane) → Prop
  level : ℝ
  eps : ℝ
  βGeom : ℝ
  ζ : ℝ
  varianceScale : ℝ
  hε_pos : 0 < eps
  hδPair_pos : 0 < δPair
  hH_pos : 0 < varianceScale
  hε_le : eps ≤ level - τ
  one_success_eq :
    letI := coreFintype
    letI := pointFintype
    letI := hRestrict.hyperplaneFintype
    eventProb (oneHyperplaneSuccessEvent success) =
      mrLemma9Section8LocalAgreementAvg hRestrict localPolynomial
  explains_success_le_density :
    letI := coreFintype
    letI := pointFintype
    letI := hRestrict.hyperplaneFintype
    ∀ (P : MvPolynomial (Fin (k + 1)) F)
      (sample : (Core × Point) × (hRestrict.Hyperplane × hRestrict.Hyperplane)),
      twoHyperplaneSuccessEvent success sample →
        pairSampleExplains (Core := Core) (Point := Point) pairExplains P sample →
          level ≤ density P sample
  nonedge_bad :
    letI := coreFintype
    letI := pointFintype
    letI := hRestrict.hyperplaneFintype
    ∀ sample : (Core × Point) × (hRestrict.Hyperplane × hRestrict.Hyperplane),
      twoHyperplaneSuccessEvent success sample →
        ¬ E sample.2.1 sample.2.2 → BadPoly sample
  badGeom_bound :
    letI := coreFintype
    letI := pointFintype
    letI := hRestrict.hyperplaneFintype
    eventProb BadGeom ≤ βGeom
  badPoly_bound :
    letI := coreFintype
    letI := pointFintype
    letI := hRestrict.hyperplaneFintype
    eventProb BadPoly ≤ ζ
  budget :
    (4 / δPair) * (1 / (varianceScale * eps ^ (2 : ℕ))) <
      lower ^ (2 : ℕ) - ((δPair + βGeom) + ζ)
  variance :
    letI := coreFintype
    letI := pointFintype
    letI := hRestrict.hyperplaneFintype
    ∀ P : MvPolynomial (Fin (k + 1)) F, P ∈ cert.candidates →
      Probability.avg (fun sample :
          (Core × Point) × (hRestrict.Hyperplane × hRestrict.Hyperplane) =>
        (density P sample - surfaceNext.pointAgreement P) ^ (2 : ℕ)) ≤
          1 / varianceScale
  candidate_degree :
    letI := hRestrict.hyperplaneFintype
    ∀ P : MvPolynomial (Fin (k + 1)) F, P ∈ cert.candidates →
      P.totalDegree ≤ 2 * k * d

namespace MRLemma9Section8FlatIndexedInstance

variable [DecidableEq (MvPolynomial (Fin (k + 1)) F)]

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
A flat-indexed instance with `0 ≤ lower ≤ mrLemma9Section8LocalAgreementAvg` gives a global
polynomial `P` of total degree `≤ 2kd` with `τ ≤ surfaceNext.pointAgreement P`.
-/
theorem exists_global_of_flatIndexedInstance
    {surfaceNext : Surface F (k + 1)}
    {hRestrict : HyperplaneRestrictions F surfaceNext d}
    [Nonempty hRestrict.Hyperplane]
    {localPolynomial : hRestrict.Hyperplane → MvPolynomial (Fin k) F}
    {lower τ : ℝ}
    (data :
      MRLemma9Section8FlatIndexedInstance
        (F := F) (k := k) (d := d)
        surfaceNext hRestrict localPolynomial lower τ)
    (hlower_nonneg : 0 ≤ lower)
    (hmass :
      lower ≤ mrLemma9Section8LocalAgreementAvg hRestrict localPolynomial) :
    ∃ P : MvPolynomial (Fin (k + 1)) F,
      P.totalDegree ≤ 2 * k * d ∧ τ ≤ surfaceNext.pointAgreement P := by
  classical
  let := hRestrict.hyperplaneFintype
  let := data.coreFintype
  let := data.pointFintype
  have : Nonempty data.Core := data.coreNonempty
  have : Nonempty data.Point := data.pointNonempty
  have hγ :
      lower ≤ eventProb (oneHyperplaneSuccessEvent data.success) := by
    rw [data.one_success_eq]
    exact hmass
  rcases
      exists_heavy_candidate_of_hyperplanePairCertificate_goingUp_mrSampler_onSuccess
        (Core := data.Core)
        (Point := data.Point)
        (Hyper := hRestrict.Hyperplane)
        (Candidate := MvPolynomial (Fin (k + 1)) F)
        (success := data.success)
        (E := data.E)
        (pairExplains := data.pairExplains)
        (cert := data.cert)
        (density := data.density)
        (global := fun P => surfaceNext.pointAgreement P)
        (BadGeom := data.BadGeom)
        (BadPoly := data.BadPoly)
        (level := data.level)
        (τ := τ)
        (ε := data.eps)
        (γ := lower)
        (βGeom := data.βGeom)
        (ζ := data.ζ)
        (H := data.varianceScale)
        data.hε_pos
        data.hδPair_pos
        data.hH_pos
        data.hε_le
        hlower_nonneg
        hγ
        data.explains_success_le_density
        data.nonedge_bad
        data.badGeom_bound
        data.badPoly_bound
        data.budget
        data.variance with
    ⟨P, hPmem, hPglobal⟩
  exact ⟨P, data.candidate_degree P hPmem, hPglobal⟩

end MRLemma9Section8FlatIndexedInstance

/--
The type of functions that give a flat-indexed Section 8 instance for every family of hyperplane
restrictions, every local decoder family of degree `≤ kd`, and every `γ > 0` whose lower bound
`γ − (8k − 10)θ_k` is positive and at most the average local agreement; the instance has
`lower = γ − (8k − 10)θ_k` and `τ = γ − ((8k − 10)θ_k + 2θ_{k+1})`.

The case of a nonpositive lower bound needs no instance: the target bound then follows from
nonnegativity of point agreement.
-/
def MRLemma9Section8FlatIndexedInstances
    (K F : Type*) [Fintype K] [Field F] [Fintype F] [DecidableEq F]
    (surfaceNext : Surface F (k + 1)) (d : ℕ) : Type _ :=
  ∀ (hRestrict : HyperplaneRestrictions F surfaceNext d),
    ∀ hNonempty : Nonempty hRestrict.Hyperplane,
      letI := hNonempty
      ∀ (localPolynomial : hRestrict.Hyperplane → MvPolynomial (Fin k) F),
        (∀ h : hRestrict.Hyperplane,
          (localPolynomial h).totalDegree ≤ k * d) →
          ∀ {γ : ℝ}, 0 < γ →
            0 < γ - mrLemma9GoingUpPreviousLoss K F k d →
              γ - mrLemma9GoingUpPreviousLoss K F k d ≤
                mrLemma9Section8LocalAgreementAvg hRestrict localPolynomial →
                MRLemma9Section8FlatIndexedInstance
                  (F := F) (k := k) (d := d)
                  surfaceNext hRestrict localPolynomial
                  (γ - mrLemma9GoingUpPreviousLoss K F k d)
                  (γ -
                    (mrLemma9GoingUpPreviousLoss K F k d +
                      2 * mrLemma9DimensionTheta K F (k + 1) d))

/--
The same type as `MRLemma9Section8FlatIndexedInstances` for one fixed family `hRestrict`
of hyperplane restrictions, the form used by the induction step for the fixed-core surface.
-/
def MRLemma9Section8FlatIndexedInstancesForRestriction
    (K F : Type*) [Fintype K] [Field F] [Fintype F] [DecidableEq F]
    (surfaceNext : Surface F (k + 1)) (d : ℕ)
    (hRestrict : HyperplaneRestrictions F surfaceNext d) : Type _ :=
  ∀ hNonempty : Nonempty hRestrict.Hyperplane,
    letI := hNonempty
    ∀ (localPolynomial : hRestrict.Hyperplane → MvPolynomial (Fin k) F),
      (∀ h : hRestrict.Hyperplane,
        (localPolynomial h).totalDegree ≤ k * d) →
        ∀ {γ : ℝ}, 0 < γ →
          0 < γ - mrLemma9GoingUpPreviousLoss K F k d →
            γ - mrLemma9GoingUpPreviousLoss K F k d ≤
              mrLemma9Section8LocalAgreementAvg hRestrict localPolynomial →
              MRLemma9Section8FlatIndexedInstance
                (F := F) (k := k) (d := d)
                surfaceNext hRestrict localPolynomial
                (γ - mrLemma9GoingUpPreviousLoss K F k d)
                (γ -
                  (mrLemma9GoingUpPreviousLoss K F k d +
                    2 * mrLemma9DimensionTheta K F (k + 1) d))

namespace MRLemma9Section8ConsolidationData

variable [DecidableEq (MvPolynomial (Fin (k + 1)) F)]

omit [Field K] [Algebra K F] [Fintype Fˣ] in
/--
Flat-indexed Section 8 instances for every family of hyperplane restrictions give
`MRLemma9Section8ConsolidationData`.

When the lower bound `γ − (8k − 10)θ_k` is positive the global polynomial comes from
`exists_global_of_flatIndexedInstance`; otherwise the zero polynomial works.
-/
theorem ofFlatIndexedInstances
    {surfaceNext : Surface F (k + 1)}
    (instances :
      MRLemma9Section8FlatIndexedInstances
        (K := K) (F := F) (k := k) surfaceNext d) :
    MRLemma9Section8ConsolidationData K F surfaceNext d where
  consolidate := by
    classical
    intro hRestrict hNonempty localPolynomial hdegree γ hγ_pos hmass
    let := hRestrict.hyperplaneFintype
    have : Nonempty hRestrict.Hyperplane := hNonempty
    let loss := mrLemma9GoingUpPreviousLoss K F k d
    let thetaNext := mrLemma9DimensionTheta K F (k + 1) d
    by_cases hlower_pos : 0 < γ - loss
    · have hmassLocal :
          γ - loss ≤ mrLemma9Section8LocalAgreementAvg hRestrict localPolynomial := by
        simpa [mrLemma9Section8LocalAgreementAvg, loss] using hmass
      have hinstance :
          MRLemma9Section8FlatIndexedInstance
            (F := F) (k := k) (d := d)
            surfaceNext hRestrict localPolynomial (γ - loss)
            (γ - (loss + 2 * thetaNext)) := by
        simpa [loss, thetaNext] using
          instances hRestrict hNonempty localPolynomial hdegree hγ_pos
            hlower_pos hmassLocal
      exact
        MRLemma9Section8FlatIndexedInstance.exists_global_of_flatIndexedInstance
          (F := F) (k := k) (d := d)
          hinstance (le_of_lt hlower_pos) hmassLocal
    · refine ⟨0, by simp, ?_⟩
      have hlower_nonpos : γ - loss ≤ 0 := le_of_not_gt hlower_pos
      have htheta_nonneg : 0 ≤ thetaNext :=
        mrLemma9DimensionTheta_nonneg K F (k + 1) d
      have htarget_nonpos : γ - (loss + 2 * thetaNext) ≤ 0 := by
        nlinarith
      exact htarget_nonpos.trans (surfaceNext.pointAgreement_nonneg 0)

end MRLemma9Section8ConsolidationData

namespace MRLemma9Section8FlatIndexedInstancesForRestriction

variable [DecidableEq (MvPolynomial (Fin (k + 1)) F)]

/--
For `k ≥ 2`, flat-indexed Section 8 instances for one family of hyperplane restrictions give
`GoingUpFor` for that family: the local decoders are those of `Claim2` on each restricted
surface.
-/
theorem toGoingUpForRestriction
    {surfaceNext : Surface F (k + 1)}
    {hRestrict : HyperplaneRestrictions F surfaceNext d}
    (instances :
      MRLemma9Section8FlatIndexedInstancesForRestriction
        (K := K) (F := F) (k := k) surfaceNext d hRestrict)
    (hk : 2 ≤ k) :
    GoingUpFor K F surfaceNext d hRestrict := by
  classical
  intro hClaim2 γ hγ_pos hγ_le
  let := hRestrict.hyperplaneFintype
  by_cases hcard : Fintype.card hRestrict.Hyperplane = 0
  · have havg_zero :
        Probability.avg (fun h : hRestrict.Hyperplane =>
          (hRestrict.restrictedSurface h).consistency) = 0 := by
      unfold Probability.avg
      simp [hcard]
    have hsurface_nonpos : surfaceNext.consistency ≤ 0 := by
      simpa [havg_zero] using hRestrict.consistency_le_average
    have hγ_nonpos : γ ≤ 0 := by
      exact hγ_le.trans hsurface_nonpos
    nlinarith
  · have hNonempty : Nonempty hRestrict.Hyperplane :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard)
    have : Nonempty hRestrict.Hyperplane := hNonempty
    let localPolynomial : hRestrict.Hyperplane → MvPolynomial (Fin k) F :=
      fun h => Claim2.localDecoder K F
        (hRestrict.restrictedSurface h) d (hClaim2 h)
    have hdegree :
        ∀ h : hRestrict.Hyperplane,
          (localPolynomial h).totalDegree ≤ k * d := by
      intro h
      exact Claim2.localDecoder_totalDegree_le
        (K := K) (F := F) (surface := hRestrict.restrictedSurface h)
        (d := d) (hClaim2 h)
    have hmass :
        γ - mrLemma9GoingUpPreviousLoss K F k d ≤
          Probability.avg (fun h : hRestrict.Hyperplane =>
            (hRestrict.restrictedSurface h).pointAgreement
              (localPolynomial h)) := by
      exact
        MRLemma9Section8ConsolidationData.avg_localDecoder_agreement_ge_consistency_sub_loss
          (K := K) (F := F) (k := k) (d := d)
          surfaceNext hk hRestrict hClaim2 hγ_le
    let loss := mrLemma9GoingUpPreviousLoss K F k d
    let thetaNext := mrLemma9DimensionTheta K F (k + 1) d
    by_cases hlower_pos : 0 < γ - loss
    · have hmassLocal :
          γ - loss ≤ mrLemma9Section8LocalAgreementAvg hRestrict localPolynomial := by
        simpa [mrLemma9Section8LocalAgreementAvg, loss] using hmass
      have hinstance :
          MRLemma9Section8FlatIndexedInstance
            (F := F) (k := k) (d := d)
            surfaceNext hRestrict localPolynomial (γ - loss)
            (γ - (loss + 2 * thetaNext)) := by
        simpa [loss, thetaNext] using
          instances hNonempty localPolynomial hdegree hγ_pos hlower_pos hmassLocal
      exact
        MRLemma9Section8FlatIndexedInstance.exists_global_of_flatIndexedInstance
          (F := F) (k := k) (d := d)
          hinstance (le_of_lt hlower_pos) hmassLocal
    · refine ⟨0, by simp, ?_⟩
      have hlower_nonpos : γ - loss ≤ 0 := le_of_not_gt hlower_pos
      have htheta_nonneg : 0 ≤ thetaNext :=
        mrLemma9DimensionTheta_nonneg K F (k + 1) d
      have htarget_nonpos : γ - (loss + 2 * thetaNext) ≤ 0 := by
        nlinarith
      exact htarget_nonpos.trans (surfaceNext.pointAgreement_nonneg 0)

end MRLemma9Section8FlatIndexedInstancesForRestriction

end

end
end PCP.MRLowDegree
