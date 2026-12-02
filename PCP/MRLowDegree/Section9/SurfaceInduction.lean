import PCP.MRLowDegree.DimensionInduction.PaperTheta

/-!
# Section 9 dimension induction over flat-indexed surfaces

This file states the decomposition of the dimension-induction theorem of Moshkovitz--Raz and
Raz--Safra, Lemma 9.1 of Moshkovitz--Raz, "Sub-Constant Error Low Degree Test of Almost Linear
Size", into the paper's Claim 1(k) `→` Claim 2(k) and Claim 2(k) `→` Claim 1(k+1) steps.

The induction is over flat-indexed affine plane oracles.  The represented `(z,y₁,y₂)` sampler
of the space-vs-point test appears only in the final dimension, and a statement over arbitrary
representation-indexed oracles would be too broad.  We therefore state Claims 1 and 2 over a
compact `Surface`, with a `FlatGeometry` predicate carrying the finite affine-geometry facts
the paper uses.

## Main results

* `claim1_to_claim2`, `claim2_to_next_claim1`: the two steps of the induction.
* `claim2_of_flatGeometry`: Claim 2 in every dimension, by induction on `FlatGeometry`.
-/

namespace PCP.MRLowDegree
section
namespace Section9
open PCP.MRLowDegree

noncomputable section

variable {K F : Type*} [Fintype K] [Field F] [Fintype F] [DecidableEq F]
variable {k d : ℕ}

/--
A flat-indexed plane-vs-point surface for Lemma 9.1 of Moshkovitz–Raz (MR).

The fields are the numerical quantities read by the paper's Claim 1 / Claim 2 induction:

* `consistency` is the plane-vs-point acceptance/consistency mass;
* `pointAgreement P` is the global point agreement of a candidate `P`;
* `planeExplainedMass P` is the mass of sampled planes locally explained by
  `P`;
* `acceptExplainedMass P` is the joint mass of sampled plane-point tests that
  accept and whose local plane is explained by `P`.
-/
structure Surface (F : Type*) [Field F] (k : ℕ) where
  consistency : ℝ
  pointAgreement : MvPolynomial (Fin k) F → ℝ
  pointAgreement_nonneg :
    ∀ P : MvPolynomial (Fin k) F, 0 ≤ pointAgreement P
  planeExplainedMass : MvPolynomial (Fin k) F → ℝ
  acceptExplainedMass : MvPolynomial (Fin k) F → ℝ

/-- The paper Claim 1(k): decode to degree `≤ 2(k-1)d`. -/
def Claim1
    (K F : Type*) [Fintype K] [Field F] [Fintype F]
    (surface : Surface F k) (d : ℕ) : Prop :=
  ∀ {γ : ℝ}, 0 < γ → γ ≤ surface.consistency →
    ∃ P : MvPolynomial (Fin k) F,
      P.totalDegree ≤ 2 * (k - 1) * d ∧
        γ - (8 * (k : ℝ) - 16) * mrLemma9DimensionTheta K F k d ≤
          surface.pointAgreement P

/-- The paper Claim 2(k): decode to degree `≤ kd`. -/
def Claim2
    (K F : Type*) [Fintype K] [Field F] [Fintype F]
    (surface : Surface F k) (d : ℕ) : Prop :=
  ∀ {γ : ℝ}, 0 < γ → γ ≤ surface.consistency →
    ∃ P : MvPolynomial (Fin k) F,
      P.totalDegree ≤ k * d ∧
        γ - (8 * (k : ℝ) - 10) * mrLemma9DimensionTheta K F k d ≤
          surface.pointAgreement P

omit [DecidableEq F] in
/--
Transport `Claim1` across surfaces with the same consistency and point
agreement fields.

The Claim1 predicate reads no other surface fields, so this is the generic
surface-congruence lemma.
-/
theorem Claim1.transport
    {surface surface' : Surface F k}
    (hcons : surface.consistency = surface'.consistency)
    (hagree : surface.pointAgreement = surface'.pointAgreement)
    (h : Claim1 K F surface d) :
    Claim1 K F surface' d := by
  intro γ hγ_pos hγ_le
  rw [← hcons] at hγ_le
  obtain ⟨P, hPdeg, hPagree⟩ := h hγ_pos hγ_le
  refine ⟨P, hPdeg, ?_⟩
  rw [← hagree]
  exact hPagree

omit [DecidableEq F] in
/--
Transport `Claim2` across surfaces with the same consistency and point
agreement fields.
-/
theorem Claim2.transport
    {surface surface' : Surface F k}
    (hcons : surface.consistency = surface'.consistency)
    (hagree : surface.pointAgreement = surface'.pointAgreement)
    (h : Claim2 K F surface d) :
    Claim2 K F surface' d := by
  intro γ hγ_pos hγ_le
  rw [← hcons] at hγ_le
  obtain ⟨P, hPdeg, hPagree⟩ := h hγ_pos hγ_le
  refine ⟨P, hPdeg, ?_⟩
  rw [← hagree]
  exact hPagree

/--
The Section 6 list-production output used in Claim 1(k) `→` Claim 2(k).

This packages the paper's Lemmas 6.1 and 6.2: from a positive consistency gap,
produce a short list of degree-`≤ 2(k-1)d` candidates whose local plane
explanation mass covers the residual consistency.
-/
structure CandidateList
    (K F : Type*) [Fintype K] [Field F] [Fintype F] [DecidableEq F]
    (surface : Surface F k) (d : ℕ) where
  Good : Finset (MvPolynomial (Fin k) F)
  card_bound :
    (Good.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F k d
  degree_bound :
    ∀ P : MvPolynomial (Fin k) F, P ∈ Good →
      P.totalDegree ≤ 2 * (k - 1) * d
  plane_mass_gt_threshold :
    ∀ P : MvPolynomial (Fin k) F, P ∈ Good →
      mrLemma9RestrictionThreshold K F k d < surface.planeExplainedMass P
  residual_explained :
    ∀ {γ : ℝ}, 0 < γ → γ ≤ surface.consistency →
      γ - (8 * (k : ℝ) - 13) * mrLemma9DimensionTheta K F k d ≤
        ∑ P ∈ Good, surface.acceptExplainedMass P

/--
The residual mass supplied by MR's Section 6 list step is strong enough for
the Claim 2 loss, since `(8k-10)θ` is a looser loss than the post-pruning
Section 6 loss `(8k-13)θ`.
-/
theorem claim1_to_claim2_residual_bound
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) (γ : ℝ) :
    γ - (8 * (k : ℝ) - 10) * mrLemma9DimensionTheta K F k d ≤
      γ - (8 * (k : ℝ) - 13) * mrLemma9DimensionTheta K F k d := by
  have htheta_nonneg : 0 ≤ mrLemma9DimensionTheta K F k d :=
    mrLemma9DimensionTheta_nonneg K F k d
  nlinarith

/--
Degree collapse used in Claim 1(k) `→` Claim 2(k): a candidate of the
intermediate degree `≤ 2(k-1)d` whose plane restrictions are explained on more
than the paper threshold already has degree `≤ kd`.
-/
structure DegreeCollapse
    (K F : Type*) [Fintype K] [Field F] [Fintype F]
    (surface : Surface F k) (d : ℕ) where
  collapse :
    ∀ P : MvPolynomial (Fin k) F,
      P.totalDegree ≤ 2 * (k - 1) * d →
        mrLemma9RestrictionThreshold K F k d < surface.planeExplainedMass P →
          P.totalDegree ≤ k * d

/--
The sampler-selection part of Claim 1(k) `→` Claim 2(k), corresponding to
MR Lemma 6.3 / Corollary 5.6 after the Section 6 list and degree collapse.
-/
structure Selection
    (K F : Type*) [Fintype K] [Field F] [Fintype F] [DecidableEq F]
    (surface : Surface F k) (d : ℕ) where
  select_global :
    ∀ (Good : Finset (MvPolynomial (Fin k) F)) {γ : ℝ},
      0 < γ →
        γ ≤ surface.consistency →
          0 <
            γ - (8 * (k : ℝ) - 10) * mrLemma9DimensionTheta K F k d →
          (Good.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F k d →
            (∀ P : MvPolynomial (Fin k) F, P ∈ Good → P.totalDegree ≤ k * d) →
              γ - (8 * (k : ℝ) - 13) * mrLemma9DimensionTheta K F k d ≤
                ∑ P ∈ Good, surface.acceptExplainedMass P →
                  ∃ P : MvPolynomial (Fin k) F,
                    P ∈ Good ∧ P.totalDegree ≤ k * d ∧
                      γ - (8 * (k : ℝ) - 10) *
                          mrLemma9DimensionTheta K F k d ≤ surface.pointAgreement P

/--
Paper Claim 1(k) `→` Claim 2(k), split into the exact Section 6 list
production, degree-collapse, and sampler-selection obligations.
-/
theorem claim1_to_claim2
    (surface : Surface F k)
    (hClaim1 : Claim1 K F surface d)
    (hList : CandidateList K F surface d)
    (hCollapse : DegreeCollapse K F surface d)
    (hSelect : Selection K F surface d) :
    Claim2 K F surface d := by
  classical
  have _ : Claim1 K F surface d := hClaim1
  intro γ hγ_pos hγ_le
  by_cases htarget_pos :
      0 < γ - (8 * (k : ℝ) - 10) * mrLemma9DimensionTheta K F k d
  ·
    let Good := hList.Good
    have hdegree_kd :
        ∀ P : MvPolynomial (Fin k) F, P ∈ Good → P.totalDegree ≤ k * d := by
      intro P hP
      exact hCollapse.collapse P
        (hList.degree_bound P hP)
        (hList.plane_mass_gt_threshold P hP)
    rcases hSelect.select_global Good hγ_pos hγ_le htarget_pos
        hList.card_bound hdegree_kd (hList.residual_explained hγ_pos hγ_le) with
      ⟨P, _hPmem, hPdeg, hPagree⟩
    exact ⟨P, hPdeg, hPagree⟩
  ·
    refine ⟨0, by simp, ?_⟩
    have htarget_nonpos :
        γ - (8 * (k : ℝ) - 10) * mrLemma9DimensionTheta K F k d ≤ 0 :=
      le_of_not_gt htarget_pos
    exact htarget_nonpos.trans (surface.pointAgreement_nonneg 0)

/--
Hyperplane-restriction data for Claim 2(k) `→` Claim 1(k+1).

The `consistency_le_average` field is the finite self-similarity statement
needed by the induction: the ambient plane-point consistency is no
larger than the average lower-dimensional restricted consistency.  Equality holds
for the paper's quotient sampler, but the represented sampler used in this formalization
overweights degenerate direction pairs, so the field
records only the inequality, which is all the going-up step uses.
-/
structure HyperplaneRestrictions
    (F : Type*) [Field F] (surfaceNext : Surface F (k + 1))
    (d : ℕ) where
  Hyperplane : Type
  hyperplaneFintype : Fintype Hyperplane
  restrictedSurface : Hyperplane → Surface F k
  consistency_le_average :
    letI := hyperplaneFintype
    surfaceNext.consistency ≤
      Probability.avg (fun h : Hyperplane => (restrictedSurface h).consistency)

/--
The going-up step of the paper (Lemma 8.3) in the compact form used in
Claim 2(k) `→` Claim 1(k+1): for every family of hyperplane restrictions whose restricted
surfaces satisfy Claim 2, and every `0 < γ ≤ consistency`, some degree-`≤ 2kd` polynomial has
point agreement at least `γ - ((8k-10) θ_k + 2 θ_{k+1})`.
-/
structure GoingUp
    (K F : Type*) [Fintype K] [Field F] [Fintype F]
    (surfaceNext : Surface F (k + 1)) (d : ℕ) where
  going_up :
    ∀
      (hRestrict : HyperplaneRestrictions F surfaceNext d),
      (∀ h : hRestrict.Hyperplane,
        letI := hRestrict.hyperplaneFintype
        Claim2 K F (hRestrict.restrictedSurface h) d) →
    ∀ {γ : ℝ}, 0 < γ → γ ≤ surfaceNext.consistency →
      ∃ P : MvPolynomial (Fin (k + 1)) F,
        P.totalDegree ≤ 2 * k * d ∧
          γ -
              ((8 * (k : ℝ) - 10) * mrLemma9DimensionTheta K F k d +
                2 * mrLemma9DimensionTheta K F (k + 1) d) ≤
            surfaceNext.pointAgreement P

/--
The going-up conclusion for one fixed family of hyperplane restrictions: if every restricted
surface satisfies Claim 2, then for each `0 < γ ≤ consistency` some degree-`≤ 2kd` polynomial
has point agreement at least `γ` minus the loss.

Stating it for a fixed `hRestrict` means Section 8 only has to handle the hyperplane family
constructed in the induction step, not an arbitrary `HyperplaneRestrictions`.
-/
def GoingUpFor
    (K F : Type*) [Fintype K] [Field F] [Fintype F]
    (surfaceNext : Surface F (k + 1)) (d : ℕ)
    (hRestrict : HyperplaneRestrictions F surfaceNext d) : Prop :=
  (∀ h : hRestrict.Hyperplane,
    letI := hRestrict.hyperplaneFintype
    Claim2 K F (hRestrict.restrictedSurface h) d) →
    ∀ {γ : ℝ}, 0 < γ → γ ≤ surfaceNext.consistency →
      ∃ P : MvPolynomial (Fin (k + 1)) F,
        P.totalDegree ≤ 2 * k * d ∧
          γ -
              ((8 * (k : ℝ) - 10) * mrLemma9DimensionTheta K F k d +
                2 * mrLemma9DimensionTheta K F (k + 1) d) ≤
            surfaceNext.pointAgreement P

namespace GoingUp

omit [DecidableEq F] in
/--
A generic going-up theorem specializes to any fixed restriction datum.
-/
theorem toRestriction
    {surfaceNext : Surface F (k + 1)}
    (data : GoingUp K F surfaceNext d)
    (hRestrict : HyperplaneRestrictions F surfaceNext d) :
    GoingUpFor K F surfaceNext d hRestrict :=
  data.going_up hRestrict

end GoingUp

omit [DecidableEq F] in
/--
Paper Claim 2(k) `→` Claim 1(k+1).  This is the hyperplane restriction
average, choice of lower-dimensional decoders, and Raz--Safra going-up step.
-/
theorem claim2_to_next_claim1_of_restrictions
    (surfaceNext : Surface F (k + 1))
    (hk : 2 ≤ k)
    (hRestrict : HyperplaneRestrictions F surfaceNext d)
    (hClaim2 :
      ∀ h : hRestrict.Hyperplane,
        letI := hRestrict.hyperplaneFintype
        Claim2 K F (hRestrict.restrictedSurface h) d)
    (hGoingUp : GoingUpFor K F surfaceNext d hRestrict) :
    Claim1 K F surfaceNext d := by
  classical
  intro γ hγ_pos hγ_le
  rcases hGoingUp hClaim2 hγ_pos hγ_le with
    ⟨P, hPdeg, hPagree⟩
  refine ⟨P, ?_, ?_⟩
  · simpa using hPdeg
  · have hloss :
        (8 * (k : ℝ) - 10) * mrLemma9DimensionTheta K F k d +
            2 * mrLemma9DimensionTheta K F (k + 1) d ≤
          (8 * ((k + 1 : ℕ) : ℝ) - 16) *
            mrLemma9DimensionTheta K F (k + 1) d :=
      claimTwo_to_next_claimOne_mrLemma9Theta_loss_bound
        (K := K) (F := F) (k := k) (d := d) hk
    linarith

omit [DecidableEq F] in
/--
The generic going-up theorem specializes to the restriction datum in this step.
-/
theorem claim2_to_next_claim1
    (surfaceNext : Surface F (k + 1))
    (hk : 2 ≤ k)
    (hRestrict : HyperplaneRestrictions F surfaceNext d)
    (hClaim2 :
      ∀ h : hRestrict.Hyperplane,
        letI := hRestrict.hyperplaneFintype
        Claim2 K F (hRestrict.restrictedSurface h) d)
    (hGoingUp : GoingUp K F surfaceNext d) :
    Claim1 K F surfaceNext d := by
  exact
    claim2_to_next_claim1_of_restrictions
      (K := K) (F := F) (d := d) surfaceNext hk hRestrict hClaim2
      (hGoingUp.toRestriction hRestrict)

/--
Recursive flat-geometry data for the MR Lemma 9.1 dimension induction.

The base constructor carries the paper's base Claim 2 in dimension `2`.  The step
constructor carries the hyperplane restriction data, recursively flat lower-dimensional
restrictions, the going-up theorem, and in dimension `k+1` the Claim 1 `→` Claim 2 data:
list production from Claim 1, degree collapse, and selection.
-/
inductive FlatGeometry
    (K F : Type*) [Fintype K] [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) : (k : ℕ) → Surface F k → Prop
  | base {surface : Surface F 2} :
      Claim2 K F surface d →
      FlatGeometry K F d 2 surface
  | step {k : ℕ} {surfaceNext : Surface F (k + 1)} :
      2 ≤ k →
      (hRestrict : HyperplaneRestrictions F surfaceNext d) →
      (∀ h : hRestrict.Hyperplane,
        letI := hRestrict.hyperplaneFintype
        FlatGeometry K F d k (hRestrict.restrictedSurface h)) →
      GoingUpFor K F surfaceNext d hRestrict →
      (Claim1 K F surfaceNext d →
        CandidateList K F surfaceNext d) →
      DegreeCollapse K F surfaceNext d →
      Selection K F surfaceNext d →
      FlatGeometry K F d (k + 1) surfaceNext

/--
MR Lemma 9.1, Claim 2 for a flat-indexed plane-point surface.

This theorem is the whole Claim 1 / Claim 2 dimension induction, assuming the hypotheses
collected in `FlatGeometry` for the concrete flat sampler.
-/
theorem claim2_of_flatGeometry
    (surface : Surface F k)
    (hflat : FlatGeometry K F d k surface) :
    Claim2 K F surface d := by
  classical
  induction hflat with
  | base hClaim2 =>
      -- Paper base case (proof of Lemma 9.1): `Claim2[2]` is supplied directly
      -- ("take `Q := A(s)` for the only plane `s`"); no Section 6 list is run at the
      -- base, and the `6 θ_2` loss absorbs the degenerate direction-pair mass.
      exact hClaim2
  | step hk hRestrict hRestrictFlat hGoingUp hList hCollapse hSelect ih =>
      have hClaim2 :
          ∀ h : hRestrict.Hyperplane,
            letI := hRestrict.hyperplaneFintype
            Claim2 K F (hRestrict.restrictedSurface h) d := by
        intro h
        exact ih h
      have hClaim1 :
          Claim1 K F _ d :=
        claim2_to_next_claim1_of_restrictions
          (K := K) (F := F) (d := d) _
          hk hRestrict hClaim2 hGoingUp
      intro γ hγ_pos hγ_le
      exact
        (claim1_to_claim2
          (K := K) (F := F) (d := d)
          _ hClaim1 (hList hClaim1) hCollapse hSelect) hγ_pos hγ_le

end

end Section9
end
end PCP.MRLowDegree
