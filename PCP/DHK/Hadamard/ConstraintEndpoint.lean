import PCP.DHK.Hadamard.GoodCandidates

/-!
# Hadamard soundness bound for the quadratic-constraint verifier with one local view

The `3δ` bound on the bad event of DHK Lemma 6.10 (Dinur–Harsha–Kindler, distributional soundness
of the Hadamard decoder) with `L* = validQHGoodCandidates`, for the verifier that accepts when the
plane-vs-point test accepts and a single local view passes the multiplication and
initial-verifier checks (`foldedConcreteFullQFViewAccepts`). The good-candidate local-bad event
(`foldedConcreteCandidatePlaneLocalBad`) contains the plane mismatch by definition, so the only
remaining verifier hypothesis is `hBadPlaneMismatch`: for a candidate outside `L*`, a disagreement
of the local view with the candidate forces a disagreement of the plane oracle with the
candidate's restriction to the sampled plane.
-/

namespace PCP.DHK
namespace Hadamard

open scoped BigOperators

noncomputable section

namespace QuadraticConstraintGoodCandidates
open Codes.Hadamard Probability

variable {ι F Constraint Instance : Type*} {m : ℕ}
variable [Fintype ι] [DecidableEq ι]
variable [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Constraint] [DecidableEq Constraint]
variable [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]

/--
The full verifier accepts: the plane-vs-point test accepts and the local view `view R` passes the
multiplication and initial-verifier checks of the quadratic-constraint initial verifier.
-/
def foldedConcreteFullQFViewAccepts
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (system : Instance → ExternalIngredients.QuadraticConstraintSystem Constraint ι F)
    (inst : Instance)
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    (view :
      FoldedConcreteQFVerifierSample ι F m (Constraint → F) →
        HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m (Constraint → F)) : Prop :=
  HadLintest.linTestAccepts f A R.lintest ∧
    foldedConcreteQFViewAccepts coord (view R)
      (QuadraticConstraintQueries.initialVerifier (F := F) system) inst R

/--
The local-bad event of a good candidate `i`: the full verifier accepts, `i` explains the observed
point value, and the plane oracle agrees with `i` at the queried point but is not the restriction
of `i` to the sampled plane.
-/
def foldedConcreteCandidatePlaneLocalBad
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (system : Instance → ExternalIngredients.QuadraticConstraintSystem Constraint ι F)
    (inst : Instance)
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    (view :
      FoldedConcreteQFVerifierSample ι F m (Constraint → F) →
        HadLintest.HadAmbient F m → F)
    {δ : ℝ}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (R : FoldedConcreteQFVerifierSample ι F m (Constraint → F)) : Prop :=
  foldedConcreteFullQFViewAccepts coord system inst f A view R ∧
    foldedConcreteFullVerifierObserved (m := m) f R =
      foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R ∧
    A R.lintest.view R.lintest.t = i.1 R.lintest.query ∧
      A R.lintest.view ≠
        i.1.comp (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y)

/--
The bad event of DHK Lemma 6.10 for this verifier, with `L* = validQHGoodCandidates`, has
probability at most `3δ`, for a homogeneous `f` with `m > 0`, `0 < δ ≤ 1`,
`1 / |F| ≤ δ⁸ / 16` and the coordinate-direction bound, assuming `hBadPlaneMismatch`.

This is `paperBadEvent_prob_le_three_delta_of_validQHGoodCandidates_allPlaneConsistency` with
its other verifier hypotheses proved from the definitions.
-/
theorem paperBadEvent_prob_le_three_delta_of_validQHGoodCandidates_sharedView
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype Fˣ]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (system : Instance → ExternalIngredients.QuadraticConstraintSystem Constraint ι F)
    (inst : Instance)
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (view :
      FoldedConcreteQFVerifierSample ι F m (Constraint → F) →
        HadLintest.HadAmbient F m → F)
    (hBadPlaneMismatch :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ validQHGoodCandidates (F := F) (m := m) coord system inst f δ →
          ∀ R,
            foldedConcreteFullQFViewAccepts coord system inst f A view R →
            foldedConcreteFullVerifierObserved (m := m) f R =
              foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R →
            foldedConcreteCandidateQFViewDisagrees
              (F := F) (m := m) (Rand := Constraint → F) coord i
              (QuadraticConstraintQueries.initialVerifier (F := F) system) inst view R →
            A R.lintest.view ≠
              i.1.comp
                (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y)) :
    eventProb
        (foldedConcreteFullVerifierPaperBadEvent
          (F := F) (m := m) (Rand := Constraint → F) f
          (foldedConcreteFullQFViewAccepts coord system inst f A view)
          (validQHGoodCandidates (F := F) (m := m) coord system inst f δ)
          (foldedConcreteCandidatePlaneLocalBad coord system inst f A view))
      ≤ 3 * δ := by
  classical
  exact
    paperBadEvent_prob_le_three_delta_of_validQHGoodCandidates_allPlaneConsistency
      (F := F) (m := m) coord system inst f A hf hm hδ_pos hδ_le_one
      hfield_power hDir
      (foldedConcreteFullQFViewAccepts coord system inst f A view)
      (foldedConcreteCandidatePlaneLocalBad coord system inst f A view)
      (fun _i R => view R)
      (fun R hR => hR.1)
      (fun _i _hi R hR _hmatch => hR.2)
      (fun i hi R hR hmatch hdisagree =>
        hBadPlaneMismatch i hi R hR hmatch hdisagree)
      (fun _i _hi R hR => ⟨hR.2.2.1, hR.2.2.2⟩)

end QuadraticConstraintGoodCandidates

end

end Hadamard
end PCP.DHK
