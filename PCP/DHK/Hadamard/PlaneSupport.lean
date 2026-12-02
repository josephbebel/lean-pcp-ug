import PCP.DHK.Hadamard.ConstraintEndpoint

/-!
# Query points on the sampled plane

A geometric hypothesis for the local-view step of DHK Lemma 6.12 (Dinur–Harsha–Kindler): the four
query points `u₁, u₂, u₃, z` of the multiplication and initial-verifier checks lie on the sampled
plane of the plane-vs-point test, and the local view agrees there with the plane oracle
(`FoldedConcreteQFQueryPlaneSupport`). Under it, a disagreement of the local view with a global
linear candidate forces the plane oracle to differ from the candidate's restriction to the plane,
the event bounded by `1 / |F|` in `PCP.DHK.Hadamard.LocalConsistency`. The last theorem is the
`3δ` soundness bound of `PCP.DHK.Hadamard.ConstraintEndpoint` with `hBadPlaneMismatch` derived
from this hypothesis.

The sampled plane is two-dimensional and chosen independently of the query points, so the
hypothesis holds only for special samples; in the paper the local view is a subspace containing
the query points.
-/

namespace PCP.DHK
namespace Hadamard
open Codes.Hadamard

noncomputable section

variable {ι F Rand Instance Proof : Type*} {m : ℕ}

/--
The four query points `u₁, u₂, u₃, z` of a verifier sample lie on its sampled plane, and the local
view agrees there with the plane oracle: `param q` is a plane parameter whose image is the query
point `q` (`point_eq`), and `view_eq` says that `view` and the plane oracle `A` take the same value
at it.
-/
structure FoldedConcreteQFQueryPlaneSupport
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [Fintype Rand]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (A : HadLintest.LinTestOracle F m)
    (view : HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) where
  param : FoldedConcreteQFQuery → HadLintest.HadPlaneParam F
  point_eq : ∀ q : FoldedConcreteQFQuery,
    HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y (param q) =
      foldedConcreteQFQueryPoint coord V inst R q
  view_eq : ∀ q : FoldedConcreteQFQuery,
    view (foldedConcreteQFQueryPoint coord V inst R q) =
      A R.lintest.view (param q)

/--
If the plane oracle is the restriction of the candidate `i` to the sampled plane, then under
`FoldedConcreteQFQueryPlaneSupport` the local view agrees with `i` at all four query points.
-/
theorem foldedConcreteCandidateMatchesQFView_of_queryPlaneSupport
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (A : HadLintest.LinTestOracle F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (localView : FoldedConcreteQFVerifierSample ι F m Rand →
      HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m Rand)
    (hsupport :
      FoldedConcreteQFQueryPlaneSupport coord V inst A (localView R) R)
    (hplane :
      A R.lintest.view =
        i.1.comp (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y)) :
    foldedConcreteCandidateMatchesQFView coord i (localView R) V inst R := by
  have hquery :
      ∀ q : FoldedConcreteQFQuery,
        localView R (foldedConcreteQFQueryPoint coord V inst R q) =
          i.1 (foldedConcreteQFQueryPoint coord V inst R q) := by
    intro q
    calc
      localView R (foldedConcreteQFQueryPoint coord V inst R q)
          = A R.lintest.view (hsupport.param q) := hsupport.view_eq q
      _ = (i.1.comp
            (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y))
            (hsupport.param q) := by
          rw [hplane]
      _ = i.1
            (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y
              (hsupport.param q)) := rfl
      _ = i.1 (foldedConcreteQFQueryPoint coord V inst R q) := by
          rw [hsupport.point_eq q]
  constructor
  · exact
      ⟨by simpa [foldedConcreteQFQueryPoint] using hquery .mulLeft,
        by simpa [foldedConcreteQFQueryPoint] using hquery .mulRight,
        by simpa [foldedConcreteQFQueryPoint] using hquery .mulProduct⟩
  · change
      localView R (coord (V.poly inst R.init).qhQuery) =
        i.1 (coord (V.poly inst R.init).qhQuery)
    exact hquery .initial

/--
Under `FoldedConcreteQFQueryPlaneSupport`, if the local view disagrees with a candidate at a query
point, the plane oracle differs from the candidate's restriction to the sampled plane.
-/
theorem foldedConcreteCandidateQFViewDisagrees_planeMismatch_of_queryPlaneSupport
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (A : HadLintest.LinTestOracle F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (localView : FoldedConcreteQFVerifierSample ι F m Rand →
      HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m Rand)
    (hsupport :
      FoldedConcreteQFQueryPlaneSupport coord V inst A (localView R) R)
    (hdisagree :
      foldedConcreteCandidateQFViewDisagrees
        (F := F) (m := m) (Rand := Rand) coord i V inst localView R) :
    A R.lintest.view ≠
      i.1.comp (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y) := by
  intro hplane
  exact hdisagree
    (foldedConcreteCandidateMatchesQFView_of_queryPlaneSupport
      (F := F) (m := m) coord V inst A i localView R hsupport hplane)

namespace QuadraticConstraintGoodCandidates
open Probability

variable {Constraint : Type*}
variable [Fintype ι] [DecidableEq ι]
variable [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Constraint] [DecidableEq Constraint]
variable [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]

/--
The `3δ` bound of `paperBadEvent_prob_le_three_delta_of_validQHGoodCandidates_sharedView`, with
`hBadPlaneMismatch` replaced by the hypothesis that on every accepting sample the four query points
lie on the sampled plane and the local view agrees there with the plane oracle.
-/
theorem paperBadEvent_prob_le_three_delta_of_validQHGoodCandidates_sharedView_queryPlaneSupport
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
    (hQuerySupport :
      ∀ R,
        foldedConcreteFullQFViewAccepts coord system inst f A view R →
          FoldedConcreteQFQueryPlaneSupport coord
            (QuadraticConstraintQueries.initialVerifier (F := F) (system := system))
            inst A (view R) R) :
    eventProb
        (foldedConcreteFullVerifierPaperBadEvent
          (F := F) (m := m) (Rand := Constraint → F) f
          (foldedConcreteFullQFViewAccepts coord system inst f A view)
          (validQHGoodCandidates (F := F) (m := m) coord system inst f δ)
          (foldedConcreteCandidatePlaneLocalBad coord system inst f A view))
      ≤ 3 * δ := by
  classical
  exact
    paperBadEvent_prob_le_three_delta_of_validQHGoodCandidates_sharedView
      (F := F) (m := m) coord system inst f A hf hm hδ_pos hδ_le_one
      hfield_power hDir view
      (fun i _hi R hR _hmatch hdisagree =>
        foldedConcreteCandidateQFViewDisagrees_planeMismatch_of_queryPlaneSupport
          (F := F) (m := m) (Rand := Constraint → F) coord
          (QuadraticConstraintQueries.initialVerifier (F := F) (system := system))
          inst A i view R (hQuerySupport R hR) hdisagree)

end QuadraticConstraintGoodCandidates

end

end Hadamard
end PCP.DHK
