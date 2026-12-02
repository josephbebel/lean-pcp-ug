import UniqueGames.ConstantRegime.GrassmannAgreement.LowDensity.Zoom
import UniqueGames.ConstantRegime.GrassmannAgreement.AdjacentPairCover

/-!
# Zoom certificates and ambient patch mass

This file records the finite-probability obstruction from the low-density notes: a zoom window
`Q ⊆ P ⊆ W` may explain many patches inside the zoom, while still having small mass among all
ambient `k`-patches.  The first reusable form is the subset bound: if `x ∈ Q`, every patch in the
zoom window contains `x`, so the ambient zoom-window mass is bounded by the fixed-vector
containment mass.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
namespace GrassmannZoomCertificate
open UniqueGames.GrassmannAgreement

variable {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
variable {R k : ℕ}

/-- Ambient predicate for the `k`-patches lying in the zoom window `Q ⊆ P ⊆ W`. -/
def ZoomWindowPatch (z : GrassmannZoomCertificate 𝔽 V R)
    (P : GrassmannSubspace 𝔽 V k) : Prop :=
  z.Q ≤ (P : Submodule 𝔽 V) ∧ (P : Submodule 𝔽 V) ≤ z.W

instance instDecidablePredZoomWindowPatch
    (z : GrassmannZoomCertificate 𝔽 V R) :
    DecidablePred (fun P : GrassmannSubspace 𝔽 V k => z.ZoomWindowPatch P) := by
  classical
  intro P
  unfold ZoomWindowPatch
  infer_instance

/-- Ambient predicate for patches containing a fixed vector. -/
def PatchContainsVector (x : V) (P : GrassmannSubspace 𝔽 V k) : Prop :=
  x ∈ (P : Submodule 𝔽 V)

instance instDecidablePredPatchContainsVector (x : V) :
    DecidablePred (fun P : GrassmannSubspace 𝔽 V k => PatchContainsVector x P) := by
  classical
  intro P
  unfold PatchContainsVector
  infer_instance

/-- A subtype-level zoom patch satisfies the ambient zoom-window predicate. -/
theorem zoomPatch_patch_mem_window
    (z : GrassmannZoomCertificate 𝔽 V R) (P : z.ZoomPatch k) :
    z.ZoomWindowPatch (P.patch z) :=
  P.2

/-- Every ambient zoom-window patch contains every vector of the zoom-in subspace. -/
theorem zoomWindowPatch_containsVector_of_mem_Q
    (z : GrassmannZoomCertificate 𝔽 V R)
    {P : GrassmannSubspace 𝔽 V k} {x : V} (hx : x ∈ z.Q)
    (hP : z.ZoomWindowPatch P) :
    PatchContainsVector x P :=
  hP.1 hx

/-- Uniform ambient mass of the `k`-patches in a zoom window. -/
def zoomWindowPatchMass
    (z : GrassmannZoomCertificate 𝔽 V R)
    [Fintype (GrassmannSubspace 𝔽 V k)] : ℝ :=
  finitePredicateMass (fun P : GrassmannSubspace 𝔽 V k => z.ZoomWindowPatch P)

/-- Uniform ambient mass of the `k`-patches containing a fixed vector. -/
def fixedVectorContainmentMass
    (x : V) [Fintype (GrassmannSubspace 𝔽 V k)] : ℝ :=
  finitePredicateMass (fun P : GrassmannSubspace 𝔽 V k => PatchContainsVector x P)

/--
The ambient mass of one zoom window is bounded by the ambient mass of patches containing any
fixed vector from the zoom-in subspace.
-/
theorem zoomWindowPatchMass_le_fixedVectorContainmentMass
    (z : GrassmannZoomCertificate 𝔽 V R)
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    {x : V} (hx : x ∈ z.Q) :
    z.zoomWindowPatchMass (k := k) ≤
      fixedVectorContainmentMass (𝔽 := 𝔽) (V := V) (k := k) x := by
  unfold zoomWindowPatchMass fixedVectorContainmentMass
  apply finitePredicateMass_mono
  intro P hP
  exact z.zoomWindowPatch_containsVector_of_mem_Q hx hP

/--
Ambient predicate saying that a patch lies in the zoom window and is explained there by the
certificate's global functional.
-/
def ZoomExplainedAmbientPatch
    (z : GrassmannZoomCertificate 𝔽 V R)
    (f : ∀ P : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V P)
    (P : GrassmannSubspace 𝔽 V k) : Prop :=
  z.ZoomWindowPatch P ∧ f P = GrassmannFunctional.globalRestrict z.global P

instance instDecidablePredZoomExplainedAmbientPatch
    (z : GrassmannZoomCertificate 𝔽 V R)
    (f : ∀ P : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V P)
    [∀ P : GrassmannSubspace 𝔽 V k, DecidableEq (GrassmannFunctional 𝔽 V P)] :
    DecidablePred (fun P : GrassmannSubspace 𝔽 V k => z.ZoomExplainedAmbientPatch f P) := by
  classical
  intro P
  unfold ZoomExplainedAmbientPatch ZoomWindowPatch
  infer_instance

/-- Uniform ambient mass of patches explained by a zoom certificate. -/
def zoomExplainedAmbientPatchMass
    (z : GrassmannZoomCertificate 𝔽 V R)
    [Fintype (GrassmannSubspace 𝔽 V k)]
    (f : ∀ P : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V P)
    [∀ P : GrassmannSubspace 𝔽 V k, DecidableEq (GrassmannFunctional 𝔽 V P)] : ℝ :=
  finitePredicateMass (fun P : GrassmannSubspace 𝔽 V k => z.ZoomExplainedAmbientPatch f P)

/-- A patch explained by one zoom certificate is, in particular, in that zoom window. -/
theorem zoomExplainedAmbientPatchMass_le_zoomWindowPatchMass
    (z : GrassmannZoomCertificate 𝔽 V R)
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    (f : ∀ P : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V P)
    [∀ P : GrassmannSubspace 𝔽 V k, DecidableEq (GrassmannFunctional 𝔽 V P)] :
    z.zoomExplainedAmbientPatchMass f ≤ z.zoomWindowPatchMass (k := k) := by
  unfold zoomExplainedAmbientPatchMass zoomWindowPatchMass
  apply finitePredicateMass_mono
  intro P hP
  exact hP.1

/--
Consequently, the ambient mass explained by one zoom certificate is bounded by the mass of
patches containing any vector from the zoom-in subspace.
-/
theorem zoomExplainedAmbientPatchMass_le_fixedVectorContainmentMass_of_mem_Q
    (z : GrassmannZoomCertificate 𝔽 V R)
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    (f : ∀ P : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V P)
    [∀ P : GrassmannSubspace 𝔽 V k, DecidableEq (GrassmannFunctional 𝔽 V P)]
    {x : V} (hx : x ∈ z.Q) :
    z.zoomExplainedAmbientPatchMass f ≤
      fixedVectorContainmentMass (𝔽 := 𝔽) (V := V) (k := k) x := by
  exact le_trans (z.zoomExplainedAmbientPatchMass_le_zoomWindowPatchMass f)
    (z.zoomWindowPatchMass_le_fixedVectorContainmentMass hx)

end GrassmannZoomCertificate
end GrassmannAgreement

end

end UniqueGames.ConstantRegime
