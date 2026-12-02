import UniqueGames.GrassmannAgreement.Concrete.FiniteFunctionals
import UniqueGames.ConstantRegime.GrassmannAgreement.LowDensity.FinitePrimitives

/-!
# Grassmann zoom certificates

This file defines the zoom-in/zoom-out certificate surface suggested by the low-density notes.
It does not assume a Grassmann soundness theorem; it only records the finite objects and the
uniform mass of patches explained inside a zoom window.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement

/--
A zoom certificate consists of a bounded-dimensional zoom-in subspace `Q`, a bounded-codimension
zoom-out subspace `W`, and an ambient functional.
-/
structure GrassmannZoomCertificate
    (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] (R : ℕ) where
  Q : Submodule 𝔽 V
  W : Submodule 𝔽 V
  Q_le_W : Q ≤ W
  qdim_le : Module.finrank 𝔽 Q ≤ R
  wcodim_le : Module.finrank 𝔽 (V ⧸ W) ≤ R
  global : V →ₗ[𝔽] 𝔽

namespace GrassmannZoomCertificate
open UniqueGames.GrassmannAgreement

variable {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
variable {R k : ℕ}

/-- The `k`-patches lying in the zoom window `Q ⊆ P ⊆ W`. -/
def ZoomPatch (z : GrassmannZoomCertificate 𝔽 V R) (k : ℕ) : Type _ :=
  {P : GrassmannSubspace 𝔽 V k // z.Q ≤ (P : Submodule 𝔽 V) ∧
    (P : Submodule 𝔽 V) ≤ z.W}

namespace ZoomPatch

instance [Fintype (GrassmannSubspace 𝔽 V k)]
    (z : GrassmannZoomCertificate 𝔽 V R) : Fintype (z.ZoomPatch k) := by
  classical
  unfold GrassmannZoomCertificate.ZoomPatch
  infer_instance

/-- Coerce a zoom patch back to its ambient Grassmann patch. -/
def patch (z : GrassmannZoomCertificate 𝔽 V R) (P : z.ZoomPatch k) :
    GrassmannSubspace 𝔽 V k :=
  P.1

@[simp]
theorem patch_mem_left (z : GrassmannZoomCertificate 𝔽 V R) (P : z.ZoomPatch k) :
    z.Q ≤ (P.patch z : Submodule 𝔽 V) :=
  P.2.1

@[simp]
theorem patch_mem_right (z : GrassmannZoomCertificate 𝔽 V R) (P : z.ZoomPatch k) :
    (P.patch z : Submodule 𝔽 V) ≤ z.W :=
  P.2.2

end ZoomPatch

/-- A patch assignment is explained on a zoom patch by the certificate's global functional. -/
def ZoomPatchExplained
    (z : GrassmannZoomCertificate 𝔽 V R)
    (f : ∀ P : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V P)
    (P : z.ZoomPatch k) : Prop :=
  f P.1 = GrassmannFunctional.globalRestrict z.global P.1

instance instDecidablePredZoomPatchExplained
    (z : GrassmannZoomCertificate 𝔽 V R)
    (f : ∀ P : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V P)
    [∀ P : GrassmannSubspace 𝔽 V k, DecidableEq (GrassmannFunctional 𝔽 V P)] :
    DecidablePred (z.ZoomPatchExplained f) := by
  intro P
  unfold ZoomPatchExplained
  infer_instance

/-- Uniform explained mass inside a zoom window. -/
def zoomExplainedMass
    (z : GrassmannZoomCertificate 𝔽 V R)
    [Fintype (z.ZoomPatch k)]
    (f : ∀ P : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V P)
    [∀ P : GrassmannSubspace 𝔽 V k, DecidableEq (GrassmannFunctional 𝔽 V P)] : ℝ :=
  Probability.avg fun P : z.ZoomPatch k =>
    if z.ZoomPatchExplained f P then (1 : ℝ) else 0

theorem zoomExplainedMass_nonneg
    (z : GrassmannZoomCertificate 𝔽 V R)
    [Fintype (z.ZoomPatch k)] [Nonempty (z.ZoomPatch k)]
    (f : ∀ P : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V P)
    [∀ P : GrassmannSubspace 𝔽 V k, DecidableEq (GrassmannFunctional 𝔽 V P)] :
    0 ≤ z.zoomExplainedMass f := by
  unfold zoomExplainedMass
  exact finiteAvg_indicator_nonneg (z.ZoomPatchExplained f)

theorem zoomExplainedMass_le_one
    (z : GrassmannZoomCertificate 𝔽 V R)
    [Fintype (z.ZoomPatch k)] [Nonempty (z.ZoomPatch k)]
    (f : ∀ P : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V P)
    [∀ P : GrassmannSubspace 𝔽 V k, DecidableEq (GrassmannFunctional 𝔽 V P)] :
    z.zoomExplainedMass f ≤ 1 := by
  unfold zoomExplainedMass
  exact finiteAvg_indicator_le_one (z.ZoomPatchExplained f)

end GrassmannZoomCertificate

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
