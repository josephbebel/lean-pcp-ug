import UniqueGames.ConstantRegime.MixedGrassmann.LeftAtlas.PullbackF2
import UniqueGames.GrassmannAgreement.DualEvalF2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Left pullback-atlas relation completeness

This file formalizes the support-completeness condition for the left
pullback-atlas diagnostic route.  For a fixed left vertex, the observed
pullback patch dual images form a finite atlas in the left dual label space.
The direct-sum map sends one vector in each observed dual image to their ambient sum.  Positive
support edges of a staged left sampler generate overlap relations.  If these sampled overlap
relations generate the kernel of the direct-sum map, then exact agreement on the positive support
glues to one ambient left label.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAtlasRelations : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAtlasRelations : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- Every element of an `F₂`-module is self-inverse additively. -/
theorem f2Module_add_self_eq_zero {V : Type*} [AddCommMonoid V] [Module F2 V]
    (x : V) : x + x = 0 := by
  calc
    x + x = (1 : F2) • x + (1 : F2) • x := by simp
    _ = ((1 : F2) + (1 : F2)) • x := by rw [add_smul]
    _ = (0 : F2) • x := by
      have h : (1 : F2) + 1 = 0 := by decide
      rw [h]
    _ = 0 := by simp

/-- Ambient left dual label space. -/
abbrev LeftAtlasAmbient (G : AffineProjectionOuter 2 D) :=
  Module.Dual F2 (AffineLabelSpace 2 G.a)

/-- Finite product model for the direct sum of observed left patch dual images at `u`. -/
abbrev leftAtlasDirectSum (u : G.U) :=
  ∀ p : LeftObservationPatch (G := G) (r := r) u,
    (leftObsDualImage (G := G) (r := r) u p :
      Submodule F2 (LeftAtlasAmbient G))

/-- The direct-sum-to-ambient map, `(x_p)_p ↦ ∑ p, x_p`. -/
def leftAtlasDirectSumToAmbient
    (u : G.U) [Fintype (LeftObservationPatch (G := G) (r := r) u)] :
    leftAtlasDirectSum (G := G) (r := r) u →ₗ[F2] LeftAtlasAmbient G where
  toFun z := ∑ p : LeftObservationPatch (G := G) (r := r) u, (z p : LeftAtlasAmbient G)
  map_add' z w := by
    simp [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c z := by
    simp [Pi.smul_apply, Finset.smul_sum]

/-- A direct-sum vector supported at one observed patch. -/
def leftAtlasSingle
    (u : G.U) (p : LeftObservationPatch (G := G) (r := r) u)
    (x : (leftObsDualImage (G := G) (r := r) u p :
      Submodule F2 (LeftAtlasAmbient G))) :
    leftAtlasDirectSum (G := G) (r := r) u :=
  fun q =>
    if h : q = p then
      by
        subst h
        exact x
    else 0

@[simp]
theorem leftAtlasSingle_apply_self
    (u : G.U) (p : LeftObservationPatch (G := G) (r := r) u)
    (x : (leftObsDualImage (G := G) (r := r) u p :
      Submodule F2 (LeftAtlasAmbient G))) :
    leftAtlasSingle (G := G) (r := r) u p x p = x := by
  simp [leftAtlasSingle]

theorem leftAtlasSingle_apply_ne
    (u : G.U) {p q : LeftObservationPatch (G := G) (r := r) u}
    (hpq : q ≠ p)
    (x : (leftObsDualImage (G := G) (r := r) u p :
      Submodule F2 (LeftAtlasAmbient G))) :
    leftAtlasSingle (G := G) (r := r) u p x q = 0 := by
  simp [leftAtlasSingle, hpq]

/-- A single-coordinate vector maps to its ambient value. -/
theorem leftAtlasDirectSumToAmbient_single
    (u : G.U) [Fintype (LeftObservationPatch (G := G) (r := r) u)]
    (p : LeftObservationPatch (G := G) (r := r) u)
    (x : (leftObsDualImage (G := G) (r := r) u p :
      Submodule F2 (LeftAtlasAmbient G))) :
    leftAtlasDirectSumToAmbient (G := G) (r := r) u
        (leftAtlasSingle (G := G) (r := r) u p x) =
      (x : LeftAtlasAmbient G) := by
  classical
  change
    (∑ q : LeftObservationPatch (G := G) (r := r) u,
        ((leftAtlasSingle (G := G) (r := r) u p x q :
          (leftObsDualImage (G := G) (r := r) u q :
            Submodule F2 (LeftAtlasAmbient G))) : LeftAtlasAmbient G)) =
      (x : LeftAtlasAmbient G)
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _hq hq
    have hne : q ≠ p := fun h => hq h
    simp [leftAtlasSingle_apply_ne (G := G) (r := r) u hne x]
  · intro hp
    simp at hp

/-- The direct-sum functional induced by a decoded assignment on observed left patches. -/
def leftAtlasAssignmentFunctional
    (u : G.U)
    (decoded : LeftInterStagedSampler.LeftPullbackObservationAssignment (G := G) (r := r) u) :
    leftAtlasDirectSum (G := G) (r := r) u →ₗ[F2] F2 where
  toFun z :=
    ∑ p : LeftObservationPatch (G := G) (r := r) u,
      leftObsFunctional (G := G) (r := r) u decoded p (z p)
  map_add' z w := by
    simp [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply, map_smul]
    exact (Finset.smul_sum (s := Finset.univ)
      (f := fun p : LeftObservationPatch (G := G) (r := r) u =>
        leftObsFunctional (G := G) (r := r) u decoded p (z p)) (r := c)).symm

/-- The assignment functional on a single-coordinate vector. -/
theorem leftAtlasAssignmentFunctional_single
    (u : G.U) [Fintype (LeftObservationPatch (G := G) (r := r) u)]
    (decoded : LeftInterStagedSampler.LeftPullbackObservationAssignment (G := G) (r := r) u)
    (p : LeftObservationPatch (G := G) (r := r) u)
    (x : (leftObsDualImage (G := G) (r := r) u p :
      Submodule F2 (LeftAtlasAmbient G))) :
    leftAtlasAssignmentFunctional (G := G) (r := r) u decoded
        (leftAtlasSingle (G := G) (r := r) u p x) =
      leftObsFunctional (G := G) (r := r) u decoded p x := by
  classical
  unfold leftAtlasAssignmentFunctional
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _hq hq
    have hne : q ≠ p := fun h => hq h
    simp [leftAtlasSingle_apply_ne (G := G) (r := r) u hne x]
  · intro hp
    simp at hp

/-- The overlap subspace for the two endpoints of a staged key. -/
abbrev leftAtlasKeyOverlap
    {u : G.U} (S : LeftInterStagedSampler (G := G) (r := r) u) (key : S.Key) :=
  (leftObsDualImage (G := G) (r := r) u (S.p₁ key) :
      Submodule F2 (LeftAtlasAmbient G)) ⊓
    (leftObsDualImage (G := G) (r := r) u (S.p₂ key) :
      Submodule F2 (LeftAtlasAmbient G))

/-- The direct-sum overlap relation attached to one staged key and one vector in the overlap. -/
def leftAtlasOverlapRelationVector
    {u : G.U} (S : LeftInterStagedSampler (G := G) (r := r) u)
    (key : S.Key) (x : leftAtlasKeyOverlap (G := G) (r := r) S key) :
    leftAtlasDirectSum (G := G) (r := r) u :=
  leftAtlasSingle (G := G) (r := r) u (S.p₁ key) ⟨x.1, x.2.1⟩ +
    leftAtlasSingle (G := G) (r := r) u (S.p₂ key) ⟨x.1, x.2.2⟩

/-- Every overlap-relation vector maps to zero in the ambient space. -/
theorem leftAtlasDirectSumToAmbient_overlapRelationVector
    {u : G.U} [Fintype (LeftObservationPatch (G := G) (r := r) u)]
    (S : LeftInterStagedSampler (G := G) (r := r) u)
    (key : S.Key) (x : leftAtlasKeyOverlap (G := G) (r := r) S key) :
    leftAtlasDirectSumToAmbient (G := G) (r := r) u
        (leftAtlasOverlapRelationVector (G := G) (r := r) S key x) = 0 := by
  classical
  unfold leftAtlasOverlapRelationVector
  rw [map_add, leftAtlasDirectSumToAmbient_single, leftAtlasDirectSumToAmbient_single]
  exact f2Module_add_self_eq_zero x.1

/-- The assignment functional on one overlap-relation vector. -/
theorem leftAtlasAssignmentFunctional_overlapRelationVector
    {u : G.U} [Fintype (LeftObservationPatch (G := G) (r := r) u)]
    (S : LeftInterStagedSampler (G := G) (r := r) u)
    (decoded : LeftInterStagedSampler.LeftPullbackObservationAssignment (G := G) (r := r) u)
    (key : S.Key) (x : leftAtlasKeyOverlap (G := G) (r := r) S key) :
    leftAtlasAssignmentFunctional (G := G) (r := r) u decoded
        (leftAtlasOverlapRelationVector (G := G) (r := r) S key x) =
      leftObsFunctional (G := G) (r := r) u decoded (S.p₁ key) ⟨x.1, x.2.1⟩ +
        leftObsFunctional (G := G) (r := r) u decoded (S.p₂ key) ⟨x.1, x.2.2⟩ := by
  classical
  unfold leftAtlasOverlapRelationVector
  rw [map_add, leftAtlasAssignmentFunctional_single, leftAtlasAssignmentFunctional_single]

/-- The subspace spanned by overlap relations from positive-weight staged support edges. -/
def leftAtlasSupportOverlapRelationSubspace
    {u : G.U} (S : LeftInterStagedSampler (G := G) (r := r) u) :
    Submodule F2 (leftAtlasDirectSum (G := G) (r := r) u) :=
  Submodule.span F2
    (Set.range
      (fun data :
          (Σ key : {key : S.Key // 0 < S.keyWeight key},
            leftAtlasKeyOverlap (G := G) (r := r) S key.1) =>
        leftAtlasOverlapRelationVector (G := G) (r := r) S data.1.1 data.2))

/-- Sampled overlap relations are contained in the kernel of the direct-sum-to-ambient map. -/
theorem leftAtlasSupportOverlapRelationSubspace_le_kernel
    {u : G.U} [Fintype (LeftObservationPatch (G := G) (r := r) u)]
    (S : LeftInterStagedSampler (G := G) (r := r) u) :
    leftAtlasSupportOverlapRelationSubspace (G := G) (r := r) S ≤
      LinearMap.ker (leftAtlasDirectSumToAmbient (G := G) (r := r) u) := by
  classical
  unfold leftAtlasSupportOverlapRelationSubspace
  apply Submodule.span_le.mpr
  intro z hz
  rcases hz with ⟨data, rfl⟩
  rcases data with ⟨⟨key, _hpos⟩, x⟩
  exact LinearMap.mem_ker.mpr
    (leftAtlasDirectSumToAmbient_overlapRelationVector (G := G) (r := r) S key x)

/-- Relation-completeness of the positive support of a staged left atlas sampler. -/
structure AtlasSupportRelationComplete
    {u : G.U} [Fintype (LeftObservationPatch (G := G) (r := r) u)]
    (S : LeftInterStagedSampler (G := G) (r := r) u) : Prop where
  kernel_le_supportRelations :
    LinearMap.ker (leftAtlasDirectSumToAmbient (G := G) (r := r) u) ≤
      leftAtlasSupportOverlapRelationSubspace (G := G) (r := r) S

namespace LeftInterStagedSampler

/--
Positive-support agreement makes the assignment functional vanish on the sampled overlap
relation span.
-/
theorem supportOverlapRelationSubspace_le_assignmentKernel
    {u : G.U} [Fintype (LeftObservationPatch (G := G) (r := r) u)]
    (S : LeftInterStagedSampler (G := G) (r := r) u)
    (decoded : LeftPullbackObservationAssignment (G := G) (r := r) u)
    (hSupport : ∀ key : S.Key, 0 < S.keyWeight key →
      leftInterPairAgree decoded (S.toInterPair key)) :
    leftAtlasSupportOverlapRelationSubspace (G := G) (r := r) S ≤
      LinearMap.ker (leftAtlasAssignmentFunctional (G := G) (r := r) u decoded) := by
  classical
  unfold leftAtlasSupportOverlapRelationSubspace
  apply Submodule.span_le.mpr
  intro z hz
  rcases hz with ⟨data, rfl⟩
  rcases data with ⟨⟨key, hpos⟩, x⟩
  have hagree :
      leftObsFunctional (G := G) (r := r) u decoded (S.p₁ key) ⟨x.1, x.2.1⟩ =
        leftObsFunctional (G := G) (r := r) u decoded (S.p₂ key) ⟨x.1, x.2.2⟩ := by
    convert hSupport key hpos x.1 x.2.1 x.2.2 using 1
    · exact congrArg (leftObsFunctional (G := G) (r := r) u decoded (S.p₁ key))
        (Subtype.ext rfl)
    · exact congrArg (leftObsFunctional (G := G) (r := r) u decoded (S.p₂ key))
        (Subtype.ext rfl)
  change
    leftAtlasAssignmentFunctional (G := G) (r := r) u decoded
        (leftAtlasOverlapRelationVector (G := G) (r := r) S key x) = 0
  rw [
    leftAtlasAssignmentFunctional_overlapRelationVector (G := G) (r := r) S decoded key x,
    hagree]
  exact f2Module_add_self_eq_zero _

/--
Relation-complete support implies exact atlas detection.  This is the algebraic gluing theorem:
local decoded functionals that agree on every positive support overlap factor through the ambient
dual label space and therefore are all hit by one left label.
-/
theorem supportDetectsAtlasAgreement_of_relationComplete
    {u : G.U} [Fintype (LeftObservationPatch (G := G) (r := r) u)]
    [FiniteDimensional F2 (AffineLabelSpace 2 G.a)]
    (S : LeftInterStagedSampler (G := G) (r := r) u)
    (hrel : AtlasSupportRelationComplete (G := G) (r := r) S) :
    S.SupportDetectsAtlasAgreement := by
  classical
  let : Module F2 F2 := Semiring.toModule
  intro decoded hSupport
  let Φ := leftAtlasDirectSumToAmbient (G := G) (r := r) u
  let Ψ := leftAtlasAssignmentFunctional (G := G) (r := r) u decoded
  have hsupport_le_ker :
      leftAtlasSupportOverlapRelationSubspace (G := G) (r := r) S ≤
        LinearMap.ker Ψ := by
    simpa [Ψ] using
      S.supportOverlapRelationSubspace_le_assignmentKernel decoded hSupport
  have hker_le_ker : LinearMap.ker Φ ≤ LinearMap.ker Ψ := by
    exact le_trans hrel.kernel_le_supportRelations hsupport_le_ker
  let Frange : Module.Dual F2 (LinearMap.range Φ) :=
    ((LinearMap.ker Φ).liftQ Ψ hker_le_ker).comp
      (Φ.quotKerEquivRange.symm.toLinearMap)
  let Fglobal : Module.Dual F2 (LeftAtlasAmbient G) :=
    Subspace.dualLift (LinearMap.range Φ) Frange
  have hFglobal_of_sum :
      ∀ z : leftAtlasDirectSum (G := G) (r := r) u,
        Fglobal (Φ z) = Ψ z := by
    intro z
    have hz_mem : Φ z ∈ LinearMap.range Φ := ⟨z, rfl⟩
    calc
      Fglobal (Φ z) = Frange ⟨Φ z, hz_mem⟩ := by
        exact Subspace.dualLift_of_mem hz_mem
      _ = Ψ z := by
        unfold Frange
        rw [LinearMap.comp_apply]
        change ((LinearMap.ker Φ).liftQ Ψ hker_le_ker)
          (Φ.quotKerEquivRange.symm ⟨Φ z, hz_mem⟩) = Ψ z
        rw [LinearMap.quotKerEquivRange_symm_apply_image]
        rw [← LinearMap.comp_apply]
        rw [Submodule.liftQ_mkQ]
  rcases
      GrassmannAgreement.dual_dual_eval_surjective_finiteDimensional
        F2 (AffineLabelSpace 2 G.a) Fglobal with
    ⟨lam, hlam⟩
  refine ⟨lam, ?_⟩
  intro p
  apply ((p.1.leftPatch).eval_iff_observationFunctionalF2_eq_globalRestrict
    (decoded p) lam).2
  ext x
  let x' : ↥(leftObsDualImage (G := G) (r := r) u p).carrier :=
    ⟨x, by simp [leftObsDualImage]⟩
  have hx' : x' = x := by
    apply Subtype.ext
    rfl
  have hsingle := hFglobal_of_sum
    (leftAtlasSingle (G := G) (r := r) u p x')
  change
    Fglobal
        (leftAtlasDirectSumToAmbient (G := G) (r := r) u
          (leftAtlasSingle (G := G) (r := r) u p x')) =
      leftAtlasAssignmentFunctional (G := G) (r := r) u decoded
        (leftAtlasSingle (G := G) (r := r) u p x') at hsingle
  rw [leftAtlasDirectSumToAmbient_single, leftAtlasAssignmentFunctional_single] at hsingle
  rw [hx'] at hsingle
  have hsingle_x :
      leftObsFunctional (G := G) (r := r) u decoded p x =
        Fglobal (x : LeftAtlasAmbient G) := by
    exact hsingle.symm
  calc
    leftObsFunctional (G := G) (r := r) u decoded p x
        = Fglobal (x : LeftAtlasAmbient G) := hsingle_x
    _ = (x : LeftAtlasAmbient G) lam := hlam (x : LeftAtlasAmbient G)
    _ =
        GrassmannAgreement.GrassmannFunctional.globalRestrict
          (GrassmannAgreement.dualEvalLinearF2 lam)
          (leftObsDualImage (G := G) (r := r) u p) x := by
        rfl

end LeftInterStagedSampler

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
