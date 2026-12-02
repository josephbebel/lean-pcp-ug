import PCP.MRLowDegree.SpacePoint.Randomization.Transport

/-!
# Finite support for sampled SpacePoint subspaces

The Appendix-B randomization uses the finite image of the SpacePoint sampler.
This file names that sampled support and the finite chart fibers over it.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable {m : ℕ}

/-- Finite support of SpacePoint subspaces reached by sampled manifold views. -/
def sampledSpacePointSubspaceSupport :
    Finset (SpacePointSubspace K F m) :=
  Finset.univ.image (spacePointSubspaceOfView (K := K) (F := F) (m := m))

/-- A SpacePoint subspace in the finite support reached by sampled views. -/
abbrev SampledSpacePointSubspace :=
  {S : SpacePointSubspace K F m //
    S ∈ sampledSpacePointSubspaceSupport (K := K) (F := F) (m := m)}

theorem mem_sampledSpacePointSubspaceSupport_iff
    (S : SpacePointSubspace K F m) :
    S ∈ sampledSpacePointSubspaceSupport (K := K) (F := F) (m := m) ↔
      ∃ view : ManifoldLDTView K F m,
        spacePointSubspaceOfView (K := K) (F := F) (m := m) view = S := by
  classical
  simp [sampledSpacePointSubspaceSupport]

/-- The subspace of every sampled view lies in the finite sampled support. -/
theorem spacePointSubspaceOfView_mem_sampledSupport
    (view : ManifoldLDTView K F m) :
    spacePointSubspaceOfView (K := K) (F := F) (m := m) view ∈
      sampledSpacePointSubspaceSupport (K := K) (F := F) (m := m) := by
  classical
  simp [sampledSpacePointSubspaceSupport]

/-- The subspace of every nonzero sample lies in the finite sampled support. -/
theorem spacePointSubspaceOfNonzeroView_mem_sampledSupport
    [Fintype Fˣ] (R : ManifoldLDTNonzeroSample K F m) :
    spacePointSubspaceOfView (K := K) (F := F) (m := m)
        (manifoldNonzeroView (K := K) (F := F) (m := m) R) ∈
      sampledSpacePointSubspaceSupport (K := K) (F := F) (m := m) :=
  spacePointSubspaceOfView_mem_sampledSupport
    (K := K) (F := F) (m := m)
    (manifoldNonzeroView (K := K) (F := F) (m := m) R)

/--
Finite fiber of independent chart representations of a sampled SpacePoint
subspace.  This is the natural finite choice space for Appendix B.
-/
abbrev SampledIndependentSpacePointChart
    (S : SampledSpacePointSubspace (K := K) (F := F) (m := m)) :=
  {view : ManifoldLDTView K F m //
    spacePointIndependent (K := K) (F := F) view.1 view.2.1 view.2.2 ∧
      spacePointSubspaceOfView (K := K) (F := F) (m := m) view = S.1}

instance (S : SampledSpacePointSubspace (K := K) (F := F) (m := m)) :
    Fintype (SampledIndependentSpacePointChart (K := K) (F := F) (m := m) S) := by
  classical
  infer_instance

/-- The `IndependentSpacePointChart` of `S` given by an element of its sampled chart fiber. -/
def SampledIndependentSpacePointChart.toChart
    (S : SampledSpacePointSubspace (K := K) (F := F) (m := m))
    (chart : SampledIndependentSpacePointChart (K := K) (F := F) (m := m) S) :
    IndependentSpacePointChart (K := K) (F := F) S.1 where
  z := chart.1.1
  y₁ := chart.1.2.1
  y₂ := chart.1.2.2
  independent := chart.2.1
  span_eq := (congrArg Subtype.val chart.2.2).symm

/-- Sampled manifold views restricted to independent SpacePoint representations. -/
abbrev IndependentManifoldLDTView :=
  {view : ManifoldLDTView K F m //
    spacePointIndependent (K := K) (F := F) view.1 view.2.1 view.2.2}

instance : Fintype (IndependentManifoldLDTView (K := K) (F := F) (m := m)) := by
  classical
  infer_instance

/-- The finite support of SpacePoint subspaces reached by independent sampled views. -/
def sampledIndependentSpacePointSubspaceSupport :
    Finset (SpacePointSubspace K F m) :=
  Finset.univ.image (fun view : IndependentManifoldLDTView (K := K) (F := F) (m := m) =>
    spacePointSubspaceOfView (K := K) (F := F) (m := m) view.1)

/-- A SpacePoint subspace in the finite support reached by independent sampled views. -/
abbrev SampledIndependentSpacePointSubspace :=
  {S : SpacePointSubspace K F m //
    S ∈ sampledIndependentSpacePointSubspaceSupport (K := K) (F := F) (m := m)}

theorem mem_sampledIndependentSpacePointSubspaceSupport_iff
    (S : SpacePointSubspace K F m) :
    S ∈ sampledIndependentSpacePointSubspaceSupport (K := K) (F := F) (m := m) ↔
      ∃ view : ManifoldLDTView K F m,
        spacePointIndependent (K := K) (F := F) view.1 view.2.1 view.2.2 ∧
          spacePointSubspaceOfView (K := K) (F := F) (m := m) view = S := by
  classical
  simp [sampledIndependentSpacePointSubspaceSupport]

/--
Every independently sampled SpacePoint subspace is also in the full sampled
support.  This is the inclusion used when independent chart fibers are
compared against the full nonzero sampler fibers.
-/
theorem mem_sampledSpacePointSubspaceSupport_of_mem_sampledIndependentSupport
    {S : SpacePointSubspace K F m}
    (hS :
      S ∈ sampledIndependentSpacePointSubspaceSupport
        (K := K) (F := F) (m := m)) :
    S ∈ sampledSpacePointSubspaceSupport (K := K) (F := F) (m := m) := by
  classical
  rcases (mem_sampledIndependentSpacePointSubspaceSupport_iff
    (K := K) (F := F) (m := m) S).1 hS with ⟨view, _hind, hview⟩
  rw [mem_sampledSpacePointSubspaceSupport_iff]
  exact ⟨view, hview⟩

/--
View an independently supported SpacePoint subspace as an element of the full
sampled support.
-/
def SampledIndependentSpacePointSubspace.toSampled
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    SampledSpacePointSubspace (K := K) (F := F) (m := m) :=
  ⟨S.1,
    mem_sampledSpacePointSubspaceSupport_of_mem_sampledIndependentSupport
      (K := K) (F := F) (m := m) S.2⟩

@[simp]
theorem SampledIndependentSpacePointSubspace.toSampled_val
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    S.toSampled (K := K) (F := F) (m := m) = ⟨S.1,
      mem_sampledSpacePointSubspaceSupport_of_mem_sampledIndependentSupport
        (K := K) (F := F) (m := m) S.2⟩ := rfl

@[simp]
theorem SampledIndependentSpacePointSubspace.toSampled_subspace
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    (S.toSampled (K := K) (F := F) (m := m)).1 = S.1 := rfl

/--
Chart fiber over an independently sampled SpacePoint subspace.  Unlike the
larger sampled support, every such fiber is nonempty by construction.
-/
abbrev SampledIndependentSpacePointChartFiber
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :=
  {view : IndependentManifoldLDTView (K := K) (F := F) (m := m) //
    spacePointSubspaceOfView (K := K) (F := F) (m := m) view.1 = S.1}

instance (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    Fintype (SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S) := by
  classical
  infer_instance

instance (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m)) :
    Nonempty (SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S) := by
  classical
  rcases (mem_sampledIndependentSpacePointSubspaceSupport_iff
    (K := K) (F := F) (m := m) S.1).1 S.2 with ⟨view, hind, hview⟩
  exact ⟨⟨⟨view, hind⟩, hview⟩⟩

/-- The `IndependentSpacePointChart` of `S` given by an element of its independent-support
chart fiber. -/
def SampledIndependentSpacePointChartFiber.toChart
    (S : SampledIndependentSpacePointSubspace (K := K) (F := F) (m := m))
    (chart : SampledIndependentSpacePointChartFiber (K := K) (F := F) (m := m) S) :
    IndependentSpacePointChart (K := K) (F := F) S.1 where
  z := chart.1.1.1
  y₁ := chart.1.1.2.1
  y₂ := chart.1.1.2.2
  independent := chart.1.2
  span_eq := (congrArg Subtype.val chart.2).symm

end

end
end PCP.MRLowDegree
