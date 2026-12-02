import PCP.MRLowDegree.SpacePoint.Subspace

/-!
# Finiteness of the subspaces queried by the subspace-vs-point test

The subspace oracle in the composed proof table of
`PCP.MRLowDegree.SpacePoint.DinurComposition.Verifier` is indexed by the subspace
`SpacePointSubspace K F m` a sample lands on, rather than by the random sample itself.  This
file provides `Fintype` instances for `SpacePointSubspace K F m` (the subspaces
`spacePointSpanOfVectors z y₁ y₂` of `ManifoldAmbient F m = Fin m → F`) and for the carrier of
each such subspace, so that the index type `Σ S, S.1` is a `Fintype`.

Over a finite field, the submodules of `Fin m → F` are finite in number, since a submodule is
determined by its carrier set; `SpacePointSubspace K F m` is a subtype of this finite type.  No
decidability of the defining existence predicate is needed.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m : ℕ}

/-- The submodules of the ambient space `ManifoldAmbient F m` form a finite set, since a submodule
is determined by its underlying carrier (`SetLike.coe_injective`) and there are only finitely many
subsets of a finite ambient space. -/
instance instFiniteSubmoduleManifoldAmbient [Finite F] :
    Finite (Submodule F (ManifoldAmbient F m)) :=
  Finite.of_injective
    (fun S : Submodule F (ManifoldAmbient F m) => (S : Set (ManifoldAmbient F m)))
    SetLike.coe_injective

/-- `Fintype` version of `instFiniteSubmoduleManifoldAmbient`, for `F` a `Fintype`. -/
instance instFintypeSubmoduleManifoldAmbient [Fintype F] :
    Fintype (Submodule F (ManifoldAmbient F m)) :=
  Fintype.ofFinite _

/-- The subspaces `SpacePointSubspace K F m` form a finite type: they are a subtype of the
finite type `Submodule F (ManifoldAmbient F m)`. -/
instance instFiniteSpacePointSubspace [Finite F] :
    Finite (SpacePointSubspace K F m) :=
  Subtype.finite

/-- `Fintype` version of `instFiniteSpacePointSubspace`, via `Fintype.ofFinite`. -/
instance instFintypeSpacePointSubspace [Fintype F] :
    Fintype (SpacePointSubspace K F m) :=
  Fintype.ofFinite _

/-- Each individual subspace's own carrier `S.1` is finite, since it is a subtype of the finite
ambient space `ManifoldAmbient F m`. -/
instance instFiniteCoeSpacePointSubspace [Finite F] (S : SpacePointSubspace K F m) :
    Finite (S.1) :=
  Subtype.finite

/-- `Fintype` version of `instFiniteCoeSpacePointSubspace`, needed to form
`Σ S : SpacePointSubspace K F m, S.1` as a `Fintype` (via mathlib's `Sigma.instFintype`, which
needs a `Fintype` base and a `Fintype` on every fiber, but no `DecidableEq` on the base). -/
instance instFintypeCoeSpacePointSubspace [Fintype F] (S : SpacePointSubspace K F m) :
    Fintype (S.1) :=
  Fintype.ofFinite _

end

end
end PCP.MRLowDegree
