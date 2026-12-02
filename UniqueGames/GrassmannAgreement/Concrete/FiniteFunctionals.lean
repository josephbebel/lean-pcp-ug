import UniqueGames.GrassmannAgreement.Concrete.Incidence

/-!
# Finiteness of spaces of linear functionals

Over a finite domain and a finite codomain, linear maps form a finite type (a subtype of the
function space).  This file records that instance and its specializations to global functionals
`V →ₗ[𝔽] 𝔽`, to the local functionals `GrassmannFunctional` on Grassmann subspaces, and to
`GrassmannAdjacentPair`.
-/

namespace UniqueGames
section

noncomputable section

namespace GrassmannAgreement

section LinearMaps

variable (𝔽 V W : Type*) [Semiring 𝔽]
variable [AddCommMonoid V] [Module 𝔽 V] [AddCommMonoid W] [Module 𝔽 W]

/-- Linear maps between finite types are finite, by forgetting to ordinary functions. -/
noncomputable instance instFintypeLinearMapOfFintype [Fintype V] [Fintype W] :
    Fintype (V →ₗ[𝔽] W) := by
  classical
  exact Fintype.ofInjective
    (fun f : V →ₗ[𝔽] W => (f : V → W))
    (fun f g h => by
      ext x
      exact congr_fun h x)

end LinearMaps

section GrassmannFunctionals

variable (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- Global linear functionals on a finite ambient vector space form a finite type. -/
noncomputable instance instFintypeGlobalFunctionalOfFintype [Fintype V] [Fintype 𝔽] :
    Fintype (V →ₗ[𝔽] 𝔽) := by
  infer_instance

/-- Local Grassmann functionals are finite when the ambient space and field are finite. -/
noncomputable instance instFintypeGrassmannFunctionalOfFintype [Fintype V] [Fintype 𝔽]
    {k : ℕ} (S : GrassmannSubspace 𝔽 V k) :
    Fintype (GrassmannFunctional 𝔽 V S) := by
  classical
  letI : Fintype (S : Submodule 𝔽 V) := by infer_instance
  unfold GrassmannFunctional
  infer_instance

/--
Adjacent face pairs form a finite type when the two Grassmannians are finite: a pair is
determined by its three subspaces, the remaining fields being propositions.
-/
noncomputable instance instFintypeGrassmannAdjacentPairOfFintype {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)] :
    Fintype (GrassmannAdjacentPair 𝔽 V r k) := by
  classical
  refine Fintype.ofInjective
    (fun a : GrassmannAdjacentPair 𝔽 V r k => (a.left, a.right, a.span))
    ?_
  intro a b h
  cases a
  cases b
  simp at h
  rcases h with ⟨rfl, rfl, rfl⟩
  congr

end GrassmannFunctionals

end GrassmannAgreement

end

end
end UniqueGames
