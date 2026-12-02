import Grassmann.EKL.Derivative.Averaging

/-!
# Restriction-globalness on spaces of linear maps

The notion of `(d, ε)`-restriction global functions on `L(V, W)` from Ellis–Kindler–Lifshitz, *An
analogue of Bonami's lemma for functions on spaces of linear maps* (EKL, §7), stated for abstract
linear maps. `Grassmann.EKL.Semantic.MatrixBridge` relates it to the matrix model.
-/

noncomputable section

namespace Grassmann.EKL

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance semanticFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance semanticFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance semanticFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance semanticFiniteRestricted (P : Submodule K V) (Q : Submodule K W) :
    Finite ((V ⧸ P) →ₗ[K] Q) :=
  Finite.of_injective (fun f : (V ⧸ P) →ₗ[K] Q => (f : (V ⧸ P) → Q))
    DFunLike.coe_injective
local instance semanticFintypeRestricted (P : Submodule K V) (Q : Submodule K W) :
    Fintype ((V ⧸ P) →ₗ[K] Q) := Fintype.ofFinite _

/-- `f` is `(d, ε)`-restriction global (EKL §7): every restriction `f_{(P,Q)→T}` with
`dim P + codim Q ≤ d` has normalized squared `L²` norm at most `ε`. -/
def IsRestrictionGlobalSem (d : ℕ) (ε : ℝ)
    (f : (V →ₗ[K] W) → ℂ) : Prop :=
  ∀ (P : Submodule K V) (Q : Submodule K W) (T : V →ₗ[K] W),
    Module.finrank K P + (Module.finrank K W - Module.finrank K Q) ≤ d →
      l2NormSq (restrictFunction P Q T f) ≤ ε

end Grassmann.EKL
