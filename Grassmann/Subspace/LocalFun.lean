import Grassmann.Graph.PseudorandomSet

/-!
# Ambient conventions and restriction of local linear functions

This file fixes the basic conventions of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a
Proof of the 2-to-1 Games Conjecture?*.

The paper works throughout with an `n`-dimensional vector space `X` over `F₂` and with
*local linear functions*: for a subspace `L ⊆ X` a linear map `f : L → F₂`.  The operation used
in every section is restriction `f|_{L'}` along an inclusion `L' ⊆ L`, together with the
restriction `g|_L` of a global linear function `g : X → F₂`.

This file defines those two operations and their algebra.  The ambient module `V` plays the
role of the paper's `X`, and the Grassmannian `Gr(X,ℓ)` is `Grassmann.GrVertex ell V`.

## Main definitions

* `Grassmann.LocalFun L` — a linear function `L → F₂`, the paper's assignment alphabet.
* `Grassmann.resLE` — restriction `f|_{L'}` along `L' ≤ L`.
* `Grassmann.globalRes` — restriction `g|_L` of a global linear function.
* `Grassmann.VertexFun L` — a local linear function on the subspace of a Grassmann vertex `L`.
-/

noncomputable section

namespace Grassmann

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-- A local linear function on a subspace, i.e. an element of the paper's alphabet
`Σ = {0,1}^{dim L}` viewed as the linear functions `L → F₂`. -/
abbrev LocalFun (L : Submodule F2 V) : Type u := L →ₗ[F2] F2

/-- Restriction `f|_{L'}` of a local linear function along an inclusion `L' ≤ L`. -/
def resLE {L' L : Submodule F2 V} (h : L' ≤ L) (f : LocalFun L) : LocalFun L' :=
  f.comp (Submodule.inclusion h)

@[simp] theorem resLE_apply {L' L : Submodule F2 V} (h : L' ≤ L) (f : LocalFun L)
    (x : L') : resLE h f x = f ⟨(x : V), h x.2⟩ :=
  rfl

@[simp] theorem resLE_rfl {L : Submodule F2 V} (f : LocalFun L) :
    resLE (le_refl L) f = f := by
  ext x
  simp

theorem resLE_trans {L'' L' L : Submodule F2 V} (h₁ : L'' ≤ L') (h₂ : L' ≤ L)
    (f : LocalFun L) : resLE h₁ (resLE h₂ f) = resLE (h₁.trans h₂) f := by
  ext x
  simp

/-- Restriction is linear in the function being restricted. -/
@[simp] theorem resLE_add {L' L : Submodule F2 V} (h : L' ≤ L) (f g : LocalFun L) :
    resLE h (f + g) = resLE h f + resLE h g := by
  ext x
  simp

@[simp] theorem resLE_zero {L' L : Submodule F2 V} (h : L' ≤ L) :
    resLE h (0 : LocalFun L) = 0 := by
  ext x
  simp

/-- Restriction `g|_L` of a global linear function `g : V → F₂` to a subspace. -/
def globalRes (g : V →ₗ[F2] F2) (L : Submodule F2 V) : LocalFun L :=
  g.comp L.subtype

@[simp] theorem globalRes_apply (g : V →ₗ[F2] F2) (L : Submodule F2 V) (x : L) :
    globalRes g L x = g (x : V) :=
  rfl

/-- Restricting a global function and then restricting further is restricting directly. -/
@[simp] theorem resLE_globalRes {L' L : Submodule F2 V} (h : L' ≤ L) (g : V →ₗ[F2] F2) :
    resLE h (globalRes g L) = globalRes g L' := by
  ext x
  simp

@[simp] theorem globalRes_add (g g' : V →ₗ[F2] F2) (L : Submodule F2 V) :
    globalRes (g + g') L = globalRes g L + globalRes g' L := by
  ext x
  simp

@[simp] theorem globalRes_zero (L : Submodule F2 V) :
    globalRes (0 : V →ₗ[F2] F2) L = 0 := by
  ext x
  simp

/-! ## Grassmann vertices

The paper's `Gr(X,ℓ)` is `GrVertex ell V`; a vertex is coerced to its underlying subspace.
This section also provides the finiteness instances for local and global linear functions.
-/

variable {ell : ℕ}

/-- A local linear function on the subspace underlying a Grassmann vertex. -/
abbrev VertexFun (L : GrVertex ell V) : Type u := LocalFun (L : Submodule F2 V)

/-- Linear functions on a finite-dimensional `F₂`-space form a finite type. -/
instance instFintypeLocalFun [Finite V] (L : Submodule F2 V) : Fintype (LocalFun L) := by
  classical
  have : Finite (LocalFun L) :=
    Finite.of_injective (fun f : LocalFun L => (f : L → F2))
      (fun f g h => by ext x; exact congrFun h x)
  exact Fintype.ofFinite _

/-- Global linear functionals on a finite `F₂`-space form a finite type.  This lets the dual space
serve as the ambient module of a Grassmannian, as in the sunflower corollary of DKKMS (on distinct
subspaces of codimension `r`). -/
instance instFiniteDual [Finite V] : Finite (V →ₗ[F2] F2) :=
  Finite.of_injective (fun f : V →ₗ[F2] F2 => (f : V → F2))
    (fun f g h => by ext x; exact congrFun h x)

end Grassmann
