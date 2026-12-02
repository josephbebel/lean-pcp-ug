import UniqueGames.DKKMS.AgreementTest.Assignment

/-!
# DKKMS Section 3: the agreement test is `2`-to-`2`

The second opening observation about the Grassmann agreement test in Section 3 of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*:

> for any assignment for `L₁`, which is a linear function `f₁ : L₁ → F₂`, let `f' = f₁|_{L'}`
> be its restriction to `L' = L₁ ∩ L₂` [...] Since this determines `f₂` on a subspace of
> codimension `1`, there are exactly two possible values for `f₂` that cause the test to
> accept.

The content is a fibre count for the restriction map on dual spaces: restricting linear
functions along a codimension-`1` inclusion is surjective with a one-dimensional kernel, so
every fibre has exactly `|F₂|¹ = 2` elements (`card_fiber_resLE`, `card_accepted_two`).

Counts are stated in `Nat.card`, which takes no `Fintype` instance and therefore matches on
subtype structure alone.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Grassmann Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]

section Fiber

variable {L' L : Submodule F2 V}

/-- Restriction of local linear functions, as a linear map.  It is the dual map of the
inclusion `L' ↪ L`. -/
def resMap (h : L' ≤ L) : LocalFun L →ₗ[F2] LocalFun L' :=
  (Submodule.inclusion h).dualMap

@[simp] theorem resMap_apply (h : L' ≤ L) (f : LocalFun L) : resMap h f = resLE h f :=
  rfl

/-- Restriction along an inclusion of subspaces is surjective: every linear function on a
subspace extends. -/
theorem resMap_surjective (h : L' ≤ L) : Function.Surjective (resMap h) :=
  LinearMap.dualMap_surjective_of_injective (Submodule.inclusion_injective h)

variable [Finite V]

/-- Each fibre of the restriction map is in bijection with its kernel (the fibre is a coset of
the kernel). -/
def fiberEquivKer (h : L' ≤ L) (u : LocalFun L') :
    LinearMap.ker (resMap h) ≃ {f : LocalFun L // resLE h f = u} := by
  classical
  let f₀ : LocalFun L := (resMap_surjective h u).choose
  have hf₀ : resMap h f₀ = u := (resMap_surjective h u).choose_spec
  exact
    { toFun := fun k => ⟨f₀ + (k : LocalFun L), by
        have hk : resMap h (k : LocalFun L) = 0 := LinearMap.mem_ker.1 k.2
        have : resMap h (f₀ + (k : LocalFun L)) = u := by
          rw [map_add, hf₀, hk, add_zero]
        simpa using this⟩
      invFun := fun f => ⟨(f : LocalFun L) - f₀, by
        have hf : resMap h (f : LocalFun L) = u := by simpa using f.2
        rw [LinearMap.mem_ker, map_sub, hf, hf₀, sub_self]⟩
      left_inv := by
        intro k
        apply Subtype.ext
        simp
      right_inv := by
        intro f
        apply Subtype.ext
        simp }

/-- The kernel of restriction along a codimension-`1` inclusion is one-dimensional. -/
theorem finrank_ker_resMap (h : L' ≤ L)
    (hdim : Module.finrank F2 L = Module.finrank F2 L' + 1) :
    Module.finrank F2 (LinearMap.ker (resMap h)) = 1 := by
  classical
  have hrank := LinearMap.finrank_range_add_finrank_ker (resMap h)
  have hrangetop : LinearMap.range (resMap h) = ⊤ :=
    LinearMap.range_eq_top.2 (resMap_surjective h)
  rw [hrangetop, finrank_top] at hrank
  have hdual' : Module.finrank F2 (LocalFun L') = Module.finrank F2 L' :=
    Subspace.dual_finrank_eq
  have hdual : Module.finrank F2 (LocalFun L) = Module.finrank F2 L :=
    Subspace.dual_finrank_eq
  rw [hdual', hdual, hdim] at hrank
  omega

/-- **The test is `2`-to-`2`.**  Once the value of a table on `L'` is fixed, exactly two linear
functions on a one-step larger space `L` restrict to it. -/
theorem card_fiber_resLE (h : L' ≤ L)
    (hdim : Module.finrank F2 L = Module.finrank F2 L' + 1) (u : LocalFun L') :
    Nat.card {f : LocalFun L // resLE h f = u} = 2 := by
  classical
  rw [← Nat.card_congr (fiberEquivKer h u)]
  have hcard : Nat.card (LinearMap.ker (resMap h)) =
      Nat.card F2 ^ Module.finrank F2 (LinearMap.ker (resMap h)) := by
    let : Fintype (LinearMap.ker (resMap h)) :=
      Fintype.ofFinite (LinearMap.ker (resMap h))
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank
      (K := F2) (V := LinearMap.ker (resMap h))
  rw [hcard, finrank_ker_resMap h hdim, pow_one]
  simp [Nat.card_eq_fintype_card]

end Fiber

/-! ## The `2`-to-`2` property of the test constraints

Specialized to the test's own geometry: `L₁, L₂ ∈ Gr(X,ℓ)` meet in dimension `ℓ-1`, and the
constraint on the edge `(L₁, L₂)` accepts, for each assignment to `L₁`, exactly two
assignments to `L₂`.
-/

variable [Finite V] {ell : ℕ}

/-- Exactly two linear functions on `L₂` are accepted against a given one on `L₁`, when the two
`ℓ`-spaces meet in dimension `ℓ-1`. -/
theorem card_accepted_two (L₁ L₂ : GrVertex ell V)
    (hmeet : Module.finrank F2
        (((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) : Submodule F2 V)) + 1 = ell)
    (f₁ : VertexFun L₁)
    (h₁ : ((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) : Submodule F2 V) ≤
      (L₁ : Submodule F2 V))
    (h₂ : ((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) : Submodule F2 V) ≤
      (L₂ : Submodule F2 V)) :
    Nat.card {f₂ : VertexFun L₂ // resLE h₂ f₂ = resLE h₁ f₁} = 2 :=
  card_fiber_resLE h₂ (by rw [L₂.2]; omega) _

end UniqueGames.DKKMS
