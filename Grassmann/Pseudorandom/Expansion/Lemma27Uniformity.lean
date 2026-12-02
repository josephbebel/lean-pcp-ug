import Mathlib.LinearAlgebra.Basis.Basic
import Grassmann.Graph.NeighborChart
import Grassmann.Graph.StarSet

/-!
# The `H`-step is the Grassmann sampler

Lemma 2.7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), rests on one distributional claim:

> Conditioned on `y ∉ L`, the subspace `L' = Span(x₁ + b₁y, …, x_ℓ + b_ℓ y)` is
> `ℓ`-dimensional, and for `b ≠ 0` its distribution is uniform over all
> `ℓ`-dimensional subspaces meeting `L` in dimension `ℓ - 1`.

This file proves it (`sum_rankOneStep_eq_sum_adjacent`). An independent tuple `x` is a basis of
`L = Span x`, so a coefficient vector `b : Fin ℓ → F₂` is a functional `β` on `L`
(`betaOfTuple`), and the `H`-step `x_i ↦ x_i + b_i y` spans the chart neighbour
`grNeighborSubmodule L β y`. Uniformity then follows from `sum_hyperplane_point_eq`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-- An independent tuple is a basis of its span. -/
def tupleBasis {x : HVertex (Fin ell) V} (hx : IndepTuple x) :
    Module.Basis (Fin ell) F2 (spanTuple x) :=
  Module.Basis.span hx

@[simp] theorem coe_tupleBasis_apply {x : HVertex (Fin ell) V} (hx : IndepTuple x) (i : Fin ell) :
    ((tupleBasis hx i : spanTuple x) : V) = x i :=
  Module.Basis.coe_span_apply hx i

/-- The functional on `Span x` whose coordinates in the basis `x` are `b`; it identifies a
coefficient vector of the `H`-step with a functional of the Grassmann neighbour chart. -/
def betaOfTuple {x : HVertex (Fin ell) V} (hx : IndepTuple x) (b : Fin ell → F2) :
    (spanTuple x) →ₗ[F2] F2 :=
  (tupleBasis hx).constr F2 b

@[simp] theorem betaOfTuple_apply_basis {x : HVertex (Fin ell) V} (hx : IndepTuple x)
    (b : Fin ell → F2) (i : Fin ell) :
    betaOfTuple hx b (tupleBasis hx i) = b i :=
  Module.Basis.constr_basis (tupleBasis hx) F2 b i

/-- The chart map of `betaOfTuple hx b`, read on the basis `x`, is exactly the `H`-step. -/
theorem grNeighborMap_comp_tupleBasis {x : HVertex (Fin ell) V} (hx : IndepTuple x) (y : V)
    (b : Fin ell → F2) :
    (grNeighborMap (spanTuple x) (betaOfTuple hx b) y) ∘ (tupleBasis hx) =
      rankOneStep x y b := by
  funext i
  simp [rankOneStep]

/-- The `H`-step spans the chart neighbour: `Span (rankOneStep x y b)` is
`grNeighborSubmodule (Span x) (betaOfTuple hx b) y`. -/
theorem spanTuple_rankOneStep_eq_grNeighborSubmodule {x : HVertex (Fin ell) V}
    (hx : IndepTuple x) (y : V) (b : Fin ell → F2) :
    spanTuple (rankOneStep x y b) =
      grNeighborSubmodule (spanTuple x) (betaOfTuple hx b) y := by
  rw [grNeighborSubmodule, LinearMap.range_eq_map, ← (tupleBasis hx).span_eq,
    Submodule.map_span, ← Set.range_comp, grNeighborMap_comp_tupleBasis]
  rfl

/-- A step in a direction outside the span keeps the tuple independent. -/
theorem indepTuple_rankOneStep {x : HVertex (Fin ell) V} (hx : IndepTuple x) {y : V}
    (hy : y ∉ spanTuple x) (b : Fin ell → F2) : IndepTuple (rankOneStep x y b) := by
  have hker : LinearMap.ker (grNeighborMap (spanTuple x) (betaOfTuple hx b) y) = ⊥ :=
    LinearMap.ker_eq_bot.2 (injective_grNeighborMap (betaOfTuple hx b) hy)
  have h := (tupleBasis hx).linearIndependent.map'
    (grNeighborMap (spanTuple x) (betaOfTuple hx b) y) hker
  rwa [grNeighborMap_comp_tupleBasis] at h

/-- Coefficient vectors and functionals correspond bijectively. -/
theorem betaOfTuple_bijective {x : HVertex (Fin ell) V} (hx : IndepTuple x) :
    Function.Bijective (betaOfTuple hx) :=
  ((tupleBasis hx).constr (M' := F2) F2).bijective

/-- A coefficient vector is zero exactly when the corresponding functional is zero, so nonzero `b`
correspond to Grassmann edges and `b = 0` to self-loops. -/
theorem betaOfTuple_eq_zero_iff {x : HVertex (Fin ell) V} (hx : IndepTuple x)
    (b : Fin ell → F2) : betaOfTuple hx b = 0 ↔ b = 0 := by
  constructor
  · intro h
    refine (betaOfTuple_bijective hx).injective ?_
    rw [h, betaOfTuple, map_zero]
  · rintro rfl
    rw [betaOfTuple, map_zero]

open Boolean
open Classical in
/-- The uniformity claim of Lemma 2.7 of TR18-006: for `0 < ell` and an independent tuple `x`,
summing a weight `g` of the new span over nonzero coefficient vectors `b` and directions `y` outside
`L = Span x` gives `2 ^ (ell - 1)` times the sum of `g` over the Grassmann neighbours of `L`. Hence
the `H`-step conditioned on `b ≠ 0`, `y ∉ L` is a uniform Grassmann edge. -/
theorem sum_rankOneStep_eq_sum_adjacent [Fintype V] [DecidableEq V] (hell : 0 < ell)
    {x : HVertex (Fin ell) V} (hx : IndepTuple x) (g : Submodule F2 V → ℝ) :
    ∑ b : Fin ell → F2, ∑ y : V,
        (if b ≠ 0 ∧ y ∉ spanTuple x then g (spanTuple (rankOneStep x y b)) else 0) =
      (2 : ℝ) ^ (ell - 1) *
        ∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent (grVertexOfIndep hx)),
          g (L' : Submodule F2 V) := by
  have key : ∀ (b : Fin ell → F2) (y : V),
      (if b ≠ 0 ∧ y ∉ spanTuple x then g (spanTuple (rankOneStep x y b)) else 0) =
        (if betaOfTuple hx b ≠ 0 ∧ y ∉ spanTuple x then
          g (grNeighborSubmodule (spanTuple x) (betaOfTuple hx b) y) else 0) := by
    intro b y
    refine if_congr (and_congr_left' ?_) ?_ rfl
    · exact (not_congr (betaOfTuple_eq_zero_iff hx b)).symm
    · rw [spanTuple_rankOneStep_eq_grNeighborSubmodule hx y b]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => key b y]
  rw [Fintype.sum_bijective (betaOfTuple hx) (betaOfTuple_bijective hx)
    (fun b => ∑ y : V, (if betaOfTuple hx b ≠ 0 ∧ y ∉ spanTuple x then
        g (grNeighborSubmodule (spanTuple x) (betaOfTuple hx b) y) else 0))
    (fun β => ∑ y : V, (if β ≠ 0 ∧ y ∉ spanTuple x then
        g (grNeighborSubmodule (spanTuple x) β y) else 0)) (fun b => rfl)]
  exact sum_hyperplane_point_eq hell (grVertexOfIndep hx) g

end Grassmann.Pseudorandom
