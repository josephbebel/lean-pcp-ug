import Grassmann.EKL.Laplacian.Averaging
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace

/-!
# The dual averaging operator `𝓔_{W'}`

This file proves Lemma 3.25 of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions
on spaces of linear maps* (EKL): for a codimension-one subspace `W' = ker φ` of `W`,
`𝓔_{W'} f = ∑_{X : ker X + W' = W} q^{-rank X} f̂(X) u_X` (`dualHyperplaneAverage_eq_fourier_sum`).
The operator `𝓔_{W'}` is the operator `𝓔_φ` on the dual map space `L(W*, V*)`, transported along
`A ↦ A*`. -/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance finiteDualV : Finite (Module.Dual K V) :=
  Finite.of_injective (fun φ : Module.Dual K V => (φ : V → K)) DFunLike.coe_injective
local instance finiteDualW : Finite (Module.Dual K W) :=
  Finite.of_injective (fun φ : Module.Dual K W => (φ : W → K)) DFunLike.coe_injective
local instance fintypeDualV : Fintype (Module.Dual K V) := Fintype.ofFinite _
local instance fintypeDualW : Fintype (Module.Dual K W) := Fintype.ofFinite _
local instance finiteMapVW : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun A : V →ₗ[K] W => (A : V → W)) DFunLike.coe_injective
local instance fintypeMapVW : Fintype (V →ₗ[K] W) := Fintype.ofFinite _

/-- The linear equivalence `A ↦ A*` between `L(V, W)` and `L(W*, V*)` (finite dimensions). -/
def dualMapEquiv : (V →ₗ[K] W) ≃ₗ[K]
    (Module.Dual K W →ₗ[K] Module.Dual K V) where
  toFun := LinearMap.dualMap
  invFun := fun g =>
    (Module.evalEquiv K W).symm.toLinearMap.comp
      (g.dualMap.comp (Module.evalEquiv K V).toLinearMap)
  left_inv := by
    intro A
    apply LinearMap.ext
    intro x
    apply (Module.evalEquiv K W).injective
    apply LinearMap.ext
    intro φ
    simp [LinearMap.dualMap_apply]
  right_inv := by
    intro g
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    simp [LinearMap.dualMap_apply]
  map_add' := by
    intro A B
    ext φ x
    simp
  map_smul' := by
    intro c A
    ext φ x
    simp

/-- The function `f*` on `L(W*, V*)` given by `f*(A*) = f(A)`. -/
def dualStar (f : (V →ₗ[K] W) → ℂ)
    (g : Module.Dual K W →ₗ[K] Module.Dual K V) : ℂ :=
  f ((dualMapEquiv (K := K) (V := V) (W := W)).symm g)

/-- The operator `𝓔_{W'}` of EKL §3, for `W' = ker φ`: the hyperplane average `𝓔_φ` of `f*` on
`L(W*, V*)`, evaluated at `A*`. By `dualHyperplaneAverage_eq_fourier_sum` it depends on `φ` only
through `ker φ`. -/
def dualHyperplaneAverage (φ : Module.Dual K W)
    (f : (V →ₗ[K] W) → ℂ) (A : V →ₗ[K] W) : ℂ :=
  hyperplaneAverage (K := K) (V := Module.Dual K W) (W := Module.Dual K V)
    (v := φ) (dualStar f) (dualMapEquiv A)

lemma dual_frequency_incidence
    (φ : Module.Dual K W) (hφ : φ ≠ 0)
    (W' : Submodule K W) (hker : LinearMap.ker φ = W')
    (X : W →ₗ[K] V) :
    φ ∉ LinearMap.range (dualMapEquiv (V := W) (W := V) X) ↔
      LinearMap.ker X ⊔ W' = ⊤ := by
  subst W'
  have hmem : φ ∈ LinearMap.range (dualMapEquiv (V := W) (W := V) X) ↔
      LinearMap.ker X ≤ LinearMap.ker φ := by
    change φ ∈ LinearMap.range X.dualMap ↔ _
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    constructor
    · intro h
      intro x hx
      exact (Submodule.mem_dualAnnihilator φ).1 h x hx
    · intro h
      apply (Submodule.mem_dualAnnihilator φ).2
      intro x hx
      exact h hx
  rw [not_congr hmem]
  change ¬ LinearMap.ker X ≤ LinearMap.ker φ ↔ _
  constructor
  · intro hnot
    have hlt : LinearMap.ker φ < LinearMap.ker X ⊔ LinearMap.ker φ := by
      apply lt_of_le_of_ne le_sup_right
      intro heq
      apply hnot
      exact (heq ▸ le_sup_left)
    have hdimlt := Submodule.finrank_lt_finrank_of_lt hlt
    have hle := Submodule.finrank_le (LinearMap.ker X ⊔ LinearMap.ker φ)
    have hφdim := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
    apply Submodule.eq_top_of_finrank_eq
    omega
  · intro htop hle
    have hk : LinearMap.ker φ = ⊤ := by
      rw [sup_eq_right.mpr (show LinearMap.ker X ≤ LinearMap.ker φ from hle)] at htop
      exact htop
    apply hφ
    exact LinearMap.ker_eq_top.mp hk

lemma trace_dual_comp_dual
    (X : W →ₗ[K] V) (A : V →ₗ[K] W) :
    (LinearMap.trace K (Module.Dual K W))
        ((dualMapEquiv (V := W) (W := V) X).comp
          (dualMapEquiv (V := V) (W := W) A)) =
      (LinearMap.trace K V) (X.comp A) := by
  change (LinearMap.trace K (Module.Dual K W))
      (X.dualMap.comp A.dualMap) = _
  rw [LinearMap.dualMap_comp_dualMap]
  have htrace (T : W →ₗ[K] W) :
      (LinearMap.trace K (Module.Dual K W)) T.dualMap =
        (LinearMap.trace K W) T := by
    let b := Module.finBasis K W
    rw [LinearMap.trace_eq_matrix_trace K b.dualBasis,
      LinearMap.trace_eq_matrix_trace K b]
    change Matrix.trace
        (LinearMap.toMatrix b.dualBasis b.dualBasis (Module.Dual.transpose T)) = _
    rw [LinearMap.toMatrix_transpose, Matrix.trace_transpose]
  rw [htrace]
  exact LinearMap.trace_comp_comm' X A

lemma traceChar_dualMap
    (ψ : AddChar K ℂ) (X : W →ₗ[K] V) (A : V →ₗ[K] W) :
    traceChar ψ (dualMapEquiv (V := W) (W := V) X)
        (dualMapEquiv (V := V) (W := W) A) = traceChar ψ X A := by
  exact congrArg ψ (trace_dual_comp_dual X A)

lemma semanticCoeff_dualStar
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ)
    (X : W →ₗ[K] V) :
    semanticCoeff ψ hψ (dualStar f) (dualMapEquiv X) =
      semanticCoeff ψ hψ f X := by
  rw [semanticCoeff_eq_normalized_average,
    semanticCoeff_eq_normalized_average]
  let e := dualMapEquiv (K := K) (V := W) (W := V)
  let eA := dualMapEquiv (K := K) (V := V) (W := W)
  rw [show (∑ A' : Module.Dual K W →ₗ[K] Module.Dual K V,
      dualStar f A' * star (traceChar ψ (e X) A')) =
      ∑ A : V →ₗ[K] W,
        dualStar f (eA A) *
          star (traceChar ψ (e X)
          (eA A)) by
    rw [← eA.sum_comp]
    rfl]
  simp [dualStar, e, eA, traceChar_dualMap]
  rw [show Fintype.card (Module.Dual K W →ₗ[K] Module.Dual K V) =
      Fintype.card (V →ₗ[K] W) by
    exact Fintype.card_congr eA.toEquiv.symm]

/-- **EKL Lemma 3.25**: for `φ ≠ 0` with `ker φ = W'`,
`𝓔_{W'} f = ∑_{X : ker X ⊔ W' = ⊤} q^{-rank X} f̂(X) u_X`. -/
theorem dualHyperplaneAverage_eq_fourier_sum
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (φ : Module.Dual K W) (hφ : φ ≠ 0)
    (W' : Submodule K W) (hker : LinearMap.ker φ = W')
    (f : (V →ₗ[K] W) → ℂ) (A : V →ₗ[K] W) :
    dualHyperplaneAverage φ f A =
      ∑ X : W →ₗ[K] V,
        (if LinearMap.ker X ⊔ W' = ⊤ then
          ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range X))⁻¹
        else 0) * (semanticCoeff ψ hψ f X * traceChar ψ X A) := by
  classical
  unfold dualHyperplaneAverage
  rw [hyperplaneAverage_eq_fourier_sum_filtered
    (K := K) (V := Module.Dual K W) (W := Module.Dual K V)
    ψ hψ hφ (dualStar f) (dualMapEquiv A)]
  rw [Finset.sum_filter]
  let e := dualMapEquiv (K := K) (V := W) (W := V)
  rw [show
      (∑ a : Module.Dual K V →ₗ[K] Module.Dual K W,
        if φ ∉ LinearMap.range a then
          ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range a))⁻¹ *
            (semanticCoeff ψ hψ (dualStar f) a *
              traceChar ψ a (dualMapEquiv A))
        else 0) =
      ∑ X : W →ₗ[K] V,
        if φ ∉ LinearMap.range (e X) then
          ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range (e X)))⁻¹ *
            (semanticCoeff ψ hψ (dualStar f) (e X) *
              traceChar ψ (e X) (dualMapEquiv A))
        else 0 by
    rw [← e.sum_comp]
    rfl]
  dsimp only [e]
  simp_rw [dual_frequency_incidence φ hφ W' hker,
    semanticCoeff_dualStar ψ hψ f,
    traceChar_dualMap]
  have hrank (X : W →ₗ[K] V) :
      Module.finrank K
          (LinearMap.range (dualMapEquiv (V := W) (W := V) X)) =
        Module.finrank K (LinearMap.range X) := by
    exact LinearMap.finrank_range_dualMap_eq_finrank_range X
  simp_rw [hrank]
  apply Finset.sum_congr rfl
  intro X hX
  by_cases h : LinearMap.ker X ⊔ W' = ⊤ <;> simp [h]

end Grassmann.EKL
