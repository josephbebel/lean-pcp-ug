import Grassmann.EKL.Laplacian.DualFormula
import Grassmann.EKL.Laplacian.Restriction

/-!
# Combinatorial form of the Laplacian on homogeneous functions (W side)

The combinatorial interpretation of the Laplacian in §7 of Ellis–Kindler–Lifshitz, *An analogue of
Bonami's lemma for functions on spaces of linear maps* (EKL), for a codimension-one subspace
`W' = ker φ` of `W`: on the level-`i` part `f^{=i}` (`semanticLevel`),
`L_{W'} f^{=i} = f^{=i} - q^i 𝓔_{W'} f^{=i}`, where `𝓔_{W'}` is the dual hyperplane average
`dualHyperplaneAverage` (`laplacianW_semanticLevel`).
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance homogeneousDualFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance homogeneousDualFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance homogeneousDualFiniteFrequency : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance homogeneousDualFintypeFrequency : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance homogeneousDualFintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _

/-- For a codimension-one subspace `W' = ker φ`, `ker X ⊔ W' = ⊤` exactly when `ker X ≰ W'`. -/
lemma sup_top_iff_not_le_ker
    (φ : Module.Dual K W) (hφ : φ ≠ 0)
    (W' : Submodule K W) (hker : LinearMap.ker φ = W')
    (X : W →ₗ[K] V) :
    LinearMap.ker X ⊔ W' = ⊤ ↔ ¬ LinearMap.ker X ≤ W' := by
  subst W'
  constructor
  · intro htop hle
    apply hφ
    apply LinearMap.ker_eq_top.mp
    rw [sup_eq_right.mpr hle] at htop
    exact htop
  · intro hnot
    have hlt : LinearMap.ker φ < LinearMap.ker X ⊔ LinearMap.ker φ := by
      apply lt_of_le_of_ne le_sup_right
      intro heq
      apply hnot
      exact heq ▸ le_sup_left
    have hdimlt := Submodule.finrank_lt_finrank_of_lt hlt
    have hle := Submodule.finrank_le (LinearMap.ker X ⊔ LinearMap.ker φ)
    have hφdim := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
    apply Submodule.eq_top_of_finrank_eq
    omega

/-- EKL §7, W side: for `φ ≠ 0` with `ker φ = W'`,
`L_{W'} f^{=i} = f^{=i} - q^i 𝓔_{W'} f^{=i}`. -/
theorem laplacianW_semanticLevel
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (φ : Module.Dual K W) (hφ : φ ≠ 0)
    (W' : Submodule K W) (hker : LinearMap.ker φ = W')
    (i : ℕ) (f : (V →ₗ[K] W) → ℂ) :
    laplacianW ψ hψ W' (semanticLevel ψ hψ i f) =
      (fun A => semanticLevel ψ hψ i f A -
        ((Nat.card K : ℂ) ^ i) *
          dualHyperplaneAverage φ (semanticLevel ψ hψ i f) A) := by
  classical
  have hcoeff (X : W →ₗ[K] V) :
      semanticCoeff ψ hψ (semanticLevel ψ hψ i f) X =
        if Module.finrank K (LinearMap.range X) = i then
          semanticCoeff ψ hψ f X else 0 :=
    semanticCoeff_semanticLevel ψ hψ f i X
  have hq : (Nat.card K : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  have hWtop : W' ≠ (⊤ : Submodule K W) := by
    intro htop
    apply hφ
    apply LinearMap.ker_eq_top.mp
    rw [hker, htop]
  funext A
  simp only [laplacianW, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [dualHyperplaneAverage_eq_fourier_sum
    (K := K) (V := V) (W := W) ψ hψ φ hφ W' hker
    (semanticLevel ψ hψ i f) A]
  have hlevel : semanticLevel ψ hψ i f A =
      ∑ X ∈ Finset.univ.filter
        (fun X : W →ₗ[K] V => Module.finrank K (LinearMap.range X) = i),
        semanticCoeff ψ hψ f X * traceChar ψ X A := rfl
  rw [hlevel]
  simp_rw [hcoeff]
  simp_rw [Finset.sum_filter]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro X hX
  by_cases hiX : Module.finrank K (LinearMap.range X) = i
  · by_cases hkerX : LinearMap.ker X ≤ W'
    · have hsup : ¬ LinearMap.ker X ⊔ W' = ⊤ := by
        intro htop
        exact ((sup_top_iff_not_le_ker φ hφ W' hker X).mp htop) hkerX
      simp [hiX, hkerX, hsup, hWtop, hq]
    · have hsup : LinearMap.ker X ⊔ W' = ⊤ :=
        (sup_top_iff_not_le_ker φ hφ W' hker X).mpr hkerX
      simp [hiX, hkerX, hsup, hq]
  · simp [hiX]

end Grassmann.EKL
