import Grassmann.EKL.Laplacian.Averaging
import Grassmann.EKL.Laplacian.Restriction

/-!
# Combinatorial form of the Laplacian on homogeneous functions (V side)

The combinatorial interpretation of the Laplacian in §7 of Ellis–Kindler–Lifshitz, *An analogue of
Bonami's lemma for functions on spaces of linear maps* (EKL), for a one-dimensional subspace
`U = span {v}` of `V`: on the level-`i` part `f^{=i}` (`semanticLevel`),
`L_U f^{=i} = f^{=i} - q^i 𝓔_v f^{=i}`, where `𝓔_v` is the hyperplane average `hyperplaneAverage`
(`laplacianV_semanticLevel`). The proof compares the Fourier formulas of the two operators.
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance homogeneousFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance homogeneousFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance homogeneousFiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance homogeneousFintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance homogeneousFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _

/-- EKL §7, V side: for `v ≠ 0`, `L_{span v} f^{=i} = f^{=i} - q^i 𝓔_v f^{=i}`. -/
theorem laplacianV_semanticLevel
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {v : V} (hv : v ≠ 0)
    (i : ℕ) (f : (V →ₗ[K] W) → ℂ) :
    laplacianV ψ hψ (Submodule.span K ({v} : Set V))
        (semanticLevel ψ hψ i f) =
      (fun A => semanticLevel ψ hψ i f A -
        ((Nat.card K : ℂ) ^ i) *
          hyperplaneAverage (v := v) (semanticLevel ψ hψ i f) A) := by
  classical
  have hcoeff (X : W →ₗ[K] V) :
      semanticCoeff ψ hψ (semanticLevel ψ hψ i f) X =
        if Module.finrank K (LinearMap.range X) = i then
          semanticCoeff ψ hψ f X else 0 :=
    semanticCoeff_semanticLevel ψ hψ f i X
  have hq : (Nat.card K : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  funext A
  simp only [laplacianV, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hyperplaneAverage_eq_fourier_sum_filtered ψ hψ hv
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
  · by_cases hvX : v ∈ LinearMap.range X
    · have hspan : Submodule.span K ({v} : Set V) ≤ LinearMap.range X :=
        Submodule.span_le.mpr (by simpa using hvX)
      simp [hiX, hvX, hspan]
    · have hspan : ¬ Submodule.span K ({v} : Set V) ≤ LinearMap.range X := by
        intro h
        apply hvX
        exact h (Submodule.subset_span (by simp))
      simp [hiX, hvX, hspan]
  · simp [hiX]

end Grassmann.EKL
