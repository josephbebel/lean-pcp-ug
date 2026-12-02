import Grassmann.EKL.Laplacian.Restriction

/-!
# The translation average of the hybrid derivative

For the hybrid derivative of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions on
spaces of linear maps* (EKL), averaging the squared `L²`-norm of `hybridDerivative ψ hψ V₁ W₁ T f`
over all affine shifts `T` gives the squared `L²`-norm of the Fourier projection
`hybridLaplacian ψ hψ V₁ W₁ f`, whose restriction is the hybrid derivative
(`hybridDerivative_l2NormSq_average`).
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance averagingFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance averagingFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance averagingFiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance averagingFintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance averagingFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance averagingFiniteRestricted (P : Submodule K V) (Q : Submodule K W) :
    Finite ((V ⧸ P) →ₗ[K] Q) :=
  Finite.of_injective (fun f : (V ⧸ P) →ₗ[K] Q => (f : (V ⧸ P) → Q)) DFunLike.coe_injective
local instance averagingFintypeRestricted (P : Submodule K V) (Q : Submodule K W) :
    Fintype ((V ⧸ P) →ₗ[K] Q) := Fintype.ofFinite _

/-- The squared `L²`-norm `𝔼ₓ |g x|²` of a complex function on a finite type, with respect to
the uniform measure. -/
def l2NormSq {α : Type*} [Fintype α] (g : α → ℂ) : ℝ :=
  (∑ x, ‖g x‖ ^ 2) / (Fintype.card α : ℝ)

lemma hybridDerivative_eq_restrict_hybridLaplacian
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (T : V →ₗ[K] W) (f : (V →ₗ[K] W) → ℂ) :
    hybridDerivative ψ hψ V₁ W₁ T f =
      restrictFunction V₁ W₁ T (hybridLaplacian ψ hψ V₁ W₁ f) := by
  funext A'
  simp only [hybridDerivative, hybridLaplacian, restrictFunction, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro X hX
  rw [traceChar_restriction]
  ring

lemma translation_sum_normSq
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (φ : (V →ₗ[K] W) → ℝ) :
    ∑ T : V →ₗ[K] W, ∑ A' : (V ⧸ V₁) →ₗ[K] W₁,
      φ (W₁.subtype.comp (A'.comp V₁.mkQ) + T) =
      (Fintype.card ((V ⧸ V₁) →ₗ[K] W₁) : ℝ) *
        ∑ A : V →ₗ[K] W, φ A := by
  rw [Finset.sum_comm]
  calc
    (∑ A' : (V ⧸ V₁) →ₗ[K] W₁, ∑ T : V →ₗ[K] W,
        φ (W₁.subtype.comp (A'.comp V₁.mkQ) + T)) =
      ∑ A' : (V ⧸ V₁) →ₗ[K] W₁, ∑ A : V →ₗ[K] W, φ A := by
        apply Finset.sum_congr rfl
        intro A' hA'
        simpa [add_comm] using
          (Equiv.sum_comp (Equiv.addRight (W₁.subtype.comp (A'.comp V₁.mkQ))) φ)
    _ = (Fintype.card ((V ⧸ V₁) →ₗ[K] W₁) : ℝ) * ∑ A : V →ₗ[K] W, φ A := by
      simp

/-- Averaging the squared norm of the hybrid derivative over all shifts `T` gives the squared
norm of the hybrid Laplacian. -/
theorem hybridDerivative_l2NormSq_average
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (f : (V →ₗ[K] W) → ℂ) :
    (∑ T : V →ₗ[K] W,
      l2NormSq (hybridDerivative ψ hψ V₁ W₁ T f)) /
        (Fintype.card (V →ₗ[K] W) : ℝ) =
      l2NormSq (hybridLaplacian ψ hψ V₁ W₁ f) := by
  classical
  let φ : (V →ₗ[K] W) → ℝ := fun A =>
    ‖hybridLaplacian ψ hψ V₁ W₁ f A‖ ^ 2
  have hderiv (T : V →ₗ[K] W) :
      l2NormSq (hybridDerivative ψ hψ V₁ W₁ T f) =
        (∑ A' : (V ⧸ V₁) →ₗ[K] W₁,
          φ (W₁.subtype.comp (A'.comp V₁.mkQ) + T)) /
          (Fintype.card ((V ⧸ V₁) →ₗ[K] W₁) : ℝ) := by
    unfold l2NormSq φ
    rw [hybridDerivative_eq_restrict_hybridLaplacian]
    rfl
  simp_rw [hderiv]
  rw [← Finset.sum_div]
  rw [translation_sum_normSq]
  unfold l2NormSq
  dsimp [φ]
  have hq : (Fintype.card ((V ⧸ V₁) →ₗ[K] W₁) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hfull : (Fintype.card (V →ₗ[K] W) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

end Grassmann.EKL
