import Grassmann.EKL.Semantic.CoeffProduct
import Grassmann.EKL.Laplacian.Restriction

/-!
# Support of the squared Laplacian in the F₂ bound

In the proof of Lemma 5.5 of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions on
spaces of linear maps* (EKL), the `𝓕₂` terms are controlled through the Fourier coefficients of
`(L_{V₁} L_{W₁} f)²`, where `L_{V₁} L_{W₁}` is the composite of the Laplacians `laplacianV` and
`laplacianW`. This file writes the coefficient of that square at `X` as a convolution of the
retained coefficients of `f` (`semanticCoeff_doubleLaplacian_square`) and shows that a nonzero
coefficient forces rank bounds on `V₁`, `W ⧸ W₁` and `X`
(`f2_support_of_doubleLaplacian_square_ne_zero`). -/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance f2FiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance f2FintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance f2FiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance f2FintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _

/-- The Fourier coefficient at `X` of `(L_{V₁} L_{W₁} f)²` is the convolution
`∑_Y ĝ(Y) ĝ(X - Y)`, where `ĝ(Y) = f̂(Y)` if `V₁ ≤ range Y` and `ker Y ≤ W₁`, and `ĝ(Y) = 0`
otherwise. -/
theorem semanticCoeff_doubleLaplacian_square
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (V₁ : Submodule K V)
    (W₁ : Submodule K W) (f : (V →ₗ[K] W) → ℂ) (X : W →ₗ[K] V) :
    semanticCoeff ψ hψ
        (fun A =>
          laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f) A *
            laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f) A) X =
      ∑ Y : W →ₗ[K] V,
        (if V₁ ≤ LinearMap.range Y ∧ LinearMap.ker Y ≤ W₁ then
            semanticCoeff ψ hψ f Y else 0) *
          (if V₁ ≤ LinearMap.range (X - Y) ∧
              LinearMap.ker (X - Y) ≤ W₁ then
            semanticCoeff ψ hψ f (X - Y) else 0) := by
  calc
    semanticCoeff ψ hψ
        (fun A =>
          laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f) A *
            laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f) A) X =
        ∑ Y : W →ₗ[K] V,
          semanticCoeff ψ hψ
              (laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f)) Y *
            semanticCoeff ψ hψ
              (laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f)) (X - Y) := by
      exact semanticCoeff_mul ψ hψ
        (laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f))
        (laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f)) X
    _ = _ := by
      apply Finset.sum_congr rfl
      intro Y hY
      rw [semanticCoeff_doubleLaplacian, semanticCoeff_doubleLaplacian]

lemma finrank_range_add_le_f2 (Y Z : W →ₗ[K] V) :
    Module.finrank K (LinearMap.range (Y + Z)) ≤
      Module.finrank K (LinearMap.range Y) + Module.finrank K (LinearMap.range Z) := by
  have hmono := Submodule.finrank_mono (LinearMap.range_add_le Y Z)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range Y) (LinearMap.range Z)
  have hsup : Module.finrank K ↥(LinearMap.range Y ⊔ LinearMap.range Z) ≤
      Module.finrank K (LinearMap.range Y) + Module.finrank K (LinearMap.range Z) := by
    rw [← hdim]
    exact Nat.le_add_right _ _
  exact hmono.trans hsup

lemma finrank_range_add_inter_f2 (Y Z X : W →ₗ[K] V)
    (hXZ : Y + Z = X) (P : Submodule K V)
    (hPY : P ≤ LinearMap.range Y) (hPZ : P ≤ LinearMap.range Z) :
    Module.finrank K (LinearMap.range X) + Module.finrank K P ≤
      Module.finrank K (LinearMap.range Y) + Module.finrank K (LinearMap.range Z) := by
  have hrange : LinearMap.range X ≤ LinearMap.range Y ⊔ LinearMap.range Z := by
    rw [← hXZ]
    exact LinearMap.range_add_le Y Z
  have hinter : P ≤ LinearMap.range Y ⊓ LinearMap.range Z := le_inf hPY hPZ
  have hmonoSup := Submodule.finrank_mono hrange
  have hmonoInf := Submodule.finrank_mono hinter
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range Y) (LinearMap.range Z)
  omega

lemma finrank_kernel_quotient_add_f2 (Y Z X : W →ₗ[K] V)
    (hXZ : Y + Z = X) (Q : Submodule K W)
    (hYQ : LinearMap.ker Y ≤ Q) (hZQ : LinearMap.ker Z ≤ Q) :
    Module.finrank K (LinearMap.range X) + Module.finrank K (W ⧸ Q) ≤
      Module.finrank K (LinearMap.range Y) + Module.finrank K (LinearMap.range Z) := by
  have hker : LinearMap.ker Y ⊓ LinearMap.ker Z ≤ LinearMap.ker X := by
    rw [← hXZ]
    intro w hw
    change (Y + Z) w = 0
    simp [LinearMap.mem_ker.mp hw.1, LinearMap.mem_ker.mp hw.2]
  have hsup : LinearMap.ker Y ⊔ LinearMap.ker Z ≤ Q := sup_le hYQ hZQ
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker Y) (LinearMap.ker Z)
  have hsupdim := Submodule.finrank_mono hsup
  have hinterdim := Submodule.finrank_mono hker
  have hYrank := LinearMap.finrank_range_add_finrank_ker Y
  have hZrank := LinearMap.finrank_range_add_finrank_ker Z
  have hXrank := LinearMap.finrank_range_add_finrank_ker X
  have hQdim := Submodule.finrank_quotient_add_finrank Q
  omega

/-- If `f` has degree at most `d` and the coefficient at `X` of `(L_{V₁} L_{W₁} f)²` is nonzero,
then `dim V₁ ≤ d`, `codim W₁ ≤ d`, `rank X + dim V₁ ≤ 2d` and `rank X + codim W₁ ≤ 2d`. -/
theorem f2_support_of_doubleLaplacian_square_ne_zero
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (V₁ : Submodule K V)
    (W₁ : Submodule K W) (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → semanticCoeff ψ hψ f Y = 0)
    (X : W →ₗ[K] V)
    (hsq : semanticCoeff ψ hψ
        (fun A =>
          laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f) A *
            laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f) A) X ≠ 0) :
    Module.finrank K V₁ ≤ d ∧
      Module.finrank K (W ⧸ W₁) ≤ d ∧
      Module.finrank K (LinearMap.range X) + Module.finrank K V₁ ≤ 2 * d ∧
      Module.finrank K (LinearMap.range X) + Module.finrank K (W ⧸ W₁) ≤ 2 * d := by
  have hconv := semanticCoeff_doubleLaplacian_square ψ hψ V₁ W₁ f X
  have hex : ∃ Y : W →ₗ[K] V,
      (if V₁ ≤ LinearMap.range Y ∧ LinearMap.ker Y ≤ W₁ then
          semanticCoeff ψ hψ f Y else 0) *
        (if V₁ ≤ LinearMap.range (X - Y) ∧
            LinearMap.ker (X - Y) ≤ W₁ then
          semanticCoeff ψ hψ f (X - Y) else 0) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hsq
    rw [hconv]
    exact Finset.sum_eq_zero (fun Y hY => h Y)
  obtain ⟨Y, hYterm⟩ := hex
  let Z : W →ₗ[K] V := X - Y
  have hYZ : Y + Z = X := by
    dsimp [Z]
    abel
  have hYret : V₁ ≤ LinearMap.range Y ∧ LinearMap.ker Y ≤ W₁ := by
    by_contra h
    simp [h] at hYterm
  have hZret : V₁ ≤ LinearMap.range Z ∧ LinearMap.ker Z ≤ W₁ := by
    by_contra h
    have h' : ¬ (V₁ ≤ LinearMap.range (X - Y) ∧ LinearMap.ker (X - Y) ≤ W₁) := by
      simpa [Z] using h
    simp [h'] at hYterm
  have hcY : semanticCoeff ψ hψ f Y ≠ 0 := by
    intro hc
    simp [hc] at hYterm
  have hcZ : semanticCoeff ψ hψ f Z ≠ 0 := by
    intro hc
    have hc' : semanticCoeff ψ hψ f (X - Y) = 0 := by simpa [Z] using hc
    simp [hc'] at hYterm
  have hYd : Module.finrank K (LinearMap.range Y) ≤ d := by
    by_contra h
    exact hcY (hdeg Y (Nat.lt_of_not_ge h))
  have hZd : Module.finrank K (LinearMap.range Z) ≤ d := by
    by_contra h
    exact hcZ (hdeg Z (Nat.lt_of_not_ge h))
  have hiY := Submodule.finrank_mono hYret.1
  have hjY : Module.finrank K (W ⧸ W₁) ≤
      Module.finrank K (LinearMap.range Y) := by
    have hdim := Submodule.finrank_quotient_add_finrank W₁
    have hrank := LinearMap.finrank_range_add_finrank_ker Y
    have hker := Submodule.finrank_mono hYret.2
    omega
  have hi : Module.finrank K V₁ ≤ d := hiY.trans hYd
  have hj : Module.finrank K (W ⧸ W₁) ≤ d := hjY.trans hYd
  have hsumI := finrank_range_add_inter_f2 Y Z X hYZ V₁ hYret.1 hZret.1
  have hsumJ := finrank_kernel_quotient_add_f2 Y Z X hYZ W₁ hYret.2 hZret.2
  refine ⟨hi, hj, ?_, ?_⟩
  · omega
  · omega

end Grassmann.EKL
