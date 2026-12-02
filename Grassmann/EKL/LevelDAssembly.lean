import Grassmann.EKL.Definitions
import Grassmann.EKL.Semantic.MatrixBridge
import Grassmann.EKL.Fourier
import Grassmann.EKL.Semantic.Parseval
import Grassmann.EKL.Laplacian.PolynomialGlobalness
import Grassmann.EKL.SpectralMass
import Grassmann.EKL.ConditionalHypercontractivity
import Grassmann.EKL.ProjectionHolder
/-!
# The level-`d` inequality

This file proves the level-`d` inequality of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma
for functions on spaces of linear maps* (EKL, Corollary 68): if `f : 𝓛(V, W) → {0, 1}` is
`(d, ε)`-restriction global, then `‖f^{=d}‖₂² ≤ q^{30d²} ε^{1/4} ‖f‖₂²` (`levelD_inequality`, stated
in the matrix model `Bil K n m`).

The proof follows the paper.  Globalness bounds the derivatives of `f^{=d}`:
`∑_{P, Q} 𝔼_T ‖D_{P,Q,T} f^{=d}‖₂⁴ ≤ q^{13d²} ε ‖f^{=d}‖₂²` (`levelD_semantic_derivative_sum_le`).
The conditional hypercontractive inequality `conditional_hypercontractivity` turns this into
`‖f^{=d}‖₄⁴ ≤ q^{113d²} ε ‖f‖₂²` (`levelD_semantic_fourth_moment_le`). Weighted Hölder
gives the bound with `𝔼[f]` for inputs valued in `[0, 1]` (`levelD_bounded_inequality`).
For indicators `𝔼[f] = ‖f‖₂²`, giving Corollary 68. -/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance levelDFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance levelDFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance levelDFiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance levelDFintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance levelDFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance levelDFiniteSubmodule (Q : Submodule K W) : Finite Q :=
  Finite.of_injective (fun x : Q => (x : W)) (by
    intro x y h
    exact Subtype.ext h)
local instance levelDFiniteSubmoduleV : Finite (Submodule K V) :=
  Finite.of_injective (fun P : Submodule K V => (P : Set V)) SetLike.coe_injective
local instance levelDFiniteSubmoduleW : Finite (Submodule K W) :=
  Finite.of_injective (fun P : Submodule K W => (P : Set W)) SetLike.coe_injective
local instance levelDFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance levelDFintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _
local instance levelDFiniteMap (P : Submodule K V) (Q : Submodule K W) :
    Finite (Q →ₗ[K] (V ⧸ P)) :=
  Finite.of_injective (fun f : Q →ₗ[K] (V ⧸ P) => (f : Q → (V ⧸ P)))
    DFunLike.coe_injective
local instance levelDFintypeMap (P : Submodule K V) (Q : Submodule K W) :
  Fintype (Q →ₗ[K] (V ⧸ P)) := Fintype.ofFinite _
local instance levelDFiniteNativeMap (P : Submodule K V) (Q : Submodule K W)
    (X : Q →ₗ[K] (V ⧸ P)) :
    Finite (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X)) :=
  Finite.of_injective (fun f => (f : _ → _)) DFunLike.coe_injective
local instance levelDFintypeNativeMap (P : Submodule K V) (Q : Submodule K W)
    (X : Q →ₗ[K] (V ⧸ P)) :
    Fintype (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X)) :=
  Fintype.ofFinite _
local instance levelDFiniteQuotGeneric {E : Type*}
    [AddCommGroup E] [Module K E] [Finite E]
    (P : Submodule K E) : Finite (E ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective

local instance levelDFiniteMapGeneric {E F : Type*}
    [AddCommGroup E] [Module K E] [Finite E]
    [AddCommGroup F] [Module K F] [Finite F]
    (P : Submodule K E) (Q : Submodule K F) :
    Finite ((E ⧸ P) →ₗ[K] Q) :=
  Finite.of_injective (fun f : (E ⧸ P) →ₗ[K] Q => (f : (E ⧸ P) → Q))
    DFunLike.coe_injective

local instance levelDFintypeMapGeneric {E F : Type*}
    [AddCommGroup E] [Module K E] [Finite E]
    [AddCommGroup F] [Module K F] [Finite F]
    (P : Submodule K E) (Q : Submodule K F) :
  Fintype ((E ⧸ P) →ₗ[K] Q) := Fintype.ofFinite _

/-- For `(d, ε)`-restriction global `f`, the hybrid derivatives of the level-`d` part satisfy
`∑_{P ≤ V, Q ≤ W} 𝔼_T ‖D_{P,Q,T} f^{=d}‖₂⁴ ≤ q^{13d²} ε ‖f^{=d}‖₂²`. -/
theorem levelD_semantic_derivative_sum_le (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ)
    (d : ℕ) (ε : ℝ) (hglobal : IsRestrictionGlobalSem d ε f) :
    ∑ P : Submodule K V, ∑ Q : Submodule K W,
      (∑ T : V →ₗ[K] W,
        (l2NormSq (hybridDerivative ψ hψ P Q T (semanticLevel ψ hψ d f)))^2) /
          (Fintype.card (V →ₗ[K] W) : ℝ) ≤
      (Nat.card K : ℝ) ^ (13 * d ^ 2) * ε *
        l2NormSq (semanticLevel ψ hψ d f) := by
  classical
  let g := semanticLevel ψ hψ d f
  let c := (Nat.card K : ℝ) ^ (10*d^2) * ε
  have hε : 0 ≤ ε := by
    have h := hglobal ⊥ ⊤ 0 (by simp)
    exact (by unfold l2NormSq; positivity : 0 ≤ l2NormSq (restrictFunction ⊥ ⊤ 0 f)).trans h
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb (P : Submodule K V) (Q : Submodule K W) (T : V →ₗ[K] W) :
      (l2NormSq (hybridDerivative ψ hψ P Q T g))^2 ≤
        c * l2NormSq (hybridDerivative ψ hψ P Q T g) := by
    by_cases hs : Module.finrank K P + (Module.finrank K W - Module.finrank K Q) ≤ d
    · have h := influences_measure_globalness ψ hψ d f hglobal P Q T hs
      have hn : 0 ≤ l2NormSq (hybridDerivative ψ hψ P Q T g) := by
        unfold l2NormSq; positivity
      have hm := mul_le_mul_of_nonneg_right h hn
      rw [pow_two]
      exact hm
    · have hz := hybridDerivative_low_degree ψ hψ f P Q T d (Nat.lt_of_not_ge hs)
      simp [g, hz, l2NormSq]
  have hdeg : ∀ Y : W →ₗ[K] V, d < Module.finrank K (LinearMap.range Y) →
      semanticCoeff ψ hψ g Y = 0 := by
    intro Y hY
    dsimp [g]
    rw [semanticCoeff_semanticLevel]
    simp [Nat.ne_of_gt hY]
  have hm := retained_mass_aggregate_bound ψ hψ g d hdeg
  calc
    _ ≤ ∑ P : Submodule K V, ∑ Q : Submodule K W,
      (∑ T : V →ₗ[K] W, c * l2NormSq (hybridDerivative ψ hψ P Q T g)) /
        (Fintype.card (V →ₗ[K] W) : ℝ) := by
      apply Finset.sum_le_sum; intro P _
      apply Finset.sum_le_sum; intro Q _
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum (fun T _ => hb P Q T)
    _ = c * (∑ P : Submodule K V, ∑ Q : Submodule K W,
      (∑ T : V →ₗ[K] W, l2NormSq (hybridDerivative ψ hψ P Q T g)) /
        (Fintype.card (V →ₗ[K] W) : ℝ)) := by
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ ≤ c * ((Nat.card K : ℝ) ^ (3*d^2) * l2NormSq g) :=
      mul_le_mul_of_nonneg_left hm hc
    _ = _ := by
      dsimp [c, g]
      rw [show 13*d^2 = 10*d^2+3*d^2 by omega, pow_add]
      ring

end Grassmann.EKL
namespace Grassmann.EKL

variable {K : Type*} [Field K] [Fintype K]
  {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance testFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance testFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance testFiniteSubmoduleV : Finite (Submodule K V) :=
  Finite.of_injective (fun P : Submodule K V => (P : Set V)) SetLike.coe_injective
local instance testFiniteSubmoduleW : Finite (Submodule K W) :=
  Finite.of_injective (fun P : Submodule K W => (P : Set W)) SetLike.coe_injective
local instance testFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance testFintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _
local instance testFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance testFiniteRestricted (P : Submodule K V) (Q : Submodule K W) :
    Finite ((V ⧸ P) →ₗ[K] Q) :=
  Finite.of_injective (fun f : (V ⧸ P) →ₗ[K] Q => (f : (V ⧸ P) → Q))
    DFunLike.coe_injective
local instance testFintypeRestricted (P : Submodule K V) (Q : Submodule K W) :
    Fintype ((V ⧸ P) →ₗ[K] Q) := Fintype.ofFinite _

/-- For `(d, ε)`-restriction global `f`, the level-`d` part satisfies
`‖f^{=d}‖₄⁴ ≤ q^{113d²} ε ‖f‖₂²`. -/
theorem levelD_semantic_fourth_moment_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ)
    (d : ℕ) (ε : ℝ) (hglobal : IsRestrictionGlobalSem d ε f) :
    l2NormSq (fun A => semanticLevel ψ hψ d f A * semanticLevel ψ hψ d f A) ≤
      (Nat.card K : ℝ) ^ (113 * d ^ 2) * ε * l2NormSq f := by
  let g := semanticLevel ψ hψ d f
  have hdeg : ∀ Y : W →ₗ[K] V, d < Module.finrank K (LinearMap.range Y) →
      semanticCoeff ψ hψ g Y = 0 := by
    intro Y hY
    dsimp [g]
    rw [semanticCoeff_semanticLevel]
    simp [Nat.ne_of_gt hY]
  have hq100 := conditional_hypercontractivity ψ hψ g d hdeg
  have h13 := levelD_semantic_derivative_sum_le ψ hψ f d ε hglobal
  have hq13 :
      ∑ P : Submodule K V, ∑ Q : Submodule K W,
        (∑ T : V →ₗ[K] W,
          (l2NormSq (hybridDerivative ψ hψ P Q T g)) ^ 2) /
            (Fintype.card (V →ₗ[K] W) : ℝ) ≤
        (Nat.card K : ℝ) ^ (13 * d ^ 2) * ε * l2NormSq g := by
    exact h13
  have hε : 0 ≤ ε := by
    have h := hglobal ⊥ ⊤ 0 (by simp)
    exact (by unfold l2NormSq; positivity : 0 ≤ l2NormSq (restrictFunction ⊥ ⊤ 0 f)).trans h
  have hc : 0 ≤ (Nat.card K : ℝ) ^ (100 * d ^ 2) := by positivity
  have hqnorm : l2NormSq g ≤ l2NormSq f := semanticLevel_l2NormSq_le ψ hψ d f
  calc
    l2NormSq (fun A => g A * g A) ≤
        (Nat.card K : ℝ) ^ (100 * d ^ 2) *
          (∑ P : Submodule K V, ∑ Q : Submodule K W,
            (∑ T : V →ₗ[K] W,
              (l2NormSq (hybridDerivative ψ hψ P Q T g)) ^ 2) /
              (Fintype.card (V →ₗ[K] W) : ℝ)) := hq100
    _ ≤ (Nat.card K : ℝ) ^ (100 * d ^ 2) *
        ((Nat.card K : ℝ) ^ (13 * d ^ 2) * ε * l2NormSq g) :=
      mul_le_mul_of_nonneg_left hq13 hc
    _ = (Nat.card K : ℝ) ^ (113 * d ^ 2) * ε * l2NormSq g := by
      have hpow : (Nat.card K : ℝ) ^ (100 * d ^ 2) *
          (Nat.card K : ℝ) ^ (13 * d ^ 2) =
          (Nat.card K : ℝ) ^ (113 * d ^ 2) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        (Nat.card K : ℝ) ^ (100 * d ^ 2) *
              ((Nat.card K : ℝ) ^ (13 * d ^ 2) * ε * l2NormSq g) =
            ((Nat.card K : ℝ) ^ (100 * d ^ 2) *
              (Nat.card K : ℝ) ^ (13 * d ^ 2)) * ε * l2NormSq g := by ring
        _ = _ := by rw [hpow]
    _ ≤ (Nat.card K : ℝ) ^ (113 * d ^ 2) * ε * l2NormSq f := by
      apply mul_le_mul_of_nonneg_left hqnorm
      positivity

end Grassmann.EKL
namespace Grassmann.EKL

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The fourth-moment estimate in the matrix model. Restriction globalness
also forces the globalness parameter to be nonnegative. -/
theorem levelD_matrix_fourth_moment_le {n m d : ℕ} {ε : ℝ} {f : Bil K n m → ℝ}
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (hglobal : IsRestrictionGlobal d ε f) :
    0 ≤ ε ∧ mom 4 (levelPart ψ d (fun X => (f X : ℂ))) ≤
      (Nat.card K : ℝ) ^ (113 * d ^ 2) * ε * mom 2 (fun X => (f X : ℂ)) := by
  let _ : Finite ((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) :=
    Finite.of_surjective (⊥ : Submodule K (Fin m → K)).mkQ
      (⊥ : Submodule K (Fin m → K)).mkQ_surjective
  let _ : Fintype ((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) := Fintype.ofFinite _
  let _ : Finite (((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) →ₗ[K]
      (⊤ : Submodule K (Fin n → K))) :=
    Finite.of_injective
      (fun L => (L : ((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) →
        (⊤ : Submodule K (Fin n → K)))) DFunLike.coe_injective
  let _ : Fintype (((Fin m → K) ⧸ (⊥ : Submodule K (Fin m → K))) →ₗ[K]
      (⊤ : Submodule K (Fin n → K))) := Fintype.ofFinite _
  let F : Bil K n m → ℂ := fun X => (f X : ℂ)
  let G : ((Fin m → K) →ₗ[K] (Fin n → K)) → ℂ :=
    fun L => F (LinearMap.toMatrix' L)
  have hglobalSem := matrix_isRestrictionGlobal_to_semantic (K := K) hglobal
  have hsem := levelD_semantic_fourth_moment_le ψ hψ G d ε hglobalSem
  let H : Bil K n m → ℂ := levelPart ψ d F
  have hleftfun :
      (fun A => semanticLevel ψ hψ d G A * semanticLevel ψ hψ d G A) =
        (fun L => H (LinearMap.toMatrix' L) * H (LinearMap.toMatrix' L)) := by
    funext L
    have hm := matrix_semanticLevel_eq_levelPart ψ hψ d F (LinearMap.toMatrix' L)
    simpa [G, H, F] using congrArg (fun z : ℂ => z * z) hm
  have hsem' : mom 4 H ≤
      (Nat.card K : ℝ) ^ (113 * d ^ 2) * ε * mom 2 F := by
    rw [← matrix_l4NormSq_eq_mom4 H, ← hleftfun,
      ← matrix_l2NormSq_eq_mom2 F]
    exact hsem
  have hε : 0 ≤ ε := by
    have h := hglobalSem ⊥ ⊤ 0 (by simp)
    exact (show 0 ≤ l2NormSq (restrictFunction ⊥ ⊤ 0 G) by
      unfold l2NormSq
      positivity).trans h
  exact ⟨hε, hsem'⟩

/-- The level-`d` inequality for functions with values in `[0, 1]`, with
the mean on the right-hand side. -/
theorem levelD_bounded_inequality {n m d : ℕ} {ε : ℝ} {f : Bil K n m → ℝ}
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (hglobal : IsRestrictionGlobal d ε f) :
    mom 2 (levelPart ψ d (fun X => (f X : ℂ))) ≤
      (Fintype.card K : ℝ) ^ (30 * d ^ 2) * ε ^ ((1 : ℝ) / 4) * Probability.avg f := by
  let F : Bil K n m → ℂ := fun X => (f X : ℂ)
  let H : Bil K n m → ℂ := levelPart ψ d F
  let μ := Probability.avg f
  have hμ : 0 ≤ μ := Probability.avg_nonneg (fun X => (hf X).1)
  have hnorm : mom 2 F ≤ μ := by
    unfold mom avgOn
    simp only [Finset.card_univ]
    change Probability.avg (fun X => ‖F X‖ ^ 2) ≤ Probability.avg f
    apply Probability.avg_le_avg
    intro X
    dsimp only [F]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf X).1, pow_two]
    exact mul_le_of_le_one_left (hf X).1 (hf X).2
  obtain ⟨hε, hmatrix⟩ := levelD_matrix_fourth_moment_le ψ hψ hglobal
  have hmoment : mom 4 H ≤ (Nat.card K : ℝ) ^ (113 * d ^ 2) * ε * μ :=
    hmatrix.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  have hbase : (mom 2 H) ^ 4 ≤ (Nat.card K : ℝ) ^ (113 * d ^ 2) * ε * μ ^ 4 := by
    calc
      (mom 2 H) ^ 4 ≤ mom 4 H * μ ^ 3 := levelD_bounded_projection_holder ψ hψ d f hf
      _ ≤ ((Nat.card K : ℝ) ^ (113 * d ^ 2) * ε * μ) * μ ^ 3 :=
        mul_le_mul_of_nonneg_right hmoment (pow_nonneg hμ 3)
      _ = (Nat.card K : ℝ) ^ (113 * d ^ 2) * ε * μ ^ 4 := by ring
  have hscalar : mom 2 H ≤
      (Nat.card K : ℝ) ^ (30 * d ^ 2) * ε ^ ((1 : ℝ) / 4) * μ := by
    have hq : 1 ≤ (Nat.card K : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
        (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩))
    have h := (show 0 ≤ mom 2 H by unfold mom avgOn; positivity)
    have he : (ε ^ ((1 : ℝ) / 4)) ^ 4 = ε := by
      rw [one_div]
      exact Real.rpow_inv_natCast_pow hε (by norm_num : (4 : ℕ) ≠ 0)
    apply (pow_le_pow_iff_left₀ h (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp
    calc
      (mom 2 H)^4 ≤ (Nat.card K : ℝ) ^ (113 * d ^ 2) * ε * (μ)^4 := hbase
      _ ≤ (Nat.card K : ℝ) ^ ((30 * d ^ 2) * 4) * ε * (μ)^4 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hε
        exact pow_le_pow_right₀ hq (by omega)
      _ = ((Nat.card K : ℝ) ^ (30 * d ^ 2) * ε ^ ((1 : ℝ) / 4) * μ)^4 := by
        rw [mul_pow, mul_pow, he, ← pow_mul]
  simpa [H, F, μ, Nat.card_eq_fintype_card] using hscalar

/-- **EKL Corollary 68** (the level-`d` inequality): if `f : Bil K n m → {0, 1}` is
`(d, ε)`-restriction global and `ψ` is a nontrivial additive character of `K`, then
`‖f^{=d}‖₂² ≤ q^{30d²} ε^{1/4} ‖f‖₂²`, where `q = |K|`. -/
theorem levelD_inequality :
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (ψ : AddChar K ℂ), ψ ≠ 1 →
      ∀ (n m d : ℕ) (ε : ℝ) (f : Bil K n m → ℝ), (∀ X, f X = 0 ∨ f X = 1) →
        IsRestrictionGlobal d ε f →
        mom 2 (levelPart ψ d fun X => (f X : ℂ)) ≤
          (Fintype.card K : ℝ) ^ (30 * d ^ 2) * ε ^ ((1 : ℝ) / 4) *
            mom 2 (fun X => (f X : ℂ)) := by
  intro K _ _ _ ψ hψ n m d ε f hf hglobal
  rw [mom_two_indicator_eq_avg f hf]
  apply levelD_bounded_inequality ψ hψ _ hglobal
  intro X
  rcases hf X with h | h <;> simp [h]

end Grassmann.EKL
