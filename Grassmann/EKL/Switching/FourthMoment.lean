import Grassmann.EKL.Switching.Derivatives
import Grassmann.EKL.Derivative.Averaging
import Grassmann.EKL.F2.SubspaceCounting
import Grassmann.EKL.Switching.ComplementCount
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The fourth-moment bound after switching derivatives

The switching proposition of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions on
spaces of linear maps* (EKL, §3; `switching_derivative_translated`) writes
`D_{V₂/V₁, W₂, T} (D_{X, S} f)` as a sum over the index sets `switchingVIndex` and `switchingWIndex`
of terms `D_{X(W₃, V/V₃)} (D_{V₃, W₃, S + T} f)`. This file bounds `(‖·‖₂²)²` of the left side by
`q^{6dk}` times the sum of `(‖·‖₂²)²` over the summands, when `rank X = k` and
`dim V₂ + codim W₂ ≤ 2d` (`switching_fourth_moment_bound`). The power-mean inequality
`l2NormSq_sum_sq_le` gives the factor `N³` for `N` summands, and
`switching_complement_card_factor_eq` evaluates that factor exactly.
-/

noncomputable section

namespace Grassmann.EKL

open scoped BigOperators Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance switchingFourthFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance switchingFourthFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance switchingFourthFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance switchingFourthFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance switchingFourthFintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _
local instance switchingFourthFintypeVIndex (V₁ V₂ : Submodule K V) :
    Fintype (switchingVIndex V₁ V₂) :=
  Fintype.ofInjective (fun i => i.1) Subtype.val_injective
local instance switchingFourthFintypeWIndex (W₁ W₂ : Submodule K W) :
    Fintype (switchingWIndex W₁ W₂) :=
  Fintype.ofInjective (fun i => i.1) Subtype.val_injective
local instance switchingFourthFiniteMap (P : Submodule K V) (Q : Submodule K W) :
    Finite ((V ⧸ P) →ₗ[K] Q) :=
  Finite.of_injective (fun f : (V ⧸ P) →ₗ[K] Q => (f : (V ⧸ P) → Q))
    DFunLike.coe_injective
local instance switchingFourthFintypeMap (P : Submodule K V) (Q : Submodule K W) :
    Fintype ((V ⧸ P) →ₗ[K] Q) := Fintype.ofFinite _

/-- For a sum of `N = |α|` functions, `(‖∑_a u_a‖₂²)² ≤ N³ ∑_a (‖u_a‖₂²)²`. -/
lemma l2NormSq_sum_sq_le {α β : Type*} [Fintype α] [Fintype β]
    (u : α → β → ℂ) :
    (l2NormSq (fun b => ∑ a, u a b)) ^ 2 ≤
      (Fintype.card α : ℝ)^3 * ∑ a, (l2NormSq (u a)) ^ 2 := by
  classical
  let cα : ℝ := Fintype.card α
  have hpoint (b : β) :
      ‖∑ a, u a b‖ ^ 2 ≤ cα * ∑ a, ‖u a b‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset α)) (f := fun a => ‖u a b‖)
    have hn := norm_sum_le Finset.univ (fun a => u a b)
    calc
      ‖∑ a, u a b‖ ^ 2 ≤ (∑ a, ‖u a b‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hn
      _ ≤ cα * ∑ a, ‖u a b‖ ^ 2 := by
        simpa [cα, Finset.card_univ] using h
  have hsum := Finset.sum_le_sum
    (fun b (_ : b ∈ (Finset.univ : Finset β)) => hpoint b)
  have havg : l2NormSq (fun b => ∑ a, u a b) ≤
      cα * ∑ a, l2NormSq (u a) := by
    unfold l2NormSq
    change (∑ b : β, ‖∑ a, u a b‖ ^ 2) /
        (Fintype.card β : ℝ) ≤ _
    calc
      _ ≤ (∑ b : β, cα * ∑ a, ‖u a b‖ ^ 2) /
          (Fintype.card β : ℝ) :=
        div_le_div_of_nonneg_right hsum (by
          exact_mod_cast (Nat.zero_le (Fintype.card β)))
      _ = cα * ∑ a, l2NormSq (u a) := by
        unfold l2NormSq
        conv_lhs => rw [← Finset.mul_sum]
        rw [← Finset.sum_div]
        rw [Finset.sum_comm]
        ring
  have hnonL : 0 ≤ l2NormSq (fun b => ∑ a, u a b) := by
    unfold l2NormSq
    positivity
  have hnonR : 0 ≤ cα * ∑ a, l2NormSq (u a) := by
    apply mul_nonneg
    · dsimp [cα]
      positivity
    · apply Finset.sum_nonneg
      intro a ha
      unfold l2NormSq
      positivity
  have hcs : (∑ a, l2NormSq (u a)) ^ 2 ≤
      cα * ∑ a, (l2NormSq (u a)) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset α)) (f := fun a => l2NormSq (u a))
    simpa [cα, Finset.card_univ] using h
  calc
    (l2NormSq (fun b => ∑ a, u a b)) ^ 2 ≤
        (cα * ∑ a, l2NormSq (u a)) ^ 2 :=
      (sq_le_sq₀ hnonL hnonR).2 havg
    _ = cα^2 * (∑ a, l2NormSq (u a)) ^ 2 := by ring
    _ ≤ cα^2 * (cα * ∑ a, (l2NormSq (u a)) ^ 2) := by gcongr
    _ = (Fintype.card α : ℝ)^3 * ∑ a, (l2NormSq (u a)) ^ 2 := by
      simp [cα]
      ring

/-- The cube of the number of pairs of switching choices, with the exact exponent. -/
theorem switching_complement_card_factor_eq
    (V₁ V₂ : Submodule K V) (W₁ W₂ : Submodule K W)
    (X : W →ₗ[K] V) (k : ℕ)
    (hX : LinearMap.range X = V₁) (hV : V₁ ≤ V₂)
    (hW : W₂ ≤ W₁) (hXker : LinearMap.ker X = W₁)
    (hk : Module.finrank K V₁ = k) :
    (Fintype.card (switchingVIndex V₁ V₂) : ℝ)^3 *
        (Fintype.card (switchingWIndex W₁ W₂) : ℝ)^3 =
      (Nat.card K : ℝ) ^ (3 * (k * (Module.finrank K V₂ +
        (Module.finrank K W - Module.finrank K W₂) - 2 * k))) := by
  calc
    _ = (Fintype.card (switchingVIndex V₁ V₂ × switchingWIndex W₁ W₂) : ℝ)^3 := by
      rw [Fintype.card_prod, Nat.cast_mul, mul_pow]
    _ = _ := by
      rw [← Nat.card_eq_fintype_card, natCard_switchingIndices X k hX hXker hV hW hk,
        Nat.cast_pow, ← pow_mul, Nat.mul_comm _ 3]

/-- If `X` has image `V₁` of dimension `k` and kernel `W₁`, and `dim V₂ + codim W₂ ≤ 2d`, then
the cube of the number of switching summands, `|switchingVIndex V₁ V₂|³ |switchingWIndex W₁ W₂|³`,
is at most `q^{6dk}`. -/
theorem switching_complement_card_factor_le
    (V₁ V₂ : Submodule K V) (W₁ W₂ : Submodule K W)
    (X : W →ₗ[K] V) (k d : ℕ)
    (hX : LinearMap.range X = V₁) (hV : V₁ ≤ V₂)
    (hW : W₂ ≤ W₁) (hXker : LinearMap.ker X = W₁)
    (hk : Module.finrank K V₁ = k)
    (hsize : Module.finrank K V₂ +
      (Module.finrank K W - Module.finrank K W₂) ≤ 2 * d) :
    (Fintype.card (switchingVIndex V₁ V₂) : ℝ)^3 *
        (Fintype.card (switchingWIndex W₁ W₂) : ℝ)^3 ≤
      (Nat.card K : ℝ) ^ (6 * d * k) := by
  rw [switching_complement_card_factor_eq V₁ V₂ W₁ W₂ X k hX hV hW hXker hk]
  have hK : 1 ≤ (Nat.card K : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := K))
  apply pow_le_pow_right₀ hK
  have hdiff :
      Module.finrank K V₂ + (Module.finrank K W - Module.finrank K W₂) - 2 * k ≤ 2 * d :=
    (Nat.sub_le ..).trans hsize
  calc
    _ ≤ 3 * (k * (2 * d)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left k hdiff)
    _ = _ := by ring

/-- The fourth-moment bound with the exact number of switching summands cubed. -/
theorem switching_fourth_moment_bound_exact_count
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (hV : V₁ ≤ V₂) (hW : W₂ ≤ W₁)
    (k : ℕ) (hk : Module.finrank K V₁ = k)
    (S : V →ₗ[K] W) (T : (V ⧸ V₁) →ₗ[K] W₁)
    (f : (V →ₗ[K] W) → ℂ) :
    (l2NormSq (switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂
      hV hW X hV₁ hW₁ S T f)) ^ 2 ≤
      (Nat.card K : ℝ) ^ (3 * (k * (Module.finrank K V₂ +
          (Module.finrank K W - Module.finrank K W₂) - 2 * k))) *
        ∑ V₃ : switchingVIndex V₁ V₂,
          ∑ W₃ : switchingWIndex W₁ W₂,
            (l2NormSq (switchingRightTerm ψ hψ V₁ W₁ V₂ W₂
              X hV₁ hW₁ V₃ W₃
              (S + compositionLiftTranslation V₁ W₁ T) f)) ^ 2 := by
  let α := Σ V₃ : switchingVIndex V₁ V₂, switchingWIndex W₁ W₂
  let β := (V ⧸ V₂) →ₗ[K] W₂
  let u : α → β → ℂ := fun p B =>
    switchingRightTerm ψ hψ V₁ W₁ V₂ W₂ X hV₁ hW₁
      p.1 p.2 (S + compositionLiftTranslation V₁ W₁ T) f B
  have hsum := l2NormSq_sum_sq_le u
  have hid := switching_derivative_translated ψ hψ V₁ W₁ V₂ W₂ X
    hV₁ hW₁ hV hW S T f
  have hrewrite :
      switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂ hV hW X hV₁ hW₁ S T f =
        (fun B => ∑ p : α, u p B) := by
    rw [hid]
    funext B
    dsimp [u, α]
    simp only [Finset.sum_apply, Fintype.sum_sigma]
  rw [hrewrite]
  have hcard : (Fintype.card α : ℝ)^3 = (Nat.card K : ℝ) ^ (3 * (k * (Module.finrank K V₂ +
          (Module.finrank K W - Module.finrank K W₂) - 2 * k))) := by
    simp only [α, Fintype.card_sigma, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.cast_mul, mul_pow]
    exact switching_complement_card_factor_eq V₁ V₂ W₁ W₂ X k hV₁ hV hW hW₁ hk
  calc
    _ ≤ (Fintype.card α : ℝ)^3 * ∑ p : α, (l2NormSq (u p)) ^ 2 := hsum
    _ = _ := by
      rw [hcard]
      simp only [u, α, Fintype.sum_sigma]

/-- The fourth-moment bound after switching: under the hypotheses of
`switching_complement_card_factor_le`, `(‖D_{V₂/V₁, W₂, T} D_{X, S} f‖₂²)²` is at most
`q^{6dk} ∑_{V₃, W₃} (‖D_{X(W₃, V/V₃)} D_{V₃, W₃, S + T} f‖₂²)²`. -/
theorem switching_fourth_moment_bound
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W →ₗ[K] V) (hV₁ : LinearMap.range X = V₁)
    (hW₁ : LinearMap.ker X = W₁)
    (hV : V₁ ≤ V₂) (hW : W₂ ≤ W₁)
    (k d : ℕ) (hk : Module.finrank K V₁ = k)
    (hsize : Module.finrank K V₂ +
      (Module.finrank K W - Module.finrank K W₂) ≤ 2 * d)
    (S : V →ₗ[K] W) (T : (V ⧸ V₁) →ₗ[K] W₁)
    (f : (V →ₗ[K] W) → ℂ) :
    (l2NormSq (switchingLeftTerm ψ hψ V₁ W₁ V₂ W₂
      hV hW X hV₁ hW₁ S T f)) ^ 2 ≤
      (Nat.card K : ℝ) ^ (6 * d * k) *
        ∑ V₃ : switchingVIndex V₁ V₂,
          ∑ W₃ : switchingWIndex W₁ W₂,
            (l2NormSq (switchingRightTerm ψ hψ V₁ W₁ V₂ W₂
              X hV₁ hW₁ V₃ W₃
              (S + compositionLiftTranslation V₁ W₁ T) f)) ^ 2 := by
  refine (switching_fourth_moment_bound_exact_count ψ hψ V₁ W₁ V₂ W₂ X
    hV₁ hW₁ hV hW k hk S T f).trans ?_
  rw [← switching_complement_card_factor_eq V₁ V₂ W₁ W₂ X k hV₁ hV hW hW₁ hk]
  exact mul_le_mul_of_nonneg_right
    (switching_complement_card_factor_le V₁ V₂ W₁ W₂ X k d hV₁ hV hW hW₁ hk hsize)
    (by positivity)

end Grassmann.EKL
