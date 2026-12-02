import Grassmann.EKL.Derivative.Averaging

/-!
# Parseval on spaces of linear maps

Parseval's identity `‖f‖₂² = ∑_X |f̂(X)|²` for functions on the finite space `V →ₗ[K] W`, with
the normalized norm `l2NormSq` and the Fourier coefficients `semanticCoeff` in the trace-character
basis (`semantic_parseval`).
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical BigOperators ComplexConjugate InnerProductSpace

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance parsevalFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance parsevalFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance parsevalFiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance parsevalFintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _

/-- `l2NormSq g` is the real part of the normalized inner product `⟪g, g⟫ₙ`. -/
lemma l2NormSq_eq_real_wInner
    (g : (V →ₗ[K] W) → ℂ) :
    l2NormSq g = RCLike.re ⟪g, g⟫ₙ_[ℂ] := by
  rw [RCLike.wInner_cWeight_eq_expect,
    Fintype.expect_eq_sum_div_card]
  unfold l2NormSq
  have hsum : (∑ A, ‖g A‖ ^ 2) =
      ∑ A, RCLike.re ⟪g A, g A⟫_ℂ := by
    apply Finset.sum_congr rfl
    intro A hA
    exact (inner_self_eq_norm_sq (g A)).symm
  rw [hsum, ← map_sum]
  exact (RCLike.div_re_ofReal).symm

lemma wInner_sum_smul_left
    (b : (W →ₗ[K] V) → (V →ₗ[K] W) → ℂ)
    (s : Finset (W →ₗ[K] V)) (c : (W →ₗ[K] V) → ℂ)
    (g : (V →ₗ[K] W) → ℂ) :
    ⟪∑ X ∈ s, c X • b X, g⟫ₙ_[ℂ] =
      ∑ X ∈ s, star c X * ⟪b X, g⟫ₙ_[ℂ] := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert X s hX ih =>
    simp only [Finset.sum_insert hX, RCLike.wInner_add_left, RCLike.wInner_smul_left,
      starRingEnd_apply, smul_eq_mul, ih]
    ac_rfl

lemma wInner_sum_smul_right
    (b : (W →ₗ[K] V) → (V →ₗ[K] W) → ℂ)
    (s : Finset (W →ₗ[K] V)) (c : (W →ₗ[K] V) → ℂ)
    (g : (V →ₗ[K] W) → ℂ) :
    ⟪g, ∑ X ∈ s, c X • b X⟫ₙ_[ℂ] =
      ∑ X ∈ s, c X * ⟪g, b X⟫ₙ_[ℂ] := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert X s hX ih =>
    simp only [Finset.sum_insert hX, RCLike.wInner_add_right, RCLike.wInner_smul_right,
      starRingEnd_apply, smul_eq_mul, ih]

/-- Parseval's identity: `‖f‖₂² = ∑_X |f̂(X)|²`. -/
theorem semantic_parseval
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ) :
    l2NormSq f =
      ∑ X : W →ₗ[K] V, ‖semanticCoeff ψ hψ f X‖ ^ 2 := by
  let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
  have hrepr : f = ∑ X : W →ₗ[K] V, semanticCoeff ψ hψ f X • b X := by
    simpa [b, semanticCoeff] using (b.sum_repr f).symm
  have horth (X Y : W →ₗ[K] V) :
      ⟪b X, b Y⟫ₙ_[ℂ] = if X = Y then 1 else 0 := by
    simp only [b, traceCharBasis_apply]
    rw [AddChar.wInner_cWeight_eq_boole]
    by_cases hXY : X = Y
    · subst Y
      simp
    · rw [if_neg hXY]
      rw [if_neg]
      intro hchars
      exact hXY (traceChar_injective ψ hψ hchars)
  calc
    l2NormSq f = RCLike.re ⟪f, f⟫ₙ_[ℂ] := l2NormSq_eq_real_wInner f
    _ = RCLike.re ⟪∑ X : W →ₗ[K] V,
        semanticCoeff ψ hψ f X • b X, f⟫ₙ_[ℂ] := by
      exact congrArg (fun z => RCLike.re ⟪z, f⟫ₙ_[ℂ]) hrepr
    _ = RCLike.re ⟪∑ X : W →ₗ[K] V,
        semanticCoeff ψ hψ f X • b X,
        ∑ X : W →ₗ[K] V, semanticCoeff ψ hψ f X • b X⟫ₙ_[ℂ] := by
      exact congrArg (fun z => RCLike.re ⟪∑ X : W →ₗ[K] V,
        semanticCoeff ψ hψ f X • b X, z⟫ₙ_[ℂ]) hrepr
    _ = ∑ X : W →ₗ[K] V, ‖semanticCoeff ψ hψ f X‖ ^ 2 := by
      simp_rw [wInner_sum_smul_left, wInner_sum_smul_right]
      simp_rw [horth]
      simp [mul_ite, Finset.sum_ite_eq, Complex.sq_norm, Complex.normSq_apply]

end Grassmann.EKL
