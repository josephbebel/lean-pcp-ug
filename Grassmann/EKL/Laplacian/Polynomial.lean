import Grassmann.EKL.Laplacian.Homogeneous
import Grassmann.EKL.Laplacian.HomogeneousDual

/-!
# The polynomial Laplacians `𝓣_{i,U}`

For `U` a line `span {v}` in `V` or a hyperplane `W' = ker φ` in `W`, Ellis–Kindler–Lifshitz, *An
analogue of Bonami's lemma for functions on spaces of linear maps* (EKL, §7) define
`𝓣_{i,U} f = f - (q^i + q^{i-1}) 𝓔_U f + q^{2i-1} 𝓔_U² f`. This file proves Lemma 7.2 of EKL, that
`𝓣_{i,U}` agrees with the Laplacian `L_U` on the levels `i` and `i - 1`
(`polynomialLaplacianV_level_succ`, `polynomialLaplacianV_level` and their `W` versions), and Lemma
7.3, `D_{U→T} f^{=i} = ((𝓣_{i,U} f)_{U→T})^{=i-1}` (`polynomialLaplacianV_restriction_level_shift`,
`polynomialLaplacianW_restriction_level_shift`). The Fourier coefficients of `𝓣_{i,U} f` are
computed one frequency at a time from the formulas for `𝓔_U`
(`hyperplaneAverage_eq_fourier_sum_filtered`, `dualHyperplaneAverage_eq_fourier_sum`). In the Lean
names the level index is `d = i - 1`.
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance polynomialFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance polynomialFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance polynomialFiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance polynomialFintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance polynomialFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance polynomialFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective

/-- The operator `𝓣_{d+1, span {v}}` of EKL §7:
`f - (q^{d+1} + q^d) 𝓔_v f + q^{2d+1} 𝓔_v² f`. -/
def polynomialLaplacianV
    (v : V) (d : ℕ) (f : (V →ₗ[K] W) → ℂ) : (V →ₗ[K] W) → ℂ :=
  fun A => f A -
      (((Nat.card K : ℂ) ^ (d + 1) + (Nat.card K : ℂ) ^ d) *
        hyperplaneAverage (v := v) f A) +
      (Nat.card K : ℂ) ^ (2 * d + 1) *
        hyperplaneAverage (v := v) (hyperplaneAverage (v := v) f) A

/-- The operator `𝓣_{d+1, ker φ}` of EKL §7:
`f - (q^{d+1} + q^d) 𝓔_{ker φ} f + q^{2d+1} 𝓔_{ker φ}² f`. -/
def polynomialLaplacianW (φ : Module.Dual K W)
    (d : ℕ) (f : (V →ₗ[K] W) → ℂ) : (V →ₗ[K] W) → ℂ :=
  fun A => f A -
      (((Nat.card K : ℂ) ^ (d + 1) + (Nat.card K : ℂ) ^ d) *
        dualHyperplaneAverage φ f A) +
      (Nat.card K : ℂ) ^ (2 * d + 1) *
        dualHyperplaneAverage φ (dualHyperplaneAverage φ f) A

lemma semanticCoeff_fourier_sum (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (c : (W →ₗ[K] V) → ℂ) (X : W →ₗ[K] V) :
    semanticCoeff ψ hψ
        (fun A => ∑ Y : W →ₗ[K] V, c Y * traceChar ψ Y A) X = c X := by
  let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
  have hsum : (fun A => ∑ Y : W →ₗ[K] V, c Y * traceChar ψ Y A) =
      ∑ Y : W →ₗ[K] V, c Y • b Y := by
    funext A
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro Y hY
    rw [traceCharBasis_apply]
  rw [hsum]
  change (b.repr (∑ Y : W →ₗ[K] V, c Y • b Y)) X = c X
  rw [map_sum]
  simp_rw [map_smul]
  have hrepr (Y : W →ₗ[K] V) : (b.repr (b Y)) X = Finsupp.single Y 1 X := by
    rw [Module.Basis.repr_self]
  simp only [Finsupp.finsetSum_apply]
  change (∑ i : W →ₗ[K] V, c i * (b.repr (b i)) X) = c X
  simp_rw [hrepr]
  simp [Finsupp.single_apply]

lemma semanticCoeff_hyperplaneAverage (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    {v : V} (hv : v ≠ 0) (f : (V →ₗ[K] W) → ℂ) (X : W →ₗ[K] V) :
    semanticCoeff ψ hψ (hyperplaneAverage (v := v) f) X =
      if v ∉ LinearMap.range X then
        ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range X))⁻¹ *
          semanticCoeff ψ hψ f X
      else 0 := by
  have havg : hyperplaneAverage (v := v) f =
      (fun A => ∑ Y ∈ Finset.univ.filter
        (fun Y : W →ₗ[K] V => v ∉ LinearMap.range Y),
        ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range Y))⁻¹ *
          (semanticCoeff ψ hψ f Y * traceChar ψ Y A)) := by
    funext A
    exact hyperplaneAverage_eq_fourier_sum_filtered ψ hψ hv f A
  rw [havg]
  let c : (W →ₗ[K] V) → ℂ := fun Y =>
    if v ∉ LinearMap.range Y then
      ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range Y))⁻¹ *
        semanticCoeff ψ hψ f Y
    else 0
  have heq : (fun A => ∑ Y ∈ Finset.univ.filter
      (fun Y : W →ₗ[K] V => v ∉ LinearMap.range Y),
      ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range Y))⁻¹ *
        (semanticCoeff ψ hψ f Y * traceChar ψ Y A)) =
      (fun A => ∑ Y : W →ₗ[K] V, c Y * traceChar ψ Y A) := by
    funext A
    simp only [c, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro Y hY
    by_cases h : v ∉ LinearMap.range Y <;> simp [h] <;> ring_nf
  rw [heq, semanticCoeff_fourier_sum]

lemma semanticCoeff_polynomialLaplacianV
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {v : V} (hv : v ≠ 0)
    (d : ℕ) (f : (V →ₗ[K] W) → ℂ) (X : W →ₗ[K] V) :
    semanticCoeff ψ hψ (polynomialLaplacianV v d f) X =
      semanticCoeff ψ hψ f X -
        (((Nat.card K : ℂ) ^ (d + 1) + (Nat.card K : ℂ) ^ d) *
          (if v ∉ LinearMap.range X then
            ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range X))⁻¹ *
              semanticCoeff ψ hψ f X else 0)) +
      (Nat.card K : ℂ) ^ (2 * d + 1) *
        (if v ∉ LinearMap.range X then
          ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range X))⁻¹ *
            (if v ∉ LinearMap.range X then
              ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range X))⁻¹ *
                semanticCoeff ψ hψ f X else 0) else 0) := by
  let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
  have hfun : polynomialLaplacianV v d f =
      f - (((Nat.card K : ℂ) ^ (d + 1) + (Nat.card K : ℂ) ^ d) •
        hyperplaneAverage (v := v) f) +
      ((Nat.card K : ℂ) ^ (2 * d + 1) •
        hyperplaneAverage (v := v) (hyperplaneAverage (v := v) f)) := by
    funext A
    simp [polynomialLaplacianV, sub_eq_add_neg, add_mul, mul_add]
  rw [hfun]
  change (b.repr (f - _ + _)) X = _
  rw [map_add, map_sub, map_smul, map_smul]
  change semanticCoeff ψ hψ f X -
      (((Nat.card K : ℂ) ^ (d + 1) + (Nat.card K : ℂ) ^ d) *
        semanticCoeff ψ hψ (hyperplaneAverage (v := v) f) X) +
      (Nat.card K : ℂ) ^ (2 * d + 1) *
        semanticCoeff ψ hψ (hyperplaneAverage (v := v)
          (hyperplaneAverage (v := v) f)) X = _
  simp only [semanticCoeff_hyperplaneAverage ψ hψ hv f X]
  have hdouble := semanticCoeff_hyperplaneAverage ψ hψ hv
    (hyperplaneAverage (v := v) f) X
  rw [hdouble]
  rw [semanticCoeff_hyperplaneAverage ψ hψ hv f X]

lemma semanticCoeff_dualHyperplaneAverage
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (φ : Module.Dual K W)
    (hφ : φ ≠ 0) (W' : Submodule K W) (hker : LinearMap.ker φ = W')
    (f : (V →ₗ[K] W) → ℂ) (X : W →ₗ[K] V) :
    semanticCoeff ψ hψ (dualHyperplaneAverage φ f) X =
      if LinearMap.ker X ⊔ W' = ⊤ then
        ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range X))⁻¹ *
          semanticCoeff ψ hψ f X
      else 0 := by
  have havg : dualHyperplaneAverage φ f =
      (fun A => ∑ Y : W →ₗ[K] V,
        (if LinearMap.ker Y ⊔ W' = ⊤ then
          ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range Y))⁻¹
        else 0) * (semanticCoeff ψ hψ f Y * traceChar ψ Y A)) := by
    funext A
    exact dualHyperplaneAverage_eq_fourier_sum ψ hψ φ hφ W' hker f A
  rw [havg]
  let c : (W →ₗ[K] V) → ℂ := fun Y =>
    (if LinearMap.ker Y ⊔ W' = ⊤ then
      ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range Y))⁻¹
    else 0) * semanticCoeff ψ hψ f Y
  have heq : (fun A => ∑ Y : W →ₗ[K] V,
      (if LinearMap.ker Y ⊔ W' = ⊤ then
        ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range Y))⁻¹
      else 0) * (semanticCoeff ψ hψ f Y * traceChar ψ Y A)) =
      (fun A => ∑ Y : W →ₗ[K] V, c Y * traceChar ψ Y A) := by
    funext A
    apply Finset.sum_congr rfl
    intro Y hY
    dsimp [c]
    ring
  rw [heq, semanticCoeff_fourier_sum]
  by_cases h : LinearMap.ker X ⊔ W' = ⊤ <;> simp [c, h]

lemma semanticCoeff_polynomialLaplacianW
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (φ : Module.Dual K W)
    (hφ : φ ≠ 0) (W' : Submodule K W) (hker : LinearMap.ker φ = W')
    (d : ℕ) (f : (V →ₗ[K] W) → ℂ) (X : W →ₗ[K] V) :
    semanticCoeff ψ hψ (polynomialLaplacianW φ d f) X =
      semanticCoeff ψ hψ f X -
        (((Nat.card K : ℂ) ^ (d + 1) + (Nat.card K : ℂ) ^ d) *
          (if LinearMap.ker X ⊔ W' = ⊤ then
            ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range X))⁻¹ *
              semanticCoeff ψ hψ f X else 0)) +
      (Nat.card K : ℂ) ^ (2 * d + 1) *
        (if LinearMap.ker X ⊔ W' = ⊤ then
          ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range X))⁻¹ *
            (if LinearMap.ker X ⊔ W' = ⊤ then
              ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range X))⁻¹ *
                semanticCoeff ψ hψ f X else 0) else 0) := by
  let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
  have hfun : polynomialLaplacianW φ d f =
      f - (((Nat.card K : ℂ) ^ (d + 1) + (Nat.card K : ℂ) ^ d) •
        dualHyperplaneAverage φ f) +
      ((Nat.card K : ℂ) ^ (2 * d + 1) •
        dualHyperplaneAverage φ (dualHyperplaneAverage φ f)) := by
    funext A
    simp [polynomialLaplacianW, sub_eq_add_neg, add_mul]
  rw [hfun]
  change (b.repr (f - _ + _)) X = _
  rw [map_add, map_sub, map_smul, map_smul]
  change semanticCoeff ψ hψ f X -
      (((Nat.card K : ℂ) ^ (d + 1) + (Nat.card K : ℂ) ^ d) *
        semanticCoeff ψ hψ (dualHyperplaneAverage φ f) X) +
      (Nat.card K : ℂ) ^ (2 * d + 1) *
        semanticCoeff ψ hψ (dualHyperplaneAverage φ
          (dualHyperplaneAverage φ f)) X = _
  simp only [semanticCoeff_dualHyperplaneAverage ψ hψ φ hφ W' hker f X]
  rw [semanticCoeff_dualHyperplaneAverage ψ hψ φ hφ W' hker
    (dualHyperplaneAverage φ f) X]
  rw [semanticCoeff_dualHyperplaneAverage ψ hψ φ hφ W' hker f X]

/-- EKL Lemma 7.2, level `d + 1`: `(𝓣_{d+1,v} f)^{=d+1} = L_{span {v}} (f^{=d+1})` for `v ≠ 0`. -/
theorem polynomialLaplacianV_level_succ
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {v : V} (hv : v ≠ 0)
    (d : ℕ) (f : (V →ₗ[K] W) → ℂ) :
    semanticLevel ψ hψ (d + 1) (polynomialLaplacianV v d f) =
      laplacianV ψ hψ (Submodule.span K ({v} : Set V))
        (semanticLevel ψ hψ (d + 1) f) := by
  classical
  have hq : (Nat.card K : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  funext A
  simp only [semanticLevel, laplacianV, Finset.sum_apply, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [semanticCoeff_polynomialLaplacianV ψ hψ hv d f]
  simp_rw [semanticCoeff_semanticLevel]
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro X hX
  by_cases hi : Module.finrank K (LinearMap.range X) = d + 1
  · by_cases hvX : v ∈ LinearMap.range X
    · have hspan : Submodule.span K ({v} : Set V) ≤ LinearMap.range X :=
        Submodule.span_le.mpr (by simpa using hvX)
      simp [hi, hvX, hspan]
    · have hspan : ¬ Submodule.span K ({v} : Set V) ≤ LinearMap.range X := by
        intro h
        apply hvX
        exact h (Submodule.subset_span (by simp))
      simp only [hi, if_true, hvX, not_false_eq_true, hspan, if_neg]
      have hpow : (Nat.card K : ℂ) ^ (d + 1) ≠ 0 := pow_ne_zero _ hq
      field_simp
      ring_nf
  · simp [hi]

/-- EKL Lemma 7.2, level `d`: `(𝓣_{d+1,v} f)^{=d} = L_{span {v}} (f^{=d})` for `v ≠ 0`. -/
theorem polynomialLaplacianV_level
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {v : V} (hv : v ≠ 0)
    (d : ℕ) (f : (V →ₗ[K] W) → ℂ) :
    semanticLevel ψ hψ d (polynomialLaplacianV v d f) =
      laplacianV ψ hψ (Submodule.span K ({v} : Set V))
        (semanticLevel ψ hψ d f) := by
  classical
  have hq : (Nat.card K : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  funext A
  simp only [semanticLevel, laplacianV, Finset.sum_apply, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [semanticCoeff_polynomialLaplacianV ψ hψ hv d f]
  simp_rw [semanticCoeff_semanticLevel]
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro X hX
  by_cases hi : Module.finrank K (LinearMap.range X) = d
  · by_cases hvX : v ∈ LinearMap.range X
    · have hspan : Submodule.span K ({v} : Set V) ≤ LinearMap.range X :=
        Submodule.span_le.mpr (by simpa using hvX)
      simp [hi, hvX, hspan]
    · have hspan : ¬ Submodule.span K ({v} : Set V) ≤ LinearMap.range X := by
        intro h
        apply hvX
        exact h (Submodule.subset_span (by simp))
      simp only [hi, if_true, hvX, not_false_eq_true, hspan, if_neg]
      have hpow : (Nat.card K : ℂ) ^ d ≠ 0 := pow_ne_zero _ hq
      field_simp
      ring_nf
  · simp [hi]

/-- EKL Lemma 7.2 for a hyperplane `W' = ker φ`, level `d + 1`:
`(𝓣_{d+1,W'} f)^{=d+1} = L_{W'} (f^{=d+1})`. -/
theorem polynomialLaplacianW_level_succ
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (φ : Module.Dual K W)
    (hφ : φ ≠ 0) (W' : Submodule K W) (hker : LinearMap.ker φ = W')
    (d : ℕ) (f : (V →ₗ[K] W) → ℂ) :
    semanticLevel ψ hψ (d + 1) (polynomialLaplacianW φ d f) =
      laplacianW ψ hψ W' (semanticLevel ψ hψ (d + 1) f) := by
  classical
  have hq : (Nat.card K : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  have hWtop : W' ≠ (⊤ : Submodule K W) := by
    intro htop
    apply hφ
    apply LinearMap.ker_eq_top.mp
    rw [hker, htop]
  funext A
  simp only [semanticLevel, laplacianW, Finset.sum_apply, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [semanticCoeff_polynomialLaplacianW ψ hψ φ hφ W' hker d f]
  simp_rw [semanticCoeff_semanticLevel]
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro X hX
  by_cases hi : Module.finrank K (LinearMap.range X) = d + 1
  · by_cases hkerX : LinearMap.ker X ≤ W'
    · have hsup : ¬ LinearMap.ker X ⊔ W' = ⊤ := by
        intro htop
        exact ((sup_top_iff_not_le_ker φ hφ W' hker X).mp htop) hkerX
      simp only [hi, hkerX, hsup, hWtop, if_pos, if_neg, if_true, if_false]
      ring
    · have hsup : LinearMap.ker X ⊔ W' = ⊤ :=
        (sup_top_iff_not_le_ker φ hφ W' hker X).mpr hkerX
      simp only [hi, hkerX, hsup, hWtop, if_pos, if_neg, if_true, if_false]
      have hpow : (Nat.card K : ℂ) ^ (d + 1) ≠ 0 := pow_ne_zero _ hq
      field_simp [hpow]
      ring_nf
  · simp [hi]

/-- EKL Lemma 7.2 for a hyperplane `W' = ker φ`, level `d`:
`(𝓣_{d+1,W'} f)^{=d} = L_{W'} (f^{=d})`. -/
theorem polynomialLaplacianW_level
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (φ : Module.Dual K W)
    (hφ : φ ≠ 0) (W' : Submodule K W) (hker : LinearMap.ker φ = W')
    (d : ℕ) (f : (V →ₗ[K] W) → ℂ) :
    semanticLevel ψ hψ d (polynomialLaplacianW φ d f) =
      laplacianW ψ hψ W' (semanticLevel ψ hψ d f) := by
  classical
  have hq : (Nat.card K : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  have hWtop : W' ≠ (⊤ : Submodule K W) := by
    intro htop
    apply hφ
    apply LinearMap.ker_eq_top.mp
    rw [hker, htop]
  funext A
  simp only [semanticLevel, laplacianW, Finset.sum_apply, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [semanticCoeff_polynomialLaplacianW ψ hψ φ hφ W' hker d f]
  simp_rw [semanticCoeff_semanticLevel]
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro X hX
  by_cases hi : Module.finrank K (LinearMap.range X) = d
  · by_cases hkerX : LinearMap.ker X ≤ W'
    · have hsup : ¬ LinearMap.ker X ⊔ W' = ⊤ := by
        intro htop
        exact ((sup_top_iff_not_le_ker φ hφ W' hker X).mp htop) hkerX
      simp only [hi, hkerX, hsup, hWtop, if_pos, if_neg, if_true, if_false]
      ring
    · have hsup : LinearMap.ker X ⊔ W' = ⊤ :=
        (sup_top_iff_not_le_ker φ hφ W' hker X).mpr hkerX
      simp only [hi, hkerX, hsup, hWtop, if_pos, if_neg, if_true, if_false]
      have hpow : (Nat.card K : ℂ) ^ d ≠ 0 := pow_ne_zero _ hq
      field_simp [hpow]
      ring_nf
  · simp [hi]

/-- **EKL Lemma 7.3** for a hyperplane `W' = ker φ`: the derivative `D_{(0, W')→T}` of `f^{=d+1}`
is the level-`d` part of the restriction `(𝓣_{d+1,W'} f)_{(0, W')→T}`. -/
theorem polynomialLaplacianW_restriction_level_shift
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (φ : Module.Dual K W)
    (hφ : φ ≠ 0) (W' : Submodule K W) (hker : LinearMap.ker φ = W')
    (d : ℕ) (T : V →ₗ[K] W) (f : (V →ₗ[K] W) → ℂ) :
    hybridDerivative ψ hψ (⊥ : Submodule K V) W' T
        (semanticLevel ψ hψ (d + 1) f) =
    semanticLevel ψ hψ d
        (restrictFunction (⊥ : Submodule K V) W' T
          (polynomialLaplacianW φ d f)) := by
  classical
  let P : Submodule K V := ⊥
  have hWtop : W' ≠ (⊤ : Submodule K W) := by
    intro htop
    apply hφ
    apply LinearMap.ker_eq_top.mp
    rw [hker, htop]
  have hcoeff (Y : W' →ₗ[K] (V ⧸ P)) :
      semanticCoeff ψ hψ
          (restrictFunction P W' T (polynomialLaplacianW φ d f)) Y =
        ∑ X ∈ Finset.univ.filter
          (fun X : W →ₗ[K] V => restrictionFrequency X P W' = Y),
          semanticCoeff ψ hψ (polynomialLaplacianW φ d f) X *
            traceChar ψ X T := by
    change (traceCharBasis (K := K) (V := V ⧸ P)
        (W := W') ψ hψ).repr
        (fun A' : (V ⧸ P) →ₗ[K] W' =>
          polynomialLaplacianW φ d f
            (W'.subtype.comp (A'.comp P.mkQ) + T)) Y = _
    exact restriction_fourier_coeff ψ hψ (polynomialLaplacianW φ d f) P W' T Y
  have hhyb (g : (V →ₗ[K] W) → ℂ)
      (Y : W' →ₗ[K] (V ⧸ P)) :
      semanticCoeff ψ hψ
          (hybridDerivative ψ hψ P W' T g) Y =
        ∑ X ∈ Finset.univ.filter
          (fun X : W →ₗ[K] V => derivativeRetained X P W'),
          if restrictionFrequency X P W' = Y then
            semanticCoeff ψ hψ g X * traceChar ψ X T else 0 := by
    let b := traceCharBasis (K := K) (V := V ⧸ P)
      (W := W') ψ hψ
    rw [show semanticCoeff ψ hψ
        (hybridDerivative ψ hψ P W' T g) Y =
        b.repr (hybridDerivative ψ hψ P W' T g) Y by rfl]
    rw [show hybridDerivative ψ hψ P W' T g =
        ∑ X ∈ Finset.univ.filter
          (fun X : W →ₗ[K] V => derivativeRetained X P W'),
          (semanticCoeff ψ hψ g X * traceChar ψ X T) •
            b (restrictionFrequency X P W') by
      funext A'
      simp [hybridDerivative, b, traceCharBasis_apply]]
    change b.repr (∑ X ∈ Finset.univ.filter
      (fun X : W →ₗ[K] V => derivativeRetained X P W'),
      (semanticCoeff ψ hψ g X * traceChar ψ X T) •
        b (restrictionFrequency X P W')) Y = _
    rw [map_sum]
    simp_rw [map_smul, Module.Basis.repr_self]
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply]
    apply Finset.sum_congr rfl
    intro X hX
    by_cases he : restrictionFrequency X P W' = Y <;> simp [he]
  have hnonretRank (X : W →ₗ[K] V)
      (hnot : ¬ LinearMap.ker X ≤ W') :
      Module.finrank K (LinearMap.range (restrictionFrequency X P W')) =
        Module.finrank K (LinearMap.range X) := by
    have hsup : LinearMap.ker X ⊔ W' = (⊤ : Submodule K W) :=
      (sup_top_iff_not_le_ker φ hφ W' hker X).mpr hnot
    have hm : W'.map X = LinearMap.range X := by
      have hh := congrArg (Submodule.map X) hsup
      have hz : (LinearMap.ker X).map X = (⊥ : Submodule K V) :=
        LinearMap.le_ker_iff_map.mp le_rfl
      simpa only [Submodule.map_sup, Submodule.map_top, hz, bot_sup_eq] using hh
    rw [restrictionFrequency, LinearMap.range_comp, Submodule.range_subtype,
      Submodule.map_comp, hm]
    exact (Submodule.equivMapOfInjective (⊥ : Submodule K V).mkQ
      (LinearMap.ker_eq_bot.mp (Submodule.ker_mkQ _)) (LinearMap.range X)).finrank_eq.symm
  have hpolyNonret (X : W →ₗ[K] V)
      (hnot : ¬ LinearMap.ker X ≤ W')
      (hrank : Module.finrank K (LinearMap.range X) = d) :
      semanticCoeff ψ hψ (polynomialLaplacianW φ d f) X = 0 := by
    have hsup : LinearMap.ker X ⊔ W' = (⊤ : Submodule K W) :=
      (sup_top_iff_not_le_ker φ hφ W' hker X).mpr hnot
    rw [semanticCoeff_polynomialLaplacianW ψ hψ φ hφ W' hker d f X]
    have hq : (Nat.card K : ℂ) ≠ 0 := by
      exact_mod_cast Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
    simp only [hsup, if_pos]
    rw [hrank]
    field_simp [hq]
    ring_nf
  have hderiv :
      hybridDerivative ψ hψ P W' T f =
        hybridDerivative ψ hψ P W' T (polynomialLaplacianW φ d f) := by
    funext A'
    simp only [hybridDerivative, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro X hX
    have hret : derivativeRetained X P W' := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hX
    have hkerX : LinearMap.ker X ≤ W' := by
      intro w hw
      apply hret.2
      exact hw
    rw [semanticCoeff_polynomialLaplacianW ψ hψ φ hφ W' hker d f X]
    have hsup : ¬ LinearMap.ker X ⊔ W' = (⊤ : Submodule K W) := by
      intro htop
      exact ((sup_top_iff_not_le_ker φ hφ W' hker X).mp htop) hkerX
    simp [hkerX, hsup, hWtop]
  have hdim : Module.finrank K W' + 1 = Module.finrank K W := by
    have hdim' := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
    rw [hker] at hdim'
    exact hdim'
  have hdegree : d +
      (Module.finrank K P + (Module.finrank K W - Module.finrank K W')) = d + 1 := by
    have hP : Module.finrank K P = 0 := by simp [P]
    rw [hP]
    omega
  have hshift := hybridDerivative_degree_shift ψ hψ f P W' T d
  rw [hdegree] at hshift
  rw [hshift, hderiv]
  apply (traceCharBasis (K := K) (V := V ⧸ P)
    (W := W') ψ hψ).repr.injective
  apply Finsupp.ext
  intro Y
  change semanticCoeff ψ hψ
      (semanticLevel ψ hψ d
        (hybridDerivative ψ hψ P W' T
          (polynomialLaplacianW φ d f))) Y =
    semanticCoeff ψ hψ
      (semanticLevel ψ hψ d
        (restrictFunction P W' T
          (polynomialLaplacianW φ d f))) Y
  rw [semanticCoeff_semanticLevel, semanticCoeff_semanticLevel]
  by_cases hy : Module.finrank K (LinearMap.range Y) = d
  · simp only [if_pos hy]
    rw [hhyb, hcoeff]
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro X hX
    by_cases hret : derivativeRetained X P W'
    · have hkerX : LinearMap.ker X ≤ W' := by
        intro w hw
        apply hret.2
        exact hw
      by_cases he : restrictionFrequency X P W' = Y
      · simp [hret, hkerX, he]
      · simp [hret, hkerX, he]
    · have hnot : ¬ LinearMap.ker X ≤ W' := by
        intro hle
        apply hret
        constructor
        · exact bot_le
        · intro w hw
          exact hle hw
      by_cases he : restrictionFrequency X P W' = Y
      · have hrank := hnonretRank X hnot
        have hxi : Module.finrank K (LinearMap.range X) = d := by
          rw [← hrank, he]
          exact hy
        simp only [if_neg hret, if_pos he]
        rw [hpolyNonret X hnot hxi]
        simp
      · simp [hret, he]
  · simp [hy]

/-- `D_{span {v}→T} (f^{=d+1}) = (D_{span {v}→T} (𝓣_{d+1,v} f))^{=d}`: the analogue of
EKL Lemma 7.3 with the derivative of `𝓣 f` in place of its restriction. It is a step in the
proof of `polynomialLaplacianV_restriction_level_shift`. -/
theorem polynomialLaplacianV_hybridDerivative_level_shift
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {v : V} (hv : v ≠ 0)
    (d : ℕ) (T : V →ₗ[K] W) (f : (V →ₗ[K] W) → ℂ) :
    hybridDerivative ψ hψ (Submodule.span K ({v} : Set V)) ⊤ T
        (semanticLevel ψ hψ (d + 1) f) =
      semanticLevel ψ hψ d
        (hybridDerivative ψ hψ (Submodule.span K ({v} : Set V)) ⊤ T
          (polynomialLaplacianV v d f)) := by
  have hderiv :
      hybridDerivative ψ hψ (Submodule.span K ({v} : Set V)) ⊤ T f =
        hybridDerivative ψ hψ (Submodule.span K ({v} : Set V)) ⊤ T
          (polynomialLaplacianV v d f) := by
    classical
    funext A'
    simp only [hybridDerivative, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro X hX
    have hret : derivativeRetained X (Submodule.span K ({v} : Set V)) ⊤ := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hX
    have hspan : Submodule.span K ({v} : Set V) ≤ LinearMap.range X := hret.1
    have hvX : v ∈ LinearMap.range X := by
      exact hspan (Submodule.subset_span (by simp))
    rw [semanticCoeff_polynomialLaplacianV ψ hψ hv d f X]
    simp [hvX]
  have hshift := hybridDerivative_degree_shift ψ hψ f
    (Submodule.span K ({v} : Set V)) ⊤ T d
  have hdegree : d +
      (Module.finrank K (Submodule.span K ({v} : Set V)) +
        (Module.finrank K W - Module.finrank K (⊤ : Submodule K W))) = d + 1 := by
    rw [finrank_span_singleton hv, finrank_top]
    omega
  rw [hdegree] at hshift
  rw [hshift, hderiv]

/-- **EKL Lemma 7.3** for a line `span {v}`: the derivative `D_{span {v}→T}` of `f^{=d+1}` is the
level-`d` part of the restriction `(𝓣_{d+1,v} f)_{(span {v}, W)→T}`. -/
theorem polynomialLaplacianV_restriction_level_shift
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {v : V} (hv : v ≠ 0)
    (d : ℕ) (T : V →ₗ[K] W) (f : (V →ₗ[K] W) → ℂ) :
    hybridDerivative ψ hψ (Submodule.span K ({v} : Set V)) ⊤ T
        (semanticLevel ψ hψ (d + 1) f) =
    semanticLevel ψ hψ d
        (restrictFunction (Submodule.span K ({v} : Set V)) ⊤ T
          (polynomialLaplacianV v d f)) := by
  classical
  let P : Submodule K V := Submodule.span K ({v} : Set V)
  have hcoeff (Y : (⊤ : Submodule K W) →ₗ[K] (V ⧸ P)) :
      semanticCoeff ψ hψ
          (restrictFunction P ⊤ T (polynomialLaplacianV v d f)) Y =
        ∑ X ∈ Finset.univ.filter
          (fun X : W →ₗ[K] V => restrictionFrequency X P ⊤ = Y),
          semanticCoeff ψ hψ (polynomialLaplacianV v d f) X *
            traceChar ψ X T := by
    change (traceCharBasis (K := K) (V := V ⧸ P)
        (W := (⊤ : Submodule K W)) ψ hψ).repr
        (fun A' : (V ⧸ P) →ₗ[K] (⊤ : Submodule K W) =>
          polynomialLaplacianV v d f
            ((⊤ : Submodule K W).subtype.comp (A'.comp P.mkQ) + T)) Y = _
    exact restriction_fourier_coeff ψ hψ (polynomialLaplacianV v d f) P ⊤ T Y
  have hhyb (g : (V →ₗ[K] W) → ℂ)
      (Y : (⊤ : Submodule K W) →ₗ[K] (V ⧸ P)) :
      semanticCoeff ψ hψ
          (hybridDerivative ψ hψ P ⊤ T g) Y =
        ∑ X ∈ Finset.univ.filter
          (fun X : W →ₗ[K] V => derivativeRetained X P ⊤),
          if restrictionFrequency X P ⊤ = Y then
            semanticCoeff ψ hψ g X * traceChar ψ X T else 0 := by
    let b := traceCharBasis (K := K) (V := V ⧸ P)
      (W := (⊤ : Submodule K W)) ψ hψ
    rw [show semanticCoeff ψ hψ
        (hybridDerivative ψ hψ P ⊤ T g) Y =
        b.repr (hybridDerivative ψ hψ P ⊤ T g) Y by rfl]
    rw [show hybridDerivative ψ hψ P ⊤ T g =
        ∑ X ∈ Finset.univ.filter
          (fun X : W →ₗ[K] V => derivativeRetained X P ⊤),
          (semanticCoeff ψ hψ g X * traceChar ψ X T) •
            b (restrictionFrequency X P ⊤) by
      funext A'
      simp [hybridDerivative, b, traceCharBasis_apply]]
    change b.repr (∑ X ∈ Finset.univ.filter
      (fun X : W →ₗ[K] V => derivativeRetained X P ⊤),
      (semanticCoeff ψ hψ g X * traceChar ψ X T) •
        b (restrictionFrequency X P ⊤)) Y = _
    rw [map_sum]
    simp_rw [map_smul, Module.Basis.repr_self]
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply]
    apply Finset.sum_congr rfl
    intro X hX
    by_cases he : restrictionFrequency X P ⊤ = Y <;> simp [he]

  have hnonretRank (X : W →ₗ[K] V)
      (hnot : ¬ P ≤ LinearMap.range X) :
      Module.finrank K (LinearMap.range (restrictionFrequency X P ⊤)) =
        Module.finrank K (LinearMap.range X) := by
    have hvX : v ∉ LinearMap.range X := by
      intro hvX
      apply hnot
      exact Submodule.span_le.mpr (by simpa using hvX)
    have hdis : LinearMap.range X ⊓ P = ⊥ := by
      exact (Submodule.disjoint_span_singleton_of_notMem hvX).eq_bot
    have hk : LinearMap.ker (P.mkQ.comp X) = LinearMap.ker X := by
      ext w
      simp only [LinearMap.mem_ker, LinearMap.comp_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hw
        have hz : X w ∈ LinearMap.range X ⊓ P :=
          ⟨⟨w, rfl⟩, hw⟩
        rw [hdis] at hz
        exact hz
      · intro hw
        rw [hw]
        exact P.zero_mem
    have hr : LinearMap.range (restrictionFrequency X P ⊤) =
        LinearMap.range (P.mkQ.comp X) := by
      simp only [restrictionFrequency, LinearMap.range_comp,
        Submodule.range_subtype, Submodule.map_top]
    rw [hr]
    have h1 := LinearMap.finrank_range_add_finrank_ker (P.mkQ.comp X)
    have h2 := LinearMap.finrank_range_add_finrank_ker X
    rw [hk] at h1
    omega

  have hpolyNonret (X : W →ₗ[K] V)
      (hnot : ¬ P ≤ LinearMap.range X)
      (hrank : Module.finrank K (LinearMap.range X) = d) :
      semanticCoeff ψ hψ (polynomialLaplacianV v d f) X = 0 := by
    have hvX : v ∉ LinearMap.range X := by
      intro hvX
      apply hnot
      exact Submodule.span_le.mpr (by simpa using hvX)
    rw [semanticCoeff_polynomialLaplacianV ψ hψ hv d f X]
    have hq : (Nat.card K : ℂ) ≠ 0 := by
      exact_mod_cast Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
    simp only [if_pos hvX]
    rw [hrank]
    field_simp [hq]
    ring_nf

  rw [polynomialLaplacianV_hybridDerivative_level_shift ψ hψ hv d T f]
  apply (traceCharBasis (K := K) (V := V ⧸ P)
    (W := (⊤ : Submodule K W)) ψ hψ).repr.injective
  apply Finsupp.ext
  intro Y
  change semanticCoeff ψ hψ
      (semanticLevel ψ hψ d
        (hybridDerivative ψ hψ P ⊤ T
          (polynomialLaplacianV v d f))) Y =
    semanticCoeff ψ hψ
      (semanticLevel ψ hψ d
        (restrictFunction P ⊤ T
          (polynomialLaplacianV v d f))) Y
  rw [semanticCoeff_semanticLevel, semanticCoeff_semanticLevel]
  by_cases hy : Module.finrank K (LinearMap.range Y) = d
  · simp only [if_pos hy]
    rw [hhyb, hcoeff]
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro X hX
    by_cases hret : derivativeRetained X P ⊤
    · by_cases he : restrictionFrequency X P ⊤ = Y
      · simp [hret, he]
      · simp [hret, he]
    · have hnot : ¬ P ≤ LinearMap.range X := by
        intro hP
        exact hret ⟨hP, le_top⟩
      by_cases he : restrictionFrequency X P ⊤ = Y
      · have hrank := hnonretRank X hnot
        have hxi : Module.finrank K (LinearMap.range X) = d := by
          rw [← hrank, he]
          exact hy
        simp only [if_neg hret, if_pos he]
        rw [hpolyNonret X hnot hxi]
        simp
      · simp [hret, he]
  · simp [hy]

end Grassmann.EKL
