import Grassmann.EKL.F1.CubeEncoding
import Grassmann.EKL.F2.SummedBound
import Grassmann.EKL.Semantic.CoeffProduct
import Grassmann.EKL.Semantic.Parseval
import Grassmann.EKL.F1.DegreeReduction

/-!
# EKL: the fourth-moment degree-reduction bound

This file proves `degree_reduction_fourth_moment_bound`, the inductive-step estimate of
Ellis–Kindler–Lifshitz (EKL), *An analogue of Bonami's Lemma for functions on spaces of linear
maps, and 2-2 Games*: for `f` on `𝓛(V, W)` of degree at most `d`,

    ‖f²‖₂² ≤ 162 q^{6d²} ‖f‖₂⁴ + 2 ∑_{(i,j) ≠ (0,0)} q^{7d(i+j)} ∑_{dim P = i, codim H = j}
                ‖(L_P ∘ L_H f)²‖₂² ,

where `q = |K|` and `L_P = laplacianV ψ hψ P`, `L_H = laplacianW ψ hψ H`. The square of `f` is
expanded over pairs of frequencies `(Y, Z)` with `Y + Z = X`; the pairs in `𝓕₁(X)` (Lemma F1,
`degreeReduction_F1`) give the first term, and the remaining pairs, which satisfy
`f2Predicate`, give the second (`f2_summed_frequency_bound`).
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical BigOperators ComplexConjugate InnerProductSpace

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance degreeBoundFiniteFrequency : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun X : W →ₗ[K] V => (X : W → V)) DFunLike.coe_injective
local instance degreeBoundFintypeFrequency : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance degreeBoundFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun X : V →ₗ[K] W => (X : V → W)) DFunLike.coe_injective
local instance degreeBoundFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance degreeBoundFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance degreeBoundFintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _

/-- Summing over the pairs of `F1Set X` that fail `f2Predicate` is summing over `Y` with
`Z = X - Y` such that `F1Predicate X Y (X - Y)` holds and `f2Predicate X Y (X - Y)` fails. -/
lemma f1_pair_reindex_filtered
    (X : W →ₗ[K] V) (u : (W →ₗ[K] V) → (W →ₗ[K] V) → ℂ) :
    (∑ p ∈ F1Set X,
        if f2Predicate X p.1 p.2 then 0 else u p.1 p.2) =
      ∑ Y : W →ₗ[K] V,
        if F1Predicate X Y (X - Y) ∧ ¬ f2Predicate X Y (X - Y) then
          u Y (X - Y) else 0 := by
  classical
  let h : (W →ₗ[K] V) → (W →ₗ[K] V) → ℂ := fun Y Z =>
    if Y + Z = X ∧ F1Predicate X Y Z ∧ ¬ f2Predicate X Y Z then
      u Y Z else 0
  have hprod :
      (∑ Y : W →ₗ[K] V, ∑ Z : W →ₗ[K] V, h Y Z) =
        ∑ Y : W →ₗ[K] V,
          if F1Predicate X Y (X - Y) ∧ ¬ f2Predicate X Y (X - Y) then
            u Y (X - Y) else 0 := by
    apply Finset.sum_congr rfl
    intro Y hY
    rw [Finset.sum_eq_single (X - Y)]
    · dsimp [h]
      have hsum : Y + (X - Y) = X := by abel
      by_cases hF : F1Predicate X Y (X - Y) <;>
        by_cases h2 : f2Predicate X Y (X - Y) <;> simp [hsum, hF, h2]
    · intro Z hZ hZX
      dsimp [h]
      have hsum : Y + Z ≠ X := by
        intro he
        apply hZX
        calc
          Z = (Y + Z) - Y := by abel
          _ = X - Y := by rw [he]
      simp [hsum]
    · simp [h]
  calc
    _ = ∑ Y : W →ₗ[K] V, ∑ Z : W →ₗ[K] V,
        if Y + Z = X ∧ F1Predicate X Y Z ∧ ¬ f2Predicate X Y Z then
          u Y Z else 0 := by
      rw [show F1Set X =
          (Finset.univ.product Finset.univ).filter
            (fun p : (W →ₗ[K] V) × (W →ₗ[K] V) => F1Predicate X p.1 p.2) by
        ext p
        simp [F1Set]]
      rw [Finset.sum_filter, ← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hF : F1Predicate X p.1 p.2
      · have hsum : p.1 + p.2 = X := hF.1
        by_cases h2 : f2Predicate X p.1 p.2 <;>
          simp [hsum, hF, h2]
      · simp [hF]
    _ = _ := hprod

/-- **The EKL degree-reduction bound.**  If every coefficient `semanticCoeff ψ hψ f Y` with
`rank Y > d` vanishes, then `‖f²‖₂²` is at most `162 q^{6d²} ‖f‖₂⁴` plus twice the sum over
`(i, j) ≠ (0, 0)` with `i, j ≤ d` of `q^{7d(i+j)}` times the sum over `P ≤ V` of dimension `i`
and `H ≤ W` of codimension `j` of `‖(laplacianV ψ hψ P (laplacianW ψ hψ H f))²‖₂²`. -/
theorem degree_reduction_fourth_moment_bound
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → semanticCoeff ψ hψ f Y = 0) :
    l2NormSq (fun A => f A * f A) ≤
      162 * (Nat.card K : ℝ) ^ (6 * d ^ 2) * (l2NormSq f) ^ 2 +
      2 * ∑ i ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range (d + 1),
          if i = 0 ∧ j = 0 then 0 else
            (Nat.card K : ℝ) ^ (7 * d * (i + j)) *
              ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                  Module.finrank K P = i),
                ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                    Module.finrank K (W ⧸ H) = j),
                  l2NormSq (fun A =>
                    laplacianV ψ hψ P (laplacianW ψ hψ H f) A *
                      laplacianV ψ hψ P (laplacianW ψ hψ H f) A) := by
  classical
  let coeff : (W →ₗ[K] V) → ℂ := fun Y => semanticCoeff ψ hψ f Y
  let g : (W →ₗ[K] V) → ℝ := fun Y => ‖coeff Y‖
  have hgdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → g Y = 0 := by
    intro Y hY
    dsimp [g, coeff]
    rw [hdeg Y hY, norm_zero]
  have hparseval : l2NormSq f = ∑ Y : W →ₗ[K] V, g Y ^ 2 := by
    dsimp [g, coeff]
    exact semantic_parseval ψ hψ f
  let f1res (X : W →ₗ[K] V) : ℂ :=
    ∑ Y : W →ₗ[K] V,
      if F1Predicate X Y (X - Y) ∧ ¬ f2Predicate X Y (X - Y) then
        coeff Y * coeff (X - Y) else 0
  let f2part (X : W →ₗ[K] V) : ℂ :=
    ∑ Y : W →ₗ[K] V,
      if f2Predicate X Y (X - Y) then coeff Y * coeff (X - Y) else 0
  have hcover : ∀ X Y : W →ₗ[K] V,
      ¬ F1Predicate X Y (X - Y) → f2Predicate X Y (X - Y) := by
    intro X Y hF
    by_contra h2
    simp [f2Predicate] at h2
    have hsum : Y + (X - Y) = X := by abel
    have hI : LinearMap.range Y ⊓ LinearMap.range (X - Y) ⊓
        LinearMap.range X = ⊥ := by
      simpa [inf_assoc, inf_left_comm, inf_comm] using h2.1
    have hK : LinearMap.ker Y ⊔ LinearMap.ker (X - Y) ⊔
        LinearMap.ker X = ⊤ := by
      simpa [sup_assoc, sup_left_comm, sup_comm] using h2.2
    obtain ⟨Y', Z', hY', hZ', hsum', hrank⟩ :=
      degreeReduction_F1 X Y (X - Y) hsum hI hK
    apply hF
    exact ⟨hsum, ⟨Y', Z', hY', hZ', hsum', hrank⟩⟩
  have hsplit (X : W →ₗ[K] V) :
      ∑ Y : W →ₗ[K] V, coeff Y * coeff (X - Y) = f1res X + f2part X := by
    dsimp [f1res, f2part]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro Y hY
    by_cases h2 : f2Predicate X Y (X - Y)
    · simp [f1res, f2part, h2]
    · have hF : F1Predicate X Y (X - Y) := by
        by_contra hF
        exact h2 (hcover X Y hF)
      simp [f1res, f2part, h2, hF]
  let m1 (X : W →ₗ[K] V) : ℝ :=
    ∑ p ∈ F1Set X, |g p.1 * g p.2|
  have hresnorm (X : W →ₗ[K] V) :
      ‖f1res X‖ ≤ m1 X := by
    rw [show f1res X =
        ∑ p ∈ F1Set X,
          if f2Predicate X p.1 p.2 then 0 else coeff p.1 * coeff p.2 by
      dsimp [f1res]
      exact (f1_pair_reindex_filtered X
        (fun Y Z => coeff Y * coeff Z)).symm]
    calc
      _ ≤ ∑ p ∈ F1Set X,
          ‖if f2Predicate X p.1 p.2 then 0 else coeff p.1 * coeff p.2‖ := by
        exact norm_sum_le _ _
      _ ≤ m1 X := by
        apply Finset.sum_le_sum
        intro p hp
        by_cases h2 : f2Predicate X p.1 p.2
        · simp [h2]
          positivity
        · simp [h2, m1, g, coeff, norm_mul]
  have hpoint (X : W →ₗ[K] V) :
      ‖∑ Y : W →ₗ[K] V, coeff Y * coeff (X - Y)‖ ^ 2 ≤
        2 * (m1 X) ^ 2 + 2 * ‖f2part X‖ ^ 2 := by
    rw [hsplit X]
    have hn : ‖f1res X + f2part X‖ ≤
        ‖f1res X‖ + ‖f2part X‖ := norm_add_le _ _
    have hsq : ‖f1res X + f2part X‖ ^ 2 ≤
        (‖f1res X‖ + ‖f2part X‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hn
    calc
      ‖f1res X + f2part X‖ ^ 2 ≤
          (‖f1res X‖ + ‖f2part X‖) ^ 2 := hsq
      _ ≤ 2 * (m1 X) ^ 2 + 2 * ‖f2part X‖ ^ 2 := by
        have hm : 0 ≤ m1 X := by
          dsimp [m1]
          positivity
        have hab : ‖f1res X‖ * ‖f2part X‖ ≤
            m1 X * ‖f2part X‖ :=
          mul_le_mul_of_nonneg_right (hresnorm X) (norm_nonneg _)
        have ha2 : ‖f1res X‖ ^ 2 ≤ (m1 X) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) hm).2 (hresnorm X)
        calc
          (‖f1res X‖ + ‖f2part X‖) ^ 2 =
              ‖f1res X‖ ^ 2 + 2 * (‖f1res X‖ * ‖f2part X‖) +
                ‖f2part X‖ ^ 2 := by ring
          _ ≤ (m1 X) ^ 2 + 2 * (m1 X * ‖f2part X‖) +
                ‖f2part X‖ ^ 2 := by gcongr
          _ ≤ 2 * (m1 X) ^ 2 + 2 * ‖f2part X‖ ^ 2 := by
            nlinarith [sq_nonneg (m1 X - ‖f2part X‖)]
  have hf1 := f1_helper_bound (K := K) (V := V) (W := W) g d hgdeg
  have hf2 := f2_summed_frequency_bound (K := K) (V := V) (W := W)
    ψ hψ f d hdeg
  have hsum :
      (∑ X : W →ₗ[K] V, ‖∑ Y : W →ₗ[K] V,
          coeff Y * coeff (X - Y)‖ ^ 2) ≤
        2 * (∑ X : W →ₗ[K] V, (m1 X) ^ 2) +
          2 * (∑ X : W →ₗ[K] V, ‖f2part X‖ ^ 2) := by
    calc
      _ ≤ ∑ X : W →ₗ[K] V,
          (2 * (m1 X) ^ 2 + 2 * ‖f2part X‖ ^ 2) := by
        exact Finset.sum_le_sum (fun X _ => hpoint X)
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hf1' :
      (∑ X : W →ₗ[K] V, (m1 X) ^ 2) ≤
        81 * (Nat.card K : ℝ) ^ (6 * d ^ 2) *
          (∑ Y : W →ₗ[K] V, g Y ^ 2) ^ 2 := by
    simpa [m1] using hf1
  have hf2' :
      (∑ X : W →ₗ[K] V, ‖f2part X‖ ^ 2) ≤
        ∑ i ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.range (d + 1),
            if i = 0 ∧ j = 0 then 0 else
              (Nat.card K : ℝ) ^ (7 * d * (i + j)) *
                ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                    Module.finrank K P = i),
                  ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                      Module.finrank K (W ⧸ H) = j),
                    l2NormSq (fun A =>
                      laplacianV ψ hψ P (laplacianW ψ hψ H f) A *
                        laplacianV ψ hψ P (laplacianW ψ hψ H f) A) := by
    simpa [f2part, coeff] using hf2
  rw [semantic_parseval ψ hψ (fun A => f A * f A)]
  calc
    _ = ∑ X : W →ₗ[K] V, ‖∑ Y : W →ₗ[K] V,
          coeff Y * coeff (X - Y)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro X hX
      rw [semanticCoeff_mul ψ hψ f f X]
    _ ≤ 2 * (∑ X : W →ₗ[K] V, (m1 X) ^ 2) +
          2 * (∑ X : W →ₗ[K] V, ‖f2part X‖ ^ 2) := by
      exact hsum
    _ ≤ 2 * (81 * (Nat.card K : ℝ) ^ (6 * d ^ 2) *
          (∑ Y : W →ₗ[K] V, g Y ^ 2) ^ 2) +
          2 * (∑ X : W →ₗ[K] V, ‖f2part X‖ ^ 2) := by
      gcongr
    _ ≤ 2 * (81 * (Nat.card K : ℝ) ^ (6 * d ^ 2) *
          (∑ Y : W →ₗ[K] V, g Y ^ 2) ^ 2) +
          2 * (∑ i ∈ Finset.range (d + 1),
            ∑ j ∈ Finset.range (d + 1),
              if i = 0 ∧ j = 0 then 0 else
                (Nat.card K : ℝ) ^ (7 * d * (i + j)) *
                  ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                      Module.finrank K P = i),
                    ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                        Module.finrank K (W ⧸ H) = j),
                      l2NormSq (fun A =>
                        laplacianV ψ hψ P (laplacianW ψ hψ H f) A *
                          laplacianV ψ hψ P (laplacianW ψ hψ H f) A)) := by
      gcongr
    _ = _ := by
      rw [← hparseval]
      ring

end Grassmann.EKL
