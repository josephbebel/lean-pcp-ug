import Grassmann.EKL.F2.Bound
import Grassmann.EKL.Semantic.Parseval

/-!
# EKL Lemma F2: the summed-frequency bound

This file proves `f2_summed_frequency_bound`, the second part of the bound on the `𝓕₂` terms
(here called Lemma F2) in Section 5 of Ellis–Kindler–Lifshitz (EKL), *An analogue of Bonami's
Lemma for functions on spaces of linear maps, and 2-2 Games*: summed
over all frequencies `X`, the squared contribution of the pairs `(Y, X - Y)` satisfying
`f2Predicate` (images of `X, Y, X - Y` meeting nontrivially, or kernels not spanning) is bounded by
`∑_{(i,j) ≠ (0,0)} q^{7d(i+j)} ∑_{dim P = i, codim H = j} ‖(L_P ∘ L_H f)²‖₂²`. It follows from the
pointwise bound of `Grassmann.EKL.F2.Bound` by Parseval.
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical BigOperators ComplexConjugate InnerProductSpace

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance f2SummedFiniteFrequency : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun X : W →ₗ[K] V => (X : W → V)) DFunLike.coe_injective
local instance f2SummedFintypeFrequency : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance f2SummedFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun X : V →ₗ[K] W => (X : V → W)) DFunLike.coe_injective
local instance f2SummedFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance f2SummedFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance f2SummedFintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _

/-- **EKL Lemma F2, summed form.**  If every coefficient `semanticCoeff ψ hψ f Y` with
`rank Y > d` vanishes, then
`∑_X |∑_{Y : f2Predicate X Y (X - Y)} f̂(Y) f̂(X - Y)|²` is at most the sum over
`(i, j) ≠ (0, 0)` with `i, j ≤ d` of `q^{7d(i+j)}` times the sum over `P ≤ V` of dimension `i`
and `H ≤ W` of codimension `j` of `‖(laplacianV ψ hψ P (laplacianW ψ hψ H f))²‖₂²`. -/
theorem f2_summed_frequency_bound
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → semanticCoeff ψ hψ f Y = 0) :
    ∑ X : W →ₗ[K] V,
        ‖∑ Y : W →ₗ[K] V,
          if f2Predicate X Y (X - Y) then
            semanticCoeff ψ hψ f Y * semanticCoeff ψ hψ f (X - Y) else 0‖ ^ 2 ≤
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
  classical
  let c : Submodule K V → Submodule K W → (V →ₗ[K] W) → ℂ := fun P H A =>
    laplacianV ψ hψ P (laplacianW ψ hψ H f) A *
      laplacianV ψ hψ P (laplacianW ψ hψ H f) A
  have hpoint : ∀ X : W →ₗ[K] V,
      ‖∑ Y : W →ₗ[K] V,
          if f2Predicate X Y (X - Y) then
            semanticCoeff ψ hψ f Y * semanticCoeff ψ hψ f (X - Y) else 0‖ ^ 2 ≤
        ∑ i ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.range (d + 1),
            if i = 0 ∧ j = 0 then 0 else
              ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                    P ≤ LinearMap.range X ∧ Module.finrank K P = i),
                  ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                      LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j),
                    (Nat.card K : ℝ) ^ (7 * d * (i + j)) *
                      ‖semanticCoeff ψ hψ (fun A => c P H A) X‖ ^ 2 := by
    intro X
    simpa [c] using f2_fixed_frequency_bound ψ hψ f d hdeg X
  calc
    (∑ X : W →ₗ[K] V,
        ‖∑ Y : W →ₗ[K] V,
          if f2Predicate X Y (X - Y) then
            semanticCoeff ψ hψ f Y * semanticCoeff ψ hψ f (X - Y) else 0‖ ^ 2) ≤
      ∑ X : W →ₗ[K] V,
        ∑ i ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.range (d + 1),
            if i = 0 ∧ j = 0 then 0 else
              ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                    P ≤ LinearMap.range X ∧ Module.finrank K P = i),
                  ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                      LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j),
                    (Nat.card K : ℝ) ^ (7 * d * (i + j)) *
                      ‖semanticCoeff ψ hψ (fun A => c P H A) X‖ ^ 2 := by
        exact Finset.sum_le_sum (fun X _ => hpoint X)
    _ ≤ _ := by
      let g : Submodule K V → Submodule K W → (W →ₗ[K] V) → ℝ := fun P H X =>
        ‖semanticCoeff ψ hψ (fun A => c P H A) X‖ ^ 2
      let w : ℕ → ℕ → ℝ := fun i j => (Nat.card K : ℝ) ^ (7 * d * (i + j))
      have hfilter (X : W →ₗ[K] V) (i j : ℕ) :
          (∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
              P ≤ LinearMap.range X ∧ Module.finrank K P = i),
            ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j),
              g P H X) =
          ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
              Module.finrank K P = i),
            ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                Module.finrank K (W ⧸ H) = j),
              if P ≤ LinearMap.range X ∧ LinearMap.ker X ≤ H then g P H X else 0 := by
        simp only [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro P hP
        by_cases hPr : P ≤ LinearMap.range X
        · by_cases hPi : Module.finrank K P = i
          · simp only [hPr, hPi, true_and, ite_true]
            apply Finset.sum_congr rfl
            intro H hH
            by_cases hHr : LinearMap.ker X ≤ H
            · simp [hHr]
            · simp [hHr]
          · simp [hPr, hPi]
        · simp [hPr]
      have hparseval (P : Submodule K V) (H : Submodule K W) :
          (∑ X : W →ₗ[K] V, g P H X) = l2NormSq (fun A => c P H A) := by
        dsimp [g]
        rw [← semantic_parseval ψ hψ]
      let T : (W →ₗ[K] V) → ℕ → ℕ → ℝ := fun X i j =>
        if i = 0 ∧ j = 0 then 0 else
          ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
              P ≤ LinearMap.range X ∧ Module.finrank K P = i),
            ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j),
              w i j * g P H X
      change (∑ X : W →ₗ[K] V,
          ∑ i ∈ Finset.range (d + 1),
            ∑ j ∈ Finset.range (d + 1), T X i j) ≤ _
      have hReorder :
          (∑ X : W →ₗ[K] V,
            ∑ i ∈ Finset.range (d + 1),
              ∑ j ∈ Finset.range (d + 1), T X i j) =
            ∑ i ∈ Finset.range (d + 1),
              ∑ j ∈ Finset.range (d + 1),
                ∑ X : W →ₗ[K] V, T X i j := by
        calc
          _ = ∑ i ∈ Finset.range (d + 1),
              ∑ X : W →ₗ[K] V,
                ∑ j ∈ Finset.range (d + 1), T X i j := by
            rw [Finset.sum_comm]
          _ = _ := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.sum_comm]
      rw [hReorder]
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      by_cases h00 : i = 0 ∧ j = 0
      · simp [T, h00]
      · simp only [T, h00, ite_false]
        have hweighted (X : W →ₗ[K] V) :
            (∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                P ≤ LinearMap.range X ∧ Module.finrank K P = i),
              ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                  LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j),
                w i j * g P H X) =
              w i j *
                (∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                    Module.finrank K P = i),
                  ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                      Module.finrank K (W ⧸ H) = j),
                    if P ≤ LinearMap.range X ∧ LinearMap.ker X ≤ H then
                      g P H X else 0) := by
          calc
            _ = ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                P ≤ LinearMap.range X ∧ Module.finrank K P = i),
                w i j *
                  (∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                    LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j),
                    g P H X) := by
              apply Finset.sum_congr rfl
              intro P hP
              rw [← Finset.mul_sum]
            _ = w i j *
                (∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                    P ≤ LinearMap.range X ∧ Module.finrank K P = i),
                  ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                    LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j),
                    g P H X) := by
              rw [← Finset.mul_sum]
            _ = _ := by rw [hfilter]
        have hguard (X : W →ₗ[K] V) (P : Submodule K V) (H : Submodule K W) :
            (if P ≤ LinearMap.range X ∧ LinearMap.ker X ≤ H then
                g P H X else 0) ≤ g P H X := by
          by_cases h : P ≤ LinearMap.range X ∧ LinearMap.ker X ≤ H
          · simp [h]
          · simp [h]
            dsimp [g]
            positivity
        have hinc :
            (∑ X : W →ₗ[K] V,
              ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                  Module.finrank K P = i),
                ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                    Module.finrank K (W ⧸ H) = j),
                  if P ≤ LinearMap.range X ∧ LinearMap.ker X ≤ H then
                    g P H X else 0) ≤
              ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                  Module.finrank K P = i),
                ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                    Module.finrank K (W ⧸ H) = j),
                  ∑ X : W →ₗ[K] V, g P H X := by
          calc
            _ = ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                  Module.finrank K P = i),
                ∑ X : W →ₗ[K] V,
                  ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                    Module.finrank K (W ⧸ H) = j),
                    if P ≤ LinearMap.range X ∧ LinearMap.ker X ≤ H then
                      g P H X else 0 := by
              rw [Finset.sum_comm]
            _ = ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                  Module.finrank K P = i),
                ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                    Module.finrank K (W ⧸ H) = j),
                  ∑ X : W →ₗ[K] V,
                    if P ≤ LinearMap.range X ∧ LinearMap.ker X ≤ H then
                      g P H X else 0 := by
              apply Finset.sum_congr rfl
              intro P hP
              rw [Finset.sum_comm]
            _ ≤ _ := by
              apply Finset.sum_le_sum
              intro P hP
              apply Finset.sum_le_sum
              intro H hH
              apply Finset.sum_le_sum
              intro X hX
              exact hguard X P H
        rw [show (∑ X : W →ₗ[K] V,
            ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                P ≤ LinearMap.range X ∧ Module.finrank K P = i),
              ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                  LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j),
                w i j * g P H X) =
            ∑ X : W →ₗ[K] V,
              w i j *
                (∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                    Module.finrank K P = i),
                  ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                      Module.finrank K (W ⧸ H) = j),
                    if P ≤ LinearMap.range X ∧ LinearMap.ker X ≤ H then
                      g P H X else 0) by
          apply Finset.sum_congr rfl
          intro X hX
          exact hweighted X]
        rw [← Finset.mul_sum]
        change w i j * _ ≤ w i j * _
        calc
          w i j *
                (∑ X : W →ₗ[K] V,
                  ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                      Module.finrank K P = i),
                    ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                        Module.finrank K (W ⧸ H) = j),
                      if P ≤ LinearMap.range X ∧ LinearMap.ker X ≤ H then
                        g P H X else 0) ≤
              w i j *
                (∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                    Module.finrank K P = i),
                  ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                      Module.finrank K (W ⧸ H) = j),
                    ∑ X : W →ₗ[K] V, g P H X) := by
            apply mul_le_mul_of_nonneg_left hinc
            dsimp [w]
            positivity
          _ = w i j *
                (∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                    Module.finrank K P = i),
                  ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                      Module.finrank K (W ⧸ H) = j),
                    l2NormSq (fun A => c P H A)) := by
            congr 1
            apply Finset.sum_congr rfl
            intro P hP
            apply Finset.sum_congr rfl
            intro H hH
            exact hparseval P H
          _ = _ := by rfl

end Grassmann.EKL
