import Invariance.FKMW.SimilarSlices.Cube.MeanHalf
open Finset

/-!
# Sharp cube `2 → 4` hypercontractivity

The sharp `2 → 4` hypercontractive inequality on the uniform cube,
`E[|T_ρ h|⁴] ≤ (E[h²])²` for `3ρ² ≤ 1`, restated with `cubeMeanP n (1/2)` and as an integral
against `cubeBool n (1/2)`. The inequality itself is `Boolean.Cube.hypercontractive_2_4_sharp`,
stated for `Boolean.Cube.avg`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

namespace SimilarSlices
open Boolean

variable {n : ℕ}

noncomputable section

open CubeMeasure

/-- For `3ρ² ≤ 1`, `E_{μ_{1/2}}|T_ρ h|⁴ ≤ (E_{μ_{1/2}}|h|²)²`, with `μ_{1/2}` written as
`cubeMeanP n (1/2)`. -/
lemma cubeMeanP_half_hypercontractive_2_4_sharp
    (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1) (h : (Fin n → Bool) → ℝ) :
    cubeMeanP n (1 / 2 : ℝ) (fun x => |Cube.Tρ ρ h x| ^ (4 : ℕ))
      ≤
      (cubeMeanP n (1 / 2 : ℝ) (fun x => (|h x|) ^ (2 : ℕ))) ^ 2 := by
  have hsharp := Cube.hypercontractive_2_4_sharp (ι := Fin n) ρ hρ h
  have hleft :
      cubeMeanP n (1 / 2 : ℝ) (fun x => |Cube.Tρ ρ h x| ^ (4 : ℕ))
        = Cube.avg (ι := Fin n) (fun x => |Cube.Tρ ρ h x| ^ (4 : ℕ)) :=
    cubeMeanP_half_eq_Cube_avg (n := n) (fun x => |Cube.Tρ ρ h x| ^ (4 : ℕ))
  have hright :
      cubeMeanP n (1 / 2 : ℝ) (fun x => (|h x|) ^ (2 : ℕ))
        = Cube.avg (ι := Fin n) (fun x => (|h x|) ^ (2 : ℕ)) :=
    cubeMeanP_half_eq_Cube_avg (n := n) (fun x => (|h x|) ^ (2 : ℕ))
  calc
    cubeMeanP n (1 / 2 : ℝ) (fun x => |Cube.Tρ ρ h x| ^ (4 : ℕ))
        = Cube.avg (ι := Fin n) (fun x => |Cube.Tρ ρ h x| ^ (4 : ℕ)) := hleft
    _ ≤ (Cube.avg (ι := Fin n) (fun x => (|h x|) ^ (2 : ℕ))) ^ 2 := hsharp
    _ = (cubeMeanP n (1 / 2 : ℝ) (fun x => (|h x|) ^ (2 : ℕ))) ^ 2 := by
          rw [hright]

/-- For `3ρ² ≤ 1`, `∫ |T_ρ h|⁴ ≤ (∫ |h|²)²` against the uniform cube measure `cubeBool n (1/2)`. -/
lemma integral_cubeBool_half_hypercontractive_2_4_sharp
    (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1) (h : (Fin n → Bool) → ℝ) :
    (∫ x, |Cube.Tρ ρ h x| ^ (4 : ℕ) ∂(cubeBool n (1 / 2 : ℝ)))
      ≤
      ((∫ x, (|h x|) ^ (2 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) ^ 2) := by
  have hmean :
      cubeMeanP n (1 / 2 : ℝ) (fun x => |Cube.Tρ ρ h x| ^ (4 : ℕ))
        ≤
        (cubeMeanP n (1 / 2 : ℝ) (fun x => (|h x|) ^ (2 : ℕ))) ^ 2 :=
    cubeMeanP_half_hypercontractive_2_4_sharp (n := n) ρ hρ h
  have hhalf_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
  have hhalf_le_one : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hleft :
      cubeMeanP n (1 / 2 : ℝ) (fun x => |Cube.Tρ ρ h x| ^ (4 : ℕ))
        = (∫ x, |Cube.Tρ ρ h x| ^ (4 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) :=
    cubeMeanP_eq_integral_cubeBool (n := n) (p := (1 / 2 : ℝ))
      hhalf_nonneg hhalf_le_one (fun x => |Cube.Tρ ρ h x| ^ (4 : ℕ))
  have hright :
      cubeMeanP n (1 / 2 : ℝ) (fun x => (|h x|) ^ (2 : ℕ))
        = (∫ x, (|h x|) ^ (2 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) :=
    cubeMeanP_eq_integral_cubeBool (n := n) (p := (1 / 2 : ℝ))
      hhalf_nonneg hhalf_le_one (fun x => (|h x|) ^ (2 : ℕ))
  calc
    (∫ x, |Cube.Tρ ρ h x| ^ (4 : ℕ) ∂(cubeBool n (1 / 2 : ℝ)))
        = cubeMeanP n (1 / 2 : ℝ) (fun x => |Cube.Tρ ρ h x| ^ (4 : ℕ)) := by
            rw [hleft]
    _ ≤ (cubeMeanP n (1 / 2 : ℝ) (fun x => (|h x|) ^ (2 : ℕ))) ^ 2 := hmean
    _ = ((∫ x, (|h x|) ^ (2 : ℕ) ∂(cubeBool n (1 / 2 : ℝ))) ^ 2) := by
          rw [hright]

end

end SimilarSlices

end Invariance.FKMW
