import PCP.BGHSV04.Robustness.TailDistance
import PCP.BGHSV04.Common.LayerAverage

/-!
# The zero-propagation distance depends only on the zero line

In dimension `m = 1` (zero extra coordinates, `n = 0` in the random type), the zero-propagation part
of the algebraic test field view depends on the random string only through its zero line
(`algebraicTestFieldView_zeroPropagationDistance_eq_zeroLineDistance`). Combined with the fiber
count for the layer projection `commonLayerMod`, this shows that projecting the random string from
`L` layers to `l` layers loses at most the factor `⌊L/l⌋ · l / L` in the expected
zero-propagation distance (`algebraicTestFieldView_zeroPropagationDistance_avg_projected_ge`).
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

/-- The distance of the zero-propagation part of the algebraic test field view from any code `C`
equals the distance of `zeroPropagationFieldViewOfRandom` on the zero line of `r`. -/
theorem algebraicTestFieldView_zeroPropagationDistance_eq_zeroLineDistance
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h : ℕ}
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (C : Set (zeroPropagationQueryIndex F h → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot) :
    distanceToCode C (fun q : zeroPropagationQueryIndex F h =>
      algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inl q)))) =
      distanceToCode C (zeroPropagationFieldViewOfRandom assignment constraint nodes r.zeroLine) := by
  apply congrArg (distanceToCode C)
  funext q
  rcases q with q | k
  · rcases q with ⟨side, t⟩
    calc
      _ = constraint r.zeroLine.2.1
          (if side = 0 then (1 : Fin 2) else 0)
          r.zeroLine.2.2.1 (fun _ : Fin 1 => t) :=
        algebraicTestFieldView_zeroPropagation_n0_eq_constraint
          assignment constraint direction pivot nodes nextLayer gamma₀ gamma₁ r side t
      _ = zeroPropagationFieldViewOfRandom assignment constraint nodes r.zeroLine
          (Sum.inl (side, t)) := by
        have hj : r.zeroLine.1 = (0 : Fin 1) := Fin.eq_zero _
        have hpoint : Function.update r.zeroLine.2.2.2.1 (0 : Fin 1) t =
            (fun _ : Fin 1 => t) := by
          funext x
          fin_cases x
          simp [Function.update]
        simp [zeroPropagationFieldViewOfRandom, zeroPropagationFieldView,
          axisLinePoint, bundledFieldOracle, constraintSlot, hj, hpoint]
  · show algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inl (Sum.inr k)))) =
      zeroPropagationFieldViewOfRandom assignment constraint nodes r.zeroLine (Sum.inr k)
    symm
    simp [zeroPropagationFieldViewOfRandom, algebraicTestFieldView]

/-- For `0 < l ≤ L`, the expected zero-propagation distance on `l` layers, multiplied by
`⌊L/l⌋ · l / L`, is at most the expected zero-propagation distance after projecting a random
string on `L` layers to `l` layers. -/
theorem algebraicTestFieldView_zeroPropagationDistance_avg_projected_ge
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l L h H : ℕ} (hl : 0 < l) (hle : l ≤ L)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (C : Set (zeroPropagationQueryIndex F h → F)) :
    ((((L / l : ℕ) : ℝ) * (l : ℝ)) / (L : ℝ)) *
        Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
          distanceToCode C (fun q : zeroPropagationQueryIndex F h =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inl q))))) ≤
      Probability.avg (fun R : AlgebraicTestRandom F Y L 0 H pivot =>
        distanceToCode C (fun q : zeroPropagationQueryIndex F h =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ (projectAlgebraicTestRandom (h := h) pivot hl R)
              (Sum.inr (Sum.inr (Sum.inl q))))) := by
  let f : zeroPropagationRandom F l 1 → ℝ := fun z =>
    distanceToCode C (zeroPropagationFieldViewOfRandom assignment constraint nodes z)
  let g : zeroPropagationRandom F L 1 → ℝ := fun z =>
    f ⟨z.1, (commonLayerMod hl z.2.1, z.2.2.1, z.2.2.2)⟩
  have hsmall :
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode C (fun q : zeroPropagationQueryIndex F h =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inl q))))) = Probability.avg f := by
    calc
      _ = Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot => f r.zeroLine) := by
        apply congrArg Probability.avg
        funext r
        exact algebraicTestFieldView_zeroPropagationDistance_eq_zeroLineDistance
          assignment constraint direction pivot nodes nextLayer gamma₀ gamma₁ C r
      _ = Probability.avg f := algebraicTestRandom_avg_comp_zeroLine hl pivot f
  have hbig :
      Probability.avg (fun R : AlgebraicTestRandom F Y L 0 H pivot =>
        distanceToCode C (fun q : zeroPropagationQueryIndex F h =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ (projectAlgebraicTestRandom (h := h) pivot hl R)
              (Sum.inr (Sum.inr (Sum.inl q))))) = Probability.avg g := by
    have hLpos : 0 < L := lt_of_lt_of_le hl hle
    calc
      _ = Probability.avg (fun R : AlgebraicTestRandom F Y L 0 H pivot =>
          g R.zeroLine) := by
        apply congrArg Probability.avg
        funext R
        simpa [f, g, projectAlgebraicTestRandom] using
          (algebraicTestFieldView_zeroPropagationDistance_eq_zeroLineDistance
            assignment constraint direction pivot nodes nextLayer gamma₀ gamma₁ C
              (projectAlgebraicTestRandom (h := h) pivot hl R))
      _ = Probability.avg g := algebraicTestRandom_avg_comp_zeroLine hLpos pivot g
  have hmod := zeroPropagationRandom_avg_comp_commonLayerMod_ge
    (F := F) hl hle f (fun z => distanceToCode_nonneg _ _)
  calc
    _ = ((((L / l : ℕ) : ℝ) * (l : ℝ)) / (L : ℝ)) * Probability.avg f := by
      rw [hsmall]
    _ ≤ Probability.avg g := hmod
    _ = _ := hbig.symm

end

end
end PCP.BGHSV04
