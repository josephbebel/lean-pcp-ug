import Gaussian.Bivariate.Defs
import Gaussian.Bivariate.Coupling.Basic
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

/-!
# The bivariate Gaussian at correlation `ρ = -1`

At `ρ = -1` the coupling gives `Y = -X`, so `bivariateGaussian (-1)` and its `n`-fold product
are concentrated on the anti-diagonal `antiDiag = {(x, -x)}`. These facts are used in
noise-stability computations at the boundary correlation `ρ = -1`; the case `ρ = 1` is in
`Gaussian.Bivariate.Properties`.
-/

/-- The anti-diagonal `{(x, -x) | x ∈ ℝ}` in `ℝ × ℝ`. -/
def antiDiag : Set (ℝ × ℝ) := {p | p.2 = -p.1}

/-- The anti-diagonal is measurable. -/
lemma measurableSet_antiDiag : MeasurableSet antiDiag := by
  simpa [antiDiag] using measurableSet_eq_fun measurable_snd (measurable_fst.neg)

/-- `bivariateGaussian (-1)` gives the anti-diagonal `{(x, -x) | x ∈ ℝ}` full mass: at
`ρ = -1` the coupling is `Y = -X`. -/
lemma bivariateGaussian_neg_one_antidiag :
    bivariateGaussian (-1 : ℝ) antiDiag = 1 := by
  have hmeas : Measurable (gaussianCoupling (-1 : ℝ)) :=
    (gaussianCoupling (-1 : ℝ)).measurable
  have h_pre : gaussianCoupling (-1 : ℝ) ⁻¹' antiDiag = Set.univ := by
    ext z
    rcases z with ⟨z₁, z₂⟩
    have h1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
    simp [antiDiag, gaussianCoupling_apply, h1]
  simp [bivariateGaussian, MeasureTheory.Measure.map_apply hmeas measurableSet_antiDiag, h_pre]

/-- The complement of the anti-diagonal is `bivariateGaussian (-1)`-null, i.e. `Y = -X` almost
surely. -/
lemma bivariateGaussian_neg_one_antidiag_compl :
    bivariateGaussian (-1 : ℝ) antiDiagᶜ = 0 := by
  have h_fin : bivariateGaussian (-1 : ℝ) antiDiag ≠ ⊤ := MeasureTheory.measure_ne_top _ _
  simpa [MeasureTheory.measure_univ, bivariateGaussian_neg_one_antidiag]
    using (MeasureTheory.measure_compl measurableSet_antiDiag h_fin)

/-- Under the `n`-fold product of `bivariateGaussian (-1)`, the set where
`(xy i).2 = -(xy i).1` for every `i` has full measure. -/
lemma bivariateGaussian_neg_one_pi_antidiag (n : ℕ) :
    MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian (-1 : ℝ))
      (Set.univ.pi (fun _ : Fin n => antiDiag)) = 1 := by
  rw [MeasureTheory.Measure.pi_pi]
  simp [bivariateGaussian_neg_one_antidiag]

/-- Under the `n`-fold product of `bivariateGaussian (-1)`, the complement of the product
anti-diagonal is null: almost surely `(xy i).2 = -(xy i).1` for all `i`. -/
lemma bivariateGaussian_neg_one_pi_antidiag_compl (n : ℕ) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian (-1 : ℝ))
    let D := Set.univ.pi (fun _ : Fin n => antiDiag)
    μn Dᶜ = 0 := by
  intro μn D
  have hD_meas : MeasurableSet D := by
    simpa [D] using MeasurableSet.univ_pi (fun _ => measurableSet_antiDiag)
  have hD : μn D = 1 := bivariateGaussian_neg_one_pi_antidiag n
  have h_fin : μn D ≠ ⊤ := MeasureTheory.measure_ne_top _ _
  simpa [MeasureTheory.measure_univ, hD] using (MeasureTheory.measure_compl hD_meas h_fin)

end Gaussian
