import Invariance.FKMW.Sigma.Denominator.Algebra
open Finset

/-!
# Normalizing the denominator-comparison term

In the proof of the invariance theorem of Filmus–Kindler–Mossel–Wimmer, the denominator
comparison contributes the term `((27A + 2) · base) / (σ/32)`, with
`base = (1/σ)(1/xDenOf n σ)`. This file rewrites it as `(27A + 2) · 32 (xDenOf n σ)⁷ / n`
(`denomErrorTerm_eq_xDenOf_pow_seven`), using `base_div_sigma_div_32_eq`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

lemma denomErrorTerm_eq_xDenOf_pow_seven
    {n : ℕ} {σ A : ℝ}
    (hn_pos : 0 < n) (hσ_pos : 0 < σ) :
    let base : ℝ := (1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ)
    (((((27 : ℝ) * A + 2) * base) / (σ / 32)) : ℝ) =
      (((27 : ℝ) * A + 2) * ((32 : ℝ) * (xDenOf n σ) ^ (7 : ℕ) / (n : ℝ))) := by
  intro base
  have hbase :
      base / (σ / 32) = (32 : ℝ) * (xDenOf n σ) ^ (7 : ℕ) / (n : ℝ) := by
    simpa [base] using (base_div_sigma_div_32_eq (n := n) (σ := σ) hn_pos hσ_pos)
  -- Pull out the constant factor.
  calc
    (((27 : ℝ) * A + 2) * base) / (σ / 32)
        = ((27 : ℝ) * A + 2) * (base / (σ / 32)) := by
            simp [mul_div_assoc]
    _ = ((27 : ℝ) * A + 2) * ((32 : ℝ) * (xDenOf n σ) ^ (7 : ℕ) / (n : ℝ)) := by
          simp [hbase]

end

end

end

