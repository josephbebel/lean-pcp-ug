import UniqueGames.EldanMoshkovitz.LevelDecomposition
import Gaussian.Sphere.Haar

/-!
# Aggregating the level defects into the degree-`≤ d` defect, under a lower Lebesgue integral

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093), prove
Theorem 6.1 one degree `k` at a time and then deduce Theorem 1.8 by "Chebyshev's inequality and a
union bound" over `k ≤ d`. This file carries out the union bound before Chebyshev, at the level
of second moments, as used in `UniqueGames.EldanMoshkovitz.ConcentrationFinal`:

```
∫⁻ A ‖(f|_V)^{≤d} − (f^{≤d})|_V‖²  ≤  (d+1) · ∑_{k ≤ d} ∫⁻ A ‖(f|_V)^{=k} − (f^{=k})|_V‖² .
```

## Implementation notes

**The factor `d+1`.** `restrictionDefect_eq_sum_levelDefect` writes the defect as a sum of `d+1`
level defects, and the triangle inequality and Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`) give
`‖∑ a_k‖² ≤ (∑ ‖a_k‖)² ≤ (d+1) ∑ ‖a_k‖²`. The level defects are not orthogonal in `L²(γᵐ)`: they
are the level-`k` parts of the restricted function minus the restrictions of the level-`k` parts,
and restriction does not preserve the grading, so Parseval does not apply.

**Measurability.** The conclusion of Theorem 6.1 is written with a lower Lebesgue integral `∫⁻`,
because a Bochner integral of a non-integrable function is `0` by convention, which would make the
bound vacuous. Without measurability `∫⁻` is only superadditive: `∫⁻ f + ∫⁻ g ≤ ∫⁻ (f+g)` always,
while the reverse needs `AEMeasurable`. Splitting the defect across levels therefore requires
`AEMeasurable` of each level integrand, which `lintegral_restrictionDefectSq_le` takes as a
hypothesis. `lintegral_restrictionDefectSq_le_of_sum` does not need it, because it takes the bound
with the sum over `k ≤ d` already inside the integral.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

variable {m n : ℕ}

/-! ## The pointwise union bound -/

/-- **Cauchy–Schwarz across the levels.**  `‖defect_{≤d}‖² ≤ (d+1) ∑_{k ≤ d} ‖defect_{=k}‖²`. -/
theorem sq_norm_restrictionDefect_le (d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ‖restrictionDefect d f A hres‖ ^ 2
      ≤ ((d : ℝ) + 1) * ∑ k ∈ Finset.range (d + 1), ‖levelDefect k f A hres‖ ^ 2 := by
  have htri := norm_restrictionDefect_le_sum_levelDefect d f A hres
  have hsq : ‖restrictionDefect d f A hres‖ ^ 2
      ≤ (∑ k ∈ Finset.range (d + 1), ‖levelDefect k f A hres‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  refine hsq.trans ?_
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (d + 1))
    (f := fun k => ‖levelDefect k f A hres‖)
  simpa [Finset.card_range] using hcs

/-! ## The aggregation under `∫⁻` -/

/-- The `ℝ≥0∞`-valued integrand of Theorem 6.1, at level `k`. -/
def levelDefectSq (k : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ, MemLp (restrictFun A f) 2 (gaussianPi m))
    (A : Matrix (Fin m) (Fin n) ℝ) : ENNReal :=
  ENNReal.ofReal (‖levelDefect k f A (hres A)‖ ^ 2)

/-- The `ℝ≥0∞`-valued integrand of Theorem 6.1, for the whole degree-`≤ d` part. -/
def restrictionDefectSq (d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ, MemLp (restrictFun A f) 2 (gaussianPi m))
    (A : Matrix (Fin m) (Fin n) ℝ) : ENNReal :=
  ENNReal.ofReal (‖restrictionDefect d f A (hres A)‖ ^ 2)

/-- The pointwise bound of `sq_norm_restrictionDefect_le`, transported to `ℝ≥0∞`. -/
lemma restrictionDefectSq_le_sum (d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ, MemLp (restrictFun A f) 2 (gaussianPi m))
    (A : Matrix (Fin m) (Fin n) ℝ) :
    restrictionDefectSq d f hres A
      ≤ ENNReal.ofReal ((d : ℝ) + 1) * ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A := by
  have hle := sq_norm_restrictionDefect_le d f A (hres A)
  have hsum : ENNReal.ofReal (∑ k ∈ Finset.range (d + 1), ‖levelDefect k f A (hres A)‖ ^ 2)
      = ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _)]
    rfl
  calc restrictionDefectSq d f hres A
      ≤ ENNReal.ofReal (((d : ℝ) + 1)
          * ∑ k ∈ Finset.range (d + 1), ‖levelDefect k f A (hres A)‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal ((d : ℝ) + 1)
          * ENNReal.ofReal (∑ k ∈ Finset.range (d + 1), ‖levelDefect k f A (hres A)‖ ^ 2) :=
        ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal ((d : ℝ) + 1)
          * ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A := by rw [hsum]

/-- **The union bound, without measurability hypotheses.** If the summed level integrand has
`∫⁻ ≤ c`, then the degree-`≤ d` defect has `∫⁻ ≤ (d+1) c`.

This is the version used in `UniqueGames.EldanMoshkovitz.ConcentrationFinal`. The proof uses only
`lintegral_mono` and `lintegral_const_mul'`, so it needs no `AEMeasurable` hypothesis, unlike
`lintegral_restrictionDefectSq_le` below; in exchange the bound must be stated with the sum over
`k ≤ d` inside the integral. -/
theorem lintegral_restrictionDefectSq_le_of_sum {μ : Measure (Matrix (Fin m) (Fin n) ℝ)}
    (d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ, MemLp (restrictFun A f) 2 (gaussianPi m))
    {c : ENNReal}
    (hc : ∫⁻ A, ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A ∂μ ≤ c) :
    ∫⁻ A, restrictionDefectSq d f hres A ∂μ ≤ ENNReal.ofReal ((d : ℝ) + 1) * c := by
  calc ∫⁻ A, restrictionDefectSq d f hres A ∂μ
      ≤ ∫⁻ A, ENNReal.ofReal ((d : ℝ) + 1)
          * ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A ∂μ :=
        lintegral_mono (restrictionDefectSq_le_sum d f hres)
    _ = ENNReal.ofReal ((d : ℝ) + 1)
          * ∫⁻ A, ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((d : ℝ) + 1) * c := by gcongr

/-- **The union bound at the level of second moments.**  A per-level `∫⁻` bound `c k` yields the
degree-`≤ d` bound `(d+1) ∑_{k ≤ d} c k`.

The `AEMeasurable` hypothesis is what makes `∫⁻` of a finite sum split; see the module docstring
for why it cannot be dropped. -/
theorem lintegral_restrictionDefectSq_le {μ : Measure (Matrix (Fin m) (Fin n) ℝ)}
    (d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ, MemLp (restrictFun A f) 2 (gaussianPi m))
    (hmeas : ∀ k ∈ Finset.range (d + 1), AEMeasurable (levelDefectSq k f hres) μ)
    (c : ℕ → ENNReal)
    (hc : ∀ k ∈ Finset.range (d + 1), ∫⁻ A, levelDefectSq k f hres A ∂μ ≤ c k) :
    ∫⁻ A, restrictionDefectSq d f hres A ∂μ
      ≤ ENNReal.ofReal ((d : ℝ) + 1) * ∑ k ∈ Finset.range (d + 1), c k := by
  calc ∫⁻ A, restrictionDefectSq d f hres A ∂μ
      ≤ ∫⁻ A, ENNReal.ofReal ((d : ℝ) + 1)
          * ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A ∂μ :=
        lintegral_mono (restrictionDefectSq_le_sum d f hres)
    _ = ENNReal.ofReal ((d : ℝ) + 1)
          * ∫⁻ A, ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((d : ℝ) + 1)
          * ∑ k ∈ Finset.range (d + 1), ∫⁻ A, levelDefectSq k f hres A ∂μ := by
        rw [lintegral_finsetSum' _ hmeas]
    _ ≤ ENNReal.ofReal ((d : ℝ) + 1) * ∑ k ∈ Finset.range (d + 1), c k := by
        gcongr with k hk
        exact hc k hk

/-- The specialisation in which every level obeys the *same* bound `c`, so the total
is `(d+1)² c`. -/
theorem lintegral_restrictionDefectSq_le_const {μ : Measure (Matrix (Fin m) (Fin n) ℝ)}
    (d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ, MemLp (restrictFun A f) 2 (gaussianPi m))
    (hmeas : ∀ k ∈ Finset.range (d + 1), AEMeasurable (levelDefectSq k f hres) μ)
    {c : ENNReal} (hc : ∀ k ∈ Finset.range (d + 1), ∫⁻ A, levelDefectSq k f hres A ∂μ ≤ c) :
    ∫⁻ A, restrictionDefectSq d f hres A ∂μ ≤ ENNReal.ofReal (((d : ℝ) + 1) ^ 2) * c := by
  have h := lintegral_restrictionDefectSq_le d f hres hmeas (fun _ => c) hc
  refine h.trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  refine le_of_eq ?_
  congr 1
  have hcast : ((d + 1 : ℕ) : ENNReal) = ENNReal.ofReal ((d : ℝ) + 1) := by
    rw [← ENNReal.ofReal_natCast]
    congr 1
    push_cast
    ring
  rw [hcast, ← ENNReal.ofReal_mul (by positivity), sq]

end

end UniqueGames.EldanMoshkovitz
