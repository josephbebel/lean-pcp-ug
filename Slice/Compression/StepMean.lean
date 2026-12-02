import Slice.Walk
import Slice.Basic
import Slice.Compression.Step
import Slice.Fiber.MeanIndicator
namespace Slice


/-! # Compression preserves the mean

A single `(i,j)`-compression step preserves the mean (density) of a family exactly
(`compressStep_preserves_mean`). Together with `compressStep_energy_le` in
`Slice.Compression.StepEnergy`, which shows the energy is nonincreasing, this gives the
mean/energy behaviour of compression. Compression redistributes mass between partner fibers
while preserving the total, and concavity of `s ↦ s(N-s)` ensures the sum of quadratic
contributions cannot increase. -/

/-- Compression preserves the mean (density) of a family exactly.

Since `compressStep` preserves the cardinality of `U` (see `card_compressStep`), the density
`μ(U) = |U| / |Ω|` is unchanged. -/
lemma compressStep_preserves_mean [DecidableEq (Fin n)] (hm : 0 < m)
    (i j : Fin n) (hij : i < j) (U : Finset (Slice n m)) :
    mean (indicator U) =
      mean
        (indicator (compressStep i j hij U)) := by
  classical
  -- Use mean_indicator_via_fibers to express both sides as sums over fibers
  rw [mean_indicator_via_fibers hm U,
      mean_indicator_via_fibers hm (compressStep i j hij U)]
  -- Show the numerators are equal via sum_fiberCount and card preservation
  congr 1
  have h1 : (∑ F : Slice n (m - 1), (fiberCount hm U F : ℝ)) = (U.card * m : ℝ) := by
    have := sum_fiberCount hm U
    norm_cast
  have h2 : (∑ F : Slice n (m - 1), (fiberCount hm (compressStep i j hij U) F : ℝ))
      = ((compressStep i j hij U).card * m : ℝ) := by
    have := sum_fiberCount hm (compressStep i j hij U)
    norm_cast
  rw [h1, h2, card_compressStep]
end Slice
