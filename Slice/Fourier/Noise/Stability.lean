import Slice.Fourier.Projection.Complete

/-!
# Noise stability on the slice

The noise stability `sliceNoiseStability ρ f` of a function on the Johnson slice, defined
spectrally from the degree projections, as in Filmus–Kindler–Mossel–Wimmer.
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- **Noise stability** of a function on the Johnson slice, in spectral form:
`Stab_ρ(f) = ∑_{s=0}^{maxDeg} ρ^{s(1-(s-1)/n)} · ‖f^{=s}‖₂²`.

This is the eigenvalue-weighted definition of Filmus–Kindler–Mossel–Wimmer. The exponent
`s(1-(s-1)/n)` is the damping exponent of the `harmonicHeat` operator. The power is a real
power (`Real.rpow`), so the definition is meant for `ρ > 0`.

For `0 < m < n`, Parseval gives `Stab_1(f) = ∑_s ‖f^{=s}‖₂² = ‖f‖₂²`, and for `ρ > 0`,
`Stab_ρ(f) = ‖H_{√ρ} f‖₂²`
(`Slice.SliceNoise.sliceNoiseStability_eq_l2NormSq_harmonicHeat_sqrt`). -/
noncomputable def sliceNoiseStability (ρ : ℝ) (f : Slice n m → ℝ) : ℝ :=
  ∑ s ∈ Finset.range (maxDeg n m + 1),
    ρ^((s : ℝ) * (1 - ((s : ℝ) - 1) / (n : ℝ))) * l2Inner (degreeProj s f) (degreeProj s f)

end Slice.Fourier
