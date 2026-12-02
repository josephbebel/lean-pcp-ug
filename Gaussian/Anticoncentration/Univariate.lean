import ForMathlib.Analysis.Polynomial.Remez
import Gaussian.Anticoncentration.DensityBounds

/-!
# Univariate Gaussian anti-concentration for polynomials

If a real polynomial `Q` of degree at most `d` satisfies `|Q x0| ≥ B` at some `x0 ∈ [-1, 1]` and
`(d + 1) (2/δ)^d η < B`, then its `η`-sublevel set inside `[-1, 1]` has Lebesgue measure at most
`2dδ` (`volume_polySublevelOnUnit_le`) and standard Gaussian measure at most `2dδ / √(2π)`
(`gaussian_polySublevelOnUnit_le`). The proof combines the Remez-type node bound
`Analysis.Remez.abs_eval_le_of_bdd_on_separated_nodes` with the bound `1/√(2π)` on the Gaussian
density. The estimate is weak but explicit.
-/

namespace Gaussian

open scoped BigOperators Polynomial
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

section
open ForMathlib

local notation3 "γ₁" => (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal))

/-- The `η`-sublevel set of a polynomial on `[-1,1]`. -/
def polySublevelOnUnit (Q : ℝ[X]) (η : ℝ) : Set ℝ :=
  Set.Icc (-1 : ℝ) 1 ∩ {x : ℝ | |Q.eval x| ≤ η}

lemma measurableSet_polySublevelOnUnit (Q : ℝ[X]) (η : ℝ) :
    MeasurableSet (polySublevelOnUnit Q η) := by
  refine measurableSet_Icc.inter ?_
  exact measurableSet_le ((continuous_abs.comp Q.continuous).measurable) measurable_const

/-- Sublevel sets of polynomials on `[-1,1]` are small.

If `Q` has degree at most `d`, `|Q x0| ≥ B` for some `x0 ∈ [-1,1]`, `δ > 0` and
`(d + 1) (2/δ)^d η < B`, then the `η`-sublevel set of `Q` inside `[-1,1]` has Lebesgue measure at
most `2 d δ`. Otherwise it would contain `d + 1` points with gaps at least `δ`, and the node bound
would give `|Q x0| ≤ (d + 1) (2/δ)^d η`. -/
theorem volume_polySublevelOnUnit_le
    {Q : ℝ[X]} {d : ℕ} {η δ B x0 : ℝ}
    (hdeg : Q.degree ≤ d)
    (hδ_pos : 0 < δ)
    (hx0 : x0 ∈ Set.Icc (-1 : ℝ) 1)
    (hbig : B ≤ |Q.eval x0|)
    (hsmall : ((d + 1 : ℕ) : ℝ) * (2 / δ) ^ d * η < B) :
    volume (polySublevelOnUnit Q η) ≤ (d : ENNReal) * ENNReal.ofReal (2 * δ) := by
  classical
  let E : Set ℝ := polySublevelOnUnit Q η
  have hE_meas : MeasurableSet E := measurableSet_polySublevelOnUnit Q η
  by_contra hvol
  have hvol' : volume E > (d : ENNReal) * ENNReal.ofReal (2 * δ) := by
    exact lt_of_not_ge hvol
  obtain ⟨s, hs_card, hsE, hs_sep⟩ :=
    Analysis.Remez.exists_separated_finset_of_volume_gt
      (E := E) hE_meas (k := d) (δ := δ) hδ_pos hvol'
  have hs_Icc : ∀ a ∈ s, a ∈ Set.Icc (-1 : ℝ) 1 := by
    intro a ha
    exact (hsE a ha).1
  have hs_bnd : ∀ a ∈ s, |Q.eval a| ≤ η := by
    intro a ha
    exact (hsE a ha).2
  have hremez :=
    Analysis.Remez.abs_eval_le_of_bdd_on_separated_nodes
      (P := Q) (d := d) (s := s) (δ := δ) (A := η)
      (hs_card := by simpa using hs_card)
      (hs_Icc := hs_Icc)
      (hδpos := hδ_pos)
      (hsep := hs_sep)
      (hPdeg := hdeg)
      (hPbnd := hs_bnd)
      x0 hx0
  have hremez' :
      |Q.eval x0| ≤ ((d + 1 : ℕ) : ℝ) * (2 / δ) ^ d * η := by
    simpa [hs_card] using hremez
  have hcontr : |Q.eval x0| < B := by
    exact lt_of_le_of_lt hremez' hsmall
  exact (not_lt_of_ge hbig) hcontr

/-- Gaussian version of `volume_polySublevelOnUnit_le`: under the same hypotheses, the standard
Gaussian measure of the `η`-sublevel set of `Q` in `[-1,1]` is at most `(1/√(2π)) · 2dδ`. -/
theorem gaussian_polySublevelOnUnit_le
    {Q : ℝ[X]} {d : ℕ} {η δ B x0 : ℝ}
    (hdeg : Q.degree ≤ d)
    (hδ_pos : 0 < δ)
    (hx0 : x0 ∈ Set.Icc (-1 : ℝ) 1)
    (hbig : B ≤ |Q.eval x0|)
    (hsmall : ((d + 1 : ℕ) : ℝ) * (2 / δ) ^ d * η < B) :
    γ₁ (polySublevelOnUnit Q η) ≤
      ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) *
        ((d : ENNReal) * ENNReal.ofReal (2 * δ)) := by
  have hvol :
      volume (polySublevelOnUnit Q η) ≤ (d : ENNReal) * ENNReal.ofReal (2 * δ) :=
    volume_polySublevelOnUnit_le
      (Q := Q) (d := d) (η := η) (δ := δ) (B := B) (x0 := x0)
      hdeg hδ_pos hx0 hbig hsmall
  calc
    γ₁ (polySublevelOnUnit Q η)
      ≤ ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) * volume (polySublevelOnUnit Q η) :=
        gaussianReal_le_volume_mul_pdfMax (s := polySublevelOnUnit Q η)
    _ ≤ ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) *
          ((d : ENNReal) * ENNReal.ofReal (2 * δ)) := by
            gcongr

end

end

end Gaussian
