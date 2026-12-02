import PCP.MRLowDegree.Section5.CharacterFrequency
import Codes.ListDecoding.LocalDecoding
import PCP.LDT.SamplerVariance

/-!
# Subfield line event-density variance

This file restates the Fourier line-sampler calculation of Moshkovitz–Raz (MR), *Sub-constant
error low degree test of almost-linear size*, §5, in real event-density form.  The modules
`PCP.MRLowDegree.Section5.CharacterLineVariance` and
`PCP.MRLowDegree.Section5.CharacterFrequency` bound the second moment of the complex centered
indicator averaged over a line; here that quantity is identified with the squared deviation of
the line density from the global density, giving the variance bound
`subfieldLineEventDensity_variance_le_eventProb_div_card` and, by Chebyshev, the deviation
bounds `μ / (|K| ε²)` and `1 / (|K| ε²)`.
-/

namespace PCP.MRLowDegree
section
open DHK

open scoped BigOperators
open Probability Codes

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F]

/-- Density of the event `A` on the line `{z + t y : t ∈ F}` given by a sample `(y, z)` with
subfield direction `y ∈ K^m`. -/
def subfieldLineEventDensity {m : ℕ}
    (A : (Fin m → F) → Prop) (sample : (Fin m → K) × (Fin m → F)) : ℝ :=
  Probability.avg
    (fun t : F =>
      Agreement.propIndicator
        (A (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t)))

omit [Fintype K] in
/-- The complex line average of the event indicator is the real line density. -/
theorem affineLineAverage_complexEventIndicator_eq_ofReal_subfieldLineEventDensity
    {m : ℕ} (A : (Fin m → F) → Prop) (sample : (Fin m → K) × (Fin m → F)) :
    affineLineAverage (complexEventIndicator A)
        (subfieldLineMap (K := K) (F := F) m sample.1) sample.2 =
      (subfieldLineEventDensity (K := K) (F := F) A sample : ℂ) := by
  unfold affineLineAverage subfieldLineEventDensity
  calc
    complexAvg
        (fun t : F =>
          complexEventIndicator A
            (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t))
        =
      complexAvg
        (fun t : F =>
          (Agreement.propIndicator
            (A (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t)) : ℂ)) := by
        apply congrArg complexAvg
        funext t
        rw [complexEventIndicator_eq_ofReal_propIndicator]
    _ =
      (Probability.avg
        (fun t : F =>
          Agreement.propIndicator
            (A (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t))) : ℂ) :=
        complexAvg_ofReal
          (fun t : F =>
            Agreement.propIndicator
              (A (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t)))

omit [Fintype K] in
/--
The complex centered line average is the coercion of the centered real line
density.
-/
theorem affineLineAverage_complexCenteredEventIndicator_eq_ofReal_density_sub
    {m : ℕ} (A : (Fin m → F) → Prop) (sample : (Fin m → K) × (Fin m → F)) :
    affineLineAverage (complexCenteredEventIndicator A)
        (subfieldLineMap (K := K) (F := F) m sample.1) sample.2 =
      (subfieldLineEventDensity (K := K) (F := F) A sample - eventProb A : ℝ) := by
  rw [affineLineAverage_centeredEventIndicator_eq_sub_global,
    affineLineAverage_complexEventIndicator_eq_ofReal_subfieldLineEventDensity,
    complexAvg_complexEventIndicator_eq_eventProb]
  norm_num

/--
MR line-sampler variance for events: over a uniform `(y, z) ∈ K^m × F^m`, the second moment of
the deviation of the line density from `Pr[A]` is at most `Pr[A] / |K|`.
-/
theorem subfieldLineEventDensity_variance_le_eventProb_div_card
    [DecidableEq F] {m : ℕ} (A : (Fin m → F) → Prop) :
    Probability.avg
        (fun sample : (Fin m → K) × (Fin m → F) =>
          (subfieldLineEventDensity (K := K) (F := F) A sample - eventProb A) ^ (2 : ℕ)) ≤
      eventProb A / (Fintype.card K : ℝ) := by
  classical
  have hcomplex :=
    subfieldCenteredLineVariance_le_eventProb_div_card
      (K := K) (F := F) (m := m) A
  calc
    Probability.avg
        (fun sample : (Fin m → K) × (Fin m → F) =>
          (subfieldLineEventDensity (K := K) (F := F) A sample - eventProb A) ^ (2 : ℕ))
        =
      Probability.avg
        (fun sample : (Fin m → K) × (Fin m → F) =>
          Complex.normSq
            (affineLineAverage (complexCenteredEventIndicator A)
              (subfieldLineMap (K := K) (F := F) m sample.1) sample.2)) := by
        apply Probability.avg_eq_of_const
        intro sample
        rw [affineLineAverage_complexCenteredEventIndicator_eq_ofReal_density_sub]
        rw [Complex.normSq_ofReal]
        ring
    _ ≤ eventProb A / (Fintype.card K : ℝ) := hcomplex

/--
Chebyshev form of the MR line-sampler bound: for `ε > 0`, a random subfield-direction line has
density deviating from `Pr[A]` by at least `ε` with probability at most `Pr[A] / (|K| ε²)`.
-/
theorem subfieldLineEventDensity_deviation_le_eventProb_div_card_mul
    [DecidableEq F] {m : ℕ} (A : (Fin m → F) → Prop) {ε : ℝ}
    (hε_pos : 0 < ε) :
    eventProb
        (fun sample : (Fin m → K) × (Fin m → F) =>
          ε ≤ |subfieldLineEventDensity (K := K) (F := F) A sample - eventProb A|) ≤
      eventProb A / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) := by
  have hcard_pos : 0 < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  exact sampledDensity_deviation_le_mu_div
    (Ω := (Fin m → K) × (Fin m → F))
    (density := subfieldLineEventDensity (K := K) (F := F) A)
    (globalDensity := eventProb A)
    (ε := ε) (μ := eventProb A) (H := (Fintype.card K : ℝ))
    hε_pos hcard_pos
    (subfieldLineEventDensity_variance_le_eventProb_div_card
      (K := K) (F := F) A)

/--
Normalized MR Corollary 5.6 line-sampler bound: since `Pr[A] ≤ 1`, the deviation probability is
at most `1 / (|K| ε²)`.
-/
theorem subfieldLineEventDensity_deviation_le_inv_card_mul
    [DecidableEq F] {m : ℕ} (A : (Fin m → F) → Prop) {ε : ℝ}
    (hε_pos : 0 < ε) :
    eventProb
        (fun sample : (Fin m → K) × (Fin m → F) =>
          ε ≤ |subfieldLineEventDensity (K := K) (F := F) A sample - eventProb A|) ≤
      1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) := by
  have h :=
    subfieldLineEventDensity_deviation_le_eventProb_div_card_mul
      (K := K) (F := F) A hε_pos
  have hden_nonneg : 0 ≤ (Fintype.card K : ℝ) * ε ^ (2 : ℕ) := by
    positivity
  exact h.trans (div_le_div_of_nonneg_right (eventProb_le_one A) hden_nonneg)

end

end
end PCP.MRLowDegree
