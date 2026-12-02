import PCP.MRLowDegree.DimensionInduction.Pointwise.SelectionScale
import PCP.MRLowDegree.DimensionInduction.Pointwise.VarianceBudget
import PCP.MRLowDegree.Section5.PatchedResidualEnergy

/-!
# Quartic variance of the fixed-core pointwise density near a candidate

In the pointwise selection step of the Lemma 9.1 dimension induction (Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*), the Chebyshev parameters satisfy
`eta * eps² = θ⁴/32` (`mrLemma9PointwiseSelection_varianceCapacity_eq_theta_four_div`), so the
pointwise density needs a variance bound that is quartic in `θ`.  The general bound
`1/|K| + plowDimSection6FixedCoreDegenerateLoss` is only quadratic in `θ`: the available
estimate is `1/|K| ≤ θ²/256`.

A quartic bound for all `B`, `c`, `P` is false: the subfield-line second moment can be of order
`1/|K|`, that is of order `θ²`.  This file proves the quartic bound under the closeness hypothesis
`plowDimFixedCorePointwiseCloseRegime`: `B` disagrees with `P` on at most a `4θ²` fraction of the
points, and the recovered chart is dependent with probability at most `θ⁴/64`.  The sharp line
variance bound `subfieldLineEventDensity_variance_le_eventProb_compl_div_card` (variance at most
`Pr[B ≠ P]/|K|`) gives raw variance at most `4θ² · θ²/256 = θ⁴/64`, and the dependent charts
contribute at most a further `θ⁴/64`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability

noncomputable section

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {m k d0 : ℕ}

omit [DecidableEq F] [Fintype Fˣ] in
/--
The closeness hypothesis at `(B, c, P)`: the ambient word `B` disagrees with the candidate `P` on
at most a `4θ²` fraction of the points, and the recovered chart of a fixed-core plane sample is
dependent with probability at most `θ⁴/64` (such samples have density `1`).
-/
def plowDimFixedCorePointwiseCloseRegime
    (B : ManifoldAmbient F m → F)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F) : Prop :=
  eventProb (fun x : ManifoldAmbient F m => ¬ (B x = MvPolynomial.eval x P)) ≤
      4 * (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) ∧
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample) ≤
      (mrLemma9DimensionTheta K F m d0) ^ (4 : ℕ) / 64

omit [DecidableEq F] [Fintype Fˣ] in
/--
If `B` disagrees with `P` on at most a `4θ²` fraction of the points, the unpatched fixed-core
pointwise density has variance at most `θ⁴/64`.  The proof bounds it by the subfield-line
variance (Jensen) and applies `subfieldLineEventDensity_variance_le_eventProb_compl_div_card`
together with `1/|K| ≤ θ²/256`.
-/
theorem plowDimFixedCorePointwiseRawDensity_variance_le_theta_four_div_of_close
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F)
    (hraw_close :
      eventProb (fun x : ManifoldAmbient F m => ¬ (B x = MvPolynomial.eval x P)) ≤
        4 * (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ)) :
    Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
      (plowDimFixedCorePointwiseRawDensity
          (K := K) (F := F) (m := m) B P sample -
        lowDegreeAgreementProb B P) ^ (2 : ℕ)) ≤
      (mrLemma9DimensionTheta K F m d0) ^ (4 : ℕ) / 64 := by
  classical
  let μ : ℝ := lowDegreeAgreementProb B P
  let E : ManifoldAmbient F m → Prop := fun x => B x = MvPolynomial.eval x P
  let lineSq : PlowDimPlanePointSample K F m × F → ℝ := fun sample =>
    (plowDimFixedCorePointwiseLineDensity
        (K := K) (F := F) (m := m) B P sample.1 sample.2 - μ) ^ (2 : ℕ)
  have hraw_jensen :
      Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
        (plowDimFixedCorePointwiseRawDensity
            (K := K) (F := F) (m := m) B P sample - μ) ^ (2 : ℕ)) ≤
        Probability.avg lineSq := by
    have : Nonempty F := ⟨0⟩
    exact subspace_density_variance_le_line_density_variance
      (Subspace := PlowDimPlanePointSample K F m) (Line := F)
      (lineDensity := fun sample a₂ =>
        plowDimFixedCorePointwiseLineDensity
          (K := K) (F := F) (m := m) B P sample a₂)
      (subspaceDensity := fun sample =>
        plowDimFixedCorePointwiseRawDensity
          (K := K) (F := F) (m := m) B P sample)
      (globalDensity := μ)
      (fun sample =>
        plowDimFixedCorePointwiseRawDensity_eq_avg_lineDensity
          (K := K) (F := F) (m := m) B P sample)
  have hline :
      Probability.avg lineSq ≤ (mrLemma9DimensionTheta K F m d0) ^ (4 : ℕ) / 64 := by
    have hvariance :=
      subfieldLineEventDensity_variance_le_eventProb_compl_div_card
        (K := K) (F := F) (m := m) E
    have hbudget :
        eventProb (fun x : ManifoldAmbient F m => ¬ E x) /
            (Fintype.card K : ℝ) ≤
          (mrLemma9DimensionTheta K F m d0) ^ (4 : ℕ) / 64 := by
      have hcompl_nonneg :
          0 ≤ eventProb (fun x : ManifoldAmbient F m => ¬ E x) :=
        eventProb_nonneg _
      have hinv :
          1 / (Fintype.card K : ℝ) ≤
            (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) / 256 :=
        inv_card_le_mrLemma9DimensionTheta_sq_div K F m d0
      have hdiv :
          eventProb (fun x : ManifoldAmbient F m => ¬ E x) /
              (Fintype.card K : ℝ) =
            eventProb (fun x : ManifoldAmbient F m => ¬ E x) *
              (1 / (Fintype.card K : ℝ)) := by ring
      have htheta_sq_nonneg :
          0 ≤ (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) := sq_nonneg _
      rw [hdiv]
      calc
        eventProb (fun x : ManifoldAmbient F m => ¬ E x) *
            (1 / (Fintype.card K : ℝ))
            ≤ eventProb (fun x : ManifoldAmbient F m => ¬ E x) *
                ((mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) / 256) :=
              mul_le_mul_of_nonneg_left hinv hcompl_nonneg
        _ ≤ (4 * (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ)) *
                ((mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) / 256) := by
              apply mul_le_mul_of_nonneg_right hraw_close
              positivity
        _ = (mrLemma9DimensionTheta K F m d0) ^ (4 : ℕ) / 64 := by ring
    calc
      Probability.avg lineSq =
          Probability.avg (fun sample : ManifoldDirection K m × ManifoldAmbient F m =>
            (subfieldLineEventDensity (K := K) (F := F) E sample - eventProb E) ^
              (2 : ℕ)) := by
            dsimp [lineSq, μ, E]
            exact plowDimFixedCorePointwiseLineDensity_secondMoment_eq_concrete
              (K := K) (F := F) (m := m) B P
      _ ≤ eventProb (fun x : ManifoldAmbient F m => ¬ E x) /
            (Fintype.card K : ℝ) := hvariance
      _ ≤ (mrLemma9DimensionTheta K F m d0) ^ (4 : ℕ) / 64 := hbudget
  calc
    Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
      (plowDimFixedCorePointwiseRawDensity
          (K := K) (F := F) (m := m) B P sample -
        lowDegreeAgreementProb B P) ^ (2 : ℕ))
        = Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
            (plowDimFixedCorePointwiseRawDensity
                (K := K) (F := F) (m := m) B P sample - μ) ^ (2 : ℕ)) := rfl
    _ ≤ Probability.avg lineSq := hraw_jensen
    _ ≤ (mrLemma9DimensionTheta K F m d0) ^ (4 : ℕ) / 64 := hline

omit [DecidableEq F] [Fintype Fˣ] in
/--
Under `plowDimFixedCorePointwiseCloseRegime`, the patched fixed-core pointwise density has
variance at most `θ⁴/32` around the global agreement: the unpatched density contributes at most
`θ⁴/64` and the dependent charts at most `θ⁴/64`.
-/
theorem plowDimFixedCorePointwiseDensity_variance_le_theta_four_div_of_close
    (B : ManifoldAmbient F m → F)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (hclose : plowDimFixedCorePointwiseCloseRegime (K := K) (F := F) (m := m) (d0 := d0) B c P) :
    Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
      (plowDimFixedCorePointwiseDensity
          (K := K) (F := F) (m := m) B c P sample -
        lowDegreeAgreementProb B P) ^ (2 : ℕ)) ≤
      (mrLemma9DimensionTheta K F m d0) ^ (4 : ℕ) / 32 := by
  classical
  obtain ⟨hraw_close, hdep_small⟩ := hclose
  let RawSq : PlowDimPlanePointSample K F m → ℝ := fun sample =>
    (plowDimFixedCorePointwiseRawDensity
        (K := K) (F := F) (m := m) B P sample -
      lowDegreeAgreementProb B P) ^ (2 : ℕ)
  let Dep : PlowDimPlanePointSample K F m → Prop := fun sample =>
    plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample
  have hglobal_nonneg : 0 ≤ lowDegreeAgreementProb B P := eventProb_nonneg _
  have hglobal_le_one : lowDegreeAgreementProb B P ≤ 1 := eventProb_le_one _
  have hpoint :
      ∀ sample : PlowDimPlanePointSample K F m,
        (plowDimFixedCorePointwiseDensity
            (K := K) (F := F) (m := m) B c P sample -
          lowDegreeAgreementProb B P) ^ (2 : ℕ) ≤
          RawSq sample + if Dep sample then (1 : ℝ) else 0 := by
    intro sample
    by_cases hdep : Dep sample
    · have hleft_le_one :
          (plowDimFixedCorePointwiseDensity
              (K := K) (F := F) (m := m) B c P sample -
            lowDegreeAgreementProb B P) ^ (2 : ℕ) ≤ 1 :=
        sq_sub_le_one_of_unit_interval
          (plowDimFixedCorePointwiseDensity_nonneg
            (K := K) (F := F) (m := m) B c P sample)
          (plowDimFixedCorePointwiseDensity_le_one
            (K := K) (F := F) (m := m) B c P sample)
          hglobal_nonneg hglobal_le_one
      have hraw_nonneg : 0 ≤ RawSq sample := sq_nonneg _
      simp [Dep, hdep]
      linarith
    · simp [plowDimFixedCorePointwiseDensity, plowDimFixedCorePointwiseRawDensity,
        Dep, hdep, RawSq]
  have hraw_var :=
    plowDimFixedCorePointwiseRawDensity_variance_le_theta_four_div_of_close
      (K := K) (F := F) (m := m) (d0 := d0) B P hraw_close
  calc
    Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
      (plowDimFixedCorePointwiseDensity
          (K := K) (F := F) (m := m) B c P sample -
        lowDegreeAgreementProb B P) ^ (2 : ℕ))
        ≤ Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
            RawSq sample + if Dep sample then (1 : ℝ) else 0) :=
          Probability.avg_le_avg' hpoint
    _ = Probability.avg RawSq + eventProb Dep := by rw [avg_add]; rfl
    _ ≤ (mrLemma9DimensionTheta K F m d0) ^ (4 : ℕ) / 64 +
          (mrLemma9DimensionTheta K F m d0) ^ (4 : ℕ) / 64 :=
          add_le_add hraw_var hdep_small
    _ = (mrLemma9DimensionTheta K F m d0) ^ (4 : ℕ) / 32 := by ring

omit [DecidableEq F] [Fintype Fˣ] in
/--
The quartic sampler variance statement: for every ambient word `B`, fixed core `c` and candidate
`P` satisfying `plowDimFixedCorePointwiseCloseRegime`, the patched pointwise density has variance
at most `θ⁴/32` around the global agreement.  Without the closeness hypothesis the statement is
false, since the variance can be of order `θ²`.
-/
def mrLemma9PointwiseQuarticSamplerVariance
    (K F : Type) [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] (m d0 : ℕ) : Prop :=
  ∀ (B : ManifoldAmbient F m → F)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F),
    plowDimFixedCorePointwiseCloseRegime (K := K) (F := F) (m := m) (d0 := d0) B c P →
      Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
        (plowDimFixedCorePointwiseDensity
            (K := K) (F := F) (m := m) B c P sample -
          lowDegreeAgreementProb B P) ^ (2 : ℕ)) ≤
        (mrLemma9DimensionTheta K F m d0) ^ (4 : ℕ) / 32

omit [DecidableEq F] [Fintype Fˣ] in
/-- The quartic sampler variance statement holds; this is
`plowDimFixedCorePointwiseDensity_variance_le_theta_four_div_of_close`. -/
theorem mrLemma9PointwiseQuarticSamplerVariance_holds :
    mrLemma9PointwiseQuarticSamplerVariance K F m d0 := by
  intro B c P hclose
  exact
    plowDimFixedCorePointwiseDensity_variance_le_theta_four_div_of_close
      (K := K) (F := F) (m := m) (d0 := d0) B c P hclose

omit [DecidableEq F] [Fintype Fˣ] in
/--
Under the closeness hypothesis at `(B, c, P)`, the quartic sampler statement gives the variance
bound `eta * eps²` required by `PlowDimFixedCorePointwiseSelectionContracts` for the selected
parameters `mrLemma9PointwiseSelectionEta` and `mrLemma9PointwiseSelectionEps`.
-/
theorem mrLemma9PointwiseQuarticSamplerVariance.selectionVarianceBudget
    (hsampler : mrLemma9PointwiseQuarticSamplerVariance K F m d0)
    (B : ManifoldAmbient F m → F)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (hclose : plowDimFixedCorePointwiseCloseRegime (K := K) (F := F) (m := m) (d0 := d0) B c P) :
    Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
      (plowDimFixedCorePointwiseDensity
          (K := K) (F := F) (m := m) B c P sample -
        lowDegreeAgreementProb B P) ^ (2 : ℕ)) ≤
      mrLemma9PointwiseSelectionEta K F m d0 *
        (mrLemma9PointwiseSelectionEps K F m d0) ^ (2 : ℕ) := by
  rw [mrLemma9PointwiseSelection_varianceCapacity_eq_theta_four_div]
  exact hsampler B c P hclose

end

end
end PCP.MRLowDegree
