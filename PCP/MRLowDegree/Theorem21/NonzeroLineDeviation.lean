import PCP.MRLowDegree.Theorem21.NonzeroLineVariance

/-!
# Deviation bounds for the nonzero Theorem 21 subfield-line sampler

`PCP.MRLowDegree.Theorem21.NonzeroLineVariance` proves the second-moment
estimate for the subfield line through the nonzero Figure-8 query.  This file
derives the Chebyshev forms used in the sampler-selection steps of Moshkovitz–Raz and
Raz–Safra: the line density deviates from the global agreement density `μ` by at least `ε`
with probability at most `μ / (|K| ε²)`, hence at most `1 / (|K| ε²)`.
-/

namespace PCP.MRLowDegree
section
open DHK

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m : ℕ}

/--
Chebyshev bound for the two-view product sampler: the line density deviates from the global
agreement density `μ` by at least `ε` with probability at most `μ / (|K| ε²)`.
-/
theorem manifoldNonzeroBridgeSubfieldLineDensity_deviation_le_global_div_card_mul
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F) {ε : ℝ}
    (hε_pos : 0 < ε) :
    eventProb
        (fun sample :
          (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
            (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m) =>
          ε ≤ |manifoldNonzeroBridgeSubfieldLineDensity (K := K) (F := F) B P sample -
            manifoldNonzeroBridgeGlobalDensity (F := F) B P|) ≤
      manifoldNonzeroBridgeGlobalDensity (F := F) B P /
        ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) := by
  have hcard_pos : 0 < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  exact sampledDensity_deviation_le_mu_div
    (Ω :=
      (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
        (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m))
    (density := manifoldNonzeroBridgeSubfieldLineDensity (K := K) (F := F) B P)
    (globalDensity := manifoldNonzeroBridgeGlobalDensity (F := F) B P)
    (ε := ε) (μ := manifoldNonzeroBridgeGlobalDensity (F := F) B P)
    (H := (Fintype.card K : ℝ)) hε_pos hcard_pos
    (manifoldNonzeroBridgeSubfieldLineDensity_variance_le_global_div_card
      (K := K) (F := F) (m := m) B P)

/--
Normalized Chebyshev bound for the two-view product sampler: deviation at least `ε` has
probability at most `1 / (|K| ε²)`.
-/
theorem manifoldNonzeroBridgeSubfieldLineDensity_deviation_le_inv_card_mul
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F) {ε : ℝ}
    (hε_pos : 0 < ε) :
    eventProb
        (fun sample :
          (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
            (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m) =>
          ε ≤ |manifoldNonzeroBridgeSubfieldLineDensity (K := K) (F := F) B P sample -
            manifoldNonzeroBridgeGlobalDensity (F := F) B P|) ≤
      1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) := by
  have h :=
    manifoldNonzeroBridgeSubfieldLineDensity_deviation_le_global_div_card_mul
      (K := K) (F := F) (m := m) B P hε_pos
  have hden_nonneg : 0 ≤ (Fintype.card K : ℝ) * ε ^ (2 : ℕ) := by
    positivity
  have hglobal :
      manifoldNonzeroBridgeGlobalDensity (F := F) B P ≤ 1 := by
    simpa [manifoldNonzeroBridgeGlobalDensity, lowDegreeAgreementProb] using
      eventProb_le_one
        (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)
  exact h.trans (div_le_div_of_nonneg_right hglobal hden_nonneg)

/--
Chebyshev bound for the single-view product sampler: deviation at least `ε` has probability at
most `μ / (|K| ε²)`, where `μ` is the global agreement density.
-/
theorem manifoldNonzeroBridgeSingleSubfieldLineDensity_deviation_le_global_div_card_mul
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F) {ε : ℝ}
    (hε_pos : 0 < ε) :
    eventProb
        (fun sample : ManifoldNonzeroBridgeSample K F m =>
          ε ≤ |manifoldNonzeroBridgeSingleSubfieldLineDensity
              (K := K) (F := F) B P sample -
            manifoldNonzeroBridgeGlobalDensity (F := F) B P|) ≤
      manifoldNonzeroBridgeGlobalDensity (F := F) B P /
        ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) := by
  have hcard_pos : 0 < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  exact sampledDensity_deviation_le_mu_div
    (Ω := ManifoldNonzeroBridgeSample K F m)
    (density := manifoldNonzeroBridgeSingleSubfieldLineDensity (K := K) (F := F) B P)
    (globalDensity := manifoldNonzeroBridgeGlobalDensity (F := F) B P)
    (ε := ε) (μ := manifoldNonzeroBridgeGlobalDensity (F := F) B P)
    (H := (Fintype.card K : ℝ)) hε_pos hcard_pos
    (manifoldNonzeroBridgeSingleSubfieldLineDensity_variance_le_global_div_card
      (K := K) (F := F) (m := m) B P)

/--
Normalized Chebyshev bound for the single-view product sampler: deviation at least `ε` has
probability at most `1 / (|K| ε²)`.
-/
theorem manifoldNonzeroBridgeSingleSubfieldLineDensity_deviation_le_inv_card_mul
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F) {ε : ℝ}
    (hε_pos : 0 < ε) :
    eventProb
        (fun sample : ManifoldNonzeroBridgeSample K F m =>
          ε ≤ |manifoldNonzeroBridgeSingleSubfieldLineDensity
              (K := K) (F := F) B P sample -
            manifoldNonzeroBridgeGlobalDensity (F := F) B P|) ≤
      1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) := by
  have h :=
    manifoldNonzeroBridgeSingleSubfieldLineDensity_deviation_le_global_div_card_mul
      (K := K) (F := F) (m := m) B P hε_pos
  have hden_nonneg : 0 ≤ (Fintype.card K : ℝ) * ε ^ (2 : ℕ) := by
    positivity
  have hglobal :
      manifoldNonzeroBridgeGlobalDensity (F := F) B P ≤ 1 := by
    simpa [manifoldNonzeroBridgeGlobalDensity, lowDegreeAgreementProb] using
      eventProb_le_one
        (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)
  exact h.trans (div_le_div_of_nonneg_right hglobal hden_nonneg)

/--
Chebyshev form for the nonzero Figure-8 subfield-line sampler:
the probability that the line-averaged point agreement deviates from its
global density `μ` by at least `ε` is at most `μ / (|K| ε²)`.
-/
theorem manifoldNonzeroSubfieldLineDensity_deviation_le_global_div_card_mul
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F) {ε : ℝ}
    (hε_pos : 0 < ε) :
    eventProb
        (fun R : ManifoldLDTNonzeroSample K F m =>
          ε ≤ |manifoldNonzeroSubfieldLineDensity (K := K) (F := F) B P R -
            manifoldNonzeroBridgeGlobalDensity (F := F) B P|) ≤
      manifoldNonzeroBridgeGlobalDensity (F := F) B P /
        ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) := by
  have hcard_pos : 0 < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  exact sampledDensity_deviation_le_mu_div
    (Ω := ManifoldLDTNonzeroSample K F m)
    (density := manifoldNonzeroSubfieldLineDensity (K := K) (F := F) B P)
    (globalDensity := manifoldNonzeroBridgeGlobalDensity (F := F) B P)
    (ε := ε) (μ := manifoldNonzeroBridgeGlobalDensity (F := F) B P)
    (H := (Fintype.card K : ℝ)) hε_pos hcard_pos
    (manifoldNonzeroSubfieldLineDensity_variance_le_global_div_card
      (K := K) (F := F) (m := m) B P)

/--
Normalized Chebyshev form for the nonzero Figure-8 sampler (`≤ 1 / (|K| ε²)`), using that the
global agreement density is at most one.
-/
theorem manifoldNonzeroSubfieldLineDensity_deviation_le_inv_card_mul
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F) {ε : ℝ}
    (hε_pos : 0 < ε) :
    eventProb
        (fun R : ManifoldLDTNonzeroSample K F m =>
          ε ≤ |manifoldNonzeroSubfieldLineDensity (K := K) (F := F) B P R -
            manifoldNonzeroBridgeGlobalDensity (F := F) B P|) ≤
      1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) := by
  have h :=
    manifoldNonzeroSubfieldLineDensity_deviation_le_global_div_card_mul
      (K := K) (F := F) (m := m) B P hε_pos
  have hden_nonneg : 0 ≤ (Fintype.card K : ℝ) * ε ^ (2 : ℕ) := by
    positivity
  have hglobal :
      manifoldNonzeroBridgeGlobalDensity (F := F) B P ≤ 1 := by
    simpa [manifoldNonzeroBridgeGlobalDensity, lowDegreeAgreementProb] using
      eventProb_le_one
        (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)
  exact h.trans (div_le_div_of_nonneg_right hglobal hden_nonneg)

end

end
end PCP.MRLowDegree
