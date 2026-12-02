import PCP.MRLowDegree.Sampling.AgreementCorollary56

/-!
# Normalized agreement-hitting-rate variance bound

This file weakens the per-candidate second-moment bound of Corollary 5.6 of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*,
`PCP.MRLowDegree.agreementHittingRate_variance_le` (second moment at most
`lowDegreeAgreementProb B Q / |K|`), to the uniform bound `1 / |K|`, using
`lowDegreeAgreementProb B Q ≤ 1`.  This form is used where the agreement probability is not
tracked as a parameter.
-/

namespace PCP.MRLowDegree
section
open DHK

open scoped BigOperators
open Codes.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [DecidableEq F] [Algebra K F]

/--
The second moment of the agreement-hitting-rate deviation from the global
agreement probability `lowDegreeAgreementProb B Q` is at most `1 / |K|`.

This is `agreementHittingRate_variance_le` (which gives `≤ lowDegreeAgreementProb / |K|`)
combined with `lowDegreeAgreementProb B Q ≤ 1`.
-/
theorem agreementHittingRate_jointVariance_le_inv_card {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F) :
    Probability.avg
        (fun sample : (Fin m → K) × (Fin m → F) =>
          (agreementHittingRate (K := K) (F := F) B Q sample -
            lowDegreeAgreementProb (K := F) (n := m) B Q) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) := by
  have h := agreementHittingRate_variance_le (K := K) (F := F) B Q
  have h1 : lowDegreeAgreementProb (K := F) (n := m) B Q ≤ 1 := by
    rw [← eventProb_lowDegreeAgreementEvent_eq (F := F) B Q]
    exact eventProb_le_one _
  have hk : (0 : ℝ) ≤ (Fintype.card K : ℝ) := Nat.cast_nonneg _
  exact h.trans (div_le_div_of_nonneg_right h1 hk)
