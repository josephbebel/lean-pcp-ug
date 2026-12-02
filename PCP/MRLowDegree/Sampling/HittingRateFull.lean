import PCP.MRLowDegree.Sampling.AgreementCorollary56

/-!
# Full agreement on a line gives hitting rate 1

If a candidate polynomial `Q` agrees with the prover `B` at every point of a sampled subfield
`F`-line, its agreement hitting rate on that line is `1`, hence at least `level` for any
`level ≤ 1`.

In Sections 6.2 and 8.2 of Moshkovitz–Raz (*Sub-constant error low degree test of
almost-linear size*) this is combined with the observation that on a sample where `Q` explains
the oracle `A` on the line (`Q ≡ A`) and `A = B` on the whole line, `Q = B` on the whole line.
Together they give the density hypothesis `hcert` of `cover_ge_consistency_sub`, from which the
consolidation of Section 8.3 obtains its mass hypothesis `hMass`.
-/

namespace PCP.MRLowDegree
section

open DHK

open scoped BigOperators
open Codes

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F] [DecidableEq F]
  [Algebra K F]

omit [DecidableEq F] in
/-- The uniform average of the constant function `1` over a finite field is `1`. -/
private theorem avg_one_eq_one : Probability.avg (fun _ : F => (1 : ℝ)) = 1 := by
  classical
  have hcard : 0 < Fintype.card F := Fintype.card_pos
  have hcardR : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast hcard.ne'
  unfold Probability.avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self hcardR

omit [Fintype K] [DecidableEq F] in
/-- If the event `A` holds at every point of the sampled `F`-line, then its
subfield-line density is `1`. -/
theorem subfieldLineEventDensity_eq_one_of_forall {m : ℕ}
    (A : (Fin m → F) → Prop) (sample : (Fin m → K) × (Fin m → F))
    (h : ∀ t : F,
      A (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t)) :
    subfieldLineEventDensity (K := K) (F := F) A sample = 1 := by
  classical
  unfold subfieldLineEventDensity
  have hone :
      (fun t : F =>
        Agreement.propIndicator
          (A (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t))) =
        fun _ : F => (1 : ℝ) := by
    funext t
    have hp := h t
    unfold Agreement.propIndicator
    rw [ite_eq_left hp]
  rw [hone]
  exact avg_one_eq_one

omit [Fintype K] [DecidableEq F] in
/-- If the candidate `Q` agrees with the prover `B` at every point of the sampled `F`-line,
the agreement hitting rate is `1`. -/
theorem agreementHittingRate_eq_one_of_forall {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F)
    (sample : (Fin m → K) × (Fin m → F))
    (h : ∀ t : F,
      B (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t) =
        MvPolynomial.eval
          (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t) Q) :
    agreementHittingRate (K := K) (F := F) B Q sample = 1 := by
  unfold agreementHittingRate
  exact subfieldLineEventDensity_eq_one_of_forall
    (lowDegreeAgreementEvent (F := F) B Q) sample h

omit [Fintype K] [DecidableEq F] in
/-- Full agreement on the line gives a hitting rate at least `level`, for any `level ≤ 1`.
This is the density bound required by the hypothesis `hcert` of `cover_ge_consistency_sub`. -/
theorem level_le_agreementHittingRate_of_forall {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F)
    (sample : (Fin m → K) × (Fin m → F)) {level : ℝ} (hlevel : level ≤ 1)
    (h : ∀ t : F,
      B (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t) =
        MvPolynomial.eval
          (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t) Q) :
    level ≤ agreementHittingRate (K := K) (F := F) B Q sample := by
  rw [agreementHittingRate_eq_one_of_forall B Q sample h]
  exact hlevel

end
end PCP.MRLowDegree
