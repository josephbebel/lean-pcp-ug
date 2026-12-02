import PCP.MRLowDegree.Sampling.AgreementCorollary56
import PCP.MRLowDegree.Section6.PointConsistency.DensityTransfer

/-!
# Internal-line agreement hitting rate as a `pointSetAgreementRate`

The agreement hitting rate `agreementHittingRate B Q sample` is the density over `t : F` of
the low-degree-agreement event `B(z + t·y) = Q(z + t·y)` along the subfield-direction line
through `sample.2 = z` in direction `sample.1 = y`. This file proves that it equals the
point-set agreement rate `pointSetAgreementRate` over the point index `M := F`, with candidate
value `t ↦ Q(z + t·y)` and prover value `t ↦ B(z + t·y)`, and deduces the corresponding
equality of second moments over a family of lines
(`pointSetAgreementRate_jointLineVariance_eq_agreementHittingRate_jointVariance`).

Both sides are `Probability.avg` over `t : F` of the agreement indicator; they differ only in
the orientation of the equality, as in `lowDegreeAgreementProb_eq_pointSetAgreementRate`.
-/

namespace PCP.MRLowDegree
section

open DHK

open scoped BigOperators
open Codes

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [DecidableEq F] [Algebra K F]

omit [Fintype K] in
/-- **Internal-line agreement hitting rate as a `pointSetAgreementRate`.**
`agreementHittingRate B Q sample` equals the point-set agreement rate over the index `M := F`
with candidate `t ↦ Q(z + t·y)` and prover `t ↦ B(z + t·y)`, where `z = sample.2` and
`y = sample.1`. -/
theorem agreementHittingRate_eq_pointSetAgreementRate_onLine {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F)
    (sample : (Fin m → K) × (Fin m → F)) :
    agreementHittingRate (K := K) (F := F) B Q sample =
      pointSetAgreementRate
        (fun t : F =>
          MvPolynomial.eval
            (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t) Q)
        (fun t : F =>
          B (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t)) := by
  classical
  unfold agreementHittingRate subfieldLineEventDensity lowDegreeAgreementEvent
    pointSetAgreementRate Agreement.propIndicator
  congr 1
  funext t
  by_cases h :
      B (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t) =
        MvPolynomial.eval
          (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t) Q
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun he => h he.symm)]

omit [Fintype K] in
/-- **Second moments over a family of lines.**  For lines indexed by `ω : Ω` (base point
`basePt ω`, direction `dir ω`), the average over `ω` of the squared deviation from `global` of
the per-line `pointSetAgreementRate` equals that of `agreementHittingRate`; the two rates agree
line by line (`agreementHittingRate_eq_pointSetAgreementRate_onLine`). -/
theorem pointSetAgreementRate_jointLineVariance_eq_agreementHittingRate_jointVariance
    {Ω : Type*} [Fintype Ω] {m : ℕ}
    (B : Ω → (Fin m → F) → F) (Q : Ω → MvPolynomial (Fin m) F)
    (basePt : Ω → (Fin m → F)) (dir : Ω → (Fin m → K)) (global : ℝ) :
    Probability.avg (fun ω : Ω =>
        (pointSetAgreementRate
            (fun t : F =>
              MvPolynomial.eval
                (basePt ω + subfieldLineMap (K := K) (F := F) m (dir ω) t) (Q ω))
            (fun t : F =>
              B ω (basePt ω + subfieldLineMap (K := K) (F := F) m (dir ω) t))
          - global) ^ (2 : ℕ))
      = Probability.avg (fun ω : Ω =>
          (agreementHittingRate (K := K) (F := F) (B ω) (Q ω) (dir ω, basePt ω)
            - global) ^ (2 : ℕ)) := by
  apply Probability.avg_eq_of_const
  intro ω
  rw [agreementHittingRate_eq_pointSetAgreementRate_onLine (B ω) (Q ω) (dir ω, basePt ω)]

end

end
end PCP.MRLowDegree
