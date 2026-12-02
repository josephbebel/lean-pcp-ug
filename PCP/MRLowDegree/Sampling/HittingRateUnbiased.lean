import PCP.MRLowDegree.Sampling.AgreementCorollary56

/-!
# The subfield-line sampler is unbiased (Moshkovitz–Raz, Section 5.3)

The proof of Lemma 5.4 of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, uses that the expected per-line hitting rate equals the global density:
`E_{line l}[|l∩A|/|l|] = µ`. This is the uniform point-marginal property behind
Corollary 5.6. It is an identity of expectations only: a point lies on many lines, so there is
no bijection `Fᵐ ≃ lines × points`.

This file proves the identity for the subfield-line sampler: the average over samples
`(dir, base)` of the agreement hitting rate equals the global low-degree agreement probability,
`E_{(dir,base)}[agreementHittingRate B Q] = lowDegreeAgreementProb B Q`.

The proof is translation invariance: for fixed `dir` and line parameter `t`, the map
`base ↦ base + subfieldLineMap m dir t` is a bijection of `Fᵐ`, so averaging the agreement
indicator over `base` gives the global density for every `(dir, t)`.

With the reverse-Markov bound `div_le_eventProb_of_avg_ge`, this gives the threshold-mass bound
of Section 6.2 (`div_le_eventProb_level_le_agreementHittingRate`).
-/

namespace PCP.MRLowDegree
section

open DHK

open scoped BigOperators
open Probability Codes

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F] [DecidableEq F]
  [Algebra K F]

/-- The uniform average of a constant is that constant. -/
theorem avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    Probability.avg (fun _ : α => c) = c := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos).ne'
  unfold Probability.avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, mul_div_assoc,
    div_self hcard, mul_one]

/-- `eventProb` is the uniform average of the proposition indicator. -/
theorem eventProb_eq_avg_propIndicator {α : Type*} [Fintype α] (A : α → Prop) :
    eventProb A = Probability.avg (fun ω : α => Agreement.propIndicator (A ω)) := by
  unfold eventProb Agreement.propIndicator
  rfl

omit [Field K] [Fintype K] [DecidableEq F] [Algebra K F] in
/-- **Translation invariance of the uniform average over `Fᵐ`.**  Averaging
`f (z + c)` over `z` equals averaging `f` (the shift `z ↦ z + c` is a bijection). -/
theorem avg_add_right_const {n : ℕ} (f : (Fin n → F) → ℝ) (c : Fin n → F) :
    Probability.avg (fun z : Fin n → F => f (z + c)) = Probability.avg f := by
  unfold Probability.avg
  congr 1
  exact Equiv.sum_comp (Equiv.addRight c) f

/-- Fubini swap for the uniform average over a product. -/
theorem avg_swap {α β : Type*} [Fintype α] [Fintype β] (h : α → β → ℝ) :
    Probability.avg (fun a : α => Probability.avg (fun b : β => h a b)) =
      Probability.avg (fun b : β => Probability.avg (fun a : α => h a b)) := by
  unfold Probability.avg
  rw [← Finset.sum_div, ← Finset.sum_div, div_div, div_div, Finset.sum_comm,
    mul_comm (Fintype.card β : ℝ)]

omit [DecidableEq F] in
/-- **The subfield-line sampler is unbiased (Section 5.3).**
For any event `A` over `Fᵐ`, the average over samples `(dir, base)` of the
subfield-line event density equals the global event probability `eventProb A`. -/
theorem subfieldLineEventDensity_avg_eq_eventProb {m : ℕ}
    (A : (Fin m → F) → Prop) :
    Probability.avg (fun sample : (Fin m → K) × (Fin m → F) =>
        subfieldLineEventDensity (K := K) (F := F) A sample) =
      eventProb A := by
  classical
  -- Unfold the density and split the product sample into (dir, base).
  have hbody :
      (fun sample : (Fin m → K) × (Fin m → F) =>
          subfieldLineEventDensity (K := K) (F := F) A sample) =
        fun sample : (Fin m → K) × (Fin m → F) =>
          Probability.avg (fun t : F =>
            Agreement.propIndicator
              (A (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t))) := by
    funext sample; rfl
  rw [hbody, avg_prod_eq_avg_right]
  -- For each fixed `dir`, the average over `base` and `t` is `eventProb A`.
  have hinner : ∀ dir : Fin m → K,
      Probability.avg (fun base : Fin m → F =>
        Probability.avg (fun t : F =>
          Agreement.propIndicator
            (A (base + subfieldLineMap (K := K) (F := F) m dir t)))) =
      eventProb A := by
    intro dir
    -- swap `base` and `t`
    rw [avg_swap (fun base : Fin m → F => fun t : F =>
      Agreement.propIndicator
        (A (base + subfieldLineMap (K := K) (F := F) m dir t)))]
    -- for each fixed `t`, average over `base` is `eventProb A` (translation invariance)
    have hperT : ∀ t : F,
        Probability.avg (fun base : Fin m → F =>
          Agreement.propIndicator
            (A (base + subfieldLineMap (K := K) (F := F) m dir t))) =
        eventProb A := by
      intro t
      rw [avg_add_right_const (fun z : Fin m → F => Agreement.propIndicator (A z))
        (subfieldLineMap (K := K) (F := F) m dir t)]
      exact (eventProb_eq_avg_propIndicator A).symm
    rw [Probability.avg_eq_of_const hperT, avg_const]
  rw [Probability.avg_eq_of_const hinner, avg_const]

omit [DecidableEq F] in
/-- **Unbiased agreement hitting rate.**  The average over samples of the agreement
hitting rate of `(B, Q)` equals the global low-degree agreement probability
`μ = lowDegreeAgreementProb B Q`: the Section 5.3 identity
`subfieldLineEventDensity_avg_eq_eventProb` for the agreement event. -/
theorem agreementHittingRate_avg_eq_lowDegreeAgreementProb {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F) :
    Probability.avg (fun sample : (Fin m → K) × (Fin m → F) =>
        agreementHittingRate (K := K) (F := F) B Q sample) =
      Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) B Q := by
  have h := subfieldLineEventDensity_avg_eq_eventProb (K := K) (F := F)
    (lowDegreeAgreementEvent (F := F) B Q)
  rw [show (fun sample : (Fin m → K) × (Fin m → F) =>
        agreementHittingRate (K := K) (F := F) B Q sample) =
      fun sample : (Fin m → K) × (Fin m → F) =>
        subfieldLineEventDensity (K := K) (F := F)
          (lowDegreeAgreementEvent (F := F) B Q) sample from rfl]
  rw [h]
  rfl

end
end PCP.MRLowDegree
