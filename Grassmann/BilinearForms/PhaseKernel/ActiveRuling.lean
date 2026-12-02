import Grassmann.BilinearForms.Phase.Derivatives
import Grassmann.BilinearForms.PhaseKernel.IncidenceRigidity

/-!
# Global uniqueness of the active ruling

This file proves the globalization step of Phase J of the robust generalized-cross theorem (see
`Grassmann.BilinearForms.MainTheorem`): the ruling that is active does not depend on the
translation direction. Integral derivative models (with values in `{-1, 0, 1}`, or bounded) turn
the incidence estimates into a bound on the smaller of the derivative energies of two distinct
rulings. If two distinct rulings were active at different directions, the additive derivative
cocycle would make both active at the sum direction; this gives the robust version
(`atMostOne_global_rulingDerivativeStronglyActive`, with energy thresholds) and the exact
version (`atMostOne_global_rulingDerivativeActive`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Squared uniform `L2` energy of an additive derivative. -/
def additiveDerivativeEnergy {q : ℕ}
    (a : (Fin q → F2) → ℝ) (t : Fin q → F2) : ℝ :=
  Probability.avg (fun z => additiveDerivative t a z ^ 2)

/-- A trit-valued integral model has second moment equal to its unit activity. -/
theorem avg_intCast_sq_eq_unitRulingActivity_of_trit {q : ℕ}
    (k : (Fin q → F2) → ℤ)
    (htrit : ∀ z, k z = -1 ∨ k z = 0 ∨ k z = 1) :
    Probability.avg (fun z => (k z : ℝ) ^ 2) = unitRulingActivity k := by
  unfold unitRulingActivity
  apply Probability.avg_eq_of_const
  intro z
  rcases htrit z with hz | hz | hz <;> simp [hz]

/-- The second moment of a bounded integral model is its unit activity plus at most the
squared bound times the probability of leaving the trits. -/
theorem avg_intCast_sq_le_unitRulingActivity_add_nontrit {q : ℕ}
    (k : (Fin q → F2) → ℤ) (B : ℝ)
    (hbound : ∀ z, |(k z : ℝ)| ≤ B) :
    Probability.avg (fun z => (k z : ℝ) ^ 2) ≤
      unitRulingActivity k +
        B ^ 2 * Probability.avg (fun z => nontritIndicator (k z)) := by
  unfold unitRulingActivity
  have hpointwise (z : Fin q → F2) :
      (k z : ℝ) ^ 2 ≤
        (if k z = 1 ∨ k z = -1 then 1 else 0) +
          B ^ 2 * nontritIndicator (k z) := by
    by_cases htrit : k z = -1 ∨ k z = 0 ∨ k z = 1
    · rcases htrit with hz | hz | hz <;> simp [nontritIndicator, hz]
    · have hB : 0 ≤ B := le_trans (abs_nonneg (k z : ℝ)) (hbound z)
      have hsquareAbs : |(k z : ℝ)| ^ 2 ≤ B ^ 2 :=
        (sq_le_sq₀ (abs_nonneg (k z : ℝ)) hB).2 (hbound z)
      rw [sq_abs] at hsquareAbs
      have hnotUnit : ¬(k z = 1 ∨ k z = -1) := by
        omega
      simp [nontritIndicator, htrit, hnotUnit]
      exact hsquareAbs
  apply le_trans (Probability.avg_le_avg hpointwise)
  rw [Probability.avg_add, Probability.avg_mul_left]

/-- Approximation by twice an integral model bounds real derivative energy by twice the
approximation error plus eight times the model's second moment. -/
theorem additiveDerivativeEnergy_le_two_mul_error_add_eight_mul_secondMoment {q : ℕ}
    (a : (Fin q → F2) → ℝ) (t : Fin q → F2)
    (k : (Fin q → F2) → ℤ) (ε M : ℝ)
    (happrox : Probability.avg (fun z =>
      (additiveDerivative t a z - 2 * (k z : ℝ)) ^ 2) ≤ ε)
    (hsecond : Probability.avg (fun z => (k z : ℝ) ^ 2) ≤ M) :
    additiveDerivativeEnergy a t ≤ 2 * ε + 8 * M := by
  have hpointwise (z : Fin q → F2) :
      additiveDerivative t a z ^ 2 ≤
        2 * (additiveDerivative t a z - 2 * (k z : ℝ)) ^ 2 +
          8 * (k z : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (additiveDerivative t a z - 4 * (k z : ℝ))]
  unfold additiveDerivativeEnergy
  apply le_trans (Probability.avg_le_avg hpointwise)
  rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
  nlinarith

/-- Approximation by a trit-valued integral derivative model bounds real derivative energy by
twice the approximation error plus twice the model's unit activity. -/
theorem additiveDerivativeEnergy_le_two_mul_error_add_two_mul_activity {q : ℕ}
    (a : (Fin q → F2) → ℝ) (t : Fin q → F2)
    (k : (Fin q → F2) → ℤ) (ε : ℝ)
    (htrit : ∀ z, k z = -1 ∨ k z = 0 ∨ k z = 1)
    (happrox : Probability.avg (fun z =>
      (additiveDerivative t a z - (k z : ℝ)) ^ 2) ≤ ε) :
    additiveDerivativeEnergy a t ≤ 2 * ε + 2 * unitRulingActivity k := by
  have hpointwise (z : Fin q → F2) :
      additiveDerivative t a z ^ 2 ≤
        2 * (additiveDerivative t a z - (k z : ℝ)) ^ 2 + 2 * (k z : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (additiveDerivative t a z - 2 * (k z : ℝ))]
  unfold additiveDerivativeEnergy
  apply le_trans (Probability.avg_le_avg hpointwise)
  rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
  rw [avg_intCast_sq_eq_unitRulingActivity_of_trit k htrit]
  nlinarith

/-- From incidence rigidity to a pairwise derivative-energy bound (Phase J). If each derivative
of `a r` in direction `t` is within squared error `ε` of an antisymmetric `{-1, 0, 1}`-valued
integral model, then for distinct rulings `u ≠ u'` the smaller of the two derivative energies is
at most `2ε + 2√(2E)`, where `E` is the incidence readout error of the models. -/
theorem min_additiveDerivativeEnergy_le_of_incidenceReadoutError {p q : ℕ}
    (a : NonzeroVector p → (Fin q → F2) → ℝ)
    (family : NonzeroVector p → (Fin q → F2) → ℤ) (t : Fin q → F2)
    (htrit : ∀ r z, family r z = -1 ∨ family r z = 0 ∨ family r z = 1)
    (hantisymmetric : ∀ r z, family r (z + t) = -family r z)
    (target : MatrixSpace p q → (Fin p → F2) → ℤ)
    (htarget : ∀ T s, target T s = -1 ∨ target T s = 0 ∨ target T s = 1)
    (ε : ℝ) (happrox : ∀ r, Probability.avg (fun z =>
      (additiveDerivative t (a r) z - (family r z : ℝ)) ^ 2) ≤ ε)
    (u u' : NonzeroVector p) (hne : u ≠ u') :
    min (additiveDerivativeEnergy (a u) t) (additiveDerivativeEnergy (a u') t) ≤
      2 * ε + 2 * Real.sqrt (2 * incidenceReadoutError family target) := by
  have hneValues : u.1 ≠ u'.1 := by
    intro h
    exact hne (Subtype.ext h)
  have hproduct := unitRulingActivity_mul_le_two_mul_incidenceReadoutError
    family t hantisymmetric target htarget u u' hneValues
  have herrorNonneg : 0 ≤ incidenceReadoutError family target := by
    unfold incidenceReadoutError
    apply Probability.avg_nonneg
    intro T
    apply Finset.sum_nonneg
    intro s hs
    positivity
  let R := Real.sqrt (2 * incidenceReadoutError family target)
  have hRNonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = 2 * incidenceReadoutError family target := by
    unfold R
    rw [Real.sq_sqrt]
    positivity
  have hminActivity :
      min (unitRulingActivity (family u)) (unitRulingActivity (family u')) ≤ R := by
    by_contra hnot
    have hlt : R < min (unitRulingActivity (family u))
        (unitRulingActivity (family u')) := lt_of_not_ge hnot
    have huGap : 0 < unitRulingActivity (family u) - R := by
      exact sub_pos.mpr (hlt.trans_le (min_le_left _ _))
    have hu'Gap : 0 < unitRulingActivity (family u') - R := by
      exact sub_pos.mpr (hlt.trans_le (min_le_right _ _))
    have hgapProduct : 0 <
        (unitRulingActivity (family u) - R) *
          (unitRulingActivity (family u') - R) := mul_pos huGap hu'Gap
    have hleftGap : 0 ≤ R * (unitRulingActivity (family u) - R) :=
      mul_nonneg hRNonneg huGap.le
    have hrightGap : 0 ≤ R * (unitRulingActivity (family u') - R) :=
      mul_nonneg hRNonneg hu'Gap.le
    nlinarith
  have huEnergy := additiveDerivativeEnergy_le_two_mul_error_add_two_mul_activity
    (a u) t (family u) ε (htrit u) (happrox u)
  have hu'Energy := additiveDerivativeEnergy_le_two_mul_error_add_two_mul_activity
    (a u') t (family u') ε (htrit u') (happrox u')
  rcases le_total (unitRulingActivity (family u))
      (unitRulingActivity (family u')) with hle | hle
  · have huActivity : unitRulingActivity (family u) ≤ R := by
      rw [min_eq_left hle] at hminActivity
      exact hminActivity
    calc
      min (additiveDerivativeEnergy (a u) t) (additiveDerivativeEnergy (a u') t) ≤
          additiveDerivativeEnergy (a u) t := min_le_left _ _
      _ ≤ 2 * ε + 2 * unitRulingActivity (family u) := huEnergy
      _ ≤ 2 * ε + 2 * R := by linarith
  · have hu'Activity : unitRulingActivity (family u') ≤ R := by
      rw [min_eq_right hle] at hminActivity
      exact hminActivity
    calc
      min (additiveDerivativeEnergy (a u) t) (additiveDerivativeEnergy (a u') t) ≤
          additiveDerivativeEnergy (a u') t := min_le_right _ _
      _ ≤ 2 * ε + 2 * unitRulingActivity (family u') := hu'Energy
      _ ≤ 2 * ε + 2 * R := by linarith

/-- The bound of `min_additiveDerivativeEnergy_le_of_incidenceReadoutError` for the even-integer
lift (Phase J): the integral model, bounded by `B`, approximates half of each real derivative
and may take values outside `{-1, 0, 1}`, and each such exception is charged to the incidence
readout error `E`. The smaller derivative energy of two distinct rulings is at most
`2ε + 8√(2E) + 8B²E`. -/
theorem min_additiveDerivativeEnergy_le_of_bounded_incidenceReadoutError {p q : ℕ}
    (a : NonzeroVector p → (Fin q → F2) → ℝ)
    (family : NonzeroVector p → (Fin q → F2) → ℤ) (t : Fin q → F2)
    (hantisymmetric : ∀ r z, family r (z + t) = -family r z)
    (target : MatrixSpace p q → (Fin p → F2) → ℤ)
    (htarget : ∀ T s, target T s = -1 ∨ target T s = 0 ∨ target T s = 1)
    (B ε : ℝ) (hbound : ∀ r z, |(family r z : ℝ)| ≤ B)
    (happrox : ∀ r, Probability.avg (fun z =>
      (additiveDerivative t (a r) z - 2 * (family r z : ℝ)) ^ 2) ≤ ε)
    (u u' : NonzeroVector p) (hne : u ≠ u') :
    min (additiveDerivativeEnergy (a u) t) (additiveDerivativeEnergy (a u') t) ≤
      2 * ε + 8 * Real.sqrt (2 * incidenceReadoutError family target) +
        8 * B ^ 2 * incidenceReadoutError family target := by
  have hneValues : u.1 ≠ u'.1 := by
    intro h
    exact hne (Subtype.ext h)
  have hproduct := unitRulingActivity_mul_le_two_mul_incidenceReadoutError
    family t hantisymmetric target htarget u u' hneValues
  have herrorNonneg : 0 ≤ incidenceReadoutError family target := by
    unfold incidenceReadoutError
    apply Probability.avg_nonneg
    intro T
    apply Finset.sum_nonneg
    intro s hs
    positivity
  let R := Real.sqrt (2 * incidenceReadoutError family target)
  have hRNonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = 2 * incidenceReadoutError family target := by
    unfold R
    rw [Real.sq_sqrt]
    positivity
  have hminActivity :
      min (unitRulingActivity (family u)) (unitRulingActivity (family u')) ≤ R := by
    by_contra hnot
    have hlt : R < min (unitRulingActivity (family u))
        (unitRulingActivity (family u')) := lt_of_not_ge hnot
    have huGap : 0 < unitRulingActivity (family u) - R := by
      exact sub_pos.mpr (hlt.trans_le (min_le_left _ _))
    have hu'Gap : 0 < unitRulingActivity (family u') - R := by
      exact sub_pos.mpr (hlt.trans_le (min_le_right _ _))
    have hgapProduct : 0 <
        (unitRulingActivity (family u) - R) *
          (unitRulingActivity (family u') - R) := mul_pos huGap hu'Gap
    have hleftGap : 0 ≤ R * (unitRulingActivity (family u) - R) :=
      mul_nonneg hRNonneg huGap.le
    have hrightGap : 0 ≤ R * (unitRulingActivity (family u') - R) :=
      mul_nonneg hRNonneg hu'Gap.le
    nlinarith
  have hsecond (r : NonzeroVector p) :
      Probability.avg (fun z => (family r z : ℝ) ^ 2) ≤
        unitRulingActivity (family r) +
          B ^ 2 * incidenceReadoutError family target := by
    have hmoment := avg_intCast_sq_le_unitRulingActivity_add_nontrit
      (family r) B (hbound r)
    have hnontrit := avg_nontritIndicator_le_incidenceReadoutError
      family target htarget r
    calc
      Probability.avg (fun z => (family r z : ℝ) ^ 2) ≤
          unitRulingActivity (family r) +
            B ^ 2 * Probability.avg (fun z => nontritIndicator (family r z)) := hmoment
      _ ≤ unitRulingActivity (family r) +
          B ^ 2 * incidenceReadoutError family target := by
        gcongr
  have henergy (r : NonzeroVector p) :
      additiveDerivativeEnergy (a r) t ≤
        2 * ε + 8 * (unitRulingActivity (family r) +
          B ^ 2 * incidenceReadoutError family target) := by
    exact additiveDerivativeEnergy_le_two_mul_error_add_eight_mul_secondMoment
      (a r) t (family r) ε _ (happrox r) (hsecond r)
  rcases le_total (unitRulingActivity (family u))
      (unitRulingActivity (family u')) with hle | hle
  · have huActivity : unitRulingActivity (family u) ≤ R := by
      rw [min_eq_left hle] at hminActivity
      exact hminActivity
    calc
      min (additiveDerivativeEnergy (a u) t) (additiveDerivativeEnergy (a u') t) ≤
          additiveDerivativeEnergy (a u) t := min_le_left _ _
      _ ≤ 2 * ε + 8 * (unitRulingActivity (family u) +
          B ^ 2 * incidenceReadoutError family target) := henergy u
      _ ≤ 2 * ε + 8 * R + 8 * B ^ 2 * incidenceReadoutError family target := by
        linarith
  · have hu'Activity : unitRulingActivity (family u') ≤ R := by
      rw [min_eq_right hle] at hminActivity
      exact hminActivity
    calc
      min (additiveDerivativeEnergy (a u) t) (additiveDerivativeEnergy (a u') t) ≤
          additiveDerivativeEnergy (a u') t := min_le_right _ _
      _ ≤ 2 * ε + 8 * (unitRulingActivity (family u') +
          B ^ 2 * incidenceReadoutError family target) := henergy u'
      _ ≤ 2 * ε + 8 * R + 8 * B ^ 2 * incidenceReadoutError family target := by
        linarith

/-- The additive cocycle controls the energy at one direction by the energies at the other two
directions. The constants are chosen so that the thresholds `16 * κ` and `κ` propagate to
`9 * κ` in `additiveDerivativeEnergy_add_gt_nine_mul`. -/
theorem additiveDerivativeEnergy_le_four_thirds_add_four {q : ℕ}
    (a : (Fin q → F2) → ℝ) (s t : Fin q → F2) :
    additiveDerivativeEnergy a s ≤
      (4 / 3 : ℝ) * additiveDerivativeEnergy a (s + t) +
        4 * additiveDerivativeEnergy a t := by
  have htranslate :
      Probability.avg (fun z => additiveDerivative s a (z + t) ^ 2) =
        additiveDerivativeEnergy a s := by
    unfold additiveDerivativeEnergy
    exact Probability.avg_equiv (Equiv.vaddConst t)
      (fun z => additiveDerivative s a z ^ 2)
  calc
    additiveDerivativeEnergy a s =
        Probability.avg (fun z => additiveDerivative s a (z + t) ^ 2) := htranslate.symm
    _ ≤ Probability.avg (fun z =>
        (4 / 3 : ℝ) * additiveDerivative (s + t) a z ^ 2 +
          4 * additiveDerivative t a z ^ 2) := by
      apply Probability.avg_le_avg
      intro z
      have hcocycle := additiveDerivative_add s t a z
      have hrearrange :
          additiveDerivative s a (z + t) =
            additiveDerivative (s + t) a z - additiveDerivative t a z := by
        linarith
      rw [hrearrange]
      nlinarith [sq_nonneg
        (additiveDerivative (s + t) a z + 3 * additiveDerivative t a z)]
    _ = (4 / 3 : ℝ) * additiveDerivativeEnergy a (s + t) +
        4 * additiveDerivativeEnergy a t := by
      rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
      rfl

/-- Cocycle propagation of activity (Phase J). A direction with derivative energy above
`16 * κ` remains above `9 * κ` after adding a direction whose derivative energy is at most
`κ`. -/
theorem additiveDerivativeEnergy_add_gt_nine_mul {q : ℕ}
    (a : (Fin q → F2) → ℝ) (s t : Fin q → F2) (κ : ℝ)
    (hstrong : 16 * κ < additiveDerivativeEnergy a s)
    (hcross : additiveDerivativeEnergy a t ≤ κ) :
    9 * κ < additiveDerivativeEnergy a (s + t) := by
  have henergy := additiveDerivativeEnergy_le_four_thirds_add_four a s t
  nlinarith

/-- A ruling is strongly active at a direction when its derivative energy exceeds `16 * κ`. -/
def RulingDerivativeStronglyActive {p q : ℕ}
    (a : NonzeroVector p → (Fin q → F2) → ℝ) (κ : ℝ)
    (r : NonzeroVector p) (t : Fin q → F2) : Prop :=
  16 * κ < additiveDerivativeEnergy (a r) t

/-- Global uniqueness of the strongly active ruling (Phase J). If distinct rulings have
pairwise minimum derivative energy at most `κ` in every direction, then at most one ruling is
strongly active at all: if `u` is strongly active in some direction and `u'` in some possibly
different direction, then `u = u'`. This is the quantitative core of the stability paper's lemma
that at most one ruling is active: the active ruling does not depend on the direction. -/
theorem atMostOne_global_rulingDerivativeStronglyActive {p q : ℕ}
    (a : NonzeroVector p → (Fin q → F2) → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hpairwise : ∀ t u u', u ≠ u' →
      min (additiveDerivativeEnergy (a u) t) (additiveDerivativeEnergy (a u') t) ≤ κ) :
    ∀ u u' : NonzeroVector p,
      (∃ s, RulingDerivativeStronglyActive a κ u s) →
      (∃ t, RulingDerivativeStronglyActive a κ u' t) → u = u' := by
  intro u u' hu hu'
  obtain ⟨s, hs⟩ := hu
  obtain ⟨t, ht⟩ := hu'
  by_contra hne
  unfold RulingDerivativeStronglyActive at hs ht
  have hcrossAtS : additiveDerivativeEnergy (a u') s ≤ κ := by
    by_contra hnot
    have huAbove : κ < additiveDerivativeEnergy (a u) s := by
      nlinarith
    have hu'Above : κ < additiveDerivativeEnergy (a u') s := lt_of_not_ge hnot
    exact (not_lt_of_ge (hpairwise s u u' hne)) (lt_min huAbove hu'Above)
  have hcrossAtT : additiveDerivativeEnergy (a u) t ≤ κ := by
    by_contra hnot
    have huAbove : κ < additiveDerivativeEnergy (a u) t := lt_of_not_ge hnot
    have hu'Above : κ < additiveDerivativeEnergy (a u') t := by
      nlinarith
    exact (not_lt_of_ge (hpairwise t u u' hne)) (lt_min huAbove hu'Above)
  have hsum : 9 * κ < additiveDerivativeEnergy (a u) (s + t) :=
    additiveDerivativeEnergy_add_gt_nine_mul (a u) s t κ hs hcrossAtT
  have hsum' : 9 * κ < additiveDerivativeEnergy (a u') (s + t) := by
    have hpropagate :=
      additiveDerivativeEnergy_add_gt_nine_mul (a u') t s κ ht hcrossAtS
    rw [add_comm] at hpropagate
    exact hpropagate
  have huAbove : κ < additiveDerivativeEnergy (a u) (s + t) := by
    nlinarith
  have hu'Above : κ < additiveDerivativeEnergy (a u') (s + t) := by
    nlinarith
  exact (not_lt_of_ge (hpairwise (s + t) u u' hne)) (lt_min huAbove hu'Above)

/-- If ruling `u` is strongly active in some direction, every other ruling has derivative
energy at most `16 * κ` in every direction. Consequently the total energy of the other rulings,
averaged along any finite subgroup, is at most their number times `16 * κ`. -/
theorem sum_side_avg_additiveDerivativeEnergy_le_of_stronglyActive {p q : ℕ}
    (a : NonzeroVector p → (Fin q → F2) → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hpairwise : ∀ t u u', u ≠ u' →
      min (additiveDerivativeEnergy (a u) t) (additiveDerivativeEnergy (a u') t) ≤ κ)
    (u : NonzeroVector p) (hu : ∃ s, RulingDerivativeStronglyActive a κ u s)
    (K : AddSubgroup (Fin q → F2)) [Fintype K] :
    (∑ r ∈ Finset.univ.erase u,
      Probability.avg (fun t : K => additiveDerivativeEnergy (a r) t.1)) ≤
        (Finset.univ.erase u).card * (16 * κ) := by
  have hglobal := atMostOne_global_rulingDerivativeStronglyActive a κ hκ hpairwise
  have hside (r : NonzeroVector p) (hr : r ∈ Finset.univ.erase u)
      (t : Fin q → F2) :
      additiveDerivativeEnergy (a r) t ≤ 16 * κ := by
    by_contra hnot
    have hstrong : RulingDerivativeStronglyActive a κ r t := by
      unfold RulingDerivativeStronglyActive
      exact lt_of_not_ge hnot
    have hru : r = u := hglobal r u ⟨t, hstrong⟩ hu
    exact (Finset.ne_of_mem_erase hr) hru
  calc
    (∑ r ∈ Finset.univ.erase u,
        Probability.avg (fun t : K => additiveDerivativeEnergy (a r) t.1)) ≤
        ∑ r ∈ Finset.univ.erase u, 16 * κ := by
      apply Finset.sum_le_sum
      intro r hr
      calc
        Probability.avg (fun t : K => additiveDerivativeEnergy (a r) t.1) ≤
            Probability.avg (fun _t : K => 16 * κ) := by
          apply Probability.avg_le_avg
          intro t
          exact hside r hr t.1
        _ = 16 * κ := Probability.avg_const _
    _ = (Finset.univ.erase u).card * (16 * κ) := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- If no ruling is strongly active, every ruling has derivative energy at most `16 * κ` in
every direction, so the total energy of the rulings other than `u`, averaged along any finite
subgroup, is at most their number times `16 * κ`. -/
theorem sum_side_avg_additiveDerivativeEnergy_le_of_noStronglyActive {p q : ℕ}
    (a : NonzeroVector p → (Fin q → F2) → ℝ) (κ : ℝ)
    (hnone : ∀ r t, ¬RulingDerivativeStronglyActive a κ r t)
    (u : NonzeroVector p) (K : AddSubgroup (Fin q → F2)) [Fintype K] :
    (∑ r ∈ Finset.univ.erase u,
      Probability.avg (fun t : K => additiveDerivativeEnergy (a r) t.1)) ≤
        (Finset.univ.erase u).card * (16 * κ) := by
  have hbound (r : NonzeroVector p) (t : Fin q → F2) :
      additiveDerivativeEnergy (a r) t ≤ 16 * κ := by
    exact not_lt.mp (hnone r t)
  calc
    (∑ r ∈ Finset.univ.erase u,
        Probability.avg (fun t : K => additiveDerivativeEnergy (a r) t.1)) ≤
        ∑ r ∈ Finset.univ.erase u, 16 * κ := by
      apply Finset.sum_le_sum
      intro r hr
      calc
        Probability.avg (fun t : K => additiveDerivativeEnergy (a r) t.1) ≤
            Probability.avg (fun _t : K => 16 * κ) := by
          apply Probability.avg_le_avg
          intro t
          exact hbound r t.1
        _ = 16 * κ := Probability.avg_const _
    _ = (Finset.univ.erase u).card * (16 * κ) := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- A ruling is active at a translation direction when its additive derivative is not
identically zero. -/
def RulingDerivativeActive {p q : ℕ}
    (a : NonzeroVector p → (Fin q → F2) → ℝ)
    (r : NonzeroVector p) (t : Fin q → F2) : Prop :=
  ∃ z, additiveDerivative t (a r) z ≠ 0

/-- Exact globalization (Phase J). If every translation direction activates at most one
ruling, then at most one ruling is active over all translation directions. -/
theorem atMostOne_global_rulingDerivativeActive {p q : ℕ}
    (a : NonzeroVector p → (Fin q → F2) → ℝ)
    (hperDirection : ∀ t r r',
      RulingDerivativeActive a r t → RulingDerivativeActive a r' t → r = r') :
    ∀ r r' : NonzeroVector p,
      (∃ t, RulingDerivativeActive a r t) →
      (∃ t, RulingDerivativeActive a r' t) → r = r' := by
  intro r r' hr hr'
  obtain ⟨s, z, hsz⟩ := hr
  obtain ⟨t, w, htw⟩ := hr'
  by_contra hrr'
  have hrtInactive : ¬RulingDerivativeActive a r t := by
    intro hrt
    exact hrr' (hperDirection t r r' hrt ⟨w, htw⟩)
  have hrs'Inactive : ¬RulingDerivativeActive a r' s := by
    intro hrs'
    exact hrr' (hperDirection s r r' ⟨z, hsz⟩ hrs')
  have hrtZero : ∀ x, additiveDerivative t (a r) x = 0 := by
    intro x
    by_contra hx
    exact hrtInactive ⟨x, hx⟩
  have hrs'Zero : ∀ x, additiveDerivative s (a r') x = 0 := by
    intro x
    by_contra hx
    exact hrs'Inactive ⟨x, hx⟩
  have hsumActive : RulingDerivativeActive a r (s + t) := by
    refine ⟨z + t, ?_⟩
    rw [additiveDerivative_add]
    rw [show z + t + t = z by
      funext i
      simp [f2_add_self, add_assoc]]
    rw [hrtZero, add_zero]
    exact hsz
  have hsumActive' : RulingDerivativeActive a r' (s + t) := by
    refine ⟨w, ?_⟩
    rw [additiveDerivative_add, hrs'Zero, zero_add]
    exact htw
  exact hrr' (hperDirection (s + t) r r' hsumActive hsumActive')

end
end Grassmann.BilinearForms
