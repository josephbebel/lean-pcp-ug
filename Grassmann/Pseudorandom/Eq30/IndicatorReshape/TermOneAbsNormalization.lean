import Grassmann.Pseudorandom.Eq30.IndicatorReshape.RoleFiniteNormalization

/-!
# Absolute-value normalization of the equation-(30) role sums

This file proves the equation-(30) Term₁ and Term₂ finite normalizations after taking absolute
values, which is the form used for the Cauchy–Schwarz step. It also contains the Term₂ role split
of the cleared indicator sum and the Term₁ bound of Lemma 7.2 of TR18-006 obtained from a
pointwise scaled-square identity.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/--
Equation (30) Term₁ finite normalization after taking absolute values.  This is
the sufficient form for the Cauchy–Schwarz step: it is enough to
bound the absolute value of each forced-role summand by the scaled square
average, because the signed forced-role sum is bounded by the sum of absolute
values.
-/
theorem eq29ClearedIndicatorSum_le_termOneFrequencyFiberAvg_of_abs_pointwise_scaled_le
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeffMap :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ)
    (coeff :
      Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right →
        Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 →
          Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4 → ℝ)
    (rightMass : ℝ)
    (hpoint :
      ∀ roles :
        (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
          Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
            Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4),
        |coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles))| ≤
          ((coeff roles.1 roles.2.1 roles.2.2) ^ 2 * rightMass) /
            ((Fintype.card
                (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2
                  d0Right) : ℝ) *
              (Fintype.card
                (Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5
                  phi6) : ℝ))) :
    eq29ClearedIndicatorSum coeffMap ≤
      Probability.avg
        (fun shared :
          Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right =>
          ∑ freq :
            Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4,
            Probability.avg
              (fun left :
                Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5
                  phi6 =>
                (coeff shared left freq) ^ 2) * rightMass) := by
  rw [eq29ClearedIndicatorSum_eq_sum_termOneRoles coeffMap]
  calc
    (∑ roles :
        (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
          Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
            Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4),
        coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles))) ≤
        ∑ roles :
          (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
            Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
              Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4),
          |coeffMap
            (Eq29.ClearedFrequency.ofForcedProduct
              ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
                sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                delta1).symm roles))| := by
          exact Finset.sum_le_sum (fun roles _ => le_abs_self _)
    _ ≤ Probability.avg
          (fun shared :
            Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2
              d0Right =>
            ∑ freq :
              Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4,
              Probability.avg
                (fun left :
                  Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5
                    phi6 =>
                  (coeff shared left freq) ^ 2) * rightMass) := by
          exact
            sum_roleProduct_le_frequencyFiberAvg_of_pointwise_scaled_le
              (term := fun roles =>
                |coeffMap
                  (Eq29.ClearedFrequency.ofForcedProduct
                    ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
                      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                      delta1).symm roles))|)
              (coeff := coeff) (rightMass := rightMass) hpoint

/--
Eq. (29) sign discard for the Term₁ role split.  After forced support and the
Eq. (30) `(shared,left,freq)` reindexing, the signed Section 7 indicator sum is
bounded by the sum of absolute forced-role coefficients.
-/
theorem eq29ClearedIndicatorSum_le_sum_abs_termOneRoles
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeffMap :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ) :
    eq29ClearedIndicatorSum coeffMap ≤
      ∑ roles :
        (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
          Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
            Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4),
        |coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles))| := by
  rw [eq29ClearedIndicatorSum_eq_sum_termOneRoles coeffMap]
  exact Finset.sum_le_sum (fun roles _ =>
    le_abs_self
      (coeffMap
        (Eq29.ClearedFrequency.ofForcedProduct
          ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
            delta1).symm roles))))

/--
Reindex the cleared indicator sum by the Lemma 7.3 equation (30) role split:
shared `(W,Z,P,Q)`, private-left `(Y,B,T,N)`, and residual frequency `D`.
-/
theorem eq29ClearedIndicatorSum_eq_sum_termTwoRoles
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeffMap :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ) :
    eq29ClearedIndicatorSum coeffMap =
      ∑ roles :
        (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
          Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
            Eq29.ClearedFrequency.TermTwoFreq V d0Right),
        coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles)) := by
  rw [eq29ClearedIndicatorSum_eq_sum_forcedProduct coeffMap]
  apply Fintype.sum_equiv
    (Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V sigma1
      sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
  intro freq
  rfl

/--
Equation (30) Term₂ finite normalization after the role split.  This is the
`(4,2)` analogue of
`eq29ClearedIndicatorSum_eq_termOneFrequencyFiberAvg_of_pointwise_scaled`.
-/
theorem eq29ClearedIndicatorSum_eq_termTwoFrequencyFiberAvg_of_pointwise_scaled
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeffMap :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ)
    (coeff :
      Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a →
        Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 →
          Eq29.ClearedFrequency.TermTwoFreq V d0Right → ℝ)
    (rightMass : ℝ)
    (hpoint :
      ∀ roles :
        (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
          Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
            Eq29.ClearedFrequency.TermTwoFreq V d0Right),
        coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles)) =
          ((coeff roles.1 roles.2.1 roles.2.2) ^ 2 * rightMass) /
            ((Fintype.card
                (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3
                  phi5 psi7a) : ℝ) *
              (Fintype.card
                (Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
                  delta1) : ℝ))) :
    eq29ClearedIndicatorSum coeffMap =
      Probability.avg
        (fun shared :
          Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5
            psi7a =>
          ∑ freq : Eq29.ClearedFrequency.TermTwoFreq V d0Right,
            Probability.avg
              (fun left :
                Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
                  delta1 =>
                (coeff shared left freq) ^ 2) * rightMass) := by
  rw [eq29ClearedIndicatorSum_eq_sum_termTwoRoles coeffMap]
  exact
    sum_roleProduct_eq_frequencyFiberAvg_of_pointwise_scaled
      (term := fun roles =>
        coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles)))
      (coeff := coeff) (rightMass := rightMass) hpoint

/--
Equation (30) Term₂ finite normalization with pointwise domination rather than
pointwise equality.  This is the `(4,2)` analogue of
`eq29ClearedIndicatorSum_le_termOneFrequencyFiberAvg_of_pointwise_scaled_le`.
-/
theorem eq29ClearedIndicatorSum_le_termTwoFrequencyFiberAvg_of_pointwise_scaled_le
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeffMap :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ)
    (coeff :
      Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a →
        Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 →
          Eq29.ClearedFrequency.TermTwoFreq V d0Right → ℝ)
    (rightMass : ℝ)
    (hpoint :
      ∀ roles :
        (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
          Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
            Eq29.ClearedFrequency.TermTwoFreq V d0Right),
        coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles)) ≤
          ((coeff roles.1 roles.2.1 roles.2.2) ^ 2 * rightMass) /
            ((Fintype.card
                (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3
                  phi5 psi7a) : ℝ) *
              (Fintype.card
                (Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
                  delta1) : ℝ))) :
    eq29ClearedIndicatorSum coeffMap ≤
      Probability.avg
        (fun shared :
          Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5
            psi7a =>
          ∑ freq : Eq29.ClearedFrequency.TermTwoFreq V d0Right,
            Probability.avg
              (fun left :
                Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
                  delta1 =>
                (coeff shared left freq) ^ 2) * rightMass) := by
  rw [eq29ClearedIndicatorSum_eq_sum_termTwoRoles coeffMap]
  exact
    sum_roleProduct_le_frequencyFiberAvg_of_pointwise_scaled_le
      (term := fun roles =>
        coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles)))
      (coeff := coeff) (rightMass := rightMass) hpoint

/--
Equation (30) Term₂ finite normalization after taking absolute values.  This
is the `(4,2)` counterpart of
`eq29ClearedIndicatorSum_le_termOneFrequencyFiberAvg_of_abs_pointwise_scaled_le`.
-/
theorem eq29ClearedIndicatorSum_le_termTwoFrequencyFiberAvg_of_abs_pointwise_scaled_le
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeffMap :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ)
    (coeff :
      Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a →
        Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 →
          Eq29.ClearedFrequency.TermTwoFreq V d0Right → ℝ)
    (rightMass : ℝ)
    (hpoint :
      ∀ roles :
        (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
          Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
            Eq29.ClearedFrequency.TermTwoFreq V d0Right),
        |coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles))| ≤
          ((coeff roles.1 roles.2.1 roles.2.2) ^ 2 * rightMass) /
            ((Fintype.card
                (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3
                  phi5 psi7a) : ℝ) *
              (Fintype.card
                (Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
                  delta1) : ℝ))) :
    eq29ClearedIndicatorSum coeffMap ≤
      Probability.avg
        (fun shared :
          Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5
            psi7a =>
          ∑ freq : Eq29.ClearedFrequency.TermTwoFreq V d0Right,
            Probability.avg
              (fun left :
                Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
                  delta1 =>
                (coeff shared left freq) ^ 2) * rightMass) := by
  rw [eq29ClearedIndicatorSum_eq_sum_termTwoRoles coeffMap]
  calc
    (∑ roles :
        (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5
            psi7a ×
          Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
            delta1 ×
            Eq29.ClearedFrequency.TermTwoFreq V d0Right),
        coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles))) ≤
        ∑ roles :
          (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5
              psi7a ×
            Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
              delta1 ×
              Eq29.ClearedFrequency.TermTwoFreq V d0Right),
          |coeffMap
            (Eq29.ClearedFrequency.ofForcedProduct
              ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
                sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                delta1).symm roles))| := by
          exact Finset.sum_le_sum (fun roles _ => le_abs_self _)
    _ ≤ Probability.avg
          (fun shared :
            Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5
              psi7a =>
            ∑ freq : Eq29.ClearedFrequency.TermTwoFreq V d0Right,
              Probability.avg
                (fun left :
                  Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
                    delta1 =>
                  (coeff shared left freq) ^ 2) * rightMass) := by
          exact
            sum_roleProduct_le_frequencyFiberAvg_of_pointwise_scaled_le
              (term := fun roles =>
                |coeffMap
                  (Eq29.ClearedFrequency.ofForcedProduct
                    ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
                      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                      delta1).symm roles))|)
              (coeff := coeff) (rightMass := rightMass) hpoint

/--
Eq. (29) sign discard for the Term₂ role split.  This is the `(4,2)`
counterpart of `eq29ClearedIndicatorSum_le_sum_abs_termOneRoles`.
-/
theorem eq29ClearedIndicatorSum_le_sum_abs_termTwoRoles
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeffMap :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ) :
    eq29ClearedIndicatorSum coeffMap ≤
      ∑ roles :
        (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
          Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
            Eq29.ClearedFrequency.TermTwoFreq V d0Right),
        |coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles))| := by
  rw [eq29ClearedIndicatorSum_eq_sum_termTwoRoles coeffMap]
  exact Finset.sum_le_sum (fun roles _ =>
    le_abs_self
      (coeffMap
        (Eq29.ClearedFrequency.ofForcedProduct
          ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
            delta1).symm roles))))

/--
Equation (30) Term₂ finite normalization after taking absolute values at the
sum level: the hypothesis bounds the whole sum of absolute role coefficients
rather than each summand.
-/
theorem eq29ClearedIndicatorSum_le_termTwoFrequencyFiberAvg_of_abs_roleSum_le
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeffMap :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ)
    (coeff :
      Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a →
        Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 →
          Eq29.ClearedFrequency.TermTwoFreq V d0Right → ℝ)
    (rightMass : ℝ)
    (habs :
      (∑ roles :
        (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
          Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 ×
            Eq29.ClearedFrequency.TermTwoFreq V d0Right),
        |coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles))|) ≤
        Probability.avg
          (fun shared :
            Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5
              psi7a =>
            ∑ freq : Eq29.ClearedFrequency.TermTwoFreq V d0Right,
              Probability.avg
                (fun left :
                  Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
                    delta1 =>
                  (coeff shared left freq) ^ 2) * rightMass)) :
    eq29ClearedIndicatorSum coeffMap ≤
      Probability.avg
        (fun shared :
          Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5
            psi7a =>
          ∑ freq : Eq29.ClearedFrequency.TermTwoFreq V d0Right,
            Probability.avg
              (fun left :
                Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
                  delta1 =>
                (coeff shared left freq) ^ 2) * rightMass) := by
  exact
    (eq29ClearedIndicatorSum_le_sum_abs_termTwoRoles coeffMap).trans
      habs

/--
Term₁ bound (Lemma 7.2 of TR18-006) from the eq. (30) role-product summand shape.

The coefficient-side hypothesis is a pointwise scaled-square identity over the role product. From
it the lemma performs the forced-product reindexing, the finite normalization, the Lemma A.5 fold,
and the final Lemma 7.2 estimate.
-/
theorem eq29ClearedIndicatorSum_le_termOneBound_of_pointwise_scaled
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeffMap :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ)
    (coeff :
      Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right →
        Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 →
          Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4 → ℝ)
    {eta eps : ℝ}
    {r13 deltaTail omega1 omega2 vBlock gammaBar : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hpoint :
      ∀ roles :
        (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
          Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
            Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4),
        coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles)) =
          ((coeff roles.1 roles.2.1 roles.2.2) ^ 2 *
              Probability.avg (fun z : HVertex (Fin idx.1) V =>
                (theorem213ZoomLevelTable F idx z) ^ 2)) /
            ((Fintype.card
                (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2
                  d0Right) : ℝ) *
              (Fintype.card
                (Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5
                  phi6) : ℝ)))
    (hbase :
      ∀ shared :
        Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
          Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4,
        Probability.avg
            (fun left :
              Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 =>
              (Fintype.card
                  (Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4) : ℝ) *
                (coeff shared.1 left shared.2) ^ 2) ≤
          lemma320FinalBound idx.1
            (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock gammaBar
              sigma1 sigma2 d0Right psi7a delta1 phi5 phi6 * l) eps) :
    eq29ClearedIndicatorSum coeffMap ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock gammaBar
          sigma1 sigma2 d0Right psi7a delta1 phi5 phi6)
        idx.1 l eta eps := by
  refine le_trans ?_
    (Fourier.Section7.termOneBound_of_frequencyFiberProductReduction_theorem213_rightZoomSq
      B hB hBasis idx coeff heps hFourierEta
      (max'_univ_image_le_of_forall_le _ _ _ hbase))
  exact le_of_eq <|
    eq29ClearedIndicatorSum_eq_termOneFrequencyFiberAvg_of_pointwise_scaled
      coeffMap coeff
      (Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2))
      hpoint


end Fourier.NormalForm
end Grassmann.Pseudorandom
