import Grassmann.Pseudorandom.Eq30.IndicatorReshape.RoleDecompositions

/-!
# Finite normalization of the equation-(30) role products

This file rewrites an unnormalized role sum over `Omega × Left × Freq` as the frequency-fiber
average that appears in Lemmas 7.2 and 7.3 of TR18-006, and applies this to the cleared
equation-(29) indicator sum after the Term₁ role split.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/--
Finite normalization for the equation (30) role products.  If a raw summand on
`Omega × Left × Freq` is pointwise the square coefficient times `rightMass`,
scaled by `|Omega|·|Left|`, then the unnormalized role sum equals the
frequency-fiber expression of Lemmas 7.2 and 7.3.  The frequency
coordinate remains an unnormalized sum, as in the paper.
-/
theorem sum_roleProduct_eq_frequencyFiberAvg_of_pointwise_scaled
    {Omega Left Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Left] [Nonempty Left]
    [Fintype Freq]
    (term : Omega × Left × Freq → ℝ)
    (coeff : Omega → Left → Freq → ℝ) (rightMass : ℝ)
    (hterm : ∀ roles,
      term roles =
        ((coeff roles.1 roles.2.1 roles.2.2) ^ 2 * rightMass) /
          ((Fintype.card Omega : ℝ) * (Fintype.card Left : ℝ))) :
    (∑ roles : Omega × Left × Freq, term roles) =
      Probability.avg (fun omega : Omega => ∑ freq : Freq,
        Probability.avg (fun left : Left => (coeff omega left freq) ^ 2) * rightMass) := by
  classical
  have hOmega : (Fintype.card Omega : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Omega ≠ 0)
  have hLeft : (Fintype.card Left : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Left ≠ 0)
  calc
    (∑ roles : Omega × Left × Freq, term roles)
        = ∑ roles : Omega × Left × Freq,
            ((coeff roles.1 roles.2.1 roles.2.2) ^ 2 * rightMass) /
              ((Fintype.card Omega : ℝ) * (Fintype.card Left : ℝ)) := by
          apply Finset.sum_congr rfl
          intro roles _
          exact hterm roles
    _ = Probability.avg (fun omega : Omega => ∑ freq : Freq,
          Probability.avg (fun left : Left => (coeff omega left freq) ^ 2) * rightMass) := by
          unfold Probability.avg
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          field_simp [hOmega, hLeft]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro omega _
          rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro freq _
          rw [Finset.mul_sum]
          field_simp [hOmega, hLeft]
          field_simp [hLeft]
          rw [← Finset.sum_div]
          field_simp [hLeft]
          rw [← Finset.mul_sum]

/--
Inequality version of `sum_roleProduct_eq_frequencyFiberAvg_of_pointwise_scaled`:
pointwise domination of the raw role summand by the scaled square average implies
domination of the full role sum by the frequency-fiber expression.
-/
theorem sum_roleProduct_le_frequencyFiberAvg_of_pointwise_scaled_le
    {Omega Left Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Left] [Nonempty Left]
    [Fintype Freq]
    (term : Omega × Left × Freq → ℝ)
    (coeff : Omega → Left → Freq → ℝ) (rightMass : ℝ)
    (hterm : ∀ roles,
      term roles ≤
        ((coeff roles.1 roles.2.1 roles.2.2) ^ 2 * rightMass) /
          ((Fintype.card Omega : ℝ) * (Fintype.card Left : ℝ))) :
    (∑ roles : Omega × Left × Freq, term roles) ≤
      Probability.avg (fun omega : Omega => ∑ freq : Freq,
        Probability.avg (fun left : Left => (coeff omega left freq) ^ 2) * rightMass) := by
  let upper : Omega × Left × Freq → ℝ := fun roles =>
    ((coeff roles.1 roles.2.1 roles.2.2) ^ 2 * rightMass) /
      ((Fintype.card Omega : ℝ) * (Fintype.card Left : ℝ))
  calc
    (∑ roles : Omega × Left × Freq, term roles)
        ≤ ∑ roles : Omega × Left × Freq, upper roles := by
          exact Finset.sum_le_sum (fun roles _ => hterm roles)
    _ = Probability.avg (fun omega : Omega => ∑ freq : Freq,
          Probability.avg (fun left : Left => (coeff omega left freq) ^ 2) *
            rightMass) := by
          exact
            sum_roleProduct_eq_frequencyFiberAvg_of_pointwise_scaled
              (term := upper) (coeff := coeff) (rightMass := rightMass)
              (fun roles => rfl)

/--
Reindex the cleared indicator sum by the Lemma 7.2 equation (30) role split:
shared `(W,Y,D)`, private-left `(Q,N,P,T)`, and residual frequency `(Z,B)`.
-/
theorem eq29ClearedIndicatorSum_eq_sum_termOneRoles
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (coeffMap :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ) :
    eq29ClearedIndicatorSum coeffMap =
      ∑ roles :
        (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
          Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
            Eq29.ClearedFrequency.TermOneFreq V sigma3 sigma4),
        coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles)) := by
  rw [eq29ClearedIndicatorSum_eq_sum_forcedProduct coeffMap]
  apply Fintype.sum_equiv
    (Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V sigma1
      sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
  intro freq
  rfl

/--
Equation (30) Term₁ finite normalization after the role split.  Once the
Fourier coefficient product is pointwise identified with a scaled
square over roles, the cleared indicator sum has the
`avg shared / sum freq / avg left` shape of the Lemma 7.2 bound.
-/
theorem eq29ClearedIndicatorSum_eq_termOneFrequencyFiberAvg_of_pointwise_scaled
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
        coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles)) =
          ((coeff roles.1 roles.2.1 roles.2.2) ^ 2 * rightMass) /
            ((Fintype.card
                (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2
                  d0Right) : ℝ) *
              (Fintype.card
                (Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5
                  phi6) : ℝ))) :
    eq29ClearedIndicatorSum coeffMap =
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
  exact
    sum_roleProduct_eq_frequencyFiberAvg_of_pointwise_scaled
      (term := fun roles =>
        coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles)))
      (coeff := coeff) (rightMass := rightMass) hpoint

/--
Equation (30) Term₁ finite normalization with pointwise domination rather than
pointwise equality, the form available after the Cauchy–Schwarz steps: the cleared indicator sum
is bounded by the frequency-fiber expression of the Lemma 7.2 bound.
-/
theorem eq29ClearedIndicatorSum_le_termOneFrequencyFiberAvg_of_pointwise_scaled_le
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
        coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles)) ≤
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
  exact
    sum_roleProduct_le_frequencyFiberAvg_of_pointwise_scaled_le
      (term := fun roles =>
        coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles)))
      (coeff := coeff) (rightMass := rightMass) hpoint


end Fourier.NormalForm
end Grassmann.Pseudorandom
