import Grassmann.Pseudorandom.Eq30.IndicatorReshape.TermOneAbsNormalization

/-!
# Term bounds from pointwise domination

The Term₁ and Term₂ bounds of equation (30) (Lemmas 7.2 and 7.3 of TR18-006) from pointwise
domination, or the pointwise identity, of the equation-(30) role summand. These are the last step
of the indicator-reshape argument.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/--
Term₁ bound (Lemma 7.2) from pointwise domination of the eq. (30) role summand.  This is
the inequality analogue of
`eq29ClearedIndicatorSum_le_termOneBound_of_pointwise_scaled`.
-/
theorem eq29ClearedIndicatorSum_le_termOneBound_of_pointwise_scaled_le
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
              delta1).symm roles)) ≤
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
  exact
    eq29ClearedIndicatorSum_le_termOneFrequencyFiberAvg_of_pointwise_scaled_le
      coeffMap coeff
      (Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2))
      hpoint

/--
Term₁ bound (Lemma 7.2) from pointwise domination of the absolute value of the eq. (30)
role summand: the form that applies after the sign terms in equation (29) have been discarded by
taking absolute values.
-/
theorem eq29ClearedIndicatorSum_le_termOneBound_of_abs_pointwise_scaled_le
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
        |coeffMap
          (Eq29.ClearedFrequency.ofForcedProduct
            ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
              sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
              delta1).symm roles))| ≤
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
  exact
    eq29ClearedIndicatorSum_le_termOneFrequencyFiberAvg_of_abs_pointwise_scaled_le
      coeffMap coeff
      (Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2))
      hpoint

/--
Term₂ bound (Lemma 7.3) from the eq. (30) role-product summand shape.

This is the `(4,2)` analogue of
`eq29ClearedIndicatorSum_le_termOneBound_of_pointwise_scaled`.
-/
theorem eq29ClearedIndicatorSum_le_termTwoBound_of_pointwise_scaled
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
      Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a →
        Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 →
          Eq29.ClearedFrequency.TermTwoFreq V d0Right → ℝ)
    {eta eps : ℝ}
    {r24 deltaTail omega1 omega2 gamma psi7b : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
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
          ((coeff roles.1 roles.2.1 roles.2.2) ^ 2 *
              Probability.avg (fun z : HVertex (Fin idx.1) V =>
                (theorem213ZoomLevelTable F idx z) ^ 2)) /
            ((Fintype.card
                (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3
                  phi5 psi7a) : ℝ) *
              (Fintype.card
                (Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
                  delta1) : ℝ)))
    (hbase :
      ∀ shared :
        Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
          Eq29.ClearedFrequency.TermTwoFreq V d0Right,
        Probability.avg
            (fun left :
              Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
                delta1 =>
              (Fintype.card
                  (Eq29.ClearedFrequency.TermTwoFreq V d0Right) : ℝ) *
                (coeff shared.1 left shared.2) ^ 2) ≤
          lemma320FinalBound idx.1
            (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
              sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 * l) eps) :
    eq29ClearedIndicatorSum coeffMap ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
          sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        idx.1 l eta eps := by
  refine le_trans ?_
    (Fourier.Section7.termTwoBound_of_frequencyFiberProductReduction_theorem213_rightZoomSq
      B hB hBasis idx coeff heps hFourierEta
      (max'_univ_image_le_of_forall_le _ _ _ hbase))
  exact le_of_eq <|
    eq29ClearedIndicatorSum_eq_termTwoFrequencyFiberAvg_of_pointwise_scaled
      coeffMap coeff
      (Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2))
      hpoint

/--
Term₂ bound (Lemma 7.3) from pointwise domination of the eq. (30) role summand.  This is
the `(4,2)` analogue of
`eq29ClearedIndicatorSum_le_termOneBound_of_pointwise_scaled_le`.
-/
theorem eq29ClearedIndicatorSum_le_termTwoBound_of_pointwise_scaled_le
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
      Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a →
        Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 →
          Eq29.ClearedFrequency.TermTwoFreq V d0Right → ℝ)
    {eta eps : ℝ}
    {r24 deltaTail omega1 omega2 gamma psi7b : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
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
          ((coeff roles.1 roles.2.1 roles.2.2) ^ 2 *
              Probability.avg (fun z : HVertex (Fin idx.1) V =>
                (theorem213ZoomLevelTable F idx z) ^ 2)) /
            ((Fintype.card
                (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3
                  phi5 psi7a) : ℝ) *
              (Fintype.card
                (Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
                  delta1) : ℝ)))
    (hbase :
      ∀ shared :
        Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
          Eq29.ClearedFrequency.TermTwoFreq V d0Right,
        Probability.avg
            (fun left :
              Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
                delta1 =>
              (Fintype.card
                  (Eq29.ClearedFrequency.TermTwoFreq V d0Right) : ℝ) *
                (coeff shared.1 left shared.2) ^ 2) ≤
          lemma320FinalBound idx.1
            (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
              sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 * l) eps) :
    eq29ClearedIndicatorSum coeffMap ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
          sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        idx.1 l eta eps := by
  refine le_trans ?_
    (Fourier.Section7.termTwoBound_of_frequencyFiberProductReduction_theorem213_rightZoomSq
      B hB hBasis idx coeff heps hFourierEta
      (max'_univ_image_le_of_forall_le _ _ _ hbase))
  exact
    eq29ClearedIndicatorSum_le_termTwoFrequencyFiberAvg_of_pointwise_scaled_le
      coeffMap coeff
      (Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2))
      hpoint

/--
Term₂ bound (Lemma 7.3) from pointwise domination of the absolute value of the eq. (30)
role summand.  This is the `(4,2)` counterpart of
`eq29ClearedIndicatorSum_le_termOneBound_of_abs_pointwise_scaled_le`.
-/
theorem eq29ClearedIndicatorSum_le_termTwoBound_of_abs_pointwise_scaled_le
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
      Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a →
        Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1 →
          Eq29.ClearedFrequency.TermTwoFreq V d0Right → ℝ)
    {eta eps : ℝ}
    {r24 deltaTail omega1 omega2 gamma psi7b : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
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
          ((coeff roles.1 roles.2.1 roles.2.2) ^ 2 *
              Probability.avg (fun z : HVertex (Fin idx.1) V =>
                (theorem213ZoomLevelTable F idx z) ^ 2)) /
            ((Fintype.card
                (Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3
                  phi5 psi7a) : ℝ) *
              (Fintype.card
                (Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
                  delta1) : ℝ)))
    (hbase :
      ∀ shared :
        Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a ×
          Eq29.ClearedFrequency.TermTwoFreq V d0Right,
        Probability.avg
            (fun left :
              Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6
                delta1 =>
              (Fintype.card
                  (Eq29.ClearedFrequency.TermTwoFreq V d0Right) : ℝ) *
                (coeff shared.1 left shared.2) ^ 2) ≤
          lemma320FinalBound idx.1
            (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
              sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 * l) eps) :
    eq29ClearedIndicatorSum coeffMap ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
          sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        idx.1 l eta eps := by
  refine le_trans ?_
    (Fourier.Section7.termTwoBound_of_frequencyFiberProductReduction_theorem213_rightZoomSq
      B hB hBasis idx coeff heps hFourierEta
      (max'_univ_image_le_of_forall_le _ _ _ hbase))
  exact
    eq29ClearedIndicatorSum_le_termTwoFrequencyFiberAvg_of_abs_pointwise_scaled_le
      coeffMap coeff
      (Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2))
      hpoint


end Fourier.NormalForm
end Grassmann.Pseudorandom
