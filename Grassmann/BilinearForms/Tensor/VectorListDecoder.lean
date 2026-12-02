import Grassmann.BilinearForms.Tensor.RankOneWalkInverse
import Grassmann.BilinearForms.Tensor.StructuredMeasurements

/-!
# Vector-valued tensor list decoding

This file treats vector-valued maps `F : F₂^p ⊗ F₂^r ⊗ F₂^q → F₂^ell` under the rank-one tensor
walk. The vector acceptance is the average, over all output characters `T ↦ (-1)^(θ · F T)`, of
their rank-one tensor-walk correlations. `F` is *folded* when every nonzero output character has
mean zero.

* `sum_tensorOutputCharacterDeficit_le`, `eight_mul_card_badTensorOutputCharacters_le`: if the
  acceptance is within `eta` of the maximum `3/4 + 1/(4 · 2^ell)`, at most one eighth of the
  characters have deficit above `8 * eta`.
* `robustTensorVectorStructuredListDecoder`: for small `eta`, `F` is close to the nearest-codeword
  decoding of `64 * (ell + 1)` scalar signs, each measurable in a Segre frame.
* `tensorVectorCommonFrame_of_exact_tensorVectorAcceptance`: at the maximal acceptance, a folded
  `F` is measurable in one Segre frame.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- Rank-one tensor-walk correlation of one output character. -/
def tensorOutputCharacterCorrelation {p r q ell : ℕ}
    (F : TensorSpace p r q → (Fin ell → F2)) (theta : Fin ell → F2) : ℝ :=
  Probability.avg (fun T ↦ (tensorOutputCharacter F theta T : ℝ) *
    rankOneTensorWalk (fun S ↦ (tensorOutputCharacter F theta S : ℝ)) T)

/-- Vector acceptance: the average tensor-walk correlation over all output characters. -/
def tensorVectorRankOneAcceptance {p r q ell : ℕ}
    (F : TensorSpace p r q → (Fin ell → F2)) : ℝ :=
  Probability.avg (tensorOutputCharacterCorrelation F)

/-- Deficit `3/4 - corr(θ)` of the tensor-walk correlation of an output character from the value
`3/4`, the maximum for a balanced sign. -/
def tensorOutputCharacterDeficit {p r q ell : ℕ}
    (F : TensorSpace p r q → (Fin ell → F2)) (theta : Fin ell → F2) : ℝ :=
  3 / 4 - tensorOutputCharacterCorrelation F theta

@[simp] theorem tensorOutputCharacterCorrelation_zero {p r q ell : ℕ}
    (F : TensorSpace p r q → (Fin ell → F2)) :
    tensorOutputCharacterCorrelation F 0 = 1 := by
  unfold tensorOutputCharacterCorrelation
  have hcharacter : tensorOutputCharacter F 0 = fun _ ↦ 1 := by
    funext T
    simp [tensorOutputCharacter, dotProduct]
  rw [hcharacter]
  simp [rankOneTensorWalk, Probability.avg_const]

/-- The non-pure tensor Fourier tail is nonnegative. -/
theorem tensorNonPureTail_nonneg {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    0 ≤ tensorNonPureTail f := by
  unfold tensorNonPureTail
  apply Finset.sum_nonneg
  intro A _
  by_cases hpure : IsPureTensorFrequency A <;> simp [hpure, sq_nonneg]

/-- Under folding, every nonzero output-character deficit is nonnegative. -/
theorem tensorOutputCharacterDeficit_nonneg_of_ne_zero {p r q ell : ℕ}
    (F : TensorSpace p r q → (Fin ell → F2))
    (hfold : ∀ theta : Fin ell → F2, theta ≠ 0 →
      Probability.avg (fun T ↦ (tensorOutputCharacter F theta T : ℝ)) = 0)
    (theta : Fin ell → F2) (htheta : theta ≠ 0) :
    0 ≤ tensorOutputCharacterDeficit F theta := by
  have hupper := avg_mul_rankOneTensorWalk_le_three_quarters_sub_eighth_nonPureTail
    (tensorOutputCharacter F theta) (hfold theta htheta)
  have htail := tensorNonPureTail_nonneg
    (fun T ↦ (tensorOutputCharacter F theta T : ℝ))
  unfold tensorOutputCharacterDeficit tensorOutputCharacterCorrelation
  nlinarith

/-- **Total output-character deficit.**

If vector acceptance is within `eta` of the sharp endpoint
`3/4 + 1 / (4 * |F2^ell|)`, then the sum of the deficits of all nonzero output characters is at
most `|F2^ell| * eta`. -/
theorem sum_tensorOutputCharacterDeficit_le {p r q ell : ℕ}
    (F : TensorSpace p r q → (Fin ell → F2)) (eta : ℝ)
    (hacceptance : 3 / 4 + 1 / (4 * Fintype.card (Fin ell → F2)) - eta ≤
      tensorVectorRankOneAcceptance F) :
    ∑ theta ∈ (Finset.univ : Finset (Fin ell → F2)).erase 0,
        tensorOutputCharacterDeficit F theta ≤
      Fintype.card (Fin ell → F2) * eta := by
  classical
  let all := (Finset.univ : Finset (Fin ell → F2))
  let nonzero := all.erase 0
  let totalCorrelation := ∑ theta : Fin ell → F2,
    tensorOutputCharacterCorrelation F theta
  have hcardPositive : 0 < (Fintype.card (Fin ell → F2) : ℝ) := by
    positivity
  have hacceptanceSum :
      (3 / 4 + 1 / (4 * Fintype.card (Fin ell → F2)) - eta) *
          Fintype.card (Fin ell → F2) ≤ totalCorrelation := by
    apply (le_div_iff₀ hcardPositive).mp
    simpa [tensorVectorRankOneAcceptance, Probability.avg, totalCorrelation] using hacceptance
  have hendpointSum :
      (Fintype.card (Fin ell → F2) : ℝ) * (3 / 4 - eta) + 1 / 4 ≤
        totalCorrelation := by
    calc
      (Fintype.card (Fin ell → F2) : ℝ) * (3 / 4 - eta) + 1 / 4 =
          (3 / 4 + 1 / (4 * Fintype.card (Fin ell → F2)) - eta) *
            Fintype.card (Fin ell → F2) := by
        field_simp
        ring
      _ ≤ totalCorrelation := hacceptanceSum
  have hcardNonzero : nonzero.card + 1 = Fintype.card (Fin ell → F2) := by
    have hcardPositiveNat : 0 < Fintype.card (Fin ell → F2) := Fintype.card_pos
    simp [nonzero, all]
    have hpow : 0 < 2 ^ ell := by positivity
    omega
  have hcardNonzeroReal : (nonzero.card : ℝ) + 1 =
      Fintype.card (Fin ell → F2) := by
    exact_mod_cast hcardNonzero
  have hcorrelationErase :
      ∑ theta ∈ nonzero, tensorOutputCharacterCorrelation F theta =
        totalCorrelation - 1 := by
    have hsum := Finset.sum_erase_add all
      (tensorOutputCharacterCorrelation F) (Finset.mem_univ (0 : Fin ell → F2))
    rw [tensorOutputCharacterCorrelation_zero] at hsum
    change (∑ theta ∈ nonzero, tensorOutputCharacterCorrelation F theta) + 1 =
      totalCorrelation at hsum
    linarith
  change ∑ theta ∈ nonzero, tensorOutputCharacterDeficit F theta ≤
    Fintype.card (Fin ell → F2) * eta
  unfold tensorOutputCharacterDeficit
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcorrelationErase]
  nlinarith

/-- Output characters whose scalar deficit is at most `8 * eta`, together with the zero
character. -/
def goodTensorOutputCharacters {p r q ell : ℕ}
    (F : TensorSpace p r q → (Fin ell → F2)) (eta : ℝ) :
    Finset (Fin ell → F2) :=
  Finset.univ.filter (fun theta ↦ theta = 0 ∨ tensorOutputCharacterDeficit F theta ≤ 8 * eta)

/-- **At most one eighth of the output characters are bad.** -/
theorem eight_mul_card_badTensorOutputCharacters_le {p r q ell : ℕ}
    (F : TensorSpace p r q → (Fin ell → F2)) (eta : ℝ) (heta : 0 < eta)
    (hfold : ∀ theta : Fin ell → F2, theta ≠ 0 →
      Probability.avg (fun T ↦ (tensorOutputCharacter F theta T : ℝ)) = 0)
    (hacceptance : 3 / 4 + 1 / (4 * Fintype.card (Fin ell → F2)) - eta ≤
      tensorVectorRankOneAcceptance F) :
    8 * ((Finset.univ : Finset (Fin ell → F2)) \
      goodTensorOutputCharacters F eta).card ≤ Fintype.card (Fin ell → F2) := by
  classical
  let bad := (Finset.univ : Finset (Fin ell → F2)) \
    goodTensorOutputCharacters F eta
  let nonzero := (Finset.univ : Finset (Fin ell → F2)).erase 0
  have htotal := sum_tensorOutputCharacterDeficit_le F eta hacceptance
  have hbadSubset : bad ⊆ nonzero := by
    intro theta htheta
    simp only [bad, goodTensorOutputCharacters, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_filter, true_and] at htheta
    simp only [nonzero, Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun hzero ↦ htheta (Or.inl hzero)
  have hbadLower : (bad.card : ℝ) * (8 * eta) ≤
      ∑ theta ∈ bad, tensorOutputCharacterDeficit F theta := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro theta htheta
    have hbadTheta : ¬(theta = 0 ∨ tensorOutputCharacterDeficit F theta ≤ 8 * eta) := by
      simpa [bad, goodTensorOutputCharacters] using htheta
    exact le_of_lt (lt_of_not_ge fun hle ↦ hbadTheta (Or.inr hle))
  have hbadUpper : (∑ theta ∈ bad, tensorOutputCharacterDeficit F theta) ≤
      ∑ theta ∈ nonzero, tensorOutputCharacterDeficit F theta := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hbadSubset
    intro theta htheta _
    exact tensorOutputCharacterDeficit_nonneg_of_ne_zero F hfold theta (by
      simpa [nonzero] using htheta)
  change 8 * bad.card ≤ Fintype.card (Fin ell → F2)
  by_contra hcard
  have hcardReal : (Fintype.card (Fin ell → F2) : ℝ) < 8 * bad.card := by
    exact_mod_cast Nat.lt_of_not_ge hcard
  have hstrict : (Fintype.card (Fin ell → F2) : ℝ) * eta <
      (bad.card : ℝ) * (8 * eta) := by
    nlinarith
  nlinarith

/-- The scalar error bound `128 η + 9 · fixedWidthGeneralizedCrossModulus (p * r) (64 η)`: the
distance to a Segre-frame sign obtained for each good output character (deficit at most
`8 * eta`). -/
def tensorVectorListDecoderError (p r : ℕ) (eta : ℝ) : ℝ :=
  128 * eta + 9 * fixedWidthGeneralizedCrossModulus (p * r) (64 * eta)

theorem tensorVectorListDecoderError_nonneg (p r : ℕ) {eta : ℝ} (heta : 0 ≤ eta) :
    0 ≤ tensorVectorListDecoderError p r eta := by
  unfold tensorVectorListDecoderError
  exact add_nonneg (mul_nonneg (by norm_num) heta) (mul_nonneg (by norm_num)
    (fixedWidthGeneralizedCrossModulus_nonneg (p * r) (64 * eta)))

/-- The one-eighth bad-character estimate is equivalently a seven-eighths lower bound for the
good-character set. -/
theorem seven_mul_card_le_eight_mul_card_goodTensorOutputCharacters {p r q ell : ℕ}
    (F : TensorSpace p r q → (Fin ell → F2)) (eta : ℝ)
    (hbad : 8 * ((Finset.univ : Finset (Fin ell → F2)) \
      goodTensorOutputCharacters F eta).card ≤ Fintype.card (Fin ell → F2)) :
    7 * Fintype.card (Fin ell → F2) ≤
      8 * (goodTensorOutputCharacters F eta).card := by
  have hsubset : goodTensorOutputCharacters F eta ⊆
      (Finset.univ : Finset (Fin ell → F2)) := Finset.subset_univ _
  rw [Finset.card_sdiff_of_subset hsubset, Finset.card_univ] at hbad
  have hgoodCard : (goodTensorOutputCharacters F eta).card ≤
      Fintype.card (Fin ell → F2) := Finset.card_le_univ _
  omega

/-- A constant sign is measurable in an explicit Segre frame. -/
theorem exists_tensorCrossFrame_measurable_const
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r) (q : ℕ) (hq : 1 ≤ q) (s : Sign) :
    ∃ frame : TensorCrossFrame p r q,
      frame.Measurable (tensorSelectedSet (fun _ : TensorSpace p r q ↦ s)) := by
  let a := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector p hp
  let b := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector r hr
  let c := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector q hq
  let frame : TensorCrossFrame p r q := ⟨a, b, c, fun _ ↦ .uv⟩
  refine ⟨frame, fun _ ↦ boolSignEquiv.symm s, fun _ ↦ false, fun _ ↦ false, ?_⟩
  intro T
  rfl

/-- **Structured vector-valued tensor list decoder.**

There is `eta₀ > 0` such that for `0 < eta < eta₀`, every folded vector-valued tensor map `F`
whose acceptance is within `eta` of the maximum is close to a nearest-codeword decoder: there are
`64 * (ell + 1)` good output characters, separating every nonzero difference in at least
`16 * (ell + 1)` positions (relative distance at least one quarter), and scalar signs each
measurable in a Segre frame, whose decoded vector map differs from `F` on density at most
`8 * tensorVectorListDecoderError p r eta`. -/
theorem robustTensorVectorStructuredListDecoder
    (p r : ℕ) (hp : 1 ≤ p) (hr : 1 ≤ r) :
    ∃ eta₀ : ℝ, 0 < eta₀ ∧
      ∀ (q : ℕ), 1 ≤ q → ∀ (ell : ℕ)
        (F : TensorSpace p r q → (Fin ell → F2)) (eta : ℝ),
        0 < eta → eta < eta₀ →
        (∀ theta : Fin ell → F2, theta ≠ 0 →
          Probability.avg (fun T ↦ (tensorOutputCharacter F theta T : ℝ)) = 0) →
        3 / 4 + 1 / (4 * Fintype.card (Fin ell → F2)) - eta ≤
          tensorVectorRankOneAcceptance F →
        ∃ measurements : Fin (64 * (ell + 1)) → (Fin ell → F2),
          ∃ h : Fin (64 * (ell + 1)) → TensorSpace p r q → Sign,
            ∃ frame : Fin (64 * (ell + 1)) → TensorCrossFrame p r q,
              (∀ j, measurements j ∈ goodTensorOutputCharacters F eta) ∧
              (∀ z : NonzeroVector ell,
                16 * (ell + 1) ≤ outputCharacterSeparatorCount z measurements) ∧
              (∀ j, (frame j).Measurable (tensorSelectedSet (h j))) ∧
              Probability.avg (fun T : TensorSpace p r q ↦
                if structuredMeasurementDecoder measurements h T ≠ F T then (1 : ℝ)
                else 0) ≤ 8 * tensorVectorListDecoderError p r eta := by
  obtain ⟨scalarEta₀, hscalarEta₀, hscalar⟩ :=
    robustScalarTensorFKN_of_rankOneTensorWalk p r hp hr
  refine ⟨scalarEta₀ / 8, by positivity, ?_⟩
  intro q hq ell F eta heta hsmall hfold hacceptance
  let good := goodTensorOutputCharacters F eta
  have hbad : 8 * ((Finset.univ : Finset (Fin ell → F2)) \ good).card ≤
      Fintype.card (Fin ell → F2) := by
    exact eight_mul_card_badTensorOutputCharacters_le F eta heta hfold hacceptance
  obtain ⟨measurements, hmeasurementsGood, hseparation⟩ :=
    exists_good_outputCharacterMeasurements good hbad
  have hscaledSmall : 8 * eta < scalarEta₀ := by
    nlinarith
  have hscalarFamily : ∀ j : Fin (64 * (ell + 1)),
      ∃ approximant : TensorSpace p r q → Sign,
        ∃ frame : TensorCrossFrame p r q,
          frame.Measurable (tensorSelectedSet approximant) ∧
            hammingDistance (tensorOutputCharacter F (measurements j)) approximant ≤
              tensorVectorListDecoderError p r eta := by
    intro j
    by_cases hzero : measurements j = 0
    · obtain ⟨frame, hframe⟩ := exists_tensorCrossFrame_measurable_const p hp r hr q hq 1
      refine ⟨fun _ ↦ 1, frame, hframe, ?_⟩
      rw [hzero]
      calc
        hammingDistance (tensorOutputCharacter F 0) (fun _ ↦ 1) = 0 := by
          simp [hammingDistance, tensorOutputCharacter, dotProduct, Probability.avg_const]
        _ ≤ tensorVectorListDecoderError p r eta := by
          unfold tensorVectorListDecoderError
          exact add_nonneg (by positivity) (mul_nonneg (by norm_num)
            (fixedWidthGeneralizedCrossModulus_nonneg (p * r) (64 * eta)))
    · have hgood : tensorOutputCharacterDeficit F (measurements j) ≤ 8 * eta := by
        have hj := hmeasurementsGood j
        change measurements j ∈ goodTensorOutputCharacters F eta at hj
        simpa [goodTensorOutputCharacters, hzero] using hj
      have hcorrelation : 3 / 4 - 8 * eta ≤
          tensorOutputCharacterCorrelation F (measurements j) := by
        unfold tensorOutputCharacterDeficit at hgood
        linarith
      obtain ⟨approximant, hdistance, frame, hframe⟩ :=
        hscalar q hq (tensorOutputCharacter F (measurements j)) (8 * eta)
          (by positivity) hscaledSmall (hfold (measurements j) hzero) hcorrelation
      refine ⟨approximant, frame, hframe, ?_⟩
      calc
        hammingDistance (tensorOutputCharacter F (measurements j)) approximant ≤
            16 * (8 * eta) +
              9 * fixedWidthGeneralizedCrossModulus (p * r) (8 * (8 * eta)) := hdistance
        _ = tensorVectorListDecoderError p r eta := by
          unfold tensorVectorListDecoderError
          ring_nf
  choose h frame hframe hdistance using hscalarFamily
  refine ⟨measurements, h, frame, hmeasurementsGood, hseparation, hframe, ?_⟩
  apply avg_indicator_structuredMeasurementDecoder_ne_le F measurements hseparation h
    (tensorVectorListDecoderError p r eta)
  intro j
  calc
    Probability.avg (fun T : TensorSpace p r q ↦
        if h j T ≠ tensorOutputCharacter F (measurements j) T then (1 : ℝ) else 0) =
        hammingDistance (tensorOutputCharacter F (measurements j)) (h j) := by
      unfold hammingDistance
      apply Probability.avg_eq_of_const
      intro T
      by_cases heq : h j T = tensorOutputCharacter F (measurements j) T
      · simp [heq]
      · have hne : tensorOutputCharacter F (measurements j) T ≠ h j T :=
          fun hreverse ↦ heq hreverse.symm
        simp [heq, hne]
    _ ≤ tensorVectorListDecoderError p r eta := hdistance j

/-- Character disagreement is contained in disagreement of the underlying vector-valued maps. -/
theorem hammingDistance_tensorOutputCharacter_le_vectorDisagreement
    {p r q ell : ℕ} (F H : TensorSpace p r q → (Fin ell → F2))
    (theta : Fin ell → F2) :
    hammingDistance (tensorOutputCharacter F theta) (tensorOutputCharacter H theta) ≤
      Probability.avg (fun T : TensorSpace p r q ↦ if F T ≠ H T then (1 : ℝ) else 0) := by
  unfold hammingDistance
  apply Probability.avg_le_avg
  intro T
  by_cases hvector : F T = H T
  · have hcharacter : tensorOutputCharacter F theta T = tensorOutputCharacter H theta T := by
      unfold tensorOutputCharacter
      rw [hvector]
    simp [hvector, hcharacter]
  · by_cases hcharacter : tensorOutputCharacter F theta T = tensorOutputCharacter H theta T
    · simp [hvector, hcharacter]
    · simp [hvector, hcharacter]

/-- The characters induced by one decoded vector map obey the additive-to-multiplicative identity
exactly.  Moreover, every original output character differs from its decoded counterpart on at
most the vector disagreement density. -/
theorem tensorOutputCharacter_family_agreement_of_vectorDisagreement_le
    {p r q ell : ℕ} (F H : TensorSpace p r q → (Fin ell → F2)) (epsilon : ℝ)
    (hdisagreement :
      Probability.avg (fun T : TensorSpace p r q ↦ if F T ≠ H T then (1 : ℝ) else 0) ≤ epsilon) :
    (∀ theta eta : Fin ell → F2, ∀ T : TensorSpace p r q,
      tensorOutputCharacter H (theta + eta) T =
        tensorOutputCharacter H theta T * tensorOutputCharacter H eta T) ∧
      ∀ theta : Fin ell → F2,
        hammingDistance (tensorOutputCharacter F theta) (tensorOutputCharacter H theta) ≤
          epsilon := by
  constructor
  · intro theta eta T
    exact tensorOutputCharacter_add H theta eta T
  · intro theta
    exact (hammingDistance_tensorOutputCharacter_le_vectorDisagreement F H theta).trans
      hdisagreement

/-- The structured nearest-codeword decoder induces an exactly multiplicative output character
family, every member of which is within `8 * delta` of the corresponding original character. -/
theorem structuredMeasurementDecoder_outputCharacter_agreement
    {p r q ell : ℕ}
    (F : TensorSpace p r q → (Fin ell → F2))
    (measurements : Fin (64 * (ell + 1)) → (Fin ell → F2))
    (hseparation : ∀ z : NonzeroVector ell,
      16 * (ell + 1) ≤ outputCharacterSeparatorCount z measurements)
    (h : Fin (64 * (ell + 1)) → TensorSpace p r q → Sign) (delta : ℝ)
    (herror : ∀ j, Probability.avg (fun T : TensorSpace p r q ↦
      if h j T ≠ tensorOutputCharacter F (measurements j) T then (1 : ℝ) else 0) ≤
        delta) :
    (∀ theta eta : Fin ell → F2, ∀ T : TensorSpace p r q,
      tensorOutputCharacter (structuredMeasurementDecoder measurements h) (theta + eta) T =
        tensorOutputCharacter (structuredMeasurementDecoder measurements h) theta T *
          tensorOutputCharacter (structuredMeasurementDecoder measurements h) eta T) ∧
      ∀ theta : Fin ell → F2,
        hammingDistance (tensorOutputCharacter F theta)
          (tensorOutputCharacter (structuredMeasurementDecoder measurements h) theta) ≤
            8 * delta := by
  apply tensorOutputCharacter_family_agreement_of_vectorDisagreement_le F
    (structuredMeasurementDecoder measurements h) (8 * delta)
  have hdecoder := avg_indicator_structuredMeasurementDecoder_ne_le
    F measurements hseparation h delta herror
  calc
    Probability.avg (fun T : TensorSpace p r q ↦
        if F T ≠ structuredMeasurementDecoder measurements h T then (1 : ℝ) else 0) =
        Probability.avg (fun T : TensorSpace p r q ↦
          if structuredMeasurementDecoder measurements h T ≠ F T then (1 : ℝ) else 0) := by
      apply Probability.avg_eq_of_const
      intro T
      by_cases heq : F T = structuredMeasurementDecoder measurements h T
      · have hreverse : structuredMeasurementDecoder measurements h T = F T := heq.symm
        rw [ite_eq_right (fun hne ↦ hne heq), ite_eq_right (fun hne ↦ hne hreverse)]
      · have hreverse : structuredMeasurementDecoder measurements h T ≠ F T :=
          fun h ↦ heq h.symm
        rw [ite_eq_left heq, ite_eq_left hreverse]
    _ ≤ 8 * delta := hdecoder

/-- There is `eta₀ > 0` such that for `0 < eta < eta₀`, a folded `F` with acceptance within `eta`
of the maximum, and any `H` within `8 * tensorVectorListDecoderError p r eta` of `F`: at least
seven eighths of all characters are good, and for each good character `θ` the output character
of `H` at `θ` is within `9 * tensorVectorListDecoderError p r eta` of a sign that is measurable
in a Segre frame. -/
theorem exists_sevenEighths_decodedOutputCharacter_segreApproximants
    (p r : ℕ) (hp : 1 ≤ p) (hr : 1 ≤ r) :
    ∃ eta₀ : ℝ, 0 < eta₀ ∧
      ∀ (q : ℕ), 1 ≤ q → ∀ (ell : ℕ)
        (F H : TensorSpace p r q → (Fin ell → F2)) (eta : ℝ),
        0 < eta → eta < eta₀ →
        (∀ theta : Fin ell → F2, theta ≠ 0 →
          Probability.avg (fun T ↦ (tensorOutputCharacter F theta T : ℝ)) = 0) →
        3 / 4 + 1 / (4 * Fintype.card (Fin ell → F2)) - eta ≤
          tensorVectorRankOneAcceptance F →
        Probability.avg (fun T : TensorSpace p r q ↦ if H T ≠ F T then (1 : ℝ) else 0) ≤
          8 * tensorVectorListDecoderError p r eta →
        ∃ approximant : ↑(goodTensorOutputCharacters F eta) →
            TensorSpace p r q → Sign,
          ∃ frame : ↑(goodTensorOutputCharacters F eta) → TensorCrossFrame p r q,
            7 * Fintype.card (Fin ell → F2) ≤
                8 * (goodTensorOutputCharacters F eta).card ∧
              ∀ theta : ↑(goodTensorOutputCharacters F eta),
                (frame theta).Measurable (tensorSelectedSet (approximant theta)) ∧
                  hammingDistance (tensorOutputCharacter H theta.1) (approximant theta) ≤
                    9 * tensorVectorListDecoderError p r eta := by
  obtain ⟨scalarEta₀, hscalarEta₀, hscalar⟩ :=
    robustScalarTensorFKN_of_rankOneTensorWalk p r hp hr
  refine ⟨scalarEta₀ / 8, by positivity, ?_⟩
  intro q hq ell F H eta heta hsmall hfold hacceptance hdecoded
  let good := goodTensorOutputCharacters F eta
  let delta := tensorVectorListDecoderError p r eta
  have hscaledSmall : 8 * eta < scalarEta₀ := by
    nlinarith
  have hbad : 8 * ((Finset.univ : Finset (Fin ell → F2)) \ good).card ≤
      Fintype.card (Fin ell → F2) := by
    exact eight_mul_card_badTensorOutputCharacters_le F eta heta hfold hacceptance
  have hgoodCard : 7 * Fintype.card (Fin ell → F2) ≤ 8 * good.card := by
    exact seven_mul_card_le_eight_mul_card_goodTensorOutputCharacters F eta hbad
  have hdecodedForward : Probability.avg (fun T : TensorSpace p r q ↦
      if F T ≠ H T then (1 : ℝ) else 0) ≤ 8 * delta := by
    calc
      Probability.avg (fun T : TensorSpace p r q ↦ if F T ≠ H T then (1 : ℝ) else 0) =
          Probability.avg (fun T : TensorSpace p r q ↦ if H T ≠ F T then (1 : ℝ) else 0) := by
        apply Probability.avg_eq_of_const
        intro T
        by_cases heq : F T = H T
        · rw [ite_eq_right (fun hne ↦ hne heq), ite_eq_right (fun hne ↦ hne heq.symm)]
        · have hreverse : H T ≠ F T := fun h ↦ heq h.symm
          rw [ite_eq_left heq, ite_eq_left hreverse]
      _ ≤ 8 * delta := hdecoded
  have hcharacterDecoded : ∀ theta : Fin ell → F2,
      hammingDistance (tensorOutputCharacter F theta) (tensorOutputCharacter H theta) ≤
        8 * delta := by
    intro theta
    exact (hammingDistance_tensorOutputCharacter_le_vectorDisagreement F H theta).trans
      hdecodedForward
  have hdeltaNonnegative : 0 ≤ delta :=
    tensorVectorListDecoderError_nonneg p r heta.le
  have hscalarFamily : ∀ theta : ↑good,
      ∃ scalarApproximant : TensorSpace p r q → Sign,
        ∃ scalarFrame : TensorCrossFrame p r q,
          scalarFrame.Measurable (tensorSelectedSet scalarApproximant) ∧
            hammingDistance (tensorOutputCharacter H theta.1) scalarApproximant ≤ 9 * delta := by
    intro theta
    by_cases hzero : theta.1 = 0
    · obtain ⟨scalarFrame, hframe⟩ :=
        exists_tensorCrossFrame_measurable_const p hp r hr q hq 1
      refine ⟨fun _ ↦ 1, scalarFrame, hframe, ?_⟩
      rw [hzero]
      calc
        hammingDistance (tensorOutputCharacter H 0) (fun _ ↦ 1) = 0 := by
          simp [hammingDistance, tensorOutputCharacter, dotProduct, Probability.avg_const]
        _ ≤ 9 * delta := mul_nonneg (by norm_num) hdeltaNonnegative
    · have hdeficit : tensorOutputCharacterDeficit F theta.1 ≤ 8 * eta := by
        have hmem := theta.2
        change theta.1 ∈ goodTensorOutputCharacters F eta at hmem
        have hgoodOrZero := (Finset.mem_filter.mp hmem).2
        exact hgoodOrZero.resolve_left hzero
      have hcorrelation : 3 / 4 - 8 * eta ≤
          tensorOutputCharacterCorrelation F theta.1 := by
        unfold tensorOutputCharacterDeficit at hdeficit
        linarith
      obtain ⟨scalarApproximant, hscalarDistance, scalarFrame, hframe⟩ :=
        hscalar q hq (tensorOutputCharacter F theta.1) (8 * eta) (by positivity)
          hscaledSmall (hfold theta.1 hzero) hcorrelation
      have hscalarDistance' :
          hammingDistance (tensorOutputCharacter F theta.1) scalarApproximant ≤ delta := by
        calc
          hammingDistance (tensorOutputCharacter F theta.1) scalarApproximant ≤
              16 * (8 * eta) +
                9 * fixedWidthGeneralizedCrossModulus (p * r) (8 * (8 * eta)) :=
            hscalarDistance
          _ = delta := by
            unfold delta tensorVectorListDecoderError
            ring_nf
      refine ⟨scalarApproximant, scalarFrame, hframe, ?_⟩
      calc
        hammingDistance (tensorOutputCharacter H theta.1) scalarApproximant ≤
            hammingDistance (tensorOutputCharacter H theta.1)
                (tensorOutputCharacter F theta.1) +
              hammingDistance (tensorOutputCharacter F theta.1) scalarApproximant :=
          hammingDistance_triangle _ _ _
        _ ≤ 8 * delta + delta := by
          apply add_le_add
          · rw [hammingDistance_symm]
            exact hcharacterDecoded theta.1
          · exact hscalarDistance'
        _ = 9 * delta := by ring
  choose approximant frame hframe hdistance using hscalarFamily
  exact ⟨approximant, frame, hgoodCard, fun theta ↦ ⟨hframe theta, hdistance theta⟩⟩

/-- Exact vector acceptance at the sharp endpoint forces every nonzero output character to have
pure-tensor Fourier degree one. -/
theorem outputCharacters_degreeOne_of_exact_tensorVectorAcceptance
    {p r q ell : ℕ} (F : TensorSpace p r q → (Fin ell → F2))
    (hfold : ∀ theta : Fin ell → F2, theta ≠ 0 →
      Probability.avg (fun T ↦ (tensorOutputCharacter F theta T : ℝ)) = 0)
    (hacceptance : tensorVectorRankOneAcceptance F =
      3 / 4 + 1 / (4 * Fintype.card (Fin ell → F2))) :
    ∀ theta : Fin ell → F2, theta ≠ 0 →
      IsBooleanTensorDegreeOne (tensorOutputCharacter F theta) := by
  classical
  have htotal :
      ∑ theta ∈ (Finset.univ : Finset (Fin ell → F2)).erase 0,
          tensorOutputCharacterDeficit F theta ≤ 0 := by
    have hsum := sum_tensorOutputCharacterDeficit_le F 0 (by
      simpa using hacceptance.ge)
    simpa using hsum
  intro theta htheta
  have hthetaMem : theta ∈ (Finset.univ : Finset (Fin ell → F2)).erase 0 := by
    simp [htheta]
  have htermNonnegative : 0 ≤ tensorOutputCharacterDeficit F theta :=
    tensorOutputCharacterDeficit_nonneg_of_ne_zero F hfold theta htheta
  have htermLeTotal : tensorOutputCharacterDeficit F theta ≤
      ∑ eta ∈ (Finset.univ : Finset (Fin ell → F2)).erase 0,
        tensorOutputCharacterDeficit F eta := by
    apply Finset.single_le_sum
    · intro eta hetaMem
      have heta : eta ≠ 0 := by
        simpa using (Finset.mem_erase.mp hetaMem).1
      exact tensorOutputCharacterDeficit_nonneg_of_ne_zero F hfold eta heta
    · exact hthetaMem
  have hdeficitZero : tensorOutputCharacterDeficit F theta = 0 := by
    linarith
  have hcorrelation : 3 / 4 ≤ tensorOutputCharacterCorrelation F theta := by
    unfold tensorOutputCharacterDeficit at hdeficitZero
    linarith
  have hcorrelation' : 3 / 4 - 0 ≤ Probability.avg (fun T ↦
      (tensorOutputCharacter F theta T : ℝ) *
        rankOneTensorWalk (fun S ↦ (tensorOutputCharacter F theta S : ℝ)) T) := by
    simpa [tensorOutputCharacterCorrelation] using hcorrelation
  have htailUpper := tensorNonPureTail_le_eight_mul_of_rankOneTensorWalk
    (tensorOutputCharacter F theta) 0 (hfold theta htheta) hcorrelation'
  have htailNonnegative := tensorNonPureTail_nonneg
    (fun T ↦ (tensorOutputCharacter F theta T : ℝ))
  apply isBooleanTensorDegreeOne_of_tensorNonPureTail_eq_zero
  linarith

/-- **Common Segre frame from maximal acceptance.**

If `F` is folded and attains the maximal vector rank-one tensor-walk acceptance
`3/4 + 1/(4 · 2^ell)`, then `F` is measurable in one Segre frame. -/
theorem tensorVectorCommonFrame_of_exact_tensorVectorAcceptance
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r)
    (q : ℕ) (hq : 1 ≤ q) (ell : ℕ)
    (F : TensorSpace p r q → (Fin ell → F2))
    (hfold : ∀ theta : Fin ell → F2, theta ≠ 0 →
      Probability.avg (fun T ↦ (tensorOutputCharacter F theta T : ℝ)) = 0)
    (hacceptance : tensorVectorRankOneAcceptance F =
      3 / 4 + 1 / (4 * Fintype.card (Fin ell → F2))) :
    ∃ frame : TensorCrossFrame p r q, frame.Measurable F := by
  apply tensorVectorCommonFrame_of_outputCharacters_degreeOne p hp r hr q hq ell F
  exact outputCharacters_degreeOne_of_exact_tensorVectorAcceptance F hfold hacceptance

end
end Grassmann.BilinearForms
