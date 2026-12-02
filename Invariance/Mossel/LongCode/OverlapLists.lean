import Mathlib.Tactic

/-!
# Product overlap of influence scores and decoded lists

Elementary inequalities for the compatible product overlap `∑ i S_F(i) S_G(π i)` of two
nonnegative score vectors (in the application, low-degree influences of two long-code tables) across
a map `π : I → J`. Coordinates of score at least `θ` form short decoded lists
(`thresholdList_card_le_of_total`), and `productOverlap_le_threshold_add_indicator` bounds the
overlap by `(1 + D) d θ` plus `d²` times the indicator that the decoded lists contain a compatible
pair. No probabilistic input is used.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Compatible product-overlap score `∑ i S_F(i) S_G(π i)`. -/
def productOverlap (scoreF : I → ℝ) (scoreG : J → ℝ) (π : I → J) : ℝ :=
  ∑ i : I, scoreF i * scoreG (π i)

/-- The decoded list of coordinates whose score is at least `theta`. -/
def thresholdList (theta : ℝ) (score : I → ℝ) : Finset I :=
  Finset.univ.filter fun i : I => theta ≤ score i

/-- There is a compatible threshold-large coordinate pair across `π`. -/
def HasCompatibleLargePair (theta : ℝ) (scoreF : I → ℝ) (scoreG : J → ℝ)
    (π : I → J) : Prop :=
  ∃ i : I, theta ≤ scoreF i ∧ theta ≤ scoreG (π i)

/-- Real-valued indicator of compatible decoded lists. -/
def compatibleLargePairIndicator (theta : ℝ) (scoreF : I → ℝ) (scoreG : J → ℝ)
    (π : I → J) : ℝ := by
  classical
  exact if HasCompatibleLargePair theta scoreF scoreG π then 1 else 0

theorem le_sum_univ_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (hf : ∀ i : ι, 0 ≤ f i) (i : ι) :
    f i ≤ ∑ j : ι, f j := by
  exact Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)

theorem thresholdList_card_mul_le_total
    (theta : ℝ) (score : I → ℝ)
    (hscore : ∀ i : I, 0 ≤ score i) :
    ((thresholdList (I := I) theta score).card : ℝ) * theta
      ≤ ∑ i : I, score i := by
  classical
  have hcard :
      ((thresholdList (I := I) theta score).card : ℝ) * theta =
        ∑ i : I, if theta ≤ score i then theta else 0 := by
    have hfilter :
        Finset.sum (Finset.univ.filter (fun i : I => theta ≤ score i))
            (fun _i : I => theta)
          =
        ∑ i : I, if theta ≤ score i then theta else 0 := by
      simpa using
        (Finset.sum_filter
          (s := (Finset.univ : Finset I))
          (p := fun i : I => theta ≤ score i)
          (f := fun _i : I => theta))
    calc
      ((thresholdList (I := I) theta score).card : ℝ) * theta
          =
        Finset.sum (Finset.univ.filter (fun i : I => theta ≤ score i))
          (fun _i : I => theta) := by
          simp [thresholdList, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i : I, if theta ≤ score i then theta else 0 := hfilter
  have hpoint :
      ∀ i : I, (if theta ≤ score i then theta else 0) ≤ score i := by
    intro i
    by_cases hi : theta ≤ score i
    · simp [hi]
    · simp [hi, hscore i]
  calc
    ((thresholdList (I := I) theta score).card : ℝ) * theta
        = ∑ i : I, if theta ≤ score i then theta else 0 := hcard
    _ ≤ ∑ i : I, score i := by
          exact Finset.sum_le_sum fun i _hi => hpoint i

/--
A nonnegative score of total at most `d` has at most `d / θ` coordinates of score at least `θ > 0`.
-/
theorem thresholdList_card_le_of_total
    (theta d : ℝ) (score : I → ℝ)
    (htheta : 0 < theta)
    (hscore : ∀ i : I, 0 ≤ score i)
    (htotal : (∑ i : I, score i) ≤ d) :
    ((thresholdList (I := I) theta score).card : ℝ) ≤ d / theta := by
  have hmul :=
    thresholdList_card_mul_le_total (I := I) theta score hscore
  have hle : ((thresholdList (I := I) theta score).card : ℝ) * theta ≤ d :=
    hmul.trans htotal
  exact (le_div_iff₀ htheta).mpr hle

omit [Fintype I] [Fintype J] in
theorem score_mul_le_threshold_sum_of_not_compatible
    {theta : ℝ} {scoreF : I → ℝ} {scoreG : J → ℝ} {π : I → J}
    (htheta : 0 ≤ theta)
    (hF_nonneg : ∀ i : I, 0 ≤ scoreF i)
    (hG_nonneg : ∀ j : J, 0 ≤ scoreG j)
    (hnot : ¬ HasCompatibleLargePair theta scoreF scoreG π)
    (i : I) :
    scoreF i * scoreG (π i)
      ≤ theta * scoreF i + theta * scoreG (π i) := by
  classical
  by_cases hiF : theta ≤ scoreF i
  · have hiG_not : ¬ theta ≤ scoreG (π i) := by
      intro hiG
      exact hnot ⟨i, hiF, hiG⟩
    have hiG_le : scoreG (π i) ≤ theta := le_of_not_ge hiG_not
    have hprod : scoreF i * scoreG (π i) ≤ scoreF i * theta :=
      mul_le_mul_of_nonneg_left hiG_le (hF_nonneg i)
    calc
      scoreF i * scoreG (π i) ≤ scoreF i * theta := hprod
      _ = theta * scoreF i := by ring
      _ ≤ theta * scoreF i + theta * scoreG (π i) :=
            le_add_of_nonneg_right (mul_nonneg htheta (hG_nonneg (π i)))
  · have hiF_le : scoreF i ≤ theta := le_of_not_ge hiF
    have hprod : scoreF i * scoreG (π i) ≤ theta * scoreG (π i) :=
      mul_le_mul_of_nonneg_right hiF_le (hG_nonneg (π i))
    calc
      scoreF i * scoreG (π i) ≤ theta * scoreG (π i) := hprod
      _ ≤ theta * scoreF i + theta * scoreG (π i) :=
            le_add_of_nonneg_left (mul_nonneg htheta (hF_nonneg i))

/--
If no coordinate `i` has both `θ ≤ S_F(i)` and `θ ≤ S_G(π i)`, then the product overlap is at most
`(1 + D) d θ`, for nonnegative scores of total at most `d`. The hypothesis `hpull` is the
bounded-multiplicity estimate `∑ i S_G(π i) ≤ D ∑ j S_G(j)`.
-/
theorem productOverlap_le_of_not_compatible
    {theta D d : ℝ} {scoreF : I → ℝ} {scoreG : J → ℝ} {π : I → J}
    (htheta : 0 ≤ theta) (hD : 0 ≤ D)
    (hF_nonneg : ∀ i : I, 0 ≤ scoreF i)
    (hG_nonneg : ∀ j : J, 0 ≤ scoreG j)
    (hF_total : (∑ i : I, scoreF i) ≤ d)
    (hG_total : (∑ j : J, scoreG j) ≤ d)
    (hpull : (∑ i : I, scoreG (π i)) ≤ D * ∑ j : J, scoreG j)
    (hnot : ¬ HasCompatibleLargePair theta scoreF scoreG π) :
    productOverlap scoreF scoreG π ≤ (1 + D) * d * theta := by
  have hpoint :
      ∀ i : I, scoreF i * scoreG (π i)
        ≤ theta * scoreF i + theta * scoreG (π i) :=
    score_mul_le_threshold_sum_of_not_compatible
      (I := I) (J := J) htheta hF_nonneg hG_nonneg hnot
  have hpull_d : (∑ i : I, scoreG (π i)) ≤ D * d := by
    calc
      (∑ i : I, scoreG (π i)) ≤ D * ∑ j : J, scoreG j := hpull
      _ ≤ D * d := mul_le_mul_of_nonneg_left hG_total hD
  calc
    productOverlap scoreF scoreG π
        = ∑ i : I, scoreF i * scoreG (π i) := rfl
    _ ≤ ∑ i : I, (theta * scoreF i + theta * scoreG (π i)) := by
          exact Finset.sum_le_sum fun i _hi => hpoint i
    _ = theta * (∑ i : I, scoreF i) + theta * (∑ i : I, scoreG (π i)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ theta * d + theta * (D * d) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hF_total htheta)
            (mul_le_mul_of_nonneg_left hpull_d htheta)
    _ = (1 + D) * d * theta := by ring

theorem productOverlap_le_total_mul_total
    [DecidableEq J]
    {scoreF : I → ℝ} {scoreG : J → ℝ} {π : I → J}
    (hF_nonneg : ∀ i : I, 0 ≤ scoreF i)
    (hG_nonneg : ∀ j : J, 0 ≤ scoreG j) :
    productOverlap scoreF scoreG π
      ≤ (∑ i : I, scoreF i) * (∑ j : J, scoreG j) := by
  have hpoint :
      ∀ i : I,
        scoreF i * scoreG (π i)
          ≤ scoreF i * (∑ j : J, scoreG j) := by
    intro i
    exact mul_le_mul_of_nonneg_left
      (le_sum_univ_of_nonneg scoreG hG_nonneg (π i)) (hF_nonneg i)
  calc
    productOverlap scoreF scoreG π
        = ∑ i : I, scoreF i * scoreG (π i) := rfl
    _ ≤ ∑ i : I, scoreF i * (∑ j : J, scoreG j) := by
          exact Finset.sum_le_sum fun i _hi => hpoint i
    _ = (∑ i : I, scoreF i) * (∑ j : J, scoreG j) := by
          rw [← Finset.sum_mul]

theorem productOverlap_le_sq_of_total
    [DecidableEq J]
    {d : ℝ} {scoreF : I → ℝ} {scoreG : J → ℝ} {π : I → J}
    (hd : 0 ≤ d)
    (hF_nonneg : ∀ i : I, 0 ≤ scoreF i)
    (hG_nonneg : ∀ j : J, 0 ≤ scoreG j)
    (hF_total : (∑ i : I, scoreF i) ≤ d)
    (hG_total : (∑ j : J, scoreG j) ≤ d) :
    productOverlap scoreF scoreG π ≤ d ^ (2 : ℕ) := by
  have hsumF_nonneg : 0 ≤ ∑ i : I, scoreF i :=
    Finset.sum_nonneg fun i _hi => hF_nonneg i
  have hsumG_nonneg : 0 ≤ ∑ j : J, scoreG j :=
    Finset.sum_nonneg fun j _hj => hG_nonneg j
  calc
    productOverlap scoreF scoreG π
        ≤ (∑ i : I, scoreF i) * (∑ j : J, scoreG j) :=
          productOverlap_le_total_mul_total hF_nonneg hG_nonneg
    _ ≤ d * d := by
          exact mul_le_mul hF_total hG_total hsumG_nonneg hd
    _ = d ^ (2 : ℕ) := by ring

/--
Thresholding inequality for decoded product-overlap lists: for nonnegative scores of total at most
`d` and `hpull : ∑ i S_G(π i) ≤ D ∑ j S_G(j)`,
`productOverlap ≤ (1 + D) d θ + d² · compatibleLargePairIndicator θ S_F S_G π`.

The indicator is `1` exactly when the decoded lists contain a compatible pair. Without such a pair
the bound is `productOverlap_le_of_not_compatible`; with one it is the crude bound
`productOverlap ≤ d²`.
-/
theorem productOverlap_le_threshold_add_indicator
    [DecidableEq J]
    {theta D d : ℝ} {scoreF : I → ℝ} {scoreG : J → ℝ} {π : I → J}
    (htheta : 0 ≤ theta) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hF_nonneg : ∀ i : I, 0 ≤ scoreF i)
    (hG_nonneg : ∀ j : J, 0 ≤ scoreG j)
    (hF_total : (∑ i : I, scoreF i) ≤ d)
    (hG_total : (∑ j : J, scoreG j) ≤ d)
    (hpull : (∑ i : I, scoreG (π i)) ≤ D * ∑ j : J, scoreG j) :
    productOverlap scoreF scoreG π
      ≤ (1 + D) * d * theta +
        d ^ (2 : ℕ) * compatibleLargePairIndicator theta scoreF scoreG π := by
  classical
  by_cases hcompat : HasCompatibleLargePair theta scoreF scoreG π
  · have hsq :
        productOverlap scoreF scoreG π ≤ d ^ (2 : ℕ) :=
      productOverlap_le_sq_of_total hd hF_nonneg hG_nonneg hF_total hG_total
    have hbase : 0 ≤ (1 + D) * d * theta := by
      exact mul_nonneg (mul_nonneg (by linarith) hd) htheta
    simp [compatibleLargePairIndicator, hcompat]
    exact hsq.trans (le_add_of_nonneg_left hbase)
  · have hsmall :
        productOverlap scoreF scoreG π ≤ (1 + D) * d * theta :=
      productOverlap_le_of_not_compatible
        htheta hD hF_nonneg hG_nonneg hF_total hG_total hpull hcompat
    simp [compatibleLargePairIndicator, hcompat]
    exact hsmall

end

end Invariance.Mossel
