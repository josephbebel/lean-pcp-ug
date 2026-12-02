import Games.FeigeKilian.McKayWormald.FixedD.Moment
import Games.FeigeKilian.McKayWormald.Reverse.Y4Lower

/-!
# McKay--Wormald: the signed `P₁` profile

This file sets up the `P₁` calculation in Lemma 4.4 of McKay--Wormald. It defines three class-level
sums: the signed profile `∑ᵥ r_v (d - 2 r_v)`, the first moment `∑ᵥ r_v` and the factorial moment
`∑ᵥ r_v (r_v - 1)` of the double-link degrees `r_v`, each summed over the pairings of a class. For
a class with no loops and no triple links, the normalized profile is `2 δ (d - 2)` minus twice the
normalized factorial moment, and the averaged number of forward d-switchings is written in terms
of the normalized profile.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The signed profile of a class: the sum over its pairings and over the cells `v` of
`r_v (d - 2 r_v)`, where `r_v` is the double-link degree of `v` (truncated subtraction). -/
noncomputable def mckayWormaldConfigurationClass_p1ProfileSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    ∑ v : Fin n,
      mckayWormaldDoubleLinkCellDegree p.1.1 v *
        (d - 2 * mckayWormaldDoubleLinkCellDegree p.1.1 v)

/-- The first moment of the double-link degrees in a class: the sum over its pairings of
`∑ᵥ r_v`. -/
noncomputable def mckayWormaldConfigurationClass_doubleLinkDegreeSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    ∑ v : Fin n, mckayWormaldDoubleLinkCellDegree p.1.1 v

/-- The factorial moment of the double-link degrees in a class: the sum over its pairings of
`∑ᵥ r_v (r_v - 1)`. -/
noncomputable def mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ p : mckayWormaldConfigurationClass i,
    ∑ v : Fin n,
      mckayWormaldDoubleLinkCellDegree p.1.1 v *
        (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)

/-- In a class with no loops and no triple links, `r (d - 2r) = (d - 2) r - 2 r (r - 1)` holds in
`ℝ` for the double-link degree `r` of every cell (the capacity condition makes the truncated
subtraction exact). -/
theorem mckayWormaldConfigurationClass_p1_profile_pointwise_eq
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : (i.1.1 : ℕ) = 0)
    (htriple : (i.2.2.1 : ℕ) = 0)
    (p : mckayWormaldConfigurationClass i) (v : Fin n) :
    ((mckayWormaldDoubleLinkCellDegree p.1.1 v *
        (d - 2 * mckayWormaldDoubleLinkCellDegree p.1.1 v) : ℕ) : ℝ) =
      ((d : ℝ) - 2) * (mckayWormaldDoubleLinkCellDegree p.1.1 v : ℝ) -
        2 * ((mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) : ℝ) := by
  have hloop' : mckayWormaldLoopPairCount p.1.1 = 0 := by
    have h := mckayWormaldConfigurationClass_loopCount_eq i p
    change mckayWormaldLoopPairCount p.1.1 = i.1.1 at h
    exact h.trans hloop
  have htriple' : mckayWormaldTripleLinkCount p.1.1 = 0 := by
    have h := mckayWormaldConfigurationClass_tripleLinkCount_eq i p
    change mckayWormaldTripleLinkCount p.1.1 = i.2.2.1 at h
    exact h.trans htriple
  have hclean :=
    mckayWormald_cleanSingleLinkCellDegree_add_two_mul_doubleLinkCellDegree_eq
      p.1.2 hloop' htriple' v
  have hcap : 2 * mckayWormaldDoubleLinkCellDegree p.1.1 v ≤ d := by
    omega
  have hfacR :
      ((mckayWormaldDoubleLinkCellDegree p.1.1 v *
        (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) : ℝ) =
      (mckayWormaldDoubleLinkCellDegree p.1.1 v : ℝ) *
        ((mckayWormaldDoubleLinkCellDegree p.1.1 v : ℝ) - 1) := by
    by_cases hr : mckayWormaldDoubleLinkCellDegree p.1.1 v = 0
    · simp [hr]
    · have hr1 : 1 ≤ mckayWormaldDoubleLinkCellDegree p.1.1 v := by
        omega
      simp only [Nat.cast_mul]
      rw [Nat.cast_sub hr1]
      norm_num
  have hresR :
      ((mckayWormaldDoubleLinkCellDegree p.1.1 v *
        (d - 2 * mckayWormaldDoubleLinkCellDegree p.1.1 v) : ℕ) : ℝ) =
      (mckayWormaldDoubleLinkCellDegree p.1.1 v : ℝ) *
        ((d : ℝ) - 2 *
          (mckayWormaldDoubleLinkCellDegree p.1.1 v : ℝ)) := by
    simp only [Nat.cast_mul]
    rw [Nat.cast_sub hcap]
    norm_num
  rw [hresR, hfacR]
  ring

/-- The first moment of the double-link degrees is `|class| · 2 δ`. -/
theorem mckayWormaldConfigurationClass_doubleLinkDegreeSum_eq_card_mul_two_delta
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldConfigurationClass_doubleLinkDegreeSum i =
      Fintype.card (mckayWormaldConfigurationClass i) * (2 * i.2.1.1) := by
  unfold mckayWormaldConfigurationClass_doubleLinkDegreeSum
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        ∑ v : Fin n, mckayWormaldDoubleLinkCellDegree p.1.1 v) =
        ∑ p : mckayWormaldConfigurationClass i,
          2 * mckayWormaldDoubleLinkCount p.1.1 := by
      apply Finset.sum_congr rfl
      intro p hp
      exact mckayWormaldDoubleLinkCellDegree_sum_eq_two_mul_count p.1.1
    _ = ∑ p : mckayWormaldConfigurationClass i, 2 * i.2.1.1 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [mckayWormaldConfigurationClass_doubleLinkCount_eq i p]
    _ = _ := by simp

/-- For a class with no loops and no triple links, the signed profile equals `(d - 2)` times the
first moment minus twice the factorial moment. -/
theorem mckayWormaldConfigurationClass_p1ProfileSum_eq_degreeSum_minus_factorialMomentSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : (i.1.1 : ℕ) = 0)
    (htriple : (i.2.2.1 : ℕ) = 0) :
    (mckayWormaldConfigurationClass_p1ProfileSum i : ℝ) =
      ((d : ℝ) - 2) *
          (mckayWormaldConfigurationClass_doubleLinkDegreeSum i : ℝ) -
        2 * (mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum i : ℝ) := by
  let C := mckayWormaldConfigurationClass i
  let deg : C → Fin n → ℕ :=
    fun p v => mckayWormaldDoubleLinkCellDegree p.1.1 v
  let prof : C → Fin n → ℕ :=
    fun p v => deg p v * (d - 2 * deg p v)
  let fac : C → Fin n → ℕ :=
    fun p v => deg p v * (deg p v - 1)
  have hpoint (p : C) (v : Fin n) :
      ((prof p v : ℕ) : ℝ) =
        ((d : ℝ) - 2) * (deg p v : ℝ) - 2 * (fac p v : ℝ) := by
    simpa [prof, fac, deg] using
      (mckayWormaldConfigurationClass_p1_profile_pointwise_eq
        i hloop htriple p v)
  have hlin (p : C) :
      Finset.univ.sum (fun v : Fin n =>
        ((d : ℝ) - 2) * (deg p v : ℝ) - 2 * (fac p v : ℝ)) =
        ((d : ℝ) - 2) * Finset.univ.sum (fun v : Fin n => (deg p v : ℝ)) -
          2 * Finset.univ.sum (fun v : Fin n => (fac p v : ℝ)) := by
    rw [Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hsumR :
      ((Finset.univ.sum (fun p : C => Finset.univ.sum (fun v : Fin n => prof p v)) : ℕ) : ℝ) =
        ((d : ℝ) - 2) *
            ((Finset.univ.sum (fun p : C =>
              Finset.univ.sum (fun v : Fin n => deg p v)) : ℕ) : ℝ) -
          2 * ((Finset.univ.sum (fun p : C =>
            Finset.univ.sum (fun v : Fin n => fac p v)) : ℕ) : ℝ) := by
    calc
      ((Finset.univ.sum (fun p : C => Finset.univ.sum (fun v : Fin n => prof p v)) : ℕ) : ℝ) =
          Finset.univ.sum (fun p : C =>
            Finset.univ.sum (fun v : Fin n => (prof p v : ℝ))) := by
        push_cast
        rfl
      _ = Finset.univ.sum (fun p : C =>
            Finset.univ.sum (fun v : Fin n =>
              ((d : ℝ) - 2) * (deg p v : ℝ) - 2 * (fac p v : ℝ))) := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro v hv
        exact hpoint p v
      _ = Finset.univ.sum (fun p : C =>
          (((d : ℝ) - 2) *
              Finset.univ.sum (fun v : Fin n => (deg p v : ℝ)) -
            2 * Finset.univ.sum (fun v : Fin n => (fac p v : ℝ)))) := by
        apply Finset.sum_congr rfl
        intro p hp
        exact hlin p
      _ = ((d : ℝ) - 2) *
          Finset.univ.sum (fun p : C =>
            Finset.univ.sum (fun v : Fin n => (deg p v : ℝ))) -
          2 * Finset.univ.sum (fun p : C =>
            Finset.univ.sum (fun v : Fin n => (fac p v : ℝ))) := by
        rw [Finset.sum_sub_distrib]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = ((d : ℝ) - 2) *
            ((Finset.univ.sum (fun p : C =>
              Finset.univ.sum (fun v : Fin n => deg p v)) : ℕ) : ℝ) -
          2 * ((Finset.univ.sum (fun p : C =>
            Finset.univ.sum (fun v : Fin n => fac p v)) : ℕ) : ℝ) := by
        push_cast
        rfl
  change
    ((Finset.univ.sum (fun p : C => Finset.univ.sum (fun v : Fin n => prof p v)) : ℕ) : ℝ) =
      ((d : ℝ) - 2) *
          ((Finset.univ.sum (fun p : C =>
            Finset.univ.sum (fun v : Fin n => deg p v)) : ℕ) : ℝ) -
        2 * ((Finset.univ.sum (fun p : C =>
          Finset.univ.sum (fun v : Fin n => fac p v)) : ℕ) : ℝ)
  exact hsumR

/-- Scalar step: if `a = (d - 2) b - 2 f` and `b = 2 δ c` with `c ≠ 0`, then
`a / c = 2 δ (d - 2) - 2 (f / c)`. -/
theorem mckayWormald_normalized_first_minus_factorial
    {a b f c delta d : ℝ}
    (hc : c ≠ 0)
    (haggregate : a = (d - 2) * b - 2 * f)
    (hfirst : b = c * (2 * delta)) :
    a / c = 2 * delta * (d - 2) - 2 * (f / c) := by
  rw [haggregate, hfirst]
  field_simp

/-- For a nonempty class with no loops and no triple links, the normalized profile equals
`2 δ (d - 2)` minus twice the normalized factorial moment. -/
theorem mckayWormaldConfigurationClass_normalizedP1Profile_eq_first_minus_factorial
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hloop : (i.1.1 : ℕ) = 0)
    (htriple : (i.2.2.1 : ℕ) = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i)) :
    (mckayWormaldConfigurationClass_p1ProfileSum i : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) =
      2 * (i.2.1.1 : ℝ) * ((d : ℝ) - 2) -
        2 * ((mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum i : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) := by
  have hfirstR :
      (mckayWormaldConfigurationClass_doubleLinkDegreeSum i : ℝ) =
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (2 * (i.2.1.1 : ℝ)) := by
    rw [mckayWormaldConfigurationClass_doubleLinkDegreeSum_eq_card_mul_two_delta]
    simp
  have hden : (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard)
  exact mckayWormald_normalized_first_minus_factorial hden
    (mckayWormaldConfigurationClass_p1ProfileSum_eq_degreeSum_minus_factorialMomentSum
      i hloop htriple)
    hfirstR

/-- For a nonempty class with no loops and no triple links, the averaged number of forward
d-switchings equals `4 δ (n d - 4 δ)² - 44 δ d (n d - 4 δ) - 4 d (n d) (2 δ d + Π)`, where `Π`
is the normalized `P₁` profile. This is the signed `X₂` aggregate of McKay--Wormald after the
conversion from degree squares to factorial moments; the class average is used directly, not
replaced by a pointwise estimate. -/
theorem mckayWormaldDSwitching_cleanAveragedForwardEndpoint_div_card_eq_p1Profile
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i) :
    (((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) =
      4 * (i.2.1.1 : ℝ) *
          (((n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) -
        11 * (4 * (i.2.1.1 : ℝ)) * (d : ℝ) *
          (((n * d - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) -
        4 * (d : ℝ) * (n * d : ℝ) *
          (2 * (i.2.1.1 : ℝ) * (d : ℝ) +
            ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
              (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) := by
  have hendpoint :=
    mckayWormaldDSwitching_cleanAveragedForwardEndpoint_div_card_eq_factorialMoment
      i hloop htriple hcard hA
  have hp1 :=
    mckayWormaldConfigurationClass_normalizedP1Profile_eq_first_minus_factorial
      i (show (i.1.1 : ℕ) = 0 from hloop)
        (show (i.2.2.1 : ℕ) = 0 from htriple) hcard
  have hp1' :
      ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) =
        2 * (i.2.1.1 : ℝ) * ((d : ℝ) - 2) -
          2 *
            ((↑(∑ p : mckayWormaldConfigurationClass i,
              ∑ v : Fin n,
                mckayWormaldDoubleLinkCellDegree p.1.1 v *
                  (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1)) : ℝ) /
              (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) := by
    simpa only [mckayWormaldConfigurationClass_doubleLinkFactorialMomentSum] using hp1
  rw [hendpoint]
  rw [hp1']
  ring

end
end
end Games.FeigeKilian
