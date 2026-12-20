import UniqueGames.ConstantRegime.FilteredDiagonal.General.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.Soundness

General scalar soundness consequences of the filtered-diagonal coefficient calculus.

This file does not build the full general finite-field Fourier infrastructure. Instead it
formalizes the exact weighted-support inequalities from the note:

* if all non-singleton folded mass sits on supports of size at least
  `filteredDiagFoldedMinSupport q`,
* then weighted acceptance is bounded by the bad baseline plus a singleton-mass correction.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Weighted acceptance obtained by summing the support-size coefficients against a support-mass
table. -/
def filteredDiagWeightedAcceptance {m : ℕ} (q d : ℕ) (w : Finset (Fin m) → ℝ) : ℝ :=
  ∑ S, w S * filteredDiagAcceptCoeff q d S.card

/-- Total weight on singleton supports. -/
def filteredDiagSingletonMass {m : ℕ} (w : Finset (Fin m) → ℝ) : ℝ :=
  Finset.sum (Finset.powersetCard 1 Finset.univ) w

/-- Total weight on nonempty nonsingleton supports. -/
def filteredDiagOtherMass {m : ℕ} (w : Finset (Fin m) → ℝ) : ℝ :=
  Finset.sum (Finset.univ.filter (fun S : Finset (Fin m) => S ≠ ∅ ∧ S.card ≠ 1)) w

theorem filteredDiagAcceptCoeff_zero
    {q d : ℕ}
    (hq : q ≠ 0) :
    filteredDiagAcceptCoeff q d 0 = 1 := by
  unfold filteredDiagAcceptCoeff filteredDiagRawCoeff filteredDiagC
  field_simp [hq]
  ring

theorem filteredDiagAcceptCoeff_one
    (q d : ℕ) :
    filteredDiagAcceptCoeff q d 1 = filteredDiagHonestCoeff q d := by
  rfl

theorem filteredDiagSingletonMass_add_filteredDiagOtherMass_eq_sum_sub_empty
    {m : ℕ}
    (w : Finset (Fin m) → ℝ) :
    filteredDiagSingletonMass w + filteredDiagOtherMass w = (∑ S, w S) - w ∅ := by
  classical
  unfold filteredDiagSingletonMass filteredDiagOtherMass
  have hsplit0 :=
    Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Finset (Fin m))))
      (p := fun S : Finset (Fin m) => S.card = 0)
      (f := w)
  have hemptySet :
      Finset.univ.filter (fun S : Finset (Fin m) => S.card = 0) = ({∅} : Finset (Finset (Fin m))) := by
    ext S
    simp [Finset.card_eq_zero]
  have hempty0 :
      Finset.sum (Finset.univ.filter (fun S : Finset (Fin m) => S.card = 0)) w = w ∅ := by
    rw [hemptySet]
    simp
  have hsplit1 :=
    Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter (fun S : Finset (Fin m) => ¬S.card = 0))
      (p := fun S : Finset (Fin m) => S.card = 1)
      (f := w)
  have hsum_nonempty :
      w ∅ + Finset.sum (Finset.univ.filter (fun S : Finset (Fin m) => ¬S.card = 0)) w =
        ∑ S, w S := by
    rw [hempty0] at hsplit0
    exact hsplit0
  have hsingle :
      Finset.sum
          ((Finset.univ.filter (fun S : Finset (Fin m) => ¬S.card = 0)).filter
            (fun S : Finset (Fin m) => S.card = 1)) w
        =
      filteredDiagSingletonMass w := by
    have hset :
        ((Finset.univ.filter (fun S : Finset (Fin m) => ¬S.card = 0)).filter
          (fun S : Finset (Fin m) => S.card = 1))
          =
        Finset.powersetCard 1 Finset.univ := by
      ext S
      constructor
      · intro h
        simp [Finset.card_eq_zero] at h
        simpa using h.2
      · intro h
        have hcard : S.card = 1 := by
          simpa using h
        have hneSet : S ≠ ∅ := by
          intro hEmpty
          simp [hEmpty] at hcard
        simp [Finset.card_eq_zero, Finset.nonempty_iff_ne_empty.2 hneSet, hcard]
    rw [hset]
    rfl
  have hother :
      Finset.sum
          ((Finset.univ.filter (fun S : Finset (Fin m) => ¬S.card = 0)).filter
            (fun S : Finset (Fin m) => ¬S.card = 1)) w
        =
      filteredDiagOtherMass w := by
    have hset :
        ((Finset.univ.filter (fun S : Finset (Fin m) => ¬S.card = 0)).filter
          (fun S : Finset (Fin m) => ¬S.card = 1))
          =
        Finset.univ.filter (fun S : Finset (Fin m) => S ≠ ∅ ∧ S.card ≠ 1) := by
      ext S
      simp [Finset.card_eq_zero]
    rw [hset]
    rfl
  have hpartition_nonempty :
      filteredDiagSingletonMass w + filteredDiagOtherMass w
        =
      Finset.sum (Finset.univ.filter (fun S : Finset (Fin m) => ¬S.card = 0)) w := by
    rw [← hsplit1, hsingle, hother]
  have hnonempty_eq :
      Finset.sum (Finset.univ.filter (fun S : Finset (Fin m) => ¬S.card = 0)) w =
        (∑ S, w S) - w ∅ := by
    linarith
  simpa [filteredDiagSingletonMass, filteredDiagOtherMass] using hpartition_nonempty.trans hnonempty_eq

theorem filteredDiagSingletonMass_add_filteredDiagOtherMass_eq_one_sub_empty
    {m : ℕ} (w : Finset (Fin m) → ℝ) (hsum : ∑ S, w S = 1) :
    filteredDiagSingletonMass w + filteredDiagOtherMass w = 1 - w ∅ := by
  rw [filteredDiagSingletonMass_add_filteredDiagOtherMass_eq_sum_sub_empty, hsum]

theorem filteredDiagWeightedAcceptance_le_empty_singleton_other
    {m : ℕ}
    {q d : ℕ}
    (hq : 2 ≤ q)
    (w : Finset (Fin m) → ℝ)
    (hw_nonneg : ∀ S : Finset (Fin m), 0 ≤ w S)
    (hsupp :
      ∀ S : Finset (Fin m),
        w S ≠ 0 → S.card ≠ 0 → S.card ≠ 1 → filteredDiagFoldedMinSupport q ≤ S.card) :
    filteredDiagWeightedAcceptance q d w
      ≤
    w ∅
      + filteredDiagHonestCoeff q d * filteredDiagSingletonMass w
      + filteredDiagBadCoeff q d * filteredDiagOtherMass w := by
  classical
  unfold filteredDiagWeightedAcceptance filteredDiagSingletonMass filteredDiagOtherMass
  calc
    ∑ S : Finset (Fin m), w S * filteredDiagAcceptCoeff q d S.card
      ≤
    ∑ S : Finset (Fin m),
      if S = ∅ then w S
      else if S.card = 1 then w S * filteredDiagHonestCoeff q d
      else w S * filteredDiagBadCoeff q d := by
        refine Finset.sum_le_sum ?_
        intro S hS
        by_cases hEmpty : S = ∅
        · subst hEmpty
          have hq0 : q ≠ 0 := by omega
          simp [filteredDiagAcceptCoeff_zero hq0]
        · by_cases hSingleton : S.card = 1
          · simp [hEmpty, hSingleton, filteredDiagAcceptCoeff_one]
          · by_cases hzero : w S = 0
            · simp [hEmpty, hSingleton, hzero]
            · have hmin :
                filteredDiagFoldedMinSupport q ≤ S.card :=
                hsupp S hzero (by simpa [Finset.card_eq_zero] using hEmpty) hSingleton
              have hcoeff :
                  filteredDiagAcceptCoeff q d S.card ≤ filteredDiagBadCoeff q d := by
                unfold filteredDiagBadCoeff
                exact filteredDiagAcceptCoeff_le_of_support_ge hq hmin
              have := mul_le_mul_of_nonneg_left hcoeff (hw_nonneg S)
              simpa [hEmpty, hSingleton] using this
    _ =
    w ∅
      + filteredDiagHonestCoeff q d * filteredDiagSingletonMass w
      + filteredDiagBadCoeff q d * filteredDiagOtherMass w := by
      let f : Finset (Fin m) → ℝ := fun S =>
        if S = ∅ then w S
        else if S.card = 1 then w S * filteredDiagHonestCoeff q d
        else w S * filteredDiagBadCoeff q d
      have hsplit0 := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Finset (Fin m))))
        (p := fun S : Finset (Fin m) => S = ∅)
        (f := f)
      have hsplit1 := Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter (fun S : Finset (Fin m) => ¬S = ∅))
        (p := fun S : Finset (Fin m) => S.card = 1)
        (f := f)
      have hempty :
          Finset.sum (Finset.univ.filter (fun S : Finset (Fin m) => S = ∅)) f = w ∅ := by
        have hset :
            Finset.univ.filter (fun S : Finset (Fin m) => S = ∅) = ({∅} : Finset (Finset (Fin m))) := by
          ext S
          simp
        rw [hset]
        simp [f]
      have hsingle :
          Finset.sum
              ((Finset.univ.filter (fun S : Finset (Fin m) => ¬S = ∅)).filter
                (fun S : Finset (Fin m) => S.card = 1)) f
            =
          filteredDiagHonestCoeff q d * filteredDiagSingletonMass w := by
        have hset :
            ((Finset.univ.filter (fun S : Finset (Fin m) => ¬S = ∅)).filter
              (fun S : Finset (Fin m) => S.card = 1))
              =
            Finset.powersetCard 1 Finset.univ := by
          ext S
          constructor
          · intro h
            simp at h
            simpa using h.2
          · intro h
            have hcard : S.card = 1 := by
              simpa using h
            have hne : S ≠ ∅ := by
              intro hEmpty
              simp [hEmpty] at hcard
            simp [Finset.nonempty_iff_ne_empty.2 hne, hcard]
        rw [hset]
        unfold filteredDiagSingletonMass
        have hsumEq :
            Finset.sum (Finset.powersetCard 1 Finset.univ) f
              =
            Finset.sum (Finset.powersetCard 1 Finset.univ) (fun S => filteredDiagHonestCoeff q d * w S) := by
              refine Finset.sum_congr rfl ?_
              intro S hS
              have hcard : S.card = 1 := by
                simpa using hS
              have hne : S ≠ ∅ := by
                intro hEmpty
                simp [hEmpty] at hcard
              simp [f, hne, hcard, mul_comm]
        rw [hsumEq, Finset.mul_sum]
      have hother :
          Finset.sum
              ((Finset.univ.filter (fun S : Finset (Fin m) => ¬S = ∅)).filter
                (fun S : Finset (Fin m) => ¬S.card = 1)) f
            =
          filteredDiagBadCoeff q d * filteredDiagOtherMass w := by
        have hset :
            ((Finset.univ.filter (fun S : Finset (Fin m) => ¬S = ∅)).filter
              (fun S : Finset (Fin m) => ¬S.card = 1))
              =
            Finset.univ.filter (fun S : Finset (Fin m) => S ≠ ∅ ∧ S.card ≠ 1) := by
          ext S
          simp
        rw [hset]
        unfold filteredDiagOtherMass
        have hsumEq :
            Finset.sum (Finset.univ.filter (fun S : Finset (Fin m) => S ≠ ∅ ∧ S.card ≠ 1)) f
              =
            Finset.sum (Finset.univ.filter (fun S : Finset (Fin m) => S ≠ ∅ ∧ S.card ≠ 1))
              (fun S => filteredDiagBadCoeff q d * w S) := by
                refine Finset.sum_congr rfl ?_
                intro S hS
                have hne : S ≠ ∅ := by simpa using (Finset.mem_filter.mp hS).2.1
                have hcard : S.card ≠ 1 := by simpa using (Finset.mem_filter.mp hS).2.2
                simp [f, hne, hcard, mul_comm]
        rw [hsumEq, Finset.mul_sum]
      change Finset.sum Finset.univ f =
        w ∅ + filteredDiagHonestCoeff q d * filteredDiagSingletonMass w
          + filteredDiagBadCoeff q d * filteredDiagOtherMass w
      rw [← hsplit0, hempty, ← hsplit1, hsingle, hother]
      ring_nf
    _ =
    w ∅
      + filteredDiagHonestCoeff q d * filteredDiagSingletonMass w
      + filteredDiagBadCoeff q d * filteredDiagOtherMass w := by
      rfl

theorem filteredDiagWeightedAcceptance_le_baseline_add_gap_singletonMass
    {m : ℕ}
    {q d Q : ℕ}
    (hq : 2 ≤ q)
    (w : Finset (Fin m) → ℝ)
    (hw_nonneg : ∀ S : Finset (Fin m), 0 ≤ w S)
    (hsupp :
      ∀ S : Finset (Fin m),
        w S ≠ 0 → S.card ≠ 0 → S.card ≠ 1 → filteredDiagFoldedMinSupport q ≤ S.card)
    (hsum : ∑ S : Finset (Fin m), w S = 1)
    (hzero : w ∅ = 1 / Q) :
    filteredDiagWeightedAcceptance q d w
      ≤
    filteredDiagBaseline q d Q
      + (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) * filteredDiagSingletonMass w := by
  have hmain :=
    filteredDiagWeightedAcceptance_le_empty_singleton_other
      (q := q) (d := d) (hq := hq) (w := w) hw_nonneg hsupp
  have hmass := filteredDiagSingletonMass_add_filteredDiagOtherMass_eq_one_sub_empty
    (w := w) hsum
  unfold filteredDiagBaseline at *
  rw [hzero] at hmain hmass
  have hother_eq :
      filteredDiagOtherMass w = 1 - 1 / Q - filteredDiagSingletonMass w := by
    linarith
  rw [hother_eq] at hmain
  ring_nf at hmain ⊢
  exact hmain

theorem le_filteredDiagSingletonMass_of_acceptance_above_baseline
    {m : ℕ}
    {q d Q : ℕ}
    (hq : 2 ≤ q)
    (w : Finset (Fin m) → ℝ)
    (ε : ℝ)
    (hw_nonneg : ∀ S : Finset (Fin m), 0 ≤ w S)
    (hsupp :
      ∀ S : Finset (Fin m),
        w S ≠ 0 → S.card ≠ 0 → S.card ≠ 1 → filteredDiagFoldedMinSupport q ≤ S.card)
    (hsum : ∑ S : Finset (Fin m), w S = 1)
    (hzero : w ∅ = 1 / Q)
    (hgap : 0 < filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d)
    (hacc :
      filteredDiagBaseline q d Q + ε ≤ filteredDiagWeightedAcceptance q d w) :
    ε / (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) ≤ filteredDiagSingletonMass w := by
  have hupper :=
    filteredDiagWeightedAcceptance_le_baseline_add_gap_singletonMass
      (q := q) (d := d) (Q := Q) (hq := hq) (w := w) hw_nonneg hsupp hsum hzero
  have hgap0 : 0 ≤ filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d := le_of_lt hgap
  have hscaled :
      ε ≤ (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) * filteredDiagSingletonMass w := by
    linarith
  exact (div_le_iff₀ hgap).2 (by simpa [mul_comm] using hscaled)

end

end UniqueGames.ConstantRegime
