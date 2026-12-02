import Probability.FiniteMass.Basic

/-!
# Finite correlated probability spaces

This file sets up the correlated spaces of Mossel, "Gaussian bounds for noise correlation of
functions" (sections 1.5 and 2) in the finite case: finite joint probability spaces, atom lower
bounds, marginals, and the maximal-correlation bound of Definition 1.9, used in the statements
of the Majority-is-Stablest (MIST) theorems.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω X Y : Type*}

/-- Every atom has probability at least `α`. -/
def atomMassAtLeast [Fintype Ω] (P : FiniteProbabilityMass Ω) (α : ℝ) : Prop :=
  ∀ ω : Ω, α ≤ P.weight ω

/-- Every nonzero atom has probability at least `α`. -/
def nonzeroAtomMassAtLeast [Fintype Ω] (P : FiniteProbabilityMass Ω) (α : ℝ) : Prop :=
  ∀ ω : Ω, P.weight ω ≠ 0 → α ≤ P.weight ω

theorem atomMassAtLeast.nonzero
    [Fintype Ω] {P : FiniteProbabilityMass Ω} {α : ℝ}
    (h : atomMassAtLeast P α) :
    nonzeroAtomMassAtLeast P α := by
  intro ω _hω
  exact h ω

/-- Left marginal of a finite joint probability mass. -/
def marginalLeft [Fintype X] [Fintype Y]
    (P : FiniteProbabilityMass (X × Y)) : FiniteProbabilityMass X where
  weight x := ∑ y : Y, P.weight (x, y)
  nonneg x := Finset.sum_nonneg fun y _hy => P.nonneg (x, y)
  total := by
    classical
    calc
      ∑ x : X, ∑ y : Y, P.weight (x, y)
          =
        ∑ p : X × Y, P.weight p := by
          have h :=
            Finset.sum_product'
              (s := (Finset.univ : Finset X))
              (t := (Finset.univ : Finset Y))
              (f := fun x y => P.weight (x, y))
          simpa using h.symm
      _ = 1 := P.total

/-- Right marginal of a finite joint probability mass. -/
def marginalRight [Fintype X] [Fintype Y]
    (P : FiniteProbabilityMass (X × Y)) : FiniteProbabilityMass Y where
  weight y := ∑ x : X, P.weight (x, y)
  nonneg y := Finset.sum_nonneg fun x _hx => P.nonneg (x, y)
  total := by
    classical
    calc
      ∑ y : Y, ∑ x : X, P.weight (x, y)
          =
        ∑ p : X × Y, P.weight p := by
          have h :=
            Finset.sum_product_right'
              (s := (Finset.univ : Finset X))
              (t := (Finset.univ : Finset Y))
              (f := fun x y => P.weight (x, y))
          simpa using h.symm
      _ = 1 := P.total

/-- Joint expectation of a product observable on the two endpoints. -/
def pairAvg [Fintype X] [Fintype Y]
    (P : FiniteProbabilityMass (X × Y)) (f : X → ℝ) (g : Y → ℝ) : ℝ :=
  P.avg fun p : X × Y => f p.1 * g p.2

/-- The two coordinates are independent under the finite joint mass. -/
def pairwiseIndependent [Fintype X] [Fintype Y]
    (P : FiniteProbabilityMass (X × Y)) : Prop :=
  ∀ x : X, ∀ y : Y,
    P.weight (x, y) = (marginalLeft P).weight x * (marginalRight P).weight y

theorem marginalLeft_avg [Fintype X] [Fintype Y]
    (P : FiniteProbabilityMass (X × Y)) (f : X → ℝ) :
    (marginalLeft P).avg f = P.avg (fun p : X × Y => f p.1) := by
  classical
  unfold Probability.FiniteProbabilityMass.avg marginalLeft
  calc
    ∑ x : X, (∑ y : Y, P.weight (x, y)) * f x
        =
      ∑ x : X, ∑ y : Y, P.weight (x, y) * f x := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [Finset.sum_mul]
    _ =
      ∑ p : X × Y, P.weight p * f p.1 := by
        have h :=
          Finset.sum_product'
            (s := (Finset.univ : Finset X))
            (t := (Finset.univ : Finset Y))
            (f := fun x y => P.weight (x, y) * f x)
        simpa using h.symm

theorem marginalRight_avg [Fintype X] [Fintype Y]
    (P : FiniteProbabilityMass (X × Y)) (g : Y → ℝ) :
    (marginalRight P).avg g = P.avg (fun p : X × Y => g p.2) := by
  classical
  unfold Probability.FiniteProbabilityMass.avg marginalRight
  calc
    ∑ y : Y, (∑ x : X, P.weight (x, y)) * g y
        =
      ∑ y : Y, ∑ x : X, P.weight (x, y) * g y := by
        refine Finset.sum_congr rfl ?_
        intro y _hy
        rw [Finset.sum_mul]
    _ =
      ∑ p : X × Y, P.weight p * g p.2 := by
        have h :=
          Finset.sum_product_right'
            (s := (Finset.univ : Finset X))
            (t := (Finset.univ : Finset Y))
            (f := fun x y => P.weight (x, y) * g y)
        simpa using h.symm

theorem pairAvg_eq_mul_marginal_avgs_of_pairwiseIndependent
    [Fintype X] [Fintype Y]
    {P : FiniteProbabilityMass (X × Y)}
    (hP : pairwiseIndependent P) (f : X → ℝ) (g : Y → ℝ) :
    pairAvg P f g = (marginalLeft P).avg f * (marginalRight P).avg g := by
  classical
  let ML : X → ℝ := fun x => (marginalLeft P).weight x
  let MR : Y → ℝ := fun y => (marginalRight P).weight y
  have hweight : ∀ x : X, ∀ y : Y, P.weight (x, y) = ML x * MR y := by
    intro x y
    simpa [ML, MR] using hP x y
  unfold pairAvg Probability.FiniteProbabilityMass.avg
  calc
    (∑ p : X × Y, P.weight p * (f p.1 * g p.2))
        =
      ∑ x : X, ∑ y : Y, P.weight (x, y) * (f x * g y) := by
        rw [Fintype.sum_prod_type]
    _ =
      ∑ x : X, ∑ y : Y, (ML x * MR y) * (f x * g y) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        refine Finset.sum_congr rfl ?_
        intro y _hy
        rw [hweight x y]
    _ =
      ∑ x : X, (ML x * f x) * ∑ y : Y, MR y * g y := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro y _hy
        ring
    _ =
      (∑ x : X, ML x * f x) * (∑ y : Y, MR y * g y) := by
        rw [Finset.sum_mul]
    _ = (marginalLeft P).avg f * (marginalRight P).avg g := by
        simp [ML, MR, Probability.FiniteProbabilityMass.avg]

/--
Maximal-correlation upper bound for a finite correlated pair,
corresponding to Mossel's Definition 1.9.

The functions are centered on their marginals and normalized by second moment.
Using `≤ 1` rather than equality makes the bound stable under rescaling and
is equivalent to the usual unit-variance formulation when `ρ ≥ 0`.
-/
def maxCorrelationAtMost [Fintype X] [Fintype Y]
    (P : FiniteProbabilityMass (X × Y)) (ρ : ℝ) : Prop :=
  ∀ f : X → ℝ, ∀ g : Y → ℝ,
    (marginalLeft P).avg f = 0 →
    (marginalRight P).avg g = 0 →
    (marginalLeft P).secondMoment f ≤ 1 →
    (marginalRight P).secondMoment g ≤ 1 →
      |pairAvg P f g| ≤ ρ

theorem maxCorrelationAtMost_mono [Fintype X] [Fintype Y]
    {P : FiniteProbabilityMass (X × Y)} {ρ ρ' : ℝ}
    (hρ : maxCorrelationAtMost P ρ) (hle : ρ ≤ ρ') :
    maxCorrelationAtMost P ρ' := by
  intro f g hf hg hf2 hg2
  exact (hρ f g hf hg hf2 hg2).trans hle

theorem maxCorrelationAtMost_zero_of_pairwiseIndependent
    [Fintype X] [Fintype Y]
    {P : FiniteProbabilityMass (X × Y)}
    (hP : pairwiseIndependent P) :
    maxCorrelationAtMost P 0 := by
  intro f g hf hg _hf2 _hg2
  have hpair :=
    pairAvg_eq_mul_marginal_avgs_of_pairwiseIndependent
      (P := P) hP f g
  rw [hpair, hf, hg]
  simp

theorem leftSecondMoment_eq_marginalLeft_secondMoment
    [Fintype X] [Fintype Y]
    (P : FiniteProbabilityMass (X × Y)) (f : X → ℝ) :
    Probability.FiniteProbabilityMass.leftSecondMoment P f =
      (marginalLeft P).secondMoment f := by
  unfold Probability.FiniteProbabilityMass.leftSecondMoment
    Probability.FiniteProbabilityMass.secondMoment
  exact (marginalLeft_avg P fun x : X => f x ^ (2 : ℕ)).symm

theorem rightSecondMoment_eq_marginalRight_secondMoment
    [Fintype X] [Fintype Y]
    (P : FiniteProbabilityMass (X × Y)) (g : Y → ℝ) :
    Probability.FiniteProbabilityMass.rightSecondMoment P g =
      (marginalRight P).secondMoment g := by
  unfold Probability.FiniteProbabilityMass.rightSecondMoment
    Probability.FiniteProbabilityMass.secondMoment
  exact (marginalRight_avg P fun y : Y => g y ^ (2 : ℕ)).symm

/--
The weighted maximal-correlation bound `PairMaximalCorrelationAtMost` implies Mossel's
unit-second-moment formulation `maxCorrelationAtMost`.
-/
theorem maxCorrelationAtMost_of_pairMaximalCorrelationAtMost
    [Fintype X] [Fintype Y]
    {P : FiniteProbabilityMass (X × Y)} {ρ : ℝ}
    (hρ_nonneg : 0 ≤ ρ)
    (hP : Probability.FiniteProbabilityMass.PairMaximalCorrelationAtMost P ρ) :
    maxCorrelationAtMost P ρ := by
  intro f g hf hg hf2 hg2
  have hf_left : Probability.FiniteProbabilityMass.leftAvg P f = 0 := by
    calc
      Probability.FiniteProbabilityMass.leftAvg P f
          = (marginalLeft P).avg f := by
          exact (marginalLeft_avg P f).symm
      _ = 0 := hf
  have hg_right : Probability.FiniteProbabilityMass.rightAvg P g = 0 := by
    calc
      Probability.FiniteProbabilityMass.rightAvg P g
          = (marginalRight P).avg g := by
          exact (marginalRight_avg P g).symm
      _ = 0 := hg
  have hf2_pair :
      Probability.FiniteProbabilityMass.leftSecondMoment P f ≤ 1 := by
    rw [leftSecondMoment_eq_marginalLeft_secondMoment]
    exact hf2
  have hg2_pair :
      Probability.FiniteProbabilityMass.rightSecondMoment P g ≤ 1 := by
    rw [rightSecondMoment_eq_marginalRight_secondMoment]
    exact hg2
  have hraw := hP f g hf_left hg_right
  have hleft_sqrt :
      Real.sqrt (Probability.FiniteProbabilityMass.leftSecondMoment P f) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hf2_pair
  have hright_sqrt :
      Real.sqrt (Probability.FiniteProbabilityMass.rightSecondMoment P g) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hg2_pair
  have hprod_le_one :
      Real.sqrt (Probability.FiniteProbabilityMass.leftSecondMoment P f) *
          Real.sqrt (Probability.FiniteProbabilityMass.rightSecondMoment P g)
        ≤ 1 := by
    have hleft_nonneg :
        0 ≤ Real.sqrt (Probability.FiniteProbabilityMass.leftSecondMoment P f) :=
      Real.sqrt_nonneg _
    have hright_nonneg :
        0 ≤ Real.sqrt (Probability.FiniteProbabilityMass.rightSecondMoment P g) :=
      Real.sqrt_nonneg _
    nlinarith
  calc
    |pairAvg P f g|
        =
      |Probability.FiniteProbabilityMass.pairProductAvg P f g| := by
        rfl
    _ ≤ ρ *
        (Real.sqrt (Probability.FiniteProbabilityMass.leftSecondMoment P f) *
          Real.sqrt (Probability.FiniteProbabilityMass.rightSecondMoment P g)) :=
        hraw
    _ ≤ ρ * 1 :=
        mul_le_mul_of_nonneg_left hprod_le_one hρ_nonneg
    _ = ρ := by
        ring

/--
If the two coordinates are independent, the pair has maximal correlation `0` in the sense of
`PairMaximalCorrelationAtMost`.
-/
theorem pairMaximalCorrelationAtMost_zero_of_pairwiseIndependent
    [Fintype X] [Fintype Y]
    {P : FiniteProbabilityMass (X × Y)}
    (hP : pairwiseIndependent P) :
    Probability.FiniteProbabilityMass.PairMaximalCorrelationAtMost P 0 := by
  intro f g hf hg
  have hf_marginal : (marginalLeft P).avg f = 0 := by
    calc
      (marginalLeft P).avg f
          = Probability.FiniteProbabilityMass.leftAvg P f := by
          exact marginalLeft_avg P f
      _ = 0 := hf
  have hg_marginal : (marginalRight P).avg g = 0 := by
    calc
      (marginalRight P).avg g
          = Probability.FiniteProbabilityMass.rightAvg P g := by
          exact marginalRight_avg P g
      _ = 0 := hg
  have hpair :=
    pairAvg_eq_mul_marginal_avgs_of_pairwiseIndependent
      (P := P) hP f g
  have hzero : Probability.FiniteProbabilityMass.pairProductAvg P f g = 0 := by
    calc
      Probability.FiniteProbabilityMass.pairProductAvg P f g
          = pairAvg P f g := by
          rfl
      _ = (marginalLeft P).avg f * (marginalRight P).avg g := hpair
      _ = 0 := by
          rw [hf_marginal, hg_marginal]
          ring
  rw [hzero]
  simp

end FiniteProbabilityMass

end

end Invariance.Mossel
