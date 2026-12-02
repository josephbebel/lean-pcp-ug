import Invariance.Mossel.EfronStein.PrefixMarkov
import Invariance.Mossel.CorrelatedSpaces.MarkovL2

/-!
# Masked finite-prefix Efron-Stein contractions

This file proves a finite-prefix, subset-component form of Proposition 2.12 of Mossel, "Gaussian
bounds for noise correlation of functions". A Boolean mask records the active coordinates.
Coordinates marked `true` are assumed fiber-centered and contribute the corresponding
maximal-correlation factor; coordinates marked `false` use only the `L²` contraction of
conditional expectation, with factor `1`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

/-- Product of squared correlation factors over active coordinates of a prefix mask. -/
def tensorPrefixMaskRhoSqProduct (ρ : ℕ → ℝ) :
    (n : ℕ) → NonemptyTensorPowerType Bool n → ℝ
  | 0, false => 1
  | 0, true => ρ 0 ^ (2 : ℕ)
  | n + 1, active =>
      (match active.1 with
        | false => 1
        | true => ρ 0 ^ (2 : ℕ)) *
        tensorPrefixMaskRhoSqProduct (fun i : ℕ => ρ (i + 1)) n active.2

theorem tensorPrefixMaskRhoSqProduct_nonneg
    (ρ : ℕ → ℝ) :
    ∀ (n : ℕ) (active : NonemptyTensorPowerType Bool n),
      0 ≤ tensorPrefixMaskRhoSqProduct ρ n active
  | 0, active => by
      cases active
      · simp [tensorPrefixMaskRhoSqProduct]
      · exact sq_nonneg (ρ 0)
  | n + 1, active => by
      have htail :
          0 ≤ tensorPrefixMaskRhoSqProduct (fun i : ℕ => ρ (i + 1)) n active.2 :=
        tensorPrefixMaskRhoSqProduct_nonneg
          (fun i : ℕ => ρ (i + 1)) n active.2
      cases hactive : active.1
      · simpa [tensorPrefixMaskRhoSqProduct, hactive] using htail
      · simpa [tensorPrefixMaskRhoSqProduct, hactive] using
          mul_nonneg (sq_nonneg (ρ 0)) htail

/-- Product of correlation factors over active coordinates of a prefix mask. -/
def tensorPrefixMaskRhoProduct (ρ : ℕ → ℝ) :
    (n : ℕ) → NonemptyTensorPowerType Bool n → ℝ
  | 0, false => 1
  | 0, true => ρ 0
  | n + 1, active =>
      (match active.1 with
        | false => 1
        | true => ρ 0) *
        tensorPrefixMaskRhoProduct (fun i : ℕ => ρ (i + 1)) n active.2

theorem tensorPrefixMaskRhoProduct_nonneg
    (ρ : ℕ → ℝ) (hρ : ∀ i : ℕ, 0 ≤ ρ i) :
    ∀ (n : ℕ) (active : NonemptyTensorPowerType Bool n),
      0 ≤ tensorPrefixMaskRhoProduct ρ n active
  | 0, active => by
      cases active
      · simp [tensorPrefixMaskRhoProduct]
      · exact hρ 0
  | n + 1, active => by
      have htail :
          0 ≤ tensorPrefixMaskRhoProduct (fun i : ℕ => ρ (i + 1)) n active.2 :=
        tensorPrefixMaskRhoProduct_nonneg
          (fun i : ℕ => ρ (i + 1)) (fun i : ℕ => hρ (i + 1)) n active.2
      cases hactive : active.1
      · simpa [tensorPrefixMaskRhoProduct, hactive] using htail
      · simpa [tensorPrefixMaskRhoProduct, hactive] using
          mul_nonneg (hρ 0) htail

theorem tensorPrefixMaskRhoSqProduct_eq_sq
    (ρ : ℕ → ℝ) :
    ∀ (n : ℕ) (active : NonemptyTensorPowerType Bool n),
      tensorPrefixMaskRhoSqProduct ρ n active =
        tensorPrefixMaskRhoProduct ρ n active ^ (2 : ℕ)
  | 0, active => by
      cases active <;> simp [tensorPrefixMaskRhoSqProduct, tensorPrefixMaskRhoProduct]
  | n + 1, active => by
      have htail :
          tensorPrefixMaskRhoSqProduct (fun i : ℕ => ρ (i + 1)) n active.2 =
            tensorPrefixMaskRhoProduct (fun i : ℕ => ρ (i + 1)) n active.2 ^
              (2 : ℕ) :=
        tensorPrefixMaskRhoSqProduct_eq_sq (fun i : ℕ => ρ (i + 1)) n active.2
      cases hactive : active.1
      · simp [tensorPrefixMaskRhoSqProduct, tensorPrefixMaskRhoProduct, hactive, htail]
      · simp [tensorPrefixMaskRhoSqProduct, tensorPrefixMaskRhoProduct, hactive, htail]
        ring

/--
Fiber-centering condition on the right endpoint, restricted to the coordinates
where the mask is `true`.
-/
def tensorPrefixFiberCenteredOn
    (P : ℕ → FiniteProbabilityMass (X × Y)) :
    (n : ℕ) →
      NonemptyTensorPowerType Bool n →
        (NonemptyTensorPowerType Y n → ℝ) → Prop
  | 0, false, _H => True
  | 0, true, H => (marginalRight (P 0)).avg H = 0
  | n + 1, active, H =>
      (match active.1 with
       | false => True
       | true =>
          ∀ ytail : NonemptyTensorPowerType Y n,
            (marginalRight (P 0)).avg (fun y0 : Y => H (y0, ytail)) = 0) ∧
      ∀ y0 : Y,
        tensorPrefixFiberCenteredOn (fun i : ℕ => P (i + 1)) n active.2
          (fun ytail : NonemptyTensorPowerType Y n => H (y0, ytail))

/--
A one-coordinate Markov average in an external variable preserves masked
fiber-centering on the remaining tensor prefix.
-/
theorem tensorPrefixFiberCenteredOn_markovHead
    (Phead : FiniteProbabilityMass (X × Y))
    (hPhead : LeftFullSupport Phead)
    (Q : ℕ → FiniteProbabilityMass (X × Y)) :
    ∀ (n : ℕ) (active : NonemptyTensorPowerType Bool n)
      (H : Y × NonemptyTensorPowerType Y n → ℝ),
      (∀ y0 : Y,
        tensorPrefixFiberCenteredOn Q n active
          (fun ytail : NonemptyTensorPowerType Y n => H (y0, ytail))) →
      ∀ x0 : X,
        tensorPrefixFiberCenteredOn Q n active
          (fun ytail : NonemptyTensorPowerType Y n =>
            markovRightToLeft Phead (fun y0 : Y => H (y0, ytail)) x0)
  | 0, active, H, hcenter, x0 => by
      cases active
      · simp [tensorPrefixFiberCenteredOn]
      · simp [tensorPrefixFiberCenteredOn] at hcenter ⊢
        exact markovRightToLeft_head_fiberAvg_snd
          Phead (marginalRight (Q 0)) hPhead H hcenter x0
  | n + 1, active, H, hcenter, x0 => by
      constructor
      · cases hactive : active.1
        · trivial
        · have hhead :
            ∀ ytail : NonemptyTensorPowerType Y n,
              (marginalRight (Q 0)).avg
                (fun y1 : Y =>
                  markovRightToLeft Phead
                    (fun y0 : Y => H (y0, (y1, ytail))) x0)
                = 0 := by
            intro ytail
            exact markovRightToLeft_head_fiberAvg_snd
              Phead (marginalRight (Q 0)) hPhead
              (fun yz : Y × Y => H (yz.1, (yz.2, ytail)))
              (fun y0 : Y => by
                have hy0 := hcenter y0
                have hy0_head :
                    ∀ ytail : NonemptyTensorPowerType Y n,
                      (marginalRight (Q 0)).avg
                        (fun y1 : Y => H (y0, (y1, ytail))) = 0 := by
                  simpa [tensorPrefixFiberCenteredOn, hactive] using hy0.1
                exact hy0_head ytail)
              x0
          simpa [tensorPrefixFiberCenteredOn, hactive] using hhead
      · intro y1
        exact
          tensorPrefixFiberCenteredOn_markovHead
            Phead hPhead (fun i : ℕ => Q (i + 1)) n active.2
            (fun yz : Y × NonemptyTensorPowerType Y n =>
              H (yz.1, (y1, yz.2)))
            (fun y0 : Y => (hcenter y0).2 y1) x0

/--
Fiber-centering condition on the left endpoint, restricted to the coordinates
where the mask is `true`.
-/
def tensorPrefixFiberCenteredOnLeft
    (P : ℕ → FiniteProbabilityMass (X × Y)) :
    (n : ℕ) →
      NonemptyTensorPowerType Bool n →
        (NonemptyTensorPowerType X n → ℝ) → Prop
  | 0, false, _F => True
  | 0, true, F => (marginalLeft (P 0)).avg F = 0
  | n + 1, active, F =>
      (match active.1 with
       | false => True
       | true =>
          ∀ xtail : NonemptyTensorPowerType X n,
            (marginalLeft (P 0)).avg (fun x0 : X => F (x0, xtail)) = 0) ∧
      ∀ x0 : X,
        tensorPrefixFiberCenteredOnLeft (fun i : ℕ => P (i + 1)) n active.2
          (fun xtail : NonemptyTensorPowerType X n => F (x0, xtail))

/--
Masked finite-prefix component preservation from Mossel's Proposition 2.11.

If a right-endpoint observable has zero conditional mean on the coordinates selected by a mask,
then its tensor Markov image has the corresponding left-endpoint zero conditional means.
-/
theorem pairTensorPrefixMass_markovRightToLeft_fiberCenteredOn
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (hleft : ∀ i : ℕ, LeftFullSupport (P i)) :
    ∀ (n : ℕ) (active : NonemptyTensorPowerType Bool n)
      (H : NonemptyTensorPowerType Y n → ℝ),
      tensorPrefixFiberCenteredOn P n active H →
        tensorPrefixFiberCenteredOnLeft P n active
          (markovRightToLeft (pairTensorPrefixMass P n) H)
  | 0, active, H, hcenter => by
      cases active
      · simp [tensorPrefixFiberCenteredOnLeft]
      · simp [tensorPrefixFiberCenteredOn] at hcenter
        simp [tensorPrefixFiberCenteredOnLeft]
        exact marginalLeft_avg_markovRightToLeft_eq_zero (P 0) (hleft 0) hcenter
  | n + 1, active, H, hcenter => by
      let Ptail : ℕ → FiniteProbabilityMass (X × Y) := fun i : ℕ => P (i + 1)
      let TailMass : FiniteProbabilityMass
          (NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n) :=
        pairTensorPrefixMass Ptail n
      let K : X × NonemptyTensorPowerType Y n → ℝ :=
        fun xy : X × NonemptyTensorPowerType Y n =>
          markovRightToLeft (P 0) (fun y0 : Y => H (y0, xy.2)) xy.1
      have htail_left : LeftFullSupport TailMass :=
        leftFullSupport_pairTensorPrefixMass Ptail
          (fun i : ℕ => hleft (i + 1)) n
      have hmarkov :
          markovRightToLeft (pairTensorPrefixMass P (n + 1)) H =
            fun x : X × NonemptyTensorPowerType X n =>
              markovRightToLeft TailMass (fun ytail => K (x.1, ytail)) x.2 := by
        rw [pairTensorPrefixMass_markovRightToLeft_succ P hleft n H]
        rfl
      rw [hmarkov]
      constructor
      · cases hactive : active.1
        · trivial
        · have hright_head (ytail : NonemptyTensorPowerType Y n) :
              (marginalRight (P 0)).avg (fun y0 : Y => H (y0, ytail)) = 0 := by
            have hhead := hcenter.1
            rw [hactive] at hhead
            exact hhead ytail
          have hKmean (ytail : NonemptyTensorPowerType Y n) :
              (marginalLeft (P 0)).avg (fun x => K (x, ytail)) = 0 := by
            change (marginalLeft (P 0)).avg
              (markovRightToLeft (P 0) (fun y0 : Y => H (y0, ytail))) = 0
            exact marginalLeft_avg_markovRightToLeft_eq_zero (P 0) (hleft 0) (hright_head ytail)
          intro xtail
          exact avg_markovRightToLeft_fst_eq_zero (marginalLeft (P 0)) TailMass htail_left K
            hKmean xtail
      · intro x0
        have hKcenter :
            tensorPrefixFiberCenteredOn Ptail n active.2
              (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail)) := by
          exact tensorPrefixFiberCenteredOn_markovHead
            (P 0) (hleft 0) Ptail n active.2
            (fun y : Y × NonemptyTensorPowerType Y n => H (y.1, y.2))
            hcenter.2 x0
        have htail :=
          pairTensorPrefixMass_markovRightToLeft_fiberCenteredOn
            Ptail (fun i : ℕ => hleft (i + 1)) n active.2
            (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail)) hKcenter
        exact htail

/-- Unconditional one-coordinate `L²` contraction for `partialMarkovFst`. -/
theorem partialMarkovFst_secondMoment_le_unconditional
    {Z : Type*} [Fintype Z]
    (P : FiniteProbabilityMass (X × Y))
    (Qright : FiniteProbabilityMass Z)
    (hPleft : LeftFullSupport P)
    (H : Y × Z → ℝ) :
    ((marginalLeft P).prod Qright).secondMoment (partialMarkovFst P H)
      ≤
    ((marginalRight P).prod Qright).secondMoment H := by
  rw [partialMarkovFst_secondMoment_eq_avg]
  rw [productRight_secondMoment_eq_avg]
  exact Qright.avg_le_of_pointwise fun y₂ : Z =>
    marginalLeft_secondMoment_markovRightToLeft_le
      P hPleft (fun y₁ : Y => H (y₁, y₂))

/--
Masked finite-prefix Efron-Stein contraction from Mossel's Proposition 2.12: if the coordinate
pairs have maximal correlation at most `ρ i` and `H` is fiber-centered on the active
coordinates, then the tensor Markov image of `H` has second moment at most the product of
`ρ i ^ 2` over active coordinates times the second moment of `H`.
-/
theorem pairTensorPrefixMass_markovSecondMoment_fiberCenteredOn_le
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (hleft : ∀ i : ℕ, LeftFullSupport (P i))
    (ρ : ℕ → ℝ)
    (hP : ∀ i : ℕ, (P i).PairMaximalCorrelationAtMost (ρ i)) :
    ∀ (n : ℕ) (active : NonemptyTensorPowerType Bool n)
      (H : NonemptyTensorPowerType Y n → ℝ),
      tensorPrefixFiberCenteredOn P n active H →
        (marginalLeft (pairTensorPrefixMass P n)).secondMoment
            (markovRightToLeft (pairTensorPrefixMass P n) H)
          ≤
        tensorPrefixMaskRhoSqProduct ρ n active *
          (marginalRight (pairTensorPrefixMass P n)).secondMoment H
  | 0, active, H, hcenter => by
      cases active
      · simp [tensorPrefixMaskRhoSqProduct, tensorPrefixFiberCenteredOn] at hcenter ⊢
        exact marginalLeft_secondMoment_markovRightToLeft_le
          (P 0) (hleft 0) H
      · simp [tensorPrefixMaskRhoSqProduct, tensorPrefixFiberCenteredOn] at hcenter ⊢
        exact marginalLeft_secondMoment_markovRightToLeft_le_rho_sq
          (P 0) (hleft 0) (hP 0) H hcenter
  | n + 1, active, H, hcenter => by
      let Ptail : ℕ → FiniteProbabilityMass (X × Y) := fun i : ℕ => P (i + 1)
      let TailMass : FiniteProbabilityMass
          (NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n) :=
        pairTensorPrefixMass Ptail n
      let tailFactor : ℝ :=
        tensorPrefixMaskRhoSqProduct (fun i : ℕ => ρ (i + 1)) n active.2
      let headFactor : ℝ :=
        match active.1 with
        | false => 1
        | true => ρ 0 ^ (2 : ℕ)
      let K : X × NonemptyTensorPowerType Y n → ℝ :=
        fun xy : X × NonemptyTensorPowerType Y n =>
          markovRightToLeft (P 0) (fun y0 : Y => H (y0, xy.2)) xy.1
      have htail_left : LeftFullSupport TailMass :=
        leftFullSupport_pairTensorPrefixMass Ptail
          (fun i : ℕ => hleft (i + 1)) n
      have hmarkov :
          markovRightToLeft (pairTensorPrefixMass P (n + 1)) H =
            fun x : X × NonemptyTensorPowerType X n =>
              markovRightToLeft TailMass (fun ytail => K (x.1, ytail)) x.2 := by
        rw [pairTensorPrefixMass_markovRightToLeft_succ P hleft n H]
        rfl
      have hleft_eq :
          (marginalLeft (pairTensorPrefixMass P (n + 1))).secondMoment
              (markovRightToLeft (pairTensorPrefixMass P (n + 1)) H)
            =
          ((marginalLeft (P 0)).prod (marginalLeft TailMass)).secondMoment
              (fun x : X × NonemptyTensorPowerType X n =>
                markovRightToLeft TailMass (fun ytail => K (x.1, ytail)) x.2) := by
        rw [hmarkov]
        change
          (marginalLeft (pairTensorMass (P 0) TailMass)).secondMoment
              (fun x : X × NonemptyTensorPowerType X n =>
                markovRightToLeft TailMass (fun ytail => K (x.1, ytail)) x.2)
            =
          ((marginalLeft (P 0)).prod (marginalLeft TailMass)).secondMoment
              (fun x : X × NonemptyTensorPowerType X n =>
                markovRightToLeft TailMass (fun ytail => K (x.1, ytail)) x.2)
        unfold Probability.FiniteProbabilityMass.secondMoment
        rw [pairTensorMass_marginalLeft_avg]
      have hright_eq :
          (marginalRight (pairTensorPrefixMass P (n + 1))).secondMoment H
            =
          ((marginalRight (P 0)).prod (marginalRight TailMass)).secondMoment H := by
        change
          (marginalRight (pairTensorMass (P 0) TailMass)).secondMoment H
            =
          ((marginalRight (P 0)).prod (marginalRight TailMass)).secondMoment H
        unfold Probability.FiniteProbabilityMass.secondMoment
        rw [pairTensorMass_marginalRight_avg]
      have htail_point :
          ∀ x0 : X,
            (marginalLeft TailMass).secondMoment
                (markovRightToLeft TailMass (fun ytail => K (x0, ytail)))
              ≤
            tailFactor *
              (marginalRight TailMass).secondMoment (fun ytail => K (x0, ytail)) := by
        intro x0
        have hKcenter :
            tensorPrefixFiberCenteredOn Ptail n active.2
              (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail)) := by
          exact tensorPrefixFiberCenteredOn_markovHead
            (P 0) (hleft 0) Ptail n active.2
            (fun y : Y × NonemptyTensorPowerType Y n => H (y.1, y.2))
            hcenter.2 x0
        simpa [Ptail, TailMass, tailFactor] using
          pairTensorPrefixMass_markovSecondMoment_fiberCenteredOn_le
            Ptail (fun i : ℕ => hleft (i + 1))
            (fun i : ℕ => ρ (i + 1)) (fun i : ℕ => hP (i + 1))
            n active.2
            (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail)) hKcenter
      have htail_avg :
          ((marginalLeft (P 0)).prod (marginalLeft TailMass)).secondMoment
              (fun x : X × NonemptyTensorPowerType X n =>
                markovRightToLeft TailMass (fun ytail => K (x.1, ytail)) x.2)
            ≤
          tailFactor *
            ((marginalLeft (P 0)).prod (marginalRight TailMass)).secondMoment K := by
        have hleft_fubini :
            ((marginalLeft (P 0)).prod (marginalLeft TailMass)).secondMoment
                (fun x : X × NonemptyTensorPowerType X n =>
                  markovRightToLeft TailMass (fun ytail => K (x.1, ytail)) x.2)
              =
            (marginalLeft (P 0)).avg
              (fun x0 : X =>
                (marginalLeft TailMass).secondMoment
                  (fun xtail : NonemptyTensorPowerType X n =>
                    markovRightToLeft TailMass
                      (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail))
                      xtail)) := by
          unfold Probability.FiniteProbabilityMass.secondMoment
          exact Probability.FiniteProbabilityMass.prod_avg
            (marginalLeft (P 0)) (marginalLeft TailMass)
            (fun x0 : X => fun xtail : NonemptyTensorPowerType X n =>
              (markovRightToLeft TailMass
                (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail))
                xtail) ^ (2 : ℕ))
        have hright_fubini :
            ((marginalLeft (P 0)).prod (marginalRight TailMass)).secondMoment K
              =
            (marginalLeft (P 0)).avg
              (fun x0 : X =>
                (marginalRight TailMass).secondMoment
                  (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail))) := by
          unfold Probability.FiniteProbabilityMass.secondMoment
          exact Probability.FiniteProbabilityMass.prod_avg
            (marginalLeft (P 0)) (marginalRight TailMass)
            (fun x0 : X => fun ytail : NonemptyTensorPowerType Y n =>
              K (x0, ytail) ^ (2 : ℕ))
        calc
          ((marginalLeft (P 0)).prod (marginalLeft TailMass)).secondMoment
              (fun x : X × NonemptyTensorPowerType X n =>
                markovRightToLeft TailMass (fun ytail => K (x.1, ytail)) x.2)
              =
            (marginalLeft (P 0)).avg
              (fun x0 : X =>
                (marginalLeft TailMass).avg
                  (fun xtail : NonemptyTensorPowerType X n =>
                    (markovRightToLeft TailMass
                      (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail))
                      xtail) ^ (2 : ℕ))) := hleft_fubini
          _ ≤
            (marginalLeft (P 0)).avg
              (fun x0 : X =>
                tailFactor *
                  (marginalRight TailMass).avg
                    (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail) ^ (2 : ℕ))) := by
              exact (marginalLeft (P 0)).avg_le_of_pointwise htail_point
          _ =
            tailFactor *
              (marginalLeft (P 0)).avg
                (fun x0 : X =>
                  (marginalRight TailMass).avg
                    (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail) ^ (2 : ℕ))) := by
              unfold Probability.FiniteProbabilityMass.avg
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro x0 _hx0
              ring
          _ =
            tailFactor *
              ((marginalLeft (P 0)).prod (marginalRight TailMass)).secondMoment K := by
              rw [hright_fubini]
              rfl
      have hhead :
          ((marginalLeft (P 0)).prod (marginalRight TailMass)).secondMoment K
            ≤
          headFactor *
            ((marginalRight (P 0)).prod (marginalRight TailMass)).secondMoment H := by
        cases hactive : active.1
        · change
            ((marginalLeft (P 0)).prod (marginalRight TailMass)).secondMoment
                (partialMarkovFst (P 0) H)
              ≤
            headFactor *
              ((marginalRight (P 0)).prod (marginalRight TailMass)).secondMoment H
          simpa [headFactor, hactive] using
            partialMarkovFst_secondMoment_le_unconditional
              (P 0) (marginalRight TailMass) (hleft 0) H
        · have hhead_center :
              ∀ ytail : NonemptyTensorPowerType Y n,
                (marginalRight (P 0)).avg
                  (fun y0 : Y => H (y0, ytail)) = 0 := by
            simpa [tensorPrefixFiberCenteredOn, hactive] using hcenter.1
          change
            ((marginalLeft (P 0)).prod (marginalRight TailMass)).secondMoment
                (partialMarkovFst (P 0) H)
              ≤
            headFactor *
              ((marginalRight (P 0)).prod (marginalRight TailMass)).secondMoment H
          simpa [headFactor, hactive] using
            partialMarkovFst_secondMoment_le
              (P 0) (marginalRight TailMass) (hleft 0) (hP 0) H hhead_center
      have htailFactor_nonneg : 0 ≤ tailFactor := by
        exact tensorPrefixMaskRhoSqProduct_nonneg
          (fun i : ℕ => ρ (i + 1)) n active.2
      calc
        (marginalLeft (pairTensorPrefixMass P (n + 1))).secondMoment
            (markovRightToLeft (pairTensorPrefixMass P (n + 1)) H)
            =
          ((marginalLeft (P 0)).prod (marginalLeft TailMass)).secondMoment
              (fun x : X × NonemptyTensorPowerType X n =>
                markovRightToLeft TailMass (fun ytail => K (x.1, ytail)) x.2) := hleft_eq
        _ ≤
          tailFactor *
            ((marginalLeft (P 0)).prod (marginalRight TailMass)).secondMoment K := htail_avg
        _ ≤
          tailFactor *
            (headFactor *
              ((marginalRight (P 0)).prod (marginalRight TailMass)).secondMoment H) := by
            exact mul_le_mul_of_nonneg_left hhead htailFactor_nonneg
        _ =
          tensorPrefixMaskRhoSqProduct ρ (n + 1) active *
            (marginalRight (pairTensorPrefixMass P (n + 1))).secondMoment H := by
            rw [hright_eq]
            cases hactive : active.1
            · simp [tensorPrefixMaskRhoSqProduct, headFactor, tailFactor, hactive]
            · simp [tensorPrefixMaskRhoSqProduct, headFactor, tailFactor, hactive]
              ring

/--
`L²`-norm contraction from Mossel's Proposition 2.12.

This is the square-root form of `pairTensorPrefixMass_markovSecondMoment_fiberCenteredOn_le`:
active coordinates contribute a factor `ρ i`, while inactive coordinates contribute the factor
`1` of the Markov `L²` contraction.
-/
theorem pairTensorPrefixMass_markovL2Norm_fiberCenteredOn_le
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (hleft : ∀ i : ℕ, LeftFullSupport (P i))
    (ρ : ℕ → ℝ)
    (hρ_nonneg : ∀ i : ℕ, 0 ≤ ρ i)
    (hP : ∀ i : ℕ, (P i).PairMaximalCorrelationAtMost (ρ i))
    (n : ℕ) (active : NonemptyTensorPowerType Bool n)
    (H : NonemptyTensorPowerType Y n → ℝ)
    (hcenter : tensorPrefixFiberCenteredOn P n active H) :
    l2Norm (marginalLeft (pairTensorPrefixMass P n))
        (markovRightToLeft (pairTensorPrefixMass P n) H)
      ≤
    tensorPrefixMaskRhoProduct ρ n active *
      l2Norm (marginalRight (pairTensorPrefixMass P n)) H := by
  have hsecond :
      (marginalLeft (pairTensorPrefixMass P n)).secondMoment
          (markovRightToLeft (pairTensorPrefixMass P n) H)
        ≤
      tensorPrefixMaskRhoSqProduct ρ n active *
        (marginalRight (pairTensorPrefixMass P n)).secondMoment H :=
    pairTensorPrefixMass_markovSecondMoment_fiberCenteredOn_le
      P hleft ρ hP n active H hcenter
  have hfactor_nonneg :
      0 ≤ tensorPrefixMaskRhoProduct ρ n active :=
    tensorPrefixMaskRhoProduct_nonneg ρ hρ_nonneg n active
  have hfactor_sq :
      tensorPrefixMaskRhoSqProduct ρ n active =
        tensorPrefixMaskRhoProduct ρ n active ^ (2 : ℕ) :=
    tensorPrefixMaskRhoSqProduct_eq_sq ρ n active
  exact
    l2Norm_le_of_secondMoment_le_sq_mul
      (marginalLeft (pairTensorPrefixMass P n))
      (marginalRight (pairTensorPrefixMass P n))
      (markovRightToLeft (pairTensorPrefixMass P n) H) H
      hfactor_nonneg
      (by simpa [hfactor_sq] using hsecond)

end FiniteProbabilityMass

end

end Invariance.Mossel
