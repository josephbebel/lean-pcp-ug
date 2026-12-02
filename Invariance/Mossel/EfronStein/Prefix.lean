import Invariance.Mossel.Tensorization.MarkovPrefix

/-!
# Finite-prefix Efron-Stein top-component contraction

This file proves a finite-prefix form of Proposition 2.12 of Mossel, "Gaussian bounds for noise
correlation of functions". For an observable whose conditional mean is zero in every coordinate
of a nonempty tensor prefix, the tensor Markov operator contracts its second moment by the
product of the squared one-coordinate maximal-correlation bounds.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

/--
Top Efron-Stein component condition on a right-associated nonempty tensor
prefix: averaging over any one coordinate, with the other coordinates fixed,
gives zero.
-/
def tensorPrefixTopFiberCentered
    (P : ℕ → FiniteProbabilityMass (X × Y)) :
    (n : ℕ) → (NonemptyTensorPowerType Y n → ℝ) → Prop
  | 0, H => (marginalRight (P 0)).avg H = 0
  | n + 1, H =>
      (∀ ytail : NonemptyTensorPowerType Y n,
        (marginalRight (P 0)).avg (fun y0 : Y => H (y0, ytail)) = 0) ∧
      ∀ y0 : Y,
        tensorPrefixTopFiberCentered (fun i : ℕ => P (i + 1)) n
          (fun ytail : NonemptyTensorPowerType Y n => H (y0, ytail))

/--
A one-coordinate Markov average in an external variable preserves the top
fiber-centering condition on the remaining tensor prefix.
-/
theorem tensorPrefixTopFiberCentered_markovHead
    (Phead : FiniteProbabilityMass (X × Y))
    (hPhead : LeftFullSupport Phead)
    (Q : ℕ → FiniteProbabilityMass (X × Y)) :
    ∀ (n : ℕ) (H : Y × NonemptyTensorPowerType Y n → ℝ),
      (∀ y0 : Y,
        tensorPrefixTopFiberCentered Q n
          (fun ytail : NonemptyTensorPowerType Y n => H (y0, ytail))) →
      ∀ x0 : X,
        tensorPrefixTopFiberCentered Q n
          (fun ytail : NonemptyTensorPowerType Y n =>
            markovRightToLeft Phead (fun y0 : Y => H (y0, ytail)) x0)
  | 0, H, hcenter, x0 => by
      change
        (marginalRight (Q 0)).avg
            (fun ytail : Y => partialMarkovFst Phead H (x0, ytail)) =
          0
      exact
        partialMarkovFst_fiberAvg_snd
          Phead (marginalRight (Q 0)) hPhead H
          (fun y0 : Y => hcenter y0) x0
  | n + 1, H, hcenter, x0 => by
      constructor
      · intro ytail
        change
          (marginalRight (Q 0)).avg
              (fun y0 : Y =>
                partialMarkovFst Phead
                  (fun yz : Y × Y => H (yz.1, (yz.2, ytail))) (x0, y0)) =
            0
        exact
          partialMarkovFst_fiberAvg_snd
            Phead (marginalRight (Q 0)) hPhead
            (fun yz : Y × Y => H (yz.1, (yz.2, ytail)))
            (fun y0 : Y => (hcenter y0).1 ytail) x0
      · intro y1
        exact
          tensorPrefixTopFiberCentered_markovHead
            Phead hPhead (fun i : ℕ => Q (i + 1)) n
            (fun yz : Y × NonemptyTensorPowerType Y n =>
              H (yz.1, (y1, yz.2)))
            (fun y0 : Y => (hcenter y0).2 y1) x0

/--
Finite-prefix top-component contraction from Mossel's Proposition 2.12.

If every coordinate pair has maximal correlation at most `ρ i` and `H` is a top Efron-Stein
component, then applying the tensor Markov operator contracts the second moment by `∏ᵢ ρᵢ²`.
-/
theorem pairTensorPrefixMass_markovSecondMoment_topFiberCentered_le
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (hleft : ∀ i : ℕ, LeftFullSupport (P i))
    (ρ : ℕ → ℝ)
    (hP : ∀ i : ℕ, (P i).PairMaximalCorrelationAtMost (ρ i)) :
    ∀ (n : ℕ) (H : NonemptyTensorPowerType Y n → ℝ),
      tensorPrefixTopFiberCentered P n H →
        (marginalLeft (pairTensorPrefixMass P n)).secondMoment
            (markovRightToLeft (pairTensorPrefixMass P n) H)
          ≤
        nonemptyScalarPrefixProduct (fun i : ℕ => ρ i ^ (2 : ℕ)) n *
          (marginalRight (pairTensorPrefixMass P n)).secondMoment H
  | 0, H, hcenter => by
      exact marginalLeft_secondMoment_markovRightToLeft_le_rho_sq
        (P 0) (hleft 0) (hP 0) H hcenter
  | n + 1, H, hcenter => by
      let Ptail : ℕ → FiniteProbabilityMass (X × Y) := fun i : ℕ => P (i + 1)
      let TailMass : FiniteProbabilityMass
          (NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n) :=
        pairTensorPrefixMass Ptail n
      let tailFactor : ℝ :=
        nonemptyScalarPrefixProduct (fun i : ℕ => ρ (i + 1) ^ (2 : ℕ)) n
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
            tensorPrefixTopFiberCentered Ptail n
              (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail)) := by
          exact tensorPrefixTopFiberCentered_markovHead
            (P 0) (hleft 0) Ptail n
            (fun y : Y × NonemptyTensorPowerType Y n => H (y.1, y.2))
            hcenter.2 x0
        simpa [Ptail, TailMass, tailFactor] using
          pairTensorPrefixMass_markovSecondMoment_topFiberCentered_le
            Ptail (fun i : ℕ => hleft (i + 1))
            (fun i : ℕ => ρ (i + 1)) (fun i : ℕ => hP (i + 1))
            n (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail)) hKcenter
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
          ρ 0 ^ (2 : ℕ) *
            ((marginalRight (P 0)).prod (marginalRight TailMass)).secondMoment H := by
        exact partialMarkovFst_secondMoment_le
          (P 0) (marginalRight TailMass) (hleft 0) (hP 0) H hcenter.1
      have htailFactor_nonneg : 0 ≤ tailFactor := by
        exact nonemptyScalarPrefixProduct_nonneg
          (fun i : ℕ => ρ (i + 1) ^ (2 : ℕ))
          (fun i : ℕ => sq_nonneg (ρ (i + 1))) n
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
            (ρ 0 ^ (2 : ℕ) *
              ((marginalRight (P 0)).prod (marginalRight TailMass)).secondMoment H) := by
            exact mul_le_mul_of_nonneg_left hhead htailFactor_nonneg
        _ =
          nonemptyScalarPrefixProduct (fun i : ℕ => ρ i ^ (2 : ℕ)) (n + 1) *
            (marginalRight (pairTensorPrefixMass P (n + 1))).secondMoment H := by
            rw [hright_eq]
            simp [nonemptyScalarPrefixProduct, tailFactor]
            ring

end FiniteProbabilityMass

end

end Invariance.Mossel
