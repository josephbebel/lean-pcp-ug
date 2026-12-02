import Invariance.Mossel.Tensorization.TwoFactor

/-!
# Two-coordinate Efron-Stein components and Markov operators

This file proves the two-coordinate case of Propositions 2.11 and 2.12 of Mossel, "Gaussian
bounds for noise correlation of functions": for a product of two correlated spaces, the
right-to-left Markov operator sends the ANOVA (Efron-Stein) components of a right observable to
the corresponding left-side components, and contracts each nonconstant component. The general
finite-product statement is in `Invariance.Mossel.EfronStein.Mask` and
`Invariance.Mossel.EfronStein.Subset`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {X₁ Y₁ X₂ Y₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]

theorem markovRightToLeft_const_real
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (hleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    (c : ℝ) :
    markovRightToLeft P (fun _ : Y₁ => c) = fun _ : X₁ => c := by
  funext x
  unfold markovRightToLeft
  have hnum :
      (∑ y : Y₁, P.weight (x, y) * c) = (marginalLeft P).weight x * c := by
    unfold marginalLeft
    rw [Finset.sum_mul]
  rw [hnum]
  field_simp [hleft x]

/--
Two-coordinate Markov/Efron-Stein decomposition from Mossel's
Proposition 2.11.

For the right-side ANOVA decomposition
`H = mean + first main effect + second main effect + interaction`, the product
Markov operator maps the constant term to the same constant, maps the main
effects through the corresponding one-coordinate Markov operators, and maps
the interaction through the full product Markov operator.
-/
theorem pairTensorMass_markovRightToLeft_anova_decomposition
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hPleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    (hQleft : ∀ x : X₂, (marginalLeft Q).weight x ≠ 0)
    (H : Y₁ × Y₂ → ℝ) :
    markovRightToLeft (pairTensorMass P Q) H =
      fun x : X₁ × X₂ =>
        prodMean (marginalRight P) (marginalRight Q) H +
          markovRightToLeft P
            (prodMainFst (marginalRight P) (marginalRight Q) H) x.1 +
            markovRightToLeft Q
              (prodMainSnd (marginalRight P) (marginalRight Q) H) x.2 +
              markovRightToLeft (pairTensorMass P Q)
                (prodInteraction (marginalRight P) (marginalRight Q) H) x := by
  let R : FiniteProbabilityMass ((X₁ × X₂) × (Y₁ × Y₂)) := pairTensorMass P Q
  let Pr : FiniteProbabilityMass Y₁ := marginalRight P
  let Qr : FiniteProbabilityMass Y₂ := marginalRight Q
  let M : ℝ := prodMean Pr Qr H
  let A : Y₁ → ℝ := prodMainFst Pr Qr H
  let B : Y₂ → ℝ := prodMainSnd Pr Qr H
  let I : Y₁ × Y₂ → ℝ := prodInteraction Pr Qr H
  have hRleft :
      ∀ x : X₁ × X₂, (marginalLeft R).weight x ≠ 0 := by
    unfold R
    exact pairTensorMass_left_weight_ne P Q hPleft hQleft
  have hH_decomp :
      H = fun y : Y₁ × Y₂ => M + (A y.1 + (B y.2 + I y)) := by
    funext y
    unfold M A B I Pr Qr
    have h := prodAnova_decompose (marginalRight P) (marginalRight Q) H y
    rw [← h]
    ring
  have hconst :
      markovRightToLeft R (fun _ : Y₁ × Y₂ => M) =
        fun _ : X₁ × X₂ => M :=
    markovRightToLeft_const_real R hRleft M
  have hadd₁ :
      markovRightToLeft R
          (fun y : Y₁ × Y₂ => M + (A y.1 + (B y.2 + I y)))
        =
      fun x : X₁ × X₂ =>
        markovRightToLeft R (fun _ : Y₁ × Y₂ => M) x +
          markovRightToLeft R (fun y : Y₁ × Y₂ => A y.1 + (B y.2 + I y)) x :=
    markovRightToLeft_add R
      (fun _ : Y₁ × Y₂ => M)
      (fun y : Y₁ × Y₂ => A y.1 + (B y.2 + I y))
  have hadd₂ :
      markovRightToLeft R (fun y : Y₁ × Y₂ => A y.1 + (B y.2 + I y))
        =
      fun x : X₁ × X₂ =>
        markovRightToLeft R (fun y : Y₁ × Y₂ => A y.1) x +
          markovRightToLeft R (fun y : Y₁ × Y₂ => B y.2 + I y) x :=
    markovRightToLeft_add R
      (fun y : Y₁ × Y₂ => A y.1)
      (fun y : Y₁ × Y₂ => B y.2 + I y)
  have hadd₃ :
      markovRightToLeft R (fun y : Y₁ × Y₂ => B y.2 + I y)
        =
      fun x : X₁ × X₂ =>
        markovRightToLeft R (fun y : Y₁ × Y₂ => B y.2) x +
          markovRightToLeft R I x :=
    markovRightToLeft_add R (fun y : Y₁ × Y₂ => B y.2) I
  funext x
  calc
    markovRightToLeft (pairTensorMass P Q) H x
        =
      markovRightToLeft R
        (fun y : Y₁ × Y₂ => M + (A y.1 + (B y.2 + I y))) x := by
        unfold R
        rw [hH_decomp]
    _ =
      markovRightToLeft R (fun _ : Y₁ × Y₂ => M) x +
        markovRightToLeft R (fun y : Y₁ × Y₂ => A y.1 + (B y.2 + I y)) x := by
        rw [hadd₁]
    _ =
      M +
        (markovRightToLeft R (fun y : Y₁ × Y₂ => A y.1) x +
          (markovRightToLeft R (fun y : Y₁ × Y₂ => B y.2) x +
            markovRightToLeft R I x)) := by
        rw [hconst]
        rw [hadd₂]
        rw [hadd₃]
    _ =
      prodMean (marginalRight P) (marginalRight Q) H +
        markovRightToLeft P
          (prodMainFst (marginalRight P) (marginalRight Q) H) x.1 +
          markovRightToLeft Q
            (prodMainSnd (marginalRight P) (marginalRight Q) H) x.2 +
            markovRightToLeft (pairTensorMass P Q)
              (prodInteraction (marginalRight P) (marginalRight Q) H) x := by
        unfold R M A B I Pr Qr
        rw [pairTensorMass_markovRightToLeft_fst P Q hPleft hQleft]
        rw [pairTensorMass_markovRightToLeft_snd P Q hPleft hQleft]
        ring

/--
Two-coordinate squared-norm component contraction from Mossel's Proposition 2.12.

For the three nonconstant ANOVA components of a right observable, the product Markov operator
contracts the first main effect by `ρ`, the second main effect by `σ`, and the interaction by
`ρ * σ`. This is the two-coordinate case of the Efron-Stein contraction used for maximal
correlation of tensor products.
-/
theorem pairTensorMass_markovRightToLeft_nonconstant_anova_secondMoment_le
    (P : FiniteProbabilityMass (X₁ × Y₁))
    (Q : FiniteProbabilityMass (X₂ × Y₂))
    (hPleft : ∀ x : X₁, (marginalLeft P).weight x ≠ 0)
    (hQleft : ∀ x : X₂, (marginalLeft Q).weight x ≠ 0)
    {ρ σ : ℝ}
    (hP : P.PairMaximalCorrelationAtMost ρ)
    (hQ : Q.PairMaximalCorrelationAtMost σ)
    (H : Y₁ × Y₂ → ℝ) :
    let Pr : FiniteProbabilityMass Y₁ := marginalRight P
    let Qr : FiniteProbabilityMass Y₂ := marginalRight Q
    let R : FiniteProbabilityMass ((X₁ × X₂) × (Y₁ × Y₂)) := pairTensorMass P Q
    let A : Y₁ → ℝ := prodMainFst Pr Qr H
    let B : Y₂ → ℝ := prodMainSnd Pr Qr H
    let I : Y₁ × Y₂ → ℝ := prodInteraction Pr Qr H
    let TA : X₁ → ℝ := markovRightToLeft P A
    let TB : X₂ → ℝ := markovRightToLeft Q B
    let TI : X₁ × X₂ → ℝ := markovRightToLeft R I
    (marginalLeft R).secondMoment
        (fun x : X₁ × X₂ => TA x.1 + TB x.2 + TI x)
      ≤
    ρ ^ (2 : ℕ) * Pr.secondMoment A +
      σ ^ (2 : ℕ) * Qr.secondMoment B +
        (ρ * σ) ^ (2 : ℕ) * (marginalRight R).secondMoment I := by
  let Pr : FiniteProbabilityMass Y₁ := marginalRight P
  let Qr : FiniteProbabilityMass Y₂ := marginalRight Q
  let Pl : FiniteProbabilityMass X₁ := marginalLeft P
  let Ql : FiniteProbabilityMass X₂ := marginalLeft Q
  let R : FiniteProbabilityMass ((X₁ × X₂) × (Y₁ × Y₂)) := pairTensorMass P Q
  let A : Y₁ → ℝ := prodMainFst Pr Qr H
  let B : Y₂ → ℝ := prodMainSnd Pr Qr H
  let I : Y₁ × Y₂ → ℝ := prodInteraction Pr Qr H
  let TA : X₁ → ℝ := markovRightToLeft P A
  let TB : X₂ → ℝ := markovRightToLeft Q B
  let TI : X₁ × X₂ → ℝ := markovRightToLeft R I
  have hAcenter : Pr.avg A = 0 := by
    exact prodMainFst_avg Pr Qr H
  have hBcenter : Qr.avg B = 0 := by
    exact prodMainSnd_avg Pr Qr H
  have hI_fst : ∀ y₂ : Y₂, Pr.avg (fun y₁ : Y₁ => I (y₁, y₂)) = 0 := by
    intro y₂
    exact prodInteraction_fiberAvg_fst Pr Qr H y₂
  have hI_snd : ∀ y₁ : Y₁, Qr.avg (fun y₂ : Y₂ => I (y₁, y₂)) = 0 := by
    intro y₁
    exact prodInteraction_fiberAvg_snd Pr Qr H y₁
  have hTAcenter : Pl.avg TA = 0 := by
    change (marginalLeft P).avg (markovRightToLeft P A) = 0
    exact marginalLeft_avg_markovRightToLeft_eq_zero P hPleft
      (by simpa [Pr] using hAcenter)
  have hTBcenter : Ql.avg TB = 0 := by
    change (marginalLeft Q).avg (markovRightToLeft Q B) = 0
    exact marginalLeft_avg_markovRightToLeft_eq_zero Q hQleft
      (by simpa [Qr] using hBcenter)
  have hTIpartial :
      TI = partialMarkovSnd Q (partialMarkovFst P I) := by
    unfold TI R
    exact pairTensorMass_markovRightToLeft_eq_partialMarkovSnd_partialMarkovFst
      P Q hPleft hQleft I
  have hK_fst :
      ∀ y₂ : Y₂,
        Pl.avg (fun x₁ : X₁ => partialMarkovFst P I (x₁, y₂)) = 0 := by
    intro y₂
    unfold Pl
    rw [partialMarkovFst_fiberAvg_fst P hPleft I y₂]
    exact hI_fst y₂
  have hK_snd :
      ∀ x₁ : X₁,
        Qr.avg (fun y₂ : Y₂ => partialMarkovFst P I (x₁, y₂)) = 0 := by
    intro x₁
    exact partialMarkovFst_fiberAvg_snd P Qr hPleft I hI_snd x₁
  have hTI_snd :
      ∀ x₁ : X₁, Ql.avg (fun x₂ : X₂ => TI (x₁, x₂)) = 0 := by
    intro x₁
    rw [hTIpartial]
    unfold Ql
    rw [partialMarkovSnd_fiberAvg_snd Q hQleft (partialMarkovFst P I) x₁]
    exact hK_snd x₁
  have hTI_fst :
      ∀ x₂ : X₂, Pl.avg (fun x₁ : X₁ => TI (x₁, x₂)) = 0 := by
    intro x₂
    rw [hTIpartial]
    exact partialMarkovSnd_fiberAvg_fst Pl Q hQleft
      (partialMarkovFst P I) hK_fst x₂
  have hleft_eq :
      (marginalLeft R).secondMoment
          (fun x : X₁ × X₂ => TA x.1 + TB x.2 + TI x)
        =
      (Pl.prod Ql).secondMoment
          (fun x : X₁ × X₂ => TA x.1 + TB x.2 + TI x) := by
    unfold Probability.FiniteProbabilityMass.secondMoment Pl Ql R
    rw [pairTensorMass_marginalLeft_avg]
  have hdecomp :
      (Pl.prod Ql).secondMoment
          (fun x : X₁ × X₂ => TA x.1 + TB x.2 + TI x)
        =
      Pl.secondMoment TA + Ql.secondMoment TB + (Pl.prod Ql).secondMoment TI :=
    prod_secondMoment_fst_snd_interaction_of_fiberCentered
      Pl Ql TA TB TI hTAcenter hTBcenter hTI_snd hTI_fst
  have hA_le : Pl.secondMoment TA ≤ ρ ^ (2 : ℕ) * Pr.secondMoment A := by
    change
      (marginalLeft P).secondMoment (markovRightToLeft P A)
        ≤ ρ ^ (2 : ℕ) * (marginalRight P).secondMoment A
    exact marginalLeft_secondMoment_markovRightToLeft_le_rho_sq
      P hPleft hP A (by simpa [Pr] using hAcenter)
  have hB_le : Ql.secondMoment TB ≤ σ ^ (2 : ℕ) * Qr.secondMoment B := by
    change
      (marginalLeft Q).secondMoment (markovRightToLeft Q B)
        ≤ σ ^ (2 : ℕ) * (marginalRight Q).secondMoment B
    exact marginalLeft_secondMoment_markovRightToLeft_le_rho_sq
      Q hQleft hQ B (by simpa [Qr] using hBcenter)
  have hTI_left :
      (Pl.prod Ql).secondMoment TI = (marginalLeft R).secondMoment TI := by
    unfold Probability.FiniteProbabilityMass.secondMoment Pl Ql R
    rw [pairTensorMass_marginalLeft_avg]
  have hI_le :
      (Pl.prod Ql).secondMoment TI
        ≤ (ρ * σ) ^ (2 : ℕ) * (marginalRight R).secondMoment I := by
    rw [hTI_left]
    unfold TI R
    exact pairTensorMass_interaction_markovSecondMoment_le
      P Q hPleft hQleft hP hQ I hI_fst hI_snd
  change
    (marginalLeft R).secondMoment
        (fun x : X₁ × X₂ => TA x.1 + TB x.2 + TI x)
      ≤
    ρ ^ (2 : ℕ) * Pr.secondMoment A +
      σ ^ (2 : ℕ) * Qr.secondMoment B +
        (ρ * σ) ^ (2 : ℕ) * (marginalRight R).secondMoment I
  rw [hleft_eq, hdecomp]
  linarith

end FiniteProbabilityMass

end

end Invariance.Mossel
