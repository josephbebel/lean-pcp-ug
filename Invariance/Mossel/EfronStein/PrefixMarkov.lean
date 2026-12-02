import Invariance.Mossel.EfronStein.Prefix

/-!
# Finite-prefix Efron-Stein component preservation

This file proves the top-component finite-prefix form of Proposition 2.11 of Mossel, "Gaussian
bounds for noise correlation of functions": tensor Markov operators preserve the
fiber-centering conditions that define the top Efron-Stein component.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

/--
Top Efron-Stein component condition on the left endpoint of a nonempty tensor
prefix.
-/
def tensorPrefixTopFiberCenteredLeft
    (P : ℕ → FiniteProbabilityMass (X × Y)) :
    (n : ℕ) → (NonemptyTensorPowerType X n → ℝ) → Prop
  | 0, F => (marginalLeft (P 0)).avg F = 0
  | n + 1, F =>
      (∀ xtail : NonemptyTensorPowerType X n,
        (marginalLeft (P 0)).avg (fun x0 : X => F (x0, xtail)) = 0) ∧
      ∀ x0 : X,
        tensorPrefixTopFiberCenteredLeft (fun i : ℕ => P (i + 1)) n
          (fun xtail : NonemptyTensorPowerType X n => F (x0, xtail))

theorem markovRightToLeft_zero
    (P : FiniteProbabilityMass (X × Y))
    (x : X) :
    markovRightToLeft P (fun _ : Y => (0 : ℝ)) x = 0 := by
  unfold markovRightToLeft
  simp

/-- Averaging a tail Markov projection preserves zero mean in the first coordinate. -/
theorem avg_markovRightToLeft_fst_eq_zero {S T : Type*} [Fintype S] [Fintype T]
    (Pleft : FiniteProbabilityMass X) (Q : FiniteProbabilityMass (S × T))
    (hQ : ∀ s : S, (marginalLeft Q).weight s ≠ 0)
    (K : X × T → ℝ) (hK : ∀ t : T, Pleft.avg (fun x => K (x,t)) = 0) (s : S) :
    Pleft.avg (fun x => markovRightToLeft Q (fun t => K (x,t)) s) = 0 := by
  change Pleft.avg (fun x => partialMarkovSnd Q K (x,s)) = 0
  rw [partialMarkovSnd_fiberAvg_fst_eq_markov Pleft Q hQ K s, funext hK]
  exact markovRightToLeft_zero Q s

/--
Top-component preservation from Mossel's Proposition 2.11.

If `H` has zero conditional mean in every right coordinate of a tensor prefix, then `T H` has
zero conditional mean in every corresponding left coordinate.
-/
theorem pairTensorPrefixMass_markovRightToLeft_topFiberCentered
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (hleft : ∀ i : ℕ, LeftFullSupport (P i)) :
    ∀ (n : ℕ) (H : NonemptyTensorPowerType Y n → ℝ),
      tensorPrefixTopFiberCentered P n H →
        tensorPrefixTopFiberCenteredLeft P n
          (markovRightToLeft (pairTensorPrefixMass P n) H)
  | 0, H, hcenter => by
      unfold tensorPrefixTopFiberCenteredLeft
      exact marginalLeft_avg_markovRightToLeft_eq_zero (P 0) (hleft 0) hcenter
  | n + 1, H, hcenter => by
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
      · intro xtail
        have hKmean (ytail : NonemptyTensorPowerType Y n) :
            (marginalLeft (P 0)).avg (fun x => K (x, ytail)) = 0 := by
          have hhead :
              (marginalRight (P 0)).avg (fun y0 : Y => H (y0, ytail)) = 0 :=
            hcenter.1 ytail
          change (marginalLeft (P 0)).avg
            (markovRightToLeft (P 0) (fun y0 : Y => H (y0, ytail))) = 0
          exact marginalLeft_avg_markovRightToLeft_eq_zero (P 0) (hleft 0) hhead
        exact avg_markovRightToLeft_fst_eq_zero (marginalLeft (P 0)) TailMass htail_left K
          hKmean xtail
      · intro x0
        have hKcenter :
            tensorPrefixTopFiberCentered Ptail n
              (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail)) := by
          exact tensorPrefixTopFiberCentered_markovHead
            (P 0) (hleft 0) Ptail n
            (fun y : Y × NonemptyTensorPowerType Y n => H (y.1, y.2))
            hcenter.2 x0
        have htail :=
          pairTensorPrefixMass_markovRightToLeft_topFiberCentered
            Ptail (fun i : ℕ => hleft (i + 1)) n
            (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail)) hKcenter
        exact htail

end FiniteProbabilityMass

end

end Invariance.Mossel
