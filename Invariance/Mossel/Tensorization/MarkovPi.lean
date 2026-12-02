import Invariance.Mossel.Tensorization.Pi
import Invariance.Mossel.Tensorization.TwoFactor

/-!
# Dependent finite-product Markov operators

This file proves the dependent finite-product form of Mossel's
Proposition 2.4.  The coordinate endpoint spaces may vary
with `i : Fin (n + 1)`, and the Markov operator of the product correlated law
is the recursive tensor product of the one-coordinate Markov operators.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

universe u v u' v'

variable {X : Type u} {Y : Type v} {X' : Type u'} {Y' : Type v'}
variable [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']

/--
The finite Markov operator is natural under reindexing of the two endpoint spaces: for the law
reindexed by `eX × eY`, it is the original operator applied to `H ∘ eY`, evaluated at
`eX.symm x'`. Used in the proof of
`pairTensorPiMass_markovRightToLeft_eq_tensorPiMarkovRightToLeft`.
-/
theorem markovRightToLeft_reindexPairEquiv
    (P : FiniteProbabilityMass (X × Y))
    (eX : X ≃ X') (eY : Y ≃ Y') (H : Y' → ℝ) :
    markovRightToLeft (reindexEquiv (eX.prodCongr eY) P) H =
      fun x' : X' => markovRightToLeft P (fun y : Y => H (eY y)) (eX.symm x') := by
  funext x'
  unfold markovRightToLeft
  have hden :
      (marginalLeft (reindexEquiv (eX.prodCongr eY) P)).weight x' =
        (marginalLeft P).weight (eX.symm x') :=
    marginalLeft_reindexPairEquiv_weight P eX eY x'
  have hnum :
      (∑ y' : Y',
          (reindexEquiv (eX.prodCongr eY) P).weight (x', y') * H y')
        =
      ∑ y : Y, P.weight (eX.symm x', y) * H (eY y) := by
    unfold reindexEquiv
    simpa using
      (eY.sum_comp
        (fun y' : Y' => P.weight (eX.symm x', eY.symm y') * H y')).symm
  rw [hnum, hden]

universe u₁ v₁

/--
Recursive tensor product of one-coordinate right-to-left Markov operators on a
dependent nonempty finite product: it applies the operator of coordinate `0` to the first
variable of `H` and then, recursively, the tensor product of the remaining coordinates.
-/
def tensorPiMarkovRightToLeft :
    (n : ℕ) →
      (X : Fin (n + 1) → Type u₁) →
      (Y : Fin (n + 1) → Type v₁) →
      [∀ i, Fintype (X i)] →
      [∀ i, Fintype (Y i)] →
      (P : ∀ i, FiniteProbabilityMass (X i × Y i)) →
      (((i : Fin (n + 1)) → Y i) → ℝ) →
        ((i : Fin (n + 1)) → X i) → ℝ
  | 0, X, Y, _, _, P, H =>
      fun x => markovRightToLeft (P 0)
        (fun y : Y 0 => H ((piFinOneEquiv Y).symm y))
        ((piFinOneEquiv X) x)
  | n + 1, X, Y, _, _, P, H =>
      fun x =>
        tensorPiMarkovRightToLeft n
          (fun i : Fin (n + 1) => X i.succ)
          (fun i : Fin (n + 1) => Y i.succ)
          (fun i : Fin (n + 1) => P i.succ)
          (fun ytail : (i : Fin (n + 1)) → Y i.succ =>
            markovRightToLeft (P 0)
              (fun y0 : Y 0 => H ((piFinSuccEquiv Y).symm (y0, ytail)))
              ((piFinSuccEquiv X) x).1)
          ((piFinSuccEquiv X) x).2

/--
Dependent finite-product form of Mossel's Proposition 2.4: if every coordinate law has full
left support, the Markov operator associated to the product correlated law equals the recursive
tensor product of the coordinate Markov operators, for every observable `H`.
-/
theorem pairTensorPiMass_markovRightToLeft_eq_tensorPiMarkovRightToLeft :
    ∀ (n : ℕ)
      (X : Fin (n + 1) → Type u₁)
      (Y : Fin (n + 1) → Type v₁)
      [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
      (P : ∀ i, FiniteProbabilityMass (X i × Y i)),
      (∀ i, LeftFullSupport (P i)) →
      (H : ((i : Fin (n + 1)) → Y i) → ℝ) →
        markovRightToLeft (pairTensorPiMass n X Y P) H =
          tensorPiMarkovRightToLeft n X Y P H
  | 0, X, Y, _, _, P, _hleft, H => by
      change
        markovRightToLeft
            (reindexEquiv
              (((piFinOneEquiv X).symm).prodCongr ((piFinOneEquiv Y).symm))
              (P 0)) H
          =
        fun x => markovRightToLeft (P 0)
          (fun y : Y 0 => H ((piFinOneEquiv Y).symm y))
          ((piFinOneEquiv X) x)
      rw [markovRightToLeft_reindexPairEquiv]
      simp
  | n + 1, X, Y, _, _, P, hleft, H => by
      let Xtail : Fin (n + 1) → Type u₁ := fun i : Fin (n + 1) => X i.succ
      let Ytail : Fin (n + 1) → Type v₁ := fun i : Fin (n + 1) => Y i.succ
      let Ptail : ∀ i : Fin (n + 1), FiniteProbabilityMass (Xtail i × Ytail i) :=
        fun i : Fin (n + 1) => P i.succ
      let TailMass : FiniteProbabilityMass
          (((i : Fin (n + 1)) → Xtail i) × ((i : Fin (n + 1)) → Ytail i)) :=
        pairTensorPiMass n Xtail Ytail Ptail
      have htail_left : LeftFullSupport TailMass := by
        exact leftFullSupport_pairTensorPiMass n Xtail Ytail Ptail
          (fun i : Fin (n + 1) => hleft i.succ)
      change
        markovRightToLeft
            (reindexEquiv
              (((piFinSuccEquiv X).symm).prodCongr ((piFinSuccEquiv Y).symm))
              (pairTensorMass (P 0) TailMass)) H
          =
        tensorPiMarkovRightToLeft (n + 1) X Y P H
      rw [markovRightToLeft_reindexPairEquiv]
      funext x
      let K : ((i : Fin (n + 1)) → Ytail i) → ℝ :=
        fun ytail : (i : Fin (n + 1)) → Ytail i =>
          markovRightToLeft (P 0)
            (fun y0 : Y 0 => H ((piFinSuccEquiv Y).symm (y0, ytail)))
            ((piFinSuccEquiv X) x).1
      have htail_eq :
          markovRightToLeft TailMass K =
            tensorPiMarkovRightToLeft n Xtail Ytail Ptail K :=
        pairTensorPiMass_markovRightToLeft_eq_tensorPiMarkovRightToLeft
          n Xtail Ytail Ptail (fun i : Fin (n + 1) => hleft i.succ) K
      have hpair :=
        congrFun
          (pairTensorMass_markovRightToLeft_eq_partialMarkovSnd_partialMarkovFst
            (P 0) TailMass (hleft 0) htail_left
            (fun y : Y 0 × ((i : Fin (n + 1)) → Ytail i) =>
              H ((piFinSuccEquiv Y).symm y)))
          ((piFinSuccEquiv X) x)
      calc
        markovRightToLeft (pairTensorMass (P 0) TailMass)
            (fun y : Y 0 × ((i : Fin (n + 1)) → Ytail i) =>
              H ((piFinSuccEquiv Y).symm y))
            (((piFinSuccEquiv X).symm).symm x)
            =
          markovRightToLeft TailMass K ((piFinSuccEquiv X) x).2 := by
            simpa [K, partialMarkovSnd, partialMarkovFst] using hpair
        _ =
          tensorPiMarkovRightToLeft n Xtail Ytail Ptail K
            ((piFinSuccEquiv X) x).2 := by
            rw [htail_eq]
        _ =
          tensorPiMarkovRightToLeft (n + 1) X Y P H x := by
            rfl

end FiniteProbabilityMass

end

end Invariance.Mossel
