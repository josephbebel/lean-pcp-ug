import Invariance.Mossel.Relaxed.CoordinateAveraging
import Invariance.Mossel.Multilinear.InactiveInfluence
import Invariance.Mossel.Multilinear.InactiveFullInfluence

/-!
# Influences after averaging an arbitrary coordinate

In the proof of the relaxed Majority Is Stablest (MIST) bound (Mossel's Proposition 1.15), a
selected coordinate is averaged out. That coordinate's influence and low-degree influence must
then vanish, and no other influence or low-degree influence may increase. This file proves these
facts for the coordinate average `tensorPrefixPermutedHeadAverage π`, which averages the
coordinate `π.symm 0` by permuting it to the head and averaging the head coordinate.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/--
Coefficient form of arbitrary-coordinate averaging: after reindexing by `π.symm`, the
coefficient model of the averaged function is the part of the reindexed coefficient model of
`f` that does not involve coordinate `0`.
-/
theorem prefixCoefficientModel_permutedHeadAverage_permuteCoords_eq_coordinateInactivePart
    (Pperm Porig : ℕ → FiniteProbabilityMass Ω)
    (Eperm : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pperm i) m)
    (Eorig : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Porig i) m)
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (hbasis :
      ∀ i : Fin ((n + 1) + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
        (Eperm i).ensemble.basis a x =
          (Eorig (π.symm i)).ensemble.basis a x)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    (prefixCoefficientModel Eorig (n + 1)
        (tensorPrefixPermutedHeadAverage π (Pperm 0) f)).permuteCoords π.symm
      =
    ((prefixCoefficientModel Eorig (n + 1) f).permuteCoords π.symm).coordinateInactivePart 0 := by
  let e := tensorPrefixPermEquiv (X := Ω) (n := n + 1) π
  let fπ : NonemptyTensorPowerType Ω (n + 1) → ℝ := fun x => f (e x)
  let hOrig : NonemptyTensorPowerType Ω (n + 1) → ℝ :=
    tensorPrefixPermutedHeadAverage π (Pperm 0) f
  let hPerm : NonemptyTensorPowerType Ω (n + 1) → ℝ :=
    tensorPrefixHeadAverage (Pperm 0) fπ
  have hfun :
      (fun x : NonemptyTensorPowerType Ω (n + 1) => hOrig (e x)) = hPerm := by
    funext x
    have hinv : e.symm (e x) = x := by
      exact e.left_inv x
    simp [hOrig, hPerm, tensorPrefixPermutedHeadAverage, fπ, e, hinv]
  have htransport :=
    prefixCoefficientModel_permutedEndpoint_eq_permuteCoords_symm
      Pperm Porig Eperm Eorig π hbasis hOrig
  rw [hfun] at htransport
  have hfπ :
      prefixCoefficientModel Eperm (n + 1) fπ =
        (prefixCoefficientModel Eorig (n + 1) f).permuteCoords π.symm := by
    simpa [fπ, e] using
      prefixCoefficientModel_permutedEndpoint_eq_permuteCoords_symm
        Pperm Porig Eperm Eorig π hbasis f
  calc
    (prefixCoefficientModel Eorig (n + 1) hOrig).permuteCoords π.symm
        = prefixCoefficientModel Eperm (n + 1) hPerm := htransport.symm
    _ =
      (prefixCoefficientModel Eperm (n + 1) fπ).coordinateInactivePart 0 :=
        prefixCoefficientModel_tensorPrefixHeadAverage Eperm fπ
    _ =
      ((prefixCoefficientModel Eorig (n + 1) f).permuteCoords π.symm).coordinateInactivePart 0 := by
        rw [hfπ]

/--
Averaging the coordinate `π.symm 0` kills its low-degree influence in the
original coordinate system.
-/
theorem lowDegreeInfluence_permutedHeadAverage_active_zero
    (Pperm Porig : ℕ → FiniteProbabilityMass Ω)
    (Eperm : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pperm i) m)
    (Eorig : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Porig i) m)
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (hbasis :
      ∀ i : Fin ((n + 1) + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
        (Eperm i).ensemble.basis a x =
          (Eorig (π.symm i)).ensemble.basis a x)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ) (d : ℕ) :
    (prefixCoefficientModel Eorig (n + 1)
        (tensorPrefixPermutedHeadAverage π (Pperm 0) f)).lowDegreeInfluence
          d (π.symm 0)
      = 0 := by
  let Qavg :=
    prefixCoefficientModel Eorig (n + 1)
      (tensorPrefixPermutedHeadAverage π (Pperm 0) f)
  let Q :=
    prefixCoefficientModel Eorig (n + 1) f
  have hmodel :
      Qavg.permuteCoords π.symm =
        (Q.permuteCoords π.symm).coordinateInactivePart 0 := by
    simpa [Qavg, Q] using
      prefixCoefficientModel_permutedHeadAverage_permuteCoords_eq_coordinateInactivePart
        Pperm Porig Eperm Eorig π hbasis f
  have hzero :
      (Qavg.permuteCoords π.symm).lowDegreeInfluence d 0 = 0 := by
    rw [hmodel]
    exact
      MultilinearCoefficientModel.coordinateInactivePart_lowDegreeInfluence_self
        (Q.permuteCoords π.symm) 0 d
  rw [Qavg.lowDegreeInfluence_permuteCoords π.symm d 0] at hzero
  simpa [Qavg] using hzero

/--
Arbitrary-coordinate averaging cannot increase any low-degree influence in the
original coordinate system.
-/
theorem lowDegreeInfluence_permutedHeadAverage_le
    (Pperm Porig : ℕ → FiniteProbabilityMass Ω)
    (Eperm : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pperm i) m)
    (Eorig : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Porig i) m)
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (hbasis :
      ∀ i : Fin ((n + 1) + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
        (Eperm i).ensemble.basis a x =
          (Eorig (π.symm i)).ensemble.basis a x)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (d : ℕ) (j : Fin ((n + 1) + 1)) :
    (prefixCoefficientModel Eorig (n + 1)
        (tensorPrefixPermutedHeadAverage π (Pperm 0) f)).lowDegreeInfluence d j
      ≤
    (prefixCoefficientModel Eorig (n + 1) f).lowDegreeInfluence d j := by
  let Qavg :=
    prefixCoefficientModel Eorig (n + 1)
      (tensorPrefixPermutedHeadAverage π (Pperm 0) f)
  let Q :=
    prefixCoefficientModel Eorig (n + 1) f
  have hmodel :
      Qavg.permuteCoords π.symm =
        (Q.permuteCoords π.symm).coordinateInactivePart 0 := by
    simpa [Qavg, Q] using
      prefixCoefficientModel_permutedHeadAverage_permuteCoords_eq_coordinateInactivePart
        Pperm Porig Eperm Eorig π hbasis f
  let k : Fin ((n + 1) + 1) := π j
  have hle_perm :
      (Qavg.permuteCoords π.symm).lowDegreeInfluence d k
        ≤
      (Q.permuteCoords π.symm).lowDegreeInfluence d k := by
    rw [hmodel]
    exact
      MultilinearCoefficientModel.coordinateInactivePart_lowDegreeInfluence_le
        (Q.permuteCoords π.symm) 0 k d
  have hleft :
      (Qavg.permuteCoords π.symm).lowDegreeInfluence d k =
        Qavg.lowDegreeInfluence d j := by
    rw [Qavg.lowDegreeInfluence_permuteCoords π.symm d k]
    simp [k]
  have hright :
      (Q.permuteCoords π.symm).lowDegreeInfluence d k =
        Q.lowDegreeInfluence d j := by
    rw [Q.lowDegreeInfluence_permuteCoords π.symm d k]
    simp [k]
  rw [hleft, hright] at hle_perm
  simpa [Qavg, Q] using hle_perm

/--
Averaging the coordinate `π.symm 0` kills its ordinary influence in the
original coordinate system.
-/
theorem influence_permutedHeadAverage_active_zero
    (Pperm Porig : ℕ → FiniteProbabilityMass Ω)
    (Eperm : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pperm i) m)
    (Eorig : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Porig i) m)
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (hbasis :
      ∀ i : Fin ((n + 1) + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
        (Eperm i).ensemble.basis a x =
          (Eorig (π.symm i)).ensemble.basis a x)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    (prefixCoefficientModel Eorig (n + 1)
        (tensorPrefixPermutedHeadAverage π (Pperm 0) f)).influence
          (π.symm 0)
      = 0 := by
  let Qavg :=
    prefixCoefficientModel Eorig (n + 1)
      (tensorPrefixPermutedHeadAverage π (Pperm 0) f)
  let Q :=
    prefixCoefficientModel Eorig (n + 1) f
  have hmodel :
      Qavg.permuteCoords π.symm =
        (Q.permuteCoords π.symm).coordinateInactivePart 0 := by
    simpa [Qavg, Q] using
      prefixCoefficientModel_permutedHeadAverage_permuteCoords_eq_coordinateInactivePart
        Pperm Porig Eperm Eorig π hbasis f
  have hzero :
      (Qavg.permuteCoords π.symm).influence 0 = 0 := by
    rw [hmodel]
    exact
      MultilinearCoefficientModel.coordinateInactivePart_influence_self
        (Q.permuteCoords π.symm) 0
  rw [Qavg.influence_permuteCoords π.symm 0] at hzero
  simpa [Qavg] using hzero

/--
Arbitrary-coordinate averaging cannot increase any ordinary influence in the
original coordinate system.
-/
theorem influence_permutedHeadAverage_le
    (Pperm Porig : ℕ → FiniteProbabilityMass Ω)
    (Eperm : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pperm i) m)
    (Eorig : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Porig i) m)
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (hbasis :
      ∀ i : Fin ((n + 1) + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
        (Eperm i).ensemble.basis a x =
          (Eorig (π.symm i)).ensemble.basis a x)
    (f : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (j : Fin ((n + 1) + 1)) :
    (prefixCoefficientModel Eorig (n + 1)
        (tensorPrefixPermutedHeadAverage π (Pperm 0) f)).influence j
      ≤
    (prefixCoefficientModel Eorig (n + 1) f).influence j := by
  let Qavg :=
    prefixCoefficientModel Eorig (n + 1)
      (tensorPrefixPermutedHeadAverage π (Pperm 0) f)
  let Q :=
    prefixCoefficientModel Eorig (n + 1) f
  have hmodel :
      Qavg.permuteCoords π.symm =
        (Q.permuteCoords π.symm).coordinateInactivePart 0 := by
    simpa [Qavg, Q] using
      prefixCoefficientModel_permutedHeadAverage_permuteCoords_eq_coordinateInactivePart
        Pperm Porig Eperm Eorig π hbasis f
  let k : Fin ((n + 1) + 1) := π j
  have hle_perm :
      (Qavg.permuteCoords π.symm).influence k
        ≤
      (Q.permuteCoords π.symm).influence k := by
    rw [hmodel]
    exact
      MultilinearCoefficientModel.coordinateInactivePart_influence_le
        (Q.permuteCoords π.symm) 0 k
  have hleft :
      (Qavg.permuteCoords π.symm).influence k =
        Qavg.influence j := by
    rw [Qavg.influence_permuteCoords π.symm k]
    simp [k]
  have hright :
      (Q.permuteCoords π.symm).influence k =
        Q.influence j := by
    rw [Q.influence_permuteCoords π.symm k]
    simp [k]
  rw [hleft, hright] at hle_perm
  simpa [Qavg, Q] using hle_perm

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
