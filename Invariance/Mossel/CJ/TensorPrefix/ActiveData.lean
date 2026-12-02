import Invariance.Mossel.CJ.TwoMass
import Invariance.Mossel.CJ.CoordinateMoments
import Invariance.Mossel.Hypercontractivity.BonamiPrefix

/-!
# Taylor data for tensor-prefix coordinate increments

This file instantiates the one-coordinate replacement data `CJCoordinateTwoMassRawTaylorData` and
`CJCoordinateTwoMassTaylorData` with the coefficient-model increments of the proof of Theorem 4.1
of Mossel, *Gaussian bounds for noise correlation of functions* (the invariance principle,
called CJ in Lean names). For a vector multilinear coefficient model, the coordinate-active part
has mean zero and componentwise second moment bounded by the vector influence.

The remaining inputs, the Taylor remainder estimates and the cancellation of the low-degree
Taylor terms, stay as explicit hypotheses of the constructions.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {ΩR ΩS ι : Type*} [Fintype ΩR] [Fintype ΩS] [Fintype ι]
variable {m n k : ℕ}

/--
The coordinate-active increment of component `j` at coordinate `i`,
evaluated on a tensor-prefix product space.
-/
def tensorPrefixCoordinateActiveIncrement
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass ΩR)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (P t) m)
    (i : Fin (n + 1)) (j : Fin k) :
    NonemptyTensorPowerType ΩR n → ℝ :=
  ((Q.coord j).coordinateActivePart i).tensorPrefixEval P E

/--
One-coordinate replacement data (`CJCoordinateTwoMassRawTaylorData`) for the coordinate-active
tensor-prefix increments at coordinate `i`.

This is the coefficient part of the proof of Theorem 4.1 of Mossel: the active increments are
centered and have second moment at most the coordinate influence. The caller supplies the Taylor
remainder bounds and the equality of the low Taylor sums.
-/
def cjTwoMassRawTaylorData_tensorPrefixCoordinateActive
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ t : ℕ, FiniteOrthonormalEnsemble (PR t) m)
    (ES : ∀ t : ℕ, FiniteOrthonormalEnsemble (PS t) m)
    (i : Fin (n + 1))
    {d : ℕ} {B Et Es : ℝ}
    (lowR lowS : ι → ℝ)
    (hlow : ∀ a : ι, lowR a = lowS a)
    (hR_taylor :
      |Et - ∑ a : ι, lowR a| ≤
        B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              |Q.tensorPrefixCoordinateActiveIncrement PR ER i a x *
                Q.tensorPrefixCoordinateActiveIncrement PR ER i b x *
                Q.tensorPrefixCoordinateActiveIncrement PR ER i c x|)))
    (hS_taylor :
      |Es - ∑ a : ι, lowS a| ≤
        B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              |Q.tensorPrefixCoordinateActiveIncrement PS ES i a x *
                Q.tensorPrefixCoordinateActiveIncrement PS ES i b x *
                Q.tensorPrefixCoordinateActiveIncrement PS ES i c x|))) :
    CJCoordinateTwoMassRawTaylorData
      (ΩR := NonemptyTensorPowerType ΩR n)
      (ΩS := NonemptyTensorPowerType ΩS n)
      (ι := ι)
      (FiniteProbabilityMass.tensorPrefixMass PR n)
      (FiniteProbabilityMass.tensorPrefixMass PS n)
      k d B (Q.influence i) Et Es where
  R := fun j => Q.tensorPrefixCoordinateActiveIncrement PR ER i j
  S := fun j => Q.tensorPrefixCoordinateActiveIncrement PS ES i j
  lowR := lowR
  lowS := lowS
  low_match := hlow
  R_taylor := hR_taylor
  S_taylor := hS_taylor
  R_mean := by
    intro j
    exact MultilinearCoefficientModel.avg_tensorPrefixEval_coordinateActivePart
      (Q.coord j) PR ER i
  S_mean := by
    intro j
    exact MultilinearCoefficientModel.avg_tensorPrefixEval_coordinateActivePart
      (Q.coord j) PS ES i
  R_second := by
    intro j
    exact Q.secondMoment_tensorPrefixEval_coord_coordinateActivePart_le_influence
      PR ER j i
  S_second := by
    intro j
    exact Q.secondMoment_tensorPrefixEval_coord_coordinateActivePart_le_influence
      PS ES j i

/--
The `L^3/L^2` hypercontractive estimate for a coordinate-active tensor-prefix increment, from the
finite-prefix form of Proposition 3.15 of Mossel for a fixed alphabet (rather than an atom bound
on the whole tensor product).
-/
theorem tensorPrefixCoordinateActiveIncrement_l3_l2_propBddEta3
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (P : ℕ → FiniteProbabilityMass ΩR)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (P t) m)
    {α : ℝ} (hα0 : 0 < α)
    (hatom : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (P t) α)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d)
    (i : Fin (n + 1)) (j : Fin k) :
    ((FiniteProbabilityMass.tensorPrefixMass P n).thirdAbsMoment
        (Q.tensorPrefixCoordinateActiveIncrement P E i j)) ^ (1 / 3 : ℝ)
      ≤
    (1 / (Invariance.MOO.propBddEta3 α) ^ d) *
      Real.sqrt
        ((FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
          (Q.tensorPrefixCoordinateActiveIncrement P E i j)) := by
  let A : MultilinearCoefficientModel (n + 1) m :=
    (Q.coord j).coordinateActivePart i
  have hsuppA : A.supportedDegreeLE d := by
    exact (Q.coord j).coordinateActivePart_supportedDegreeLE i (hsupp j)
  have hbase :=
    A.lpNormReal_three_tensorPrefixEval_le_propBddEta3_inv_pow_mul_l2
      P E hα0 hatom hsuppA
  have hL3 :
      Invariance.MOO.lpNormReal
          (FiniteProbabilityMass.tensorPrefixMass P n) 3
          (Q.tensorPrefixCoordinateActiveIncrement P E i j)
        =
      ((FiniteProbabilityMass.tensorPrefixMass P n).thirdAbsMoment
          (Q.tensorPrefixCoordinateActiveIncrement P E i j)) ^ (1 / 3 : ℝ) := by
    unfold Invariance.MOO.lpNormReal
      Invariance.MOO.lpMomentReal
      FiniteProbabilityMass.thirdAbsMoment
    congr 1
    · refine congrArg (FiniteProbabilityMass.avg _) ?_
      funext x
      norm_num
    · norm_num
  have hL2 :
      Invariance.MOO.lpNormReal
          (FiniteProbabilityMass.tensorPrefixMass P n) 2
          (Q.tensorPrefixCoordinateActiveIncrement P E i j)
        =
      Real.sqrt
        ((FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
          (Q.tensorPrefixCoordinateActiveIncrement P E i j)) := by
    simp [Invariance.MOO.l2Norm]
  have hη0 : 0 < Invariance.MOO.propBddEta3 α :=
    Invariance.MOO.propBddEta3_pos hα0
  calc
    ((FiniteProbabilityMass.tensorPrefixMass P n).thirdAbsMoment
        (Q.tensorPrefixCoordinateActiveIncrement P E i j)) ^ (1 / 3 : ℝ)
        =
      Invariance.MOO.lpNormReal
          (FiniteProbabilityMass.tensorPrefixMass P n) 3
          (Q.tensorPrefixCoordinateActiveIncrement P E i j) := hL3.symm
    _ =
      Invariance.MOO.lpNormReal
          (FiniteProbabilityMass.tensorPrefixMass P n) 3
          (A.tensorPrefixEval P E) := by
        rfl
    _ ≤
      (Invariance.MOO.propBddEta3 α)⁻¹ ^ d *
        Invariance.MOO.lpNormReal
          (FiniteProbabilityMass.tensorPrefixMass P n) 2
          (A.tensorPrefixEval P E) := hbase
    _ =
      (1 / (Invariance.MOO.propBddEta3 α) ^ d) *
        Real.sqrt
          ((FiniteProbabilityMass.tensorPrefixMass P n).secondMoment
            (Q.tensorPrefixCoordinateActiveIncrement P E i j)) := by
        rw [show
          Invariance.MOO.lpNormReal
              (FiniteProbabilityMass.tensorPrefixMass P n) 2
              (A.tensorPrefixEval P E)
            =
          Invariance.MOO.lpNormReal
              (FiniteProbabilityMass.tensorPrefixMass P n) 2
              (Q.tensorPrefixCoordinateActiveIncrement P E i j) by
          rfl]
        rw [hL2]
        rw [one_div, inv_pow]

/--
One-coordinate replacement data (`CJCoordinateTwoMassTaylorData`) for coordinate-active
tensor-prefix increments, with the `L^3/L^2` fields supplied by fixed-alphabet tensor-prefix
hypercontractivity.
-/
def cjTwoMassTaylorData_tensorPrefixCoordinateActive_propBddEta3
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ t : ℕ, FiniteOrthonormalEnsemble (PR t) m)
    (ES : ∀ t : ℕ, FiniteOrthonormalEnsemble (PS t) m)
    {α : ℝ} (hα0 : 0 < α)
    (hatomR : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR t) α)
    (hatomS : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS t) α)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d)
    (i : Fin (n + 1))
    {B Et Es : ℝ}
    (lowR lowS : ι → ℝ)
    (hlow : ∀ a : ι, lowR a = lowS a)
    (hR_taylor :
      |Et - ∑ a : ι, lowR a| ≤
        B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              |Q.tensorPrefixCoordinateActiveIncrement PR ER i a x *
                Q.tensorPrefixCoordinateActiveIncrement PR ER i b x *
                Q.tensorPrefixCoordinateActiveIncrement PR ER i c x|)))
    (hS_taylor :
      |Es - ∑ a : ι, lowS a| ≤
        B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              |Q.tensorPrefixCoordinateActiveIncrement PS ES i a x *
                Q.tensorPrefixCoordinateActiveIncrement PS ES i b x *
                Q.tensorPrefixCoordinateActiveIncrement PS ES i c x|))) :
    CJCoordinateTwoMassTaylorData
      (ΩR := NonemptyTensorPowerType ΩR n)
      (ΩS := NonemptyTensorPowerType ΩS n)
      (ι := ι)
      (FiniteProbabilityMass.tensorPrefixMass PR n)
      (FiniteProbabilityMass.tensorPrefixMass PS n)
      k d B (Invariance.MOO.propBddEta3 α)
      (Q.influence i) Et Es where
  R := fun j => Q.tensorPrefixCoordinateActiveIncrement PR ER i j
  S := fun j => Q.tensorPrefixCoordinateActiveIncrement PS ES i j
  lowR := lowR
  lowS := lowS
  low_match := hlow
  R_taylor := hR_taylor
  S_taylor := hS_taylor
  R_l3_l2 := by
    intro j
    exact Q.tensorPrefixCoordinateActiveIncrement_l3_l2_propBddEta3
      PR ER hα0 hatomR hsupp i j
  S_l3_l2 := by
    intro j
    exact Q.tensorPrefixCoordinateActiveIncrement_l3_l2_propBddEta3
      PS ES hα0 hatomS hsupp i j
  R_second := by
    intro j
    exact Q.secondMoment_tensorPrefixEval_coord_coordinateActivePart_le_influence
      PR ER j i
  S_second := by
    intro j
    exact Q.secondMoment_tensorPrefixEval_coord_coordinateActivePart_le_influence
      PS ES j i

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
