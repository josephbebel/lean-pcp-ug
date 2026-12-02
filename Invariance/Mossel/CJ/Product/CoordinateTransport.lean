import Invariance.Mossel.CJ.Product.Head
import Invariance.Mossel.TensorPrefix.Permutation
import Invariance.Mossel.CorrelatedSpaces.Reindex

/-!
# Transporting the product head-coordinate replacement step to an arbitrary coordinate

`Invariance.Mossel.CJ.Product.Head` proves the one-coordinate replacement step for a
coordinatewise product smoother `productSmooth ψ` when the replaced coordinate is the head of a
tensor prefix. This file transports that theorem through a finite coordinate permutation.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
Product-smoother version of
`abs_avg_truncSmoothApprox_tensorPrefixLowDegree_reindexedHead_twoMass_le_propBddEta3`.

This is the one-coordinate replacement step used for `truncProd` in the proof of Theorem 4.2 of
Mossel, *Gaussian bounds for noise correlation of functions*, transported from the head
coordinate to the original coordinate `π 0`. The scalar smoother `ψ` enters through the
`ScalarProductC3Bounds` derivative bounds used by
`abs_avg_productSmooth_tensorPrefixLowDegree_head_twoMass_le_propBddEta3_of_momentMatch`.
-/
theorem abs_avg_productSmooth_tensorPrefixLowDegree_reindexedHead_twoMass_le_propBddEta3
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (PR PS : FiniteProbabilityMass Ω)
    (Ptail : ℕ → FiniteProbabilityMass Ω)
    (ER0 : FiniteOrthonormalEnsemble PR m)
    (ES0 : FiniteOrthonormalEnsemble PS m)
    (Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m)
    (PorigR PorigS : ℕ → FiniteProbabilityMass Ω)
    (EorigR : ∀ t : ℕ, FiniteOrthonormalEnsemble (PorigR t) m)
    (EorigS : ∀ t : ℕ, FiniteOrthonormalEnsemble (PorigS t) m)
    (Hmatch : DegreeTwoMomentMatch PR PS ER0.basis ES0.basis)
    (hbasisR :
      ∀ i : Fin ((n + 1) + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
        (headConsEnsemble ER0 Etail i).basis a x =
          (EorigR (π i)).basis a x)
    (hbasisS :
      ∀ i : Fin ((n + 1) + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
        (headConsEnsemble ES0 Etail i).basis a x =
          (EorigS (π i)).basis a x)
    {ψ : ℝ → ℝ} {D₁ D₂ D₃ α : ℝ}
    (Hψ : ScalarProductC3Bounds ψ D₁ D₂ D₃)
    (hα0 : 0 < α)
    (hatomR0 : Invariance.MOO.nonzeroAtomMassAtLeast PR α)
    (hatomS0 : Invariance.MOO.nonzeroAtomMassAtLeast PS α)
    (hatomTail : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (Ptail t) α)
    (d : ℕ) :
    let probR := headConsProb PR Ptail
    let probS := headConsProb PS Ptail
    let eΩ := FiniteProbabilityMass.tensorPrefixPermEquiv
      (X := Ω) (n := n + 1) π
    |(FiniteProbabilityMass.reindexEquiv eΩ.symm
        (FiniteProbabilityMass.tensorPrefixMass probR (n + 1))).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          productSmooth ψ ((Q.lowDegreePart d).tensorPrefixEval PorigR EorigR x)) -
      (FiniteProbabilityMass.reindexEquiv eΩ.symm
        (FiniteProbabilityMass.tensorPrefixMass probS (n + 1))).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          productSmooth ψ ((Q.lowDegreePart d).tensorPrefixEval PorigS EorigS x))|
      ≤
    2 * (productLineThirdConstant D₁ D₂ D₃ / 6) * (k : ℝ) ^ (3 : ℕ) /
        (Invariance.MOO.propBddEta3 α) ^ (3 * d) *
      (Q.lowDegreeInfluence d (π 0) *
        Real.sqrt (Q.lowDegreeInfluence d (π 0))) := by
  intro probR probS eΩ
  let ER := headConsEnsemble ER0 Etail
  let ES := headConsEnsemble ES0 Etail
  have hhead :=
    (Q.permuteCoords π).abs_avg_productSmooth_tensorPrefixLowDegree_head_twoMass_le_propBddEta3_of_momentMatch
      PR PS Ptail ER0 ES0 Etail Hmatch Hψ hα0 hatomR0 hatomS0 hatomTail d
  have hR_transport :
      (FiniteProbabilityMass.reindexEquiv eΩ.symm
        (FiniteProbabilityMass.tensorPrefixMass probR (n + 1))).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          productSmooth ψ ((Q.lowDegreePart d).tensorPrefixEval PorigR EorigR x))
        =
      (FiniteProbabilityMass.tensorPrefixMass probR (n + 1)).avg
        (fun y : NonemptyTensorPowerType Ω (n + 1) =>
          productSmooth ψ
            (((Q.permuteCoords π).lowDegreePart d).tensorPrefixEval probR ER y)) := by
    rw [FiniteProbabilityMass.reindexEquiv_avg]
    refine congrArg (FiniteProbabilityMass.avg _) ?_
    funext y
    refine congrArg (productSmooth ψ) ?_
    have hlow :
        ((Q.permuteCoords π).lowDegreePart d).tensorPrefixEval probR ER y =
          ((Q.lowDegreePart d).permuteCoords π).tensorPrefixEval probR ER y := by
      rw [Q.lowDegreePart_permuteCoords π d]
    rw [hlow]
    let x : NonemptyTensorPowerType Ω (n + 1) := eΩ.symm y
    have hy : eΩ x = y := by
      dsimp [x]
      simp [eΩ]
    calc
      (Q.lowDegreePart d).tensorPrefixEval PorigR EorigR (eΩ.symm y)
          =
        (Q.lowDegreePart d).tensorPrefixEval PorigR EorigR x := by
          rfl
      _ =
        ((Q.lowDegreePart d).permuteCoords π).tensorPrefixEval probR ER (eΩ x) :=
          ((Q.lowDegreePart d).tensorPrefixEval_permuteCoords
            probR PorigR ER EorigR π hbasisR x).symm
      _ =
        ((Q.lowDegreePart d).permuteCoords π).tensorPrefixEval probR ER y := by
          rw [hy]
  have hS_transport :
      (FiniteProbabilityMass.reindexEquiv eΩ.symm
        (FiniteProbabilityMass.tensorPrefixMass probS (n + 1))).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          productSmooth ψ ((Q.lowDegreePart d).tensorPrefixEval PorigS EorigS x))
        =
      (FiniteProbabilityMass.tensorPrefixMass probS (n + 1)).avg
        (fun y : NonemptyTensorPowerType Ω (n + 1) =>
          productSmooth ψ
            (((Q.permuteCoords π).lowDegreePart d).tensorPrefixEval probS ES y)) := by
    rw [FiniteProbabilityMass.reindexEquiv_avg]
    refine congrArg (FiniteProbabilityMass.avg _) ?_
    funext y
    refine congrArg (productSmooth ψ) ?_
    have hlow :
        ((Q.permuteCoords π).lowDegreePart d).tensorPrefixEval probS ES y =
          ((Q.lowDegreePart d).permuteCoords π).tensorPrefixEval probS ES y := by
      rw [Q.lowDegreePart_permuteCoords π d]
    rw [hlow]
    let x : NonemptyTensorPowerType Ω (n + 1) := eΩ.symm y
    have hy : eΩ x = y := by
      dsimp [x]
      simp [eΩ]
    calc
      (Q.lowDegreePart d).tensorPrefixEval PorigS EorigS (eΩ.symm y)
          =
        (Q.lowDegreePart d).tensorPrefixEval PorigS EorigS x := by
          rfl
      _ =
        ((Q.lowDegreePart d).permuteCoords π).tensorPrefixEval probS ES (eΩ x) :=
          ((Q.lowDegreePart d).tensorPrefixEval_permuteCoords
            probS PorigS ES EorigS π hbasisS x).symm
      _ =
        ((Q.lowDegreePart d).permuteCoords π).tensorPrefixEval probS ES y := by
          rw [hy]
  rw [hR_transport, hS_transport]
  rw [Q.lowDegreeInfluence_permuteCoords π d 0] at hhead
  simpa [probR, probS, ER, ES, eΩ] using hhead

/--
Product-mass version of
`abs_avg_productSmooth_tensorPrefixLowDegree_reindexedHead_twoMass_le_propBddEta3`.
The original product laws are pulled back head products under the coordinate
permutation.
-/
theorem abs_avg_productSmooth_tensorPrefixLowDegree_permutedHeadProduct_twoMass_le_propBddEta3
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (PR PS : FiniteProbabilityMass Ω)
    (Ptail : ℕ → FiniteProbabilityMass Ω)
    (ER0 : FiniteOrthonormalEnsemble PR m)
    (ES0 : FiniteOrthonormalEnsemble PS m)
    (Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m)
    (EorigR : ∀ t : ℕ,
      FiniteOrthonormalEnsemble
        (FiniteProbabilityMass.tensorPrefixPermuteProb π
          (headConsProb PR Ptail) t) m)
    (EorigS : ∀ t : ℕ,
      FiniteOrthonormalEnsemble
        (FiniteProbabilityMass.tensorPrefixPermuteProb π
          (headConsProb PS Ptail) t) m)
    (Hmatch : DegreeTwoMomentMatch PR PS ER0.basis ES0.basis)
    (hbasisR :
      ∀ i : Fin ((n + 1) + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
        (headConsEnsemble ER0 Etail i).basis a x =
          (EorigR (π i)).basis a x)
    (hbasisS :
      ∀ i : Fin ((n + 1) + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
        (headConsEnsemble ES0 Etail i).basis a x =
          (EorigS (π i)).basis a x)
    {ψ : ℝ → ℝ} {D₁ D₂ D₃ α : ℝ}
    (Hψ : ScalarProductC3Bounds ψ D₁ D₂ D₃)
    (hα0 : 0 < α)
    (hatomR0 : Invariance.MOO.nonzeroAtomMassAtLeast PR α)
    (hatomS0 : Invariance.MOO.nonzeroAtomMassAtLeast PS α)
    (hatomTail : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (Ptail t) α)
    (d : ℕ) :
    let probR := headConsProb PR Ptail
    let probS := headConsProb PS Ptail
    |(FiniteProbabilityMass.tensorPrefixMass
        (FiniteProbabilityMass.tensorPrefixPermuteProb π probR) (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          productSmooth ψ
            ((Q.lowDegreePart d).tensorPrefixEval
              (FiniteProbabilityMass.tensorPrefixPermuteProb π probR) EorigR x)) -
      (FiniteProbabilityMass.tensorPrefixMass
        (FiniteProbabilityMass.tensorPrefixPermuteProb π probS) (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          productSmooth ψ
            ((Q.lowDegreePart d).tensorPrefixEval
              (FiniteProbabilityMass.tensorPrefixPermuteProb π probS) EorigS x))|
      ≤
    2 * (productLineThirdConstant D₁ D₂ D₃ / 6) * (k : ℝ) ^ (3 : ℕ) /
        (Invariance.MOO.propBddEta3 α) ^ (3 * d) *
      (Q.lowDegreeInfluence d (π 0) *
        Real.sqrt (Q.lowDegreeInfluence d (π 0))) := by
  intro probR probS
  have hbase :=
    Q.abs_avg_productSmooth_tensorPrefixLowDegree_reindexedHead_twoMass_le_propBddEta3
      π PR PS Ptail ER0 ES0 Etail
      (FiniteProbabilityMass.tensorPrefixPermuteProb π probR)
      (FiniteProbabilityMass.tensorPrefixPermuteProb π probS)
      EorigR EorigS Hmatch hbasisR hbasisS
      Hψ hα0 hatomR0 hatomS0 hatomTail d
  dsimp at hbase
  rw [FiniteProbabilityMass.reindex_tensorPrefixMass_perm_avg] at hbase
  rw [FiniteProbabilityMass.reindex_tensorPrefixMass_perm_avg] at hbase
  simpa [probR, probS] using hbase

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
