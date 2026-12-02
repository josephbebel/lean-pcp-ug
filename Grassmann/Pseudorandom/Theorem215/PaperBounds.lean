import Grassmann.Pseudorandom.Theorem215.Reindexing.K3StaticPairFubiniDisintegration

/-!
# Scalar form of the TR18-006 Lemma 7.2 bound

The analytic bound used in the proof of Lemma 7.2 of TR18-006, stated for an arbitrary finite
shared key and kept apart from the frequency-decomposition modules.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

/--
TR18-006 Lemma 7.2, scalar step.  Suppose `term1` is at most the average over a finite
shared key of `firstFactor key * E[psi key]`, each `firstFactor key` is bounded by the
Lemma 3.20 bound `lemma320FinalBound`, the average of `psi` is at most the second moment of
the Theorem 2.13 zoom-level table, and `η` bounds `‖F_{=i}‖₂²`.  Then `term1` is at most
`FourWiseScalar.termBound (7 i³) (termOneDim …) i ℓ η ε`.  The shared key may include the
physical prefix retained by the paper's translated-prefix argument.
-/
theorem FourCorrelation.termOneBound
    {Shared Right : Type*} [Fintype Shared] [Nonempty Shared]
    [Fintype Right] [Nonempty Right]
    {l : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) (term1 : ℝ) (firstFactor : Shared → ℝ)
    (psi : Shared → Right → ℝ)
    {eta eps : ℝ} {r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2
      d0Right psi7a delta1 phi5 phi6 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hfirstNonneg : ∀ key, 0 ≤ firstFactor key)
    (hpsiNonneg : ∀ key right, 0 ≤ psi key right)
    (hcollapse :
      term1 ≤ Probability.avg (fun key : Shared => firstFactor key * Probability.avg (psi key)))
    (hbase :
      ∀ key, firstFactor key ≤
        lemma320FinalBound idx.1
          (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock gammaBar
            sigma1 sigma2 d0Right psi7a delta1 phi5 phi6 * l) eps)
    (hpsiAvg :
      Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2)) :
    term1 ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock gammaBar
          sigma1 sigma2 d0Right psi7a delta1 phi5 phi6)
        idx.1 l eta eps := by
  apply Fourier.Section7.termOneBound_of_sharedProductReduction_theorem213
    (Left := Unit) (Shared := Shared) (Right := Right)
    (B := B) (hB := hB) (hBasis := hBasis) (idx := idx)
    (lam := fun (_ : Unit) key => firstFactor key) (psi := psi)
    (term1 := term1) (eta := eta) (eps := eps)
    (r13 := r13) (deltaTail := deltaTail) (omega1 := omega1)
    (omega2 := omega2) (v := vBlock) (gammaBar := gammaBar)
    (sigma1 := sigma1) (sigma2 := sigma2) (d0Right := d0Right)
    (psi7a := psi7a) (delta1 := delta1) (phi5 := phi5) (phi6 := phi6)
    heps hFourierEta (fun _ key => hfirstNonneg key) hpsiNonneg
  · refine hcollapse.trans_eq ?_
    symm
    calc
      Probability.avg (fun x : Shared × Unit × Right =>
          firstFactor x.1 * psi x.1 x.2.2) =
          Probability.avg (fun key : Shared =>
            Probability.avg (fun _ : Unit => firstFactor key) * Probability.avg (psi key)) :=
        MainTheorem.StaticDecomposition.sharedLeftRightProduct_avg_eq_shared_avg_mul_avg
          (fun (_ : Unit) key => firstFactor key) psi
      _ = Probability.avg (fun key : Shared => firstFactor key * Probability.avg (psi key)) := by
        apply congrArg Probability.avg
        funext key
        rw [Probability.avg_const]
  · exact max'_univ_image_le_of_forall_le _ _ _
      (fun key => by simpa [Probability.avg_const] using hbase key)
  · exact hpsiAvg

end Grassmann.Pseudorandom
