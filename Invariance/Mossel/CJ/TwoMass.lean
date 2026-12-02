import Invariance.Mossel.Hypercontractivity.PropBdd

/-!
# Two-mass Lindeberg estimate for the invariance principle

The proof of Theorem 4.1 of Mossel, *Gaussian bounds for noise correlation of functions* (the
invariance principle, called CJ in Lean names), is two-sided: the Taylor expansion for the `X`
side is integrated against the source one-coordinate law, while the `Y` side is integrated
against the target one-coordinate law.

This file proves the corresponding two-mass one-coordinate estimate and the summation over the
hybrid chain, so the per-coordinate Taylor data need not couple the source and target increments
on a single finite probability space.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {ΩR ΩS ι : Type*} [Fintype ΩR] [Fintype ΩS] [Fintype ι]

/--
Two-mass one-coordinate Taylor error estimate after hypercontractive
third-moment bounds have been applied separately on the source and target
spaces.
-/
theorem cjOneCoordinateTaylorError_le_hypercontractive_twoMass
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    {k : ℕ}
    (R : Fin k → ΩR → ℝ) (S : Fin k → ΩS → ℝ)
    {error B K I : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hI : 0 ≤ I)
    (hTaylor :
      error ≤ B *
        ((∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
            PR.avg (fun ω : ΩR => |R a ω * R b ω * R c ω|)) +
          (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
            PS.avg (fun ω : ΩS => |S a ω * S b ω * S c ω|))))
    (hR_l3_l2 : ∀ j : Fin k,
      (PR.thirdAbsMoment (R j)) ^ (1 / 3 : ℝ) ≤
        K * Real.sqrt (PR.secondMoment (R j)))
    (hS_l3_l2 : ∀ j : Fin k,
      (PS.thirdAbsMoment (S j)) ^ (1 / 3 : ℝ) ≤
        K * Real.sqrt (PS.secondMoment (S j)))
    (hR_second : ∀ j : Fin k, PR.secondMoment (R j) ≤ I)
    (hS_second : ∀ j : Fin k, PS.secondMoment (S j) ≤ I) :
    error ≤
      2 * B * (k : ℝ) ^ (3 : ℕ) * K ^ (3 : ℕ) *
        (I * Real.sqrt I) := by
  have hR :=
    sum_orderedTriple_avg_abs_le_commonSecondMoment
      PR R hK hR_l3_l2 hR_second
  have hS :=
    sum_orderedTriple_avg_abs_le_commonSecondMoment
      PS S hK hS_l3_l2 hS_second
  have hsum :
      (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
            PR.avg (fun ω : ΩR => |R a ω * R b ω * R c ω|)) +
          (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
            PS.avg (fun ω : ΩS => |S a ω * S b ω * S c ω|))
        ≤
      ((k : ℝ) ^ (3 : ℕ) *
          (K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I)) +
        ((k : ℝ) ^ (3 : ℕ) *
          (K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I)) := by
    exact add_le_add hR hS
  calc
    error
        ≤ B *
          ((∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
              PR.avg (fun ω : ΩR => |R a ω * R b ω * R c ω|)) +
            (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
              PS.avg (fun ω : ΩS => |S a ω * S b ω * S c ω|))) := hTaylor
    _ ≤ B *
        (((k : ℝ) ^ (3 : ℕ) *
            (K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I)) +
          ((k : ℝ) ^ (3 : ℕ) *
            (K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I))) :=
        mul_le_mul_of_nonneg_left hsum hB
    _ = 2 * B * (k : ℝ) ^ (3 : ℕ) * K ^ (3 : ℕ) *
        (I * Real.sqrt I) := by
        have hsqrt_mul : Real.sqrt I * Real.sqrt I = I := by
          rw [← sq, Real.sq_sqrt hI]
        have hsqrt_cube :
            K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I =
              K ^ (3 : ℕ) * (I * Real.sqrt I) := by
          rw [show K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I =
              K ^ (3 : ℕ) * ((Real.sqrt I * Real.sqrt I) * Real.sqrt I) by ring]
          rw [hsqrt_mul]
        rw [hsqrt_cube]
        ring

/--
The two-mass Taylor error estimate with the hypercontractive constant written in the paper's
degree form `η^{-d}`.
-/
theorem cjOneCoordinateTaylorError_le_eta_twoMass
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    {k d : ℕ}
    (R : Fin k → ΩR → ℝ) (S : Fin k → ΩS → ℝ)
    {error B η I : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η)
    (hI : 0 ≤ I)
    (hTaylor :
      error ≤ B *
        ((∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
            PR.avg (fun ω : ΩR => |R a ω * R b ω * R c ω|)) +
          (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
            PS.avg (fun ω : ΩS => |S a ω * S b ω * S c ω|))))
    (hR_l3_l2 : ∀ j : Fin k,
      (PR.thirdAbsMoment (R j)) ^ (1 / 3 : ℝ) ≤
        (1 / η ^ d) * Real.sqrt (PR.secondMoment (R j)))
    (hS_l3_l2 : ∀ j : Fin k,
      (PS.thirdAbsMoment (S j)) ^ (1 / 3 : ℝ) ≤
        (1 / η ^ d) * Real.sqrt (PS.secondMoment (S j)))
    (hR_second : ∀ j : Fin k, PR.secondMoment (R j) ≤ I)
    (hS_second : ∀ j : Fin k, PS.secondMoment (S j) ≤ I) :
    error ≤
      2 * B * (k : ℝ) ^ (3 : ℕ) / η ^ (3 * d) *
        (I * Real.sqrt I) := by
  have hK_nonneg : 0 ≤ 1 / η ^ d := by
    positivity
  have hbase :=
    cjOneCoordinateTaylorError_le_hypercontractive_twoMass
      PR PS R S hB hK_nonneg hI hTaylor hR_l3_l2 hS_l3_l2 hR_second hS_second
  calc
    error
        ≤ 2 * B * (k : ℝ) ^ (3 : ℕ) * (1 / η ^ d) ^ (3 : ℕ) *
          (I * Real.sqrt I) := hbase
    _ = 2 * B * (k : ℝ) ^ (3 : ℕ) / η ^ (3 * d) *
        (I * Real.sqrt I) := by
        field_simp [pow_ne_zero d hη.ne', pow_ne_zero (3 * d) hη.ne']
        ring

/--
Two-mass one-coordinate Lindeberg estimate from Taylor expansion,
cancellation of the degree-`< 3` terms, and hypercontractive third-moment
control.
-/
theorem cjOneCoordinateExpectationDifference_le_eta_of_taylor_twoMass
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    {k d : ℕ}
    (R : Fin k → ΩR → ℝ) (S : Fin k → ΩS → ℝ)
    (ER ES : ℝ) (lowR lowS : ι → ℝ)
    {B η I : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η)
    (hI : 0 ≤ I)
    (hlow : ∀ a : ι, lowR a = lowS a)
    (hR_taylor :
      |ER - ∑ a : ι, lowR a| ≤
        B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          PR.avg (fun ω : ΩR => |R a ω * R b ω * R c ω|)))
    (hS_taylor :
      |ES - ∑ a : ι, lowS a| ≤
        B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          PS.avg (fun ω : ΩS => |S a ω * S b ω * S c ω|)))
    (hR_l3_l2 : ∀ j : Fin k,
      (PR.thirdAbsMoment (R j)) ^ (1 / 3 : ℝ) ≤
        (1 / η ^ d) * Real.sqrt (PR.secondMoment (R j)))
    (hS_l3_l2 : ∀ j : Fin k,
      (PS.thirdAbsMoment (S j)) ^ (1 / 3 : ℝ) ≤
        (1 / η ^ d) * Real.sqrt (PS.secondMoment (S j)))
    (hR_second : ∀ j : Fin k, PR.secondMoment (R j) ≤ I)
    (hS_second : ∀ j : Fin k, PS.secondMoment (S j) ≤ I) :
    |ER - ES| ≤
      2 * B * (k : ℝ) ^ (3 : ℕ) / η ^ (3 * d) *
        (I * Real.sqrt I) := by
  let sumR : ℝ :=
    ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
      PR.avg (fun ω : ΩR => |R a ω * R b ω * R c ω|)
  let sumS : ℝ :=
    ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
      PS.avg (fun ω : ΩS => |S a ω * S b ω * S c ω|)
  have hTaylor :
      |ER - ES| ≤ B * (sumR + sumS) := by
    have hcancel :=
      abs_expectation_diff_le_of_taylor_remainders
        ER ES lowR lowS hlow hR_taylor hS_taylor
    calc
      |ER - ES| ≤ B * sumR + B * sumS := by
        simpa [sumR, sumS] using hcancel
      _ = B * (sumR + sumS) := by
        ring
  exact cjOneCoordinateTaylorError_le_eta_twoMass
    PR PS R S hB hη hI
    (by simpa [sumR, sumS] using hTaylor)
    hR_l3_l2 hS_l3_l2 hR_second hS_second

end FiniteProbabilityMass

/--
Two-mass one-coordinate data for the Taylor-cancellation Lindeberg step at a fixed coordinate:
increments `R` (under `PR`) and `S` (under `PS`), matching low-order Taylor terms, Taylor
remainder bounds for the hybrid values `ER` and `ES`, the `L^3/L^2` bound with constant
`η^{-d}`, and second moments at most `I`. This is the source/target version of
`CJCoordinateTaylorData`, matching the two probability laws in the proof of Theorem 4.1 of
Mossel.
-/
structure CJCoordinateTwoMassTaylorData
    {ΩR ΩS ι : Type*} [Fintype ΩR] [Fintype ΩS] [Fintype ι]
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    (k d : ℕ) (B η I ER ES : ℝ) where
  R : Fin k → ΩR → ℝ
  S : Fin k → ΩS → ℝ
  lowR : ι → ℝ
  lowS : ι → ℝ
  low_match : ∀ a : ι, lowR a = lowS a
  R_taylor :
    |ER - ∑ a : ι, lowR a| ≤
      B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
        PR.avg (fun ω : ΩR => |R a ω * R b ω * R c ω|))
  S_taylor :
    |ES - ∑ a : ι, lowS a| ≤
      B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
        PS.avg (fun ω : ΩS => |S a ω * S b ω * S c ω|))
  R_l3_l2 : ∀ j : Fin k,
    (PR.thirdAbsMoment (R j)) ^ (1 / 3 : ℝ) ≤
      (1 / η ^ d) * Real.sqrt (PR.secondMoment (R j))
  S_l3_l2 : ∀ j : Fin k,
    (PS.thirdAbsMoment (S j)) ^ (1 / 3 : ℝ) ≤
      (1 / η ^ d) * Real.sqrt (PS.secondMoment (S j))
  R_second : ∀ j : Fin k, PR.secondMoment (R j) ≤ I
  S_second : ∀ j : Fin k, PS.secondMoment (S j) ≤ I

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/--
Theorem 4.1 of Mossel in two-mass form, once each coordinate of the hybrid chain has
source/target Taylor data: `|E 0 - E n| ≤ 2 d B k^3 η^{-3d} √τ`.
-/
theorem cjEndpointError_le_paper_of_twoMassTaylorData
    {ΩR ΩS ι : Type*} [Fintype ΩR] [Fintype ΩS] [Fintype ι]
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    {τ : ℝ} {d : ℕ} {B η : ℝ}
    (E : ℕ → ℝ)
    (hB : 0 ≤ B) (hη : 0 < η)
    (hsupp : Q.supportedDegreeLE d)
    (hsmall : ∀ i : Fin n, Q.influence i ≤ τ)
    (hvar : Q.variance ≤ 1)
    (hdata : ∀ i : Fin n,
      CJCoordinateTwoMassTaylorData (ΩR := ΩR) (ΩS := ΩS) (ι := ι)
        PR PS k d B η (Q.influence i)
        (E (i : ℕ)) (E ((i : ℕ) + 1))) :
    |E 0 - E n| ≤
      2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        Real.sqrt τ / η ^ (3 * d) := by
  refine Q.cjEndpointError_le_paper E hB hη hsupp hsmall hvar ?_
  intro i
  rcases hdata i with
    ⟨R, S, lowR, lowS, hlow, hR_taylor, hS_taylor,
      hR_l3_l2, hS_l3_l2, hR_second, hS_second⟩
  have hstep :=
    FiniteProbabilityMass.cjOneCoordinateExpectationDifference_le_eta_of_taylor_twoMass
      PR PS R S (E (i : ℕ)) (E ((i : ℕ) + 1)) lowR lowS
      hB hη (Q.influence_nonneg i)
      hlow hR_taylor hS_taylor
      hR_l3_l2 hS_l3_l2 hR_second hS_second
  calc
    |E (i : ℕ) - E ((i : ℕ) + 1)|
        ≤ 2 * B * (k : ℝ) ^ (3 : ℕ) / η ^ (3 * d) *
          (Q.influence i * Real.sqrt (Q.influence i)) := hstep
    _ =
        cjLindebergStepConstant B η d k *
          (Q.influence i * Real.sqrt (Q.influence i)) := by
        unfold cjLindebergStepConstant
        ring

end VectorMultilinearCoefficientModel

/--
Two-mass one-coordinate Taylor data without the hypercontractive `L^3/L^2` fields: in their place
the increments are assumed centered. The `L^3/L^2` fields are then supplied by the finite-atom
hypercontractivity bound
(`CJCoordinateTwoMassRawTaylorData.toCJCoordinateTwoMassTaylorData_propBddEta3`).
-/
structure CJCoordinateTwoMassRawTaylorData
    {ΩR ΩS ι : Type*} [Fintype ΩR] [Fintype ΩS] [Fintype ι]
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    (k d : ℕ) (B I ER ES : ℝ) where
  R : Fin k → ΩR → ℝ
  S : Fin k → ΩS → ℝ
  lowR : ι → ℝ
  lowS : ι → ℝ
  low_match : ∀ a : ι, lowR a = lowS a
  R_taylor :
    |ER - ∑ a : ι, lowR a| ≤
      B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
        PR.avg (fun ω : ΩR => |R a ω * R b ω * R c ω|))
  S_taylor :
    |ES - ∑ a : ι, lowS a| ≤
      B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
        PS.avg (fun ω : ΩS => |S a ω * S b ω * S c ω|))
  R_mean : ∀ j : Fin k, PR.avg (R j) = 0
  S_mean : ∀ j : Fin k, PS.avg (S j) = 0
  R_second : ∀ j : Fin k, PR.secondMoment (R j) ≤ I
  S_second : ∀ j : Fin k, PS.secondMoment (S j) ≤ I

namespace CJCoordinateTwoMassRawTaylorData

variable {ΩR ΩS ι : Type*} [Fintype ΩR] [Fintype ΩS] [Fintype ι]

/--
Complete `CJCoordinateTwoMassRawTaylorData` to `CJCoordinateTwoMassTaylorData` with
`η = Invariance.MOO.propBddEta3 α`, using the `q = 3` finite-atom hypercontractivity bound of
Mossel, O'Donnell and Oleszkiewicz on both the source and target spaces.
-/
def toCJCoordinateTwoMassTaylorData_propBddEta3
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    {k d : ℕ} {B I ER ES α : ℝ}
    (hα0 : 0 < α)
    (hatomR : Invariance.MOO.nonzeroAtomMassAtLeast PR α)
    (hatomS : Invariance.MOO.nonzeroAtomMassAtLeast PS α)
    (hd : 1 ≤ d)
    (D : CJCoordinateTwoMassRawTaylorData (ΩR := ΩR) (ΩS := ΩS) (ι := ι)
      PR PS k d B I ER ES) :
    CJCoordinateTwoMassTaylorData (ΩR := ΩR) (ΩS := ΩS) (ι := ι)
      PR PS k d B (Invariance.MOO.propBddEta3 α) I ER ES where
  R := D.R
  S := D.S
  lowR := D.lowR
  lowS := D.lowS
  low_match := D.low_match
  R_taylor := D.R_taylor
  S_taylor := D.S_taylor
  R_l3_l2 := by
    intro j
    have hη0 : 0 < Invariance.MOO.propBddEta3 α :=
      Invariance.MOO.propBddEta3_pos hα0
    have hη1 : Invariance.MOO.propBddEta3 α ≤ 1 :=
      Invariance.MOO.propBddEta3_le_one_of_nonzeroAtomMassAtLeast
        PR hα0 hatomR
    have hbase :=
      Invariance.MOO.l3_l2_of_nonzeroAtomMassAtLeast_propBddEta3
        PR (D.R j) hα0 hatomR (D.R_mean j)
    have hK :
        1 / Invariance.MOO.propBddEta3 α
          ≤ 1 / (Invariance.MOO.propBddEta3 α) ^ d :=
      one_div_le_one_div_pow_of_one_le hη0 hη1 hd
    exact hbase.trans
      (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _))
  S_l3_l2 := by
    intro j
    have hη0 : 0 < Invariance.MOO.propBddEta3 α :=
      Invariance.MOO.propBddEta3_pos hα0
    have hη1 : Invariance.MOO.propBddEta3 α ≤ 1 :=
      Invariance.MOO.propBddEta3_le_one_of_nonzeroAtomMassAtLeast
        PS hα0 hatomS
    have hbase :=
      Invariance.MOO.l3_l2_of_nonzeroAtomMassAtLeast_propBddEta3
        PS (D.S j) hα0 hatomS (D.S_mean j)
    have hK :
        1 / Invariance.MOO.propBddEta3 α
          ≤ 1 / (Invariance.MOO.propBddEta3 α) ^ d :=
      one_div_le_one_div_pow_of_one_le hη0 hη1 hd
    exact hbase.trans
      (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _))
  R_second := D.R_second
  S_second := D.S_second

end CJCoordinateTwoMassRawTaylorData

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/--
Theorem 4.1 of Mossel in two-mass form, with the hypercontractive fields obtained from the
finite-atom bound `Invariance.MOO.propBddEta3`.
-/
theorem cjEndpointError_le_propBddEta3_of_twoMassRawTaylorData
    {ΩR ΩS ι : Type*} [Fintype ΩR] [Fintype ΩS] [Fintype ι]
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    {α τ : ℝ} {d : ℕ} {B : ℝ}
    (E : ℕ → ℝ)
    (hα0 : 0 < α)
    (hatomR : Invariance.MOO.nonzeroAtomMassAtLeast PR α)
    (hatomS : Invariance.MOO.nonzeroAtomMassAtLeast PS α)
    (hd : 1 ≤ d)
    (hB : 0 ≤ B)
    (hsupp : Q.supportedDegreeLE d)
    (hsmall : ∀ i : Fin n, Q.influence i ≤ τ)
    (hvar : Q.variance ≤ 1)
    (hdata : ∀ i : Fin n,
      CJCoordinateTwoMassRawTaylorData (ΩR := ΩR) (ΩS := ΩS) (ι := ι)
        PR PS k d B (Q.influence i)
        (E (i : ℕ)) (E ((i : ℕ) + 1))) :
    |E 0 - E n| ≤
      2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        Real.sqrt τ / (Invariance.MOO.propBddEta3 α) ^ (3 * d) := by
  have hη : 0 < Invariance.MOO.propBddEta3 α :=
    Invariance.MOO.propBddEta3_pos hα0
  refine Q.cjEndpointError_le_paper_of_twoMassTaylorData
    (ΩR := ΩR) (ΩS := ΩS) (ι := ι)
    PR PS (τ := τ) (d := d) (B := B)
    (η := Invariance.MOO.propBddEta3 α)
    E hB hη hsupp hsmall hvar ?_
  intro i
  exact CJCoordinateTwoMassRawTaylorData.toCJCoordinateTwoMassTaylorData_propBddEta3
    PR PS hα0 hatomR hatomS hd (hdata i)

/--
The bound of `cjEndpointError_le_propBddEta3_of_twoMassRawTaylorData` with the finite-atom
constant written as the explicit factor `propBddCjAlphaFactor α d`.
-/
theorem cjEndpointError_le_propBddAlphaFactor_of_twoMassRawTaylorData
    {ΩR ΩS ι : Type*} [Fintype ΩR] [Fintype ΩS] [Fintype ι]
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    {α τ : ℝ} {d : ℕ} {B : ℝ}
    (E : ℕ → ℝ)
    (hα0 : 0 < α)
    (hatomR : Invariance.MOO.nonzeroAtomMassAtLeast PR α)
    (hatomS : Invariance.MOO.nonzeroAtomMassAtLeast PS α)
    (hd : 1 ≤ d)
    (hB : 0 ≤ B)
    (hsupp : Q.supportedDegreeLE d)
    (hsmall : ∀ i : Fin n, Q.influence i ≤ τ)
    (hvar : Q.variance ≤ 1)
    (hdata : ∀ i : Fin n,
      CJCoordinateTwoMassRawTaylorData (ΩR := ΩR) (ΩS := ΩS) (ι := ι)
        PR PS k d B (Q.influence i)
        (E (i : ℕ)) (E ((i : ℕ) + 1))) :
    |E 0 - E n| ≤
      2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d * Real.sqrt τ := by
  have hbase :=
    Q.cjEndpointError_le_propBddEta3_of_twoMassRawTaylorData
      PR PS E hα0 hatomR hatomS hd hB hsupp hsmall hvar hdata
  calc
    |E 0 - E n|
        ≤ 2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
          Real.sqrt τ / (Invariance.MOO.propBddEta3 α) ^ (3 * d) :=
        hbase
    _ =
      2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d * Real.sqrt τ := by
        rw [show
          2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
              Real.sqrt τ / (Invariance.MOO.propBddEta3 α) ^ (3 * d)
            =
          2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
              (1 / (Invariance.MOO.propBddEta3 α) ^ (3 * d)) *
                Real.sqrt τ by
            ring]
        rw [inv_propBddEta3_pow_eq_alphaFactor hα0 d]

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
