import PCP.DHK.BLR.Plane.HomogeneousCounts

/-!
# Agreement probability on the BLR parameter plane

This file expresses the probability that a word `h` on the plane `HadAmbient F 2 = F²` agrees
with a linear candidate `L` through the zero fiber of the discrepancy
`planeLinearDiscrepancy h L = h - L`. For a homogeneous word the discrepancy is homogeneous, so
by the zero-fiber count of `PCP.DHK.BLR.Plane.HomogeneousCounts` the agreement probability is
`(1 + k · (|F| - 1)) / |F|²`, where `k` is the number of directions on which `h` agrees with `L`
(`linearAgreementProb_eq_planeLinearAgreementDirectionCount_formula_cardField`). This is used in
the two-dimensional folded Blum–Luby–Rubinfeld (BLR) lower bound.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest
open Probability

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
theorem planeLinearDiscrepancy_eq_zero_iff
    (h : HadAmbient F 2 → F) (L : HadAmbient F 2 →ₗ[F] F) (t : HadAmbient F 2) :
    planeLinearDiscrepancy h L t = 0 ↔ h t = L t := by
  simp [planeLinearDiscrepancy, sub_eq_zero]

theorem linearAgreementProb_eq_discrepancyZeroProb
    (h : HadAmbient F 2 → F) (L : HadAmbient F 2 →ₗ[F] F) :
    linearAgreementProb h L =
      eventProb (fun t : HadAmbient F 2 => planeLinearDiscrepancy h L t = 0) := by
  classical
  unfold linearAgreementProb eventProb
  congr 1
  funext t
  by_cases ht : h t = L t
  · have hzero : planeLinearDiscrepancy h L t = 0 :=
      (planeLinearDiscrepancy_eq_zero_iff h L t).mpr ht
    simp [ht, hzero]
  · have hzero : planeLinearDiscrepancy h L t ≠ 0 := by
      intro hzero
      exact ht ((planeLinearDiscrepancy_eq_zero_iff h L t).mp hzero)
    simp [ht, hzero]

theorem discrepancyZero_filter_card_eq_zeroPlaneFiber_card
    (g : HadAmbient F 2 → F) :
    ((Finset.univ.filter fun t : HadAmbient F 2 => g t = 0).card : ℝ) =
      (Fintype.card {t : HadAmbient F 2 // g t = 0} : ℝ) := by
  rw [Fintype.card_subtype]

theorem discrepancyZero_eventProb_eq_zeroPlaneFiber_card_div
    (g : HadAmbient F 2 → F) :
    eventProb (fun t : HadAmbient F 2 => g t = 0) =
      (Fintype.card {t : HadAmbient F 2 // g t = 0} : ℝ) /
        (Fintype.card (HadAmbient F 2) : ℝ) := by
  calc
    eventProb (fun t : HadAmbient F 2 => g t = 0)
        = ((Finset.univ.filter fun t : HadAmbient F 2 => g t = 0).card : ℝ) /
            (Fintype.card (HadAmbient F 2) : ℝ) := by
          rw [eventProb_eq_filter_card_div]
          congr 1
          apply congrArg Nat.cast
          congr
    _ =
        (Fintype.card {t : HadAmbient F 2 // g t = 0} : ℝ) /
          (Fintype.card (HadAmbient F 2) : ℝ) := by
          rw [discrepancyZero_filter_card_eq_zeroPlaneFiber_card]

/--
Agreement with a linear candidate is the normalized zero-fiber size of the
plane-linear discrepancy.
-/
theorem linearAgreementProb_eq_discrepancyZeroFiber_card_div
    (h : HadAmbient F 2 → F) (L : HadAmbient F 2 →ₗ[F] F) :
    linearAgreementProb h L =
      (Fintype.card
          {t : HadAmbient F 2 // planeLinearDiscrepancy h L t = 0} : ℝ) /
        (Fintype.card (HadAmbient F 2) : ℝ) := by
  rw [linearAgreementProb_eq_discrepancyZeroProb]
  rw [discrepancyZero_eventProb_eq_zeroPlaneFiber_card_div]

/--
For a homogeneous plane word, the agreement probability with `L` is
`(1 + k · (|F| - 1)) / |F²|`, where `k = planeLinearAgreementDirectionCount h L`.
-/
theorem linearAgreementProb_eq_planeLinearAgreementDirectionCount_formula
    {h : HadAmbient F 2 → F} (hh : HomogeneousWord h)
    (L : HadAmbient F 2 →ₗ[F] F) :
    linearAgreementProb h L =
      ((1 + planeLinearAgreementDirectionCount h L * (Fintype.card F - 1) : ℕ) : ℝ) /
        (Fintype.card (HadAmbient F 2) : ℝ) := by
  rw [linearAgreementProb_eq_discrepancyZeroFiber_card_div]
  rw [zeroPlaneFiber_card (planeLinearDiscrepancy_homogeneous hh L)]
  rfl

/--
The same formula with the plane cardinality expanded as `|F| ^ 2`.
-/
theorem linearAgreementProb_eq_planeLinearAgreementDirectionCount_formula_cardField
    {h : HadAmbient F 2 → F} (hh : HomogeneousWord h)
    (L : HadAmbient F 2 →ₗ[F] F) :
    linearAgreementProb h L =
      ((1 + planeLinearAgreementDirectionCount h L * (Fintype.card F - 1) : ℕ) : ℝ) /
        ((Fintype.card F : ℕ) ^ 2 : ℝ) := by
  rw [linearAgreementProb_eq_planeLinearAgreementDirectionCount_formula hh L]
  congr 1
  norm_num [HadAmbient, Fintype.card_fun]

end HadLintest

end

end PCP.DHK
