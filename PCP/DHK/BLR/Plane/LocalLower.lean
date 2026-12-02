import PCP.DHK.BLR.FoldedFromLocalLower

/-!
# Plane-local folded BLR lower bound from the two-dimensional case

Given the folded BLR lower inequality (best linear agreement cubed is at most the BLR
acceptance probability) for every homogeneous word on the two-parameter plane, this file
derives it for the restriction of a word to every sampled plane in arbitrary ambient dimension,
as used by the Hadamard linearity test (`HadLintest`). It identifies the agreement and
acceptance probabilities of a plane restriction with those of the corresponding
two-dimensional word.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest
open Probability

variable {F : Type*} {m : ℕ}

/-- Best agreement with a bivariate linear form, for a word on the BLR parameter plane. -/
def planeWordBestLinearAgreement [Field F] [Fintype F]
    (h : HadAmbient F 2 → F) : ℝ :=
  let values : Finset ℝ :=
    (Finset.univ : Finset (HadPlaneParam F)).image
      (fun c => linearAgreementProb h (planeLinearForm c))
  values.max' (by
    classical
    refine Finset.image_nonempty.mpr ?_
    exact ⟨0, Finset.mem_univ _⟩)

/-- Additive BLR acceptance probability for a word on the two-parameter plane. -/
def planeWordBLRAcceptProb [Field F] [Fintype F]
    (h : HadAmbient F 2 → F) : ℝ :=
  globalBLRAcceptProb (m := 2) h

section Transport

variable [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem planeRestrictionAgreementProbCoeff_eq_linearAgreementProb_planeRestriction
    (f : HadAmbient F m → F) (z y : HadAmbient F m) (c : HadPlaneParam F) :
    planeRestrictionAgreementProbCoeff f z y c =
      linearAgreementProb (planeRestrictionWord f z y) (planeLinearForm c) := by
  unfold planeRestrictionAgreementProbCoeff linearAgreementProb planeRestrictionWord
  apply congrArg eventProb
  funext t
  apply propext
  exact eq_comm

omit [DecidableEq F] in
/--
The plane-restriction definition of best linear agreement agrees with the
ordinary two-dimensional homogeneous-word definition.
-/
theorem planeBestLinearAgreement_eq_planeWordBestLinearAgreement_planeRestriction
    (f : HadAmbient F m → F) (z y : HadAmbient F m) :
    planeBestLinearAgreement f z y =
      planeWordBestLinearAgreement (F := F) (planeRestrictionWord f z y) := by
  classical
  apply le_antisymm
  · unfold planeBestLinearAgreement
    apply Finset.max'_le
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨c, _hc, rfl⟩
    rw [planeRestrictionAgreementProbCoeff_eq_linearAgreementProb_planeRestriction]
    unfold planeWordBestLinearAgreement
    exact Finset.le_max'
      ((Finset.univ : Finset (HadPlaneParam F)).image
        (fun c => linearAgreementProb (planeRestrictionWord f z y) (planeLinearForm c)))
      (linearAgreementProb (planeRestrictionWord f z y) (planeLinearForm c))
      (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩)
  · unfold planeWordBestLinearAgreement
    apply Finset.max'_le
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨c, _hc, rfl⟩
    rw [← planeRestrictionAgreementProbCoeff_eq_linearAgreementProb_planeRestriction]
    exact planeRestrictionAgreementProbCoeff_le_best f z y c

omit [DecidableEq F] in
theorem planeBLRAcceptProb_eq_planeWordBLRAcceptProb_planeRestriction
    (f : HadAmbient F m → F) (z y : HadAmbient F m) :
    planeBLRAcceptProb f z y =
      planeWordBLRAcceptProb (F := F) (planeRestrictionWord f z y) := by
  unfold planeWordBLRAcceptProb planeBLRAcceptProb globalBLRAcceptProb
  unfold planeRestrictionWord planeBLRAdditiveAccepts
  apply congrArg eventProb
  funext uv
  apply propext
  simp [map_add]

/--
If every homogeneous word `h` on `F^2` satisfies
`planeWordBestLinearAgreement h ^ 3 ≤ planeWordBLRAcceptProb h`, then the plane-local lower
bounds `FoldedBLRLocalLowerBounds F m` hold in every ambient dimension `m`.
-/
theorem foldedBLRLocalLowerBoundsOfDimTwoHomogeneousLower
    (H :
      ∀ h : HadAmbient F 2 → F,
        HomogeneousWord h →
          planeWordBestLinearAgreement (F := F) h ^ (3 : ℕ) ≤
            planeWordBLRAcceptProb (F := F) h) :
    FoldedBLRLocalLowerBounds F m := by
  exact
    { local_lower := by
        intro f hf z y
        rw [planeBestLinearAgreement_eq_planeWordBestLinearAgreement_planeRestriction,
          planeBLRAcceptProb_eq_planeWordBLRAcceptProb_planeRestriction]
        exact H (planeRestrictionWord f z y) (hf.planeRestriction z y) }

end Transport

end HadLintest

end

end PCP.DHK
