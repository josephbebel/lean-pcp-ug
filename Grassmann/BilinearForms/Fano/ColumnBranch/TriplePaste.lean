import Grassmann.BilinearForms.Fano.ColumnBranch.EdgePaste

/-!
# Priority pasting of three column functions

The three-cross case of the priority paste of `Cross.mixedColumnCellPriorityPaste`. For three
mixed crosses with the same column direction, the paste uses at each column readout `c` the column
function of the first cross whose active half (`u ⬝ c ≠ σ`) contains `c`, and the third column
function otherwise. Installing it is free for the first cross, costs the first–second
active-intersection disagreement for the second, and at most the first–third plus second–third
disagreements for the third. `Cross.exists_commonColumnBranch_for_three_mixedCrosses` turns this
into bounds by the crosses' distances to a common sign function `g`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



namespace Cross

/-- The column function equal to `psi` where `u ⬝ c ≠ σ`, to `omega` where `u ⬝ c = σ` and
`w ⬝ c ≠ τ`, and to `theta` where `u ⬝ c = σ` and `w ⬝ c = τ`. -/
def mixedColumnThreeBranchPaste
    {p : ℕ} (u w : NonzeroVector p) (sigma tau : F2)
    (psi omega theta : (Fin p → F2) → Sign) :
    (Fin p → F2) → Sign :=
  fun c ↦
    if dotProduct u.1 c = sigma then
      if dotProduct w.1 c = tau then theta c else omega c
    else psi c

/-- The three-way paste agrees with `psi` on the active half `u ⬝ c ≠ σ`. -/
theorem mixedColumnBranchHalfDisagreement_threePaste_first_eq_zero
    {p : ℕ} (u w : NonzeroVector p) (sigma tau : F2)
    (psi omega theta : (Fin p → F2) → Sign) :
    mixedColumnBranchHalfDisagreement u sigma psi
        (mixedColumnThreeBranchPaste u w sigma tau psi omega theta) = 0 := by
  unfold mixedColumnBranchHalfDisagreement mixedColumnThreeBranchPaste
  calc
    Probability.avg (fun c : Fin p → F2 ↦
        if dotProduct u.1 c = sigma then 0
        else if psi c =
            (if dotProduct u.1 c = sigma then
              if dotProduct w.1 c = tau then theta c else omega c
            else psi c)
          then 0 else 1) =
        Probability.avg (fun _ : Fin p → F2 ↦ (0 : ℝ)) := by
      apply Probability.avg_eq_of_const
      intro c
      by_cases hu : dotProduct u.1 c = sigma
      · simp [hu]
      · simp [hu]
    _ = 0 := Probability.avg_const 0

/-- On the active half `w ⬝ c ≠ τ`, the disagreement of `omega` with the three-way paste equals
the disagreement of `psi` and `omega` on the intersection of the first two active halves. -/
theorem mixedColumnBranchHalfDisagreement_threePaste_second_eq_intersection
    {p : ℕ} (u w : NonzeroVector p) (sigma tau : F2)
    (psi omega theta : (Fin p → F2) → Sign) :
    mixedColumnBranchHalfDisagreement w tau omega
        (mixedColumnThreeBranchPaste u w sigma tau psi omega theta) =
      mixedColumnBranchIntersectionDisagreement u w sigma tau psi omega := by
  unfold mixedColumnBranchHalfDisagreement
    mixedColumnBranchIntersectionDisagreement mixedColumnThreeBranchPaste
  apply congrArg Probability.avg
  funext c
  by_cases hu : dotProduct u.1 c = sigma
  · by_cases hw : dotProduct w.1 c = tau
    · simp [hu, hw]
    · simp [hu, hw]
  · by_cases hw : dotProduct w.1 c = tau
    · simp [hu, hw]
    · simp [hu, hw, eq_comm]

/-- On the active half `z ⬝ c ≠ ρ`, the disagreement of `theta` with the three-way paste is at
most the sum of its active-intersection disagreements with `psi` and with `omega`. -/
theorem mixedColumnBranchHalfDisagreement_threePaste_third_le_intersections
    {p : ℕ} (u w z : NonzeroVector p) (sigma tau rho : F2)
    (psi omega theta : (Fin p → F2) → Sign) :
    mixedColumnBranchHalfDisagreement z rho theta
        (mixedColumnThreeBranchPaste u w sigma tau psi omega theta) ≤
      mixedColumnBranchIntersectionDisagreement u z sigma rho psi theta +
        mixedColumnBranchIntersectionDisagreement w z tau rho omega theta := by
  unfold mixedColumnBranchHalfDisagreement
    mixedColumnBranchIntersectionDisagreement mixedColumnThreeBranchPaste
  rw [← Probability.avg_add]
  apply Probability.avg_le_avg
  intro c
  split_ifs <;> simp_all [eq_comm]

/-- Three mixed crosses with the same column direction admit one column function `kappa`.
Installing it moves the first cross by `0`, the second by at most the sum of the first two
crosses' distances to `g`, and the third by at most
`dist(G₁, g) + dist(G₂, g) + 2 dist(G₃, g)`. -/
theorem exists_commonColumnBranch_for_three_mixedCrosses
    {p q : ℕ} (u w z : NonzeroVector p) (v : NonzeroVector q)
    (sigma tau rho : F2)
    (phi gamma eta : (Fin q → F2) → Sign)
    (psi omega theta : (Fin p → F2) → Sign)
    (g : MatrixSpace p q → Sign) :
    ∃ kappa : (Fin p → F2) → Sign,
      hammingDistance
          (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T)
          (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi kappa T) = 0 ∧
        hammingDistance
            (fun T ↦ Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma omega T)
            (fun T ↦ Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma kappa T) ≤
          hammingDistance
              (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T) g +
            hammingDistance
              (fun T ↦ Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma omega T) g ∧
        hammingDistance
            (fun T ↦ Cross.mixedCross z.1 v.1 z.2 v.2 rho eta theta T)
            (fun T ↦ Cross.mixedCross z.1 v.1 z.2 v.2 rho eta kappa T) ≤
          hammingDistance
              (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T) g +
            hammingDistance
              (fun T ↦ Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma omega T) g +
            2 * hammingDistance
              (fun T ↦ Cross.mixedCross z.1 v.1 z.2 v.2 rho eta theta T) g := by
  let kappa :=
    mixedColumnThreeBranchPaste u w sigma tau psi omega theta
  refine ⟨kappa, ?_, ?_, ?_⟩
  · rw [hammingDistance_mixedCross_columnBranchReplacement]
    exact mixedColumnBranchHalfDisagreement_threePaste_first_eq_zero
      u w sigma tau psi omega theta
  · rw [hammingDistance_mixedCross_columnBranchReplacement]
    rw [mixedColumnBranchHalfDisagreement_threePaste_second_eq_intersection]
    exact mixedColumnBranchIntersectionDisagreement_le_commonAmbient
      u w v sigma tau phi gamma psi omega g
  · rw [hammingDistance_mixedCross_columnBranchReplacement]
    have hpaste :=
      mixedColumnBranchHalfDisagreement_threePaste_third_le_intersections
        u w z sigma tau rho psi omega theta
    have huz := mixedColumnBranchIntersectionDisagreement_le_commonAmbient
      u z v sigma rho phi eta psi theta g
    have hwz := mixedColumnBranchIntersectionDisagreement_le_commonAmbient
      w z v tau rho gamma eta omega theta g
    exact hpaste.trans (by linarith)

end Cross

end
end Grassmann.BilinearForms
