import Grassmann.BilinearForms.Fano.ColumnBranch.Agreement

/-!
# Pasting the column functions of two crosses

The column branch of a column sketch or mixed cross is the function `ψ : (Fin p → F2) → Sign` it
applies to the column readout `c = T v`; a mixed cross with row data `(u, σ)` uses it only on the
active half `u ⬝ c ≠ σ`. Two mixed crosses with the same column direction need only agree where both
are active, so their column branches can be pasted along the first cross's half-cut
(`mixedColumnBranchPaste`): the paste equals the first branch on its active half and the second
branch elsewhere. It leaves the first cross unchanged, and on the second cross it costs the
intersection disagreement bounded in
`Cross.mixedColumnBranchIntersectionDisagreement_le_commonAmbient`.

The main result, `Cross.exists_common_replacedColumnBranch_of_columnDirection_eq`, gives any two
crosses with the same column direction one common column branch (`replaceColumnBranch`), at cost
`0` for the first and at most the sum of their distances to a common sign function `g` for the
second.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



namespace Cross

/-- The column function equal to `psi` on the active half `u ⬝ c ≠ σ` of a mixed cross with row
data `(u, σ)` and to `omega` on the complementary half `u ⬝ c = σ`. -/
def mixedColumnBranchPaste
    {p : ℕ} (u : NonzeroVector p) (sigma : F2)
    (psi omega : (Fin p → F2) → Sign) : (Fin p → F2) → Sign :=
  fun c ↦ if dotProduct u.1 c = sigma then omega c else psi c

/-- The cross `G` with its column function replaced by `kappa`. A row sketch has no column
function and is left unchanged. -/
def replaceColumnBranch {p q : ℕ} (G : Cross p q)
    (kappa : (Fin p → F2) → Sign) : Cross p q :=
  match G with
  | Cross.rowSketch u phi => Cross.rowSketch u phi
  | Cross.columnSketch v _ => Cross.columnSketch v kappa
  | Cross.mixedCross u v hu hv sigma phi _ =>
      Cross.mixedCross u v hu hv sigma phi kappa

/-- The paste agrees with `psi` on the active half of the mixed cross with row data `(u, σ)`. -/
theorem mixedColumnBranchHalfDisagreement_paste_left_eq_zero
    {p : ℕ} (u : NonzeroVector p) (sigma : F2)
    (psi omega : (Fin p → F2) → Sign) :
    mixedColumnBranchHalfDisagreement u sigma psi
        (mixedColumnBranchPaste u sigma psi omega) = 0 := by
  unfold mixedColumnBranchHalfDisagreement mixedColumnBranchPaste
  calc
    Probability.avg (fun c : Fin p → F2 ↦
        if dotProduct u.1 c = sigma then 0
        else if psi c = if dotProduct u.1 c = sigma then omega c else psi c
          then 0 else 1) =
        Probability.avg (fun _ : Fin p → F2 ↦ (0 : ℝ)) := by
      apply Probability.avg_eq_of_const
      intro c
      by_cases hu : dotProduct u.1 c = sigma
      · simp [hu]
      · simp [hu]
    _ = 0 := Probability.avg_const 0

/-- On the active half of a second mixed cross with row data `(w, τ)`, the disagreement of `omega`
with the paste equals the disagreement of `psi` and `omega` on the intersection of the two active
halves. -/
theorem mixedColumnBranchHalfDisagreement_paste_right_eq_intersection
    {p : ℕ} (u w : NonzeroVector p) (sigma tau : F2)
    (psi omega : (Fin p → F2) → Sign) :
    mixedColumnBranchHalfDisagreement w tau omega
        (mixedColumnBranchPaste u sigma psi omega) =
      mixedColumnBranchIntersectionDisagreement u w sigma tau psi omega := by
  unfold mixedColumnBranchHalfDisagreement
    mixedColumnBranchIntersectionDisagreement mixedColumnBranchPaste
  apply congrArg Probability.avg
  funext c
  by_cases hu : dotProduct u.1 c = sigma
  · simp [hu]
  · by_cases hw : dotProduct w.1 c = tau
    · simp [hu, hw]
    · simp [hu, hw, eq_comm]

/-- The Hamming distance from the paste to `omega` equals the disagreement of `psi` and `omega`
on the active half of the mixed cross. -/
theorem hammingDistance_mixedColumnBranchPaste_right_eq_halfDisagreement
    {p : ℕ} (u : NonzeroVector p) (sigma : F2)
    (psi omega : (Fin p → F2) → Sign) :
    hammingDistance (mixedColumnBranchPaste u sigma psi omega) omega =
      mixedColumnBranchHalfDisagreement u sigma psi omega := by
  unfold hammingDistance mixedColumnBranchHalfDisagreement
    mixedColumnBranchPaste
  apply congrArg Probability.avg
  funext c
  by_cases hu : dotProduct u.1 c = sigma
  · simp [hu]
  · simp [hu]

/-- For a nonzero direction `v`, the Hamming distance between the column sketches with column
functions `psi` and `omega` equals the Hamming distance between `psi` and `omega`. -/
theorem hammingDistance_columnSketch_eq_branch
    {p q : ℕ} (v : NonzeroVector q)
    (psi omega : (Fin p → F2) → Sign) :
    hammingDistance
        (fun T ↦ Cross.columnSketch v.1 psi T)
        (fun T ↦ Cross.columnSketch v.1 omega T) =
      hammingDistance psi omega := by
  unfold hammingDistance
  exact avg_comp_nonzeroColumnReadout v
    (fun c ↦ if psi c = omega c then 0 else 1)

/-- Replacing the column function `psi` of a mixed cross by `kappa` moves the cross by exactly the
disagreement of `psi` and `kappa` on its active half. -/
theorem hammingDistance_mixedCross_columnBranchReplacement
    {p q : ℕ} (u : NonzeroVector p) (v : NonzeroVector q)
    (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi kappa : (Fin p → F2) → Sign) :
    hammingDistance
        (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T)
        (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi kappa T) =
      mixedColumnBranchHalfDisagreement u sigma psi kappa := by
  unfold hammingDistance mixedColumnBranchHalfDisagreement
  change Probability.avg (fun T : MatrixSpace p q ↦
      if Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T =
          Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi kappa T
        then 0 else 1) =
    Probability.avg (fun c : Fin p → F2 ↦
      if dotProduct u.1 c = sigma then 0
      else if psi c = kappa c then 0 else 1)
  calc
    Probability.avg (fun T : MatrixSpace p q ↦
        if Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T =
            Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi kappa T
          then 0 else 1) =
        Probability.avg (fun T : MatrixSpace p q ↦
          if dotProduct u.1 (columnReadout T v.1) = sigma then 0
          else if psi (columnReadout T v.1) = kappa (columnReadout T v.1)
            then 0 else 1) := by
      apply congrArg Probability.avg
      funext T
      have hcompat :=
        dotProduct_rowReadout_eq_dotProduct_columnReadout u.1 v.1 T
      by_cases hcolumn : dotProduct u.1 (columnReadout T v.1) = sigma
      · have hbranch : dotProduct v.1 (rowReadout u.1 T) = sigma := by
          rw [hcompat]
          exact hcolumn
        rw [Cross.mixedCross_apply_of_branch_eq _ _ _ _ _ _ _ _ hbranch]
        rw [Cross.mixedCross_apply_of_branch_eq _ _ _ _ _ _ _ _ hbranch]
        simp [hcolumn]
      · have hbranch : dotProduct v.1 (rowReadout u.1 T) ≠ sigma := by
          rw [hcompat]
          exact hcolumn
        rw [Cross.mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ hbranch]
        rw [Cross.mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ hbranch]
        simp [hcolumn]
    _ = Probability.avg (fun c : Fin p → F2 ↦
        if dotProduct u.1 c = sigma then 0
        else if psi c = kappa c then 0 else 1) := by
      exact avg_comp_nonzeroColumnReadout v
        (fun c ↦ if dotProduct u.1 c = sigma then 0
          else if psi c = kappa c then 0 else 1)

/-- A mixed cross is pointwise unchanged when its column function `psi` is replaced by a paste that
agrees with `psi` on the active half. -/
theorem mixedCross_columnBranchPaste_apply
    {p q : ℕ} (u : NonzeroVector p) (v : NonzeroVector q)
    (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi omega : (Fin p → F2) → Sign) (T : MatrixSpace p q) :
    Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T =
      Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi
        (mixedColumnBranchPaste u sigma psi omega) T := by
  have hcompat :=
    dotProduct_rowReadout_eq_dotProduct_columnReadout u.1 v.1 T
  by_cases hbranch : dotProduct v.1 (rowReadout u.1 T) = sigma
  · rw [Cross.mixedCross_apply_of_branch_eq _ _ _ _ _ _ _ _ hbranch]
    rw [Cross.mixedCross_apply_of_branch_eq _ _ _ _ _ _ _ _ hbranch]
  · have hcolumn : dotProduct u.1 (columnReadout T v.1) ≠ sigma := by
      rw [← hcompat]
      exact hbranch
    rw [Cross.mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ hbranch]
    rw [Cross.mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ hbranch]
    simp [mixedColumnBranchPaste, hcolumn]

/-- Replacing the column function of a mixed cross by the paste moves it by Hamming distance `0`.
-/
theorem hammingDistance_mixedCross_columnBranchPaste_eq_zero
    {p q : ℕ} (u : NonzeroVector p) (v : NonzeroVector q)
    (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi omega : (Fin p → F2) → Sign) :
    hammingDistance
        (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T)
        (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi
          (mixedColumnBranchPaste u sigma psi omega) T) = 0 := by
  rw [hammingDistance_mixedCross_columnBranchReplacement]
  exact mixedColumnBranchHalfDisagreement_paste_left_eq_zero
    u sigma psi omega

/-- The column sketch whose column function pastes the column function `psi` of a mixed cross with
the column function `omega` of a column sketch in the same direction is within the sum of the two
crosses' distances to `g`. It uses `psi` on the active half of the mixed cross and `omega` on the
half where the mixed cross uses its row branch. -/
theorem hammingDistance_columnSketch_mixedPurePaste_le_commonAmbient
    {p q : ℕ} (u : NonzeroVector p) (v : NonzeroVector q)
    (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi omega : (Fin p → F2) → Sign)
    (g : MatrixSpace p q → Sign) :
    hammingDistance
        (fun T ↦ Cross.columnSketch v.1
          (mixedColumnBranchPaste u sigma psi omega) T) g ≤
      hammingDistance
          (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T) g +
        hammingDistance (fun T ↦ Cross.columnSketch v.1 omega T) g := by
  let G : Cross p q :=
    Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi
  let H : Cross p q := Cross.columnSketch v.1 omega
  let K : Cross p q :=
    Cross.columnSketch v.1 (mixedColumnBranchPaste u sigma psi omega)
  have hpoint : ∀ T : MatrixSpace p q,
      (if K T = g T then 0 else (1 : ℝ)) ≤
        (if G T = g T then 0 else 1) +
          (if H T = g T then 0 else 1) := by
    intro T
    have hcompat :=
      dotProduct_rowReadout_eq_dotProduct_columnReadout u.1 v.1 T
    by_cases hcolumn : dotProduct u.1 (columnReadout T v.1) = sigma
    · have hKH : K T = H T := by
        simp [K, H, mixedColumnBranchPaste, hcolumn]
      rw [hKH]
      by_cases hH : H T = g T
      · by_cases hG : G T = g T
        · simp [hH, hG]
        · simp [hH, hG]
      · simp [hH]
        positivity
    · have hbranch : dotProduct v.1 (rowReadout u.1 T) ≠ sigma := by
        rw [hcompat]
        exact hcolumn
      have hKG : K T = G T := by
        rw [Cross.mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ hbranch]
        simp [K, mixedColumnBranchPaste, hcolumn]
      rw [hKG]
      by_cases hG : G T = g T
      · by_cases hH : H T = g T
        · simp [hG, hH]
        · simp [hG, hH]
      · simp [hG]
        positivity
  have havg := Probability.avg_le_avg hpoint
  rw [Probability.avg_add] at havg
  change hammingDistance (fun T ↦ K T) g ≤
      hammingDistance (fun T ↦ G T) g +
        hammingDistance (fun T ↦ H T) g at havg
  exact havg

/-- Two mixed crosses with the same column direction admit one common column function `kappa`:
installing it leaves the first cross pointwise unchanged and moves the second by at most the sum of
the two crosses' distances to `g`. -/
theorem exists_commonColumnBranch_for_mixedCrosses_le_commonAmbient
    {p q : ℕ} (u w : NonzeroVector p) (v : NonzeroVector q)
    (sigma tau : F2)
    (phi gamma : (Fin q → F2) → Sign)
    (psi omega : (Fin p → F2) → Sign)
    (g : MatrixSpace p q → Sign) :
    ∃ kappa : (Fin p → F2) → Sign,
      (∀ T : MatrixSpace p q,
        Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T =
          Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi kappa T) ∧
        hammingDistance
            (fun T ↦ Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma omega T)
            (fun T ↦ Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma kappa T) ≤
          hammingDistance
              (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T) g +
            hammingDistance
              (fun T ↦ Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma omega T) g := by
  refine ⟨mixedColumnBranchPaste u sigma psi omega, ?_, ?_⟩
  · intro T
    exact mixedCross_columnBranchPaste_apply u v sigma phi psi omega T
  · rw [hammingDistance_mixedCross_columnBranchReplacement]
    rw [mixedColumnBranchHalfDisagreement_paste_right_eq_intersection]
    exact mixedColumnBranchIntersectionDisagreement_le_commonAmbient
      u w v sigma tau phi gamma psi omega g

/-- Two crosses `G`, `H` with the same column direction `v` admit one common column function
`kappa`: `replaceColumnBranch G kappa` is at distance `0` from `G`, and
`replaceColumnBranch H kappa` is within `hammingDistance G g + hammingDistance H g` of `H`. -/
theorem exists_common_replacedColumnBranch_of_columnDirection_eq
    {p q : ℕ} (G H : Cross p q) (v : NonzeroVector q)
    (hGColumn : G.columnDirection? = some v)
    (hHColumn : H.columnDirection? = some v)
    (g : MatrixSpace p q → Sign) :
    ∃ kappa : (Fin p → F2) → Sign,
      hammingDistance (fun T ↦ G T)
          (fun T ↦ replaceColumnBranch G kappa T) = 0 ∧
        hammingDistance (fun T ↦ H T)
            (fun T ↦ replaceColumnBranch H kappa T) ≤
          hammingDistance (fun T ↦ G T) g +
            hammingDistance (fun T ↦ H T) g := by
  rcases column_or_mixed_constructor_of_columnDirection_eq G v hGColumn with
    ⟨psi, hGConstructor⟩ |
      ⟨u, sigma, phi, psi, hGConstructor⟩
  · rcases column_or_mixed_constructor_of_columnDirection_eq H v hHColumn with
      ⟨omega, hHConstructor⟩ |
        ⟨w, tau, gamma, omega, hHConstructor⟩
    · subst G
      subst H
      refine ⟨psi, ?_, ?_⟩
      · simp [replaceColumnBranch]
      · change hammingDistance
            (fun T ↦ Cross.columnSketch v.1 omega T)
            (fun T ↦ Cross.columnSketch v.1 psi T) ≤
          hammingDistance (fun T ↦ Cross.columnSketch v.1 psi T) g +
            hammingDistance (fun T ↦ Cross.columnSketch v.1 omega T) g
        rw [hammingDistance_columnSketch_eq_branch]
        rw [hammingDistance_symm]
        exact hammingDistance_columnBranches_le_commonAmbient
          v psi omega g
    · subst G
      subst H
      refine ⟨psi, ?_, ?_⟩
      · simp [replaceColumnBranch]
      · change hammingDistance
            (fun T ↦ Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma omega T)
            (fun T ↦ Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma psi T) ≤
          hammingDistance (fun T ↦ Cross.columnSketch v.1 psi T) g +
            hammingDistance
              (fun T ↦ Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma omega T) g
        rw [hammingDistance_mixedCross_columnBranchReplacement]
        have hbound := mixedColumnBranchHalfDisagreement_le_commonAmbient
          w v tau gamma omega psi g
        rw [add_comm] at hbound
        exact hbound
  · rcases column_or_mixed_constructor_of_columnDirection_eq H v hHColumn with
      ⟨omega, hHConstructor⟩ |
        ⟨w, tau, gamma, omega, hHConstructor⟩
    · subst G
      subst H
      let kappa := mixedColumnBranchPaste u sigma psi omega
      refine ⟨kappa, ?_, ?_⟩
      · exact hammingDistance_mixedCross_columnBranchPaste_eq_zero
          u v sigma phi psi omega
      · change hammingDistance
            (fun T ↦ Cross.columnSketch v.1 omega T)
            (fun T ↦ Cross.columnSketch v.1 kappa T) ≤
          hammingDistance
              (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T) g +
            hammingDistance (fun T ↦ Cross.columnSketch v.1 omega T) g
        rw [hammingDistance_columnSketch_eq_branch]
        rw [hammingDistance_symm]
        change hammingDistance
            (mixedColumnBranchPaste u sigma psi omega) omega ≤ _
        rw [hammingDistance_mixedColumnBranchPaste_right_eq_halfDisagreement]
        exact mixedColumnBranchHalfDisagreement_le_commonAmbient
          u v sigma phi psi omega g
    · subst G
      subst H
      let kappa := mixedColumnBranchPaste u sigma psi omega
      refine ⟨kappa, ?_, ?_⟩
      · exact hammingDistance_mixedCross_columnBranchPaste_eq_zero
          u v sigma phi psi omega
      · change hammingDistance
            (fun T ↦ Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma omega T)
            (fun T ↦ Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma kappa T) ≤
          hammingDistance
              (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T) g +
            hammingDistance
              (fun T ↦ Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma omega T) g
        rw [hammingDistance_mixedCross_columnBranchReplacement]
        change mixedColumnBranchHalfDisagreement w tau omega
            (mixedColumnBranchPaste u sigma psi omega) ≤ _
        rw [mixedColumnBranchHalfDisagreement_paste_right_eq_intersection]
        exact mixedColumnBranchIntersectionDisagreement_le_commonAmbient
          u w v sigma tau phi gamma psi omega g

/-- For two mixed crosses with the same column direction there is a column function `kappa` that
agrees with the first column function on the first active half and whose disagreement with the
second column function on the second active half is at most the sum of the two crosses' distances
to `g`. -/
theorem exists_mixedColumnBranchPaste_with_activeHalfDisagreements_le
    {p q : ℕ} (u w : NonzeroVector p) (v : NonzeroVector q)
    (sigma tau : F2)
    (phi gamma : (Fin q → F2) → Sign)
    (psi omega : (Fin p → F2) → Sign)
    (g : MatrixSpace p q → Sign) :
    ∃ kappa : (Fin p → F2) → Sign,
      mixedColumnBranchHalfDisagreement u sigma psi kappa = 0 ∧
        mixedColumnBranchHalfDisagreement w tau omega kappa ≤
          hammingDistance
              (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T) g +
            hammingDistance
              (fun T ↦ Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma omega T) g := by
  refine ⟨mixedColumnBranchPaste u sigma psi omega, ?_, ?_⟩
  · exact mixedColumnBranchHalfDisagreement_paste_left_eq_zero
      u sigma psi omega
  · rw [mixedColumnBranchHalfDisagreement_paste_right_eq_intersection]
    exact mixedColumnBranchIntersectionDisagreement_le_commonAmbient
      u w v sigma tau phi gamma psi omega g

/-- For a mixed cross and a column sketch with the same column direction there is a column
function `kappa` that agrees with the mixed cross's column function on its active half and is
within the sum of the two crosses' distances to `g` of the sketch's column function `omega`. -/
theorem exists_mixedPureColumnBranchPaste_with_disagreements_le
    {p q : ℕ} (u : NonzeroVector p) (v : NonzeroVector q)
    (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi omega : (Fin p → F2) → Sign)
    (g : MatrixSpace p q → Sign) :
    ∃ kappa : (Fin p → F2) → Sign,
      mixedColumnBranchHalfDisagreement u sigma psi kappa = 0 ∧
        hammingDistance kappa omega ≤
          hammingDistance
              (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T) g +
            hammingDistance (fun T ↦ Cross.columnSketch v.1 omega T) g := by
  refine ⟨mixedColumnBranchPaste u sigma psi omega, ?_, ?_⟩
  · exact mixedColumnBranchHalfDisagreement_paste_left_eq_zero
      u sigma psi omega
  · rw [hammingDistance_mixedColumnBranchPaste_right_eq_halfDisagreement]
    exact mixedColumnBranchHalfDisagreement_le_commonAmbient
      u v sigma phi psi omega g

end Cross

end
end Grassmann.BilinearForms
