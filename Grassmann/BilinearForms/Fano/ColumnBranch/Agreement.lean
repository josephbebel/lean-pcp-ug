import Grassmann.BilinearForms.Fano.MarkedCut.Assembly

/-!
# Agreement of column branches of two crosses

If two generalized crosses `G H : Cross p q` have the same nonzero column direction `v`, each is a
column sketch `columnSketch v ψ` or a mixed cross with column direction `v`, and both evaluate a
matrix `T` through a column function applied to the column readout `c = T v`. For a mixed cross
with row direction `u` and bit `σ`, the column function is used exactly on the half `u ⬝ c ≠ σ`.

This file bounds the disagreement of the two column functions, on the set of readouts where both
crosses use them, by the sum of the Hamming distances of `G` and `H` to a common sign function
`g`. The main result is `Cross.columnBranchAgreement_of_columnDirection_eq`, which covers the four
constructor pairings.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



namespace Cross

/-- A cross with column direction `v` is either a column sketch `columnSketch v ψ` or a mixed cross
with column direction `v`. -/
theorem column_or_mixed_constructor_of_columnDirection_eq
    {p q : ℕ} (G : Cross p q) (v : NonzeroVector q)
    (hcolumn : G.columnDirection? = some v) :
    (∃ psi : (Fin p → F2) → Sign,
      G = Cross.columnSketch v.1 psi) ∨
    ∃ (u : NonzeroVector p) (sigma : F2)
        (phi : (Fin q → F2) → Sign) (psi : (Fin p → F2) → Sign),
      G = Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi := by
  cases G with
  | rowSketch u phi =>
      simp [columnDirection?] at hcolumn
  | columnSketch w psi =>
      by_cases hw : w ≠ 0
      · have hwv : (⟨w, hw⟩ : NonzeroVector q) = v := by
          apply Option.some.inj
          simpa [columnDirection?, hw] using hcolumn
        subst v
        exact Or.inl ⟨psi, rfl⟩
      · simp [columnDirection?, hw] at hcolumn
  | mixedCross u w hu hw sigma phi psi =>
      have hwv : (⟨w, hw⟩ : NonzeroVector q) = v := by
        apply Option.some.inj
        exact hcolumn
      subst v
      exact Or.inr ⟨⟨u, hu⟩, sigma, phi, psi, rfl⟩

/-- The fraction of column readouts `c` with `u ⬝ c ≠ σ` and `w ⬝ c ≠ τ` (the readouts on which two
mixed crosses with row data `(u, σ)` and `(w, τ)` both use their column functions) at which
`ψ c ≠ ω c`. -/
def mixedColumnBranchIntersectionDisagreement
    {p : ℕ} (u w : NonzeroVector p) (sigma tau : F2)
    (psi omega : (Fin p → F2) → Sign) : ℝ :=
  Probability.avg (fun c : Fin p → F2 ↦
    if dotProduct u.1 c = sigma then 0
    else if dotProduct w.1 c = tau then 0
    else if psi c = omega c then 0 else 1)

/-- The fraction of column readouts `c` with `u ⬝ c ≠ σ` (the half on which a mixed cross with row
data `(u, σ)` uses its column function) at which `ψ c ≠ ω c`. -/
def mixedColumnBranchHalfDisagreement
    {p : ℕ} (u : NonzeroVector p) (sigma : F2)
    (psi omega : (Fin p → F2) → Sign) : ℝ :=
  Probability.avg (fun c : Fin p → F2 ↦
    if dotProduct u.1 c = sigma then 0
    else if psi c = omega c then 0 else 1)

/-- For two column sketches in the same direction `v`, the Hamming distance between their column
functions is at most the sum of their Hamming distances to a common sign function `g`. -/
theorem hammingDistance_columnBranches_le_commonAmbient
    {p q : ℕ} (v : NonzeroVector q)
    (psi omega : (Fin p → F2) → Sign)
    (g : MatrixSpace p q → Sign) :
    hammingDistance psi omega ≤
      hammingDistance (fun T ↦ Cross.columnSketch v.1 psi T) g +
        hammingDistance (fun T ↦ Cross.columnSketch v.1 omega T) g := by
  let G : Cross p q := Cross.columnSketch v.1 psi
  let H : Cross p q := Cross.columnSketch v.1 omega
  have hpoint : ∀ T : MatrixSpace p q,
      (if psi (columnReadout T v.1) = omega (columnReadout T v.1)
        then (0 : ℝ) else 1) ≤
        (if G T = g T then 0 else 1) +
          (if H T = g T then 0 else 1) := by
    intro T
    by_cases hpsi : psi (columnReadout T v.1) = omega (columnReadout T v.1)
    · simp [hpsi]
      positivity
    · by_cases hG : G T = g T
      · have hH : H T ≠ g T := by
          intro hH
          apply hpsi
          change G T = H T
          exact hG.trans hH.symm
        simp [hpsi, hG, hH]
      · simp [hpsi, hG]
        positivity
  have havg := Probability.avg_le_avg hpoint
  rw [avg_comp_nonzeroColumnReadout v
    (fun c ↦ if psi c = omega c then 0 else 1), Probability.avg_add] at havg
  change hammingDistance psi omega ≤
    hammingDistance (fun T ↦ G T) g + hammingDistance (fun T ↦ H T) g at havg
  exact havg

/-- For a mixed cross with column direction `v` and column function `ψ` and the column sketch
`columnSketch v ω`, the disagreement of `ψ` and `ω` on the half where the mixed cross uses its
column function is at most the sum of the two crosses' Hamming distances to `g`. -/
theorem mixedColumnBranchHalfDisagreement_le_commonAmbient
    {p q : ℕ} (u : NonzeroVector p) (v : NonzeroVector q)
    (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi omega : (Fin p → F2) → Sign)
    (g : MatrixSpace p q → Sign) :
    mixedColumnBranchHalfDisagreement u sigma psi omega ≤
      hammingDistance
          (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T) g +
        hammingDistance (fun T ↦ Cross.columnSketch v.1 omega T) g := by
  let G : Cross p q :=
    Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi
  let H : Cross p q := Cross.columnSketch v.1 omega
  let disagreement : (Fin p → F2) → ℝ := fun c ↦
    if dotProduct u.1 c = sigma then 0
    else if psi c = omega c then 0 else 1
  have hpoint : ∀ T : MatrixSpace p q,
      disagreement (columnReadout T v.1) ≤
        (if G T = g T then 0 else 1) +
          (if H T = g T then 0 else 1) := by
    intro T
    have hcompat :=
      dotProduct_rowReadout_eq_dotProduct_columnReadout u.1 v.1 T
    by_cases huColumn : dotProduct u.1 (columnReadout T v.1) = sigma
    · simp [disagreement, huColumn]
      positivity
    · have huBranch : dotProduct v.1 (rowReadout u.1 T) ≠ sigma := by
        rw [hcompat]
        exact huColumn
      have hEvalG := Cross.mixedCross_apply_of_branch_ne
        u.1 v.1 u.2 v.2 sigma phi psi T huBranch
      by_cases hpsi : psi (columnReadout T v.1) = omega (columnReadout T v.1)
      · simp [disagreement, huColumn, hpsi]
        positivity
      · by_cases hG : G T = g T
        · have hH : H T ≠ g T := by
            intro hH
            apply hpsi
            rw [← hEvalG]
            exact hG.trans hH.symm
          simp [disagreement, huColumn, hpsi, hG, hH]
        · simp [disagreement, huColumn, hpsi, hG]
          positivity
  have havg := Probability.avg_le_avg hpoint
  rw [avg_comp_nonzeroColumnReadout v disagreement, Probability.avg_add] at havg
  change mixedColumnBranchHalfDisagreement u sigma psi omega ≤
      hammingDistance (fun T ↦ G T) g + hammingDistance (fun T ↦ H T) g at havg
  exact havg

/-- For two mixed crosses with the same column direction `v` and column functions `ψ`, `ω`, the
disagreement of `ψ` and `ω` on the readouts where both use their column functions is at most the
sum of the two crosses' Hamming distances to `g`. -/
theorem mixedColumnBranchIntersectionDisagreement_le_commonAmbient
    {p q : ℕ} (u w : NonzeroVector p) (v : NonzeroVector q)
    (sigma tau : F2)
    (phi gamma : (Fin q → F2) → Sign)
    (psi omega : (Fin p → F2) → Sign)
    (g : MatrixSpace p q → Sign) :
    mixedColumnBranchIntersectionDisagreement u w sigma tau psi omega ≤
      hammingDistance
          (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T) g +
        hammingDistance
          (fun T ↦ Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma omega T) g := by
  let G : Cross p q :=
    Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi
  let H : Cross p q :=
    Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma omega
  let disagreement : (Fin p → F2) → ℝ := fun c ↦
    if dotProduct u.1 c = sigma then 0
    else if dotProduct w.1 c = tau then 0
    else if psi c = omega c then 0 else 1
  have hpoint : ∀ T : MatrixSpace p q,
      disagreement (columnReadout T v.1) ≤
        (if G T = g T then 0 else 1) +
          (if H T = g T then 0 else 1) := by
    intro T
    have huCompat :=
      dotProduct_rowReadout_eq_dotProduct_columnReadout u.1 v.1 T
    have hwCompat :=
      dotProduct_rowReadout_eq_dotProduct_columnReadout w.1 v.1 T
    by_cases huColumn : dotProduct u.1 (columnReadout T v.1) = sigma
    · simp [disagreement, huColumn]
      positivity
    · by_cases hwColumn : dotProduct w.1 (columnReadout T v.1) = tau
      · simp [disagreement, huColumn, hwColumn]
        positivity
      · have huBranch : dotProduct v.1 (rowReadout u.1 T) ≠ sigma := by
          rw [huCompat]
          exact huColumn
        have hwBranch : dotProduct v.1 (rowReadout w.1 T) ≠ tau := by
          rw [hwCompat]
          exact hwColumn
        have hEvalG := Cross.mixedCross_apply_of_branch_ne
          u.1 v.1 u.2 v.2 sigma phi psi T huBranch
        have hEvalH := Cross.mixedCross_apply_of_branch_ne
          w.1 v.1 w.2 v.2 tau gamma omega T hwBranch
        by_cases hpsi : psi (columnReadout T v.1) = omega (columnReadout T v.1)
        · simp [disagreement, huColumn, hwColumn, hpsi]
          positivity
        · by_cases hG : G T = g T
          · have hH : H T ≠ g T := by
              intro hH
              apply hpsi
              rw [← hEvalG, ← hEvalH]
              exact hG.trans hH.symm
            simp [disagreement, huColumn, hwColumn, hpsi, hG, hH]
          · simp [disagreement, huColumn, hwColumn, hpsi, hG]
            positivity
  have havg := Probability.avg_le_avg hpoint
  rw [avg_comp_nonzeroColumnReadout v disagreement, Probability.avg_add] at havg
  change mixedColumnBranchIntersectionDisagreement u w sigma tau psi omega ≤
      hammingDistance (fun T ↦ G T) g + hammingDistance (fun T ↦ H T) g at havg
  exact havg

/-- Two crosses `G`, `H` with the same column direction `v`. In each of the four constructor
pairings (column/column, mixed/column, column/mixed, mixed/mixed) the constructors are exhibited,
and the disagreement of the two column functions on the readouts where both are used is at most
`hammingDistance G g + hammingDistance H g`. -/
theorem columnBranchAgreement_of_columnDirection_eq
    {p q : ℕ} (G H : Cross p q) (v : NonzeroVector q)
    (hGColumn : G.columnDirection? = some v)
    (hHColumn : H.columnDirection? = some v)
    (g : MatrixSpace p q → Sign) :
    (∃ psi omega : (Fin p → F2) → Sign,
      G = Cross.columnSketch v.1 psi ∧
        H = Cross.columnSketch v.1 omega ∧
        hammingDistance psi omega ≤
          hammingDistance (fun T ↦ G T) g +
            hammingDistance (fun T ↦ H T) g) ∨
    (∃ (u : NonzeroVector p) (sigma : F2)
        (phi : (Fin q → F2) → Sign) (psi omega : (Fin p → F2) → Sign),
      G = Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi ∧
        H = Cross.columnSketch v.1 omega ∧
        mixedColumnBranchHalfDisagreement u sigma psi omega ≤
          hammingDistance (fun T ↦ G T) g +
            hammingDistance (fun T ↦ H T) g) ∨
    (∃ (w : NonzeroVector p) (tau : F2)
        (gamma : (Fin q → F2) → Sign) (psi omega : (Fin p → F2) → Sign),
      G = Cross.columnSketch v.1 psi ∧
        H = Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma omega ∧
        mixedColumnBranchHalfDisagreement w tau omega psi ≤
          hammingDistance (fun T ↦ G T) g +
            hammingDistance (fun T ↦ H T) g) ∨
    ∃ (u w : NonzeroVector p) (sigma tau : F2)
        (phi gamma : (Fin q → F2) → Sign)
        (psi omega : (Fin p → F2) → Sign),
      G = Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi ∧
        H = Cross.mixedCross w.1 v.1 w.2 v.2 tau gamma omega ∧
        mixedColumnBranchIntersectionDisagreement u w sigma tau psi omega ≤
          hammingDistance (fun T ↦ G T) g +
            hammingDistance (fun T ↦ H T) g := by
  rcases column_or_mixed_constructor_of_columnDirection_eq G v hGColumn with
    ⟨psi, hGConstructor⟩ |
      ⟨u, sigma, phi, psi, hGConstructor⟩
  · rcases column_or_mixed_constructor_of_columnDirection_eq H v hHColumn with
      ⟨omega, hHConstructor⟩ |
        ⟨w, tau, gamma, omega, hHConstructor⟩
    · left
      refine ⟨psi, omega, hGConstructor, hHConstructor, ?_⟩
      have hbound := hammingDistance_columnBranches_le_commonAmbient
        v psi omega g
      rw [← hGConstructor, ← hHConstructor] at hbound
      exact hbound
    · right
      right
      left
      refine ⟨w, tau, gamma, psi, omega,
        hGConstructor, hHConstructor, ?_⟩
      have hbound := mixedColumnBranchHalfDisagreement_le_commonAmbient
        w v tau gamma omega psi g
      rw [← hHConstructor, ← hGConstructor] at hbound
      rw [add_comm] at hbound
      exact hbound
  · rcases column_or_mixed_constructor_of_columnDirection_eq H v hHColumn with
      ⟨omega, hHConstructor⟩ |
        ⟨w, tau, gamma, omega, hHConstructor⟩
    · right
      left
      refine ⟨u, sigma, phi, psi, omega,
        hGConstructor, hHConstructor, ?_⟩
      have hbound := mixedColumnBranchHalfDisagreement_le_commonAmbient
        u v sigma phi psi omega g
      rw [← hGConstructor, ← hHConstructor] at hbound
      exact hbound
    · right
      right
      right
      refine ⟨u, w, sigma, tau, phi, gamma, psi, omega,
        hGConstructor, hHConstructor, ?_⟩
      have hbound := mixedColumnBranchIntersectionDisagreement_le_commonAmbient
        u w v sigma tau phi gamma psi omega g
      rw [← hGConstructor, ← hHConstructor] at hbound
      exact hbound

end Cross

end
end Grassmann.BilinearForms
