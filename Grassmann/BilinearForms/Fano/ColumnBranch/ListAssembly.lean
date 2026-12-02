import Grassmann.BilinearForms.Fano.ColumnBranch.FinitePaste

/-!
# A common column function for a list of crosses with one column direction

A list of at most seven generalized crosses with the same column direction `v` either contains a
column sketch `columnSketch v ω`, whose column function `ω` is then installed in every member, or
consists of mixed crosses only, in which case the priority paste of
`Cross.mixedColumnCellPriorityPaste` is installed. Either way every member moves by at most `7`
times the total Hamming distance of the list to a common sign function `g`
(`Cross.exists_commonColumnBranch_for_columnDirectionList`).

Applied to the local crosses of the Fano planes, this gives one common column function for every
column-connected set of planes on the column side of the marked cut, in particular for each
component `fanoColumnComponentPlanes localCross root`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

namespace Cross

/-- If the plane `n` has Fano column type `v`, the column direction of `localCross n` is `v`. -/
theorem columnDirection_eq_of_FanoColumnPlaneType
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (n : NonzeroVector 3) (v : NonzeroVector q)
    (hcolumn : FanoColumnPlaneType localCross n v) :
    (localCross n).columnDirection? = some v := by
  have hcard := two_le_card_fanoNonRowAlignedPoints (localCross n) n
  have hnonempty : (localCross n).fanoNonRowAlignedPoints n ≠ ∅ := by
    intro hempty
    rw [hempty] at hcard
    simp at hcard
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hnonempty
  have hxNotAligned : (localCross n).rowDirection? ≠ some x.1 := by
    simpa [fanoNonRowAlignedPoints] using hx
  rcases hcolumn x hxNotAligned with
    ⟨a, beta, hdirection, hprofile, hbeta, ha⟩
  exact hdirection

/-- The sum over a list of crosses of their Hamming distances to `g`. -/
def crossListTotalAmbientError
    {p q : ℕ} (crosses : List (Cross p q))
    (g : MatrixSpace p q → Sign) : ℝ :=
  (crosses.map (fun G ↦ hammingDistance (fun T ↦ G T) g)).sum

/-- The total distance of a list of crosses to `g` is nonnegative. -/
theorem crossListTotalAmbientError_nonneg
    {p q : ℕ} (crosses : List (Cross p q))
    (g : MatrixSpace p q → Sign) :
    0 ≤ crossListTotalAmbientError crosses g := by
  induction crosses with
  | nil => simp [crossListTotalAmbientError]
  | cons G crosses ih =>
      simp only [crossListTotalAmbientError, List.map_cons, List.sum_cons]
      exact add_nonneg (hammingDistance_nonneg _ _) ih

/-- The distance from any member of a list to `g` is at most the list's total distance to `g`. -/
theorem hammingDistance_le_crossListTotalAmbientError_of_mem
    {p q : ℕ} (crosses : List (Cross p q)) (G : Cross p q)
    (g : MatrixSpace p q → Sign) (hG : G ∈ crosses) :
    hammingDistance (fun T ↦ G T) g ≤
      crossListTotalAmbientError crosses g := by
  induction crosses with
  | nil => simp at hG
  | cons H crosses ih =>
      simp only [List.mem_cons] at hG
      rcases hG with rfl | hG
      · simp only [crossListTotalAmbientError, List.map_cons, List.sum_cons]
        exact le_add_of_nonneg_right
          (crossListTotalAmbientError_nonneg crosses g)
      · have htail := ih hG
        simp only [crossListTotalAmbientError, List.map_cons, List.sum_cons]
        exact htail.trans (le_add_of_nonneg_left (hammingDistance_nonneg _ _))

/-- The total distance of a list of mixed cells to `g` equals that of the list of their mixed
crosses. -/
theorem mixedColumnCellTotalAmbientError_eq_crossList
    {p q : ℕ} (cells : List (MixedColumnCell p q))
    (v : NonzeroVector q) (g : MatrixSpace p q → Sign) :
    mixedColumnCellTotalAmbientError cells v g =
      crossListTotalAmbientError
        (cells.map (fun cell ↦ cell.toCross v)) g := by
  induction cells with
  | nil => simp [mixedColumnCellTotalAmbientError, crossListTotalAmbientError]
  | cons cell cells ih =>
      change hammingDistance (cell.eval v) g +
          mixedColumnCellTotalAmbientError cells v g =
        hammingDistance (fun T ↦ cell.toCross v T) g +
          crossListTotalAmbientError
            (cells.map (fun prior ↦ prior.toCross v)) g
      rw [ih]
      congr 1

/-- Installing the column function `omega` of a column sketch with direction `v` in any cross with
column direction `v` moves it by at most the sum of the two crosses' distances to `g`. -/
theorem hammingDistance_replaceColumnBranch_with_pureAnchor_le
    {p q : ℕ} (G : Cross p q) (v : NonzeroVector q)
    (omega : (Fin p → F2) → Sign)
    (hGColumn : G.columnDirection? = some v)
    (g : MatrixSpace p q → Sign) :
    hammingDistance (fun T ↦ G T)
        (fun T ↦ replaceColumnBranch G omega T) ≤
      hammingDistance (fun T ↦ G T) g +
        hammingDistance (fun T ↦ Cross.columnSketch v.1 omega T) g := by
  rcases column_or_mixed_constructor_of_columnDirection_eq G v hGColumn with
    ⟨psi, hconstructor⟩ | ⟨u, sigma, phi, psi, hconstructor⟩
  · subst G
    change hammingDistance
          (fun T ↦ Cross.columnSketch v.1 psi T)
          (fun T ↦ Cross.columnSketch v.1 omega T) ≤ _
    rw [hammingDistance_columnSketch_eq_branch]
    exact hammingDistance_columnBranches_le_commonAmbient v psi omega g
  · subst G
    change hammingDistance
          (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T)
          (fun T ↦ Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi omega T) ≤ _
    rw [hammingDistance_mixedCross_columnBranchReplacement]
    exact mixedColumnBranchHalfDisagreement_le_commonAmbient
      u v sigma phi psi omega g

/-- A list of crosses that all have column direction `v` either contains a column sketch
`columnSketch v ω`, or is the list of mixed crosses of a list of mixed cells. -/
theorem columnDirectionList_pureAnchor_or_mixedCells
    {p q : ℕ} (crosses : List (Cross p q)) (v : NonzeroVector q)
    (hcolumn : ∀ G ∈ crosses, G.columnDirection? = some v) :
    (∃ omega : (Fin p → F2) → Sign,
      Cross.columnSketch v.1 omega ∈ crosses) ∨
    ∃ cells : List (MixedColumnCell p q),
      cells.map (fun cell ↦ cell.toCross v) = crosses := by
  induction crosses with
  | nil =>
      right
      exact ⟨[], rfl⟩
  | cons G crosses ih =>
      have hGColumn : G.columnDirection? = some v := hcolumn G (by simp)
      have htail : ∀ H ∈ crosses, H.columnDirection? = some v := by
        intro H hH
        exact hcolumn H (by simp [hH])
      rcases column_or_mixed_constructor_of_columnDirection_eq G v hGColumn with
        ⟨omega, hconstructor⟩ | ⟨u, sigma, phi, psi, hconstructor⟩
      · left
        subst G
        exact ⟨omega, by simp⟩
      · subst G
        rcases ih htail with ⟨omega, homega⟩ | ⟨cells, hcells⟩
        · left
          exact ⟨omega, by simp [homega]⟩
        · right
          let cell : MixedColumnCell p q :=
            { rowDirection := u
              branchBit := sigma
              rowBranch := phi
              columnBranch := psi }
          refine ⟨cell :: cells, ?_⟩
          change cell.toCross v :: cells.map (fun prior ↦ prior.toCross v) =
            Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi :: crosses
          rw [hcells]
          rfl

/-- For a list of at most seven crosses that all have column direction `v`, there is one column
function `kappa` such that replacing the column function of each member by `kappa` moves it by at
most `7` times the list's total distance to `g`. -/
theorem exists_commonColumnBranch_for_columnDirectionList
    {p q : ℕ} (crosses : List (Cross p q)) (v : NonzeroVector q)
    (hcolumn : ∀ G ∈ crosses, G.columnDirection? = some v)
    (hcard : crosses.length ≤ 7)
    (g : MatrixSpace p q → Sign) :
    ∃ kappa : (Fin p → F2) → Sign,
      ∀ G ∈ crosses,
        hammingDistance (fun T ↦ G T)
            (fun T ↦ replaceColumnBranch G kappa T) ≤
          7 * crossListTotalAmbientError crosses g := by
  rcases columnDirectionList_pureAnchor_or_mixedCells crosses v hcolumn with
    ⟨omega, homega⟩ | ⟨cells, hcells⟩
  · refine ⟨omega, ?_⟩
    intro G hG
    have hreplace :=
      hammingDistance_replaceColumnBranch_with_pureAnchor_le
        G v omega (hcolumn G hG) g
    have hGLe :=
      hammingDistance_le_crossListTotalAmbientError_of_mem crosses G g hG
    have hanchorLe :=
      hammingDistance_le_crossListTotalAmbientError_of_mem crosses
        (Cross.columnSketch v.1 omega) g homega
    have htotalNonneg := crossListTotalAmbientError_nonneg crosses g
    linarith
  · subst crosses
    let fallback : (Fin p → F2) → Sign :=
      fun _ ↦ ⟨1, Or.inr rfl⟩
    let kappa := mixedColumnCellPriorityPaste cells fallback
    refine ⟨kappa, ?_⟩
    intro G hG
    simp only [List.mem_map] at hG
    rcases hG with ⟨cell, hcell, rfl⟩
    rcases List.mem_iff_append.mp hcell with ⟨before, after, rfl⟩
    have hcellCard : (before ++ cell :: after).length ≤ 7 := by
      simpa using hcard
    have hreplace :=
      hammingDistance_fullPriorityPasteReplacement_le_seven_mul_totalError
        before after cell v fallback g hcellCard
    change hammingDistance (cell.eval v)
        (cell.evalWithColumnBranch v kappa) ≤
      7 * crossListTotalAmbientError
        ((before ++ cell :: after).map (fun prior ↦ prior.toCross v)) g
    rw [← mixedColumnCellTotalAmbientError_eq_crossList]
    exact hreplace

/-- Let `root` have column type `v` and let `component` be a set of column-side planes that are
all `FanoColumnConnected` to `root`. Under the residual and overlap bounds there is one column
function `kappa` such that replacing the column function of each local cross in `component` by
`kappa` moves it by at most `7` times the total distance of these local crosses to `g`. -/
theorem exists_commonColumnBranch_for_FanoColumnConnectedFinset
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504)
    (root : NonzeroVector 3) (v : NonzeroVector q)
    (hrootColumn : FanoColumnPlaneType localCross root v)
    (component : Finset (NonzeroVector 3))
    (houtside : ∀ m ∈ component, m ∉ fanoOffsetTypePlanes localCross)
    (hconnected : ∀ m ∈ component,
      FanoColumnConnected localCross m root) :
    ∃ kappa : (Fin 3 → F2) → Sign,
      ∀ m ∈ component,
        hammingDistance (fun T ↦ localCross m T)
            (fun T ↦ replaceColumnBranch (localCross m) kappa T) ≤
          7 * crossListTotalAmbientError
            (component.toList.map localCross) g := by
  let crosses : List (Cross 3 q) := component.toList.map localCross
  have hcrossColumn : ∀ G ∈ crosses, G.columnDirection? = some v := by
    intro G hG
    rcases List.mem_map.mp hG with ⟨m, hmList, rfl⟩
    have hm : m ∈ component := by
      simpa using hmList
    have hcolumn :=
      (fanoOffsetTypePlanes_column_and_rowAligned_cut
        localCross hresidual hoverlap).1
    obtain ⟨w, hmColumn⟩ := hcolumn m (houtside m hm)
    have hwv := columnDirections_eq_of_FanoColumnConnected
      localCross hresidual hoverlap m root w v
        (hconnected m hm) hmColumn hrootColumn
    subst w
    exact columnDirection_eq_of_FanoColumnPlaneType
      localCross m v hmColumn
  have hcrossCard : crosses.length ≤ 7 := by
    have hcard := Finset.card_le_univ component
    rw [card_nonzeroVector_three] at hcard
    simpa [crosses] using hcard
  obtain ⟨kappa, hkappa⟩ :=
    exists_commonColumnBranch_for_columnDirectionList
      crosses v hcrossColumn hcrossCard g
  refine ⟨kappa, ?_⟩
  intro m hm
  apply hkappa (localCross m)
  change localCross m ∈ component.toList.map localCross
  exact List.mem_map.mpr ⟨m, by simpa using hm, rfl⟩

/-- The column-side planes (outside `fanoOffsetTypePlanes`) that are `FanoColumnConnected` to
`root`. -/
def fanoColumnComponentPlanes
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (root : NonzeroVector 3) : Finset (NonzeroVector 3) :=
  Finset.univ.filter (fun m ↦
    m ∉ fanoOffsetTypePlanes localCross ∧
      FanoColumnConnected localCross m root)

/-- The component `fanoColumnComponentPlanes localCross root` of a plane `root` of column type `v`
has one common column function, installed in each member at cost at most `7` times the
component's total distance to `g`. -/
theorem exists_commonColumnBranch_for_FanoColumnComponent
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504)
    (root : NonzeroVector 3) (v : NonzeroVector q)
    (hrootColumn : FanoColumnPlaneType localCross root v) :
    ∃ kappa : (Fin 3 → F2) → Sign,
      ∀ m ∈ fanoColumnComponentPlanes localCross root,
        hammingDistance (fun T ↦ localCross m T)
            (fun T ↦ replaceColumnBranch (localCross m) kappa T) ≤
          7 * crossListTotalAmbientError
            ((fanoColumnComponentPlanes localCross root).toList.map localCross)
            g := by
  apply exists_commonColumnBranch_for_FanoColumnConnectedFinset
    localCross g hresidual hoverlap root v hrootColumn
  · intro m hm
    exact (Finset.mem_filter.mp hm).2.1
  · intro m hm
    exact (Finset.mem_filter.mp hm).2.2

end Cross

end
end Grassmann.BilinearForms
