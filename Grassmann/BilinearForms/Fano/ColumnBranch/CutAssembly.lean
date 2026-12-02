import Grassmann.BilinearForms.Fano.ColumnBranch.ListAssembly

/-!
# Common column functions on the components of the marked Fano cut

Throughout, `localCross : NonzeroVector 3 → Cross 3 q` assigns a generalized cross to each of the
seven planes of `F₂³` (indexed by their normals), `g` is a sign function on `3 × q` matrices, and
`ε` denotes the average over the seven planes of the Hamming distance from `localCross m` to `g`.
Under the residual bound `fanoAverageConditionalResidual localCross < 1/84` and the overlap bound
`fanoLocalCrossAverageOverlapDisagreement localCross < 1/504`, the planes outside
`fanoOffsetTypePlanes` (the column side of the marked cut) fall into `FanoColumnConnected`
components, met by a family of one, two or three pairwise disconnected representatives.

This file gives each component one common column function `κ`: replacing the column function of
every member by `κ` (`replaceColumnBranch`) moves it by at most `49 ε`, and the rewritten
representative is within `56 ε` of `g`. This is proved for a single component
(`exists_commonColumnBranch_for_FanoColumnComponent_le_average`) and then in the cases of one, two
and three representatives. In the two- and three-representative cases the file also records the
row or mixed cross (within `343 ε` of `g`), or the pure sketch (within `35 ε`), that the component
geometry produces.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

namespace Cross

/-- For any set of planes, the sum of the Hamming distances from their local crosses to `g` is at
most `7` times the average of this distance over all seven planes. -/
theorem crossListTotalAmbientError_fanoSubset_le_seven_mul_average
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign) (planes : Finset (NonzeroVector 3)) :
    crossListTotalAmbientError (planes.toList.map localCross) g ≤
      7 * Probability.avg (fun m : NonzeroVector 3 ↦
        hammingDistance (fun T ↦ localCross m T) g) := by
  let localError : NonzeroVector 3 → ℝ := fun m ↦
    hammingDistance (fun T ↦ localCross m T) g
  simp only [crossListTotalAmbientError, List.map_map]
  change (planes.toList.map localError).sum ≤ 7 * Probability.avg localError
  have hsubset :
      (∑ m ∈ planes, localError m) ≤
        ∑ m : NonzeroVector 3, localError m := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ planes)
    intro m hmUniv hmOutside
    exact hammingDistance_nonneg _ _
  rw [show (planes.toList.map localError).sum =
      ∑ m ∈ planes, localError m by simp]
  calc
    (∑ m ∈ planes, localError m) ≤
        ∑ m : NonzeroVector 3, localError m := hsubset
    _ = 7 * Probability.avg localError := by
      unfold Probability.avg
      rw [card_nonzeroVector_three]
      ring

/-- Let `root` be a column-side plane of column type `v`. There is one column function `κ` such
that replacing the column function of every plane in the component of `root` by `κ` moves its
cross by at most `49 ε`, and the rewritten cross at `root` is within `56 ε` of `g`, where `ε` is
the average distance from the local crosses to `g`. -/
theorem exists_commonColumnBranch_for_FanoColumnComponent_le_average
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504)
    (root : NonzeroVector 3) (v : NonzeroVector q)
    (hrootColumn : FanoColumnPlaneType localCross root v)
    (hrootOutside : root ∉ fanoOffsetTypePlanes localCross) :
    ∃ kappa : (Fin 3 → F2) → Sign,
      hammingDistance
          (fun T ↦ replaceColumnBranch (localCross root) kappa T) g ≤
        56 * Probability.avg (fun r : NonzeroVector 3 ↦
          hammingDistance (fun T ↦ localCross r T) g) ∧
      ∀ m ∈ fanoColumnComponentPlanes localCross root,
        hammingDistance (fun T ↦ localCross m T)
            (fun T ↦ replaceColumnBranch (localCross m) kappa T) ≤
          49 * Probability.avg (fun r : NonzeroVector 3 ↦
            hammingDistance (fun T ↦ localCross r T) g) := by
  obtain ⟨kappa, hkappa⟩ :=
    exists_commonColumnBranch_for_FanoColumnComponent
      localCross g hresidual hoverlap root v hrootColumn
  have hcomponentError :=
    crossListTotalAmbientError_fanoSubset_le_seven_mul_average
      localCross g (fanoColumnComponentPlanes localCross root)
  have hreplaceGlobal : ∀ m ∈ fanoColumnComponentPlanes localCross root,
      hammingDistance (fun T ↦ localCross m T)
          (fun T ↦ replaceColumnBranch (localCross m) kappa T) ≤
        49 * Probability.avg (fun r : NonzeroVector 3 ↦
          hammingDistance (fun T ↦ localCross r T) g) := by
    intro m hm
    calc
      hammingDistance (fun T ↦ localCross m T)
          (fun T ↦ replaceColumnBranch (localCross m) kappa T) ≤
        7 * crossListTotalAmbientError
          ((fanoColumnComponentPlanes localCross root).toList.map localCross) g :=
        hkappa m hm
      _ ≤ 7 * (7 * Probability.avg (fun r : NonzeroVector 3 ↦
          hammingDistance (fun T ↦ localCross r T) g)) := by
        exact mul_le_mul_of_nonneg_left hcomponentError (by norm_num)
      _ = 49 * Probability.avg (fun r : NonzeroVector 3 ↦
          hammingDistance (fun T ↦ localCross r T) g) := by
        ring
  have hrootComponent :
      root ∈ fanoColumnComponentPlanes localCross root := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ root, hrootOutside, Relation.ReflTransGen.refl⟩
  have hrootReplace := hreplaceGlobal root hrootComponent
  have hrootError := Probability.value_le_card_mul_avg_of_nonneg
    (fun r : NonzeroVector 3 ↦
      hammingDistance (fun T ↦ localCross r T) g)
    (fun r ↦ hammingDistance_nonneg _ _) root
  rw [card_nonzeroVector_three] at hrootError
  norm_num at hrootError
  have htriangle := hammingDistance_triangle
    (fun T ↦ replaceColumnBranch (localCross root) kappa T)
    (fun T ↦ localCross root T) g
  rw [hammingDistance_symm
    (fun T ↦ replaceColumnBranch (localCross root) kappa T)
    (fun T ↦ localCross root T)] at htriangle
  refine ⟨kappa, ?_, hreplaceGlobal⟩
  linarith

/-- The case of a single component representative `n`. There are a column direction `v` and a
column function `κ` such that `localCross n` has column type `v` and its rewrite with `κ` is
within `56 ε` of `g`, and every column-side plane has column type `v` and moves by at most `49 ε`
when its column function is replaced by `κ`. -/
theorem exists_commonColumnBranch_of_componentRepresentatives_eq_singleton
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504)
    (s : Finset (NonzeroVector 3))
    (houtside : ∀ m ∈ s, m ∉ fanoOffsetTypePlanes localCross)
    (hcover : ∀ m, m ∉ fanoOffsetTypePlanes localCross →
      ∃ r ∈ s, FanoColumnConnected localCross m r)
    (n : NonzeroVector 3) (hs : s = {n}) :
    ∃ (v : NonzeroVector q) (kappa : (Fin 3 → F2) → Sign),
      FanoColumnPlaneType localCross n v ∧
        hammingDistance
            (fun T ↦ replaceColumnBranch (localCross n) kappa T) g ≤
          56 * Probability.avg (fun r : NonzeroVector 3 ↦
            hammingDistance (fun T ↦ localCross r T) g) ∧
        ∀ m, m ∉ fanoOffsetTypePlanes localCross →
          FanoColumnPlaneType localCross m v ∧
            hammingDistance (fun T ↦ localCross m T)
                (fun T ↦ replaceColumnBranch (localCross m) kappa T) ≤
              49 * Probability.avg (fun r : NonzeroVector 3 ↦
                hammingDistance (fun T ↦ localCross r T) g) := by
  obtain ⟨v, hnColumn, hallColumn⟩ :=
    exists_common_columnDirection_of_componentRepresentatives_eq_singleton
      localCross hresidual hoverlap s houtside hcover n hs
  obtain ⟨kappa, hkappa⟩ :=
    exists_commonColumnBranch_for_FanoColumnComponent
      localCross g hresidual hoverlap n v hnColumn
  have hcomponentError :=
    crossListTotalAmbientError_fanoSubset_le_seven_mul_average
      localCross g (fanoColumnComponentPlanes localCross n)
  have hreplaceGlobal : ∀ m ∈ fanoColumnComponentPlanes localCross n,
      hammingDistance (fun T ↦ localCross m T)
          (fun T ↦ replaceColumnBranch (localCross m) kappa T) ≤
        49 * Probability.avg (fun r : NonzeroVector 3 ↦
          hammingDistance (fun T ↦ localCross r T) g) := by
    intro m hm
    calc
      hammingDistance (fun T ↦ localCross m T)
          (fun T ↦ replaceColumnBranch (localCross m) kappa T) ≤
        7 * crossListTotalAmbientError
          ((fanoColumnComponentPlanes localCross n).toList.map localCross) g :=
        hkappa m hm
      _ ≤ 7 * (7 * Probability.avg (fun r : NonzeroVector 3 ↦
          hammingDistance (fun T ↦ localCross r T) g)) := by
        exact mul_le_mul_of_nonneg_left hcomponentError (by norm_num)
      _ = 49 * Probability.avg (fun r : NonzeroVector 3 ↦
          hammingDistance (fun T ↦ localCross r T) g) := by
        ring
  have hnMem : n ∈ s := by
    rw [hs]
    simp
  have hnOutside := houtside n hnMem
  have hnComponent : n ∈ fanoColumnComponentPlanes localCross n := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ n, hnOutside, Relation.ReflTransGen.refl⟩
  have hnReplace := hreplaceGlobal n hnComponent
  have hnError := Probability.value_le_card_mul_avg_of_nonneg
    (fun r : NonzeroVector 3 ↦
      hammingDistance (fun T ↦ localCross r T) g)
    (fun r ↦ hammingDistance_nonneg _ _) n
  rw [card_nonzeroVector_three] at hnError
  norm_num at hnError
  have htriangle := hammingDistance_triangle
    (fun T ↦ replaceColumnBranch (localCross n) kappa T)
    (fun T ↦ localCross n T) g
  rw [hammingDistance_symm
    (fun T ↦ replaceColumnBranch (localCross n) kappa T)
    (fun T ↦ localCross n T)] at htriangle
  have hnClose :
      hammingDistance
          (fun T ↦ replaceColumnBranch (localCross n) kappa T) g ≤
        56 * Probability.avg (fun r : NonzeroVector 3 ↦
          hammingDistance (fun T ↦ localCross r T) g) := by
    linarith
  refine ⟨v, kappa, hnColumn, hnClose, ?_⟩
  intro m hmOutside
  have hmConnected : FanoColumnConnected localCross m n := by
    obtain ⟨r, hr, hmr⟩ := hcover m hmOutside
    have hrn : r = n := by
      rw [hs] at hr
      simpa using hr
    subst r
    exact hmr
  have hmComponent : m ∈ fanoColumnComponentPlanes localCross n := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ m, hmOutside, hmConnected⟩
  exact ⟨hallColumn m hmOutside, hreplaceGlobal m hmComponent⟩

/-- The case of two component representatives `n ≠ a`. There are column directions `vN`, `vA` and
column functions `κN`, `κA` such that: `n` and `a` have column types `vN` and `vA`; the common
point of the planes `n` and `a` is the row direction of `localCross n` or of `localCross a`; both
rewritten representatives are within `56 ε` of `g`; and every column-side plane is connected to
`n` or to `a`, has the corresponding column type, and moves by at most `49 ε` when its column
function is replaced by the corresponding `κ`. -/
theorem exists_commonColumnBranches_of_componentRepresentatives_eq_pair
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504)
    (s : Finset (NonzeroVector 3))
    (houtside : ∀ m ∈ s, m ∉ fanoOffsetTypePlanes localCross)
    (hdisconnected : ∀ m ∈ s, ∀ r ∈ s, m ≠ r →
      ¬FanoColumnConnected localCross m r)
    (hcover : ∀ m, m ∉ fanoOffsetTypePlanes localCross →
      ∃ r ∈ s, FanoColumnConnected localCross m r)
    (n a : NonzeroVector 3) (hna : n ≠ a) (hs : s = {n, a}) :
    ∃ (vN vA : NonzeroVector q)
        (kappaN kappaA : (Fin 3 → F2) → Sign),
      FanoColumnPlaneType localCross n vN ∧
        FanoColumnPlaneType localCross a vA ∧
        ((localCross n).rowDirection? = some (fanoCommonPoint n a hna) ∨
          (localCross a).rowDirection? = some (fanoCommonPoint n a hna)) ∧
        hammingDistance
            (fun T ↦ replaceColumnBranch (localCross n) kappaN T) g ≤
          56 * Probability.avg (fun r : NonzeroVector 3 ↦
            hammingDistance (fun T ↦ localCross r T) g) ∧
        hammingDistance
            (fun T ↦ replaceColumnBranch (localCross a) kappaA T) g ≤
          56 * Probability.avg (fun r : NonzeroVector 3 ↦
            hammingDistance (fun T ↦ localCross r T) g) ∧
        ∀ m, m ∉ fanoOffsetTypePlanes localCross →
          (FanoColumnConnected localCross m n ∧
            FanoColumnPlaneType localCross m vN ∧
            hammingDistance (fun T ↦ localCross m T)
                (fun T ↦ replaceColumnBranch (localCross m) kappaN T) ≤
              49 * Probability.avg (fun r : NonzeroVector 3 ↦
                hammingDistance (fun T ↦ localCross r T) g)) ∨
          (FanoColumnConnected localCross m a ∧
            FanoColumnPlaneType localCross m vA ∧
            hammingDistance (fun T ↦ localCross m T)
                (fun T ↦ replaceColumnBranch (localCross m) kappaA T) ≤
              49 * Probability.avg (fun r : NonzeroVector 3 ↦
                hammingDistance (fun T ↦ localCross r T) g)) := by
  obtain ⟨vN, vA, hnColumn, haColumn, hboundary, hcomponents⟩ :=
    exists_two_columnDirections_of_componentRepresentatives_eq_pair
      localCross hresidual hoverlap s houtside hdisconnected hcover
        n a hna hs
  have hnMem : n ∈ s := by
    rw [hs]
    simp
  have haMem : a ∈ s := by
    rw [hs]
    simp
  have hnOutside := houtside n hnMem
  have haOutside := houtside a haMem
  obtain ⟨kappaN, hnClose, hnReplace⟩ :=
    exists_commonColumnBranch_for_FanoColumnComponent_le_average
      localCross g hresidual hoverlap n vN hnColumn hnOutside
  obtain ⟨kappaA, haClose, haReplace⟩ :=
    exists_commonColumnBranch_for_FanoColumnComponent_le_average
      localCross g hresidual hoverlap a vA haColumn haOutside
  refine ⟨vN, vA, kappaN, kappaA, hnColumn, haColumn, hboundary,
    hnClose, haClose, ?_⟩
  intro m hmOutside
  rcases hcomponents m hmOutside with
    ⟨hmn, hmColumn⟩ | ⟨hma, hmColumn⟩
  · left
    refine ⟨hmn, hmColumn, ?_⟩
    apply hnReplace m
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ m, hmOutside, hmn⟩
  · right
    refine ⟨hma, hmColumn, ?_⟩
    apply haReplace m
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ m, hmOutside, hma⟩

/-- The case of two component representatives `n ≠ a`: for some point `x`, a row sketch or a
mixed cross in row direction `x`, with row function the rounded overlap sketch
`fanoRoundedConditionalOverlapSketch` at `x`, is within `343 ε` of `g`. The point is the common
point of the planes `n` and `a`, which is a row mark by
`exists_commonColumnBranches_of_componentRepresentatives_eq_pair`. -/
theorem exists_decoded_alignedCross_of_componentRepresentatives_eq_pair
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504)
    (s : Finset (NonzeroVector 3))
    (houtside : ∀ m ∈ s, m ∉ fanoOffsetTypePlanes localCross)
    (hdisconnected : ∀ m ∈ s, ∀ r ∈ s, m ≠ r →
      ¬FanoColumnConnected localCross m r)
    (hcover : ∀ m, m ∉ fanoOffsetTypePlanes localCross →
      ∃ r ∈ s, FanoColumnConnected localCross m r)
    (n a : NonzeroVector 3) (hna : n ≠ a) (hs : s = {n, a}) :
    (∃ x : NonzeroVector 3,
      hammingDistance
          (fun T ↦ Cross.rowSketch x.1
            (fanoRoundedConditionalOverlapSketch
              (fun m T ↦ localCross m T) x) T) g ≤
        343 * Probability.avg (fun m : NonzeroVector 3 ↦
          hammingDistance (fun T ↦ localCross m T) g)) ∨
    ∃ (x : NonzeroVector 3) (v : NonzeroVector q) (sigma : F2)
        (psi : (Fin 3 → F2) → Sign),
      hammingDistance
          (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma
            (fanoRoundedConditionalOverlapSketch
              (fun m T ↦ localCross m T) x) psi T) g ≤
        343 * Probability.avg (fun m : NonzeroVector 3 ↦
          hammingDistance (fun T ↦ localCross m T) g) := by
  obtain ⟨vN, vA, kappaN, kappaA, hnColumn, haColumn,
      hboundary, hnClose, haClose, hcomponents⟩ :=
    exists_commonColumnBranches_of_componentRepresentatives_eq_pair
      localCross g hresidual hoverlap s houtside hdisconnected hcover
        n a hna hs
  let x := fanoCommonPoint n a hna
  rcases hboundary with hnRow | haRow
  · rcases exists_decoded_alignedCross_close
      localCross g n x (fanoCommonPoint_mem_left n a hna) hnRow with
      hrow | ⟨v, sigma, psi, hmixed⟩
    · left
      exact ⟨x, hrow⟩
    · right
      exact ⟨x, v, sigma, psi, hmixed⟩
  · rcases exists_decoded_alignedCross_close
      localCross g a x (fanoCommonPoint_mem_right n a hna) haRow with
      hrow | ⟨v, sigma, psi, hmixed⟩
    · left
      exact ⟨x, hrow⟩
    · right
      exact ⟨x, v, sigma, psi, hmixed⟩

/-- The case of three component representatives `n`, `a`, `b`. Each of the three components
receives a column direction and a column function with the bounds of the two-representative case
(`56 ε` for the rewritten representatives, `49 ε` for each column-side plane). In addition, either
a row or mixed cross with rounded overlap row function is within `343 ε` of `g`, or a pure row or
column sketch is within `35 ε` of `g`. By
`exists_stitchedCross_of_three_pairwise_disconnected_components`, the first alternative arises
when `n + a + b = 0` (the three planes pass through a common point) and the second otherwise. -/
theorem exists_commonColumnBranches_and_stitchedCross_of_representatives_eq_triple
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504)
    (s : Finset (NonzeroVector 3))
    (houtside : ∀ u ∈ s, u ∉ fanoOffsetTypePlanes localCross)
    (hdisconnected : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      ¬FanoColumnConnected localCross u v)
    (hcover : ∀ m, m ∉ fanoOffsetTypePlanes localCross →
      ∃ r ∈ s, FanoColumnConnected localCross m r)
    (n a b : NonzeroVector 3) (hna : n ≠ a) (hnb : n ≠ b)
    (hab : a ≠ b) (hs : s = {n, a, b}) :
    ∃ (vN vA vB : NonzeroVector q)
        (kappaN kappaA kappaB : (Fin 3 → F2) → Sign),
      FanoColumnPlaneType localCross n vN ∧
        FanoColumnPlaneType localCross a vA ∧
        FanoColumnPlaneType localCross b vB ∧
        hammingDistance
            (fun T ↦ replaceColumnBranch (localCross n) kappaN T) g ≤
          56 * Probability.avg (fun r : NonzeroVector 3 ↦
            hammingDistance (fun T ↦ localCross r T) g) ∧
        hammingDistance
            (fun T ↦ replaceColumnBranch (localCross a) kappaA T) g ≤
          56 * Probability.avg (fun r : NonzeroVector 3 ↦
            hammingDistance (fun T ↦ localCross r T) g) ∧
        hammingDistance
            (fun T ↦ replaceColumnBranch (localCross b) kappaB T) g ≤
          56 * Probability.avg (fun r : NonzeroVector 3 ↦
            hammingDistance (fun T ↦ localCross r T) g) ∧
        (∀ m, m ∉ fanoOffsetTypePlanes localCross →
          (FanoColumnConnected localCross m n ∧
            FanoColumnPlaneType localCross m vN ∧
            hammingDistance (fun T ↦ localCross m T)
                (fun T ↦ replaceColumnBranch (localCross m) kappaN T) ≤
              49 * Probability.avg (fun r : NonzeroVector 3 ↦
                hammingDistance (fun T ↦ localCross r T) g)) ∨
          (FanoColumnConnected localCross m a ∧
            FanoColumnPlaneType localCross m vA ∧
            hammingDistance (fun T ↦ localCross m T)
                (fun T ↦ replaceColumnBranch (localCross m) kappaA T) ≤
              49 * Probability.avg (fun r : NonzeroVector 3 ↦
                hammingDistance (fun T ↦ localCross r T) g)) ∨
          (FanoColumnConnected localCross m b ∧
            FanoColumnPlaneType localCross m vB ∧
            hammingDistance (fun T ↦ localCross m T)
                (fun T ↦ replaceColumnBranch (localCross m) kappaB T) ≤
              49 * Probability.avg (fun r : NonzeroVector 3 ↦
                hammingDistance (fun T ↦ localCross r T) g))) ∧
        (((∃ x : NonzeroVector 3,
              hammingDistance
                  (fun T ↦ Cross.rowSketch x.1
                    (fanoRoundedConditionalOverlapSketch
                      (fun m T ↦ localCross m T) x) T) g ≤
                343 * Probability.avg (fun m : NonzeroVector 3 ↦
                  hammingDistance (fun T ↦ localCross m T) g)) ∨
            ∃ (x : NonzeroVector 3) (v : NonzeroVector q) (sigma : F2)
                (psi : (Fin 3 → F2) → Sign),
              hammingDistance
                  (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma
                    (fanoRoundedConditionalOverlapSketch
                      (fun m T ↦ localCross m T) x) psi T) g ≤
                343 * Probability.avg (fun m : NonzeroVector 3 ↦
                  hammingDistance (fun T ↦ localCross m T) g)) ∨
          ((∃ (x : NonzeroVector 3) (phi : FanoRowSketch q),
              hammingDistance (fun T ↦ Cross.rowSketch x.1 phi T) g ≤
                35 * Probability.avg (fun m : NonzeroVector 3 ↦
                  hammingDistance (fun T ↦ localCross m T) g)) ∨
            ∃ (v : NonzeroVector q) (psi : (Fin 3 → F2) → Sign),
              hammingDistance (fun T ↦ Cross.columnSketch v.1 psi T) g ≤
                35 * Probability.avg (fun m : NonzeroVector 3 ↦
                  hammingDistance (fun T ↦ localCross m T) g))) := by
  have hn : n ∈ s := by
    rw [hs]
    simp
  have ha : a ∈ s := by
    rw [hs]
    simp
  have hb : b ∈ s := by
    rw [hs]
    simp
  have hnOutside := houtside n hn
  have haOutside := houtside a ha
  have hbOutside := houtside b hb
  have hcolumn :=
    (fanoOffsetTypePlanes_column_and_rowAligned_cut
      localCross hresidual hoverlap).1
  obtain ⟨vN, hnColumn⟩ := hcolumn n hnOutside
  obtain ⟨vA, haColumn⟩ := hcolumn a haOutside
  obtain ⟨vB, hbColumn⟩ := hcolumn b hbOutside
  obtain ⟨kappaN, hnClose, hnReplace⟩ :=
    exists_commonColumnBranch_for_FanoColumnComponent_le_average
      localCross g hresidual hoverlap n vN hnColumn hnOutside
  obtain ⟨kappaA, haClose, haReplace⟩ :=
    exists_commonColumnBranch_for_FanoColumnComponent_le_average
      localCross g hresidual hoverlap a vA haColumn haOutside
  obtain ⟨kappaB, hbClose, hbReplace⟩ :=
    exists_commonColumnBranch_for_FanoColumnComponent_le_average
      localCross g hresidual hoverlap b vB hbColumn hbOutside
  have hstitched := exists_stitchedCross_of_three_pairwise_disconnected_components
    localCross g s houtside hdisconnected n a b hn ha hb hna hnb hab
  refine ⟨vN, vA, vB, kappaN, kappaA, kappaB, ?_⟩
  constructor
  · exact hnColumn
  constructor
  · exact haColumn
  constructor
  · exact hbColumn
  constructor
  · exact hnClose
  constructor
  · exact haClose
  constructor
  · exact hbClose
  constructor
  · intro m hmOutside
    obtain ⟨w, hmColumn⟩ := hcolumn m hmOutside
    obtain ⟨r, hr, hmr⟩ := hcover m hmOutside
    rw [hs] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr | hr
    · subst r
      have hwv := columnDirections_eq_of_FanoColumnConnected
        localCross hresidual hoverlap m n w vN hmr hmColumn hnColumn
      subst w
      left
      refine ⟨hmr, hmColumn, ?_⟩
      apply hnReplace m
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ m, hmOutside, hmr⟩
    · subst r
      have hwv := columnDirections_eq_of_FanoColumnConnected
        localCross hresidual hoverlap m a w vA hmr hmColumn haColumn
      subst w
      right
      left
      refine ⟨hmr, hmColumn, ?_⟩
      apply haReplace m
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ m, hmOutside, hmr⟩
    · subst r
      have hwv := columnDirections_eq_of_FanoColumnConnected
        localCross hresidual hoverlap m b w vB hmr hmColumn hbColumn
      subst w
      right
      right
      refine ⟨hmr, hmColumn, ?_⟩
      apply hbReplace m
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ m, hmOutside, hmr⟩
  · exact hstitched

end Cross

end
end Grassmann.BilinearForms
