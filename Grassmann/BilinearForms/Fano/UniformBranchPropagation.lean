import Grassmann.BilinearForms.Fano.ColumnLabelPropagation

/-!
# Uniform propagation of Fano profile branches

This file is part of the Fano-plane localization for three row coordinates.  Since the Fano geometry
has seven points and twenty-one plane-point incidences, small global residual and overlap averages
force pointwise control: each conditional residual is at most `21` times the average residual, and
each pointwise overlap disagreement at most `7` times the average.  With average residual below
`1/84` and average overlap disagreement below `1/504`, every local plane is of one profile type
away from its possible row-aligned point, and every pair of non-row-aligned local crosses meeting
at a Fano point is on the same branch at scale `1/4`: on the offset branch they have the same
rounded sign, and on the column branch they share one column direction.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

/-- At a fixed Fano point, pairwise profile disagreement is at most seven
times its global average. -/
theorem fanoPointConditionalOverlapDisagreement_le_seven_mul_average
    {q : ℕ} (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) :
    fanoPointConditionalOverlapDisagreement approx x ≤
      7 * fanoAverageConditionalOverlapDisagreement approx := by
  have hnonneg : ∀ y : NonzeroVector 3,
      0 ≤ fanoPointConditionalOverlapDisagreement approx y := by
    intro y
    unfold fanoPointConditionalOverlapDisagreement
      fanoConditionalOverlapDisagreementRow realL2DistanceSq
    apply Probability.avg_nonneg
    intro n
    apply Probability.avg_nonneg
    intro m
    apply Probability.avg_nonneg
    intro z
    positivity
  have hsingle :
      fanoPointConditionalOverlapDisagreement approx x ≤
        ∑ y : NonzeroVector 3,
          fanoPointConditionalOverlapDisagreement approx y := by
    exact Finset.single_le_sum (fun y _ ↦ hnonneg y) (Finset.mem_univ x)
  unfold fanoAverageConditionalOverlapDisagreement Probability.avg
  rw [card_nonzeroVector_three]
  calc
    fanoPointConditionalOverlapDisagreement approx x ≤
        ∑ y : NonzeroVector 3,
          fanoPointConditionalOverlapDisagreement approx y := hsingle
    _ = 7 * ((∑ y : NonzeroVector 3,
          fanoPointConditionalOverlapDisagreement approx y) / 7) := by
      ring

namespace Cross

/-- The mean of a conditional profile is the global mean of the cross and is
therefore independent of the nonzero conditioning direction. -/
theorem conditionalProfileMean_eq_avg {p q : ℕ} (G : Cross p q)
    (x : NonzeroVector p) :
    G.conditionalProfileMean x = Probability.avg (fun T ↦ ((G T : Sign) : ℝ)) := by
  unfold conditionalProfileMean
  have h := avg_conditionalRowAverage_mul x
    (fun T ↦ ((G T : Sign) : ℝ)) (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h
  exact h

/-- For `η < 1/2`: if a cross is on the offset branch at one nonzero direction `x`, it is on the
offset branch at every direction `y` that is not its row direction and has conditional residual
below `η`. -/
theorem conditionalOffsetBranch_of_exists_offsetBranch
    {p q : ℕ} (G : Cross p q) (x y : NonzeroVector p) (eta : ℝ)
    (heta : eta < (1 : ℝ) / 2)
    (hxOffset : conditionalOffsetBranch G x eta)
    (hyNotAligned : G.rowDirection? ≠ some y)
    (hyResidual : G.conditionalResidual y < eta) :
    conditionalOffsetBranch G y eta := by
  have hmeanX := half_le_abs_conditionalProfileMean_of_offsetBranch
    G x eta hxOffset
  have hmeanY : (1 : ℝ) / 2 ≤ |G.conditionalProfileMean y| := by
    rw [conditionalProfileMean_eq_avg] at hmeanX
    rw [conditionalProfileMean_eq_avg]
    exact hmeanX
  rcases conditionalOffsetBranch_or_exists_conditionalColumnBranch
      G y eta heta.le hyNotAligned hyResidual with hyOffset | ⟨v, hyColumn⟩
  · exact hyOffset
  · rcases hyColumn with
      ⟨a, beta, hdirection, hprofile, hbeta, ha⟩
    have hmean : G.conditionalProfileMean y = a :=
      conditionalProfileMean_eq_of_affineWalsh G y v a beta hprofile
    rw [hmean] at hmeanY
    exact False.elim ((not_lt_of_ge hmeanY) (lt_of_le_of_lt ha heta))

/-- For `η < 1/2`, the conditional profile of a cross at `x` cannot be on both the offset branch
and the column branch. -/
theorem not_offsetBranch_and_columnBranch
    {p q : ℕ} (G : Cross p q) (x : NonzeroVector p) (eta : ℝ)
    (heta : eta < (1 : ℝ) / 2)
    (hxOffset : conditionalOffsetBranch G x eta) :
    ¬∃ v : NonzeroVector q, conditionalColumnBranch G x eta v := by
  intro hcolumn
  rcases hcolumn with ⟨v, a, beta, hdirection, hprofile, hbeta, ha⟩
  have hmean := half_le_abs_conditionalProfileMean_of_offsetBranch
    G x eta hxOffset
  have hmeanEq : G.conditionalProfileMean x = a :=
    conditionalProfileMean_eq_of_affineWalsh G x v a beta hprofile
  rw [hmeanEq] at hmean
  exact (not_lt_of_ge hmean) (lt_of_le_of_lt ha heta)

/-- The direction of a column branch of a cross is unique: it is the column direction of the cross,
whatever the row directions `x`, `y` at which the branches hold. -/
theorem conditionalColumnBranch_direction_eq
    {p q : ℕ} (G : Cross p q) (x y : NonzeroVector p) (eta : ℝ)
    (v w : NonzeroVector q)
    (hx : conditionalColumnBranch G x eta v)
    (hy : conditionalColumnBranch G y eta w) :
    v = w := by
  rcases hx with ⟨a, beta, hv, hprofile, hbeta, ha⟩
  rcases hy with ⟨c, delta, hw, hprofileW, hdelta, hc⟩
  exact Option.some.inj (hv.symm.trans hw)

/-- Every individual conditional residual is at most twenty-one times its
average over the Fano plane-point incidence graph. -/
theorem conditionalResidual_le_twentyOne_mul_fanoAverage
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n) :
    (localCross n).conditionalResidual x.1 ≤
      21 * fanoAverageConditionalResidual localCross := by
  let planeResidual : NonzeroVector 3 → ℝ := fun n' ↦
    ∑ x' : FanoPlanePoint n', (localCross n').conditionalResidual x'.1
  have hnonneg : ∀ n' : NonzeroVector 3, ∀ x' : FanoPlanePoint n',
      0 ≤ (localCross n').conditionalResidual x'.1 := by
    intro n' x'
    exact conditionalResidual_nonneg (localCross n') x'.1
  have hinner :
      (localCross n).conditionalResidual x.1 ≤
        planeResidual n := by
    unfold planeResidual
    exact Finset.single_le_sum (fun x' _ ↦ hnonneg n x')
      (Finset.mem_univ x)
  have houter :
      planeResidual n ≤ ∑ n' : NonzeroVector 3, planeResidual n' := by
    apply Finset.single_le_sum
    · intro n' _
      unfold planeResidual
      exact Finset.sum_nonneg fun x' _ ↦ hnonneg n' x'
    · exact Finset.mem_univ n
  unfold fanoAverageConditionalResidual Probability.avg
  simp_rw [card_fanoPlanePoint]
  rw [card_nonzeroVector_three]
  change (localCross n).conditionalResidual x.1 ≤
    21 * ((∑ n' : NonzeroVector 3, planeResidual n' / 3) / 7)
  calc
    (localCross n).conditionalResidual x.1 ≤
        planeResidual n := hinner
    _ ≤ ∑ n' : NonzeroVector 3, planeResidual n' := houter
    _ = 21 * ((∑ n' : NonzeroVector 3, planeResidual n' / 3) / 7) := by
      rw [Finset.sum_div]
      ring_nf
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n' _
      ring

/-- If the average conditional residual is below `1/84`, each local plane is of one profile type
away from its possible row-aligned point: either the local cross is on the offset branch at scale
`1/4` at every such point, or it is on the column branch at scale `1/4` with one common column
direction `v` at every such point. -/
theorem uniform_quarterResidual_localCross_planeDichotomy
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (n : NonzeroVector 3) :
    (∀ x : FanoPlanePoint n,
        (localCross n).rowDirection? ≠ some x.1 →
          conditionalOffsetBranch (localCross n) x.1 (1 / 4)) ∨
      ∃ v : NonzeroVector q, ∀ x : FanoPlanePoint n,
        (localCross n).rowDirection? ≠ some x.1 →
          conditionalColumnBranch (localCross n) x.1 (1 / 4) v := by
  have hcard := two_le_card_fanoNonRowAlignedPoints (localCross n) n
  have hnonempty : (localCross n).fanoNonRowAlignedPoints n ≠ ∅ := by
    intro hempty
    rw [hempty] at hcard
    simp at hcard
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hnonempty
  have hxNotAligned : (localCross n).rowDirection? ≠ some x.1 := by
    simpa [fanoNonRowAlignedPoints] using hx
  have hxResidualBound := conditionalResidual_le_twentyOne_mul_fanoAverage
    localCross n x
  have hxResidual :
      (localCross n).conditionalResidual x.1 < (1 : ℝ) / 4 := by
    nlinarith
  rcases conditionalOffsetBranch_or_exists_conditionalColumnBranch
      (localCross n) x.1 (1 / 4) (by norm_num) hxNotAligned hxResidual with
    hxOffset | ⟨v, hxColumn⟩
  · left
    intro y hyNotAligned
    have hyResidualBound := conditionalResidual_le_twentyOne_mul_fanoAverage
      localCross n y
    have hyResidual :
        (localCross n).conditionalResidual y.1 < (1 : ℝ) / 4 := by
      nlinarith
    exact conditionalOffsetBranch_of_exists_offsetBranch
      (localCross n) x.1 y.1 (1 / 4) (by norm_num)
      hxOffset hyNotAligned hyResidual
  · right
    refine ⟨v, ?_⟩
    intro y hyNotAligned
    have hyResidualBound := conditionalResidual_le_twentyOne_mul_fanoAverage
      localCross n y
    have hyResidual :
        (localCross n).conditionalResidual y.1 < (1 : ℝ) / 4 := by
      nlinarith
    rcases conditionalOffsetBranch_or_exists_conditionalColumnBranch
        (localCross n) y.1 (1 / 4) (by norm_num) hyNotAligned hyResidual with
      hyOffset | ⟨w, hyColumn⟩
    · have hxOffset := conditionalOffsetBranch_of_exists_offsetBranch
        (localCross n) y.1 x.1 (1 / 4) (by norm_num)
        hyOffset hxNotAligned hxResidual
      exact False.elim
        (not_offsetBranch_and_columnBranch
          (localCross n) x.1 (1 / 4) (by norm_num) hxOffset ⟨v, hxColumn⟩)
    · have hvw := conditionalColumnBranch_direction_eq
        (localCross n) x.1 y.1 (1 / 4) v w hxColumn hyColumn
      rw [hvw]
      exact hyColumn

/-- If the average residual is below `1/84` and the average overlap disagreement is below `1/504`,
then every pair of non-row-aligned local crosses meeting at a Fano point is on matching branches at
scale `1/4`.  On the offset branch their rounded signs agree; on the column branch they share one
column direction. -/
theorem uniform_quarterBranches_match
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504) :
    ∀ x : NonzeroVector 3, ∀ n m : FanoPlanesThroughPoint x,
      (localCross n.1).rowDirection? ≠ some x →
      (localCross m.1).rowDirection? ≠ some x →
      ((conditionalOffsetBranch (localCross n.1) x (1 / 4) ∧
          conditionalOffsetBranch (localCross m.1) x (1 / 4) ∧
          (localCross n.1).conditionalOffsetLabel x =
            (localCross m.1).conditionalOffsetLabel x) ∨
        ∃ v : NonzeroVector q,
          conditionalColumnBranch (localCross n.1) x (1 / 4) v ∧
            conditionalColumnBranch (localCross m.1) x (1 / 4) v) := by
  intro x n m hnNotAligned hmNotAligned
  have hnResidualBound := conditionalResidual_le_twentyOne_mul_fanoAverage
    localCross n.1 (⟨x, n.2⟩ : FanoPlanePoint n.1)
  have hmResidualBound := conditionalResidual_le_twentyOne_mul_fanoAverage
    localCross m.1 (⟨x, m.2⟩ : FanoPlanePoint m.1)
  have hnResidual :
      (localCross n.1).conditionalResidual x < (1 : ℝ) / 4 := by
    nlinarith
  have hmResidual :
      (localCross m.1).conditionalResidual x < (1 : ℝ) / 4 := by
    nlinarith
  have hpoint :=
    fanoPointConditionalOverlapDisagreement_le_seven_mul_average
      (fun plane T ↦ localCross plane T) x
  have hdistance :=
    fanoConditionalOverlapProfile_distance_le_nine_mul_disagreement
      (fun plane T ↦ localCross plane T) x n m
  have hclose :
      realL2DistanceSq
          (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x n)
          (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x m) <
        (1 : ℝ) / 8 := by
    change fanoPointConditionalOverlapDisagreement
        (fun plane T ↦ localCross plane T) x ≤
      7 * fanoLocalCrossAverageOverlapDisagreement localCross at hpoint
    nlinarith
  have hbranches := matching_actualCross_branches_of_distance_lt
    (localCross n.1) (localCross m.1) x (1 / 4)
    (by norm_num) (by norm_num) hnNotAligned hmNotAligned
    hnResidual hmResidual (by
      change realL2DistanceSq
          (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x n)
          (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x m) <
        2 * ((1 : ℝ) / 2 - (1 : ℝ) / 4) ^ 2
      norm_num
      exact hclose)
  rcases hbranches with ⟨hnOffset, hmOffset⟩ | ⟨v, hnColumn, hmColumn⟩
  · left
    refine ⟨hnOffset, hmOffset, ?_⟩
    apply conditionalOffsetLabel_eq_of_offsetBranches_of_distance_lt_one
      (localCross n.1) (localCross m.1) x (1 / 4) hnOffset hmOffset
    exact lt_trans hclose (by norm_num)
  · right
    exact ⟨v, hnColumn, hmColumn⟩

end Cross

end
end Grassmann.BilinearForms
