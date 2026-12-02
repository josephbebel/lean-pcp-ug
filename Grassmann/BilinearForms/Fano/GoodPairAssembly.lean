import Grassmann.BilinearForms.Fano.BranchSeparation

/-!
# Close pairs of local crosses at a Fano point

Three planes of the Fano plane pass through each point `x`. Call a plane through `x` good when its
local cross does not have row direction `x` and its conditional residual at `x` is below a
threshold (`fanoGoodPlanesAtPoint`). This file counts ordered pairs of distinct good planes, and
combines this count with Markov's inequality for the conditional-profile distances: if the average
overlap disagreement and the average conditional residual are small
(`8 · overlap + (8/3) · residual < 2/9`), some point carries two distinct planes with residual below
`1/4` and profiles at squared distance below `1/8`.

It also defines the two profile branches of a non-row incidence, the offset branch
(`conditionalOffsetBranch`: profile `a + β χ_v` with `|a| ≥ 1/2` and small `|β|`) and the column
branch (`conditionalColumnBranch`: `|β| ≥ 1/2` and small `|a|`), and shows that two close profiles
are in the same branch, with the same direction in the column branch
(`exists_distinct_quarterResidual_pair_with_matching_branches`). -/

noncomputable section

namespace Grassmann.BilinearForms
section



/-- At a point `x`, the squared distance between the conditional profiles of any two planes through
`x` is at most `9` times the average pairwise disagreement
`fanoPointConditionalOverlapDisagreement`. -/
theorem fanoConditionalOverlapProfile_distance_le_nine_mul_disagreement
    {q : ℕ} (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x) :
    realL2DistanceSq (fanoConditionalOverlapProfile approx x n)
        (fanoConditionalOverlapProfile approx x m) ≤
      9 * fanoPointConditionalOverlapDisagreement approx x := by
  have hnonneg : ∀ n' m' : FanoPlanesThroughPoint x,
      0 ≤ realL2DistanceSq (fanoConditionalOverlapProfile approx x n')
        (fanoConditionalOverlapProfile approx x m') := by
    intro n' m'
    unfold realL2DistanceSq
    apply Probability.avg_nonneg
    intro z
    positivity
  have hinner :
      realL2DistanceSq (fanoConditionalOverlapProfile approx x n)
          (fanoConditionalOverlapProfile approx x m) ≤
        ∑ m' : FanoPlanesThroughPoint x,
          realL2DistanceSq (fanoConditionalOverlapProfile approx x n)
            (fanoConditionalOverlapProfile approx x m') := by
    exact Finset.single_le_sum (fun m' _ ↦ hnonneg n m') (Finset.mem_univ m)
  have houter :
      (∑ m' : FanoPlanesThroughPoint x,
          realL2DistanceSq (fanoConditionalOverlapProfile approx x n)
            (fanoConditionalOverlapProfile approx x m')) ≤
        ∑ n' : FanoPlanesThroughPoint x, ∑ m' : FanoPlanesThroughPoint x,
          realL2DistanceSq (fanoConditionalOverlapProfile approx x n')
            (fanoConditionalOverlapProfile approx x m') := by
    exact Finset.single_le_sum
      (fun n' _ ↦ Finset.sum_nonneg fun m' _ ↦ hnonneg n' m')
      (Finset.mem_univ n)
  apply le_trans (hinner.trans houter)
  unfold fanoPointConditionalOverlapDisagreement
    fanoConditionalOverlapDisagreementRow Probability.avg
  simp_rw [card_fanoPlanesThroughPoint]
  rw [← Finset.sum_div]
  ring_nf
  exact le_refl _

/-- If the average pairwise disagreement at `x` is below `threshold / 9`, the conditional profiles
of any two planes through `x` are at squared distance below `threshold`. -/
theorem fanoConditionalOverlapProfile_distance_lt_of_disagreement_lt_div_nine
    {q : ℕ} (approx : NonzeroVector 3 → MatrixSpace 3 q → Sign)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x) (threshold : ℝ)
    (hdisagreement :
      fanoPointConditionalOverlapDisagreement approx x < threshold / 9) :
    realL2DistanceSq (fanoConditionalOverlapProfile approx x n)
        (fanoConditionalOverlapProfile approx x m) < threshold := by
  have hpointwise :=
    fanoConditionalOverlapProfile_distance_le_nine_mul_disagreement approx x n m
  nlinarith

namespace Cross

/-- The good planes through `x`: those whose local cross does not have row direction `x` and has
conditional residual at `x` below `threshold`. -/
def fanoGoodPlanesAtPoint {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (threshold : ℝ)
    (x : NonzeroVector 3) : Finset (FanoPlanesThroughPoint x) :=
  Finset.univ.filter (fun n ↦
    (localCross n.1).rowDirection? ≠ some x ∧
      (localCross n.1).conditionalResidual x < threshold)

/-- The rate of good planes at `x` is the number of good planes through `x` divided by `3`. -/
theorem fanoGoodNonRowAlignedAtPointRate_eq_card {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (threshold : ℝ)
    (x : NonzeroVector 3) :
    fanoGoodNonRowAlignedAtPointRate localCross threshold x =
      ((fanoGoodPlanesAtPoint localCross threshold x).card : ℝ) / 3 := by
  unfold fanoGoodNonRowAlignedAtPointRate fanoGoodPlanesAtPoint Probability.avg
  rw [card_fanoPlanesThroughPoint, Finset.sum_boole]
  norm_num

/-- The fraction of ordered pairs `(n, m)` of planes through `x` (out of `9`) with `n ≠ m` and both
good. -/
def fanoGoodPairAtPointRate {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (threshold : ℝ)
    (x : NonzeroVector 3) : ℝ := by
  classical
  exact Probability.avg (fun n : FanoPlanesThroughPoint x ↦
    Probability.avg (fun m : FanoPlanesThroughPoint x ↦
      if n ≠ m ∧ n ∈ fanoGoodPlanesAtPoint localCross threshold x ∧
          m ∈ fanoGoodPlanesAtPoint localCross threshold x then
        1
      else
        0))

/-- Exact ordered-pair count: if `k` of the three incident planes are good,
the good distinct-pair rate is `(k² - k) / 9`. -/
theorem fanoGoodPairAtPointRate_eq_offDiag_card {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (threshold : ℝ)
    (x : NonzeroVector 3) :
    fanoGoodPairAtPointRate localCross threshold x =
      (((fanoGoodPlanesAtPoint localCross threshold x).offDiag.card : ℕ) : ℝ) / 9 := by
  classical
  let good := fanoGoodPlanesAtPoint localCross threshold x
  change Probability.avg (fun n : FanoPlanesThroughPoint x ↦
      Probability.avg (fun m : FanoPlanesThroughPoint x ↦
        if n ≠ m ∧ n ∈ good ∧ m ∈ good then 1 else 0)) =
    ((good.offDiag.card : ℕ) : ℝ) / 9
  rw [← Probability.avg_prod_eq_avg_avg]
  unfold Probability.avg
  rw [Fintype.card_prod, card_fanoPlanesThroughPoint]
  norm_num only [Nat.cast_ofNat, Nat.cast_mul]
  rw [Finset.sum_boole]
  have hfilter :
      (Finset.univ.filter (fun nm : FanoPlanesThroughPoint x ×
        FanoPlanesThroughPoint x ↦
          nm.1 ≠ nm.2 ∧ nm.1 ∈ good ∧ nm.2 ∈ good)) = good.offDiag := by
    ext nm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
    tauto
  rw [hfilter]

/-- If `k` of the three planes through `x` are good, the good-pair rate at `x` is `(k² - k) / 9`.
-/
theorem fanoGoodPairAtPointRate_eq_card_formula {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (threshold : ℝ)
    (x : NonzeroVector 3) :
    fanoGoodPairAtPointRate localCross threshold x =
      (((fanoGoodPlanesAtPoint localCross threshold x).card ^ 2 -
        (fanoGoodPlanesAtPoint localCross threshold x).card : ℕ) : ℝ) / 9 := by
  rw [fanoGoodPairAtPointRate_eq_offDiag_card, Finset.offDiag_card, pow_two]

/-- The good-pair rate at `x` is at least `(2/3)` times the good rate at `x` minus `2/9`. With `k`
good planes this reads `(2k - 2)/9 ≤ (k² - k)/9`, with equality for `k = 1, 2`. -/
theorem two_thirds_mul_goodAtPointRate_sub_two_ninths_le_goodPairAtPointRate
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q) (threshold : ℝ)
    (x : NonzeroVector 3) :
    (2 : ℝ) / 3 * fanoGoodNonRowAlignedAtPointRate localCross threshold x -
        (2 : ℝ) / 9 ≤
      fanoGoodPairAtPointRate localCross threshold x := by
  rw [fanoGoodNonRowAlignedAtPointRate_eq_card,
    fanoGoodPairAtPointRate_eq_card_formula]
  have hcard : (fanoGoodPlanesAtPoint localCross threshold x).card ≤ 3 := by
    apply le_trans
      (Finset.card_le_univ (fanoGoodPlanesAtPoint localCross threshold x))
    exact le_of_eq (card_fanoPlanesThroughPoint x)
  interval_cases h : (fanoGoodPlanesAtPoint localCross threshold x).card <;>
    norm_num [h]

/-- The average over the seven points of the good-pair rate at `x`. -/
def fanoGoodPairRate {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (threshold : ℝ) : ℝ :=
  Probability.avg (fun x : NonzeroVector 3 ↦
    fanoGoodPairAtPointRate localCross threshold x)

/-- The good-pair rate is at least `(2/3)` times the good incidence rate minus `2/9`. -/
theorem two_thirds_mul_goodIncidenceRate_sub_two_ninths_le_goodPairRate
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q) (threshold : ℝ) :
    (2 : ℝ) / 3 * fanoGoodNonRowAlignedIncidenceRate localCross threshold -
        (2 : ℝ) / 9 ≤
      fanoGoodPairRate localCross threshold := by
  rw [fanoGoodNonRowAlignedIncidenceRate_eq_avg_atPointRate]
  unfold fanoGoodPairRate
  have hpointwise := Probability.avg_le_avg (fun x ↦
    two_thirds_mul_goodAtPointRate_sub_two_ninths_le_goodPairAtPointRate
      localCross threshold x)
  rw [Probability.avg_sub, Probability.avg_mul_left, Probability.avg_const] at hpointwise
  exact hpointwise

/-- The good-pair rate is at least `2/9 - (2/3) · (average residual / threshold)`. This combines the
pointwise count with the lower bound on the good incidence rate, which comes from Markov's
inequality for the residual. -/
theorem two_ninths_sub_residual_cost_le_fanoGoodPairRate
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (threshold : ℝ) (hthreshold : 0 < threshold) :
    (2 : ℝ) / 9 - (2 : ℝ) / 3 *
        (fanoAverageConditionalResidual localCross / threshold) ≤
      fanoGoodPairRate localCross threshold := by
  have hincidence :=
    two_thirds_sub_residual_le_fanoGoodNonRowAlignedIncidenceRate
      localCross threshold hthreshold
  have hpairs :=
    two_thirds_mul_goodIncidenceRate_sub_two_ninths_le_goodPairRate
      localCross threshold
  nlinarith

/-- The average pairwise conditional-profile disagreement
(`fanoAverageConditionalOverlapDisagreement`) of the seven local crosses. -/
def fanoLocalCrossAverageOverlapDisagreement {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) : ℝ :=
  fanoAverageConditionalOverlapDisagreement
    (fun n T ↦ localCross n T)

/-- The fraction of triples (a point `x`, then two planes `n`, `m` through `x`) at which the
conditional profiles of the local crosses of `n` and `m` are at squared distance at least
`separation`. -/
def fanoFarLocalCrossPairRate {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (separation : ℝ) : ℝ :=
  Probability.avg (fun x : NonzeroVector 3 ↦
    Probability.avg (fun n : FanoPlanesThroughPoint x ↦
      Probability.avg (fun m : FanoPlanesThroughPoint x ↦
        if separation ≤ realL2DistanceSq
            (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x n)
            (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x m) then
          1
        else
          0)))

/-- Markov's inequality: the far-pair rate at `separation > 0` is at most the average overlap
disagreement divided by `separation`. -/
theorem fanoFarLocalCrossPairRate_le {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (separation : ℝ) (hseparation : 0 < separation) :
    fanoFarLocalCrossPairRate localCross separation ≤
      fanoLocalCrossAverageOverlapDisagreement localCross / separation := by
  unfold fanoFarLocalCrossPairRate fanoLocalCrossAverageOverlapDisagreement
    fanoAverageConditionalOverlapDisagreement
  calc
    Probability.avg (fun x : NonzeroVector 3 ↦
        Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            if separation ≤ realL2DistanceSq
                (fanoConditionalOverlapProfile
                  (fun plane T ↦ localCross plane T) x n)
                (fanoConditionalOverlapProfile
                  (fun plane T ↦ localCross plane T) x m) then
              1
            else
              0))) ≤
        Probability.avg (fun x : NonzeroVector 3 ↦
          fanoPointConditionalOverlapDisagreement
            (fun plane T ↦ localCross plane T) x / separation) := by
      apply Probability.avg_le_avg
      intro x
      let pairDistance :
          FanoPlanesThroughPoint x × FanoPlanesThroughPoint x → ℝ :=
        fun nm ↦ realL2DistanceSq
          (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x nm.1)
          (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x nm.2)
      have hnonneg : ∀ nm, 0 ≤ pairDistance nm := by
        intro nm
        unfold pairDistance realL2DistanceSq
        apply Probability.avg_nonneg
        intro z
        positivity
      have hmarkov := Probability.avg_indicator_ge_le_div_avg
        pairDistance hnonneg separation hseparation
      unfold pairDistance at hmarkov
      rw [Probability.avg_prod_eq_avg_avg (f := fun n m ↦
        if separation ≤ realL2DistanceSq
            (fanoConditionalOverlapProfile
              (fun plane T ↦ localCross plane T) x n)
            (fanoConditionalOverlapProfile
              (fun plane T ↦ localCross plane T) x m) then
          1
        else
          0)] at hmarkov
      rw [Probability.avg_prod_eq_avg_avg (f := fun n m ↦
        realL2DistanceSq
          (fanoConditionalOverlapProfile
            (fun plane T ↦ localCross plane T) x n)
          (fanoConditionalOverlapProfile
            (fun plane T ↦ localCross plane T) x m))] at hmarkov
      unfold fanoPointConditionalOverlapDisagreement
        fanoConditionalOverlapDisagreementRow
      exact hmarkov
    _ = Probability.avg (fun x : NonzeroVector 3 ↦
          fanoPointConditionalOverlapDisagreement
            (fun plane T ↦ localCross plane T) x) / separation := by
      let pointError : NonzeroVector 3 → ℝ := fun x ↦
        fanoPointConditionalOverlapDisagreement
          (fun plane T ↦ localCross plane T) x
      change Probability.avg (fun x ↦ pointError x / separation) =
        Probability.avg pointError / separation
      calc
        Probability.avg (fun x ↦ pointError x / separation) =
            Probability.avg (fun x ↦ separation⁻¹ * pointError x) := by
          apply congrArg Probability.avg
          funext x
          rw [div_eq_inv_mul]
        _ = separation⁻¹ * Probability.avg pointError :=
          Probability.avg_mul_left separation⁻¹ pointError
        _ = Probability.avg pointError / separation := by
          rw [div_eq_inv_mul]

/-- If the average overlap disagreement divided by `separation` is below
`2/9 - (2/3) · (average residual / residualThreshold)`, there are a point `x` and two distinct
good planes through `x` whose conditional profiles are at squared distance below `separation`. -/
theorem exists_close_distinct_goodLocalCrossPair
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (residualThreshold separation : ℝ)
    (hresidualThreshold : 0 < residualThreshold)
    (hseparation : 0 < separation)
    (hbudget :
      fanoLocalCrossAverageOverlapDisagreement localCross / separation <
        (2 : ℝ) / 9 - (2 : ℝ) / 3 *
          (fanoAverageConditionalResidual localCross / residualThreshold)) :
    ∃ x : NonzeroVector 3, ∃ n m : FanoPlanesThroughPoint x,
      n ≠ m ∧
        n ∈ fanoGoodPlanesAtPoint localCross residualThreshold x ∧
        m ∈ fanoGoodPlanesAtPoint localCross residualThreshold x ∧
        realL2DistanceSq
            (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x n)
            (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x m) <
          separation := by
  have hgood := two_ninths_sub_residual_cost_le_fanoGoodPairRate
    localCross residualThreshold hresidualThreshold
  have hfar := fanoFarLocalCrossPairRate_le localCross separation hseparation
  by_contra hnone
  push Not at hnone
  have hgoodFar : fanoGoodPairRate localCross residualThreshold ≤
      fanoFarLocalCrossPairRate localCross separation := by
    unfold fanoGoodPairRate fanoGoodPairAtPointRate
      fanoFarLocalCrossPairRate
    apply Probability.avg_le_avg
    intro x
    apply Probability.avg_le_avg
    intro n
    apply Probability.avg_le_avg
    intro m
    by_cases hgoodPair : n ≠ m ∧
        n ∈ fanoGoodPlanesAtPoint localCross residualThreshold x ∧
        m ∈ fanoGoodPlanesAtPoint localCross residualThreshold x
    · have hfarPair : separation ≤ realL2DistanceSq
          (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x n)
          (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x m) := by
        exact hnone x n m hgoodPair.1 hgoodPair.2.1 hgoodPair.2.2
      simp [hgoodPair, hfarPair]
    · by_cases hfarPair : separation ≤ realL2DistanceSq
          (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x n)
          (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x m)
      · simp [hgoodPair, hfarPair]
      · simp [hgoodPair, hfarPair]
  linarith

/-- If `8 · overlap + (8/3) · residual < 2/9`, there are a point `x` and two distinct planes through
`x`, both good for the residual threshold `1/4`, whose conditional profiles are at squared distance
below `1/8`. -/
theorem exists_close_distinct_quarterResidual_goodLocalCrossPair
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (hbudget :
      8 * fanoLocalCrossAverageOverlapDisagreement localCross +
          (8 : ℝ) / 3 * fanoAverageConditionalResidual localCross <
        (2 : ℝ) / 9) :
    ∃ x : NonzeroVector 3, ∃ n m : FanoPlanesThroughPoint x,
      n ≠ m ∧
        n ∈ fanoGoodPlanesAtPoint localCross (1 / 4) x ∧
        m ∈ fanoGoodPlanesAtPoint localCross (1 / 4) x ∧
        realL2DistanceSq
            (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x n)
            (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x m) <
          (1 : ℝ) / 8 := by
  apply exists_close_distinct_goodLocalCrossPair
    localCross (1 / 4) (1 / 8) (by norm_num) (by norm_num)
  norm_num only [div_div]
  nlinarith

/-- The offset branch of the conditional profile of `G` at `x`: the profile is a constant `a` with
`|a| ≥ 1/2`, or `G` has a column direction `v` and the profile is `a + β χ_v` with `|a| ≥ 1/2` and
`|β| ≤ eta`. -/
def conditionalOffsetBranch {p q : ℕ} (G : Cross p q)
    (x : NonzeroVector p) (eta : ℝ) : Prop :=
  (∃ a : ℝ,
    (∀ z : Fin q → F2,
      conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z = a) ∧
      (1 : ℝ) / 2 ≤ |a|) ∨
    ∃ v : NonzeroVector q, ∃ a beta : ℝ,
      G.columnDirection? = some v ∧
        (∀ z : Fin q → F2,
          conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z =
            a + beta * f2Sign (dotProduct v.1 z)) ∧
        (1 : ℝ) / 2 ≤ |a| ∧ |beta| ≤ eta

/-- The column branch of the conditional profile of `G` at `x` in direction `v`: `G` has column
direction `v` and the profile is `a + β χ_v` with `|β| ≥ 1/2` and `|a| ≤ eta`. -/
def conditionalColumnBranch {p q : ℕ} (G : Cross p q)
    (x : NonzeroVector p) (eta : ℝ) (v : NonzeroVector q) : Prop :=
  ∃ a beta : ℝ,
    G.columnDirection? = some v ∧
      (∀ z : Fin q → F2,
        conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z =
          a + beta * f2Sign (dotProduct v.1 z)) ∧
      (1 : ℝ) / 2 ≤ |beta| ∧ |a| ≤ eta

/-- If `eta ≤ 1/2`, `G` does not have row direction `x`, and the conditional residual of `G` at `x`
is below `eta`, then `G` is in the offset branch or in the column branch at `x` for some direction.
-/
theorem conditionalOffsetBranch_or_exists_conditionalColumnBranch
    {p q : ℕ} (G : Cross p q) (x : NonzeroVector p) (eta : ℝ)
    (hetaHalf : eta ≤ (1 : ℝ) / 2)
    (hnotAligned : G.rowDirection? ≠ some x)
    (hresidual : G.conditionalResidual x < eta) :
    conditionalOffsetBranch G x eta ∨
      ∃ v : NonzeroVector q, conditionalColumnBranch G x eta v := by
  have hresidualHalf : G.conditionalResidual x < (1 : ℝ) / 2 :=
    lt_of_lt_of_le hresidual hetaHalf
  rcases G.conditionalProfile_quantitative_branches_of_residual_lt_half
      x hnotAligned hresidualHalf with
    ⟨a, hprofile, ha⟩ |
      ⟨v, a, beta, hdirection, hprofile, hbranch⟩
  · left
    exact Or.inl ⟨a, hprofile, ha⟩
  · rcases hbranch with hoffset | hcolumn
    · left
      exact Or.inr ⟨v, a, beta, hdirection, hprofile,
        hoffset.1, le_trans hoffset.2 hresidual.le⟩
    · right
      exact ⟨v, a, beta, hdirection, hprofile,
        hcolumn.1, le_trans hcolumn.2 hresidual.le⟩

/-- For `0 ≤ eta ≤ 1/2`, if `G` is in the offset branch and `H` in the column branch at `x`, their
conditional profiles at `x` are at squared distance at least `2 (1/2 - eta)²`. -/
theorem two_mul_half_sub_sq_le_distance_of_offset_and_column_branches
    {p q : ℕ} (G H : Cross p q) (x : NonzeroVector p)
    (eta : ℝ) (v : NonzeroVector q)
    (hetaNonneg : 0 ≤ eta) (hetaHalf : eta ≤ (1 : ℝ) / 2)
    (hG : conditionalOffsetBranch G x eta)
    (hH : conditionalColumnBranch H x eta v) :
    2 * ((1 : ℝ) / 2 - eta) ^ 2 ≤
      realL2DistanceSq
        (conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)))
        (conditionalRowAverage x.1 (fun T ↦ ((H T : Sign) : ℝ))) := by
  rcases hH with ⟨c, delta, _hdirectionH, hprofileH, hdelta, hc⟩
  rcases hG with ⟨a, hprofileG, ha⟩ |
    ⟨w, a, beta, _hdirectionG, hprofileG, ha, hbeta⟩
  · have hseparated :=
      two_mul_half_sub_sq_le_realL2DistanceSq_of_opposite_affineWalsh_branches
        v v eta a 0 c delta hetaNonneg hetaHalf ha (by simpa) hc hdelta
    rw [show (fun z : Fin q → F2 ↦
        a + 0 * f2Sign (dotProduct v.1 z)) =
        conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) by
      funext z
      simp [hprofileG z]] at hseparated
    rw [show (fun z : Fin q → F2 ↦
        c + delta * f2Sign (dotProduct v.1 z)) =
        conditionalRowAverage x.1 (fun T ↦ ((H T : Sign) : ℝ)) by
      funext z
      rw [hprofileH z]] at hseparated
    exact hseparated
  · have hseparated :=
      two_mul_half_sub_sq_le_realL2DistanceSq_of_opposite_affineWalsh_branches
        w v eta a beta c delta hetaNonneg hetaHalf ha hbeta hc hdelta
    rw [show (fun z : Fin q → F2 ↦
        a + beta * f2Sign (dotProduct w.1 z)) =
        conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) by
      funext z
      rw [hprofileG z]] at hseparated
    rw [show (fun z : Fin q → F2 ↦
        c + delta * f2Sign (dotProduct v.1 z)) =
        conditionalRowAverage x.1 (fun T ↦ ((H T : Sign) : ℝ)) by
      funext z
      rw [hprofileH z]] at hseparated
    exact hseparated

/-- Let `0 ≤ eta ≤ 1/2`, and let `G`, `H` both not have row direction `x` and have conditional
residual at `x` below `eta`. If their conditional profiles are at squared distance below
`2 (1/2 - eta)²`, both are in the offset branch, or both are in the column branch with the same
direction. -/
theorem matching_actualCross_branches_of_distance_lt
    {p q : ℕ} (G H : Cross p q) (x : NonzeroVector p) (eta : ℝ)
    (hetaNonneg : 0 ≤ eta) (hetaHalf : eta ≤ (1 : ℝ) / 2)
    (hGnotAligned : G.rowDirection? ≠ some x)
    (hHnotAligned : H.rowDirection? ≠ some x)
    (hGresidual : G.conditionalResidual x < eta)
    (hHresidual : H.conditionalResidual x < eta)
    (hclose : realL2DistanceSq
        (conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)))
        (conditionalRowAverage x.1 (fun T ↦ ((H T : Sign) : ℝ))) <
      2 * ((1 : ℝ) / 2 - eta) ^ 2) :
    (conditionalOffsetBranch G x eta ∧ conditionalOffsetBranch H x eta) ∨
      ∃ v : NonzeroVector q,
        conditionalColumnBranch G x eta v ∧ conditionalColumnBranch H x eta v := by
  rcases conditionalOffsetBranch_or_exists_conditionalColumnBranch
      G x eta hetaHalf hGnotAligned hGresidual with
    hGoffset | ⟨v, hGcolumn⟩
  · rcases conditionalOffsetBranch_or_exists_conditionalColumnBranch
        H x eta hetaHalf hHnotAligned hHresidual with
      hHoffset | ⟨v, hHcolumn⟩
    · exact Or.inl ⟨hGoffset, hHoffset⟩
    · have hseparated :=
        two_mul_half_sub_sq_le_distance_of_offset_and_column_branches
          G H x eta v hetaNonneg hetaHalf hGoffset hHcolumn
      linarith
  · rcases conditionalOffsetBranch_or_exists_conditionalColumnBranch
        H x eta hetaHalf hHnotAligned hHresidual with
      hHoffset | ⟨w, hHcolumn⟩
    · have hseparated :=
        two_mul_half_sub_sq_le_distance_of_offset_and_column_branches
          H G x eta v hetaNonneg hetaHalf hHoffset hGcolumn
      rw [realL2DistanceSq_comm] at hseparated
      linarith
    · right
      rcases hGcolumn with
        ⟨a, beta, hdirectionG, hprofileG, hbeta, ha⟩
      rcases hHcolumn with
        ⟨c, delta, hdirectionH, hprofileH, hdelta, hc⟩
      have hdirection : v = w := by
        apply affineWalsh_direction_eq_of_gap
          v w a beta c delta ((1 : ℝ) / 2) (by norm_num) hbeta hdelta
        rw [show (fun z : Fin q → F2 ↦
            a + beta * f2Sign (dotProduct v.1 z)) =
            conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) by
          funext z
          rw [hprofileG z]]
        rw [show (fun z : Fin q → F2 ↦
            c + delta * f2Sign (dotProduct w.1 z)) =
            conditionalRowAverage x.1 (fun T ↦ ((H T : Sign) : ℝ)) by
          funext z
          rw [hprofileH z]]
        apply lt_of_lt_of_le hclose
        have hgapNonneg : 0 ≤ (1 : ℝ) / 2 - eta := by
          linarith
        have hgapUpper : (1 : ℝ) / 2 - eta ≤ (1 : ℝ) / 2 := by
          linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hgapUpper)
          (add_nonneg (by norm_num : 0 ≤ (1 : ℝ) / 2) hgapNonneg)]
      subst w
      exact ⟨v,
        ⟨a, beta, hdirectionG, hprofileG, hbeta, ha⟩,
        ⟨c, delta, hdirectionH, hprofileH, hdelta, hc⟩⟩

/-- If `8 · overlap + (8/3) · residual < 2/9`, there are a point `x` and two distinct planes through
`x` whose local crosses are both in the offset branch at `x`, or both in the column branch at `x`
with one common direction (with `eta = 1/4`). -/
theorem exists_distinct_quarterResidual_pair_with_matching_branches
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (hbudget :
      8 * fanoLocalCrossAverageOverlapDisagreement localCross +
          (8 : ℝ) / 3 * fanoAverageConditionalResidual localCross <
        (2 : ℝ) / 9) :
    ∃ x : NonzeroVector 3, ∃ n m : FanoPlanesThroughPoint x,
      n ≠ m ∧
        ((conditionalOffsetBranch (localCross n.1) x (1 / 4) ∧
            conditionalOffsetBranch (localCross m.1) x (1 / 4)) ∨
          ∃ v : NonzeroVector q,
            conditionalColumnBranch (localCross n.1) x (1 / 4) v ∧
              conditionalColumnBranch (localCross m.1) x (1 / 4) v) := by
  obtain ⟨x, n, m, hnm, hnGood, hmGood, hclose⟩ :=
    exists_close_distinct_quarterResidual_goodLocalCrossPair localCross hbudget
  have hnData : (localCross n.1).rowDirection? ≠ some x ∧
      (localCross n.1).conditionalResidual x < (1 : ℝ) / 4 := by
    simpa [fanoGoodPlanesAtPoint] using hnGood
  have hmData : (localCross m.1).rowDirection? ≠ some x ∧
      (localCross m.1).conditionalResidual x < (1 : ℝ) / 4 := by
    simpa [fanoGoodPlanesAtPoint] using hmGood
  refine ⟨x, n, m, hnm, ?_⟩
  apply matching_actualCross_branches_of_distance_lt
    (localCross n.1) (localCross m.1) x (1 / 4)
    (by norm_num) (by norm_num) hnData.1 hmData.1 hnData.2 hmData.2
  change realL2DistanceSq
      (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x n)
      (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x m) <
    2 * ((1 : ℝ) / 2 - (1 : ℝ) / 4) ^ 2
  norm_num
  exact hclose

end Cross

end
end Grassmann.BilinearForms
