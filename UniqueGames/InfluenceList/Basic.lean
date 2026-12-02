import UniqueGames.LongCode.PermutationFourier

/-!
# Influence scores and influence lists for long-code partitions

To decode a q-ary long-code proof to a short list of coordinates, this toolkit does not select a
coordinate on which a single answer fiber has large influence.  Instead it uses the endpoint
score of a coordinate: the sum over all answer fibers of their low-degree influences.  This file
defines those scores and the thresholded lists, and bounds their total mass and cardinality.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- A real q-ary long-code partition family. -/
abbrev LongCodeInfluencePartition (q R : ℕ) [NeZero q] :=
  LongCodeValue q → LongCodeRealFunc q R

/-- Pointwise nonnegativity for a partition family. -/
def LongCodeInfluencePartitionNonneg
    {q R : ℕ} [NeZero q] (h : LongCodeInfluencePartition q R) : Prop :=
  ∀ a x, 0 ≤ h a x

/-- Pointwise partition-of-one condition. -/
def LongCodeInfluencePartitionSumsToOne
    {q R : ℕ} [NeZero q] (h : LongCodeInfluencePartition q R) : Prop :=
  ∀ x : LongCodePoint q R, ∑ a : LongCodeValue q, h a x = 1

/-- Balanced answer-fiber means. -/
def LongCodeInfluencePartitionBalanced
    {q R : ℕ} [NeZero q] (h : LongCodeInfluencePartition q R) : Prop :=
  ∀ a : LongCodeValue q, longCodeMean (h a) = 1 / q

/-- Each partition fiber is at most one. -/
theorem LongCodeInfluencePartition_le_one
    {q R : ℕ} [NeZero q] {h : LongCodeInfluencePartition q R}
    (hnonneg : LongCodeInfluencePartitionNonneg h)
    (hsum : LongCodeInfluencePartitionSumsToOne h)
    (a : LongCodeValue q) (x : LongCodePoint q R) :
    h a x ≤ 1 := by
  have hle : h a x ≤ ∑ b : LongCodeValue q, h b x :=
    Finset.single_le_sum
      (fun b _hb => hnonneg b x)
      (Finset.mem_univ a)
  simpa [hsum x] using hle

/-- Cross-fiber overlap of two partitions is bounded by one pointwise. -/
theorem sum_LongCodeInfluencePartition_mul_le_one
    {q R : ℕ} [NeZero q]
    {h0 h1 : LongCodeInfluencePartition q R}
    (h0non : LongCodeInfluencePartitionNonneg h0)
    (h0sum : LongCodeInfluencePartitionSumsToOne h0)
    (h1non : LongCodeInfluencePartitionNonneg h1)
    (h1sum : LongCodeInfluencePartitionSumsToOne h1)
    (x y : LongCodePoint q R) :
    ∑ a : LongCodeValue q, h0 a x * h1 a y ≤ 1 := by
  calc
    ∑ a : LongCodeValue q, h0 a x * h1 a y
        ≤ ∑ a : LongCodeValue q, h0 a x * 1 := by
          refine Finset.sum_le_sum ?_
          intro a _ha
          exact mul_le_mul_of_nonneg_left
            (LongCodeInfluencePartition_le_one h1non h1sum a y)
            (h0non a x)
    _ = 1 := by
          simp [h0sum x]

/-- Low-degree endpoint score at coordinate `i`, summed over all answer fibers. -/
def longCodeInfluenceScore
    {q R : ℕ} [NeZero q] (L : ℕ)
    (h : LongCodeInfluencePartition q R) (i : Fin R) : ℝ :=
  ∑ a : LongCodeValue q,
    longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i

/-- Threshold list decoded from the endpoint score. -/
def longCodeInfluenceScoreList
    {q R : ℕ} [NeZero q] (L : ℕ) (θ : ℝ)
    (h : LongCodeInfluencePartition q R) : Finset (Fin R) :=
  Finset.univ.filter fun i => θ ≤ longCodeInfluenceScore (q := q) (R := R) L h i

/-- Endpoint scores are nonnegative. -/
theorem longCodeInfluenceScore_nonneg
    {q R : ℕ} [NeZero q] (L : ℕ)
    (h : LongCodeInfluencePartition q R) (i : Fin R) :
    0 ≤ longCodeInfluenceScore (q := q) (R := R) L h i := by
  unfold longCodeInfluenceScore
  exact Finset.sum_nonneg fun a _ha =>
    Finset.sum_nonneg fun α _hα => Complex.normSq_nonneg _

/-- Each fiber influence is bounded by the endpoint score. -/
theorem longCodeLowDegreeInfluence_le_score
    {q R : ℕ} [NeZero q] (L : ℕ)
    (h : LongCodeInfluencePartition q R)
    (a : LongCodeValue q) (i : Fin R) :
    longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i
      ≤ longCodeInfluenceScore (q := q) (R := R) L h i := by
  unfold longCodeInfluenceScore
  refine Finset.single_le_sum
    (s := (Finset.univ : Finset (LongCodeValue q)))
    (f := fun b : LongCodeValue q =>
      longCodeLowDegreeInfluence (q := q) (R := R) L (h b) i)
    ?_ (Finset.mem_univ a)
  intro b _hb
  unfold longCodeLowDegreeInfluence
  exact Finset.sum_nonneg fun α _hα => Complex.normSq_nonneg _

/-- Score mass is the sum of the fiberwise influence masses. -/
theorem sum_longCodeInfluenceScore_eq
    {q R : ℕ} [NeZero q] (L : ℕ)
    (h : LongCodeInfluencePartition q R) :
    (∑ i : Fin R, longCodeInfluenceScore (q := q) (R := R) L h i)
      =
    ∑ a : LongCodeValue q, ∑ i : Fin R,
      longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i := by
  unfold longCodeInfluenceScore
  rw [Finset.sum_comm]

/--
Mass bound for score sums under the partition and balanced-mean hypotheses.
-/
theorem sum_longCodeInfluenceScore_le_of_partition
    {q R : ℕ} [NeZero q] (L : ℕ)
    {h : LongCodeInfluencePartition q R}
    (hnonneg : LongCodeInfluencePartitionNonneg h)
    (hsum : LongCodeInfluencePartitionSumsToOne h)
    (hbalanced : LongCodeInfluencePartitionBalanced h) :
    (∑ i : Fin R, longCodeInfluenceScore (q := q) (R := R) L h i)
      ≤
    (L : ℝ) * (1 - 1 / q) := by
  calc
    (∑ i : Fin R, longCodeInfluenceScore (q := q) (R := R) L h i)
        =
      ∑ a : LongCodeValue q, ∑ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i :=
          sum_longCodeInfluenceScore_eq (q := q) (R := R) L h
    _ ≤ ∑ a : LongCodeValue q, (L : ℝ) * longCodeVariance (h a) := by
          exact Finset.sum_le_sum fun a _ha =>
            sum_longCodeLowDegreeInfluence_le (q := q) (R := R) L (h a)
    _ ≤ (L : ℝ) * (1 - 1 / q) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_longCodeVariance_le_one_sub_inv (q := q) (R := R)
              hnonneg hsum hbalanced)
            (by positivity)

/-- The fibers `longCodeFiber F a` of a folded long-code function form a nonnegative partition of
one with balanced means, so their total endpoint score is at most `L * (1 - 1/q)`. -/
theorem sum_longCodeInfluenceScore_fiber_le
    {q R : ℕ} [NeZero q] (L : ℕ)
    (F : LongCodeFunc q R) (hF : LongCodeFolded F) :
    (∑ i : Fin R,
      longCodeInfluenceScore (q := q) (R := R) L
        (fun a : LongCodeValue q => longCodeFiber F a) i)
      ≤
    (L : ℝ) * (1 - 1 / q) := by
  exact sum_longCodeInfluenceScore_le_of_partition
    (q := q) (R := R) L
    (h := fun a : LongCodeValue q => longCodeFiber F a)
    (hnonneg := by
      intro a x
      by_cases hxa : F x = a <;> simp [longCodeFiber, hxa])
    (hsum := by
      intro x
      exact sum_longCodeFiber_eq_one (q := q) (R := R) F x)
    (hbalanced := by
      intro a
      exact avg_longCodeFiber_eq_inv (q := q) (R := R) hF a)

/-- Generic finite score-list cardinality bound. -/
theorem scoreList_card_le_of_sum_le
    {α : Type*} [Fintype α] (score : α → ℝ) (θ T : ℝ)
    (hθ : 0 < θ)
    (hscore_nonneg : ∀ a, 0 ≤ score a)
    (hmass : ∑ a : α, score a ≤ T) :
    (((Finset.univ : Finset α).filter fun a => θ ≤ score a).card : ℝ)
      ≤ T / θ := by
  classical
  let S : Finset α := (Finset.univ : Finset α).filter fun a => θ ≤ score a
  have hlower : (S.card : ℝ) * θ ≤ ∑ a ∈ S, score a := by
    calc
      (S.card : ℝ) * θ = ∑ a ∈ S, θ := by simp [nsmul_eq_mul]
      _ ≤ ∑ a ∈ S, score a := by
            exact Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2
  have hsubset : S ⊆ Finset.univ := by
    intro a _ha
    exact Finset.mem_univ a
  have hsubsum : ∑ a ∈ S, score a ≤ ∑ a : α, score a := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun a _ha_univ _ha_not => hscore_nonneg a)
  have hbound : (S.card : ℝ) * θ ≤ T := le_trans hlower (le_trans hsubsum hmass)
  exact (le_div_iff₀ hθ).2 (by
    simpa [S, mul_comm, mul_left_comm, mul_assoc] using hbound)

/-- Score-list cardinality from a direct score-mass bound. -/
theorem longCodeInfluenceScoreList_card_le_of_mass_le
    {q R : ℕ} [NeZero q] (L : ℕ) (θ T : ℝ)
    (h : LongCodeInfluencePartition q R)
    (hθ : 0 < θ)
    (hmass :
      (∑ i : Fin R, longCodeInfluenceScore (q := q) (R := R) L h i) ≤ T) :
    ((longCodeInfluenceScoreList (q := q) (R := R) L θ h).card : ℝ)
      ≤ T / θ := by
  exact scoreList_card_le_of_sum_le
    (score := fun i : Fin R => longCodeInfluenceScore (q := q) (R := R) L h i)
    (θ := θ) (T := T) hθ
    (fun i => longCodeInfluenceScore_nonneg (q := q) (R := R) L h i)
    hmass

/-- Score-list cardinality under the partition and balanced-mean hypotheses. -/
theorem longCodeInfluenceScoreList_card_le_of_partition
    {q R : ℕ} [NeZero q] (L : ℕ) (θ : ℝ)
    {h : LongCodeInfluencePartition q R}
    (hθ : 0 < θ)
    (hnonneg : LongCodeInfluencePartitionNonneg h)
    (hsum : LongCodeInfluencePartitionSumsToOne h)
    (hbalanced : LongCodeInfluencePartitionBalanced h) :
    ((longCodeInfluenceScoreList (q := q) (R := R) L θ h).card : ℝ)
      ≤
    ((L : ℝ) * (1 - 1 / q)) / θ := by
  exact longCodeInfluenceScoreList_card_le_of_mass_le
    (q := q) (R := R) L θ ((L : ℝ) * (1 - 1 / q)) h hθ
    (sum_longCodeInfluenceScore_le_of_partition
      (q := q) (R := R) L hnonneg hsum hbalanced)

/-- Folded-fiber score lists have bounded cardinality. -/
theorem longCodeInfluenceScoreList_fiber_card_le
    {q R : ℕ} [NeZero q] (L : ℕ) (θ : ℝ)
    (F : LongCodeFunc q R) (hF : LongCodeFolded F) (hθ : 0 < θ) :
    ((longCodeInfluenceScoreList (q := q) (R := R) L θ
        (fun a : LongCodeValue q => longCodeFiber F a)).card : ℝ)
      ≤
    ((L : ℝ) * (1 - 1 / q)) / θ := by
  exact longCodeInfluenceScoreList_card_le_of_mass_le
    (q := q) (R := R) L θ ((L : ℝ) * (1 - 1 / q))
    (fun a : LongCodeValue q => longCodeFiber F a) hθ
    (sum_longCodeInfluenceScore_fiber_le (q := q) (R := R) L F hF)

/-- Permuting the cube transports endpoint scores covariantly. -/
theorem longCodeInfluenceScore_permute
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    (L : ℕ) (h : LongCodeInfluencePartition q R) (i : Fin R) :
    longCodeInfluenceScore (q := q) (R := R) L
        (fun a => longCodePermuteRealFunc (q := q) (R := R) π (h a)) i
      =
    longCodeInfluenceScore (q := q) (R := R) L h (π i) := by
  unfold longCodeInfluenceScore
  refine Finset.sum_congr rfl ?_
  intro a _ha
  exact longCodeLowDegreeInfluence_permute (q := q) (R := R) π L (h a) i

end

end
end UniqueGames
