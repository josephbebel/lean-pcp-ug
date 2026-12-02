import Slice.LowDegreeTest.Section4.ErrorCardinality

/-!
# Disagreements on the common cube come from local errors

A disagreement of the two pulled-back local polynomials on the common cube of two crossing
matchings lies in the image of one of the two local error sets
(`matchingCrossing_cubeDisagreement_subset_commonError_union`), and these images are no larger
than the error sets themselves.
-/

namespace Slice.LowDegreeTest

/-- The splitting of a point of `BooleanCube (n₁ + n₂)` into its first `n₁` and last `n₂`
coordinates; inverse to `flattenBooleanCube`. -/
noncomputable def unflattenBooleanCube {n₁ n₂ : ℕ}
    (b : BooleanCube (n₁ + n₂)) : BooleanCube n₁ × BooleanCube n₂ :=
  (fun i => b (finSumFinEquiv (Sum.inl i)),
    fun j => b (finSumFinEquiv (Sum.inr j)))

lemma flatten_unflattenBooleanCube {n₁ n₂ : ℕ}
    (b : BooleanCube (n₁ + n₂)) :
    flattenBooleanCube (unflattenBooleanCube b).1 (unflattenBooleanCube b).2 = b := by
  have hsurj := (finSumFinEquiv (m := n₁) (n := n₂)).surjective
  funext k
  rcases hsurj k with ⟨i, rfl⟩
  rcases i with i | i
  · simp [flattenBooleanCube, unflattenBooleanCube]
  · simp only [flattenBooleanCube, unflattenBooleanCube,
      Equiv.symm_apply_apply, Sum.elim_inr]

lemma unflattenBooleanCube_injective {n₁ n₂ : ℕ} :
    Function.Injective
      (unflattenBooleanCube : BooleanCube (n₁ + n₂) →
        BooleanCube n₁ × BooleanCube n₂) := by
  intro b c h
  calc
    b = flattenBooleanCube (unflattenBooleanCube b).1
        (unflattenBooleanCube b).2 := (flatten_unflattenBooleanCube b).symm
    _ = flattenBooleanCube (unflattenBooleanCube c).1
        (unflattenBooleanCube c).2 := by rw [h]
    _ = c := flatten_unflattenBooleanCube c

lemma card_filter_le_of_injective {X Y : Type*} [Fintype X]
    [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (hf : Function.Injective f) (T : Finset Y) :
    (Finset.univ.filter (fun x => f x ∈ T)).card ≤ T.card := by
  let S : Finset X := Finset.univ.filter (fun x => f x ∈ T)
  have hsub : S.image f ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).2
  change S.card ≤ T.card
  calc
    S.card = (S.image f).card := (Finset.card_image_of_injective S hf).symm
    _ ≤ T.card := Finset.card_le_card hsub

/-- The error set of the local polynomial `p` along the perfect matching `M`: the points
`(x, b)` of `BooleanCube n₁ × BooleanCube n₀` where `p` differs from `f` at the completion
`(x, matchingCompletion M b)`. -/
noncomputable def matchingErrorSet {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G) :
    Finset (BooleanCube n₁ × BooleanCube n₀) :=
  Finset.univ.filter (fun y =>
    GroupPolynomial.eval p matchingCoordinate y ≠
      f y.1 (matchingCompletion M y.2))

lemma mem_matchingErrorSet {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (y : BooleanCube n₁ × BooleanCube n₀) :
    y ∈ matchingErrorSet M f p ↔
      GroupPolynomial.eval p matchingCoordinate y ≠
        f y.1 (matchingCompletion M y.2) := by
  simp [matchingErrorSet]

/-- The common cube `BooleanCube n₁ × BooleanCube (n₀ - 1)` of two crossing matchings, mapped
into the flattened `M₁`-cube `BooleanCube (n₁ + n₀)` through `matchingCrossingCube₁`. -/
noncomputable def matchingCrossingFlatEmbedding₁ {n₁ n₀ : ℕ}
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2) :
  BooleanCube n₁ × BooleanCube (n₀ - 1) →
      BooleanCube (n₁ + n₀) :=
  fun y => flattenBooleanCube y.1
    (matchingCrossingCube₁ (n := n₀) hn h hcard y.2)

/-- The common cube `BooleanCube n₁ × BooleanCube (n₀ - 1)` of two crossing matchings, mapped
into the flattened `M₂`-cube `BooleanCube (n₁ + n₀)` through `matchingCrossingCube₂`. -/
noncomputable def matchingCrossingFlatEmbedding₂ {n₁ n₀ : ℕ}
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2) :
  BooleanCube n₁ × BooleanCube (n₀ - 1) →
      BooleanCube (n₁ + n₀) :=
  fun y => flattenBooleanCube y.1
    (matchingCrossingCube₂ (n := n₀) hn h hcard y.2)

lemma matchingCrossingFlatEmbedding₁_injective {n₁ n₀ : ℕ}
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2) :
    Function.Injective (matchingCrossingFlatEmbedding₁ (n₁ := n₁) hn h hcard) := by
  intro y₁ y₂ heq
  apply matchingCrossingCommonEmbedding₁_injective (n₁ := n₁) (n₀ := n₀) hn h hcard
  apply flattenBooleanCube_injective
  simpa [matchingCrossingFlatEmbedding₁] using heq

lemma matchingCrossingFlatEmbedding₂_injective {n₁ n₀ : ℕ}
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2) :
    Function.Injective (matchingCrossingFlatEmbedding₂ (n₁ := n₁) hn h hcard) := by
  intro y₁ y₂ heq
  apply matchingCrossingCommonEmbedding₂_injective (n₁ := n₁) (n₀ := n₀) hn h hcard
  apply flattenBooleanCube_injective
  simpa [matchingCrossingFlatEmbedding₂] using heq

/-- The points of the flattened common cube `BooleanCube (n₁ + (n₀ - 1))` whose image in the
`M₁`-cube lies in the matching error set of `p` along `M₁`. -/
noncomputable def matchingCrossingCommonErrorSet₁ {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G) :
    Finset (BooleanCube (n₁ + (n₀ - 1))) :=
  Finset.univ.filter (fun b =>
    ((unflattenBooleanCube b).1,
      matchingCrossingCube₁ hn h hcard (unflattenBooleanCube b).2) ∈
      matchingErrorSet M₁ f p)

/-- The points of the flattened common cube `BooleanCube (n₁ + (n₀ - 1))` whose image in the
`M₂`-cube lies in the matching error set of `p` along `M₂`. -/
noncomputable def matchingCrossingCommonErrorSet₂ {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G) :
    Finset (BooleanCube (n₁ + (n₀ - 1))) :=
  Finset.univ.filter (fun b =>
    ((unflattenBooleanCube b).1,
      matchingCrossingCube₂ hn h hcard (unflattenBooleanCube b).2) ∈
      matchingErrorSet M₂ f p)

lemma card_matchingCrossingCommonErrorSet₁_le {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G) :
    (matchingCrossingCommonErrorSet₁ hn h hcard f p).card ≤
      (matchingErrorSet M₁ f p).card := by
  apply card_filter_le_of_injective
    (fun b =>
      ((unflattenBooleanCube b).1,
        matchingCrossingCube₁ hn h hcard (unflattenBooleanCube b).2))
  · exact matchingCrossingCommonEmbedding₁_injective hn h hcard |>.comp
      unflattenBooleanCube_injective

lemma card_matchingCrossingCommonErrorSet₂_le {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G) :
    (matchingCrossingCommonErrorSet₂ hn h hcard f p).card ≤
      (matchingErrorSet M₂ f p).card := by
  apply card_filter_le_of_injective
    (fun b =>
      ((unflattenBooleanCube b).1,
        matchingCrossingCube₂ hn h hcard (unflattenBooleanCube b).2))
  · exact matchingCrossingCommonEmbedding₂_injective hn h hcard |>.comp
      unflattenBooleanCube_injective

/-- For adjacent crossing matchings `M₁, M₂` with `n₀ - 2` common edges, every point of the
common cube where the pullbacks of `p₁` and `p₂` disagree lies in the pulled-back error set of
`p₁` along `M₁` or of `p₂` along `M₂`. -/
theorem matchingCrossing_cubeDisagreement_subset_commonError_union
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (hadj : matchingAdjacent M₁ M₂)
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p₁ p₂ : GroupPolynomial (MatchingVariable n₁ n₀) G) :
    cubeDisagreement
        (flattenGroupPolynomial
          (matchingCrossingPullbackPolynomial₁ hn h hcard p₁))
        (flattenGroupPolynomial
          (matchingCrossingPullbackPolynomial₂ hn h hcard p₂)) ⊆
      matchingCrossingCommonErrorSet₁ hn h hcard f p₁ ∪
        matchingCrossingCommonErrorSet₂ hn h hcard f p₂ := by
  classical
  intro b hb
  have hbneq :
      GroupPolynomial.eval
          (flattenGroupPolynomial
            (matchingCrossingPullbackPolynomial₁ hn h hcard p₁))
          (fun b k => b k) b ≠
        GroupPolynomial.eval
          (flattenGroupPolynomial
            (matchingCrossingPullbackPolynomial₂ hn h hcard p₂))
          (fun b k => b k) b := by
    exact (Finset.mem_filter.mp hb).2
  by_cases hb₁ : b ∈ matchingCrossingCommonErrorSet₁ hn h hcard f p₁
  · exact Finset.mem_union.mpr (Or.inl hb₁)
  · apply Finset.mem_union.mpr
    right
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ _
    by_contra hb₂
    have herror₁ :
        ((unflattenBooleanCube b).1,
          matchingCrossingCube₁ hn h hcard (unflattenBooleanCube b).2) ∉
          matchingErrorSet M₁ f p₁ := by
      intro hmem
      apply hb₁
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hmem⟩
    have herror₂ :
        ((unflattenBooleanCube b).1,
          matchingCrossingCube₂ hn h hcard (unflattenBooleanCube b).2) ∉
          matchingErrorSet M₂ f p₂ := by
      intro hmem
      apply hb₂
      have hpred := (mem_matchingErrorSet M₂ f p₂
        ((unflattenBooleanCube b).1,
          matchingCrossingCube₂ hn h hcard (unflattenBooleanCube b).2)).mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpred⟩
    have heval₁ :
        GroupPolynomial.eval p₁ matchingCoordinate
            ((unflattenBooleanCube b).1,
              matchingCrossingCube₁ hn h hcard (unflattenBooleanCube b).2) =
          f (unflattenBooleanCube b).1
            (matchingCompletion M₁
              (matchingCrossingCube₁ hn h hcard (unflattenBooleanCube b).2)) := by
      by_contra hne
      exact herror₁ ((mem_matchingErrorSet M₁ f p₁ _).mpr hne)
    have heval₂ :
        GroupPolynomial.eval p₂ matchingCoordinate
            ((unflattenBooleanCube b).1,
              matchingCrossingCube₂ hn h hcard (unflattenBooleanCube b).2) =
          f (unflattenBooleanCube b).1
            (matchingCompletion M₂
              (matchingCrossingCube₂ hn h hcard (unflattenBooleanCube b).2)) := by
      by_contra hne
      exact herror₂ ((mem_matchingErrorSet M₂ f p₂ _).mpr hne)
    have hcompletion := matchingCrossing_matchingCompletion_eq hn hadj h hcard
      (unflattenBooleanCube b).2
    have hf :
        f (unflattenBooleanCube b).1
            (matchingCompletion M₁
              (matchingCrossingCube₁ hn h hcard (unflattenBooleanCube b).2)) =
          f (unflattenBooleanCube b).1
            (matchingCompletion M₂
              (matchingCrossingCube₂ hn h hcard (unflattenBooleanCube b).2)) :=
      congrArg (fun s => f (unflattenBooleanCube b).1 s) hcompletion
    have hpull :
        GroupPolynomial.eval
            (matchingCrossingPullbackPolynomial₁ hn h hcard p₁)
            matchingCoordinate (unflattenBooleanCube b) =
          GroupPolynomial.eval
            (matchingCrossingPullbackPolynomial₂ hn h hcard p₂)
            matchingCoordinate (unflattenBooleanCube b) := by
      have h₁ := eval_matchingCrossingPullbackPolynomial₁
        hn hadj h hcard p₁ (unflattenBooleanCube b).1
          (unflattenBooleanCube b).2
      have h₂ := eval_matchingCrossingPullbackPolynomial₂
        hn hadj h hcard p₂ (unflattenBooleanCube b).1
          (unflattenBooleanCube b).2
      have hcoord₁ :
          (fun y : BooleanCube n₁ × BooleanCube (n₀ - 1) =>
            fun k : MatchingVariable n₁ (n₀ - 1) =>
              matchingCoordinate (n₁ := n₁) (n₀ := n₀ - 1) (y.1, y.2) k) =
          (matchingCoordinate (n₁ := n₁) (n₀ := n₀ - 1)) := by
        funext y k
        rfl
      have hcoord₂ := hcoord₁
      rw [hcoord₁] at h₁
      rw [hcoord₂] at h₂
      calc
        _ = GroupPolynomial.eval p₁ matchingCoordinate
            ((unflattenBooleanCube b).1,
              matchingCrossingCube₁ hn h hcard (unflattenBooleanCube b).2) := by
          exact h₁
        _ = f (unflattenBooleanCube b).1
            (matchingCompletion M₁
              (matchingCrossingCube₁ hn h hcard (unflattenBooleanCube b).2)) := heval₁
        _ = f (unflattenBooleanCube b).1
            (matchingCompletion M₂
              (matchingCrossingCube₂ hn h hcard (unflattenBooleanCube b).2)) := hf
        _ = GroupPolynomial.eval p₂ matchingCoordinate
            ((unflattenBooleanCube b).1,
              matchingCrossingCube₂ hn h hcard (unflattenBooleanCube b).2) := heval₂.symm
        _ = _ := by
          exact h₂.symm
    have hy := flatten_unflattenBooleanCube b
    apply hbneq
    rw [← hy, eval_flattenGroupPolynomial, eval_flattenGroupPolynomial]
    exact hpull

/-- The number of points of the common cube where the pullbacks of `p₁` and `p₂` disagree is at
most the sum of the sizes of the two matching error sets. -/
theorem card_matchingCrossing_cubeDisagreement_le_error_sum
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (hadj : matchingAdjacent M₁ M₂)
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p₁ p₂ : GroupPolynomial (MatchingVariable n₁ n₀) G) :
    (cubeDisagreement
        (flattenGroupPolynomial
          (matchingCrossingPullbackPolynomial₁ hn h hcard p₁))
        (flattenGroupPolynomial
          (matchingCrossingPullbackPolynomial₂ hn h hcard p₂))).card ≤
      (matchingErrorSet M₁ f p₁).card + (matchingErrorSet M₂ f p₂).card := by
  have hsub := matchingCrossing_cubeDisagreement_subset_commonError_union
    hn hadj h hcard f p₁ p₂
  calc
    _ ≤ (matchingCrossingCommonErrorSet₁ hn h hcard f p₁ ∪
        matchingCrossingCommonErrorSet₂ hn h hcard f p₂).card :=
      Finset.card_le_card hsub
    _ ≤ (matchingCrossingCommonErrorSet₁ hn h hcard f p₁).card +
        (matchingCrossingCommonErrorSet₂ hn h hcard f p₂).card :=
      Finset.card_union_le _ _
    _ ≤ (matchingErrorSet M₁ f p₁).card + (matchingErrorSet M₂ f p₂).card := by
      gcongr
      · exact card_matchingCrossingCommonErrorSet₁_le hn h hcard f p₁
      · exact card_matchingCrossingCommonErrorSet₂_le hn h hcard f p₂

end Slice.LowDegreeTest
