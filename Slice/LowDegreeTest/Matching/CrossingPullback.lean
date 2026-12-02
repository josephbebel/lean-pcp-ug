import Slice.LowDegreeTest.Matching.AffineTransport

/-!
# Pulling local polynomials back to the crossing cube

For two crossing matchings, the cube polynomials on the two matching restrictions are pulled
back to a common cube of dimension `n - 1`, with degree bounds and the collision identities of
the coordinate maps.
-/

namespace Slice.LowDegreeTest

/-- The pullback of a polynomial `p` on the `M₁`-variables to the common crossing cube: the
oriented pullback along `matchingCrossingMixedCoordinateMap₁`, with the flips of
`matchingCrossingFlip₁` on the two changed edges. -/
noncomputable def matchingCrossingPullbackPolynomial₁
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G) :
    GroupPolynomial (MatchingVariable n₁ (n₀ - 1)) G :=
  orientedPairPullbackPolynomial
    (matchingCrossingMixedCoordinateMap₁ hn hcard)
    (Sum.inr (matchingCrossingEdgeIndex₁ h) : MatchingVariable n₁ n₀)
    (Sum.inr (matchingCrossingEdgeIndex₂ h) : MatchingVariable n₁ n₀)
    (matchingCrossingFlip₁ h (matchingCrossingEdgeIndex₁ h))
    (matchingCrossingFlip₁ h (matchingCrossingEdgeIndex₂ h)) p

/-- The pullback of a polynomial `p` on the `M₂`-variables to the common crossing cube, defined
as `matchingCrossingPullbackPolynomial₁` with the maps of `M₂`. -/
noncomputable def matchingCrossingPullbackPolynomial₂
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G) :
    GroupPolynomial (MatchingVariable n₁ (n₀ - 1)) G :=
  orientedPairPullbackPolynomial
    (matchingCrossingMixedCoordinateMap₂ hn hcard)
    (Sum.inr (matchingCrossingCrossIndex₁ h) : MatchingVariable n₁ n₀)
    (Sum.inr (matchingCrossingCrossIndex₂ h) : MatchingVariable n₁ n₀)
    (matchingCrossingFlip₂ h (matchingCrossingCrossIndex₁ h))
    (matchingCrossingFlip₂ h (matchingCrossingCrossIndex₂ h)) p

lemma matchingCrossingMixedPullback_indices₁_ne {n₁ n₀ : ℕ}
    {M₁ M₂ : PerfectMatching n₀} (h : MatchingCrossing M₁ M₂) :
    (Sum.inr (matchingCrossingEdgeIndex₁ h) : MatchingVariable n₁ n₀) ≠
      Sum.inr (matchingCrossingEdgeIndex₂ h) := by
  intro heq
  exact matchingCrossingEdgeIndices_ne h (Sum.inr.inj heq)

lemma matchingCrossingMixedPullback_indices₂_ne {n₁ n₀ : ℕ}
    {M₁ M₂ : PerfectMatching n₀} (h : MatchingCrossing M₁ M₂) :
    (Sum.inr (matchingCrossingCrossIndex₁ h) : MatchingVariable n₁ n₀) ≠
      Sum.inr (matchingCrossingCrossIndex₂ h) := by
  intro heq
  exact matchingCrossingCrossIndices_ne h (Sum.inr.inj heq)

lemma matchingCrossingMixedCoordinateMap₁_switch₁ {n₁ n₀ : ℕ}
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2) :
    matchingCrossingMixedCoordinateMap₁ (n₁ := n₁) hn hcard
        (Sum.inr (matchingCrossingEdgeIndex₁ h)) =
      (Sum.inr (freeSwitchIndex hn) : MatchingVariable n₁ (n₀ - 1)) := by
  simp [matchingCrossingMixedCoordinateMap₁,
    matchingCrossingCoordinateMap₁_edge₁ hn h hcard]

lemma matchingCrossingMixedCoordinateMap₁_switch₂ {n₁ n₀ : ℕ}
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2) :
    matchingCrossingMixedCoordinateMap₁ (n₁ := n₁) hn hcard
        (Sum.inr (matchingCrossingEdgeIndex₂ h)) =
      (Sum.inr (freeSwitchIndex hn) : MatchingVariable n₁ (n₀ - 1)) := by
  simp [matchingCrossingMixedCoordinateMap₁,
    matchingCrossingCoordinateMap₁_edge₂ hn h hcard]

lemma matchingCrossingMixedCoordinateMap₂_switch₁ {n₁ n₀ : ℕ}
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2) :
    matchingCrossingMixedCoordinateMap₂ (n₁ := n₁) hn hcard
        (Sum.inr (matchingCrossingCrossIndex₁ h)) =
      (Sum.inr (freeSwitchIndex hn) : MatchingVariable n₁ (n₀ - 1)) := by
  simp [matchingCrossingMixedCoordinateMap₂,
    matchingCrossingCoordinateMap₂_cross₁ hn h hcard]

lemma matchingCrossingMixedCoordinateMap₂_switch₂ {n₁ n₀ : ℕ}
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2) :
    matchingCrossingMixedCoordinateMap₂ (n₁ := n₁) hn hcard
        (Sum.inr (matchingCrossingCrossIndex₂ h)) =
      (Sum.inr (freeSwitchIndex hn) : MatchingVariable n₁ (n₀ - 1)) := by
  simp [matchingCrossingMixedCoordinateMap₂,
    matchingCrossingCoordinateMap₂_cross₂ hn h hcard]

lemma matchingCrossingMixedCoordinateMap₁_collision {n₁ n₀ : ℕ}
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (hadj : matchingAdjacent M₁ M₂)
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2) :
    ∀ k, matchingCrossingMixedCoordinateMap₁ (n₁ := n₁) hn hcard k =
      (Sum.inr (freeSwitchIndex hn) : MatchingVariable n₁ (n₀ - 1)) →
      k = (Sum.inr (matchingCrossingEdgeIndex₁ h) : MatchingVariable n₁ n₀) ∨
        k = (Sum.inr (matchingCrossingEdgeIndex₂ h) : MatchingVariable n₁ n₀) := by
  intro k hk
  rcases k with k | k
  · cases hk
  · have hk' : matchingCrossingCoordinateMap₁ hn M₁ M₂ hcard k =
        freeSwitchIndex hn := by
      simpa [matchingCrossingMixedCoordinateMap₁] using Sum.inr.inj hk
    rcases matchingCrossingCoordinateMap₁_collision hn hadj h hcard k hk' with h1 | h2
    · exact Or.inl (congrArg Sum.inr h1)
    · exact Or.inr (congrArg Sum.inr h2)

lemma matchingCrossingMixedCoordinateMap₂_collision {n₁ n₀ : ℕ}
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (hadj : matchingAdjacent M₁ M₂)
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2) :
    ∀ k, matchingCrossingMixedCoordinateMap₂ (n₁ := n₁) hn hcard k =
      (Sum.inr (freeSwitchIndex hn) : MatchingVariable n₁ (n₀ - 1)) →
      k = (Sum.inr (matchingCrossingCrossIndex₁ h) : MatchingVariable n₁ n₀) ∨
        k = (Sum.inr (matchingCrossingCrossIndex₂ h) : MatchingVariable n₁ n₀) := by
  intro k hk
  rcases k with k | k
  · cases hk
  · have hk' : matchingCrossingCoordinateMap₂ hn M₁ M₂ hcard k =
        freeSwitchIndex hn := by
      simpa [matchingCrossingMixedCoordinateMap₂] using Sum.inr.inj hk
    rcases matchingCrossingCoordinateMap₂_collision hn hadj h hcard k hk' with h1 | h2
    · exact Or.inl (congrArg Sum.inr h1)
    · exact Or.inr (congrArg Sum.inr h2)

lemma hasDegreeAtMost_matchingCrossingPullbackPolynomial₁
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) :
    (matchingCrossingPullbackPolynomial₁ hn h hcard p).HasDegreeAtMost d := by
  exact hasDegreeAtMost_orientedPairPullbackPolynomial
    (matchingCrossingMixedCoordinateMap₁ hn hcard)
    (Sum.inr (matchingCrossingEdgeIndex₁ h) : MatchingVariable n₁ n₀)
    (Sum.inr (matchingCrossingEdgeIndex₂ h) : MatchingVariable n₁ n₀)
    (matchingCrossingFlip₁ h (matchingCrossingEdgeIndex₁ h))
    (matchingCrossingFlip₁ h (matchingCrossingEdgeIndex₂ h)) p d hp

lemma hasDegreeAtMost_matchingCrossingPullbackPolynomial₂
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) :
    (matchingCrossingPullbackPolynomial₂ hn h hcard p).HasDegreeAtMost d := by
  exact hasDegreeAtMost_orientedPairPullbackPolynomial
    (matchingCrossingMixedCoordinateMap₂ hn hcard)
    (Sum.inr (matchingCrossingCrossIndex₁ h) : MatchingVariable n₁ n₀)
    (Sum.inr (matchingCrossingCrossIndex₂ h) : MatchingVariable n₁ n₀)
    (matchingCrossingFlip₂ h (matchingCrossingCrossIndex₁ h))
    (matchingCrossingFlip₂ h (matchingCrossingCrossIndex₂ h)) p d hp

/-- The pullback of `p` evaluated at `(x, z)` equals `p` evaluated at `(x, b)`, where
`b = matchingCrossingCube₁ … z` is the corresponding point of the `M₁`-cube. -/
lemma eval_matchingCrossingPullbackPolynomial₁
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (hadj : matchingAdjacent M₁ M₂)
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (x : BooleanCube n₁) (z : BooleanCube (n₀ - 1)) :
    GroupPolynomial.eval (matchingCrossingPullbackPolynomial₁ hn h hcard p)
        (fun y k => matchingCoordinate (y.1, y.2) k) (x, z) =
      GroupPolynomial.eval p matchingCoordinate
        (x, matchingCrossingCube₁ hn h hcard z) := by
  have hij :
      (Sum.inr (matchingCrossingEdgeIndex₁ h) : MatchingVariable n₁ n₀) ≠
        Sum.inr (matchingCrossingEdgeIndex₂ h) :=
    matchingCrossingMixedPullback_indices₁_ne h
  have hφ : matchingCrossingMixedCoordinateMap₁ (n₁ := n₁) hn hcard
        (Sum.inr (matchingCrossingEdgeIndex₁ h) : MatchingVariable n₁ n₀) =
      matchingCrossingMixedCoordinateMap₁ (n₁ := n₁) hn hcard
        (Sum.inr (matchingCrossingEdgeIndex₂ h) : MatchingVariable n₁ n₀) := by
    rw [matchingCrossingMixedCoordinateMap₁_switch₁,
      matchingCrossingMixedCoordinateMap₁_switch₂]
  have hcollision := matchingCrossingMixedCoordinateMap₁_collision
    (n₁ := n₁) hn hadj h hcard
  have hswitch := matchingCrossingMixedCoordinateMap₁_switch₁
    (n₁ := n₁) hn h hcard
  have hcollision' : ∀ k : MatchingVariable n₁ n₀,
      matchingCrossingMixedCoordinateMap₁ hn hcard k =
        matchingCrossingMixedCoordinateMap₁ hn hcard
          (Sum.inr (matchingCrossingEdgeIndex₁ h) : MatchingVariable n₁ n₀) →
      k = (Sum.inr (matchingCrossingEdgeIndex₁ h) : MatchingVariable n₁ n₀) ∨
        k = Sum.inr (matchingCrossingEdgeIndex₂ h) := by
    intro k hk
    apply hcollision k
    exact hk.trans hswitch
  let coordinate :
      (BooleanCube n₁ × BooleanCube (n₀ - 1)) →
        MatchingVariable n₁ (n₀ - 1) → Bool :=
    fun y k => matchingCoordinate (y.1, y.2) k
  have hcoord :
      (fun k : MatchingVariable n₁ n₀ =>
        orientedPairPullbackCoordinate coordinate
          (matchingCrossingMixedCoordinateMap₁ hn hcard)
          (Sum.inr (matchingCrossingEdgeIndex₁ h) : MatchingVariable n₁ n₀)
          (Sum.inr (matchingCrossingEdgeIndex₂ h) : MatchingVariable n₁ n₀)
          (matchingCrossingFlip₁ h (matchingCrossingEdgeIndex₁ h))
          (matchingCrossingFlip₁ h (matchingCrossingEdgeIndex₂ h))
          (x, z) k) =
        (fun k : MatchingVariable n₁ n₀ =>
          matchingCoordinate (x, matchingCrossingCube₁ hn h hcard z) k) := by
    funext k
    rcases k with k | k
    · rfl
    · by_cases hk₁ : k = matchingCrossingEdgeIndex₁ h
      · subst k
        simp [coordinate, orientedPairPullbackCoordinate,
          matchingCrossingMixedCoordinateMap₁, matchingCrossingCube₁,
          matchingCrossingCoordinateMap₁_edge₁, matchingCoordinate]
      · by_cases hk₂ : k = matchingCrossingEdgeIndex₂ h
        · subst k
          have hne : matchingCrossingEdgeIndex₂ h ≠
              matchingCrossingEdgeIndex₁ h :=
            (matchingCrossingEdgeIndices_ne h).symm
          simp [coordinate, orientedPairPullbackCoordinate,
            matchingCrossingMixedCoordinateMap₁, matchingCrossingCube₁,
            matchingCrossingCoordinateMap₁_edge₂, matchingCoordinate, hne]
        · simp [coordinate, orientedPairPullbackCoordinate,
            matchingCrossingMixedCoordinateMap₁, matchingCrossingCube₁,
            matchingCrossingFlip₁, matchingCoordinate, hk₁, hk₂]
  have heval := eval_orientedPairPullbackPolynomial coordinate
    (matchingCrossingMixedCoordinateMap₁ hn hcard)
    (Sum.inr (matchingCrossingEdgeIndex₁ h) : MatchingVariable n₁ n₀)
    (Sum.inr (matchingCrossingEdgeIndex₂ h) : MatchingVariable n₁ n₀)
    (matchingCrossingFlip₁ h (matchingCrossingEdgeIndex₁ h))
    (matchingCrossingFlip₁ h (matchingCrossingEdgeIndex₂ h)) hij hφ hcollision' p
    (x, z)
  calc
    GroupPolynomial.eval (matchingCrossingPullbackPolynomial₁ hn h hcard p)
        (fun y k => matchingCoordinate (y.1, y.2) k) (x, z) =
      GroupPolynomial.eval p
        (orientedPairPullbackCoordinate coordinate
          (matchingCrossingMixedCoordinateMap₁ hn hcard)
          (Sum.inr (matchingCrossingEdgeIndex₁ h) : MatchingVariable n₁ n₀)
          (Sum.inr (matchingCrossingEdgeIndex₂ h) : MatchingVariable n₁ n₀)
          (matchingCrossingFlip₁ h (matchingCrossingEdgeIndex₁ h))
          (matchingCrossingFlip₁ h (matchingCrossingEdgeIndex₂ h))) (x, z) := by
        simpa [matchingCrossingPullbackPolynomial₁, coordinate] using heval
    _ = GroupPolynomial.eval p matchingCoordinate
        (x, matchingCrossingCube₁ hn h hcard z) := by
      apply eval_groupPolynomial_congr
      intro k
      exact congrFun hcoord k

/-- The pullback of `p` evaluated at `(x, z)` equals `p` evaluated at `(x, b)`, where
`b = matchingCrossingCube₂ … z` is the corresponding point of the `M₂`-cube. -/
lemma eval_matchingCrossingPullbackPolynomial₂
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (hadj : matchingAdjacent M₁ M₂)
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (x : BooleanCube n₁) (z : BooleanCube (n₀ - 1)) :
    GroupPolynomial.eval (matchingCrossingPullbackPolynomial₂ hn h hcard p)
        (fun y k => matchingCoordinate (y.1, y.2) k) (x, z) =
      GroupPolynomial.eval p matchingCoordinate
        (x, matchingCrossingCube₂ hn h hcard z) := by
  have hij :
      (Sum.inr (matchingCrossingCrossIndex₁ h) : MatchingVariable n₁ n₀) ≠
        Sum.inr (matchingCrossingCrossIndex₂ h) :=
    matchingCrossingMixedPullback_indices₂_ne h
  have hφ : matchingCrossingMixedCoordinateMap₂ (n₁ := n₁) hn hcard
        (Sum.inr (matchingCrossingCrossIndex₁ h) : MatchingVariable n₁ n₀) =
      matchingCrossingMixedCoordinateMap₂ (n₁ := n₁) hn hcard
        (Sum.inr (matchingCrossingCrossIndex₂ h) : MatchingVariable n₁ n₀) := by
    rw [matchingCrossingMixedCoordinateMap₂_switch₁,
      matchingCrossingMixedCoordinateMap₂_switch₂]
  have hcollision := matchingCrossingMixedCoordinateMap₂_collision
    (n₁ := n₁) hn hadj h hcard
  have hswitch := matchingCrossingMixedCoordinateMap₂_switch₁
    (n₁ := n₁) hn h hcard
  have hcollision' : ∀ k : MatchingVariable n₁ n₀,
      matchingCrossingMixedCoordinateMap₂ hn hcard k =
        matchingCrossingMixedCoordinateMap₂ hn hcard
          (Sum.inr (matchingCrossingCrossIndex₁ h) : MatchingVariable n₁ n₀) →
      k = (Sum.inr (matchingCrossingCrossIndex₁ h) : MatchingVariable n₁ n₀) ∨
        k = Sum.inr (matchingCrossingCrossIndex₂ h) := by
    intro k hk
    apply hcollision k
    exact hk.trans hswitch
  let coordinate :
      (BooleanCube n₁ × BooleanCube (n₀ - 1)) →
        MatchingVariable n₁ (n₀ - 1) → Bool :=
    fun y k => matchingCoordinate (y.1, y.2) k
  have hcoord :
      (fun k : MatchingVariable n₁ n₀ =>
        orientedPairPullbackCoordinate coordinate
          (matchingCrossingMixedCoordinateMap₂ hn hcard)
          (Sum.inr (matchingCrossingCrossIndex₁ h) : MatchingVariable n₁ n₀)
          (Sum.inr (matchingCrossingCrossIndex₂ h) : MatchingVariable n₁ n₀)
          (matchingCrossingFlip₂ h (matchingCrossingCrossIndex₁ h))
          (matchingCrossingFlip₂ h (matchingCrossingCrossIndex₂ h))
          (x, z) k) =
        (fun k : MatchingVariable n₁ n₀ =>
          matchingCoordinate (x, matchingCrossingCube₂ hn h hcard z) k) := by
    funext k
    rcases k with k | k
    · rfl
    · by_cases hk₁ : k = matchingCrossingCrossIndex₁ h
      · subst k
        simp [coordinate, orientedPairPullbackCoordinate,
          matchingCrossingMixedCoordinateMap₂, matchingCrossingCube₂,
          matchingCrossingCoordinateMap₂_cross₁, matchingCoordinate]
      · by_cases hk₂ : k = matchingCrossingCrossIndex₂ h
        · subst k
          have hne : matchingCrossingCrossIndex₂ h ≠
              matchingCrossingCrossIndex₁ h :=
            (matchingCrossingCrossIndices_ne h).symm
          simp [coordinate, orientedPairPullbackCoordinate,
            matchingCrossingMixedCoordinateMap₂, matchingCrossingCube₂,
            matchingCrossingCoordinateMap₂_cross₂, matchingCoordinate, hne]
        · simp [coordinate, orientedPairPullbackCoordinate,
            matchingCrossingMixedCoordinateMap₂, matchingCrossingCube₂,
            matchingCrossingFlip₂, matchingCoordinate, hk₁, hk₂]
  have heval := eval_orientedPairPullbackPolynomial coordinate
    (matchingCrossingMixedCoordinateMap₂ hn hcard)
    (Sum.inr (matchingCrossingCrossIndex₁ h) : MatchingVariable n₁ n₀)
    (Sum.inr (matchingCrossingCrossIndex₂ h) : MatchingVariable n₁ n₀)
    (matchingCrossingFlip₂ h (matchingCrossingCrossIndex₁ h))
    (matchingCrossingFlip₂ h (matchingCrossingCrossIndex₂ h)) hij hφ hcollision' p
    (x, z)
  calc
    GroupPolynomial.eval (matchingCrossingPullbackPolynomial₂ hn h hcard p)
        (fun y k => matchingCoordinate (y.1, y.2) k) (x, z) =
      GroupPolynomial.eval p
        (orientedPairPullbackCoordinate coordinate
          (matchingCrossingMixedCoordinateMap₂ hn hcard)
          (Sum.inr (matchingCrossingCrossIndex₁ h) : MatchingVariable n₁ n₀)
          (Sum.inr (matchingCrossingCrossIndex₂ h) : MatchingVariable n₁ n₀)
          (matchingCrossingFlip₂ h (matchingCrossingCrossIndex₁ h))
          (matchingCrossingFlip₂ h (matchingCrossingCrossIndex₂ h))) (x, z) := by
        simpa [matchingCrossingPullbackPolynomial₂, coordinate] using heval
    _ = GroupPolynomial.eval p matchingCoordinate
        (x, matchingCrossingCube₂ hn h hcard z) := by
      apply eval_groupPolynomial_congr
      intro k
      exact congrFun hcoord k

end Slice.LowDegreeTest
