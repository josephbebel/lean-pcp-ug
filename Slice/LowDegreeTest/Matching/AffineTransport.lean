import Slice.LowDegreeTest.Matching.CompletionTransport

/-!
# Pulling polynomials back along an oriented pair of coordinates

The substitution `orientedPairPullbackPolynomial`, which does not increase degree, and the
coordinate maps used to compare the cube restrictions of two adjacent matchings.
-/

namespace Slice.LowDegreeTest

/-- The coordinates `k ↦ x_{φ k}`, except that coordinate `i` is complemented when `fi = true`
and coordinate `j` is complemented when `fj = true`. -/
noncomputable def orientedPairPullbackCoordinate
    {X ι κ : Type*} [DecidableEq ι]
    (coordinate : X → κ → Bool) (φ : ι → κ) (i j : ι)
    (fi fj : Bool) : X → ι → Bool :=
  fun x k =>
    if k = i then
      if fi = true then !(coordinate x (φ k)) else coordinate x (φ k)
    else if k = j then
      if fj = true then !(coordinate x (φ k)) else coordinate x (φ k)
    else
      coordinate x (φ k)

/-- The pullback of `p` along `φ` with the orientation flips `fi`, `fj` on the coordinates `i`
and `j`: the substitution `x_k ↦ x_{φ k}` (`groupPolynomialMap φ p`), except that `x_i` becomes
`1 - x_{φ i}` when only `fi` is set and `x_j` becomes `1 - x_{φ j}` when only `fj` is set
(`affinePairSubstitutePolynomial`); when both are set, the renamed polynomial is complemented in
the variable `φ i`. When `i ≠ j` are the only coordinates sent to `φ i = φ j`, it evaluates as
`p` at `orientedPairPullbackCoordinate` (`eval_orientedPairPullbackPolynomial`). -/
noncomputable def orientedPairPullbackPolynomial
    {ι κ G : Type*} [AddCommGroup G] [DecidableEq ι] [DecidableEq κ]
    (φ : ι → κ) (i j : ι) (fi fj : Bool)
    (p : GroupPolynomial ι G) : GroupPolynomial κ G :=
  if fi = true then
    if fj = true then
      affineCoordinateComplementPolynomial (φ i) (groupPolynomialMap φ p)
    else
      affinePairSubstitutePolynomial φ i j p
  else if fj = true then
    affinePairSubstitutePolynomial φ j i p
  else
    groupPolynomialMap φ p

/-- If `i ≠ j` are the only coordinates sent to `φ i = φ j`, the oriented pullback of `p`
evaluates to `p` at the oriented pullback coordinates. -/
lemma eval_orientedPairPullbackPolynomial
    {X ι κ G : Type*} [AddCommGroup G]
    [DecidableEq ι] [DecidableEq κ]
    (coordinate : X → κ → Bool) (φ : ι → κ) (i j : ι)
    (fi fj : Bool) (hij : i ≠ j) (hφ : φ i = φ j)
    (hcollision : ∀ k, φ k = φ i → k = i ∨ k = j)
    (p : GroupPolynomial ι G) (x : X) :
    GroupPolynomial.eval
        (orientedPairPullbackPolynomial φ i j fi fj p) coordinate x =
      GroupPolynomial.eval p
        (orientedPairPullbackCoordinate coordinate φ i j fi fj) x := by
  classical
  by_cases hfi : fi = true
  · rw [hfi] at *
    by_cases hfj : fj = true
    · rw [hfj] at *
      have hcoord :
          (fun y k => affineCoordinateComplement coordinate (φ i) y (φ k)) =
            orientedPairPullbackCoordinate coordinate φ i j true true := by
        funext y k
        by_cases hki : k = i
        · subst k
          simp [affineCoordinateComplement, orientedPairPullbackCoordinate]
        · by_cases hkj : k = j
          · subst k
            simp [affineCoordinateComplement, orientedPairPullbackCoordinate,
              hφ, hij.symm]
          · have hφk : φ k ≠ φ i := by
              intro hk
              rcases hcollision k hk with rfl | rfl
              · exact hki rfl
              · exact hkj rfl
            simp [affineCoordinateComplement, orientedPairPullbackCoordinate,
              hki, hkj, hφk]
      simp [orientedPairPullbackPolynomial]
      calc
        GroupPolynomial.eval
            (affineCoordinateComplementPolynomial (φ i) (groupPolynomialMap φ p))
            coordinate x =
          GroupPolynomial.eval (groupPolynomialMap φ p)
            (affineCoordinateComplement coordinate (φ i)) x :=
              eval_affineCoordinateComplementPolynomial coordinate (φ i)
                (groupPolynomialMap φ p) x
        _ = GroupPolynomial.eval p
            (fun y k => affineCoordinateComplement coordinate (φ i) y (φ k)) x :=
              eval_groupPolynomialMap (affineCoordinateComplement coordinate (φ i)) φ p x
        _ = GroupPolynomial.eval p
            (orientedPairPullbackCoordinate coordinate φ i j true true) x := by
              exact congrArg (fun q => GroupPolynomial.eval p q x) hcoord
    · have hfj0 : fj = false := Bool.eq_false_of_ne_true hfj
      rw [hfj0] at *
      have hcoord :
          (fun y k => affinePairSubstituteCoordinate coordinate φ i y k) =
            orientedPairPullbackCoordinate coordinate φ i j true false := by
        funext y k
        by_cases hki : k = i
        · subst k
          simp [affinePairSubstituteCoordinate, orientedPairPullbackCoordinate]
        · by_cases hkj : k = j
          · subst k
            simp [affinePairSubstituteCoordinate, orientedPairPullbackCoordinate,
              hij.symm]
          · simp [affinePairSubstituteCoordinate, orientedPairPullbackCoordinate,
              hki, hkj]
      simp [orientedPairPullbackPolynomial]
      calc
        GroupPolynomial.eval (affinePairSubstitutePolynomial φ i j p) coordinate x =
            GroupPolynomial.eval p
              (affinePairSubstituteCoordinate coordinate φ i) x :=
          eval_affinePairSubstitutePolynomial coordinate φ i j hij hφ p x
        _ = GroupPolynomial.eval p
              (orientedPairPullbackCoordinate coordinate φ i j true false) x := by
          exact congrArg (fun q => GroupPolynomial.eval p q x) hcoord
  · have hfi0 : fi = false := Bool.eq_false_of_ne_true hfi
    rw [hfi0] at *
    by_cases hfj : fj = true
    · rw [hfj] at *
      have hcoord :
          (fun y k => affinePairSubstituteCoordinate coordinate φ j y k) =
            orientedPairPullbackCoordinate coordinate φ i j false true := by
        funext y k
        by_cases hki : k = i
        · subst k
          simp [affinePairSubstituteCoordinate, orientedPairPullbackCoordinate,
            hij]
        · by_cases hkj : k = j
          · subst k
            simp [affinePairSubstituteCoordinate, orientedPairPullbackCoordinate,
              hij.symm]
          · simp [affinePairSubstituteCoordinate, orientedPairPullbackCoordinate,
              hki, hkj]
      simp [orientedPairPullbackPolynomial]
      calc
        GroupPolynomial.eval (affinePairSubstitutePolynomial φ j i p) coordinate x =
            GroupPolynomial.eval p
              (affinePairSubstituteCoordinate coordinate φ j) x :=
          eval_affinePairSubstitutePolynomial coordinate φ j i hij.symm hφ.symm p x
        _ = GroupPolynomial.eval p
              (orientedPairPullbackCoordinate coordinate φ i j false true) x := by
          exact congrArg (fun q => GroupPolynomial.eval p q x) hcoord
    · have hfj0 : fj = false := Bool.eq_false_of_ne_true hfj
      rw [hfj0] at *
      have hcoord :
          (fun y k => coordinate y (φ k)) =
            orientedPairPullbackCoordinate coordinate φ i j false false := by
        funext y k
        simp [orientedPairPullbackCoordinate]
      simp [orientedPairPullbackPolynomial]
      calc
        GroupPolynomial.eval (groupPolynomialMap φ p) coordinate x =
            GroupPolynomial.eval p (fun y k => coordinate y (φ k)) x :=
          eval_groupPolynomialMap coordinate φ p x
        _ = GroupPolynomial.eval p
              (orientedPairPullbackCoordinate coordinate φ i j false false) x := by
          exact congrArg (fun q => GroupPolynomial.eval p q x) hcoord

/-- The oriented pullback does not increase degree. -/
lemma hasDegreeAtMost_orientedPairPullbackPolynomial
    {ι κ G : Type*} [AddCommGroup G]
    [DecidableEq ι] [DecidableEq κ]
    (φ : ι → κ) (i j : ι) (fi fj : Bool)
    (p : GroupPolynomial ι G) (d : ℕ) (hp : p.HasDegreeAtMost d) :
    (orientedPairPullbackPolynomial φ i j fi fj p).HasDegreeAtMost d := by
  classical
  by_cases hfi : fi = true
  · by_cases hfj : fj = true
    · simp [orientedPairPullbackPolynomial, hfi, hfj]
      exact hasDegreeAtMost_affineCoordinateComplementPolynomial (φ i)
        (groupPolynomialMap φ p) d (hasDegreeAtMost_groupPolynomialMap φ p d hp)
    · simp [orientedPairPullbackPolynomial, hfi, hfj]
      exact hasDegreeAtMost_affinePairSubstitutePolynomial φ i j p d hp
  · by_cases hfj : fj = true
    · simp [orientedPairPullbackPolynomial, hfi, hfj]
      exact hasDegreeAtMost_affinePairSubstitutePolynomial φ j i p d hp
    · simp [orientedPairPullbackPolynomial, hfi, hfj]
      exact hasDegreeAtMost_groupPolynomialMap φ p d hp

/-- The coordinate map of `M₁` on the mixed variables: head variables are fixed and the tail
variables follow `matchingCrossingCoordinateMap₁`. -/
noncomputable def matchingCrossingMixedCoordinateMap₁ {n₁ n₀ : ℕ}
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2) :
    MatchingVariable n₁ n₀ → MatchingVariable n₁ (n₀ - 1) :=
  Sum.elim (fun x => Sum.inl x)
    (fun k => Sum.inr (matchingCrossingCoordinateMap₁ hn M₁ M₂ hcard k))

/-- The coordinate map of `M₂` on the mixed variables: head variables are fixed and the tail
variables follow `matchingCrossingCoordinateMap₂`. -/
noncomputable def matchingCrossingMixedCoordinateMap₂ {n₁ n₀ : ℕ}
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2) :
    MatchingVariable n₁ n₀ → MatchingVariable n₁ (n₀ - 1) :=
  Sum.elim (fun x => Sum.inl x)
    (fun k => Sum.inr (matchingCrossingCoordinateMap₂ hn M₁ M₂ hcard k))

lemma freeCommonIndex_ne_freeSwitch {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n - 2)) : freeCommonIndex hn k ≠ freeSwitchIndex hn := by
  intro h
  have hval := congrArg Fin.val h
  simp [freeCommonIndex, freeSwitchIndex] at hval
  omega

/-- Only the two changed edges of `M₁` are sent to the switch coordinate. -/
lemma matchingCrossingCoordinateMap₁_collision {n₀ : ℕ}
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (hadj : matchingAdjacent M₁ M₂)
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2) :
    ∀ k, matchingCrossingCoordinateMap₁ hn M₁ M₂ hcard k =
      freeSwitchIndex hn →
      k = matchingCrossingEdgeIndex₁ h ∨
        k = matchingCrossingEdgeIndex₂ h := by
  have hchanged : matchingChangedEdges M₁ M₂ = {h.edge₁, h.edge₂} :=
    finset_eq_pair_of_card_eq_two (matchingChangedEdges_card_of_adjacent hadj)
      h.edge₁_changed h.edge₂_changed h.edge_ne.symm
  intro k hmap
  by_cases hcommon : matchingEdge M₁ k ∈ matchingCommonEdges M₁ M₂
  · have hbad : freeCommonIndex hn
        (matchingCommonCoordinateOfEdge M₁ M₂ hcard (matchingEdge M₁ k) hcommon) =
      freeSwitchIndex hn := by
      simpa [matchingCrossingCoordinateMap₁, hcommon] using hmap
    exact False.elim (freeCommonIndex_ne_freeSwitch hn _ hbad)
  · have he₁ : matchingEdge M₁ k ∈ matchingEdges M₁ := by
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    have he₂ : matchingEdge M₁ k ∉ matchingEdges M₂ := by
      intro he₂
      exact hcommon (Finset.mem_inter.mpr ⟨he₁, he₂⟩)
    have hdiff : matchingEdge M₁ k ∈ matchingChangedEdges M₁ M₂ :=
      Finset.mem_sdiff.mpr ⟨he₁, he₂⟩
    rw [hchanged] at hdiff
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdiff
    rcases hdiff with heq | heq
    · left
      apply matchingEdge_injective M₁
      calc
        matchingEdge M₁ k = h.edge₁ := heq
        _ = matchingEdge M₁ (matchingCrossingEdgeIndex₁ h) :=
          (matchingCrossingEdgeIndex₁_spec h).symm
    · right
      apply matchingEdge_injective M₁
      calc
        matchingEdge M₁ k = h.edge₂ := heq
        _ = matchingEdge M₁ (matchingCrossingEdgeIndex₂ h) :=
          (matchingCrossingEdgeIndex₂_spec h).symm

/-- Only the two new edges of `M₂` are sent to the switch coordinate. -/
lemma matchingCrossingCoordinateMap₂_collision {n₀ : ℕ}
    (hn : 2 ≤ n₀) {M₁ M₂ : PerfectMatching n₀}
    (hadj : matchingAdjacent M₁ M₂)
    (h : MatchingCrossing M₁ M₂)
    (hcard : (matchingCommonEdges M₁ M₂).card = n₀ - 2) :
    ∀ k, matchingCrossingCoordinateMap₂ hn M₁ M₂ hcard k =
      freeSwitchIndex hn →
      k = matchingCrossingCrossIndex₁ h ∨
        k = matchingCrossingCrossIndex₂ h := by
  have hchanged : matchingChangedEdges M₂ M₁ = {h.cross₁, h.cross₂} :=
    finset_eq_pair_of_card_eq_two hadj.2 h.cross₁_changed h.cross₂_changed
      h.cross_ne.symm
  intro k hmap
  by_cases hcommon : matchingEdge M₂ k ∈ matchingCommonEdges M₁ M₂
  · have hbad : freeCommonIndex hn
        (matchingCommonCoordinateOfEdge M₁ M₂ hcard (matchingEdge M₂ k) hcommon) =
      freeSwitchIndex hn := by
      simpa [matchingCrossingCoordinateMap₂, hcommon] using hmap
    exact False.elim (freeCommonIndex_ne_freeSwitch hn _ hbad)
  · have he₂ : matchingEdge M₂ k ∈ matchingEdges M₂ := by
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    have he₁ : matchingEdge M₂ k ∉ matchingEdges M₁ := by
      intro he₁
      exact hcommon (Finset.mem_inter.mpr ⟨he₁, he₂⟩)
    have hdiff : matchingEdge M₂ k ∈ matchingChangedEdges M₂ M₁ :=
      Finset.mem_sdiff.mpr ⟨he₂, he₁⟩
    rw [hchanged] at hdiff
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdiff
    rcases hdiff with heq | heq
    · left
      apply matchingEdge_injective M₂
      calc
        matchingEdge M₂ k = h.cross₁ := heq
        _ = matchingEdge M₂ (matchingCrossingCrossIndex₁ h) :=
          (matchingCrossingCrossIndex₁_spec h).symm
    · right
      apply matchingEdge_injective M₂
      calc
        matchingEdge M₂ k = h.cross₂ := heq
        _ = matchingEdge M₂ (matchingCrossingCrossIndex₂ h) :=
          (matchingCrossingCrossIndex₂_spec h).symm

end Slice.LowDegreeTest
