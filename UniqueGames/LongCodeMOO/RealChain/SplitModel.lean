import UniqueGames.LongCodeMOO.RealChain.Model

/-!
# Active and inactive Gaussians of the real-basis chain

The Gaussians of the real-basis chain are indexed by pairs `(j, u)` of a coordinate `j` and a
real basis vector `u`. This file fixes a coordinate `k`, splits the index set into the active
indices `(k, u)` and the inactive indices `(j, u)` with `j ≠ k`, and defines the map
`longCodePaperRealSplitAssemble` reassembling a full Gaussian vector from its active and inactive
parts. It shows that the Gaussian block at step `k` of the assembled vector depends on the active
part only through `∑ u, c_u · ya u`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The inactive Gaussian indices for coordinate `k`: pairs `(j, u)` with `j ≠ k`. -/
abbrev longCodePaperRealInactiveIndex
    (q R : ℕ) [NeZero q] (k : Fin R) :=
  {s : longCodePaperRealGaussianIndex q R // s.1 ≠ k}

/-- The active Gaussian indices `(k, u)` for coordinate `k` are in bijection with the real basis
vectors `u`. -/
noncomputable def longCodePaperRealActiveSubtypeEquiv
    {q R : ℕ} [NeZero q] (k : Fin R) :
    {s : longCodePaperRealGaussianIndex q R // s.1 = k} ≃ LongCodePaperRealCoord q where
  toFun s := s.1.2
  invFun u := ⟨(k, u), rfl⟩
  left_inv s := by
    cases s with
    | mk s hs =>
        cases s with
        | mk j u =>
            simp at hs
            subst hs
            rfl
  right_inv u := rfl

/-- An active Gaussian vector `ya`, indexed by the real basis vectors, reindexed by
`Fin (longCodePaperRealActiveGaussianDim q)`. -/
def longCodePaperRealActiveVec
    {q : ℕ} [NeZero q]
    (ya : LongCodePaperRealCoord q → ℝ) :
    Fin (longCodePaperRealActiveGaussianDim q) → ℝ :=
  fun j => ya ((longCodePaperRealActiveGaussianEquiv q).symm j)

/-- The full Gaussian vector, indexed by pairs `(j, u)`, whose entries are `ya u` at the active
indices `(k, u)` and `yr` at the inactive ones. -/
def longCodePaperRealSplitAssembleIndex
    {q R : ℕ} [NeZero q] (k : Fin R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (yr : longCodePaperRealInactiveIndex q R k → ℝ) :
    longCodePaperRealGaussianIndex q R → ℝ := by
  intro s
  by_cases hs : s.1 = k
  · exact ya ((longCodePaperRealActiveSubtypeEquiv (q := q) (R := R) k) ⟨s, hs⟩)
  · exact yr ⟨s, hs⟩

/-- The full Gaussian vector assembled from the active part `ya` and the inactive part `yr`,
reindexed by `Fin (longCodePaperRealGaussianDim q R)`. -/
def longCodePaperRealSplitAssemble
    {q R : ℕ} [NeZero q] (k : Fin R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (yr : longCodePaperRealInactiveIndex q R k → ℝ) :
    Fin (longCodePaperRealGaussianDim q R) → ℝ :=
  fun i => longCodePaperRealSplitAssembleIndex (q := q) (R := R) k ya yr
    ((longCodePaperRealGaussianEquiv q R).symm i)

theorem longCodePaperRealActiveSlice_splitAssemble
    {q R : ℕ} [NeZero q] (k : Fin R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (yr : longCodePaperRealInactiveIndex q R k → ℝ) :
    longCodePaperRealActiveSlice (q := q) (R := R) k
      (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr)
      =
    longCodePaperRealActiveVec (q := q) ya := by
  funext j
  unfold longCodePaperRealActiveSlice longCodePaperRealSplitAssemble
    longCodePaperRealSplitAssembleIndex longCodePaperRealActiveVec
  simp [longCodePaperRealActiveSubtypeEquiv]

theorem longCodePaperRealChainGaussianBlock_splitAssemble_eq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (yr : longCodePaperRealInactiveIndex q R k → ℝ) :
    longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x
      (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr)
      =
    longCodePaperRealGaussianBlock (q := q)
      (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x
        (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr))
      (longCodePaperRealActiveVec (q := q) ya) := by
  rw [longCodePaperRealChainGaussianBlock_eq_realGaussianBlock]
  rw [longCodePaperRealActiveSlice_splitAssemble]

end

end
end UniqueGames
