import Slice.LowDegreeTest.BooleanCube.Subcube

/-!
# Normalized switches between two matchings

`NormalizedMatchingSwitch M₁ M₂` says that, after relabelling the edges of `M₂` by a permutation
`sigma`, the two matchings have the same edges except that the right endpoints of the two last
edges (indices `m` and `m + 1`) are exchanged. For such a pair the file characterizes when two
cube points give the same completion (`matchingCompletion_eq_of_normalizedSwitch_iff`). It also
flattens polynomials on `{0,1}^n₁ × {0,1}^n₀` to polynomials on `{0,1}^(n₁ + n₀)`.
-/

namespace Slice.LowDegreeTest

/-- A polynomial takes the same value at two points whose coordinates agree. -/
lemma eval_groupPolynomial_congr
    {X Y ι G : Type*} [AddCommGroup G] [DecidableEq ι]
    (p : GroupPolynomial ι G) (coordinateX : X → ι → Bool)
    (coordinateY : Y → ι → Bool) (x : X) (y : Y)
    (h : ∀ i, coordinateX x i = coordinateY y i) :
    GroupPolynomial.eval p coordinateX x =
      GroupPolynomial.eval p coordinateY y := by
  have hmonomial : ∀ (c : G) (S : Finset ι),
      GroupPolynomial.monomialEval coordinateX c S x =
        GroupPolynomial.monomialEval coordinateY c S y := by
    intro c S
    unfold GroupPolynomial.monomialEval
    have hiff :
        (∀ i ∈ S, coordinateX x i = true) ↔
          ∀ i ∈ S, coordinateY y i = true := by
      constructor
      · intro hx i hi
        rw [← h i]
        exact hx i hi
      · intro hy i hi
        rw [h i]
        exact hy i hi
    by_cases hc : ∀ i ∈ S, coordinateX x i = true
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun hy => hc (hiff.mpr hy))]
  cases p with
  | mk terms =>
      induction terms with
      | nil => simp [GroupPolynomial.eval]
      | cons t ts ih =>
          simp only [GroupPolynomial.eval, List.map_cons, List.sum_cons]
          rw [hmonomial]
          have ih' :
              (List.map (fun t => GroupPolynomial.monomialEval coordinateX
                t.1 t.2 x) ts).sum =
                (List.map (fun t => GroupPolynomial.monomialEval coordinateY
                  t.1 t.2 y) ts).sum := by
            simpa [GroupPolynomial.eval] using ih
          exact congrArg (fun z : G =>
            GroupPolynomial.monomialEval coordinateY t.1 t.2 y + z) ih'

/-- The index `m` of the first of the two switched edges in `Fin (m + 2)`. -/
def switchFirstIndex {m : ℕ} : Fin (m + 2) :=
  Fin.castSucc (Fin.last m)

/-- The index `m + 1` of the second of the two switched edges in `Fin (m + 2)`. -/
def switchSecondIndex {m : ℕ} : Fin (m + 2) :=
  Fin.last (m + 1)

/-- The index in `Fin (m + 2)` of the `k`-th common edge, for `k < m`. -/
def switchCommonIndex {m : ℕ} (k : Fin m) : Fin (m + 2) :=
  Fin.castAdd 2 k

/-- The cube point `b ∘ σ.symm`, which relabels coordinates by `σ`. -/
def switchReindexCube {m : ℕ} (σ : Fin (m + 2) ≃ Fin (m + 2))
    (b : BooleanCube (m + 2)) : BooleanCube (m + 2) :=
  fun k => b (σ.symm k)

/-- A normalized switch from `M₁` to `M₂`: a relabelling `sigma` of the edge indices such that
the `k`-th edge of `M₁` equals the `sigma k`-th edge of `M₂` for the common indices `k < m`, the
left endpoints of the two last edges agree in the same way, and their right endpoints are
exchanged. -/
structure NormalizedMatchingSwitch {m : ℕ}
    (M₁ M₂ : PerfectMatching (m + 2)) where
  sigma : Fin (m + 2) ≃ Fin (m + 2)
  left_common : ∀ k : Fin m,
    M₁.left (switchCommonIndex k) = M₂.left (sigma (switchCommonIndex k))
  right_common : ∀ k : Fin m,
    M₁.right (switchCommonIndex k) = M₂.right (sigma (switchCommonIndex k))
  left_first : M₁.left switchFirstIndex = M₂.left (sigma switchFirstIndex)
  left_second : M₁.left switchSecondIndex = M₂.left (sigma switchSecondIndex)
  right_first : M₁.right switchFirstIndex = M₂.right (sigma switchSecondIndex)
  right_second : M₁.right switchSecondIndex = M₂.right (sigma switchFirstIndex)

lemma normalizedSwitch_left_eq {m : ℕ} {M₁ M₂ : PerfectMatching (m + 2)}
    (h : NormalizedMatchingSwitch M₁ M₂) (k : Fin (m + 2)) :
    M₁.left k = M₂.left (h.sigma k) := by
  refine Fin.lastCases ?_ (fun l => ?_) k
  · exact h.left_second
  · refine Fin.lastCases ?_ (fun j => ?_) l
    · exact h.left_first
    · exact h.left_common j

/-- For a normalized switch from `M₁` to `M₂`, the completion of `b` along `M₁` equals the
completion of the relabelled point `switchReindexCube h.sigma b` along `M₂` exactly when `b`
takes the same value on the two switched edges. -/
theorem matchingCompletion_eq_of_normalizedSwitch_iff
    {m : ℕ} {M₁ M₂ : PerfectMatching (m + 2)}
    (h : NormalizedMatchingSwitch M₁ M₂) (b : BooleanCube (m + 2)) :
    matchingCompletion M₁ b =
        matchingCompletion M₂ (switchReindexCube h.sigma b) ↔
      b switchFirstIndex = b switchSecondIndex := by
  classical
  have hleftEq := normalizedSwitch_left_eq h
  constructor
  · intro heq
    have hv : M₁.right switchFirstIndex ∈ (matchingCompletion M₁ b).1 ↔
        M₁.right switchFirstIndex ∈
          (matchingCompletion M₂ (switchReindexCube h.sigma b)).1 := by
      rw [heq]
    rw [matchingCompletion_mem_right_iff M₁ b, h.right_first,
      matchingCompletion_mem_right_iff M₂] at hv
    simpa [switchReindexCube] using hv
  · intro hbb
    apply Subtype.ext
    apply Finset.ext
    intro v
    rcases matchingVertex_eq_left_or_right M₁ v with hleft | hright
    · let k := matchingPairIndex M₁ v
      have hleft' : v = M₁.left k := hleft
      rw [hleft']
      rw [matchingCompletion_mem_left_iff M₁, hleftEq k,
        matchingCompletion_mem_left_iff M₂]
      simp [switchReindexCube]
    · let k := matchingPairIndex M₁ v
      have hright' : v = M₁.right k := hright
      rw [hright']
      refine Fin.lastCases ?_ (fun l => ?_) k
      · rw [matchingCompletion_mem_right_iff M₁]
        change b switchSecondIndex = false ↔
          M₁.right switchSecondIndex ∈
            (matchingCompletion M₂ (switchReindexCube h.sigma b)).1
        rw [h.right_second,
          matchingCompletion_mem_right_iff M₂]
        simp [switchReindexCube, hbb]
      · refine Fin.lastCases ?_ (fun j => ?_) l
        · rw [matchingCompletion_mem_right_iff M₁]
          change b switchFirstIndex = false ↔
            M₁.right switchFirstIndex ∈
              (matchingCompletion M₂ (switchReindexCube h.sigma b)).1
          rw [h.right_first,
            matchingCompletion_mem_right_iff M₂]
          simp [switchReindexCube, hbb]
        · rw [matchingCompletion_mem_right_iff M₁]
          change b (switchCommonIndex j) = false ↔
            M₁.right (switchCommonIndex j) ∈
              (matchingCompletion M₂ (switchReindexCube h.sigma b)).1
          rw [h.right_common j,
            matchingCompletion_mem_right_iff M₂]
          simp [switchReindexCube]

/-- The point of `BooleanCube (n₁ + n₂)` whose first `n₁` coordinates are `x` and last `n₂` are
`b`. -/
def flattenBooleanCube {n₁ n₂ : ℕ}
    (x : BooleanCube n₁) (b : BooleanCube n₂) : BooleanCube (n₁ + n₂) :=
  fun k => Sum.elim x b ((finSumFinEquiv (m := n₁) (n := n₂)).symm k)

/-- The polynomial on `Fin (n₁ + n₂)` obtained from a polynomial on `Fin n₁ ⊕ Fin n₂` through
`finSumFinEquiv`. It evaluates at `flattenBooleanCube x b` to `p` at `(x, b)`
(`eval_flattenGroupPolynomial`). -/
noncomputable def flattenGroupPolynomial {n₁ n₂ : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (MatchingVariable n₁ n₂) G) :
    GroupPolynomial (Fin (n₁ + n₂)) G :=
  groupPolynomialMap finSumFinEquiv p

lemma eval_flattenGroupPolynomial {n₁ n₂ : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (MatchingVariable n₁ n₂) G)
    (x : BooleanCube n₁) (b : BooleanCube n₂) :
    GroupPolynomial.eval (flattenGroupPolynomial p) (fun b k => b k)
        (flattenBooleanCube x b) =
      GroupPolynomial.eval p matchingCoordinate (x, b) := by
  have h := eval_groupPolynomialMap (fun z k => z k)
    (finSumFinEquiv (m := n₁) (n := n₂)) p (flattenBooleanCube x b)
  change GroupPolynomial.eval (groupPolynomialMap finSumFinEquiv p)
      (fun z k => z k) (flattenBooleanCube x b) =
    GroupPolynomial.eval p matchingCoordinate (x, b)
  calc
    _ = GroupPolynomial.eval p
        (fun z i => z (finSumFinEquiv i)) (flattenBooleanCube x b) := h
    _ = GroupPolynomial.eval p matchingCoordinate (x, b) :=
      eval_groupPolynomial_congr p
        (fun z i => z (finSumFinEquiv i)) matchingCoordinate
        (flattenBooleanCube x b) (x, b) (by
          intro i
          simp [flattenBooleanCube, matchingCoordinate])

end Slice.LowDegreeTest
