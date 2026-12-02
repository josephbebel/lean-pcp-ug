import UniqueGames.EldanMoshkovitz.Residual.Parseval

/-!
# The canonical two-dimensional frame for §6.3

The residual functions of §6.3 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean
Unique Games* (see `perturbedResidualGaussian`), use the coordinate order `(Γ₃, Γ₁, Γ₂)`: the
first `N` coordinates are the spectator block, the next coordinate is the active coordinate, and
the last coordinate is the normal coordinate. This file defines the orthogonal frame
`canonicalResidualFrame N a s` of the paper's §6.3 calculation, adapted to that order. For
`a² + s² = 1` its columns are

```text
e₂, …, e_{N+1},  s e₀ − a e₁,  a e₀ + s e₁,
```

with `a = θ₁` and `s = √(1 - a²)`; the two final columns are the tangent and the tilted normal.
The file proves that the frame is orthogonal (`canonicalResidualFrame_isCoIsometry`) and computes
its action and the action of its transpose on coordinate vectors.
-/

open scoped BigOperators
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-! ## The columns -/

/-- The ambient coordinate `i + 2` corresponding to spectator coordinate `i`: the spectator block
is shifted past the first two ambient coordinates. -/
def canonicalResidualTailIndex (N : ℕ) (i : Fin N) : Fin (N + 1 + 1) :=
  ⟨i.1 + 2, by omega⟩

lemma canonicalResidualTailIndex_ne_zero (N : ℕ) (i : Fin N) :
    canonicalResidualTailIndex N i ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  simp [canonicalResidualTailIndex] at hval

lemma canonicalResidualTailIndex_ne_one (N : ℕ) (i : Fin N) :
    canonicalResidualTailIndex N i ≠ 1 := by
  intro h
  have hval := congrArg Fin.val h
  simp [canonicalResidualTailIndex] at hval

lemma canonicalResidualTailIndex_injective (N : ℕ) :
    Function.Injective (canonicalResidualTailIndex N) := by
  intro i j h
  apply Fin.ext
  have hval := congrArg Fin.val h
  simp [canonicalResidualTailIndex] at hval
  omega

/-- The `j`-th column of the canonical residual frame: `e_{i+2}` for the spectator column
`j = i`, the tangent `s e₀ − a e₁` for the active column `j = N`, and the tilted normal
`a e₀ + s e₁` for the last column `j = N + 1`. -/
def canonicalResidualFrameColumn (N : ℕ) (a s : ℝ) (j : Fin (N + 1 + 1)) :
    Fin (N + 1 + 1) → ℝ :=
  Fin.lastCases
    (a • Pi.single (0 : Fin (N + 1 + 1)) (1 : ℝ) +
      s • Pi.single (1 : Fin (N + 1 + 1)) (1 : ℝ))
    (fun j' =>
      Fin.lastCases
        (s • Pi.single (0 : Fin (N + 1 + 1)) (1 : ℝ) -
          a • Pi.single (1 : Fin (N + 1 + 1)) (1 : ℝ))
        (fun i => Pi.single (canonicalResidualTailIndex N i) (1 : ℝ)) j') j

/-- The square matrix whose columns are the canonical residual frame. -/
def canonicalResidualFrame (N : ℕ) (a s : ℝ) :
    Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ :=
  Matrix.of fun i j => canonicalResidualFrameColumn N a s j i

@[simp]
lemma canonicalResidualFrameColumn_last (N : ℕ) (a s : ℝ) :
    canonicalResidualFrameColumn N a s (Fin.last (N + 1)) =
      a • Pi.single (0 : Fin (N + 1 + 1)) (1 : ℝ) +
        s • Pi.single (1 : Fin (N + 1 + 1)) (1 : ℝ) := by
  simp [canonicalResidualFrameColumn]

@[simp]
lemma canonicalResidualFrameColumn_active (N : ℕ) (a s : ℝ) :
    canonicalResidualFrameColumn N a s (Fin.castSucc (Fin.last N)) =
      s • Pi.single (0 : Fin (N + 1 + 1)) (1 : ℝ) -
        a • Pi.single (1 : Fin (N + 1 + 1)) (1 : ℝ) := by
  simp [canonicalResidualFrameColumn]

@[simp]
lemma canonicalResidualFrameColumn_tail (N : ℕ) (a s : ℝ) (i : Fin N) :
    canonicalResidualFrameColumn N a s (Fin.castSucc (Fin.castSucc i)) =
      Pi.single (canonicalResidualTailIndex N i) (1 : ℝ) := by
  simp [canonicalResidualFrameColumn]

lemma canonicalResidualFrameColumn_last_norm (N : ℕ) (a s : ℝ)
    (hs : a ^ 2 + s ^ 2 = 1) :
    canonicalResidualFrameColumn N a s (Fin.last (N + 1))
        ⬝ᵥ canonicalResidualFrameColumn N a s (Fin.last (N + 1)) = 1 := by
  simp only [canonicalResidualFrameColumn_last, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, dotProduct_single_one]
  norm_num
  nlinarith

lemma canonicalResidualFrameColumn_active_norm (N : ℕ) (a s : ℝ)
    (hs : a ^ 2 + s ^ 2 = 1) :
    canonicalResidualFrameColumn N a s (Fin.castSucc (Fin.last N))
        ⬝ᵥ canonicalResidualFrameColumn N a s (Fin.castSucc (Fin.last N)) = 1 := by
  simp only [canonicalResidualFrameColumn_active, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, dotProduct_single_one]
  norm_num
  nlinarith

lemma canonicalResidualFrameColumn_last_dot_active (N : ℕ) (a s : ℝ) :
    canonicalResidualFrameColumn N a s (Fin.last (N + 1))
        ⬝ᵥ canonicalResidualFrameColumn N a s (Fin.castSucc (Fin.last N)) = 0 := by
  rw [canonicalResidualFrameColumn_last, canonicalResidualFrameColumn_active]
  simp only [add_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul]
  simp only [dotProduct_single_one]
  simp
  ring

lemma canonicalResidualFrameColumn_tail_norm (N : ℕ) (a s : ℝ) (i : Fin N) :
    canonicalResidualFrameColumn N a s (Fin.castSucc (Fin.castSucc i))
        ⬝ᵥ canonicalResidualFrameColumn N a s (Fin.castSucc (Fin.castSucc i)) = 1 := by
  rw [canonicalResidualFrameColumn_tail]
  exact dotProduct_self_single_one _

lemma canonicalResidualFrameColumn_tail_dot_tail (N : ℕ) (a s : ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    canonicalResidualFrameColumn N a s (Fin.castSucc (Fin.castSucc i))
        ⬝ᵥ canonicalResidualFrameColumn N a s (Fin.castSucc (Fin.castSucc j)) = 0 := by
  rw [canonicalResidualFrameColumn_tail, canonicalResidualFrameColumn_tail]
  rw [single_dotProduct_one]
  have htail : canonicalResidualTailIndex N i ≠ canonicalResidualTailIndex N j := by
    intro h
    exact hij (canonicalResidualTailIndex_injective N h)
  simp [htail]

lemma canonicalResidualFrameColumn_tail_dot_active (N : ℕ) (a s : ℝ) (i : Fin N) :
    canonicalResidualFrameColumn N a s (Fin.castSucc (Fin.castSucc i))
        ⬝ᵥ canonicalResidualFrameColumn N a s (Fin.castSucc (Fin.last N)) = 0 := by
  rw [canonicalResidualFrameColumn_tail, canonicalResidualFrameColumn_active]
  rw [single_dotProduct_one]
  simp [Pi.smul_apply, Pi.sub_apply,
    canonicalResidualTailIndex_ne_zero, canonicalResidualTailIndex_ne_one]

lemma canonicalResidualFrameColumn_tail_dot_last (N : ℕ) (a s : ℝ) (i : Fin N) :
    canonicalResidualFrameColumn N a s (Fin.castSucc (Fin.castSucc i))
        ⬝ᵥ canonicalResidualFrameColumn N a s (Fin.last (N + 1)) = 0 := by
  rw [canonicalResidualFrameColumn_tail, canonicalResidualFrameColumn_last]
  rw [single_dotProduct_one]
  simp [Pi.smul_apply, Pi.add_apply,
    canonicalResidualTailIndex_ne_zero, canonicalResidualTailIndex_ne_one]

lemma canonicalResidualFrameColumn_dot_self (N : ℕ) (a s : ℝ)
    (hs : a ^ 2 + s ^ 2 = 1) (j : Fin (N + 1 + 1)) :
    canonicalResidualFrameColumn N a s j ⬝ᵥ canonicalResidualFrameColumn N a s j = 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · exact canonicalResidualFrameColumn_last_norm N a s hs
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · exact canonicalResidualFrameColumn_active_norm N a s hs
    · exact canonicalResidualFrameColumn_tail_norm N a s i

lemma canonicalResidualFrameColumn_dot_eq_zero_of_ne (N : ℕ) (a s : ℝ)
    (j j' : Fin (N + 1 + 1)) (hjj : j ≠ j') :
    canonicalResidualFrameColumn N a s j ⬝ᵥ canonicalResidualFrameColumn N a s j' = 0 := by
  revert j'
  refine Fin.lastCases ?_ (fun j => ?_) j
  · intro j'
    refine Fin.lastCases ?_ (fun j' => ?_) j'
    · intro hjj
      exact (hjj rfl).elim
    · refine Fin.lastCases ?_ (fun i => ?_) j'
      · intro _
        exact canonicalResidualFrameColumn_last_dot_active N a s
      · intro _
        have hdot := canonicalResidualFrameColumn_tail_dot_last N a s i
        rw [dotProduct_comm] at hdot
        exact hdot
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · intro j'
      refine Fin.lastCases ?_ (fun j' => ?_) j'
      · intro _
        have hdot := canonicalResidualFrameColumn_last_dot_active N a s
        rw [dotProduct_comm] at hdot
        exact hdot
      · refine Fin.lastCases ?_ (fun i' => ?_) j'
        · intro hjj
          exact (hjj rfl).elim
        · intro _
          have hdot := canonicalResidualFrameColumn_tail_dot_active N a s i'
          rw [dotProduct_comm] at hdot
          exact hdot
    · intro j'
      refine Fin.lastCases ?_ (fun j' => ?_) j'
      · intro _
        have hdot := canonicalResidualFrameColumn_tail_dot_last N a s i
        exact hdot
      · refine Fin.lastCases ?_ (fun i' => ?_) j'
        · intro _
          have hdot := canonicalResidualFrameColumn_tail_dot_active N a s i
          exact hdot
        · intro hjj
          by_cases hij : i = i'
          · subst i'
            exact (hjj rfl).elim
          · exact canonicalResidualFrameColumn_tail_dot_tail N a s hij

lemma canonicalResidualFrame_transpose_mul_self (N : ℕ) (a s : ℝ)
    (hs : a ^ 2 + s ^ 2 = 1) :
    (canonicalResidualFrame N a s).transpose * canonicalResidualFrame N a s = 1 := by
  classical
  ext j j'
  by_cases hjj : j = j'
  · subst j'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    simpa [canonicalResidualFrame, dotProduct] using
      canonicalResidualFrameColumn_dot_self N a s hs j
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_eq_right hjj]
    simpa [canonicalResidualFrame, dotProduct] using
      canonicalResidualFrameColumn_dot_eq_zero_of_ne N a s j j' hjj

lemma canonicalResidualFrame_isCoIsometry (N : ℕ) (a s : ℝ)
    (hs : a ^ 2 + s ^ 2 = 1) :
    IsCoIsometry (canonicalResidualFrame N a s) := by
  rw [IsCoIsometry]
  exact mul_eq_one_comm.2 (canonicalResidualFrame_transpose_mul_self N a s hs)

lemma canonicalResidualFrame_mulVec_zero (N : ℕ) (a s : ℝ)
    (z : Fin (N + 1 + 1) → ℝ) :
    (canonicalResidualFrame N a s *ᵥ z) 0 =
      s * z (Fin.castSucc (Fin.last N)) + a * z (Fin.last (N + 1)) := by
  change (∑ j : Fin (N + 1 + 1),
      canonicalResidualFrameColumn N a s j 0 * z j) = _
  rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_castSucc]
  simp [canonicalResidualFrameColumn, canonicalResidualTailIndex_ne_zero]

lemma canonicalResidualFrame_mulVec_one (N : ℕ) (a s : ℝ)
    (z : Fin (N + 1 + 1) → ℝ) :
    (canonicalResidualFrame N a s *ᵥ z) 1 =
      -a * z (Fin.castSucc (Fin.last N)) + s * z (Fin.last (N + 1)) := by
  change (∑ j : Fin (N + 1 + 1),
      canonicalResidualFrameColumn N a s j 1 * z j) = _
  rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_castSucc]
  simp [canonicalResidualFrameColumn, canonicalResidualTailIndex_ne_one]

lemma canonicalResidualFrame_mulVec_tail (N : ℕ) (a s : ℝ)
    (z : Fin (N + 1 + 1) → ℝ) (i : Fin N) :
    (canonicalResidualFrame N a s *ᵥ z) (canonicalResidualTailIndex N i) =
      z (Fin.castSucc (Fin.castSucc i)) := by
  change (∑ j : Fin (N + 1 + 1),
      canonicalResidualFrameColumn N a s j (canonicalResidualTailIndex N i) * z j) = _
  rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_castSucc]
  simp [canonicalResidualFrameColumn]
  have hsum :
      (∑ x : Fin N,
        ((Pi.single (canonicalResidualTailIndex N x) (1 : ℝ) :
            Fin (N + 1 + 1) → ℝ) (canonicalResidualTailIndex N i)) *
          z (Fin.castSucc (Fin.castSucc x))) =
        z (Fin.castSucc (Fin.castSucc i)) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : canonicalResidualTailIndex N j ≠ canonicalResidualTailIndex N i := by
        intro h
        exact hji (canonicalResidualTailIndex_injective N h)
      simp [hne]
    · simp
  rw [hsum]
  simp [canonicalResidualTailIndex_ne_zero, canonicalResidualTailIndex_ne_one]

lemma canonicalResidualFrame_mulVec_single (N : ℕ) (a s : ℝ)
    (j : Fin (N + 1 + 1)) :
    canonicalResidualFrame N a s *ᵥ Pi.single j (1 : ℝ) =
      canonicalResidualFrameColumn N a s j := by
  rw [Matrix.mulVec_single_one]
  rfl

lemma canonicalResidualFrame_mulVec_last (N : ℕ) (a s : ℝ) :
    canonicalResidualFrame N a s *ᵥ Pi.single (Fin.last (N + 1)) (1 : ℝ) =
      a • Pi.single (0 : Fin (N + 1 + 1)) (1 : ℝ) +
        s • Pi.single (1 : Fin (N + 1 + 1)) (1 : ℝ) := by
  rw [canonicalResidualFrame_mulVec_single]
  exact canonicalResidualFrameColumn_last N a s

/-! ## The inverse coordinate map -/

lemma canonicalResidualFrame_transpose_mulVec_active (N : ℕ) (a s : ℝ)
    (x : Fin (N + 1 + 1) → ℝ) :
    ((canonicalResidualFrame N a s).transpose *ᵥ x)
        (Fin.castSucc (Fin.last N)) =
      s * x 0 - a * x 1 := by
  change canonicalResidualFrameColumn N a s (Fin.castSucc (Fin.last N)) ⬝ᵥ x = _
  rw [canonicalResidualFrameColumn_active]
  simp only [sub_dotProduct, smul_dotProduct, single_dotProduct_one]
  ring

lemma canonicalResidualFrame_transpose_mulVec_last (N : ℕ) (a s : ℝ)
    (x : Fin (N + 1 + 1) → ℝ) :
    ((canonicalResidualFrame N a s).transpose *ᵥ x) (Fin.last (N + 1)) =
      a * x 0 + s * x 1 := by
  change canonicalResidualFrameColumn N a s (Fin.last (N + 1)) ⬝ᵥ x = _
  rw [canonicalResidualFrameColumn_last]
  simp only [add_dotProduct, smul_dotProduct, single_dotProduct_one]
  ring

lemma canonicalResidualFrame_transpose_mulVec_tail (N : ℕ) (a s : ℝ)
    (x : Fin (N + 1 + 1) → ℝ) (i : Fin N) :
    ((canonicalResidualFrame N a s).transpose *ᵥ x)
        (Fin.castSucc (Fin.castSucc i)) =
      x (canonicalResidualTailIndex N i) := by
  change canonicalResidualFrameColumn N a s
      (Fin.castSucc (Fin.castSucc i)) ⬝ᵥ x = _
  rw [canonicalResidualFrameColumn_tail]
  exact single_dotProduct_one (canonicalResidualTailIndex N i) x

@[simp]
lemma canonicalResidualFrame_apply (N : ℕ) (a s : ℝ) (i j : Fin (N + 1 + 1)) :
    canonicalResidualFrame N a s i j =
      canonicalResidualFrameColumn N a s j i := rfl

end

end UniqueGames.EldanMoshkovitz
