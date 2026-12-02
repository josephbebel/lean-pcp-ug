import UniqueGames.LongCode.Fourier

/-!
# Splitting a long-code index at one coordinate

A point or Fourier index `β` on `R + 1` coordinates is the same as a value `β k` at a chosen
coordinate `k` together with a tail on the remaining `R` coordinates. This file sets up this
correspondence (`longCodePointInsertAt`, `longCodePointTail`, `longCodePointSplitEquiv`), its
interaction with the degree `|β|`, and the resulting splitting of sums and uniform averages over
`LongCodePoint q (R + 1)`.
-/

namespace UniqueGames
section

noncomputable section

/-- The point on `R + 1` coordinates obtained from `β` on `R` coordinates by inserting the value
`b` at coordinate `k` (`Fin.insertNth`). -/
def longCodePointInsertAt
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (β : LongCodePoint q R) :
    LongCodePoint q (R + 1) :=
  Fin.insertNth k b β

/-- The tail of `β` on `R + 1` coordinates: its restriction to the coordinates other than `k`,
reindexed by `Fin R` through `k.succAbove`. -/
def longCodePointTail
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (β : LongCodePoint q (R + 1)) :
    LongCodePoint q R :=
  fun j => β (k.succAbove j)

@[simp] theorem longCodePointTail_insertAt
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (β : LongCodePoint q R) :
    longCodePointTail (q := q) k (longCodePointInsertAt (q := q) k b β) = β := by
  funext j
  simp [longCodePointTail, longCodePointInsertAt]

@[simp] theorem longCodePointInsertAt_apply_self
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (β : LongCodePoint q R) :
    longCodePointInsertAt (q := q) k b β k = b := by
  simp [longCodePointInsertAt]

@[simp] theorem longCodePointInsertAt_apply_succAbove
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (β : LongCodePoint q R)
    (j : Fin R) :
    longCodePointInsertAt (q := q) k b β (k.succAbove j) = β j := by
  simp [longCodePointInsertAt]

@[simp] theorem longCodePointInsertAt_tail
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (β : LongCodePoint q (R + 1)) :
    longCodePointInsertAt (q := q) k (β k) (longCodePointTail (q := q) k β) = β := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
  · simp [longCodePointInsertAt]
  · simp [longCodePointTail, longCodePointInsertAt]

@[simp] theorem longCodePointTail_neg
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (β : LongCodePoint q (R + 1)) :
    longCodePointTail (q := q) k (-β) = -longCodePointTail (q := q) k β := by
  funext j
  simp [longCodePointTail]

@[simp] theorem longCodePointInsertAt_neg
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (β : LongCodePoint q R) :
    longCodePointInsertAt (q := q) k (-b) (-β)
      =
    -longCodePointInsertAt (q := q) k b β := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
  · simp [longCodePointInsertAt]
  · simp [longCodePointInsertAt]

@[simp] theorem longCodeDegree_insertAt
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (β : LongCodePoint q R) :
    longCodeDegree (q := q) (R := R + 1) (longCodePointInsertAt (q := q) k b β)
      =
    (if b = 0 then 0 else 1) + longCodeDegree (q := q) (R := R) β := by
  by_cases hb : b = 0
  · have hsupport :
        longCodeSupport (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k b β)
          =
        (longCodeSupport (q := q) (R := R) β).map k.succAboveEmb := by
        ext i
        rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
        · simp [longCodeSupport, longCodePointInsertAt, hb]
        · unfold longCodeSupport
          simp [longCodePointInsertAt_apply_succAbove]
    rw [longCodeDegree, hsupport, Finset.card_map]
    simp [hb, longCodeDegree]
  · have hsupport :
        longCodeSupport (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k b β)
          =
        insert k ((longCodeSupport (q := q) (R := R) β).map k.succAboveEmb) := by
        ext i
        rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
        · unfold longCodeSupport
          simp [longCodePointInsertAt_apply_self, hb]
        · unfold longCodeSupport
          simp [longCodePointInsertAt_apply_succAbove]
    rw [longCodeDegree, hsupport, Finset.card_insert_of_notMem, Finset.card_map]
    · simp [hb, longCodeDegree, add_comm]
    · simp

@[simp] theorem longCodeDegree_insertAt_zero
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (β : LongCodePoint q R) :
    longCodeDegree (q := q) (R := R + 1)
        (longCodePointInsertAt (q := q) k 0 β)
      =
    longCodeDegree (q := q) (R := R) β := by
  simp

@[simp] theorem longCodeDegree_insertAt_nonzero
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (hb : b ≠ 0)
    (β : LongCodePoint q R) :
    longCodeDegree (q := q) (R := R + 1)
        (longCodePointInsertAt (q := q) k b β)
      =
    longCodeDegree (q := q) (R := R) β + 1 := by
  simp [hb, add_comm]

theorem pow_longCodeDegree_insertAt
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (β : LongCodePoint q R) :
    η ^ longCodeDegree (q := q) (R := R + 1)
        (longCodePointInsertAt (q := q) k b β)
      =
    (if b = 0 then 1 else η) * η ^ longCodeDegree (q := q) (R := R) β := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb β]
    simp [hb, pow_add, mul_comm]

/-- The equivalence between pairs (value at `k`, tail) and points on `R + 1` coordinates, given by
`longCodePointInsertAt k` with inverse `β ↦ (β k, longCodePointTail k β)`. -/
def longCodePointSplitEquiv
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1)) :
    (LongCodeValue q × LongCodePoint q R) ≃ LongCodePoint q (R + 1) where
  toFun p := longCodePointInsertAt (q := q) k p.1 p.2
  invFun β := (β k, longCodePointTail (q := q) k β)
  left_inv p := by
    rcases p with ⟨b, β⟩
    simp
  right_inv β := by
    simp

theorem sum_longCodePoint_eq_sum_split_active
    {q R : ℕ} [NeZero q]
    {α : Type*} [AddCommMonoid α]
    (k : Fin (R + 1))
    (F : LongCodePoint q (R + 1) → α) :
  ∑ β : LongCodePoint q (R + 1), F β
      =
    ∑ p : LongCodeValue q × LongCodePoint q R,
      F (longCodePointInsertAt (q := q) k p.1 p.2) := by
  simpa [longCodePointSplitEquiv] using
    (Fintype.sum_equiv (longCodePointSplitEquiv (q := q) (R := R) k)
      (fun p : LongCodeValue q × LongCodePoint q R =>
        F (longCodePointInsertAt (q := q) k p.1 p.2))
      F
      (by
        intro p
        rcases p with ⟨b, β⟩
        rfl)).symm

theorem avg_longCodePoint_eq_avg_split_active
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (F : LongCodePoint q (R + 1) → ℝ) :
    Probability.avg F
      =
    Probability.avg (fun p : LongCodeValue q × LongCodePoint q R =>
      F (longCodePointInsertAt (q := q) k p.1 p.2)) := by
  exact (avg_equiv (longCodePointSplitEquiv (q := q) (R := R) k)
    (fun p : LongCodeValue q × LongCodePoint q R =>
      F (longCodePointInsertAt (q := q) k p.1 p.2))
    F
    (by
      intro p
      rfl)).symm

end

end
end UniqueGames
