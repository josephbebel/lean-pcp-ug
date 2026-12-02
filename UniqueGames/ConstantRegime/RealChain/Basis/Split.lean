import UniqueGames.LongCodeMOO.RealChain.IndexSplit
import UniqueGames.LongCodeMOO.RealChain.MixedBasis
import UniqueGames.ConstantRegime.RealChain.Basis.SumCore

/-!
# UniqueGames.ConstantRegime.RealChain.Basis.Split

One-coordinate splitting formulas for the corrected real-chain basis.

These lemmas rewrite a full `R + 1`-coordinate basis sum by isolating one active coordinate `k`
and reindexing the remaining coefficients over the `R` tail coordinates. This is the algebraic
core of the recursive noisy join argument.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

def longCodePointTailGaussian
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    Fin (longCodePaperRealGaussianDim q R) → ℝ :=
  fun i =>
    let p := (longCodePaperRealGaussianEquiv q R).symm i
    y ((longCodePaperRealGaussianEquiv q (R + 1)) (k.succAbove p.1, p.2))

@[simp] theorem longCodePaperDiscreteFactor_insertAt_succAbove
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (β : LongCodePoint q R)
    (j : Fin R)
    (x : LongCodePoint q (R + 1)) :
    longCodePaperDiscreteFactor (q := q) (R := R + 1)
      (longCodePointInsertAt (q := q) k b β) (k.succAbove j) x
      =
    longCodePaperDiscreteFactor (q := q) (R := R) β j
      (longCodePointTail (q := q) k x) := by
  simp [longCodePaperDiscreteFactor, longCodePointTail, longCodePointInsertAt]

@[simp] theorem longCodePaperRealGaussianFactor_insertAt_succAbove
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (β : LongCodePoint q R)
    (j : Fin R)
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    longCodePaperRealGaussianFactor (q := q) (R := R + 1)
      (longCodePointInsertAt (q := q) k b β) (k.succAbove j) y
      =
    longCodePaperRealGaussianFactor (q := q) (R := R) β j
      (longCodePointTailGaussian (q := q) k y) := by
  simp [longCodePointTailGaussian, longCodePointInsertAt, longCodePaperRealGaussianFactor]

theorem longCodePaperRealChainRestBasisC_insertAt_eq_tailBasisC
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (β : LongCodePoint q R)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    longCodePaperRealChainRestBasisC (q := q) (R := R + 1) k
      (longCodePointInsertAt (q := q) k b β) x y
      =
    longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
      (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) := by
  let f : Fin (R + 1) → ℂ := fun j =>
    if j.1 < k.1 then
      longCodePaperRealGaussianFactor (q := q) (R := R + 1)
        (longCodePointInsertAt (q := q) k b β) j y
    else if k.1 < j.1 then
      longCodePaperDiscreteFactor (q := q) (R := R + 1)
        (longCodePointInsertAt (q := q) k b β) j x
    else 1
  have hleft :
      longCodePaperRealChainRestBasisC (q := q) (R := R + 1) k
        (longCodePointInsertAt (q := q) k b β) x y
        =
      ∏ j : Fin (R + 1), f j := by
    unfold longCodePaperRealChainRestBasisC
    have hfirst :
        Finset.prod
            (Finset.univ.filter (fun j : Fin (R + 1) => j.1 < k.1))
            (fun j =>
              longCodePaperRealGaussianFactor (q := q) (R := R + 1)
                (longCodePointInsertAt (q := q) k b β) j y)
          =
        Finset.prod
            (Finset.univ.filter (fun j : Fin (R + 1) => j.1 < k.1))
            (fun j => f j) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
      have hjlt' : j < k := by
        simpa using hjlt
      have hjnot' : ¬ k < j := by
        exact not_lt.mpr (by simpa using Nat.le_of_lt hjlt)
      simp [f, hjlt']
    have hsecond :
        Finset.prod
            (Finset.univ.filter (fun j : Fin (R + 1) => ¬ j.1 < k.1))
            (fun j => f j)
          =
        Finset.prod
            (Finset.univ.filter (fun j : Fin (R + 1) => k.1 < j.1))
            (fun j =>
              longCodePaperDiscreteFactor (q := q) (R := R + 1)
                (longCodePointInsertAt (q := q) k b β) j x) := by
      have hk_mem :
          k ∈ Finset.univ.filter (fun j : Fin (R + 1) => ¬ j.1 < k.1) := by
        simp
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hk_mem]
      simp [f]
      have hset :
          (Finset.univ.filter (fun j : Fin (R + 1) => k ≤ j)) \ {k}
            =
          Finset.univ.filter (fun j : Fin (R + 1) => k < j) := by
        ext j
        constructor
        · intro hj
          rcases Finset.mem_sdiff.mp hj with ⟨hjmem, hjne⟩
          have hjge : k ≤ j := (Finset.mem_filter.mp hjmem).2
          refine Finset.mem_filter.mpr ?_
          refine ⟨by simp, lt_of_le_of_ne hjge ?_⟩
          exact by
            intro hEq
            exact hjne (by simp [hEq])
        · intro hj
          rcases Finset.mem_filter.mp hj with ⟨_, hjgt⟩
          refine Finset.mem_sdiff.mpr ?_
          refine ⟨?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨by simp, le_of_lt hjgt⟩
          · simpa [Finset.mem_singleton] using ne_of_gt hjgt
      rw [hset]
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hjgt : k.1 < j.1 := (Finset.mem_filter.mp hj).2
      have hjgt' : k < j := by
        simpa using hjgt
      have hjnot' : ¬ j < k := by
        exact not_lt.mpr (by simpa using Nat.le_of_lt hjgt)
      simp [hjgt', hjnot']
    calc
      (Finset.prod
          (Finset.univ.filter (fun j : Fin (R + 1) => j.1 < k.1))
          (fun j =>
            longCodePaperRealGaussianFactor (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b β) j y)) *
        (Finset.prod
          (Finset.univ.filter (fun j : Fin (R + 1) => k.1 < j.1))
          (fun j =>
            longCodePaperDiscreteFactor (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b β) j x))
        =
      (Finset.prod
          (Finset.univ.filter (fun j : Fin (R + 1) => j.1 < k.1))
          (fun j => f j)) *
        (Finset.prod
          (Finset.univ.filter (fun j : Fin (R + 1) => ¬ j.1 < k.1))
          (fun j => f j)) := by
        rw [hfirst, hsecond]
      _ = ∏ j : Fin (R + 1), f j := by
        exact
          (Finset.prod_filter_mul_prod_filter_not
            (s := Finset.univ) (f := f) (p := fun j : Fin (R + 1) => j.1 < k.1))
  have hright :
      longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
        (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)
        =
      ∏ j : Fin R, f (k.succAbove j) := by
    let g : Fin R → ℂ := fun j => f (k.succAbove j)
    unfold longCodePaperRealChainBasisC
    have hfirst :
        Finset.prod
            (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
            (fun j =>
              longCodePaperRealGaussianFactor (q := q) (R := R) β j
                (longCodePointTailGaussian (q := q) k y))
          =
        Finset.prod
            (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
            (fun j => g j) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
      have hcast : Fin.castSucc j < k := by
        simpa [Fin.lt_def] using hjlt
      simp [g, f, hcast]
    have hsecond :
        Finset.prod
            (Finset.univ.filter (fun j : Fin R => k.1 ≤ j.1))
            (fun j =>
              longCodePaperDiscreteFactor (q := q) (R := R) β j
                (longCodePointTail (q := q) k x))
          =
        Finset.prod
            (Finset.univ.filter (fun j : Fin R => ¬ j.1 < k.1))
            (fun j => g j) := by
      have hset :
          Finset.univ.filter (fun j : Fin R => k.1 ≤ j.1)
            =
          Finset.univ.filter (fun j : Fin R => ¬ j.1 < k.1) := by
        ext j
        simp [not_lt]
      rw [hset]
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hjge : k.1 ≤ j.1 := by
        simpa [not_lt] using (Finset.mem_filter.mp hj).2
      have hcast : k ≤ Fin.castSucc j := by
        simpa [Fin.le_def] using hjge
      have hjgt : k.1 < j.succ.1 := Nat.lt_succ_of_le hjge
      have hjgtFin : k < j.succ := by simpa [Fin.lt_def] using hjgt
      have hcastNotLt : ¬ Fin.castSucc j < k := not_lt_of_ge hcast
      simp [g, f, Fin.succAbove_of_le_castSucc _ _ hcast, hjgtFin, hcastNotLt]
    calc
      (Finset.prod
          (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
          (fun j =>
            longCodePaperRealGaussianFactor (q := q) (R := R) β j
              (longCodePointTailGaussian (q := q) k y))) *
        (Finset.prod
          (Finset.univ.filter (fun j : Fin R => k.1 ≤ j.1))
          (fun j =>
            longCodePaperDiscreteFactor (q := q) (R := R) β j
              (longCodePointTail (q := q) k x)))
        =
      (Finset.prod
          (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
          (fun j => g j)) *
        (Finset.prod
          (Finset.univ.filter (fun j : Fin R => ¬ j.1 < k.1))
          (fun j => g j)) := by
        rw [hfirst, hsecond]
      _ = ∏ j : Fin R, g j := by
        exact
          (Finset.prod_filter_mul_prod_filter_not
            (s := Finset.univ) (f := g) (p := fun j : Fin R => j.1 < k.1))
      _ = ∏ j : Fin R, f (k.succAbove j) := by rfl
  have hmiddle :
      ∏ j : Fin (R + 1), f j = ∏ j : Fin R, f (k.succAbove j) := by
    simpa [f] using (k.prod_univ_succAbove f)
  calc
    longCodePaperRealChainRestBasisC (q := q) (R := R + 1) k
        (longCodePointInsertAt (q := q) k b β) x y
      = ∏ j : Fin (R + 1), f j := hleft
    _ = ∏ j : Fin R, f (k.succAbove j) := hmiddle
    _ =
      longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
        (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) := hright.symm

theorem longCodePaperRealChainBasisC_insertAt_eq_tail_mul_discrete
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (β : LongCodePoint q R)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    longCodePaperRealChainBasisC (q := q) (R := R + 1) k.1
      (longCodePointInsertAt (q := q) k b β) x y
      =
    longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
      (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) *
      longCodePaperDiscreteFactor (q := q) (R := R + 1)
        (longCodePointInsertAt (q := q) k b β) k x := by
  rw [longCodePaperRealChainBasisC_eq_rest_mul_discrete (q := q) (R := R + 1) k]
  rw [longCodePaperRealChainRestBasisC_insertAt_eq_tailBasisC]

theorem longCodePaperRealChainBasisC_insertAt_succ_eq_tail_mul_gaussian
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (β : LongCodePoint q R)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    longCodePaperRealChainBasisC (q := q) (R := R + 1) (k.1 + 1)
      (longCodePointInsertAt (q := q) k b β) x y
      =
    longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
      (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) *
      longCodePaperRealGaussianFactor (q := q) (R := R + 1)
        (longCodePointInsertAt (q := q) k b β) k y := by
  rw [longCodePaperRealChainBasisC_succ_eq_rest_mul_gaussian (q := q) (R := R + 1) k]
  rw [longCodePaperRealChainRestBasisC_insertAt_eq_tailBasisC]

theorem longCodePaperRealChainBasisSumC_split_active
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s k.1 c x y
      =
    ∑ p : LongCodeValue q × LongCodePoint q R,
      if _h : longCodePointInsertAt (q := q) k p.1 p.2 ∈ s then
        c (longCodePointInsertAt (q := q) k p.1 p.2) *
          longCodePaperRealChainBasisC (q := q) (R := R) k.1 p.2
            (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) *
          longCodePaperDiscreteFactor (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k p.1 p.2) k x
      else 0 := by
  unfold longCodePaperRealChainBasisSumC
  rw [show
    ∑ β ∈ s, c β * longCodePaperRealChainBasisC (q := q) (R := R + 1) k.1 β x y
      =
    ∑ β : LongCodePoint q (R + 1),
      if hβ : β ∈ s then c β * longCodePaperRealChainBasisC (q := q) (R := R + 1) k.1 β x y
      else 0 by
    simp]
  rw [sum_longCodePoint_eq_sum_split_active (q := q) (R := R) k
    (fun β : LongCodePoint q (R + 1) =>
      if hβ : β ∈ s then c β * longCodePaperRealChainBasisC (q := q) (R := R + 1) k.1 β x y
      else 0)]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rcases p with ⟨b, β⟩
  by_cases hmem : longCodePointInsertAt (q := q) k b β ∈ s
  · simp [hmem, longCodePaperRealChainBasisC_insertAt_eq_tail_mul_discrete,
      mul_assoc]
  · simp [hmem]

theorem longCodePaperRealChainNoisyBasisSumC_split_active
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s k.1
      (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y
      =
    ∑ p : LongCodeValue q × LongCodePoint q R,
      if _h : longCodePointInsertAt (q := q) k p.1 p.2 ∈ s then
        (((((if p.1 = 0 then 1 else η) * η ^ longCodeDegree (q := q) (R := R) p.2 : ℝ) : ℂ) *
          c (longCodePointInsertAt (q := q) k p.1 p.2))) *
          longCodePaperRealChainBasisC (q := q) (R := R) k.1 p.2
            (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) *
          longCodePaperDiscreteFactor (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k p.1 p.2) k x
      else 0 := by
  unfold longCodePaperRealChainBasisSumC
  rw [show
    ∑ β ∈ s, (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) β *
      longCodePaperRealChainBasisC (q := q) (R := R + 1) k.1 β x y
      =
    ∑ β : LongCodePoint q (R + 1),
      if hβ : β ∈ s then
        ((((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β) *
          longCodePaperRealChainBasisC (q := q) (R := R + 1) k.1 β x y)
      else 0 by
    simp]
  rw [sum_longCodePoint_eq_sum_split_active (q := q) (R := R) k
    (fun β : LongCodePoint q (R + 1) =>
      if hβ : β ∈ s then
        ((((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β) *
          longCodePaperRealChainBasisC (q := q) (R := R + 1) k.1 β x y)
      else 0)]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rcases p with ⟨b, β⟩
  by_cases hmem : longCodePointInsertAt (q := q) k b β ∈ s
  · by_cases hb : b = 0
    · subst b
      simp [hmem,
        longCodePaperRealChainBasisC_insertAt_eq_tail_mul_discrete,
        mul_left_comm, mul_comm]
    · rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb β]
      simp [hmem, hb, pow_succ,
        longCodePaperRealChainBasisC_insertAt_eq_tail_mul_discrete,
        mul_assoc, mul_left_comm, mul_comm]
  · simp [hmem]

end

end UniqueGames.ConstantRegime
