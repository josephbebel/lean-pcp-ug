import UniqueGames.LongCodeMOO.Coordinates.Concrete.Gaussian
import UniqueGames.LongCodeMOO.RealChain.IndexSplit

/-!
# UniqueGames.ConstantRegime.Coordinates.Active.LabelCoeffTail

Tail-coordinate factorization for the fixed-label paper Gaussian coefficients.

For a fixed active coordinate `k` and a fixed nonzero paper Gaussian label `a`, the coefficient
`longCodePaperCoordinateGaussianLabelCoeffC ... a` only depends on the inactive variables:

* the tail discrete point `longCodePointTail k x`,
* the inactive paper Gaussian coordinates obtained by deleting the active block at `k`.

This file makes that dependence explicit by reindexing the coefficient sum over
`LongCodePoint q R` tail indices.  The key payoff is that the nonzero active label contributes one
unit of degree, so the tail sum is supported on `longCodeDegree β < d`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

def longCodePaperGaussianTail
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :
    Fin (longCodePaperGaussianDim q R) → ℝ :=
  fun i =>
    let p := (longCodePaperGaussianEquiv q R).symm i
    z ((longCodePaperGaussianEquiv q (R + 1)) (k.succAbove p.1, p.2))

@[simp] theorem longCodePaperGaussianFactor_insertAt_succAbove
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (β : LongCodePoint q R)
    (j : Fin R)
    (z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :
    longCodePaperGaussianFactor (q := q) (R := R + 1)
      (longCodePointInsertAt (q := q) k b β) (k.succAbove j) z
      =
    longCodePaperGaussianFactor (q := q) (R := R) β j
      (longCodePaperGaussianTail (q := q) (R := R) k z) := by
  by_cases hβ : β j = 0
  · simp [longCodePaperGaussianFactor, hβ]
  · unfold longCodePaperGaussianTail
    simp [longCodePaperGaussianFactor, hβ]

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

def longCodePaperCoordinateTailBasisC
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℂ :=
  (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < r))
      (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
    (Finset.prod (Finset.univ.filter (fun j : Fin R => r ≤ j.1))
      (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x))

def longCodePaperCoordinateTailCoeffC
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (b : LongCodeValue q)
    (β : LongCodePoint q R) : ℂ :=
  ((((if b = 0 then 1 else 1 - γ : ℝ) : ℂ) *
      ((1 - γ : ℂ) ^ longCodeDegree (q := q) β)) *
    longCodeFourierCoeffReal (q := q) (R := R + 1) h
      (longCodePointInsertAt (q := q) k b β))

theorem longCodePaperCoordinateRestCoeffC_insertAt_eq_tailCoeff_mul_tailBasis
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (k : Fin (R + 1)) (h : LongCodeRealFunc q (R + 1))
    (b : LongCodeValue q)
    (β : LongCodePoint q R)
    (x : LongCodePoint q (R + 1))
    (z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :
    longCodePaperCoordinateRestCoeffC (q := q) (R := R + 1) γ k h
      (longCodePointInsertAt (q := q) k b β) x z
      =
    longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β *
      longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
        (longCodePointTail (q := q) k x)
        (longCodePaperGaussianTail (q := q) (R := R) k z) := by
  let f : Fin (R + 1) → ℂ := fun j =>
    if j.1 < k.1 then
      longCodePaperGaussianFactor (q := q) (R := R + 1)
        (longCodePointInsertAt (q := q) k b β) j z
    else if k.1 < j.1 then
      longCodePaperDiscreteFactor (q := q) (R := R + 1)
        (longCodePointInsertAt (q := q) k b β) j x
    else 1
  have hpow :
      ((1 - γ : ℂ) ^ longCodeDegree (q := q) (R := R + 1)
          (longCodePointInsertAt (q := q) k b β))
        =
      (((if b = 0 then 1 else 1 - γ : ℝ) : ℂ) *
        ((1 - γ : ℂ) ^ longCodeDegree (q := q) (R := R) β)) := by
    by_cases hb : b = 0
    · simp [hb]
    · rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb β]
      simp [hb, pow_succ, mul_comm]
  have hleft :
      longCodePaperCoordinateRestCoeffC (q := q) (R := R + 1) γ k h
        (longCodePointInsertAt (q := q) k b β) x z
        =
      longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β * ∏ j : Fin (R + 1), f j := by
    unfold longCodePaperCoordinateRestCoeffC longCodePaperCoordinateTailCoeffC
    rw [hpow]
    have hfirst :
        Finset.prod
            (Finset.univ.filter (fun j : Fin (R + 1) => j.1 < k.1))
            (fun j =>
              longCodePaperGaussianFactor (q := q) (R := R + 1)
                (longCodePointInsertAt (q := q) k b β) j z)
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
      ((((if b = 0 then 1 else 1 - γ : ℝ) : ℂ) *
            ((1 - γ : ℂ) ^ longCodeDegree (q := q) (R := R) β)) *
          longCodeFourierCoeffReal (q := q) (R := R + 1) h
            (longCodePointInsertAt (q := q) k b β)) *
          (Finset.prod
            (Finset.univ.filter (fun j : Fin (R + 1) => j.1 < k.1))
            (fun j =>
              longCodePaperGaussianFactor (q := q) (R := R + 1)
                (longCodePointInsertAt (q := q) k b β) j z)) *
          (Finset.prod
            (Finset.univ.filter (fun j : Fin (R + 1) => k.1 < j.1))
            (fun j =>
              longCodePaperDiscreteFactor (q := q) (R := R + 1)
                (longCodePointInsertAt (q := q) k b β) j x))
          =
      ((((if b = 0 then 1 else 1 - γ : ℝ) : ℂ) *
            ((1 - γ : ℂ) ^ longCodeDegree (q := q) (R := R) β)) *
          longCodeFourierCoeffReal (q := q) (R := R + 1) h
            (longCodePointInsertAt (q := q) k b β)) *
          ∏ j : Fin (R + 1), f j := by
            rw [hfirst, ← hsecond]
            rw [← Finset.prod_filter_mul_prod_filter_not
              (s := Finset.univ) (f := f) (p := fun j : Fin (R + 1) => j.1 < k.1)]
            ring
      _ =
      longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β * ∏ j : Fin (R + 1), f j := by
            simp [longCodePaperCoordinateTailCoeffC]
  have hright :
      longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
        (longCodePointTail (q := q) k x)
        (longCodePaperGaussianTail (q := q) (R := R) k z)
        =
      ∏ j : Fin R, f (k.succAbove j) := by
    let g : Fin R → ℂ := fun j => f (k.succAbove j)
    unfold longCodePaperCoordinateTailBasisC
    have hfirst :
        Finset.prod
            (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
            (fun j =>
              longCodePaperGaussianFactor (q := q) (R := R) β j
                (longCodePaperGaussianTail (q := q) (R := R) k z))
          =
        Finset.prod
            (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
            (fun j => g j) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
      have hcast : Fin.castSucc j < k := by
        exact Fin.lt_def.mpr hjlt
      have hjnot' : ¬ k < Fin.castSucc j := by
        exact not_lt.mpr (le_of_lt hcast)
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
        exact Fin.le_def.mpr hjge
      have hklt : k < j.succ := by
        exact Fin.lt_def.mpr (Nat.lt_succ_of_le hjge)
      have hknot : ¬ j.succ < k := not_lt.mpr (le_of_lt hklt)
      calc
        longCodePaperDiscreteFactor (q := q) (R := R) β j
            (longCodePointTail (q := q) k x)
            =
        longCodePaperDiscreteFactor (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k b β) (k.succAbove j) x := by
              symm
              exact longCodePaperDiscreteFactor_insertAt_succAbove
                (q := q) (R := R) k b β j x
        _ =
        longCodePaperDiscreteFactor (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k b β) j.succ x := by
              rw [Fin.succAbove_of_le_castSucc _ _ hcast]
        _ = g j := by
              unfold g
              rw [show k.succAbove j = j.succ by
                exact Fin.succAbove_of_le_castSucc _ _ hcast]
              simp [f, hklt, hknot]
    calc
      (Finset.prod
          (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
          (fun j =>
            longCodePaperGaussianFactor (q := q) (R := R) β j
              (longCodePaperGaussianTail (q := q) (R := R) k z))) *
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
      _ = ∏ j : Fin R, f (k.succAbove j) := by
          rfl
  have hmiddle :
      ∏ j : Fin (R + 1), f j = ∏ j : Fin R, f (k.succAbove j) := by
    simpa [f] using (k.prod_univ_succAbove f)
  calc
    longCodePaperCoordinateRestCoeffC (q := q) (R := R + 1) γ k h
        (longCodePointInsertAt (q := q) k b β) x z
      =
    longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β * ∏ j : Fin (R + 1), f j :=
      hleft
    _ =
    longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β * ∏ j : Fin R, f (k.succAbove j) := by
        rw [hmiddle]
    _ =
    longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β *
      longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
        (longCodePointTail (q := q) k x)
        (longCodePaperGaussianTail (q := q) (R := R) k z) := by
        rw [hright]

theorem longCodePaperCoordinateGaussianLabelCoeffC_eq_sum_tailCoeff_mul_tailBasis
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin (R + 1)) (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q)
    (x : LongCodePoint q (R + 1))
    (z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :
    longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R + 1) γ d k h a x z
      =
    ∑ β : LongCodePoint q R,
      if longCodeDegree (q := q) β < d then
        longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h a.1 β *
          longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
            (longCodePointTail (q := q) k x)
            (longCodePaperGaussianTail (q := q) (R := R) k z)
      else
        0 := by
  classical
  unfold longCodePaperCoordinateGaussianLabelCoeffC
  rw [show
      ∑ β ∈ Finset.univ.filter
        (fun β : LongCodePoint q (R + 1) => β k = a.1 ∧ longCodeDegree (q := q) β ≤ d),
        longCodePaperCoordinateRestCoeffC (q := q) (R := R + 1) γ k h β x z
        =
      ∑ β : LongCodePoint q (R + 1),
        if hβ : β k = a.1 ∧ longCodeDegree (q := q) β ≤ d then
          longCodePaperCoordinateRestCoeffC (q := q) (R := R + 1) γ k h β x z
        else
          0 by
      simpa [Finset.mem_univ] using
        (Finset.sum_filter
          (s := (Finset.univ : Finset (LongCodePoint q (R + 1))))
          (p := fun β : LongCodePoint q (R + 1) =>
            β k = a.1 ∧ longCodeDegree (q := q) β ≤ d)
          (f := fun β : LongCodePoint q (R + 1) =>
            longCodePaperCoordinateRestCoeffC (q := q) (R := R + 1) γ k h β x z))]
  rw [sum_longCodePoint_eq_sum_split_active (q := q) (R := R) k
    (fun β : LongCodePoint q (R + 1) =>
      if hβ : β k = a.1 ∧ longCodeDegree (q := q) β ≤ d then
        longCodePaperCoordinateRestCoeffC (q := q) (R := R + 1) γ k h β x z
      else
        0)]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a.1]
  · refine Finset.sum_congr rfl ?_
    intro β hβ
    by_cases hdeg : longCodeDegree (q := q) β < d
    · have hdeg' :
          longCodeDegree (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k a.1 β) ≤ d := by
        rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k a.1 a.2 β]
        exact Nat.succ_le_of_lt hdeg
      calc
        (if hβ :
            longCodePointInsertAt (q := q) k a.1 β k = a.1 ∧
              longCodeDegree (q := q) (R := R + 1)
                (longCodePointInsertAt (q := q) k a.1 β) ≤ d then
          longCodePaperCoordinateRestCoeffC (q := q) (R := R + 1) γ k h
            (longCodePointInsertAt (q := q) k a.1 β) x z
        else
          0)
            =
        longCodePaperCoordinateRestCoeffC (q := q) (R := R + 1) γ k h
          (longCodePointInsertAt (q := q) k a.1 β) x z := by
              rw [longCodePointInsertAt_apply_self]
              rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k a.1 a.2 β]
              simp [Nat.succ_le_of_lt hdeg]
        _ =
        longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h a.1 β *
          longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
            (longCodePointTail (q := q) k x)
            (longCodePaperGaussianTail (q := q) (R := R) k z) := by
              exact longCodePaperCoordinateRestCoeffC_insertAt_eq_tailCoeff_mul_tailBasis
                (q := q) (R := R) γ k h a.1 β x z
        _ =
        (if hβ : longCodeDegree (q := q) β < d then
          longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h a.1 β *
            longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x)
              (longCodePaperGaussianTail (q := q) (R := R) k z)
        else
          0) := by
              simp [hdeg]
    · have hdeg' :
          ¬ longCodeDegree (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k a.1 β) ≤ d := by
        intro hle
        rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k a.1 a.2 β] at hle
        exact hdeg (Nat.lt_of_succ_le hle)
      calc
        (if hβ :
            longCodePointInsertAt (q := q) k a.1 β k = a.1 ∧
              longCodeDegree (q := q) (R := R + 1)
                (longCodePointInsertAt (q := q) k a.1 β) ≤ d then
          longCodePaperCoordinateRestCoeffC (q := q) (R := R + 1) γ k h
            (longCodePointInsertAt (q := q) k a.1 β) x z
        else
          0)
            =
        0 := by
              rw [longCodePointInsertAt_apply_self]
              rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k a.1 a.2 β]
              have hnot : ¬ longCodeDegree (q := q) β + 1 ≤ d := by
                intro hle
                exact hdeg (Nat.lt_of_succ_le hle)
              simp [hnot]
        _ =
        (if hβ : longCodeDegree (q := q) β < d then
          longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h a.1 β *
            longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x)
              (longCodePaperGaussianTail (q := q) (R := R) k z)
        else
          0) := by
              simp [hdeg]
  · intro b hb hba
    refine Finset.sum_eq_zero ?_
    intro β hβ
    have hneq : b ≠ a.1 := hba
    rw [longCodePointInsertAt_apply_self]
    simp [hneq]
  · simp

end

end UniqueGames.ConstantRegime
