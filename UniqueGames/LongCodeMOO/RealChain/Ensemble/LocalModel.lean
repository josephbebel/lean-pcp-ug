import UniqueGames.LongCodeMOO.Coordinates.Concrete.Local
import UniqueGames.LongCodeMOO.Coordinates.Active.RestCoeff
import UniqueGames.LongCodeMOO.RealChain.Ensemble.Decomposition

/-!
# Real-coordinate expansion of the discrete active block

This file expresses the discrete active block of the one-coordinate replacement step in the
invariance principle of Mossel, O'Donnell and Oleszkiewicz (MOO) in the real orthonormal basis
of `UniqueGames.LongCodeMOO.RealChain.Ensemble.Basic`. The active character
`longCodeValueChar (β k) a` expands in the real basis vectors attached to the canonical
representative of `β k`, so the whole discrete block `longCodePaperCoordinateDiscreteBlock` is a
real linear combination of these basis vectors in the active coordinate.

## Main results

* `longCodePaperCoordinateDiscreteBlock_update_eq_sum_realCoords`: the discrete block, as a
  function of the active coordinate, is `∑ u, c_u · e_u` with `c_u` given by
  `longCodePaperCoordinateDiscreteRealCoeff`.
* `avg_mul_longCodePaperRealCoordEval_eq_ite`: the real basis vectors are orthonormal.
* `avg_sq_longCodePaperCoordinateDiscreteBlock_update_eq_sum_sq_realCoeff`: the second moment
  of the discrete block over the active coordinate is `∑ u, c_u ^ 2`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The real coordinates of `Re (C · χ_b)` for a nonzero value `b`: the coefficients, on the real
basis vectors attached to the canonical representative `r` of `b` (with `b = r` or `b = -r`), of
the function `x ↦ Re (C · χ_b(x))`. All other coordinates are `0`. -/
def longCodePaperRealCoordCoeffOfChar
    {q : ℕ} [NeZero q]
    (b : LongCodeValue q) (hb : b ≠ 0) (C : ℂ) :
    LongCodePaperRealCoord q → ℝ :=
  let r := longCodePaperRealRep (q := q) hb
  fun u =>
    match u with
    | .re a =>
        if _ : a = r then
          if _ : r.1 = -r.1 then
            C.re
          else
            C.re / Real.sqrt 2
        else
          0
    | .im a =>
        if _ : a.1 = r then
          if b = r.1 then
            -(C.im / Real.sqrt 2)
          else
            C.im / Real.sqrt 2
        else
          0

/-- For `b ≠ 0`, the function `x ↦ Re (C · χ_b(x))` is the real combination
`∑ u, longCodePaperRealCoordCoeffOfChar b hb C u · e_u(x)` of the real basis vectors. -/
theorem re_mul_longCodeValueChar_eq_sum_realCoords_of_nonzero
    {q : ℕ} [NeZero q]
    (b : LongCodeValue q) (hb : b ≠ 0) (C : ℂ) (x : LongCodeValue q) :
    Complex.re (C * longCodeValueChar b x)
      =
    ∑ u : LongCodePaperRealCoord q,
      longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
        longCodePaperRealCoordEval u x := by
  classical
  let r := longCodePaperRealRep (q := q) hb
  rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hb with hr | hr
  · by_cases hself : r.1 = -r.1
    · calc
        Complex.re (C * longCodeValueChar b x)
          = Complex.re (C * longCodeValueChar r.1 x) := by
              simpa [r] using congrArg (fun y => Complex.re (C * longCodeValueChar y x)) hr
        _ = ∑ u : LongCodePaperRealCoord q,
              longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                longCodePaperRealCoordEval u x := by
              rw [longCodeValueChar_eq_realCoord_sum (q := q) r x]
              let s : Finset (LongCodePaperRealCoord q) := {LongCodePaperRealCoord.re r}
              have hs :
                  ∑ u : LongCodePaperRealCoord q,
                      longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                        longCodePaperRealCoordEval u x
                    =
                  Finset.sum s (fun u =>
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                      longCodePaperRealCoordEval u x) := by
                symm
                refine Finset.sum_subset (by intro u hu; simp [s] at hu ⊢) ?_
                intro u hu hnot
                cases u with
                | re a =>
                    have ha : a ≠ r := by
                      intro hEq
                      apply hnot
                      simp [s, hEq]
                    unfold longCodePaperRealCoordCoeffOfChar
                    dsimp [r]
                    split_ifs with hEq
                    · exact False.elim (ha hEq)
                    · simp
                | im a =>
                    unfold longCodePaperRealCoordCoeffOfChar
                    dsimp [r]
                    split_ifs with hEq
                    · exact False.elim (a.2 (by simpa [hEq] using hself))
                    · simp
              rw [hs]
              have hleft :
                  Complex.re
                    (C *
                      (if h' : r.1 = -r.1 then
                        (longCodePaperRealCoordEval (.re r) x : ℂ)
                      else
                        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                          ((longCodePaperRealCoordEval (.re r) x : ℂ) +
                            Complex.I * (longCodePaperRealCoordEval (.im ⟨r, h'⟩) x : ℂ))))
                    =
                  Complex.re (C * ((longCodePaperRealCoordEval (.re r) x : ℂ))) := by
                  have hbranch :
                    (if h' : r.1 = -r.1 then
                      (longCodePaperRealCoordEval (.re r) x : ℂ)
                    else
                      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                        ((longCodePaperRealCoordEval (.re r) x : ℂ) +
                          Complex.I * (longCodePaperRealCoordEval (.im ⟨r, h'⟩) x : ℂ)))
                      =
                    (longCodePaperRealCoordEval (.re r) x : ℂ) := by
                    exact dite_eq_left hself
                  rw [hbranch]
              rw [hleft]
              rw [Finset.sum_singleton]
              unfold longCodePaperRealCoordCoeffOfChar
              dsimp [s, r]
              rw [ite_eq_left rfl, ite_eq_left hself]
              simp [longCodePaperRealCoordEval]
    · calc
        Complex.re (C * longCodeValueChar b x)
          = Complex.re (C * longCodeValueChar r.1 x) := by
              simpa [r] using congrArg (fun y => Complex.re (C * longCodeValueChar y x)) hr
        _ = ∑ u : LongCodePaperRealCoord q,
              longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                longCodePaperRealCoordEval u x := by
              rw [longCodeValueChar_eq_realCoord_sum (q := q) r x]
              have hre :
                  longCodePaperRealCoordCoeffOfChar (q := q) b hb C (.re r)
                    = C.re / Real.sqrt 2 := by
                unfold longCodePaperRealCoordCoeffOfChar
                dsimp [r]
                rw [ite_eq_left rfl, ite_eq_right hself]
              have him :
                  longCodePaperRealCoordCoeffOfChar (q := q) b hb C (.im ⟨r, hself⟩)
                    = -(C.im / Real.sqrt 2) := by
                unfold longCodePaperRealCoordCoeffOfChar
                dsimp [r]
                rw [ite_eq_left rfl, ite_eq_left (by simpa [r] using hr)]
              let s : Finset (LongCodePaperRealCoord q) :=
                {LongCodePaperRealCoord.re r, LongCodePaperRealCoord.im ⟨r, hself⟩}
              have hs :
                  ∑ u : LongCodePaperRealCoord q,
                      longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                        longCodePaperRealCoordEval u x
                    =
                  Finset.sum s (fun u =>
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                      longCodePaperRealCoordEval u x) := by
                symm
                refine Finset.sum_subset (by intro u hu; simp [s] at hu ⊢) ?_
                intro u hu hnot
                cases u with
                | re a =>
                    have ha : a ≠ r := by
                      intro hEq
                      apply hnot
                      simp [s, hEq]
                    unfold longCodePaperRealCoordCoeffOfChar
                    dsimp [r]
                    split_ifs with hEq
                    · exact False.elim (ha hEq)
                    · simp
                | im a =>
                    have ha : a ≠ ⟨r, hself⟩ := by
                      intro hEq
                      apply hnot
                      simp [s, hEq]
                    unfold longCodePaperRealCoordCoeffOfChar
                    dsimp [r]
                    split_ifs with hEq
                    · have : a = ⟨r, hself⟩ := by
                        apply Subtype.ext
                        simpa using hEq
                      exact False.elim (ha this)
                    · simp
              rw [hs]
              have hleft :
                  Complex.re
                    (C *
                      (if h' : r.1 = -r.1 then
                        (longCodePaperRealCoordEval (.re r) x : ℂ)
                      else
                        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                          ((longCodePaperRealCoordEval (.re r) x : ℂ) +
                            Complex.I * (longCodePaperRealCoordEval (.im ⟨r, h'⟩) x : ℂ))))
                    =
                  Complex.re
                    (C *
                      (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                        ((longCodePaperRealCoordEval (.re r) x : ℂ) +
                          Complex.I * (longCodePaperRealCoordEval (.im ⟨r, hself⟩) x : ℂ)))) := by
                simp [hself]
              rw [hleft]
              simp [s, hre, him, longCodePaperRealCoordEval]
              have hsqrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
              field_simp [hsqrt2]
              have hsq : Real.sqrt 2 ^ 2 = 2 := by
                nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
              simp [hsq]
              ring
  · have hbneg : b = -r.1 := hr
    by_cases hself : r.1 = -r.1
    · have : b = r.1 := by
        calc
          b = -r.1 := hbneg
          _ = r.1 := by rw [← hself]
      calc
        Complex.re (C * longCodeValueChar b x)
          = Complex.re (C * longCodeValueChar r.1 x) := by
              simp [this]
        _ = ∑ u : LongCodePaperRealCoord q,
              longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                longCodePaperRealCoordEval u x := by
              rw [longCodeValueChar_eq_realCoord_sum (q := q) r x]
              let s : Finset (LongCodePaperRealCoord q) := {LongCodePaperRealCoord.re r}
              have hs :
                  ∑ u : LongCodePaperRealCoord q,
                      longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                        longCodePaperRealCoordEval u x
                    =
                  Finset.sum s (fun u =>
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                      longCodePaperRealCoordEval u x) := by
                symm
                refine Finset.sum_subset (by intro u hu; simp [s] at hu ⊢) ?_
                intro u hu hnot
                cases u with
                | re a =>
                    have ha : a ≠ r := by
                      intro hEq
                      apply hnot
                      simp [s, hEq]
                    unfold longCodePaperRealCoordCoeffOfChar
                    dsimp [r]
                    split_ifs with hEq
                    · exact False.elim (ha hEq)
                    · simp
                | im a =>
                    unfold longCodePaperRealCoordCoeffOfChar
                    dsimp [r]
                    split_ifs with hEq
                    · exact False.elim (a.2 (by simpa [hEq] using hself))
                    · simp
              rw [hs]
              have hleft :
                  Complex.re
                    (C *
                      (if h' : r.1 = -r.1 then
                        (longCodePaperRealCoordEval (.re r) x : ℂ)
                      else
                        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                          ((longCodePaperRealCoordEval (.re r) x : ℂ) +
                            Complex.I * (longCodePaperRealCoordEval (.im ⟨r, h'⟩) x : ℂ))))
                    =
                  Complex.re (C * ((longCodePaperRealCoordEval (.re r) x : ℂ))) := by
                  have hbranch :
                    (if h' : r.1 = -r.1 then
                      (longCodePaperRealCoordEval (.re r) x : ℂ)
                    else
                      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                        ((longCodePaperRealCoordEval (.re r) x : ℂ) +
                          Complex.I * (longCodePaperRealCoordEval (.im ⟨r, h'⟩) x : ℂ)))
                      =
                    (longCodePaperRealCoordEval (.re r) x : ℂ) := by
                    exact dite_eq_left hself
                  rw [hbranch]
              rw [hleft]
              rw [Finset.sum_singleton]
              unfold longCodePaperRealCoordCoeffOfChar
              dsimp [s, r]
              rw [ite_eq_left rfl, ite_eq_left hself]
              simp [this, longCodePaperRealCoordEval]
    · have hbrep : b ≠ r.1 := by
        intro hbr
        apply hself
        calc
          r.1 = b := hbr.symm
          _ = -r.1 := hbneg
      calc
        Complex.re (C * longCodeValueChar b x)
          = Complex.re (C * longCodeValueChar (-r.1) x) := by
              simpa [r] using congrArg (fun y => Complex.re (C * longCodeValueChar y x)) hbneg
        _ = ∑ u : LongCodePaperRealCoord q,
              longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                longCodePaperRealCoordEval u x := by
              rw [longCodeValueChar_neg_eq_realCoord_sum (q := q) r x]
              let s : Finset (LongCodePaperRealCoord q) :=
                {LongCodePaperRealCoord.re r, LongCodePaperRealCoord.im ⟨r, hself⟩}
              have hs :
                  ∑ u : LongCodePaperRealCoord q,
                      longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                        longCodePaperRealCoordEval u x
                    =
                  Finset.sum s (fun u =>
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                      longCodePaperRealCoordEval u x) := by
                symm
                refine Finset.sum_subset (by intro u hu; simp [s] at hu ⊢) ?_
                intro u hu hnot
                cases u with
                | re a =>
                    have ha : a ≠ r := by
                      intro hEq
                      apply hnot
                      simp [s, hEq]
                    unfold longCodePaperRealCoordCoeffOfChar
                    dsimp [r]
                    split_ifs with hEq
                    · exact False.elim (ha hEq)
                    · simp
                | im a =>
                    have ha : a ≠ ⟨r, hself⟩ := by
                      intro hEq
                      apply hnot
                      simp [s, hEq]
                    unfold longCodePaperRealCoordCoeffOfChar
                    dsimp [r]
                    split_ifs with hEq
                    · have : a = ⟨r, hself⟩ := by
                        apply Subtype.ext
                        simpa using hEq
                      exact False.elim (ha this)
                    · simp
              have hre :
                  longCodePaperRealCoordCoeffOfChar (q := q) b hb C (.re r)
                    = C.re / Real.sqrt 2 := by
                unfold longCodePaperRealCoordCoeffOfChar
                dsimp [r]
                rw [ite_eq_left rfl, ite_eq_right hself]
              have him :
                  longCodePaperRealCoordCoeffOfChar (q := q) b hb C (.im ⟨r, hself⟩)
                    = C.im / Real.sqrt 2 := by
                unfold longCodePaperRealCoordCoeffOfChar
                dsimp [r]
                rw [ite_eq_left rfl, ite_eq_right hbrep]
              rw [hs]
              have hleft :
                  Complex.re
                    (C *
                      (if h' : r.1 = -r.1 then
                        (longCodePaperRealCoordEval (.re r) x : ℂ)
                      else
                        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                          ((longCodePaperRealCoordEval (.re r) x : ℂ) -
                            Complex.I * (longCodePaperRealCoordEval (.im ⟨r, h'⟩) x : ℂ))))
                    =
                  Complex.re
                    (C *
                      (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                        ((longCodePaperRealCoordEval (.re r) x : ℂ) -
                          Complex.I * (longCodePaperRealCoordEval (.im ⟨r, hself⟩) x : ℂ)))) := by
                simp [hself]
              rw [hleft]
              simp [s, hre, him, longCodePaperRealCoordEval]
              have hsqrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
              field_simp [hsqrt2]
              have hsq : Real.sqrt 2 ^ 2 = 2 := by
                nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
              simp [hsq]

/-- The real coordinates of the discrete active block at step `k`: the sum, over characters `β`
with `β k ≠ 0` and degree at most `d`, of the real coordinates of `Re (C_β · χ_{β k})`, where
`C_β = longCodePaperCoordinateRestCoeffC γ k h β x z` collects all factors of the term of `β`
except the active character. -/
def longCodePaperCoordinateDiscreteRealCoeff
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ)
    (u : LongCodePaperRealCoord q) : ℝ :=
  Finset.sum
    (Finset.univ.filter
      (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
    (fun β =>
      if hβ : β k = 0 then
        0
      else
        longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ
          (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u)

/-- As a function of the active coordinate `a`, the discrete active block at step `k` is
`∑ u, c_u · e_u(a)`, with real coefficients `c_u = longCodePaperCoordinateDiscreteRealCoeff`
that do not depend on `a`. -/
theorem longCodePaperCoordinateDiscreteBlock_update_eq_sum_realCoords
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ)
    (a : LongCodeValue q) :
    longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
      (Function.update x k a) z
      =
    ∑ u : LongCodePaperRealCoord q,
      longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u *
        longCodePaperRealCoordEval u a := by
  classical
  unfold longCodePaperCoordinateDiscreteBlock longCodePaperCoordinateDiscreteBlockC
    longCodePaperCoordinateDiscreteRealCoeff
  have hrest :
      ∀ β : LongCodePoint q R,
        (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
            longCodeFourierCoeffReal (q := q) (R := R) h β) *
          (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
            (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
          (Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
            (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j (Function.update x k a)))
          =
        longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z := by
    intro β
    have hprod :
        Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j (Function.update x k a))
          =
        Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hjne : j ≠ k := by
        intro hEq
        simpa [hEq] using (Finset.mem_filter.mp hj).2
      simp [longCodePaperDiscreteFactor, Function.update, hjne]
    unfold longCodePaperCoordinateRestCoeffC
    calc
      ((((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
            longCodeFourierCoeffReal (q := q) (R := R) h β) *
          Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
            (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
          Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
            (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j (Function.update x k a))
        = ((((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
              longCodeFourierCoeffReal (q := q) (R := R) h β) *
            Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
              (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
            Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
              (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x) := by
          rw [hprod]
      _ = longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z := by
          rfl
  let lhsTerm : LongCodePoint q R → ℝ := fun β =>
    Complex.re <|
      ((((1 - γ : ℂ) ^ longCodeDegree (q := q) β *
            longCodeFourierCoeffReal (q := q) (R := R) h β *
            Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
              (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
          longCodePaperDiscreteFactor (q := q) (R := R) β k (Function.update x k a)) *
        Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
          (fun j =>
            longCodePaperDiscreteFactor (q := q) (R := R) β j (Function.update x k a)))
  have hmain :
      Finset.sum
        (Finset.univ.filter
          (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
        lhsTerm =
      ∑ u : LongCodePaperRealCoord q,
        (Finset.sum
            (Finset.univ.filter
              (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
            (fun β =>
              if hβ : β k = 0 then
                0
              else
                longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ
                  (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u)) *
          longCodePaperRealCoordEval u a := by
    have hstep1 :
        Finset.sum
          (Finset.univ.filter
            (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
          lhsTerm
          =
        Finset.sum
          (Finset.univ.filter
            (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
          (fun β =>
            (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z *
              longCodeValueChar (β k) a).re) := by
      refine Finset.sum_congr rfl ?_
      intro β hβ
      have hactive :
          longCodePaperDiscreteFactor (q := q) (R := R) β k (Function.update x k a) =
            longCodeValueChar (β k) a := by
        simp [longCodePaperDiscreteFactor, longCodeValueChar, Function.update]
      have hcomplex :
          ((((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
                longCodeFourierCoeffReal (q := q) (R := R) h β) *
              Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
                (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z) *
              longCodeValueChar (β k) a) *
            Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
              (fun j =>
                longCodePaperDiscreteFactor (q := q) (R := R) β j (Function.update x k a))
            =
          longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z *
            longCodeValueChar (β k) a := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          congrArg
            (fun t : ℂ => t * longCodeValueChar (β k) a)
            (hrest β)
      unfold lhsTerm
      rw [hactive]
      change
        Complex.re
          (((((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
                longCodeFourierCoeffReal (q := q) (R := R) h β) *
              Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
                (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z) *
              longCodeValueChar (β k) a) *
            Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
              (fun j =>
                longCodePaperDiscreteFactor (q := q) (R := R) β j (Function.update x k a))) =
          Complex.re
            (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z *
              longCodeValueChar (β k) a)
      exact congrArg Complex.re hcomplex
    have hstep2 :
        Finset.sum
          (Finset.univ.filter
            (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
          (fun β =>
            (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z *
              longCodeValueChar (β k) a).re)
          =
        ∑ u : LongCodePaperRealCoord q,
          (Finset.sum
              (Finset.univ.filter
                (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
              (fun β =>
                if hβ : β k = 0 then
                  0
                else
                  longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ
                    (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u)) *
            longCodePaperRealCoordEval u a := by
      have hpoint :
        Finset.sum
          (Finset.univ.filter
            (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
          (fun β =>
            (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z *
              longCodeValueChar (β k) a).re)
          =
        Finset.sum
          (Finset.univ.filter
            (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
          (fun β =>
            ∑ u : LongCodePaperRealCoord q,
              (if hβ : β k = 0 then
                0
              else
                longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ
                  (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u) *
                longCodePaperRealCoordEval u a) := by
        refine Finset.sum_congr rfl ?_
        intro β hβ
        have hk0 : β k ≠ 0 := (Finset.mem_filter.mp hβ).2.1
        simp [hk0, re_mul_longCodeValueChar_eq_sum_realCoords_of_nonzero
          (q := q) (β k) hk0
          (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) a]
      have hswap :
          Finset.sum
            (Finset.univ.filter
              (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
            (fun β =>
              ∑ u : LongCodePaperRealCoord q,
                (if hβ : β k = 0 then
                  0
                else
                  longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ
                    (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u) *
                  longCodePaperRealCoordEval u a)
            =
          ∑ u : LongCodePaperRealCoord q,
            (Finset.sum
                (Finset.univ.filter
                  (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
                (fun β =>
                  if hβ : β k = 0 then
                    0
                  else
                    longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ
                      (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u)) *
              longCodePaperRealCoordEval u a := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro u hu
          rw [← Finset.sum_mul]
      exact hpoint.trans hswap
    exact hstep1.trans hstep2
  simpa [lhsTerm] using hmain

/-- The real basis vectors of `LongCodeValue q` are orthonormal under the uniform average. -/
theorem avg_mul_longCodePaperRealCoordEval_eq_ite
    {q : ℕ} [NeZero q]
    (u v : LongCodePaperRealCoord q) :
    Probability.avg (fun a : LongCodeValue q =>
      longCodePaperRealCoordEval u a * longCodePaperRealCoordEval v a)
      =
    if u = v then 1 else 0 := by
  classical
  cases u with
  | re a =>
    cases v with
    | re b =>
      by_cases h : a = b
      · subst h
        simpa [longCodePaperRealCoordEval, pow_two] using
          avg_sq_longCodePaperRealBasisRe (q := q) a
      · simp [longCodePaperRealCoordEval, h, avg_mul_longCodePaperRealBasisRe_eq_zero_of_ne]
    | im b =>
      by_cases h : a = b.1
      · simpa [longCodePaperRealCoordEval, h] using
          avg_mul_longCodePaperRealBasisReIm_eq_zero (q := q) b.1
      · simp [longCodePaperRealCoordEval, h, avg_mul_longCodePaperRealBasisReIm_eq_zero_of_ne]
  | im a =>
    cases v with
    | re b =>
      by_cases h : a.1 = b
      · subst h
        have hzero := avg_mul_longCodePaperRealBasisReIm_eq_zero (q := q) a.1
        simpa [longCodePaperRealCoordEval, mul_comm] using hzero
      · have hzero := avg_mul_longCodePaperRealBasisReIm_eq_zero_of_ne (q := q)
          (a := b) (b := a) (by simpa [eq_comm] using h)
        simpa [longCodePaperRealCoordEval, mul_comm] using hzero
    | im b =>
      by_cases h : a = b
      · subst h
        have hs : a.1.1 ≠ -a.1.1 := a.2
        simpa [longCodePaperRealCoordEval, hs, pow_two] using
          avg_sq_longCodePaperRealBasisIm (q := q) a.1
      · have hneq : a.1 ≠ b.1 := by
          intro hab
          exact h (Subtype.ext hab)
        simpa [longCodePaperRealCoordEval, h] using
          avg_mul_longCodePaperRealBasisIm_eq_zero_of_ne (q := q) hneq

/-- Parseval for the discrete active block: its second moment over the active coordinate is the
sum of the squares of its real coordinates. -/
theorem avg_sq_longCodePaperCoordinateDiscreteBlock_update_eq_sum_sq_realCoeff
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) z) ^ 2)
      =
    ∑ u : LongCodePaperRealCoord q,
      (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u) ^ 2 := by
  classical
  let coeff :=
    longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z
  have hdecomp :
      ∀ a : LongCodeValue q,
        longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) z
        =
        ∑ u : LongCodePaperRealCoord q, coeff u * longCodePaperRealCoordEval u a := by
    intro a
    simpa [coeff] using
      longCodePaperCoordinateDiscreteBlock_update_eq_sum_realCoords
        (q := q) (R := R) γ d k h x z a
  calc
    Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) z) ^ 2)
      =
        Probability.avg (fun a : LongCodeValue q =>
          ∑ u : LongCodePaperRealCoord q,
            ∑ v : LongCodePaperRealCoord q,
              (coeff u * longCodePaperRealCoordEval u a) *
                (coeff v * longCodePaperRealCoordEval v a)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [hdecomp a, pow_two, Finset.sum_mul_sum]
    _ =
        ∑ u : LongCodePaperRealCoord q,
          ∑ v : LongCodePaperRealCoord q,
            Probability.avg (fun a : LongCodeValue q =>
              (coeff u * longCodePaperRealCoordEval u a) *
                (coeff v * longCodePaperRealCoordEval v a)) := by
          rw [← sum_avg_eq_avg_sum
            (f := fun u (a : LongCodeValue q) =>
              ∑ v : LongCodePaperRealCoord q,
                (coeff u * longCodePaperRealCoordEval u a) *
                  (coeff v * longCodePaperRealCoordEval v a))]
          refine Finset.sum_congr rfl ?_
          intro u hu
          rw [← sum_avg_eq_avg_sum
            (f := fun v (a : LongCodeValue q) =>
              (coeff u * longCodePaperRealCoordEval u a) *
                (coeff v * longCodePaperRealCoordEval v a))]
    _ =
        ∑ u : LongCodePaperRealCoord q,
          ∑ v : LongCodePaperRealCoord q,
            if u = v then (coeff u) ^ 2 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro u hu
          refine Finset.sum_congr rfl ?_
          intro v hv
          have hmul :
              (fun a : LongCodeValue q =>
                (coeff u * longCodePaperRealCoordEval u a) *
                  (coeff v * longCodePaperRealCoordEval v a))
                =
              (fun a : LongCodeValue q =>
                (coeff u * coeff v) *
                  (longCodePaperRealCoordEval u a * longCodePaperRealCoordEval v a)) := by
            funext a
            ring
          rw [hmul]
          have havg :
              Probability.avg (fun a : LongCodeValue q =>
                (coeff u * coeff v) *
                  (longCodePaperRealCoordEval u a * longCodePaperRealCoordEval v a))
                =
              (coeff u * coeff v) *
                Probability.avg (fun a : LongCodeValue q =>
                  longCodePaperRealCoordEval u a * longCodePaperRealCoordEval v a) := by
            simpa using
              (Probability.avg_mul_left
                (coeff u * coeff v)
                (fun a : LongCodeValue q =>
                  longCodePaperRealCoordEval u a * longCodePaperRealCoordEval v a))
          rw [havg]
          rw [avg_mul_longCodePaperRealCoordEval_eq_ite (q := q) u v]
          split_ifs with huv
          · subst huv
            ring
          · simp
    _ =
        ∑ u : LongCodePaperRealCoord q, (coeff u) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro u hu
          simp
    _ = _ := by
          rfl
