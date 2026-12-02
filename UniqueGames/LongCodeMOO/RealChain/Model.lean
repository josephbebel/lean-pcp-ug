import UniqueGames.LongCodeMOO.RealChain.Ensemble.GaussianBlock

/-!
# The replacement chain in the real orthonormal basis

This file sets up the coordinate replacement (Lindeberg) chain of the invariance principle of
Mossel, O'Donnell and Oleszkiewicz (MOO) on the real orthonormal ensemble: each replaced
coordinate `j` is represented by independent real Gaussians `y_{(j, u)}`, one per real basis
vector `u` of `LongCodeValue q`.

## Main definitions

* `longCodePaperRealGaussianFactor`: the complex Gaussian factor that replaces the character
  `longCodeValueChar (β j)` at a replaced coordinate;
* `longCodePaperRealChainRestCoeffC`: the coefficient of a character `β` at step `k`, without
  its active factor;
* `longCodePaperRealChainDiscreteBlock`, `longCodePaperRealChainGaussianBlock`: the discrete
  and Gaussian active blocks at step `k`.

## Main results

* `longCodePaperRealChainDiscreteBlock_update_eq_sum_realCoords`: the discrete block is a real
  combination `∑ u, c_u · e_u(a)` of the basis vectors in the active coordinate `a`;
* `longCodePaperRealChainGaussianBlock_eq_realGaussianBlock`: the Gaussian block is the same
  combination `∑ u, c_u · y_{(k, u)}` of the active Gaussians.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The Gaussian factor replacing the character `χ_{β j}` at coordinate `j`: `1` if `β j = 0`;
`y_{(j, re r)}` if the canonical representative `r` of `β j` satisfies `r = -r`; and
`(y_{(j, re r)} + i · y_{(j, im r)}) / √2` or `(y_{(j, re r)} - i · y_{(j, im r)}) / √2`
according as `β j = r` or `β j = -r`. -/
def longCodePaperRealGaussianFactor
    {q R : ℕ} [NeZero q]
    (β : LongCodePoint q R) (j : Fin R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℂ :=
  if hβ : β j = 0 then
    1
  else
    let r := longCodePaperRealRep (q := q) hβ
    if hself : r.1 = -r.1 then
      (y ((longCodePaperRealGaussianEquiv q R) (j, .re r)) : ℂ)
    else if _ : β j = r.1 then
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((y ((longCodePaperRealGaussianEquiv q R) (j, .re r)) : ℂ) +
          Complex.I * (y ((longCodePaperRealGaussianEquiv q R) (j, .im ⟨r, hself⟩)) : ℂ))
    else
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((y ((longCodePaperRealGaussianEquiv q R) (j, .re r)) : ℂ) -
          Complex.I * (y ((longCodePaperRealGaussianEquiv q R) (j, .im ⟨r, hself⟩)) : ℂ))

lemma re_mul_longCodePaperRealGaussianFactor_eq_sum_realCoords_of_nonzero
    {q R : ℕ} [NeZero q]
    (b : LongCodeValue q) (hb : b ≠ 0) (C : ℂ) (j : Fin R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Complex.re (C *
        longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) j y)
      =
    ∑ u : LongCodePaperRealCoord q,
      longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
        y ((longCodePaperRealGaussianEquiv q R) (j, u)) := by
  classical
  let r := longCodePaperRealRep (q := q) hb
  have hfac :
      longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) j y =
        if hself : r.1 = -r.1 then
          (y ((longCodePaperRealGaussianEquiv q R) (j, .re r)) : ℂ)
        else if b = r.1 then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((y ((longCodePaperRealGaussianEquiv q R) (j, .re r)) : ℂ) +
              Complex.I * (y ((longCodePaperRealGaussianEquiv q R) (j, .im ⟨r, hself⟩)) : ℂ))
        else
          ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((y ((longCodePaperRealGaussianEquiv q R) (j, .re r)) : ℂ) -
              Complex.I * (y ((longCodePaperRealGaussianEquiv q R) (j, .im ⟨r, hself⟩)) : ℂ)) := by
    unfold longCodePaperRealGaussianFactor
    simp [hb, r]
  rcases longCodePaperRealRep_eq_or_neg_eq (q := q) hb with hrep | hneg
  · have hb_eq : b = r.1 := hrep
    by_cases hself : r.1 = -r.1
    · have hs :
          ∑ u : LongCodePaperRealCoord q,
              longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                y ((longCodePaperRealGaussianEquiv q R) (j, u))
            =
          longCodePaperRealCoordCoeffOfChar (q := q) b hb C (.re r) *
            y ((longCodePaperRealGaussianEquiv q R) (j, .re r)) := by
        let s : Finset (LongCodePaperRealCoord q) := {LongCodePaperRealCoord.re r}
        have hs' :
            ∑ u : LongCodePaperRealCoord q,
                longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                  y ((longCodePaperRealGaussianEquiv q R) (j, u))
              =
            Finset.sum s (fun u =>
              longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                y ((longCodePaperRealGaussianEquiv q R) (j, u))) := by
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
        rw [hs', Finset.sum_singleton]
      rw [hfac, dite_eq_left hself, hs]
      calc
        Complex.re (C * (y ((longCodePaperRealGaussianEquiv q R) (j, .re r)) : ℂ))
          = C.re * y ((longCodePaperRealGaussianEquiv q R) (j, .re r)) := by
              simp [Complex.mul_re]
        _ =
          longCodePaperRealCoordCoeffOfChar (q := q) b hb C (.re r) *
            y ((longCodePaperRealGaussianEquiv q R) (j, .re r)) := by
              unfold longCodePaperRealCoordCoeffOfChar
              dsimp [r]
              rw [ite_eq_left rfl, ite_eq_left hself]
    · have hre :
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
        rw [ite_eq_left rfl, ite_eq_left (by simpa [r] using hrep)]
      have hs :
          ∑ u : LongCodePaperRealCoord q,
              longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                y ((longCodePaperRealGaussianEquiv q R) (j, u))
            =
          longCodePaperRealCoordCoeffOfChar (q := q) b hb C (.re r) *
              y ((longCodePaperRealGaussianEquiv q R) (j, .re r)) +
            longCodePaperRealCoordCoeffOfChar (q := q) b hb C (.im ⟨r, hself⟩) *
              y ((longCodePaperRealGaussianEquiv q R) (j, .im ⟨r, hself⟩)) := by
        let s : Finset (LongCodePaperRealCoord q) :=
          {LongCodePaperRealCoord.re r, LongCodePaperRealCoord.im ⟨r, hself⟩}
        have hs' :
            ∑ u : LongCodePaperRealCoord q,
                longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                  y ((longCodePaperRealGaussianEquiv q R) (j, u))
              =
            Finset.sum s (fun u =>
              longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                y ((longCodePaperRealGaussianEquiv q R) (j, u))) := by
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
        rw [hs', Finset.sum_pair]
        simp
      rw [hfac, hs, hre, him]
      simp [Complex.mul_re, hb_eq, hself]
      have hsqrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      field_simp [hsqrt2]
      have hsq : Real.sqrt 2 ^ 2 = 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      simp [hsq]
      ring
  · have hbneg : b = -r.1 := hneg
    by_cases hself : r.1 = -r.1
    · have hb_eq : b = r.1 := by
        calc
          b = -r.1 := hbneg
          _ = r.1 := by rw [← hself]
      have hs :
          ∑ u : LongCodePaperRealCoord q,
              longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                y ((longCodePaperRealGaussianEquiv q R) (j, u))
            =
          Finset.sum ({LongCodePaperRealCoord.re r} : Finset (LongCodePaperRealCoord q))
            (fun u =>
              longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                y ((longCodePaperRealGaussianEquiv q R) (j, u))) := by
        symm
        refine Finset.sum_subset (by intro u hu; simp at hu ⊢) ?_
        intro u hu hnot
        cases u with
        | re a =>
            have ha : a ≠ r := by
              intro hEq
              apply hnot
              simp [hEq]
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
      rw [hfac, dite_eq_left hself, hs, Finset.sum_singleton]
      unfold longCodePaperRealCoordCoeffOfChar
      dsimp [r]
      rw [ite_eq_left rfl, ite_eq_left hself]
      simp [hb_eq]
    · have hb_ne : b ≠ r.1 := by
        intro hbr
        have : r.1 = -r.1 := by
          calc
            r.1 = b := hbr.symm
            _ = -r.1 := hbneg
        exact hself this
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
        rw [ite_eq_left rfl, ite_eq_right hb_ne]
      have hs :
          ∑ u : LongCodePaperRealCoord q,
              longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                y ((longCodePaperRealGaussianEquiv q R) (j, u))
            =
          longCodePaperRealCoordCoeffOfChar (q := q) b hb C (.re r) *
              y ((longCodePaperRealGaussianEquiv q R) (j, .re r)) +
            longCodePaperRealCoordCoeffOfChar (q := q) b hb C (.im ⟨r, hself⟩) *
              y ((longCodePaperRealGaussianEquiv q R) (j, .im ⟨r, hself⟩)) := by
        let s : Finset (LongCodePaperRealCoord q) :=
          {LongCodePaperRealCoord.re r, LongCodePaperRealCoord.im ⟨r, hself⟩}
        have hs' :
            ∑ u : LongCodePaperRealCoord q,
                longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                  y ((longCodePaperRealGaussianEquiv q R) (j, u))
              =
            Finset.sum s (fun u =>
              longCodePaperRealCoordCoeffOfChar (q := q) b hb C u *
                y ((longCodePaperRealGaussianEquiv q R) (j, u))) := by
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
        rw [hs', Finset.sum_pair]
        simp
      rw [hfac, dite_eq_right hself, ite_eq_right hb_ne, hs, hre, him]
      simp [Complex.mul_re]
      have hsqrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      field_simp [hsqrt2]
      have hsq : Real.sqrt 2 ^ 2 = 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      norm_num [hsq]

/-- The coefficient of the character `β` at step `k` of the real-basis chain, without its active
factor: `(1 - γ)^{|β|} ĥ(β)` times the Gaussian factors of the coordinates `j < k` and the
discrete characters of the coordinates `j > k`. -/
def longCodePaperRealChainRestCoeffC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (k : Fin R) (h : LongCodeRealFunc q R)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℂ :=
  (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
      longCodeFourierCoeffReal (q := q) (R := R) h β) *
    (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
      (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) *
    (Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
      (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x))

/-- The real coordinates `c_u` of the active block at step `k`: the sum over characters `β` with
`β k ≠ 0` and `|β| ≤ d` of the real coordinates of `Re (C_β · χ_{β k})`, where
`C_β = longCodePaperRealChainRestCoeffC γ k h β x y`. -/
def longCodePaperRealChainCoordCoeff
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ)
    (u : LongCodePaperRealCoord q) : ℝ :=
  Finset.sum
    (Finset.univ.filter
      (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
    (fun β =>
      if hβ : β k = 0 then
        0
      else
        longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ
          (longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y) u)

/-- The discrete active block at step `k` of the real-basis chain: the real part of the sum over
`β` with `β k ≠ 0` and `|β| ≤ d` of `C_β` times the discrete character at coordinate `k`. -/
def longCodePaperRealChainDiscreteBlock
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℝ :=
  Complex.re <|
    Finset.sum
      (Finset.univ.filter
        (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
      (fun β =>
        longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y *
          longCodePaperDiscreteFactor (q := q) (R := R) β k x)

/-- The Gaussians `y_{(k, u)}` of the active coordinate `k`, reindexed by
`Fin (longCodePaperRealActiveGaussianDim q)`. -/
def longCodePaperRealActiveSlice
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Fin (longCodePaperRealActiveGaussianDim q) → ℝ :=
  fun j => y ((longCodePaperRealGaussianEquiv q R) (k, (longCodePaperRealActiveGaussianEquiv q).symm j))

/-- The Gaussian active block at step `k` of the real-basis chain: as
`longCodePaperRealChainDiscreteBlock`, with the Gaussian factor at coordinate `k` in place of
the discrete character. -/
def longCodePaperRealChainGaussianBlock
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℝ :=
  Complex.re <|
    Finset.sum
      (Finset.univ.filter
        (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
      (fun β =>
        longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y *
          longCodePaperRealGaussianFactor (q := q) (R := R) β k y)

/-- As a function of the active coordinate `a`, the discrete active block is
`∑ u, c_u · e_u(a)`, with the coefficients `c_u = longCodePaperRealChainCoordCoeff` (which do
not depend on `a`). -/
theorem longCodePaperRealChainDiscreteBlock_update_eq_sum_realCoords
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ)
    (a : LongCodeValue q) :
    longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
      (Function.update x k a) y
      =
    ∑ u : LongCodePaperRealCoord q,
      longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u *
        longCodePaperRealCoordEval u a := by
  classical
  unfold longCodePaperRealChainDiscreteBlock longCodePaperRealChainCoordCoeff
  have hrest :
      ∀ β : LongCodePoint q R,
        longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β
          (Function.update x k a) y
        =
        longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y := by
    intro β
    unfold longCodePaperRealChainRestCoeffC
    calc
      ((((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
            longCodeFourierCoeffReal (q := q) (R := R) h β) *
          Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
            (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) *
          Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
            (fun j =>
              longCodePaperDiscreteFactor (q := q) (R := R) β j
                (Function.update x k a))
        = ((((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
              longCodeFourierCoeffReal (q := q) (R := R) h β) *
            Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
              (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) *
            Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
              (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x) := by
          congr 1
          refine Finset.prod_congr rfl ?_
          intro j hj
          have hjne : j ≠ k := by
            intro hEq
            simpa [hEq] using (Finset.mem_filter.mp hj).2
          simp [longCodePaperDiscreteFactor, Function.update, hjne]
      _ = longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y := by
          rfl
  let lhsTerm : LongCodePoint q R → ℝ := fun β =>
    Complex.re <|
      longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y *
        longCodePaperDiscreteFactor (q := q) (R := R) β k (Function.update x k a)
  have hmain :
      Finset.sum
        (Finset.univ.filter
          (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
        lhsTerm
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
                  (longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y) u)) *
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
            (longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y *
              longCodeValueChar (β k) a).re) := by
      refine Finset.sum_congr rfl ?_
      intro β hβ
      have hactive :
          longCodePaperDiscreteFactor (q := q) (R := R) β k (Function.update x k a) =
            longCodeValueChar (β k) a := by
        simp [longCodePaperDiscreteFactor, longCodeValueChar, Function.update]
      unfold lhsTerm
      rw [hactive]
    have hstep2 :
        Finset.sum
          (Finset.univ.filter
            (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
          (fun β =>
            (longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y *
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
                    (longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y) u)) *
            longCodePaperRealCoordEval u a := by
      have hpoint :
          Finset.sum
            (Finset.univ.filter
              (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
            (fun β =>
              (longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y *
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
                    (longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y) u) *
                  longCodePaperRealCoordEval u a) := by
        refine Finset.sum_congr rfl ?_
        intro β hβ
        have hk0 : β k ≠ 0 := (Finset.mem_filter.mp hβ).2.1
        simp [hk0, re_mul_longCodeValueChar_eq_sum_realCoords_of_nonzero
          (q := q) (β k) hk0
          (longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y) a]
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
                    (longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y) u) *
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
                      (longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y) u)) *
              longCodePaperRealCoordEval u a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro u hu
        rw [← Finset.sum_mul]
      exact hpoint.trans hswap
    exact hstep1.trans hstep2
  simpa [lhsTerm, hrest] using hmain

/-- The Gaussian active block is `∑ u, c_u · y_{(k, u)}`, with the same coefficients
`c_u = longCodePaperRealChainCoordCoeff` as the discrete block. -/
theorem longCodePaperRealChainGaussianBlock_eq_realGaussianBlock
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x y
      =
    longCodePaperRealGaussianBlock (q := q)
      (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y)
      (longCodePaperRealActiveSlice (q := q) (R := R) k y) := by
  classical
  unfold longCodePaperRealChainGaussianBlock longCodePaperRealGaussianBlock
    longCodePaperRealActiveSlice longCodePaperRealChainCoordCoeff
  calc
    Complex.re
      ((Finset.univ.filter
          (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d)).sum
        (fun β =>
          longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y *
            longCodePaperRealGaussianFactor (q := q) (R := R) β k y))
      = (Finset.sum
          (Finset.univ.filter
            (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
          (fun β =>
            Complex.re
              (longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y *
                longCodePaperRealGaussianFactor (q := q) (R := R) β k y))) := by
              rw [Complex.re_sum]
    _ =
      (Finset.sum
          (Finset.univ.filter
            (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
          (fun β =>
            ∑ u : LongCodePaperRealCoord q,
              (if hβ : β k = 0 then
                0
              else
                longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ
                  (longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y) u) *
                y ((longCodePaperRealGaussianEquiv q R)
                  (k, (longCodePaperRealActiveGaussianEquiv q).symm
                    ((longCodePaperRealActiveGaussianEquiv q) u))))) := by
              refine Finset.sum_congr rfl ?_
              intro β hβ
              have hk0 : β k ≠ 0 := (Finset.mem_filter.mp hβ).2.1
              have hfactor :
                  longCodePaperRealGaussianFactor (q := q) (R := R) β k y =
                    longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => β k) k y := by
                unfold longCodePaperRealGaussianFactor
                simp
              rw [hfactor]
              rw [re_mul_longCodePaperRealGaussianFactor_eq_sum_realCoords_of_nonzero
                (q := q) (R := R) (b := β k) hk0
                (C := longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y)
                (j := k) (y := y)]
              simp [hk0]
    _ =
      (∑ u : LongCodePaperRealCoord q,
        ((Finset.sum
            (Finset.univ.filter
              (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
            (fun β =>
              if hβ : β k = 0 then
                0
              else
                longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ
                  (longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y) u)) *
          y ((longCodePaperRealGaussianEquiv q R)
            (k, (longCodePaperRealActiveGaussianEquiv q).symm
              ((longCodePaperRealActiveGaussianEquiv q) u))))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl ?_
              intro u hu
              rw [← Finset.sum_mul]

end

end
end UniqueGames
