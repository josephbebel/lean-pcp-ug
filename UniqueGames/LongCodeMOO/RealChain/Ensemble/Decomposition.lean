import UniqueGames.LongCodeMOO.RealChain.Ensemble.Coordinates

/-!
# Characters in the real basis

This file expresses every nonzero character of `ℤ/q` in the real orthonormal basis of
`UniqueGames.LongCodeMOO.RealChain.Ensemble.Basic`:

* every nonzero value `a` has a representative label `longCodePaperRealRep` with `a = ±rep`;
* `χ_a` is written explicitly in terms of the real basis functions of that label
  (`longCodeValueChar_eq_realCoord_sum_of_nonzero`);
* the mixed correlations `E[Re · Im]` between basis functions of distinct labels vanish.

These identities are used to write the active discrete block of the replacement chain in the
real ensemble.
-/

namespace UniqueGames
section

noncomputable section

open scoped ComplexConjugate

/-- The representative label of a nonzero value `a`: `a` itself if it comes no later than `-a`
in the enumeration `longCodeValueRank`, and `-a` otherwise. -/
def longCodePaperRealRep
    {q : ℕ} [NeZero q] {a : LongCodeValue q} (ha : a ≠ 0) :
    LongCodePaperRealLabel q :=
  if hle : longCodeValueRank q a ≤ longCodeValueRank q (-a) then
    ⟨a, ha, hle⟩
  else
    ⟨-a, by
        intro hzero
        exact ha (neg_eq_zero.mp hzero),
      by
        simpa using le_of_not_ge hle⟩

theorem longCodePaperRealRep_eq_or_neg_eq
    {q : ℕ} [NeZero q] {a : LongCodeValue q} (ha : a ≠ 0) :
    a = (longCodePaperRealRep (q := q) ha).1 ∨
      a = -(longCodePaperRealRep (q := q) ha).1 := by
  unfold longCodePaperRealRep
  split_ifs with hle
  · left
    rfl
  · right
    simp

theorem longCodePaperRealRep_ne_zero
    {q : ℕ} [NeZero q] {a : LongCodeValue q} (ha : a ≠ 0) :
    (longCodePaperRealRep (q := q) ha).1 ≠ 0 :=
  (longCodePaperRealRep (q := q) ha).2.1

/-- Every nonzero character `χ_a` in the real basis of its representative label `r`: `χ_a` is the
real basis function `re r` if `r = -r`, and `(re r ± i · im r) / √2` otherwise, with `+` when
`a = r` and `-` when `a = -r`. -/
theorem longCodeValueChar_eq_realCoord_sum_of_nonzero
    {q : ℕ} [NeZero q] {a : LongCodeValue q} (ha : a ≠ 0) (x : LongCodeValue q) :
    let r := longCodePaperRealRep (q := q) ha
    longCodeValueChar a x =
      if hself : r.1 = -r.1 then
        (longCodePaperRealCoordEval (.re r) x : ℂ)
      else if a = r.1 then
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((longCodePaperRealCoordEval (.re r) x : ℂ) +
            Complex.I * (longCodePaperRealCoordEval (.im ⟨r, hself⟩) x : ℂ))
      else
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((longCodePaperRealCoordEval (.re r) x : ℂ) -
            Complex.I * (longCodePaperRealCoordEval (.im ⟨r, hself⟩) x : ℂ)) := by
  set r : LongCodePaperRealLabel q := longCodePaperRealRep (q := q) ha
  rcases longCodePaperRealRep_eq_or_neg_eq (q := q) ha with hrep | hneg
  · calc
      longCodeValueChar a x = longCodeValueChar r.1 x := by simpa [r] using congrArg (fun y => longCodeValueChar y x) hrep
      _ =
          if hself : r.1 = -r.1 then
            (longCodePaperRealCoordEval (.re r) x : ℂ)
          else
            ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              ((longCodePaperRealCoordEval (.re r) x : ℂ) +
                Complex.I * (longCodePaperRealCoordEval (.im ⟨r, hself⟩) x : ℂ)) := by
            simpa using longCodeValueChar_eq_realCoord_sum (q := q) r x
      _ =
          if hself : r.1 = -r.1 then
            (longCodePaperRealCoordEval (.re r) x : ℂ)
          else if a = r.1 then
            ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              ((longCodePaperRealCoordEval (.re r) x : ℂ) +
                Complex.I * (longCodePaperRealCoordEval (.im ⟨r, hself⟩) x : ℂ))
          else
            ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              ((longCodePaperRealCoordEval (.re r) x : ℂ) -
                Complex.I * (longCodePaperRealCoordEval (.im ⟨r, hself⟩) x : ℂ)) := by
            by_cases hself : r.1 = -r.1
            · split_ifs; simp_all
            · split_ifs; simp_all
  · by_cases hself : r.1 = -r.1
    · calc
        longCodeValueChar a x = longCodeValueChar (-r.1) x := by simpa [r] using congrArg (fun y => longCodeValueChar y x) hneg
        _ =
            if hself' : r.1 = -r.1 then
              (longCodePaperRealCoordEval (.re r) x : ℂ)
            else
              ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                ((longCodePaperRealCoordEval (.re r) x : ℂ) -
                  Complex.I * (longCodePaperRealCoordEval (.im ⟨r, hself'⟩) x : ℂ)) := by
              simpa using longCodeValueChar_neg_eq_realCoord_sum (q := q) r x
        _ =
            if hself' : r.1 = -r.1 then
              (longCodePaperRealCoordEval (.re r) x : ℂ)
            else if a = r.1 then
              ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                ((longCodePaperRealCoordEval (.re r) x : ℂ) +
                  Complex.I * (longCodePaperRealCoordEval (.im ⟨r, hself'⟩) x : ℂ))
            else
              ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                ((longCodePaperRealCoordEval (.re r) x : ℂ) -
                  Complex.I * (longCodePaperRealCoordEval (.im ⟨r, hself'⟩) x : ℂ)) := by
              split_ifs; simp_all
    · have hneq : a ≠ r.1 := by
        intro hEq
        apply hself
        calc
          r.1 = a := hEq.symm
          _ = -r.1 := hneg
      calc
        longCodeValueChar a x = longCodeValueChar (-r.1) x := by simpa [r] using congrArg (fun y => longCodeValueChar y x) hneg
        _ =
            if hself' : r.1 = -r.1 then
              (longCodePaperRealCoordEval (.re r) x : ℂ)
            else
              ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                ((longCodePaperRealCoordEval (.re r) x : ℂ) -
                  Complex.I * (longCodePaperRealCoordEval (.im ⟨r, hself'⟩) x : ℂ)) := by
              simpa using longCodeValueChar_neg_eq_realCoord_sum (q := q) r x
        _ =
            if hself' : r.1 = -r.1 then
              (longCodePaperRealCoordEval (.re r) x : ℂ)
            else if a = r.1 then
              ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                ((longCodePaperRealCoordEval (.re r) x : ℂ) +
                  Complex.I * (longCodePaperRealCoordEval (.im ⟨r, hself'⟩) x : ℂ))
            else
              ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                ((longCodePaperRealCoordEval (.re r) x : ℂ) -
                  Complex.I * (longCodePaperRealCoordEval (.im ⟨r, hself'⟩) x : ℂ)) := by
              simp [hself, hneq]

lemma avg_re_mul_im_longCodeValueChar
    {q : ℕ} [NeZero q] (a b : LongCodeValue q) :
    Probability.avg (fun x : LongCodeValue q =>
      (longCodeValueChar a x).re * (longCodeValueChar b x).im)
      =
    ((longCodeValueCavg (fun x : LongCodeValue q =>
        longCodeValueChar a x * longCodeValueChar b x)).im -
      (longCodeValueCavg (fun x : LongCodeValue q =>
        longCodeValueChar a x * conj (longCodeValueChar b x))).im) / 2 := by
  have hpoint :
      (fun x : LongCodeValue q =>
        (longCodeValueChar a x).re * (longCodeValueChar b x).im)
        =
      (fun x : LongCodeValue q =>
        (1 / 2 : ℝ) *
          ((longCodeValueChar a x * longCodeValueChar b x).im -
            (longCodeValueChar a x * conj (longCodeValueChar b x)).im)) := by
    funext x
    simp [Complex.mul_im]
    ring
  calc
    Probability.avg (fun x : LongCodeValue q =>
        (longCodeValueChar a x).re * (longCodeValueChar b x).im)
      =
        Probability.avg (fun x : LongCodeValue q =>
          (1 / 2 : ℝ) *
            ((longCodeValueChar a x * longCodeValueChar b x).im -
              (longCodeValueChar a x * conj (longCodeValueChar b x)).im)) := by
          rw [hpoint]
    _ = (1 / 2 : ℝ) * Probability.avg (fun x : LongCodeValue q =>
          (longCodeValueChar a x * longCodeValueChar b x).im -
            (longCodeValueChar a x * conj (longCodeValueChar b x)).im) := by
          simpa using
            (Probability.avg_mul_left
              (1 / 2 : ℝ)
              (fun x : LongCodeValue q =>
                (longCodeValueChar a x * longCodeValueChar b x).im -
                  (longCodeValueChar a x * conj (longCodeValueChar b x)).im))
    _ = (1 / 2 : ℝ) *
          ((longCodeValueCavg (fun x : LongCodeValue q =>
              longCodeValueChar a x * longCodeValueChar b x)).im -
            (longCodeValueCavg (fun x : LongCodeValue q =>
              longCodeValueChar a x * conj (longCodeValueChar b x))).im) := by
          rw [Probability.avg_sub]
          rw [← longCodeValueCavg_im (q := q) (fun x : LongCodeValue q =>
              longCodeValueChar a x * longCodeValueChar b x)]
          rw [← longCodeValueCavg_im (q := q) (fun x : LongCodeValue q =>
              longCodeValueChar a x * conj (longCodeValueChar b x))]
    _ = ((longCodeValueCavg (fun x : LongCodeValue q =>
            longCodeValueChar a x * longCodeValueChar b x)).im -
          (longCodeValueCavg (fun x : LongCodeValue q =>
            longCodeValueChar a x * conj (longCodeValueChar b x))).im) / 2 := by
          ring

theorem avg_mul_longCodePaperRealBasisReIm_eq_zero_of_ne
    {q : ℕ} [NeZero q] {a b : LongCodePaperRealLabel q} (hab : a ≠ b) :
    Probability.avg (fun x : LongCodeValue q =>
      longCodePaperRealBasisRe a x * longCodePaperRealBasisIm b x) = 0 := by
  by_cases hb : b.1 = -b.1
  · have hzero :
        Probability.avg (fun x : LongCodeValue q =>
          longCodePaperRealBasisRe a x * longCodePaperRealBasisIm b x)
          =
        Probability.avg (fun _ : LongCodeValue q => (0 : ℝ)) := by
          refine Probability.avg_eq_of_const ?_
          intro x
          have hib : longCodePaperRealBasisIm b x = 0 := by
            unfold longCodePaperRealBasisIm
            exact ite_eq_left hb
          rw [hib]
          simp
    rw [hzero]
    simp [Probability.avg]
  · have hab1 : a.1 ≠ b.1 := by
      intro hab'
      exact hab (Subtype.ext hab')
    have hab2 : a.1 ≠ -b.1 := by
      exact longCodePaperRealLabel.ne_neg (q := q) hab
    by_cases ha : a.1 = -a.1
    · have hscale :
        Probability.avg (fun x : LongCodeValue q =>
          longCodePaperRealBasisRe a x * longCodePaperRealBasisIm b x)
          =
        Real.sqrt 2 *
          Probability.avg (fun x : LongCodeValue q =>
            (longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).im) := by
        calc
          Probability.avg (fun x : LongCodeValue q =>
              longCodePaperRealBasisRe a x * longCodePaperRealBasisIm b x)
            = Probability.avg (fun x : LongCodeValue q =>
                Real.sqrt 2 *
                  ((longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).im)) := by
                    refine Probability.avg_eq_of_const ?_
                    intro x
                    have hrea :
                        longCodePaperRealBasisRe a x = (longCodeValueChar a.1 x).re := by
                      unfold longCodePaperRealBasisRe
                      exact ite_eq_left ha
                    have hib :
                        longCodePaperRealBasisIm b x =
                          Real.sqrt 2 * (longCodeValueChar b.1 x).im := by
                      unfold longCodePaperRealBasisIm
                      exact ite_eq_right hb
                    rw [hrea, hib]
                    ring
          _ = Real.sqrt 2 *
                Probability.avg (fun x : LongCodeValue q =>
                  (longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).im) := by
                simpa using
                  (Probability.avg_mul_left
                    (Real.sqrt 2)
                    (fun x : LongCodeValue q =>
                      (longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).im))
      rw [hscale]
      rw [avg_re_mul_im_longCodeValueChar]
      rw [avg_longCodeValueChar_mul_eq_ite_neg, ite_eq_right hab2]
      rw [avg_longCodeValueChar_mul_conj_eq_ite, ite_eq_right hab1]
      norm_num
    · have hscale :
        Probability.avg (fun x : LongCodeValue q =>
          longCodePaperRealBasisRe a x * longCodePaperRealBasisIm b x)
          =
        2 * Probability.avg (fun x : LongCodeValue q =>
          (longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).im) := by
        calc
          Probability.avg (fun x : LongCodeValue q =>
              longCodePaperRealBasisRe a x * longCodePaperRealBasisIm b x)
            = Probability.avg (fun x : LongCodeValue q =>
                2 * ((longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).im)) := by
                    refine Probability.avg_eq_of_const ?_
                    intro x
                    have hrea :
                        longCodePaperRealBasisRe a x =
                          Real.sqrt 2 * (longCodeValueChar a.1 x).re := by
                      unfold longCodePaperRealBasisRe
                      exact ite_eq_right ha
                    have hib :
                        longCodePaperRealBasisIm b x =
                          Real.sqrt 2 * (longCodeValueChar b.1 x).im := by
                      unfold longCodePaperRealBasisIm
                      exact ite_eq_right hb
                    rw [hrea, hib]
                    calc
                      (Real.sqrt 2 * (longCodeValueChar a.1 x).re) *
                          (Real.sqrt 2 * (longCodeValueChar b.1 x).im)
                        = (Real.sqrt 2) ^ 2 *
                            ((longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).im) := by ring
                      _ = ((longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).im) * 2 := by
                        rw [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by positivity)]
                        ring
                      _ = 2 * ((longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).im) := by ring
          _ = 2 * Probability.avg (fun x : LongCodeValue q =>
                (longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).im) := by
                simpa using
                  (Probability.avg_mul_left
                    (2 : ℝ)
                    (fun x : LongCodeValue q =>
                      (longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).im))
      rw [hscale]
      rw [avg_re_mul_im_longCodeValueChar]
      rw [avg_longCodeValueChar_mul_eq_ite_neg, ite_eq_right hab2]
      rw [avg_longCodeValueChar_mul_conj_eq_ite, ite_eq_right hab1]
      norm_num

end

end
end UniqueGames
