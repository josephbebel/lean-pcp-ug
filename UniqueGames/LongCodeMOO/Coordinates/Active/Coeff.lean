import UniqueGames.LongCodeMOO.Coordinates.Active.Conjugation
import UniqueGames.LongCodeMOO.RealChain.Ensemble.ActiveCharExpansion

/-!
# Coefficients of the active block by label

At step `k` of the replacement proof, the active increment is a combination of the characters
`χ_b` of the active coordinate, `b ≠ 0`. This file collects these coefficients into a family
`A : LongCodeValue q → ℂ`, `longCodePaperCoordinateActiveCoeffC`, with `A b` the coefficient of
the Gaussian variable `z_{(k, b)}` for `b ≠ 0` and `A 0 = 0`. It proves:

* `longCodePaperCoordinateDiscreteRealCoeff_eq_activeCoeff`: the real-basis coefficients of the
  discrete active block are the real coefficients `longCodePaperRealActiveCoeff A`;
* `longCodePaperCoordinateDiscreteBlock_update_eq_re_sum_activeCoeffC`: the discrete block at
  `x k = a` is `Re ∑_b A b · χ_b(a)`;
* `avg_sq_re_sum_activeCoeffC_eq_sum_sq_realCoeff`: its second moment over `a` is the sum of the
  squared real coefficients.
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- The active coefficient family at step `k`: `A 0 = 0` and, for `b ≠ 0`, `A b` is the complex
coefficient `longCodePaperCoordinateGaussianLabelCoeffC` of the Gaussian variable `z_{(k, b)}`. -/
def longCodePaperCoordinateActiveCoeffC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    LongCodeValue q → ℂ :=
  fun b =>
    if hb : b = 0 then
      0
    else
      longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h ⟨b, hb⟩ x z

@[simp] theorem longCodePaperCoordinateActiveCoeffC_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z 0 = 0 := by
  unfold longCodePaperCoordinateActiveCoeffC
  simp

/-- If `z` is invariant under negating labels, `A (-b) = conj (A b)`. -/
theorem longCodePaperCoordinateActiveCoeffC_neg_eq_conj
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ)
    (hz : LongCodePaperGaussianNegInvariant (q := q) (R := R) z)
    (b : LongCodeValue q) :
    longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z (-b) =
      conj (longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b) := by
  by_cases hb : b = 0
  · subst hb
    simp [longCodePaperCoordinateActiveCoeffC_zero]
  · have hneg : -b ≠ 0 := by simpa using neg_ne_zero.mpr hb
    unfold longCodePaperCoordinateActiveCoeffC
    simp [hb, hneg]
    exact longCodePaperCoordinateGaussianLabelCoeffC_neg_eq_conj
      (q := q) (R := R) γ d k h ⟨b, hb⟩ x z hz

/-- `longCodePaperRealCoordCoeffOfChar b hb` is additive in the complex coefficient. -/
lemma longCodePaperRealCoordCoeffOfChar_add
    {q : ℕ} [NeZero q]
    (b : LongCodeValue q) (hb : b ≠ 0) (C D : ℂ)
    (u : LongCodePaperRealCoord q) :
    longCodePaperRealCoordCoeffOfChar (q := q) b hb (C + D) u =
      longCodePaperRealCoordCoeffOfChar (q := q) b hb C u +
        longCodePaperRealCoordCoeffOfChar (q := q) b hb D u := by
  classical
  rcases u with a | a
  · unfold longCodePaperRealCoordCoeffOfChar
    dsimp
    by_cases ha : a = longCodePaperRealRep (q := q) hb
    · by_cases hself :
          (longCodePaperRealRep (q := q) hb).1 = -(longCodePaperRealRep (q := q) hb).1
      · rw [ite_eq_left ha, ite_eq_left hself, ite_eq_left ha, ite_eq_left hself, ite_eq_left ha, ite_eq_left hself]
      · rw [ite_eq_left ha, ite_eq_right hself, ite_eq_left ha, ite_eq_right hself, ite_eq_left ha, ite_eq_right hself]
        simp [add_div]
    · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right ha]
      ring
  · unfold longCodePaperRealCoordCoeffOfChar
    dsimp
    by_cases ha : a.1 = longCodePaperRealRep (q := q) hb
    · by_cases hrep : b = (longCodePaperRealRep (q := q) hb).1
      · rw [ite_eq_left ha, ite_eq_left hrep, ite_eq_left ha, ite_eq_left hrep, ite_eq_left ha, ite_eq_left hrep]
        ring
      · rw [ite_eq_left ha, ite_eq_right hrep, ite_eq_left ha, ite_eq_right hrep, ite_eq_left ha, ite_eq_right hrep]
        simp [add_div]
    · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right ha]
      ring

/-- `longCodePaperRealCoordCoeffOfChar b hb` commutes with finite sums. -/
lemma longCodePaperRealCoordCoeffOfChar_finset_sum
    {q : ℕ} [NeZero q]
    {α : Type*}
    (b : LongCodeValue q) (hb : b ≠ 0)
    (s : Finset α) (F : α → ℂ)
    (u : LongCodePaperRealCoord q) :
    longCodePaperRealCoordCoeffOfChar (q := q) b hb (Finset.sum s F) u =
      Finset.sum s (fun a => longCodePaperRealCoordCoeffOfChar (q := q) b hb (F a) u) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rcases u with a | a <;> unfold longCodePaperRealCoordCoeffOfChar <;> dsimp <;> split_ifs <;> simp
  · intro a s ha hs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, longCodePaperRealCoordCoeffOfChar_add, hs]

/-- The real-basis coefficients of the discrete active block are the real coefficients of the
active coefficient family `longCodePaperCoordinateActiveCoeffC`. -/
theorem longCodePaperCoordinateDiscreteRealCoeff_eq_activeCoeff
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z =
      longCodePaperRealActiveCoeff (q := q)
        (longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z) := by
  classical
  funext u
  unfold longCodePaperCoordinateDiscreteRealCoeff
  unfold longCodePaperRealActiveCoeff longCodePaperCoordinateActiveCoeffC
  have hleft :
      Finset.sum (Finset.univ.filter
          (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
        (fun β =>
        if hβ : β k = 0 then
          0
        else
          longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ
            (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u)
        =
      Finset.sum Finset.univ (fun β : LongCodePoint q R =>
        if hβ : β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d then
          longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ.1
            (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u
        else
          0) := by
    calc
      Finset.sum (Finset.univ.filter
          (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
        (fun β =>
          if hβ : β k = 0 then
            0
          else
            longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ
              (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u)
        =
      Finset.sum Finset.univ (fun β : LongCodePoint q R =>
        if hβ : β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d then
          (if hβ0 : β k = 0 then
            0
          else
            longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ0
              (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u)
        else
          0) := by
          simp [Finset.sum_filter]
      _ =
      Finset.sum Finset.univ (fun β : LongCodePoint q R =>
        if hβ : β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d then
          longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ.1
            (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u
        else
          0) := by
          refine Finset.sum_congr rfl ?_
          intro β hβ
          by_cases hcond : β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d
          · simp [hcond]
          · simp [hcond]
  have hswap :
      (Finset.sum Finset.univ (fun β : LongCodePoint q R =>
        if hβ : β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d then
          longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ.1
            (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u
        else
          0))
        =
      Finset.sum Finset.univ (fun b : LongCodeValue q =>
        if hb : b ≠ 0 then
          Finset.sum Finset.univ (fun β : LongCodePoint q R =>
            if hβ : β k = b ∧ longCodeDegree (q := q) β ≤ d then
              longCodePaperRealCoordCoeffOfChar (q := q) b hb
                (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u
            else
              0)
        else
          0) := by
    let F : LongCodePoint q R → LongCodeValue q → ℝ :=
      fun β b =>
        if hb : b ≠ 0 then
          if hβ : β k = b ∧ longCodeDegree (q := q) β ≤ d then
            longCodePaperRealCoordCoeffOfChar (q := q) b hb
              (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u
          else
            0
        else
          0
    calc
      Finset.sum Finset.univ (fun β : LongCodePoint q R =>
        if hβ : β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d then
          longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ.1
            (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u
        else
          0)
        =
      Finset.sum Finset.univ (fun β : LongCodePoint q R =>
        Finset.sum Finset.univ (fun b : LongCodeValue q => F β b)) := by
          refine Finset.sum_congr rfl ?_
          intro β hβ
          -- The inner sum over labels `b` has the single nonzero term `b = β k`.
          by_cases hdeg : longCodeDegree (q := q) β ≤ d
          · have hsingle :
              (Finset.sum Finset.univ (fun b : LongCodeValue q => F β b))
                =
              if hβ : β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d then
                longCodePaperRealCoordCoeffOfChar (q := q) (β k) hβ.1
                  (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u
              else
                0 := by
              by_cases hk : β k = 0
              · have hsum0 : Finset.sum Finset.univ (fun b : LongCodeValue q => F β b) = 0 := by
                  refine Finset.sum_eq_zero ?_
                  intro b hb
                  by_cases hb0 : b ≠ 0
                  · have : ¬(β k = b ∧ longCodeDegree (q := q) β ≤ d) := by
                      intro h'
                      exact hb0 (by simpa [hk] using h'.1.symm)
                    simp [F, hb0, this]
                  · simp [F, hb0]
                rw [hsum0]
                simp [hk, hdeg]
              · rw [Finset.sum_eq_single (β k)]
                · simp [F, hk, hdeg]
                · intro b hb hne
                  by_cases hb0 : b ≠ 0
                  · have : ¬(β k = b ∧ longCodeDegree (q := q) β ≤ d) := by
                      intro h
                      exact hne h.1.symm
                    simp [F, hb0, this]
                  · simp [F, hb0]
                · intro hmem
                  simp at hmem
            simpa using hsingle.symm
          · have hzero :
              Finset.sum Finset.univ (fun b : LongCodeValue q => F β b) = 0 := by
              refine Finset.sum_eq_zero ?_
              intro b hb
              by_cases hb0 : b ≠ 0
              · have : ¬(β k = b ∧ longCodeDegree (q := q) β ≤ d) := by
                  intro h
                  exact hdeg h.2
                simp [F, hb0, this]
              · simp [F, hb0]
            simp [hdeg, hzero]
      _ =
      Finset.sum Finset.univ (fun b : LongCodeValue q =>
        Finset.sum Finset.univ (fun β : LongCodePoint q R => F β b)) := by
          simpa [F] using (Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := F))
      _ =
      Finset.sum Finset.univ (fun b : LongCodeValue q =>
        if hb : b ≠ 0 then
          Finset.sum Finset.univ (fun β : LongCodePoint q R =>
            if hβ : β k = b ∧ longCodeDegree (q := q) β ≤ d then
              longCodePaperRealCoordCoeffOfChar (q := q) b hb
                (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u
            else
              0)
        else
          0) := by
          simp [F]
  have hgroup :
      (Finset.sum Finset.univ (fun b : LongCodeValue q =>
        if hb : b ≠ 0 then
          Finset.sum Finset.univ (fun β : LongCodePoint q R =>
            if hβ : β k = b ∧ longCodeDegree (q := q) β ≤ d then
              longCodePaperRealCoordCoeffOfChar (q := q) b hb
                (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u
            else
              0)
        else
          0))
        =
      Finset.sum Finset.univ (fun b : LongCodeValue q =>
        if hb : b ≠ 0 then
          longCodePaperRealCoordCoeffOfChar (q := q) b hb
            (Finset.sum Finset.univ (fun β : LongCodePoint q R =>
              if hβ : β k = b ∧ longCodeDegree (q := q) β ≤ d then
                longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z
              else
                0)) u
        else
          0) := by
    refine Finset.sum_congr rfl ?_
    intro b hb
    by_cases hb0 : b ≠ 0
    · have hinner :
          Finset.sum Finset.univ (fun β : LongCodePoint q R =>
            if hβ : β k = b ∧ longCodeDegree (q := q) β ≤ d then
              longCodePaperRealCoordCoeffOfChar (q := q) b hb0
                (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u
            else
              0)
            =
          Finset.sum Finset.univ (fun β : LongCodePoint q R =>
            longCodePaperRealCoordCoeffOfChar (q := q) b hb0
              (if hβ : β k = b ∧ longCodeDegree (q := q) β ≤ d then
                longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z
              else
                0) u) := by
        refine Finset.sum_congr rfl ?_
        intro β hβ
        by_cases hcond : β k = b ∧ longCodeDegree (q := q) β ≤ d
        · simp [hcond]
        · rcases u with a | a <;> simp [hcond, longCodePaperRealCoordCoeffOfChar]
      simp [hb0]
      have hinner' :
          (∑ β : LongCodePoint q R,
              if hβ : β k = b ∧ longCodeDegree (q := q) β ≤ d then
                longCodePaperRealCoordCoeffOfChar (q := q) b hb0
                  (longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z) u
              else
                0)
            =
          Finset.sum Finset.univ (fun β : LongCodePoint q R =>
            longCodePaperRealCoordCoeffOfChar (q := q) b hb0
              (if hβ : β k = b ∧ longCodeDegree (q := q) β ≤ d then
                longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z
              else
                0) u) := by
        simpa using hinner
      exact hinner'.trans <| by
        simpa using
          (longCodePaperRealCoordCoeffOfChar_finset_sum
            (q := q) b hb0
            Finset.univ
            (fun β =>
              if hβ : β k = b ∧ longCodeDegree (q := q) β ≤ d then
                longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z
              else
                0)
            u).symm
    · simp [hb0]
  have hfinal :
      (Finset.sum Finset.univ (fun b : LongCodeValue q =>
        if hb : b ≠ 0 then
          longCodePaperRealCoordCoeffOfChar (q := q) b hb
            (Finset.sum Finset.univ (fun β : LongCodePoint q R =>
              if hβ : β k = b ∧ longCodeDegree (q := q) β ≤ d then
                longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z
              else
                0)) u
        else
          0))
        =
      Finset.sum Finset.univ (fun b : LongCodeValue q =>
        if hb : b ≠ 0 then
          longCodePaperRealCoordCoeffOfChar (q := q) b hb
          (if hb' : b = 0 then 0
            else
              longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h ⟨b, hb'⟩ x z) u
        else
          0) := by
    refine Finset.sum_congr rfl ?_
    intro b hb
    by_cases hb0 : b ≠ 0
    · simp [hb0, longCodePaperCoordinateGaussianLabelCoeffC]
      congr 1
      simp [Finset.sum_filter]
    · simp [hb0]
  exact hleft.trans (hswap.trans (hgroup.trans hfinal))

@[simp] theorem longCodePaperRealActiveBase_activeCoeffC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperRealActiveBase (q := q)
      (longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z) = 0 := by
  simp [longCodePaperRealActiveBase, longCodePaperCoordinateActiveCoeffC_zero]

/-- The discrete active block with `x k = a` equals `Re ∑_b A b · χ_b(a)`, where `A` is the
active coefficient family. -/
theorem longCodePaperCoordinateDiscreteBlock_update_eq_re_sum_activeCoeffC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ)
    (a : LongCodeValue q) :
    longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
      (Function.update x k a) z
      =
    Complex.re (∑ b : LongCodeValue q,
      longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b *
        ZMod.stdAddChar (N := q) (b * a)) := by
  let A := longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z
  let coeff := longCodePaperRealActiveCoeff (q := q) A
  have hbase : longCodePaperRealActiveBase (q := q) A = 0 := by
    simp [A]
  calc
    longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) z
      =
    ∑ u : LongCodePaperRealCoord q, coeff u * longCodePaperRealCoordEval u a := by
        rw [longCodePaperCoordinateDiscreteBlock_update_eq_sum_realCoords
          (q := q) (R := R) γ d k h x z a]
        refine Finset.sum_congr rfl ?_
        intro u hu
        rw [longCodePaperCoordinateDiscreteRealCoeff_eq_activeCoeff
          (q := q) (R := R) γ d k h x z]
    _ =
    longCodePaperRealCoordAffineCombo (q := q)
      (longCodePaperRealActiveBase (q := q) A) coeff a := by
        simp [longCodePaperRealCoordAffineCombo, longCodePaperRealCoordLinearCombo, hbase, coeff, A]
    _ =
    Complex.re (∑ b : LongCodeValue q,
      A b * ZMod.stdAddChar (N := q) (b * a)) := by
        symm
        exact re_sum_mul_longCodeValueChar_eq_affine (q := q) A a

/-- The second moment of the discrete active block over `x k` equals the average over `a` of
`(Re ∑_b A b · χ_b(a))²`. -/
theorem avg_sq_longCodePaperCoordinateDiscreteBlock_update_eq_avg_sq_re_sum_activeCoeffC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) z) ^ (2 : ℕ))
      =
    Probability.avg (fun a : LongCodeValue q =>
      (Complex.re (∑ b : LongCodeValue q,
        longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b *
          ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ)) := by
  refine Probability.avg_eq_of_const ?_
  intro a
  rw [longCodePaperCoordinateDiscreteBlock_update_eq_re_sum_activeCoeffC
    (q := q) (R := R) γ d k h x z a]

/-- The average over `a` of `(Re ∑_b A b · χ_b(a))²` is the sum of the squares of the real-basis
coefficients of the discrete active block. -/
theorem avg_sq_re_sum_activeCoeffC_eq_sum_sq_realCoeff
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      (Complex.re (∑ b : LongCodeValue q,
        longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b *
          ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ))
      =
    ∑ u : LongCodePaperRealCoord q,
      (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u) ^ (2 : ℕ) := by
  rw [← avg_sq_longCodePaperCoordinateDiscreteBlock_update_eq_avg_sq_re_sum_activeCoeffC
    (q := q) (R := R) γ d k h x z]
  exact avg_sq_longCodePaperCoordinateDiscreteBlock_update_eq_sum_sq_realCoeff
    (q := q) (R := R) γ d k h x z

end

end
end UniqueGames
