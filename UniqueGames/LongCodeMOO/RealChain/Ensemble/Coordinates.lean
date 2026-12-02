import UniqueGames.LongCodeMOO.RealChain.Ensemble.Basic

/-!
# Index types for the real Gaussian coordinates

This file turns the one-coordinate real basis of `UniqueGames.LongCodeMOO.RealChain.Ensemble.Basic`
into index types for the Gaussian replacement model: `LongCodePaperRealCoord q` indexes the real
basis functions of one coordinate, and `Fin R × LongCodePaperRealCoord q` indexes the Gaussian
variables of all `R` coordinates. It also expresses each character `χ_a` and `χ_{-a}` in this basis.
-/

namespace UniqueGames
section

noncomputable section

/-- The index of a real basis function on one coordinate: `re a` for the real-part function of a
label `a`, and `im a` for the imaginary-part function of a label with `a ≠ -a`. -/
inductive LongCodePaperRealCoord (q : ℕ) [NeZero q] where
  | re : LongCodePaperRealLabel q → LongCodePaperRealCoord q
  | im : {a : LongCodePaperRealLabel q // a.1 ≠ -a.1} → LongCodePaperRealCoord q
deriving DecidableEq

noncomputable instance instFintypeLongCodePaperRealCoord
    {q : ℕ} [NeZero q] : Fintype (LongCodePaperRealCoord q) :=
  Fintype.ofEquiv
    (LongCodePaperRealLabel q ⊕ {a : LongCodePaperRealLabel q // a.1 ≠ -a.1})
    { toFun := fun u =>
        match u with
        | Sum.inl a => LongCodePaperRealCoord.re a
        | Sum.inr a => LongCodePaperRealCoord.im a
      invFun := fun u =>
        match u with
        | LongCodePaperRealCoord.re a => Sum.inl a
        | LongCodePaperRealCoord.im a => Sum.inr a
      left_inv := by
        intro u
        cases u <;> rfl
      right_inv := by
        intro u
        cases u <;> rfl }

/-- The real basis function indexed by `u`, as a function on `LongCodeValue q`. -/
def longCodePaperRealCoordEval
    {q : ℕ} [NeZero q] (u : LongCodePaperRealCoord q) :
    LongCodeValue q → ℝ :=
  match u with
  | .re a => longCodePaperRealBasisRe a
  | .im a => longCodePaperRealBasisIm a.1

/-- The index type `Fin R × LongCodePaperRealCoord q` of the Gaussian variables in the real model:
one variable per coordinate and real basis function. -/
abbrev longCodePaperRealGaussianIndex (q R : ℕ) [NeZero q] :=
  Fin R × LongCodePaperRealCoord q

/-- The number of Gaussian variables in the real model, the cardinality of
`longCodePaperRealGaussianIndex q R`. -/
def longCodePaperRealGaussianDim (q R : ℕ) [NeZero q] : ℕ :=
  Fintype.card (longCodePaperRealGaussianIndex q R)

/-- An enumeration of the Gaussian index type by `Fin (longCodePaperRealGaussianDim q R)`. -/
noncomputable def longCodePaperRealGaussianEquiv
    (q R : ℕ) [NeZero q] :
    longCodePaperRealGaussianIndex q R ≃ Fin (longCodePaperRealGaussianDim q R) :=
  Fintype.equivFin (longCodePaperRealGaussianIndex q R)

lemma longCodeValueChar_eq_realCoord_sum
    {q : ℕ} [NeZero q] (a : LongCodePaperRealLabel q) (x : LongCodeValue q) :
    longCodeValueChar a.1 x =
      if hself : a.1 = -a.1 then
        (longCodePaperRealCoordEval (.re a) x : ℂ)
      else
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((longCodePaperRealCoordEval (.re a) x : ℂ) +
            Complex.I *
              (longCodePaperRealCoordEval
                (.im ⟨a, hself⟩) x : ℂ)) := by
  rw [longCodeValueChar_eq_re_im_basis]
  split_ifs with hself <;> rfl

lemma longCodeValueChar_neg_eq_realCoord_sum
    {q : ℕ} [NeZero q] (a : LongCodePaperRealLabel q) (x : LongCodeValue q) :
    longCodeValueChar (-a.1) x =
      if hself : a.1 = -a.1 then
        (longCodePaperRealCoordEval (.re a) x : ℂ)
      else
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((longCodePaperRealCoordEval (.re a) x : ℂ) -
            Complex.I *
              (longCodePaperRealCoordEval
                (.im ⟨a, hself⟩) x : ℂ)) := by
  rw [longCodeValueChar_neg_eq_re_im_basis]
  split_ifs with hself <;> rfl

end

end
end UniqueGames
