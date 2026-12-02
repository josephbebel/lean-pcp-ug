import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import UniqueGames.LongCode.Influence

/-!
# The base term `Qtilde` of the one-coordinate replacement step

This file sets up the Gaussian model used in the replacement (Lindeberg) proof of the invariance
principle of Mossel, O'Donnell and Oleszkiewicz (MOO) for long-code functions on `[q]^R`: one
standard Gaussian variable `z_{(i, a)}` for each coordinate `i` and each nonzero label `a`.

In this model the base term `Qtilde` of step `k` (the part of the hybrid polynomial that does
not involve coordinate `k`) is written explicitly, as `longCodePaperCoordinateBase`:

* coordinates `j < k` contribute Gaussian factors;
* coordinates `j > k` contribute discrete characters;
* the active coordinate `k` is omitted (only characters with `β k = 0` occur).

The theorems show that `Qtilde` is unchanged when the active discrete coordinate `x k` or any
active Gaussian variable `z_{(k, a)}` is changed.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The nonzero labels `a ∈ ZMod q`; each carries one Gaussian variable per coordinate. -/
abbrev LongCodePaperGaussianLabel (q : ℕ) [NeZero q] :=
  {a : LongCodeValue q // a ≠ 0}

/-- Indices `(i, a)` of the Gaussian variables: a coordinate `i` and a nonzero label `a`. -/
abbrev longCodePaperGaussianIndex (q R : ℕ) [NeZero q] :=
  Fin R × LongCodePaperGaussianLabel q

/-- The number `R (q - 1)` of Gaussian variables, as the cardinality of
`longCodePaperGaussianIndex q R`. -/
def longCodePaperGaussianDim (q R : ℕ) [NeZero q] : ℕ :=
  Fintype.card (longCodePaperGaussianIndex q R)

/-- An enumeration of the Gaussian indices `(i, a)` by `Fin (longCodePaperGaussianDim q R)`. -/
noncomputable def longCodePaperGaussianEquiv
    (q R : ℕ) [NeZero q] :
    longCodePaperGaussianIndex q R ≃ Fin (longCodePaperGaussianDim q R) :=
  Fintype.equivFin (longCodePaperGaussianIndex q R)

/-- The Gaussian factor of the character `β` at coordinate `j`: `1` if `β j = 0`, and otherwise
the Gaussian variable `z_{(j, β j)}`. -/
def longCodePaperGaussianFactor
    {q R : ℕ} [NeZero q]
    (β : LongCodePoint q R) (j : Fin R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℂ :=
  if hβ : β j = 0 then
    1
  else
    (z ((longCodePaperGaussianEquiv q R) (j, ⟨β j, hβ⟩)) : ℂ)

/-- The discrete factor of the character `β` at coordinate `j`: `ω^{β j · x j}`, with `ω` the
standard additive character of `ZMod q`. -/
def longCodePaperDiscreteFactor
    {q R : ℕ} [NeZero q]
    (β : LongCodePoint q R) (j : Fin R) (x : LongCodePoint q R) : ℂ :=
  ZMod.stdAddChar (N := q) (β j * x j)

/-- The base term `Qtilde` of step `k`, as a complex number: the sum over characters `β` with
`β k = 0` and degree at most `d` of `(1 - γ)^{|β|} ĥ(β)` times the Gaussian factors of the
coordinates `j < k` and the discrete characters of the coordinates `j > k`. -/
def longCodePaperCoordinateBaseC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℂ :=
  Finset.sum
    (Finset.univ.filter
      (fun β : LongCodePoint q R => β k = 0 ∧ longCodeDegree (q := q) β ≤ d))
    (fun β =>
      (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
          longCodeFourierCoeffReal (q := q) (R := R) h β) *
        Finset.prod
          (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
          (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z) *
        Finset.prod
          (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x))

/-- The real part of `longCodePaperCoordinateBaseC`: the base term `Qtilde` of step `k`. -/
def longCodePaperCoordinateBase
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  Complex.re (longCodePaperCoordinateBaseC (q := q) (R := R) γ d k h x z)

/-- `Qtilde` does not depend on the active discrete coordinate `x k`. -/
theorem longCodePaperCoordinateBase_update_discrete_active
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (a : LongCodeValue q)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateBase (q := q) (R := R) γ d k h (Function.update x k a) z
      =
    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z := by
  unfold longCodePaperCoordinateBase longCodePaperCoordinateBaseC
  refine congrArg Complex.re ?_
  refine Finset.sum_congr rfl ?_
  intro β hβ
  have hprod :
      Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
        (fun j =>
          longCodePaperDiscreteFactor (q := q) (R := R) β j (Function.update x k a))
        =
      Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
        (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hjne : j ≠ k := by
      have hjgt : k.1 < j.1 := (Finset.mem_filter.mp hj).2
      intro hEq
      simp [hEq] at hjgt
    simp [longCodePaperDiscreteFactor, Function.update, hjne]
  rw [hprod]

/-- `Qtilde` does not depend on the active Gaussian variables `z_{(k, a)}`. -/
theorem longCodePaperCoordinateBase_update_gaussian_active
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (a : LongCodePaperGaussianLabel q)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ)
    (t : ℝ) :
    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
      (Function.update z ((longCodePaperGaussianEquiv q R) (k, a)) t)
      =
    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z := by
  unfold longCodePaperCoordinateBase longCodePaperCoordinateBaseC
  refine congrArg Complex.re ?_
  refine Finset.sum_congr rfl ?_
  intro β hβ
  have hprod :
      Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
        (fun j =>
          longCodePaperGaussianFactor (q := q) (R := R) β j
            (Function.update z ((longCodePaperGaussianEquiv q R) (k, a)) t))
        =
      Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
        (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hjne : j ≠ k := by
      have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
      intro hEq
      simp [hEq] at hjlt
    unfold longCodePaperGaussianFactor
    split_ifs with hβj
    · simp
    · have hcoord :
          (longCodePaperGaussianEquiv q R) (j, ⟨β j, hβj⟩)
            ≠
          (longCodePaperGaussianEquiv q R) (k, a) := by
        intro heq
        have hpair := (longCodePaperGaussianEquiv q R).injective heq
        exact hjne (by simpa using congrArg Prod.fst hpair)
      simp [Function.update, hcoord]
  rw [hprod]

end

end
end UniqueGames
