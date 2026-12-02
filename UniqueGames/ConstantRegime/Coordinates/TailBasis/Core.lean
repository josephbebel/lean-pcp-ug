import UniqueGames.LongCode.Fourier
import Gaussian.Measure.MeanComplex
import UniqueGames.ConstantRegime.Coordinates.Active.LabelCoeffTail

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.Core

Low-level factorization facts for the paper-coordinate tail basis.

This file isolates the algebraically stable part of the tail-basis frontier:

* the mixed tail basis splits into a head Gaussian product and a tail discrete product;
* the tail discrete product is just a long-code character on the truncated tail frequency;
* hence its uniform orthogonality is immediate from the existing Fourier layer.

These are the clean reusable inputs for the later tensorized `(2,3)` proof.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

def longCodePaperCoordinateTailBasisDiscretePoint
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R) : LongCodePoint q R :=
  fun j => if r ≤ j.1 then β j else 0

def longCodePaperCoordinateTailBasisHeadGaussianProd
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℂ :=
  Finset.prod
    (Finset.univ.filter (fun j : Fin R => j.1 < r))
    (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)

def longCodePaperCoordinateTailBasisDiscreteProd
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R) : ℂ :=
  Finset.prod
    (Finset.univ.filter (fun j : Fin R => r ≤ j.1))
    (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)

theorem longCodePaperCoordinateTailBasisC_eq_headGaussianProd_mul_discreteProd
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateTailBasisC (q := q) (R := R) r β x z
      =
    longCodePaperCoordinateTailBasisHeadGaussianProd (q := q) (R := R) r β z *
      longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x := by
  rfl

theorem longCodePaperCoordinateTailBasisDiscreteProd_eq_longCodeChar
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β x : LongCodePoint q R) :
    longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x
      =
    longCodeChar (q := q)
      (longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β) x := by
  let t : Finset (Fin R) := Finset.univ.filter (fun j : Fin R => r ≤ j.1)
  rw [longCodeChar_eq_stdAddChar_sum, stdAddChar_sum_eq_prod]
  unfold longCodePaperCoordinateTailBasisDiscretePoint
  rw [show
      (∏ i : Fin R,
        ZMod.stdAddChar (N := q) ((if r ≤ i.1 then β i else 0) * x i))
        =
      ∏ i : Fin R,
        if i ∈ t then ZMod.stdAddChar (N := q) (β i * x i) else 1 by
        refine Finset.prod_congr rfl ?_
        intro i hi
        by_cases hi' : r ≤ i.1
        · simp [t, hi']
        · simp [t, hi']]
  change (∏ i with r ≤ i.1, ZMod.stdAddChar (N := q) (β i * x i)) =
    ∏ i : Fin R, if i ∈ t then ZMod.stdAddChar (N := q) (β i * x i) else 1
  simpa [t] using
    (Finset.prod_ite_mem
      (s := (Finset.univ : Finset (Fin R)))
      (t := t)
      (f := fun i : Fin R => ZMod.stdAddChar (N := q) (β i * x i))).symm

theorem avg_longCodePaperCoordinateTailBasisDiscreteProd_mul_conj_eq_ite
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β β' : LongCodePoint q R) :
    avgC (fun x : LongCodePoint q R =>
      longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β' x *
        conj (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x))
      =
    if longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β'
        =
        longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β
      then 1 else 0 := by
  calc
    avgC (fun x : LongCodePoint q R =>
        longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β' x *
          conj (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x))
      =
    avgC (fun x : LongCodePoint q R =>
      longCodeChar (q := q)
        (longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β') x *
        conj
          (longCodeChar (q := q)
            (longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β) x)) := by
        refine avgC_eq_of_const ?_
        intro x
        simp [longCodePaperCoordinateTailBasisDiscreteProd_eq_longCodeChar]
    _ =
    if longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β'
          =
          longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β
      then 1 else 0 := by
        simpa [avgC] using
          (avg_longCodeChar_mul_conj_eq_ite (q := q) (R := R)
            (longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β')
            (longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β))

end

end UniqueGames.ConstantRegime
