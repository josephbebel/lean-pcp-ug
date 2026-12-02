import PCP.MRLowDegree.Section6.Lemma65.Geometry
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Coordinate top coefficients (Lemma 6.5 of Moshkovitz–Raz)

For a polynomial `P` and a coordinate `i`, this file constructs the top coefficient of `P` in
the variable `X_i`, a polynomial in the other coordinates (`coordinateTopCoeffPolynomial`). It is
nonzero when `d < degreeOf i P`, has total degree at most `deg P`, and its value at a base point
`z` is the coefficient of `t^(degreeOf i P)` in the restriction of `P` to the coordinate line
`z + t e_i` (`coeff_lineRestriction_eq_eval_coordinateTopCoeffPolynomial`). Together these give
the `CoordinateLineTopCoeffWitness` used in the Schwartz–Zippel bound on coordinate degrees in
the degree collapse of Lemma 6.5 of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*.
-/

namespace PCP.MRLowDegree
section


noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F]
variable {m d : ℕ}

/--
If `n` is at least the degree of `f`, then Taylor translation preserves the `n`th coefficient:
shifting `X` to `X + r` does not change the top available coefficient.
-/
theorem Polynomial.coeff_taylor_of_natDegree_le
    (f : Polynomial F) (r : F) {n : ℕ} (hn : f.natDegree ≤ n) :
    (Polynomial.taylor r f).coeff n = f.coeff n := by
  rcases lt_or_eq_of_le hn with hlt | hEq
  · have htaylor_lt : (Polynomial.taylor r f).natDegree < n := by
      rw [Polynomial.natDegree_taylor]
      exact hlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt htaylor_lt,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  · subst n
    rw [Polynomial.coeff_taylor_natDegree, Polynomial.coeff_natDegree]

/--
View `P` as a univariate polynomial in coordinate `i`, with coefficients in
the polynomial ring on the remaining coordinates.
-/
def coordinateVariablePolynomial
    (P : MvPolynomial (Fin m) F) (i : Fin m) :
    Polynomial (MvPolynomial {j : Fin m // j ≠ i} F) :=
  MvPolynomial.optionEquivLeft F {j : Fin m // j ≠ i}
    (MvPolynomial.rename (Equiv.optionSubtypeNe i).symm P)

/--
The top coefficient of `P` in coordinate `i`, embedded back into the full
ambient polynomial ring by ignoring coordinate `i`.
-/
def coordinateTopCoeffPolynomial
    (P : MvPolynomial (Fin m) F) (i : Fin m) :
    MvPolynomial (Fin m) F :=
  MvPolynomial.rename (fun j : {j : Fin m // j ≠ i} => (j : Fin m))
    ((coordinateVariablePolynomial (F := F) P i).coeff (P.degreeOf i))

theorem coordinateVariablePolynomial_natDegree
    (P : MvPolynomial (Fin m) F) (i : Fin m) :
    (coordinateVariablePolynomial (F := F) P i).natDegree = P.degreeOf i := by
  simpa [coordinateVariablePolynomial] using
    (MvPolynomial.degreeOf_eq_natDegree (R := F) i P).symm

theorem coordinateTopCoeffPolynomial_nonzero_of_degree_gt
    (P : MvPolynomial (Fin m) F) (i : Fin m) {d : ℕ}
    (hgt : d < P.degreeOf i) :
    coordinateTopCoeffPolynomial (F := F) P i ≠ 0 := by
  classical
  let q := coordinateVariablePolynomial (F := F) P i
  have hq_nat : q.natDegree = P.degreeOf i :=
    coordinateVariablePolynomial_natDegree (F := F) P i
  have hq_ne : q ≠ 0 := by
    intro hq_zero
    have hzero : P.degreeOf i = 0 := by
      rw [← hq_nat, hq_zero, Polynomial.natDegree_zero]
    have hpos : 0 < P.degreeOf i := Nat.lt_of_le_of_lt (Nat.zero_le d) hgt
    omega
  have hcoeff_ne : q.coeff (P.degreeOf i) ≠ 0 := by
    rw [← hq_nat, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  intro hzero
  have hinj :
      Function.Injective
        (MvPolynomial.rename (fun j : {j : Fin m // j ≠ i} => (j : Fin m)) :
          MvPolynomial {j : Fin m // j ≠ i} F → MvPolynomial (Fin m) F) :=
    MvPolynomial.rename_injective
      (R := F) (fun j : {j : Fin m // j ≠ i} => (j : Fin m))
      (fun a b h => Subtype.ext h)
  have hcoeff_zero : q.coeff (P.degreeOf i) = 0 := by
    exact hinj (by
      simpa [coordinateTopCoeffPolynomial, q] using hzero)
  exact hcoeff_ne hcoeff_zero

theorem coordinateTopCoeffPolynomial_totalDegree_le
    (P : MvPolynomial (Fin m) F) (i : Fin m) :
    (coordinateTopCoeffPolynomial (F := F) P i).totalDegree ≤ P.totalDegree := by
  classical
  let q := coordinateVariablePolynomial (F := F) P i
  have hrename :
      (coordinateTopCoeffPolynomial (F := F) P i).totalDegree ≤
        (q.coeff (P.degreeOf i)).totalDegree := by
    exact
      MvPolynomial.totalDegree_rename_le
        (R := F) (fun j : {j : Fin m // j ≠ i} => (j : Fin m))
        (q.coeff (P.degreeOf i))
  have hcoeff :
      (q.coeff (P.degreeOf i)).totalDegree ≤
        (MvPolynomial.rename (Equiv.optionSubtypeNe i).symm P).totalDegree := by
    simpa [q, coordinateVariablePolynomial] using
      MvPolynomial.totalDegree_coeff_optionEquivLeft_le
        (R := F) (S₁ := {j : Fin m // j ≠ i})
        (p := MvPolynomial.rename (Equiv.optionSubtypeNe i).symm P)
        (i := P.degreeOf i)
  have hequiv :
      (MvPolynomial.rename (Equiv.optionSubtypeNe i).symm P).totalDegree =
        P.totalDegree := by
    simpa [MvPolynomial.renameEquiv] using
      MvPolynomial.totalDegree_renameEquiv
        (R := F) (f := (Equiv.optionSubtypeNe i).symm) P
  exact hrename.trans (hcoeff.trans_eq hequiv)

/--
The standard coordinate-line restriction is the Taylor translate of `P`,
viewed as a univariate polynomial in coordinate `i` after evaluating all
other coordinates at the base point `z`.
-/
theorem lineRestrictionPolynomial_eq_taylor_coordinateVariablePolynomial
    (P : MvPolynomial (Fin m) F) (i : Fin m) (z : Fin m → F) :
    Polynomial.map (MvPolynomial.eval (fun _ : Fin 0 => 0))
        (MvPolynomial.finSuccEquiv F 0
          (ambientLineRestrictionPolynomial
            (F := F) z (Pi.single i (1 : F)) P)) =
      Polynomial.taylor (z i)
        (Polynomial.map
          (MvPolynomial.eval (fun j : {j : Fin m // j ≠ i} => z j))
          (coordinateVariablePolynomial (F := F) P i)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp [ambientLineRestrictionPolynomial, coordinateVariablePolynomial,
        MvPolynomial.finSuccEquiv_apply]
  | add P Q hP hQ =>
      have hP' :
          Polynomial.map MvPolynomial.constantCoeff
              ((MvPolynomial.finSuccEquiv F 0)
                (ambientLineRestrictionPolynomial (F := F) z (Pi.single i (1 : F)) P)) =
            (Polynomial.taylor (z i))
              (Polynomial.map
                (MvPolynomial.eval fun j : {j : Fin m // j ≠ i} => z j)
                (coordinateVariablePolynomial (F := F) P i)) := by
        simpa using hP
      have hQ' :
          Polynomial.map MvPolynomial.constantCoeff
              ((MvPolynomial.finSuccEquiv F 0)
                (ambientLineRestrictionPolynomial (F := F) z (Pi.single i (1 : F)) Q)) =
            (Polynomial.taylor (z i))
              (Polynomial.map
                (MvPolynomial.eval fun j : {j : Fin m // j ≠ i} => z j)
                (coordinateVariablePolynomial (F := F) Q i)) := by
        simpa using hQ
      rw [show
          ambientLineRestrictionPolynomial (F := F) z (Pi.single i (1 : F)) (P + Q) =
            ambientLineRestrictionPolynomial (F := F) z (Pi.single i (1 : F)) P +
              ambientLineRestrictionPolynomial (F := F) z (Pi.single i (1 : F)) Q by
        simp [ambientLineRestrictionPolynomial]]
      simp [coordinateVariablePolynomial, hP', hQ']
  | mul_X P j hP =>
      by_cases hji : j = i
      · subst j
        rw [show
            ambientLineRestrictionPolynomial (F := F) z (Pi.single i (1 : F))
                (P * MvPolynomial.X i) =
              ambientLineRestrictionPolynomial (F := F) z (Pi.single i (1 : F)) P *
                ambientLineCoordinatePolynomial (F := F) z (Pi.single i (1 : F)) i by
          simp [ambientLineRestrictionPolynomial]]
        simp only [map_mul, Polynomial.map_mul]
        rw [hP]
        simp [coordinateVariablePolynomial, ambientLineCoordinatePolynomial,
          MvPolynomial.finSuccEquiv_apply, Polynomial.taylor_mul]
        left
        ring
      · have hsymm : (Equiv.optionSubtypeNe i).symm j = some ⟨j, hji⟩ := by
          exact Equiv.optionSubtypeNe_symm_of_ne hji
        rw [show
            ambientLineRestrictionPolynomial (F := F) z (Pi.single i (1 : F))
                (P * MvPolynomial.X j) =
              ambientLineRestrictionPolynomial (F := F) z (Pi.single i (1 : F)) P *
                ambientLineCoordinatePolynomial (F := F) z (Pi.single i (1 : F)) j by
          simp [ambientLineRestrictionPolynomial]]
        simp only [map_mul, Polynomial.map_mul]
        rw [hP]
        simp [coordinateVariablePolynomial, ambientLineCoordinatePolynomial, hji, hsymm,
          MvPolynomial.finSuccEquiv_apply, Polynomial.taylor_mul]

/--
The top-coefficient identity for the standard coordinate-line
restriction.  The left side extracts the `degreeOf i P` coefficient of the
univariate line restriction `z + t e_i`; the right side evaluates the
distinguished-variable top coefficient at the base point `z`.
-/
theorem coeff_lineRestriction_eq_eval_coordinateTopCoeffPolynomial
    (P : MvPolynomial (Fin m) F) (i : Fin m) (z : Fin m → F) :
    MvPolynomial.eval (fun _ : Fin 0 => 0)
      ((MvPolynomial.finSuccEquiv F 0
        (ambientLineRestrictionPolynomial
          (F := F) z (Pi.single i (1 : F)) P)).coeff (P.degreeOf i)) =
      MvPolynomial.eval z (coordinateTopCoeffPolynomial (F := F) P i) := by
  classical
  let q := coordinateVariablePolynomial (F := F) P i
  let zSub : {j : Fin m // j ≠ i} → F := fun j => z j
  have hpoly :=
    lineRestrictionPolynomial_eq_taylor_coordinateVariablePolynomial
      (F := F) P i z
  have hcoeff := congrArg (fun R : Polynomial F => R.coeff (P.degreeOf i)) hpoly
  have hdegree :
      (Polynomial.map (MvPolynomial.eval zSub) q).natDegree ≤ P.degreeOf i := by
    calc
      (Polynomial.map (MvPolynomial.eval zSub) q).natDegree ≤ q.natDegree :=
        Polynomial.natDegree_map_le
      _ = P.degreeOf i := coordinateVariablePolynomial_natDegree (F := F) P i
  have hcoeff' :
      MvPolynomial.eval (fun _ : Fin 0 => 0)
          ((MvPolynomial.finSuccEquiv F 0
            (ambientLineRestrictionPolynomial
              (F := F) z (Pi.single i (1 : F)) P)).coeff (P.degreeOf i)) =
        ((Polynomial.taylor (z i)) (Polynomial.map (MvPolynomial.eval zSub) q)).coeff
          (P.degreeOf i) := by
    simpa [q, zSub, Polynomial.coeff_map] using hcoeff
  rw [Polynomial.coeff_taylor_of_natDegree_le _ _ hdegree] at hcoeff'
  rw [hcoeff']
  simp [q, zSub, coordinateTopCoeffPolynomial, coordinateVariablePolynomial,
    Polynomial.coeff_map, MvPolynomial.eval_rename, Function.comp_def]

/--
The `CoordinateLineTopCoeffWitness` for `P`, coordinate `i` and degree `d`, given by the top
coefficient `coordinateTopCoeffPolynomial P i`.
-/
def coordinateLineTopCoeffWitness
    (P : MvPolynomial (Fin m) F) (i : Fin m) (d : ℕ) :
    CoordinateLineTopCoeffWitness (F := F) P i d where
  topCoeff := coordinateTopCoeffPolynomial (F := F) P i
  nonzero_of_degree_gt := coordinateTopCoeffPolynomial_nonzero_of_degree_gt
    (F := F) P i
  totalDegree_le := coordinateTopCoeffPolynomial_totalDegree_le (F := F) P i
  lowDegree_imp_zero := by
    intro hgt z hline
    classical
    have hdeg :
        (MvPolynomial.finSuccEquiv F 0
          (ambientLineRestrictionPolynomial
            (F := F) z (Pi.single i (1 : F)) P)).natDegree ≤ d := by
      rw [MvPolynomial.natDegree_finSuccEquiv]
      exact
        (MvPolynomial.degreeOf_le_totalDegree
          (ambientLineRestrictionPolynomial
            (F := F) z (Pi.single i (1 : F)) P) 0).trans hline
    have hcoeff_zero :
        (MvPolynomial.finSuccEquiv F 0
          (ambientLineRestrictionPolynomial
            (F := F) z (Pi.single i (1 : F)) P)).coeff (P.degreeOf i) = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)
    have hcoeff_eval_zero :
        MvPolynomial.eval (fun _ : Fin 0 => 0)
          ((MvPolynomial.finSuccEquiv F 0
            (ambientLineRestrictionPolynomial
              (F := F) z (Pi.single i (1 : F)) P)).coeff (P.degreeOf i)) = 0 := by
      rw [hcoeff_zero]
      simp
    rw [coeff_lineRestriction_eq_eval_coordinateTopCoeffPolynomial
      (F := F) P i z] at hcoeff_eval_zero
    exact hcoeff_eval_zero

end

end
end PCP.MRLowDegree
