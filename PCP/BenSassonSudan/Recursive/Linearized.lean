import PCP.BenSassonSudan.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots

/-!
# Linearized subgroup vanishing polynomials

The algebraic part of Proposition 6.4 of Ben-Sasson–Sudan, *Simple PCPs with Poly-log Rate and
Query Complexity*. For a finite additive subgroup `L` of a field, the polynomial
`Z_L = ∏_{a ∈ L} (X - a)` (`additiveVanishingPolynomial`) is monic of degree `|L|` and vanishes
exactly on `L`. In characteristic two its evaluation map is additive
(`additiveVanishingPolynomial_eval_add`); this is the linearized polynomial used by the recursive
Reed–Solomon construction.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

open scoped BigOperators

/-- The vanishing polynomial `Z_L = ∏_{a ∈ L} (X - a)` of a finite additive subgroup `L`. -/
def additiveVanishingPolynomial {F : Type*} [Field F]
    (L : AddSubgroup F) [Fintype L] : Polynomial F :=
  ∏ a : L, (Polynomial.X - Polynomial.C (a : F))

@[simp]
theorem additiveVanishingPolynomial_monic {F : Type*} [Field F]
    (L : AddSubgroup F) [Fintype L] :
    (additiveVanishingPolynomial L).Monic := by
  classical
  unfold additiveVanishingPolynomial
  exact Polynomial.monic_prod_of_monic (Finset.univ : Finset L)
    (fun a : L => Polynomial.X - Polynomial.C (a : F))
    (fun a _ => Polynomial.monic_X_sub_C (a : F))

@[simp]
theorem additiveVanishingPolynomial_natDegree {F : Type*} [Field F]
    (L : AddSubgroup F) [Fintype L] :
    (additiveVanishingPolynomial L).natDegree = Fintype.card L := by
  simp [additiveVanishingPolynomial]

@[simp]
theorem additiveVanishingPolynomial_eval_mem {F : Type*} [Field F]
    (L : AddSubgroup F) [Fintype L] {a : F} (ha : a ∈ L) :
    (additiveVanishingPolynomial L).eval a = 0 := by
  classical
  simp only [additiveVanishingPolynomial, Polynomial.eval_prod]
  rw [Finset.prod_eq_zero_iff]
  exact ⟨⟨a, ha⟩, by simp⟩

theorem additiveVanishingPolynomial_eval_eq_zero_iff {F : Type*} [Field F]
    (L : AddSubgroup F) [Fintype L] (a : F) :
    (additiveVanishingPolynomial L).eval a = 0 ↔ a ∈ L := by
  constructor
  · intro ha
    simp only [additiveVanishingPolynomial, Polynomial.eval_prod] at ha
    obtain ⟨b, hb⟩ := Finset.prod_eq_zero_iff.mp ha
    have hba : a = (b : F) := by
      apply sub_eq_zero.mp
      simpa using hb
    rw [hba]
    exact b.property
  · exact additiveVanishingPolynomial_eval_mem L

/-- For `a ∈ L`, `Z_L(x + a) = Z_L(x)`: translation by `a` permutes the factors. -/
theorem additiveVanishingPolynomial_eval_add_mem {F : Type*} [Field F]
    (L : AddSubgroup F) [Fintype L]
    {a : F} (ha : a ∈ L) (x : F) :
    (additiveVanishingPolynomial L).eval (x + a) =
      (additiveVanishingPolynomial L).eval x := by
  classical
  let e : L ≃ L :=
    { toFun := fun b => ⟨b - a, L.sub_mem b.property ha⟩
      invFun := fun b => ⟨b + a, L.add_mem b.property ha⟩
      left_inv := by
        intro b
        apply Subtype.ext
        simp [sub_eq_add_neg, add_comm]
      right_inv := by
        intro b
        apply Subtype.ext
        simp [sub_eq_add_neg, add_assoc, add_comm] }
  simp only [additiveVanishingPolynomial, Polynomial.eval_prod]
  rw [Fintype.prod_equiv e]
  intro b
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  change (x + a) - (b : F) = x - ((b : F) - a)
  abel

/-- Proposition 6.4: in characteristic two, `Z_L(x + y) = Z_L(x) + Z_L(y)`. -/
theorem additiveVanishingPolynomial_eval_add {F : Type*} [Field F]
    [CharP F 2] (L : AddSubgroup F) [Fintype L] (x y : F) :
    (additiveVanishingPolynomial L).eval (x + y) =
      (additiveVanishingPolynomial L).eval x +
        (additiveVanishingPolynomial L).eval y := by
  classical
  let p : Polynomial F := additiveVanishingPolynomial L
  have hp : p.Monic := by
    dsimp [p]
    exact additiveVanishingPolynomial_monic L
  have hpdeg : 0 < p.degree := by
    rw [Polynomial.degree_eq_natDegree hp.ne_zero]
    rw [show p.natDegree = Fintype.card L by
      dsimp [p]
      simp]
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨0⟩)
  let r : Polynomial F :=
    p.comp (Polynomial.X + Polynomial.C x) - p + Polynomial.C (p.eval x)
  have hcomp_monic : (p.comp (Polynomial.X + Polynomial.C x)).Monic :=
    hp.comp_X_add_C x
  have hcomp_degree :
      (p.comp (Polynomial.X + Polynomial.C x)).degree = p.degree := by
    rw [Polynomial.degree_eq_natDegree hcomp_monic.ne_zero,
      Polynomial.degree_eq_natDegree hp.ne_zero, Polynomial.natDegree_comp]
    simp
  have hcomp_leadingCoeff :
      (p.comp (Polynomial.X + Polynomial.C x)).leadingCoeff = p.leadingCoeff := by
    simp [hcomp_monic.leadingCoeff, hp.leadingCoeff]
  have hbase_degree :
      (p.comp (Polynomial.X + Polynomial.C x) - p).degree < p.degree := by
    exact (Polynomial.degree_sub_lt_left hcomp_degree hcomp_monic.ne_zero
      hcomp_leadingCoeff).trans_eq hcomp_degree
  have hconstant_degree : (Polynomial.C (p.eval x)).degree < p.degree :=
    lt_of_le_of_lt Polynomial.degree_C_le hpdeg
  have hr_degree : r.degree < p.degree := by
    dsimp [r]
    exact (Polynomial.degree_add_le _ _).trans_lt
      (max_lt hbase_degree hconstant_degree)
  have hr_eval (a : L) : r.eval (a : F) = 0 := by
    have hshift : p.eval ((a : F) + x) = p.eval x := by
      simpa [add_comm] using
        (additiveVanishingPolynomial_eval_add_mem L a.property x)
    have hroot : p.eval (a : F) = 0 := by
      dsimp [p]
      exact additiveVanishingPolynomial_eval_mem L a.property
    simp [r, Polynomial.eval_add, Polynomial.eval_comp, CharTwo.sub_eq_add,
      hshift, hroot, CharTwo.add_self_eq_zero]
  have hrzero : r = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (ι := L)
      (f := fun a : L => (a : F)) r Subtype.val_injective ?_ ?_
    · exact hr_eval
    · by_cases hr : r = 0
      · simpa [hr] using (Fintype.card_pos_iff.mpr (show Nonempty L from ⟨0⟩))
      · have hnat : r.natDegree < p.natDegree :=
          (Polynomial.natDegree_lt_iff_degree_lt hr).mpr (by
            simpa [Polynomial.degree_eq_natDegree hp.ne_zero] using hr_degree)
        simpa [p] using hnat
  have heval := congrArg (fun s : Polynomial F => s.eval y) hrzero
  have heval' : p.eval (y + x) - p.eval y + p.eval x = 0 := by
    simpa [r, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_comp] using heval
  have hsum : (p.eval (y + x) + p.eval y) + p.eval x = 0 := by
    simpa [CharTwo.sub_eq_add, add_assoc] using heval'
  have hpair : p.eval (y + x) + p.eval y = p.eval x := by
    have h := (CharTwo.add_eq_iff_eq_add).mp hsum
    simpa using h
  have hadd : p.eval (y + x) = p.eval x + p.eval y :=
    (CharTwo.add_eq_iff_eq_add).mp hpair
  simpa [p, add_comm] using hadd

end

end
end PCP.BenSassonSudan
