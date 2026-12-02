import PCP.BenSassonSudan.Basic
import Codes.ReedMuller.LDE

/-!
# Multivariate vanishing rectangles

Lemma 14 of the conference version of Ben-Sasson and Sudan: a polynomial `Q` of individual degree
at most `d` vanishes on the product rectangle `H^m` if and only if
`Q = ∑_i A_i · ∏_{h ∈ H} (X_i - h)` with every `A_i` of individual degree at most `d`
(`lemma14_vanishingRectangle_factorization`). The proof divides by the coordinate vanishing
polynomials one coordinate at a time. Division by `∏_{h ∈ H} (X_i - h)` leaves a remainder of
degree below `|H|` in coordinate `i`, and neither quotient nor remainder has larger degree than
the dividend in any coordinate. After all coordinates are processed, the remainder has degree
below `|H|` in every coordinate and vanishes on `H^m`, so it is zero. The file ends with the
pointwise identity used in the completeness proof of Lemma 13
(`lemma13_completeness_identity`).
-/

namespace PCP.BenSassonSudan
section

open scoped BigOperators
open MvPolynomial

noncomputable section

/-- Divide a multivariate polynomial by `X₀ - a`, retaining the original
coordinate indexing. -/
def firstRootQuotient {F : Type*} [Field F] {n : ℕ}
    (a : F) (p : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial (Fin (n + 1)) F :=
  (MvPolynomial.finSuccEquiv F n).symm
    ((MvPolynomial.finSuccEquiv F n p) /ₘ
      (Polynomial.X - Polynomial.C (MvPolynomial.C a)))

/-- Synthetic division in the first coordinate does not increase the degree
of any of the remaining coordinates.  The proof follows the coefficient
recurrence for division by `X - C a`; every quotient coefficient is a finite
sum of scalar multiples of an original coefficient. -/
theorem firstRootQuotient_degreeOf_succ_le
    {F : Type*} [Field F] {n : ℕ}
    (a : F) (p : MvPolynomial (Fin (n + 1)) F)
    (j : Fin n) :
    MvPolynomial.degreeOf j.succ (firstRootQuotient a p) ≤
      MvPolynomial.degreeOf j.succ p := by
  let P := MvPolynomial.finSuccEquiv F n p
  let Q := P /ₘ (Polynomial.X - Polynomial.C (MvPolynomial.C a))
  have hcoeff : ∀ k : ℕ, MvPolynomial.degreeOf j (Q.coeff k) ≤
      MvPolynomial.degreeOf j.succ p := by
    intro k
    rw [show Q = P /ₘ (Polynomial.X - Polynomial.C (MvPolynomial.C a)) by rfl]
    rw [Polynomial.coeff_divByMonic_X_sub_C]
    refine (MvPolynomial.degreeOf_sum_le j _ _).trans ?_
    apply Finset.sup_le
    intro i hi
    have hmul := MvPolynomial.degreeOf_mul_le j
      ((MvPolynomial.C a) ^ (i - (k + 1))) (P.coeff i)
    have hcoeffP := MvPolynomial.degreeOf_coeff_finSuccEquiv p j i
    have hmul' : MvPolynomial.degreeOf j
        ((MvPolynomial.C a) ^ (i - (k + 1)) * P.coeff i) ≤
        MvPolynomial.degreeOf j (P.coeff i) := by
      rw [← MvPolynomial.C_pow] at hmul
      rw [← MvPolynomial.C_pow]
      simpa only [MvPolynomial.degreeOf_C, zero_add] using hmul
    exact hmul'.trans (by simpa [P] using hcoeffP)
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  have hmcoeff : ((firstRootQuotient a p)).coeff (m) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  have hmcoeff' :
      ((Q.coeff (m 0))).coeff (m.tail) ≠ 0 := by
    have hQ : Q = MvPolynomial.finSuccEquiv F n (firstRootQuotient a p) := by
      simp [Q, P, firstRootQuotient]
    rw [hQ]
    rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    simpa [firstRootQuotient, Finsupp.cons_tail] using hmcoeff
  have htail :
      m.tail j ≤ MvPolynomial.degreeOf j (Q.coeff (m 0)) := by
    rw [MvPolynomial.degreeOf_eq_sup]
    apply Finset.le_sup (s := (Q.coeff (m 0)).support) (f := fun m => m j)
    exact MvPolynomial.mem_support_iff.mpr hmcoeff'
  have hbound := htail.trans (hcoeff (m 0))
  simpa [Finsupp.tail_apply] using hbound

theorem firstRootQuotient_degreeOf_zero_le
    {F : Type*} [Field F] {n : ℕ}
    (a : F) (p : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial.degreeOf (0 : Fin (n + 1)) (firstRootQuotient a p) ≤
      MvPolynomial.degreeOf 0 p := by
  rw [← MvPolynomial.natDegree_finSuccEquiv
    (f := firstRootQuotient a p)]
  rw [← MvPolynomial.natDegree_finSuccEquiv (f := p)]
  simpa only [firstRootQuotient, AlgEquiv.apply_symm_apply] using
    (Polynomial.natDegree_le_natDegree
      (Polynomial.degree_divByMonic_le
        (MvPolynomial.finSuccEquiv F n p)
        (Polynomial.X - Polynomial.C (MvPolynomial.C a))))

theorem firstRootQuotient_degreeOf_le
    {F : Type*} [Field F] {n : ℕ}
    (a : F) (p : MvPolynomial (Fin (n + 1)) F)
    (k : Fin (n + 1)) :
    MvPolynomial.degreeOf k (firstRootQuotient a p) ≤
      MvPolynomial.degreeOf k p := by
  refine Fin.cases ?_ (fun j => ?_) k
  · exact firstRootQuotient_degreeOf_zero_le a p
  · exact firstRootQuotient_degreeOf_succ_le a p j

/-- The first-coordinate root factor. -/
def firstRootFactor {F : Type*} [Field F] {n : ℕ} (a : F) :
    MvPolynomial (Fin (n + 1)) F :=
  MvPolynomial.X 0 - MvPolynomial.C a

theorem firstRootFactor_degreeOf_zero_le_one
    {F : Type*} [Field F] {n : ℕ} (a : F) :
    MvPolynomial.degreeOf (0 : Fin (n + 1)) (firstRootFactor a) ≤ 1 := by
  have h := MvPolynomial.degreeOf_sub_le (0 : Fin (n + 1))
    (MvPolynomial.X (0 : Fin (n + 1))) (MvPolynomial.C a)
  simpa [firstRootFactor, MvPolynomial.degreeOf_X] using h

/-- The remainder after division by the first-coordinate root factor. -/
def firstRootRemainder {F : Type*} [Field F] {n : ℕ}
    (a : F) (p : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial (Fin (n + 1)) F :=
  (MvPolynomial.finSuccEquiv F n).symm
    ((MvPolynomial.finSuccEquiv F n p) %ₘ
      (Polynomial.X - Polynomial.C (MvPolynomial.C a)))

theorem firstRootDivision_eq
    {F : Type*} [Field F] {n : ℕ}
    (a : F) (p : MvPolynomial (Fin (n + 1)) F) :
    firstRootRemainder a p + firstRootFactor a * firstRootQuotient a p = p := by
  apply (MvPolynomial.finSuccEquiv F n).injective
  simp only [firstRootRemainder, firstRootFactor, firstRootQuotient,
    AlgEquiv.apply_symm_apply, map_add, map_sub, map_mul,
    MvPolynomial.finSuccEquiv_X_zero]
  have hC : (MvPolynomial.finSuccEquiv F n) (MvPolynomial.C a) =
      Polynomial.C (MvPolynomial.C a) := by
    simpa using (MvPolynomial.finSuccEquiv F n).commutes a
  rw [hC]
  rw [Polynomial.modByMonic_add_div]

theorem firstRootFactor_degreeOf_succ_le_zero
    {F : Type*} [Field F] {n : ℕ}
    (a : F) (j : Fin n) :
    MvPolynomial.degreeOf j.succ (firstRootFactor a) ≤ 0 := by
  have h := MvPolynomial.degreeOf_sub_le j.succ
    (MvPolynomial.X (0 : Fin (n + 1))) (MvPolynomial.C a)
  simpa [firstRootFactor, MvPolynomial.degreeOf_X] using h

theorem firstRootRemainder_degreeOf_succ_le
    {F : Type*} [Field F] {n : ℕ}
    (a : F) (p : MvPolynomial (Fin (n + 1)) F) (j : Fin n) :
    MvPolynomial.degreeOf j.succ (firstRootRemainder a p) ≤
      MvPolynomial.degreeOf j.succ p := by
  have hR : firstRootRemainder a p =
      p - firstRootFactor a * firstRootQuotient a p :=
    (eq_sub_iff_add_eq).2 (firstRootDivision_eq a p)
  rw [hR]
  refine (MvPolynomial.degreeOf_sub_le j.succ _ _).trans (max_le le_rfl ?_)
  have hmul := MvPolynomial.degreeOf_mul_le j.succ
    (firstRootFactor a) (firstRootQuotient a p)
  have hfactor := firstRootFactor_degreeOf_succ_le_zero a j
  have hquot := firstRootQuotient_degreeOf_succ_le a p j
  exact hmul.trans ((Nat.add_le_add_right hfactor _).trans (by simpa using hquot))

theorem firstRootRemainder_degreeOf_zero_le
    {F : Type*} [Field F] {n : ℕ}
    (a : F) (p : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial.degreeOf (0 : Fin (n + 1)) (firstRootRemainder a p) ≤ 0 := by
  rw [← MvPolynomial.natDegree_finSuccEquiv]
  simp [firstRootRemainder, Polynomial.modByMonic_X_sub_C_eq_C_eval]

theorem firstRootRemainder_degreeOf_le
    {F : Type*} [Field F] {n : ℕ}
    (a : F) (p : MvPolynomial (Fin (n + 1)) F)
    (k : Fin (n + 1)) :
    MvPolynomial.degreeOf k (firstRootRemainder a p) ≤
      MvPolynomial.degreeOf k p := by
  refine Fin.cases ?_ (fun j => ?_) k
  · exact (firstRootRemainder_degreeOf_zero_le a p).trans (Nat.zero_le _)
  · exact firstRootRemainder_degreeOf_succ_le a p j

/-- The transposition of coordinates `0` and `i`, used to reduce division in coordinate `i` to
division in the first coordinate. -/
def coordinateSwap {n : ℕ} (i : Fin (n + 1)) :
    Fin (n + 1) ≃ Fin (n + 1) :=
  Equiv.swap 0 i

/-- The root factor `X_i - a` in coordinate `i`. -/
def coordinateRootFactor {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (a : F) :
    MvPolynomial (Fin (n + 1)) F :=
  MvPolynomial.X i - MvPolynomial.C a

/-- The quotient of `p` by `X_i - a`, computed by swapping coordinates `0` and `i` and dividing in
the first coordinate. -/
def coordinateRootQuotient {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (a : F) (p : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial (Fin (n + 1)) F :=
  MvPolynomial.rename (coordinateSwap i).symm
    (firstRootQuotient a (MvPolynomial.rename (coordinateSwap i) p))

/-- The remainder of `p` after division by `X_i - a` (see `coordinateRootQuotient`). -/
def coordinateRootRemainder {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (a : F) (p : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial (Fin (n + 1)) F :=
  MvPolynomial.rename (coordinateSwap i).symm
    (firstRootRemainder a (MvPolynomial.rename (coordinateSwap i) p))

theorem coordinateRootDivision_eq
    {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (a : F) (p : MvPolynomial (Fin (n + 1)) F) :
    coordinateRootRemainder i a p + coordinateRootFactor i a *
        coordinateRootQuotient i a p = p := by
  let e := coordinateSwap i
  apply (MvPolynomial.rename_injective e e.injective)
  simp only [coordinateRootRemainder, coordinateRootFactor,
    coordinateRootQuotient, map_add, map_sub, map_mul, rename_X,
    rename_C, MvPolynomial.rename_rename]
  have hswap : coordinateSwap i i = 0 := by
    change Equiv.swap 0 i i = 0
    exact Equiv.swap_apply_right 0 i
  simpa [e, hswap, firstRootFactor] using
    firstRootDivision_eq a (MvPolynomial.rename e p)

theorem coordinateRootQuotient_degreeOf_le
    {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (a : F) (p : MvPolynomial (Fin (n + 1)) F)
    (j : Fin (n + 1)) :
    MvPolynomial.degreeOf j (coordinateRootQuotient i a p) ≤
      MvPolynomial.degreeOf j p := by
  let e := coordinateSwap i
  calc
    MvPolynomial.degreeOf j (coordinateRootQuotient i a p) =
        MvPolynomial.degreeOf (e j)
          (firstRootQuotient a (MvPolynomial.rename e p)) := by
      simpa [coordinateRootQuotient, e] using
        (MvPolynomial.degreeOf_rename_of_injective e.symm.injective (e j))
    _ ≤ MvPolynomial.degreeOf (e j) (MvPolynomial.rename e p) :=
      firstRootQuotient_degreeOf_le a (MvPolynomial.rename e p) (e j)
    _ = MvPolynomial.degreeOf j p := by
      simpa [e] using
        (MvPolynomial.degreeOf_rename_of_injective e.injective j (p := p))

theorem coordinateRootRemainder_degreeOf_le
    {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (a : F) (p : MvPolynomial (Fin (n + 1)) F)
    (j : Fin (n + 1)) :
    MvPolynomial.degreeOf j (coordinateRootRemainder i a p) ≤
      MvPolynomial.degreeOf j p := by
  let e := coordinateSwap i
  calc
    MvPolynomial.degreeOf j (coordinateRootRemainder i a p) =
        MvPolynomial.degreeOf (e j)
          (firstRootRemainder a (MvPolynomial.rename e p)) := by
      simpa [coordinateRootRemainder, e] using
        (MvPolynomial.degreeOf_rename_of_injective e.symm.injective (e j))
    _ ≤ MvPolynomial.degreeOf (e j) (MvPolynomial.rename e p) :=
      firstRootRemainder_degreeOf_le a (MvPolynomial.rename e p) (e j)
    _ = MvPolynomial.degreeOf j p := by
      simpa [e] using
        (MvPolynomial.degreeOf_rename_of_injective e.injective j (p := p))

theorem coordinateRootRemainder_eval_eq_of_eq
    {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (a : F) (p : MvPolynomial (Fin (n + 1)) F)
    (x : Fin (n + 1) → F) (hxi : x i = a) :
    MvPolynomial.eval x (coordinateRootRemainder i a p) =
      MvPolynomial.eval x p := by
  have hdiv := coordinateRootDivision_eq i a p
  have heval := congrArg (MvPolynomial.eval x) hdiv
  simpa [coordinateRootFactor, MvPolynomial.eval_add,
    MvPolynomial.eval_sub, MvPolynomial.eval_mul, hxi] using heval

/-- The product of the first-coordinate root factors. -/
def firstVanishingPolynomial {F : Type*} [Field F] {n : ℕ}
    (H : Finset F) : MvPolynomial (Fin (n + 1)) F :=
  ∏ h ∈ H, firstRootFactor h

theorem firstVanishingPolynomial_degreeOf_zero_eq
    {F : Type*} [Field F] {n : ℕ} (H : Finset F) :
    MvPolynomial.degreeOf (0 : Fin (n + 1)) (firstVanishingPolynomial H) = H.card := by
  rw [← MvPolynomial.natDegree_finSuccEquiv]
  simp only [firstVanishingPolynomial, map_prod, firstRootFactor,
    MvPolynomial.finSuccEquiv_X_zero, map_sub]
  have hC (x : F) : (MvPolynomial.finSuccEquiv F n) (MvPolynomial.C x) =
      Polynomial.C (MvPolynomial.C x) := by
    simpa using (MvPolynomial.finSuccEquiv F n).commutes x
  rw [Polynomial.natDegree_prod]
  · simp [hC]
  · intro x hx
    rw [hC]
    exact Polynomial.X_sub_C_ne_zero _

theorem firstVanishingPolynomial_degreeOf_succ_le_zero
    {F : Type*} [Field F] {n : ℕ} (H : Finset F) (j : Fin n) :
    MvPolynomial.degreeOf j.succ (firstVanishingPolynomial H) ≤ 0 := by
  refine (MvPolynomial.degreeOf_prod_le j.succ H (fun h => firstRootFactor h)).trans ?_
  have hsum : (∑ h ∈ H,
      MvPolynomial.degreeOf j.succ (firstRootFactor h)) = 0 := by
    apply Finset.sum_eq_zero
    intro h hh
    exact Nat.eq_zero_of_le_zero (firstRootFactor_degreeOf_succ_le_zero h j)
  exact hsum.le

theorem firstVanishingPolynomial_finSucc_monic
    {F : Type*} [Field F] {n : ℕ} (H : Finset F) :
    (MvPolynomial.finSuccEquiv F n (firstVanishingPolynomial H)).Monic := by
  rw [firstVanishingPolynomial]
  simp only [map_prod, firstRootFactor, MvPolynomial.finSuccEquiv_X_zero,
    map_sub]
  have hC (x : F) : (MvPolynomial.finSuccEquiv F n) (MvPolynomial.C x) =
      Polynomial.C (MvPolynomial.C x) := by
    simpa using (MvPolynomial.finSuccEquiv F n).commutes x
  simp_rw [hC]
  exact Polynomial.monic_prod_of_monic H
    (fun h : F => Polynomial.X - Polynomial.C (MvPolynomial.C h))
    (fun h _ => Polynomial.monic_X_sub_C _)

theorem firstVanishingPolynomial_remainder_degreeOf_zero_le_of_division
    {F : Type*} [Field F] {n : ℕ} (H : Finset F)
    (p q r : MvPolynomial (Fin (n + 1)) F)
    (hdiv : p = firstVanishingPolynomial H * q + r)
    (hr : r = 0 ∨ MvPolynomial.degreeOf (0 : Fin (n + 1)) r < H.card) :
    MvPolynomial.degreeOf (0 : Fin (n + 1)) r ≤
      MvPolynomial.degreeOf 0 p := by
  by_cases hrzero : r = 0
  · simp [hrzero]
  have hg :
      (MvPolynomial.finSuccEquiv F n (firstVanishingPolynomial H)).Monic :=
    firstVanishingPolynomial_finSucc_monic H
  have hdegG :
      (MvPolynomial.finSuccEquiv F n (firstVanishingPolynomial H)).degree =
        (H.card : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hg.ne_zero,
      MvPolynomial.natDegree_finSuccEquiv,
      firstVanishingPolynomial_degreeOf_zero_eq]
  have hdegR :
      (MvPolynomial.finSuccEquiv F n r).degree <
        (MvPolynomial.finSuccEquiv F n (firstVanishingPolynomial H)).degree := by
    rw [MvPolynomial.degree_finSuccEquiv hrzero, hdegG]
    exact_mod_cast hr.resolve_left hrzero
  have hmap :
      MvPolynomial.finSuccEquiv F n p =
        MvPolynomial.finSuccEquiv F n (firstVanishingPolynomial H) *
            MvPolynomial.finSuccEquiv F n q +
          MvPolynomial.finSuccEquiv F n r := by
    simpa only [map_add, map_mul] using
      congrArg (MvPolynomial.finSuccEquiv F n) hdiv
  have hunique := Polynomial.div_modByMonic_unique
    (f := MvPolynomial.finSuccEquiv F n p)
    (g := MvPolynomial.finSuccEquiv F n (firstVanishingPolynomial H))
    (MvPolynomial.finSuccEquiv F n q)
    (MvPolynomial.finSuccEquiv F n r) hg ⟨by
      simpa [add_comm, add_left_comm, add_assoc] using hmap.symm, hdegR⟩
  have hmod :
      MvPolynomial.finSuccEquiv F n p %ₘ
          MvPolynomial.finSuccEquiv F n (firstVanishingPolynomial H) =
        MvPolynomial.finSuccEquiv F n r := hunique.2
  have hnat :
      (MvPolynomial.finSuccEquiv F n r).natDegree ≤
        (MvPolynomial.finSuccEquiv F n p).natDegree := by
    rw [← hmod]
    exact Polynomial.natDegree_le_natDegree
      (Polynomial.degree_modByMonic_le_left)
  simpa only [MvPolynomial.natDegree_finSuccEquiv] using hnat

/-- Division by `∏_{h ∈ H} (X_0 - h)`: `p = (∏_{h ∈ H} (X_0 - h)) q + r` with `r = 0` or
`deg_{X_0} r < |H|`, where neither `q` nor `r` has larger degree than `p` in any coordinate. -/
theorem exists_firstVanishingDivision
    {F : Type*} [Field F] {n : ℕ} (H : Finset F)
    (p : MvPolynomial (Fin (n + 1)) F) :
    ∃ q r,
      p = firstVanishingPolynomial H * q + r ∧
      (r = 0 ∨ MvPolynomial.degreeOf (0 : Fin (n + 1)) r < H.card) ∧
      (∀ j, MvPolynomial.degreeOf j q ≤ MvPolynomial.degreeOf j p) ∧
      (∀ j, MvPolynomial.degreeOf j r ≤ MvPolynomial.degreeOf j p) := by
  classical
  induction H using Finset.induction_on generalizing p with
  | empty =>
      refine ⟨p, 0, ?_, Or.inl rfl, ?_, ?_⟩
      · simp [firstVanishingPolynomial]
      · intro j
        exact le_rfl
      · intro j
        simp
  | @insert a S ha ih =>
      obtain ⟨qS, rS, hS, hSweak, hqS, hrS⟩ :=
        ih (firstRootQuotient a p)
      have hdivision :
          p = firstVanishingPolynomial (insert a S) * qS +
              (firstRootRemainder a p + firstRootFactor a * rS) := by
        calc
          p = firstRootRemainder a p +
              firstRootFactor a * firstRootQuotient a p :=
            (firstRootDivision_eq a p).symm
          _ = firstVanishingPolynomial (insert a S) * qS +
              (firstRootRemainder a p + firstRootFactor a * rS) := by
            rw [hS]
            simp [firstVanishingPolynomial, ha]
            ring
      have hweak :
          firstRootRemainder a p + firstRootFactor a * rS = 0 ∨
            MvPolynomial.degreeOf (0 : Fin (n + 1))
                (firstRootRemainder a p + firstRootFactor a * rS) <
              (insert a S).card := by
        by_cases hrzero : rS = 0
        · right
          have hrem := firstRootRemainder_degreeOf_zero_le a p
          have hcard : 0 < (insert a S).card := by simp [ha]
          simpa [hrzero] using hrem.trans_lt hcard
        · right
          have hSdeg := hSweak.resolve_left hrzero
          have hprod :
              MvPolynomial.degreeOf (0 : Fin (n + 1))
                  (firstRootFactor a * rS) ≤ S.card := by
            calc
              MvPolynomial.degreeOf (0 : Fin (n + 1))
                  (firstRootFactor a * rS) ≤
                  MvPolynomial.degreeOf (0 : Fin (n + 1)) (firstRootFactor a) +
                    MvPolynomial.degreeOf (0 : Fin (n + 1)) rS :=
                MvPolynomial.degreeOf_mul_le _ _ _
              _ ≤ 1 + MvPolynomial.degreeOf (0 : Fin (n + 1)) rS :=
                Nat.add_le_add_right (firstRootFactor_degreeOf_zero_le_one a) _
              _ ≤ S.card := by
                rw [Nat.add_comm]
                exact Nat.succ_le_of_lt hSdeg
          have hsum :
              MvPolynomial.degreeOf (0 : Fin (n + 1))
                  (firstRootRemainder a p + firstRootFactor a * rS) ≤ S.card :=
            (MvPolynomial.degreeOf_add_le _ _ _).trans
              (max_le
                ((firstRootRemainder_degreeOf_zero_le a p).trans
                  (Nat.zero_le _)) hprod)
          exact hsum.trans_lt (by simp [ha])
      refine ⟨qS, firstRootRemainder a p + firstRootFactor a * rS,
        hdivision, hweak, ?_, ?_⟩
      · intro j
        exact (hqS j).trans (firstRootQuotient_degreeOf_le a p j)
      · intro j
        have hbound :=
          firstVanishingPolynomial_remainder_degreeOf_zero_le_of_division
            (insert a S) p qS
            (firstRootRemainder a p + firstRootFactor a * rS)
            hdivision hweak
        refine Fin.cases hbound (fun k => ?_) j
        have hrem := firstRootRemainder_degreeOf_le a p k.succ
        have hprod :
            MvPolynomial.degreeOf k.succ (firstRootFactor a * rS) ≤
              MvPolynomial.degreeOf k.succ p := by
          have hmul := MvPolynomial.degreeOf_mul_le k.succ
            (firstRootFactor a) rS
          have hfactor := firstRootFactor_degreeOf_succ_le_zero a k
          have hrS' := (hrS k.succ).trans
            (firstRootQuotient_degreeOf_succ_le a p k)
          exact hmul.trans
            ((Nat.add_le_add_right hfactor _).trans (by simpa using hrS'))
        exact (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le hrem hprod)

/-- A quotient chosen by `exists_firstVanishingDivision`. -/
noncomputable def firstVanishingQuotient
    {F : Type*} [Field F] {n : ℕ} (H : Finset F)
    (p : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial (Fin (n + 1)) F :=
  Classical.choose (exists_firstVanishingDivision H p)

/-- The remainder chosen by `exists_firstVanishingDivision`. -/
noncomputable def firstVanishingRemainder
    {F : Type*} [Field F] {n : ℕ} (H : Finset F)
    (p : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial (Fin (n + 1)) F :=
  Classical.choose (Classical.choose_spec (exists_firstVanishingDivision H p))

theorem firstVanishingDivision_spec
    {F : Type*} [Field F] {n : ℕ} (H : Finset F)
    (p : MvPolynomial (Fin (n + 1)) F) :
    p = firstVanishingPolynomial H * firstVanishingQuotient H p +
        firstVanishingRemainder H p ∧
      (firstVanishingRemainder H p = 0 ∨
        MvPolynomial.degreeOf (0 : Fin (n + 1))
            (firstVanishingRemainder H p) < H.card) ∧
      (∀ j, MvPolynomial.degreeOf j (firstVanishingQuotient H p) ≤
        MvPolynomial.degreeOf j p) ∧
      (∀ j, MvPolynomial.degreeOf j (firstVanishingRemainder H p) ≤
        MvPolynomial.degreeOf j p) := by
  exact Classical.choose_spec
    (Classical.choose_spec (exists_firstVanishingDivision H p))

/-- The vanishing polynomial `∏_{h ∈ H} (X_i - h)` of `H` in coordinate `i`. -/
def coordinateVanishingPolynomial {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (H : Finset F) :
    MvPolynomial (Fin (n + 1)) F :=
  ∏ h ∈ H, coordinateRootFactor i h

/-- The quotient of `p` by `coordinateVanishingPolynomial i H`, obtained from
`firstVanishingQuotient` by swapping coordinates `0` and `i`. -/
noncomputable def coordinateVanishingQuotient
    {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (H : Finset F)
    (p : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial (Fin (n + 1)) F :=
  MvPolynomial.rename (coordinateSwap i).symm
    (firstVanishingQuotient H (MvPolynomial.rename (coordinateSwap i) p))

/-- The remainder of `p` after division by `coordinateVanishingPolynomial i H`. -/
noncomputable def coordinateVanishingRemainder
    {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (H : Finset F)
    (p : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial (Fin (n + 1)) F :=
  MvPolynomial.rename (coordinateSwap i).symm
    (firstVanishingRemainder H (MvPolynomial.rename (coordinateSwap i) p))

theorem coordinateVanishingDivision_eq
    {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (H : Finset F)
    (p : MvPolynomial (Fin (n + 1)) F) :
    p = coordinateVanishingPolynomial i H * coordinateVanishingQuotient i H p +
        coordinateVanishingRemainder i H p := by
  let e := coordinateSwap i
  apply (MvPolynomial.rename_injective e e.injective)
  simp only [coordinateVanishingPolynomial, coordinateVanishingQuotient,
    coordinateVanishingRemainder, map_add, map_mul, map_prod,
    MvPolynomial.rename_rename]
  have hswap : coordinateSwap i i = 0 := by
    change Equiv.swap 0 i i = 0
    exact Equiv.swap_apply_right 0 i
  simpa [e, hswap, coordinateRootFactor, firstVanishingPolynomial,
    firstRootFactor] using
    (firstVanishingDivision_spec H (MvPolynomial.rename e p)).1

theorem coordinateVanishingQuotient_degreeOf_le
    {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (H : Finset F)
    (p : MvPolynomial (Fin (n + 1)) F) (j : Fin (n + 1)) :
    MvPolynomial.degreeOf j (coordinateVanishingQuotient i H p) ≤
      MvPolynomial.degreeOf j p := by
  let e := coordinateSwap i
  calc
    MvPolynomial.degreeOf j (coordinateVanishingQuotient i H p) =
        MvPolynomial.degreeOf (e j)
          (firstVanishingQuotient H (MvPolynomial.rename e p)) := by
      simpa [coordinateVanishingQuotient, e] using
        (MvPolynomial.degreeOf_rename_of_injective e.symm.injective (e j))
    _ ≤ MvPolynomial.degreeOf (e j) (MvPolynomial.rename e p) :=
      (firstVanishingDivision_spec H (MvPolynomial.rename e p)).2.2.1 (e j)
    _ = MvPolynomial.degreeOf j p := by
      simpa [e] using
        (MvPolynomial.degreeOf_rename_of_injective e.injective j (p := p))

theorem coordinateVanishingRemainder_degreeOf_le
    {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (H : Finset F)
    (p : MvPolynomial (Fin (n + 1)) F) (j : Fin (n + 1)) :
    MvPolynomial.degreeOf j (coordinateVanishingRemainder i H p) ≤
      MvPolynomial.degreeOf j p := by
  let e := coordinateSwap i
  calc
    MvPolynomial.degreeOf j (coordinateVanishingRemainder i H p) =
        MvPolynomial.degreeOf (e j)
          (firstVanishingRemainder H (MvPolynomial.rename e p)) := by
      simpa [coordinateVanishingRemainder, e] using
        (MvPolynomial.degreeOf_rename_of_injective e.symm.injective (e j))
    _ ≤ MvPolynomial.degreeOf (e j) (MvPolynomial.rename e p) :=
      (firstVanishingDivision_spec H (MvPolynomial.rename e p)).2.2.2 (e j)
    _ = MvPolynomial.degreeOf j p := by
      simpa [e] using
        (MvPolynomial.degreeOf_rename_of_injective e.injective j (p := p))

theorem coordinateVanishingRemainder_degreeOf_i_lt_or_eq_zero
    {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (H : Finset F)
    (p : MvPolynomial (Fin (n + 1)) F) :
    coordinateVanishingRemainder i H p = 0 ∨
      MvPolynomial.degreeOf i (coordinateVanishingRemainder i H p) < H.card := by
  let e := coordinateSwap i
  have hswap : coordinateSwap i i = 0 := by
    change Equiv.swap 0 i i = 0
    exact Equiv.swap_apply_right 0 i
  rcases (firstVanishingDivision_spec H (MvPolynomial.rename e p)).2.1 with hzero | hdeg
  · left
    rw [coordinateVanishingRemainder, hzero, map_zero]
  · right
    have htransport :
        MvPolynomial.degreeOf i
            (MvPolynomial.rename e.symm
              (firstVanishingRemainder H (MvPolynomial.rename e p))) =
          MvPolynomial.degreeOf (e i)
            (firstVanishingRemainder H (MvPolynomial.rename e p)) := by
      simpa using
        (MvPolynomial.degreeOf_rename_of_injective e.symm.injective (e i)
          (p := firstVanishingRemainder H (MvPolynomial.rename e p)))
    rw [coordinateVanishingRemainder, htransport, hswap]
    exact hdeg

theorem coordinateVanishingPolynomial_eval_eq_zero_of_mem
    {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (H : Finset F) (x : Fin (n + 1) → F)
    (hxi : x i ∈ H) :
    MvPolynomial.eval x (coordinateVanishingPolynomial i H) = 0 := by
  rw [coordinateVanishingPolynomial]
  simp only [MvPolynomial.eval_prod]
  apply Finset.prod_eq_zero hxi
  simp [coordinateRootFactor]

theorem coordinateVanishingRemainder_eval_eq_of_mem
    {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (H : Finset F)
    (p : MvPolynomial (Fin (n + 1)) F) (x : Fin (n + 1) → F)
    (hxi : x i ∈ H) :
    MvPolynomial.eval x (coordinateVanishingRemainder i H p) =
      MvPolynomial.eval x p := by
  have hdiv := coordinateVanishingDivision_eq i H p
  have heval := congrArg (MvPolynomial.eval x) hdiv
  have hzero := coordinateVanishingPolynomial_eval_eq_zero_of_mem i H x hxi
  simpa [MvPolynomial.eval_add, MvPolynomial.eval_mul, hzero] using heval.symm

theorem coordinateVanishingRemainder_degreeOf_i_lt
    {F : Type*} [Field F] {n : ℕ}
    (i : Fin (n + 1)) (H : Finset F) (hH : H.Nonempty)
    (p : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial.degreeOf i (coordinateVanishingRemainder i H p) < H.card := by
  rcases coordinateVanishingRemainder_degreeOf_i_lt_or_eq_zero i H p with hzero | hdeg
  · rw [hzero, MvPolynomial.degreeOf_zero]
    exact Nat.zero_lt_of_lt (Finset.card_pos.mpr hH)
  · exact hdeg

/-- `residualAfter H p k`: the remainder left after dividing `p` successively by the coordinate
vanishing polynomials of coordinates `0, ..., k - 1`. -/
def residualAfter {F : Type*} [Field F] {n : ℕ}
    (H : Finset F) (p : MvPolynomial (Fin (n + 1)) F) :
    Fin (n + 2) → MvPolynomial (Fin (n + 1)) F :=
  fun k =>
    if hk : k.1 = 0 then p else
      coordinateVanishingRemainder
        ⟨k.1 - 1, by omega⟩ H
        (residualAfter H p ⟨k.1 - 1, by omega⟩)
termination_by k => k.1
decreasing_by omega

/-- The quotient produced at coordinate `i` of the successive division: the quotient of
`residualAfter H p i` by `coordinateVanishingPolynomial i H`. -/
def quotientAt {F : Type*} [Field F] {n : ℕ}
    (H : Finset F) (p : MvPolynomial (Fin (n + 1)) F)
    (i : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) F :=
  coordinateVanishingQuotient i H (residualAfter H p i.castSucc)

theorem residualAfter_succ
    {F : Type*} [Field F] {n : ℕ}
    (H : Finset F) (p : MvPolynomial (Fin (n + 1)) F)
    (i : Fin (n + 1)) :
    residualAfter H p i.succ =
      coordinateVanishingRemainder i H (residualAfter H p i.castSucc) := by
  cases i with
  | mk k hk =>
      rw [residualAfter.eq_1]
      simp only [Fin.val_succ, Nat.succ_sub_one]
      split
      · omega
      · rfl

theorem residualAfter_zero
    {F : Type*} [Field F] {n : ℕ}
    (H : Finset F) (p : MvPolynomial (Fin (n + 1)) F) :
    residualAfter H p (0 : Fin (n + 2)) = p := by
  rw [residualAfter.eq_1]
  simp only [Fin.val_zero]
  by_cases h : (0 : ℕ) = 0
  · simp
  · exact False.elim (h rfl)

theorem residualAfter_degreeOf_le
    {F : Type*} [Field F] {n : ℕ}
    (H : Finset F) (p : MvPolynomial (Fin (n + 1)) F)
    (k : Fin (n + 2)) (j : Fin (n + 1)) :
    MvPolynomial.degreeOf j (residualAfter H p k) ≤
      MvPolynomial.degreeOf j p := by
  induction k using Fin.induction with
  | zero =>
      rw [residualAfter_zero]
  | succ k ih =>
      rw [residualAfter_succ]
      exact (coordinateVanishingRemainder_degreeOf_le k H
        (residualAfter H p k.castSucc) j).trans ih

theorem residualAfter_degreeOf_lt_of_processed
    {F : Type*} [Field F] {n : ℕ}
    (H : Finset F) (hH : H.Nonempty)
    (p : MvPolynomial (Fin (n + 1)) F) (k : Fin (n + 2))
    (i : Fin (n + 1)) (hik : i.1 < k.1) :
    MvPolynomial.degreeOf i (residualAfter H p k) < H.card := by
  induction k using Fin.induction with
  | zero =>
      simp at hik
  | succ k ih =>
      rw [residualAfter_succ]
      have hik' : i.1 < k.1 + 1 := by simpa using hik
      by_cases heq : i.1 = k.1
      · have hi : i = k := Fin.ext heq
        subst i
        exact coordinateVanishingRemainder_degreeOf_i_lt k H hH
          (residualAfter H p k.castSucc)
      · have hlt : i.1 < k.1 := by omega
        exact (coordinateVanishingRemainder_degreeOf_le k H
          (residualAfter H p k.castSucc) i).trans_lt (ih hlt)

/-- The `k`th term `(∏_{h ∈ H} (X_k - h)) · quotientAt H p k` of the successive division, and `0`
for `k > n`. -/
def divisionTermNat {F : Type*} [Field F] {n : ℕ}
    (H : Finset F) (p : MvPolynomial (Fin (n + 1)) F) (k : ℕ) :
    MvPolynomial (Fin (n + 1)) F :=
  if hk : k < n + 1 then
    coordinateVanishingPolynomial ⟨k, hk⟩ H *
      quotientAt H p ⟨k, hk⟩
  else 0

/-- The sum of the first `k` terms of the successive division. -/
def partialDivisionSum {F : Type*} [Field F] {n : ℕ}
    (H : Finset F) (p : MvPolynomial (Fin (n + 1)) F)
    (k : Fin (n + 2)) : MvPolynomial (Fin (n + 1)) F :=
  ∑ r ∈ Finset.range k.1, divisionTermNat H p r

theorem partialDivisionSum_succ
    {F : Type*} [Field F] {n : ℕ}
    (H : Finset F) (p : MvPolynomial (Fin (n + 1)) F)
    (i : Fin (n + 1)) :
    partialDivisionSum H p i.succ =
      partialDivisionSum H p i.castSucc +
        coordinateVanishingPolynomial i H * quotientAt H p i := by
  unfold partialDivisionSum
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [Finset.sum_range_succ]
  congr 1
  unfold divisionTermNat
  rw [dite_eq_left i.isLt]

theorem residualAfter_telescoping
    {F : Type*} [Field F] {n : ℕ}
    (H : Finset F) (p : MvPolynomial (Fin (n + 1)) F)
    (k : Fin (n + 2)) :
    p = partialDivisionSum H p k + residualAfter H p k := by
  induction k using Fin.induction with
  | zero =>
      rw [partialDivisionSum, residualAfter_zero]
      simp
  | succ k ih =>
      have hstep :
          residualAfter H p k.castSucc =
            coordinateVanishingPolynomial k H * quotientAt H p k +
              residualAfter H p k.succ := by
        rw [quotientAt, residualAfter_succ]
        exact coordinateVanishingDivision_eq k H
          (residualAfter H p k.castSucc)
      calc
        p = partialDivisionSum H p k.castSucc + residualAfter H p k.castSucc := ih
        _ = partialDivisionSum H p k.castSucc +
              (coordinateVanishingPolynomial k H * quotientAt H p k +
                residualAfter H p k.succ) := by rw [hstep]
        _ = partialDivisionSum H p k.succ + residualAfter H p k.succ := by
          rw [partialDivisionSum_succ]
          ring

theorem partialDivisionSum_last
    {F : Type*} [Field F] {n : ℕ}
    (H : Finset F) (p : MvPolynomial (Fin (n + 1)) F) :
    partialDivisionSum H p (Fin.last (n + 1)) =
      ∑ i : Fin (n + 1),
        coordinateVanishingPolynomial i H * quotientAt H p i := by
  unfold partialDivisionSum
  simp only [Fin.val_last]
  rw [← Fin.sum_univ_eq_sum_range (divisionTermNat H p) (n + 1)]
  refine Fintype.sum_congr _ _ ?_
  intro i
  unfold divisionTermNat
  rw [dite_eq_left]

theorem residualAfter_eval_eq_zero_of_grid
    {F : Type*} [Field F] {n : ℕ}
    (H : Finset F) (p : MvPolynomial (Fin (n + 1)) F)
    (hp : ∀ x : Fin (n + 1) → F,
      (∀ i, x i ∈ H) → MvPolynomial.eval x p = 0)
    (k : Fin (n + 2)) (x : Fin (n + 1) → F)
    (hx : ∀ i, x i ∈ H) :
    MvPolynomial.eval x (residualAfter H p k) = 0 := by
  induction k using Fin.induction with
  | zero =>
      rw [residualAfter_zero]
      exact hp x hx
  | succ k ih =>
      rw [residualAfter_succ]
      rw [coordinateVanishingRemainder_eval_eq_of_mem k H
        (residualAfter H p k.castSucc) x (hx k)]
      exact ih

theorem residualAfter_final_eq_zero_of_grid
    {F : Type*} [Field F] {n : ℕ}
    (H : Finset F) (hH : H.Nonempty)
    (p : MvPolynomial (Fin (n + 1)) F)
    (hp : ∀ x : Fin (n + 1) → F,
      (∀ i, x i ∈ H) → MvPolynomial.eval x p = 0) :
    residualAfter H p (Fin.last (n + 1)) = 0 := by
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset
    (residualAfter H p (Fin.last (n + 1)))
    (fun _ : Fin (n + 1) => H)
  · intro i
    apply residualAfter_degreeOf_lt_of_processed H hH p
      (Fin.last (n + 1)) i
    simpa using i.isLt
  · intro x hx
    exact residualAfter_eval_eq_zero_of_grid H p hp
      (Fin.last (n + 1)) x hx

theorem quotientAt_degreeOf_le
    {F : Type*} [Field F] {n : ℕ}
    (H : Finset F) (p : MvPolynomial (Fin (n + 1)) F)
    (i j : Fin (n + 1)) :
    MvPolynomial.degreeOf j (quotientAt H p i) ≤
      MvPolynomial.degreeOf j p := by
  exact (coordinateVanishingQuotient_degreeOf_le i H
    (residualAfter H p i.castSucc) j).trans
    (residualAfter_degreeOf_le H p i.castSucc j)

/-- Lemma 14 for `n + 1` variables, stated with `coordinateVanishingPolynomial`. -/
theorem lemma14_factorization_succ
    {F : Type*} [Field F] {n d : ℕ} (H : Finset F)
    (Q : MvPolynomial (Fin (n + 1)) F)
    (hdeg : ∀ i, MvPolynomial.degreeOf i Q ≤ d) :
    (∀ x : Fin (n + 1) → F, (∀ i, x i ∈ H) →
      MvPolynomial.eval x Q = 0) ↔
      ∃ A : Fin (n + 1) → MvPolynomial (Fin (n + 1)) F,
        (∀ i j, MvPolynomial.degreeOf j (A i) ≤ d) ∧
        Q = ∑ i, A i * coordinateVanishingPolynomial i H := by
  constructor
  · intro hQ
    by_cases hH : H.Nonempty
    · refine ⟨quotientAt H Q, ?_, ?_⟩
      · intro i j
        exact (quotientAt_degreeOf_le H Q i j).trans (hdeg j)
      · have htel := residualAfter_telescoping H Q (Fin.last (n + 1))
        rw [partialDivisionSum_last,
          residualAfter_final_eq_zero_of_grid H hH Q hQ, add_zero] at htel
        calc
          Q = ∑ i, coordinateVanishingPolynomial i H * quotientAt H Q i := htel
          _ = ∑ i, quotientAt H Q i * coordinateVanishingPolynomial i H := by
            refine Fintype.sum_congr _ _ ?_
            intro i
            rw [mul_comm]
    · have hHempty : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH
      let A : Fin (n + 1) → MvPolynomial (Fin (n + 1)) F :=
        Fin.cases Q (fun _ => 0)
      refine ⟨A, ?_, ?_⟩
      · intro i j
        refine Fin.cases (hdeg j) (fun _ => ?_) i
        simp [A]
      · simp [A, coordinateVanishingPolynomial, coordinateRootFactor,
          hHempty, Fin.sum_univ_succ]
  · rintro ⟨A, hA, hEq⟩ x hx
    rw [hEq]
    simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul]
    apply Finset.sum_eq_zero
    intro i hi
    rw [coordinateVanishingPolynomial_eval_eq_zero_of_mem i H x (hx i)]
    simp

/-- Lemma 14 of Ben-Sasson and Sudan: a polynomial `Q` of individual degree at most `d` vanishes
on `H^m` if and only if `Q = ∑_i A_i · ∏_{h ∈ H} (X_i - h)` for some `A_i` of individual degree at
most `d`. -/
theorem lemma14_vanishingRectangle_factorization
    {F : Type*} [Field F] {m d : ℕ} (H : Finset F)
    (Q : MvPolynomial (Fin m) F)
    (hdeg : ∀ i, MvPolynomial.degreeOf i Q ≤ d) :
    (∀ x : Fin m → F, (∀ i, x i ∈ H) →
      MvPolynomial.eval x Q = 0) ↔
      ∃ A : Fin m → MvPolynomial (Fin m) F,
        (∀ i j, MvPolynomial.degreeOf j (A i) ≤ d) ∧
        Q = ∑ i, A i * ∏ h ∈ H, (MvPolynomial.X i - MvPolynomial.C h) := by
  cases m with
  | zero =>
      constructor
      · intro hQ
        have hQzero : Q = 0 := by
          apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q
            (fun _ : Fin 0 => H)
          · intro i
            exact Fin.elim0 i
          · intro x hx
            exact hQ x hx
        refine ⟨(fun i => Fin.elim0 i), ?_, ?_⟩
        · intro i
          exact Fin.elim0 i
        · simp [hQzero]
      · rintro ⟨A, hA, hEq⟩ x hx
        have hQzero : Q = 0 := by simpa using hEq
        simp [hQzero]
  | succ n =>
      simpa [coordinateVanishingPolynomial, coordinateRootFactor] using
        (lemma14_factorization_succ H Q hdeg)

/-- The identity behind completeness in Lemma 13: if `Q` vanishes on `H^m`, there are `A_i` of
individual degree at most `d` with `Q(α) = ∑_i (∏_{h ∈ H} (α_i - h)) · A_i(α)` at every point
`α`. -/
theorem lemma13_completeness_identity
    {F : Type*} [Field F] {m d : ℕ} (H : Finset F)
    (Q : MvPolynomial (Fin m) F)
    (hdeg : ∀ i, MvPolynomial.degreeOf i Q ≤ d)
    (hvanish : ∀ x : Fin m → F, (∀ i, x i ∈ H) →
      MvPolynomial.eval x Q = 0) :
    ∃ A : Fin m → MvPolynomial (Fin m) F,
      (∀ i j, MvPolynomial.degreeOf j (A i) ≤ d) ∧
      (∀ α : Fin m → F,
        MvPolynomial.eval α Q =
          ∑ i, (∏ h ∈ H, (α i - h)) * MvPolynomial.eval α (A i)) := by
  obtain ⟨A, hA, hEq⟩ :=
    (lemma14_vanishingRectangle_factorization H Q hdeg).mp hvanish
  refine ⟨A, hA, ?_⟩
  intro α
  rw [hEq]
  simp only [MvPolynomial.eval_sum]
  refine Fintype.sum_congr _ _ ?_
  intro i
  simp [MvPolynomial.eval_mul, mul_comm]

end
end
end PCP.BenSassonSudan
