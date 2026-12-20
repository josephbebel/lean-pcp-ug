import PCP.HPS.Baseline
import Mathlib.Data.List.GetD

/-!
# A canonical bit format for exact `QS_3` coefficient tables

The wire format is `1^n 0 1^s 0`, followed by two bits for each coefficient.
Within an equation row, coefficients are ordered as the constant, the linear
coefficients in variable order, then a dense `n` by `n` quadratic grid in
lexicographic `(i,j)` order.  Only cells with `i < j` can be nonzero; this
orientation is fixed by `squareFreeQuad` in `PCP.HPS.Baseline`.

This file defines the framing and the coefficient alphabet, the validated table
`CoefficientTable`, and its correspondence with exact `QSystem`s over `GF[3]`. The
polynomial-time writer and the NP verifier for this format are in `PCP.HPS.EncodedReduction`
and `PCP.HPS.EncodedNP`.
-/

namespace PCP.HPS.QuadEq

open PCP.HPS

/-- The canonical unary representation of a natural number. -/
def unaryBits (n : ℕ) : List Bool := List.replicate n true ++ [false]

theorem unaryBits_length (n : ℕ) : (unaryBits n).length = n + 1 := by
  simp [unaryBits]

/-- Read a unary number, returning the unconsumed suffix. -/
def readUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (readUnary rest).map fun (n, tail) => (n + 1, tail)

@[simp] theorem readUnary_unaryBits_append (n : ℕ) (tail : List Bool) :
    readUnary (unaryBits n ++ tail) = some (n, tail) := by
  induction n with
  | zero => simp [unaryBits, readUnary]
  | succ n ih =>
      change readUnary (true :: (unaryBits n ++ tail)) = _
      simp [readUnary, ih]

theorem readUnary_eq_some_iff (bits : List Bool) (n : ℕ) (tail : List Bool) :
    readUnary bits = some (n, tail) ↔ bits = unaryBits n ++ tail := by
  refine ⟨?_, fun h => h.symm ▸ readUnary_unaryBits_append n tail⟩
  intro h
  induction bits generalizing n with
  | nil => simp [readUnary] at h
  | cons bit bits ih =>
    cases bit
    · simp only [readUnary, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · cases hr : readUnary bits with
      | none => simp [readUnary, hr] at h
      | some result =>
        obtain ⟨k, rest⟩ := result
        simp only [readUnary, hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [ih k hr]
        rfl

/-- A coefficient in `GF[3]`, written in two bits.  `11` is reserved and
rejected by the decoder. -/
def coeffBits (a : ZMod 3) : List Bool :=
  if a.val = 0 then [false, false]
  else if a.val = 1 then [false, true]
  else [true, false]

/-- Decode one two-bit `GF[3]` coefficient; `11` is malformed. -/
def readCoeff : List Bool → Option (ZMod 3 × List Bool)
  | false :: false :: rest => some (0, rest)
  | false :: true :: rest => some (1, rest)
  | true :: false :: rest => some (2, rest)
  | _ => none

@[simp] theorem readCoeff_coeffBits (a : ZMod 3) :
    readCoeff (coeffBits a) = some (a, []) := by
  unfold coeffBits
  have ha : (a.val : ZMod 3) = a := ZMod.natCast_zmod_val a
  have hv : a.val < 3 := a.isLt
  interval_cases h : a.val <;>
    simp [readCoeff] <;> rw [← ZMod.natCast_zmod_val a, h] <;> norm_num

/-- Encode a finite coefficient sequence in row-major order. -/
def coeffsBits : List (ZMod 3) → List Bool
  | [] => []
  | a :: xs => coeffBits a ++ coeffsBits xs

/-- Decode all coefficient symbols.  An odd final bit or a reserved `11`
symbol is rejected. -/
def readCoeffs : List Bool → Option (List (ZMod 3))
  | [] => some []
  | false :: false :: rest => (readCoeffs rest).map (0 :: ·)
  | false :: true :: rest => (readCoeffs rest).map (1 :: ·)
  | true :: false :: rest => (readCoeffs rest).map (2 :: ·)
  | _ => none

@[simp] theorem readCoeffs_coeffsBits (xs : List (ZMod 3)) :
    readCoeffs (coeffsBits xs) = some xs := by
  induction xs with
  | nil => simp [coeffsBits, readCoeffs]
  | cons a xs ih =>
      have hv : a.val < 3 := a.isLt
      interval_cases h : a.val <;>
        simp [coeffsBits, coeffBits, readCoeffs, h, ih] <;>
        rw [← ZMod.natCast_zmod_val a, h] <;> norm_num

/-- The number of coefficients in one equation row, `1 + n + n^2`: the constant, all linear
terms, then a dense square quadratic block. -/
def qs3RowWidth (n : ℕ) : ℕ := 1 + n + n * n

/-- The flat index of the `(i,j)` cell in the quadratic grid of a row. -/
def qs3QuadraticOffset (n : ℕ) (i j : Fin n) : ℕ := 1 + n + (i : ℕ) * n + (j : ℕ)

theorem qs3QuadraticOffset_lt (n : ℕ) (i j : Fin n) :
    qs3QuadraticOffset n i j < qs3RowWidth n := by
  have hmul : (i.val + 1) * n ≤ n * n :=
    Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
  have hprod : i.val * n + n ≤ n * n := by
    simpa [Nat.add_mul] using hmul
  simp [qs3QuadraticOffset, qs3RowWidth]
  omega

/-- The coefficient at a flat input position, with zero as the out-of-range
default used only while validating malformed lengths. -/
def qs3Get (coefficients : List (ZMod 3)) (index : ℕ) : ZMod 3 :=
  coefficients.getD index 0

/-- Every diagonal and lower-triangle cell (`¬ i < j`) of every row's quadratic block is zero. -/
def qs3PaddingZero (n s : ℕ) (coefficients : List (ZMod 3)) : Prop :=
  ∀ (e : Fin s) (i j : Fin n), ¬ i < j →
    qs3Get coefficients (e.val * qs3RowWidth n + qs3QuadraticOffset n i j) = 0

/-- Every equation row has a nonzero linear or oriented (`i < j`) quadratic coefficient. -/
def qs3RowsNonconstant (n s : ℕ) (coefficients : List (ZMod 3)) : Prop :=
  ∀ e : Fin s,
    (∃ i : Fin n, qs3Get coefficients (e.val * qs3RowWidth n + 1 + i.val) ≠ 0) ∨
    ∃ i j : Fin n, i < j ∧
      qs3Get coefficients
        (e.val * qs3RowWidth n + qs3QuadraticOffset n i j) ≠ 0

instance instDecidableQS3PaddingZero (n s : ℕ) (coefficients : List (ZMod 3)) :
    Decidable (qs3PaddingZero n s coefficients) := by
  unfold qs3PaddingZero
  infer_instance

instance instDecidableQS3RowsNonconstant (n s : ℕ) (coefficients : List (ZMod 3)) :
    Decidable (qs3RowsNonconstant n s coefficients) := by
  unfold qs3RowsNonconstant
  infer_instance

/-- A validated `QS_3` coefficient table: `numEqs` rows of `qs3RowWidth numVars` coefficients
in `GF[3]`, stored row-major, with zero padding on the diagonal and lower triangle of each
quadratic block and with every row nonconstant. -/
structure CoefficientTable where
  numVars : ℕ
  numEqs : ℕ
  coefficients : List (ZMod 3)
  coefficient_count : coefficients.length =
    numEqs * qs3RowWidth numVars
  padding_zero : qs3PaddingZero numVars numEqs coefficients
  nonconstant_rows : qs3RowsNonconstant numVars numEqs coefficients
  deriving DecidableEq

/-- The canonical coefficient positions in one squarefree quadratic row.
Quadratic positions have the unique orientation `i < j`. -/
inductive QS3Slot (n : ℕ) where
  | constant
  | linear (i : Fin n)
  | quadratic (i j : Fin n) (ordered : i < j)
  deriving DecidableEq, Fintype

/-- Offset of a semantic coefficient within the explicit padded row. -/
def QS3Slot.flatOffset {n : ℕ} : QS3Slot n → ℕ
  | .constant => 0
  | .linear i => 1 + i.val
  | .quadratic i j _ => qs3QuadraticOffset n i j

theorem QS3Slot.flatOffset_lt {n : ℕ} (slot : QS3Slot n) :
    slot.flatOffset < qs3RowWidth n := by
  cases slot with
  | constant => simp [QS3Slot.flatOffset, qs3RowWidth]
  | linear i => simp [QS3Slot.flatOffset, qs3RowWidth]; omega
  | quadratic i j hij =>
    simpa [QS3Slot.flatOffset] using qs3QuadraticOffset_lt n i j

/-- The exponent vector represented by a coefficient position. -/
noncomputable def QS3Slot.exponent {n : ℕ} : QS3Slot n → (Fin n →₀ ℕ)
  | .constant => 0
  | .linear i => Finsupp.single i 1
  | .quadratic i j _ => Finsupp.single i 1 + Finsupp.single j 1

/-- The value contributed by one constant, linear, or oriented quadratic slot
at an assignment. This is the term computed by the encoded verifier's row
scan. -/
def QS3Slot.evalAt {n : ℕ} (a : Fin n → ZMod 3) : QS3Slot n → ZMod 3
  | .constant => 1
  | .linear i => a i
  | .quadratic i j _ => a i * a j

theorem QS3Slot.exponent_prod_evalAt {n : ℕ} (a : Fin n → ZMod 3)
    (slot : QS3Slot n) :
    slot.exponent.prod (fun i e => a i ^ e) = slot.evalAt a := by
  cases slot with
  | constant => simp [QS3Slot.exponent, QS3Slot.evalAt]
  | linear i => simp [QS3Slot.exponent, QS3Slot.evalAt, Finsupp.prod_single_index]
  | quadratic i j hij =>
    simp [QS3Slot.exponent, QS3Slot.evalAt, Finsupp.prod_add_index',
      Finsupp.prod_single_index, pow_add]

theorem QS3Slot.exponent_sum_le_two {n : ℕ} (slot : QS3Slot n) :
    (slot.exponent).sum (fun _ e => e) ≤ 2 := by
  cases slot with
  | constant => simp [QS3Slot.exponent]
  | linear i => simp [QS3Slot.exponent, Finsupp.sum_single_index]
  | quadratic i j hij =>
      simp [QS3Slot.exponent, Finsupp.sum_add_index', Finsupp.sum_single_index]

theorem QS3Slot.exponent_apply_le_one {n : ℕ} (slot : QS3Slot n) (i : Fin n) :
    slot.exponent i ≤ 1 := by
  cases slot with
  | constant => simp [QS3Slot.exponent]
  | linear j =>
      simp [QS3Slot.exponent, Finsupp.single_apply]
      split_ifs <;> omega
  | quadratic j k hjk =>
      simp [QS3Slot.exponent, Finsupp.single_apply]
      split_ifs <;> omega

theorem QS3Slot.exponent_sum_pos_of_ne_constant {n : ℕ} {slot : QS3Slot n}
    (h : slot ≠ .constant) : 1 ≤ (slot.exponent).sum (fun _ e => e) := by
  cases slot with
  | constant => contradiction
  | linear i => simp [QS3Slot.exponent, Finsupp.sum_single_index]
  | quadratic i j hij =>
      simp [QS3Slot.exponent, Finsupp.sum_add_index', Finsupp.sum_single_index]

theorem QS3Slot.exponent_injective {n : ℕ} :
    Function.Injective (QS3Slot.exponent : QS3Slot n → (Fin n →₀ ℕ)) := by
  intro a b hab
  have hsum := congrArg (fun m : Fin n →₀ ℕ => m.sum (fun _ e => e)) hab
  cases a with
  | constant =>
      cases b with
      | constant => rfl
      | linear j => simp [QS3Slot.exponent, Finsupp.sum_single_index] at hsum
      | quadratic j k hjk =>
          simp [QS3Slot.exponent, Finsupp.sum_add_index', Finsupp.sum_single_index] at hsum
  | linear i =>
      cases b with
      | constant => simp [QS3Slot.exponent, Finsupp.sum_single_index] at hsum
      | linear j =>
          have hsingle := (Finsupp.single_left_inj (by norm_num : (1 : ℕ) ≠ 0)).mp hab
          cases hsingle
          rfl
      | quadratic j k hjk =>
          simp [QS3Slot.exponent, Finsupp.sum_add_index', Finsupp.sum_single_index] at hsum
  | quadratic i j hij =>
      cases b with
      | constant => simp [QS3Slot.exponent, Finsupp.sum_add_index', Finsupp.sum_single_index] at hsum
      | linear k => simp [QS3Slot.exponent, Finsupp.sum_add_index', Finsupp.sum_single_index] at hsum
      | quadratic k l hkl =>
          have hleft :
              (Finsupp.single i 1 + Finsupp.single j 1).support = {i, j} := by
            rw [Finsupp.support_add_eq]
            · simp
            · simp [hij.ne]
          have hright :
              (Finsupp.single k 1 + Finsupp.single l 1).support = {k, l} := by
            rw [Finsupp.support_add_eq]
            · simp
            · simp [hkl.ne]
          have hsets : ({i, j} : Finset (Fin n)) = {k, l} := by
            have hsupp := congrArg Finsupp.support hab
            change (Finsupp.single i 1 + Finsupp.single j 1).support =
              (Finsupp.single k 1 + Finsupp.single l 1).support at hsupp
            rw [hleft, hright] at hsupp
            exact hsupp
          have hi : i = k ∨ i = l := by
            have := (Finset.ext_iff.mp hsets) i
            simpa using this
          rcases hi with hik | hil
          · have hj : j = k ∨ j = l := by
              have := (Finset.ext_iff.mp hsets) j
              simpa using this
            rcases hj with hjk' | hjl
            · exfalso
              subst k
              exact hij.ne hjk'.symm
            · subst k l
              rfl
          · have hj : j = k ∨ j = l := by
              have := (Finset.ext_iff.mp hsets) j
              simpa using this
            rcases hj with hjk' | hjl
            · exfalso
              subst i
              subst j
              omega
            · exfalso
              subst i
              subst j
              omega

/-- One exact equation row of a `QS_3` instance. -/
structure QS3CoefficientRow (n : ℕ) where
  coeff : QS3Slot n → ZMod 3
  nonconstant : ∃ slot, slot ≠ .constant ∧ coeff slot ≠ 0

namespace QS3CoefficientRow

variable {n : ℕ}

/-- Explicit serialized row order: constant, linear indices in increasing
order, then the full quadratic block in lexicographic `(i,j)` order.  The
diagonal and lower triangle are forced zero padding. -/
def toFlatCoefficients (row : QS3CoefficientRow n) : List (ZMod 3) :=
  [row.coeff .constant] ++
    (((List.finRange n).map fun i => row.coeff (.linear i)) ++
      ((List.finRange n).flatMap fun i =>
        (List.finRange n).map fun j =>
          if h : i < j then row.coeff (.quadratic i j h) else 0))

theorem toFlatCoefficients_length (row : QS3CoefficientRow n) :
    row.toFlatCoefficients.length = 1 + n + n * n := by
  simp [toFlatCoefficients, List.length_flatMap, List.length_finRange]
  omega

/-- Lookup in a concatenation of equally sized list segments using row-major
offsets. -/
theorem getD_flatMap_uniformSegments {α β : Type} (values : List α)
    (f : α → List β) (m : ℕ) (d : β)
    (hlen : ∀ a ∈ values, (f a).length = m)
    (a b : ℕ) (ha : a < values.length) (hb : b < m) :
    (values.flatMap f).getD (a * m + b) d = (f values[a]).getD b d := by
  induction values generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    cases a with
    | zero =>
      have hlenx : (f x).length = m := hlen x (by simp)
      rw [List.flatMap_cons]
      rw [List.getD_append _ _ _ _ (by rw [hlenx]; omega)]
      simp
    | succ a =>
      have hlenx : (f x).length = m := hlen x (by simp)
      have htail : a < xs.length := by simpa using ha
      rw [List.flatMap_cons]
      have hindex : (a + 1) * m + b - (f x).length = a * m + b := by
        rw [hlenx, Nat.succ_mul]
        omega
      rw [List.getD_append_right _ _ _ _ (by rw [hlenx, Nat.succ_mul]; omega)]
      rw [hindex]
      have := ih (by
        intro z hz
        exact hlen z (by simp [hz])) a htail
      simpa using this

theorem toFlatCoefficients_getD_constant (row : QS3CoefficientRow n) :
    row.toFlatCoefficients.getD 0 0 = row.coeff .constant := by
  simp [toFlatCoefficients]

theorem toFlatCoefficients_getD_linear (row : QS3CoefficientRow n) (i : Fin n) :
    row.toFlatCoefficients.getD (1 + i.val) 0 = row.coeff (.linear i) := by
  unfold toFlatCoefficients
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_singleton]
  have hindex : 1 + i.val - 1 = i.val := by omega
  rw [hindex]
  rw [List.getD_append _ _ _ _ (by simp [List.length_map, List.length_finRange])]
  let f : Fin n → ZMod 3 := fun j => row.coeff (.linear j)
  have hdefault : ((List.finRange n).map f).getD i.val 0 =
      ((List.finRange n).map f).getD i.val (f i) := by
    rw [List.getD_eq_getElem _ _ (by simp [List.length_map, List.length_finRange]),
      List.getD_eq_getElem _ _ (by simp [List.length_map, List.length_finRange])]
  rw [hdefault, List.getD_map]
  simp [f]

theorem toFlatCoefficients_getD_quadratic (row : QS3CoefficientRow n)
    (i j : Fin n) :
    row.toFlatCoefficients.getD (qs3QuadraticOffset n i j) 0 =
      if h : i < j then row.coeff (.quadratic i j h) else 0 := by
  unfold toFlatCoefficients
  rw [List.getD_append_right _ _ _ _ (by simp [qs3QuadraticOffset]; omega)]
  simp only [List.length_singleton]
  rw [List.getD_append_right _ _ _ _
    (by simp [List.length_map, List.length_finRange, qs3QuadraticOffset]; omega)]
  simp only [List.length_map, List.length_finRange]
  have hindex : qs3QuadraticOffset n i j - 1 - n = i.val * n + j.val := by
    simp [qs3QuadraticOffset]
    omega
  rw [hindex]
  have hgrid := getD_flatMap_uniformSegments (List.finRange n)
    (fun i : Fin n => (List.finRange n).map fun j : Fin n =>
      if h : i < j then row.coeff (.quadratic i j h) else 0) n 0
    (by intro a ha; simp) i.val j.val (by simp) j.isLt
  rw [hgrid]
  have hi : (List.finRange n)[i.val] = i := by
    apply Fin.ext
    simp
  rw [hi]
  let f : Fin n → ZMod 3 := fun j =>
    if h : i < j then row.coeff (.quadratic i j h) else 0
  have hdefault : ((List.finRange n).map f).getD j.val 0 =
      ((List.finRange n).map f).getD j.val (f j) := by
    rw [List.getD_eq_getElem _ _ (by simp [List.length_map, List.length_finRange]),
      List.getD_eq_getElem _ _ (by simp [List.length_map, List.length_finRange])]
  rw [hdefault, List.getD_map]
  simp [f]

theorem toFlatCoefficients_getD_slot (row : QS3CoefficientRow n)
    (slot : QS3Slot n) :
    row.toFlatCoefficients.getD slot.flatOffset 0 = row.coeff slot := by
  cases slot with
  | constant => exact row.toFlatCoefficients_getD_constant
  | linear i => exact row.toFlatCoefficients_getD_linear i
  | quadratic i j hij =>
    change row.toFlatCoefficients.getD (qs3QuadraticOffset n i j) 0 =
      row.coeff (.quadratic i j hij)
    rw [row.toFlatCoefficients_getD_quadratic]
    simp [hij]

theorem toFlatCoefficients_getD_padding (row : QS3CoefficientRow n)
    (i j : Fin n) (hij : ¬ i < j) :
    row.toFlatCoefficients.getD (qs3QuadraticOffset n i j) 0 = 0 := by
  rw [row.toFlatCoefficients_getD_quadratic]
  simp [hij]

/-- The polynomial denoted by a coefficient row. -/
noncomputable def toPolynomial (row : QS3CoefficientRow n) : MvPolynomial (Fin n) (ZMod 3) :=
  ∑ slot ∈ (Finset.univ : Finset (QS3Slot n)),
    MvPolynomial.monomial slot.exponent (row.coeff slot)

/-- Evaluating a row polynomial is the finite sum of its slot coefficients
times the corresponding assignment monomials. This is the exact row-level
identity used by the concrete encoded verifier. -/
theorem toPolynomial_eval (row : QS3CoefficientRow n) (a : Fin n → ZMod 3) :
    MvPolynomial.eval a row.toPolynomial =
      ∑ slot : QS3Slot n, row.coeff slot * slot.evalAt a := by
  classical
  simp only [toPolynomial, MvPolynomial.eval_sum, MvPolynomial.eval_monomial]
  simp_rw [QS3Slot.exponent_prod_evalAt]

theorem toPolynomial_totalDegree_le_two (row : QS3CoefficientRow n) :
    row.toPolynomial.totalDegree ≤ 2 := by
  classical
  unfold toPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro slot hslot
  exact (MvPolynomial.totalDegree_monomial_le slot.exponent (row.coeff slot)).trans
    (QS3Slot.exponent_sum_le_two slot)

theorem toPolynomial_degreeOf_le_one (row : QS3CoefficientRow n) (i : Fin n) :
    row.toPolynomial.degreeOf i ≤ 1 := by
  classical
  unfold toPolynomial
  calc
    MvPolynomial.degreeOf i
        (∑ slot : QS3Slot n, MvPolynomial.monomial slot.exponent (row.coeff slot))
      ≤ Finset.univ.sup (fun slot : QS3Slot n =>
          (MvPolynomial.monomial slot.exponent (row.coeff slot)).degreeOf i) := by
            exact MvPolynomial.degreeOf_sum_le i Finset.univ _
    _ ≤ 1 := by
      apply Finset.sup_le
      intro slot hslot
      by_cases hcoeff : row.coeff slot = 0
      · simp [hcoeff]
      · rw [MvPolynomial.degreeOf_monomial_eq _ _ hcoeff]
        exact QS3Slot.exponent_apply_le_one slot i

theorem toPolynomial_coeff (row : QS3CoefficientRow n) (slot : QS3Slot n) :
    row.toPolynomial.coeff slot.exponent = row.coeff slot := by
  classical
  unfold toPolynomial
  rw [MvPolynomial.coeff_sum]
  calc
    (∑ other : QS3Slot n,
        (MvPolynomial.monomial other.exponent (row.coeff other)).coeff slot.exponent) =
      (MvPolynomial.monomial slot.exponent (row.coeff slot)).coeff slot.exponent :=
        Fintype.sum_eq_single slot (by
          intro other hne
          rw [MvPolynomial.coeff_monomial]
          have hexp : other.exponent ≠ slot.exponent := by
            intro heq
            exact hne (QS3Slot.exponent_injective heq)
          simp [hexp, hexp.symm])
    _ = row.coeff slot := by simp [MvPolynomial.coeff_monomial]

theorem toPolynomial_coeff_eq_zero_of_no_slot (row : QS3CoefficientRow n)
    (m : Fin n →₀ ℕ) (h : ∀ slot : QS3Slot n, slot.exponent ≠ m) :
    row.toPolynomial.coeff m = 0 := by
  classical
  unfold toPolynomial
  rw [MvPolynomial.coeff_sum]
  apply Fintype.sum_eq_zero
  intro slot
  rw [MvPolynomial.coeff_monomial]
  simp [h slot, (h slot).symm]

theorem toPolynomial_nonconstant_degree (row : QS3CoefficientRow n) :
    1 ≤ row.toPolynomial.totalDegree := by
  obtain ⟨slot, hslot, hcoeff⟩ := row.nonconstant
  have hmem : slot.exponent ∈ row.toPolynomial.support :=
    MvPolynomial.mem_support_iff.mpr (by rw [toPolynomial_coeff]; exact hcoeff)
  exact (QS3Slot.exponent_sum_pos_of_ne_constant hslot).trans
    (MvPolynomial.le_totalDegree hmem)

/-- The exact polynomial denoted by a nonconstant coefficient row, as a
`QuadEq 3 n`. -/
noncomputable def toQuadEq (row : QS3CoefficientRow n) : QuadEq 3 n :=
  ⟨row.toPolynomial, row.toPolynomial_totalDegree_le_two,
    row.toPolynomial_degreeOf_le_one, row.toPolynomial_nonconstant_degree⟩

/-- Extract the canonical oriented coefficients from an exact `QS_3`
equation.  Nonconstancy follows because otherwise the reconstruction theorem
`PCP.HPS.squareFreeQuadraticExpansion_eq` would make the polynomial constant. -/
noncomputable def ofQuadEq (eq : QuadEq 3 n) : QS3CoefficientRow n := by
  classical
  refine ⟨fun slot => eq.poly.coeff slot.exponent, ?_⟩
  by_contra h
  have hzero (slot : QS3Slot n) (hslot : slot ≠ .constant) :
      eq.poly.coeff slot.exponent = 0 := by
    by_contra hcoeff
    exact h ⟨slot, hslot, hcoeff⟩
  have hlin (i : Fin n) :
      eq.poly.coeff (Finsupp.single i 1) = 0 := by
    exact hzero (.linear i) (by simp)
  have hquad (i j : Fin n) (hij : i < j) :
      eq.poly.coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0 := by
    exact hzero (.quadratic i j hij) (by simp)
  have hexp : PCP.HPS.squareFreeQuadraticExpansion eq.poly =
      MvPolynomial.monomial 0 (eq.poly.coeff 0) := by
    unfold PCP.HPS.squareFreeQuadraticExpansion PCP.HPS.squareFreeCst
      PCP.HPS.squareFreeLin
    simp [hlin]
    apply Fintype.sum_eq_zero
    intro i
    apply Fintype.sum_eq_zero
    intro j
    by_cases hij : i < j
    · simp [hij, hquad i j hij]
    · simp [hij]
  have hrec := PCP.HPS.squareFreeQuadraticExpansion_eq eq.poly eq.deg_le eq.noSquares
  have hconst : eq.poly = MvPolynomial.monomial 0 (eq.poly.coeff 0) := by
    calc
      eq.poly = PCP.HPS.squareFreeQuadraticExpansion eq.poly := hrec.symm
      _ = MvPolynomial.monomial 0 (eq.poly.coeff 0) := hexp
  have hdegree : eq.poly.totalDegree = 0 := by
    rw [hconst]
    simp
  have hnon := eq.nonconstant
  omega

theorem ofQuadEq_toPolynomial (eq : QuadEq 3 n) :
    (ofQuadEq eq).toPolynomial = eq.poly := by
  classical
  apply MvPolynomial.ext
  intro m
  by_cases hm : m ∈ eq.poly.support
  · have hdegree : (m.sum fun _ e => e) ≤ 2 :=
      (MvPolynomial.le_totalDegree hm).trans eq.deg_le
    have hcoord : ∀ i : Fin n, m i ≤ 1 := by
      intro i
      exact (MvPolynomial.le_degreeOf_of_mem_support i hm).trans (eq.noSquares i)
    rcases PCP.HPS.finsupp_eq_zero_or_single_or_orderedPair_of_degree_le_two_of_coord_le_one
        m hdegree hcoord with hzero | hrest
    · subst m
      simpa [ofQuadEq, QS3Slot.exponent] using
        (toPolynomial_coeff (ofQuadEq eq) .constant)
    · rcases hrest with hsingle | hpair
      · obtain ⟨i, hi⟩ := hsingle
        subst m
        simpa [ofQuadEq, QS3Slot.exponent] using
          (toPolynomial_coeff (ofQuadEq eq) (.linear i))
      · obtain ⟨i, j, hij, hpair⟩ := hpair
        subst m
        simpa [ofQuadEq, QS3Slot.exponent] using
          (toPolynomial_coeff (ofQuadEq eq) (.quadratic i j hij))
  · have hpoly : eq.poly.coeff m = 0 := by
      by_contra hne
      exact hm (MvPolynomial.mem_support_iff.mpr hne)
    by_cases hslot : ∃ slot : QS3Slot n, slot.exponent = m
    · obtain ⟨slot, hslotEq⟩ := hslot
      rw [← hslotEq, toPolynomial_coeff]
      simp [ofQuadEq]
    · rw [toPolynomial_coeff_eq_zero_of_no_slot]
      · exact hpoly.symm
      · intro (slot : QS3Slot n) heq
        exact hslot ⟨slot, heq⟩

end QS3CoefficientRow

namespace CoefficientTable

/-- Recover one semantic row from the explicit flat coefficient offsets. -/
noncomputable def row (table : CoefficientTable) (e : Fin table.numEqs) :
    QS3CoefficientRow table.numVars := by
  classical
  refine ⟨fun slot => qs3Get table.coefficients
    (e.val * qs3RowWidth table.numVars + slot.flatOffset), ?_⟩
  rcases table.nonconstant_rows e with hlin | hquad
  · obtain ⟨i, hi⟩ := hlin
    exact ⟨.linear i, by simp, by simpa [QS3Slot.flatOffset, Nat.add_assoc] using hi⟩
  · obtain ⟨i, j, hij, hcoeff⟩ := hquad
    exact ⟨.quadratic i j hij, by simp,
      by simpa [QS3Slot.flatOffset, qs3QuadraticOffset, Nat.add_assoc] using hcoeff⟩

/-- Interpret a validated coefficient stream as the corresponding exact
`QSystem`. -/
noncomputable def toQSystem (table : CoefficientTable) :
    QSystem 3 table.numVars table.numEqs :=
  ⟨fun e => (table.row e).toQuadEq⟩

end CoefficientTable

/-- A finite exact-`QS_3` instance in canonical coefficient-row syntax. -/
structure QS3Table (n s : ℕ) where
  equations : Fin s → QS3CoefficientRow n

/-- Interpret a coefficient table as the paper's `QSystem` object. -/
noncomputable def QS3Table.toQSystem {n s : ℕ} (table : QS3Table n s) : QSystem 3 n s :=
  ⟨fun e => (table.equations e).toQuadEq⟩

/-- Row-major flattening of all rows, preserving the explicit square-grid
coefficient order. -/
def QS3Table.toFlatCoefficients {n s : ℕ} (table : QS3Table n s) :
    List (ZMod 3) :=
  (List.finRange s).flatMap fun e => (table.equations e).toFlatCoefficients

theorem QS3Table.toFlatCoefficients_length {n s : ℕ} (table : QS3Table n s) :
    table.toFlatCoefficients.length = s * qs3RowWidth n := by
  simp [QS3Table.toFlatCoefficients, List.length_flatMap,
    QS3CoefficientRow.toFlatCoefficients_length,
    List.length_finRange, qs3RowWidth]

/-- Reading a flattened instance at an equation and row offset recovers the
corresponding coefficient in that equation's canonical row. -/
theorem QS3Table.toFlatCoefficients_getD_rowOffset {n s : ℕ}
    (table : QS3Table n s) (e : Fin s) (k : ℕ) (hk : k < qs3RowWidth n) :
    table.toFlatCoefficients.getD (e.val * qs3RowWidth n + k) 0 =
      (table.equations e).toFlatCoefficients.getD k 0 := by
  unfold QS3Table.toFlatCoefficients
  rw [QS3CoefficientRow.getD_flatMap_uniformSegments (List.finRange s)
    (fun e : Fin s => (table.equations e).toFlatCoefficients) (qs3RowWidth n) 0
    (by intro a ha; simp [QS3CoefficientRow.toFlatCoefficients_length, qs3RowWidth])
    e.val k (by simp) hk]
  simp [List.getElem_finRange]

theorem QS3Table.toFlatCoefficients_getD_slot {n s : ℕ}
    (table : QS3Table n s) (e : Fin s) (slot : QS3Slot n) :
    table.toFlatCoefficients.getD
      (e.val * qs3RowWidth n + slot.flatOffset) 0 =
        (table.equations e).coeff slot := by
  rw [table.toFlatCoefficients_getD_rowOffset e slot.flatOffset
    slot.flatOffset_lt]
  exact (table.equations e).toFlatCoefficients_getD_slot slot

theorem QS3Table.toFlatCoefficients_padding_zero {n s : ℕ}
    (table : QS3Table n s) : qs3PaddingZero n s table.toFlatCoefficients := by
  intro e i j hij
  change table.toFlatCoefficients.getD
    (e.val * qs3RowWidth n + qs3QuadraticOffset n i j) 0 = 0
  rw [table.toFlatCoefficients_getD_rowOffset e (qs3QuadraticOffset n i j)
    (qs3QuadraticOffset_lt n i j)]
  exact (table.equations e).toFlatCoefficients_getD_padding i j hij

theorem QS3Table.toFlatCoefficients_nonconstant_rows {n s : ℕ}
    (table : QS3Table n s) : qs3RowsNonconstant n s table.toFlatCoefficients := by
  intro e
  obtain ⟨slot, hslot, hcoeff⟩ := (table.equations e).nonconstant
  cases slot with
  | constant => exact False.elim (hslot rfl)
  | linear i =>
    left
    refine ⟨i, ?_⟩
    change table.toFlatCoefficients.getD
      (e.val * qs3RowWidth n + 1 + i.val) 0 ≠ 0
    rw [show table.toFlatCoefficients.getD
        (e.val * qs3RowWidth n + 1 + i.val) 0 =
          (table.equations e).coeff (.linear i) from by
      simpa [Nat.add_assoc, QS3Slot.flatOffset] using
        table.toFlatCoefficients_getD_slot e (.linear i)]
    exact hcoeff
  | quadratic i j hij =>
    right
    refine ⟨i, j, hij, ?_⟩
    change table.toFlatCoefficients.getD
      (e.val * qs3RowWidth n + qs3QuadraticOffset n i j) 0 ≠ 0
    rw [show table.toFlatCoefficients.getD
        (e.val * qs3RowWidth n + qs3QuadraticOffset n i j) 0 =
          (table.equations e).coeff (.quadratic i j hij) from by
      simpa [QS3Slot.flatOffset] using
        table.toFlatCoefficients_getD_slot e (.quadratic i j hij)]
    exact hcoeff

/-- Flatten a canonical table into a validated `CoefficientTable` with the same dimensions. -/
@[reducible]
noncomputable def QS3Table.toCoefficientTable {n s : ℕ} (table : QS3Table n s) :
    CoefficientTable :=
  ⟨n, s, table.toFlatCoefficients, table.toFlatCoefficients_length,
    table.toFlatCoefficients_padding_zero, table.toFlatCoefficients_nonconstant_rows⟩

/-- Extract the canonical coefficient rows of an exact `QS_3` system. -/
noncomputable def QS3Table.ofQSystem {n s : ℕ} (sys : QSystem 3 n s) :
    QS3Table n s :=
  ⟨fun e => QS3CoefficientRow.ofQuadEq (sys.eqs e)⟩

/-- Interpreting the rows extracted from a `QSystem` recovers each equation's
polynomial exactly. -/
theorem QS3Table.ofQSystem_toQSystem {n s : ℕ} (sys : QSystem 3 n s) :
    ∀ e, (((QS3Table.ofQSystem sys).toQSystem).eqs e).poly = (sys.eqs e).poly := by
  intro e
  exact QS3CoefficientRow.ofQuadEq_toPolynomial (sys.eqs e)

theorem QS3Table.toCoefficientTable_row_coeff {n s : ℕ}
    (table : QS3Table n s) (e : Fin s) (slot : QS3Slot n) :
    ((table.toCoefficientTable.row e).coeff slot) = (table.equations e).coeff slot := by
  unfold QS3Table.toCoefficientTable
  change qs3Get table.toFlatCoefficients
    (e.val * qs3RowWidth n + slot.flatOffset) = (table.equations e).coeff slot
  simpa [qs3Get] using table.toFlatCoefficients_getD_slot e slot

/-- Flattening and decoding a canonical `QS_3` table preserves each equation
polynomial exactly. -/
theorem QS3Table.toCoefficientTable_toQSystem_poly {n s : ℕ}
    (table : QS3Table n s) :
    ∀ e : Fin s, (((table.toCoefficientTable.toQSystem).eqs e).poly) =
      ((table.toQSystem.eqs e).poly) := by
  intro e
  unfold QS3Table.toCoefficientTable
  unfold CoefficientTable.toQSystem CoefficientTable.row
  change (table.toCoefficientTable.row e).toPolynomial =
    (table.equations e).toPolynomial
  apply MvPolynomial.ext
  intro m
  by_cases hslot : ∃ slot : QS3Slot n, slot.exponent = m
  · obtain ⟨slot, hslotEq⟩ := hslot
    rw [← hslotEq, QS3CoefficientRow.toPolynomial_coeff,
      QS3CoefficientRow.toPolynomial_coeff]
    exact table.toCoefficientTable_row_coeff e slot
  · have hno : ∀ slot : QS3Slot n, slot.exponent ≠ m := by
      intro slot hEq
      exact hslot ⟨slot, hEq⟩
    rw [QS3CoefficientRow.toPolynomial_coeff_eq_zero_of_no_slot
        (table.toCoefficientTable.row e) m hno,
      QS3CoefficientRow.toPolynomial_coeff_eq_zero_of_no_slot
        (table.equations e) m hno]

/-- The canonical complete word for a coefficient table. -/
def encodeTable (t : CoefficientTable) : List Bool :=
  unaryBits t.numVars ++ unaryBits t.numEqs ++ coeffsBits t.coefficients

/-- A total decoder for the coefficient-table wire format.  It rejects
malformed unary headers, malformed field symbols, and payloads of the wrong
exact length. -/
def decodeTable (bits : List Bool) : Option CoefficientTable := do
  let (n, afterN) ← readUnary bits
  let (s, payload) ← readUnary afterN
  let coefficients ← readCoeffs payload
  if h : coefficients.length = s * qs3RowWidth n then
    if hp : qs3PaddingZero n s coefficients then
      if hn : qs3RowsNonconstant n s coefficients then
        some ⟨n, s, coefficients, h, hp, hn⟩
      else
        none
    else
      none
  else
    none

theorem decodeTable_encodeTable (t : CoefficientTable) :
    decodeTable (encodeTable t) = some t := by
  simp [decodeTable, encodeTable, readUnary_unaryBits_append,
    readCoeffs_coeffsBits, t.coefficient_count, t.padding_zero,
    t.nonconstant_rows]

theorem encodeTable_injective : Function.Injective encodeTable := by
  intro a b h
  have hdecode := congrArg decodeTable h
  rw [decodeTable_encodeTable, decodeTable_encodeTable] at hdecode
  exact Option.some.inj hdecode

/-- The payload encoding uses exactly two bits per coefficient. -/
theorem coeffsBits_length (xs : List (ZMod 3)) :
    (coeffsBits xs).length = 2 * xs.length := by
  induction xs with
  | nil => simp [coeffsBits]
  | cons a xs ih =>
      have hv : a.val < 3 := a.isLt
      interval_cases h : a.val <;>
        simp [coeffsBits, ih, coeffBits, h] <;> omega

/-- The complete encoding length is the two unary headers plus exactly two
bits for every dense squarefree coefficient. -/
theorem encodeTable_length (t : CoefficientTable) :
    (encodeTable t).length =
      (t.numVars + 1) + (t.numEqs + 1) +
        2 * (t.numEqs * qs3RowWidth t.numVars) := by
  simp [encodeTable, unaryBits, coeffsBits_length, t.coefficient_count]
  omega

end PCP.HPS.QuadEq
