import PCP.BenSassonSudan.AlgebraicCSP
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic

/-!
# The wrapped de Bruijn graph of Ben-Sasson--Sudan

This file defines the wrapped de Bruijn graph of Definition 5.5 of the full version and its
field embedding for Proposition 5.11.  Definition 5.5 has vertices `(w, i)`, with `w` a `k`-bit
word and `i` a wrapped index, and its two neighbors are obtained by cyclically shifting `w` and
optionally toggling the first bit.  The paper's choice of period is incompatible with its
primitive-polynomial embedding (`ERRATA.md` E147); the field embedding below
uses the period `2^s - 1`, for which the wrap law holds.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-! ## Definition 5.5: vertices and bit operations -/

/-- Vertices `(w, i)` of the wrapped de Bruijn graph: a `k`-bit word `w` and a layer index
`i : Fin m`. -/
abbrev WrappedDeBruijnVertex (k m : ℕ) := (Fin k → Bool) × Fin m

/-- The first bit position `0` of a `k`-bit word. -/
def firstBit {k : ℕ} [NeZero k] : Fin k :=
  ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩

/-- The last bit position `k - 1` of a `k`-bit word. -/
def lastBit {k : ℕ} [NeZero k] : Fin k :=
  ⟨k - 1, by
    have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    omega⟩

/-- Cyclic shift of a word by one position: bit `j` of the result is bit `j - 1` of `w`, and the
first bit is the old last bit. -/
def cyclicShift {k : ℕ} [NeZero k] (w : Fin k → Bool) : Fin k → Bool :=
  fun j => if h : j = firstBit then w (lastBit : Fin k) else
    w ⟨j.val - 1, by
      have hj : j.val ≠ 0 := by
        intro hj0
        apply h
        apply Fin.ext
        simpa [firstBit] using hj0
      omega⟩

/-- Flip the first bit of a word. -/
def toggleFirst {k : ℕ} [NeZero k] (w : Fin k → Bool) : Fin k → Bool :=
  Function.update w (firstBit : Fin k) (!w (firstBit : Fin k))

/-- The next layer index `i + 1 mod m`. -/
def wrappedNext {m : ℕ} [NeZero m] (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩

/-- The `branch`-neighbor of `(w, i)` in Definition 5.5: `(cyclicShift w, i + 1)` for
`branch = false` and `(toggleFirst (cyclicShift w), i + 1)` for `branch = true`, with the layer
index taken mod `m`. -/
def wrappedDeBruijnNeighbor {k m : ℕ} [NeZero k] [NeZero m]
    (branch : Bool) (v : WrappedDeBruijnVertex k m) : WrappedDeBruijnVertex k m :=
  (if branch then toggleFirst (cyclicShift v.1) else cyclicShift v.1, wrappedNext v.2)

/-- The wrapped de Bruijn graph of Definition 5.5, as the relation "`u` is one of the two
neighbors of `v`". -/
def wrappedDeBruijnGraph (k m : ℕ) [NeZero k] [NeZero m] :
    WrappedDeBruijnVertex k m → WrappedDeBruijnVertex k m → Prop :=
  fun v u => u = wrappedDeBruijnNeighbor false v ∨
    u = wrappedDeBruijnNeighbor true v

@[simp] theorem cyclicShift_eq_lastBit {k : ℕ} [NeZero k]
    (w : Fin k → Bool) : cyclicShift w (firstBit : Fin k) = w (lastBit : Fin k) := by
  simp [cyclicShift]

theorem cyclicShift_eq_previous {k : ℕ} [NeZero k]
    (w : Fin k → Bool) {j : Fin k} (hj : j ≠ firstBit) :
    cyclicShift w j = w ⟨j.val - 1, by
      have _hj0 : j.val ≠ 0 := by
        intro hj0
        apply hj
        exact Fin.ext hj0
      omega⟩ := by
  simp [cyclicShift, hj]

@[simp] theorem cyclicShift_succ {n : ℕ} [NeZero (n + 1)]
    (w : Fin (n + 1) → Bool) (j : Fin n) :
    cyclicShift w j.succ = w j.castSucc := by
  unfold cyclicShift
  split
  · rename_i h
    exfalso
    have hv := congrArg Fin.val h
    simp [firstBit] at hv
  · rename_i h
    apply congrArg w
    apply Fin.ext
    simp

@[simp] theorem cyclicShift_zero {n : ℕ} [NeZero (n + 1)]
    (w : Fin (n + 1) → Bool) :
    cyclicShift w 0 = w (lastBit : Fin (n + 1)) := by
  have hzero : (0 : Fin (n + 1)) = firstBit := by
    apply Fin.ext
    simp [firstBit]
  rw [hzero]
  exact cyclicShift_eq_lastBit w

@[simp] theorem toggleFirst_eq_not {k : ℕ} [NeZero k]
    (w : Fin k → Bool) : toggleFirst w (firstBit : Fin k) = !w firstBit := by
  simp [toggleFirst]

theorem toggleFirst_eq_self_of_ne {k : ℕ} [NeZero k]
    (w : Fin k → Bool) {j : Fin k} (hj : j ≠ firstBit) :
    toggleFirst w j = w j := by
  simp [toggleFirst, hj]

@[simp] theorem wrappedNext_last {m : ℕ} [NeZero m] :
    wrappedNext (⟨m - 1, by
      have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      omega⟩ : Fin m) = ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩ := by
  apply Fin.ext
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  simp [wrappedNext, Nat.sub_add_cancel hm]

theorem wrappedNext_eq_succ {m : ℕ} [NeZero m] {i : Fin m}
    (hi : i.val + 1 < m) : wrappedNext i = ⟨i.val + 1, hi⟩ := by
  apply Fin.ext
  simp [wrappedNext, Nat.mod_eq_of_lt hi]

@[simp] theorem wrappedDeBruijnNeighbor_fst {k m : ℕ} [NeZero k] [NeZero m]
    (branch : Bool) (v : WrappedDeBruijnVertex k m) :
    (wrappedDeBruijnNeighbor branch v).1 =
      (if branch then toggleFirst (cyclicShift v.1) else cyclicShift v.1) := by
  rfl

@[simp] theorem wrappedDeBruijnNeighbor_snd {k m : ℕ} [NeZero k] [NeZero m]
    (branch : Bool) (v : WrappedDeBruijnVertex k m) :
    (wrappedDeBruijnNeighbor branch v).2 = wrappedNext v.2 := by
  rfl

theorem wrappedDeBruijnGraph_edge_iff {k m : ℕ} [NeZero k] [NeZero m]
    (v u : WrappedDeBruijnVertex k m) :
    wrappedDeBruijnGraph k m v u ↔
      u = wrappedDeBruijnNeighbor false v ∨
        u = wrappedDeBruijnNeighbor true v := by
  rfl

/-! ## The word polynomial used by Proposition 5.11 -/

/-- A bit as an element of `ZMod 2`. -/
def boolCoefficient (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The polynomial `∑ⱼ w_j X^(j+1)` over `𝔽₂` encoding a `k`-bit word. -/
def wordSum {k : ℕ} (w : Fin k → Bool) : Polynomial (ZMod 2) :=
  ∑ j : Fin k, Polynomial.C (boolCoefficient (w j)) * Polynomial.X ^ (j.val + 1)

/-- The word polynomial `X^s · ∑ⱼ w_j X^(j+1)`, whose coefficients sit above the degree-`< s`
remainder part of the embedding. -/
def wordPolynomial {k : ℕ} (s : ℕ) (w : Fin k → Bool) : Polynomial (ZMod 2) :=
  Polynomial.X ^ s * wordSum w

theorem wordSum_cyclicShift {k : ℕ} [NeZero k] (w : Fin k → Bool) :
    wordSum (cyclicShift w) =
      Polynomial.X * wordSum w +
        (if w (lastBit : Fin k) then
          Polynomial.X + Polynomial.X ^ (k + 1)
        else 0) := by
  cases k with
  | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
  | succ n =>
      have hw_last (j : Fin (n + 1)) (hj : j.val = n) :
          w j = w (Fin.last n) := by
        rw [show j = Fin.last n by
          apply Fin.ext
          exact hj]
      simp only [wordSum]
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      cases h : w (Fin.last n) with
      | false =>
          simp [cyclicShift_zero, cyclicShift_succ, lastBit, hw_last, h,
            boolCoefficient, pow_succ]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          by_cases hxw : w x.castSucc = true <;>
            simp [hxw]; ring
      | true =>
          simp [cyclicShift_zero, cyclicShift_succ, lastBit, hw_last, h,
            boolCoefficient, pow_succ, mul_add]
          have hdouble (p : Polynomial (ZMod 2)) : p + p = 0 := by
            ext d
            simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
            let : CharP (ZMod 2) 2 := ZMod.charP 2
            exact CharTwo.add_self_eq_zero _
          have hsum :
              (∑ x : Fin n,
                if w x.castSucc = true then
                  (Polynomial.X : Polynomial (ZMod 2)) ^ (x : ℕ) *
                      Polynomial.X * Polynomial.X
                else 0) =
                (Polynomial.X : Polynomial (ZMod 2)) * ∑ x : Fin n,
                  if w x.castSucc = true then
                    (Polynomial.X : Polynomial (ZMod 2)) ^ (x : ℕ) * Polynomial.X
                  else 0 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            by_cases hxw : w x.castSucc = true <;>
              simp [hxw]; ring
          rw [hsum]
          have hfactor :
              (Polynomial.X : Polynomial (ZMod 2)) *
                  (Polynomial.X ^ n * Polynomial.X) =
                Polynomial.X ^ n * Polynomial.X * Polynomial.X := by
            ring
          rw [hfactor]
          have hX : (Polynomial.X : Polynomial (ZMod 2)) + Polynomial.X = 0 :=
            hdouble Polynomial.X
          have hB :
              (Polynomial.X : Polynomial (ZMod 2)) ^ n * Polynomial.X * Polynomial.X +
                  Polynomial.X ^ n * Polynomial.X * Polynomial.X = 0 :=
            hdouble (Polynomial.X ^ n * Polynomial.X * Polynomial.X)
          linear_combination -hB

theorem wordPolynomial_cyclicShift {k : ℕ} [NeZero k] (s : ℕ) (w : Fin k → Bool) :
    wordPolynomial s (cyclicShift w) =
      Polynomial.X * wordPolynomial s w +
        (if w (lastBit : Fin k) then
          Polynomial.X ^ (s + 1) + Polynomial.X ^ (s + k + 1)
        else 0) := by
  unfold wordPolynomial
  rw [wordSum_cyclicShift]
  split <;> simp_all [pow_add, mul_add] <;> ring

theorem wordPolynomial_toggleFirst {k : ℕ} [NeZero k] (s : ℕ) (w : Fin k → Bool) :
    wordPolynomial s (toggleFirst w) =
      wordPolynomial s w + Polynomial.X ^ (s + 1) := by
  unfold wordPolynomial wordSum
  classical
  have hdouble (p : Polynomial (ZMod 2)) : p + p = 0 := by
    ext d
    simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
    let : CharP (ZMod 2) 2 := ZMod.charP 2
    exact CharTwo.add_self_eq_zero _
  have hX : (Polynomial.X : Polynomial (ZMod 2)) + Polynomial.X = 0 :=
    hdouble Polynomial.X
  rw [show (∑ j : Fin k,
      Polynomial.C (boolCoefficient ((toggleFirst w) j)) * Polynomial.X ^ (j.val + 1)) =
      (∑ j : Fin k,
        Polynomial.C (boolCoefficient (w j)) * Polynomial.X ^ (j.val + 1)) +
        Polynomial.X from by
    cases k with
    | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
    | succ n =>
        simp only [Fin.sum_univ_succ]
        cases h : w 0 with
        | false =>
            simp [toggleFirst, firstBit, h, boolCoefficient, add_comm]
        | true =>
            (simp [toggleFirst, firstBit, h, boolCoefficient];
              linear_combination -hX)]
  ring

/-! ## The primitive-period remainder sequence -/

/-- The paper's primitive-polynomial condition, with the corrected period
`m = 2^s - 1` made explicit: `S` is monic, irreducible of degree `s`, divides `X^(2^s-1) - 1`,
and divides no `X^d - 1` with `0 < d < 2^s - 1`.  These clauses are the algebraic content of
primitivity used below. -/
def PrimitivePolynomial (s : ℕ) (S : Polynomial (ZMod 2)) : Prop :=
  S.Monic ∧ S.natDegree = s ∧ Irreducible S ∧
    S ∣ (Polynomial.X ^ (2 ^ s - 1) - 1) ∧
      ∀ d : ℕ, 0 < d → d < 2 ^ s - 1 →
        ¬S ∣ (Polynomial.X ^ d - 1)

/-- The remainder `X^i mod S`. -/
def wordRemainder (S : Polynomial (ZMod 2)) (i : ℕ) : Polynomial (ZMod 2) :=
  Polynomial.X ^ i %ₘ S

/-- The quotient of `X · (X^i mod S)` by `S`; it is a constant (`remainderCarryPolynomial_eq_C`),
the carry bit of the step `i ↦ i + 1`. -/
def remainderCarryPolynomial (S : Polynomial (ZMod 2)) (i : ℕ) :
    Polynomial (ZMod 2) :=
  (Polynomial.X * wordRemainder S i) /ₘ S

/-- An element of `ZMod 2` as a bit. -/
def zmodTwoToBool (a : ZMod 2) : Bool :=
  if a = 0 then false else true

theorem boolCoefficient_zmodTwoToBool (a : ZMod 2) :
    boolCoefficient (zmodTwoToBool a) = a := by
  by_cases ha : a = 0
  · simp [zmodTwoToBool, ha, boolCoefficient]
  · have hval : a.val ≠ 0 := by
      intro hzero
      apply ha
      exact (ZMod.val_eq_zero a).mp hzero
    have hval_lt : a.val < 2 := a.val_lt
    have ha1 : a = 1 := by
      apply (ZMod.val_eq_one (by norm_num) a).mp
      omega
    simp [zmodTwoToBool, ha1, boolCoefficient]

/-- The carry bit of the remainder step `i ↦ i + 1`: whether `X · (X^i mod S)` has degree `s`, so
that reducing it mod `S` subtracts `S`. -/
def remainderCarryBit (S : Polynomial (ZMod 2)) (i : ℕ) : Bool :=
  zmodTwoToBool ((remainderCarryPolynomial S i).coeff 0)

theorem wordRemainder_natDegree_lt {s : ℕ} {S : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (i : ℕ) :
    (wordRemainder S i).natDegree < s := by
  have hSne1 : S ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hSdeg
    omega
  simpa [wordRemainder, hSdeg] using
    (Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ i) hS hSne1)

theorem wordRemainder_X_eq_X {s : ℕ} {S : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 1 < s) :
    Polynomial.X %ₘ S = Polynomial.X := by
  apply (Polynomial.modByMonic_eq_self_iff hS).2
  rw [S.degree_eq_natDegree hS.ne_zero, hSdeg]
  simpa using hs

theorem wordRemainder_succ {s : ℕ} {S : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 1 < s) (i : ℕ) :
    wordRemainder S (i + 1) =
      (Polynomial.X * wordRemainder S i) %ₘ S := by
  rw [wordRemainder, show Polynomial.X ^ (i + 1) =
      Polynomial.X * Polynomial.X ^ i by ring]
  rw [Polynomial.mul_modByMonic, wordRemainder_X_eq_X hS hSdeg hs]
  rfl

theorem remainder_transition {s : ℕ} {S : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 1 < s) (i : ℕ) :
    Polynomial.X * wordRemainder S i =
      wordRemainder S (i + 1) + S * remainderCarryPolynomial S i := by
  have hmod :
      (Polynomial.X * wordRemainder S i) %ₘ S = wordRemainder S (i + 1) := by
    exact (wordRemainder_succ hS hSdeg hs i).symm
  have hdiv := Polynomial.modByMonic_add_div
    (p := Polynomial.X * wordRemainder S i) (q := S)
  rw [hmod] at hdiv
  simpa [remainderCarryPolynomial, add_comm] using hdiv.symm

theorem remainderCarryPolynomial_natDegree_le_zero
    {s : ℕ} {S : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (i : ℕ) :
    (remainderCarryPolynomial S i).natDegree ≤ 0 := by
  have hrem := wordRemainder_natDegree_lt hS hSdeg hs i
  have hmul :
      (Polynomial.X * wordRemainder S i).natDegree ≤ s := by
    calc
      (Polynomial.X * wordRemainder S i).natDegree ≤
          Polynomial.X.natDegree + (wordRemainder S i).natDegree :=
        Polynomial.natDegree_mul_le
      _ = 1 + (wordRemainder S i).natDegree := by
        rw [Polynomial.natDegree_X]
      _ ≤ s := by omega
  rw [remainderCarryPolynomial,
    Polynomial.natDegree_divByMonic (Polynomial.X * wordRemainder S i) hS,
    hSdeg]
  omega

theorem remainderCarryPolynomial_eq_C {s : ℕ} {S : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (i : ℕ) :
    remainderCarryPolynomial S i =
      Polynomial.C ((remainderCarryPolynomial S i).coeff 0) :=
  Polynomial.eq_C_of_natDegree_le_zero
    (remainderCarryPolynomial_natDegree_le_zero hS hSdeg hs i)

theorem remainder_transition_eq_bit {s : ℕ} {S : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 1 < s) (i : ℕ) :
    Polynomial.X * wordRemainder S i =
      wordRemainder S (i + 1) +
        Polynomial.C (boolCoefficient (remainderCarryBit S i)) * S := by
  rw [remainder_transition hS hSdeg hs i,
    remainderCarryPolynomial_eq_C hS hSdeg (by omega) i]
  simp only [remainderCarryBit, boolCoefficient_zmodTwoToBool]
  ring

theorem wordRemainder_period_eq_one {s : ℕ} {S : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (hperiod : S ∣ (Polynomial.X ^ (2 ^ s - 1) - 1)) :
    wordRemainder S (2 ^ s - 1) = 1 := by
  have hmod :
      Polynomial.X ^ (2 ^ s - 1) %ₘ S = (1 : Polynomial (ZMod 2)) %ₘ S :=
    Polynomial.modByMonic_eq_of_dvd_sub (p₁ := Polynomial.X ^ (2 ^ s - 1))
      (p₂ := 1) (q := S) hS hperiod
  have hone : (1 : Polynomial (ZMod 2)) %ₘ S = 1 := by
    apply (Polynomial.modByMonic_eq_self_iff hS).2
    rw [S.degree_eq_natDegree hS.ne_zero, hSdeg]
    simpa using hs
  simpa [wordRemainder, hone] using hmod.trans hone

theorem remainder_transition_wrapped {s : ℕ} {S : Polynomial (ZMod 2)}
    [NeZero (2 ^ s - 1)] (hS : S.Monic) (hSdeg : S.natDegree = s)
    (hs : 1 < s) (hperiod : S ∣ (Polynomial.X ^ (2 ^ s - 1) - 1))
    (i : Fin (2 ^ s - 1)) :
    Polynomial.X * wordRemainder S i.val =
      wordRemainder S (wrappedNext i) +
        Polynomial.C (boolCoefficient (remainderCarryBit S i.val)) * S := by
  by_cases hi : i.val + 1 < 2 ^ s - 1
  · rw [wrappedNext_eq_succ hi]
    exact remainder_transition_eq_bit hS hSdeg hs i.val
  · have hilast : i.val = 2 ^ s - 1 - 1 := by
      omega
    have hi_eq : i =
        (⟨2 ^ s - 1 - 1, by
          omega⟩ : Fin (2 ^ s - 1)) := by
      apply Fin.ext
      exact hilast
    rw [hi_eq]
    rw [wrappedNext_last]
    have hstep := remainder_transition_eq_bit hS hSdeg hs (2 ^ s - 1 - 1)
    have hperiod' := wordRemainder_period_eq_one hS hSdeg (by omega) hperiod
    have hpow : 2 ≤ 2 ^ s := by
      have hpow' : 2 ^ 1 ≤ 2 ^ s :=
        Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      simpa using hpow'
    have hzero : wordRemainder S 0 = 1 := by
      rw [wordRemainder]
      simp only [pow_zero]
      apply (Polynomial.modByMonic_eq_self_iff hS).2
      rw [S.degree_eq_natDegree hS.ne_zero, hSdeg]
      rw [Polynomial.degree_one, ← WithBot.coe_zero]
      exact WithBot.coe_lt_coe.mpr (Nat.zero_lt_of_lt hs)
    have hadd : 2 ^ s - 1 - 1 + 1 = 2 ^ s - 1 := by
      exact Nat.sub_add_cancel (by omega)
    rw [hadd, hperiod'] at hstep
    simpa [hzero] using hstep

/-! ## The quotient-field representative -/

theorem wordSum_natDegree_le {k : ℕ} (w : Fin k → Bool) :
    (wordSum w).natDegree ≤ k := by
  unfold wordSum
  apply Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ)
  intro j hj
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem wordPolynomial_natDegree_le {s k : ℕ} (w : Fin k → Bool) :
    (wordPolynomial s w).natDegree ≤ s + k := by
  unfold wordPolynomial
  calc
    (Polynomial.X ^ s * wordSum w).natDegree ≤
        (Polynomial.X ^ s).natDegree + (wordSum w).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ s + k := by
      simpa [Polynomial.natDegree_X_pow] using
        Nat.add_le_add_left (wordSum_natDegree_le w) s

theorem boolCoefficient_injective : Function.Injective boolCoefficient := by
  intro a b hab
  cases a <;> cases b <;> simp [boolCoefficient] at hab ⊢

theorem wordSum_coeff {k : ℕ} (w : Fin k → Bool) (j : Fin k) :
    (wordSum w).coeff (j.val + 1) = boolCoefficient (w j) := by
  classical
  simp only [wordSum, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b hb hbj
    have hpow : b.val + 1 ≠ j.val + 1 := by
      intro h
      apply hbj
      apply Fin.ext
      omega
    have hval : j.val ≠ b.val := by
      intro h
      apply hbj
      exact Fin.ext h.symm
    simp [hval]
  · simp

theorem wordSum_injective {k : ℕ} :
    Function.Injective (@wordSum k) := by
  intro w w' h
  funext j
  apply boolCoefficient_injective
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff (j.val + 1)) h
  simpa [wordSum_coeff] using hcoeff

theorem wordPolynomial_injective {s k : ℕ} :
    Function.Injective (wordPolynomial (k := k) s) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro w w' h
  apply wordSum_injective
  apply mul_left_cancel₀ (pow_ne_zero s Polynomial.X_ne_zero)
  simpa [wordPolynomial] using h

theorem wordPolynomial_coeff {s k : ℕ} (w : Fin k → Bool) (j : Fin k) :
    (wordPolynomial s w).coeff (j.val + 1 + s) = boolCoefficient (w j) := by
  rw [wordPolynomial, Polynomial.coeff_X_pow_mul]
  exact wordSum_coeff w j

theorem adjoinRoot_mk_eq_zero_of_natDegree_lt
    {q p : Polynomial (ZMod 2)} (hq : q.Monic)
    (hp : p.natDegree < q.natDegree) (hzero : AdjoinRoot.mk q p = 0) :
    p = 0 := by
  by_contra hp0
  exact (AdjoinRoot.mk_ne_zero_of_natDegree_lt hq hp0 hp) hzero

theorem adjoinRoot_mk_injective_of_natDegree_lt
    {q : Polynomial (ZMod 2)} (hq : q.Monic) {p p' : Polynomial (ZMod 2)}
    (hp : p.natDegree < q.natDegree) (hp' : p'.natDegree < q.natDegree)
    (hEq : AdjoinRoot.mk q p = AdjoinRoot.mk q p') :
    p = p' := by
  have hzero : AdjoinRoot.mk q (p - p') = 0 := by
    rw [map_sub, hEq, sub_self]
  have hdiff : (p - p').natDegree < q.natDegree := by
    exact (Polynomial.natDegree_sub_le p p').trans_lt
      (max_lt hp hp')
  have hdiff_zero := adjoinRoot_mk_eq_zero_of_natDegree_lt hq hdiff hzero
  exact sub_eq_zero.mp hdiff_zero

theorem adjoinRoot_mk_modByMonic_eq {S p : Polynomial (ZMod 2)} :
    AdjoinRoot.mk S p = AdjoinRoot.mk S (p %ₘ S) := by
  rw [AdjoinRoot.mk_eq_mk]
  simpa only [neg_sub] using dvd_neg.mpr (Polynomial.dvd_modByMonic_sub p S)

theorem wordRemainder_injective
    {s : ℕ} {S : Polynomial (ZMod 2)}
    (hprimitive : PrimitivePolynomial s S) (hs : 1 < s) :
    Function.Injective
      (fun i : Fin (2 ^ s - 1) => wordRemainder S i.val) := by
  rcases hprimitive with ⟨hS, hSdeg, hIrr, hperiod, hminimal⟩
  let : Fact (Irreducible S) := ⟨hIrr⟩
  have hcontra : ∀ {a b : Fin (2 ^ s - 1)},
      wordRemainder S a.val = wordRemainder S b.val →
        a.val < b.val → False := by
    intro a b hab hablt
    have hmk : AdjoinRoot.mk S (Polynomial.X ^ a.val) =
        AdjoinRoot.mk S (Polynomial.X ^ b.val) := by
      calc
        AdjoinRoot.mk S (Polynomial.X ^ a.val) =
            AdjoinRoot.mk S ((Polynomial.X ^ a.val) %ₘ S) :=
          adjoinRoot_mk_modByMonic_eq
        _ = AdjoinRoot.mk S ((Polynomial.X ^ b.val) %ₘ S) := by
          simpa [wordRemainder] using congrArg (AdjoinRoot.mk S) hab
        _ = AdjoinRoot.mk S (Polynomial.X ^ b.val) :=
          adjoinRoot_mk_modByMonic_eq.symm
    have hrootEq : (AdjoinRoot.root S) ^ a.val =
        (AdjoinRoot.root S) ^ b.val := by
      change (AdjoinRoot.mk S Polynomial.X) ^ a.val =
        (AdjoinRoot.mk S Polynomial.X) ^ b.val
      rw [← map_pow, ← map_pow]
      exact hmk
    have hroot0 : AdjoinRoot.root S ≠ 0 := by
      apply AdjoinRoot.mk_ne_zero_of_natDegree_lt hS
        (g := Polynomial.X) Polynomial.X_ne_zero
      rw [Polynomial.natDegree_X, hSdeg]
      exact hs
    have hdpos : 0 < b.val - a.val := by omega
    have hdlt : b.val - a.val < 2 ^ s - 1 := by omega
    have hpow : (AdjoinRoot.root S) ^ (b.val - a.val) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero _ hroot0)
      calc
        (AdjoinRoot.root S) ^ a.val *
              (AdjoinRoot.root S) ^ (b.val - a.val) =
            (AdjoinRoot.root S) ^ (a.val + (b.val - a.val)) :=
          (pow_add _ _ _).symm
        _ = (AdjoinRoot.root S) ^ b.val := by
          rw [Nat.add_sub_of_le (Nat.le_of_lt hablt)]
        _ = (AdjoinRoot.root S) ^ a.val := hrootEq.symm
        _ = (AdjoinRoot.root S) ^ a.val * 1 := by simp
    have hzero : AdjoinRoot.mk S
        (Polynomial.X ^ (b.val - a.val) - 1) = 0 := by
      rw [map_sub, map_pow, AdjoinRoot.mk_X, hpow]
      simp
    exact hminimal (b.val - a.val) hdpos hdlt
      (AdjoinRoot.mk_eq_zero.mp hzero)
  intro i j hij
  have hnot_lt : ¬i.val < j.val := by
    intro hlt
    exact hcontra hij hlt
  have hnot_gt : ¬j.val < i.val := by
    intro hgt
    exact hcontra hij.symm hgt
  apply Fin.ext
  omega

/-- The polynomial representative of vertex `(w, i)`: the word polynomial plus `X^i mod S`. -/
def quotientRepresentative {s k : ℕ} (S : Polynomial (ZMod 2))
    (w : Fin k → Bool) (i : ℕ) : Polynomial (ZMod 2) :=
  wordPolynomial s w + wordRemainder S i

/-- The field embedding of Proposition 5.11: vertex `(w, i)` maps to the class of
`X^s · ∑ⱼ w_j X^(j+1) + (X^i mod S)` in `𝔽₂[X]/(q)`. -/
def deBruijnFieldEmbedding {s k : ℕ} (S q : Polynomial (ZMod 2))
    (w : Fin k → Bool) (i : ℕ) : AdjoinRoot q :=
  AdjoinRoot.mk q (quotientRepresentative (s := s) S w i)

theorem quotientRepresentative_coeff_high
    {s k : ℕ} {S : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (w : Fin k → Bool) (i : ℕ) (j : Fin k) :
    (quotientRepresentative (s := s) S w i).coeff (j.val + 1 + s) =
      boolCoefficient (w j) := by
  rw [quotientRepresentative, Polynomial.coeff_add, wordPolynomial_coeff]
  have hrem0 := wordRemainder_natDegree_lt hS hSdeg hs i
  have hrem : (wordRemainder S i).natDegree < j.val + 1 + s := by
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hrem]
  simp

theorem quotientRepresentative_natDegree_lt
    {s k : ℕ} {S q : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (hqdeg : s + k < q.natDegree) (w : Fin k → Bool) (i : ℕ) :
    (quotientRepresentative (s := s) S w i).natDegree < q.natDegree := by
  apply (Polynomial.natDegree_add_le _ _).trans_lt
  apply max_lt
  · exact (wordPolynomial_natDegree_le w).trans_lt hqdeg
  · have hrem0 := wordRemainder_natDegree_lt hS hSdeg hs i
    have hrem : (wordRemainder S i).natDegree < s := by
      omega
    exact hrem.trans (by omega)

theorem deBruijnFieldEmbedding_eq_iff
    {s k : ℕ} {S q : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (hq : q.Monic) (hqdeg : s + k < q.natDegree)
    (w w' : Fin k → Bool) (i i' : ℕ) :
    deBruijnFieldEmbedding (s := s) S q w i =
        deBruijnFieldEmbedding (s := s) S q w' i' ↔
      quotientRepresentative (s := s) S w i =
        quotientRepresentative (s := s) S w' i' := by
  constructor
  · intro h
    apply adjoinRoot_mk_injective_of_natDegree_lt hq
      (quotientRepresentative_natDegree_lt hS hSdeg hs hqdeg w i)
      (quotientRepresentative_natDegree_lt hS hSdeg hs hqdeg w' i')
    simpa [deBruijnFieldEmbedding] using h
  · intro h
    simpa [deBruijnFieldEmbedding] using congrArg (AdjoinRoot.mk q) h

theorem quotientRepresentative_eq_components
    {s k : ℕ} {S : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s)
    (w w' : Fin k → Bool) (i i' : ℕ)
    (hEq : quotientRepresentative (s := s) S w i =
        quotientRepresentative (s := s) S w' i') :
    wordPolynomial s w = wordPolynomial s w' ∧
      wordRemainder S i = wordRemainder S i' := by
  have hw : w = w' := by
    funext j
    apply boolCoefficient_injective
    have hcoeff := congrArg
      (fun p : Polynomial (ZMod 2) => p.coeff (j.val + 1 + s)) hEq
    rw [quotientRepresentative_coeff_high hS hSdeg hs w i j,
      quotientRepresentative_coeff_high hS hSdeg hs w' i' j] at hcoeff
    exact hcoeff
  have hword : wordPolynomial s w = wordPolynomial s w' :=
    congrArg (wordPolynomial s) hw
  have hrem : wordRemainder S i = wordRemainder S i' := by
    have hEq' : wordPolynomial s w + wordRemainder S i =
        wordPolynomial s w + wordRemainder S i' := by
      simpa [quotientRepresentative, hword] using hEq
    exact add_left_cancel hEq'
  exact ⟨hword, hrem⟩

theorem quotientRepresentative_pair_injective
    {s k : ℕ} {S : Polynomial (ZMod 2)}
    (hprimitive : PrimitivePolynomial s S) (hs : 1 < s) :
    Function.Injective
      (fun v : (Fin k → Bool) × Fin (2 ^ s - 1) =>
        quotientRepresentative (s := s) S v.1 v.2.val) := by
  intro v v' h
  have hcomponents := quotientRepresentative_eq_components
    hprimitive.1 hprimitive.2.1 (Nat.zero_lt_of_lt hs)
    v.1 v'.1 v.2.val v'.2.val h
  have hw : v.1 = v'.1 := wordPolynomial_injective hcomponents.1
  have hi : v.2 = v'.2 := wordRemainder_injective hprimitive hs hcomponents.2
  exact Prod.ext hw hi

/-- The field embedding is injective on vertices with layer index in `Fin (2^s - 1)`, provided `S`
is primitive of degree `s > 1` and `q` is monic of degree greater than `s + k`. -/
theorem deBruijnFieldEmbedding_injective
    {s k : ℕ} {S q : Polynomial (ZMod 2)}
    (hprimitive : PrimitivePolynomial s S) (hs : 1 < s)
    (hq : q.Monic) (hqdeg : s + k < q.natDegree) :
    Function.Injective
      (fun v : (Fin k → Bool) × Fin (2 ^ s - 1) =>
        deBruijnFieldEmbedding (s := s) S q v.1 v.2.val) := by
  intro v v' h
  have hrep := (deBruijnFieldEmbedding_eq_iff
    hprimitive.1 hprimitive.2.1 (Nat.zero_lt_of_lt hs) hq hqdeg
    v.1 v'.1 v.2.val v'.2.val).mp h
  exact quotientRepresentative_pair_injective hprimitive hs hrep

/-! ## The eight affine neighbor maps -/

/-- The new first bit after the neighbor step (the coefficient of `X^(s+1)` in the new word
polynomial): the old last bit, flipped when `branch = true`. -/
def deBruijnAffineSecondBit (last branch : Bool) : Bool :=
  if branch then !last else last

theorem boolCoefficient_deBruijnAffineSecondBit (last branch : Bool) :
    boolCoefficient (deBruijnAffineSecondBit last branch) =
      boolCoefficient last + boolCoefficient branch := by
  have htwo : (1 : ZMod 2) + 1 = 0 := by
    let : CharP (ZMod 2) 2 := ZMod.charP 2
    exact CharTwo.add_self_eq_zero _
  cases last <;> cases branch <;>
    simp [deBruijnAffineSecondBit, boolCoefficient, htwo]

/-- The offset `b₁ S + b₂ X^(s+1) + b₃ X^(s+k+1)` (mod `q`) of the affine neighbor map indexed
by the bits `b₁ b₂ b₃`. -/
def deBruijnAffineOffset {s k : ℕ} (S q : Polynomial (ZMod 2))
    (b1 b2 b3 : Bool) : AdjoinRoot q :=
  AdjoinRoot.mk q
    (Polynomial.C (boolCoefficient b1) * S +
      Polynomial.C (boolCoefficient b2) * Polynomial.X ^ (s + 1) +
      Polynomial.C (boolCoefficient b3) * Polynomial.X ^ (s + k + 1))

/-- The affine map `x ↦ X · x + offset(b₁, b₂, b₃)` over `𝔽₂[X]/(q)`. -/
def deBruijnAffineMap {s k : ℕ} (S q : Polynomial (ZMod 2))
    (b1 b2 b3 : Bool) : AffineMap (AdjoinRoot q) :=
  { slope := AdjoinRoot.root q
    offset := deBruijnAffineOffset (s := s) (k := k) S q b1 b2 b3 }

/-- The eight affine neighbor maps, indexed by `deBruijnAffineIndex`. -/
def deBruijnAffineMaps {s k : ℕ} (S q : Polynomial (ZMod 2)) :
    Fin 8 → AffineMap (AdjoinRoot q) :=
  ![deBruijnAffineMap (s := s) (k := k) S q false false false,
    deBruijnAffineMap (s := s) (k := k) S q true false false,
    deBruijnAffineMap (s := s) (k := k) S q false true false,
    deBruijnAffineMap (s := s) (k := k) S q true true false,
    deBruijnAffineMap (s := s) (k := k) S q false false true,
    deBruijnAffineMap (s := s) (k := k) S q true false true,
    deBruijnAffineMap (s := s) (k := k) S q false true true,
    deBruijnAffineMap (s := s) (k := k) S q true true true]

/-- The index `b₁ + 2 b₂ + 4 b₃ ∈ Fin 8` of a bit triple. -/
def deBruijnAffineIndex (b1 b2 b3 : Bool) : Fin 8 :=
  ⟨(if b1 then 1 else 0) +
      2 * (if b2 then 1 else 0) +
      4 * (if b3 then 1 else 0), by
        cases b1 <;> cases b2 <;> cases b3 <;> simp⟩

@[simp] theorem deBruijnAffineMaps_affineIndex
    {s k : ℕ} (S q : Polynomial (ZMod 2)) (b1 b2 b3 : Bool) :
    deBruijnAffineMaps (s := s) (k := k) S q
        (deBruijnAffineIndex b1 b2 b3) =
      deBruijnAffineMap (s := s) (k := k) S q b1 b2 b3 := by
  cases b1 <;> cases b2 <;> cases b3 <;>
    simp [deBruijnAffineMaps, deBruijnAffineIndex]

/-- The index of the affine map that carries the embedding of `v` to the embedding of its
`branch`-neighbor: its bits are the remainder carry bit, the new first bit, and the old last
bit. -/
def deBruijnAffineNeighborIndex {s k : ℕ} (S : Polynomial (ZMod 2))
    [NeZero k] (v : WrappedDeBruijnVertex k (2 ^ s - 1)) (branch : Bool) : Fin 8 :=
  deBruijnAffineIndex
    (remainderCarryBit S v.2.val)
    (deBruijnAffineSecondBit (v.1 (lastBit : Fin k)) branch)
    (v.1 (lastBit : Fin k))

theorem wordPolynomial_neighbor_transition
    {s k : ℕ} [NeZero k] (w : Fin k → Bool) (branch : Bool) :
    wordPolynomial s
        (if branch then toggleFirst (cyclicShift w) else cyclicShift w) =
      Polynomial.X * wordPolynomial s w +
        Polynomial.C (boolCoefficient
          (deBruijnAffineSecondBit (w (lastBit : Fin k)) branch)) *
          Polynomial.X ^ (s + 1) +
      Polynomial.C (boolCoefficient (w (lastBit : Fin k))) *
          Polynomial.X ^ (s + k + 1) := by
  have htwoPoly : (2 : Polynomial (ZMod 2)) = 0 := by
    have hdouble (p : Polynomial (ZMod 2)) : p + p = 0 := by
      ext d
      simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
      let : CharP (ZMod 2) 2 := ZMod.charP 2
      exact CharTwo.add_self_eq_zero _
    calc
      (2 : Polynomial (ZMod 2)) = 1 + 1 := by ring
      _ = 0 := hdouble 1
  cases branch <;> cases hlast : w (lastBit : Fin k) <;>
    simp [wordPolynomial_toggleFirst, wordPolynomial_cyclicShift,
      deBruijnAffineSecondBit, boolCoefficient, hlast] <;>
    ring_nf; simp [htwoPoly]

theorem polynomial_add_self_eq_zero (p : Polynomial (ZMod 2)) :
    p + p = 0 := by
  ext d
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
  let : CharP (ZMod 2) 2 := ZMod.charP 2
  exact CharTwo.add_self_eq_zero _

theorem quotientRepresentative_neighbor_transition
    {s k : ℕ} {S : Polynomial (ZMod 2)} [NeZero k]
    [NeZero (2 ^ s - 1)] (hS : S.Monic) (hSdeg : S.natDegree = s)
    (hs : 1 < s) (hperiod : S ∣ (Polynomial.X ^ (2 ^ s - 1) - 1))
    (v : WrappedDeBruijnVertex k (2 ^ s - 1)) (branch : Bool) :
    Polynomial.X * quotientRepresentative (s := s) S v.1 v.2.val +
        Polynomial.C (boolCoefficient (remainderCarryBit S v.2.val)) * S +
        Polynomial.C (boolCoefficient
          (deBruijnAffineSecondBit (v.1 (lastBit : Fin k)) branch)) *
          Polynomial.X ^ (s + 1) +
        Polynomial.C (boolCoefficient (v.1 (lastBit : Fin k))) *
          Polynomial.X ^ (s + k + 1) =
      quotientRepresentative (s := s) S
        (if branch then toggleFirst (cyclicShift v.1) else cyclicShift v.1)
        (wrappedNext v.2).val := by
  simp only [quotientRepresentative, mul_add]
  rw [remainder_transition_wrapped hS hSdeg hs hperiod v.2,
    wordPolynomial_neighbor_transition v.1 branch]
  linear_combination
    polynomial_add_self_eq_zero
      (Polynomial.C (boolCoefficient (remainderCarryBit S v.2.val)) * S)

/-- The affine map that sends the embedding of `v` to the embedding of its `branch`-neighbor. -/
def deBruijnAffineNeighborMap {s k : ℕ} (S q : Polynomial (ZMod 2))
    [NeZero k] (v : WrappedDeBruijnVertex k (2 ^ s - 1)) (branch : Bool) :
    AffineMap (AdjoinRoot q) :=
  deBruijnAffineMaps (s := s) (k := k) S q
    (deBruijnAffineNeighborIndex S v branch)

/-- Neighbor covariance of the field embedding (Proposition 5.11): the affine map
`deBruijnAffineNeighborMap S q v branch` sends the embedding of `v` to the embedding of
`wrappedDeBruijnNeighbor branch v`. -/
theorem deBruijnAffine_neighbor_covariance
    {s k : ℕ} {S q : Polynomial (ZMod 2)} [NeZero k]
    [NeZero (2 ^ s - 1)] [Fact (Irreducible q)]
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 1 < s)
    (hperiod : S ∣ (Polynomial.X ^ (2 ^ s - 1) - 1))
    (v : WrappedDeBruijnVertex k (2 ^ s - 1)) (branch : Bool) :
    AffineMap.eval
        (deBruijnAffineNeighborMap S q v branch)
        (deBruijnFieldEmbedding (s := s) S q v.1 v.2.val) =
      deBruijnFieldEmbedding (s := s) S q
        (wrappedDeBruijnNeighbor branch v).1
        (wrappedDeBruijnNeighbor branch v).2.val := by
  simp only [deBruijnAffineNeighborMap, deBruijnAffineNeighborIndex,
    deBruijnAffineMaps_affineIndex]
  change
    AdjoinRoot.root q *
          AdjoinRoot.mk q (quotientRepresentative (s := s) S v.1 v.2.val) +
        AdjoinRoot.mk q
          (Polynomial.C (boolCoefficient (remainderCarryBit S v.2.val)) * S +
            Polynomial.C (boolCoefficient
              (deBruijnAffineSecondBit (v.1 (lastBit : Fin k)) branch)) *
              Polynomial.X ^ (s + 1) +
            Polynomial.C (boolCoefficient (v.1 (lastBit : Fin k))) *
              Polynomial.X ^ (s + k + 1)) =
      AdjoinRoot.mk q
        (quotientRepresentative (s := s) S
          (if branch then toggleFirst (cyclicShift v.1) else cyclicShift v.1)
          (wrappedNext v.2).val)
  have hpoly := quotientRepresentative_neighbor_transition
    (s := s) (k := k) hS hSdeg hs hperiod v branch
  calc
    _ = AdjoinRoot.mk q
          (Polynomial.X * quotientRepresentative (s := s) S v.1 v.2.val) +
        AdjoinRoot.mk q
          (Polynomial.C (boolCoefficient (remainderCarryBit S v.2.val)) * S +
            Polynomial.C (boolCoefficient
              (deBruijnAffineSecondBit (v.1 (lastBit : Fin k)) branch)) *
              Polynomial.X ^ (s + 1) +
            Polynomial.C (boolCoefficient (v.1 (lastBit : Fin k))) *
              Polynomial.X ^ (s + k + 1)) := by
      rw [AdjoinRoot.root, ← (AdjoinRoot.mk q).map_mul]
    _ = AdjoinRoot.mk q
          (Polynomial.X * quotientRepresentative (s := s) S v.1 v.2.val +
            (Polynomial.C (boolCoefficient (remainderCarryBit S v.2.val)) * S +
              Polynomial.C (boolCoefficient
                (deBruijnAffineSecondBit (v.1 (lastBit : Fin k)) branch)) *
                Polynomial.X ^ (s + 1) +
              Polynomial.C (boolCoefficient (v.1 (lastBit : Fin k))) *
                Polynomial.X ^ (s + k + 1))) := by
      rw [← (AdjoinRoot.mk q).map_add]
    _ = _ := by
      apply congrArg (AdjoinRoot.mk q)
      simpa [add_assoc] using hpoly

end
end
end PCP.BenSassonSudan
