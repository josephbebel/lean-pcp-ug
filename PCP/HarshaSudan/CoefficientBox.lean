import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Order
import Mathlib.Logic.Equiv.Fin.Basic

/-! The rectangular coefficient encoding for total-degree-bounded polynomials. -/

namespace PCP.HarshaSudan

noncomputable section

open scoped BigOperators

/-- The rectangular exponent box containing every monomial of total degree at most `dd`. -/
abbrev HSCoefficientBox (n dd : ℕ) := Fin n → Fin (dd + 1)

/-- Regard a bounded exponent vector as a multivariate monomial. -/
def hsCoefficientMonomial {n dd : ℕ} (e : HSCoefficientBox n dd) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ))

/-- Distinct coefficient-box positions denote distinct monomials. -/
theorem hsCoefficientMonomial_injective {n dd : ℕ} :
    Function.Injective (hsCoefficientMonomial : HSCoefficientBox n dd → Fin n →₀ ℕ) := by
  intro e e' h
  funext i
  apply Fin.ext
  have hi := DFunLike.congr_fun h i
  simpa [hsCoefficientMonomial] using hi

/-- Reconstruct a polynomial from the total-degree simplex inside a rectangular coefficient
box.  Coefficients outside the simplex are deliberately ignored; hence every raw Boolean answer
decodes to a polynomial satisfying Claim 12's degree bound. -/
def decodeHSCoefficientBox {K : Type*} [CommSemiring K] {n dd : ℕ}
    (coeffs : HSCoefficientBox n dd → K) : MvPolynomial (Fin n) K :=
  ∑ e, if (∑ i, (e i : ℕ)) ≤ dd then
    MvPolynomial.monomial (hsCoefficientMonomial e) (coeffs e)
  else 0

/-- Simplex decoding is unconditionally total-degree bounded, including on adversarial payloads. -/
theorem totalDegree_decodeHSCoefficientBox_le
    {K : Type*} [CommSemiring K] {n dd : ℕ}
    (coeffs : HSCoefficientBox n dd → K) :
    (decodeHSCoefficientBox coeffs).totalDegree ≤ dd := by
  classical
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e he
  by_cases hsimplex : (∑ i, (e i : ℕ)) ≤ dd
  · simp only [hsimplex, ite_true]
    calc
      (MvPolynomial.monomial (hsCoefficientMonomial e) (coeffs e)).totalDegree ≤
          (hsCoefficientMonomial e).sum (fun _ n => n) :=
        MvPolynomial.totalDegree_monomial_le _ _
      _ = ∑ i, (e i : ℕ) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        simp [hsCoefficientMonomial]
      _ ≤ dd := hsimplex
  · simp [hsimplex]

/-- Read the coefficient box of a polynomial. -/
def encodeHSCoefficientBox {K : Type*} [CommSemiring K] {n dd : ℕ}
    (P : MvPolynomial (Fin n) K) : HSCoefficientBox n dd → K :=
  fun e => (P).coeff ((hsCoefficientMonomial e))

/-- A total-degree-bounded polynomial is reconstructed exactly from its simplex coefficients. -/
theorem decodeHSCoefficientBox_encode
    {K : Type*} [Field K] [Fintype K] {n dd : ℕ}
    (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ dd) :
    decodeHSCoefficientBox (encodeHSCoefficientBox (dd := dd) P) = P := by
  classical
  ext s
  simp only [decodeHSCoefficientBox, encodeHSCoefficientBox,
    MvPolynomial.coeff_sum]
  by_cases hs : (P).coeff (s) = 0
  · rw [hs]
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hsimplex : (∑ i, (x i : ℕ)) ≤ dd
    · by_cases hxs : hsCoefficientMonomial x = s
      · simp [hsimplex, hxs, hs]
      · simp [hsimplex, hxs, Ne.symm hxs]
    · simp [hsimplex]
  · have hsupp : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hs
    have hsi : ∀ i, s i ≤ dd := fun i =>
      (by
        calc
          s i ≤ s.sum (fun _ e => e) := by
            have h := Finsupp.single_le_sum
              (g := fun (_ : Fin n) (e : ℕ) => e) s (fun _ e => Nat.zero_le e) i
            rw [Finsupp.sum_single_index (by rfl)] at h
            exact h
          _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hsupp
          _ ≤ dd := hP)
    let e : HSCoefficientBox n dd := fun i => ⟨s i, Nat.lt_succ_iff.mpr (hsi i)⟩
    have he : hsCoefficientMonomial e = s := by
      ext i
      simp [hsCoefficientMonomial, e]
    have hesum : (∑ i, (e i : ℕ)) ≤ dd := by
      calc
        ∑ i, (e i : ℕ) = (hsCoefficientMonomial e).sum (fun _ n => n) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          simp [hsCoefficientMonomial]
        _ = s.sum (fun _ n => n) := by rw [he]
        _ ≤ dd := (MvPolynomial.le_totalDegree hsupp).trans hP
    rw [Finset.sum_eq_single e]
    · simp [hesum, he]
    · intro x _ hx
      have hne : hsCoefficientMonomial x ≠ s := fun h =>
        hx (hsCoefficientMonomial_injective (h.trans he.symm))
      by_cases hsimplex : (∑ i, (x i : ℕ)) ≤ dd <;> simp [hsimplex, hne, hne.symm]
    · simp

/-- Canonical base-`dd+1` enumeration of coefficient slots. -/
def hsCoefficientBoxFinEquiv (n dd : ℕ) :
    HSCoefficientBox n dd ≃ Fin ((dd + 1) ^ n) :=
  finFunctionFinEquiv


/-- Evaluating `decodeHSCoefficientBox coeffs` at `x` equals the sum over the base-`(dd + 1)`
enumeration of the box of the terms of total degree at most `dd`. -/
theorem hsCoefficientBox_eval_rankSum {K : Type*} [CommSemiring K]
    (r dd : ℕ) (coeffs : HSCoefficientBox r dd → K) (x : Fin r → K) :
    (∑ j : Fin ((dd + 1) ^ r),
      if (∑ i, ((hsCoefficientBoxFinEquiv r dd).symm j i).val) ≤ dd then
        coeffs ((hsCoefficientBoxFinEquiv r dd).symm j) *
          ∏ i, x i ^ ((hsCoefficientBoxFinEquiv r dd).symm j i).val
      else 0) =
      MvPolynomial.eval x (decodeHSCoefficientBox coeffs) := by
  classical
  rw [decodeHSCoefficientBox, MvPolynomial.eval_sum]
  have hreindex := Fintype.sum_equiv (hsCoefficientBoxFinEquiv r dd).symm
    (fun j : Fin ((dd + 1) ^ r) =>
      if (∑ i, ((hsCoefficientBoxFinEquiv r dd).symm j i).val) ≤ dd then
        coeffs ((hsCoefficientBoxFinEquiv r dd).symm j) *
          ∏ i, x i ^ ((hsCoefficientBoxFinEquiv r dd).symm j i).val
      else 0)
    (fun a : HSCoefficientBox r dd =>
      if (∑ i, (a i).val) ≤ dd then coeffs a * ∏ i, x i ^ (a i).val else 0)
    (fun _ => rfl)
  rw [hreindex]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : (∑ i, (a i).val) ≤ dd
  · simp only [ha, ite_true, MvPolynomial.eval_monomial]
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
    simp [hsCoefficientMonomial]
  · simp [ha]

end
end PCP.HarshaSudan
