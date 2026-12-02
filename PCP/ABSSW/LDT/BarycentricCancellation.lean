import PCP.ABSSW.LDT.Weighted

/-! Barycentric cancellation for powers and for coordinate slices of multivariate polynomials. -/

namespace PCP.ABSSW

open scoped BigOperators

variable {K : Type*} [Field K]

theorem weightedBarycentric_sum_pow_eq_zero {c : ℕ} (alpha : Fin (c + 2) ↪ K)
    (n : ℕ) (hn : n ≤ c) :
    ∑ i : Fin (c + 2), weightedBarycentricCoefficient alpha i *
      alpha i ^ n = 0 := by
  let P : Polynomial K := Polynomial.X ^ n
  have hdegree : P.degree < (Finset.univ : Finset (Fin (c + 2))).card := by
    rw [show P = Polynomial.X ^ n by rfl, Polynomial.degree_X_pow]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (show n < c + 2 by omega)
  have hcoeff := Lagrange.coeff_eq_sum alpha.injective.injOn
    (P := P) hdegree
  have hcoeff_zero : P.coeff ((Finset.univ : Finset (Fin (c + 2))).card - 1) = 0 := by
    rw [show P = Polynomial.X ^ n by rfl]
    simp only [Finset.card_univ, Fintype.card_fin, Polynomial.coeff_X_pow]
    have hne : c + 1 ≠ n := by omega
    simp [hne]
  rw [hcoeff_zero] at hcoeff
  simpa [P, weightedBarycentricCoefficient, div_eq_mul_inv,
    Polynomial.eval_X_pow, mul_comm] using hcoeff.symm

theorem weightedBarycentric_eval_update_sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι K) (i : ι) (d : ℕ)
    (hdeg : P.degreeOf i ≤ d) (alpha : Fin (d + 2) ↪ K) (x : ι → K) :
    ∑ a : Fin (d + 2), weightedBarycentricCoefficient alpha a *
      MvPolynomial.eval (Function.update x i (alpha a)) P = 0 := by
  simp_rw [MvPolynomial.eval_eq']
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s hs
  have hsdeg : s i ≤ d :=
    (MvPolynomial.monomial_le_degreeOf i hs).trans hdeg
  let tail : K := ∏ j ∈ (Finset.univ : Finset ι).erase i, x j ^ s j
  have hprod (a : Fin (d + 2)) :
      (∏ j : ι, Function.update x i (alpha a) j ^ s j) =
        alpha a ^ s i * tail := by
    rw [← Finset.prod_erase_mul (Finset.univ : Finset ι)
      (fun j => (Function.update x i (alpha a) j) ^ s j) (Finset.mem_univ i)]
    have htail :
        (∏ j ∈ (Finset.univ : Finset ι).erase i,
          (Function.update x i (alpha a) j) ^ s j) =
          ∏ j ∈ (Finset.univ : Finset ι).erase i, x j ^ s j := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [Function.update, (Finset.ne_of_mem_erase hj)]
    rw [htail]
    simp [Function.update, tail]
    ring
  have hfactor :
      (∑ a : Fin (d + 2), weightedBarycentricCoefficient alpha a *
        ((P).coeff (s) * ∏ j : ι,
          Function.update x i (alpha a) j ^ s j)) =
        (P).coeff (s) *
          ∑ a : Fin (d + 2), weightedBarycentricCoefficient alpha a *
            ∏ j : ι, Function.update x i (alpha a) j ^ s j := by
    calc
      (∑ a : Fin (d + 2), weightedBarycentricCoefficient alpha a *
          ((P).coeff (s) * ∏ j : ι,
            Function.update x i (alpha a) j ^ s j)) =
          ∑ a : Fin (d + 2), (P).coeff (s) *
            (weightedBarycentricCoefficient alpha a *
              ∏ j : ι, Function.update x i (alpha a) j ^ s j) := by
        apply Finset.sum_congr rfl
        intro a ha
        ring
      _ = (P).coeff (s) *
          ∑ a : Fin (d + 2), weightedBarycentricCoefficient alpha a *
            ∏ j : ι, Function.update x i (alpha a) j ^ s j := by
        rw [Finset.mul_sum]
  rw [hfactor]
  rw [show (∑ a : Fin (d + 2), weightedBarycentricCoefficient alpha a *
      ∏ j : ι, Function.update x i (alpha a) j ^ s j) =
        (∑ a : Fin (d + 2), weightedBarycentricCoefficient alpha a *
          alpha a ^ s i) * tail by
    calc
      (∑ a : Fin (d + 2), weightedBarycentricCoefficient alpha a *
          ∏ j : ι, Function.update x i (alpha a) j ^ s j) =
          ∑ a : Fin (d + 2),
            (weightedBarycentricCoefficient alpha a * alpha a ^ s i) * tail := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [hprod]
        ring
      _ = (∑ a : Fin (d + 2), weightedBarycentricCoefficient alpha a *
          alpha a ^ s i) * tail := by
        rw [Finset.sum_mul]]
  rw [weightedBarycentric_sum_pow_eq_zero alpha (s i) hsdeg]
  simp

end PCP.ABSSW
