import PCP.HarshaSudan.Encoded.PrimeField.Indicator
import PCP.HarshaSudan.AroraSudan.Lemma5
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts

/-!
# Polynomial-time evaluation of univariate and bivariate polynomials over `ZMod q`

`primePolynomialValue` and `primeBivariateValue` evaluate a polynomial whose coefficients are
listed as fixed-width field words, using modular powers `primePowerValue`, and are
polynomial-time computable. The `_zmod` theorems identify the results with the evaluation of
the polynomials that `decodeCoefficientBox` builds from the same coefficients. The offset and
the number of coefficients are given in unary.
-/

namespace PCP.HarshaSudan
open AroraSudan
open scoped BigOperators

/-- The value at `x` of the univariate polynomial of degree `< n` whose coefficient of `X^e` is
coordinate `offset + e` of the encoded word `coeffs`, reduced modulo `max 2 q`. -/
def primePolynomialValue (q n : ℕ) (coeffs : List Bool) (offset x : ℕ) : ℕ :=
  (∑ e ∈ Finset.range n,
    primeRingValue .mul q (primeCoordinateValue q coeffs (offset+e))
      (primePowerValue q x e))%(max 2 q)

theorem frontierPrimePolynomialValue_eq (q n : ℕ) (coeffs : List Bool) (offset x : ℕ) :
    frontierPrimePolynomialValue q n coeffs offset x = primePolynomialValue q n coeffs offset x := by
  simp only [frontierPrimePolynomialValue, primePolynomialValue, frontierPrimeCoordinateValue_eq]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primePolynomialValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q n offset x : α → ℕ} {coeffs : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hn : ComputableInPolyTime n enc Turing.MultiTapeTM.encUnary)
    (ho : ComputableInPolyTime offset enc Turing.MultiTapeTM.encUnary)
    (hx : ComputableInPolyTime x enc encNat) (hc : ComputableInPolyTime coeffs enc encBits) :
    ComputableInPolyTime (fun a => primePolynomialValue (q a) (n a) (coeffs a) (offset a) (x a))
      enc encNat := by
  exact (frontierPrimePolynomialValue_computableInPolyTime hq hn ho hx hc).of_enc_eq fun _ => by
    rw [frontierPrimePolynomialValue_eq]

theorem primePolynomialValue_zmod {q : ℕ} [Fact q.Prime]
    (D offset : ℕ) (coeffs : List Bool) (x : ZMod q) :
    primePolynomialValue q (D+1) coeffs offset x.val =
      (MvPolynomial.eval (fun _ : Fin 1 => x) (decodeCoefficientBox
        (fun e : PolynomialCoeffBox 1 D =>
          (primeCoordinateValue q coeffs (offset+(e 0).val) : ZMod q)))).val := by
  rw [eval_decodeCoefficientBox_one x D
    (fun e : Fin (D+1) => (primeCoordinateValue q coeffs (offset+e.val) : ZMod q)),fieldHornerValue_eq_sum]
  have hc :
      ((∑ e ∈ Finset.range (D+1), primeRingValue .mul q
          (primeCoordinateValue q coeffs (offset+e)) (primePowerValue q x.val e) : ℕ) : ZMod q) =
        ∑ e : Fin (D+1), (primeCoordinateValue q coeffs (offset+e.val) : ZMod q)*x^e.val := by
    rw [Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro e _
    simp only [primeRingValue,max_eq_right (Fact.out : q.Prime).two_le,ZMod.natCast_mod,
      Nat.cast_mul,primePowerValue_zmod,ZMod.natCast_zmod_val]
  have hv := congrArg ZMod.val hc
  simpa only [primePolynomialValue,max_eq_right (Fact.out : q.Prime).two_le,ZMod.val_natCast] using hv

/-- The value at `(x, y)` of the bivariate polynomial with `n × n` coefficients, where the
coefficient of `X^i Y^j` is coordinate `i * n + j` of `coeffs`, reduced modulo `max 2 q`. -/
def primeBivariateValue (q n : ℕ) (coeffs : List Bool) (x y : ℕ) : ℕ :=
  (∑ i ∈ Finset.range n, primeRingValue .mul q
    (primePolynomialValue q n coeffs (i*n) y) (primePowerValue q x i))%(max 2 q)

theorem frontierPrimeBivariateValue_eq (q n : ℕ) (coeffs : List Bool) (x y : ℕ) :
    frontierPrimeBivariateValue q n coeffs x y = primeBivariateValue q n coeffs x y := by
  simp only [frontierPrimeBivariateValue, primeBivariateValue, frontierPrimePolynomialValue_eq]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeBivariateValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q n x y : α → ℕ} {coeffs : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hn : ComputableInPolyTime n enc Turing.MultiTapeTM.encUnary)
    (hx : ComputableInPolyTime x enc encNat) (hy : ComputableInPolyTime y enc encNat)
    (hc : ComputableInPolyTime coeffs enc encBits) :
    ComputableInPolyTime (fun a => primeBivariateValue (q a) (n a) (coeffs a) (x a) (y a))
      enc encNat := by
  exact (frontierPrimeBivariateValue_computableInPolyTime hq hn hx hy hc).of_enc_eq fun _ => by
    rw [frontierPrimeBivariateValue_eq]

theorem primeBivariateValue_zmod {q : ℕ} [Fact q.Prime]
    (d : ℕ) (coeffs : List Bool) (coords : Fin 2 → ZMod q) :
    primeBivariateValue q (d+1) coeffs (coords 0).val (coords 1).val =
      (MvPolynomial.eval coords (decodeCoefficientBox
        (fun e : PolynomialCoeffBox 2 d =>
          (primeCoordinateValue q coeffs ((e 0).val*(d+1)+(e 1).val) : ZMod q)))).val := by
  rw [← nestedFieldHornerValue_eq_eval_decodeCoefficientBox_two,fieldHornerValue_eq_sum]
  have hc :
      ((∑ i ∈ Finset.range (d+1), primeRingValue .mul q
          (primePolynomialValue q (d+1) coeffs (i*(d+1)) (coords 1).val)
          (primePowerValue q (coords 0).val i) : ℕ) : ZMod q) =
        ∑ i : Fin (d+1),
          fieldHornerValue (coords 1) d (fun j =>
            (primeCoordinateValue q coeffs (i.val*(d+1)+j.val) : ZMod q)) * coords 0^i.val := by
    rw [Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [primePolynomialValue_zmod,eval_decodeCoefficientBox_one (coords 1) d
      (fun j : Fin (d+1) => (primeCoordinateValue q coeffs (i.val*(d+1)+j.val) : ZMod q)),primePowerValue_zmod,
      primeRingValue_zmod .mul,ZMod.natCast_zmod_val]
    rfl
  have hv := congrArg ZMod.val hc
  simpa only [primeBivariateValue,max_eq_right (Fact.out : q.Prime).two_le,ZMod.val_natCast,
    bivariateCoeffBox_zero,bivariateCoeffBox_one] using hv

end PCP.HarshaSudan
