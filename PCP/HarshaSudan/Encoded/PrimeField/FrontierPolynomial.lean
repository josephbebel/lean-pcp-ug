import PCP.HarshaSudan.Encoded.PrimeField.FrontierArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Evaluation of prime-field coefficient words through Frontier. -/

namespace PCP.HarshaSudan

open scoped BigOperators

/-- Coordinate `i` of an encoded vector: the `i`-th block of width `⌈log₂ (max 2 q)⌉` of `bits`,
decoded with `frontierPrimeDecodeValue` (malformed blocks decode to `0`). -/
def frontierPrimeCoordinateValue (q : ℕ) (bits : List Bool) (i : ℕ) : ℕ :=
  let width := Nat.clog 2 (max 2 q)
  frontierPrimeDecodeValue q ((bits.drop (i*width)).take width)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPrimeCoordinateValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q i : α → ℕ} {bits : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hi : ComputableInPolyTime i enc Turing.MultiTapeTM.encUnary)
    (hb : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun x => frontierPrimeCoordinateValue (q x) (bits x) (i x)) enc encNat := by
  have hw := binary_clog_two.comp (unary_to_binary.comp (unary_max' (const 2) hq))
  exact frontierPrimeDecodeValue_computableInPolyTime hq
    (bitsTakeWithInput (bitsDropWithInput hb (unary_mul' hi hw)) hw)

/-- The value at `x` of the univariate polynomial of degree `< n` whose coefficient of `X^e` is
coordinate `offset + e` of the encoded word `coeffs`, reduced modulo `max 2 q`. -/
def frontierPrimePolynomialValue (q n : ℕ) (coeffs : List Bool) (offset x : ℕ) : ℕ :=
  (∑ e ∈ Finset.range n,
    primeRingValue .mul q (frontierPrimeCoordinateValue q coeffs (offset+e))
      (primePowerValue q x e))%(max 2 q)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeSum_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q n : α → ℕ} {term : α → ℕ → ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc Turing.MultiTapeTM.encUnary)
    (ht : ComputableInPolyTime (fun x : α × ℕ => term x.1 x.2)
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encNat) :
    ComputableInPolyTime (fun x => (∑ i ∈ Finset.range (n x), term x i) % max 2 (q x))
      enc encNat := by
  let state := Turing.MultiTapeTM.encPair enc encNat
  have hstate := fst state Turing.MultiTapeTM.encUnary
  have hi := snd state Turing.MultiTapeTM.encUnary
  have hQ := binary_max' (const 2) hq
  have hstep := primeRingValue_computableInPolyTime .add (hq.comp hstate.fst')
    hstate.snd' (ht.comp (hstate.fst'.prod hi))
  have hfold : ComputableInPolyTime (fun x => (List.range (n x)).foldl
      (fun acc i => primeRingValue .add (q x) acc (term x i)) 0) enc encNat := by
    refine foldlWith_of_bounded_growth (id' (encIn := enc)) (unary_range' hn)
      (const (encOut := encNat) 0) hstep hQ.polyBounded_length ?_
    intro a acc j _
    refine (length_encNat_mono ?_).trans (Nat.le_add_left _ _)
    exact (Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 2) (le_max_left 2 (q a)))).le
  have heq (a : α) (k : ℕ) : (List.range k).foldl
      (fun acc i => primeRingValue .add (q a) acc (term a i)) 0 =
      (∑ i ∈ Finset.range k, term a i) % max 2 (q a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]
      simp only [primeRingValue, Nat.mod_add_mod]
  rw [← funext (fun a => heq a (n a))]
  exact hfold

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPrimePolynomialValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q n offset x : α → ℕ} {coeffs : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hn : ComputableInPolyTime n enc Turing.MultiTapeTM.encUnary)
    (ho : ComputableInPolyTime offset enc Turing.MultiTapeTM.encUnary)
    (hx : ComputableInPolyTime x enc encNat) (hc : ComputableInPolyTime coeffs enc encBits) :
    ComputableInPolyTime (fun a => frontierPrimePolynomialValue (q a) (n a) (coeffs a) (offset a) (x a))
      enc encNat := by
  have ha := fst enc Turing.MultiTapeTM.encUnary
  have he := snd enc Turing.MultiTapeTM.encUnary
  have hq' := hq.comp ha
  have hQ := unary_to_binary.comp (unary_max' (const 2) hq')
  have hp := binary_powMod (hx.comp ha) (unary_to_binary.comp he) hQ
    (fun a => lt_of_lt_of_le (by decide : 0 < 2) (le_max_left 2 (q a.1)))
  have hcoeff := frontierPrimeCoordinateValue_computableInPolyTime hq'
    (unary_add' (ho.comp ha) he) (hc.comp ha)
  have hterm : ComputableInPolyTime (fun a : α × ℕ => primeRingValue .mul (q a.1)
      (frontierPrimeCoordinateValue (q a.1) (coeffs a.1) (offset a.1 + a.2))
      (primePowerValue (q a.1) (x a.1) a.2))
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encNat := by
    simpa only [primePowerValue_eq_pow_mod, Function.comp_def] using
      primeRingValue_computableInPolyTime .mul (unary_to_binary.comp hq') hcoeff hp
  exact primeSum_computableInPolyTime (unary_to_binary.comp hq) hn hterm

/-- The value at `(x, y)` of the bivariate polynomial with `n × n` coefficients, where the
coefficient of `X^i Y^j` is coordinate `i * n + j` of `coeffs`, reduced modulo `max 2 q`. -/
def frontierPrimeBivariateValue (q n : ℕ) (coeffs : List Bool) (x y : ℕ) : ℕ :=
  (∑ i ∈ Finset.range n, primeRingValue .mul q
    (frontierPrimePolynomialValue q n coeffs (i*n) y) (primePowerValue q x i))%(max 2 q)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPrimeBivariateValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q n x y : α → ℕ} {coeffs : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hn : ComputableInPolyTime n enc Turing.MultiTapeTM.encUnary)
    (hx : ComputableInPolyTime x enc encNat) (hy : ComputableInPolyTime y enc encNat)
    (hc : ComputableInPolyTime coeffs enc encBits) :
    ComputableInPolyTime (fun a => frontierPrimeBivariateValue (q a) (n a) (coeffs a) (x a) (y a))
      enc encNat := by
  have ha := fst enc Turing.MultiTapeTM.encUnary
  have hi := snd enc Turing.MultiTapeTM.encUnary
  have hq' := hq.comp ha
  have hn' := hn.comp ha
  have hQ := unary_to_binary.comp (unary_max' (const 2) hq')
  have hp := binary_powMod (hx.comp ha) (unary_to_binary.comp hi) hQ
    (fun a => lt_of_lt_of_le (by decide : 0 < 2) (le_max_left 2 (q a.1)))
  have hinner := frontierPrimePolynomialValue_computableInPolyTime hq' hn'
    (unary_mul' hi hn') (hy.comp ha) (hc.comp ha)
  have hterm : ComputableInPolyTime (fun a : α × ℕ => primeRingValue .mul (q a.1)
      (frontierPrimePolynomialValue (q a.1) (n a.1) (coeffs a.1) (a.2 * n a.1) (y a.1))
      (primePowerValue (q a.1) (x a.1) a.2))
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encNat := by
    simpa only [primePowerValue_eq_pow_mod, Function.comp_def] using
      primeRingValue_computableInPolyTime .mul (unary_to_binary.comp hq') hinner hp
  exact primeSum_computableInPolyTime (unary_to_binary.comp hq) hn hterm

end PCP.HarshaSudan
