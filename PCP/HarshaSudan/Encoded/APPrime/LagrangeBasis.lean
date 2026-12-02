import PCP.HarshaSudan.Encoded.FrontierField.Eval
import PCP.HarshaSudan.Encoded.APPrime.FrontierWeightedScan
import UniqueGames.DKKMS.WirePair
import PCP.HarshaSudan.Encoded.BinaryField.PrimitiveOrder
import PCP.HarshaSudan.Encoded.APPrimeGrid.Enum
import PCP.HarshaSudan.Encoded.Graph.GaloisProgram
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# The characteristic-two Lagrange basis at an arbitrary outer point

Over a binary field `H` embedded in `F` by `ι`, the Lagrange basis polynomial of the grid `ι(H)`
at the node `ι a` is `1 + (X + ι a)^(|H|-1)` (`gridLagrangeBasis_charTwo`).
`lagrangeBasisProgram` evaluates this closed form on encoded field elements, and
`lagrangeBasisProgram_reflect` identifies its output with `Lagrange.basis (gridOf ι) id (ι h)`
evaluated at an arbitrary point `x` of the outer field.
-/

namespace PCP.HarshaSudan
section

open Polynomial

/-- Over an embedded binary finite field, each Lagrange point indicator has
the Frobenius form `1 + (X + h)^(|H|-1)`. This is an equality of polynomials, not only of their
values on the interpolation grid. -/
theorem gridLagrangeBasis_charTwo {H F : Type*}
    [Field H] [Fintype H] [CharP H 2]
    [Field F] [DecidableEq F] [CharP F 2]
    (ι : H →+* F) (a : H) :
    Lagrange.basis (gridOf ι) id (ι a) =
      1 + (X + C (ι a)) ^ (Fintype.card H - 1) := by
  let q := Fintype.card H
  have hq : 1 < q := Fintype.one_lt_card
  have ha : ι a ∈ gridOf ι := mem_gridOf ι a
  have hdeg₁ : (Lagrange.basis (gridOf ι) id (ι a)).natDegree = q - 1 := by
    rw [Lagrange.natDegree_basis (by intro x hx y hy h; exact h) ha]
    simp [q]
  have hdeg₂ : (1 + (X + C (ι a)) ^ (q - 1) : Polynomial F).natDegree ≤ q - 1 := by
    have h := natDegree_add_le (1 : Polynomial F) ((X + C (ι a)) ^ (q - 1))
    rw [natDegree_one] at h
    have hp := natDegree_pow_le (p := X + C (ι a)) (n := q - 1)
    rw [natDegree_X_add_C, mul_one] at hp
    omega
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (gridOf ι)
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨c, _, rfl⟩
    by_cases hc : c = a
    · subst c
      have hbasis : eval (ι a) (Lagrange.basis (gridOf ι) id (ι a)) = 1 := by
        simpa only [id_eq] using
          (Lagrange.eval_basis_self (s := gridOf ι) (v := id)
            (i := ι a) (by intro x hx y hy h; exact h) ha)
      rw [hbasis]
      simp only [eval_add, eval_one, eval_pow, eval_X, eval_C]
      rw [CharTwo.add_self_eq_zero]
      have hpos : Fintype.card H - 1 ≠ 0 := by dsimp [q] at hq; omega
      simp [hpos]
    · have hca : ι c ≠ ι a := fun h => hc (ι.injective h)
      have hdiff : c + a ≠ 0 := by
        intro hz
        have hc0 : a + c = a + a := by
          rw [add_comm a c, hz, CharTwo.add_self_eq_zero]
        exact hc (add_left_cancel hc0)
      have hpow := FiniteField.pow_card_sub_one_eq_one (c + a) hdiff
      have hmap : (ι c + ι a) ^ (Fintype.card H - 1) = (1 : F) := by
        rw [← map_add, ← map_pow, hpow, map_one]
      have hbasis : eval (ι c) (Lagrange.basis (gridOf ι) id (ι a)) = 0 := by
        simpa only [id_eq] using
          (Lagrange.eval_basis_of_ne (s := gridOf ι) (v := id)
            (i := ι a) (j := ι c) (by exact Ne.symm hca) (mem_gridOf ι c))
      rw [hbasis]
      simp only [eval_add, eval_one, eval_pow, eval_X, eval_C, hmap]
      exact (CharTwo.add_self_eq_zero (1 : F)).symm
  · rw [hdeg₁]
    have hcard : (gridOf ι).card = q := by simp [q]
    rw [hcard]
    dsimp [q] at hdeg₂ hq ⊢
    omega

end
end PCP.HarshaSudan

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan Polynomial UniqueGames.DKKMS

/-- Computes `1 + (x + h(β))^(2^|inner| - 1)` modulo `modulus outer`.  The input is
`wirePair (wirePair outer (wirePair inner beta)) (wirePair (wirePair h x) cap)`: `h` is a binary coefficient word for
an inner grid element, `x` is an arbitrary outer quotient word, and `cap` is a list of length at
least `2^|inner|`, which bounds the computation of the exponent. -/
def lagrangeBasisProgram (z : List Bool) : List Bool :=
  let control := wirePairPrefix z
  let outer := wirePairPrefix control
  let rest := wirePairSuffix control
  let inner := wirePairPrefix rest
  let beta := wirePairSuffix rest
  let data := wirePairSuffix z
  let h := wirePairPrefix (wirePairPrefix data)
  let x := wirePairSuffix (wirePairPrefix data)
  let cap := wirePairSuffix data
  frontierLagrangeBasis outer beta h x inner.length cap.length

theorem lagrangeBasisProgram_length_le (inner outer beta h x cap : List Bool) :
    (lagrangeBasisProgram
      (wirePair (wirePair outer (wirePair inner beta)) (wirePair (wirePair h x) cap))).length ≤
        outer.length := by
  simp only [lagrangeBasisProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  exact frontierRemainder_length_le outer _

open Cslib Cslib.AffineDisperser.Li in
theorem frontierLagrangeBasis_value (outer beta h x : List Bool) (degree cap : ℕ)
    (hc : 2 ^ degree ≤ cap) :
    AdjoinRoot.mk (modulus outer) (decode (frontierLagrangeBasis outer beta h x degree cap)) =
      1 + (AdjoinRoot.mk (modulus outer) (decode x) +
        aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (decode h)) ^ (2 ^ degree - 1) := by
  let φ := AdjoinRoot.mk (modulus outer)
  have hadd (a b : List Bool) : φ (decode (polyAdd a b)) = φ (decode a) + φ (decode b) := by
    rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd,
      frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_add]
  have hone : φ (decode [true]) = 1 := by simp [φ, decode, bit]
  let delta := polyAdd x (frontierEval outer beta h)
  have hp (n : ℕ) :
      φ (decode ((frontierGraphModularMul outer delta)^[n] [true])) =
        (φ (decode delta)) ^ n := by
    induction n with
    | zero => simpa using hone
    | succ n ih =>
      rw [Function.iterate_succ_apply', frontierGraphModularMul, frontierRemainder_decode]
      change AdjoinRoot.mk (modulus outer) _ = _
      rw [mk_mod, ← frontierPolyOfBits_eq_decode, polyOfBits_polyMul,
        frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_mul]
      change φ (decode delta) * _ = _
      rw [ih, pow_succ']
  unfold frontierLagrangeBasis
  rw [Nat.min_eq_right hc, frontierRemainder_decode, mk_mod]
  change φ (decode (polyAdd [true] ((frontierGraphModularMul outer delta)^[2 ^ degree - 1]
    [true]))) = _
  rw [hadd, hone, hp]
  dsimp only [delta]
  rw [hadd, show φ (decode (frontierEval outer beta h)) = _ from frontierEval_reflect outer beta h]

/-- The value of `lagrangeBasisProgram` in the outer quotient field: when
`2^|inner| ≤ |cap|`, it is `1 + (x + h(β))^(2^|inner| - 1)`. -/
theorem lagrangeBasisProgram_value (inner outer beta h x cap : List Bool)
    (hcap : 2 ^ inner.length ≤ cap.length) :
    AdjoinRoot.mk (modulus outer)
      (decode (lagrangeBasisProgram
        (wirePair (wirePair outer (wirePair inner beta)) (wirePair (wirePair h x) cap)))) =
    1 + (AdjoinRoot.mk (modulus outer) (decode x) +
      aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (decode h)) ^
        (2 ^ inner.length - 1) := by
  simp only [lagrangeBasisProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  exact frontierLagrangeBasis_value outer beta h x inner.length cap.length hcap

/-- The output of `lagrangeBasisProgram` is the Lagrange basis polynomial of the grid `ι(H)` at
the node `ι h`, evaluated at an arbitrary outer point `x`; this is the one-variable factor of the
paper's tensor-product interpolation. -/
theorem lagrangeBasisProgram_reflect (inner outer beta h x cap : List Bool)
    [Fact (Irreducible (modulus inner))]
    [Fact (Irreducible (modulus outer))]
    [Fintype (AdjoinRoot (modulus inner))]
    [DecidableEq (AdjoinRoot (modulus outer))]
    [CharP (AdjoinRoot (modulus inner)) 2]
    [CharP (AdjoinRoot (modulus outer)) 2]
    (hcard : Fintype.card (AdjoinRoot (modulus inner)) = 2 ^ inner.length)
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta))
      (modulus inner) = 0)
    (hcap : 2 ^ inner.length ≤ cap.length) :
    let ι := (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    AdjoinRoot.mk (modulus outer)
      (decode (lagrangeBasisProgram
        (wirePair (wirePair outer (wirePair inner beta)) (wirePair (wirePair h x) cap)))) =
      Polynomial.eval (AdjoinRoot.mk (modulus outer) (decode x))
        (Lagrange.basis (gridOf ι) id
          (ι (AdjoinRoot.mk (modulus inner) (decode h)))) := by
  let ι := (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
  have hlift : ι (AdjoinRoot.mk (modulus inner) (decode h)) =
      aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (decode h) := by
    change (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
        (AdjoinRoot.mk (modulus inner) (decode h)) = _
    erw [AdjoinRoot.liftAlgHom_mk]
  change _ = Polynomial.eval _
    (Lagrange.basis (gridOf ι) id
      (ι (AdjoinRoot.mk (modulus inner) (decode h))))
  rw [gridLagrangeBasis_charTwo ι (AdjoinRoot.mk (modulus inner) (decode h))]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [lagrangeBasisProgram_value inner outer beta h x cap hcap, ← hlift, ← hcard]

end BinaryPolynomial
end
end PCP.HarshaSudan
