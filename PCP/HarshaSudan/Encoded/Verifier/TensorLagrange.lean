import PCP.HarshaSudan.Encoded.Verifier.ArbitraryGridLagrange
import PCP.HarshaSudan.Encoded.Verifier.FrontierWeights
import Mathlib.Tactic

/-!
# Tensor Lagrange factors

The Lagrange basis polynomial of the product grid `S^r` at a node `(h_0, …, h_{r-1})` is the
product `∏_i L_{h_i}(z_i)` of one-dimensional Lagrange factors. `hsTensorFactorProgram r`
computes this product at the point `z` read from a tape, for the node whose index `j` has base-`N`
digits `h_i`. The number `r` of coordinates is a fixed parameter, so the program performs `r` field
multiplications. Both programs are in `FP`, and `hsTensorFactorProgram_reflect` proves the
output correct.
-/

open scoped BigOperators

namespace PCP.HarshaSudan
section
namespace HSArbitraryGridProduct

open PCP.HarshaSudan.BinaryPolynomial Polynomial UniqueGames.DKKMS


/-- The `i`-th factor `L_h(z_i)` of the tensor Lagrange factor. On input
`wirePair lower (wirePair N (wirePair j flatZ))` it reads the `i`-th field slot `z_i` of `flatZ`, takes the
`i`-th base-`N` digit `h = ⌊j / N^i⌋ mod N` of the unary index `j`, and applies
`gridLagrangeProgram`. Since `i` is a fixed parameter, the unary word for `N^i` has polynomial
length. -/
def hsTensorFactorCoordinateProgram (i : ℕ) (ctrl : List Bool) : List Bool :=
  let lower := wirePairPrefix ctrl
  let N := wirePairPrefix (wirePairSuffix ctrl)
  let j := wirePairPrefix (wirePairSuffix (wirePairSuffix ctrl))
  let flatZ := wirePairSuffix (wirePairSuffix (wirePairSuffix ctrl))
  let z := frontierFieldSlot lower.length flatZ i
  let h := List.replicate (j.length / N.length ^ i % N.length) true
  gridLagrangeProgram (wirePair lower (wirePair N (wirePair z h)))

attribute [local irreducible] gridLagrangeProgram

/-- Correctness of `hsTensorFactorCoordinateProgram`: for `j < k ≤ N ^ r` and `i < r`, its output
decodes to the Lagrange basis polynomial of the canonical grid at the `i`-th coordinate of the
`j`-th grid tuple, evaluated at the decoded `i`-th field slot of `flatZ`. -/
theorem hsTensorFactorCoordinateProgram_reflect (lower N flatZ : List Bool)
    {k r : ℕ} (j : Fin k) (i : Fin r)
    [Fact (Irreducible (modulus lower))]
    [DecidableEq (AdjoinRoot (modulus lower))]
    (hdegree : 0 < lower.length) (hN : 0 < N.length)
    (hcap : N.length ≤ 2 ^ lower.length)
    (hk : k ≤ N.length ^ r) :
    let bits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    let E := canonicalGridTupleEmbedding bits hcap hk
    let zWord := frontierFieldSlot lower.length flatZ i.val
    AdjoinRoot.mk (modulus lower) (decode
      (hsTensorFactorCoordinateProgram i.val
        (wirePair lower (wirePair N (wirePair (List.replicate j.val true) flatZ))))) =
      Polynomial.eval (AdjoinRoot.mk (modulus lower) (decode zWord))
        (Lagrange.basis (canonicalGrid bits hcap) id (E j i).val) := by
  intro bits E zWord
  let h : Fin N.length :=
    ⟨j.val / N.length ^ i.val % N.length, Nat.mod_lt _ hN⟩
  simp only [hsTensorFactorCoordinateProgram, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair, List.length_replicate]
  rw [gridLagrangeProgram_reflect lower N zWord hdegree hcap h]
  congr 1

/-- The tensor Lagrange factor `∏_{i < r} L_{h_i}(z_i)` of the node with index `j`, computed as an
`r`-fold product of `hsTensorFactorCoordinateProgram` outputs. -/
def hsTensorFactorProgram : ℕ → List Bool → List Bool
  | 0, _ => [true]
  | r + 1, ctrl =>
      frontierGraphModularMul (wirePairPrefix ctrl)
        (hsTensorFactorProgram r ctrl) (hsTensorFactorCoordinateProgram r ctrl)

open Cslib.AffineDisperser.Li in
theorem frontierHSTensorWeight_eq_legacy (lower tape N : List Bool) (rank r : ℕ)
    (hsize : 0 < N.length) (hcap : N.length ≤ 2 ^ lower.length)
    [Fact (Irreducible (modulus lower))] :
    AdjoinRoot.mk (modulus lower) (decode (frontierHSTensorWeight lower tape N.length rank r)) =
      AdjoinRoot.mk (modulus lower) (decode (hsTensorFactorProgram r
        (wirePair lower (wirePair N (wirePair (List.replicate rank true) tape))))) := by
  let ctrl := wirePair lower (wirePair N (wirePair (List.replicate rank true) tape))
  change _ = AdjoinRoot.mk (modulus lower) (decode (hsTensorFactorProgram r ctrl))
  induction r with
  | zero => rfl
  | succ i ih =>
    simp only [frontierHSTensorWeight, hsTensorFactorProgram, ctrl, wirePairPrefix_wirePair,
      frontierGraphModularMul_reflect] at *
    rw [ih, frontierHSGridLagrange_eq_legacy lower _ N _ hsize hcap]
    simp only [hsTensorFactorCoordinateProgram,
      wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]

theorem hsTensorFactorProgram_length_le (r : ℕ) (ctrl : List Bool) :
    (hsTensorFactorProgram r ctrl).length ≤
      max 1 (wirePairPrefix ctrl).length := by
  cases r with
  | zero => simp [hsTensorFactorProgram]
  | succ r =>
      change (frontierGraphModularMul (wirePairPrefix ctrl)
        (hsTensorFactorProgram r ctrl) (hsTensorFactorCoordinateProgram r ctrl)).length ≤ _
      exact (frontierGraphModularMul_length_le _ _ _).trans
        (Nat.le_max_right _ _)

set_option maxHeartbeats 1200000 in
/-- Correctness of `hsTensorFactorProgram`: for `j < k ≤ N ^ r`, its output decodes to
`∏_{i < r} L_{(E j i)}(z_i)`, where `E j` is the `j`-th grid tuple and `z_i` the decoded `i`-th
field slot of `flatZ`. -/
theorem hsTensorFactorProgram_reflect (r : ℕ) (lower N flatZ : List Bool)
    {k : ℕ} (j : Fin k)
    [Fact (Irreducible (modulus lower))]
    [DecidableEq (AdjoinRoot (modulus lower))]
    (hdegree : 0 < lower.length) (hN : 0 < N.length)
    (hcap : N.length ≤ 2 ^ lower.length)
    (hk : k ≤ N.length ^ r) :
    let bits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    let E := canonicalGridTupleEmbedding bits hcap hk
    AdjoinRoot.mk (modulus lower) (decode
      (hsTensorFactorProgram r
        (wirePair lower (wirePair N (wirePair (List.replicate j.val true) flatZ))))) =
      ∏ i : Fin r,
        Polynomial.eval
          (AdjoinRoot.mk (modulus lower) (decode
            (frontierFieldSlot lower.length flatZ i.val)))
          (Lagrange.basis (canonicalGrid bits hcap) id (E j i).val) := by
  intro bits E
  let ctrl := wirePair lower (wirePair N (wirePair (List.replicate j.val true) flatZ))
  let factor : Fin r → AdjoinRoot (modulus lower) := fun i =>
    Polynomial.eval
      (AdjoinRoot.mk (modulus lower) (decode
        (frontierFieldSlot lower.length flatZ i.val)))
      (Lagrange.basis (canonicalGrid bits hcap) id (E j i).val)
  have hprefix : ∀ n : ℕ, ∀ hn : n ≤ r,
      AdjoinRoot.mk (modulus lower)
        (decode (hsTensorFactorProgram n ctrl)) =
        ∏ i : Fin n, factor (Fin.castLE hn i) := by
    intro n
    induction n with
    | zero =>
        intro hn
        simp [hsTensorFactorProgram, decode, bit]
    | succ n ih =>
        intro hn
        have hn' : n ≤ r := Nat.le_of_lt (lt_of_lt_of_le (Nat.lt_succ_self n) hn)
        have hi : n < r := lt_of_lt_of_le (Nat.lt_succ_self n) hn
        let last : Fin r := ⟨n, hi⟩
        rw [hsTensorFactorProgram]
        rw [show wirePairPrefix ctrl = lower by simp [ctrl]]
        rw [frontierGraphModularMul_reflect, ih hn']
        have hlast := hsTensorFactorCoordinateProgram_reflect
          lower N flatZ j last hdegree hN hcap hk
        change AdjoinRoot.mk (modulus lower)
          (decode (hsTensorFactorCoordinateProgram n ctrl)) = factor last at hlast
        rw [hlast, Fin.prod_univ_castSucc]
        congr 1
  have h := hprefix r (Nat.le_refl r)
  simpa only [Fin.castLE_refl] using h

end HSArbitraryGridProduct
end
end PCP.HarshaSudan
