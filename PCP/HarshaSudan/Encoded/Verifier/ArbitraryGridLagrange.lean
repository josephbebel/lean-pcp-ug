import PCP.HarshaSudan.Encoded.Verifier.ArbitraryGridProduct
import PCP.HarshaSudan.Encoded.Verifier.FrontierWeights
import PCP.HarshaSudan.Encoded.Verifier.VanishingProduct
import PCP.HarshaSudan.Varieties
import Mathlib.Tactic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Lagrange basis polynomials on the canonical grid, computed in `FP`

In characteristic `2` the Lagrange basis polynomial of a finite set `S` at `h ∈ S` evaluates at `z`
to `∏_{q ∈ S, q ≠ h} (z + q) / ∏_{q ∈ S, q ≠ h} (h + q)` (`arbitraryGridLagrange_eval`).
`gridLagrangeProgram` computes this value for the canonical grid of the first `N` field elements
in coefficient order (`PCP.HarshaSudan.canonicalGrid`), which need not be a subfield, and
`gridLagrangeProgram_reflect` proves it correct.
-/

open scoped BigOperators

namespace PCP.HarshaSudan
section

/-- In characteristic `2`, the Lagrange basis polynomial of `S` at `h` evaluates at `z` to
`∏_{q ∈ S \ {h}} (z + q) / ∏_{q ∈ S \ {h}} (h + q)`. -/
theorem arbitraryGridLagrange_eval {F : Type*} [Field F] [DecidableEq F]
    [CharP F 2] (S : Finset F) (h z : F) :
    Polynomial.eval z (Lagrange.basis S id h) =
      (∏ q ∈ S.erase h, (z + q : F)) /
        (∏ q ∈ S.erase h, (h + q : F)) := by
  simp [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    CharTwo.sub_eq_add, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    div_eq_mul_inv, mul_comm]

theorem arbitraryGridLagrange_ranked {F : Type*} [Field F] [DecidableEq F]
    [CharP F 2] {N : ℕ} (s : Fin N ↪ F) (h : Fin N) (z : F) :
    Polynomial.eval z (Lagrange.basis (Finset.univ.image s) id (s h)) =
      (∏ q : Fin N, if q = h then 1 else z + s q) /
        (∏ q : Fin N, if q = h then 1 else s h + s q) := by
  rw [arbitraryGridLagrange_eval]
  have hprod (v : F) :
      (∏ q ∈ (Finset.univ.image s).erase (s h), (v + q : F)) =
        ∏ q : Fin N, if q = h then 1 else v + s q := by
    rw [← Finset.image_erase s.injective, Finset.prod_image]
    · rw [← Finset.prod_ite_mem_eq (Finset.univ.erase h)]
      apply Finset.prod_congr rfl
      intro q hq
      by_cases heq : q = h <;> simp [heq]
    · intro i hi j hj hij
      exact s.injective hij
  rw [hprod, hprod]

theorem arbitraryGridLagrange_denominator_ne_zero {F : Type*}
    [Field F] [CharP F 2] {N : ℕ} (s : Fin N ↪ F) (h : Fin N) :
    (∏ q : Fin N, if q = h then (1 : F) else s h + s q) ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro q hq
  by_cases heq : q = h
  · simp [heq]
  · rw [ite_eq_right heq, ← CharTwo.sub_eq_add, sub_ne_zero]
    exact fun hval => heq (s.injective hval).symm

end
end PCP.HarshaSudan

/-! ## The polynomial-time Lagrange factor program -/
namespace PCP.HarshaSudan
section
namespace HSArbitraryGridProduct

open PCP.HarshaSudan.BinaryPolynomial Polynomial UniqueGames.DKKMS


attribute [local irreducible] gridProductProgram frontierModularInverse
  frontierGraphModularMul

/-- The Lagrange factor `L_h(x) = ∏_{q ≠ h} (x + g_q) / ∏_{q ≠ h} (g_h + g_q)` over the canonical
grid `g_0, …, g_{N-1}`, computed in the field `𝔽₂[X]/(modulus lower)`. The input is
`wirePair lower (wirePair N (wirePair x h))`, where `N` and `h` are unary words whose lengths are the grid size
and the index, and `x` is a coefficient word; the output is the coefficient word of `L_h(x)`. -/
def gridLagrangeProgram (ctrl : List Bool) : List Bool :=
  let lower := wirePairPrefix ctrl
  let N := wirePairPrefix (wirePairSuffix ctrl)
  let x := wirePairPrefix (wirePairSuffix (wirePairSuffix ctrl))
  let h := wirePairSuffix (wirePairSuffix (wirePairSuffix ctrl))
  let hword := frontierHSNodeDigit lower.length N.length h.length 0
  let numerator := gridProductProgram (wirePair lower (wirePair N (wirePair x h)))
  let denominator := gridProductProgram (wirePair lower (wirePair N (wirePair hword h)))
  frontierGraphModularMul lower numerator (frontierModularInverse lower denominator)

open Cslib.AffineDisperser.Li in
theorem frontierHSGridLagrange_eq_legacy (lower y N : List Bool) (index : ℕ)
    (hsize : 0 < N.length) (hcap : N.length ≤ 2 ^ lower.length)
    [Fact (Irreducible (modulus lower))] :
    AdjoinRoot.mk (modulus lower) (decode (frontierHSGridLagrange lower y N.length index)) =
      AdjoinRoot.mk (modulus lower) (decode (gridLagrangeProgram
        (wirePair lower (wirePair N (wirePair y (List.replicate index true)))))) := by
  simp only [frontierHSGridLagrange, gridLagrangeProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    frontierHSNodeDigit, Nat.pow_zero, Nat.div_one, List.length_replicate,
    frontierGraphModularMul_reflect, frontierModularInverse_pow,
    HSVanishingProduct.frontierHSGridProduct_eq_legacy lower _ N index hsize hcap]

theorem gridLagrangeProgram_length_le (lower N x h : List Bool) :
    (gridLagrangeProgram (wirePair lower (wirePair N (wirePair x h)))).length ≤
      lower.length := by
  simp only [gridLagrangeProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  exact frontierGraphModularMul_length_le _ _ _

/-- Correctness of `gridLagrangeProgram`: when `modulus lower` is irreducible of positive degree
and `N ≤ 2 ^ deg`, the decoded output for index `h < N` is the Lagrange basis polynomial of the
canonical grid at its `h`-th point, evaluated at the decoded `x`. -/
theorem gridLagrangeProgram_reflect (lower N x : List Bool)
    [Fact (Irreducible (modulus lower))]
    [DecidableEq (AdjoinRoot (modulus lower))]
    (hdegree : 0 < lower.length) (hcap : N.length ≤ 2 ^ lower.length)
    (h : Fin N.length) :
    let bits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    AdjoinRoot.mk (modulus lower)
      (decode (gridLagrangeProgram
        (wirePair lower (wirePair N (wirePair x (List.replicate h.val true)))))) =
      Polynomial.eval (AdjoinRoot.mk (modulus lower) (decode x))
        (Lagrange.basis (PCP.HarshaSudan.canonicalGrid bits hcap) id
          (PCP.HarshaSudan.canonicalGridEmbedding bits hcap h)) := by
  classical
  let : CharP (AdjoinRoot (modulus lower)) 2 :=
    charP_of_injective_algebraMap
      (AdjoinRoot.coe_injective' (f := modulus lower)) 2
  intro bits
  let s := PCP.HarshaSudan.canonicalGridEmbedding bits hcap
  have hN : 0 < N.length := lt_of_le_of_lt (Nat.zero_le h.val) h.isLt
  have productValue (w excluded : List Bool) :
      AdjoinRoot.mk (modulus lower)
        (decode (gridProductProgram (wirePair lower (wirePair N (wirePair w excluded))))) =
        ∏ q : Fin N.length, if q.val = excluded.length then 1 else
          AdjoinRoot.mk (modulus lower) (decode w) + s q := by
    let ctrl := wirePair lower (wirePair N (wirePair w excluded))
    let : Fact (Irreducible (modulus (UniqueGames.DKKMS.wirePairPrefix ctrl))) :=
      ⟨by
        simp only [ctrl, wirePairPrefix_wirePair]
        exact Fact.out⟩
    have hp := gridProductProgram_value ctrl
    simp only [ctrl, wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hp
    let P (lo : List Bool) : Prop :=
      AdjoinRoot.mk (modulus lo)
        (decode (gridProductProgram ctrl)) =
      ∏ q ∈ Finset.range N.length,
        if q = excluded.length then 1 else
          AdjoinRoot.mk (modulus lo)
            (decode (Cslib.AffineDisperser.Li.polyAdd w
              (frontierHSNodeDigit lower.length N.length q 0)))
    change P (UniqueGames.DKKMS.wirePairPrefix ctrl) at hp
    have hlo : UniqueGames.DKKMS.wirePairPrefix ctrl = lower := by
      simp only [ctrl, wirePairPrefix_wirePair]
    have hpLower : P lower := Eq.mp (congrArg P hlo) hp
    dsimp only [P, ctrl] at hpLower
    rw [hpLower, ← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro q hq
    by_cases heq : q.val = excluded.length
    · simp [heq]
    · simp only [ite_eq_right heq]
      have hdigit : frontierHSNodeDigit lower.length N.length q.val 0 =
          List.ofFn ((boolFunIndex lower.length).symm (Fin.castLE hcap q)) := by
        simpa [Fin.castLE, frontierHSNodeDigit, Nat.mod_eq_of_lt q.isLt,
          Nat.mod_eq_of_lt (q.isLt.trans_le hcap)] using
          frontierGridDigit_eq_index lower.length q.val 0
      rw [hdigit, decode_frontierPolyAdd, map_add]
      rfl
  let hword := frontierHSNodeDigit lower.length N.length h.val 0
  have hwordValue : AdjoinRoot.mk (modulus lower) (decode hword) = s h := by
    unfold hword frontierHSNodeDigit
    simp only [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt h.isLt]
    have hdigit := frontierGridDigit_eq_index lower.length h.val 0
    simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (h.isLt.trans_le hcap)] at hdigit
    rw [hdigit]
    rfl
  let denominator := gridProductProgram
    (wirePair lower (wirePair N (wirePair hword (List.replicate h.val true))))
  have hden : AdjoinRoot.mk (modulus lower) (decode denominator) =
      ∏ q : Fin N.length, if q = h then 1 else s h + s q := by
    dsimp only [denominator]
    rw [productValue, hwordValue]
    simp only [List.length_replicate, Fin.ext_iff]
  have hdenNonzero : AdjoinRoot.mk (modulus lower) (decode denominator) ≠ 0 := by
    rw [hden]
    exact PCP.HarshaSudan.arbitraryGridLagrange_denominator_ne_zero s h
  have hnum := productValue x (List.replicate h.val true)
  simp only [List.length_replicate] at hnum
  have hformula := PCP.HarshaSudan.arbitraryGridLagrange_ranked s h
    (AdjoinRoot.mk (modulus lower) (decode x))
  simp only [PCP.HarshaSudan.canonicalGrid, Finset.map_eq_image] at ⊢
  simp only [gridLagrangeProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  rw [frontierGraphModularMul_reflect, hnum]
  rw [frontierModularInverse_reflect lower denominator hdegree hdenNonzero, hden]
  rw [hformula]
  simp only [Fin.ext_iff, div_eq_mul_inv]

end HSArbitraryGridProduct
end
end PCP.HarshaSudan
 
