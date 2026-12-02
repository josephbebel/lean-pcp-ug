import PCP.HarshaSudan.Encoded.PrimeField.Arithmetic
import PCP.HarshaSudan.Encoded.Cube.PrimeGrid
import Mathlib.LinearAlgebra.Lagrange
import PCP.HarshaSudan.Encoded.PrimeField.FrontierLagrange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts

/-!
# Polynomial-time evaluation of the Lagrange basis on the prime cube grid

For the grid `primeCubeGrid q k = {0, …, k-1} ⊆ ZMod q`, `primeLagrangeValue q k a x` computes
the Lagrange basis polynomial of the node `a` at an arbitrary field point `x` (on or off the
grid) as a product of `k` factors. The product is computed by a loop that reduces modulo `q`
at every step (`primeProduct_unaryFn`), so no intermediate value is exponentially large in unary.
`primeLagrangeValue_zmod` identifies the result with mathlib's `Lagrange.basis`.
-/

namespace PCP.HarshaSudan
open UniqueGames.DKKMS
open scoped BigOperators

/-- Iterating the step map of the modular product loop. The state `n * Q + r` (with
`Q = max 2 q`) stores the current index `n` and the running residue `r`; after `n` steps from `1`
the state is `n * Q + (∏ i < n, f i) % Q`. -/
theorem primeProduct_iterate (q : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ((fun state =>
      (state/(max 2 q)+1)*(max 2 q) +
        ((state%(max 2 q))*f (state/(max 2 q)))%(max 2 q))^[n]) 1 =
      n*(max 2 q) + (∏ i ∈ Finset.range n, f i)%(max 2 q) := by
  let Q := max 2 q
  have hQ : 0 < Q := by dsimp only [Q]; omega
  have hQone : 1 < Q := by dsimp only [Q]; omega
  have hdiv (n r : ℕ) (hr : r < Q) : (n*Q+r)/Q = n := by
    rw [Nat.mul_comm n Q, Nat.add_comm, Nat.add_mul_div_left _ _ hQ,
      Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmod (n r : ℕ) (hr : r < Q) : (n*Q+r)%Q = r := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply, Finset.prod_range_zero,
      Nat.zero_mul, Nat.zero_add]
    exact (Nat.mod_eq_of_lt hQone).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change ((n*Q+(∏ i ∈ Finset.range n, f i)%Q)/Q+1)*Q +
      (((n*Q+(∏ i ∈ Finset.range n, f i)%Q)%Q)*
        f ((n*Q+(∏ i ∈ Finset.range n, f i)%Q)/Q))%Q = _
    rw [hdiv _ _ (Nat.mod_lt _ hQ), hmod _ _ (Nat.mod_lt _ hQ), Finset.prod_range_succ]
    congr 1
    change _ = (∏ i ∈ Finset.range n, f i)*f n%Q
    simp only [Nat.mul_mod, Nat.mod_mod]

/-- If `q`, `n` and the factors `f z i` are polynomial-time numbers, so is the product
`(∏ i < n z, f z i) % max 2 (q z)`. It is computed by iterating the modular step of
`primeProduct_iterate`, so the loop state stays at most `(n z + 1) * max 2 (q z)`. -/
theorem primeLagrangeFactor_zmod {q : ℕ} [Fact q.Prime] (a x b : ZMod q) :
    primeLagrangeFactor q a.val x.val b.val =
      (if b = a then 1 else (a-b)⁻¹*(x-b)).val := by
  by_cases h : b = a
  · subst b
    simp [primeLagrangeFactor, ZMod.val_one]
  · have hv : b.val ≠ a.val := fun hv => h (ZMod.val_injective q hv)
    simp only [primeLagrangeFactor, hv, h, ↓reduceIte]
    rw [primeRingValue_zmod .sub x b, primeRingValue_zmod .sub a b,
      primeInverseValue_zmod, primeRingValue_zmod .mul]
    simp only [PrimeRingOp.eval, mul_comm]


/-- The program computing `primeLagrangeValue q k a x` in unary from the input
`wirePair q (wirePair k (wirePair a x))`, all four numbers given in unary. -/
def primeLagrangeProgram (z : List Bool) : List Bool :=
  List.replicate (primeLagrangeValue (wirePairPrefix z).length (wirePairPrefix (wirePairSuffix z)).length
    (wirePairPrefix (wirePairSuffix (wirePairSuffix z))).length (wirePairSuffix (wirePairSuffix (wirePairSuffix z))).length) true

/-- `primeLagrangeValue` is mathlib's Lagrange basis of the prime cube grid, at every field point
`x`, including points off the grid. -/
theorem primeLagrangeValue_zmod {q k : ℕ} [Fact q.Prime] (hcap : k ≤ q)
    (a : Fin k) (x : ZMod q) :
    primeLagrangeValue q k a.val x.val =
      (Polynomial.eval x (Lagrange.basis (primeCubeGrid q k hcap) id
        (primeCubeGridEquiv q k hcap a).val)).val := by
  let av : ZMod q := (a.val : ZMod q)
  have hnode : (primeCubeGridEquiv q k hcap a).val = av := rfl
  rw [hnode]
  have hva : av.val = a.val := ZMod.val_natCast_of_lt (a.isLt.trans_le hcap)
  have hfactor (j : Fin k) :
      ((primeLagrangeFactor q a.val x.val j.val : ℕ) : ZMod q) =
        if (j.val : ZMod q) = av then 1 else (av-(j.val : ZMod q))⁻¹*(x-(j.val : ZMod q)) := by
    have hvj : (j.val : ZMod q).val = j.val :=
      ZMod.val_natCast_of_lt (j.isLt.trans_le hcap)
    rw [← hva, ← hvj, primeLagrangeFactor_zmod, ZMod.natCast_zmod_val]
    simp only [ZMod.natCast_zmod_val]
  have hprod :
      (((∏ j ∈ Finset.range k, primeLagrangeFactor q a.val x.val j) : ℕ) : ZMod q) =
        ∏ b ∈ primeCubeGrid q k hcap,
          if b = av then 1 else (av-b)⁻¹*(x-b) := by
    rw [primeCubeGrid, Finset.prod_map, Nat.cast_prod, ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun j _ => hfactor j
  have hmem : av ∈ primeCubeGrid q k hcap := (primeCubeGridEquiv q k hcap a).property
  have hbasis : (Polynomial.eval x (Lagrange.basis (primeCubeGrid q k hcap) id av)) =
      ∏ b ∈ primeCubeGrid q k hcap, if b = av then 1 else (av-b)⁻¹*(x-b) := by
    rw [Lagrange.basis, Polynomial.eval_prod]
    rw [← Finset.prod_erase_mul _ _ hmem]
    simp only [ite_true, mul_one]
    apply Finset.prod_congr rfl
    intro b hb
    have hne := (Finset.mem_erase.mp hb).1
    simp only [hne, ↓reduceIte, Lagrange.basisDivisor, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, id_eq]
  have hv := congrArg ZMod.val (hprod.trans hbasis.symm)
  simpa only [ZMod.val_natCast, primeLagrangeValue,
    max_eq_right (Fact.out : q.Prime).two_le] using hv

theorem primeLagrangeProgram_zmod {q k : ℕ} [Fact q.Prime] (hcap : k ≤ q)
    (qword kword : List Bool) (hq : qword.length = q) (hk : kword.length = k)
    (a : Fin k) (x : ZMod q) :
    primeLagrangeProgram (wirePair qword (wirePair kword
        (wirePair (List.replicate a.val false) (List.replicate x.val false)))) =
      List.replicate (Polynomial.eval x (Lagrange.basis (primeCubeGrid q k hcap) id
        (primeCubeGridEquiv q k hcap a).val)).val true := by
  simp only [primeLagrangeProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    hq, hk, primeLagrangeValue_zmod hcap]

end PCP.HarshaSudan
