import PCP.HarshaSudan.Encoded.Verifier.TensorLagrange
import PCP.HarshaSudan.Encoded.Verifier.FrontierWeights
import PCP.HarshaSudan.Encoded.MIP.FrontierTape
import Mathlib.Tactic

/-!
# The interpolating variety `𝒱⁽⁰⁾` at a point, computed in `FP`

The grid low-degree extension of an assignment `a` on nodes `E j` evaluates at `z` to
`∑_j a_j ∏_t L_{E j t}(z_t)` (`assignmentLagrange_eval`). `hsWeightedV0Program` computes this sum
for one coordinate of the points read from a tape, visiting the nodes once each in rank order.
It is in `FP`, and `hsWeightedV0Program_varietyZero` identifies its value as a coordinate of the
interpolating variety `varietyZero` evaluated at `z`.
-/

open scoped BigOperators

namespace PCP.HarshaSudan
section

/-- The grid low-degree extension of the assignment `a` on the nodes `E j` evaluates at `z` to
`∑_j a_j ∏_t L_{E j t}(z_t)`, a sum of products of one-dimensional Lagrange factors. -/
theorem assignmentLagrange_eval {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (r k : ℕ) (E : Fin k ↪ (Fin r → S))
    (a : Fin k → F) (z : Fin r → F) :
    MvPolynomial.eval z (PCP.lowDegreeExtensionOfAssignment S r k E a) =
      ∑ j : Fin k, a j * ∏ t : Fin r,
        Polynomial.eval (z t) (Lagrange.basis S id (E j t : F)) := by
  classical
  let g := fun y : Fin r → S =>
    Function.extend E a (fun _ => 0) y *
      MvPolynomial.eval z (DHK.ReedMuller.LDE.gridPointIndicator S y)
  have hsum : ∑ y : Fin r → S, g y = ∑ j : Fin k, g (E j) := by
    calc
      _ = ∑ y ∈ Finset.univ.image E, g y := by
        apply (Finset.sum_subset (Finset.subset_univ _ ) ?_).symm
        intro y hy hnot
        have hout : y ∉ Set.range E := by
          intro ⟨j, hj⟩
          exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
        simp [g, Function.extend_apply' _ _ _ hout]
      _ = ∑ j : Fin k, g (E j) := by
        rw [Finset.sum_image]
        intro i hi j hj h
        exact E.injective h
  unfold PCP.lowDegreeExtensionOfAssignment DHK.ReedMuller.LDE.gridInterpolation
  rw [map_sum]
  simp only [map_mul, MvPolynomial.eval_C]
  change (∑ y : Fin r → S, g y) = _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp [g]
  rw [E.injective.extend_apply, DHK.ReedMuller.LDE.eval_gridPointIndicator]

end
end PCP.HarshaSudan

namespace PCP.HarshaSudan
section
namespace HSArbitraryGridProduct

open PCP.HarshaSudan.BinaryPolynomial Polynomial Cslib.AffineDisperser.Li UniqueGames.DKKMS


open Cslib.AffineDisperser.Li in
theorem frontierHSWeightedColumn_value (r : ℕ) (lower tape matrix : List Bool)
    (size rows stride column : ℕ) :
    let phi := AdjoinRoot.mk (modulus lower)
    phi (decode (frontierHSWeightedColumn r lower tape matrix size rows stride column)) =
      ∑ i ∈ Finset.range rows, phi (decode (frontierFieldSlot lower.length matrix
        (i * stride + column))) * phi (decode (frontierHSTensorWeight lower tape size i r)) := by
  let phi := AdjoinRoot.mk (modulus lower)
  have hadd (a b : List Bool) : phi (decode (polyAdd a b)) = phi (decode a) + phi (decode b) := by
    rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd, map_add,
      frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode]
  have hmul (a b : List Bool) :
      phi (decode (frontierGraphModularMul lower a b)) = phi (decode a) * phi (decode b) := by
    unfold frontierGraphModularMul
    rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode,
      polyOfBits_polyMul, map_mul, frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode]
  have hmod (a : List Bool) : phi (decode (polyMod a (lower ++ [true]))) = phi (decode a) := by
    rw [frontierRemainder_decode, mk_mod]
  change phi (decode (frontierHSWeightedColumn r lower tape matrix size rows stride column)) = _
  induction rows with
  | zero => simp [frontierHSWeightedColumn, phi, decode]
  | succ n ih =>
    unfold frontierHSWeightedColumn at ih ⊢
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hmod, hadd, hmul, ih, Finset.sum_range_succ]

/-- One step of `hsWeightedV0Program`. The state is `wirePair input (wirePair cursor acc)`, where `input` is
`wirePair lower (wirePair N (wirePair k (wirePair stride (wirePair column (wirePair flatZ matrix)))))`, `cursor` is a
unary node index `j`, and `acc` a field element. The step adds `x_{j, column} · ∏_t L_{h_t}(z_t)`
to `acc` and increments `j`, where `x_{j, column}` is the field slot of `matrix` at position
`j · stride + column` and the product is `hsTensorFactorProgram`. -/
def hsWeightedV0Step (r : ℕ) (state : List Bool) : List Bool :=
  let input := wirePairPrefix state
  let cursor := wirePairPrefix (wirePairSuffix state)
  let accumulator := wirePairSuffix (wirePairSuffix state)
  let lower := wirePairPrefix input
  let N := wirePairPrefix (wirePairSuffix input)
  let rest := wirePairSuffix (wirePairSuffix input)
  let stride := wirePairPrefix (wirePairSuffix rest)
  let column := wirePairPrefix (wirePairSuffix (wirePairSuffix rest))
  let flatZ := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix rest)))
  let matrix := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix rest)))
  let value := frontierFieldSlot lower.length matrix (cursor.length * stride.length + column.length)
  let factor := hsTensorFactorProgram r
    (wirePair lower (wirePair N (wirePair cursor flatZ)))
  let term := frontierGraphModularMul lower value factor
  let next := polyAdd accumulator term
  wirePair input (wirePair (cursor ++ [true]) next)

/-- Runs `hsWeightedV0Step` `k` times from cursor `0` and accumulator `0`, and returns
`∑_{j < k} x_{j, column} · ∏_t L_{h_t(j)}(z_t)`, visiting each node index once in increasing
order. -/
def hsWeightedV0Program (r : ℕ) (input : List Bool) : List Bool :=
  let rest := wirePairSuffix (wirePairSuffix input)
  let k := wirePairPrefix rest
  let final := (hsWeightedV0Step r)^[k.length]
    (wirePair input (wirePair [] []))
  wirePairSuffix (wirePairSuffix final)

attribute [local irreducible] hsTensorFactorProgram frontierGraphModularMul

theorem hsWeightedV0Step_length (r : ℕ)
    (input cursor accumulator : List Bool)
    (hacc : accumulator.length ≤ (wirePairPrefix input).length) :
    (wirePairSuffix (wirePairSuffix (hsWeightedV0Step r
      (wirePair input (wirePair cursor accumulator))))).length ≤
        (wirePairPrefix input).length := by
  simp only [hsWeightedV0Step, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  exact (length_polyAdd_le _ _).trans (max_le hacc (frontierGraphModularMul_length_le _ _ _))

theorem hsWeightedV0Step_value (r : ℕ)
    (input cursor accumulator : List Bool) :
    let lower := wirePairPrefix input
    let N := wirePairPrefix (wirePairSuffix input)
    let rest := wirePairSuffix (wirePairSuffix input)
    let stride := wirePairPrefix (wirePairSuffix rest)
    let column := wirePairPrefix (wirePairSuffix (wirePairSuffix rest))
    let flatZ := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix rest)))
    let matrix := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix rest)))
    let value := frontierFieldSlot lower.length matrix (cursor.length * stride.length + column.length)
    let factor := hsTensorFactorProgram r
      (wirePair lower (wirePair N (wirePair cursor flatZ)))
    AdjoinRoot.mk (modulus lower)
      (decode (wirePairSuffix (wirePairSuffix (hsWeightedV0Step r
        (wirePair input (wirePair cursor accumulator)))))) =
      AdjoinRoot.mk (modulus lower) (decode accumulator) +
        AdjoinRoot.mk (modulus lower) (decode value) *
          AdjoinRoot.mk (modulus lower) (decode factor) := by
  dsimp only
  simp only [hsWeightedV0Step, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [decode_frontierPolyAdd, map_add, frontierGraphModularMul_reflect]

theorem hsWeightedV0Iter_state (r : ℕ) (input : List Bool) (n : ℕ) :
    let state := (hsWeightedV0Step r)^[n] (wirePair input (wirePair [] []))
    state = wirePair input
      (wirePair (List.replicate n true) (wirePairSuffix (wirePairSuffix state))) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [hsWeightedV0Step, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
      rw [← List.replicate_one (a := true),
        List.replicate_append_replicate]

theorem hsWeightedV0Iter_length (r : ℕ) (input : List Bool) (n : ℕ) :
    (wirePairSuffix (wirePairSuffix ((hsWeightedV0Step r)^[n]
      (wirePair input (wirePair [] []))))).length ≤
      (wirePairPrefix input).length := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      rw [hsWeightedV0Iter_state r input n]
      exact hsWeightedV0Step_length r input (List.replicate n true)
        (wirePairSuffix (wirePairSuffix ((hsWeightedV0Step r)^[n]
          (wirePair input (wirePair [] []))))) ih

attribute [local irreducible] hsWeightedV0Step

theorem hsWeightedV0Iter_value (r : ℕ) (input : List Bool) (n : ℕ) :
    let lower := wirePairPrefix input
    let N := wirePairPrefix (wirePairSuffix input)
    let rest := wirePairSuffix (wirePairSuffix input)
    let stride := wirePairPrefix (wirePairSuffix rest)
    let column := wirePairPrefix (wirePairSuffix (wirePairSuffix rest))
    let flatZ := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix rest)))
    let matrix := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix rest)))
    AdjoinRoot.mk (modulus lower) (decode (wirePairSuffix (wirePairSuffix
      ((hsWeightedV0Step r)^[n] (wirePair input (wirePair [] [])))))) =
      ∑ j : Fin n,
        AdjoinRoot.mk (modulus lower) (decode
          (frontierFieldSlot lower.length matrix (j.val * stride.length + column.length))) *
        AdjoinRoot.mk (modulus lower) (decode
          (hsTensorFactorProgram r
            (wirePair lower (wirePair N (wirePair (List.replicate j.val true) flatZ))))) := by
  induction n with
  | zero =>
      dsimp only
      simp only [Function.iterate_zero, id_eq, wirePairSuffix_wirePair]
      change AdjoinRoot.mk _ (0 : Polynomial (ZMod 2)) = 0
      exact map_zero _
  | succ n ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply', hsWeightedV0Iter_state r input n]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hstep := hsWeightedV0Step_value r input
        (List.replicate n true)
        (wirePairSuffix (wirePairSuffix ((hsWeightedV0Step r)^[n]
          (wirePair input (wirePair [] [])))))
      dsimp only at hstep
      rw [hstep, ih]
      simp only [List.length_replicate]

theorem hsWeightedV0Program_value (r : ℕ) (input : List Bool) :
    let lower := wirePairPrefix input
    let N := wirePairPrefix (wirePairSuffix input)
    let rest := wirePairSuffix (wirePairSuffix input)
    let k := wirePairPrefix rest
    let stride := wirePairPrefix (wirePairSuffix rest)
    let column := wirePairPrefix (wirePairSuffix (wirePairSuffix rest))
    let flatZ := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix rest)))
    let matrix := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix rest)))
    AdjoinRoot.mk (modulus lower)
      (decode (hsWeightedV0Program r input)) =
      ∑ j : Fin k.length,
        AdjoinRoot.mk (modulus lower) (decode
          (frontierFieldSlot lower.length matrix (j.val * stride.length + column.length))) *
        AdjoinRoot.mk (modulus lower) (decode
          (hsTensorFactorProgram r
            (wirePair lower (wirePair N (wirePair (List.replicate j.val true) flatZ))))) := by
  dsimp only
  simp only [hsWeightedV0Program]
  exact hsWeightedV0Iter_value r input
    (wirePairPrefix (wirePairSuffix (wirePairSuffix input))).length

theorem frontierHSWeightedColumn_eq_legacy (r : ℕ) (lower tape matrix N : List Bool)
    (rows stride column : ℕ) (hsize : 0 < N.length) (hcap : N.length ≤ 2 ^ lower.length)
    [Fact (Irreducible (modulus lower))] :
    AdjoinRoot.mk (modulus lower)
      (decode (frontierHSWeightedColumn r lower tape matrix N.length rows stride column)) =
    AdjoinRoot.mk (modulus lower) (decode (hsWeightedV0Program r
      (wirePair lower (wirePair N (wirePair (List.replicate rows false)
        (wirePair (List.replicate stride false) (wirePair (List.replicate column false)
          (wirePair tape matrix)))))))) := by
  rw [frontierHSWeightedColumn_value]
  let input := wirePair lower (wirePair N (wirePair (List.replicate rows false)
    (wirePair (List.replicate stride false) (wirePair (List.replicate column false) (wirePair tape matrix)))))
  let term (lo : List Bool) (i : ℕ) :=
      AdjoinRoot.mk (modulus lo)
        (decode (frontierFieldSlot lower.length matrix (i * stride + column))) *
        AdjoinRoot.mk (modulus lo)
          (decode (hsTensorFactorProgram r (wirePair lower (wirePair N
            (wirePair (List.replicate i true) tape)))))
  let P (lo : List Bool) : Prop :=
    AdjoinRoot.mk (modulus lo) (decode (hsWeightedV0Program r input)) =
      ∑ i ∈ Finset.range rows, term lo i
  have h := hsWeightedV0Program_value r input
  dsimp only at h
  simp only [input, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate] at h
  rw [Fin.sum_univ_eq_sum_range (term (wirePairPrefix input)) _] at h
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate] at h
  change P (wirePairPrefix input) at h
  have he : wirePairPrefix input = lower := by simp [input]
  have h' : P lower := he ▸ h
  dsimp only [P, input, term] at h'
  rw [h']
  apply Finset.sum_congr rfl
  intro i _
  rw [frontierHSTensorWeight_eq_legacy lower tape N i r hsize hcap]

/-- With `N ≤ 2 ^ deg` grid points and `k ≤ N ^ r` nodes, `hsWeightedV0Program` computes the `i`-th
coordinate of the interpolating variety `varietyZero S E x` through the `k` points `x` read from
the tape `R` (each with `stride` coordinates), evaluated at the point `z` read from the tape `Z`. -/
theorem hsWeightedV0Program_varietyZero (r : ℕ)
    (lower Nword : List Bool) (N k stride : ℕ) (i : Fin stride)
    (Z : RandTape (lower.length * r))
    (R : RandTape (lower.length * (k * stride)))
    [Fact (Irreducible (modulus lower))]
    [DecidableEq (AdjoinRoot (modulus lower))]
    (hdegree : 0 < lower.length) (hNword : Nword.length = N)
    (hN : 0 < N) (hcap : N ≤ 2 ^ lower.length)
    (hk : k ≤ N ^ r) :
    let bits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    let S := canonicalGrid bits hcap
    let E := canonicalGridTupleEmbedding bits hcap hk
    let x : Fin k → Fin stride → AdjoinRoot (modulus lower) :=
      fun j v => bits (mipTapeSlots lower.length (k * stride) R
        ⟨j.val * stride + v.val, by
          calc
            j.val * stride + v.val < j.val * stride + stride :=
              Nat.add_lt_add_left v.isLt _
            _ = (j.val + 1) * stride := by ring
            _ ≤ k * stride := Nat.mul_le_mul_right stride
              (Nat.succ_le_of_lt j.isLt)⟩)
    let z : Fin r → AdjoinRoot (modulus lower) :=
      fun t => bits (mipTapeSlots lower.length r Z t)
    let input := wirePair lower (wirePair Nword
      (wirePair (List.replicate k false)
        (wirePair (List.replicate stride false)
          (wirePair (List.replicate i.val false)
            (wirePair (List.ofFn Z) (List.ofFn R))))))
    AdjoinRoot.mk (modulus lower)
      (decode (hsWeightedV0Program r input)) =
      MvPolynomial.eval z (varietyZero S E x i) := by
  subst N
  intro bits S E x z input
  have hv := hsWeightedV0Program_value r input
  have hlo : wirePairPrefix input = lower := by simp [input]
  have hkk : (wirePairPrefix (wirePairSuffix (wirePairSuffix input))).length = k := by simp [input]
  rw [hlo] at hv
  dsimp only at hv
  rw [hkk] at hv
  simp only [input, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate] at hv
  rw [hv]
  change _ = MvPolynomial.eval z
    (PCP.lowDegreeExtensionOfAssignment S r k E (fun j => x j i))
  rw [PCP.HarshaSudan.assignmentLagrange_eval]
  apply Finset.sum_congr rfl
  intro j hj
  have hslotIndex : j.val * stride + i.val < k * stride := by
    calc
      j.val * stride + i.val < j.val * stride + stride :=
        Nat.add_lt_add_left i.isLt _
      _ = (j.val + 1) * stride := by ring
      _ ≤ k * stride := Nat.mul_le_mul_right stride
        (Nat.succ_le_of_lt j.isLt)
  let slot : Fin (k * stride) := ⟨j.val * stride + i.val, hslotIndex⟩
  have hslot : AdjoinRoot.mk (modulus lower) (decode
      (frontierFieldSlot lower.length (List.ofFn R) slot.val)) = x j i := by
    rw [frontierFieldSlot_reflect R slot]
    rfl
  have htensor := hsTensorFactorProgram_reflect r lower
    Nword (List.ofFn Z) j hdegree hN hcap hk
  rw [hslot, htensor]
  congr 1
  apply Finset.prod_congr rfl
  intro t ht
  rw [frontierFieldSlot_reflect Z t]
  congr 1

end HSArbitraryGridProduct
end
end PCP.HarshaSudan
