import PCP.HarshaSudan.Encoded.PrimeField.Interpolation
import PCP.HarshaSudan.Encoded.Cube.Routing
import PCP.HarshaSudan.Encoded.Cube.FrontierRank
import PCP.HarshaSudan.Encoded.Cube.FrontierCoefficients
import PCP.HarshaSudan.AroraSafra.Arithmetization

/-!
# Evaluating `χ̂ⱼ` and `ŝⱼ` of the placed cube circuit in `FP`

The arithmetization of the cube circuit (Arora–Safra §4.2.1) uses the grid interpolations
`Cube.chiHat` (the indicator that the `j`-th variable address of a cube point is the `j`-th literal
of its clause) and `Cube.sHat` (the polarity of that literal). A cube point of dimension
`4 mv` consists of four blocks of `mv` base-`k` digits: the clause address followed by three
variable addresses. `cubeExtensionProgram` evaluates either interpolation at a point of
`(ZMod q)^(4 mv)` as the weighted grid sum over all `k^(4 mv)` grid points, computing each
coefficient from the circuit code: the literal addresses are recomputed coordinate by coordinate
with `cubeLiteralCoordinateProgram`, and the polarities with `cubeTseitinLiteralProgram`.
`cubeExtensionProgram_chiHat` and `cubeExtensionProgram_sHat` identify the outputs with the
evaluations of `Cube.chiHat` and `Cube.sHat` for `placedCubeLiteral` and `placedCubePolarity`.
-/

namespace PCP.HarshaSudan
open AroraSafra UniqueGames.DKKMS
open UniqueGames.DKKMS
  (wirePair wirePairPrefix wirePairSuffix wirePairPrefix_wirePair wirePairSuffix_wirePair)
open PCP.DHK.ReedMuller.LDE
open scoped BigOperators


theorem cubeRankBlockValue_eq {F : Type} {H : Finset F} {k mv cap : ℕ}
    (e : Fin k ≃ H) (hk : 0 < k) (hbound : k^mv ≤ cap)
    (y : Cube.Addr H (4*mv)) (b : Fin 4) :
    cubeRankBlockValue k mv b.val (cubeRankEquiv e (4*mv) y).val cap =
      (cubeRankEquiv e mv (fun i => y (Cube.blockCoord mv b i))).val := by
  rw [cubeRankBlockValue, ← Fin.sum_univ_eq_sum_range]
  change _ = ∑ i : Fin mv, (e.symm (y (Cube.blockCoord mv b i))).val*k^i.val
  apply Finset.sum_congr rfl
  intro i _
  have hpow : k^i.val ≤ cap := (Nat.pow_le_pow_right hk i.isLt.le).trans hbound
  rw [min_eq_left hpow]
  have hindex : mv*b.val+i.val = (Cube.blockCoord mv b i).val := by
    change _ = i.val+mv*b.val
    omega
  rw [hindex]
  have hd := congrArg (fun f : Fin (4*mv) → Fin k => (f (Cube.blockCoord mv b i)).val)
    (finFunctionFinEquiv.symm_apply_apply (fun i => e.symm (y i)))
  change (cubeRankEquiv e (4*mv) y).val / k^(Cube.blockCoord mv b i).val % k =
    (e.symm (y (Cube.blockCoord mv b i))).val at hd
  rw [hd]

/-- The rank of the `j`-th literal address of the clause of the cube point with rank `rank`,
assembled from its coordinates as computed by `cubeLiteralCoordinateProgram` from the circuit
code (`cubeLiteralRankValue_primeCube`). -/
noncomputable def cubeLiteralRankValue (j : Fin 3)
    (params k mv cap code : List Bool) (rank : ℕ) : ℕ :=
  let clause := cubeRankBlockValue k.length mv.length 0 rank cap.length
  ∑ i ∈ Finset.range mv.length,
    (wirePairPrefix (cubeLiteralCoordinateProgram j (wirePair params
      (wirePair k (wirePair code (wirePair (List.replicate clause true) (List.replicate i false))))))).length *
        min (k.length^i) cap.length

attribute [local irreducible] cubeLiteralCoordinateProgram

theorem cubeLiteralCoordinate_weight_le (j : Fin 3) (params k cap code : List Bool)
    (clause i : ℕ) :
    (wirePairPrefix (cubeLiteralCoordinateProgram j (wirePair params
      (wirePair k (wirePair code (wirePair (List.replicate clause true) (List.replicate i false))))))).length *
      min (k.length ^ i) cap.length ≤ max (wirePairPrefix params).length k.length * cap.length := by
  simp only [cubeLiteralCoordinateProgram, frontierCubeLiteralCoordinate,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, frontierCubeLiteral_eq_program]
  have hw (wire : List Bool) :
      (frontierCubeWireCoordinate (wirePairPrefix params) (wirePairSuffix params) k wire
        (List.replicate i false)).length * min (k.length ^ i) cap.length ≤
          max (wirePairPrefix params).length k.length * cap.length := by
    simp only [frontierCubeWireCoordinate, List.length_replicate]
    by_cases hi : i = 0
    · rw [ite_eq_left hi]
      apply Nat.mul_le_mul _ (min_le_right _ _)
      apply le_trans _ (le_max_left _ _)
      split_ifs with h
      · have ha : 0 < (wirePairSuffix params).length := by
          by_contra! hn
          simp [Nat.eq_zero_of_le_zero hn] at h
        exact (Nat.div_lt_iff_lt_mul ha).2 h |>.le
      · exact le_rfl
    · rw [ite_eq_right hi]
      by_cases hk : k.length = 0
      · simp [hk, zero_pow hi]
      · exact Nat.mul_le_mul
          ((Nat.mod_lt _ (Nat.pos_of_ne_zero hk)).le.trans (le_max_right _ _)) (min_le_right _ _)
  exact hw _

open UniqueGames.DKKMS in
theorem frontierCubeLiteralRank_eq_value (j : Fin 3)
    (params k mv cap code : List Bool) (rank : ℕ) :
    frontierCubeLiteralRank j params k mv cap code rank = cubeLiteralRankValue j params k mv cap code rank := by
  simp only [frontierCubeLiteralRank, cubeLiteralRankValue, frontierCubeLiteralCoordinate_eq_program]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem cubeLiteralRankValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool} (j : Fin 3)
    {params k mv cap code : α → List Bool} {rank : α → ℕ}
    (hp : ComputableInPolyTime params enc encBits) (hk : ComputableInPolyTime k enc encBits)
    (hm : ComputableInPolyTime mv enc encBits) (hc : ComputableInPolyTime cap enc encBits)
    (hcode : ComputableInPolyTime code enc encBits)
    (hr : ComputableInPolyTime rank enc Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime
      (fun a => cubeLiteralRankValue j (params a) (k a) (mv a) (cap a) (code a) (rank a)) enc encNat :=
  (frontierCubeLiteralRank_computableInPolyTime j hp hk hm hc hcode hr).of_enc_eq fun a =>
    congrArg encNat (frontierCubeLiteralRank_eq_value j (params a) (k a) (mv a) (cap a) (code a)
      (rank a)).symm


open BinaryPolynomial Cslib.Circuits Cslib.Circuits.Boolean AroraSafra in
theorem frontierNativeCubeLiteralRank_primeCube {q k u p aa : ℕ} [NeZero (p * aa)]
    (hcap : k ≤ q) (hp : p < k) (haa : aa ≤ k ^ u)
    (c : Cslib.Circuits.Circuit signature (p * aa) 1) (hW : p * aa + c.code.1.length ≤ k ^ u)
    (cap : List Bool) (hbound : k ^ (u + 1) ≤ cap.length)
    (y : Cube.Addr (primeCubeGrid q k hcap) (4 * (u + 1))) (j : Fin 3) :
    let e := primeCubeGridEquiv q k hcap
    let rank := (cubeRankEquiv e (u + 1) (Cube.decodeClause y)).val
    let cl := frontierCircuitCNFClauseAtRank c rank
    let location := cubeWireLocation e hp haa hW ((frontierCircuitThreeCNF c).lit j cl)
    frontierCubeLiteralRank j (wirePair (List.replicate p false) (List.replicate aa false))
      (List.replicate k false) (List.replicate (u + 1) false) cap
      (frontierCircuitBits (p * aa, c.code)) (cubeRankEquiv e (4 * (u + 1)) y).val
      (frontierNativeCubeLiteral j) =
      (cubeRankEquiv e (u + 1) location).val := by
  dsimp only
  let e := primeCubeGridEquiv q k hcap
  have hk : 0 < k := by omega
  have hclause := cubeRankBlockValue_eq e hk hbound y 0
  change cubeRankBlockValue k (u + 1) 0 (cubeRankEquiv e (4 * (u + 1)) y).val cap.length =
    (cubeRankEquiv e (u + 1) (Cube.decodeClause y)).val at hclause
  dsimp only [e] at hclause
  simp only [frontierCubeLiteralRank, List.length_replicate, hclause]
  rw [← Fin.sum_univ_eq_sum_range]
  let rank := (cubeRankEquiv e (u + 1) (Cube.decodeClause y)).val
  let wire := (frontierCircuitThreeCNF c).lit j (frontierCircuitCNFClauseAtRank c rank)
  change _ = ∑ i : Fin (u + 1), (e.symm (cubeWireLocation e hp haa hW wire i)).val * k ^ i.val
  apply Finset.sum_congr rfl
  intro i _
  rw [frontierNativeCubeLiteralCoordinate_primeLocation c hcap hp haa hW _ j i]
  simp only [wirePairPrefix_wirePair, List.length_replicate]
  rw [min_eq_left ((Nat.pow_le_pow_right hk i.isLt.le).trans hbound)]
  rfl

/-- The grid value of `χ̂ⱼ` at the cube point of rank `rank`: `1` if its `j`-th variable block
has the same rank as the `j`-th literal of its clause, and `0` otherwise. -/
noncomputable def cubeChiValue (j : Fin 3)
    (params k mv cap code : List Bool) (rank : ℕ) : ℕ :=
  if cubeRankBlockValue k.length mv.length (j.val+1) rank cap.length =
      cubeLiteralRankValue j params k mv cap code rank then 1 else 0


/-- The grid value of `ŝⱼ` at the cube point of rank `rank`: `1` if the `j`-th literal of its
clause, read with `cubeTseitinLiteralProgram`, is positive, and `0` otherwise. -/
noncomputable def cubePolarityValue (j : Fin 3)
    (params k mv cap code : List Bool) (rank : ℕ) : ℕ :=
  let clause := cubeRankBlockValue k.length mv.length 0 rank cap.length
  let literal := cubeTseitinLiteralProgram j (wirePair params
    (wirePair code (List.replicate clause true)))
  if (wirePairSuffix literal)[0]?.getD false then 1 else 0

attribute [local irreducible] cubeTseitinLiteralProgram

open UniqueGames.DKKMS in
theorem frontierCubePolarity_eq_value (j : Fin 3)
    (params k mv cap code : List Bool) (rank : ℕ) :
    frontierCubePolarity j params k mv cap code rank = cubePolarityValue j params k mv cap code rank := by
  simp only [frontierCubePolarity, cubePolarityValue,
    frontierCubeLiteral_eq_program]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem cubePolarityValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool} (j : Fin 3)
    {params k mv cap code : α → List Bool} {rank : α → ℕ}
    (hparams : ComputableInPolyTime params enc encBits)
    (hk : ComputableInPolyTime k enc encBits) (hmu : ComputableInPolyTime mv enc encBits)
    (hc : ComputableInPolyTime cap enc encBits) (hcode : ComputableInPolyTime code enc encBits)
    (hr : ComputableInPolyTime rank enc Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime (fun a => cubePolarityValue j (params a) (k a) (mv a) (cap a) (code a) (rank a))
      enc encNat :=
  (frontierCubePolarity_computableInPolyTime j hparams hk hmu hc hcode hr).of_enc_eq fun a =>
    congrArg encNat (frontierCubePolarity_eq_value j (params a) (k a) (mv a) (cap a) (code a)
      (rank a)).symm


theorem cubeLiteralPolarity_of_eq {literal index : List Bool} {polarity : Bool}
    (h : literal = wirePair index [polarity]) :
    (wirePairSuffix literal)[0]?.getD false = polarity := by
  rw [h, wirePairSuffix_wirePair]
  rfl

open BinaryPolynomial Cslib.Circuits Cslib.Circuits.Boolean AroraSafra in
theorem frontierNativeCubePolarity_primeCube {q k u p aa : ℕ} [NeZero (p * aa)]
    (hcap : k ≤ q) (hk : 0 < k) (c : Cslib.Circuits.Circuit signature (p * aa) 1)
    (cap : List Bool) (hbound : k ^ (u + 1) ≤ cap.length)
    (y : Cube.Addr (primeCubeGrid q k hcap) (4 * (u + 1))) (j : Fin 3) :
    let e := primeCubeGridEquiv q k hcap
    let rank := (cubeRankEquiv e (u + 1) (Cube.decodeClause y)).val
    let cl := frontierCircuitCNFClauseAtRank c rank
    frontierCubePolarity j (wirePair (List.replicate p false) (List.replicate aa false))
      (List.replicate k false) (List.replicate (u + 1) false) cap
      (frontierCircuitBits (p * aa, c.code)) (cubeRankEquiv e (4 * (u + 1)) y).val
      (frontierNativeCubeLiteral j) =
      if (frontierCircuitThreeCNF c).pol j cl then 1 else 0 := by
  dsimp only
  have hclause := cubeRankBlockValue_eq (primeCubeGridEquiv q k hcap) hk hbound y 0
  change cubeRankBlockValue k (u + 1) 0
    (cubeRankEquiv (primeCubeGridEquiv q k hcap) (4 * (u + 1)) y).val cap.length =
    (cubeRankEquiv (primeCubeGridEquiv q k hcap) (u + 1) (Cube.decodeClause y)).val at hclause
  simp only [frontierCubePolarity, List.length_replicate, hclause]
  exact congrArg (fun b : Bool => if b then 1 else 0)
    (cubeLiteralPolarity_of_eq (frontierNativeCubeLiteral_code c _ j))

/-- The value of `χ̂ⱼ` (if `chi`) or `ŝⱼ` (otherwise) of the placed cube circuit at a point of
`(ZMod q)^(4 mv)`, encoded as a field element, computed as the full grid sum over the four-block
cube. The input is `wirePair params (wirePair modulus (wirePair gridSize (wirePair addressDimension
(wirePair fullGridCap (wirePair circuitCode pointBits)))))`. -/
noncomputable def cubeExtensionProgram (chi : Bool) (j : Fin 3) (z : List Bool) : List Bool :=
  let params := wirePairPrefix z
  let q := wirePairPrefix (wirePairSuffix z)
  let k := wirePairPrefix (wirePairSuffix (wirePairSuffix z))
  let mv := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix z)))
  let cap := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix z))))
  let code := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix z)))))
  let point := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix z)))))
  let value := if chi then cubeChiValue j params k mv cap code
    else cubePolarityValue j params k mv cap code
  primeEncodeValue q.length (primeGridSumValue q.length k.length (4*mv.length)
    cap.length point value)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem cubeChiValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool} (j : Fin 3)
    {params k mv cap code : α → List Bool} {rank : α → ℕ}
    (hp : ComputableInPolyTime params enc encBits) (hk : ComputableInPolyTime k enc encBits)
    (hm : ComputableInPolyTime mv enc encBits) (hc : ComputableInPolyTime cap enc encBits)
    (hcode : ComputableInPolyTime code enc encBits)
    (hr : ComputableInPolyTime rank enc Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime (fun a => cubeChiValue j (params a) (k a) (mv a) (cap a) (code a) (rank a))
      enc encNat :=
  (frontierCubeChi_computableInPolyTime j hp hk hm hc hcode hr).of_enc_eq fun a => by
    simp only [cubeChiValue, frontierCubeChi, frontierCubeLiteralRank_eq_value]

open UniqueGames.DKKMS in
theorem frontierCubeExtension_eq_program (chi : Bool) (j : Fin 3) (bits : List Bool) :
    frontierCubeExtension chi j bits = cubeExtensionProgram chi j bits := by
  have hp (params k mv cap code : List Bool) :
      frontierCubePolarity j params k mv cap code = cubePolarityValue j params k mv cap code :=
    funext (frontierCubePolarity_eq_value j params k mv cap code)
  have hc (params k mv cap code : List Bool) :
      frontierCubeChi j params k mv cap code = cubeChiValue j params k mv cap code := by
    funext rank
    simp only [frontierCubeChi, cubeChiValue, frontierCubeLiteralRank_eq_value]
  cases chi <;> simp only [frontierCubeExtension, cubeExtensionProgram,
    frontierPrimeEncodeValue_eq, frontierPrimeGridSumValue_eq,
    Bool.false_eq_true, ↓reduceIte, hp, hc]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem cubeExtensionProgram_computableInPolyTime (chi : Bool) (j : Fin 3) :
    ComputableInPolyTime (cubeExtensionProgram chi j) encBits encBits :=
  (frontierCubeExtension_computableInPolyTime chi j).of_enc_eq fun bits =>
    congrArg encBits (frontierCubeExtension_eq_program chi j bits).symm


open BinaryPolynomial Cslib.Circuits Cslib.Circuits.Boolean AroraSafra in
theorem frontierNativeCubeExtension_primeCube {q k u p aa : ℕ} [Fact q.Prime]
    [NeZero (p * aa)] (hcap : k ≤ q) (qword : List Bool) (hq : qword.length = q)
    (hp : p < k) (haa : aa ≤ k ^ u)
    (c : Cslib.Circuits.Circuit signature (p * aa) 1) (hW : p * aa + c.code.1.length ≤ k ^ u)
    (cap : List Bool) (hsize : k ^ (4 * (u + 1)) ≤ cap.length)
    (chi : Bool) (j : Fin 3) (x : Fin (4 * (u + 1)) → ZMod q) :
    let grid := primeCubeGrid q k hcap
    let e := primeCubeGridEquiv q k hcap
    let clause (y : Cube.Addr grid (u + 1)) :=
      frontierCircuitCNFClauseAtRank c (cubeRankEquiv e (u + 1) y).val
    let lit := fun j y => cubeWireLocation e hp haa hW ((frontierCircuitThreeCNF c).lit j (clause y))
    let pol := fun j y => polVal ((frontierCircuitThreeCNF c).pol j (clause y))
    frontierCubeExtension chi j (wirePair
      (wirePair (List.replicate p false) (List.replicate aa false))
      (wirePair qword (wirePair (List.replicate k false)
        (wirePair (List.replicate (u + 1) false)
          (wirePair cap (wirePair (frontierCircuitBits (p * aa, c.code)) (primeVectorBits x)))))))
      (frontierNativeCubeLiteral j) =
      primeEncodeValue q (MvPolynomial.eval x
        (if chi then Cube.chiHat grid (u + 1) lit j else Cube.sHat grid (u + 1) pol j)).val := by
  dsimp only
  have hk : 0 < k := by omega
  have hbound := (Nat.pow_le_pow_right hk (show u + 1 ≤ 4 * (u + 1) by omega)).trans hsize
  simp only [frontierCubeExtension, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, hq, frontierPrimeEncodeValue_eq, frontierPrimeGridSumValue_eq]
  rw [primeGridSumValue_zmod hcap hsize]
  cases chi
  · simp only [Bool.false_eq_true, ite_false]
    simp_rw [frontierNativeCubePolarity_primeCube hcap hk c cap hbound]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, polVal]
    rfl
  · simp only [ite_true]
    have hvalue (y : Cube.Addr (primeCubeGrid q k hcap) (4 * (u + 1))) :
        ((frontierCubeChi j (wirePair (List.replicate p false) (List.replicate aa false))
          (List.replicate k false) (List.replicate (u + 1) false) cap
          (frontierCircuitBits (p * aa, c.code))
          (cubeRankEquiv (primeCubeGridEquiv q k hcap) _ y).val (frontierNativeCubeLiteral j) : ℕ) : ZMod q) =
        if Cube.decodeVars y j = cubeWireLocation (primeCubeGridEquiv q k hcap) hp haa hW
          ((frontierCircuitThreeCNF c).lit j (frontierCircuitCNFClauseAtRank c
            (cubeRankEquiv (primeCubeGridEquiv q k hcap) _ (Cube.decodeClause y)).val))
        then 1 else 0 := by
      unfold frontierCubeChi
      have hblock := cubeRankBlockValue_eq (primeCubeGridEquiv q k hcap) hk hbound y j.succ
      simp only [Fin.val_succ] at hblock
      simp only [List.length_replicate, hblock,
        frontierNativeCubeLiteralRank_primeCube hcap hp haa c hW cap hbound,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fin.val_inj, Equiv.apply_eq_iff_eq]
      rfl
    simp_rw [hvalue]
    rfl

theorem cubeExtensionProgram_length (chi : Bool) (j : Fin 3) (z : List Bool) :
    (cubeExtensionProgram chi j z).length = Nat.clog 2 (max 2 (wirePairPrefix (wirePairSuffix z)).length) :=
  by simp only [cubeExtensionProgram, primeEncodeValue_length]

end PCP.HarshaSudan
