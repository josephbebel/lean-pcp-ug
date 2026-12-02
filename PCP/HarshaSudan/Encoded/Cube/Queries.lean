import PCP.HarshaSudan.Encoded.Cube.Coefficients
import PCP.HarshaSudan.Encoded.Cube.Schedule
import PCP.HarshaSudan.Encoded.Cube.FrontierQueries
import UniqueGames.DKKMS.WirePair

/-!
# The five query points of the cube circuit verifier in `FP`

At a cube point `x ∈ (ZMod q)^(4 mv)` the cube circuit's verifier queries five points of
`(ZMod q)^(8 mv + 1)` (`ArithCircuit.queryTuple`): three assignment queries, which place the
`j`-th variable block of `x` in the first `mv` coordinates and pad with zeros; the origin query
`(x, 0, 1)`; and the graph query `(x, Z(x), 1)`, where `Z` applies the vanishing polynomial
`∏_{t ∈ H} (X - t)` of the grid to each coordinate. The last coordinate `1` selects the
certificate polynomial. `cubeQueryProgram` writes these points in `FP`, and
`cubeQueryProgram_zmod` identifies them with `queryTuple` of `cubeCircuit`.
-/

namespace PCP.HarshaSudan
open AroraSafra UniqueGames.DKKMS
open scoped BigOperators



theorem primeVanishingValue_zmod {q k : ℕ} [Fact q.Prime] (hcap : k ≤ q) (x : ZMod q) :
    primeVanishingValue q k x.val =
      ((primeCubeGrid q k hcap).prod (fun t : ZMod q => x-t)).val := by
  have hc : (((∏ j ∈ Finset.range k, primeRingValue .sub q x.val j) : ℕ) : ZMod q) =
      ∏ t ∈ primeCubeGrid q k hcap, (x-t) := by
    rw [Nat.cast_prod, primeCubeGrid, Finset.prod_map, ← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro j _
    have hj : (j.val : ZMod q).val = j.val := ZMod.val_natCast_of_lt (j.isLt.trans_le hcap)
    rw [← hj, primeRingValue_zmod, ZMod.natCast_zmod_val]
    simp only [PrimeRingOp.eval, primeCubeGridEmbedding]
    rfl
  have hv := congrArg ZMod.val hc
  simpa only [primeVanishingValue, ZMod.val_natCast,
    max_eq_right (Fact.out : q.Prime).two_le] using hv



/-- The encoded `slot`-th query point, all `8 mv + 1` coordinates. The input is
`wirePair modulus (wirePair gridSize (wirePair addressDimension pointBits))`, with the three sizes in unary. -/
def cubeQueryProgram (slot : Fin 5) (z : List Bool) : List Bool :=
  let q := wirePairPrefix z
  let k := wirePairPrefix (wirePairSuffix z)
  let mv := wirePairPrefix (wirePairSuffix (wirePairSuffix z))
  let point := wirePairSuffix (wirePairSuffix (wirePairSuffix z))
  frontierCubeQuery slot q k mv point

theorem frontierCubeQuery_eq_program (slot : Fin 5) (q k mv point : List Bool) :
    frontierCubeQuery slot q k mv point =
      cubeQueryProgram slot (wirePair q (wirePair k (wirePair mv point))) := by
  simp only [cubeQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem cubeQueryProgram_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (slot : Fin 5) {q k mv point : α → List Bool}
    (hq : ComputableInPolyTime q enc encBits) (hk : ComputableInPolyTime k enc encBits)
    (hm : ComputableInPolyTime mv enc encBits) (hp : ComputableInPolyTime point enc encBits) :
    ComputableInPolyTime (fun x => cubeQueryProgram slot
      (wirePair (q x) (wirePair (k x) (wirePair (mv x) (point x))))) enc encBits :=
  (frontierCubeQuery_computableInPolyTime slot hq hk hm hp).of_enc_eq fun x =>
    congrArg encBits (frontierCubeQuery_eq_program slot (q x) (k x) (mv x) (point x)).symm


/-- For every point `x` of `(ZMod q)^(4 mv)` (not only grid points) and arbitrary literal and
polarity data, `cubeQueryValue` is coordinate `i` of the `slot`-th point of `queryTuple x` of the
cube circuit. -/
theorem cubeQueryValue_zmod {q k mv : ℕ} [Fact q.Prime] (hcap : k ≤ q)
    (hH : (primeCubeGrid q k hcap).Nonempty)
    (lit : Fin 3 → Cube.Addr (primeCubeGrid q k hcap) mv → Cube.Addr (primeCubeGrid q k hcap) mv)
    (pol : Fin 3 → Cube.Addr (primeCubeGrid q k hcap) mv → ZMod q)
    (x : Fin (4*mv) → ZMod q) (slot : Fin 5) (i : Fin (4*mv+4*mv+1)) :
    frontierCubeQueryValue slot q k mv (primeVectorBits x) i.val =
      ((cubeCircuit (primeCubeGrid q k hcap) hH mv lit pol).queryTuple x slot i).val := by
  let C := cubeCircuit (primeCubeGrid q k hcap) hH mv lit pol
  by_cases hs : slot.val < 3
  · let j : Fin 3 := ⟨slot.val,hs⟩
    have hslot : slot = Fin.castAdd 2 j := Fin.ext rfl
    rw [hslot]
    simp only [ArithCircuit.queryTuple, Fin.append_left, ArithCircuit.wPoint, cubeCircuit]
    have hj : (Fin.castAdd 2 j).val < 3 := j.isLt
    unfold padWcoord
    simp only [frontierCubeQueryValue, frontierPrimeCoordinateValue_eq, hj, ↓reduceIte]
    by_cases hi : i.val < mv
    · simp only [hi, ↓reduceIte, ↓reduceDIte, Cube.wcoord, MvPolynomial.eval_X]
      have hindex : mv*((Fin.castAdd 2 j).val+1)+i.val =
          (Cube.blockCoord mv j.succ ⟨i.val,hi⟩).val := by
        change _ = i.val+mv*(j.val+1)
        simp only [Fin.val_castAdd]
        omega
      rw [hindex, primeCoordinateValue_encode]
    · simp only [hi, ↓reduceIte, ↓reduceDIte, map_zero, ZMod.val_zero]
  · have hslots : slot = 3 ∨ slot = 4 := by
      have hlt := slot.isLt
      have heq : slot.val = 3 ∨ slot.val = 4 := by omega
      exact heq.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
    rcases hslots with rfl | rfl
    · have hquery : C.queryTuple x 3 = C.originQuery x := by
        rw [show (3 : Fin 5) = Fin.natAdd 3 (0 : Fin 2) from rfl,
          ArithCircuit.queryTuple, Fin.append_right]
        rfl
      change _ = (C.queryTuple x 3 i).val
      rw [hquery]
      refine Fin.lastCases ?_ (fun t => ?_) i
      · simp [frontierCubeQueryValue, C, cubeCircuit, ArithCircuit.originQuery]
        exact (ZMod.val_one'' (Fact.out : q.Prime).ne_one).symm
      · refine Fin.addCases (fun t => ?_) (fun t => ?_) t
        · simp only [ArithCircuit.originQuery, C, cubeCircuit, Fin.lastCases_castSucc,
            MvPolynomial.eval_X, ArithCircuit.originArg, PCP.ABSSW.zeroGridOrigin, Fin.addCases_left]
          simpa [frontierCubeQueryValue, frontierPrimeCoordinateValue_eq, t.isLt] using
            primeCoordinateValue_encode x t
        · have ht := t.isLt
          simp [frontierCubeQueryValue, C, cubeCircuit, ArithCircuit.originQuery, ArithCircuit.originArg,
            PCP.ABSSW.zeroGridOrigin, ht]
          have hright : t.addNat (4*mv) = Fin.natAdd (4*mv) t := by
            apply Fin.ext
            exact Nat.add_comm _ _
          rw [hright, Fin.addCases_right, ZMod.val_zero]
    · have hquery : C.queryTuple x 4 = C.graphQuery x := by
        rw [show (4 : Fin 5) = Fin.natAdd 3 (1 : Fin 2) from rfl,
          ArithCircuit.queryTuple, Fin.append_right]
        rfl
      change _ = (C.queryTuple x 4 i).val
      rw [hquery]
      refine Fin.lastCases ?_ (fun t => ?_) i
      · simp [frontierCubeQueryValue, C, cubeCircuit, ArithCircuit.graphQuery]
        exact (ZMod.val_one'' (Fact.out : q.Prime).ne_one).symm
      · refine Fin.addCases (fun t => ?_) (fun t => ?_) t
        · simp only [ArithCircuit.graphQuery, C, cubeCircuit, Fin.lastCases_castSucc,
            MvPolynomial.eval_X, ArithCircuit.graphArg, PCP.ABSSW.zeroGridGraphPoint, Fin.addCases_left]
          simpa [frontierCubeQueryValue, frontierPrimeCoordinateValue_eq, t.isLt] using
            primeCoordinateValue_encode x t
        · have ht := t.isLt
          simp only [ArithCircuit.graphQuery, C, cubeCircuit, Fin.lastCases_castSucc,
            MvPolynomial.eval_X, ArithCircuit.graphArg, PCP.ABSSW.zeroGridGraphPoint, Fin.addCases_right]
          simp only [frontierCubeQueryValue, frontierPrimeCoordinateValue_eq,
            Fin.val_castSucc, Fin.val_natAdd,
            show ¬ (4 : Fin 5).val < 3 by decide,
            show ¬ 4*mv+t.val < 4*mv by omega,
            show 4*mv+t.val < 4*mv+4*mv by omega, ↓reduceIte,
            show (4 : Fin 5).val ≠ 3 by decide, Nat.add_sub_cancel_left]
          rw [primeCoordinateValue_encode, primeVanishingValue_zmod hcap]
          simp [PCP.ABSSW.zeroGridVanishingMap, PCP.ABSSW.zeroGridVanishingCoordinate_eval]

/-- `cubeQueryProgram slot` outputs the code of the `slot`-th point of `queryTuple x` of the cube
circuit. -/
theorem cubeQueryProgram_zmod {q k mv : ℕ} [Fact q.Prime] (hcap : k ≤ q)
    (hH : (primeCubeGrid q k hcap).Nonempty)
    (qword kword mvword : List Bool) (hq : qword.length = q)
    (hk : kword.length = k) (hm : mvword.length = mv)
    (lit : Fin 3 → Cube.Addr (primeCubeGrid q k hcap) mv → Cube.Addr (primeCubeGrid q k hcap) mv)
    (pol : Fin 3 → Cube.Addr (primeCubeGrid q k hcap) mv → ZMod q)
    (x : Fin (4*mv) → ZMod q) (slot : Fin 5) :
    cubeQueryProgram slot (wirePair qword (wirePair kword (wirePair mvword (primeVectorBits x)))) =
      primeVectorBits ((cubeCircuit (primeCubeGrid q k hcap) hH mv lit pol).queryTuple x slot) := by
  let C := cubeCircuit (primeCubeGrid q k hcap) hH mv lit pol
  have hrows : (List.range (4*mv+4*mv+1)).map
      (fun i => primeEncodeValue q (frontierCubeQueryValue slot q k mv (primeVectorBits x) i)) =
      List.ofFn (fun i : Fin (4*mv+4*mv+1) => primeEncodeValue q (C.queryTuple x slot i).val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [cubeQueryValue_zmod hcap hH lit pol x slot ⟨i,by simpa using hi'⟩]
  simp only [cubeQueryProgram, frontierCubeQuery, frontierPrimeEncodeValue_eq,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, hq, hk, hm, primeVectorBits]
  rw [List.flatMap_def]
  convert congrArg List.flatten hrows using 1
  rfl

theorem cubeQueryProgram_length (slot : Fin 5) (z : List Bool) :
    (cubeQueryProgram slot z).length =
      (4*(wirePairPrefix (wirePairSuffix (wirePairSuffix z))).length+4*(wirePairPrefix (wirePairSuffix (wirePairSuffix z))).length+1)*
        Nat.clog 2 (max 2 (wirePairPrefix z).length) := by
  simp [cubeQueryProgram, frontierCubeQuery, frontierPrimeEncodeValue_eq,
    List.length_flatMap, primeEncodeValue_length]

end PCP.HarshaSudan
