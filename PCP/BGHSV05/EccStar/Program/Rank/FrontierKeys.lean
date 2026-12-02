import PCP.BGHSV05.EccStar.Program.Rank.FrontierCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-! Binary digit decomposition for indexed strong edge ranks. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman PCP.DinurReingold

noncomputable def strongRankDigitsOfKey (i : Fin 4) (p : ℕ × ℕ) : ℕ :=
  let t := p.2 / strongFiberQ
  ![t / 5 / p.1, t / 5 % p.1, t % 5, p.2 % strongFiberQ] i

theorem strongRankDigitsOfKey_eq {m : ℕ} [NeZero m]
    (v : MGGLift.LVtx m × StrongFiber) (i : Fin 4) :
    (strongRankDigitsOfKey i (m, strongVertexKey m v) : ℤ) = strongRankVertexDigits v i := by
  let x := v.1.1.val
  let y := v.1.2.1.val
  let z := v.1.2.2.val
  let f := strongFiberKey v.2
  have hkey : strongVertexKey m v = strongFiberQ * (5 * (m * x + y) + z) + f := by
    rw [strongVertexKey_eq, lvtxKey, lvtxEnum_apply_val]
    unfold x y z f
    ring
  have hm : 0 < m := NeZero.pos m
  have hy : y < m := ZMod.val_lt v.1.2.1
  have hz : z < 5 := ZMod.val_lt v.1.2.2
  have hf : f < strongFiberQ := strongFiberKey_lt v.2
  have hq := strongFiberQ_pos
  have ht : (strongVertexKey m v) / strongFiberQ = 5 * (m * x + y) + z := by
    rw [hkey, Nat.mul_add_div hq, Nat.div_eq_of_lt hf, Nat.add_zero]
  fin_cases i
  · change ((strongVertexKey m v / strongFiberQ / 5 / m : ℕ) : ℤ) = x
    rw [ht, Nat.mul_add_div (by decide : 0 < 5), Nat.div_eq_of_lt hz, Nat.add_zero,
      Nat.mul_add_div hm, Nat.div_eq_of_lt hy, Nat.add_zero]
  · change ((strongVertexKey m v / strongFiberQ / 5 % m : ℕ) : ℤ) = y
    rw [ht, Nat.mul_add_div (by decide : 0 < 5), Nat.div_eq_of_lt hz, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  · change ((strongVertexKey m v / strongFiberQ % 5 : ℕ) : ℤ) = z
    rw [ht, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
  · change ((strongVertexKey m v % strongFiberQ : ℕ) : ℤ) = f
    rw [hkey, Nat.mul_add_mod, Nat.mod_eq_of_lt hf]

theorem computableInPolyTime_strongRankDigitsOfKey (i : Fin 4) :
    ComputableInPolyTime (strongRankDigitsOfKey i) (encPair encNat encNat) encNat := by
  open ComputableInPolyTime in
  have hk := snd encNat encNat
  open ComputableInPolyTime in
  have hm := fst encNat encNat
  open ComputableInPolyTime in
  have ht := binary_div' hk (const strongFiberQ)
  open ComputableInPolyTime in
  fin_cases i
  · exact binary_div' (binary_div' ht (const 5)) hm
  · exact binary_mod' (binary_div' ht (const 5)) hm
  · exact binary_mod' ht (const 5)
  · exact binary_mod' hk (const strongFiberQ)

abbrev strongRankKeysEncoding := encPair encNat (encPair encNat encNat)

noncomputable def strongRankCountFromKeys (p : ℕ × ℕ × ℕ) : ℕ :=
  (strongRankPrefixDoubleCountDigits p.1
    (fun i => strongRankDigitsOfKey i (p.1, p.2.1))
    (fun i => strongRankDigitsOfKey i (p.1, p.2.2))).toNat / 2

theorem computableInPolyTime_strongRankCountFromKeys :
    ComputableInPolyTime strongRankCountFromKeys strongRankKeysEncoding encNat := by
  let P := encPair encNat encNat
  have hm := ComputableInPolyTime.fst encNat P
  have hkeys := ComputableInPolyTime.snd encNat P
  have hl (i : Fin 4) := (computableInPolyTime_strongRankDigitsOfKey i).comp (hm.prod hkeys.fst')
  have hh (i : Fin 4) := (computableInPolyTime_strongRankDigitsOfKey i).comp (hm.prod hkeys.snd')
  have hn := signedPoly_strongRankPrefixDoubleCountDigits
    (fun p : ℕ × ℕ × ℕ => (p.1 : ℤ))
    (fun p i => (strongRankDigitsOfKey i (p.1, p.2.1) : ℤ))
    (fun p i => (strongRankDigitsOfKey i (p.1, p.2.2) : ℤ))
    (SignedPoly.of_nat hm) (fun i => SignedPoly.of_nat (hl i)) (fun i => SignedPoly.of_nat (hh i))
  exact ComputableInPolyTime.binary_div' hn.toNat (ComputableInPolyTime.const 2)

theorem strongRankCountFromKeys_eq {m : ℕ} [NeZero m]
    (low high : MGGLift.LVtx m × StrongFiber) :
    strongRankCountFromKeys (m, strongVertexKey m low, strongVertexKey m high) =
      strongIncrementEdgePrefix m (strongEdgeKeyRadix m * strongVertexKey m low + strongVertexKey m high) := by
  have hl : (fun i => (strongRankDigitsOfKey i (m, strongVertexKey m low) : ℤ)) = strongRankVertexDigits low :=
    funext (strongRankDigitsOfKey_eq low)
  have hh : (fun i => (strongRankDigitsOfKey i (m, strongVertexKey m high) : ℤ)) = strongRankVertexDigits high :=
    funext (strongRankDigitsOfKey_eq high)
  unfold strongRankCountFromKeys
  dsimp only
  rw [hl, hh, strongRankPrefixDoubleCountDigits_eq, strongRankPrefixDoubleCount_eq]
  omega

end PCP.BGHSV05
