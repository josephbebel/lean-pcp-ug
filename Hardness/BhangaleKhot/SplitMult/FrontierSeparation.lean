import Hardness.BhangaleKhot.SplitMult.FrontierParity
import Hardness.BhangaleKhot.AKS.FrontierLabels

namespace Hardness.BhangaleKhot.Poly

open UniqueGames.DKKMS Apps.AKS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- The accepted left labels against right label zero, in increasing order. -/
def frontierZeroFiber (w : List Bool) (e : ℕ) : List ℕ :=
  (List.range (weightedWireSize 2 w)).filter fun a => frontierAcc w e a 0

theorem frontierZeroFiber_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {e : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun x => frontierZeroFiber (w x) (e x)) enc (encList encUnary) := by
  have hx := fst enc encUnary
  have ha := snd enc encUnary
  exact filterWithInput (range.comp ((weightedWireSize_computableInPolyTime 2).comp hw))
    (frontierAcc_computableInPolyTime (hw.comp hx) (he.comp hx) ha (const 0))

/-- XOR the first two accepted labels. When the second is absent, use the first again. -/
def frontierPairDiff (w : List Bool) (e : ℕ) : ℕ :=
  let fiber := frontierZeroFiber w e
  let a := fiber.getD 0 0
  a ^^^ fiber.getD 1 a

theorem xor_le_twice_bound {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    a ^^^ b ≤ 2 * n + 1 := by
  have hab := Nat.xor_lt_two_pow (ha.trans_lt (Nat.lt_size_self n))
    (hb.trans_lt (Nat.lt_size_self n))
  have hpow : 2 ^ n.size ≤ 2 * n + 1 := by
    by_cases hn : n = 0
    · simp [hn]
    have hpos := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn)
    have h : 2 ^ (n.size - 1) ≤ n := by
      by_contra! hn'
      have := Nat.size_le.mpr hn'
      omega
    rw [show n.size = n.size - 1 + 1 by omega, pow_succ]
    omega
  exact hab.le.trans hpow

theorem frontierZeroFiber_getD_le (w : List Bool) (e i fallback : ℕ)
    (hf : fallback ≤ weightedWireSize 2 w) :
    (frontierZeroFiber w e).getD i fallback ≤ weightedWireSize 2 w := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (frontierZeroFiber w e)[i]? with
  | none => exact hf
  | some a =>
    have ha := List.mem_of_getElem? h
    exact (List.mem_range.mp (List.mem_filter.mp ha).1).le

theorem frontierPairDiff_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {e : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun x => frontierPairDiff (w x) (e x)) enc encUnary := by
  have hf := frontierZeroFiber_computableInPolyTime hw he
  have ha := (listGetD (encA := encUnary) 0).comp (hf.prod (const 0))
  have hb := optionGetDWithInput (getElem? hf (const 1)) ha
  have hb' : ComputableInPolyTime
      (fun x => (frontierZeroFiber (w x) (e x)).getD 1 ((frontierZeroFiber (w x) (e x)).getD 0 0))
      enc encUnary :=
    hb.of_enc_eq fun x => by simp [List.getD_eq_getElem?_getD]
  have hx := binary_xor' (unary_to_binary.comp ha) (unary_to_binary.comp hb')
  have hbound := unary_add' (unary_mul' (const 2)
    ((weightedWireSize_computableInPolyTime 2).comp hw)) (const 1)
  exact binary_to_unary_bounded hx hbound fun x =>
    xor_le_twice_bound (frontierZeroFiber_getD_le _ _ _ _ (Nat.zero_le _))
      (frontierZeroFiber_getD_le _ _ _ _ (frontierZeroFiber_getD_le _ _ _ _ (Nat.zero_le _)))

theorem frontierPairDiff_encode (Q : MultWeightedGame) (e : Fin Q.nE) :
    frontierPairDiff Q.encode e.val = pairDiff Q e := by
  simp only [frontierPairDiff, frontierZeroFiber, weightedWireSize_sA, frontierAcc_encode, pairDiff]
  rcases (List.range Q.sA).filter (fun a => accNat Q e a 0) with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp

/-- Test whether a split copy separates its original edge's fibre. -/
def frontierSep (w : List Bool) (e x : ℕ) : Bool := par x (frontierPairDiff w e)

theorem frontierSep_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {e x : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encUnary) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a => frontierSep (w a) (e a) (x a)) enc encBool :=
  par_computableInPolyTime hx (frontierPairDiff_computableInPolyTime hw he)

theorem frontierSep_encode (Q : MultWeightedGame) (e : Fin Q.nE) (x : ℕ) :
    frontierSep Q.encode e.val x = sep Q e x := by
  simp only [frontierSep, frontierPairDiff_encode, sep]

end Hardness.BhangaleKhot.Poly
