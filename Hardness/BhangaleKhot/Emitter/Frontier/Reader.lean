import Hardness.BhangaleKhot.Emitter.Defs
import Hardness.BhangaleKhot.AKS.FrontierLabels
import UniqueGames.DKKMS.ThreeLinEncoding

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open BhangaleKhot.Poly.Apps.AKS

/-- Read incidence bits, rejecting out-of-range equation and variable indices. -/
def frontierBitV (w : List Bool) (e i : ℕ) : Bool :=
  let n := weightedWireSize 0 w
  let m := weightedWireSize 1 w
  if e < m ∧ i < n then bitAt (weightedWireField 2 w) (i + n * e) else false

theorem frontierBitV_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {e i : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (he : ComputableInPolyTime e enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => frontierBitV (w x) (e x) (i x)) enc encBool := by
  have hn := (weightedWireSize_computableInPolyTime 0).comp hw
  have hm := (weightedWireSize_computableInPolyTime 1).comp hw
  have hgood := bool_and' (unary_lt' he hm) (unary_lt' hi hn)
  have hindex := unary_add' hi (unary_mul' hn he)
  have htable := (weightedWireField_computableInPolyTime 2).comp hw
  have hread := optionGetDWithInput (bitsGetElem? htable hindex) (const false)
  exact (ite hgood hread (const false)).of_enc_eq fun x => by
    unfold frontierBitV
    by_cases he' : e x < weightedWireSize 1 (w x) <;>
      by_cases hi' : i x < weightedWireSize 0 (w x) <;>
      simp [he', hi', bitAt, List.getD_eq_getElem?_getD]

theorem frontierBitV_encode (I : BundledThreeLin) (e i : ℕ) :
    frontierBitV I.encode e i = bitV I e i := by
  unfold frontierBitV bitV
  simp only [weightedWireSize, weightedWireField, BundledThreeLin.encode,
    Function.iterate_succ_apply, Function.iterate_zero_apply, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair, unary, List.length_replicate]
  by_cases h : e < I.m ∧ i < I.n
  · rw [if_pos h, dif_pos h]
    have hv : ((finProdFinEquiv (⟨e, h.1⟩, ⟨i, h.2⟩) : Fin (I.m * I.n)) : ℕ) =
        i + I.n * e := rfl
    rw [← hv, BundledThreeLin.varsBits, bitAt_ofFn, Equiv.symm_apply_apply]
  · rw [if_neg h, dif_neg h]

/-- Read a right-hand-side bit, defaulting to zero outside the table. -/
def frontierRhs (w : List Bool) (e : ℕ) : Bool :=
  bitAt (wirePairSuffix^[3] w) e

theorem frontierRhs_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {e : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun x => frontierRhs (w x) (e x)) enc encBool := by
  have htable := (iterate_wirePairSuffix_computableInPolyTime 3).comp hw
  exact (optionGetDWithInput (bitsGetElem? htable he) (const false)).of_enc_eq fun x => by
    simp [frontierRhs, bitAt, List.getD_eq_getElem?_getD]

theorem frontierRhs_encode (I : BundledThreeLin) (e : ℕ) :
    frontierRhs I.encode e = decide (rhsV I e = 1) := by
  unfold frontierRhs rhsV
  simp only [BundledThreeLin.encode, Function.iterate_succ_apply, Function.iterate_zero_apply,
    wirePairSuffix_wirePair]
  by_cases h : e < I.m
  · rw [dite_eq_left h, BundledThreeLin.rhsBits]
    exact bitAt_ofFn _ ⟨e, h⟩
  · rw [dite_eq_right h]
    unfold bitAt
    rw [List.getD_eq_default]
    · rfl
    · simpa [BundledThreeLin.rhsBits] using Nat.le_of_not_lt h

theorem ffind_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {n : X → ℕ} {p : X → ℕ → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hp : ComputableInPolyTime (fun y : X × ℕ => p y.1 y.2) (encPair enc encUnary) encBool) :
    ComputableInPolyTime (fun x => ffind (n x) (p x)) enc encUnary := by
  have h := optionGetDWithInput (findWithInput (range.comp hn) hp) hn
  exact h.of_enc_eq fun x => by
    unfold ffind
    rw [List.headD_eq_head?_getD]
    have aux (l : List ℕ) : l.find? (p x) = (l.filter (p x)).head? := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        by_cases ha : p x a
        · rw [List.find?_cons_of_pos ha, List.filter_cons_of_pos ha]
          rfl
        · rw [List.find?_cons_of_neg ha, List.filter_cons_of_neg ha, ih]
    rw [aux]
    rfl

/-- The least variable of equation `e` on the input wire, or the variable count. -/
def frontierVar0 (w : List Bool) (e : ℕ) : ℕ :=
  ffind (weightedWireSize 0 w) (frontierBitV w e)

/-- The least variable of equation `e` strictly above `a`, or the variable count. -/
def frontierNextVar (w : List Bool) (e a : ℕ) : ℕ :=
  ffind (weightedWireSize 0 w) fun i => frontierBitV w e i && decide (a < i)

theorem frontierVar0_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {e : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun x => frontierVar0 (w x) (e x)) enc encUnary := by
  have hx := fst enc encUnary
  exact ffind_computableInPolyTime ((weightedWireSize_computableInPolyTime 0).comp hw)
    (frontierBitV_computableInPolyTime (hw.comp hx) (he.comp hx) (snd enc encUnary))

theorem frontierNextVar_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {e a : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encUnary) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => frontierNextVar (w x) (e x) (a x)) enc encUnary := by
  have hx := fst enc encUnary
  have hi := snd enc encUnary
  exact ffind_computableInPolyTime ((weightedWireSize_computableInPolyTime 0).comp hw)
    (bool_and' (frontierBitV_computableInPolyTime (hw.comp hx) (he.comp hx) hi)
      (unary_lt' (ha.comp hx) hi))

theorem threeLinWireSize_n (I : BundledThreeLin) : weightedWireSize 0 I.encode = I.n := by
  simp [weightedWireSize, weightedWireField, BundledThreeLin.encode, unary]

theorem frontierVar0_encode (I : BundledThreeLin) (e : ℕ) :
    frontierVar0 I.encode e = var0 I e := by
  simp [frontierVar0, var0, threeLinWireSize_n, show frontierBitV I.encode e = bitV I e from
    funext (frontierBitV_encode I e)]

theorem frontierNextVar_encode (I : BundledThreeLin) (e a : ℕ) :
    frontierNextVar I.encode e a = ffind I.n (fun i => bitV I e i && decide (a < i)) := by
  simp [frontierNextVar, threeLinWireSize_n, frontierBitV_encode]

/-- Select the first, second, or third variable, using the same default branch as `varOf`. -/
def frontierVarOf (w : List Bool) (e s : ℕ) : ℕ :=
  let a := frontierVar0 w e
  let b := frontierNextVar w e a
  if s = 0 then a else if s = 1 then b else frontierNextVar w e b

theorem frontierVarOf_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {e s : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encUnary) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun x => frontierVarOf (w x) (e x) (s x)) enc encUnary := by
  have ha := frontierVar0_computableInPolyTime hw he
  have hb := frontierNextVar_computableInPolyTime hw he ha
  have hc := frontierNextVar_computableInPolyTime hw he hb
  exact ite_decide (unary_eq' hs (const 0)) ha (ite_decide (unary_eq' hs (const 1)) hb hc)

theorem frontierVarOf_encode (I : BundledThreeLin) (e s : ℕ) :
    frontierVarOf I.encode e s = varOf I e s := by
  simp only [frontierVarOf, frontierVar0_encode, frontierNextVar_encode, varOf, var1, var2]
  rfl

theorem threeLinWireSize_m (I : BundledThreeLin) : weightedWireSize 1 I.encode = I.m := by
  simp [weightedWireSize, weightedWireField, BundledThreeLin.encode, unary,
    Function.iterate_succ_apply]

/-- Extract an equation digit from a tuple index. Only digits below `k` are used. -/
def frontierEqOf (k : ℕ) (w : List Bool) (t j : ℕ) : ℕ :=
  let m := weightedWireSize 1 w
  t / m ^ min j k % m

theorem frontierEqOf_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (k : ℕ) {w : X → List Bool} {t j : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (ht : ComputableInPolyTime t enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => frontierEqOf k (w x) (t x) (j x)) enc encUnary := by
  have hm := (weightedWireSize_computableInPolyTime 1).comp hw
  have hk : ∀ K : ℕ, ComputableInPolyTime (fun x => weightedWireSize 1 (w x) ^ K) enc encUnary := by
    intro K
    induction K with
    | zero => exact const 1
    | succ K ih => simpa only [pow_succ, Function.comp_apply] using unary_mul' ih hm
  have hd : ∀ K : ℕ, ComputableInPolyTime
      (fun x => weightedWireSize 1 (w x) ^ min (j x) K) enc encUnary := by
    intro K
    induction K with
    | zero => simpa only [min_zero, pow_zero] using (const 1 :
        ComputableInPolyTime (fun _ : X => 1) enc encUnary)
    | succ K ih =>
      refine (ite_decide (unary_lt' (const K) hj) (hk (K + 1)) ih).of_enc_eq fun x => ?_
      by_cases h : K < j x
      · simp [h, min_eq_right (show K + 1 ≤ j x by omega)]
      · have hle : j x ≤ K := Nat.le_of_not_gt h
        simp [h, min_eq_left hle, min_eq_left (Nat.le_succ_of_le hle)]
  exact unary_mod' (unary_div' ht (hd k)) hm

theorem frontierEqOf_encode (I : BundledThreeLin) (k t j : ℕ) (hj : j ≤ k) :
    frontierEqOf k I.encode t j = eqOf I t j := by
  simp [frontierEqOf, eqOf, threeLinWireSize_m, min_eq_left hj]

/-- Read the variable in a slot of a tuple with at most `k` equations. -/
def frontierSlotVar (k : ℕ) (w : List Bool) (t s : ℕ) : ℕ :=
  frontierVarOf w (frontierEqOf k w t (s / 3)) (s % 3)

theorem frontierSlotVar_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (k : ℕ) {w : X → List Bool} {t s : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (ht : ComputableInPolyTime t enc encUnary) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun x => frontierSlotVar k (w x) (t x) (s x)) enc encUnary :=
  frontierVarOf_computableInPolyTime hw
    (frontierEqOf_computableInPolyTime k hw ht (unary_div' hs (const 3)))
    (unary_mod' hs (const 3))

theorem frontierSlotVar_encode (I : BundledThreeLin) (k t s : ℕ) (hs : s < 3 * k) :
    frontierSlotVar k I.encode t s = slotVar I t s := by
  have hj : s / 3 ≤ k := by omega
  simp [frontierSlotVar, slotVar, frontierEqOf_encode I k t _ hj, frontierVarOf_encode]

end Hardness.BhangaleKhot.Poly.FE
