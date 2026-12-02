import Hardness.BhangaleKhot.Emitter.Frontier.Reader
import Mathlib.Data.Set.Finite.List

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open BhangaleKhot.Poly.Apps.AKS

/-- Check that two slots in different tuple equations never occur together in an input equation. -/
def frontierLegitPair (k s r : ℕ) (w : List Bool) (t : ℕ) : Bool :=
  if s / 3 = r / 3 then true else
    let a := frontierSlotVar k w t s
    let b := frontierSlotVar k w t r
    !(List.range (weightedWireSize 1 w)).any fun f => frontierBitV w f a && frontierBitV w f b

theorem frontierLegitPair_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (k s r : ℕ) {w : X → List Bool} {t : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => frontierLegitPair k s r (w x) (t x)) enc encBool := by
  by_cases h : s / 3 = r / 3
  · simpa only [frontierLegitPair, if_pos h] using
      (const true : ComputableInPolyTime (fun _ : X => true) enc encBool)
  have hx := fst enc encUnary
  have hf := snd enc encUnary
  have ha := (frontierSlotVar_computableInPolyTime k hw ht (const s)).comp hx
  have hb := (frontierSlotVar_computableInPolyTime k hw ht (const r)).comp hx
  have htest := bool_and' (frontierBitV_computableInPolyTime (hw.comp hx) hf ha)
    (frontierBitV_computableInPolyTime (hw.comp hx) hf hb)
  have hrange := range.comp ((weightedWireSize_computableInPolyTime 1).comp hw)
  simp only [frontierLegitPair, if_neg h]
  exact bool_not.comp (anyWithInput hrange htest)

def frontierValidT (k : ℕ) (w : List Bool) (t : ℕ) : Bool :=
  decide (t < weightedWireSize 1 w ^ k) &&
    (List.range (k - 1)).all (fun j => decide (frontierEqOf k w t j < frontierEqOf k w t (j + 1))) &&
    (List.range (3 * k)).all (fun s => (List.range (3 * k)).all fun r =>
      decide (s = r) || decide (frontierSlotVar k w t s ≠ frontierSlotVar k w t r)) &&
    (List.range (3 * k)).all (fun s => (List.range (3 * k)).all fun r =>
      frontierLegitPair k s r w t)

theorem frontierValidT_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (k : ℕ) {w : X → List Bool} {t : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => frontierValidT k (w x) (t x)) enc encBool := by
  have hm := (weightedWireSize_computableInPolyTime 1).comp hw
  have hk : ∀ K : ℕ, ComputableInPolyTime (fun x => weightedWireSize 1 (w x) ^ K) enc encUnary := by
    intro K
    induction K with
    | zero => exact const 1
    | succ K ih => simpa only [pow_succ, Function.comp_apply] using unary_mul' ih hm
  have hinc := allConst (List.range (k - 1)) fun j _ =>
    unary_lt' (frontierEqOf_computableInPolyTime k hw ht (const j))
      (frontierEqOf_computableInPolyTime k hw ht (const (j + 1)))
  have hdistinct := allConst (List.range (3 * k)) fun s _ =>
    allConst (List.range (3 * k)) fun r _ =>
      bool_or' (const (decide (s = r))) (by
        apply (bool_not.comp
          (unary_eq' (frontierSlotVar_computableInPolyTime k hw ht (const s))
            (frontierSlotVar_computableInPolyTime k hw ht (const r)))).of_enc_eq
        intro x
        exact congrArg encBool _root_.decide_not)
  have hlegit := allConst (List.range (3 * k)) fun s _ =>
    allConst (List.range (3 * k)) fun r _ => frontierLegitPair_computableInPolyTime k s r hw ht
  exact bool_and' (bool_and' (bool_and' (unary_lt' ht (hk k)) hinc) hdistinct) hlegit

theorem frontierValidT_encode (I : BundledThreeLin) (k t : ℕ) :
    frontierValidT k I.encode t = validT I k t := by
  have all_congr_mem {l : List ℕ} {p q : ℕ → Bool} (h : ∀ a ∈ l, p a = q a) :
      l.all p = l.all q := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun hp a ha => h a ha ▸ hp a ha, fun hq a ha => (h a ha).symm ▸ hq a ha⟩
  simp only [frontierValidT, validT, incr, distinctV, legitBV, threeLinWireSize_m]
  congr 1
  · congr 1
    · congr 1
      apply all_congr_mem
      intro j hj
      have h := List.mem_range.mp hj
      rw [frontierEqOf_encode I k _ _ (by omega), frontierEqOf_encode I k _ _ (by omega)]
    · apply all_congr_mem
      intro s hs
      apply all_congr_mem
      intro r hr
      rw [frontierSlotVar_encode I k _ _ (List.mem_range.mp hs),
        frontierSlotVar_encode I k _ _ (List.mem_range.mp hr)]
  · apply all_congr_mem
    intro s hs
    apply all_congr_mem
    intro r hr
    simp [frontierLegitPair, threeLinWireSize_m, frontierSlotVar_encode I k _ _ (List.mem_range.mp hs),
      frontierSlotVar_encode I k _ _ (List.mem_range.mp hr), frontierBitV_encode, List.any_eq_not_all_not]

/-- List the equality pattern of the slots of two or more tuples in row-major order. -/
def frontierPattern (k B : ℕ) (w : List Bool) (ts : List ℕ) : List Bool :=
  let width := 3 * k * B
  let var := fun i => frontierSlotVar k w (ts.getD (i / (3 * k)) 0) (i % (3 * k))
  (List.range (width * width)).map fun i => decide (var (i / width) = var (i % width))

theorem frontierPattern_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (k B : ℕ) {w : X → List Bool} (hw : ComputableInPolyTime w enc encBits)
    (ts : List (X → ℕ)) (hts : ∀ t ∈ ts, ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => frontierPattern k B (w x) (ts.map (· x)))
      enc (encList encBool) := by
  have hget (i : ℕ) : ComputableInPolyTime (fun x => (ts.map (· x)).getD i 0) enc encUnary := by
    induction ts generalizing i with
    | nil => exact const 0
    | cons t ts ih =>
      cases i with
      | zero => exact hts t List.mem_cons_self
      | succ i => exact ih (fun f hf => hts f (List.mem_cons_of_mem _ hf)) i
  have hvar (i : ℕ) := frontierSlotVar_computableInPolyTime k hw (hget (i / (3 * k)))
    (const (i % (3 * k)))
  exact mapConst _ fun i _ => unary_eq' (hvar (i / (3 * k * B))) (hvar (i % (3 * k * B)))

theorem frontierPattern_encode (I : BundledThreeLin) (k B : ℕ) (ts : List ℕ) :
    frontierPattern k B I.encode ts =
      (List.range ((3 * k * B) * (3 * k * B))).map fun i =>
        decide (jointVar I k ts (i / (3 * k * B)) = jointVar I k ts (i % (3 * k * B))) := by
  unfold frontierPattern
  apply List.map_congr_left
  intro i hi
  have hk : 0 < 3 * k := by
    by_contra! h
    have hi' := List.mem_range.mp hi
    rw [Nat.eq_zero_of_le_zero h, Nat.zero_mul, Nat.zero_mul] at hi'
    omega
  simp only [jointVar, frontierSlotVar_encode I k _ _ (Nat.mod_lt _ hk)]
  rfl

theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i) := by
  apply List.ext_getElem
  · simp
  · intros
    simp

theorem frontierPattern_read_encode (I : BundledThreeLin) (k B : ℕ) (ts : List ℕ)
    (a b : Fin (3 * k * B)) :
    bitAt (frontierPattern k B I.encode ts) (finProdFinEquiv (a, b)) = pat I k ts B a b := by
  let i : Fin ((3 * k * B) * (3 * k * B)) := finProdFinEquiv (a, b)
  rw [frontierPattern_encode]
  rw [map_range_eq_ofFn, bitAt_ofFn _ i]
  change decide (jointVar I k ts (i.val / (3 * k * B)) =
    jointVar I k ts (i.val % (3 * k * B))) = _
  have ha : i.val / (3 * k * B) = a.val := by
    have he := congrArg (fun p : Fin (3 * k * B) × Fin (3 * k * B) => p.1.val)
      (finProdFinEquiv.symm_apply_apply (a, b))
    exact he
  have hb : i.val % (3 * k * B) = b.val := by
    have he := congrArg (fun p : Fin (3 * k * B) × Fin (3 * k * B) => p.2.val)
      (finProdFinEquiv.symm_apply_apply (a, b))
    exact he
  rw [ha, hb]
  rfl

/-- Read the right-hand-side vector of a tuple in equation order. -/
def frontierRhsVec (k : ℕ) (w : List Bool) (t : ℕ) : List Bool :=
  (List.range k).map fun j => frontierRhs w (frontierEqOf k w t j)

theorem frontierRhsVec_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (k : ℕ) {w : X → List Bool} {t : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => frontierRhsVec k (w x) (t x)) enc (encList encBool) :=
  mapConst _ fun j _ => frontierRhs_computableInPolyTime hw
    (frontierEqOf_computableInPolyTime k hw ht (const j))

theorem frontierRhsVec_encode (I : BundledThreeLin) (k t : ℕ) :
    frontierRhsVec k I.encode t = List.ofFn (fun j : Fin k => decide (rhsVec I k t j = 1)) := by
  unfold frontierRhsVec
  let f : ℕ → Bool := fun j => decide (rhsV I (eqOf I t j) = 1)
  change _ = List.ofFn (fun j : Fin k => f j)
  rw [← map_range_eq_ofFn]
  apply List.map_congr_left
  intro j hj
  rw [frontierEqOf_encode I k _ _ (Nat.le_of_lt (List.mem_range.mp hj)), frontierRhs_encode]

theorem bitsEqConst_computableInPolyTime (key : List Bool) :
    ComputableInPolyTime (fun w : List Bool => decide (w = key)) encBits encBool := by
  have hlength := unary_eq' length_bits (const key.length)
  have hentry (i : ℕ) : ComputableInPolyTime
      (fun w : List Bool => decide (w[i]?.getD false = bitAt key i)) encBits encBool := by
    have hread := optionGetDWithInput (bitsGetElem? id' (const i)) (const false)
    cases h : bitAt key i
    · exact (bool_not.comp hread).of_enc_eq fun w => by cases hw : w[i]?.getD false <;> simp [hw]
    · exact hread.of_enc_eq fun w => by cases hw : w[i]?.getD false <;> simp [hw]
  have hentries := allConst (List.range key.length) fun i _ => hentry i
  apply (bool_and' hlength hentries).of_enc_eq
  intro w
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro rfl
    simp [bitAt, List.getD_eq_getElem?_getD]
  · rintro ⟨hlen, hentries⟩
    apply List.ext_getElem hlen
    intro i hw hk
    have hi := hentries i hk
    simpa [bitAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw,
      List.getElem?_eq_getElem hk] using hi

/-- Evaluate a finite table, with a fixed default for keys outside the table. -/
def frontierLookup {Y : Type} (fallback : Y) (rows : List (List Bool × Y)) (key : List Bool) : Y :=
  match rows with
  | [] => fallback
  | (bits, value) :: rest => if key = bits then value else frontierLookup fallback rest key

theorem frontierLookup_computableInPolyTime {Y : Type} (enc : Y ↪ List Bool)
    (fallback : Y) (rows : List (List Bool × Y)) :
    ComputableInPolyTime (frontierLookup fallback rows) encBits enc := by
  induction rows with
  | nil => exact const fallback
  | cons entry rows ih =>
    exact ite_decide (bitsEqConst_computableInPolyTime entry.1) (const entry.2) ih

/-- A function on words of bounded length is a fixed finite table. -/
theorem boundedWordTable_computableInPolyTime {X Y : Type} {input : X ↪ List Bool}
    (output : Y ↪ List Bool) (limit : ℕ) (fallback : Y) (f : List Bool → Y)
    {word : X → List Bool} (hw : ComputableInPolyTime word input encBits)
    (hbound : ∀ x, (word x).length ≤ limit) :
    ComputableInPolyTime (fun x => f (word x)) input output := by
  classical
  let keys := (List.finite_length_le Bool limit).toFinset.toList
  have hlookup (ks : List (List Bool)) (w : List Bool) (h : w ∈ ks) :
      frontierLookup fallback (ks.map fun k => (k, f k)) w = f w := by
    induction ks with
    | nil => simp at h
    | cons k ks ih =>
      by_cases he : w = k
      · simp [frontierLookup, he]
      · simp only [List.map_cons, frontierLookup, ite_eq_right he]
        exact ih ((List.mem_cons.mp h).resolve_left he)
  exact ((frontierLookup_computableInPolyTime output fallback _).comp hw).of_enc_eq fun x => by
    exact congrArg output ((hlookup keys (word x) (by simpa [keys] using hbound x)).symm)

end Hardness.BhangaleKhot.Poly.FE
