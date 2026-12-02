import PCP.HarshaSudan.Encoded.CNF.FrontierAllocation

/-! Block lookup and evaluation gates for Frontier source layouts. -/

namespace PCP.HarshaSudan

/-- Find the block containing a leaf, using the number of blocks as the miss value. -/
def frontierBlockSearch (w : List Bool) (n : ℕ) : ℕ :=
  let count := frontierLayoutNumVars w + (frontierLayoutClauses w).length
  ((List.range count).find? fun i =>
    let base := frontierAllocationPosition w i
    decide (base ≤ n ∧ n < base + 2 ^ Nat.clog 2 (frontierBlockDemand w i))).getD count

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierBlockSearch_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => frontierBlockSearch p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encUnary) encUnary := by
  let lit := Turing.MultiTapeTM.encPair encBool encUnary
  let input := Turing.MultiTapeTM.encPair encBits encUnary
  have hw := fst encBits encUnary
  have hn := (fst input encUnary).snd'
  have harg := (hw.comp (fst input encUnary)).prod (snd input encUnary)
  have hbase := frontierAllocationPosition_computableInPolyTime.comp harg
  have hcap := frontierBlockSize_computableInPolyTime.comp harg
  have hcount := unary_add' (frontierLayoutNumVars_computableInPolyTime.comp hw)
    (((length_list (encList lit)).comp frontierLayoutClauses_computableInPolyTime).comp hw)
  have hfind := findWithInput (test := fun (p : List Bool × ℕ) i =>
    decide (frontierAllocationPosition p.1 i ≤ p.2 ∧
      p.2 < frontierAllocationPosition p.1 i + 2 ^ Nat.clog 2 (frontierBlockDemand p.1 i)))
    (range.comp hcount) ((bool_and' (unary_le' hbase hn) (unary_lt' hn (unary_add' hbase hcap))).of_enc_eq
      fun _ => by simp [Function.comp_def])
  exact optionGetDWithInput hfind hcount

/-- Look up a literal at a leaf, treating variable blocks, padding, and gaps as empty. -/
def frontierLeafLiteral (w : List Bool) (n : ℕ) : Option (Bool × ℕ) :=
  let i := frontierBlockSearch w n
  let v := frontierLayoutNumVars w
  let c := (frontierLayoutClauses w).getD (i - v) []
  let offset := n - frontierAllocationPosition w i
  if v ≤ i ∧ offset < c.length then some (c.getD offset (false, 0)) else none

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierLeafLiteral_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => frontierLeafLiteral p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encUnary)
      (encOption (Turing.MultiTapeTM.encPair encBool encUnary)) := by
  let lit := Turing.MultiTapeTM.encPair encBool encUnary
  have hw := fst encBits encUnary
  have hn := snd encBits encUnary
  have hi := frontierBlockSearch_computableInPolyTime
  have hv := frontierLayoutNumVars_computableInPolyTime.comp hw
  have hc := listGetDWithInput (frontierLayoutClauses_computableInPolyTime.comp hw)
    (unary_sub' hi hv) []
  have hbase := frontierAllocationPosition_computableInPolyTime.comp (hw.prod hi)
  have ho := unary_sub' hn hbase
  have htest := bool_and' (unary_le' hv hi) (unary_lt' ho ((length_list lit).comp hc))
  have hresult := (optionSome lit).comp (listGetDWithInput hc ho (false, 0))
  exact (ComputableInPolyTime.ite htest hresult (const none)).of_enc_eq
    fun _ => by simp [frontierLeafLiteral, lit]

/-- Get the exponent of the block containing a leaf, defaulting to zero in a gap. -/
def frontierSourceBlockExponent (source : List Bool) (leaf : ℕ) : ℕ :=
  let i := frontierBlockSearch source leaf
  if i < frontierLayoutNumVars source + (frontierLayoutClauses source).length then
    Nat.clog 2 (frontierBlockDemand source i)
  else 0

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceBlockExponent_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => frontierSourceBlockExponent p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encUnary) encUnary := by
  let lit := Turing.MultiTapeTM.encPair encBool encUnary
  have hs := fst encBits encUnary
  have hi := frontierBlockSearch_computableInPolyTime
  have hn := unary_add' (frontierLayoutNumVars_computableInPolyTime.comp hs)
    (((length_list (encList lit)).comp frontierLayoutClauses_computableInPolyTime).comp hs)
  have hd := frontierBlockDemand_computableInPolyTime.comp (hs.prod hi)
  have he := binary_clog_two.comp (unary_to_binary.comp hd)
  exact (ComputableInPolyTime.ite (unary_lt' hi hn) he (const 0)).of_enc_eq
    fun _ => by simp [frontierSourceBlockExponent]

/-- Apply a literal's polarity to the leaf value, returning false for an unoccupied leaf. -/
def frontierLeafMask (source : List Bool) (leaf : ℕ) (value : Bool) : Bool :=
  (frontierLeafLiteral source leaf).elim false (fun l => value == l.1)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierLeafMask_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ × Bool => frontierLeafMask p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBool)) encBool := by
  let lit := Turing.MultiTapeTM.encPair encBool encUnary
  let nums := Turing.MultiTapeTM.encPair encUnary encBool
  let input := Turing.MultiTapeTM.encPair encBits nums
  have hv := (fst input lit).snd'.snd'
  have hsign := (snd input lit).fst'
  have heq := of_finite (encIn := Turing.MultiTapeTM.encPair encBool encBool) (encOut := encBool)
    (fun p : Bool × Bool => p.1 == p.2)
  exact optionElimWithInput (body := fun p (l : Bool × ℕ) => p.2.2 == l.1)
    (frontierLeafLiteral_computableInPolyTime.comp ((fst encBits nums).prod (snd encBits nums |>.fst')))
    (const false) (heq.comp (hv.prod hsign))

/-- Compute the tree gate on two child values, using the supplied subtree size. -/
def frontierTreeGate (source : List Bool) (level size node : ℕ) (a b : Bool) : Bool :=
  let exponent := frontierSourceBlockExponent source (node * size)
  let child0 := 2 * node
  let child1 := child0 + 1
  if exponent < level then
    let previousSize := if level = 0 then 1 else size / 2
    (!frontierTreeUsage source previousSize child0 || a) &&
      (!frontierTreeUsage source previousSize child1 || b)
  else if level = 1 then
    frontierLeafMask source child0 a || frontierLeafMask source child1 b
  else a || b

open Turing.MultiTapeTM in
abbrev frontierTreeGateEncoding :=
  Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary
    (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary
      (Turing.MultiTapeTM.encPair encBool encBool))))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierTreeGate_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ × ℕ × ℕ × Bool × Bool =>
      frontierTreeGate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      frontierTreeGateEncoding encBool := by
  have hx : ComputableInPolyTime (fun x => x) frontierTreeGateEncoding frontierTreeGateEncoding := id'
  have hs := hx.fst'
  have hl := hx.snd'.fst'
  have hz := hx.snd'.snd'.fst'
  have hn := hx.snd'.snd'.snd'.fst'
  have ha := hx.snd'.snd'.snd'.snd'.fst'
  have hb := hx.snd'.snd'.snd'.snd'.snd'
  have he := frontierSourceBlockExponent_computableInPolyTime.comp (hs.prod (unary_mul' hn hz))
  have h0 := unary_mul' (const 2) hn
  have h1 := unary_add' h0 (const 1)
  have hprev := ComputableInPolyTime.ite (unary_eq' hl (const 0)) (const 1) (unary_div' hz (const 2))
  have hu0 := frontierTreeUsage_computableInPolyTime.comp (hs.prod (hprev.prod h0))
  have hu1 := frontierTreeUsage_computableInPolyTime.comp (hs.prod (hprev.prod h1))
  have hc := bool_and' (bool_or.comp ((bool_not.comp hu0).prod ha))
    (bool_or.comp ((bool_not.comp hu1).prod hb))
  have hm0 := frontierLeafMask_computableInPolyTime.comp (hs.prod (h0.prod ha))
  have hm1 := frontierLeafMask_computableInPolyTime.comp (hs.prod (h1.prod hb))
  have hd := ComputableInPolyTime.ite (unary_eq' hl (const 1))
    (bool_or.comp (hm0.prod hm1)) (bool_or.comp (ha.prod hb))
  exact (ComputableInPolyTime.ite (unary_lt' he hl) hc hd).of_enc_eq
    fun _ => by simp [frontierTreeGate, Function.comp_def]

end PCP.HarshaSudan
