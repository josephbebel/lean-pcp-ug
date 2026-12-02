import PCP.HarshaSudan.Encoded.FrontierCNFParser
import PCP.MRTwoQuery.CeilingLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog

/-! Block allocation and subtree occupancy for Frontier source layouts. -/

namespace PCP.HarshaSudan

/-- Count all appearances of a variable, including repetitions in one clause. -/
def frontierSourceOccurrenceCount (w : List Bool) (j : ℕ) : ℕ :=
  ((frontierLayoutClauses w).flatten.filter (fun l => decide (l.2 = j))).length

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceOccurrenceCount_computableInPolyTime :
    ComputableInPolyTime
      (fun p : List Bool × ℕ => frontierSourceOccurrenceCount p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encUnary) encUnary := by
  let lit := Turing.MultiTapeTM.encPair encBool encUnary
  let input := Turing.MultiTapeTM.encPair encBits encUnary
  have hlist := (flatten lit).comp (frontierLayoutClauses_computableInPolyTime.comp (fst encBits encUnary))
  have htest := unary_eq' (snd input lit |>.snd') (fst input lit |>.snd')
  have hfilter := filterWithInput (test := fun p (l : Bool × ℕ) => decide (l.2 = p.2)) hlist htest
  exact (length_list lit).comp hfilter

/-- The minimum block capacity before rounding up to a power of two. -/
def frontierBlockDemand (w : List Bool) (i : ℕ) : ℕ :=
  let v := frontierLayoutNumVars w
  if i < v then max (frontierSourceOccurrenceCount w i) 1
  else max ((frontierLayoutClauses w).getD (i - v) []).length 2

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierBlockDemand_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => frontierBlockDemand p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encUnary) encUnary := by
  let lit := Turing.MultiTapeTM.encPair encBool encUnary
  have hw := fst encBits encUnary
  have hi := snd encBits encUnary
  have hv := frontierLayoutNumVars_computableInPolyTime.comp hw
  have hc := listGetDWithInput (frontierLayoutClauses_computableInPolyTime.comp hw)
    (unary_sub' hi hv) []
  have hd := ComputableInPolyTime.ite (unary_lt' hi hv)
    (unary_max.comp (frontierSourceOccurrenceCount_computableInPolyTime.prod (const 1)))
    (unary_max.comp (((length_list lit).comp hc).prod (const 2)))
  exact hd.of_enc_eq fun _ => by simp [frontierBlockDemand, Function.comp_def]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierBlockSize_computableInPolyTime :
    ComputableInPolyTime
      (fun p : List Bool × ℕ => 2 ^ Nat.clog 2 (frontierBlockDemand p.1 p.2))
      (Turing.MultiTapeTM.encPair encBits encUnary) encUnary := by
  have hd := frontierBlockDemand_computableInPolyTime
  have he := binary_clog_two.comp (unary_to_binary.comp hd)
  apply binary_to_unary_bounded (binary_pow' (const 2) he) (unary_mul' (const 2) hd)
  rintro ⟨w, i⟩
  apply PCP.MRTwoQuery.pow_clog_le_mul_self (by decide)
  simp only [Function.comp_apply, frontierBlockDemand]
  split <;> omega

/-- Round a position up to a multiple of its block's capacity. -/
def frontierAlignBlock (x capacity : ℕ) : ℕ :=
  if x % capacity = 0 then x else (x / capacity + 1) * capacity

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierAlignBlock_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => frontierAlignBlock p.1 p.2)
      (Turing.MultiTapeTM.encPair encUnary encUnary) encUnary := by
  have hx := fst encUnary encUnary
  have hb := snd encUnary encUnary
  have h := ComputableInPolyTime.ite (unary_eq' unary_mod (const 0)) hx
    (unary_mul' (unary_add' unary_div (const 1)) hb)
  exact h.of_enc_eq fun _ => by simp [frontierAlignBlock, Function.comp_def]

/-- Advance from the current block base to the next aligned base. -/
def frontierAllocationStep (w : List Bool) (base i : ℕ) : ℕ :=
  frontierAlignBlock (base + 2 ^ Nat.clog 2 (frontierBlockDemand w i))
    (2 ^ Nat.clog 2 (frontierBlockDemand w (i + 1)))

def frontierAllocationPosition (w : List Bool) (i : ℕ) : ℕ :=
  (List.range i).foldl (frontierAllocationStep w) 0

theorem frontierBlockDemand_le (w : List Bool) (i : ℕ) :
    frontierBlockDemand w i ≤ (frontierLayoutClauses w).flatten.length + 2 := by
  simp only [frontierBlockDemand]
  split
  · have h := List.length_filter_le (fun l : Bool × ℕ => decide (l.2 = i))
      (frontierLayoutClauses w).flatten
    unfold frontierSourceOccurrenceCount
    omega
  · rw [List.getD_eq_getElem?_getD]
    cases h : (frontierLayoutClauses w)[i - frontierLayoutNumVars w]? with
    | none => simp
    | some c =>
      have hm := List.mem_of_getElem? h
      have hsub := List.sublist_flatten_of_mem hm
      simp only [Option.getD_some]
      have := hsub.length_le
      omega

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierAllocationPosition_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => frontierAllocationPosition p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encUnary) encUnary := by
  let input := Turing.MultiTapeTM.encPair encBits encUnary
  let state := Turing.MultiTapeTM.encPair input encUnary
  have hw := (fst input encUnary).fst'.comp (fst state encUnary)
  have hi := snd state encUnary
  have hb := (fst state encUnary).snd'
  have hsize := frontierBlockSize_computableInPolyTime.comp (hw.prod hi)
  have hnext := frontierBlockSize_computableInPolyTime.comp (hw.prod (unary_add' hi (const 1)))
  have hstep := frontierAlignBlock_computableInPolyTime.comp ((unary_add' hb hsize).prod hnext)
  let lit := Turing.MultiTapeTM.encPair encBool encUnary
  have hl := (length_list lit).comp ((flatten lit).comp
    (frontierLayoutClauses_computableInPolyTime.comp (fst encBits encUnary)))
  have hg := unary_mul' (const 4) (unary_add' hl (const 2))
  apply foldlWith_of_bounded_growth (par := fun p : List Bool × ℕ => p)
    (step := fun p base i => frontierAllocationStep p.1 base i)
    id' (range.comp (snd encBits encUnary)) (const 0) hstep hg.polyBounded_length
  rintro ⟨w, n⟩ base i _
  simp only [Turing.MultiTapeTM.encUnary_apply, List.length_replicate, Function.comp_apply,
    frontierAllocationStep, frontierAlignBlock]
  have bound (j : ℕ) : 2 ^ Nat.clog 2 (frontierBlockDemand w j) ≤
      2 * ((frontierLayoutClauses w).flatten.length + 2) := by
    have hd : 1 ≤ frontierBlockDemand w j := by
      simp only [frontierBlockDemand]
      split <;> omega
    exact (PCP.MRTwoQuery.pow_clog_le_mul_self (by decide) hd).trans (Nat.mul_le_mul_left 2 (frontierBlockDemand_le w j))
  let x := base + 2 ^ Nat.clog 2 (frontierBlockDemand w i)
  let capacity := 2 ^ Nat.clog 2 (frontierBlockDemand w (i + 1))
  change (if x % capacity = 0 then x else (x / capacity + 1) * capacity) ≤
    base + 4 * ((frontierLayoutClauses w).flatten.length + 2)
  have hdiv := Nat.div_add_mod x capacity
  have h₀ := bound i
  have h₁ := bound (i + 1)
  split
  · dsimp [x]
    omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / capacity)]
    dsimp [x, capacity] at *
    omega

/-- Test whether a subtree contains the start of a clause block. -/
def frontierTreeUsage (source : List Bool) (size node : ℕ) : Bool :=
  (List.range (frontierLayoutClauses source).length).any fun c =>
    decide (frontierAllocationPosition source (frontierLayoutNumVars source + c) / size = node)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierTreeUsage_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ × ℕ => frontierTreeUsage p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encUnary)) encBool := by
  let nums := Turing.MultiTapeTM.encPair encUnary encUnary
  let input := Turing.MultiTapeTM.encPair encBits nums
  let clause := encList (Turing.MultiTapeTM.encPair encBool encUnary)
  have hx := fst input encUnary
  have hs := hx.fst'
  have hc := snd input encUnary
  have hv := frontierLayoutNumVars_computableInPolyTime.comp hs
  have hbase := frontierAllocationPosition_computableInPolyTime.comp (hs.prod (unary_add' hv hc))
  have htest := unary_eq' (unary_div' hbase hx.snd'.fst') hx.snd'.snd'
  have hcount := (length_list clause).comp (frontierLayoutClauses_computableInPolyTime.comp (fst encBits nums))
  exact anyWithInput (test := fun (p : List Bool × ℕ × ℕ) c =>
    decide (frontierAllocationPosition p.1 (frontierLayoutNumVars p.1 + c) / p.2.1 = p.2.2))
    (range.comp hcount) htest

end PCP.HarshaSudan
