import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierNodeQuery
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierMatrixQuery
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierUpdateQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

namespace PCP.HarshaSudan.BinaryPolynomial

/-- Select the matrix slot, falling back to the last matrix beyond its index. -/
def frontierSourceMatrixByIndex (C scale u : ℕ) (source : List Bool) (rank slot : ℕ) :
    List Bool :=
  if slot = 0 then frontierSourceMatrixQuery C scale u 0 source rank
  else if slot = 1 then frontierSourceMatrixQuery C scale u 1 source rank
  else if slot = 2 then frontierSourceMatrixQuery C scale u 2 source rank
  else if slot = 3 then frontierSourceMatrixQuery C scale u 3 source rank
  else if slot = 4 then frontierSourceMatrixQuery C scale u 4 source rank
  else frontierSourceMatrixQuery C scale u 5 source rank

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceMatrixByIndex_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun x : List Bool × ℕ × ℕ =>
      frontierSourceMatrixByIndex C scale u x.1 x.2.1 x.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encUnary)) encBits := by
  let args := Turing.MultiTapeTM.encPair encUnary encUnary
  have hs := fst encBits args
  have hr := snd encBits args
  have pick (k : Fin 6) := (frontierSourceMatrixQuery_computableInPolyTime C scale u k).comp
    (hs.prod hr.fst')
  have test (k : ℕ) := unary_eq' hr.snd' (const k)
  have h := ComputableInPolyTime.ite (test 0) (pick 0) <|
    ComputableInPolyTime.ite (test 1) (pick 1) <|
    ComputableInPolyTime.ite (test 2) (pick 2) <|
    ComputableInPolyTime.ite (test 3) (pick 3) <|
    ComputableInPolyTime.ite (test 4) (pick 4) (pick 5)
  unfold frontierSourceMatrixByIndex
  simpa only [Function.comp_def, decide_eq_true_eq] using h

/-- Dispatch a ranked GapPCS query through the Frontier node, matrix, and grid routines. -/
def frontierSourceGapPCSQuery (C scale u : ℕ) (source : List Bool) (rank index : ℕ) : List Bool :=
  let m := frontierSourceMM C scale (frontierTotalSourceSize source)
  let nodeEnd := m + 4
  let matrixEnd := nodeEnd + 6
  let degree := (frontierSourceModuli C scale u source).2.length
  let grid := min (sourceCapProgram C scale source).length (2 ^ degree)
  let offset := index - matrixEnd
  if index < nodeEnd then frontierSourceNodeQuery C scale u source rank index
  else if index < matrixEnd then
    frontierSourceMatrixByIndex C scale u source rank (index - nodeEnd)
  else if offset < (m + 2) * grid then
    frontierSourceUpdateQuery C scale u source rank (offset / grid) (offset % grid)
  else frontierSourceNodeQuery C scale u source rank 0

attribute [local irreducible] frontierSourceNodeQuery frontierSourceMatrixQuery
  frontierSourceUpdateQuery frontierSourceMatrixByIndex frontierSourceModuli

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceGapPCSQuery_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun x : List Bool × ℕ × ℕ =>
      frontierSourceGapPCSQuery C scale u x.1 x.2.1 x.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encUnary)) encBits := by
  let args := Turing.MultiTapeTM.encPair encUnary encUnary
  have hs := fst encBits args
  have hr := snd encBits args
  have hi := hr.snd'
  have hm := (frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)
  have hn := unary_add' hm (const 4)
  have hme := unary_add' hn (const 6)
  have hd := length_bits.comp ((frontierSourceModuli_computableInPolyTime C scale u).comp hs).snd'
  have hcap := (sourceCapProgram_length_computableInPolyTime C scale).comp hs
  have hg := binary_min_unary' hcap (binary_two_pow.comp hd)
  have hoff := unary_sub' hi hme
  have hnode := frontierSourceNodeQuery_computableInPolyTime C scale u
  have hmat := (frontierSourceMatrixByIndex_computableInPolyTime C scale u).comp
    (hs.prod (hr.fst'.prod (unary_sub' hi hn)))
  have hup := (frontierSourceUpdateQuery_computableInPolyTime C scale u).comp
    (hs.prod (hr.fst'.prod ((unary_div' hoff hg).prod (unary_mod' hoff hg))))
  have hdefault := hnode.comp (hs.prod (hr.fst'.prod (const 0)))
  have h := ComputableInPolyTime.ite (unary_lt' hi hn) hnode <|
    ComputableInPolyTime.ite (unary_lt' hi hme) hmat <|
    ComputableInPolyTime.ite (unary_lt' hoff (unary_mul' (unary_add' hm (const 2)) hg)) hup hdefault
  unfold frontierSourceGapPCSQuery
  simpa only [Function.comp_def, decide_eq_true_eq] using h

end PCP.HarshaSudan.BinaryPolynomial
