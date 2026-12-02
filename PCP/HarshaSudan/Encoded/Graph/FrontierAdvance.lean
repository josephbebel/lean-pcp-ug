import PCP.HarshaSudan.BinaryField.FrontierCounter

/-! Candidate enumeration for the Frontier graph scan. -/

namespace PCP.HarshaSudan

/-- Advance the layer counter first, then advance the vertex word and reset the layer. -/
def frontierGraphCandidateAdvance (word : List Bool) (layer limit : ℕ) : List Bool × ℕ :=
  if limit ≤ layer + 1 then (frontierCandidateNextWord word, 0) else (word, layer + 1)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierGraphCandidateAdvance_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ × ℕ => frontierGraphCandidateAdvance p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encUnary))
      (Turing.MultiTapeTM.encPair encBits encUnary) := by
  let nums := Turing.MultiTapeTM.encPair encUnary encUnary
  have hw := fst encBits nums
  have hp := snd encBits nums
  have hj := unary_add' hp.fst' (const 1)
  exact (ComputableInPolyTime.ite (unary_le' hp.snd' hj)
    ((frontierCandidateNextWord_computableInPolyTime.comp hw).prod (const 0))
    (hw.prod hj)).of_enc_eq fun _ => by simp [frontierGraphCandidateAdvance]

end PCP.HarshaSudan
