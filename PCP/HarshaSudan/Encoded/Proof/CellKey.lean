import UniqueGames.DKKMS.WirePairReader

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- The proof-cell key of a question to a given prover: `wirePair (prover in unary) question`. The
prover index is part of the key, so equal questions to different provers are different cells. -/
def proofCellKey (prover : ℕ) (question : List Bool) : List Bool :=
  wirePair (List.replicate prover false) question

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem proofCellKey_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {prover : α → ℕ} {question : α → List Bool}
    (hi : ComputableInPolyTime prover enc Turing.MultiTapeTM.encUnary)
    (hq : ComputableInPolyTime question enc encBits) :
    ComputableInPolyTime (fun x => proofCellKey (prover x) (question x)) enc encBits := by
  have ht := (bitsReplicate false).comp hi
  exact UniqueGames.DKKMS.wirePair_computableInPolyTime.comp (ht.prod hq)

theorem proofCellKey_eq_iff {i j : ℕ} {q t : List Bool} :
    proofCellKey i q=proofCellKey j t ↔ i=j ∧ q=t := by
  constructor
  · intro h
    have hi := congrArg (fun word => (wirePairPrefix word).length) h
    have hq := congrArg wirePairSuffix h
    simp only [proofCellKey,wirePairPrefix_wirePair,List.length_replicate] at hi
    simp only [proofCellKey,wirePairSuffix_wirePair] at hq
    exact ⟨hi,hq⟩
  · rintro ⟨rfl,rfl⟩
    rfl

end PCP.HarshaSudan
