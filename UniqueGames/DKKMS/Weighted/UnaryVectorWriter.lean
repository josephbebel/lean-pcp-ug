import UniqueGames.DKKMS.Weighted.UnaryVectorReader

namespace UniqueGames.DKKMS

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Emit one unary block and a delimiter for each index. -/
def writeUnaryVector (n : ℕ) (f : ℕ → ℕ) : List Bool :=
  (List.range n).flatMap fun i => wirePair (unary (f i)) []

theorem writeUnaryVector_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {n : X → ℕ} {f : X → ℕ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime (fun p : X × ℕ => f p.1 p.2) (encPair enc encUnary) encUnary) :
    ComputableInPolyTime (fun x => writeUnaryVector (n x) (f x)) enc encBits :=
  flatMapToBitsWithInput (f := fun x i => wirePair (unary (f x i)) []) (range.comp hn)
    (wirePair_computableInPolyTime.comp (((bitsReplicate true).comp hf).prod (const [])))

theorem writeUnaryVector_eq {n : ℕ} (f : ℕ → ℕ) (v : Fin n → ℕ)
    (hv : ∀ i : Fin n, f i.val = v i) : writeUnaryVector n f = unaryVec v := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    unfold writeUnaryVector
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    change wirePair (unary (f 0)) [] ++ writeUnaryVector n (fun i => f (i + 1)) = _
    have hzero : f 0 = v 0 := hv 0
    rw [hzero, ih (fun i => f (i + 1)) (fun j => v j.succ)
      (fun j => hv j.succ)]
    simp only [unaryVec, wirePair, List.append_nil]

end UniqueGames.DKKMS
