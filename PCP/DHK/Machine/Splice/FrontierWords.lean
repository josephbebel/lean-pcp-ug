import PCP.DHK.Machine.Splice.FrontierOuterCall
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap

/-! Polynomial-time writing of a runtime number of indexed wire words. -/

namespace PCP.DHK.Encoding

open UniqueGames.DKKMS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Frame the indexed words in order and append the supplied suffix. -/
def encodeIndexedWords (count : ℕ) (words : ℕ → List Bool) (suffix : List Bool) : List Bool :=
  ((List.range count).map words).foldr wirePair suffix

theorem encodeIndexedWords_eq_encodeFinWords (count : ℕ) (words : ℕ → List Bool)
    (suffix : List Bool) :
    encodeIndexedWords count words suffix = encodeFinWords count (fun i => words i.val) suffix := by
  induction count generalizing words with
  | zero => rfl
  | succ count ih =>
    simp only [encodeIndexedWords, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.foldr_cons, encodeFinWords, Fin.val_zero]
    congr 1
    exact ih (fun i => words i.succ)

/-- Compute just the indexed words that will be emitted. Their total encoded length
bounds the growth of the framing fold. -/
theorem encodeIndexedWords_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {count : α → ℕ} {word : α → ℕ → List Bool} {suffix : α → List Bool}
    (hcount : ComputableInPolyTime count enc encUnary)
    (hword : ComputableInPolyTime (fun p : α × ℕ => word p.1 p.2)
      (encPair enc encUnary) encBits)
    (hsuffix : ComputableInPolyTime suffix enc encBits) :
    ComputableInPolyTime (fun x => encodeIndexedWords (count x) (word x) (suffix x))
      enc encBits := by
  let words := fun x => (List.range (count x)).map (word x)
  have hwords : ComputableInPolyTime words enc (encList encBits) :=
    mapWithInput (f := word) (unary_range' hcount) hword
  have hreverse := listReverseWithInput hwords
  let acc := encPair encBool encBits
  have hstep : ComputableInPolyTime (fun p : (Bool × List Bool) × List Bool => wirePair p.2 p.1.2)
      (encPair acc encBits) encBits :=
    wirePair_computableInPolyTime.comp ((snd acc encBits).prod (fst acc encBits).snd')
  have hfold := foldlWith_of_bounded_growth (step := fun (_ : Bool) suffix word => wirePair word suffix)
    (const false) hreverse hsuffix hstep
    (growth := fun x => 2 * (encList encBits (words x)).length + 2)
    (((PolyBounded.const 2).mul hwords.polyBounded_length).add (.const 2))
    (by
      intro x rest value hmem
      have hv := length_le_encList_of_mem encBits (List.mem_reverse.mp hmem)
      simp only [encBits_apply, wirePair_length] at hv ⊢
      omega)
  exact hfold.of_enc_eq fun x => by
    simp only [encodeIndexedWords, words, List.foldl_reverse]

end PCP.DHK.Encoding
