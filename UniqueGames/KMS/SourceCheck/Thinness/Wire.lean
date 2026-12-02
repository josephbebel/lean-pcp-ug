import UniqueGames.KMS.SourceCheck.Card.Universal
import UniqueGames.KMS.Encoding.Source

/-!
# KMS: two-tape input layout for the pairwise thinness check

This file fixes the input words for the machine that checks pairwise thinness of a source
`3Lin` instance in the Khot–Minzer–Safra (KMS) reduction, which scans all ordered pairs of
source rows. The left word carries the dimensions `n` and `m` in unary followed by the
self-delimiting row-major source wire; the right word lists every ordered pair of row indices,
each index in unary. The file proves the decoding laws for these words and that the pair list
enumerates each ordered pair; the transition relation of the thinness check is defined
elsewhere.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding

noncomputable section

/-- The code of an ordered pair of row indices `(e, e')`: both indices in unary. -/
def rawSourceThinPairCode {m : ℕ} (e e' : Fin m) : List Bool :=
  universalUnaryNat e.val ++ universalUnaryNat e'.val

/-- A list of all ordered pairs of indices in `Fin m`: the pair `(m-1, m-1)` first, then every
pair with first coordinate below `m - 1`, then the pairs `(m-1, e')` with `e' < m - 1`. -/
def rawSourceThinIndexPairs (m : ℕ) : List (Fin m × Fin m) :=
  match m with
  | 0 => []
  | k + 1 =>
      let top : Fin (k + 1) := Fin.last k
      (top, top) ::
        ((ExecutableSourceEncoding.Raw.finList k).flatMap (fun e =>
          (ExecutableSourceEncoding.Raw.finList (k + 1)).map
            (fun e' => (Fin.castSucc e, e'))) ++
        (ExecutableSourceEncoding.Raw.finList k).map
          (fun e' => (top, Fin.castSucc e')))

/-- The right input word: the concatenated codes `rawSourceThinPairCode` of all pairs in
`rawSourceThinIndexPairs m`. -/
def rawSourceThinIndexWord (m : ℕ) : List Bool :=
  (rawSourceThinIndexPairs m).flatMap fun p => rawSourceThinPairCode p.1 p.2

theorem rawSourceThinPairCode_decode (e e' : Fin m) (rest : List Bool) :
    universalDecodeUnary (rawSourceThinPairCode e e' ++ rest) =
      some (e.val, universalUnaryNat e'.val ++ rest) := by
  simp [rawSourceThinPairCode, universalDecodeUnary_unaryNat, List.append_assoc]

theorem rawSourceThinIndexPairs_mem_iff {m : ℕ} (e e' : Fin m) :
    (e, e') ∈ rawSourceThinIndexPairs m ↔
      e ∈ ExecutableSourceEncoding.Raw.finList m ∧
      e' ∈ ExecutableSourceEncoding.Raw.finList m := by
  cases m with
  | zero => exact Fin.elim0 e
  | succ k =>
      let top : Fin (k + 1) := Fin.last k
      refine Fin.lastCases ?_ (fun e0 => ?_) e
      · refine Fin.lastCases ?_ (fun e'0 => ?_) e'
        · simp [rawSourceThinIndexPairs]
          exact ExecutableSourceEncoding.Raw.finList_mem (k + 1) top
        · simp [rawSourceThinIndexPairs, List.mem_flatMap,
            ExecutableSourceEncoding.Raw.finList_mem]
      · refine Fin.lastCases ?_ (fun e'0 => ?_) e'
        · simp [rawSourceThinIndexPairs, List.mem_flatMap,
            ExecutableSourceEncoding.Raw.finList_mem]
        · simp [rawSourceThinIndexPairs, List.mem_flatMap,
            ExecutableSourceEncoding.Raw.finList_mem]

theorem rawSourceThinIndexPairs_length (m : ℕ) :
    (rawSourceThinIndexPairs m).length = m * m := by
  cases m with
  | zero => rfl
  | succ k =>
      simp [rawSourceThinIndexPairs, rawFinList_length]
      ring

theorem rawSourceThinIndexPairs_all_eq_true_iff
    {m : ℕ} {p : (Fin m × Fin m) → Bool} :
    (rawSourceThinIndexPairs m).all p = true ↔
      ∀ e e' : Fin m, p (e, e') = true := by
  constructor
  · intro h e e'
    exact (List.all_eq_true.mp h) (e, e')
      ((rawSourceThinIndexPairs_mem_iff e e').2 ⟨
        ExecutableSourceEncoding.Raw.finList_mem m e,
        ExecutableSourceEncoding.Raw.finList_mem m e'⟩)
  · intro h
    apply List.all_eq_true.mpr
    intro pair hp
    exact h pair.1 pair.2

theorem rawSourceThinIndexWord_pairCode_length {m : ℕ} (e e' : Fin m) :
    (rawSourceThinPairCode e e').length = e.val + e'.val + 2 := by
  simp [rawSourceThinPairCode, universalUnaryNat, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]

end

end ComputationalEncoding
end UniqueGames.KMS
