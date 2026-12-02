import Codes.Framing.StreamComplexity
import UniqueGames.KMS.Raw.Transport.OrderedOutput

/-!
# Frontier serialization of an ordered KMS relation stream

The candidate scan emits optional fixed-width words. The terminal stage
discards absent records, keeps the last occurrence of each word, and
concatenates the survivors. This is exactly the ordered raw output wire.
-/

namespace UniqueGames.KMS.ComputationalEncoding

open Codes.OptionalWords
open ExecutableSourceEncoding

noncomputable section

/-- Serializing rectangular words in row-major order is list concatenation. -/
theorem rawFixedWidthWordsEncodeBits_map_ofFn_eq_flatten {w : ℕ}
    (words : List (Fin w → Bool)) :
    rawFixedWidthWordsEncodeBits (w := w) (words.map List.ofFn) =
      (words.map List.ofFn).flatten := by
  rw [rawFixedWidthWordsEncodeBits_map_ofFn_eq]
  by_cases hw : w = 0
  · subst w
    simp
  · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
    rw [List.ofFn_mul]
    apply congrArg List.flatten
    calc
      List.ofFn (fun i : Fin words.length =>
          List.ofFn (fun j : Fin w =>
            fixedWidthWordsEncode words
              ⟨(i : ℕ) * w + (j : ℕ), by
                calc
                  (i : ℕ) * w + (j : ℕ) < (i : ℕ) * w + w :=
                    Nat.add_lt_add_left j.isLt _
                  _ = Nat.succ (i : ℕ) * w := by rw [Nat.succ_mul]
                  _ ≤ words.length * w :=
                    Nat.mul_le_mul_right w (Nat.succ_le_of_lt i.isLt)⟩)) =
          List.ofFn (fun i : Fin words.length => List.ofFn (words[i])) := by
        congr 1
        funext i
        congr 1
        funext j
        have hq :
            (⟨(i : ℕ) * w + (j : ℕ), by
                calc
                  (i : ℕ) * w + (j : ℕ) < (i : ℕ) * w + w :=
                    Nat.add_lt_add_left j.isLt _
                  _ = Nat.succ (i : ℕ) * w := by rw [Nat.succ_mul]
                  _ ≤ words.length * w :=
                    Nat.mul_le_mul_right w (Nat.succ_le_of_lt i.isLt)⟩ :
              Fin (words.length * w)) =
              finProdFinEquiv (i, j) := by
          apply Fin.ext
          simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
        rw [hq, fixedWidthWordsEncode_at_wordIndex]
        rfl
      _ = (words.map List.ofFn) := by
        exact List.ofFn_getElem_eq_map words List.ofFn

theorem rawFixedWidthWordsEncodeBits_eq_flatten {w : ℕ}
    (words : List (List Bool)) (hw : ∀ word ∈ words, word.length = w) :
    rawFixedWidthWordsEncodeBits (w := w) words = words.flatten := by
  let rows : List (Fin w → Bool) :=
    words.map fun word (i : Fin w) => word.getD i.val false
  have hrows : rows.map List.ofFn = words := by
    change (words.map _).map List.ofFn = words
    rw [List.map_map]
    conv_rhs => rw [← List.map_id words]
    apply List.map_congr_left
    intro word hword
    apply List.ext_getElem
    · simp [hw word hword]
    · intro i hi hj
      have hlt : i < word.length := hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  rw [← hrows, rawFixedWidthWordsEncodeBits_map_ofFn_eq_flatten]

/-- The terminal machine on the framed candidate stream agrees with the
existing ordered raw output for every typed source. -/
theorem rawOrderedRelationWordStreamWire_eq_dedupPayloads
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    rawOrderedRelationWordStreamWire (ell := ell) (k := k) hell source =
      dedupPayloads (encodeStream (rawOrderedRelationWordOptions (ell := ell) (k := k)
        hell source)) := by
  let words := rawOrderedRelationWordOptions (ell := ell) (k := k) hell source
  rw [rawOrderedRelationWordStreamWire, rawOrderedRelationWordStreamInitial,
    rawOrderedRelationWordStreamRun_initial_eq_dedup, dedupPayloads_encodeStream]
  change rawFixedWidthWordsEncodeBits _ = (words.filterMap id).dedup.flatten
  apply rawFixedWidthWordsEncodeBits_eq_flatten
  intro word hword
  obtain ⟨record, hrecord, heq⟩ := List.mem_filterMap.mp (List.mem_dedup.mp hword)
  change record = some word at heq
  subst record
  change some word ∈ (rawRelationSlotWireBuffers source _).map
    (fun buffer =>
      (rawRelationSlotRuntimeRawWord? (n := n) (m := m) (ell := ell) (k := k) buffer).map
        List.ofFn) at hrecord
  obtain ⟨buffer, _, hb⟩ := List.mem_map.mp hrecord
  cases h : rawRelationSlotRuntimeRawWord? (n := n) (m := m) (ell := ell) (k := k) buffer with
  | none => simp [h] at hb
  | some runtimeWord =>
    simp only [h, Option.map_some, Option.some.injEq] at hb
    rw [← hb, List.length_ofFn]

end

end UniqueGames.KMS.ComputationalEncoding
