import PCP.HarshaSudan.Encoded.Graph.RoutingRawRowAt
import PCP.HarshaSudan.Encoded.Graph.FrontierRouting
import PCP.HarshaSudan.Encoded.Graph.RoutingAddressLookup
import PCP.BenSassonSudan.Routing.FrontierWire
/-!
# Point queries in the tabulated Linial–Tarsi column stream

The Linial–Tarsi routing of a permutation `σ` of `{0,1}^k` (as tabulated in
`PCP.BenSassonSudan.Routing.Tabulated`) is a stream of Boolean columns on the cube,
`[A | W | Uᴿ | B]`: the `k` identity columns, the folded columns `W`, the Phase-1 columns in
reverse order, and the `k` coordinate columns of `σ`. `routingColumnAtProgram` computes
the bit of column `p` at a cube address from the stored Phase-1 columns, the table of `σ`, and `k`
and `p` in unary. The table of `σ` is needed because the `B` band reads `σ` itself rather than
the Phase-1 state. `routingColumnAtProgram_reflect` identifies the output with
`PCP.BenSassonSudan.tabulatedLTCol`; the lemmas before it treat the four bands one at a time.
-/

namespace PCP.HarshaSudan
section

open PCP.BenSassonSudan UniqueGames.DKKMS

/-- Drops the first `|n|` bits of `w`; the input is `wirePair n w`. -/
def routingDropUnary (z : List Bool) : List Bool :=
  (wirePairSuffix z).drop (wirePairPrefix z).length

/-- The bit of stored Phase-1 column `j` at a cube address; the input is
`wirePair history (wirePair j address)`, with `j` in unary and the address a big-endian word. -/
def routingHistoryBit (z : List Bool) : List Bool :=
  let history := wirePairPrefix z
  let query := wirePairSuffix z
  routingAddressLookup
    (wirePair (routingRawRowAt (wirePair history (wirePairPrefix query)))
      (wirePairSuffix query))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem routingHistoryBit_computableInPolyTime :
    ComputableInPolyTime routingHistoryBit encBits encBits := by
  have hhistory := wirePairPrefix_computableInPolyTime
  have hquery := wirePairSuffix_computableInPolyTime
  have htime := wirePairPrefix_computableInPolyTime.comp hquery
  have hword := wirePairSuffix_computableInPolyTime.comp hquery
  exact routingAddressLookup_computableInPolyTime
    (routingRawRowAt_computableInPolyTime.comp
      (wirePair_computableInPolyTime.comp (hhistory.prod htime))) hword

/-- The image under `σ` of a cube address, looked up in the table of `σ` with its key and value
columns swapped; the input is `wirePair sigmaRows address` (`routingOriginalSigmaWord_reflect`). -/
def routingOriginalSigmaWord (z : List Bool) : List Bool :=
  let rows := routingReadRows (wirePairPrefix z)
  routingFirstMatch (wirePairSuffix z) (rows.map fun row => (row.2, row.1))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem routingOriginalSigmaWord_computableInPolyTime :
    ComputableInPolyTime routingOriginalSigmaWord encBits encBits := by
  have hrows := routingReadRows_computableInPolyTime.comp wirePairPrefix_computableInPolyTime
  have hswap := (snd encBits encBits).prod (fst encBits encBits)
  exact routingFirstMatch_computableInPolyTime.comp
    (((map hswap).comp hrows).prod wirePairSuffix_computableInPolyTime)

/-- The bit of column `p` of the stream `[A | W | Uᴿ | B]` at a cube address. The input is
`wirePair (wirePair (wirePair history sigmaRows) width) (wirePair layer cubeWord)`, where `history` holds the
Phase-1 columns, `sigmaRows` the table of `σ` (both as raw row chains), `width = k` and `layer = p`
in unary. -/
def routingColumnAtProgram (z : List Bool) : List Bool :=
  let outer := wirePairPrefix z
  let tables := wirePairPrefix outer
  let history := wirePairPrefix tables
  let sigmaRows := wirePairSuffix tables
  let width := wirePairSuffix outer
  let query := wirePairSuffix z
  let layer := wirePairPrefix query
  let word := wirePairSuffix query
  let aCoordinate := routingDropUnary (wirePair (layer ++ [true]) width)
  let aIndex := routingDropUnary (wirePair aCoordinate word)
  let aBit := [aIndex.headD false]
  let firstHistoryIndex := routingDropUnary (wirePair width layer)
  let doubledWidth := width ++ width
  let secondHistoryIndex := routingDropUnary
    (wirePair (layer ++ [true, true, true]) doubledWidth)
  let i := routingDropUnary (wirePair width (layer ++ [true]))
  let firstHistoryBit := routingHistoryBit
    (wirePair history (wirePair firstHistoryIndex word))
  let secondHistoryBit := routingHistoryBit
    (wirePair history (wirePair secondHistoryIndex word))
  let wBit :=
    if 2 * i.length ≤ width.length - 1 then firstHistoryBit
    else if i.length < width.length - 1 then
      [Bool.xor (firstHistoryBit.headD false) (secondHistoryBit.headD false)]
    else [Bool.xor (firstHistoryBit.headD false) (word.headD false)]
  let thirdHistoryIndex := routingDropUnary
    (wirePair (layer ++ [true, true, true]) (width ++ width ++ width))
  let uBit := routingHistoryBit (wirePair history (wirePair thirdHistoryIndex word))
  let sigmaIndex := routingDropUnary
    (wirePair (layer ++ [true, true, true]) (width ++ width ++ width ++ width))
  let sigmaWord := routingOriginalSigmaWord (wirePair sigmaRows word)
  let bBit := [(routingDropUnary (wirePair sigmaIndex sigmaWord)).headD false]
  if layer.length + 1 ≤ width.length then aBit
  else if layer.length + 2 ≤ 2 * width.length then wBit
  else if layer.length + 3 ≤ 3 * width.length then uBit
  else bBit

/-- A history query reads its row selector by length and defaults to false for missing bits. -/
theorem routingHistoryBit_time_getD (rows : List (List Bool))
    (time word : List Bool) :
    routingHistoryBit (wirePair (routingWireWords rows) (wirePair time word)) =
      [(rows.getD time.length []).getD (Cslib.BitString.binaryValue word) false] := by
  simp only [routingHistoryBit, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    routingRawRowAt_getD, routingAddressLookup_getD]

/-- A history query returns bit `n` of row `j`, where `n` is the numeric address. -/
theorem routingHistoryBit_getD (rows : List (List Bool)) (word : List Bool) (j : ℕ) :
    routingHistoryBit
      (wirePair (routingWireWords rows) (wirePair (List.replicate j true) word)) =
      [(rows.getD j []).getD (Cslib.BitString.binaryValue word) false] := by
  simpa only [List.length_replicate] using
    routingHistoryBit_time_getD rows (List.replicate j true) word

/-- Row `j` of the stored column history, read at the address of `i`, is the one-based Phase-1
column `j + 1` at `i`. -/
theorem routingHistoryBit_tableColumnAt {k : ℕ} [NeZero k]
    (s : PCP.BenSassonSudan.TabulatedLTState (k := k)) (j : ℕ) (i : Fin (2 ^ k)) :
    routingHistoryBit
      (wirePair (routingWireWords s.columns)
        (wirePair (List.replicate j true) (PCP.BenSassonSudan.routingAddressWord k i))) =
      [PCP.BenSassonSudan.tableColumnAt s (j + 1) (PCP.BenSassonSudan.wordOfNat k i.val)] := by
  rw [routingHistoryBit_getD]
  have haddr : Cslib.BitString.binaryValue (PCP.BenSassonSudan.routingAddressWord k i) = i.val := by
    exact PCP.BenSassonSudan.binaryValue_routingAddressWord k i
  rw [haddr]
  simp [PCP.BenSassonSudan.tableColumnAt, PCP.BenSassonSudan.tableBoolAt, PCP.BenSassonSudan.wnum_wordOfNat i.isLt]

theorem frontierHistoryBit_getD (history : List (List Bool)) (column : ℕ) (word : List Bool) :
    frontierHistoryBit history column word =
      (history.getD column []).getD (Cslib.BitString.binaryValue word) false := by
  simp only [frontierHistoryBit, Cslib.BitString.boundedBinaryValue_eq]
  let bits := history.getD column []
  let i := Cslib.BitString.binaryValue word
  change bits.getD (min bits.length i) false = bits.getD i false
  by_cases hi : i < bits.length
  · rw [Nat.min_eq_right (Nat.le_of_lt hi)]
  · have h := Nat.le_of_not_gt hi
    simp [Nat.min_eq_left h, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]


/-- Swapping the source and image columns of the table of a permutation `g` and inverse-querying
at the address of `i` returns the address of `g i`. -/
theorem routingOriginalSigmaWord_reflect {k : ℕ}
    (g : Equiv.Perm (Fin (2 ^ k))) (i : Fin (2 ^ k)) :
    routingOriginalSigmaWord
      (wirePair (routingWireRows (routingPermutationRows k g))
        (PCP.BenSassonSudan.routingAddressWord k i)) =
      PCP.BenSassonSudan.routingAddressWord k (g i) := by
  simp only [routingOriginalSigmaWord, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    routingReadRows_wireRows]
  apply PCP.BenSassonSudan.routingFirstMatch_eq_of_nodup_values
    (PCP.BenSassonSudan.routingAddressWord k i)
    ((PCP.BenSassonSudan.routingPermutationRows k g).map fun row => (row.2, row.1))
  · rw [List.map_map, PCP.BenSassonSudan.routingPermutationRows, List.map_ofFn]
    apply List.nodup_ofFn_ofInjective
    intro a b hab
    exact PCP.BenSassonSudan.routingAddressWord_injective k hab
  · apply List.mem_map.mpr
    refine ⟨(PCP.BenSassonSudan.routingAddressWord k i,
      PCP.BenSassonSudan.routingAddressWord k (g i)), ?_, rfl⟩
    rw [PCP.BenSassonSudan.routingPermutationRows, List.mem_ofFn']
    exact Set.mem_range.mpr ⟨i, rfl⟩
  · rfl



/-- In the `A` band, `p < k`, the program returns coordinate `k - 1 - p` of the address `i`. -/
theorem routingColumnAtProgram_A {k : ℕ} [NeZero k]
    (s : PCP.BenSassonSudan.TabulatedLTState (k := k))
    (σ : Equiv.Perm (Fin k → Bool)) (p : ℕ) (i : Fin (2 ^ k))
    (h : p < k) :
    routingColumnAtProgram
      (wirePair
        (wirePair
          (wirePair (routingWireWords s.columns)
            (routingWireRows
              (routingPermutationRows k ((routingAddressEquiv k).permCongr σ))))
          (List.replicate k false))
        (wirePair (List.replicate p true) (PCP.BenSassonSudan.routingAddressWord k i))) =
      [PCP.BenSassonSudan.wordOfNat k i.val ⟨k - 1 - p, by omega⟩] := by
  have ha : p + 1 ≤ k := by omega
  simp only [routingColumnAtProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    ha, ite_true]
  simp only [routingDropUnary, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_append, List.length_replicate, List.length_singleton,
    List.length_drop]
  have hindex : k - (p + 1) = k - 1 - p := by omega
  rw [hindex]
  have hlt : k - 1 - p < k := by omega
  simp [PCP.BenSassonSudan.routingAddressWord, PCP.BenSassonSudan.wordOfNat, hlt]

/-- For `k ≤ p`, the first history query of the `W` band reads Phase-1 column `p + 1 - k`. -/
theorem routingWFirstBit {k : ℕ} [NeZero k]
    (s : PCP.BenSassonSudan.TabulatedLTState (k := k)) (p : ℕ)
    (hp : k ≤ p) (i : Fin (2 ^ k)) :
    routingHistoryBit
      (wirePair (routingWireWords s.columns)
        (wirePair (routingDropUnary
          (wirePair (List.replicate k false) (List.replicate p true)))
          (PCP.BenSassonSudan.routingAddressWord k i))) =
      [PCP.BenSassonSudan.tableColumnAt s (p + 1 - k) (PCP.BenSassonSudan.wordOfNat k i.val)] := by
  have h := routingHistoryBit_tableColumnAt s (p - k) i
  have hidx : p - k + 1 = p + 1 - k := by omega
  simp only [routingDropUnary, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, List.drop_replicate]
  rw [← hidx]
  exact h

/-- For `k ≤ p`, the reflected history query of the `W` band reads Phase-1 column
`k - 1 - (p + 1 - k)`. -/
theorem routingWSecondBit {k : ℕ} [NeZero k]
    (s : PCP.BenSassonSudan.TabulatedLTState (k := k)) (p : ℕ)
    (hp : k ≤ p) (i : Fin (2 ^ k)) :
    routingHistoryBit
      (wirePair (routingWireWords s.columns)
        (wirePair (routingDropUnary
          (wirePair (List.replicate p true ++ [true, true, true])
            (List.replicate k false ++ List.replicate k false)))
          (PCP.BenSassonSudan.routingAddressWord k i))) =
      [PCP.BenSassonSudan.tableColumnAt s (k - 1 - (p + 1 - k))
        (PCP.BenSassonSudan.wordOfNat k i.val)] := by
  rw [routingHistoryBit_time_getD]
  have htime :
      (routingDropUnary
        (wirePair (List.replicate p true ++ [true, true, true])
          (List.replicate k false ++ List.replicate k false))).length =
        2 * k - (p + 3) := by
    simp only [routingDropUnary, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      List.length_append, List.length_replicate, List.length_drop]
    norm_num
    omega
  rw [htime]
  have haddr : Cslib.BitString.binaryValue (PCP.BenSassonSudan.routingAddressWord k i) = i.val := by
    exact PCP.BenSassonSudan.binaryValue_routingAddressWord k i
  rw [haddr]
  have hidx : 2 * k - (p + 3) = k - 1 - (p + 1 - k) - 1 := by omega
  rw [hidx]
  simp [PCP.BenSassonSudan.tableColumnAt, PCP.BenSassonSudan.tableBoolAt, PCP.BenSassonSudan.wnum_wordOfNat]

/-- The three-way choice of the `W` band (the first Phase-1 bit, its XOR with the reflected
Phase-1 bit, or its XOR with the first address bit) computes the tabulated `W` column
`tabulatedW`. -/
theorem routingWBit_reflect {k : ℕ} [NeZero k]
    (s : PCP.BenSassonSudan.TabulatedLTState (k := k)) (p : ℕ)
    (hp : k ≤ p) (i : Fin (2 ^ k)) :
    let width := List.replicate k false
    let layer := List.replicate p true
    let word := PCP.BenSassonSudan.routingAddressWord k i
    let first := routingHistoryBit
      (wirePair (routingWireWords s.columns)
        (wirePair (routingDropUnary (wirePair width layer)) word))
    let second := routingHistoryBit
      (wirePair (routingWireWords s.columns)
        (wirePair (routingDropUnary (wirePair (layer ++ [true, true, true])
          (width ++ width))) word))
    let step := routingDropUnary (wirePair width (layer ++ [true]))
    (if 2 * step.length ≤ width.length - 1 then first
      else if step.length < width.length - 1 then
        [Bool.xor (first.headD false) (second.headD false)]
      else [Bool.xor (first.headD false) (word.headD false)]) =
      [PCP.BenSassonSudan.tabulatedW s (p + 1 - k) (PCP.BenSassonSudan.wordOfNat k i.val)] := by
  dsimp only
  rw [routingWFirstBit s p hp i, routingWSecondBit s p hp i]
  have hstep :
      (routingDropUnary (wirePair (List.replicate k false)
        (List.replicate p true ++ [true]))).length = p + 1 - k := by
    simp only [routingDropUnary, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      List.length_drop, List.length_append, List.length_replicate,
      List.length_singleton]
  simp only [hstep, List.length_replicate]
  by_cases hfold : 2 * (p + 1 - k) ≤ k - 1
  · simp [PCP.BenSassonSudan.tabulatedW, hfold]
  · by_cases hmid : p + 1 - k < k - 1
    · simp [PCP.BenSassonSudan.tabulatedW, hfold, hmid]
    · simp only [hfold, hmid, ite_false]
      have hk : 0 < k := NeZero.pos k
      have hfirstBit : (PCP.BenSassonSudan.routingAddressWord k i).headD false =
          PCP.BenSassonSudan.wordOfNat k i.val (PCP.BenSassonSudan.firstBit : Fin k) := by
        rw [List.headD_eq_getD]
        simp [PCP.BenSassonSudan.routingAddressWord, List.getD, PCP.BenSassonSudan.firstBit, hk]
      rw [hfirstBit]
      simp [PCP.BenSassonSudan.tabulatedW, hfold, hmid]

/-- In the `W` band, `k ≤ p ≤ 2k - 2`, the program returns the tabulated `W` column
`tabulatedW` with index `p - (k - 1)`. -/
theorem routingColumnAtProgram_W {k : ℕ} [NeZero k]
    (s : PCP.BenSassonSudan.TabulatedLTState (k := k))
    (σ : Equiv.Perm (Fin k → Bool)) (p : ℕ)
    (hp : k ≤ p) (hupper : p ≤ 2 * k - 2) (i : Fin (2 ^ k)) :
    routingColumnAtProgram
      (wirePair
        (wirePair
          (wirePair (routingWireWords s.columns)
            (routingWireRows
              (routingPermutationRows k ((routingAddressEquiv k).permCongr σ))))
          (List.replicate k false))
        (wirePair (List.replicate p true) (PCP.BenSassonSudan.routingAddressWord k i))) =
      [PCP.BenSassonSudan.tabulatedW s (p - (k - 1)) (PCP.BenSassonSudan.wordOfNat k i.val)] := by
  have hk : 0 < k := NeZero.pos k
  have hAFlag : ¬ p + 1 ≤ k := by omega
  have hWFlag : p + 2 ≤ 2 * k := by omega
  simp only [routingColumnAtProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    hAFlag, hWFlag, ite_false, ite_true]
  have hindex : p - (k - 1) = p + 1 - k := by omega
  rw [hindex]
  simpa only [List.length_replicate] using routingWBit_reflect s p hp i

/-- In the final `B` band, `p ≥ 3k - 2`, the bit read from the table of `σ` is coordinate
`4k - 3 - p` of `σ` at the address. -/
theorem routingColumnAtProgram_Bit {k : ℕ} [NeZero k]
    (σ : Equiv.Perm (Fin k → Bool)) (p : ℕ)
    (hp : 3 * k - 2 ≤ p) (i : Fin (2 ^ k)) :
    let g := (PCP.BenSassonSudan.routingAddressEquiv k).permCongr σ
    let width := List.replicate k false
    let layer := List.replicate p true
    let word := PCP.BenSassonSudan.routingAddressWord k i
    let sigmaRows := routingWireRows (routingPermutationRows k g)
    let sigmaIndex := routingDropUnary
      (wirePair (layer ++ [true, true, true])
        (width ++ width ++ width ++ width))
    let sigmaWord := routingOriginalSigmaWord (wirePair sigmaRows word)
    [(routingDropUnary (wirePair sigmaIndex sigmaWord)).headD false] =
      [σ (PCP.BenSassonSudan.wordOfNat k i.val) ⟨4 * k - 3 - p, by
        have hk : 0 < k := NeZero.pos k
        omega⟩] := by
  dsimp only
  rw [routingOriginalSigmaWord_reflect]
  have hword : PCP.BenSassonSudan.routingAddressWord k
      ((PCP.BenSassonSudan.routingAddressEquiv k).permCongr σ i) =
      List.ofFn (σ (PCP.BenSassonSudan.wordOfNat k i.val)) := by
    simp [PCP.BenSassonSudan.routingAddressWord, PCP.BenSassonSudan.routingAddressEquiv,
      PCP.BenSassonSudan.wordOfNat_wnum]
  rw [hword]
  have hk : 0 < k := NeZero.pos k
  have hlen :
      (routingDropUnary
        (wirePair (List.replicate p true ++ [true, true, true])
          (List.replicate k false ++ List.replicate k false ++
            List.replicate k false ++ List.replicate k false))).length =
        4 * k - 3 - p := by
    simp only [routingDropUnary, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      List.length_append, List.length_replicate, List.length_drop]
    norm_num
    omega
  simp only [routingDropUnary, wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hlen ⊢
  rw [hlen, List.headD_eq_getD]
  have hj : 4 * k - 3 - p < k := by omega
  simp [List.getD, hj]

/-- In the `Uᴿ` band, `2k - 2 < p ≤ 3k - 3`, the program reads the corresponding one-based
Phase-1 column directly. -/
theorem routingColumnAtProgram_UR {k : ℕ} [NeZero k]
    (s : PCP.BenSassonSudan.TabulatedLTState (k := k))
    (σ : Equiv.Perm (Fin k → Bool)) (p : ℕ)
    (hlo : 2 * k - 2 < p) (hhi : p ≤ 3 * k - 3)
    (i : Fin (2 ^ k)) :
    routingColumnAtProgram
      (wirePair
        (wirePair
          (wirePair (routingWireWords s.columns)
            (routingWireRows
              (routingPermutationRows k ((routingAddressEquiv k).permCongr σ))))
          (List.replicate k false))
        (wirePair (List.replicate p true) (PCP.BenSassonSudan.routingAddressWord k i))) =
      [PCP.BenSassonSudan.tableColumnAt s (3 * k - 2 - p) (PCP.BenSassonSudan.wordOfNat k i.val)] := by
  have hk : 0 < k := NeZero.pos k
  have h2 : 2 ≤ 2 * k := by omega
  have h3 : 3 ≤ 3 * k := by omega
  have hlow' : 2 * k < p + 2 := (Nat.sub_lt_iff_lt_add h2).mp hlo
  have hhi' : p + 3 ≤ 3 * k := (Nat.le_sub_iff_add_le h3).mp hhi
  have hk_le_p : k ≤ p := by omega
  have hAFlag : ¬ p + 1 ≤ k := by omega
  have hWFlag : ¬ p + 2 ≤ 2 * k := by omega
  have hUFlag : p + 3 ≤ 3 * k := by omega
  simp only [routingColumnAtProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    hAFlag, hWFlag, hUFlag, ite_false, ite_true]
  have hidx : routingDropUnary
      (wirePair (List.replicate p true ++ [true, true, true])
        (List.replicate k false ++ List.replicate k false ++ List.replicate k false)) =
      List.replicate (3 * k - 3 - p) false := by
    simp only [routingDropUnary, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      ← List.replicate_add, List.drop_replicate]
    congr 1
    omega
  rw [hidx, routingHistoryBit_time_getD]
  have haddr :
      Cslib.BitString.binaryValue (PCP.BenSassonSudan.routingAddressWord k i) = i.val := by
    exact PCP.BenSassonSudan.binaryValue_routingAddressWord k i
  rw [haddr]
  have hrow : (3 * k - 2 - p) - 1 = 3 * k - 3 - p := by omega
  rw [PCP.BenSassonSudan.tableColumnAt, hrow, PCP.BenSassonSudan.tableBoolAt]
  rw [PCP.BenSassonSudan.wnum_wordOfNat i.isLt]
  simp only [List.length_replicate]

/-- On the stored Phase-1 columns of `s` and the table of `σ`, `routingColumnAtProgram` returns
column `p` of the tabulated stream `tabulatedLTCol s σ` at the cube address of `i`, for every
`p`. -/
theorem routingColumnAtProgram_reflect {k : ℕ} [NeZero k]
    (s : PCP.BenSassonSudan.TabulatedLTState (k := k))
    (σ : Equiv.Perm (Fin k → Bool)) (p : ℕ)
    (i : Fin (2 ^ k)) :
    routingColumnAtProgram
      (wirePair
        (wirePair
          (wirePair (routingWireWords s.columns)
            (routingWireRows
              (routingPermutationRows k ((routingAddressEquiv k).permCongr σ))))
          (List.replicate k false))
        (wirePair (List.replicate p true) (PCP.BenSassonSudan.routingAddressWord k i))) =
      [PCP.BenSassonSudan.tabulatedLTCol s σ p (PCP.BenSassonSudan.wordOfNat k i.val)] := by
  by_cases hA : p < k
  · simpa [PCP.BenSassonSudan.tabulatedLTCol, hA] using
      routingColumnAtProgram_A s σ p i hA
  · by_cases hW : p ≤ 2 * k - 2
    · have hp : k ≤ p := Nat.le_of_not_gt hA
      simpa [PCP.BenSassonSudan.tabulatedLTCol, hA, hW] using
        routingColumnAtProgram_W s σ p hp hW i
    · by_cases hU : p ≤ 3 * k - 3
      · have hlo : 2 * k - 2 < p := Nat.lt_of_not_ge hW
        simpa [PCP.BenSassonSudan.tabulatedLTCol, hA, hW, hU] using
          routingColumnAtProgram_UR s σ p hlo hU i
      · have hk : 0 < k := NeZero.pos k
        have h3 : 3 ≤ 3 * k := by omega
        have hlt : 3 * k - 3 < p := Nat.lt_of_not_ge hU
        have hbase : 3 * k - 3 + 1 ≤ p := Nat.succ_le_of_lt hlt
        have heq : 3 * k - 3 + 1 = 3 * k - 2 := by omega
        have hp : 3 * k - 2 ≤ p := by simpa [heq] using hbase
        have hAFlag : ¬ p + 1 ≤ k := by omega
        have hWFlag : ¬ p + 2 ≤ 2 * k := by omega
        have hUFlag : ¬ p + 3 ≤ 3 * k := by omega
        simp only [routingColumnAtProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
          hAFlag, hWFlag, hUFlag, ite_false]
        simpa [PCP.BenSassonSudan.tabulatedLTCol, hA, hW, hU] using
          routingColumnAtProgram_Bit σ p hp i

end
end PCP.HarshaSudan
