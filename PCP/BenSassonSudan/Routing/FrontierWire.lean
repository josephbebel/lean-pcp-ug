import PCP.BenSassonSudan.Routing.FrontierOrbit
import UniqueGames.DKKMS.Weighted.UnaryVectorReader

namespace PCP.BenSassonSudan

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Serialize a list of words as the routing wire's chain of framed blocks. -/
def routingWireWords (words : List (List Bool)) : List Bool :=
  words.flatMap fun w => wirePair w []

theorem routingWireWords_computableInPolyTime :
    ComputableInPolyTime routingWireWords (encList encBits) encBits := by
  have h : ComputableInPolyTime (fun w => wirePair w []) encBits encBits :=
    wirePair_computableInPolyTime.comp (id'.prod (const []))
  exact flatMapToBitsWithInput (f := fun _ w => wirePair w []) id'
    (h.comp (snd (encList encBits) encBits))

/-- Serialize the keyed rows in their existing order. -/
def routingWireRows (rows : RoutingRows) : List Bool :=
  routingWireWords (rows.map fun r => wirePair r.1 r.2)

theorem routingWireRows_computableInPolyTime :
    ComputableInPolyTime routingWireRows routingRowsEncoding encBits :=
  routingWireWords_computableInPolyTime.comp (map wirePair_computableInPolyTime)

/-- Output the two routing tables and column history using the original wire layout. -/
def routingWireHistory (state : RoutingHistory) : List Bool :=
  wirePair (wirePair (routingWireRows state.1) (routingWireRows state.2.1))
    (routingWireWords state.2.2)

theorem routingWireHistory_computableInPolyTime :
    ComputableInPolyTime routingWireHistory routingHistoryEncoding encBits := by
  let rest := encPair routingRowsEncoding (encList encBits)
  have ht := snd routingRowsEncoding rest
  have hf := routingWireRows_computableInPolyTime.comp (fst routingRowsEncoding rest)
  have hb := routingWireRows_computableInPolyTime.comp ((fst routingRowsEncoding (encList encBits)).comp ht)
  have hh := routingWireWords_computableInPolyTime.comp ((snd routingRowsEncoding (encList encBits)).comp ht)
  exact wirePair_computableInPolyTime.comp ((wirePair_computableInPolyTime.comp (hf.prod hb)).prod hh)

theorem routingFrontierIter_serialized_computableInPolyTime :
    ComputableInPolyTime (fun p : RoutingHistory × ℕ =>
      routingWireHistory ((routingFrontierHistoryStep^[p.2]) p.1))
      (encPair routingHistoryEncoding encUnary) encBits :=
  routingWireHistory_computableInPolyTime.comp routingFrontierHistoryIter_computableInPolyTime

def routingReadWordsUpTo (n : ℕ) (w : List Bool) : List (List Bool) :=
  ((List.range n).filter fun i => !(wirePairSuffix^[i] w).isEmpty).map fun i =>
    wirePairPrefix (wirePairSuffix^[i] w)

def routingReadWords (w : List Bool) : List (List Bool) :=
  routingReadWordsUpTo w.length w

theorem routingReadWords_computableInPolyTime :
    ComputableInPolyTime routingReadWords encBits (encList encBits) := by
  have hs := unaryVectorSuffix_computableInPolyTime (fst encBits encUnary) (snd encBits encUnary)
  have ht := bool_not.comp (bitsIsEmpty.comp hs)
  have hi := filterWithInput (test := fun w i => !(wirePairSuffix^[i] w).isEmpty)
    (range.comp length_bits) ht
  exact mapWithInput (f := fun w i => wirePairPrefix (wirePairSuffix^[i] w)) hi
    (wirePairPrefix_computableInPolyTime.comp hs)

theorem routingWireWords_cons (w : List Bool) (ws : List (List Bool)) :
    routingWireWords (w :: ws) = wirePair w (routingWireWords ws) := by
  simp [routingWireWords, wirePair]

theorem routingReadWordsUpTo_wireWords (words : List (List Bool)) (n : ℕ)
    (hn : words.length ≤ n) : routingReadWordsUpTo n (routingWireWords words) = words := by
  induction words generalizing n with
  | nil =>
    have hs (i : ℕ) : wirePairSuffix^[i] ([] : List Bool) = [] := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih]; rfl
    simp [routingReadWordsUpTo, routingWireWords, hs]
  | cons w ws ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hlen : ws.length ≤ n := by simpa using hn
      unfold routingReadWordsUpTo
      rw [List.range_succ_eq_map, routingWireWords_cons]
      have hne : (wirePair w (routingWireWords ws)).isEmpty = false := by
        cases he : wirePair w (routingWireWords ws) with
        | nil =>
          have h := congrArg List.length he
          simp [wirePair_length] at h
        | cons a as => rfl
      simp only [List.filter_cons, Function.iterate_zero_apply, hne, Bool.not_false,
        ite_true, List.map_cons, wirePairPrefix_wirePair, List.filter_map, List.map_map,
        Function.comp_def, Nat.succ_eq_add_one, Function.iterate_succ_apply, wirePairSuffix_wirePair]
      exact congrArg (List.cons w) (ih n hlen)

theorem routingWireWords_length_ge (words : List (List Bool)) :
    words.length ≤ (routingWireWords words).length := by
  induction words with
  | nil => simp
  | cons w ws ih =>
    rw [routingWireWords_cons, wirePair_length]
    simp only [List.length_cons]
    omega

theorem routingReadWords_wireWords (words : List (List Bool)) :
    routingReadWords (routingWireWords words) = words :=
  routingReadWordsUpTo_wireWords words _ (routingWireWords_length_ge words)

def routingReadRows (w : List Bool) : RoutingRows :=
  (routingReadWords w).map fun row => (wirePairPrefix row, wirePairSuffix row)

theorem routingReadRows_computableInPolyTime :
    ComputableInPolyTime routingReadRows encBits routingRowsEncoding :=
  (map (wirePairPrefix_computableInPolyTime.prod wirePairSuffix_computableInPolyTime)).comp
    routingReadWords_computableInPolyTime

theorem routingReadRows_wireRows (rows : RoutingRows) :
    routingReadRows (routingWireRows rows) = rows := by
  simp [routingReadRows, routingWireRows, routingReadWords_wireWords, List.map_map, Function.comp_def]

def routingReadHistory (w : List Bool) : RoutingHistory :=
  let tables := wirePairPrefix w
  (routingReadRows (wirePairPrefix tables), routingReadRows (wirePairSuffix tables),
    routingReadWords (wirePairSuffix w))

theorem routingReadHistory_computableInPolyTime :
    ComputableInPolyTime routingReadHistory encBits routingHistoryEncoding := by
  have hp := wirePairPrefix_computableInPolyTime
  have hs := wirePairSuffix_computableInPolyTime
  exact (routingReadRows_computableInPolyTime.comp (hp.comp hp)).prod
    ((routingReadRows_computableInPolyTime.comp (hs.comp hp)).prod
      (routingReadWords_computableInPolyTime.comp hs))

theorem routingReadHistory_wireHistory (s : RoutingHistory) :
    routingReadHistory (routingWireHistory s) = s := by
  simp [routingReadHistory, routingWireHistory, routingReadRows_wireRows, routingReadWords_wireWords]

/-- Run the Frontier routing iterator on the original framed fuel and table state. -/
def routingFrontierWireProgram (w : List Bool) : List Bool :=
  routingWireHistory ((routingFrontierHistoryStep^[(wirePairPrefix w).length])
    (routingReadHistory (wirePairSuffix w)))

theorem routingFrontierWireProgram_computableInPolyTime :
    ComputableInPolyTime routingFrontierWireProgram encBits encBits := by
  have hread : ComputableInPolyTime
      (fun w => (routingReadHistory (wirePairSuffix w), (wirePairPrefix w).length))
      encBits (encPair routingHistoryEncoding encUnary) :=
    (routingReadHistory_computableInPolyTime.comp wirePairSuffix_computableInPolyTime).prod
      (length_bits.comp wirePairPrefix_computableInPolyTime)
  exact (routingFrontierIter_serialized_computableInPolyTime.comp hread).of_enc_eq (fun _ => rfl)

theorem routingFrontierWireProgram_wireHistory (fuel : List Bool) (s : RoutingHistory) :
    routingFrontierWireProgram (wirePair fuel (routingWireHistory s)) =
      routingWireHistory ((routingFrontierHistoryStep^[fuel.length]) s) := by
  simp only [routingFrontierWireProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    routingReadHistory_wireHistory]

/-- One Phase-1 step of the Linial–Tarsi construction on address permutations: compute the common
column `commonColumn` of the forward window `g` and the backward window `h`, extend `g` forwards
and `h` backwards by it, and append its truth table on the cube (in numeric order) to the list of
columns. -/
noncomputable def routingCanonicalStep {k : ℕ} [NeZero k]
    (d : (Equiv.Perm (Fin (2 ^ k)) × Equiv.Perm (Fin (2 ^ k))) ×
      List (List Bool)) :=
  let g := d.1.1
  let h := d.1.2
  ( (routingStageForwardIndex g h, routingStageBackwardIndex g h)
    , d.2 ++ [List.ofFn fun i : Fin (2 ^ k) =>
        commonColumn (routingCubePermutation g).bijective
          (routingCubePermutation h).bijective (wordOfNat k i.val)] )

/-- View the canonical state as the typed record used by the Frontier iteration. -/
def routingCanonicalHistory (k : ℕ)
    (d : (Equiv.Perm (Fin (2 ^ k)) × Equiv.Perm (Fin (2 ^ k))) × List (List Bool)) :
    RoutingHistory :=
  (routingPermutationRows k d.1.1, routingPermutationRows k d.1.2, d.2)

theorem routingFrontierHistoryStep_canonical {k : ℕ} [NeZero k]
    (d : (Equiv.Perm (Fin (2 ^ k)) × Equiv.Perm (Fin (2 ^ k))) × List (List Bool)) :
    routingFrontierHistoryStep (routingCanonicalHistory k d) =
      routingCanonicalHistory k (routingCanonicalStep (k := k) d) := by
  rcases d with ⟨⟨g, h⟩, history⟩
  simp only [routingFrontierHistoryStep, routingCanonicalHistory, routingCanonicalStep,
    routingFrontierStage_canonical]

theorem routingFrontierHistoryIter_canonical {k : ℕ} [NeZero k] (n : ℕ)
    (d : (Equiv.Perm (Fin (2 ^ k)) × Equiv.Perm (Fin (2 ^ k))) × List (List Bool)) :
    (routingFrontierHistoryStep^[n]) (routingCanonicalHistory k d) =
      routingCanonicalHistory k ((routingCanonicalStep (k := k))^[n] d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      routingFrontierHistoryStep_canonical]

theorem routingFrontierWireProgram_canonical {k : ℕ} [NeZero k]
    (fuel : List Bool)
    (d : (Equiv.Perm (Fin (2 ^ k)) × Equiv.Perm (Fin (2 ^ k))) × List (List Bool)) :
    routingFrontierWireProgram (wirePair fuel (routingWireHistory (routingCanonicalHistory k d))) =
      routingWireHistory (routingCanonicalHistory k
        ((routingCanonicalStep (k := k))^[fuel.length] d)) := by
  rw [routingFrontierWireProgram_wireHistory, routingFrontierHistoryIter_canonical]

end PCP.BenSassonSudan
