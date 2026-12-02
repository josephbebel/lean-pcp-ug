import PCP.HarshaSudan.Encoded.CNF.FrontierRulePorts
import PCP.HarshaSudan.Encoded.BooleanRule.ColorCode
import PCP.HarshaSudan.Encoded.BooleanRule.LayerColor
import PCP.HarshaSudan.AP.DeBruijn

/-! Theorem colors for Frontier source queries. -/

namespace PCP.HarshaSudan

/-- Compute the little-endian theorem color code from the framed tags and truth table. -/
def frontierRuleTheoremCode (ports : List Bool) : List Bool :=
  let tags := (UniqueGames.DKKMS.wirePairPrefix ports).take 3
  let table := (UniqueGames.DKKMS.wirePairSuffix ports).take 8
  let bits := tags.reverse ++ table.reverse ++ [false]
  Cslib.BitString.lowBits bits.length (Cslib.BitString.binaryValue bits.reverse + 1)

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRuleTheoremCode_computableInPolyTime :
    ComputableInPolyTime frontierRuleTheoremCode encBits encBits := by
  have ht := bitsReverse.comp (bitsTakeWithInput wirePairPrefix_computableInPolyTime (const 3))
  have hb := bitsReverse.comp (bitsTakeWithInput wirePairSuffix_computableInPolyTime (const 8))
  have hs := bitsAppend (bitsAppend ht hb) (const [false])
  have hv := binary_add' (bitsBinaryValue.comp (bitsReverse.comp hs)) (const 1)
  exact (bitsLow (length_bits.comp hs) hv).of_enc_eq fun _ => rfl

open UniqueGames.DKKMS in
/-- Compute the inner-field color word for a graph packet and its encoded source. -/
def frontierGraphTheoremColorWord (C scale : ℕ) (source lower packet : List Bool) : List Bool :=
  let flag := wirePairPrefix (wirePairPrefix packet)
  let padding := List.replicate (lower.length - 12) false
  match flag.head? with
  | none => []
  | some false => List.replicate (12 + (lower.length - 12)) false
  | some true => (frontierRuleTheoremCode (frontierGraphRulePorts C scale source packet) ++ padding).reverse

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierGraphTheoremColorWord_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      frontierGraphTheoremColorWord C scale p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits)) encBits := by
  let rest := Turing.MultiTapeTM.encPair encBits encBits
  have hs := fst encBits rest
  have hd := (snd encBits rest).fst'
  have hp := (snd encBits rest).snd'
  have hf := wirePairPrefix_computableInPolyTime.comp (wirePairPrefix_computableInPolyTime.comp hp)
  have hn := unary_sub' (length_bits.comp hd) (const 12)
  have hz := (bitsReplicate false).comp hn
  have hw := (bitsReplicate false).comp (unary_add' (const 12) hn)
  have hc := frontierRuleTheoremCode_computableInPolyTime.comp
    ((frontierGraphRulePorts_computableInPolyTime C scale).comp (hs.prod hp))
  have hr := bitsReverse.comp (bitsAppend hc hz)
  have h := ComputableInPolyTime.ite (bitsIsEmpty.comp hf) (const [])
    (ComputableInPolyTime.ite (bitsGetDWithInput hf (const 0) false) hr hw)
  refine h.of_enc_eq fun ⟨source, lower, packet⟩ => ?_
  simp only [frontierGraphTheoremColorWord, Function.comp_apply]
  cases wirePairPrefix (wirePairPrefix packet) with
  | nil => rfl
  | cons b bs => cases b <;> rfl

open UniqueGames.DKKMS Cslib.BitString in
theorem frontierRuleTheoremCode_wirePair (tags table : List Bool)
    (htags : tags.length = 3) (htable : table.length = 8) :
    frontierRuleTheoremCode (wirePair tags table) =
      lowBits 12 (binaryValue table * 8 + binaryValue tags + 1) := by
  have ht : tags.take 3 = tags := List.take_of_length_le htags.le
  have hb : table.take 8 = table := List.take_of_length_le htable.le
  unfold frontierRuleTheoremCode
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, ht, hb, List.length_append,
    List.length_reverse, htags, htable, List.length_singleton, List.reverse_append,
    List.reverse_reverse, List.reverse_singleton]
  rw [List.singleton_append, binaryValue_cons, Bool.toNat_false, zero_mul, zero_add,
    binaryValue_append, htags]

open UniqueGames.DKKMS PCP.BenSassonSudan in
theorem frontierGraphRulePorts_eq_exactDepthRule (C scale : ℕ) (source header : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (i : Fin (5 * frontierSourceCubeDimension C scale source))
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) :
    let k := frontierSourceCubeDimension C scale source
    letI : NeZero k := ⟨hk.ne'⟩
    frontierGraphRulePorts C scale source
        (wirePair header (wirePair (List.ofFn u).reverse (List.replicate i.val false))) =
      if i.val = 5 * k - 1 then
        wirePair [true, (List.ofFn u).getD 0 false, false] (List.replicate 8 true)
      else frontierCopyRulePorts (List.ofFn u)
        (cnfExactDepthRule (frontierLayoutCNF source) k hbudget i u) := by
  intro k
  simp only [frontierGraphRulePorts, wirePairSuffix_wirePair, wirePairPrefix_wirePair,
    List.length_replicate, List.reverse_reverse]
  exact frontierSourceRulePorts_eq_exactDepthRule C scale source hk hbudget i u

open UniqueGames.DKKMS PCP.BenSassonSudan in
theorem frontierGraphTheoremColorWord_hit_eq_exactDepthRule (C scale : ℕ)
    (source lower metadata : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (i : Fin (5 * frontierSourceCubeDimension C scale source))
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) :
    let k := frontierSourceCubeDimension C scale source
    letI : NeZero k := ⟨hk.ne'⟩
    let ports := if i.val = 5 * k - 1 then
      wirePair [true, (List.ofFn u).getD 0 false, false] (List.replicate 8 true)
      else frontierCopyRulePorts (List.ofFn u)
        (cnfExactDepthRule (frontierLayoutCNF source) k hbudget i u)
    frontierGraphTheoremColorWord C scale source lower
        (wirePair (wirePair [true] metadata)
          (wirePair (List.ofFn u).reverse (List.replicate i.val false))) =
      (frontierRuleTheoremCode ports ++ List.replicate (lower.length - 12) false).reverse := by
  intro k ports
  unfold frontierGraphTheoremColorWord
  simp only [wirePairPrefix_wirePair, List.head?_cons]
  rw [frontierGraphRulePorts_eq_exactDepthRule C scale source _ hk hbudget i u]

open UniqueGames.DKKMS Cslib.BitString in
theorem frontierRuleTheoremCode_eq_booleanRuleTheoremCode (unary selfTag falseTag : Bool)
    (table : (Fin 3 → Bool) → Bool) :
    frontierRuleTheoremCode
      (wirePair [unary, selfTag, falseTag]
        (List.ofFn (fun i : Fin 8 => table ((boolFunIndex 3).symm i)))) =
      lowBits 12 (booleanRuleTheoremCode (some (unary, selfTag, falseTag, table))) := by
  rw [frontierRuleTheoremCode_wirePair _ _ (by simp) (by simp)]
  have ht : binaryValue [unary, selfTag, falseTag] =
      (booleanRuleTagIndex unary selfTag falseTag).val :=
    (boolFunIndex_val_eq_binaryValue 3 ![unary, selfTag, falseTag]).symm
  have hb : binaryValue (List.ofFn (fun i : Fin 8 => table ((boolFunIndex 3).symm i))) =
      (booleanRuleTableIndex table).val :=
    (boolFunIndex_val_eq_binaryValue 8 _).symm
  rw [ht, hb, booleanRuleTheoremCode]
  have rearrange (t b : ℕ) : b * 8 + t + 1 = 1 + t + 8 * b := by omega
  exact congrArg (lowBits 12) (rearrange _ _)

open Cslib.BitString in
theorem booleanRuleTheoremWord_eq_padded_lowBits (E : ℕ) (hE : 12 ≤ E)
    (hcap : 2049 ≤ 2 ^ E) (color : BooleanRuleTheoremColor) :
    List.ofFn (booleanRuleTheoremWord E hcap color) =
      (lowBits 12 (booleanRuleTheoremCode color) ++ List.replicate (E - 12) false).reverse := by
  rw [booleanRuleTheoremWord, ← primitiveModulusCandidate_lowBits]
  congr 1
  apply List.ext_getElem (by simp; omega)
  intro j hj hj'
  by_cases h : j < 12
  · rw [List.getElem_append_left (by simpa only [length_lowBits] using h)]
    simp [lowBits]
  · have hj12 : 12 ≤ j := by omega
    have hcode : booleanRuleTheoremCode color < 2 ^ j :=
      (booleanRuleTheoremCode_lt color).trans_le
        ((by decide : 2049 ≤ 2 ^ 12).trans (Nat.pow_le_pow_right (by decide) hj12))
    rw [List.getElem_append_right (by simpa only [length_lowBits] using hj12)]
    simp [lowBits, Nat.testBit_eq_false_of_lt hcode]

open UniqueGames.DKKMS in
theorem frontierCopyRulePorts_eq_wirePair (word : List Bool) (bit : Bool → Bool → Bool → Bool) :
    frontierCopyRulePorts word bit =
      wirePair [false, word.getD 0 false, word.reverse.getD 0 false]
        (List.ofFn (fun i : Fin 8 =>
          let args := (boolFunIndex 3).symm i
          bit (args 0) (args 1) (args 2))) := by
  rfl

open UniqueGames.DKKMS in
theorem frontierGraphTheoremColorWord_miss (C scale : ℕ) (source lower metadata address : List Bool)
    (hwidth : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length) :
    frontierGraphTheoremColorWord C scale source lower
        (wirePair (wirePair [false] metadata) address) =
      List.ofFn (booleanRuleTheoremWord lower.length hcap none) := by
  rw [booleanRuleTheoremWord_eq_padded_lowBits _ hwidth]
  simp only [frontierGraphTheoremColorWord, wirePairPrefix_wirePair, List.head?_cons,
    booleanRuleTheoremCode]
  have hz : Cslib.BitString.lowBits 12 0 = List.replicate 12 false := by decide
  rw [hz, ← List.replicate_add, List.reverse_replicate]

open UniqueGames.DKKMS PCP.BenSassonSudan in
theorem frontierGraphTheoremColorWord_hit_eq_theoremWord (C scale : ℕ)
    (source lower metadata : List Bool)
    (hwidth : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (i : Fin (5 * frontierSourceCubeDimension C scale source))
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) :
    let k := frontierSourceCubeDimension C scale source
    letI : NeZero k := ⟨hk.ne'⟩
    let color : BooleanRuleTheoremColor :=
      if i.val = 5 * k - 1 then
        some (true, (List.ofFn u).getD 0 false, false, fun _ => true)
      else
        some (false, (List.ofFn u).getD 0 false, (List.ofFn u).reverse.getD 0 false,
          fun args => cnfExactDepthRule (frontierLayoutCNF source) k hbudget i u
            (args 0) (args 1) (args 2))
    frontierGraphTheoremColorWord C scale source lower
        (wirePair (wirePair [true] metadata)
          (wirePair (List.ofFn u).reverse (List.replicate i.val false))) =
      List.ofFn (booleanRuleTheoremWord lower.length hcap color) := by
  intro k color
  let _ : NeZero k := ⟨hk.ne'⟩
  rw [frontierGraphTheoremColorWord_hit_eq_exactDepthRule C scale source lower metadata
    hk hbudget i u, booleanRuleTheoremWord_eq_padded_lowBits _ hwidth]
  dsimp only [color]
  split
  · have htable : List.replicate 8 true = List.ofFn (fun _ : Fin 8 => true) := rfl
    rw [htable, frontierRuleTheoremCode_eq_booleanRuleTheoremCode true _ false (fun _ => true)]
  · rw [frontierCopyRulePorts_eq_wirePair]
    exact congrArg (fun code => (code ++ List.replicate (lower.length - 12) false).reverse)
      (frontierRuleTheoremCode_eq_booleanRuleTheoremCode false _ _
        (fun args => cnfExactDepthRule (frontierLayoutCNF source) k hbudget i u
          (args 0) (args 1) (args 2)))

open PCP.BenSassonSudan in
theorem frontierExactDepthRule_final (C scale : ℕ) (source : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (i : Fin (5 * frontierSourceCubeDimension C scale source))
    (hi : i.val + 1 = 5 * frontierSourceCubeDimension C scale source)
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) (a b c : Bool) :
    let k := frontierSourceCubeDimension C scale source
    letI : NeZero k := ⟨hk.ne'⟩
    cnfExactDepthRule (frontierLayoutCNF source) k hbudget i u a b c = true := by
  intro k
  let _ : NeZero k := ⟨hk.ne'⟩
  change 0 < k at hk
  change i.val + 1 = 5 * k at hi
  let φ := frontierLayoutCNF source
  let L := CnfAlloc.layout φ k hbudget
  let σ := (CnfAlloc.routingPerm φ k hbudget).symm
  let steps := fanoutPass L.blocks k ++ tabulatedRouteSteps σ ++
    treePass (treeGate k L.gate) (k - 1)
  have hs : steps.length = 5 * k - 3 := by
    dsimp only [steps]
    rw [List.length_append, List.length_append, (fanoutPass_full L.blocks).1,
      tabulatedRouteSteps_length σ, (treePass_correct _ _ (Nat.sub_le _ _)).1]
    omega
  change circuitRuleWithFinal steps L.rootAccept i u a b c = true
  simp only [circuitRuleWithFinal, dite_eq_right (by omega : ¬ i.val < steps.length),
    ite_eq_right (by omega : i.val ≠ steps.length)]

open UniqueGames.DKKMS PCP.BenSassonSudan in
theorem frontierGraphTheoremColorWord_hit_eq_ruleTheoremColor (C scale : ℕ)
    (source lower metadata : List Bool)
    (hwidth : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (i : Fin (5 * frontierSourceCubeDimension C scale source))
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) :
    let k := frontierSourceCubeDimension C scale source
    letI : NeZero k := ⟨hk.ne'⟩
    frontierGraphTheoremColorWord C scale source lower
        (wirePair (wirePair [true] metadata)
          (wirePair (List.ofFn u).reverse (List.replicate i.val false))) =
      List.ofFn (booleanRuleTheoremWord lower.length hcap
        (ruleTheoremColor (cnfExactDepthRule (frontierLayoutCNF source) k hbudget) i u)) := by
  intro k
  let _ : NeZero k := ⟨hk.ne'⟩
  have hk' : 0 < k := hk
  have hfirst : (List.ofFn u).getD 0 false = u (firstBit : Fin k) := by
    rw [List.getD_ofFn_of_lt u hk' false]
    rfl
  have hlast : (List.ofFn u).reverse.getD 0 false = u (lastBit : Fin k) := by
    have hlen : 0 < (List.ofFn u).reverse.length := by simpa using hk'
    rw [List.getD_eq_getElem _ _ hlen, List.getElem_reverse, List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp [lastBit]
    rfl
  rw [frontierGraphTheoremColorWord_hit_eq_theoremWord C scale source lower metadata
    hwidth hcap hk hbudget i u]
  apply congrArg (fun color => List.ofFn (booleanRuleTheoremWord lower.length hcap color))
  have hi : i.val + 1 = 5 * k ↔ i.val = 5 * k - 1 := by omega
  by_cases h : i.val + 1 = 5 * k
  · have hlastLayer : i.val = 5 * frontierSourceCubeDimension C scale source - 1 := hi.mp h
    have hfinal : ∀ a, cnfExactDepthRule (frontierLayoutCNF source) k hbudget i u a false false =
        true := fun a => frontierExactDepthRule_final C scale source hk hbudget i h u a false false
    simp only [ruleTheoremColor, ite_eq_left h, ite_eq_left hlastLayer, unaryRuleColor,
      hfirst, hfinal]
  · have hlastLayer : i.val ≠ 5 * frontierSourceCubeDimension C scale source - 1 := mt hi.mpr h
    simp only [ruleTheoremColor, ite_eq_right h, ite_eq_right hlastLayer, localRuleColor,
      hfirst, hlast]
    rfl

open UniqueGames.DKKMS PCP.BenSassonSudan in
theorem frontierGraphTheoremColorWord_hit_field (C scale : ℕ)
    (source lower metadata : List Bool)
    (hwidth : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (i : Fin (5 * frontierSourceCubeDimension C scale source))
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) :
    let k := frontierSourceCubeDimension C scale source
    letI : NeZero k := ⟨hk.ne'⟩
    AdjoinRoot.mk (BinaryPolynomial.modulus lower)
        (BinaryPolynomial.decode (frontierGraphTheoremColorWord C scale source lower
          (wirePair (wirePair [true] metadata)
            (wirePair (List.ofFn u).reverse (List.replicate i.val false))))) =
      booleanRuleTheoremFieldCode (BinaryPolynomial.modulus lower) lower.length hcap
        (ruleTheoremColor (cnfExactDepthRule (frontierLayoutCNF source) k hbudget) i u) := by
  intro k
  exact congrArg (fun word => AdjoinRoot.mk (BinaryPolynomial.modulus lower)
    (BinaryPolynomial.decode word))
    (frontierGraphTheoremColorWord_hit_eq_ruleTheoremColor C scale source lower metadata
      hwidth hcap hk hbudget i u)

theorem ofFn_reverseWord {n : ℕ} (u : Fin n → Bool) :
    List.ofFn (reverseWord u) = (List.ofFn u).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_reverse, reverseWord_apply]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev, List.length_ofFn]
    omega

open PCP.BenSassonSudan UniqueGames.DKKMS BinaryPolynomial in
theorem frontierGraphHit_theoremColor (C scale : ℕ) (source lower : List Bool) {k : ℕ}
    (hdim : frontierSourceCubeDimension C scale source = k)
    (hk : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ k)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (i : Fin (5 * k))
    (w : Fin k → Bool) :
    letI : NeZero k := ⟨(CnfAlloc.k_pos _ hk).ne'⟩
    AdjoinRoot.mk (modulus lower)
        (decode (frontierGraphTheoremColorWord C scale source lower
          (wirePair (wirePair [true] [true]) (wirePair (List.ofFn w) (List.replicate i.val false))))) =
      booleanRuleTheoremFieldCode (modulus lower) lower.length hcap
        (ruleTheoremColor
          (cnfExactDepthRule (frontierLayoutCNF source) _ hk)
          i (reverseWord w)) := by
  let _ : NeZero k := ⟨(CnfAlloc.k_pos _ hk).ne'⟩
  let d := frontierSourceCubeDimension C scale source
  change d = k at hdim
  have hdpos : 0 < d := hdim ▸ CnfAlloc.k_pos _ hk
  have hdBudget : layoutBudget (frontierLayoutCNF source) ≤ 2 ^ d := by
    rw [hdim]
    exact hk
  let word := reverseWord w ∘ Fin.cast hdim
  have hword : (List.ofFn word).reverse = List.ofFn w := by
    have heq : List.ofFn word = List.ofFn (reverseWord w) := by
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using hdim
      · intro q hq hq'
        simp [word, Function.comp_def]
    rw [heq, ofFn_reverseWord, List.reverse_reverse]
  have hfield := frontierGraphTheoremColorWord_hit_field C scale source lower [true]
    he hcap hdpos hdBudget (Fin.cast (congrArg (5 * ·) hdim.symm) i) word
  dsimp only [Fin.val_cast] at hfield
  rw [hword] at hfield
  have htransport {d k : ℕ} [NeZero d] [NeZero k] (h : d = k)
      (hd : layoutBudget (frontierLayoutCNF source) ≤ 2 ^ d)
      (hk : layoutBudget (frontierLayoutCNF source) ≤ 2 ^ k)
      (i : Fin (5 * k)) (u : Fin k → Bool) :
      ruleTheoremColor (cnfExactDepthRule (frontierLayoutCNF source) d hd)
        (Fin.cast (congrArg (5 * ·) h.symm) i) (u ∘ Fin.cast h) =
      ruleTheoremColor (cnfExactDepthRule (frontierLayoutCNF source) k hk) i u := by
    subst k
    rfl
  let _ : NeZero d := ⟨hdpos.ne'⟩
  exact hfield.trans (congrArg (booleanRuleTheoremFieldCode (modulus lower) lower.length hcap)
    (htransport hdim hdBudget hk i (reverseWord w)))

end PCP.HarshaSudan
