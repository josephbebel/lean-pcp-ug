import PCP.HarshaSudan.Encoded.Graph.FrontierRouting
import PCP.BenSassonSudan.Routing.TabulatedCorrect
import PCP.BenSassonSudan.Theorem9.CnfEmbedding
import PCP.HarshaSudan.Encoded.CNF.FrontierCopyColumns
import PCP.HarshaSudan.Encoded.CNF.FrontierRoot
import PCP.HarshaSudan.Encoded.CNF.FrontierPostRoot
import UniqueGames.DKKMS.WirePairReader

/-! Dispatch the Frontier source layout's local rules and serialize their ports. -/

namespace PCP.HarshaSudan

open PCP.BenSassonSudan

/-- Materialize the next routing window in the same coordinate order as the cube word. -/
def frontierSourceRouteWindowWord (C scale : ℕ) (source : List Bool)
    (layer : ℕ) (address : List Bool) : List Bool :=
  let k := (frontierSourceCubeDimension C scale source)
  (List.range k).map (fun i => frontierSourceRouteColumnBit C scale source
    (layer + 1 + (k - (i + 1))) address)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceRouteWindowWord_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      frontierSourceRouteWindowWord C scale p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits)) encBits := by
  let query := Turing.MultiTapeTM.encPair encUnary encBits
  let input := Turing.MultiTapeTM.encPair encBits query
  have hk := (frontierSourceCubeDimension_computableInPolyTime C scale).comp (fst encBits query)
  have hx := fst input encUnary
  have ho := snd input encUnary
  have hl := unary_add' hx.snd'.fst' (const 1)
  have hcut := unary_sub' (hk.comp hx) (unary_add' ho (const 1))
  have harg := hx.fst'.prod ((unary_add' hl hcut).prod hx.snd'.snd')
  exact mapToBitsWithInput (f := fun (p : List Bool × ℕ × List Bool) i =>
    frontierSourceRouteColumnBit C scale p.1
      (p.2.1 + 1 + ((frontierSourceCubeDimension C scale p.1) - (i + 1))) p.2.2)
    (range.comp hk) ((frontierSourceRouteColumnBit_computableInPolyTime C scale).comp harg)

/-- Find the input address whose next routing window is the requested word. -/
def frontierSourceRouteWindowPreimage (C scale : ℕ) (source : List Bool)
    (layer : ℕ) (word : List Bool) : List Bool :=
  let k := (frontierSourceCubeDimension C scale source)
  let rows := (List.range (2 ^ k)).map fun i =>
    let address := (Cslib.BitString.lowBits k i).reverse
    (address, frontierSourceRouteWindowWord C scale source layer address)
  routingFirstMatch word rows

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceRouteWindowPreimage_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      frontierSourceRouteWindowPreimage C scale p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits)) encBits := by
  let query := Turing.MultiTapeTM.encPair encUnary encBits
  let input := Turing.MultiTapeTM.encPair encBits query
  have hx := fst input encUnary
  have hi := snd input encUnary
  have hk := (frontierSourceCubeDimension_computableInPolyTime C scale).comp hx.fst'
  have ha := bitsReverse.comp (bitsLow hk (unary_to_binary.comp hi))
  have hw := (frontierSourceRouteWindowWord_computableInPolyTime C scale).comp
    (hx.fst'.prod (hx.snd'.fst'.prod ha))
  have hr := mapWithInput (f := fun (p : List Bool × ℕ × List Bool) i =>
    let address := (Cslib.BitString.lowBits (frontierSourceCubeDimension C scale p.1) i).reverse
    (address, frontierSourceRouteWindowWord C scale p.1 p.2.1 address))
    (range.comp ((frontierSourceCubeCount_computableInPolyTime C scale).comp (fst encBits query)))
    (ha.prod hw)
  exact (routingFirstMatch_computableInPolyTime.comp (hr.prod (snd encBits query |>.snd'))).of_enc_eq
    fun _ => rfl

/-- Evaluate the routing step's local truth-table bit from the Frontier windows. -/
def frontierSourceRouteRuleBit (C scale : ℕ) (a t0 t1 : Bool)
    (source : List Bool) (layer : ℕ) (word : List Bool) : Bool :=
  let cut := (frontierSourceCubeDimension C scale source) - 1
  let tail := word.take cut
  let selector b := frontierSourceRouteColumnBit C scale source layer
    (frontierSourceRouteWindowPreimage C scale source layer (b :: tail))
  let last := word.getD cut false
  if selector true = last then (if last then t0 else t1) == a
  else (if last then t1 else t0) ==
    (if selector false then (if last then a else t1) else (if last then t0 else a))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceRouteRuleBit_computableInPolyTime (C scale : ℕ) (a t0 t1 : Bool) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      frontierSourceRouteRuleBit C scale a t0 t1 p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits)) encBool := by
  let query := Turing.MultiTapeTM.encPair encUnary encBits
  have hs := fst encBits query
  have hq := snd encBits query
  have hk := (frontierSourceCubeDimension_computableInPolyTime C scale).comp hs
  have hcut := unary_sub' hk (const 1)
  have ht := bitsTakeWithInput hq.snd' hcut
  have hl := bitsGetDWithInput hq.snd' hcut false
  have selector (b : Bool) :=
    let harg := hs.prod (hq.fst'.prod (bitsCons (const b) ht))
    let hi := (frontierSourceRouteWindowPreimage_computableInPolyTime C scale).comp harg
    (frontierSourceRouteColumnBit_computableInPolyTime C scale).comp (hs.prod (hq.fst'.prod hi))
  have eq (f g : (List Bool × ℕ × List Bool) → Bool)
      (hf : ComputableInPolyTime f (Turing.MultiTapeTM.encPair encBits query) encBool)
      (hg : ComputableInPolyTime g (Turing.MultiTapeTM.encPair encBits query) encBool) :=
    (of_finite (encIn := Turing.MultiTapeTM.encPair encBool encBool) (encOut := encBool)
      (fun p : Bool × Bool => p.1 == p.2)).comp (hf.prod hg)
  have h := ComputableInPolyTime.ite (eq _ _ (selector true) hl)
    (eq _ _ (ComputableInPolyTime.ite hl (const t0) (const t1)) (const a))
    (eq _ _ (ComputableInPolyTime.ite hl (const t1) (const t0))
      (ComputableInPolyTime.ite (selector false)
        (ComputableInPolyTime.ite hl (const a) (const t1))
        (ComputableInPolyTime.ite hl (const t0) (const a))))
  exact h.of_enc_eq fun _ => by simp [frontierSourceRouteRuleBit, Function.comp_def]

/-- Serialize the routing tags and the eight truth-table entries in Boolean index order. -/
def frontierSourceRouteRulePorts (C scale : ℕ) (source : List Bool) (j : ℕ)
    (word : List Bool) : List Bool :=
  frontierCopyRulePorts word (fun a t0 t1 => frontierSourceRouteRuleBit C scale a t0 t1 source j word)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceRouteRulePorts_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      frontierSourceRouteRulePorts C scale p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits)) encBits := by
  let query := Turing.MultiTapeTM.encPair encUnary encBits
  have hw := (snd encBits query).snd'
  exact frontierCopyRulePorts_computableInPolyTime hw
    (frontierSourceRouteRuleBit_computableInPolyTime C scale)

/-- Emit routing ports at an absolute circuit layer. -/
def frontierSourceRouteColumn (C scale : ℕ) (source : List Bool) (i : ℕ)
    (word : List Bool) : List Bool :=
  frontierSourceRouteRulePorts C scale source (i - frontierSourceCubeDimension C scale source) word

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceRouteColumn_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      frontierSourceRouteColumn C scale p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits)) encBits := by
  let query := Turing.MultiTapeTM.encPair encUnary encBits
  have hs := fst encBits query
  have hq := snd encBits query
  have hk := (frontierSourceCubeDimension_computableInPolyTime C scale).comp hs
  exact ((frontierSourceRouteRulePorts_computableInPolyTime C scale).comp
    (hs.prod ((unary_sub' hq.fst' hk).prod hq.snd'))).of_enc_eq fun _ => rfl

/-- Dispatch the exact-depth circuit rule using the source's computed cube dimension. -/
def frontierSourceRulePorts (C scale : ℕ) (source : List Bool) (i : ℕ)
    (word : List Bool) : List Bool :=
  let k := frontierSourceCubeDimension C scale source
  let tree := k + (3 * k - 2)
  let root := tree + (k - 1)
  if i < k then frontierSourceFanoutColumn C scale source i word
  else if i < tree then frontierSourceRouteColumn C scale source i word
  else if i < root then frontierSourceTreeColumn C scale source i word
  else if i < root + 1 then frontierSourceRootRulePorts C scale source word
  else frontierSourcePostRootRulePorts C scale source i word

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceRulePorts_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      frontierSourceRulePorts C scale p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits)) encBits := by
  let query := Turing.MultiTapeTM.encPair encUnary encBits
  have hs := fst encBits query
  have hq := snd encBits query
  have hi := hq.fst'
  have hk := (frontierSourceCubeDimension_computableInPolyTime C scale).comp hs
  have ht := unary_add' hk (unary_sub' (unary_mul' (const 3) hk) (const 2))
  have hr := unary_add' ht (unary_sub' hk (const 1))
  have h := ComputableInPolyTime.ite (unary_lt' hi hk)
    (frontierSourceFanoutColumn_computableInPolyTime C scale)
    (ComputableInPolyTime.ite (unary_lt' hi ht)
      (frontierSourceRouteColumn_computableInPolyTime C scale)
      (ComputableInPolyTime.ite (unary_lt' hi hr)
        (frontierSourceTreeColumn_computableInPolyTime C scale)
        (ComputableInPolyTime.ite (unary_lt' hi (unary_add' hr (const 1)))
          ((frontierSourceRootRulePorts_computableInPolyTime C scale).comp (hs.prod hq.snd'))
          (frontierSourcePostRootRulePorts_computableInPolyTime C scale))))
  exact h.of_enc_eq fun _ => by simp [frontierSourceRulePorts]

/-- Dispatch the rule ports from a packed source, unary layer, and cube word. -/
def sourceRulePorts (C scale : ℕ) (z : List Bool) : List Bool :=
  let context := UniqueGames.DKKMS.wirePairPrefix z
  frontierSourceRulePorts C scale (UniqueGames.DKKMS.wirePairPrefix context)
    (UniqueGames.DKKMS.wirePairSuffix context).length (UniqueGames.DKKMS.wirePairSuffix z)

open UniqueGames.DKKMS in
theorem sourceRulePorts_wirePair (C scale : ℕ) (source layer word : List Bool) :
    sourceRulePorts C scale (wirePair (wirePair source layer) word) =
      frontierSourceRulePorts C scale source layer.length word := by
  simp only [sourceRulePorts, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceRulePorts_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (sourceRulePorts C scale) encBits encBits := by
  have hs := wirePairPrefix_computableInPolyTime.comp wirePairPrefix_computableInPolyTime
  have hi := length_bits.comp
    (wirePairSuffix_computableInPolyTime.comp wirePairPrefix_computableInPolyTime)
  exact (frontierSourceRulePorts_computableInPolyTime C scale).comp
    (hs.prod (hi.prod wirePairSuffix_computableInPolyTime))

open UniqueGames.DKKMS in
/-- Read a graph lookup packet and emit ports in the circuit's reverse address order. -/
def frontierGraphRulePorts (C scale : ℕ) (source packet : List Bool) : List Bool :=
  let payload := wirePairSuffix packet
  frontierSourceRulePorts C scale source (wirePairSuffix payload).length (wirePairPrefix payload).reverse

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierGraphRulePorts_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool => frontierGraphRulePorts C scale p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hp := wirePairSuffix_computableInPolyTime.comp (snd encBits encBits)
  have hi := length_bits.comp (wirePairSuffix_computableInPolyTime.comp hp)
  have hw := bitsReverse.comp (wirePairPrefix_computableInPolyTime.comp hp)
  exact ((frontierSourceRulePorts_computableInPolyTime C scale).comp
    ((fst encBits encBits).prod (hi.prod hw))).of_enc_eq fun _ => rfl

theorem frontierSourceRouteWindowWord_eq_layout (C scale : ℕ) (source : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (j : ℕ) (i : Fin (2 ^ frontierSourceCubeDimension C scale source)) :
    let k := frontierSourceCubeDimension C scale source
    let σ := (CnfAlloc.routingPerm (frontierLayoutCNF source) k hbudget).symm
    letI : NeZero k := ⟨hk.ne'⟩
    frontierSourceRouteWindowWord C scale source j (routingAddressWord k i) =
      List.ofFn (windowAt (ltCol σ) (j + 1) (wordOfNat k i.val)) := by
  intro k σ
  let _ : NeZero k := ⟨hk.ne'⟩
  unfold frontierSourceRouteWindowWord
  dsimp only
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_ofFn]
    rfl
  · intro n hn hm
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [frontierSourceRouteColumnBit_eq_layout C scale source hk hbudget]
    change tabulatedLTCol (tableIter σ (k - 1)) σ _ _ = _
    rw [tabulatedLTCol_eq_ltCol, windowAt_apply]
    rw [show frontierSourceCubeDimension C scale source - (n + 1) = k - 1 - n by
      change k - (n + 1) = k - 1 - n
      omega]

theorem bijective_sourceRouteWindow {k : ℕ} [NeZero k]
    (σ : Equiv.Perm (Fin k → Bool)) {j : ℕ} (hj : j < 3 * k - 2) :
    Function.Bijective (windowAt (ltCol σ) (j + 1)) := by
  by_cases hl : j + 1 ≤ k - 1
  · exact bijective_windowAt_ltCol_left σ hl
  · by_cases hm : j + 1 ≤ 2 * k - 2
    · exact bijective_windowAt_ltCol_mid σ (by omega) hm
    · exact bijective_windowAt_ltCol_right σ (by omega) (by omega)

theorem frontierSourceRouteWindowPreimage_eq_layout (C scale : ℕ) (source : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (j : ℕ) (hj : j < 3 * frontierSourceCubeDimension C scale source - 2)
    (i : Fin (2 ^ frontierSourceCubeDimension C scale source)) :
    let k := frontierSourceCubeDimension C scale source
    let σ := (CnfAlloc.routingPerm (frontierLayoutCNF source) k hbudget).symm
    letI : NeZero k := ⟨hk.ne'⟩
    frontierSourceRouteWindowPreimage C scale source j
        (List.ofFn (windowAt (ltCol σ) (j + 1) (wordOfNat k i.val))) =
      routingAddressWord k i := by
  intro k σ
  let _ : NeZero k := ⟨hk.ne'⟩
  let W := windowAt (ltCol σ) (j + 1)
  change j < 3 * k - 2 at hj
  have hW : Function.Bijective W := bijective_sourceRouteWindow σ hj
  let g := (routingAddressEquiv k).permCongr (Equiv.ofBijective W hW)
  have hw (q : Fin (2 ^ k)) :
      List.ofFn (W (wordOfNat k q.val)) = routingAddressWord k (g q) := by
    simp [routingAddressWord, routingAddressEquiv, g, wordOfNat_wnum]
  have hrows :
      ((List.range (2 ^ k)).map fun n =>
        let address := (Cslib.BitString.lowBits k n).reverse
        (address, frontierSourceRouteWindowWord C scale source j address)) =
      routingPermutationRows k g := by
    apply List.ext_getElem
    · simp [routingPermutationRows]
    · intro n hn hm
      simp only [List.getElem_map, List.getElem_range, routingPermutationRows, List.getElem_ofFn]
      let q : Fin (2 ^ k) := ⟨n, by simpa [routingPermutationRows] using hm⟩
      have ha : (Cslib.BitString.lowBits k n).reverse = routingAddressWord k q := by
        simp only [Cslib.BitString.lowBits, routingAddressWord]
        apply List.ext_getElem
        · simp
        · intros
          simp [List.getElem_reverse, wordOfNat, q]
      rw [ha, frontierSourceRouteWindowWord_eq_layout C scale source hk hbudget, hw q]
  change routingFirstMatch (List.ofFn (W (wordOfNat k i.val))) _ = _
  rw [hrows, hw i, routingFirstMatch_permutationRows, Equiv.symm_apply_apply]

theorem frontierSourceRouteRuleBit_eq_layout (C scale : ℕ) (source : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (j : ℕ) (hj : j < 3 * frontierSourceCubeDimension C scale source - 2)
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) (a t0 t1 : Bool) :
    let k := frontierSourceCubeDimension C scale source
    let σ := (CnfAlloc.routingPerm (frontierLayoutCNF source) k hbudget).symm
    letI : NeZero k := ⟨hk.ne'⟩
    frontierSourceRouteRuleBit C scale a t0 t1 source j (List.ofFn u) =
      levelRuleBool (netStepOfWindowPair (windowAt (ltCol σ) j) (windowAt (ltCol σ) (j + 1)))
        u a t0 t1 := by
  intro k σ
  let _ : NeZero k := ⟨hk.ne'⟩
  let W := windowAt (ltCol σ) (j + 1)
  have hW : Function.Bijective W := bijective_sourceRouteWindow σ hj
  have hselector (b : Bool) :
      frontierSourceRouteColumnBit C scale source j
        (frontierSourceRouteWindowPreimage C scale source j (b :: (List.ofFn u).take (k - 1))) =
      ltCol σ j (cubePreimage W (upB b u)) := by
    let x := cubePreimage W (upB b u)
    let i := routingAddressEquiv k x
    have hi : wordOfNat k i.val = x := wordOfNat_wnum x
    have ht : b :: (List.ofFn u).take (k - 1) =
        List.ofFn (W (wordOfNat k i.val)) := by
      rw [hi, cubePreimage_apply W hW]
      exact ofFn_upB b u
    rw [ht, frontierSourceRouteWindowPreimage_eq_layout C scale source hk hbudget j hj i,
      frontierSourceRouteColumnBit_eq_layout C scale source hk hbudget,
      tabulatedLTCol_eq_ltCol]
    exact congrArg (ltCol σ j) hi
  have hlast : (List.ofFn u).getD (k - 1) false = u (lastBit : Fin k) := by
    change 0 < k at hk
    rw [List.getD_ofFn_of_lt u (by omega) false]
    rfl
  have hVlast (x : Fin k → Bool) : windowAt (ltCol σ) j x (lastBit : Fin k) = ltCol σ j x := by
    rw [windowAt_apply]
    change ltCol σ (j + (k - 1 - (k - 1))) x = _
    simp
  change (let last := (List.ofFn u).getD (k - 1) false
          let select b := frontierSourceRouteColumnBit C scale source j
            (frontierSourceRouteWindowPreimage C scale source j (b :: (List.ofFn u).take (k - 1)))
          if select true = last then (if last then t0 else t1) == a
          else (if last then t1 else t0) ==
            (if select false then (if last then a else t1) else (if last then t0 else a))) = _
  dsimp only
  rw [hlast]
  simp [hselector, levelRuleBool, netStepOfWindowPair, netStepCopy, W, hVlast]

theorem frontierSourceRulePorts_route_eq_layout (C scale : ℕ) (source : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (j : ℕ) (hj : j < 3 * frontierSourceCubeDimension C scale source - 2)
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) :
    let k := frontierSourceCubeDimension C scale source
    let σ := (CnfAlloc.routingPerm (frontierLayoutCNF source) k hbudget).symm
    letI : NeZero k := ⟨hk.ne'⟩
    frontierSourceRulePorts C scale source (k + j) (List.ofFn u) =
      frontierCopyRulePorts (List.ofFn u)
        (levelRuleBool (netStepOfWindowPair (windowAt (ltCol σ) j) (windowAt (ltCol σ) (j + 1))) u) := by
  intro k σ
  change (if k + j < k then _ else if k + j < k + (3 * k - 2) then _ else _) = _
  rw [if_neg (by omega), if_pos (Nat.add_lt_add_left hj k)]
  unfold frontierSourceRouteColumn frontierSourceRouteRulePorts
  rw [show k + j - frontierSourceCubeDimension C scale source = j by
    change k + j - k = j
    omega]
  apply congrArg (frontierCopyRulePorts (List.ofFn u))
  funext a t0 t1
  exact frontierSourceRouteRuleBit_eq_layout C scale source hk hbudget j hj u a t0 t1

theorem frontierFanoutSelector_eq_layout (C scale : ℕ) (source : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (r : ℕ) (hr : r ≤ frontierSourceCubeDimension C scale source)
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) :
    let k := frontierSourceCubeDimension C scale source
    letI : NeZero k := ⟨hk.ne'⟩
    frontierFanoutSelector C scale source r (List.ofFn u) =
      fanSel (CnfAlloc.layout (frontierLayoutCNF source) k hbudget).blocks r u := by
  intro k
  let _ : NeZero k := ⟨hk.ne'⟩
  have hhead : (List.ofFn u).getD 0 false = u (firstBit : Fin k) := by
    rw [List.getD_ofFn_of_lt u hk false]
    rfl
  unfold frontierFanoutSelector
  dsimp only
  rw [ofFn_wrot r hr u, Cslib.BitString.boundedBinaryValue_eq, binaryValue_ofFn_eq_wnum,
    Nat.min_eq_right (wnum_lt_two_pow (wrot r u)).le, frontierSourceBlockExponent_eq_layout, hhead]
  change (decide (r < k - CnfAlloc.bexp (frontierLayoutCNF source) (wnum (wrot r u))) &&
    u (firstBit : Fin k)) =
    if r < k - CnfAlloc.bexp (frontierLayoutCNF source) (wnum (wrot r u)) then
      u (firstBit : Fin k) else false
  by_cases h : r < k - CnfAlloc.bexp (frontierLayoutCNF source) (wnum (wrot r u)) <;>
    simp [h]

theorem frontierFanoutRuleBit_eq_layout (C scale : ℕ) (source : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (r : ℕ) (hr : r ≤ frontierSourceCubeDimension C scale source)
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) (a t0 t1 : Bool) :
    let k := frontierSourceCubeDimension C scale source
    letI : NeZero k := ⟨hk.ne'⟩
    frontierFanoutRuleBit C scale a t0 t1 source r (List.ofFn u) =
      levelRuleBool
        (netStepCopy (fanSel (CnfAlloc.layout (frontierLayoutCNF source) k hbudget).blocks r))
        u a t0 t1 := by
  intro k
  let _ : NeZero k := ⟨hk.ne'⟩
  have h (b : Bool) : b :: (List.ofFn u).take (k - 1) = List.ofFn (upB b u) :=
    ofFn_upB b u
  have hl : (List.ofFn u).getD (k - 1) false = u (lastBit : Fin k) := by
    change 0 < k at hk
    rw [List.getD_ofFn_of_lt u (by omega) false]
    rfl
  change frontierCopyRule
    (frontierFanoutSelector C scale source r (false :: (List.ofFn u).take (k - 1)))
    (frontierFanoutSelector C scale source r (true :: (List.ofFn u).take (k - 1)))
    ((List.ofFn u).getD (k - 1) false) a t0 t1 = _
  rw [h false, h true, hl]
  rw [frontierFanoutSelector_eq_layout C scale source hk hbudget r hr,
    frontierFanoutSelector_eq_layout C scale source hk hbudget r hr]
  simp [frontierCopyRule, levelRuleBool, netStepCopy]
  rfl

theorem frontierTreeGate_eq_layout (source : List Bool) (k i q : ℕ)
    (hk : layoutBudget (frontierLayoutCNF source) ≤ 2 ^ k)
    (a b : Bool) :
    frontierTreeGate source i (2 ^ i) q a b =
      (CnfAlloc.layout (frontierLayoutCNF source) k hk).gate i q a b := by
  let φ := frontierLayoutCNF source
  let L := CnfAlloc.layout φ k hk
  have hm (n : ℕ) (v : Bool) : frontierLeafMask source n v = L.lmask n v := by
    rw [frontierLeafMask, frontierLeafLiteral_eq_layout, CnfLayout.lmask]
    rw [show L.leafLit n =
      CnfAlloc.leafLit (frontierLayoutCNF source) n from rfl]
    cases CnfAlloc.leafLit (frontierLayoutCNF source) n <;> rfl
  have hp : (if i = 0 then 1 else 2 ^ i / 2) = 2 ^ (i - 1) := by
    cases i with
    | zero => rfl
    | succ i => simp [pow_succ]
  have he : frontierSourceBlockExponent source (q * 2 ^ i) = L.bexp (q * 2 ^ i) :=
    frontierSourceBlockExponent_eq_layout source _
  change frontierTreeGate source i (2 ^ i) q a b = L.gate i q a b
  have hu (n : ℕ) : frontierTreeUsage source (2 ^ (i - 1)) n = L.usedNode (i - 1) n :=
    frontierTreeUsage_eq_layout source k _ _ hk
  simp only [frontierTreeGate, he, hp, hu, hm, CnfLayout.gate]
  by_cases h : i ≤ L.bexp (q * 2 ^ i)
  · simp [h, Nat.not_lt_of_ge h]
  · simp only [h, ite_false, Nat.lt_of_not_ge h, ite_true]
    cases L.usedNode (i - 1) (2 * q) <;> cases L.usedNode (i - 1) (2 * q + 1) <;> rfl

theorem frontierSourceRulePorts_fanout_eq_layout (C scale : ℕ) (source : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (i : ℕ) (hi : i < frontierSourceCubeDimension C scale source)
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) :
    let k := frontierSourceCubeDimension C scale source
    letI : NeZero k := ⟨hk.ne'⟩
    frontierSourceRulePorts C scale source i (List.ofFn u) =
      frontierCopyRulePorts (List.ofFn u)
        (levelRuleBool (netStepCopy
          (fanSel (CnfAlloc.layout (frontierLayoutCNF source) k hbudget).blocks (k - (i + 1)))) u) := by
  intro k
  unfold frontierSourceRulePorts
  dsimp only
  rw [ite_eq_left hi]
  unfold frontierSourceFanoutColumn
  apply congrArg (frontierCopyRulePorts (List.ofFn u))
  funext a t0 t1
  exact frontierFanoutRuleBit_eq_layout C scale source hk hbudget _ (Nat.sub_le _ _) u a t0 t1

theorem frontierTreeRuleBit_eq_layout (C scale : ℕ) (source : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (j : ℕ) (hj : j + 1 ≤ frontierSourceCubeDimension C scale source)
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) (a t₀ t₁ : Bool) :
    let k := frontierSourceCubeDimension C scale source
    letI : NeZero k := ⟨hk.ne'⟩
    frontierTreeRuleBit C scale a t₀ t₁ source j (List.ofFn u) =
      levelRuleBool ⟨treeGate k (CnfAlloc.layout (frontierLayoutCNF source) k hbudget).gate j,
        fun _ => false⟩ u a t₀ t₁ := by
  intro k
  let _ : NeZero k := ⟨hk.ne'⟩
  have hl : (List.ofFn u).getD (k - 1) false = u (lastBit : Fin k) := by
    change 0 < k at hk
    rw [List.getD_ofFn_of_lt u (by omega) false]
    rfl
  change (t₁ == if (List.ofFn u).getD (k - 1) false then
    frontierTreeGate source (j + 1) (2 ^ min k (j + 1))
      (Cslib.BitString.boundedBinaryValue (2 ^ k) (false :: (List.ofFn u).take (k - 1))) t₀ a
    else a) = _
  rw [hl, show false :: (List.ofFn u).take (k - 1) = List.ofFn (upB false u) from ofFn_upB false u,
    Nat.min_eq_right hj, Cslib.BitString.boundedBinaryValue_eq, binaryValue_ofFn_eq_wnum,
    Nat.min_eq_right (wnum_lt_two_pow (upB false u)).le, frontierTreeGate_eq_layout source k _ _ hbudget]
  cases hb : u (lastBit : Fin k) <;> simp [levelRuleBool, treeGate, hb]

theorem frontierSourceRulePorts_tree_eq_layout (C scale : ℕ) (source : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (j : ℕ) (hj : j < frontierSourceCubeDimension C scale source - 1)
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) :
    let k := frontierSourceCubeDimension C scale source
    letI : NeZero k := ⟨hk.ne'⟩
    frontierSourceRulePorts C scale source (k + (3 * k - 2) + j) (List.ofFn u) =
      frontierCopyRulePorts (List.ofFn u)
        (levelRuleBool ⟨treeGate k (CnfAlloc.layout (frontierLayoutCNF source) k hbudget).gate j,
          fun _ => false⟩ u) := by
  intro k
  let first := k + (3 * k - 2)
  change (if first + j < k then _ else if first + j < first then _
    else if first + j < first + (k - 1) then _ else _) = _
  rw [ite_eq_right (by dsimp [first]; omega), ite_eq_right (by omega),
    ite_eq_left (Nat.add_lt_add_left hj first)]
  unfold frontierSourceTreeColumn
  dsimp only
  rw [show first + j - (frontierSourceCubeDimension C scale source +
      (3 * frontierSourceCubeDimension C scale source - 2)) = j by
    change first + j - first = j
    omega]
  apply congrArg (frontierCopyRulePorts (List.ofFn u))
  funext a t₀ t₁
  exact frontierTreeRuleBit_eq_layout C scale source hk hbudget j (by omega) u a t₀ t₁

theorem frontierRootAccept_eq_layout (C scale : ℕ) (source : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) (a : Bool) :
    let k := frontierSourceCubeDimension C scale source
    letI : NeZero k := ⟨hk.ne'⟩
    frontierRootAccept C scale source (List.ofFn u) a =
      (CnfAlloc.layout (frontierLayoutCNF source) k hbudget).rootAccept u a := by
  intro k
  let _ : NeZero k := ⟨hk.ne'⟩
  let L := CnfAlloc.layout (frontierLayoutCNF source) k hbudget
  have hhalf : 2 ^ k / 2 = 2 ^ (k - 1) := by
    change 0 < k at hk
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide)]
  unfold frontierRootAccept
  dsimp only
  rw [Cslib.BitString.boundedBinaryValue_eq, binaryValue_ofFn_eq_wnum,
    Nat.min_eq_right (wnum_lt_two_pow u).le]
  change (if a then true else
    !(decide (wnum u = 0) && frontierTreeUsage source (2 ^ k / 2) 0) &&
    !(decide (wnum u = 1) && frontierTreeUsage source (2 ^ k / 2) 1)) = L.rootAccept u a
  rw [hhalf, frontierTreeUsage_eq_layout source k _ _ hbudget,
    frontierTreeUsage_eq_layout source k _ _ hbudget, CnfLayout.rootAccept,
    wnum_dn false (fun _ => false) rfl, wnum_dn true (fun _ => false) rfl, wnum_false]
  by_cases h0 : wnum u = 0 <;> by_cases h1 : wnum u = 1 <;> cases a <;> simp_all [L]

theorem frontierSourceRulePorts_root_eq_layout (C scale : ℕ) (source : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) :
    let k := frontierSourceCubeDimension C scale source
    letI : NeZero k := ⟨hk.ne'⟩
    frontierSourceRulePorts C scale source (k + (3 * k - 2) + (k - 1)) (List.ofFn u) =
      frontierCopyRulePorts (List.ofFn u)
        (fun a _ _ => (CnfAlloc.layout (frontierLayoutCNF source) k hbudget).rootAccept u a) := by
  intro k
  let tree := k + (3 * k - 2)
  let root := tree + (k - 1)
  change (if root < k then _ else if root < tree then _ else if root < root then _
    else if root < root + 1 then _ else _) = _
  rw [ite_eq_right (by dsimp [root, tree]; omega), ite_eq_right (by dsimp [root]; omega),
    ite_eq_right (Nat.lt_irrefl root), ite_eq_left (Nat.lt_succ_self root)]
  unfold frontierSourceRootRulePorts frontierCopyRulePorts
  dsimp only
  rw [frontierRootAccept_eq_layout C scale source hk hbudget,
    frontierRootAccept_eq_layout C scale source hk hbudget]

theorem frontierSourceRulePorts_postRoot_eq_layout (C scale : ℕ) (source : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (i : ℕ) (hi : 5 * frontierSourceCubeDimension C scale source - 3 < i)
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) :
    let k := frontierSourceCubeDimension C scale source
    letI : NeZero k := ⟨hk.ne'⟩
    frontierSourceRulePorts C scale source i (List.ofFn u) =
      UniqueGames.DKKMS.wirePair
        [decide (i = 5 * k - 1), u (firstBit : Fin k),
          if i = 5 * k - 1 then false else u (lastBit : Fin k)] (List.replicate 8 true) := by
  intro k
  let _ : NeZero k := ⟨hk.ne'⟩
  change 0 < k at hk
  change 5 * k - 3 < i at hi
  have hfirst : (List.ofFn u).getD 0 false = u (firstBit : Fin k) := by
    rw [List.getD_ofFn_of_lt u hk false]
    rfl
  have hlast : (List.ofFn u).reverse.getD 0 false = u (lastBit : Fin k) := by
    have hlen : 0 < (List.ofFn u).reverse.length := by simpa using hk
    rw [List.getD_eq_getElem _ _ hlen, List.getElem_reverse, List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp [lastBit]
    rfl
  change (if i < k then _ else if i < k + (3 * k - 2) then _
    else if i < k + (3 * k - 2) + (k - 1) then _
    else if i < k + (3 * k - 2) + (k - 1) + 1 then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  unfold frontierSourcePostRootRulePorts
  dsimp only
  rw [hfirst, hlast]
  cases h : decide (i = 5 * k - 1) <;> simp_all

/-- Index a fanout pass by its descending rotation parameter. -/
theorem fanoutPass_getElem {k : ℕ} [NeZero k]
    (P : PCP.BenSassonSudan.PrefixBlocks k) (r j : ℕ) (hr : r ≤ k) (hj : j < r) :
    (PCP.BenSassonSudan.fanoutPass P r)[j]'(by
      rw [(PCP.BenSassonSudan.fanoutPass_correct P r hr).1]
      exact hj) =
      PCP.BenSassonSudan.netStepCopy (PCP.BenSassonSudan.fanSel P (r - 1 - j)) := by
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
    cases j with
    | zero => simp [PCP.BenSassonSudan.fanoutPass]
    | succ j =>
      have hrr : r ≤ k := by omega
      have hjj : j < r := by omega
      simp only [PCP.BenSassonSudan.fanoutPass, List.getElem_cons_succ]
      convert ih j hrr hjj using 1
      congr 1
      apply congrArg
      omega

/-- Column `j < n` of `treePass F n` is `⟨F j, fun _ => false⟩`. -/
theorem treePass_getElem {k : ℕ} [NeZero k]
    (F : ℕ → (Fin k → Bool) → Bool → Bool → Bool)
    (n j : ℕ) (hn : n ≤ k) (hj : j < n) :
    (PCP.BenSassonSudan.treePass F n)[j]'(by
      rw [(PCP.BenSassonSudan.treePass_correct F n hn).1]
      exact hj) =
      (⟨F j, fun _ => false⟩ : PCP.BenSassonSudan.NetStep k) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    have hnn : n ≤ k := by omega
    by_cases h : j < n
    · simp only [PCP.BenSassonSudan.treePass]
      rw [List.getElem_append_left (by
        rw [(PCP.BenSassonSudan.treePass_correct F n hnn).1]
        exact h)]
      exact ih j hnn h
    · have hjn : j = n := by omega
      subst j
      simp [PCP.BenSassonSudan.treePass, (PCP.BenSassonSudan.treePass_correct F n hnn).1]

theorem frontierSourceRulePorts_eq_exactDepthRule (C scale : ℕ) (source : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (i : Fin (5 * frontierSourceCubeDimension C scale source))
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) :
    let k := frontierSourceCubeDimension C scale source
    letI : NeZero k := ⟨hk.ne'⟩
    frontierSourceRulePorts C scale source i.val (List.ofFn u) =
      if i.val = 5 * k - 1 then
        UniqueGames.DKKMS.wirePair [true, (List.ofFn u).getD 0 false, false]
          (List.replicate 8 true)
      else frontierCopyRulePorts (List.ofFn u)
        (cnfExactDepthRule (frontierLayoutCNF source) k hbudget i u) := by
  intro k
  let _ : NeZero k := ⟨hk.ne'⟩
  change 0 < k at hk
  let φ := frontierLayoutCNF source
  let L := CnfAlloc.layout φ k hbudget
  let σ := (CnfAlloc.routingPerm φ k hbudget).symm
  let A := fanoutPass L.blocks k
  let R := tabulatedRouteSteps σ
  let T := treePass (treeGate k L.gate) (k - 1)
  let steps := A ++ R ++ T
  have hA : A.length = k := (fanoutPass_full L.blocks).1
  have hR : R.length = 3 * k - 2 := tabulatedRouteSteps_length σ
  have hT : T.length = k - 1 := (treePass_correct _ _ (Nat.sub_le _ _)).1
  have hAR : (A ++ R).length = k + (3 * k - 2) := by simp [hA, hR]
  have hs : steps.length = k + (3 * k - 2) + (k - 1) := by
    change ((A ++ R) ++ T).length = _
    rw [List.length_append, hAR, hT]
  have hsf : steps.length = 5 * k - 3 := by omega
  change _ = if i.val = 5 * k - 1 then _ else
    frontierCopyRulePorts (List.ofFn u)
      (fun a t₀ t₁ => circuitRuleWithFinal steps L.rootAccept i u a t₀ t₁)
  by_cases hlt : i.val < steps.length
  · rw [ite_eq_right (by omega : i.val ≠ 5 * k - 1)]
    simp only [circuitRuleWithFinal, dite_eq_left hlt]
    by_cases hfan : i.val < k
    · have hget : steps[i.val]'hlt = netStepCopy (fanSel L.blocks (k - (i.val + 1))) := by
        change ((A ++ R) ++ T)[i.val]'hlt = _
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        have hf := fanoutPass_getElem L.blocks k i.val le_rfl hfan
        simpa [Nat.sub_sub, Nat.add_comm] using hf
      rw [hget]
      exact frontierSourceRulePorts_fanout_eq_layout C scale source hk hbudget i hfan u
    · by_cases hroute : i.val < k + (3 * k - 2)
      · let j := i.val - k
        have hj : j < 3 * k - 2 := by dsimp [j]; omega
        have hij : i.val = k + j := by dsimp [j]; omega
        have hget : steps[i.val]'hlt =
            netStepOfWindowPair (windowAt (ltCol σ) j) (windowAt (ltCol σ) (j + 1)) := by
          change ((A ++ R) ++ T)[i.val]'hlt = _
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [hA]
          change (tabulatedRouteSteps σ)[j]'(by rw [tabulatedRouteSteps_length]; exact hj) = _
          simp only [tabulatedRouteSteps, netStepsOfWindows, List.getElem_map, List.getElem_range]
          have hcol : tabulatedLTCol (tableIter σ (k - 1)) σ = ltCol σ :=
            funext (tabulatedLTCol_eq_ltCol σ)
          rw [hcol]
        rw [hget, hij]
        exact frontierSourceRulePorts_route_eq_layout C scale source hk hbudget j hj u
      · let j := i.val - (k + (3 * k - 2))
        have hj : j < k - 1 := by dsimp [j]; omega
        have hij : i.val = k + (3 * k - 2) + j := by dsimp [j]; omega
        have hget : steps[i.val]'hlt =
            (⟨treeGate k L.gate j, fun _ => false⟩ : NetStep k) := by
          change ((A ++ R) ++ T)[i.val]'hlt = _
          rw [List.getElem_append_right (by omega)]
          simp only [hAR]
          exact treePass_getElem _ _ j (Nat.sub_le _ _) hj
        rw [hget, hij]
        exact frontierSourceRulePorts_tree_eq_layout C scale source hk hbudget j hj u
  · by_cases hr : i.val = steps.length
    · rw [ite_eq_right (by omega : i.val ≠ 5 * k - 1)]
      simp only [circuitRuleWithFinal, dite_eq_right hlt, ite_eq_left hr]
      rw [hr, hs]
      exact frontierSourceRulePorts_root_eq_layout C scale source hk hbudget u
    · simp only [circuitRuleWithFinal, dite_eq_right hlt, ite_eq_right hr]
      have hi : 5 * k - 3 < i.val := by omega
      change (if i.val < k then _ else if i.val < k + (3 * k - 2) then _
        else if i.val < k + (3 * k - 2) + (k - 1) then _
        else if i.val < k + (3 * k - 2) + (k - 1) + 1 then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      by_cases hf : i.val = 5 * k - 1 <;>
        simp [frontierSourcePostRootRulePorts, frontierCopyRulePorts, ← show k =
          frontierSourceCubeDimension C scale source from rfl, hf] <;> rfl

end PCP.HarshaSudan
