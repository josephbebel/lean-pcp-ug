import PCP.HarshaSudan.Encoded.CNF.FrontierRoutingAddresses
import PCP.BenSassonSudan.Routing.FrontierWire

/-! Initialize, run, and read the Frontier routing history. -/

namespace PCP.HarshaSudan

open PCP.BenSassonSudan

open PCP.BenSassonSudan in
/-- Generate the numeric-order initial routing tables from a numbered inverse permutation. -/
def frontierRoutingSeed (width count : ℕ) (inverse : ℕ → ℕ) : RoutingHistory :=
  let addr i := (Cslib.BitString.lowBits width i).reverse
  ((List.range count).map (fun i => (addr i, addr i)),
    (List.range count).map (fun i => (addr i, addr (inverse i))), [])

open PCP.BenSassonSudan Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRoutingSeed_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {width count : X → ℕ} {inverse : X → ℕ → ℕ}
    (hw : ComputableInPolyTime width enc encUnary)
    (hn : ComputableInPolyTime count enc encUnary)
    (hi : ComputableInPolyTime (fun p : X × ℕ => inverse p.1 p.2) (encPair enc encUnary) encUnary) :
    ComputableInPolyTime (fun x => frontierRoutingSeed (width x) (count x) (inverse x))
      enc routingHistoryEncoding := by
  have hx := fst enc encUnary
  have hj := snd enc encUnary
  have ha := bitsReverse.comp (bitsLow (hw.comp hx) (unary_to_binary.comp hj))
  have hb := bitsReverse.comp (bitsLow (hw.comp hx) (unary_to_binary.comp hi))
  have hf := mapWithInput (f := fun x j =>
    ((Cslib.BitString.lowBits (width x) j).reverse, (Cslib.BitString.lowBits (width x) j).reverse))
    (range.comp hn) (ha.prod ha)
  have hg := mapWithInput (f := fun x j =>
    ((Cslib.BitString.lowBits (width x) j).reverse, (Cslib.BitString.lowBits (width x) (inverse x j)).reverse))
    (range.comp hn) (ha.prod hb)
  exact hf.prod (hg.prod (const []))

/-- Read a Phase-1 column at a big-endian cube address, defaulting to false. -/
def frontierHistoryBit (history : List (List Bool)) (column : ℕ) (word : List Bool) : Bool :=
  let bits := history.getD column []
  bits.getD (Cslib.BitString.boundedBinaryValue bits.length word) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHistoryBit_computableInPolyTime :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ × List Bool =>
      frontierHistoryBit p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair (encList encBits) (Turing.MultiTapeTM.encPair encUnary encBits))
      encBool := by
  let query := Turing.MultiTapeTM.encPair encUnary encBits
  have hq := snd (encList encBits) query
  have hb := listGetDWithInput (fst (encList encBits) query) hq.fst' []
  have hi := bitsBoundedBinaryValueWithInput (length_bits.comp hb) hq.snd'
  exact bitsGetDWithInput hb hi false

/-- Read a folded routing column from the typed history and the stored permutation rows. -/
def frontierRoutingColumnBit (history : List (List Bool)) (sigmaRows : RoutingRows)
    (k p : ℕ) (word : List Bool) : Bool :=
  if p < k then word.getD (k - (p + 1)) false
  else if 2 * k < p + 2 then
    if 3 * k < p + 3 then
      (routingFirstMatch word (sigmaRows.map Prod.swap)).getD (4 * k - (p + 3)) false
    else frontierHistoryBit history (3 * k - (p + 3)) word
  else
    let i := p + 1 - k
    let left := frontierHistoryBit history (p - k) word
    if i + i ≤ k - 1 then left
    else if i + 1 ≤ k - 1 then
      left ^^ frontierHistoryBit history (2 * k - (p + 3)) word
    else left ^^ word.getD 0 false

open Turing.MultiTapeTM in
abbrev frontierRoutingColumnEncoding :=
  Turing.MultiTapeTM.encPair (encList encBits)
    (Turing.MultiTapeTM.encPair routingRowsEncoding (Turing.MultiTapeTM.encPair encUnary
      (Turing.MultiTapeTM.encPair encUnary encBits)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRoutingColumnBit_computableInPolyTime :
    ComputableInPolyTime (fun x : List (List Bool) × RoutingRows × ℕ × ℕ × List Bool =>
      frontierRoutingColumnBit x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      frontierRoutingColumnEncoding encBool := by
  have hinput : ComputableInPolyTime (fun x => x) frontierRoutingColumnEncoding
      frontierRoutingColumnEncoding := id'
  have hh := hinput.fst'
  have hr := hinput.snd'.fst'
  have hk := hinput.snd'.snd'.fst'
  have hp := hinput.snd'.snd'.snd'.fst'
  have hw := hinput.snd'.snd'.snd'.snd'
  have hp1 := unary_add' hp (const 1)
  have hp2 := unary_add' hp (const 2)
  have hp3 := unary_add' hp (const 3)
  have hk2 := unary_mul' (const 2) hk
  have hk3 := unary_mul' (const 3) hk
  have hk4 := unary_mul' (const 4) hk
  have hA := bitsGetDWithInput hw (unary_sub' hk hp1) false
  have hswap := (snd encBits encBits).prod (fst encBits encBits)
  have hr' := (map hswap).comp hr
  have hB := bitsGetDWithInput (routingFirstMatch_computableInPolyTime.comp (hr'.prod hw))
    (unary_sub' hk4 hp3) false
  have hU := frontierHistoryBit_computableInPolyTime.comp (hh.prod ((unary_sub' hk3 hp3).prod hw))
  have hleft := frontierHistoryBit_computableInPolyTime.comp (hh.prod ((unary_sub' hp hk).prod hw))
  have hright := frontierHistoryBit_computableInPolyTime.comp (hh.prod ((unary_sub' hk2 hp3).prod hw))
  have hi := unary_sub' hp1 hk
  have hcut := unary_sub' hk (const 1)
  have hW := ComputableInPolyTime.ite (unary_le' (unary_add' hi hi) hcut) hleft
    (ComputableInPolyTime.ite (unary_le' (unary_add' hi (const 1)) hcut)
      (bool_xor.comp (hleft.prod hright))
      (bool_xor.comp (hleft.prod (bitsGetDWithInput hw (const 0) false))))
  have h := ComputableInPolyTime.ite (unary_lt' hp hk) hA
    (ComputableInPolyTime.ite (unary_lt' hk2 hp2)
      (ComputableInPolyTime.ite (unary_lt' hk3 hp3) hB hU) hW)
  exact h.of_enc_eq fun _ => by
    simp [frontierRoutingColumnBit]
    rfl

/-- Read a folded selector bit directly from the Frontier routing computation. -/
def frontierSourceRouteColumnBit (C scale : ℕ) (source : List Bool)
    (column : ℕ) (address : List Bool) : Bool :=
  let k := frontierSourceCubeDimension C scale source
  let seed := frontierRoutingSeed k (2 ^ k) (frontierSourceInverse C scale source)
  let state := (routingFrontierHistoryStep^[k - 1]) seed
  frontierRoutingColumnBit state.2.2 seed.2.1 k column address

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceRouteColumnBit_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      frontierSourceRouteColumnBit C scale p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits)) encBool := by
  let query := Turing.MultiTapeTM.encPair encUnary encBits
  have hsrc := fst encBits query
  have hk := frontierSourceCubeDimension_computableInPolyTime C scale
  have hn := frontierSourceCubeCount_computableInPolyTime C scale
  have hseed := frontierRoutingSeed_computableInPolyTime hk hn
    (frontierSourceInverse_computableInPolyTime C scale)
  have hrun := routingFrontierHistoryIter_computableInPolyTime.comp
    (hseed.prod (unary_sub' hk (const 1)))
  have hargs : ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      let k := frontierSourceCubeDimension C scale p.1
      let seed := frontierRoutingSeed k (2 ^ k) (frontierSourceInverse C scale p.1)
      let state := (routingFrontierHistoryStep^[k - 1]) seed
      (state.2.2, seed.2.1, k, p.2)) (Turing.MultiTapeTM.encPair encBits query)
      frontierRoutingColumnEncoding :=
    (hrun.snd'.snd'.comp hsrc).prod
      ((hseed.snd'.fst'.comp hsrc).prod ((hk.comp hsrc).prod (snd encBits query)))
  exact (frontierRoutingColumnBit_computableInPolyTime.comp hargs).of_enc_eq fun _ => rfl

/-- A canonical routing address stores the function coordinates in index order. -/
theorem routingAddressWord_coordinate {k : ℕ}
    (i : Fin (2 ^ k)) (j : ℕ) (hj : j < k) :
    (PCP.BenSassonSudan.routingAddressWord k i).getD j false =
      PCP.BenSassonSudan.wordOfNat k i.val ⟨j, hj⟩ := by
  simp [PCP.BenSassonSudan.routingAddressWord, List.getD, PCP.BenSassonSudan.wordOfNat, hj]

theorem frontierOriginalSigmaWord_reflect {k : ℕ}
    (g : Equiv.Perm (Fin (2 ^ k))) (i : Fin (2 ^ k)) :
    routingFirstMatch (routingAddressWord k i) ((routingPermutationRows k g).map Prod.swap) =
      routingAddressWord k (g i) := by
  refine routingFirstMatch_eq_of_nodup_values (routingAddressWord k i) _ ?_ ?_ rfl
  · rw [List.map_map, routingPermutationRows, List.map_ofFn]
    apply List.nodup_ofFn_ofInjective
    exact routingAddressWord_injective k
  · rw [routingPermutationRows, List.map_ofFn, List.mem_ofFn']
    exact Set.mem_range.mpr ⟨i, rfl⟩

theorem frontierHistoryBit_binaryValue (history : List (List Bool)) (column : ℕ) (word : List Bool) :
    frontierHistoryBit history column word =
      (history.getD column []).getD (Cslib.BitString.binaryValue word) false := by
  simp only [frontierHistoryBit, Cslib.BitString.boundedBinaryValue_eq]
  let bits := history.getD column []
  let i := Cslib.BitString.binaryValue word
  change bits.getD (min bits.length i) false = bits.getD i false
  by_cases hi : i < bits.length
  · rw [Nat.min_eq_right hi.le]
  · have h := Nat.le_of_not_gt hi
    simp [Nat.min_eq_left h, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]



theorem frontierRoutingSeed_canonical {k : ℕ} (g : Equiv.Perm (Fin (2 ^ k)))
    (inv : ℕ → ℕ) (hg : ∀ i : Fin (2 ^ k), inv i = (g i).val) :
    frontierRoutingSeed k (2 ^ k) inv = routingCanonicalHistory k ((Equiv.refl _, g), []) := by
  have ha (i : Fin (2 ^ k)) :
      (Cslib.BitString.lowBits k i.val).reverse = routingAddressWord k i := by
    simp only [Cslib.BitString.lowBits, routingAddressWord]
    apply List.ext_getElem
    · simp
    · intros
      simp [List.getElem_reverse, wordOfNat]
  have hmap (f : ℕ → List Bool × List Bool) :
      (List.range (2 ^ k)).map f = List.ofFn (fun i : Fin (2 ^ k) => f i) := by
    apply List.ext_getElem
    · simp
    · intros
      simp
  simp only [frontierRoutingSeed, routingCanonicalHistory, routingPermutationRows, hmap]
  congr 1
  · apply congrArg List.ofFn
    funext i
    rw [ha]
    rfl
  · congr 1
    apply congrArg List.ofFn
    funext i
    rw [hg i, ha i, ha (g i)]

theorem frontierRoutingInverse_eq_srcInv {ι : Type} [PCP.BenSassonSudan.LayoutLiteral ι]
    (φ : List (List ι)) (k target : ℕ) :
    frontierRoutingInverse (2 ^ k) (PCP.BenSassonSudan.CnfAlloc.src φ k) target =
      PCP.BenSassonSudan.CnfAlloc.srcInv φ k target := rfl

/-- The serialized canonical routing recurrence is exactly the tabulated
state recurrence used by the circuit construction. -/
theorem routingCanonicalState_tableIter {k : ℕ} [NeZero k]
    (σ : Equiv.Perm (Fin k → Bool)) (n : ℕ) :
    let d := (routingCanonicalStep (k := k))^[n]
      ((Equiv.refl _, (routingAddressEquiv k).permCongr σ), [])
    routingPermutationState d.1.1 d.1.2 d.2 = tableIter σ n := by
  have state_ext {s t : TabulatedLTState (k := k)}
      (hf : s.fwd = t.fwd) (hb : s.bwd = t.bwd)
      (hc : s.columns = t.columns) : s = t := by
    cases s with
    | mk sf sfl sb sbl sc shf shb =>
      cases t with
      | mk tf tfl tb tbl tc thf thb =>
        dsimp at hf hb hc
        subst tf
        subst tb
        subst tc
        have hfl : sfl = tfl := Subsingleton.elim _ _
        have hbl : sbl = tbl := Subsingleton.elim _ _
        cases hfl
        cases hbl
        rfl
  have state_init : routingPermutationState (Equiv.refl _)
      ((routingAddressEquiv k).permCongr σ) [] = tableInit σ := by
    apply state_ext
    · change tableWindow (routingCubePermutation (Equiv.refl _)) = tableWindow id
      simp [routingCubePermutation]
    · change tableWindow (routingCubePermutation
        ((routingAddressEquiv k).permCongr σ)) = tableWindow σ
      change tableWindow ((((routingAddressEquiv k).permCongr).symm
        ((routingAddressEquiv k).permCongr σ))) = _
      rw [Equiv.symm_apply_apply]
    · rfl
  have state_step (g h : Equiv.Perm (Fin (2 ^ k)))
      (history : List (List Bool)) :
      routingPermutationState (routingStageForwardIndex g h)
        (routingStageBackwardIndex g h)
        (history ++ [List.ofFn fun i : Fin (2 ^ k) =>
          commonColumn (routingCubePermutation g).bijective
            (routingCubePermutation h).bijective (wordOfNat k i.val)]) =
        tableStep (routingPermutationState g h history) := by
    apply state_ext
    · change tableWindow (routingCubePermutation
        (routingStageForwardIndex g h)) =
        tableStepForward (routingPermutationState g h history)
      rw [routingCubePermutation_stageForward]
      exact (routingPermutationState_tableStep_fwd g h history).symm
    · change tableWindow (routingCubePermutation
        (routingStageBackwardIndex g h)) =
        tableStepBackward (routingPermutationState g h history)
      rw [routingCubePermutation_stageBackward]
      exact (routingPermutationState_tableStep_bwd g h history).symm
    · change history ++ [List.ofFn fun i : Fin (2 ^ k) =>
          commonColumn (routingCubePermutation g).bijective
            (routingCubePermutation h).bijective (wordOfNat k i.val)] =
        tableStepColumns (routingPermutationState g h history)
      rw [routingPermutationState_tableStep_columns]
      rfl
  induction n with
  | zero => exact state_init
  | succ n ih =>
      let d := (routingCanonicalStep (k := k))^[n]
        ((Equiv.refl _, (routingAddressEquiv k).permCongr σ), [])
      rw [show tableIter σ (n + 1) = tableStep (tableIter σ n) from
        Function.iterate_succ_apply' _ _ _]
      rw [show (routingCanonicalStep (k := k))^[n + 1]
          ((Equiv.refl _, (routingAddressEquiv k).permCongr σ), []) =
          routingCanonicalStep d from Function.iterate_succ_apply' _ _ _]
      change routingPermutationState (routingStageForwardIndex d.1.1 d.1.2)
        (routingStageBackwardIndex d.1.1 d.1.2)
        (d.2 ++ [List.ofFn fun i : Fin (2 ^ k) =>
          commonColumn (routingCubePermutation d.1.1).bijective
            (routingCubePermutation d.1.2).bijective (wordOfNat k i.val)]) =
        tableStep (tableIter σ n)
      exact (state_step d.1.1 d.1.2 d.2).trans (congrArg tableStep ih)

theorem frontierRoutingColumnBit_reflect {k : ℕ} [NeZero k]
    (s : TabulatedLTState (k := k)) (σ : Equiv.Perm (Fin k → Bool))
    (p : ℕ) (i : Fin (2 ^ k)) :
    frontierRoutingColumnBit s.columns
      (routingPermutationRows k ((routingAddressEquiv k).permCongr σ))
      k p (routingAddressWord k i) =
      tabulatedLTCol s σ p (wordOfNat k i.val) := by
  have hk : 0 < k := NeZero.pos k
  have hbit (j : ℕ) :
      frontierHistoryBit s.columns j (routingAddressWord k i) =
        tableColumnAt s (j + 1) (wordOfNat k i.val) := by
    rw [frontierHistoryBit_binaryValue, routingAddressWord, binaryValue_ofFn_eq_wnum,
      wnum_wordOfNat i.isLt]
    simp [tableColumnAt, tableBoolAt, wnum_wordOfNat i.isLt]
  unfold frontierRoutingColumnBit tabulatedLTCol
  by_cases ha : p < k
  · simp only [ha, ite_true, dite_true]
    rw [routingAddressWord_coordinate i _ (by omega)]
    congr 2
    omega
  simp only [ha, ite_false, dite_false]
  by_cases hw : p ≤ 2 * k - 2
  · have hw' : ¬2 * k < p + 2 := by omega
    simp only [hw, hw', ite_false, dite_true, tabulatedW]
    have hi : p + 1 - k = p - (k - 1) := by omega
    have hl : p - k + 1 = p - (k - 1) := by omega
    rw [hi, hbit, hl]
    have hf : (p - (k - 1)) + (p - (k - 1)) = 2 * (p - (k - 1)) := by omega
    rw [hf]
    split
    · rfl
    · have hm : (p - (k - 1) + 1 ≤ k - 1) ↔ p - (k - 1) < k - 1 := by omega
      rw [if_congr hm rfl rfl]
      split
      · rename_i h
        rw [hbit, show 2 * k - (p + 3) + 1 = k - 1 - (p - (k - 1)) by omega]
      · rw [routingAddressWord_coordinate i 0 hk]
        rfl
  have hw' : 2 * k < p + 2 := by omega
  simp only [hw, hw', ite_true, dite_false]
  by_cases hu : p ≤ 3 * k - 3
  · have hu' : ¬3 * k < p + 3 := by omega
    simp only [hu, hu', ite_false, dite_true]
    rw [hbit, show 3 * k - (p + 3) + 1 = 3 * k - 2 - p by omega]
  · have hu' : 3 * k < p + 3 := by omega
    simp only [hu, hu', ite_true, dite_false]
    rw [frontierOriginalSigmaWord_reflect]
    have hword : routingAddressWord k ((routingAddressEquiv k).permCongr σ i) =
        List.ofFn (σ (wordOfNat k i.val)) := by
      simp [routingAddressWord, routingAddressEquiv, wordOfNat_wnum]
    rw [hword, show 4 * k - (p + 3) = 4 * k - 3 - p by omega]
    have hj : 4 * k - 3 - p < k := by omega
    simp [List.getD, hj]

theorem frontierSourceRouteColumnBit_of_inverse
    {C scale k : ℕ} [NeZero k] (source : List Bool)
    (hk : frontierSourceCubeDimension C scale source = k)
    (σ : Equiv.Perm (Fin k → Bool))
    (hinv : ∀ j : Fin (2 ^ k), frontierSourceInverse C scale source j =
      ((routingAddressEquiv k).permCongr σ j).val)
    (p : ℕ) (i : Fin (2 ^ k)) :
    frontierSourceRouteColumnBit C scale source p (routingAddressWord k i) =
      tabulatedLTCol (tableIter σ (k - 1)) σ p (wordOfNat k i.val) := by
  let g := (routingAddressEquiv k).permCongr σ
  have hseed := frontierRoutingSeed_canonical g (frontierSourceInverse C scale source) hinv
  have hstate := routingCanonicalState_tableIter σ (k - 1)
  have hcolumns : (((routingCanonicalStep (k := k))^[k - 1]) ((Equiv.refl _, g), [])).2 =
      (tableIter σ (k - 1)).columns := by
    simpa [routingPermutationState, g] using congrArg (fun st : TabulatedLTState => st.columns) hstate
  unfold frontierSourceRouteColumnBit
  dsimp only
  rw [hk, hseed, routingFrontierHistoryIter_canonical]
  change frontierRoutingColumnBit
      (((routingCanonicalStep (k := k))^[k - 1]) ((Equiv.refl _, g), [])).2
      (routingPermutationRows k g) k p (routingAddressWord k i) = _
  rw [hcolumns]
  exact frontierRoutingColumnBit_reflect (tableIter σ (k - 1)) σ p i

theorem frontierSourceRouteColumnBit_eq_layout
    (C scale : ℕ) (source : List Bool)
    (hk : 0 < frontierSourceCubeDimension C scale source)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (p : ℕ) (i : Fin (2 ^ frontierSourceCubeDimension C scale source)) :
    let k := frontierSourceCubeDimension C scale source
    let σ := (CnfAlloc.routingPerm (frontierLayoutCNF source) k hbudget).symm
    letI : NeZero k := ⟨hk.ne'⟩
    frontierSourceRouteColumnBit C scale source p (routingAddressWord k i) =
      tabulatedLTCol (tableIter σ (k - 1)) σ p (wordOfNat k i.val) := by
  intro k σ
  let _ : NeZero k := ⟨hk.ne'⟩
  exact frontierSourceRouteColumnBit_of_inverse source rfl σ
    (frontierSourceInverse_of_sourcePermutation source (frontierLayoutCNF source) rfl hbudget
      (frontierSourcePermutation_eq_layout C scale source)) p i

end PCP.HarshaSudan
