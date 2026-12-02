import PCP.HarshaSudan.Encoded.CNF.FrontierRulePorts
import PCP.HarshaSudan.Encoded.Graph.FrontierRouting
import PCP.HarshaSudan.Encoded.CNF.RouteInitializer
import PCP.HarshaSudan.Encoded.CNF.FrontierCopyColumns

/-!
# Routing windows

The routing stage of the CNF circuit copies values between adjacent windows `windowAt C j` of the
routing network.  This file materializes those windows (`frontierSourceRouteWindowWord`), the table of
computed windows, their preimages, the resulting route column (`sourceRouteColumnProgram`)
and its rule bits, and shows that
they compute the corresponding objects of the routing network.
-/

namespace PCP.HarshaSudan

section

open PCP.BenSassonSudan UniqueGames.DKKMS

/-- Look up the first matching preimage in the source-computed next-window table. -/
noncomputable def sourceRouteWindowPreimageProgram (C scale : ℕ) (z : List Bool) :
    List Bool :=
  let query := wirePairPrefix z
  frontierSourceRouteWindowPreimage C scale (wirePairPrefix query)
    (wirePairSuffix query).length (wirePairSuffix z)

/-- Read one computed folded-column bit from the source routing history.
The input is `pair (pair source unaryColumn) addressWord`. -/
noncomputable def sourceRouteColumnProgram (C scale : ℕ) (z : List Bool) :
    List Bool :=
  let query := wirePairPrefix z
  let source := wirePairPrefix query
  let column := wirePairSuffix query
  let address := wirePairSuffix z
  [frontierSourceRouteColumnBit C scale source column.length address]


/-- The local truth-table bit of the routing rule at layer `j`.
The input is `pair (pair source unaryLayer) cubeWord`; the three gate bits are
separate arguments. Both inverse-window queries and the folded selector bits
are computed from the source. -/
noncomputable def sourceRouteRuleBit (C scale : ℕ) (a t0 t1 : Bool)
    (z : List Bool) : List Bool :=
  let query := wirePairPrefix z
  [frontierSourceRouteRuleBit C scale a t0 t1 (wirePairPrefix query)
    (wirePairSuffix query).length (wirePairSuffix z)]

attribute [local irreducible] sourceRouteWindowPreimageProgram sourceRouteColumnProgram

theorem frontierSourceRouteColumnBit_reflect_layout
    {C scale k : ℕ} [NeZero k] (source : List Bool)
    (hdim : frontierSourceCubeDimension C scale source = k)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤ 2 ^ k)
    (p : ℕ) (i : Fin (2 ^ k)) :
    let σ := (CnfAlloc.routingPerm (frontierLayoutCNF source) k hbudget).symm
    frontierSourceRouteColumnBit C scale source p (routingAddressWord k i) =
      tabulatedLTCol (tableIter σ (k - 1)) σ p (wordOfNat k i.val) := by
  subst k
  exact frontierSourceRouteColumnBit_of_inverse source rfl _
    (frontierSourceInverse_rank C scale source hbudget) p i

theorem frontierSourceRouteWindowWord_reflect_layout
    {C scale k : ℕ} [NeZero k] (source : List Bool)
    (hdim : frontierSourceCubeDimension C scale source = k)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤ 2 ^ k)
    (j : ℕ) (i : Fin (2 ^ k)) :
    let φ := frontierLayoutCNF source
    let σ := (CnfAlloc.routingPerm φ k hbudget).symm
    let C' := tabulatedLTCol (tableIter σ (k - 1)) σ
    frontierSourceRouteWindowWord C scale source j (routingAddressWord k i) =
      List.ofFn (windowAt C' (j + 1) (wordOfNat k i.val)) := by
  dsimp only
  unfold frontierSourceRouteWindowWord
  simp only [hdim]
  apply List.ext_getElem
  · simp
  · intro n hn hm
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [frontierSourceRouteColumnBit_reflect_layout source hdim hbudget]
    simp only [windowAt]
    congr 2
    omega

theorem sourceRouteColumnProgram_reflect
    {C scale k : ℕ} [NeZero k] (source : List Bool)
    (hdim : frontierSourceCubeDimension C scale source = k)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤ 2 ^ k)
    (p : ℕ) (i : Fin (2 ^ k)) :
    let φ := frontierLayoutCNF source
    let σ := (CnfAlloc.routingPerm φ k hbudget).symm
    let C' := tabulatedLTCol (tableIter σ (k - 1)) σ
    sourceRouteColumnProgram C scale
      (wirePair (wirePair source (List.replicate p true)) (routingAddressWord k i)) =
      [C' p (wordOfNat k i.val)] := by
  simp only [sourceRouteColumnProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, frontierSourceRouteColumnBit_reflect_layout source hdim hbudget]


theorem frontierSourceRouteWindowPreimage_rows_layout
    {C scale k : ℕ} [NeZero k] (source : List Bool)
    (hdim : frontierSourceCubeDimension C scale source = k)
    (hbudget : layoutBudget (frontierLayoutCNF source) ≤ 2 ^ k)
    (j : ℕ) (word : List Bool) :
    let φ := frontierLayoutCNF source
    let σ := (CnfAlloc.routingPerm φ k hbudget).symm
    let C' := tabulatedLTCol (tableIter σ (k - 1)) σ
    frontierSourceRouteWindowPreimage C scale source j word =
      routingFirstMatch word (List.ofFn fun i : Fin (2 ^ k) =>
        (routingAddressWord k i, List.ofFn (windowAt C' (j + 1) (wordOfNat k i.val)))) := by
  dsimp only

  unfold frontierSourceRouteWindowPreimage
  simp only [hdim]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n hn hm
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hi : n < 2 ^ k := by simpa using hm
    let i : Fin (2 ^ k) := ⟨n, hi⟩
    have ha : (Cslib.BitString.lowBits k n).reverse = routingAddressWord k i := by
      simp only [Cslib.BitString.lowBits, routingAddressWord]
      apply List.ext_getElem
      · simp
      · intros
        simp [List.getElem_reverse, wordOfNat, i]
    rw [ha, frontierSourceRouteWindowWord_reflect_layout source hdim hbudget]

theorem sourceRouteWindowPreimageProgram_reflect_layout
    {C scale k : ℕ} [NeZero k] (source : List Bool)
    (hdim : frontierSourceCubeDimension C scale source = k)
    (hbudget : PCP.BenSassonSudan.layoutBudget
      (frontierLayoutCNF source) ≤ 2 ^ k)
    (j : ℕ) (hj : j < 3 * k - 2) (i : Fin (2 ^ k)) :
    let φ := frontierLayoutCNF source
    let σ := (CnfAlloc.routingPerm φ k hbudget).symm
    let C' := tabulatedLTCol (tableIter σ (k - 1)) σ
    let W := windowAt C' (j + 1)
    let E := Equiv.ofBijective W (by
      have hC : (fun p => tabulatedLTCol (tableIter σ (k - 1)) σ p) =
          ltCol σ := by
        funext p
        exact tabulatedLTCol_eq_ltCol σ p
      change Function.Bijective
        (windowAt (fun p => tabulatedLTCol (tableIter σ (k - 1)) σ p) (j + 1))
      rw [hC]
      by_cases hleft : j + 1 ≤ k - 1
      · exact bijective_windowAt_ltCol_left σ hleft
      · by_cases hmid : j + 1 ≤ 2 * k - 2
        · exact bijective_windowAt_ltCol_mid σ (by omega) hmid
        · exact bijective_windowAt_ltCol_right σ (by omega) (by omega))
    sourceRouteWindowPreimageProgram C scale
      (wirePair (wirePair source (List.replicate j true)) (routingAddressWord k i)) =
      routingAddressWord k (((routingAddressEquiv k).permCongr E).symm i) := by
  let φ := frontierLayoutCNF source
  let σ := (CnfAlloc.routingPerm φ k hbudget).symm
  let C' := tabulatedLTCol (tableIter σ (k - 1)) σ
  let W := windowAt C' (j + 1)
  have hC : (fun p => tabulatedLTCol (tableIter σ (k - 1)) σ p) =
      ltCol σ := by
    funext p
    exact tabulatedLTCol_eq_ltCol σ p
  have hW : Function.Bijective W := by
    change Function.Bijective
      (windowAt (fun p => tabulatedLTCol (tableIter σ (k - 1)) σ p) (j + 1))
    rw [hC]
    by_cases hleft : j + 1 ≤ k - 1
    · exact bijective_windowAt_ltCol_left σ hleft
    · by_cases hmid : j + 1 ≤ 2 * k - 2
      · exact bijective_windowAt_ltCol_mid σ (by omega) hmid
      · exact bijective_windowAt_ltCol_right σ (by omega) (by omega)
  let eW : Equiv.Perm (Fin k → Bool) := Equiv.ofBijective W hW
  let eAddr := (routingAddressEquiv k).permCongr eW
  have hrows : List.ofFn (fun q : Fin (2 ^ k) =>
      (routingAddressWord k q,
        List.ofFn (W (wordOfNat k q.val)))) = routingPermutationRows k eAddr := by
    simp [routingPermutationRows, routingAddressWord, routingAddressEquiv,
      wordOfNat_wnum, eW, eAddr]
  rw [sourceRouteWindowPreimageProgram]
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [List.length_replicate, frontierSourceRouteWindowPreimage_rows_layout source hdim hbudget]
  rw [hrows]
  exact routingFirstMatch_permutationRows k eAddr i

theorem frontierSourceRouteWindowPreimage_wirePair
    (C scale : ℕ) (source : List Bool)
    (j : ℕ) (word : List Bool) :
    frontierSourceRouteWindowPreimage C scale source j word =
      sourceRouteWindowPreimageProgram C scale
        (wirePair (wirePair source (List.replicate j true)) word) := by
  simp only [sourceRouteWindowPreimageProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate]

/-- `sourceRouteRuleBit` computes the rule bit `levelRuleBool` of the network step between the
windows `windowAt C' j` and `windowAt C' (j + 1)`, for every layer `j < 3k - 2`. -/
theorem sourceRouteRuleBit_reflect_layout
    {C scale k : ℕ} [NeZero k] (source : List Bool)
    (hdim : frontierSourceCubeDimension C scale source = k)
    (hbudget : PCP.BenSassonSudan.layoutBudget
      (frontierLayoutCNF source) ≤ 2 ^ k)
    (j : ℕ) (hj : j < 3 * k - 2) (u : Fin k → Bool)
    (a t0 t1 : Bool) :
    let φ := frontierLayoutCNF source
    let σ := (CnfAlloc.routingPerm φ k hbudget).symm
    let C' := tabulatedLTCol (tableIter σ (k - 1)) σ
    sourceRouteRuleBit C scale a t0 t1
      (wirePair (wirePair source (List.replicate j true)) (List.ofFn u)) =
      [levelRuleBool (netStepOfWindowPair (windowAt C' j) (windowAt C' (j + 1)))
        u a t0 t1] := by
  cases hdim
  let k := frontierSourceCubeDimension C scale source
  have hdim' : frontierSourceCubeDimension C scale source = k := rfl
  let φ := frontierLayoutCNF source
  let σ := (CnfAlloc.routingPerm φ k hbudget).symm
  let C' := tabulatedLTCol (tableIter σ (k - 1)) σ
  let V := windowAt C' j
  let W := windowAt C' (j + 1)
  have hC : (fun p => tabulatedLTCol (tableIter σ (k - 1)) σ p) = ltCol σ := by
    funext p
    exact tabulatedLTCol_eq_ltCol σ p
  have hW : Function.Bijective W := by
    change Function.Bijective
      (windowAt (fun p => tabulatedLTCol (tableIter σ (k - 1)) σ p) (j + 1))
    rw [hC]
    by_cases hleft : j + 1 ≤ k - 1
    · exact bijective_windowAt_ltCol_left σ hleft
    · by_cases hmid : j + 1 ≤ 2 * k - 2
      · exact bijective_windowAt_ltCol_mid σ (by omega) hmid
      · exact bijective_windowAt_ltCol_right σ (by omega) (by omega)
  let eW : Equiv.Perm (Fin k → Bool) := Equiv.ofBijective W hW
  let eAddr := (routingAddressEquiv k).permCongr eW
  let query := wirePair source (List.replicate j true)
  let word := List.ofFn u
  let tail := word.take (k - 1)
  have htarget (b : Bool) : [b] ++ tail =
      routingAddressWord k (routingAddressEquiv k (upB b u)) := by
    rw [show tail = (List.ofFn u).take (k - 1) from rfl, PCP.HarshaSudan.ofFn_upB]
    simp only [routingAddressWord, routingAddressEquiv]
    exact congrArg List.ofFn (wordOfNat_wnum (upB b u)).symm
  have hpreimage (b : Bool) :
      sourceRouteWindowPreimageProgram C scale
        (wirePair query ([b] ++ tail)) =
      routingAddressWord k (eAddr.symm (routingAddressEquiv k (upB b u))) := by
    rw [htarget b]
    have h := sourceRouteWindowPreimageProgram_reflect_layout source hdim' hbudget
      j hj (routingAddressEquiv k (upB b u))
    simpa [query, W, eW, eAddr, C', σ, φ] using h
  have hword (b : Bool) :
      wordOfNat k (eAddr.symm (routingAddressEquiv k (upB b u))).val =
        eW.symm (upB b u) := by
    have haddr : eAddr.symm (routingAddressEquiv k (upB b u)) =
        routingAddressEquiv k (eW.symm (upB b u)) := by
      apply eAddr.injective
      simp [eAddr, Equiv.permCongr_apply]
    have h := congrArg (fun i : Fin (2 ^ k) => wordOfNat k i.val) haddr
    simpa [routingAddressEquiv, wordOfNat_wnum] using h
  have hselector (b : Bool) :
      frontierSourceRouteColumnBit C scale source j
        (frontierSourceRouteWindowPreimage C scale source j (b :: tail)) =
        C' j (eW.symm (upB b u)) := by
    rw [frontierSourceRouteWindowPreimage_wirePair C scale source,
      show sourceRouteWindowPreimageProgram C scale (wirePair query (b :: tail)) = _ by
        simpa only [List.singleton_append] using hpreimage b,
      frontierSourceRouteColumnBit_reflect_layout source hdim' hbudget, hword b]
  have hlast : word.getD (k - 1) false = u (lastBit : Fin k) := by
    rw [List.getD_eq_getElem _ _ (by simp [word]; have := NeZero.pos k; omega)]
    simp only [word, List.getElem_ofFn]
    rfl
  have hcube (b : Bool) : cubePreimage W (upB b u) = eW.symm (upB b u) := by
    have happly : W (eW.symm (upB b u)) = upB b u := by
      change eW (eW.symm (upB b u)) = upB b u
      exact eW.apply_symm_apply _
    calc
      cubePreimage W (upB b u) = cubePreimage W (W (eW.symm (upB b u))) := by
        congr 1
        exact happly.symm
      _ = eW.symm (upB b u) := cubePreimage_left W hW _
  have hVlast (x : Fin k → Bool) : V x (lastBit : Fin k) = C' j x := by
    change (windowAt C' j x) (lastBit : Fin k) = C' j x
    rw [windowAt_apply]
    congr 1
    have hlastVal : (lastBit : Fin k).val = k - 1 := rfl
    omega
  simp only [sourceRouteRuleBit, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  unfold frontierSourceRouteRuleBit
  dsimp only
  dsimp only [tail, word, k] at hlast hselector
  simp only [hlast, hselector false, hselector true]
  have hlevel :
      levelRuleBool (netStepOfWindowPair V W) u a t0 t1 =
        if C' j (eW.symm (upB true u)) = u (lastBit : Fin k) then
          (if u (lastBit : Fin k) then t0 else t1) == a
        else (if u (lastBit : Fin k) then t1 else t0) ==
          (if C' j (eW.symm (upB false u)) then
            (if u (lastBit : Fin k) then a else t1)
          else (if u (lastBit : Fin k) then t0 else a)) := by
    simp [levelRuleBool, netStepOfWindowPair, netStepCopy, V, W,
      hcube false, hcube true, hVlast, beq_iff_eq]
  rw [hlevel]

/-- The rule ports of routing column `j` at a cube word `u`, on input `wirePair (wirePair source (1^j)) u`:
the tag word `[false, first bit of u, last bit of u]` and the eight values of the column's local
rule (`sourceRouteRuleBit`) in `boolFunIndex 3` order. -/
noncomputable def sourceRouteRulePorts (C scale : ℕ) (z : List Bool) : List Bool :=
  let context := wirePairPrefix z
  frontierSourceRouteRulePorts C scale (wirePairPrefix context)
    (wirePairSuffix context).length (wirePairSuffix z)

/-- The rule ports of layer `i` at a cube word `u`, on input `wirePair (wirePair source (1^i)) u`, for a
routing layer `k ≤ i < 4k - 2`: those of routing column `i - k`. -/
def sourceRouteColumn (C scale : ℕ) (z : List Bool) : List Bool :=
  let context := wirePairPrefix z
  frontierSourceRouteColumn C scale (wirePairPrefix context)
    (wirePairSuffix context).length (wirePairSuffix z)

/-- Route-column emitter on the framed packets used by the circuit rule dispatcher. -/
def frontierSourceRouteColumnProgram := sourceRouteColumn

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceRouteColumnProgram_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (frontierSourceRouteColumnProgram C scale) encBits encBits := by
  have hs := wirePairPrefix_computableInPolyTime.comp wirePairPrefix_computableInPolyTime
  have hi := length_bits.comp (wirePairSuffix_computableInPolyTime.comp wirePairPrefix_computableInPolyTime)
  exact ((frontierSourceRouteColumn_computableInPolyTime C scale).comp
    (hs.prod (hi.prod wirePairSuffix_computableInPolyTime))).of_enc_eq fun _ => rfl

/-- For `j < 3k - 2`, `sourceRouteRulePorts` outputs the tag word and the table of
`levelRuleBool (netStepOfWindowPair (windowAt C' j) (windowAt C' (j + 1)))`, the rule of routing
column `j`. -/
theorem sourceRouteRulePorts_reflect_layout {C scale k : ℕ} (source : List Bool)
    (hdim : frontierSourceCubeDimension C scale source = k) (j : ℕ)
    (hj : j < 3 * k - 2)
    (hk : PCP.BenSassonSudan.layoutBudget
      (frontierLayoutCNF source) ≤
        2 ^ k)
    (u : Fin k → Bool) :
    letI : NeZero k :=
      ⟨Nat.ne_of_gt (PCP.BenSassonSudan.CnfAlloc.k_pos _ hk)⟩
    let σ := (PCP.BenSassonSudan.CnfAlloc.routingPerm
      (frontierLayoutCNF source)
      k hk).symm
    let C' := PCP.BenSassonSudan.tabulatedLTCol
      (PCP.BenSassonSudan.tableIter σ (k - 1)) σ
    sourceRouteRulePorts C scale
      (wirePair (wirePair source (List.replicate j true)) (List.ofFn u)) =
      wirePair (List.ofFn ![false, u PCP.BenSassonSudan.firstBit, u PCP.BenSassonSudan.lastBit])
        (List.ofFn (fun h : Fin 8 =>
          let a := (boolFunIndex 3).symm h
          PCP.BenSassonSudan.levelRuleBool
            (PCP.BenSassonSudan.netStepOfWindowPair
              (PCP.BenSassonSudan.windowAt C' j) (PCP.BenSassonSudan.windowAt C' (j + 1)))
            u (a 0) (a 1) (a 2))) := by
  let : NeZero k := ⟨Nat.ne_of_gt (PCP.BenSassonSudan.CnfAlloc.k_pos _ hk)⟩
  have hbit (a t0 t1 : Bool) :=
    sourceRouteRuleBit_reflect_layout source hdim hk j hj u a t0 t1
  simp only [sourceRouteRuleBit, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate] at hbit
  simp only [sourceRouteRulePorts, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, frontierSourceRouteRulePorts, frontierCopyRulePorts,
    ← List.headD_eq_getD, rootRuleTags u, (List.cons.inj (hbit _ _ _)).1]
  rfl

/-- For `k ≤ i < 4k - 2`, layer `i` of `cnfExactDepthRule` is routing column `i - k`: the rule of
`netStepOfWindowPair` between the windows `i - k` and `i - k + 1` of the tabulated column stream
of the inverse routing permutation. -/
theorem cnfExactDepthRule_routeColumn {ι : Type} [PCP.BenSassonSudan.LayoutLiteral ι]
    (φ : List (List ι)) (k : ℕ)
    [NeZero k] (hk : PCP.BenSassonSudan.cnfLayoutBound φ ≤ 2 ^ k)
    (i : Fin (5 * k)) (hi0 : k ≤ i.val) (hi1 : i.val < 4 * k - 2)
    (u : Fin k → Bool) (a t0 t1 : Bool) :
    let σ := (PCP.BenSassonSudan.CnfAlloc.routingPerm φ k hk).symm
    let C' := PCP.BenSassonSudan.tabulatedLTCol
      (PCP.BenSassonSudan.tableIter σ (k - 1)) σ
    PCP.BenSassonSudan.cnfExactDepthRule φ k hk i u a t0 t1 =
      PCP.BenSassonSudan.levelRuleBool
        (PCP.BenSassonSudan.netStepOfWindowPair
          (PCP.BenSassonSudan.windowAt C' (i.val - k))
          (PCP.BenSassonSudan.windowAt C' (i.val - k + 1))) u a t0 t1 := by
  let L := PCP.BenSassonSudan.CnfAlloc.layout φ k hk
  let σ := (PCP.BenSassonSudan.CnfAlloc.routingPerm φ k hk).symm
  let fsteps := PCP.BenSassonSudan.fanoutPass L.blocks k
  let rsteps := PCP.BenSassonSudan.tabulatedRouteSteps σ
  let tsteps := PCP.BenSassonSudan.treePass (PCP.BenSassonSudan.treeGate k L.gate) (k - 1)
  let steps := fsteps ++ rsteps ++ tsteps
  have hf : fsteps.length = k := (PCP.BenSassonSudan.fanoutPass_full L.blocks).1
  have hr : rsteps.length = 3 * k - 2 := PCP.BenSassonSudan.tabulatedRouteSteps_length _
  have hs : i.val < steps.length := by
    simp only [steps, List.length_append, hf, hr]
    omega
  change PCP.BenSassonSudan.circuitRuleWithFinal steps L.rootAccept i u a t0 t1 = _
  simp only [PCP.BenSassonSudan.circuitRuleWithFinal, hs, dite_true]
  have hget : steps[i.val]'hs = rsteps[i.val-k]'(by omega) := by
    simp only [steps]
    rw [List.getElem_append_left (by
      simp only [List.length_append, hf, hr]
      omega)]
    rw [List.getElem_append_right (by rw [hf]; exact hi0)]
    simp only [hf]
  rw [hget]
  simp [rsteps, PCP.BenSassonSudan.tabulatedRouteSteps,
    PCP.BenSassonSudan.netStepsOfWindows]
  rfl

open PCP.BenSassonSudan in
theorem frontierSourceRouteColumn_rule (C scale : ℕ) (source : List Bool)
    (hk : layoutBudget (frontierLayoutCNF source) ≤ 2 ^ frontierSourceCubeDimension C scale source)
    (i : Fin (5 * frontierSourceCubeDimension C scale source))
    (hi0 : frontierSourceCubeDimension C scale source ≤ i.val)
    (hi1 : i.val < 4 * frontierSourceCubeDimension C scale source - 2)
    (u : Fin (frontierSourceCubeDimension C scale source) → Bool) :
    let k := frontierSourceCubeDimension C scale source
    letI : NeZero k := ⟨Nat.ne_of_gt (CnfAlloc.k_pos _ hk)⟩
    frontierSourceRouteColumn C scale source i.val (List.ofFn u) =
      wirePair (List.ofFn ![false, u firstBit, u lastBit])
        (List.ofFn (fun h : Fin 8 =>
          let a := (boolFunIndex 3).symm h
          cnfExactDepthRule (frontierLayoutCNF source) k hk i u (a 0) (a 1) (a 2))) := by
  let k := frontierSourceCubeDimension C scale source
  letI : NeZero k := ⟨Nat.ne_of_gt (CnfAlloc.k_pos _ hk)⟩
  have hj : i.val - k < 3 * k - 2 := by omega
  have hports := sourceRouteRulePorts_reflect_layout source rfl (i.val - k) hj hk u
  simp only [sourceRouteRulePorts, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate] at hports
  rw [frontierSourceRouteColumn, hports]
  congr 1
  congr 1
  funext h
  exact (cnfExactDepthRule_routeColumn _ _ hk i hi0 hi1 u _ _ _).symm

end
end PCP.HarshaSudan
