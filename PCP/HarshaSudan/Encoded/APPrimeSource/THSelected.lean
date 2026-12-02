import PCP.HarshaSudan.Encoded.APPrimeSource.TH
import PCP.HarshaSudan.AP.FrontierCNFColor
import PCP.HarshaSudan.Encoded.FrontierSourceCNF
import PCP.HarshaSudan.Encoded.Graph.SourceTheoremColor

/-!
# The theorem color at each grid tuple

`sourceTHWordProgram_selected_reflect` evaluates `sourceTHWordProgram` at the embedded tuple of
every grid rank `j`: at the fields selected from the encoded 3SAT source, its output decodes to
the image in the outer field of the `AP'` theorem table `TH` (built from the Boolean rule source
table `frontierThreeSATColorTable` of the 3SAT formula) at the `j`-th grid point. The helper
`flatBlocksOfLength` splits a packed tuple into its consecutive blocks.
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS BinaryPolynomial Polynomial

/-- A word of length `m * outer.length` is the concatenation of its `m` consecutive blocks of
width `outer.length`. -/
theorem flatBlocksOfLength (outer tuple : List Bool) (m : ℕ)
    (hlen : tuple.length = m * outer.length) :
    (List.ofFn (fun i : Fin m => frontierFieldSlot outer.length tuple i.val)).flatten = tuple := by
  let f : Fin (m * outer.length) → Bool :=
    fun t => tuple[t.val]'(by rw [hlen]; exact t.isLt)
  have hmain : List.ofFn f = tuple := by
    apply List.ext_getElem
    · simp [f, hlen]
    · intro i hi hi'
      rw [List.getElem_ofFn hi]
  have hsplit := List.ofFn_mul f
  rw [hmain] at hsplit
  calc
    (List.ofFn (fun i : Fin m => frontierFieldSlot outer.length tuple i.val)).flatten =
        (List.ofFn fun i : Fin m =>
          List.ofFn fun t : Fin outer.length =>
            f ⟨i.val * outer.length + t.val, by
              have hi := i.isLt
              have ht := t.isLt
              have hm := Nat.mul_le_mul_right outer.length
                (Nat.succ_le_of_lt hi)
              nlinarith [hm]⟩).flatten := by
      congr 1
      apply List.ofFn_inj.mpr
      funext i
      have hb := frontierFieldSlot_length_of_flat outer tuple
        m i.val hlen i.isLt
      apply List.ext_getElem
      · simp [hb]
      · intro t ht1 ht2
        rw [List.getElem_ofFn ht2]
        simp [frontierFieldSlot, f, Nat.mul_comm outer.length i.val]
    _ = tuple := by simpa only using hsplit.symm

attribute [local irreducible] frontierSourceTHWord frontierSourceTHWordAtRank sourceTHWordProgram

/-- With `mm` and `e` given by the source parameter formulas, enough capacity
(`40 * n ≤ 2 ^ (mm * e)` for the 3SAT size `n`) and a large enough inner field (`2049 ≤ 2 ^ e`):
there are irreducible inner and outer moduli and a root `beta`, with `graphSourceSearchInput`
returning exactly these words, such that for every grid rank `j` the theorem color word at the
embedded tuple of rank `j` decodes to `iota (TH x_j)`, where `x_j` is the `j`-th grid point,
`iota` the field embedding at `beta`, and `TH` the `AP'` theorem table of the 3SAT source. The
fields and the graph input are returned so that the interpolation sum over all tuples can be
evaluated at the same fields. -/
theorem sourceTHWordProgram_selected_reflect (C scale u : ℕ)
    (source : List Bool) (mm e : ℕ) [NeZero mm]
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (hcapacity : 40 * PCP.threeSATSize
      (PCP.DHK.EncodedThreeSAT.decode source) ≤ 2 ^ (mm * e))
    (hcolor : 2049 ≤ 2 ^ e) :
    ∃ inner : Fin e → Bool, ∃ outer : Fin (e * u) → Bool,
      ∃ hirr : Irreducible (modulus (List.ofFn inner)),
      ∃ horr : Irreducible (modulus (List.ofFn outer)),
      let innerW := List.ofFn inner
      let outerW := List.ofFn outer
      let beta := rootSearchProgram
        (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
      ∃ hgraph : graphSourceSearchInput C scale u (wirePair source []) =
        wirePair (wirePair (wirePair outerW (wirePair beta
          (wirePair innerW (List.replicate mm false))))
          (wirePair [] (List.replicate (5 * (mm * e)) false)))
          (graphSourceFuelProgram C source),
      letI : Fact (Irreducible (modulus innerW)) := ⟨hirr⟩
      letI : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
      letI : NeZero (mm * e) :=
        ⟨Nat.mul_ne_zero (NeZero.ne mm) (Nat.ne_of_gt hepos)⟩
      ∃ hroot : Polynomial.aeval
        (AdjoinRoot.mk (modulus outerW) (decode beta)) (modulus innerW) = 0,
      let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
        (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
      let innerCA := colorPsiCanonicalCA innerW
        (by simpa [innerW] using hcolor)
        (modulus_monic innerW)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
      let n := PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)
      let phi : PCP.SizedThreeSAT n :=
        ⟨PCP.DHK.EncodedThreeSAT.decode source, rfl⟩
      let T := frontierThreeSATColorTable phi (mm * e) hcapacity
      let TH := colorAPPrimeSourceTable booleanRuleColorProblem none T
        (modulus innerW) (AdjoinRoot (modulus innerW)) (RingHom.id _) innerCA
      ∀ (j : Fin ((2 ^ e) ^ (mm + 2))) (frontier : Bool),
        AdjoinRoot.mk (modulus outerW) (decode
          (let tuple := apPrimeEmbeddedTupleProgram C scale u
              (wirePair source (List.replicate j.val true))
           bif frontier then frontierSourceTHWordAtRank C scale u source j.val
           else sourceTHWordProgram C scale u (wirePair source tuple))) =
        iota (TH (fun i => (coefficientPointEquiv
          (quotientCoeffEquiv (modulus innerW) innerW.length
            (modulus_monic innerW)
            (Polynomial.natDegree_eq_of_degree_eq_some
              (modulus_degree innerW)))).symm
              (Fin.cast (by simp [innerW]) j) i.castSucc)) := by
  classical
  obtain ⟨inner, outer, hirr, horr, hroot, hfuel, hgraph⟩ :=
    graphSourceSearchInput_reflect C scale u source [] mm e
      hmm he hepos hupos hroute hQ hpad
  refine ⟨inner, outer, hirr, horr, hgraph, hroot, ?_⟩
  dsimp only
  intro j frontier
  let innerW := List.ofFn inner
  let outerW := List.ofFn outer
  have : Fact (Irreducible (modulus innerW)) := ⟨hirr⟩
  have : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
  have : NeZero (mm * e) :=
    ⟨Nat.mul_ne_zero (NeZero.ne mm) (Nat.ne_of_gt hepos)⟩
  let tuple := apPrimeEmbeddedTupleProgram C scale u
    (wirePair source (List.replicate j.val true))
  have hlen : tuple.length = (mm + 1) * outerW.length := by
    simpa [tuple, outerW] using
      apPrimeEmbeddedTupleProgram_source_length
      C scale u source (List.replicate j.val true) mm e
      hmm he hepos hupos hroute hQ hpad
  have hflat :
      (List.ofFn (fun i : Fin (mm + 1) => frontierFieldSlot outerW.length tuple i.val)).flatten =
        tuple := flatBlocksOfLength outerW tuple (mm + 1) hlen
  have hinput : graphSourceSearchInput C scale u (wirePair source tuple) =
      wirePair (wirePair (wirePair outerW
        (wirePair (rootSearchProgram (wirePair (wirePair outerW innerW)
          (sourceOuterCapProgram C scale u source)))
          (wirePair innerW (List.replicate mm false))))
        (wirePair tuple (List.replicate (5 * (mm * e)) false)))
        (graphSourceFuelProgram C source) := by
    have hquery : graphSourceSearchInput C scale u (wirePair source tuple) =
        wirePair (wirePair (wirePairPrefix (wirePairPrefix (graphSourceSearchInput C scale u
          (wirePair source []))))
          (wirePair tuple (wirePairSuffix (wirePairSuffix (wirePairPrefix
            (graphSourceSearchInput C scale u (wirePair source [])))))))
          (wirePairSuffix (graphSourceSearchInput C scale u (wirePair source []))) := by
      simp only [graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    have htransport := congrArg (fun w =>
      wirePair (wirePair (wirePairPrefix (wirePairPrefix w))
        (wirePair tuple (wirePairSuffix (wirePairSuffix (wirePairPrefix w))))) (wirePairSuffix w)) hgraph
    exact hquery.trans (by
      simpa only [wirePairPrefix_wirePair, wirePairSuffix_wirePair] using htransport)
  let beta := rootSearchProgram
    (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
  let y : Fin (mm + 1) → Fin outerW.length → Bool := fun i t =>
    (frontierFieldSlot outerW.length tuple i.val)[t.val]'(by
      rw [frontierFieldSlot_length_of_flat outerW tuple
        (mm + 1) i.val hlen i.isLt]
      exact t.isLt)
  have hrow (i : Fin (mm + 1)) :
      List.ofFn (y i) = frontierFieldSlot outerW.length tuple i.val := by
    apply List.ext_getElem
    · simp [y, frontierFieldSlot_length_of_flat outerW tuple
        (mm + 1) i.val hlen i.isLt]
    · intro t ht1 ht2
      rw [List.getElem_ofFn ht1]
  have hflatten : (List.ofFn (fun i => List.ofFn (y i))).flatten = tuple := by
    simp only [hrow]
    exact hflat
  have hpositive : 0 < mm * innerW.length := by
    simp only [innerW, List.length_ofFn]
    exact Nat.mul_pos (NeZero.pos mm) hepos
  have hpacket := graphSearchProgram_field_reflect outerW beta innerW hroot
    mm (graphSourceFuelProgram C source).length hpositive
    (by simpa [innerW] using hfuel) y
  dsimp only at hpacket
  simp only [hflatten] at hpacket
  have hinnerLen : innerW.length = e := by
    simp only [innerW, List.length_ofFn]
  have hfuelWord : List.replicate (graphSourceFuelProgram C source).length false =
      graphSourceFuelProgram C source := by
    simp [graphSourceFuelProgram]
  rw [hfuelWord] at hpacket
  have hpacketE := hpacket
  rw [hinnerLen] at hpacketE
  have hsource : graphSourceSearchProgram C scale u (wirePair source tuple) =
      graphSearchProgram
        (wirePair (wirePair (wirePair outerW (wirePair beta
          (wirePair innerW (List.replicate mm false))))
          (wirePair tuple (List.replicate (5 * (mm * e)) false)))
          (graphSourceFuelProgram C source)) := by
    rw [graphSourceSearchProgram_eq_search, hinput]
  have hpacketSource := hsource.trans hpacketE
  let fieldBits := quotientCoeffEquiv (modulus innerW) innerW.length
    (modulus_monic innerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
  let jj : Fin ((2 ^ innerW.length) ^ (mm + 2)) :=
    Fin.cast (by simp [innerW]) j
  let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
    (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
  have hrowValue (i : Fin (mm + 1)) :
      AdjoinRoot.mk (modulus outerW) (decode (List.ofFn (y i))) =
        iota ((coefficientPointEquiv fieldBits).symm jj i.castSucc) := by
    rw [hrow]
    have hroute' : 2 ^ innerW.length ≤ 2 ^ (scale + 1) *
        (Nat.clog 2 (C * PCP.threeSATSize
          (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale := by
      simpa [innerW] using hroute
    have href := embeddedTupleFold_grid_coefficientPoint_reflect
      C scale source innerW outerW beta mm jj i hroot hroute'
    dsimp only at href
    have hdim : List.replicate mm false ++ [false, false] =
        List.replicate (mm + 2) false := by
      rw [List.replicate_add]
      rfl
    simp only [tuple, apPrimeEmbeddedTupleProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      hgraph, List.length_replicate, hdim]
    exact href
  have hcube : frontierSourceCubeDimension C scale source = mm * e := by
    simp only [frontierSourceCubeDimension, frontierCubeDimension, frontierSourceMM,
      frontierSourceE, frontierTotalSourceSize_eq_decode]
    rw [← hmm, ← he]
  have he12 : 12 ≤ innerW.length := by
    simp only [innerW, List.length_ofFn]
    by_contra hn
    have hb : e ≤ 11 := by omega
    have hp := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hb
    norm_num at hp
    omega
  have hrowFn : (fun i : Fin (mm + 1) =>
      AdjoinRoot.mk (modulus outerW) (decode (List.ofFn (y i)))) =
      (fun i => iota ((coefficientPointEquiv fieldBits).symm jj i.castSucc)) := by
    funext i
    exact hrowValue i
  have hfirst : activeVertexSearch (mm * e)
      (fun v i => iota
        (homogeneousExtendedEncode (modulus innerW) mm e v i))
      (fun i => AdjoinRoot.mk (modulus outerW) (decode (List.ofFn (y i)))) =
    activeVertexSearch (mm * e)
      (fun v i => homogeneousExtendedEncode (modulus innerW) mm e v i)
      (fun i => (coefficientPointEquiv fieldBits).symm jj i.castSucc) := by
    rw [hrowFn]
    exact activeVertexSearch_homogeneous_lift mm e
      (modulus innerW) (AdjoinRoot (modulus innerW))
      (AdjoinRoot (modulus outerW)) (RingHom.id _) iota
      (fun i => (coefficientPointEquiv fieldBits).symm jj i.castSucc)
  have hEmb :
      (fun v i => iota
        (homogeneousExtendedEncode (modulus innerW) mm e v i)) =
      (fun v i => AdjoinRoot.liftAlgHom (modulus innerW)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
        (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot
        (homogeneousExtendedEncode (modulus innerW) mm e v i)) := by
    rfl
  rw [hEmb] at hfirst
  have hd : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
    rw [sourceEProgram_length, sourceSizeRuler_length, ← hmm, ← he]
  have hc := encodedPrimitiveModulusSourceInput_covers C scale e source hroute
  simp only [encodedPrimitiveModulusSourceInput, UniqueGames.DKKMS.wirePairSuffix_wirePair] at hc
  have hrank := frontierSourceTHWordAtRank_eq_query C scale u source j.val
    (hd.symm ▸ hepos) hupos (hd.symm ▸ hc)
  change AdjoinRoot.mk (modulus outerW) (decode
    (bif frontier then frontierSourceTHWordAtRank C scale u source j.val
     else sourceTHWordProgram C scale u (wirePair source tuple))) = _
  change frontierSourceTHWordAtRank C scale u source j.val =
    frontierSourceTHWord C scale u source tuple at hrank
  rw [hrank]
  have hprogram : frontierSourceTHWord C scale u source tuple =
      sourceTHWordProgram C scale u (wirePair source tuple) := by
    have hframe : ∃ hit metadata cube layer,
        graphSourceSearchProgram C scale u (wirePair source tuple) =
          wirePair (wirePair [hit] metadata) (wirePair cube layer) := by
      rw [hpacketSource, hfirst]
      split <;> exact ⟨_, _, _, _, rfl⟩
    obtain ⟨hit, metadata, cube, layer, hframe⟩ := hframe
    exact frontierSourceTHWord_eq_legacy_of_packet C scale u source tuple
      (hd.symm ▸ hepos) hupos (hd.symm ▸ hc) hit metadata cube layer hframe
  have hselect : (bif frontier then frontierSourceTHWord C scale u source tuple
      else sourceTHWordProgram C scale u (wirePair source tuple)) =
        frontierSourceTHWord C scale u source tuple := by
    rw [← hprogram]
    cases frontier <;> rfl
  rw [hselect]
  cases hhit : activeVertexSearch (mm * e)
      (fun v i => homogeneousExtendedEncode (modulus innerW) mm e v i)
      (fun i => (coefficientPointEquiv fieldBits).symm jj i.castSucc) with
  | none =>
        have hgeometry := frontierSourceGraphGeometry_eq_legacy C scale u source tuple
          (hd.symm ▸ hepos) hupos (hd.symm ▸ hc)
        dsimp only at hgeometry
        simp only [hinput, wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hgeometry
        have hsearch := frontierSourceGraphSearchProgram_eq_legacy C scale u source tuple
          (hd.symm ▸ hepos) hupos (hd.symm ▸ hc)
        change frontierSourceGraphSearch C scale source tuple
          (frontierSourceGraphGeometry C scale u source).1
          (frontierSourceGraphGeometry C scale u source).2.1
          (frontierSourceGraphGeometry C scale u source).2.2 = _ at hsearch
        rw [hgeometry, hpacketSource, hfirst, hhit] at hsearch
        unfold frontierSourceTHWord
        rw [hgeometry]
        dsimp only
        rw [frontierGraphTheoremOuterWord_reflect _ _ _ _ _ _ _ hroot, hsearch]
        dsimp only
        have hmiss (address : List Bool) :=
          frontierGraphTheoremColorWord_miss C scale source innerW [true] address he12
            (by simpa [innerW] using hcolor)
        erw [hmiss]
        simp only [colorAPPrimeSourceTable, RingHom.id_apply]
        rw [hhit]
        rfl
  | some v =>
      have hactive := activeVertexSearch_some_active (mm * e)
        (fun v i => homogeneousExtendedEncode (modulus innerW) mm e v i)
        (fun i => (coefficientPointEquiv fieldBits).symm jj i.castSucc) v hhit
      let i0 : Fin (5 * (mm * e)) := ⟨v.2.val, hactive⟩
      have hk : frontierSourceCubeDimension C scale source =
          mm * e := hcube
      have hcapW : 2049 ≤ 2 ^ innerW.length := by
        simpa [innerW] using hcolor
      let ix : Fin (5 * frontierSourceCubeDimension C scale source) :=
        ⟨v.2.val, by rw [hk]; exact hactive⟩
      let w : Fin (frontierSourceCubeDimension C scale source) → Bool :=
        fun t => v.1 ⟨t.val, by rw [← hk]; exact t.isLt⟩
      have hw : List.ofFn w = List.ofFn v.1 := by
        apply List.ext_getElem
        · simp only [List.length_ofFn, hk]
        · intro t ht1 ht2
          simp [w]
      simp only [colorAPPrimeSourceTable, RingHom.id_apply] at ⊢
      rw [hhit]
      have htransport {α : Type} [PCP.BenSassonSudan.LayoutLiteral α]
          (formula : List (List α))
          (hcap' : PCP.BenSassonSudan.layoutBudget formula ≤ 2 ^ (mm * e)) :
          ∀ (k : ℕ) (heq : k = mm * e)
            (hcapk : PCP.BenSassonSudan.layoutBudget formula ≤ 2 ^ k)
            (ix : Fin (5 * k)) (w : Fin k → Bool),
            letI : NeZero k := ⟨by
              rw [heq]
              exact Nat.mul_ne_zero (NeZero.ne mm) (Nat.ne_of_gt hepos)⟩
            ruleTheoremColor
              (PCP.BenSassonSudan.cnfExactDepthRule formula k hcapk) ix (reverseWord w) =
              ruleTheoremColor
                (PCP.BenSassonSudan.cnfExactDepthRule formula (mm * e) hcap')
                (Fin.cast (congrArg (5 * ·) heq) ix)
                (reverseWord (fun t : Fin (mm * e) =>
                  w (Fin.cast heq.symm t))) := by
        intro k heq hcapk ix w
        cases heq
        rfl
      have : NeZero (frontierSourceCubeDimension C scale source) :=
        ⟨hk.symm ▸ NeZero.ne (mm * e)⟩
      have hi : Fin.cast (congrArg (5 * ·) hk) ix = i0 := by
        apply Fin.ext
        rfl
      have hwf : (fun t : Fin (mm * e) => w (Fin.cast hk.symm t)) = v.1 := by
        funext t
        rfl
      have hgeometry := frontierSourceGraphGeometry_eq_legacy C scale u source tuple
        (hd.symm ▸ hepos) hupos (hd.symm ▸ hc)
      dsimp only at hgeometry
      simp only [hinput, wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hgeometry
      have hsearch := frontierSourceGraphSearchProgram_eq_legacy C scale u source tuple
        (hd.symm ▸ hepos) hupos (hd.symm ▸ hc)
      change frontierSourceGraphSearch C scale source tuple
        (frontierSourceGraphGeometry C scale u source).1
        (frontierSourceGraphGeometry C scale u source).2.1
        (frontierSourceGraphGeometry C scale u source).2.2 = _ at hsearch
      rw [hgeometry, hpacketSource, hfirst, hhit] at hsearch
      unfold frontierSourceTHWord
      rw [hgeometry]
      dsimp only
      rw [frontierGraphTheoremOuterWord_reflect _ _ _ _ _ _ _ hroot, hsearch]
      dsimp only
      let φ : PCP.SizedThreeSAT
          (PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) :=
        ⟨PCP.DHK.EncodedThreeSAT.decode source, rfl⟩
      have hform : frontierLayoutCNF source = threeSATToFrontierCNF φ.1 :=
        frontierLayoutCNF_eq_threeSATToFrontierCNF source
      have hcap' := (cnfLayoutBound_threeSATToFrontierCNF_le φ).trans hcapacity
      have hnative : PCP.BenSassonSudan.layoutBudget (frontierLayoutCNF source) ≤
          2 ^ (mm * e) := hform ▸ hcap'
      have hb : PCP.BenSassonSudan.layoutBudget (frontierLayoutCNF source) ≤
          2 ^ frontierSourceCubeDimension C scale source := hcube ▸ hnative
      have href := frontierGraphHit_theoremColor C scale source innerW
        rfl hb he12 hcapW ix w
      simp only [hw, ix] at href
      refine (congrArg iota href).trans ?_
      change iota ((colorPsiCanonicalCA innerW hcapW (modulus_monic innerW)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))).emb₁ _) = _
      have hRuleEq := htransport _ hnative _ hk hb ix w
      simp only [hi, hwf] at hRuleEq
      rw [hRuleEq]
      apply congrArg (fun color => iota ((colorPsiCanonicalCA innerW hcapW
        (modulus_monic innerW)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))).emb₁ color))
      change ruleTheoremColor (PCP.BenSassonSudan.cnfExactDepthRule
        (frontierLayoutCNF source) (mm * e) hnative) i0 (reverseWord v.1) =
        ruleTheoremColor (PCP.BenSassonSudan.cnfExactDepthRule
          (threeSATToFrontierCNF φ.1) (mm * e) hcap')
          ((ZMod.finEquiv (5 * (mm * e))).symm (i0.val : ZMod (5 * (mm * e))))
          (reverseWord v.1)
      rw [zmod_finEquiv_symm_natCast]
      have hcongr (p q : Cslib.Logic.PL.CNF ℕ) (hpq : p = q)
          (hp : PCP.BenSassonSudan.layoutBudget p ≤ 2 ^ (mm * e))
          (hq : PCP.BenSassonSudan.layoutBudget q ≤ 2 ^ (mm * e)) :
          ruleTheoremColor (PCP.BenSassonSudan.cnfExactDepthRule p (mm * e) hp) i0
            (reverseWord v.1) =
          ruleTheoremColor (PCP.BenSassonSudan.cnfExactDepthRule q (mm * e) hq) i0
            (reverseWord v.1) := by
        subst q
        rfl
      exact hcongr _ _ hform hnative hcap'

end
end PCP.HarshaSudan
