import PCP.HarshaSudan.Encoded.APPrimeSource.Query
import PCP.HarshaSudan.Encoded.MIP.FrontierVarietyMatrix
import PCP.HarshaSudan.Encoded.MIP.TailRank
import PCP.HarshaSudan.Encoded.VerifierSource.SelectedControl
import PCP.HarshaSudan.Encoded.APPrime.SelectedPsi

/-!
# The node matrix of the variety question

`sourceMIPMatrixProgram` writes the matrix of node values that keys the third (variety) question,
one fixed-width row per source query.  It is in `FP`, and `sourceMIPMatrixProgram_selected_x`
identifies its rows with the query points of the gap polynomial-constraint-satisfaction instance
at the constraint selected by the random tape.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan Polynomial UniqueGames.DKKMS


/-- The width of one row of the matrix: `mm + 3` field words of the outer field. -/
def sourceMIPMatrixRowWidth (C scale u : ℕ) (source : List Bool) : ℕ :=
  let graph := graphSourceSearchInput C scale u (wirePair source [])
  let geometry := wirePairPrefix (wirePairPrefix graph)
  let outer := wirePairPrefix geometry
  let mm := wirePairSuffix (wirePairSuffix (wirePairSuffix geometry))
  (mm.length + 3) * outer.length

/-- The unary word of `mm` stored in the search input `graphSourceSearchInput`. -/
def sourceMIPMatrixMMWord (C scale u : ℕ) (source : List Bool) : List Bool :=
  wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairPrefix (wirePairPrefix
    (graphSourceSearchInput C scale u (wirePair source []))))))


/-- One step of the matrix scan. The state is `wirePair input (wirePair cursor output)`, with `input =
wirePair source tape` and a unary row cursor; the step appends the normalized query point number
`|cursor|` at the constraint index given by the tail rank of the tape
(`sourceMIPTailRankProgram`). -/
noncomputable def sourceMIPMatrixStep (C scale u : ℕ) (state : List Bool) : List Bool :=
  let input := wirePairPrefix state
  let source := wirePairPrefix input
  let cursor := wirePairPrefix (wirePairSuffix state)
  let output := wirePairSuffix (wirePairSuffix state)
  let c := sourceMIPTailRankProgram C scale u input
  let query := sourceGapPCSQueryProgram C scale u
    (wirePair source (wirePair c (List.replicate cursor.length false)))
  let row := sourceMIPMatrixNormalize (sourceMIPMatrixRowWidth C scale u source) query
  wirePair input (wirePair (cursor ++ [true]) (output ++ row))

/-- The full matrix: every source query point row, at the one constraint index selected by the
random tape, each normalized to `sourceMIPMatrixRowWidth`. -/
noncomputable def sourceMIPMatrixProgram (C scale u : ℕ) (input : List Bool) : List Bool :=
  let source := wirePairPrefix input
  let fuel := sourceHSQueryRuler C scale source
  let final := (sourceMIPMatrixStep C scale u)^[fuel.length]
    (wirePair input (wirePair [] []))
  wirePairSuffix (wirePairSuffix final)

attribute [local irreducible] graphSourceSearchInput sourceHSQueryRuler
  sourceGapPCSQueryProgram sourceMIPTailRankProgram

theorem sourceMIPMatrixIter_value (C scale u n : ℕ) (input : List Bool) :
    let source := wirePairPrefix input
    let c := sourceMIPTailRankProgram C scale u input
    let width := sourceMIPMatrixRowWidth C scale u source
    let row := fun j : ℕ => sourceMIPMatrixNormalize width
      (sourceGapPCSQueryProgram C scale u
        (wirePair source (wirePair c (List.replicate j false))))
    (sourceMIPMatrixStep C scale u)^[n] (wirePair input (wirePair [] [])) =
      wirePair input (wirePair (List.replicate n true) ((List.range n).map row).flatten) := by
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [sourceMIPMatrixStep, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
        List.range_succ, List.map_append, List.flatten_append,
        List.map_singleton, List.flatten_singleton,
        List.replicate_succ', List.length_replicate]

theorem sourceMIPMatrixProgram_length (C scale u : ℕ) (input : List Bool) :
    (sourceMIPMatrixProgram C scale u input).length =
      (sourceHSQueryRuler C scale (wirePairPrefix input)).length *
        sourceMIPMatrixRowWidth C scale u (wirePairPrefix input) := by
  simp only [sourceMIPMatrixProgram, sourceMIPMatrixIter_value, wirePairSuffix_wirePair,
    List.length_flatten, List.map_map]
  simp [Function.comp_def, sourceMIPMatrixNormalize_length]

theorem frontierMIPMatrix_eq_legacy (C scale u : ℕ) (source tape : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    frontierMIPMatrix C scale u source tape = sourceMIPMatrixProgram C scale u (wirePair source tape) := by
  obtain ⟨hg, _, _, _, _⟩ := frontierQuerySourceGeometry_eq_legacy C scale u source he hu hc
  have hw : sourceMIPMatrixRowWidth C scale u source =
      (frontierSourceModuli C scale u source).1.length *
        (frontierSourceMM C scale (frontierTotalSourceSize source) + 3) := by
    simp only [sourceMIPMatrixRowWidth, hg, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      List.length_replicate, Nat.mul_comm]
  have hcount : (frontierHSControl C scale source).2.2 =
      (sourceHSQueryRuler C scale source).length := by
    simp only [frontierHSControl_eq_legacy C scale source hc, sourceHSControlProgram, wirePairSuffix_wirePair]
  have hrankEq (s t : List Bool) := frontierSourceMIPTailRank_eq_program C scale u s t
  simp only [sourceMIPMatrixProgram, sourceMIPMatrixIter_value, wirePairSuffix_wirePair]
  simp only [frontierMIPMatrix, wirePairPrefix_wirePair, hcount, hw, ← hrankEq]
  congr 1
  apply List.map_congr_left
  intro i _
  congr 1
  simpa only [List.length_replicate] using
    frontierSourceGapPCSQuery_eq_legacy C scale u source
    (List.replicate (frontierSourceMIPTailRank C scale u source tape) true)
    (List.replicate i false) he hu hc

theorem sourceMIPMatrixProgram_row (C scale u : ℕ) (input : List Bool)
    (j : Fin (sourceHSQueryRuler C scale (wirePairPrefix input)).length) :
    frontierFieldSlot (sourceMIPMatrixRowWidth C scale u (wirePairPrefix input))
      (sourceMIPMatrixProgram C scale u input) j.val =
      sourceMIPMatrixNormalize (sourceMIPMatrixRowWidth C scale u (wirePairPrefix input))
        (sourceGapPCSQueryProgram C scale u
          (wirePair (wirePairPrefix input)
            (wirePair (sourceMIPTailRankProgram C scale u input)
              (List.replicate j.val false)))) := by
  simp only [sourceMIPMatrixProgram, sourceMIPMatrixIter_value, wirePairSuffix_wirePair]
  let width := sourceMIPMatrixRowWidth C scale u (wirePairPrefix input)
  let row : ℕ → List Bool := fun a => sourceMIPMatrixNormalize width
    (sourceGapPCSQueryProgram C scale u
      (wirePair (wirePairPrefix input)
        (wirePair (sourceMIPTailRankProgram C scale u input)
          (List.replicate a false))))
  let bs := (List.range (sourceHSQueryRuler C scale (wirePairPrefix input)).length).map row
  have hw : ∀ b ∈ bs, b.length = width := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨a, _, rfl⟩
    exact sourceMIPMatrixNormalize_length _ _
  have hj : j.val < bs.length := by simp [bs]
  have hblock := take_drop_flatten_of_length width bs hw j.val hj
  simp only [bs, List.getElem_map, List.getElem_range] at hblock
  simpa only [frontierFieldSlot, Nat.mul_comm] using hblock

theorem sourceMIPUpdateQueryProgram_length (C scale u : ℕ)
    (source rank coordinate gridIndex : List Bool)
    (hmmFalse : sourceMIPMatrixMMWord C scale u source =
      List.replicate (sourceMIPMatrixMMWord C scale u source).length false) :
    (sourceUpdateQueryProgram C scale u
      (wirePair source (wirePair rank (wirePair coordinate gridIndex)))).length =
      sourceMIPMatrixRowWidth C scale u source := by
  let graph := graphSourceSearchInput C scale u (wirePair source [])
  let geometry := wirePairPrefix (wirePairPrefix graph)
  let outer := wirePairPrefix geometry
  let rest := wirePairSuffix geometry
  let beta := wirePairPrefix rest
  let inner := wirePairPrefix (wirePairSuffix rest)
  let mmW := wirePairSuffix (wirePairSuffix rest)
  simp only [sourceUpdateQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  have hm : mmW = List.replicate mmW.length false := hmmFalse
  rw [show mmW ++ [false, false] = List.replicate (mmW.length + 2) false by
    rw [hm, List.replicate_add]; simp]
  erw [selectedUpdatePointProgram_length]
  simp [sourceMIPMatrixRowWidth, graph, geometry, rest, mmW]

theorem sourceMIPMatrixByIndex_length (C scale u : ℕ)
    (slot source rank : List Bool) (mm e : ℕ)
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
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm) :
    (sourceMatrixByIndexProgram C scale u
      (wirePair slot (wirePair source rank))).length = (mm + 3) * (e * u) := by
  simp only [sourceMatrixByIndexProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  have hm (i : Fin 6) := sourceMatrixQueryProgram_length C scale u i
    source rank mm e hmm he hepos hupos hroute hQ hpad
  exact hm _

theorem sourceMIPGapPCSQueryProgram_length (C scale u : ℕ)
    (source rank index : List Bool) (mm e : ℕ)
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
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm) :
    (sourceGapPCSQueryProgram C scale u
      (wirePair source (wirePair rank index))).length =
        sourceMIPMatrixRowWidth C scale u source := by
  obtain ⟨inner, outer, _, _, _, _, hgraph⟩ :=
    graphSourceSearchInput_reflect C scale u source [] mm e
      hmm he hepos hupos hroute hQ hpad
  have hwidth : sourceMIPMatrixRowWidth C scale u source =
      (mm + 3) * (e * u) := by
    simp [sourceMIPMatrixRowWidth, hgraph]
  have hmmFalse : sourceMIPMatrixMMWord C scale u source =
      List.replicate (sourceMIPMatrixMMWord C scale u source).length false := by
    simp [sourceMIPMatrixMMWord, hgraph]
  have hnode (j : List Bool) :
      (sourceNodeQueryProgram C scale u
        (wirePair source (wirePair rank j))).length =
        sourceMIPMatrixRowWidth C scale u source := by
    rw [hwidth]
    exact sourceNodeQueryProgram_length C scale u source rank j mm e
      hmm he hepos hupos hroute hQ hpad
  have hmatrix (slot : List Bool) :
      (sourceMatrixByIndexProgram C scale u
        (wirePair slot (wirePair source rank))).length =
        sourceMIPMatrixRowWidth C scale u source := by
    rw [hwidth]
    exact sourceMIPMatrixByIndex_length C scale u slot source rank mm e
      hmm he hepos hupos hroute hQ hpad
  have hupdate (j l : List Bool) :
      (sourceUpdateQueryProgram C scale u
        (wirePair source (wirePair rank (wirePair j l)))).length =
        sourceMIPMatrixRowWidth C scale u source := by
    exact sourceMIPUpdateQueryProgram_length C scale u
      source rank j l hmmFalse
  simp only [sourceGapPCSQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  split
  · exact hnode _
  · split
    · exact hmatrix _
    · split
      · exact hupdate _ _
      · exact hnode _

theorem sourceMIPMatrixProgram_row_exact (C scale u : ℕ)
    (source tape : List Bool) (mm e : ℕ)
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
    (j : Fin (sourceHSQueryRuler C scale source).length) :
    frontierFieldSlot (sourceMIPMatrixRowWidth C scale u source)
      (sourceMIPMatrixProgram C scale u (wirePair source tape)) j.val =
      sourceGapPCSQueryProgram C scale u
        (wirePair source (wirePair
          (sourceMIPTailRankProgram C scale u (wirePair source tape))
          (List.replicate j.val false))) := by
  have h := sourceMIPMatrixProgram_row C scale u (wirePair source tape)
    (show Fin (sourceHSQueryRuler C scale (wirePairPrefix (wirePair source tape))).length
      from ⟨j.val, by simp only [wirePairPrefix_wirePair]; exact j.isLt⟩)
  simp only [wirePairPrefix_wirePair] at h
  rw [h]
  exact sourceMIPMatrixNormalize_eq_of_length _ _
    (sourceMIPGapPCSQueryProgram_length C scale u source
      (sourceMIPTailRankProgram C scale u (UniqueGames.DKKMS.wirePair source tape))
      (List.replicate j.val false) mm e
      hmm he hepos hupos hroute hQ hpad)

theorem sourceMIPQueryRuler_length (C scale : ℕ)
    (source : List Bool) (mm e : ℕ)
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale) :
    (sourceHSQueryRuler C scale source).length =
      gapPCSQueryCount (mm + 2) (2 ^ e) := by
  have he' : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
    rw [sourceEProgram_length, sourceSizeRuler_length, ← hmm]
    exact he.symm
  have hh := sourceHSInnerCardRuler_replicate C scale source
    (by rw [he']; exact hroute)
  simp [sourceHSQueryRuler, sourceMMProgram_length,
    sourceSizeRuler_length, ← hmm, hh]
  rw [he']

end BinaryPolynomial
end
end PCP.HarshaSudan

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan Polynomial UniqueGames.DKKMS

/-- The rows of `sourceMIPMatrixProgram` are the query points of the variety question. Under the
parameter hypotheses, there are irreducible inner and outer moduli (of degrees `e` and `e * u`)
whose words are the ones stored in `graphSourceSearchInput`, and for which the searched `beta` is a
root of the inner modulus in the outer field, such that the following holds: for every colour
problem data `TH`, `tag`, `CA`, `L`, every random tape `R`, every query `j` and every coordinate
`row`, coordinate `row` of row `j` of the matrix decodes to `(J.x (pointIndex x) j) row`. Here
`J = colorPsiGapPCSInstance …` is the gap instance built from these fields and `x` is the tail of
the second plane vector sampled by `R`. -/
theorem sourceMIPMatrixProgram_selected_x (C scale u : ℕ)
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
    (hscale : 2 ≤ scale)
    (hmmLe : mm ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (heUpper : e ≤ scale * Nat.clog 2 (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))) + 1) :
    ∃ inner : Fin e → Bool, ∃ outer : Fin (e * u) → Bool,
      ∃ hirr : Irreducible (modulus (List.ofFn inner)),
      ∃ horr : Irreducible (modulus (List.ofFn outer)),
      let innerW := List.ofFn inner
      let outerW := List.ofFn outer
      let beta := rootSearchProgram
        (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
      ∃ (_ : graphSourceSearchInput C scale u (wirePair source []) =
        wirePair (wirePair (wirePair outerW
          (wirePair beta (wirePair innerW (List.replicate mm false))))
          (wirePair [] (List.replicate (5 * (mm * e)) false)))
          (graphSourceFuelProgram C source)),
      letI : Fact (Irreducible (modulus innerW)) := ⟨hirr⟩
      letI : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
      letI : Fintype (AdjoinRoot (modulus innerW)) :=
        Module.fintypeOfFintype
          (AdjoinRoot.powerBasis (modulus_monic innerW).ne_zero).basis
      letI : Fintype (AdjoinRoot (modulus outerW)) :=
        Module.fintypeOfFintype
          (AdjoinRoot.powerBasis (modulus_monic outerW).ne_zero).basis
      letI : DecidableEq (AdjoinRoot (modulus innerW)) := Classical.decEq _
      letI : DecidableEq (AdjoinRoot (modulus outerW)) := Classical.decEq _
      ∃ hroot : Polynomial.aeval
        (AdjoinRoot.mk (modulus outerW) (decode beta)) (modulus innerW) = 0,
      ∃ hinnerCard : Fintype.card (AdjoinRoot (modulus innerW)) = 2 ^ e,
      ∃ houterCard : Fintype.card (AdjoinRoot (modulus outerW)) = 2 ^ (e * u),
      let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
        (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
      let enum := canonicalPrimeGridEnum iota innerW.length
        (quotientCoeffEquiv (modulus innerW) innerW.length
          (modulus_monic innerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW)))
        (by simpa [innerW] using hinnerCard)
      let pointIndex := selectedPointEquiv
        (quotientCoeffEquiv (modulus outerW) outerW.length
          (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)))
        (by simpa [outerW] using houterCard)
      ∀ {P : DeBruijnColorProblem}
        (TH : (Fin (mm + 1) → AdjoinRoot (modulus innerW)) →
          AdjoinRoot (modulus innerW))
        (tag : Fin 4 → AdjoinRoot (modulus innerW))
        (CA : ColorArithmetization P (AdjoinRoot (modulus innerW)))
        (L : ℕ)
        (R : RandTape ((e * u) * (3 * (mm + 3) + 2 + scale)))
        (j : Fin (gapPCSQueryCount (mm + 2) (gridOf iota).card))
        (row : Fin (mm + 3)),
        let Rt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
          fun i => R ⟨i.val, by simpa [outerW] using i.isLt⟩
        let omega := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
          (mm + 3) scale (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Rt
        let x : Fin (mm + 2) → AdjoinRoot (modulus outerW) :=
          fun i => omega.1.1.2.1 i.succ
        let fs : Fin (mm + 4) → AdjoinRoot (modulus outerW) :=
          fun i => (AdjoinRoot.mk (modulus outerW) (decode beta)) ^ (i.val + 1)
        let J := colorPsiGapPCSInstance innerW outerW beta iota
          (colorAPPrimeInstance TH tag CA (AdjoinRoot.root (modulus innerW)) L)
          fs pointIndex enum
        AdjoinRoot.mk (modulus outerW) (decode (frontierFieldSlot outerW.length
          (frontierFieldSlot (sourceMIPMatrixRowWidth C scale u source)
            (sourceMIPMatrixProgram C scale u (UniqueGames.DKKMS.wirePair source (List.ofFn R))) j.val)
          row.val)) = (J.x (pointIndex x) j) row := by
  classical
  obtain ⟨inner, outer, hirr, horr, hgraph, hroot, hinnerCard, houterCard,
      hquery⟩ := sourceGapPCSQueryProgram_reflect C scale u source mm e
        hmm he hepos hupos hroute hQ hpad
  refine ⟨inner, outer, hirr, horr, hgraph, hroot, hinnerCard,
    houterCard, ?_⟩
  dsimp only at hquery ⊢
  intro P TH tag CA L R j row
  let innerW := List.ofFn inner
  let outerW := List.ofFn outer
  let beta := rootSearchProgram
    (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
  let : Fact (Irreducible (modulus innerW)) := ⟨hirr⟩
  let : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
  let : Fintype (AdjoinRoot (modulus innerW)) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis (modulus_monic innerW).ne_zero).basis
  let : Fintype (AdjoinRoot (modulus outerW)) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis (modulus_monic outerW).ne_zero).basis
  let : DecidableEq (AdjoinRoot (modulus innerW)) := Classical.decEq _
  let : DecidableEq (AdjoinRoot (modulus outerW)) := Classical.decEq _
  let outerBits := quotientCoeffEquiv (modulus outerW) outerW.length
    (modulus_monic outerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
  let Rt : RandTape (outerW.length * (3 * (mm + 3) + 2 + scale)) :=
    fun i => R ⟨i.val, by simpa [outerW] using i.isLt⟩
  let omega := fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
    (mm + 3) scale (modulus_monic outerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)) Rt
  let x : Fin (mm + 2) → AdjoinRoot (modulus outerW) :=
    fun i => omega.1.1.2.1 i.succ
  have hgridCard : (gridOf (AdjoinRoot.liftAlgHom (modulus innerW)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
      (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom).card =
      2 ^ e := by
    rw [card_gridOf]
    exact hinnerCard
  have hfuel := sourceMIPQueryRuler_length C scale source mm e
    hmm he hroute
  rw [← hgridCard] at hfuel
  let jPhysical : Fin (sourceHSQueryRuler C scale source).length :=
    Fin.cast hfuel.symm j
  have hrow := sourceMIPMatrixProgram_row_exact C scale u source
    (List.ofFn R) mm e hmm he hepos hupos hroute hQ hpad jPhysical
  have heSrc : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
    rw [sourceEProgram_length, sourceSizeRuler_length]
    rw [← hmm, ← he]
  have hmmSrc : (sourceMMProgram C scale (sourceSizeRuler source)).length = mm := by
    rw [sourceMMProgram_length, sourceSizeRuler_length, ← hmm]
  have hcard : Fintype.card (AdjoinRoot (modulus outerW)) = 2 ^ (e * u) :=
    houterCard
  have hlen : outerW.length = e * u := by simp only [outerW, List.length_ofFn]
  let fieldBits : (Fin (e * u) → Bool) ≃ AdjoinRoot (modulus outerW) :=
    Eq.mp (congrArg
      (fun n => (Fin n → Bool) ≃ AdjoinRoot (modulus outerW)) hlen) outerBits
  have hrank := sourceMIPTailRankProgram_reflect C scale u mm e source
    hscale (by omega) hmmSrc heSrc hmmLe hpad heUpper R fieldBits hcard
  let y : Fin (mm + 2) → AdjoinRoot (modulus outerW) :=
    fun i => fieldBits (mipTapeSlots (e * u)
      (3 * (mm + 3) + 2 + scale) R ⟨mm + 4 + i.val, by omega⟩)
  have slot_cast {a b k : ℕ} (h : a = b)
      (bits : (Fin a → Bool) ≃ AdjoinRoot (modulus outerW))
      (tape : RandTape (b * k)) (s : Fin k) :
      (Eq.mp (congrArg
        (fun n => (Fin n → Bool) ≃ AdjoinRoot (modulus outerW)) h) bits)
        (mipTapeSlots b k tape s) =
      bits (mipTapeSlots a k
        (fun i => tape ⟨i.val, by simpa [h] using i.isLt⟩) s) := by
    cases h
    rfl
  have htailSlot (i : Fin (mm + 2)) :
      mm + 4 + i.val < 3 * (mm + 3) + 2 + scale := by
    have hi := i.isLt
    omega
  have hslot (i : Fin (mm + 2)) :
      let s : Fin (3 * (mm + 3) + 2 + scale) :=
        ⟨mm + 4 + i.val, htailSlot i⟩
      fieldBits (mipTapeSlots (e * u) _ R s) =
        outerBits (mipTapeSlots outerW.length _ Rt s) := by
    dsimp only
    exact slot_cast hlen outerBits R
      ⟨mm + 4 + i.val, htailSlot i⟩
  have hyTape : y = x := by
    funext i
    have hb := fullMIPCoordinateEquiv_bTail
      (AdjoinRoot (modulus outerW)) outerW.length mm scale outerBits Rt i
    change y i =
      (fullMIPCoordinateEquiv (AdjoinRoot (modulus outerW))
        (mm + 3) scale
        ((Equiv.arrowCongr (Equiv.refl
          (Fin (3 * (mm + 3) + 2 + scale))) outerBits)
          (mipTapeSlots outerW.length
            (3 * (mm + 3) + 2 + scale) Rt))).1.1.2.1 i.succ
    exact (hslot i).trans hb.symm
  let pointIndex : (Fin (mm + 2) → AdjoinRoot (modulus outerW)) ≃
      Fin (Fintype.card (AdjoinRoot (modulus outerW)) ^ (mm + 2)) :=
    selectedPointEquiv outerBits (by simpa [outerW] using houterCard)
  have point_cast {a b m : ℕ} (h : a = b)
      (bits : (Fin a → Bool) ≃ AdjoinRoot (modulus outerW))
      (hc : Fintype.card (AdjoinRoot (modulus outerW)) = 2 ^ b)
      (v : Fin m → AdjoinRoot (modulus outerW)) :
      selectedPointEquiv
        (Eq.mp (congrArg
          (fun n => (Fin n → Bool) ≃ AdjoinRoot (modulus outerW)) h) bits)
        hc v =
      selectedPointEquiv bits (by simpa [h] using hc) v := by
    cases h
    rfl
  have hindex : selectedPointEquiv fieldBits hcard y = pointIndex x := by
    change selectedPointEquiv
      (Eq.mp (congrArg
        (fun n => (Fin n → Bool) ≃ AdjoinRoot (modulus outerW)) hlen) outerBits)
      hcard y = pointIndex x
    rw [point_cast hlen outerBits hcard y, hyTape]
  rw [hindex] at hrank
  rw [hrank] at hrow
  simp only [jPhysical, Fin.val_cast] at hrow
  let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
    (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
  let a := (queryIdxEquiv (mm + 2) (gridOf iota).card).symm j
  have hq := hquery TH tag CA L (pointIndex x) a row
  have hidx : (queryIdxEquiv (mm + 2) (gridOf iota).card a).val =
      j.val := by simp [a]
  rw [hidx] at hq
  rw [← hrow] at hq
  exact hq

end BinaryPolynomial
end
end PCP.HarshaSudan
