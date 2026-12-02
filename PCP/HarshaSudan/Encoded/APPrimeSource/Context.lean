import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierContext
import PCP.HarshaSudan.Encoded.MIP.TapeSlot
import PCP.HarshaSudan.Encoded.APPrimeSource.Acceptance
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierContextDecision
import PCP.HarshaSudan.Encoded.APPrime.WeightedScanSelected

/-!
# The source-selected GapPCS constraint through a precomputed context

`sourceGapPCSConstraintProgram` evaluates the GapPCS constraints of the Harsha–Sudan verifier
(the first evolution rule, the amplified evolution rules and the terminal zero rule) from the
encoded 3SAT source, a unary point rank and the packed prover answers. This file factors it for
the first Arora–Sudan answer compression: `sourceGapPCSContextProgram` computes a context word
from the source and point rank alone, and `gapPCSContextProgram` evaluates the constraints from
that context and the answers (`sourceGapPCSContextProgram_factor`). Both are in `FP`.

`sourceGapPCSContextProgram_length_le` bounds the context length in terms of the field,
root and dimension words derived from the source; neither the source word nor the point rank
appears in the bound.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open UniqueGames.DKKMS

/-- The context of the GapPCS constraint check, on input `wirePair source pointRank`: the outer
and inner field moduli and the root `beta`, the dimension word, the inner order word, the
selected point, and the value at that point of the source interpolation sum
(`apPrimeWeightedScanProgram`), one outer-field element. -/
noncomputable def sourceGapPCSContextProgram (C scale u : ℕ)
    (z : List Bool) : List Bool :=
  let source := wirePairPrefix z
  let pointRank := wirePairSuffix z
  let graph := graphSourceSearchInput C scale u (wirePair source [])
  let geometry := wirePairPrefix (wirePairPrefix graph)
  let outer := wirePairPrefix geometry
  let beta := wirePairPrefix (wirePairSuffix geometry)
  let inner := wirePairPrefix (wirePairSuffix (wirePairSuffix geometry))
  let mm := wirePairSuffix (wirePairSuffix (wirePairSuffix geometry))
  let cap := sourceOuterCapProgram C scale u source
  let qOuter := orderRulerProgram (UniqueGames.DKKMS.wirePair outer cap)
  let qInner := orderRulerProgram (UniqueGames.DKKMS.wirePair inner cap)
  let point := selectedPointVectorProgram
    (wirePair (wirePair outer (wirePair qOuter pointRank)) (mm ++ [false, false]))
  let that := apPrimeWeightedScanProgram C scale u z
  wirePair (wirePair outer (wirePair inner beta))
    (wirePair mm (wirePair qInner (wirePair point that)))

/-- Build the source-selected constraint packet using the Frontier modulus and weighted scans. -/
noncomputable def legacySourceGapPCSContext (C scale u : ℕ)
    (source : List Bool) (rank : ℕ) : List Bool :=
  let fields := frontierSourceGraphGeometry C scale u source
  let outer := fields.1
  let beta := fields.2.1
  let inner := fields.2.2
  let mm := frontierSourceMM C scale (frontierTotalSourceSize source)
  let cap := List.replicate (sourceOuterCapProgram C scale u source).length false
  let qOuter := orderRulerProgram (UniqueGames.DKKMS.wirePair outer cap)
  let qInner := orderRulerProgram (UniqueGames.DKKMS.wirePair inner cap)
  let point := selectedPointVectorProgram
    (wirePair (wirePair outer (wirePair qOuter (List.replicate rank true))) (List.replicate (mm + 2) false))
  wirePair (wirePair outer (wirePair inner beta))
    (wirePair (List.replicate mm false) (wirePair qInner (wirePair point (frontierWeightedScan C scale u source rank))))

theorem frontierPointVector_eq_selected (outer order : List Bool) (rank dim : ℕ) :
    frontierPointVector outer.length order.length rank dim =
      selectedPointVectorProgram (wirePair (wirePair outer (wirePair order (List.replicate rank true)))
        (List.replicate dim false)) := by
  erw [selectedPointVectorProgram_eq]
  simp only [selectedPointVectorWords_eq_flatten, frontierPointVector, List.flatMap_def,
    UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair, List.length_replicate]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [uniformPointDigitProgram_wirePair,
    List.length_replicate, frontierPointWord_eq_lowBits]
  let digit := rank / order.length ^ i % order.length
  have hlen (n : ℕ) : (frontierPointWord outer.length n).length = outer.length := by
    induction n with
    | zero => simp [frontierPointWord]
    | succ n ih =>
      simpa only [frontierPointWord, Function.iterate_succ_apply',
        frontierCandidateNextWord_length] using ih
  rw [← frontierPointWord_eq_lowBits]
  rw [padCoefficientWord_eq_take_append]
  rw [List.take_append_of_le_length (hlen digit).ge, List.take_of_length_le (hlen digit).le]

theorem frontierSourceGapPCSContext_eq_packet (C scale u : ℕ) (source : List Bool) (rank : ℕ) :
    frontierSourceGapPCSContext C scale u source rank = legacySourceGapPCSContext C scale u source rank := by
  have order (lower cap : List Bool) : orderRulerProgram (UniqueGames.DKKMS.wirePair lower cap) =
      List.replicate (if lower.isEmpty then 1 else min cap.length (2 ^ lower.length)) false := by
    exact orderRulerProgram_pair lower cap
  unfold frontierSourceGapPCSContext legacySourceGapPCSContext
  simp only [order]
  simp only [← frontierPointVector_eq_selected,
    List.length_replicate]

theorem frontierSourceGapPCSContext_eq_of_scan (C scale u : ℕ) (source : List Bool) (rank : ℕ)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hscan : frontierWeightedScan C scale u source rank =
      apPrimeWeightedScanProgram C scale u (wirePair source (List.replicate rank true))) :
    frontierSourceGapPCSContext C scale u source rank =
      sourceGapPCSContextProgram C scale u (wirePair source (List.replicate rank true)) := by
  have hmm : frontierSourceMM C scale (frontierTotalSourceSize source) =
      (sourceMMProgram C scale (sourceSizeRuler source)).length := by
    simp only [frontierSourceMM, frontierTotalSourceSize_eq_decode,
      sourceMMProgram_length, sourceSizeRuler_length]
  rw [frontierSourceGapPCSContext_eq_packet, legacySourceGapPCSContext, sourceGapPCSContextProgram]
  simp only [frontierSourceGraphGeometry_eq_legacy C scale u source [] he hu hc, hmm, hscan,
    graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair, wirePairSuffix_wirePair, sourceOuterCapProgram, List.length_replicate]
  rw [List.replicate_add]
  rfl

/-- The GapPCS constraint check evaluated from a precomputed context, on input
`wirePair context answers`: the conjunction of the first evolution residual
(`colorPsiResidualProgram`), the amplified evolution check and the terminal zero check. It reads
neither the source nor the point rank. -/
def gapPCSContextProgram (z : List Bool) : List Bool :=
  let context := wirePairPrefix z
  let answers := wirePairSuffix z
  let params := wirePairPrefix context
  let outer := wirePairPrefix params
  let work := wirePairSuffix context
  let mm := wirePairPrefix work
  let rest := wirePairSuffix work
  let qInner := wirePairPrefix rest
  let point := wirePairPrefix (wirePairSuffix rest)
  let that := wirePairSuffix (wirePairSuffix rest)
  let dim := mm ++ [false, false]
  let tag := tapeFieldSlotProgram
    (wirePair (List.replicate outer.length false) (wirePair (mm ++ [false]) point))
  let node := tapeFieldSlotProgram
    (wirePair (List.replicate outer.length false) (wirePair [false] answers))
  let slot (j : ℕ) := tapeFieldSlotProgram
    (wirePair (List.replicate outer.length false)
      (wirePair (mm ++ List.replicate (4 + j) false) answers))
  let values := wirePair that (wirePair (slot 0) (wirePair (slot 1)
    (wirePair (slot 2) (wirePair (slot 3) (wirePair (slot 4) (wirePair tag []))))))
  let first := colorPsiResidualProgram (wirePair params (wirePair values node))
  let amplified := amplificationCheckProgram
    (UniqueGames.DKKMS.wirePair (wirePair (wirePair outer (wirePair dim qInner)) (wirePair point answers)) dim)
  let terminal := queryTerminalProgram
    (UniqueGames.DKKMS.wirePair outer (UniqueGames.DKKMS.wirePair dim answers))
  [(first.headD false && amplified.headD false) && terminal.headD false]

theorem frontierGapPCSContextDecision_eq_legacy
    (outer inner beta point scan answers : List Bool) (m count : ℕ)
    [Fact (Irreducible (modulus inner))] [Fact (Irreducible (modulus outer))]
    [CharP (AdjoinRoot (modulus outer)) 2]
    (he : 12 ≤ inner.length) (hcap : 2049 ≤ 2 ^ inner.length) (ho : 0 < outer.length)
    (hroot : Polynomial.aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0) :
    let context := wirePair (wirePair outer (wirePair inner beta))
      (wirePair (List.replicate m false) (wirePair (List.replicate count false) (wirePair point scan)))
    [frontierGapPCSContextDecision context answers] = gapPCSContextProgram (wirePair context answers) := by
  let slot (j : ℕ) := (answers.drop (j * outer.length)).take outer.length
  let tag := (point.drop ((m + 1) * outer.length)).take outer.length
  let values : Fin 7 → List Bool :=
    ![scan, slot (m + 4), slot (m + 5), slot (m + 6), slot (m + 7), slot (m + 8), tag]
  have hr := frontierColorPsiResidual_eq_legacy inner outer beta (slot 1) values he hcap ho hroot
  have hv : List.ofFn values =
      [scan, slot (m + 4), slot (m + 5), slot (m + 6), slot (m + 7), slot (m + 8), tag] := by
    rfl
  rw [hv] at hr
  have ha := frontierPointAmplificationCheck_eq_legacy outer point answers (m + 2) count
  have ht := frontierTerminalCheck_eq_program outer answers (List.replicate (m + 2) false)
  simp only [List.length_replicate] at ht
  simp only [frontierGapPCSContextDecision, frontierGapPCSContextResidual, gapPCSContextProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  rw [← show List.replicate (m + 2) false = List.replicate m false ++ [false, false] by
    rw [List.replicate_add]
    rfl]
  rw [← ht]
  rw [← ha]
  simp only [tapeFieldSlotProgram_eq_wire,
        wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    List.length_append, List.length_cons, List.length_nil]
  change _ = [((colorPsiResidualProgram
    (wirePair (wirePair outer (wirePair inner beta)) (wirePair (colorEvalValues values) (slot 1)))).headD false &&
    _) && _]
  rw [← hr]
  cases frontierColorPsiResidual inner outer beta
    [scan, slot (m + 4), slot (m + 5), slot (m + 6), slot (m + 7), slot (m + 8), tag] (slot 1) <;>
    cases frontierPointAmplificationCheck outer answers point (m + 2) count <;>
    cases frontierTerminalCheck outer answers (m + 2) <;> rfl

/-- The selected Frontier packet has the same verdict under both GapPCS evaluators. -/
theorem frontierSourceGapPCSContext_native_eq_legacy (C scale u : ℕ)
    (source answers outer inner beta : List Bool) (rank : ℕ)
    [Fact (Irreducible (modulus inner))] [Fact (Irreducible (modulus outer))]
    [CharP (AdjoinRoot (modulus outer)) 2]
    (he : 12 ≤ inner.length) (hcap : 2049 ≤ 2 ^ inner.length) (ho : 0 < outer.length)
    (hsize : 2 ^ inner.length ≤ (sourceOuterCapProgram C scale u source).length)
    (hroot : Polynomial.aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (hfields : frontierSourceGraphGeometry C scale u source = (outer, beta, inner)) :
    [frontierGapPCSContextDecision (frontierSourceGapPCSContext C scale u source rank) answers] =
      gapPCSContextProgram (wirePair (frontierSourceGapPCSContext C scale u source rank) answers) := by
  rw [frontierSourceGapPCSContext_eq_packet]
  unfold legacySourceGapPCSContext
  rw [hfields]
  dsimp only
  rw [orderRulerProgram_replicate inner _ (by simpa only [List.length_replicate] using hsize)]
  exact frontierGapPCSContextDecision_eq_legacy outer inner beta _ _ answers _ _ he hcap ho hroot

attribute [local irreducible] graphSourceSearchInput sourceOuterCapProgram
  orderRulerProgram selectedPointVectorProgram apPrimeWeightedScanProgram
  tapeFieldSlotProgram colorPsiResidualProgram amplificationCheckProgram
  queryTerminalProgram

/-- The context factorization: evaluating `gapPCSContextProgram` on the context of
`(source, pointRank)` and the answers gives `sourceGapPCSConstraintProgram`, for all words. -/
theorem sourceGapPCSContextProgram_factor (C scale u : ℕ)
    (source pointRank answers : List Bool) :
    gapPCSContextProgram
      (wirePair (sourceGapPCSContextProgram C scale u (wirePair source pointRank)) answers) =
      sourceGapPCSConstraintProgram C scale u (wirePair source (wirePair pointRank answers)) := by
  simp only [sourceGapPCSContextProgram, gapPCSContextProgram,
    sourceGapPCSConstraintProgram, sourceFirstEvolutionProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, Bool.cond_false]

/-- The source interpolation value is one outer-field element: its length is at most that of the
outer modulus word, independently of the number of tuples summed. -/
theorem apPrimeWeightedScanProgram_length_le (C scale u : ℕ)
    (source pointRank : List Bool) :
    (apPrimeWeightedScanProgram C scale u (wirePair source pointRank)).length ≤
      (wirePairPrefix (wirePairPrefix (wirePairPrefix
        (graphSourceSearchInput C scale u (wirePair source []))))).length := by
  let geometry := wirePairPrefix (wirePairPrefix
    (graphSourceSearchInput C scale u (wirePair source [])))
  let inner := wirePairPrefix (wirePairSuffix (wirePairSuffix geometry))
  let mm := wirePairSuffix (wirePairSuffix (wirePairSuffix geometry))
  let fuel := apPrimeGridRulerProgram C (wirePair source (wirePair inner (mm ++ [false, false])))
  simpa only [apPrimeWeightedScanProgram, wirePairPrefix_wirePair, fuel, inner, mm, geometry] using
    (apPrimeWeightedScanIter_length C scale u (wirePair source pointRank) fuel.length)

theorem frontierWeightedScan_padded_eq_of_mk_eq (C scale u : ℕ) (source : List Bool) (rank : ℕ)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hq : let outer := (frontierSourceModuli C scale u source).1
      AdjoinRoot.mk (modulus outer) (decode (frontierWeightedScan C scale u source rank)) =
        AdjoinRoot.mk (modulus outer)
          (decode (apPrimeWeightedScanProgram C scale u (wirePair source (List.replicate rank true))))) :
    let outer := (frontierSourceModuli C scale u source).1
    padCoefficientWord outer.length (frontierWeightedScan C scale u source rank) =
      padCoefficientWord outer.length (apPrimeWeightedScanProgram C scale u (wirePair source (List.replicate rank true))) := by
  dsimp only at hq ⊢
  have hfront := frontierWeightedScan_length_le C scale u source rank
  have hlegacy := apPrimeWeightedScanProgram_length_le C scale u source (List.replicate rank true)
  have ho := congrArg Prod.fst (frontierSourceGraphGeometry_eq_legacy C scale u source [] he hu hc)
  change (frontierSourceModuli C scale u source).1 =
    wirePairPrefix (wirePairPrefix (wirePairPrefix (graphSourceSearchInput C scale u (wirePair source [])))) at ho
  rw [← ho] at hlegacy
  rw [padCoefficientWord_eq_append _ _ hfront, padCoefficientWord_eq_append _ _ hlegacy]
  exact padded_eq_of_mk_decode_eq hfront hlegacy hq

/-- Re-encode the stored interpolation value at the width of the outer field. -/
def padGapPCSContextScan (context : List Bool) : List Bool :=
  let params := wirePairPrefix context
  let work := wirePairSuffix context
  let orders := wirePairSuffix work
  let data := wirePairSuffix orders
  wirePair params (wirePair (wirePairPrefix work) (wirePair (wirePairPrefix orders)
    (wirePair (wirePairPrefix data) (padCoefficientWord (wirePairPrefix params).length (wirePairSuffix data)))))

theorem gapPCSContextProgram_pad_scan (outer inner beta mm q point scan answers : List Bool)
    (hlen : scan.length ≤ outer.length) :
    let context := wirePair (wirePair outer (wirePair inner beta)) (wirePair mm (wirePair q (wirePair point scan)))
    gapPCSContextProgram (wirePair (padGapPCSContextScan context) answers) =
      gapPCSContextProgram (wirePair context answers) := by
  have hz (n : ℕ) : decode (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, decode, bit, ih]
  have hscan : decode (padCoefficientWord outer.length scan) = decode scan := by
    rw [padCoefficientWord_eq_append _ _ hlen, decode_append, hz, mul_zero, add_zero]
  let slot (j : ℕ) := tapeFieldSlotProgram
    (wirePair (List.replicate outer.length false) (wirePair (mm ++ List.replicate (4 + j) false) answers))
  let tag := tapeFieldSlotProgram
    (wirePair (List.replicate outer.length false) (wirePair (mm ++ [false]) point))
  let node := tapeFieldSlotProgram
    (wirePair (List.replicate outer.length false) (wirePair [false] answers))
  have he := colorPsiResidualProgram_congr_decode inner outer beta node
    (![padCoefficientWord outer.length scan, slot 0, slot 1, slot 2, slot 3, slot 4, tag])
    (![scan, slot 0, slot 1, slot 2, slot 3, slot 4, tag]) (by
      intro i
      fin_cases i <;> simp [hscan])
  simp only [padGapPCSContextScan, gapPCSContextProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  simp only [colorEvalValues, slot, tag, node] at he
  erw [he]
  rfl

theorem frontierSourceGapPCSContext_padded_eq_of_mk_eq
    (C scale u : ℕ) (source : List Bool) (rank : ℕ)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hq : let outer := (frontierSourceModuli C scale u source).1
      AdjoinRoot.mk (modulus outer) (decode (frontierWeightedScan C scale u source rank)) =
        AdjoinRoot.mk (modulus outer)
          (decode (apPrimeWeightedScanProgram C scale u (wirePair source (List.replicate rank true))))) :
    padGapPCSContextScan (frontierSourceGapPCSContext C scale u source rank) =
      padGapPCSContextScan (sourceGapPCSContextProgram C scale u (wirePair source (List.replicate rank true))) := by
  have hpad := frontierWeightedScan_padded_eq_of_mk_eq C scale u source rank he hu hc hq
  have hfields := frontierSourceGraphGeometry_eq_legacy C scale u source [] he hu hc
  have ho := congrArg Prod.fst hfields
  change (frontierSourceModuli C scale u source).1 =
    wirePairPrefix (wirePairPrefix (wirePairPrefix (graphSourceSearchInput C scale u (wirePair source [])))) at ho
  rw [ho] at hpad
  have hmm : frontierSourceMM C scale (frontierTotalSourceSize source) =
      (sourceMMProgram C scale (sourceSizeRuler source)).length := by
    simp only [frontierSourceMM, frontierTotalSourceSize_eq_decode,
      sourceMMProgram_length, sourceSizeRuler_length]
  rw [frontierSourceGapPCSContext_eq_packet, legacySourceGapPCSContext, sourceGapPCSContextProgram]
  simp only [padGapPCSContextScan, hfields, hmm, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    sourceOuterCapProgram, List.length_replicate]
  simp only [graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hpad ⊢
  rw [hpad, List.replicate_add]
  rfl

theorem frontierSourceGapPCSContext_decision_eq_of_mk_eq
    (C scale u : ℕ) (source answers : List Bool) (rank : ℕ)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hq : let outer := (frontierSourceModuli C scale u source).1
      AdjoinRoot.mk (modulus outer) (decode (frontierWeightedScan C scale u source rank)) =
        AdjoinRoot.mk (modulus outer)
          (decode (apPrimeWeightedScanProgram C scale u (wirePair source (List.replicate rank true))))) :
    gapPCSContextProgram (wirePair (frontierSourceGapPCSContext C scale u source rank) answers) =
      sourceGapPCSConstraintProgram C scale u
        (wirePair source (wirePair (List.replicate rank true) answers)) := by
  have hf : gapPCSContextProgram (wirePair (padGapPCSContextScan
      (frontierSourceGapPCSContext C scale u source rank)) answers) =
        gapPCSContextProgram (wirePair (frontierSourceGapPCSContext C scale u source rank) answers) := by
    unfold frontierSourceGapPCSContext
    exact gapPCSContextProgram_pad_scan _ _ _ _ _ _ _ answers
      (frontierWeightedScan_length_le C scale u source rank)
  let legacy := sourceGapPCSContextProgram C scale u (wirePair source (List.replicate rank true))
  have hl : gapPCSContextProgram (wirePair (padGapPCSContextScan legacy) answers) =
      gapPCSContextProgram (wirePair legacy answers) := by
    simp only [legacy, sourceGapPCSContextProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    exact gapPCSContextProgram_pad_scan _ _ _ _ _ _ _ answers
      (apPrimeWeightedScanProgram_length_le C scale u source (List.replicate rank true))
  dsimp only [legacy] at hl
  rw [← hf, frontierSourceGapPCSContext_padded_eq_of_mk_eq C scale u source rank he hu hc hq, hl]
  exact sourceGapPCSContextProgram_factor C scale u source _ answers

theorem frontierSourceGapPCSContext_decision_eq_legacy (C scale u : ℕ)
    (source answers : List Bool) (mm e : ℕ) [NeZero mm]
    (hmm : mm = Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
      (scale * Nat.clog 2 (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (hcapacity : 40 * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source) ≤ 2 ^ (mm * e))
    (hcolor : 2049 ≤ 2 ^ e) (rank : Fin ((2 ^ (e * u)) ^ (mm + 2))) :
    gapPCSContextProgram (wirePair (frontierSourceGapPCSContext C scale u source rank.val) answers) =
      sourceGapPCSConstraintProgram C scale u
        (wirePair source (wirePair (List.replicate rank.val true) answers)) := by
  have hd : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
    rw [sourceEProgram_length, sourceSizeRuler_length, ← hmm, ← he]
  apply frontierSourceGapPCSContext_decision_eq_of_mk_eq C scale u source answers rank.val
    (hd.symm ▸ hepos) hupos (hd.symm ▸ sourceCapProgram_covers C scale e source hroute)
  exact frontierWeightedScan_mk_eq_legacy C scale u source mm e
    hmm he hepos hupos hroute hQ hpad hcapacity hcolor rank

theorem frontierSourceGapPCSContext_native_selected (C scale u : ℕ)
    (source answers : List Bool) (mm e : ℕ) [NeZero mm]
    (hmm : mm = Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
      (scale * Nat.clog 2 (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (hcapacity : 40 * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source) ≤ 2 ^ (mm * e))
    (hcolor : 2049 ≤ 2 ^ e) (rank : Fin ((2 ^ (e * u)) ^ (mm + 2))) :
    [frontierGapPCSContextDecision (frontierSourceGapPCSContext C scale u source rank.val) answers] =
      sourceGapPCSConstraintProgram C scale u
        (wirePair source (wirePair (List.replicate rank.val true) answers)) := by
  obtain ⟨inner, outer, hirr, horr, hgraph, hroot, _⟩ :=
    apPrimeWeightedScanProgram_selected_reflect C scale u source mm e
      hmm he hepos hupos hroute hQ hpad hcapacity hcolor
  let innerW := List.ofFn inner
  let outerW := List.ofFn outer
  let beta := rootSearchProgram (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
  letI : Fact (Irreducible (modulus innerW)) := ⟨hirr⟩
  letI : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
  have hd : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
    rw [sourceEProgram_length, sourceSizeRuler_length, ← hmm, ← he]
  have hc := sourceCapProgram_covers C scale e source hroute
  have hfields := frontierSourceGraphGeometry_eq_legacy C scale u source []
    (hd.symm ▸ hepos) hupos (hd.symm ▸ hc)
  rw [hgraph] at hfields
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hfields
  have he12 : 12 ≤ e := by
    by_contra! h
    have hb : 2 ^ e ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsize : 2 ^ innerW.length ≤ (sourceOuterCapProgram C scale u source).length := by
    simp only [innerW, List.length_ofFn, sourceOuterCapProgram_length]
    exact hc.trans (Nat.le_self_pow (by omega) _)
  letI : CharP (AdjoinRoot (modulus outerW)) 2 :=
    charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := modulus outerW)) 2
  exact (frontierSourceGapPCSContext_native_eq_legacy C scale u source answers outerW innerW beta
    rank.val (by simpa [innerW] using he12) (by simpa [innerW] using hcolor)
    (by simpa [outerW] using Nat.mul_pos hepos hupos) hsize hroot hfields).trans
      (frontierSourceGapPCSContext_decision_eq_legacy C scale u source answers mm e
        hmm he hepos hupos hroute hQ hpad hcapacity hcolor rank)

/-- The native compact decision computes the selected source constraint verdict. -/
theorem frontierSourceGapPCSContext_native_eq_constraint
    (C scale u : ℕ) (source answers outer inner beta : List Bool) (rank : ℕ)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    [Fact (Irreducible (modulus inner))] [Fact (Irreducible (modulus outer))]
    [CharP (AdjoinRoot (modulus outer)) 2]
    (hdegree : 12 ≤ inner.length) (hcap : 2049 ≤ 2 ^ inner.length) (ho : 0 < outer.length)
    (hsize : 2 ^ inner.length ≤ (sourceOuterCapProgram C scale u source).length)
    (hroot : Polynomial.aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (hfields : frontierSourceGraphGeometry C scale u source = (outer, beta, inner))
    (hscan : let lower := (frontierSourceModuli C scale u source).1
      AdjoinRoot.mk (modulus lower) (decode (frontierWeightedScan C scale u source rank)) =
        AdjoinRoot.mk (modulus lower)
          (decode (apPrimeWeightedScanProgram C scale u (wirePair source (List.replicate rank true))))) :
    [frontierGapPCSContextDecision (frontierSourceGapPCSContext C scale u source rank) answers] =
      sourceGapPCSConstraintProgram C scale u
        (wirePair source (wirePair (List.replicate rank true) answers)) :=
  (frontierSourceGapPCSContext_native_eq_legacy C scale u source answers outer inner beta rank
    hdegree hcap ho hsize hroot hfields).trans
    (frontierSourceGapPCSContext_decision_eq_of_mk_eq C scale u source answers rank he hu hc hscan)

/-- A length bound for the context: linear in the lengths of the outer and inner moduli, the root
`beta`, the dimension word `mm` and the inner order word `qInner`, plus the selected point
(`mm.length + 2` outer-field coordinates). The source word and the point rank do not appear. -/
theorem sourceGapPCSContextProgram_length_le (C scale u : ℕ)
    (source pointRank : List Bool) :
    let geometry := wirePairPrefix (wirePairPrefix
      (graphSourceSearchInput C scale u (wirePair source [])))
    let outer := wirePairPrefix geometry
    let beta := wirePairPrefix (wirePairSuffix geometry)
    let inner := wirePairPrefix (wirePairSuffix (wirePairSuffix geometry))
    let mm := wirePairSuffix (wirePairSuffix (wirePairSuffix geometry))
    let qInner := orderRulerProgram
      (UniqueGames.DKKMS.wirePair inner (sourceOuterCapProgram C scale u source))
    (sourceGapPCSContextProgram C scale u (wirePair source pointRank)).length ≤
      4 * outer.length + 8 * inner.length + 4 * beta.length +
        2 * mm.length + 2 * qInner.length +
        2 * ((mm.length + 2) * outer.length) + outer.length + 20 := by
  dsimp only
  have hthat := apPrimeWeightedScanProgram_length_le C scale u source pointRank
  simp only [sourceGapPCSContextProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, wirePair_length]
  erw [selectedPointVectorProgram_eq, selectedPointVectorWords_length]
  simp only [wirePairPrefix_wirePair,
    List.length_append, List.length_cons, List.length_nil,
    Nat.reduceAdd]
  omega

end BinaryPolynomial
end
end PCP.HarshaSudan
