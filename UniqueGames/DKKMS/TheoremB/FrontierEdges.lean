import UniqueGames.DKKMS.TheoremB.FrontierBasis
import UniqueGames.DKKMS.TheoremB.FrontierRight
import UniqueGames.DKKMS.Reduction.FlatEdge
import UniqueGames.DKKMS.Reduction.FoldedGame
import UniqueGames.DKKMS.Weighted.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace UniqueGames.DKKMS.TheoremB

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open BundledThreeLin

theorem encodedTupleSupport_sorted (I : BundledThreeLin) (U : Finset (Fin I.m)) :
    encodedTupleSupport I.encode ((U.sort (· ≤ ·)).map Fin.val) =
      (((U.biUnion I.inst.vars).sort (· ≤ ·)).map Fin.val) := by
  let V := U.biUnion I.inst.vars
  have hl : (encodedTupleSupport I.encode ((U.sort (· ≤ ·)).map Fin.val)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hr : ((V.sort (· ≤ ·)).map Fin.val).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (Finset.sortedLT_sort V).pairwise
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (hl.imp le_of_lt) (hr.imp le_of_lt) ?_
  apply (List.perm_ext_iff_of_nodup (hl.imp ne_of_lt) (hr.imp ne_of_lt)).mpr
  intro i
  by_cases hi : i < I.n
  · let v : Fin I.n := ⟨i, hi⟩
    change v.val ∈ _ ↔ v.val ∈ _
    rw [mem_encodedTupleSupport_encode]
    simpa only [List.mem_map, Finset.mem_sort, Fin.val_inj, exists_eq_right, V] using
      (Finset.mem_biUnion (s := U) (t := I.inst.vars) (b := v)).symm
  · have hn : (wirePairPrefix I.encode).length = I.n := by simp [encode, unary]
    constructor
    · intro hm
      exact (hi (hn ▸ List.mem_range.mp (List.mem_filter.mp hm).1)).elim
    · intro hm
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
      exact (hi v.isLt).elim

/-- The two subspace bases and the cardinalities of their sampling windows. -/
abbrev EncodedSubspacePair := (List (List Bool) × List (List Bool)) × (ℕ × ℕ)

def encSubspacePair : EncodedSubspacePair ↪ List Bool :=
  encPair (encPair (encList encBits) (encList encBits)) (encPair encUnary encUnary)

/-- Enumerate the subspace choices for one equation tuple and one restriction. -/
def encodedSubspacePairs (k ell : ℕ) (w : List Bool) (es digits : List ℕ) :
    List EncodedSubspacePair :=
  let n := (wirePairPrefix w).length
  let right := encodedCoordinateSubspaces (3 * k) (ell - 1) n
    (encodedRestrictedVariables w es digits)
  let support := encodedTupleSupport w es
  right.flatMap fun lower =>
    let left := encodedCoordinateExtensions (3 * k) ell n support lower
    left.map fun upper => ((lower, upper), (right.length, left.length))

theorem encodedSubspacePairs_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (k ell : ℕ) {w : A → List Bool} {es digits : A → List ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (he : ComputableInPolyTime es input (encList encUnary))
    (hd : ComputableInPolyTime digits input (encList encUnary)) :
    ComputableInPolyTime (fun a => encodedSubspacePairs k ell (w a) (es a) (digits a))
      input (encList encSubspacePair) := by
  let basis := encList encBits
  let pairInput := encPair input basis
  have hn := length_bits.comp (wirePairPrefix_computableInPolyTime.comp hw)
  have hr := encodedCoordinateSubspaces_computableInPolyTime (3 * k) (ell - 1) hn
    (encodedRestrictedVariables_computableInPolyTime hw he hd)
  have hs := encodedTupleSupport_computableInPolyTime hw he
  have ha := fst input basis
  have hlower := snd input basis
  have hl := encodedCoordinateExtensions_computableInPolyTime (3 * k) ell
    (hn.comp ha) (hs.comp ha) hlower
  have hrc := ((length_list basis).comp hr).comp ha
  have hlc := (length_list basis).comp hl
  have hp := fst pairInput basis
  have hrecord := ((hlower.comp hp).prod (snd pairInput basis)).prod ((hrc.prod hlc).comp hp)
  exact flatMapWithInput hr (mapWithInput hl hrecord)

open ThreeLin in
theorem restrVars_restrictionChoice (I : BundledThreeLin) (U : Finset (Fin I.m))
    (digits : Fin I.m → Fin 4) :
    restrVars I.inst U (fun e _ => restrictionChoice I e (digits e)) =
      restrictVars I.inst U (fun e => restrictionChoice I e (digits e)) := by
  unfold restrVars restrictVars
  apply Finset.biUnion_congr rfl
  intro e he
  simp [keptVars, toRestriction, he]

open Grassmann ThreeLin Boolean Cslib.BitString in
theorem encodedSubspacePairs_counts (I : BundledThreeLin) (k ell : ℕ)
    (U : Finset (Fin I.m)) (hU : U.card = k) (hlegit : I.inst.Legit U)
    (digits : Fin I.m → Fin 4) (r : EncodedSubspacePair)
    (hr : r ∈ encodedSubspacePairs k ell I.encode ((U.sort (· ≤ ·)).map Fin.val)
      ((U.sort (· ≤ ·)).map fun e => (digits e).val)) :
    ∃ (Lp : GrVertex (ell - 1) (Space (Fin I.n))) (L : GrVertex ell (Space (Fin I.n))),
      Lp.val = Submodule.span F2 (Set.range (decodeCoordinateFamily (ell - 1) I.n r.1.1)) ∧
      L.val = Submodule.span F2 (Set.range (decodeCoordinateFamily ell I.n r.1.2)) ∧
      Lp ∈ zoomB I.inst ell U (fun e _ => restrictionChoice I e (digits e)) ∧
      L ∈ zoomA I.inst ell U Lp ∧
      r.2.1 = (zoomB I.inst ell U (fun e _ => restrictionChoice I e (digits e))).card ∧
      r.2.2 = (zoomA I.inst ell U Lp).card := by
  classical
  let c := fun e => restrictionChoice I e (digits e)
  let V := restrictVars I.inst U c
  let W := U.biUnion I.inst.vars
  have hn : (wirePairPrefix I.encode).length = I.n := by simp [encode, unary]
  have hV : V.card ≤ 3 * k := hU ▸ card_restrictVars_le U c
  have hW : W.card ≤ 3 * k := by
    change (U.biUnion I.inst.vars).card ≤ 3 * k
    rw [card_biUnion_vars hlegit, hU]
  have hrest : restrVars I.inst U (fun e _ => c e) = V := restrVars_restrictionChoice I U digits
  unfold encodedSubspacePairs at hr
  rw [hn, encodedRestrictedVariables_encode, encodedTupleSupport_sorted] at hr
  obtain ⟨lower, hlower, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨upper, hupper, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hupper, hincl⟩ := List.mem_filter.mp hupper
  have hsLower := encodedCoordinateSubspace_span (3 * k) (ell - 1) I.n _ lower hlower
  have hsUpper := encodedCoordinateSubspace_span (3 * k) ell I.n _ upper hupper
  let Lp : GrVertex (ell - 1) (Space (Fin I.n)) :=
    ⟨_, hsLower.1⟩
  let L : GrVertex ell (Space (Fin I.n)) := ⟨_, hsUpper.1⟩
  obtain ⟨hlen, _, hrow⟩ := mem_encodedCoordinateSubspaces_basis
    (3 * k) (ell - 1) I.n _ lower hlower
  have he := encode_decodeCoordinateFamily (ell - 1) I.n lower hlen
    fun row hm => (hrow row hm).1
  obtain ⟨ulen, _, urow⟩ := mem_encodedCoordinateSubspaces_basis (3 * k) ell I.n _ upper hupper
  have ue := encode_decodeCoordinateFamily ell I.n upper ulen fun row hm => (urow row hm).1
  refine ⟨Lp, L, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [zoomB, hrest, mem_zoom]
    exact ⟨bot_le, fun v hv => mem_coordSpace.mpr fun i hi =>
      hsLower.2 v hv i (by simpa [V, Finset.mem_sort, Fin.val_inj] using hi)⟩
  · rw [zoomA, I.inst.varSpace_eq_coordSpace, mem_zoom]
    refine ⟨?_, fun v hv => mem_coordSpace.mpr fun i hi =>
      hsUpper.2 v hv i (by simpa [Finset.mem_sort, Fin.val_inj] using hi)⟩
    exact (encodedSpanLE_iff (decodeCoordinateFamily (ell - 1) I.n lower)
      (decodeCoordinateFamily ell I.n upper)).mp (by simpa only [he, ue] using hincl)
  · rw [zoomB, hrest]
    exact encodedCoordinateSubspaces_length (3 * k) (ell - 1) I.n V hV
  · rw [zoomA, I.inst.varSpace_eq_coordSpace]
    simpa only [he] using encodedCoordinateExtensions_length (3 * k) ell I.n W hW
      (decodeCoordinateFamily (ell - 1) I.n lower)

open Grassmann ThreeLin Boolean Cslib.BitString in
theorem existsUnique_encodedSubspacePair (I : BundledThreeLin) (k ell : ℕ)
    (U : Finset (Fin I.m)) (hU : U.card = k) (hlegit : I.inst.Legit U)
    (digits : Fin I.m → Fin 4)
    (Lp : GrVertex (ell - 1) (Space (Fin I.n))) (L : GrVertex ell (Space (Fin I.n)))
    (hp : Lp ∈ zoomB I.inst ell U (fun e _ => restrictionChoice I e (digits e)))
    (hL : L ∈ zoomA I.inst ell U Lp) :
    ∃! r : EncodedSubspacePair,
      r ∈ encodedSubspacePairs k ell I.encode ((U.sort (· ≤ ·)).map Fin.val)
        ((U.sort (· ≤ ·)).map fun e => (digits e).val) ∧
      Submodule.span F2 (Set.range (decodeCoordinateFamily (ell - 1) I.n r.1.1)) = Lp.val ∧
      Submodule.span F2 (Set.range (decodeCoordinateFamily ell I.n r.1.2)) = L.val := by
  classical
  let V := restrictVars I.inst U (fun e => restrictionChoice I e (digits e))
  let W := U.biUnion I.inst.vars
  have hn : (wirePairPrefix I.encode).length = I.n := by simp [encode, unary]
  have hV : V.card ≤ 3 * k := hU ▸ card_restrictVars_le U _
  have hW : W.card ≤ 3 * k := by
    change (U.biUnion I.inst.vars).card ≤ 3 * k
    rw [card_biUnion_vars hlegit, hU]
  rw [zoomB, restrVars_restrictionChoice, mem_zoom] at hp
  rw [zoomA, I.inst.varSpace_eq_coordSpace, mem_zoom] at hL
  have decode (d : ℕ) (S : Finset (Fin I.n)) (hS : S.card ≤ 3 * k)
      (A : GrVertex d (Space (Fin I.n))) (hA : A.val ≤ coordSpace S) :=
    existsUnique_encodedCoordinateSubspace_of_submodule (3 * k) d I.n
      ((S.sort (· ≤ ·)).map Fin.val) (by simpa using hS) A.val A.prop
      (fun v hv i hi => mem_coordSpace.mp (hA hv) i
        (fun hm => hi (List.mem_map.mpr ⟨i, (Finset.mem_sort _).mpr hm, rfl⟩)))
  obtain ⟨lower, ⟨hlower, hpSpan⟩, hpUnique⟩ := decode (ell - 1) V hV Lp hp.2
  obtain ⟨upper, ⟨hupper, hLSpan⟩, hLUnique⟩ := decode ell W hW L hL.2
  obtain ⟨hlen, _, hrow⟩ := mem_encodedCoordinateSubspaces_basis (3 * k) (ell - 1) I.n _ lower hlower
  obtain ⟨ulen, _, urow⟩ := mem_encodedCoordinateSubspaces_basis (3 * k) ell I.n _ upper hupper
  have he := encode_decodeCoordinateFamily (ell - 1) I.n lower hlen fun row hm => (hrow row hm).1
  have ue := encode_decodeCoordinateFamily ell I.n upper ulen fun row hm => (urow row hm).1
  have htest := (encodedSpanLE_iff (decodeCoordinateFamily (ell - 1) I.n lower)
    (decodeCoordinateFamily ell I.n upper)).mpr (by rw [hpSpan, hLSpan]; exact hL.1)
  simp only [he, ue] at htest
  let right := encodedCoordinateSubspaces (3 * k) (ell - 1) I.n ((V.sort (· ≤ ·)).map Fin.val)
  let left := encodedCoordinateExtensions (3 * k) ell I.n ((W.sort (· ≤ ·)).map Fin.val) lower
  refine ⟨((lower, upper), (right.length, left.length)), ⟨?_, hpSpan, hLSpan⟩, ?_⟩
  · unfold encodedSubspacePairs
    rw [hn, encodedRestrictedVariables_encode, encodedTupleSupport_sorted]
    exact List.mem_flatMap.mpr ⟨lower, hlower,
      List.mem_map.mpr ⟨upper, List.mem_filter.mpr ⟨hupper, htest⟩, rfl⟩⟩
  · rintro r ⟨hr, hrp, hrL⟩
    unfold encodedSubspacePairs at hr
    rw [hn, encodedRestrictedVariables_encode, encodedTupleSupport_sorted] at hr
    obtain ⟨lo, hlo, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨up, hup, rfl⟩ := List.mem_map.mp hr
    have hlo' := hpUnique lo ⟨hlo, hrp⟩
    have hup' := hLUnique up ⟨(List.mem_filter.mp hup).1, hrL⟩
    subst lo
    subst up
    rfl

/-- Denominator of the mass contributed by one tuple, restriction, and subspace pair. -/
def encodedEdgeDenominator (k den : ℕ) (w : List Bool) (r : EncodedSubspacePair) : ℕ :=
  (encodedLegitTuples k w).length * (3 * den) ^ k * r.2.1 * r.2.2

theorem encodedEdgeDenominator_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (k den : ℕ) {w : A → List Bool} {r : A → EncodedSubspacePair}
    (hw : ComputableInPolyTime w input encBits)
    (hr : ComputableInPolyTime r input encSubspacePair) :
    ComputableInPolyTime (fun a => encodedEdgeDenominator k den (w a) (r a)) input encNat := by
  have ht := (length_list (encList encUnary)).comp ((encodedLegitTuples_computableInPolyTime k).comp hw)
  exact binary_mul' (binary_mul' (binary_mul' (unary_to_binary.comp ht) (const ((3 * den) ^ k)))
    (unary_to_binary.comp hr.snd'.fst')) (unary_to_binary.comp hr.snd'.snd')

open Grassmann ThreeLin Boolean in
theorem encodedSubspacePair_weight (I : BundledThreeLin) (k ell num den : ℕ)
    (hd : 0 < den) (hnum : num ≤ den) (U : ↥(I.inst.legitTuples k))
    (digits : Fin I.m → Fin 4) (r : EncodedSubspacePair)
    (hr : r ∈ encodedSubspacePairs k ell I.encode ((U.val.sort (· ≤ ·)).map Fin.val)
      ((U.val.sort (· ≤ ·)).map fun e => (digits e).val)) :
    ∃ x : EdgeIndex (Fin I.n) (Fin I.m) ell,
      x.1 = ⟨U.val, fun e _ => restrictionChoice I e (digits e)⟩ ∧
      x.2.1.val = Submodule.span F2 (Set.range (decodeCoordinateFamily (ell - 1) I.n r.1.1)) ∧
      x.2.2.val = Submodule.span F2 (Set.range (decodeCoordinateFamily ell I.n r.1.2)) ∧
      (restrictionNumerator num den ((U.val.sort (· ≤ ·)).map fun e => (digits e).val) : ℝ) /
        encodedEdgeDenominator k den I.encode r =
          edgeWeight I.inst ((num : ℝ) / den) ell k x := by
  classical
  have hU := card_of_mem_legitTuples U.prop
  obtain ⟨Lp, L, hp, hL, hmemP, hmemL, hcntP, hcntL⟩ :=
    encodedSubspacePairs_counts I k ell U.val hU (legit_of_mem_legitTuples U.prop) digits r hr
  let x : EdgeIndex (Fin I.n) (Fin I.m) ell :=
    (⟨U.val, fun e _ => restrictionChoice I e (digits e)⟩, Lp, L)
  refine ⟨x, rfl, hp, hL, ?_⟩
  have ht : (I.inst.legitTuples k).card = (encodedLegitTuples k I.encode).length := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr (encodedLegitTupleEquiv I k)
  have hw := restrictionNumerator_div_eq_weight I U.val digits num den hd hnum
  rw [hU] at hw
  simp only [edgeWeight, x, hmemP, hmemL, ite_true, ht, ← hw, encodedEdgeDenominator,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hcntP, hcntL]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Subspace choices with a left subspace disjoint from the equation span. -/
def encodedGoodSubspacePairs (k ell : ℕ) (w : List Bool) (es digits : List ℕ) :
    List EncodedSubspacePair :=
  let n := (wirePairPrefix w).length
  let equations := encodedEquationRows n w es
  (encodedSubspacePairs k ell w es digits).filter fun r =>
    encodedBasisValid k ell n equations r.1.2

theorem encodedGoodSubspacePairs_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (k ell : ℕ) {w : A → List Bool} {es digits : A → List ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (he : ComputableInPolyTime es input (encList encUnary))
    (hd : ComputableInPolyTime digits input (encList encUnary)) :
    ComputableInPolyTime (fun a => encodedGoodSubspacePairs k ell (w a) (es a) (digits a))
      input (encList encSubspacePair) := by
  have hn := length_bits.comp (wirePairPrefix_computableInPolyTime.comp hw)
  have heq := encodedEquationRows_computableInPolyTime hn hw he
  let hp := fst input encSubspacePair
  exact filterWithInput (encodedSubspacePairs_computableInPolyTime k ell hw he hd)
    (encodedBasisValid_computableInPolyTime k ell (hn.comp hp) (heq.comp hp)
      (snd input encSubspacePair).fst'.snd')

/-- The tuple, right-vertex index, subspace pair, and exact rational edge weight. -/
abbrev EncodedGoodEdge := (List ℕ × ℕ) × (EncodedSubspacePair × (ℕ × ℕ))

def encGoodEdge : EncodedGoodEdge ↪ List Bool :=
  encPair (encPair (encList encUnary) encUnary) (encPair encSubspacePair (encPair encNat encNat))

/-- Enumerate the weighted edges before converting their constraints to folded coordinates. -/
def encodedGoodEdges (k ell num den : ℕ) (w : List Bool) : List EncodedGoodEdge :=
  (encodedLegitTuples k w).flatMap fun es =>
    (restrictionDigits k).flatMap fun digits =>
      let right := encodedRightVertexIndex k w (encodedRestrictedVariables w es digits)
      (encodedGoodSubspacePairs k ell w es digits).map fun r =>
        ((es, right), (r, (restrictionNumerator num den digits, encodedEdgeDenominator k den w r)))

theorem mem_encodedGoodEdges (k ell num den : ℕ) (w : List Bool) (edge : EncodedGoodEdge) :
    edge ∈ encodedGoodEdges k ell num den w ↔
      ∃ es ∈ encodedLegitTuples k w, ∃ digits ∈ restrictionDigits k,
        edge.2.1 ∈ encodedGoodSubspacePairs k ell w es digits ∧
        edge.1.1 = es ∧
        edge.1.2 = encodedRightVertexIndex k w (encodedRestrictedVariables w es digits) ∧
        edge.2.2 = (restrictionNumerator num den digits, encodedEdgeDenominator k den w edge.2.1) := by
  simp only [encodedGoodEdges, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨es, hes, digits, hd, r, hr, rfl⟩
    exact ⟨es, hes, digits, hd, hr, rfl, rfl, rfl⟩
  · rintro ⟨es, hes, digits, hd, hr, htuple, hright, hweight⟩
    exact ⟨es, hes, digits, hd, edge.2.1, hr,
      Prod.ext (Prod.ext htuple.symm hright.symm) (Prod.ext rfl hweight.symm)⟩

theorem encodedGoodEdge_presented (k ell num den : ℕ) (w : List Bool)
    (edge : EncodedGoodEdge) (h : edge ∈ encodedGoodEdges k ell num den w) :
    (edge.1.1, edge.2.1.1.2) ∈ encodedPresentedVertices k ell w := by
  obtain ⟨es, hes, digits, _, hr, he, _, _⟩ := (mem_encodedGoodEdges k ell num den w edge).mp h
  obtain ⟨hr, htest⟩ := List.mem_filter.mp hr
  have hupper : edge.2.1.1.2 ∈ encodedSupportBases k ell w es := by
    generalize hpair : edge.2.1 = pair at hr ⊢
    unfold encodedSubspacePairs at hr
    obtain ⟨lower, _, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨upper, hu, rfl⟩ := List.mem_map.mp hr
    have hu := (List.mem_filter.mp hu).1
    obtain ⟨i, hi, _⟩ := (mem_encodedDistinctSpans ell _ _ _).mp hu
    exact (List.mem_filter.mp (hi ▸ List.get_mem _ i)).1
  rw [he, mem_encodedPresentedVertices]
  exact ⟨hes, List.mem_filter.mpr ⟨hupper, htest⟩⟩

theorem encodedGoodEdges_computableInPolyTime (k ell num den : ℕ) :
    ComputableInPolyTime (encodedGoodEdges k ell num den) encBits (encList encGoodEdge) := by
  let tuple := encList encUnary
  let withTuple := encPair encBits tuple
  let withDigits := encPair withTuple tuple
  have hw := (fst encBits tuple).comp (fst withTuple tuple)
  have hes := (snd encBits tuple).comp (fst withTuple tuple)
  have hd := snd withTuple tuple
  have hpairs := encodedGoodSubspacePairs_computableInPolyTime k ell hw hes hd
  have hright := encodedRightVertexIndex_computableInPolyTime k hw
    (encodedRestrictedVariables_computableInPolyTime hw hes hd)
  have hnum := (restrictionNumerator_computableInPolyTime num den).comp hd
  let hp := fst withDigits encSubspacePair
  let hr := snd withDigits encSubspacePair
  have hden := encodedEdgeDenominator_computableInPolyTime k den (hw.comp hp) hr
  have hrow := ((hes.prod hright).comp hp).prod (hr.prod ((hnum.comp hp).prod hden))
  have hrestr := const (encIn := withTuple) (encOut := encList tuple) (restrictionDigits k)
  exact flatMapWithInput (encodedLegitTuples_computableInPolyTime k)
    (flatMapWithInput hrestr (mapWithInput hpairs hrow))

/-- Locate the folded class of a presented vertex, using the table length as a sentinel. -/
def encodedFoldedVertexIndex (k ell : ℕ) (w : List Bool) (p : PresentedVertex) : ℕ :=
  let rows := encodedFoldedVertices k ell w
  ((rows.zipIdx.find? fun r => encodedFoldRel k ell w p r.1).getD (([], []), rows.length)).2

theorem encodedFoldedVertexIndex_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (k ell : ℕ) {w : A → List Bool} {p : A → PresentedVertex}
    (hw : ComputableInPolyTime w input encBits)
    (hp : ComputableInPolyTime p input encPresentedVertex) :
    ComputableInPolyTime (fun a => encodedFoldedVertexIndex k ell (w a) (p a)) input encUnary := by
  let entry := encPair encPresentedVertex encUnary
  let ha := fst input entry
  have hrows := (encodedFoldedVertices_computableInPolyTime k ell).comp hw
  have htest := encodedFoldRel_computableInPolyTime k ell (hw.comp ha) (hp.comp ha)
    (snd input entry).fst'
  have hf := findWith htest id' ((zipIdx encPresentedVertex).comp hrows)
  have hdefault := (const (encOut := encPresentedVertex) ([], [])).prod
    ((length_list encPresentedVertex).comp hrows)
  exact (optionGetDWithInput hf hdefault).snd'

open ThreeLin.FoldedEnumerate in
theorem encodedFoldedVertexIndex_encode (I : BundledThreeLin) (k ell : ℕ)
    (hthin : I.inst.PairwiseThin) (p : PVertex I.inst k ell) :
    encodedFoldedVertexIndex k ell I.encode (encodePresentedVertex p) =
      ((encodedFoldedVertexEquiv I k ell hthin).symm (PClass.mk p)).val := by
  let rows := encodedFoldedVertices k ell I.encode
  let test (r : PresentedVertex × ℕ) := encodedFoldRel k ell I.encode (encodePresentedVertex p) r.1
  have hrel (q : PVertex I.inst k ell) :
      encodedFoldRel k ell I.encode (encodePresentedVertex p) (encodePresentedVertex q) = true ↔
        (PClass.mk p : PClass hthin k ell) = PClass.mk q :=
    (encodedFoldRel_encodePresentedVertex p q).trans PClass.mk_eq_mk_iff.symm
  obtain ⟨row, ⟨hm, q, hq, hc⟩, _⟩ :=
    existsUnique_encodedFoldedClassRow hthin (PClass.mk p)
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  have hzi : (rows.get i, i.val) ∈ rows.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)
  have hti : test (rows.get i, i.val) = true := by
    change encodedFoldRel k ell I.encode (encodePresentedVertex p) (rows.get i) = true
    rw [show rows.get i = row from hi, ← hq]
    exact (hrel q).mpr hc.symm
  obtain ⟨⟨r, j⟩, hj⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨_, hzi, hti⟩)
  obtain ⟨hjl, hjr⟩ := List.mem_zipIdx' (List.mem_of_find?_eq_some hj)
  let index : Fin rows.length := ⟨j, hjl⟩
  obtain ⟨a, ha, hac⟩ := encodedFoldedVertexAt_class I k ell hthin index
  have har : encodePresentedVertex a = r := by
    rw [ha, encodedFoldedVertexAt, List.getD_eq_getElem _ _ hjl]
    exact hjr.symm
  have ht : test (r, j) = true := List.find?_some hj
  have hat : (PClass.mk p : PClass hthin k ell) = PClass.mk a := by
    apply (hrel a).mp
    rw [har]
    exact ht
  change ((rows.zipIdx.find? test).getD (([], []), rows.length)).2 = _
  rw [hj]
  exact congrArg Fin.val ((encodedFoldedVertexEquiv I k ell hthin).symm_apply_eq.mpr (hat.trans hac)).symm

open ThreeLin.FoldedEnumerate in
theorem encodedGoodEdge_foldedIndex (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (edge : EncodedGoodEdge)
    (h : edge ∈ encodedGoodEdges k ell num den I.encode) :
    ∃ p : PVertex I.inst k ell,
      encodePresentedVertex p = (edge.1.1, edge.2.1.1.2) ∧
      encodedFoldedVertexIndex k ell I.encode (edge.1.1, edge.2.1.1.2) =
        ((encodedFoldedVertexEquiv I k ell hthin).symm (PClass.mk p)).val := by
  obtain ⟨p, hp⟩ := exists_encodePresentedVertex _
    (encodedGoodEdge_presented k ell num den I.encode edge h)
  exact ⟨p, hp, hp ▸ encodedFoldedVertexIndex_encode I k ell hthin p⟩

/-- Find the coefficients of a word in a fixed-size family of binary generators. -/
def encodedCoordinates (count n : ℕ) (rows : List (List Bool)) (word : List Bool) :
    List Bool :=
  ((supportMasks count).find? fun mask =>
    Cslib.BitString.listXorSelected n mask rows == word).getD []

theorem encodedCoordinates_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (count : ℕ) {n : A → ℕ} {rows : A → List (List Bool)} {word : A → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hr : ComputableInPolyTime rows input (encList encBits))
    (hw : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => encodedCoordinates count (n a) (rows a) (word a))
      input encBits := by
  let hp := fst input encBits
  have hsum := bitsXorSelected.comp ((hn.comp hp).prod ((snd input encBits).prod (hr.comp hp)))
  exact optionGetDWithInput
    (findWith (hsum.beq (hw.comp hp)) id' (const (encOut := encList encBits) (supportMasks count)))
    (const [])

theorem encodedCoordinates_spec (count n : ℕ) (rows : List (List Bool)) (word : List Bool)
    (h : encodedSpanContains count n rows word = true) :
    (encodedCoordinates count n rows word).length = count ∧
      Cslib.BitString.listXorSelected n (encodedCoordinates count n rows word) rows = word := by
  let test (mask : List Bool) := Cslib.BitString.listXorSelected n mask rows == word
  obtain ⟨mask, hm⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr (List.any_eq_true.mp h))
  have he : encodedCoordinates count n rows word = mask := by
    change ((supportMasks count).find? test).getD [] = mask
    rw [hm]
    rfl
  rw [he]
  have ht : test mask = true := List.find?_some hm
  exact ⟨(mem_supportMasks mask count).mp (List.mem_of_find?_eq_some hm),
    beq_iff_eq.mp ht⟩

/-- Express each right basis vector using the folded representative and the witness equations. -/
def encodedProjectionRows (k ell : ℕ) (w : List Bool) (es : List ℕ)
    (representative lower : List (List Bool)) : List (List Bool) :=
  let n := (wirePairPrefix w).length
  let generators := representative ++ encodedEquationRows n w es
  lower.map (encodedCoordinates (ell + k) n generators)

theorem encodedProjectionRows_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (k ell : ℕ) {w : A → List Bool} {es : A → List ℕ}
    {representative lower : A → List (List Bool)}
    (hw : ComputableInPolyTime w input encBits)
    (he : ComputableInPolyTime es input (encList encUnary))
    (hr : ComputableInPolyTime representative input (encList encBits))
    (hl : ComputableInPolyTime lower input (encList encBits)) :
    ComputableInPolyTime
      (fun a => encodedProjectionRows k ell (w a) (es a) (representative a) (lower a))
      input (encList encBits) := by
  have hn := length_bits.comp (wirePairPrefix_computableInPolyTime.comp hw)
  have hgen := (listAppend encBits).comp
    (hr.prod (encodedEquationRows_computableInPolyTime hn hw he))
  let hp := fst input encBits
  exact mapWithInput hl (encodedCoordinates_computableInPolyTime (ell + k)
    (hn.comp hp) (hgen.comp hp) (snd input encBits))

theorem encodedProjectionRows_spec (k ell : ℕ) (w : List Bool) (es : List ℕ)
    (representative lower : List (List Bool))
    (h : encodedSpanLE (ell + k) (wirePairPrefix w).length lower
      (representative ++ encodedEquationRows (wirePairPrefix w).length w es) = true) :
    List.Forall₂ (fun coeff word =>
      coeff.length = ell + k ∧
        Cslib.BitString.listXorSelected (wirePairPrefix w).length coeff
          (representative ++ encodedEquationRows (wirePairPrefix w).length w es) = word)
      (encodedProjectionRows k ell w es representative lower) lower := by
  unfold encodedProjectionRows
  unfold encodedSpanLE at h
  apply List.forall₂_map_left_iff.mpr
  apply List.forall₂_same.mpr
  intro word hm
  exact encodedCoordinates_spec _ _ _ word (List.all_eq_true.mp h word hm)

/-- Reduce a representative vector by adding each equation on which it has weight at least two. -/
def encodedReducedVector (w : List Bool) (es : List ℕ) (v : List Bool) : List Bool :=
  let n := (wirePairPrefix w).length
  let heavy := es.map fun e =>
    decide (2 ≤ ((encodedEquationVars w e).filter fun i => v.getD i false).length)
  Cslib.BitString.listXorSelected n (true :: heavy) (v :: encodedEquationRows n w es)

theorem encodedReducedVector_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {w : A → List Bool} {es : A → List ℕ} {v : A → List Bool}
    (hw : ComputableInPolyTime w input encBits)
    (he : ComputableInPolyTime es input (encList encUnary))
    (hv : ComputableInPolyTime v input encBits) :
    ComputableInPolyTime (fun a => encodedReducedVector (w a) (es a) (v a)) input encBits := by
  let eqInput := encPair input encUnary
  let ha := fst input encUnary
  let hi := snd eqInput encUnary
  have hvars := encodedEquationVars_computableInPolyTime (hw.comp ha) (snd input encUnary)
  have hread := optionGetDWithInput (getElem? (encA := encBool)
    (hv.comp (ha.comp (fst eqInput encUnary))) hi) (const false)
  have hlen := (length_list encUnary).comp
    (filterWithInput (test := fun (a : A × ℕ) i => (v a.1).getD i false) hvars hread)
  have hheavy := mapToBitsWithInput (f := fun a e =>
    decide (2 ≤ ((encodedEquationVars (w a) e).filter fun i => (v a).getD i false).length))
    he (unary_le' (const 2) hlen)
  have hn := length_bits.comp (wirePairPrefix_computableInPolyTime.comp hw)
  have hrows := encodedEquationRows_computableInPolyTime hn hw he
  exact bitsXorSelected.comp (hn.prod ((bitsAppend (const [true]) hheavy).prod
    ((cons encBits).comp (hv.prod hrows))))

open Boolean ThreeLin Cslib.BitString in
theorem encodedEquationWeight_encode (I : BundledThreeLin) (e : Fin I.m) (v : Space (Fin I.n)) :
    ((encodedEquationVars I.encode e).filter fun i =>
      (List.ofFn ((toZModSpace (Fin I.n)).symm v)).getD i false).length =
      weightOn v (I.inst.vars e) := by
  let bits := List.ofFn ((toZModSpace (Fin I.n)).symm v)
  have htest (i : Fin I.n) : bits.getD i.val false = true ↔ v i = 1 := by
    have hi : i.val < bits.length := by simp [bits]
    rw [List.getD_eq_getElem _ _ hi]
    simp only [bits, List.getElem_ofFn]
    change bitEquiv (v i) = bitEquiv 1 ↔ v i = 1
    exact bitEquiv.injective.eq_iff
  rw [encodedEquationVars_encode]
  change (((I.inst.vars e).sort (· ≤ ·)).map Fin.val |>.filter
    (fun i => bits.getD i false)).length = _
  rw [List.filter_map, List.length_map]
  let rows := ((I.inst.vars e).sort (· ≤ ·)).filter fun i => bits.getD i.val false
  change rows.length = _
  have hnodup : rows.Nodup := ((I.inst.vars e).sort_nodup _).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp [rows]
  exact fun _ => htest i

open Boolean ThreeLin Cslib.BitString in
theorem encodedReducedVector_encode (I : BundledThreeLin) (U : Finset (Fin I.m))
    (v : Space (Fin I.n)) :
    encodedReducedVector I.encode ((U.sort (· ≤ ·)).map Fin.val)
        (List.ofFn ((toZModSpace (Fin I.n)).symm v)) =
      List.ofFn ((toZModSpace (Fin I.n)).symm (v + I.inst.reduction U v)) := by
  classical
  let es := U.orderEmbOfFin rfl
  have hes := ofFn_sortedEquationFamily U (rfl : U.card = U.card)
  have hn : (wirePairPrefix I.encode).length = I.n := by simp [encode, unary]
  let c : Fin U.card → ZMod 2 := fun j =>
    if 2 ≤ weightOn v (I.inst.vars (es j)) then 1 else 0
  have hc : (List.ofFn ((toZModSpace (Fin U.card)).symm c)) =
      (((U.sort (· ≤ ·)).map Fin.val).map fun e =>
        decide (2 ≤ ((encodedEquationVars I.encode e).filter fun i =>
          (List.ofFn ((toZModSpace (Fin I.n)).symm v)).getD i false).length)) := by
    rw [← hes, List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    change bitEquiv (c j) = decide (2 ≤ ((encodedEquationVars I.encode (es j)).filter
      fun i => (List.ofFn ((toZModSpace (Fin I.n)).symm v)).getD i false).length)
    rw [encodedEquationWeight_encode I (es j)]
    by_cases h : 2 ≤ weightOn v (I.inst.vars (es j)) <;> simp [c, h] <;> rfl
  unfold encodedReducedVector
  rw [hn, ← hc, ← hes]
  dsimp only
  rw [encodedEquationRows_encode I (U.orderEmbOfFin rfl)]
  have hx := xorSelected_eq_fieldSum (Fin.cons 1 c)
    (Fin.cons v fun j => I.inst.eqVec (es j))
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, one_smul] at hx
  refine hx.trans ?_
  congr 2
  unfold ThreeLin.reduction
  rw [Finset.sum_filter]
  apply congrArg (v + ·)
  rw [← Finset.sum_coe_sort U]
  apply Fintype.sum_equiv (U.orderIsoOfFin rfl).toEquiv
  intro j
  by_cases h : 2 ≤ weightOn v (I.inst.vars (es j)) <;> simp [c, h, es]

open Boolean ThreeLin Cslib.BitString in
theorem encodedReducedBasis_encode (I : BundledThreeLin) (U : Finset (Fin I.m)) {ell : ℕ}
    (basis : Fin ell → Space (Fin I.n)) :
    (List.ofFn fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (basis j))).map
        (encodedReducedVector I.encode ((U.sort (· ≤ ·)).map Fin.val)) =
      List.ofFn fun j => List.ofFn ((toZModSpace (Fin I.n)).symm
        (basis j + I.inst.reduction U (basis j))) := by
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun j => encodedReducedVector_encode I U (basis j))

open Boolean ThreeLin in
theorem span_reducedBasis_sup_eq (I : BundledThreeLin) (U : Finset (Fin I.m)) {ell : ℕ}
    (basis : Fin ell → Space (Fin I.n)) :
    Submodule.span F2 (Set.range (fun j => basis j + I.inst.reduction U (basis j))) ⊔
      I.inst.eqSpace U = Submodule.span F2 (Set.range basis) ⊔ I.inst.eqSpace U := by
  apply le_antisymm <;> refine sup_le ?_ le_sup_right
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_sup.mpr ⟨basis j, Submodule.subset_span ⟨j, rfl⟩, _,
      I.inst.reduction_mem U (basis j), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine Submodule.mem_sup.mpr ⟨_, Submodule.subset_span ⟨j, rfl⟩, _,
      I.inst.reduction_mem U (basis j), ?_⟩
    rw [add_assoc, add_self_eq_zero, add_zero]

open Boolean ThreeLin in
theorem reducedBasis_reduced (I : BundledThreeLin) (U : Finset (Fin I.m))
    (hU : I.inst.Legit U) {ell : ℕ} (basis : Fin ell → Space (Fin I.n)) :
    let R := Submodule.span F2 (Set.range fun j => basis j + I.inst.reduction U (basis j))
    ∀ z ∈ R, I.inst.Reduced U (singledSet I.inst U R) z := by
  intro R z hz
  apply reduced_of_mem_span _ hz
  rintro _ ⟨j, rfl⟩
  exact fullyReduced_add_reduction hU (basis j)

open Boolean ThreeLin ThreeLin.FoldedEnumerate in
theorem reducedPresentedBasis_independent {I : BundledThreeLin} {k ell : ℕ}
    (p : PVertex I.inst k ell) :
    LinearIndependent F2 (fun j => p.basis j + I.inst.reduction p.U (p.basis j)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [smul_add, Finset.sum_add_distrib] at hc
  have hH : (∑ j, c j • I.inst.reduction p.U (p.basis j)) ∈ I.inst.eqSpace p.U :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (I.inst.reduction_mem p.U (p.basis j))
  have hL : (∑ j, c j • p.basis j) ∈ p.L :=
    (Submodule.mem_span_range_iff_exists_fun F2).mpr ⟨c, rfl⟩
  have h : (∑ j, c j • p.basis j) ∈ p.L ⊓ I.inst.eqSpace p.U :=
    ⟨hL, (eq_neg_of_add_eq_zero_left hc).symm ▸ Submodule.neg_mem _ hH⟩
  rw [p.L_inf, Submodule.mem_bot] at h
  exact Fintype.linearIndependent_iff.mp p.linearIndependent c h

open Boolean ThreeLin ThreeLin.FoldedEnumerate in
theorem reducedPresentedBasis_sup_of_foldRel {I : BundledThreeLin} {k ell : ℕ}
    (p : PVertex I.inst k ell) (a : AVertex I.inst k ell)
    (hthin : I.inst.PairwiseThin) (hfold : FoldRel p.toAVertex a) :
    a.L ⊔ a.H =
      Submodule.span F2 (Set.range (fun j => p.basis j + I.inst.reduction p.U (p.basis j))) ⊔
        a.H := by
  let R := Submodule.span F2 (Set.range (fun j => p.basis j + I.inst.reduction p.U (p.basis j)))
  have hspan : R ⊔ p.toAVertex.H = p.toAVertex.L ⊔ p.toAVertex.H :=
    span_reducedBasis_sup_eq I p.U p.basis
  have hdim : Module.finrank F2 R = ell := by
    dsimp only [R]
    rw [finrank_span_eq_card (reducedPresentedBasis_independent p), Fintype.card_fin]
  have hle : R ≤ I.inst.varSpace p.U := by
    dsimp only [R]
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.add_mem _ (p.toAVertex.L_le (Submodule.subset_span ⟨j, rfl⟩))
      (I.inst.eqSpace_le_varSpace p.U (I.inst.reduction_mem p.U (p.basis j)))
  have hinf : R ⊓ p.toAVertex.H = ⊥ :=
    inf_eq_bot_of_sup_eq hspan.symm (hdim.trans p.finrank_L.symm) p.toAVertex.L_inf
  let b : AVertex I.inst k ell := ⟨p.U, p.card_U, p.legit, p.legitB, R, hdim, hle, hinf⟩
  have hrel : FoldRel b (reducedVertex a) := by
    change R ⊔ p.toAVertex.H ⊔ a.H = (reducedVertex a).L ⊔ p.toAVertex.H ⊔ a.H
    rw [hspan, hfold, sup_swap, reducedVertex_span a, sup_swap]
  exact (reducedVertex_span a).trans
    (sup_eq_of_reduced_foldRel hthin hrel (reducedBasis_reduced I p.U p.legit p.basis)
      (reducedVertex_reduced a))

open Boolean ThreeLin ThreeLin.FoldedEnumerate in
theorem reducedPresentedBasis_inf_of_foldRel {I : BundledThreeLin} {k ell : ℕ}
    (p : PVertex I.inst k ell) (a : AVertex I.inst k ell)
    (hthin : I.inst.PairwiseThin) (hfold : FoldRel p.toAVertex a) :
    Submodule.span F2 (Set.range (fun j => p.basis j + I.inst.reduction p.U (p.basis j))) ⊓
      a.H = ⊥ := by
  refine inf_eq_bot_of_sup_eq (reducedPresentedBasis_sup_of_foldRel p a hthin hfold) ?_ a.L_inf
  rw [finrank_span_eq_card (reducedPresentedBasis_independent p), Fintype.card_fin, a.finrank_L]

/-- Compute the folded projection matrix in the reduced class representative's coordinates. -/
def encodedGoodEdgeProjection (k ell : ℕ) (w : List Bool) (edge : EncodedGoodEdge) :
    List (List Bool) :=
  let left := encodedFoldedVertexIndex k ell w (edge.1.1, edge.2.1.1.2)
  let rep := encodedFoldedVertexAt k ell w left
  let reduced := rep.2.map (encodedReducedVector w rep.1)
  encodedProjectionRows k ell w edge.1.1 reduced edge.2.1.1.1

theorem encodedGoodEdgeProjection_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (k ell : ℕ) {w : A → List Bool} {edge : A → EncodedGoodEdge}
    (hw : ComputableInPolyTime w input encBits)
    (he : ComputableInPolyTime edge input encGoodEdge) :
    ComputableInPolyTime (fun a => encodedGoodEdgeProjection k ell (w a) (edge a))
      input (encList encBits) := by
  have htuple := he.fst'.fst'
  have hbases := he.snd'.fst'.fst'
  have hi := encodedFoldedVertexIndex_computableInPolyTime k ell hw (htuple.prod hbases.snd')
  have hr := encodedFoldedVertexAt_computableInPolyTime k ell hw hi
  let hp := fst input encBits
  have hred := mapWithInput (f := fun a v => encodedReducedVector (w a)
    (encodedFoldedVertexAt k ell (w a)
      (encodedFoldedVertexIndex k ell (w a) ((edge a).1.1, (edge a).2.1.1.2))).1 v)
    hr.snd' (encodedReducedVector_computableInPolyTime
    (hw.comp hp) (hr.fst'.comp hp) (snd input encBits))
  exact encodedProjectionRows_computableInPolyTime k ell hw htuple hred hbases.fst'

theorem encodedGoodEdge_lower (k ell num den : ℕ) (w : List Bool) (edge : EncodedGoodEdge)
    (h : edge ∈ encodedGoodEdges k ell num den w) :
    let n := (wirePairPrefix w).length
    let lower := edge.2.1.1.1
    lower.length = ell - 1 ∧ (∀ row ∈ lower, row.length = n) ∧
      encodedSpanLE ell n lower edge.2.1.1.2 = true := by
  obtain ⟨es, _, digits, _, hr, _, _, _⟩ := (mem_encodedGoodEdges k ell num den w edge).mp h
  have hr := (List.mem_filter.mp hr).1
  generalize he : edge.2.1 = pair at hr ⊢
  unfold encodedSubspacePairs at hr
  obtain ⟨lower, hlower, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨upper, hupper, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hlen, _, hrow⟩ := mem_encodedCoordinateSubspaces_basis (3 * k) (ell - 1)
    (wirePairPrefix w).length _ lower hlower
  exact ⟨hlen, fun row hm => (hrow row hm).1, (List.mem_filter.mp hupper).2⟩

open Boolean ThreeLin ThreeLin.FoldedEnumerate Cslib.BitString in
theorem encodedGoodEdgeProjection_spec (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (edge : EncodedGoodEdge)
    (h : edge ∈ encodedGoodEdges k ell num den I.encode) :
    let n := I.n
    let left := encodedFoldedVertexIndex k ell I.encode (edge.1.1, edge.2.1.1.2)
    let rep := encodedFoldedVertexAt k ell I.encode left
    let generators := rep.2.map (encodedReducedVector I.encode rep.1) ++
      encodedEquationRows n I.encode edge.1.1
    List.Forall₂ (fun coeff word =>
      coeff.length = ell + k ∧ listXorSelected n coeff generators = word)
      (encodedGoodEdgeProjection k ell I.encode edge) edge.2.1.1.1 := by
  have hn : (wirePairPrefix I.encode).length = I.n := by simp [encode, unary]
  obtain ⟨p, hp, hi⟩ := encodedGoodEdge_foldedIndex I k ell num den hthin edge h
  let i := (encodedFoldedVertexEquiv I k ell hthin).symm (PClass.mk p)
  obtain ⟨q, hq, hc⟩ := encodedFoldedVertexAt_class I k ell hthin i
  have hclass : (PClass.mk q : PClass hthin k ell) = PClass.mk p :=
    hc.trans ((encodedFoldedVertexEquiv I k ell hthin).apply_symm_apply _)
  have hfold := pFoldRel_iff.mp (PClass.mk_eq_mk_iff.mp hclass)
  have hs := reducedPresentedBasis_sup_of_foldRel q p.toAVertex hthin hfold
  obtain ⟨hlen, hrow, hnest⟩ := encodedGoodEdge_lower k ell num den I.encode edge h
  rw [hn] at hrow hnest
  let lower := decodeCoordinateFamily (ell - 1) I.n edge.2.1.1.1
  have he := encode_decodeCoordinateFamily (ell - 1) I.n edge.2.1.1.1 hlen hrow
  have hle : Submodule.span F2 (Set.range lower) ≤ p.toAVertex.L := by
    have htest := (encodedSpanLE_iff lower p.basis)
    have hu : (List.ofFn fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (p.basis j))) =
        edge.2.1.1.2 := congrArg Prod.snd hp
    rw [show (List.ofFn fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (lower j))) =
      edge.2.1.1.1 from he, hu] at htest
    exact htest.mp hnest
  let red := fun j => q.basis j + I.inst.reduction q.U (q.basis j)
  let eqs := p.U.orderEmbOfFin p.card_U
  let equations := fun j => I.inst.eqVec (eqs j)
  let encodeRows {d : ℕ} (b : Fin d → Space (Fin I.n)) :=
    List.ofFn fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (b j))
  have happ : encodeRows red ++ encodeRows equations = encodeRows (Fin.append red equations) := by
    simpa only [encodeRows, List.map_append, List.map_ofFn, Function.comp_def] using
      (congrArg (List.map fun v : Space (Fin I.n) => List.ofFn ((toZModSpace (Fin I.n)).symm v))
        (List.ofFn_fin_append red equations)).symm
  have heqs := ofFn_sortedEquationFamily p.U p.card_U
  have hgen : Submodule.span F2 (Set.range (Fin.append red equations)) =
      p.toAVertex.L ⊔ p.toAVertex.H := by
    rw [span_range_finAppend]
    exact (congrArg (fun H => Submodule.span F2 (Set.range red) ⊔ H)
      (span_encodedEquationFamily I p.U eqs heqs)).trans hs.symm
  unfold encodedGoodEdgeProjection
  dsimp only [i] at hq
  simp only [hi, ← hq]
  have htest := (encodedSpanLE_iff lower (Fin.append red equations)).mpr
    (hgen.symm ▸ hle.trans le_sup_left)
  change encodedSpanLE (ell + k) I.n (encodeRows lower)
    (encodeRows (Fin.append red equations)) = true at htest
  rw [← happ, show encodeRows lower = edge.2.1.1.1 from he] at htest
  have hred : (encodePresentedVertex q).2.map
      (encodedReducedVector I.encode (encodePresentedVertex q).1) = encodeRows red :=
    encodedReducedBasis_encode I q.U q.basis
  have htuple : (p.U.sort (· ≤ ·)).map Fin.val = edge.1.1 := congrArg Prod.fst hp
  have hEquation : encodedEquationRows I.n I.encode edge.1.1 = encodeRows equations := by
    rw [← htuple, ← heqs]
    exact encodedEquationRows_encode I eqs
  have hSpan : encodedSpanLE (ell + k) (wirePairPrefix I.encode).length edge.2.1.1.1
      ((encodePresentedVertex q).2.map (encodedReducedVector I.encode (encodePresentedVertex q).1) ++
        encodedEquationRows (wirePairPrefix I.encode).length I.encode edge.1.1) = true := by
    rw [hn, hred, hEquation]
    exact htest
  simpa only [hn] using encodedProjectionRows_spec k ell I.encode edge.1.1
    ((encodePresentedVertex q).2.map (encodedReducedVector I.encode (encodePresentedVertex q).1))
    edge.2.1.1.1 hSpan

/-- Evaluate each coefficient row as the parity of its selected values. -/
def encodedEvaluateProjection (rows : List (List Bool)) (values : List Bool) : List Bool :=
  let columns := values.map fun b => [b]
  rows.map fun row => (Cslib.BitString.listXorSelected 1 row columns).getD 0 false

theorem encodedEvaluateProjection_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {rows : A → List (List Bool)} {values : A → List Bool}
    (hr : ComputableInPolyTime rows input (encList encBits))
    (hv : ComputableInPolyTime values input encBits) :
    ComputableInPolyTime (fun a => encodedEvaluateProjection (rows a) (values a)) input encBits := by
  have hconvert := bits_encList_polyTime encBool
  have hc := mapWithInput (f := fun _ b => [b]) (hconvert.1.comp hv)
    (hconvert.2.comp ((cons encBool).comp
      ((snd input encBool).prod (const (encOut := encList encBool) []))))
  let hp := fst input encBits
  have hsum := bitsXorSelected.comp ((const 1).prod ((snd input encBits).prod (hc.comp hp)))
  exact mapToBitsWithInput
    (f := fun a row => (Cslib.BitString.listXorSelected 1 row ((values a).map fun b => [b])).getD 0 false)
    hr (optionGetDWithInput (getElem? (encA := encBool) hsum (const 0)) (const false))

open Cslib.BitString in
theorem encodedProjectionParity {d : ℕ} (c a : Fin d → ZMod 2) :
    (listXorSelected 1 (List.ofFn ((toZModSpace (Fin d)).symm c))
        ((List.ofFn ((toZModSpace (Fin d)).symm a)).map fun b => [b])).getD 0 false =
      bitEquiv (∑ j, c j * a j) := by
  let rows : Fin d → Fin 1 → ZMod 2 := fun j _ => a j
  have hr : (List.ofFn fun j => List.ofFn ((toZModSpace (Fin 1)).symm (rows j))) =
      (List.ofFn ((toZModSpace (Fin d)).symm a)).map (fun b => [b]) := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    rw [List.ofFn_succ]
    rfl
  rw [← hr, xorSelected_eq_fieldSum c rows]
  change bitEquiv ((∑ j, c j • rows j) 0) = _
  simp [Finset.sum_apply, rows, smul_eq_mul]

open Cslib.BitString in
theorem encodedProjectionParity_of_reconstruction {d n : ℕ}
    (S : Submodule (ZMod 2) (Fin n → ZMod 2)) (f : S →ₗ[ZMod 2] ZMod 2)
    (basis : Fin d → S) (v : S) (coeff : List Bool) (hlen : coeff.length = d)
    (h : listXorSelected n coeff
        (List.ofFn fun j => List.ofFn ((toZModSpace (Fin n)).symm (basis j).val)) =
      List.ofFn ((toZModSpace (Fin n)).symm v.val)) :
    (listXorSelected 1 coeff
      ((List.ofFn ((toZModSpace (Fin d)).symm (fun j => f (basis j)))).map fun b => [b])).getD
        0 false = bitEquiv (f v) := by
  subst d
  let c := toZModSpace (Fin coeff.length) coeff.get
  have hc : List.ofFn ((toZModSpace (Fin coeff.length)).symm c) = coeff := by
    rw [show c = toZModSpace (Fin coeff.length) coeff.get from rfl,
      LinearEquiv.symm_apply_apply, List.ofFn_get]
  have hv : (∑ j, c j • basis j) = v := by
    apply Subtype.ext
    have hh := (congrArg (fun mask => listXorSelected n mask
      (List.ofFn fun j => List.ofFn ((toZModSpace (Fin n)).symm (basis j).val))) hc).trans h
    rw [xorSelected_eq_fieldSum] at hh
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      (toZModSpace (Fin n)).symm.injective (List.ofFn_injective hh)
  refine (congrArg (fun mask => (listXorSelected 1 mask
    ((List.ofFn ((toZModSpace (Fin coeff.length)).symm (fun j => f (basis j)))).map
      fun b => [b])).getD 0 false) hc.symm).trans ?_
  rw [encodedProjectionParity]
  congr 1
  calc
    (∑ j, c j * f (basis j)) = f (∑ j, c j • basis j) := by
      rw [map_sum]
      simp [smul_eq_mul]
    _ = f v := congrArg f hv

open Cslib.BitString in
theorem encodedEvaluateProjection_of_reconstruction {d n : ℕ}
    (S : Submodule (ZMod 2) (Fin n → ZMod 2)) (f : S →ₗ[ZMod 2] ZMod 2)
    (basis : Fin d → S) (rows : List (List Bool)) (right : List S)
    (h : List.Forall₂ (fun coeff (v : S) =>
      coeff.length = d ∧
        listXorSelected n coeff
          (List.ofFn fun j => List.ofFn ((toZModSpace (Fin n)).symm (basis j).val)) =
        List.ofFn ((toZModSpace (Fin n)).symm v.val)) rows right) :
    encodedEvaluateProjection rows
        (List.ofFn ((toZModSpace (Fin d)).symm (fun j => f (basis j)))) =
      right.map (fun v => bitEquiv (f v)) := by
  unfold encodedEvaluateProjection
  induction h with
  | nil => rfl
  | cons hrow _ ih =>
    simp only [List.map_cons, ih]
    rw [encodedProjectionParity_of_reconstruction S f basis _ _ hrow.1 hrow.2]

open Grassmann ThreeLin Boolean Cslib.BitString in
theorem encodedEvaluateProjection_extend {ell k n : ℕ}
    (R H : Submodule F2 (Space (Fin n))) (hdisj : R ⊓ H = ⊥)
    (σ : LocalFun R) (τ : LocalFun H) (r : Fin ell → R) (e : Fin k → H)
    (rows : List (List Bool)) (right : List ↥(R ⊔ H))
    (h : List.Forall₂ (fun coeff (v : ↥(R ⊔ H)) =>
      coeff.length = ell + k ∧
        listXorSelected n coeff (List.ofFn fun j =>
          List.ofFn ((toZModSpace (Fin n)).symm
            (Fin.append (fun i => (r i).val) (fun i => (e i).val) j))) =
        List.ofFn ((toZModSpace (Fin n)).symm v.val)) rows right) :
    encodedEvaluateProjection rows
      ((List.ofFn fun j => bitEquiv (σ (r j))) ++ (List.ofFn fun j => bitEquiv (τ (e j)))) =
      right.map (fun v => bitEquiv (extend hdisj σ τ v)) := by
  let f := extend hdisj σ τ
  let r' (j : Fin ell) : ↥(R ⊔ H) := ⟨(r j).val, (le_sup_left : R ≤ R ⊔ H) (r j).prop⟩
  let e' (j : Fin k) : ↥(R ⊔ H) := ⟨(e j).val, (le_sup_right : H ≤ R ⊔ H) (e j).prop⟩
  let basis := Fin.append r' e'
  have hval (j : Fin (ell + k)) :
      (basis j).val = Fin.append (fun i => (r i).val) (fun i => (e i).val) j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [basis, r']
    · simp [basis, e']
  have hvalues :
      (List.ofFn ((toZModSpace (Fin (ell + k))).symm (fun j => f (basis j)))) =
        (List.ofFn fun j => bitEquiv (σ (r j))) ++ (List.ofFn fun j => bitEquiv (τ (e j))) := by
    have hleft (j : Fin ell) : f (r' j) = σ (r j) :=
      LinearMap.congr_fun (extend_restrict_left hdisj σ τ) (r j)
    have hright (j : Fin k) : f (e' j) = τ (e j) :=
      LinearMap.congr_fun (extend_restrict_right hdisj σ τ) (e j)
    have hf : (fun j => f (basis j)) = Fin.append (fun j => σ (r j)) (fun j => τ (e j)) := by
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [basis, hleft]
      · simp [basis, hright]
    rw [hf]
    change List.ofFn (fun j => bitEquiv (Fin.append (fun j => σ (r j)) (fun j => τ (e j)) j)) = _
    simpa only [List.map_ofFn, List.map_append, Function.comp_def] using
      congrArg (List.map bitEquiv) (List.ofFn_fin_append (fun j => σ (r j)) (fun j => τ (e j)))
  rw [← hvalues]
  exact encodedEvaluateProjection_of_reconstruction (R ⊔ H) f basis rows right
    (by simpa only [hval] using h)

open ThreeLin Cslib.BitString in
theorem encodedTupleRhs_eq_eqFun (I : BundledThreeLin) (U : Finset (Fin I.m))
    (hU : I.inst.Legit U) {k : ℕ} (hk : U.card = k) :
    ((U.sort (· ≤ ·)).map Fin.val).map (encodedRhs I.encode) =
      List.ofFn (fun j : Fin k =>
        let e := U.orderEmbOfFin hk j
        bitEquiv (I.inst.eqFun U ⟨I.inst.eqVec e, I.inst.eqVec_mem_eqSpace
          (Finset.orderEmbOfFin_mem U hk j)⟩)) := by
  rw [← ofFn_sortedEquationFamily U hk, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply, encodedRhs_encode]
  have he := I.inst.eqFun_eqVec hU (Finset.orderEmbOfFin_mem U hk j)
  rw [he]
  generalize I.inst.rhs (U.orderEmbOfFin hk j) = x
  fin_cases x <;> rfl

/-- Evaluate the folded constraint on a left label in the reduced representative's coordinates. -/
def encodedApplyGoodEdge (k ell : ℕ) (w : List Bool) (edge : EncodedGoodEdge)
    (label : List Bool) : List Bool :=
  encodedEvaluateProjection (encodedGoodEdgeProjection k ell w edge)
    (label ++ edge.1.1.map (encodedRhs w))

theorem encodedApplyGoodEdge_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (k ell : ℕ) {w : A → List Bool} {edge : A → EncodedGoodEdge} {label : A → List Bool}
    (hw : ComputableInPolyTime w input encBits)
    (he : ComputableInPolyTime edge input encGoodEdge)
    (hl : ComputableInPolyTime label input encBits) :
    ComputableInPolyTime (fun a => encodedApplyGoodEdge k ell (w a) (edge a) (label a))
      input encBits := by
  have hRhs := mapToBitsWithInput (f := fun a e => encodedRhs (w a) e) he.fst'.fst'
    (encodedRhs_computableInPolyTime (hw.comp (fst input encUnary)) (snd input encUnary))
  exact encodedEvaluateProjection_computableInPolyTime
    (encodedGoodEdgeProjection_computableInPolyTime k ell hw he) (bitsAppend hl hRhs)

open Grassmann Boolean ThreeLin Cslib.BitString in
theorem encodedApplyGoodEdge_eq_unfoldFull (I : BundledThreeLin) (k ell : ℕ)
    (edge : EncodedGoodEdge) (U : Finset (Fin I.m)) (hk : U.card = k) (hU : I.inst.Legit U)
    (htuple : edge.1.1 = (U.sort (· ≤ ·)).map Fin.val)
    (R : Submodule F2 (Space (Fin I.n))) (hdisj : R ⊓ I.inst.eqSpace U = ⊥)
    (σ : LocalFun R) (r : Fin ell → R) (right : List ↥(R ⊔ I.inst.eqSpace U))
    (h : List.Forall₂ (fun coeff (v : ↥(R ⊔ I.inst.eqSpace U)) =>
      coeff.length = ell + k ∧
        listXorSelected I.n coeff (List.ofFn fun j =>
          List.ofFn ((toZModSpace (Fin I.n)).symm
            (Fin.append (fun i => (r i).val) (fun i => I.inst.eqVec (U.orderEmbOfFin hk i)) j))) =
        List.ofFn ((toZModSpace (Fin I.n)).symm v.val))
      (encodedGoodEdgeProjection k ell I.encode edge) right) :
    encodedApplyGoodEdge k ell I.encode edge (List.ofFn fun j => bitEquiv (σ (r j))) =
      right.map (fun v => bitEquiv (unfoldFull hdisj σ v)) := by
  let equations (j : Fin k) : I.inst.eqSpace U :=
    ⟨I.inst.eqVec (U.orderEmbOfFin hk j), I.inst.eqVec_mem_eqSpace (Finset.orderEmbOfFin_mem U hk j)⟩
  unfold encodedApplyGoodEdge
  rw [htuple, encodedTupleRhs_eq_eqFun I U hU hk]
  exact encodedEvaluateProjection_extend R (I.inst.eqSpace U) hdisj σ (I.inst.eqFun U)
    r equations _ right h

theorem encodedGoodEdgeProjection_shape (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (edge : EncodedGoodEdge)
    (h : edge ∈ encodedGoodEdges k ell num den I.encode) :
    (encodedGoodEdgeProjection k ell I.encode edge).length = ell - 1 ∧
      ∀ row ∈ encodedGoodEdgeProjection k ell I.encode edge, row.length = ell + k := by
  have hs := encodedGoodEdgeProjection_spec I k ell num den hthin edge h
  refine ⟨hs.length_eq.trans (encodedGoodEdge_lower k ell num den I.encode edge h).1, ?_⟩
  clear h
  generalize encodedGoodEdgeProjection k ell I.encode edge = rows at hs ⊢
  generalize edge.2.1.1.1 = right at hs
  induction hs with
  | nil => simp
  | cons hr _ ih =>
    intro row hm
    rw [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hr.1
    · exact ih row hm

theorem encodedApplyGoodEdge_length (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (edge : EncodedGoodEdge)
    (h : edge ∈ encodedGoodEdges k ell num den I.encode) (label : List Bool) :
    (encodedApplyGoodEdge k ell I.encode edge label).length = ell - 1 := by
  simpa only [encodedApplyGoodEdge, encodedEvaluateProjection, List.length_map] using
    (encodedGoodEdgeProjection_shape I k ell num den hthin edge h).1

/-- One edge's acceptance table in left-label-major order. -/
def encodedGoodEdgeAcceptance (k ell : ℕ) (w : List Bool) (edge : EncodedGoodEdge) :
    List Bool :=
  (supportMasks ell).flatMap fun label =>
    let projected := encodedApplyGoodEdge k ell w edge label
    (supportMasks (ell - 1)).map fun target => projected == target

theorem encodedGoodEdgeAcceptance_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (k ell : ℕ) {w : A → List Bool} {edge : A → EncodedGoodEdge}
    (hw : ComputableInPolyTime w input encBits)
    (he : ComputableInPolyTime edge input encGoodEdge) :
    ComputableInPolyTime (fun a => encodedGoodEdgeAcceptance k ell (w a) (edge a))
      input encBits := by
  let hp := fst input encBits
  have hproj : ComputableInPolyTime (fun a : A × List Bool =>
      encodedApplyGoodEdge k ell (w a.1) (edge a.1) a.2) (encPair input encBits) encBits :=
    encodedApplyGoodEdge_computableInPolyTime k ell (hw.comp hp) (he.comp hp) (snd input encBits)
  let pair := encPair input encBits
  have htest := (hproj.comp (fst pair encBits)).beq (snd pair encBits)
  have htargets := const (encIn := pair) (encOut := encList encBits) (supportMasks (ell - 1))
  have htable : ComputableInPolyTime (fun a : A × List Bool =>
      (supportMasks (ell - 1)).map fun target =>
        encodedApplyGoodEdge k ell (w a.1) (edge a.1) a.2 == target) pair encBits :=
    mapToBitsWithInput
      (f := fun (a : A × List Bool) target => encodedApplyGoodEdge k ell (w a.1) (edge a.1) a.2 == target)
      htargets htest
  exact flatMapToBitsWithInput (const (encOut := encList encBits) (supportMasks ell)) htable

theorem encodedCoordinateSubspaces_length_le (width ell n : ℕ) (support : List ℕ) :
    (encodedCoordinateSubspaces width ell n support).length ≤ (basisMasks width ell).length := by
  unfold encodedCoordinateSubspaces encodedDistinctSpans
  rw [List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_zipIdx]
  exact (List.length_filter_le _ _).trans (by simp [encodedCoordinateFamilies])

theorem encodedSubspacePairs_window_bounds (k ell : ℕ) (w : List Bool) (es digits : List ℕ)
    (r : EncodedSubspacePair) (h : r ∈ encodedSubspacePairs k ell w es digits) :
    0 < r.2.1 ∧ r.2.1 ≤ (basisMasks (3 * k) (ell - 1)).length ∧
      0 < r.2.2 ∧ r.2.2 ≤ (basisMasks (3 * k) ell).length := by
  unfold encodedSubspacePairs at h
  obtain ⟨lower, hlow, h⟩ := List.mem_flatMap.mp h
  obtain ⟨upper, hup, rfl⟩ := List.mem_map.mp h
  exact ⟨List.length_pos_of_mem hlow, encodedCoordinateSubspaces_length_le _ _ _ _,
    List.length_pos_of_mem hup, (List.length_filter_le _ _).trans
      (encodedCoordinateSubspaces_length_le _ _ _ _)⟩

/-- A common multiple of every possible sampling-window size for fixed reduction parameters. -/
def windowScale (k d : ℕ) : ℕ := (basisMasks (3 * k) d).length.factorial

theorem encodedSubspacePairs_window_dvd (k ell : ℕ) (w : List Bool) (es digits : List ℕ)
    (r : EncodedSubspacePair) (h : r ∈ encodedSubspacePairs k ell w es digits) :
    r.2.1 ∣ windowScale k (ell - 1) ∧ r.2.2 ∣ windowScale k ell := by
  obtain ⟨hp, hb, hq, hc⟩ := encodedSubspacePairs_window_bounds k ell w es digits r h
  exact ⟨Nat.dvd_factorial hp hb, Nat.dvd_factorial hq hc⟩

theorem restrictionNumerator_le (num den : ℕ) (digits : List ℕ) :
    restrictionNumerator num den digits ≤ (max (3 * den) num) ^ digits.length := by
  induction digits with
  | nil => simp [restrictionNumerator]
  | cons digit digits ih =>
    have hf : restrictionFactor num den digit ≤ max (3 * den) num := by
      unfold restrictionFactor
      split
      · exact (Nat.mul_le_mul_left 3 (Nat.sub_le _ _)).trans (le_max_left _ _)
      · exact le_max_right _ _
    change restrictionFactor num den digit * restrictionNumerator num den digits ≤ _
    rw [List.length_cons, pow_succ']
    exact Nat.mul_le_mul hf ih

/-- Convert the edge weight to a multiplicity under a scale common to the whole game. -/
def encodedGoodEdgeMultiplicity (k ell num den : ℕ) (edge : EncodedGoodEdge) : ℕ :=
  min edge.2.2.1 ((max (3 * den) num) ^ k) *
    (windowScale k (ell - 1) / edge.2.1.2.1) * (windowScale k ell / edge.2.1.2.2)

theorem encodedGoodEdgeMultiplicity_computableInPolyTime (k ell num den : ℕ) :
    ComputableInPolyTime (encodedGoodEdgeMultiplicity k ell num den) encGoodEdge encUnary := by
  let he := id' (encIn := encGoodEdge)
  let cap := (max (3 * den) num) ^ k
  have hn := he.snd'.snd'.fst'
  have hcap : ComputableInPolyTime (fun edge : EncodedGoodEdge => min edge.2.2.1 cap)
      encGoodEdge encNat := by
    simpa only [min_def, decide_eq_true_eq] using (binary_le' hn (const cap)).ite' hn (const cap)
  have h := binary_to_unary_bounded hcap (const (encOut := encUnary) cap) fun _ => min_le_right _ _
  exact unary_mul' (unary_mul' h (unary_div' (const (windowScale k (ell - 1))) he.snd'.fst'.snd'.fst'))
    (unary_div' (const (windowScale k ell)) he.snd'.fst'.snd'.snd')

/-- The common factor from rational edge masses to integer multiplicities. -/
def encodedGameScale (k ell den : ℕ) (w : List Bool) : ℕ :=
  (encodedLegitTuples k w).length * (3 * den) ^ k * windowScale k (ell - 1) * windowScale k ell

theorem encodedGoodEdgeMultiplicity_mul_denominator (k ell num den : ℕ) (w : List Bool)
    (edge : EncodedGoodEdge) (h : edge ∈ encodedGoodEdges k ell num den w) :
    encodedGoodEdgeMultiplicity k ell num den edge * edge.2.2.2 =
      edge.2.2.1 * encodedGameScale k ell den w := by
  obtain ⟨es, _, digits, hd, hr, _, _, hw⟩ := (mem_encodedGoodEdges k ell num den w edge).mp h
  have hlen := ((mem_restrictionDigits k digits).mp hd).1
  have hnum : edge.2.2.1 ≤ (max (3 * den) num) ^ k := by
    rw [congrArg Prod.fst hw, ← hlen]
    exact restrictionNumerator_le num den digits
  obtain ⟨hp, hq⟩ := encodedSubspacePairs_window_dvd k ell w es digits edge.2.1
    (List.mem_filter.mp hr).1
  rw [congrArg Prod.snd hw, encodedGoodEdgeMultiplicity, Nat.min_eq_left hnum,
    encodedEdgeDenominator, encodedGameScale]
  dsimp only
  calc
    _ = edge.2.2.1 * ((encodedLegitTuples k w).length * (3 * den) ^ k) *
        ((windowScale k (ell - 1) / edge.2.1.2.1) * edge.2.1.2.1) *
        ((windowScale k ell / edge.2.1.2.2) * edge.2.1.2.2) := by ac_rfl
    _ = _ := by rw [Nat.div_mul_cancel hp, Nat.div_mul_cancel hq]; ac_rfl

theorem encodedGoodEdge_denominator_pos (k ell num den : ℕ) (hd : 0 < den) (w : List Bool)
    (edge : EncodedGoodEdge) (h : edge ∈ encodedGoodEdges k ell num den w) :
    0 < edge.2.2.2 := by
  obtain ⟨es, hes, digits, _, hr, _, _, hw⟩ := (mem_encodedGoodEdges k ell num den w edge).mp h
  obtain ⟨hp, _, hq, _⟩ := encodedSubspacePairs_window_bounds k ell w es digits edge.2.1
    (List.mem_filter.mp hr).1
  rw [congrArg Prod.snd hw, encodedEdgeDenominator]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (List.length_pos_of_mem hes)
    (pow_pos (Nat.mul_pos (by decide : 0 < 3) hd) _)) hp) hq

theorem encodedGoodEdgeMultiplicity_eq_scaled (k ell num den : ℕ) (hd : 0 < den)
    (w : List Bool) (edge : EncodedGoodEdge) (h : edge ∈ encodedGoodEdges k ell num den w) :
    (encodedGoodEdgeMultiplicity k ell num den edge : ℝ) =
      (edge.2.2.1 : ℝ) / edge.2.2.2 * encodedGameScale k ell den w := by
  rw [div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast
    (encodedGoodEdge_denominator_pos k ell num den hd w edge h).ne')]
  exact_mod_cast encodedGoodEdgeMultiplicity_mul_denominator k ell num den w edge h

/-- Right vertices carry both the restriction's support and its chosen subspace. -/
def encodedFoldedRightVertices (k ell : ℕ) (w : List Bool) : List PresentedVertex :=
  (encodedRightVertices k w).flatMap fun vs =>
    (encodedCoordinateSubspaces (3 * k) (ell - 1) (wirePairPrefix w).length vs).map (vs, ·)

theorem encodedFoldedRightVertices_computableInPolyTime (k ell : ℕ) :
    ComputableInPolyTime (encodedFoldedRightVertices k ell) encBits (encList encPresentedVertex) := by
  let support := encList encUnary
  let basis := encList encBits
  let input := encPair encBits support
  have hs := snd encBits support
  have hn := length_bits.comp (wirePairPrefix_computableInPolyTime.comp (fst encBits support))
  have hrows := encodedCoordinateSubspaces_computableInPolyTime (3 * k) (ell - 1) hn hs
  exact flatMapWithInput (encodedRightVertices_computableInPolyTime k)
    (mapWithInput hrows ((hs.comp (fst input basis)).prod (snd input basis)))

/-- Find the numbered right endpoint of a good edge. -/
def encodedGoodEdgeRightIndex (k ell : ℕ) (w : List Bool) (e : EncodedGoodEdge) : ℕ :=
  let rows := encodedFoldedRightVertices k ell w
  let key := (encodedRightVertexAt k w e.1.2, e.2.1.1.1)
  ((rows.zipIdx.find? fun row => row.1 == key).getD (([], []), rows.length)).2

theorem encodedGoodEdgeRightIndex_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (k ell : ℕ) {w : A → List Bool} {e : A → EncodedGoodEdge}
    (hw : ComputableInPolyTime w input encBits)
    (he : ComputableInPolyTime e input encGoodEdge) :
    ComputableInPolyTime (fun a => encodedGoodEdgeRightIndex k ell (w a) (e a))
      input encUnary := by
  let entry := encPair encPresentedVertex encUnary
  let hp := fst input entry
  have hrows := (encodedFoldedRightVertices_computableInPolyTime k ell).comp hw
  have hkey := (encodedRightVertexAt_computableInPolyTime k hw he.fst'.snd').prod he.snd'.fst'.fst'.fst'
  have htest := (snd input entry).fst'.beq (hkey.comp hp)
  have hf := findWith htest id' ((zipIdx encPresentedVertex).comp hrows)
  have hdefault := (const (encOut := encPresentedVertex) ([], [])).prod
    ((length_list encPresentedVertex).comp hrows)
  exact (optionGetDWithInput hf hdefault).snd'

/-- Serialize the folded graph's endpoints, edge multiplicities, and acceptance tables. -/
def encodedFoldedGame (k ell num den : ℕ) (w : List Bool) : List Bool :=
  let edges := encodedGoodEdges k ell num den w
  let left := edges.flatMap fun e =>
    wirePair (unary (encodedFoldedVertexIndex k ell w (e.1.1, e.2.1.1.2))) []
  let right := edges.flatMap fun e => wirePair (unary (encodedGoodEdgeRightIndex k ell w e)) []
  let mult := edges.flatMap fun e => wirePair (unary (encodedGoodEdgeMultiplicity k ell num den e)) []
  let acc := edges.flatMap (encodedGoodEdgeAcceptance k ell w)
  wirePair (unary (encodedFoldedVertices k ell w).length)
    (wirePair (unary (encodedFoldedRightVertices k ell w).length)
      (wirePair (unary (supportMasks ell).length)
        (wirePair (unary (supportMasks (ell - 1)).length)
          (wirePair (unary edges.length) (wirePair left (wirePair right (wirePair mult acc)))))))

theorem encodedFoldedGame_computableInPolyTime (k ell num den : ℕ) :
    ComputableInPolyTime (encodedFoldedGame k ell num den) encBits encBits := by
  let input := encPair encBits encGoodEdge
  have hEdges := encodedGoodEdges_computableInPolyTime k ell num den
  have hw := fst encBits encGoodEdge
  have he := snd encBits encGoodEdge
  have hLeftI := encodedFoldedVertexIndex_computableInPolyTime k ell hw
    (he.fst'.fst'.prod he.snd'.fst'.fst'.snd')
  have frame {A : Type} {enc : A ↪ List Bool} {x : A → ℕ}
      (hx : ComputableInPolyTime x enc encUnary) :
      ComputableInPolyTime (fun a => wirePair (unary (x a)) []) enc encBits :=
    wirePair_computableInPolyTime.comp (((bitsReplicate true).comp hx).prod (const []))
  have hL : ComputableInPolyTime (fun w =>
      (encodedGoodEdges k ell num den w).flatMap fun e =>
        wirePair (unary (encodedFoldedVertexIndex k ell w (e.1.1, e.2.1.1.2))) []) encBits encBits :=
    flatMapToBitsWithInput hEdges (frame hLeftI)
  have hR := flatMapToBitsWithInput (f := fun w e => wirePair (unary (encodedGoodEdgeRightIndex k ell w e)) [])
    hEdges (frame (encodedGoodEdgeRightIndex_computableInPolyTime k ell hw he))
  have hM := flatMapToBitsWithInput
    (f := fun _ e => wirePair (unary (encodedGoodEdgeMultiplicity k ell num den e)) [])
    hEdges (frame ((encodedGoodEdgeMultiplicity_computableInPolyTime k ell num den).comp he))
  have hA := flatMapToBitsWithInput (f := fun w e => encodedGoodEdgeAcceptance k ell w e)
    hEdges (encodedGoodEdgeAcceptance_computableInPolyTime k ell hw he)
  have hN := (bitsReplicate true).comp ((length_list encGoodEdge).comp hEdges)
  have hNL := (bitsReplicate true).comp
    ((length_list encPresentedVertex).comp (encodedFoldedVertices_computableInPolyTime k ell))
  have hNR := (bitsReplicate true).comp
    ((length_list encPresentedVertex).comp (encodedFoldedRightVertices_computableInPolyTime k ell))
  have pair {f g : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
      (hg : ComputableInPolyTime g encBits encBits) :
      ComputableInPolyTime (fun w => wirePair (f w) (g w)) encBits encBits :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  exact pair hNL (pair hNR (pair (const (unary (supportMasks ell).length))
    (pair (const (unary (supportMasks (ell - 1)).length))
      (pair hN (pair hL (pair hR (pair hM hA)))))))

theorem flatMap_unaryFrame_eq_unaryVec {A : Type} (rows : List A) (f : A → ℕ) :
    (rows.flatMap fun a => wirePair (unary (f a)) []) =
      unaryVec (fun i : Fin rows.length => f (rows.get i)) := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    change wirePair (unary (f a)) [] ++ (rows.flatMap fun b => wirePair (unary (f b)) []) =
      wirePair (unary (f a)) (unaryVec fun i : Fin rows.length => f (rows.get i))
    rw [← ih]
    simp [wirePair, List.append_assoc]

theorem encodedGoodEdgeAcceptance_length (k ell : ℕ) (w : List Bool) (edge : EncodedGoodEdge) :
    (encodedGoodEdgeAcceptance k ell w edge).length =
      (supportMasks ell).length * (supportMasks (ell - 1)).length := by
  unfold encodedGoodEdgeAcceptance
  induction supportMasks ell with
  | nil => simp
  | cons a rows ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem encodedGoodEdgeAcceptance_flatMap_length (k ell : ℕ) (w : List Bool)
    (rows : List EncodedGoodEdge) :
    (rows.flatMap (encodedGoodEdgeAcceptance k ell w)).length =
      rows.length * ((supportMasks ell).length * (supportMasks (ell - 1)).length) := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    simp [encodedGoodEdgeAcceptance_length, ih, Nat.succ_mul, Nat.add_comm]

open MultWeightedGame in
def foldedGameFromRows (k ell num den : ℕ) (w : List Bool)
    (hleft : ∀ e ∈ encodedGoodEdges k ell num den w,
      encodedFoldedVertexIndex k ell w (e.1.1, e.2.1.1.2) < (encodedFoldedVertices k ell w).length)
    (hright : ∀ e ∈ encodedGoodEdges k ell num den w,
      encodedGoodEdgeRightIndex k ell w e < (encodedFoldedRightVertices k ell w).length)
    (hmass : 0 < ((encodedGoodEdges k ell num den w).map
      (encodedGoodEdgeMultiplicity k ell num den)).sum) :
    MultWeightedGame := by
  let edges := encodedGoodEdges k ell num den w
  let acc := edges.flatMap (encodedGoodEdgeAcceptance k ell w)
  exact
    { nA := (encodedFoldedVertices k ell w).length
      nB := (encodedFoldedRightVertices k ell w).length
      sA := (supportMasks ell).length
      sB := (supportMasks (ell - 1)).length
      nE := edges.length
      leftIdx := fun i =>
        encodedFoldedVertexIndex k ell w ((edges.get i).1.1, (edges.get i).2.1.1.2)
      rightIdx := fun i => encodedGoodEdgeRightIndex k ell w (edges.get i)
      mult := fun i => encodedGoodEdgeMultiplicity k ell num den (edges.get i)
      acc := decodeAcc edges.length (supportMasks ell).length (supportMasks (ell - 1)).length acc
      leftIdx_lt := fun i => hleft _ (List.get_mem edges i)
      rightIdx_lt := fun i => hright _ (List.get_mem edges i)
      total_pos := by
        rw [← List.sum_ofFn]
        change 0 < (List.ofFn (encodedGoodEdgeMultiplicity k ell num den ∘ edges.get)).sum
        rw [← List.map_ofFn, List.ofFn_get]
        exact hmass }

open MultWeightedGame in
theorem foldedGameFromRows_encode (k ell num den : ℕ) (w : List Bool)
    (hleft : ∀ e ∈ encodedGoodEdges k ell num den w,
      encodedFoldedVertexIndex k ell w (e.1.1, e.2.1.1.2) < (encodedFoldedVertices k ell w).length)
    (hright : ∀ e ∈ encodedGoodEdges k ell num den w,
      encodedGoodEdgeRightIndex k ell w e < (encodedFoldedRightVertices k ell w).length)
    (hmass : 0 < ((encodedGoodEdges k ell num den w).map
      (encodedGoodEdgeMultiplicity k ell num den)).sum) :
    (foldedGameFromRows k ell num den w hleft hright hmass).encode =
      encodedFoldedGame k ell num den w := by
  let edges := encodedGoodEdges k ell num den w
  let acc := edges.flatMap (encodedGoodEdgeAcceptance k ell w)
  let Q := foldedGameFromRows k ell num den w hleft hright hmass
  change Q.encode = _
  have hlen : acc.length = Q.nE * (Q.sA * Q.sB) :=
    encodedGoodEdgeAcceptance_flatMap_length k ell w edges
  have htable : Q.acc = decodeAcc Q.nE Q.sA Q.sB acc := rfl
  have hacc : Q.accBits = acc := by
    apply List.ext_getElem
    · simp [accBits, hlen]
    · intro i hi hi'
      simp only [accBits, List.getElem_ofFn]
      simpa only [htable, decodeAcc, Prod.eta, Equiv.apply_symm_apply, bitAt] using
        (List.getD_eq_getElem acc false hi')
  unfold encodedFoldedGame MultWeightedGame.encode
  rw [hacc]
  simp only [flatMap_unaryFrame_eq_unaryVec]
  rfl

theorem exists_encode_eq_encodedFoldedGame (k ell num den : ℕ) (w : List Bool)
    (hleft : ∀ e ∈ encodedGoodEdges k ell num den w,
      encodedFoldedVertexIndex k ell w (e.1.1, e.2.1.1.2) < (encodedFoldedVertices k ell w).length)
    (hright : ∀ e ∈ encodedGoodEdges k ell num den w,
      encodedGoodEdgeRightIndex k ell w e < (encodedFoldedRightVertices k ell w).length)
    (hmass : 0 < ((encodedGoodEdges k ell num den w).map
      (encodedGoodEdgeMultiplicity k ell num den)).sum) :
    ∃ Q : MultWeightedGame, Q.encode = encodedFoldedGame k ell num den w :=
  ⟨_, foldedGameFromRows_encode k ell num den w hleft hright hmass⟩

theorem restrictionDigits_decode (I : BundledThreeLin) (U : Finset (Fin I.m))
    (k : ℕ) (hk : U.card = k) (ds : List ℕ) (hd : ds ∈ restrictionDigits k) :
    ∃ digits : Fin I.m → Fin 4, ((U.sort (· ≤ ·)).map fun e => (digits e).val) = ds := by
  classical
  obtain ⟨hlen, hbound⟩ := (mem_restrictionDigits k ds).mp hd
  let equiv := (U.orderIsoOfFin hk).toEquiv
  let digit (j : Fin k) : Fin 4 := ⟨ds[j.val]'(hlen.symm ▸ j.isLt),
    hbound _ (List.getElem_mem _)⟩
  let digits (e : Fin I.m) : Fin 4 := if h : e ∈ U then digit (equiv.symm ⟨e, h⟩) else 0
  refine ⟨digits, ?_⟩
  have hs : List.ofFn (fun j => (equiv j).val) = U.sort (· ≤ ·) := by
    apply List.map_injective_iff.mpr Fin.val_injective
    rw [List.map_ofFn]
    exact ofFn_sortedEquationFamily U hk
  rw [← hs, List.map_ofFn]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hi'
    simp only [List.getElem_ofFn, Function.comp_apply]
    have hj : i < k := by simpa using hi
    let j : Fin k := ⟨i, hj⟩
    change (digits (equiv j).val).val = _
    simp only [digits, (equiv j).prop, dite_true, Subtype.coe_eta, Equiv.symm_apply_apply]
    rfl

theorem encodedGoodEdges_endpoints (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (e : EncodedGoodEdge)
    (h : e ∈ encodedGoodEdges k ell num den I.encode) :
    encodedFoldedVertexIndex k ell I.encode (e.1.1, e.2.1.1.2) <
        (encodedFoldedVertices k ell I.encode).length ∧
      ∃ i : Fin (encodedFoldedRightVertices k ell I.encode).length,
        encodedGoodEdgeRightIndex k ell I.encode e = i.val ∧
          (encodedFoldedRightVertices k ell I.encode).get i =
            (encodedRightVertexAt k I.encode e.1.2, e.2.1.1.1) := by
  obtain ⟨p, _, hp⟩ := encodedGoodEdge_foldedIndex I k ell num den hthin e h
  refine ⟨hp ▸ ?_, ?_⟩
  · exact ((encodedFoldedVertexEquiv I k ell hthin).symm
      (ThreeLin.FoldedEnumerate.PClass.mk p)).isLt
  · obtain ⟨es, hes, ds, hd, hpair, _, hright, _⟩ :=
      (mem_encodedGoodEdges k ell num den I.encode e).mp h
    obtain ⟨U, hU, rfl⟩ := (mem_encodedLegitTuples_iff I k es).mp hes
    have hk := ThreeLin.card_of_mem_legitTuples hU
    obtain ⟨digits, rfl⟩ := restrictionDigits_decode I U k hk ds hd
    let V := ThreeLin.restrictVars I.inst U (fun i => restrictionChoice I i (digits i))
    let vertex : ↥(ThreeLin.varSets (Fin I.n) k) := ⟨V,
      ThreeLin.mem_varSets.mpr (hk ▸ ThreeLin.card_restrictVars_le U _)⟩
    have hkey : encodedRightVertexAt k I.encode e.1.2 =
        encodedRestrictedVariables I.encode ((U.sort (· ≤ ·)).map Fin.val)
          ((U.sort (· ≤ ·)).map fun a => (digits a).val) := by
      rw [hright, encodedRestrictedVariables_encode]
      change encodedRightVertexAt k I.encode
        (encodedRightVertexIndex k I.encode ((vertex.val.sort (· ≤ ·)).map Fin.val)) = _
      rw [encodedRightVertexIndex_sort, encodedRightVertexAt_equiv]
    let rows := encodedFoldedRightVertices k ell I.encode
    let key := (encodedRightVertexAt k I.encode e.1.2, e.2.1.1.1)
    have hm : key ∈ rows := by
      have hr := (List.mem_filter.mp hpair).1
      generalize hrec : e.2.1 = r at hr
      unfold encodedSubspacePairs at hr
      obtain ⟨lower, hlow, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨upper, hu, rfl⟩ := List.mem_map.mp hr
      apply List.mem_flatMap.mpr
      refine ⟨key.1, ?_, List.mem_map.mpr ⟨lower, ?_, ?_⟩⟩
      · change encodedRightVertexAt k I.encode e.1.2 ∈ _
        rw [hkey, encodedRestrictedVariables_encode]
        exact (mem_encodedRightVertices_sort I k vertex.val).mpr vertex.prop
      · change lower ∈ encodedCoordinateSubspaces (3 * k) (ell - 1) _ (encodedRightVertexAt k I.encode e.1.2)
        rw [hkey]
        exact hlow
      · exact Prod.ext rfl (congrArg (fun r : EncodedSubspacePair => r.1.1) hrec).symm
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    have hz : (rows.get i, i.val) ∈ rows.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)
    let test (r : PresentedVertex × ℕ) := r.1 == key
    have ht : test (rows.get i, i.val) = true := beq_iff_eq.mpr hi
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, hz, ht⟩)
    obtain ⟨hj, hrow⟩ := List.mem_zipIdx' (List.mem_of_find?_eq_some hr)
    have hmatch : test r = true := List.find?_some hr
    have he : r.1 = key := beq_iff_eq.mp hmatch
    refine ⟨⟨r.2, hj⟩, ?_, hrow.symm.trans he⟩
    change ((rows.zipIdx.find? test).getD (([], []), rows.length)).2 = r.2
    rw [hr]
    rfl

theorem exists_encode_eq_encodedFoldedGame_encode (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin)
    (hmass : 0 < ((encodedGoodEdges k ell num den I.encode).map
      (encodedGoodEdgeMultiplicity k ell num den)).sum) :
    ∃ Q : MultWeightedGame, Q.encode = encodedFoldedGame k ell num den I.encode :=
  exists_encode_eq_encodedFoldedGame k ell num den I.encode
    (fun e h => (encodedGoodEdges_endpoints I k ell num den hthin e h).1)
    (fun e h => by
      obtain ⟨i, hi, _⟩ := (encodedGoodEdges_endpoints I k ell num den hthin e h).2
      rw [hi]
      exact i.isLt) hmass

theorem exists_restrictionChoice (I : BundledThreeLin) (e : Fin I.m) (o : Option (Fin I.n))
    (ho : ∀ v, o = some v → v ∈ I.inst.vars e) :
    ∃ d : Fin 4, restrictionChoice I e d = o := by
  cases o with
  | none => exact ⟨0, by simp [restrictionChoice]⟩
  | some v =>
    let iso := (I.inst.vars e).orderIsoOfFin (I.inst.card_vars e)
    let j := iso.symm ⟨v, ho v rfl⟩
    let d : Fin 4 := ⟨j.val + 1, by have := j.isLt; omega⟩
    refine ⟨d, ?_⟩
    have hd : d.val ≠ 0 := Nat.succ_ne_zero _
    unfold restrictionChoice
    rw [dite_eq_right hd]
    congr 1
    have he := congrArg Subtype.val (iso.apply_symm_apply ⟨v, ho v rfl⟩)
    change (I.inst.vars e).orderEmbOfFin (I.inst.card_vars e) j = v at he
    simpa [d, Finset.orderEmbOfFin_apply] using he

theorem exists_restrictionChoices (I : BundledThreeLin) (U : Finset (Fin I.m))
    (p : ∀ e ∈ U, Option (Fin I.n))
    (hp : ∀ e (he : e ∈ U) v, p e he = some v → v ∈ I.inst.vars e) :
    ∃ digits : Fin I.m → Fin 4, ∀ e (he : e ∈ U), restrictionChoice I e (digits e) = p e he := by
  classical
  choose digits hdigits using fun e : ↥U => exists_restrictionChoice I e.val (p e e.prop)
    (hp e e.prop)
  exact ⟨fun e => if he : e ∈ U then digits ⟨e, he⟩ else 0,
    fun e he => by simpa only [he, dite_true] using hdigits ⟨e, he⟩⟩

open ThreeLin in
theorem restrictionWeight_pos_valid (I : BundledThreeLin) (β : ℝ) (U : Finset (Fin I.m))
    (p : ∀ e ∈ U, Option (Fin I.n)) (hw : 0 < restrictionWeight I.inst β U p) :
    ∀ e (he : e ∈ U) v, p e he = some v → v ∈ I.inst.vars e := by
  classical
  intro e he v hp
  by_contra hv
  have hz : stepWeight I.inst β e (p e he) = 0 := by
    rw [hp, stepWeight_some, ite_eq_right hv]
  have hzero : restrictionWeight I.inst β U p = 0 := by
    unfold restrictionWeight
    exact Finset.prod_eq_zero (Finset.mem_attach U ⟨e, he⟩) hz
  exact hw.ne' hzero

open Grassmann Boolean ThreeLin Cslib.BitString in
theorem exists_encodedGoodSubspacePair (I : BundledThreeLin) (k ell : ℕ)
    (U : ↥(I.inst.legitTuples k)) (digits : Fin I.m → Fin 4)
    (Lp : GrVertex (ell - 1) (Space (Fin I.n))) (L : GrVertex ell (Space (Fin I.n)))
    (hp : Lp ∈ zoomB I.inst ell U.val (fun e _ => restrictionChoice I e (digits e)))
    (hL : L ∈ zoomA I.inst ell U.val Lp)
    (hdisj : L.val ⊓ I.inst.eqSpace U.val = ⊥) :
    ∃ r : EncodedSubspacePair,
      r ∈ encodedGoodSubspacePairs k ell I.encode ((U.val.sort (· ≤ ·)).map Fin.val)
        ((U.val.sort (· ≤ ·)).map fun e => (digits e).val) ∧
      Submodule.span F2 (Set.range (decodeCoordinateFamily (ell - 1) I.n r.1.1)) = Lp.val ∧
      Submodule.span F2 (Set.range (decodeCoordinateFamily ell I.n r.1.2)) = L.val := by
  have hk := card_of_mem_legitTuples U.prop
  have hleg := legit_of_mem_legitTuples U.prop
  obtain ⟨r, ⟨hr, hrp, hrL⟩, _⟩ := existsUnique_encodedSubspacePair I k ell U.val hk hleg digits Lp L hp hL
  refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, hrp, hrL⟩
  have hn : (wirePairPrefix I.encode).length = I.n := by simp [encode, unary]
  have heq := ofFn_sortedEquationFamily U.val hk
  let es := U.val.orderEmbOfFin hk
  have hu : r.1.2 ∈ encodedCoordinateSubspaces (3 * k) ell (wirePairPrefix I.encode).length
      (encodedTupleSupport I.encode ((U.val.sort (· ≤ ·)).map Fin.val)) := by
    unfold encodedSubspacePairs at hr
    obtain ⟨lower, _, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨upper, hu, rfl⟩ := List.mem_map.mp hr
    exact (List.mem_filter.mp hu).1
  rw [hn] at hu
  obtain ⟨hlen, hind, hrow⟩ := mem_encodedCoordinateSubspaces_basis (3 * k) ell I.n _ _ hu
  have he := encode_decodeCoordinateFamily ell I.n r.1.2 hlen fun row hm => (hrow row hm).1
  let basis := decodeCoordinateFamily ell I.n r.1.2
  change encodedBasisValid k ell (wirePairPrefix I.encode).length
    (encodedEquationRows (wirePairPrefix I.encode).length I.encode ((U.val.sort (· ≤ ·)).map Fin.val))
    r.1.2 = true
  rw [hn, ← heq, encodedEquationRows_encode, ← he, encodedBasisValid_iff]
  refine ⟨?_, ?_⟩
  · intro c hc
    exact funext ((Fintype.linearIndependent_iff.mp
      ((encodedBasisIndependent_iff basis).mp (he.symm ▸ hind))) c hc)
  · intro c d hd
    have hleft : (∑ j, c j • basis j) ∈ L.val :=
      hrL ▸ (Submodule.mem_span_range_iff_exists_fun F2).mpr ⟨c, rfl⟩
    have hright : (∑ j, d j • I.inst.eqVec (es j)) ∈ I.inst.eqSpace U.val :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (I.inst.eqVec_mem_eqSpace (Finset.orderEmbOfFin_mem U.val hk j))
    have hmem : (∑ j, c j • basis j) ∈ L.val ⊓ I.inst.eqSpace U.val := ⟨hleft, hd.symm ▸ hright⟩
    rwa [hdisj, Submodule.mem_bot] at hmem

open Grassmann Boolean ThreeLin in
theorem exists_encodedGoodEdge_of_valid (I : BundledThreeLin) (k ell num den : ℕ)
    (hd : 0 < den) (hn : num ≤ den) (x : EdgeIndex (Fin I.n) (Fin I.m) ell)
    (hx : x ∈ goodEdges I.inst ell k)
    (hv : I.inst.ValidRestriction x.1.1 (toRestriction x.1.1 x.1.2)) :
    ∃ e ∈ encodedGoodEdges k ell num den I.encode,
      e.1.1 = (x.1.1.sort (· ≤ ·)).map Fin.val ∧
      encodedRightVertexAt k I.encode e.1.2 =
        ((restrVars I.inst x.1.1 x.1.2).sort (· ≤ ·)).map Fin.val ∧
      Submodule.span F2 (Set.range (decodeCoordinateFamily (ell - 1) I.n e.2.1.1.1)) = x.2.1.val ∧
      Submodule.span F2 (Set.range (decodeCoordinateFamily ell I.n e.2.1.1.2)) = x.2.2.val ∧
      (e.2.2.1 : ℝ) / e.2.2.2 = edgeWeight I.inst ((num : ℝ) / den) ell k x := by
  classical
  obtain ⟨⟨U, p⟩, Lp, L⟩ := x
  obtain ⟨hs, hdisj⟩ := Finset.mem_filter.mp hx
  obtain ⟨hi, hp, hL⟩ := Finset.mem_filter.mp hs
  have hU : U ∈ I.inst.legitTuples k :=
    (Finset.mem_sigma.mp (Finset.mem_product.mp hi).1).1
  obtain ⟨digits, hdigits⟩ := exists_restrictionChoices I U p
    (fun e he v h => hv e he v (by simpa [toRestriction, he] using h))
  have hdigit : (fun e he => restrictionChoice I e (digits e) :
      ∀ e ∈ U, Option (Fin I.n)) = p := funext fun e => funext (hdigits e)
  let U' : ↥(I.inst.legitTuples k) := ⟨U, hU⟩
  obtain ⟨r, hr, hrp, hrL⟩ := exists_encodedGoodSubspacePair I k ell U' digits Lp L
    (hdigit.symm ▸ hp) hL hdisj
  let es := (U.sort (· ≤ ·)).map Fin.val
  let ds := (U.sort (· ≤ ·)).map fun e => (digits e).val
  let e : EncodedGoodEdge := ((es, encodedRightVertexIndex k I.encode
    (encodedRestrictedVariables I.encode es ds)),
    (r, (restrictionNumerator num den ds, encodedEdgeDenominator k den I.encode r)))
  have hds : ds ∈ restrictionDigits k := by
    apply (mem_restrictionDigits k ds).mpr
    refine ⟨by simp [ds, card_of_mem_legitTuples hU], ?_⟩
    intro d hm
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
    exact (digits j).isLt
  refine ⟨e, (mem_encodedGoodEdges k ell num den I.encode e).mpr
    ⟨es, (mem_encodedLegitTuples_sort I k U).mpr hU, ds, hds, hr, rfl, rfl, rfl⟩,
    rfl, ?_, hrp, hrL, ?_⟩
  · change encodedRightVertexAt k I.encode
        (encodedRightVertexIndex k I.encode (encodedRestrictedVariables I.encode es ds)) =
      ((restrVars I.inst U p).sort (· ≤ ·)).map Fin.val
    rw [← hdigit, restrVars_restrictionChoice]
    dsimp only [es, ds]
    rw [encodedRestrictedVariables_encode]
    let c := fun e => restrictionChoice I e (digits e)
    let v : ↥(varSets (Fin I.n) k) := ⟨restrictVars I.inst U c,
      mem_varSets.mpr (card_of_mem_legitTuples hU ▸ card_restrictVars_le U c)⟩
    change encodedRightVertexAt k I.encode
      (encodedRightVertexIndex k I.encode ((v.val.sort (· ≤ ·)).map Fin.val)) = _
    rw [encodedRightVertexIndex_sort, encodedRightVertexAt_equiv]
  ·
    obtain ⟨x, hx, hxp, hxL, he⟩ := encodedSubspacePair_weight I k ell num den hd hn U' digits r
      (List.mem_filter.mp hr).1
    have hxe : x = (⟨U, p⟩, Lp, L) :=
      Prod.ext (hx.trans (congrArg (Sigma.mk U) hdigit))
        (Prod.ext (Subtype.ext (hxp.trans hrp)) (Subtype.ext (hxL.trans hrL)))
    exact hxe ▸ he

open Grassmann Boolean ThreeLin in
theorem exists_encodedGoodEdge_of_pos (I : BundledThreeLin) (k ell num den : ℕ)
    (hd : 0 < den) (hn : num ≤ den) (x : EdgeIndex (Fin I.n) (Fin I.m) ell)
    (hx : x ∈ goodEdges I.inst ell k)
    (hw : 0 < edgeWeight I.inst ((num : ℝ) / den) ell k x) :
    ∃ e ∈ encodedGoodEdges k ell num den I.encode,
      (e.2.2.1 : ℝ) / e.2.2.2 = edgeWeight I.inst ((num : ℝ) / den) ell k x := by
  classical
  have hw' : 0 < restrictionWeight I.inst ((num : ℝ) / den) x.1.1 x.1.2 := by
    by_contra h
    have h0 : 0 ≤ (num : ℝ) / den := by positivity
    have h1 : (num : ℝ) / den ≤ 1 := (div_le_one (by exact_mod_cast hd)).mpr (by exact_mod_cast hn)
    have hz := le_antisymm (le_of_not_gt h) (restrictionWeight_nonneg h0 h1 x.1.1 x.1.2)
    simp [edgeWeight, hz] at hw
  have hv : I.inst.ValidRestriction x.1.1 (toRestriction x.1.1 x.1.2) := by
    intro e he v h
    exact restrictionWeight_pos_valid I _ _ _ hw' e he v (by simpa [toRestriction, he] using h)
  obtain ⟨e, he, _, _, _, _, hw⟩ := exists_encodedGoodEdge_of_valid I k ell num den hd hn x hx hv
  exact ⟨e, he, hw⟩

open ThreeLin in
theorem encodedFoldedGame_mass_pos (I : BundledThreeLin) (k ell num den : ℕ)
    (hd : 0 < den) (hn : num ≤ den) (hne : (I.inst.legitTuples k).Nonempty)
    (hlk : ell + 2 < k) :
    0 < ((encodedGoodEdges k ell num den I.encode).map
      (encodedGoodEdgeMultiplicity k ell num den)).sum := by
  classical
  have hβ : (num : ℝ) / den ≤ 1 := (div_le_one (by exact_mod_cast hd)).mpr (by exact_mod_cast hn)
  have hmass := goodMass_pos (inst := I.inst) (β := (num : ℝ) / den)
    (by positivity) hβ hne (by omega : ell ≤ k) hlk
  have hx : ∃ x ∈ goodEdges I.inst ell k, 0 < edgeWeight I.inst ((num : ℝ) / den) ell k x := by
    by_contra! hx
    exact (not_lt_of_ge (Finset.sum_nonpos hx)) hmass
  obtain ⟨x, hx, hw⟩ := hx
  obtain ⟨e, he, hweight⟩ := exists_encodedGoodEdge_of_pos I k ell num den hd hn x hx hw
  have hscale : 0 < encodedGameScale k ell den I.encode := by
    obtain ⟨es, hes, _, _, _, _, _, _⟩ := (mem_encodedGoodEdges k ell num den I.encode e).mp he
    have hlen := List.length_pos_of_mem hes
    unfold encodedGameScale windowScale
    positivity
  have hpos : 0 < encodedGoodEdgeMultiplicity k ell num den e := by
    have hh := encodedGoodEdgeMultiplicity_eq_scaled k ell num den hd I.encode e he
    rw [hweight] at hh
    exact_mod_cast (hh ▸ (mul_pos hw (by exact_mod_cast hscale)))
  have hm := List.mem_map_of_mem (f := encodedGoodEdgeMultiplicity k ell num den) he
  generalize ((encodedGoodEdges k ell num den I.encode).map
    (encodedGoodEdgeMultiplicity k ell num den)) = rows at hm ⊢
  induction rows with
  | nil => simp at hm
  | cons a rows ih =>
    rw [List.mem_cons] at hm
    rcases hm with heq | hm
    · simp only [List.sum_cons]
      omega
    · have := ih hm
      simp only [List.sum_cons]
      omega

theorem encodedFoldedGame_decodes (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (hd : 0 < den) (hn : num ≤ den)
    (hne : (I.inst.legitTuples k).Nonempty) (hlk : ell + 2 < k) :
    ∃ Q : MultWeightedGame, Q.encode = encodedFoldedGame k ell num den I.encode ∧
      MultWeightedGame.decode? (encodedFoldedGame k ell num den I.encode) = some Q := by
  obtain ⟨Q, hQ⟩ := exists_encode_eq_encodedFoldedGame_encode I k ell num den hthin
    (encodedFoldedGame_mass_pos I k ell num den hd hn hne hlk)
  exact ⟨Q, hQ, hQ ▸ Q.decode?_encode⟩

theorem supportMasks_length (d : ℕ) : (supportMasks d).length = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h (rows : List (List Bool)) :
        (rows.flatMap fun tail => [false :: tail, true :: tail]).length = rows.length * 2 := by
      induction rows with
      | nil => rfl
      | cons a rows h =>
        simp [h, Nat.succ_mul, Nat.add_comm]
        omega
    rw [supportMasks, h, ih, pow_succ]

theorem supportMasks_nodup (d : ℕ) : (supportMasks d).Nodup := by
  induction d with
  | zero => simp [supportMasks]
  | succ d ih =>
    rw [supportMasks, List.nodup_flatMap]
    refine ⟨fun a _ => by simp, ih.imp ?_⟩
    intro a b hab row ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with h | h <;> simp_all

theorem getD_flatMap_fixedWidth {A B : Type} (rows : List A) (f : A → List B)
    (width : ℕ) (hwidth : ∀ a ∈ rows, (f a).length = width)
    (i : Fin rows.length) (j : Fin width) (fallback : B) :
    (rows.flatMap f).getD (i.val * width + j.val) fallback =
      (f (rows.get i)).getD j.val fallback := by
  induction rows with
  | nil => exact Fin.elim0 i
  | cons a rows ih =>
    have ha := hwidth a (List.mem_cons_self)
    refine Fin.cases ?_ (fun i => ?_) i
    · change ((f a ++ rows.flatMap f)[0 * width + j.val]?).getD fallback =
        ((f a)[j.val]?).getD fallback
      rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (ha.symm ▸ j.isLt)]
    · change ((f a ++ rows.flatMap f)[(i.val + 1) * width + j.val]?).getD fallback =
        ((f (rows.get i))[j.val]?).getD fallback
      rw [List.getElem?_append_right (by rw [ha, Nat.add_mul, Nat.one_mul]; omega)]
      have hindex : (i.val + 1) * width + j.val - (f a).length = i.val * width + j.val := by
        rw [ha, Nat.add_mul, Nat.one_mul]
        omega
      rw [hindex]
      exact ih (fun b hb => hwidth b (List.mem_cons_of_mem _ hb)) i

theorem encodedGoodEdgeAcceptance_getD (k ell : ℕ) (w : List Bool) (edge : EncodedGoodEdge)
    (a : Fin (supportMasks ell).length) (b : Fin (supportMasks (ell - 1)).length) :
    (encodedGoodEdgeAcceptance k ell w edge).getD
        (a.val * (supportMasks (ell - 1)).length + b.val) false =
      (encodedApplyGoodEdge k ell w edge ((supportMasks ell).get a) ==
        (supportMasks (ell - 1)).get b) := by
  unfold encodedGoodEdgeAcceptance
  rw [getD_flatMap_fixedWidth _ _ _ (fun _ _ => List.length_map _) a b false]
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using b.isLt), List.getElem_map]
  rfl

theorem decodeAcc_encodedGoodEdges (k ell : ℕ) (w : List Bool) (rows : List EncodedGoodEdge)
    (i : Fin rows.length) (a : Fin (supportMasks ell).length)
    (b : Fin (supportMasks (ell - 1)).length) :
    MultWeightedGame.decodeAcc rows.length (supportMasks ell).length (supportMasks (ell - 1)).length
        (rows.flatMap (encodedGoodEdgeAcceptance k ell w)) i a b =
      (encodedApplyGoodEdge k ell w (rows.get i) ((supportMasks ell).get a) ==
        (supportMasks (ell - 1)).get b) := by
  let width := (supportMasks ell).length * (supportMasks (ell - 1)).length
  let j : Fin width := finProdFinEquiv (a, b)
  change (rows.flatMap (encodedGoodEdgeAcceptance k ell w)).getD (j.val + width * i.val) false = _
  rw [Nat.add_comm j.val, Nat.mul_comm width]
  rw [getD_flatMap_fixedWidth rows _ width
    (fun edge _ => encodedGoodEdgeAcceptance_length k ell w edge) i j false]
  change (encodedGoodEdgeAcceptance k ell w (rows.get i)).getD
    (b.val + (supportMasks (ell - 1)).length * a.val) false = _
  rw [Nat.add_comm b.val, Nat.mul_comm (supportMasks (ell - 1)).length]
  exact encodedGoodEdgeAcceptance_getD k ell w (rows.get i) a b

open Cslib.BitString in
/-- The label numbering used by the serialized acceptance table. -/
noncomputable def supportMaskLabelEquiv (d : ℕ) :
    {f : Fin (supportMasks d).length ≃ (Fin d → ZMod 2) //
      ∀ i, List.ofFn ((toZModSpace (Fin d)).symm (f i)) = (supportMasks d).get i} := by
  let rows := supportMasks d
  let decode (i : Fin rows.length) :=
    toZModSpace (Fin d) (fun j => (rows.get i).getD j.val false)
  have hround (i : Fin rows.length) :
      List.ofFn ((toZModSpace (Fin d)).symm (decode i)) = rows.get i := by
    have hlen := (mem_supportMasks (rows.get i) d).mp (List.get_mem rows i)
    simp only [decode, LinearEquiv.symm_apply_apply]
    apply List.ext_getElem
    · rw [List.length_ofFn]
      exact hlen.symm
    · intro j _ hj
      rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hj]
  have hinj : Function.Injective decode := by
    intro i j he
    apply (supportMasks_nodup d).injective_get
    rw [← hround i, ← hround j, he]
  have hsurj : Function.Surjective decode := by
    intro v
    have hmem : List.ofFn ((toZModSpace (Fin d)).symm v) ∈ rows :=
      (mem_supportMasks _ d).mpr List.length_ofFn
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    exact ⟨i, (toZModSpace (Fin d)).symm.injective
      (List.ofFn_injective ((hround i).trans hi))⟩
  exact ⟨Equiv.ofBijective decode ⟨hinj, hsurj⟩, hround⟩

open Grassmann ThreeLin Boolean Cslib.BitString in
/-- Decode a label as a linear functional in a given subspace basis. -/
noncomputable def supportMaskLocalFunEquiv {n d : ℕ}
    (S : Submodule F2 (Space (Fin n))) (basis : Module.Basis (Fin d) F2 S) :
    {f : Fin (supportMasks d).length ≃ LocalFun S //
      ∀ i, (List.ofFn fun j => bitEquiv (f i (basis j))) = (supportMasks d).get i} := by
  let labels := supportMaskLabelEquiv d
  let chart := basis.constr F2 (M' := F2)
  refine ⟨labels.val.trans chart.toEquiv, fun i => ?_⟩
  have h (j : Fin d) : chart (labels.val i) (basis j) = labels.val i j :=
    basis.constr_basis F2 (labels.val i) j
  change (List.ofFn fun j => bitEquiv (chart (labels.val i) (basis j))) = _
  simp only [h]
  exact labels.prop i

open ThreeLin Boolean in
theorem encodedFoldedRightVertex_decode (I : BundledThreeLin) (k ell : ℕ)
    (row : PresentedVertex) (h : row ∈ encodedFoldedRightVertices k ell I.encode) :
    ∃ b : BVertex (Fin I.n) ell,
      b.V ∈ varSets (Fin I.n) k ∧
      row.1 = (b.V.sort (· ≤ ·)).map Fin.val ∧
      b.L = Submodule.span F2 (Set.range (decodeCoordinateFamily (ell - 1) I.n row.2)) := by
  obtain ⟨vs, hv, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨basis, hb, rfl⟩ := List.mem_map.mp hm
  obtain ⟨V, hV, rfl⟩ := (mem_encodedRightVertices_iff I k vs).mp hv
  have hn : (wirePairPrefix I.encode).length = I.n := by simp [encode, unary]
  rw [hn] at hb
  have hs := encodedCoordinateSubspace_span (3 * k) (ell - 1) I.n _ basis hb
  let b : BVertex (Fin I.n) ell :=
    ⟨V, _, hs.1, fun v hv => mem_coordSpace.mpr fun i hi =>
      hs.2 v hv i (by simpa [Finset.mem_sort, Fin.val_inj] using hi)⟩
  exact ⟨b, hV, rfl, rfl⟩

open ThreeLin Boolean in
theorem existsUnique_encodedFoldedRightVertex (I : BundledThreeLin) (k ell : ℕ)
    (b : BVertex (Fin I.n) ell) (hb : b.V ∈ varSets (Fin I.n) k) :
    ∃! row : PresentedVertex, row ∈ encodedFoldedRightVertices k ell I.encode ∧
      row.1 = (b.V.sort (· ≤ ·)).map Fin.val ∧
      Submodule.span F2 (Set.range (decodeCoordinateFamily (ell - 1) I.n row.2)) = b.L := by
  let support := (b.V.sort (· ≤ ·)).map Fin.val
  have hs : support ∈ encodedRightVertices k I.encode := (mem_encodedRightVertices_sort I k b.V).mpr hb
  have hn : (wirePairPrefix I.encode).length = I.n := by simp [encode, unary]
  have hsize : support.length ≤ 3 * k := by
    simpa [support] using (mem_varSets.mp hb)
  obtain ⟨basis, ⟨hm, hspan⟩, hunique⟩ :=
    existsUnique_encodedCoordinateSubspace_of_submodule (3 * k) (ell - 1) I.n support
      hsize b.L b.finrank_L (fun v hv i hi =>
        mem_coordSpace.mp (b.L_le hv) i (fun hm =>
          hi (List.mem_map.mpr ⟨i, (Finset.mem_sort _).mpr hm, rfl⟩)))
  refine ⟨(support, basis), ⟨?_, rfl, hspan⟩, ?_⟩
  · exact List.mem_flatMap.mpr ⟨support, hs, List.mem_map.mpr ⟨basis, hn.symm ▸ hm, rfl⟩⟩
  · rintro row ⟨hr, hr₁, hr₂⟩
    obtain ⟨vs, _, hv⟩ := List.mem_flatMap.mp hr
    obtain ⟨other, ho, rfl⟩ := List.mem_map.mp hv
    change vs = support at hr₁
    subst vs
    exact Prod.ext rfl (hunique other ⟨hn ▸ ho, hr₂⟩)

theorem encodedFoldedRightVertices_nodup (k ell : ℕ) (w : List Bool) :
    (encodedFoldedRightVertices k ell w).Nodup := by
  unfold encodedFoldedRightVertices
  rw [List.nodup_flatMap]
  refine ⟨fun vs _ => ?_, (encodedRightVertices_nodup k w).imp ?_⟩
  · exact (encodedCoordinateSubspaces_nodup _ _ _ _).map
      (fun _ _ h => congrArg Prod.snd h)
  · intro a b hne row ha hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, he⟩ := List.mem_map.mp hb
    exact hne (congrArg Prod.fst he).symm

open ThreeLin Boolean in
/-- Number the mathematical right vertices by their serialized rows. -/
noncomputable def encodedFoldedRightVertexEquiv (I : BundledThreeLin) (k ell : ℕ) :
    Fin (encodedFoldedRightVertices k ell I.encode).length ≃
      {b : BVertex (Fin I.n) ell // b.V ∈ varSets (Fin I.n) k} := by
  let rows := encodedFoldedRightVertices k ell I.encode
  let h (i : Fin rows.length) :=
    encodedFoldedRightVertex_decode I k ell (rows.get i) (List.get_mem rows i)
  let decode (i : Fin rows.length) : {b : BVertex (Fin I.n) ell // b.V ∈ varSets (Fin I.n) k} :=
    ⟨(h i).choose, (h i).choose_spec.1⟩
  refine Equiv.ofBijective decode ⟨?_, ?_⟩
  · intro i j hij
    have hb : (h i).choose = (h j).choose := congrArg Subtype.val hij
    obtain ⟨r, _, hr⟩ := existsUnique_encodedFoldedRightVertex I k ell (h i).choose (h i).choose_spec.1
    apply (encodedFoldedRightVertices_nodup k ell I.encode).injective_get
    exact (hr _ ⟨List.get_mem rows i, (h i).choose_spec.2.1, (h i).choose_spec.2.2.symm⟩).trans
      (hr _ ⟨List.get_mem rows j, hb.symm ▸ (h j).choose_spec.2.1, hb.symm ▸ (h j).choose_spec.2.2.symm⟩).symm
  · intro b
    obtain ⟨r, ⟨hr, hV, hL⟩, _⟩ := existsUnique_encodedFoldedRightVertex I k ell b.val b.prop
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
    refine ⟨i, Subtype.ext (BVertex.ext' ?_ ?_)⟩
    · have hs := (h i).choose_spec.2.1.symm.trans ((congrArg Prod.fst hi).trans hV)
      have he := List.map_injective_iff.mpr Fin.val_injective hs
      ext x
      rw [← Finset.mem_sort (· ≤ ·), he, Finset.mem_sort]
    · exact (h i).choose_spec.2.2.trans ((congrArg
        (fun r : PresentedVertex => Submodule.span F2 (Set.range
          (decodeCoordinateFamily (ell - 1) I.n r.2))) hi).trans hL)

open ThreeLin Boolean in
theorem encodedFoldedRightVertexEquiv_spec (I : BundledThreeLin) (k ell : ℕ)
    (i : Fin (encodedFoldedRightVertices k ell I.encode).length) :
    let b := (encodedFoldedRightVertexEquiv I k ell i).val
    let row := (encodedFoldedRightVertices k ell I.encode).get i
    row.1 = (b.V.sort (· ≤ ·)).map Fin.val ∧
      b.L = Submodule.span F2 (Set.range (decodeCoordinateFamily (ell - 1) I.n row.2)) := by
  let rows := encodedFoldedRightVertices k ell I.encode
  exact (encodedFoldedRightVertex_decode I k ell (rows.get i) (List.get_mem rows i)).choose_spec.2

open ThreeLin Boolean in
theorem encodedFoldedRightVertexEquiv_basis (I : BundledThreeLin) (k ell : ℕ)
    (i : Fin (encodedFoldedRightVertices k ell I.encode).length) :
    let b := (encodedFoldedRightVertexEquiv I k ell i).val
    let row := (encodedFoldedRightVertices k ell I.encode).get i
    ∃ basis : Module.Basis (Fin (ell - 1)) F2 b.L, ∀ j,
      (basis j).val = decodeCoordinateFamily (ell - 1) I.n row.2 j := by
  let rows := encodedFoldedRightVertices k ell I.encode
  let b := (encodedFoldedRightVertexEquiv I k ell i).val
  let row := rows.get i
  let vectors := decodeCoordinateFamily (ell - 1) I.n row.2
  have hs : b.L = Submodule.span F2 (Set.range vectors) :=
    (encodedFoldedRightVertexEquiv_spec I k ell i).2
  have hn : (wirePairPrefix I.encode).length = I.n := by simp [encode, unary]
  have hmem : row.2 ∈ encodedCoordinateSubspaces (3 * k) (ell - 1) I.n row.1 := by
    have hm : row ∈ rows := List.get_mem rows i
    obtain ⟨vs, _, hv⟩ := List.mem_flatMap.mp hm
    obtain ⟨basis, hb, he⟩ := List.mem_map.mp hv
    rw [← he]
    exact hn ▸ hb
  obtain ⟨hlen, hind, hrow⟩ := mem_encodedCoordinateSubspaces_basis (3 * k) (ell - 1) I.n _ _ hmem
  have he := encode_decodeCoordinateFamily (ell - 1) I.n row.2 hlen fun r hr => (hrow r hr).1
  have hli : LinearIndependent F2 vectors := (encodedBasisIndependent_iff vectors).mp (he.symm ▸ hind)
  change ∃ basis : Module.Basis (Fin (ell - 1)) F2 b.L, ∀ j, (basis j).val = vectors j
  rw [hs]
  exact ⟨Module.Basis.span hli, Module.Basis.coe_span_apply hli⟩

open ThreeLin ThreeLin.FoldedEnumerate Boolean in
theorem encodedFoldedLeftVertex_basis (I : BundledThreeLin) (k ell : ℕ)
    (hthin : I.inst.PairwiseThin) (i : Fin (encodedFoldedVertices k ell I.encode).length) :
    ∃ q : PVertex I.inst k ell,
      encodePresentedVertex q = encodedFoldedVertexAt k ell I.encode i ∧
      PClass.mk q = encodedFoldedVertexEquiv I k ell hthin i ∧
      let reduced := fun j => q.basis j + I.inst.reduction q.U (q.basis j)
      ∃ basis : Module.Basis (Fin ell) F2 (Submodule.span F2 (Set.range reduced)),
        ∀ j, (basis j).val = reduced j := by
  obtain ⟨q, he, hc⟩ := encodedFoldedVertexAt_class I k ell hthin i
  have hli := reducedPresentedBasis_independent q
  exact ⟨q, he, hc, Module.Basis.span hli, Module.Basis.coe_span_apply hli⟩

open Grassmann ThreeLin ThreeLin.FoldedEnumerate Boolean in
theorem reducedPresentedBasis_labelEquiv {I : BundledThreeLin} {k ell : ℕ}
    (hthin : I.inst.PairwiseThin) (q : PVertex I.inst k ell)
    (c : FoldedVertex hthin k ell)
    (hc : (FoldedVertex.mk q.toAVertex : FoldedVertex hthin k ell) = c) :
    let R := Submodule.span F2 (Set.range (fun j => q.basis j + I.inst.reduction q.U (q.basis j)))
    ∃ (hR : R ⊓ I.inst.eqSpace q.U = ⊥) (hL : q.L ≤ R ⊔ I.inst.eqSpace q.U)
      (e : LocalFun R ≃ LocalFun c.repSpace),
        ∀ σ, FoldedVertex.unfold (e σ) hc = unfoldAt hR σ hL := by
  intro R
  have hs : R ⊔ I.inst.eqSpace q.U = q.L ⊔ I.inst.eqSpace q.U :=
    span_reducedBasis_sup_eq I q.U q.basis
  have hr : Module.finrank F2 R = Module.finrank F2 q.L := by
    dsimp only [R]
    rw [finrank_span_eq_card (reducedPresentedBasis_independent q), Fintype.card_fin, q.finrank_L]
  have hR : R ⊓ I.inst.eqSpace q.U = ⊥ :=
    inf_eq_bot_of_sup_eq hs.symm hr q.L_inf
  have hL : q.L ≤ R ⊔ I.inst.eqSpace q.U := hs.symm ▸ le_sup_left
  let ea := Equiv.ofBijective (fun σ : LocalFun R => unfoldAt hR σ hL)
    (FoldedEdge.unfoldAt_bijective hR hL hs.le hr)
  let eb := Equiv.ofBijective (fun σ : LocalFun c.repSpace => FoldedVertex.unfold σ hc)
    (FoldedEdge.unfold_bijective hc)
  exact ⟨hR, hL, ea.trans eb.symm, fun σ => eb.apply_symm_apply (ea σ)⟩

open Grassmann ThreeLin ThreeLin.FoldedEnumerate Boolean in
theorem reducedPresentedBasis_unfold_agree {I : BundledThreeLin} {k ell : ℕ}
    (hthin : I.inst.PairwiseThin) (q : PVertex I.inst k ell)
    (c : FoldedVertex hthin k ell)
    (hq : (FoldedVertex.mk q.toAVertex : FoldedVertex hthin k ell) = c)
    (a : AVertex I.inst k ell) (ha : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c)
    (R : Submodule F2 (Space (Fin I.n))) (hR : R ⊔ q.toAVertex.H = q.L ⊔ q.toAVertex.H)
    (hRq : R ⊓ q.toAVertex.H = ⊥) (hRa : R ⊓ a.H = ⊥)
    (hqle : q.L ≤ R ⊔ q.toAVertex.H) (hale : a.L ≤ R ⊔ a.H)
    (σ : LocalFun R) (τ : LocalFun c.repSpace)
    (hagree : FoldedVertex.unfold τ hq = unfoldAt hRq σ hqle) :
    FoldedVertex.unfold τ ha = unfoldAt hRa σ hale := by
  classical
  let H := q.toAVertex.H ⊔ a.H
  let S := c.repSpace ⊔ H
  have hqH : q.toAVertex.H ≤ H := le_sup_left
  have haH : a.H ≤ H := le_sup_right
  have hpos : c.repSpace ⊓ H = ⊥ := generalPosition c _ _ hq ha
  have hsep := separated_union hthin q.legit a.legit q.legitB a.legitB
  obtain ⟨w, hw⟩ := exists_witness_of_separated I.inst hsep
  let F : LocalFun S := extend hpos τ (globalRes (dotFun w) H)
  have hRs : R ≤ S := by
    calc
      R ≤ R ⊔ q.toAVertex.H := le_sup_left
      _ = q.L ⊔ q.toAVertex.H := hR
      _ = c.repSpace ⊔ q.toAVertex.H := FoldedVertex.sup_eq_of_mk_eq hq
      _ ≤ S := sup_le_sup_left hqH _
  have compare (b : AVertex I.inst k ell)
      (hb : (FoldedVertex.mk b : FoldedVertex hthin k ell) = c)
      (hbH : b.H ≤ H) (hRb : R ⊓ b.H = ⊥) (hble : b.L ≤ R ⊔ b.H)
      (hw' : ∀ e ∈ b.U, dotFun w (I.inst.eqVec e) = I.inst.rhs e) :
      FoldedVertex.unfold τ hb = unfoldAt hRb (resLE hRs F) hble := by
    have hh : b.H ≤ S := hbH.trans le_sup_right
    have hsup : R ⊔ b.H ≤ S := sup_le hRs hh
    have hfun : unfoldFull hRb (resLE hRs F) = resLE hsup F := by
      unfold unfoldFull
      refine (eq_extend hRb _ _ _ ?_ ?_).symm
      · rw [resLE_trans]
      · rw [resLE_trans]
        change resLE (hbH.trans (le_sup_right : H ≤ S))
          (extend hpos τ (globalRes (dotFun w) H)) = _
        rw [← resLE_trans hbH (le_sup_right : H ≤ S), extend_restrict_right, resLE_globalRes]
        exact globalRes_eq_eqFun I.inst b.legit hw'
    rw [FoldedVertex.unfold, unfoldAt, unfoldAt, hfun, resLE_trans,
      unfoldFull_eq_resLE_joint b.legit hbH (FoldedVertex.repSpace_inf hb) hpos τ hw', resLE_trans]
  have hq' := compare q.toAVertex hq hqH hRq hqle
    (fun e he => hw e (Finset.mem_union_left _ he))
  have hσ : resLE hRs F = σ :=
    FoldedEdge.unfoldAt_injective hRq hqle hR.le (hq'.symm.trans hagree)
  rw [← hσ]
  exact compare a ha haH hRa hale (fun e he => hw e (Finset.mem_union_right _ he))

open Grassmann ThreeLin ThreeLin.FoldedEnumerate Boolean Cslib.BitString in
theorem encodedApplyGoodEdge_eq_unfoldAt (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (edge : EncodedGoodEdge)
    (he : edge ∈ encodedGoodEdges k ell num den I.encode)
    (q : PVertex I.inst k ell)
    (hq : encodePresentedVertex q = encodedFoldedVertexAt k ell I.encode
      (encodedFoldedVertexIndex k ell I.encode (edge.1.1, edge.2.1.1.2)))
    (a : AVertex I.inst k ell) (htuple : edge.1.1 = (a.U.sort (· ≤ ·)).map Fin.val)
    (hfold : FoldRel q.toAVertex a)
    (D : Submodule F2 (Space (Fin I.n))) (hD : D ≤ a.L)
    (basis : Fin (ell - 1) → D)
    (hbasis : edge.2.1.1.1 =
      List.ofFn (fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (basis j).val))) :
    let red := fun j => q.basis j + I.inst.reduction q.U (q.basis j)
    let R := Submodule.span F2 (Set.range red)
    let r : Fin ell → R := fun j => ⟨red j, Submodule.subset_span ⟨j, rfl⟩⟩
    let hR : R ⊓ a.H = ⊥ := reducedPresentedBasis_inf_of_foldRel q a hthin hfold
    let hL : a.L ≤ R ⊔ a.H :=
      (reducedPresentedBasis_sup_of_foldRel q a hthin hfold) ▸ le_sup_left
    ∀ σ : LocalFun R,
      encodedApplyGoodEdge k ell I.encode edge (List.ofFn fun j => bitEquiv (σ (r j))) =
        List.ofFn (fun j => bitEquiv (resLE hD (unfoldAt hR σ hL) (basis j))) := by
  intro red R r hR hL σ
  let inSup (j : Fin (ell - 1)) : ↥(R ⊔ a.H) :=
    ⟨(basis j).val, hL (hD (basis j).prop)⟩
  have hs := encodedGoodEdgeProjection_spec I k ell num den hthin edge he
  dsimp only at hs
  rw [← hq] at hs
  have hr : (encodePresentedVertex q).2.map
      (encodedReducedVector I.encode (encodePresentedVertex q).1) =
      List.ofFn (fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (red j))) :=
    encodedReducedBasis_encode I q.U q.basis
  rw [hr, htuple, ← ofFn_sortedEquationFamily a.U a.card_U, encodedEquationRows_encode, hbasis] at hs
  let enc (v : Space (Fin I.n)) := List.ofFn ((toZModSpace (Fin I.n)).symm v)
  have happ : (List.ofFn fun j => enc (red j)) ++
      (List.ofFn fun j => enc (I.inst.eqVec (a.U.orderEmbOfFin a.card_U j))) =
      List.ofFn (fun j => enc (Fin.append red (fun i => I.inst.eqVec (a.U.orderEmbOfFin a.card_U i)) j)) := by
    simpa only [List.map_ofFn, List.map_append, Function.comp_def] using
      (congrArg (List.map enc) (List.ofFn_fin_append red
        (fun i => I.inst.eqVec (a.U.orderEmbOfFin a.card_U i)))).symm
  change List.Forall₂ (fun coeff word => coeff.length = ell + k ∧
    listXorSelected I.n coeff ((List.ofFn fun j => enc (red j)) ++
      List.ofFn (fun j => enc (I.inst.eqVec (a.U.orderEmbOfFin a.card_U j)))) = word)
    _ (List.ofFn fun j => enc (inSup j).val) at hs
  have hmap : (List.ofFn inSup).map (fun v => enc v.val) = List.ofFn (fun j => enc (inSup j).val) :=
    List.map_ofFn
  rw [happ, ← hmap] at hs
  have hf := encodedApplyGoodEdge_eq_unfoldFull I k ell edge a.U a.card_U a.legit htuple
    R hR σ r (List.ofFn inSup) (List.forall₂_map_right_iff.mp hs)
  rw [hf, List.map_ofFn]
  rfl

theorem restrictionChoice_injective (I : BundledThreeLin) (e : Fin I.m) :
    Function.Injective (restrictionChoice I e) := by
  intro a b h
  by_cases ha : a.val = 0
  · by_cases hb : b.val = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp [restrictionChoice, ha, hb] at h
  · by_cases hb : b.val = 0
    · simp [restrictionChoice, ha, hb] at h
    · unfold restrictionChoice at h
      rw [dite_eq_right ha, dite_eq_right hb] at h
      have he := (I.inst.vars e).orderEmbOfFin rfl |>.injective (Option.some.inj h)
      have hn := congrArg Fin.val he
      exact Fin.ext (by dsimp at hn; omega)

open ThreeLin in
theorem restrictVars_inter_vars (I : BundledThreeLin) (U : Finset (Fin I.m))
    (hU : I.inst.Legit U) (c : Restriction (Fin I.n) (Fin I.m))
    (hc : ValidRestriction I.inst U c) (e : Fin I.m) (he : e ∈ U) :
    restrictVars I.inst U c ∩ I.inst.vars e = keptVars I.inst c e := by
  ext i
  rw [Finset.mem_inter, mem_restrictVars]
  constructor
  · rintro ⟨⟨f, hf, hif⟩, hie⟩
    by_cases hfe : f = e
    · exact hfe ▸ hif
    · exact False.elim (Finset.disjoint_left.mp (hU f hf e he hfe) (keptVars_subset hc hf hif) hie)
  · intro hi
    exact ⟨⟨e, he, hi⟩, keptVars_subset hc he hi⟩

open ThreeLin in
theorem restrictionChoice_eq_of_restrictVars_eq (I : BundledThreeLin) (U : Finset (Fin I.m))
    (hU : I.inst.Legit U) (d d' : Fin I.m → Fin 4)
    (h : restrictVars I.inst U (fun e => restrictionChoice I e (d e)) =
      restrictVars I.inst U (fun e => restrictionChoice I e (d' e))) :
    ∀ e ∈ U, d e = d' e := by
  intro e heU
  let c := fun e => restrictionChoice I e (d e)
  let c' := fun e => restrictionChoice I e (d' e)
  have hv : ValidRestriction I.inst U c := fun e _ i hi => restrictionChoice_valid I e _ i hi
  have hv' : ValidRestriction I.inst U c' := fun e _ i hi => restrictionChoice_valid I e _ i hi
  have hkept := (restrictVars_inter_vars I U hU c hv e heU).symm.trans
    ((congrArg (· ∩ I.inst.vars e) h).trans (restrictVars_inter_vars I U hU c' hv' e heU))
  have hchoice : c e = c' e := by
    cases h₁ : c e with
    | none =>
      cases h₂ : c' e with
      | none => rfl
      | some j =>
        rw [keptVars_none h₁, keptVars_some h₂] at hkept
        have hcard := congrArg Finset.card hkept
        simp [I.inst.card_vars] at hcard
    | some i =>
      cases h₂ : c' e with
      | none =>
        rw [keptVars_some h₁, keptVars_none h₂] at hkept
        have hcard := congrArg Finset.card hkept
        simp [I.inst.card_vars] at hcard
      | some j =>
        rw [keptVars_some h₁, keptVars_some h₂] at hkept
        exact congrArg some (Finset.singleton_injective hkept)
  exact restrictionChoice_injective I e hchoice

open ThreeLin in
theorem restrictionDigits_eq_of_restrictVars_eq (I : BundledThreeLin) (U : Finset (Fin I.m))
    (hU : I.inst.Legit U) (d d' : Fin I.m → Fin 4)
    (h : restrictVars I.inst U (fun e => restrictionChoice I e (d e)) =
      restrictVars I.inst U (fun e => restrictionChoice I e (d' e))) :
    ((U.sort (· ≤ ·)).map fun e => (d e).val) =
      ((U.sort (· ≤ ·)).map fun e => (d' e).val) := by
  apply List.map_congr_left
  intro e he
  exact congrArg Fin.val
    (restrictionChoice_eq_of_restrictVars_eq I U hU d d' h e ((Finset.mem_sort _).mp he))

open ThreeLin in
theorem validRestriction_eq_of_restrVars_eq (I : BundledThreeLin) (U : Finset (Fin I.m))
    (hU : I.inst.Legit U) (p q : ∀ e ∈ U, Option (Fin I.n))
    (hp : I.inst.ValidRestriction U (toRestriction U p))
    (hq : I.inst.ValidRestriction U (toRestriction U q))
    (h : restrVars I.inst U p = restrVars I.inst U q) : p = q := by
  classical
  obtain ⟨d, hd⟩ := exists_restrictionChoices I U p
    (fun e he v hv => hp e he v (by simpa [toRestriction, he] using hv))
  obtain ⟨d', hd'⟩ := exists_restrictionChoices I U q
    (fun e he v hv => hq e he v (by simpa [toRestriction, he] using hv))
  have hp' : (fun e _ => restrictionChoice I e (d e) : ∀ e ∈ U, Option (Fin I.n)) = p :=
    funext fun e => funext (hd e)
  have hq' : (fun e _ => restrictionChoice I e (d' e) : ∀ e ∈ U, Option (Fin I.n)) = q :=
    funext fun e => funext (hd' e)
  rw [← hp', ← hq', restrVars_restrictionChoice, restrVars_restrictionChoice] at h
  funext e he
  exact (hd e he).symm.trans
    ((congrArg (restrictionChoice I e)
      (restrictionChoice_eq_of_restrictVars_eq I U hU d d' h e he)).trans (hd' e he))

theorem encodedSubspacePairs_nodup (k ell : ℕ) (w : List Bool) (es ds : List ℕ) :
    (encodedSubspacePairs k ell w es ds).Nodup := by
  unfold encodedSubspacePairs
  rw [List.nodup_flatMap]
  refine ⟨fun lower _ => ?_, (encodedCoordinateSubspaces_nodup _ _ _ _).imp ?_⟩
  · exact ((encodedCoordinateSubspaces_nodup _ _ _ _).filter _).map
      (fun _ _ h => congrArg (fun r : EncodedSubspacePair => r.1.2) h)
  · intro a b hne row ha hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, he⟩ := List.mem_map.mp hb
    exact hne (congrArg (fun r : EncodedSubspacePair => r.1.1) he).symm

theorem restrictionDigits_nodup (k : ℕ) : (restrictionDigits k).Nodup := by
  induction k with
  | zero => simp [restrictionDigits]
  | succ k ih =>
    rw [restrictionDigits, List.nodup_flatMap]
    refine ⟨fun a _ => by simp, ih.imp ?_⟩
    intro a b hne row ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with h | h | h | h <;> simp_all

theorem encodedGoodEdges_nodup (I : BundledThreeLin) (k ell num den : ℕ) :
    (encodedGoodEdges k ell num den I.encode).Nodup := by
  unfold encodedGoodEdges
  rw [List.nodup_flatMap]
  refine ⟨fun es hes => ?_, (encodedLegitTuples_nodup k I.encode).imp ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun ds _ => ?_, (restrictionDigits_nodup k).imp_of_mem ?_⟩
    · exact ((encodedSubspacePairs_nodup k ell I.encode es ds).filter _).map
        (fun _ _ h => congrArg (fun e : EncodedGoodEdge => e.2.1) h)
    · intro ds dt hds hdt hne row hd ht
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hd
      obtain ⟨s, _, he⟩ := List.mem_map.mp ht
      have hi := congrArg (fun e : EncodedGoodEdge => e.1.2) he
      obtain ⟨U, hU, rfl⟩ := (mem_encodedLegitTuples_iff I k es).mp hes
      have hk := ThreeLin.card_of_mem_legitTuples hU
      have recover (ds : List ℕ) (hd : ds ∈ restrictionDigits k) :
          encodedRightVertexAt k I.encode
            (encodedRightVertexIndex k I.encode (encodedRestrictedVariables I.encode
              ((U.sort (· ≤ ·)).map Fin.val) ds)) =
          encodedRestrictedVariables I.encode ((U.sort (· ≤ ·)).map Fin.val) ds := by
        obtain ⟨d, rfl⟩ := restrictionDigits_decode I U k hk ds hd
        let c := fun e => restrictionChoice I e (d e)
        let v : ↥(ThreeLin.varSets (Fin I.n) k) :=
          ⟨ThreeLin.restrictVars I.inst U c,
            ThreeLin.mem_varSets.mpr (hk ▸ ThreeLin.card_restrictVars_le U c)⟩
        rw [encodedRestrictedVariables_encode]
        change encodedRightVertexAt k I.encode
          (encodedRightVertexIndex k I.encode ((v.val.sort (· ≤ ·)).map Fin.val)) = _
        rw [encodedRightVertexIndex_sort, encodedRightVertexAt_equiv]
      have hvs := congrArg (encodedRightVertexAt k I.encode) hi
      change encodedRightVertexAt k I.encode (encodedRightVertexIndex k I.encode
          (encodedRestrictedVariables I.encode ((U.sort (· ≤ ·)).map Fin.val) dt)) =
        encodedRightVertexAt k I.encode (encodedRightVertexIndex k I.encode
          (encodedRestrictedVariables I.encode ((U.sort (· ≤ ·)).map Fin.val) ds)) at hvs
      rw [recover dt hdt, recover ds hds] at hvs
      obtain ⟨d, rfl⟩ := restrictionDigits_decode I U k hk ds hds
      obtain ⟨d', rfl⟩ := restrictionDigits_decode I U k hk dt hdt
      rw [encodedRestrictedVariables_encode, encodedRestrictedVariables_encode] at hvs
      have hs := List.map_injective_iff.mpr Fin.val_injective hvs
      apply hne
      apply restrictionDigits_eq_of_restrictVars_eq I U (ThreeLin.legit_of_mem_legitTuples hU)
      ext v
      rw [← Finset.mem_sort (· ≤ ·), ← hs, Finset.mem_sort]
  · intro a b hne row ha hb
    obtain ⟨ds, _, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨dt, _, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨s, _, he⟩ := List.mem_map.mp hb
    exact hne (congrArg (fun e : EncodedGoodEdge => e.1.1) he).symm

open Cslib.BitString in
theorem decodeCoordinateFamily_ofFn {d n : ℕ} (basis : Fin d → Fin n → ZMod 2) :
    decodeCoordinateFamily d n
      (List.ofFn fun j => List.ofFn ((toZModSpace (Fin n)).symm (basis j))) = basis := by
  funext j
  unfold decodeCoordinateFamily
  rw [List.getD_eq_getElem _ _ (by simpa using j.isLt), List.getElem_ofFn]
  have hbits : (fun i : Fin n => (List.ofFn ((toZModSpace (Fin n)).symm (basis j))).getD
      i.val false) = (toZModSpace (Fin n)).symm (basis j) := by
    funext i
    rw [List.getD_eq_getElem _ _ (by simpa using i.isLt), List.getElem_ofFn]
  rw [hbits, LinearEquiv.apply_symm_apply]

open Grassmann Boolean ThreeLin ThreeLin.FoldedEnumerate Cslib.BitString in
theorem encodedGoodEdge_weight_and_witness (I : BundledThreeLin) (k ell num den : ℕ)
    (hd : 0 < den) (hn : num ≤ den) (e : EncodedGoodEdge)
    (he : e ∈ encodedGoodEdges k ell num den I.encode) :
    ∃ (x : GoodEdge I.inst ell k) (p : PVertex I.inst k ell),
      x ∈ validGoodEdges I.inst ell k ∧
      encodePresentedVertex p = (e.1.1, e.2.1.1.2) ∧ p.U = x.val.1.1 ∧
      p.L = x.val.2.2.val ∧
      x.val.2.1.val = Submodule.span F2 (Set.range (decodeCoordinateFamily (ell - 1) I.n e.2.1.1.1)) ∧
      encodedRightVertexAt k I.encode e.1.2 =
        ((restrVars I.inst x.val.1.1 x.val.1.2).sort (· ≤ ·)).map Fin.val ∧
      (e.2.2.1 : ℝ) / e.2.2.2 = edgeWeight I.inst ((num : ℝ) / den) ell k x.val := by
  classical
  obtain ⟨es, hes, ds, hds, hr, htuple, hright, hweight⟩ :=
    (mem_encodedGoodEdges k ell num den I.encode e).mp he
  obtain ⟨U, hU, rfl⟩ := (mem_encodedLegitTuples_iff I k es).mp hes
  have hk := card_of_mem_legitTuples hU
  obtain ⟨d, rfl⟩ := restrictionDigits_decode I U k hk ds hds
  let u : ↥(I.inst.legitTuples k) := ⟨U, hU⟩
  have hpair := (List.mem_filter.mp hr).1
  obtain ⟨x, hxU, hxlo, hxup, hxw⟩ :=
    encodedSubspacePair_weight I k ell num den hd hn u d e.2.1 hpair
  obtain ⟨p, hp⟩ := exists_encodePresentedVertex _
    (encodedGoodEdge_presented k ell num den I.encode e he)
  have hpU : p.U = U := by
    have hs := List.map_injective_iff.mpr Fin.val_injective ((congrArg Prod.fst hp).trans htuple)
    ext i
    rw [← Finset.mem_sort (· ≤ ·), hs, Finset.mem_sort]
  have hpL : p.L = x.2.2.val := by
    have hu : e.2.1.1.2 =
        List.ofFn (fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (p.basis j))) :=
      (congrArg Prod.snd hp).symm
    rw [hxup, hu, decodeCoordinateFamily_ofFn]
    rfl
  obtain ⟨Lp, L, hlo, hup, hmlo, hmup, _, _⟩ :=
    encodedSubspacePairs_counts I k ell U hk (legit_of_mem_legitTuples hU) d e.2.1 hpair
  have hp' : x.2.1 = Lp := Subtype.ext (hxlo.trans hlo.symm)
  have hL' : x.2.2 = L := Subtype.ext (hxup.trans hup.symm)
  have hxgood : x ∈ goodEdges I.inst ell k := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨hxU.symm ▸ hU, mem_restrictionFinset⟩,
        Finset.mem_univ _⟩
    · rw [hp', hxU]
      exact hmlo
    · rw [hL', hp', hxU]
      exact hmup
    · have hEq : x.1.1 = p.U := (congrArg Sigma.fst hxU).trans hpU.symm
      rw [← hpL, hEq]
      exact p.L_inf
  refine ⟨⟨x, hxgood⟩, p, ?_, hp, hpU.trans (congrArg Sigma.fst hxU).symm, hpL, hxlo, ?_, ?_⟩
  · rw [mem_validGoodEdges]
    change I.inst.ValidRestriction x.1.1 (toRestriction x.1.1 x.1.2)
    rw [hxU]
    intro a ha v hv
    exact restrictionChoice_valid I a (d a) v (by simpa [toRestriction, ha] using hv)
  · change encodedRightVertexAt k I.encode e.1.2 =
      ((restrVars I.inst (x.1).1 (x.1).2).sort (· ≤ ·)).map Fin.val
    rw [hxU, restrVars_restrictionChoice, hright, encodedRestrictedVariables_encode]
    let c := fun e => restrictionChoice I e (d e)
    let v : ↥(varSets (Fin I.n) k) := ⟨restrictVars I.inst U c,
      mem_varSets.mpr (hk ▸ card_restrictVars_le U c)⟩
    change encodedRightVertexAt k I.encode
      (encodedRightVertexIndex k I.encode ((v.val.sort (· ≤ ·)).map Fin.val)) = _
    rw [encodedRightVertexIndex_sort, encodedRightVertexAt_equiv]
  · rw [congrArg Prod.fst hweight, congrArg Prod.snd hweight]
    exact hxw

open ThreeLin ThreeLin.FoldedEnumerate in
theorem encodedGoodEdge_mathematical_endpoints (I : BundledThreeLin) (k ell num den : ℕ)
    (hd : 0 < den) (hn : num ≤ den) (hthin : I.inst.PairwiseThin)
    (e : EncodedGoodEdge) (he : e ∈ encodedGoodEdges k ell num den I.encode) :
    ∃ (x : GoodEdge I.inst ell k) (_ : x ∈ validGoodEdges I.inst ell k)
      (i : Fin (encodedFoldedVertices k ell I.encode).length)
      (j : Fin (encodedFoldedRightVertices k ell I.encode).length),
      encodedFoldedVertexIndex k ell I.encode (e.1.1, e.2.1.1.2) = i.val ∧
      encodedGoodEdgeRightIndex k ell I.encode e = j.val ∧
      foldedEquiv (encodedFoldedVertexEquiv I k ell hthin i) =
        (foldedEdgeOf hthin x.prop).left ∧
      (encodedFoldedRightVertexEquiv I k ell j).val = (foldedEdgeOf hthin x.prop).right ∧
      (e.2.2.1 : ℝ) / e.2.2.2 = edgeWeight I.inst ((num : ℝ) / den) ell k x.val := by
  obtain ⟨x, p, hv, hp, hU, hL, hlo, hright, hw⟩ :=
    encodedGoodEdge_weight_and_witness I k ell num den hd hn e he
  let i := (encodedFoldedVertexEquiv I k ell hthin).symm (PClass.mk p)
  obtain ⟨j, hj, hjrow⟩ := (encodedGoodEdges_endpoints I k ell num den hthin e he).2
  refine ⟨x, hv, i, j, hp ▸ encodedFoldedVertexIndex_encode I k ell hthin p, hj, ?_, ?_, hw⟩
  · dsimp only [i]
    rw [Equiv.apply_symm_apply]
    have ha : p.toAVertex = aVertexOf x.prop := AVertex.ext' hU hL
    change FoldedVertex.mk p.toAVertex = FoldedVertex.mk (aVertexOf x.prop)
    rw [ha]
  · obtain ⟨hs, hspan⟩ := encodedFoldedRightVertexEquiv_spec I k ell j
    rw [hjrow] at hs hspan
    apply BVertex.ext'
    · have hsort := List.map_injective_iff.mpr Fin.val_injective (hs.symm.trans hright)
      ext v
      rw [← Finset.mem_sort (· ≤ ·), hsort, Finset.mem_sort]
      rfl
    · exact hspan.trans hlo.symm

open ThreeLin in
theorem validGoodEdge_ext (I : BundledThreeLin) (k ell : ℕ)
    (x y : ↥(validGoodEdges I.inst ell k))
    (hU : x.val.val.1.1 = y.val.val.1.1)
    (hV : restrVars I.inst x.val.val.1.1 x.val.val.1.2 =
      restrVars I.inst y.val.val.1.1 y.val.val.1.2)
    (hlo : x.val.val.2.1.val = y.val.val.2.1.val)
    (hup : x.val.val.2.2.val = y.val.val.2.2.val) : x = y := by
  have hleg := legit_of_mem_legitTuples
    (Finset.mem_sigma.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp x.val.prop).1).1).1).1
  have hx := mem_validGoodEdges.mp x.prop
  have hy := mem_validGoodEdges.mp y.prop
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · generalize x.val.val.1 = p at *
    generalize y.val.val.1 = q at *
    obtain ⟨U, p⟩ := p
    obtain ⟨V, q⟩ := q
    change U = V at hU
    subst V
    exact congrArg (Sigma.mk U) (validRestriction_eq_of_restrVars_eq I U hleg p q hx hy hV)
  · exact Prod.ext (Subtype.ext hlo) (Subtype.ext hup)

open ThreeLin Boolean in
/-- The mathematical edge decoded from each serialized row, with its identifying data. -/
noncomputable def encodedGoodEdgeDecode (I : BundledThreeLin) (k ell num den : ℕ)
    (hd : 0 < den) (hn : num ≤ den)
    (e : {e // e ∈ encodedGoodEdges k ell num den I.encode}) :
    {x : ↥(validGoodEdges I.inst ell k) //
      e.val.1.1 = (x.val.val.1.1.sort (· ≤ ·)).map Fin.val ∧
      encodedRightVertexAt k I.encode e.val.1.2 =
        ((restrVars I.inst x.val.val.1.1 x.val.val.1.2).sort (· ≤ ·)).map Fin.val ∧
      Submodule.span F2 (Set.range (decodeCoordinateFamily (ell - 1) I.n e.val.2.1.1.1)) =
        x.val.val.2.1.val ∧
      Submodule.span F2 (Set.range (decodeCoordinateFamily ell I.n e.val.2.1.1.2)) =
        x.val.val.2.2.val ∧
      (e.val.2.2.1 : ℝ) / e.val.2.2.2 = edgeWeight I.inst ((num : ℝ) / den) ell k x.val.val} := by
  classical
  let h := encodedGoodEdge_weight_and_witness I k ell num den hd hn e.val e.prop
  let x := h.choose
  let p := h.choose_spec.choose
  obtain ⟨hv, hp, hU, hL, hlo, hright, hw⟩ := h.choose_spec.choose_spec
  refine ⟨⟨x, hv⟩, ?_, hright, hlo.symm, ?_, hw⟩
  · rw [← hU]
    exact (congrArg Prod.fst hp).symm
  · have hu : e.val.2.1.1.2 =
        List.ofFn (fun j => List.ofFn ((Cslib.BitString.toZModSpace (Fin I.n)).symm (p.basis j))) :=
      (congrArg Prod.snd hp).symm
    rw [hu, decodeCoordinateFamily_ofFn]
    exact hL

open ThreeLin Boolean in
theorem encodedGoodEdgeDecode_surjective (I : BundledThreeLin) (k ell num den : ℕ)
    (hd : 0 < den) (hn : num ≤ den) :
    Function.Surjective (fun e => (encodedGoodEdgeDecode I k ell num den hd hn e).val) := by
  intro x
  obtain ⟨e, he, hU, hV, hlo, hup, _⟩ :=
    exists_encodedGoodEdge_of_valid I k ell num den hd hn x.val.val x.val.prop
      (mem_validGoodEdges.mp x.prop)
  refine ⟨⟨e, he⟩, ?_⟩
  let y := encodedGoodEdgeDecode I k ell num den hd hn ⟨e, he⟩
  obtain ⟨hyU, hyV, hylo, hyup, _⟩ := y.prop
  have finset_eq (s t : Finset (Fin I.n))
      (h : (s.sort (· ≤ ·)).map Fin.val = (t.sort (· ≤ ·)).map Fin.val) : s = t := by
    have hs := List.map_injective_iff.mpr Fin.val_injective h
    ext u
    rw [← Finset.mem_sort (· ≤ ·), hs, Finset.mem_sort]
  apply validGoodEdge_ext I k ell y.val x ?_ (finset_eq _ _ (hyV.symm.trans hV))
    (hylo.symm.trans hlo) (hyup.symm.trans hup)
  have hs := List.map_injective_iff.mpr Fin.val_injective (hyU.symm.trans hU)
  ext u
  rw [← Finset.mem_sort (· ≤ ·), hs, Finset.mem_sort]

open ThreeLin Boolean in
theorem encodedGoodEdgeDecode_injective (I : BundledThreeLin) (k ell num den : ℕ)
    (hd : 0 < den) (hn : num ≤ den) :
    Function.Injective (fun e => (encodedGoodEdgeDecode I k ell num den hd hn e).val) := by
  intro e f hef
  change (encodedGoodEdgeDecode I k ell num den hd hn e).val =
    (encodedGoodEdgeDecode I k ell num den hd hn f).val at hef
  obtain ⟨heU, heV, helo, heup, _⟩ := (encodedGoodEdgeDecode I k ell num den hd hn e).prop
  obtain ⟨hfU, hfV, hflo, hfup, _⟩ := (encodedGoodEdgeDecode I k ell num den hd hn f).prop
  have htup := congrArg (fun x : ↥(validGoodEdges I.inst ell k) =>
    (x.val.val.1.1.sort (· ≤ ·)).map Fin.val) hef
  have hsupport := congrArg (fun x : ↥(validGoodEdges I.inst ell k) =>
    ((restrVars I.inst x.val.val.1.1 x.val.val.1.2).sort (· ≤ ·)).map Fin.val) hef
  have hlower := congrArg (fun x : ↥(validGoodEdges I.inst ell k) => x.val.val.2.1.val) hef
  have hupper := congrArg (fun x : ↥(validGoodEdges I.inst ell k) => x.val.val.2.2.val) hef
  obtain ⟨es, hes, ds, hds, her, het, hei, hew⟩ :=
    (mem_encodedGoodEdges k ell num den I.encode e.val).mp e.prop
  obtain ⟨fs, hfs, dt, hdt, hfr, hft, hfi, hfw⟩ :=
    (mem_encodedGoodEdges k ell num den I.encode f.val).mp f.prop
  have hsame : fs = es := hft.symm.trans (hfU.trans (htup.symm.trans (heU.symm.trans het)))
  rw [hsame] at hft hfi hfr
  obtain ⟨U, hU, hEs⟩ := (mem_encodedLegitTuples_iff I k es).mp hes
  rw [hEs] at her het hei hfr hft hfi
  have hk := card_of_mem_legitTuples hU
  have hleg := legit_of_mem_legitTuples hU
  obtain ⟨d, rfl⟩ := restrictionDigits_decode I U k hk ds hds
  obtain ⟨d', rfl⟩ := restrictionDigits_decode I U k hk dt hdt
  have support_at (digits : Fin I.m → Fin 4) (i : ℕ)
      (hi : i = encodedRightVertexIndex k I.encode (encodedRestrictedVariables I.encode
        ((U.sort (· ≤ ·)).map Fin.val) ((U.sort (· ≤ ·)).map fun j => (digits j).val))) :
      encodedRightVertexAt k I.encode i =
        ((restrictVars I.inst U (fun j => restrictionChoice I j (digits j))).sort (· ≤ ·)).map
          Fin.val := by
    let c := fun j => restrictionChoice I j (digits j)
    let v : ↥(varSets (Fin I.n) k) := ⟨restrictVars I.inst U c,
      mem_varSets.mpr (hk ▸ card_restrictVars_le U c)⟩
    rw [hi, encodedRestrictedVariables_encode]
    change encodedRightVertexAt k I.encode
      (encodedRightVertexIndex k I.encode ((v.val.sort (· ≤ ·)).map Fin.val)) = _
    rw [encodedRightVertexIndex_sort, encodedRightVertexAt_equiv]
  have hs := List.map_injective_iff.mpr Fin.val_injective
    ((support_at d _ hei).symm.trans
      (heV.trans (hsupport.trans (hfV.symm.trans (support_at d' _ hfi)))))
  have hdigits := restrictionDigits_eq_of_restrictVars_eq I U hleg d d' (by
    ext j
    rw [← Finset.mem_sort (· ≤ ·), hs, Finset.mem_sort])
  rw [← hdigits] at hfr hfi hfw
  have her' := (List.mem_filter.mp her).1
  have hfr' := (List.mem_filter.mp hfr).1
  obtain ⟨Lp, L, hlo, hup, hp, hL, _, _⟩ :=
    encodedSubspacePairs_counts I k ell U hk hleg d e.val.2.1 her'
  obtain ⟨r, _, hu⟩ := existsUnique_encodedSubspacePair I k ell U hk hleg d Lp L hp hL
  have heq : e.val.2.1 = f.val.2.1 :=
    (hu _ ⟨her', hlo.symm, hup.symm⟩).trans
      (hu _ ⟨hfr', (hflo.trans (hlower.symm.trans helo.symm)).trans hlo.symm,
        (hfup.trans (hupper.symm.trans heup.symm)).trans hup.symm⟩).symm
  apply Subtype.ext
  exact Prod.ext (Prod.ext (het.trans hft.symm) (hei.trans hfi.symm))
    (Prod.ext heq (hew.trans (by rw [heq]; exact hfw.symm)))

/-- Bijection from serialized edge positions to valid mathematical edges. -/
noncomputable def encodedGoodEdgeEquiv (I : BundledThreeLin) (k ell num den : ℕ)
    (hd : 0 < den) (hn : num ≤ den) :
    Fin (encodedGoodEdges k ell num den I.encode).length ≃ ↥(ThreeLin.validGoodEdges I.inst ell k) := by
  let rows := encodedGoodEdges k ell num den I.encode
  let get : Fin rows.length → {e // e ∈ rows} := fun i => ⟨rows.get i, List.get_mem rows i⟩
  have hg : Function.Bijective get := by
    constructor
    · intro i j h
      exact (encodedGoodEdges_nodup I k ell num den).injective_get (congrArg Subtype.val h)
    · intro e
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp e.prop
      exact ⟨i, Subtype.ext hi⟩
  exact (Equiv.ofBijective get hg).trans (Equiv.ofBijective
    (fun e => (encodedGoodEdgeDecode I k ell num den hd hn e).val)
    ⟨encodedGoodEdgeDecode_injective I k ell num den hd hn,
      encodedGoodEdgeDecode_surjective I k ell num den hd hn⟩)

open ThreeLin in
theorem encodedGoodEdgeEquiv_multiplicity (I : BundledThreeLin) (k ell num den : ℕ)
    (hd : 0 < den) (hn : num ≤ den)
    (i : Fin (encodedGoodEdges k ell num den I.encode).length) :
    let e := (encodedGoodEdges k ell num den I.encode).get i
    let x := encodedGoodEdgeEquiv I k ell num den hd hn i
    (encodedGoodEdgeMultiplicity k ell num den e : ℝ) =
      edgeWeight I.inst ((num : ℝ) / den) ell k x.val.val * encodedGameScale k ell den I.encode := by
  let rows := encodedGoodEdges k ell num den I.encode
  let row := rows.get i
  let e : {e // e ∈ rows} := ⟨row, List.get_mem rows i⟩
  have hw := (encodedGoodEdgeDecode I k ell num den hd hn e).prop.2.2.2.2
  change _ = edgeWeight I.inst ((num : ℝ) / den) ell k
    (encodedGoodEdgeDecode I k ell num den hd hn e).val.val.val * _
  rw [← hw]
  exact encodedGoodEdgeMultiplicity_eq_scaled k ell num den hd I.encode row e.prop

open ThreeLin in
theorem encodedFoldedGame_total_mass (I : BundledThreeLin) (k ell num den : ℕ)
    (hd : 0 < den) (hn : num ≤ den) :
    (((encodedGoodEdges k ell num den I.encode).map
      (encodedGoodEdgeMultiplicity k ell num den)).sum : ℝ) =
      goodMass I.inst ((num : ℝ) / den) ell k * encodedGameScale k ell den I.encode := by
  classical
  let rows := encodedGoodEdges k ell num den I.encode
  let mult := encodedGoodEdgeMultiplicity k ell num den
  have hlist : (rows.map mult).sum = ∑ i : Fin rows.length, mult (rows.get i) := by
    rw [← List.sum_ofFn]
    change _ = (List.ofFn (mult ∘ rows.get)).sum
    rw [← List.map_ofFn, List.ofFn_get]
  change ((rows.map mult).sum : ℝ) = _
  rw [hlist, Nat.cast_sum]
  let equiv := encodedGoodEdgeEquiv I k ell num den hd hn
  have hsum : (∑ i : Fin rows.length, (mult (rows.get i) : ℝ)) =
      ∑ i : Fin rows.length, edgeWeight I.inst ((num : ℝ) / den) ell k
        (equiv i).val.val * encodedGameScale k ell den I.encode :=
    Finset.sum_congr rfl fun i _ => encodedGoodEdgeEquiv_multiplicity I k ell num den hd hn i
  rw [hsum]
  let weight (x : ↥(validGoodEdges I.inst ell k)) :=
    edgeWeight I.inst ((num : ℝ) / den) ell k x.val.val
  have hweights : (∑ i : Fin rows.length, weight (equiv i)) =
      goodMass I.inst ((num : ℝ) / den) ell k := by
    calc
      _ = ∑ x : ↥(validGoodEdges I.inst ell k), weight x :=
        Fintype.sum_equiv equiv (weight ∘ equiv) weight (fun _ => rfl)
      _ = ∑ x ∈ validGoodEdges I.inst ell k, edgeWeight I.inst ((num : ℝ) / den) ell k x.val :=
        Finset.sum_coe_sort (validGoodEdges I.inst ell k)
          (fun x : GoodEdge I.inst ell k => edgeWeight I.inst ((num : ℝ) / den) ell k x.val)
      _ = _ := sum_edgeWeight_validGoodEdges I.inst _ ell k
  change (∑ i : Fin rows.length, weight (equiv i) * (encodedGameScale k ell den I.encode : ℝ)) = _
  rw [← Finset.sum_mul, hweights]

open ThreeLin in
theorem encodedGoodEdgeEquiv_normalized_weight (I : BundledThreeLin) (k ell num den : ℕ)
    (hd : 0 < den) (hn : num ≤ den)
    (i : Fin (encodedGoodEdges k ell num den I.encode).length) :
    let rows := encodedGoodEdges k ell num den I.encode
    let mult := encodedGoodEdgeMultiplicity k ell num den
    (mult (rows.get i) : ℝ) / ((rows.map mult).sum : ℝ) =
      edgeWeight I.inst ((num : ℝ) / den) ell k
          (encodedGoodEdgeEquiv I k ell num den hd hn i).val.val /
        goodMass I.inst ((num : ℝ) / den) ell k := by
  have he := List.get_mem (encodedGoodEdges k ell num den I.encode) i
  obtain ⟨es, hes, _, _, _, _, _, _⟩ :=
    (mem_encodedGoodEdges k ell num den I.encode _).mp he
  have hlen := List.length_pos_of_mem hes
  have hscale : (encodedGameScale k ell den I.encode : ℝ) ≠ 0 := by
    unfold encodedGameScale windowScale
    positivity
  dsimp only
  rw [encodedGoodEdgeEquiv_multiplicity I k ell num den hd hn i,
    encodedFoldedGame_total_mass I k ell num den hd hn, mul_div_mul_right _ _ hscale]

open ThreeLin in
theorem encodedGoodEdgeEquiv_sum (I : BundledThreeLin) (k ell num den : ℕ)
    (hd : 0 < den) (hn : num ≤ den) (f : ↥(validGoodEdges I.inst ell k) → ℝ) :
    let rows := encodedGoodEdges k ell num den I.encode
    let mult := encodedGoodEdgeMultiplicity k ell num den
    let equiv := encodedGoodEdgeEquiv I k ell num den hd hn
    (∑ i : Fin rows.length, ((mult (rows.get i) : ℝ) / ((rows.map mult).sum : ℝ)) * f (equiv i)) =
      ∑ x : ↥(validGoodEdges I.inst ell k),
        (edgeWeight I.inst ((num : ℝ) / den) ell k x.val.val /
          goodMass I.inst ((num : ℝ) / den) ell k) * f x := by
  intro rows mult equiv
  let g (x : ↥(validGoodEdges I.inst ell k)) :=
    (edgeWeight I.inst ((num : ℝ) / den) ell k x.val.val /
      goodMass I.inst ((num : ℝ) / den) ell k) * f x
  calc
    _ = ∑ i : Fin rows.length, g (equiv i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (· * f (equiv i))
        (encodedGoodEdgeEquiv_normalized_weight I k ell num den hd hn i)
    _ = _ := Fintype.sum_equiv equiv (g ∘ equiv) g (fun _ => rfl)

open ThreeLin ThreeLin.FoldedEnumerate in
theorem encodedGoodEdgeEquiv_endpoints (I : BundledThreeLin) (k ell num den : ℕ)
    (hd : 0 < den) (hn : num ≤ den) (hthin : I.inst.PairwiseThin)
    (i : Fin (encodedGoodEdges k ell num den I.encode).length) :
    let rows := encodedGoodEdges k ell num den I.encode
    let e := rows.get i
    let x := (encodedGoodEdgeEquiv I k ell num den hd hn i).val
    ∃ (l : Fin (encodedFoldedVertices k ell I.encode).length)
      (r : Fin (encodedFoldedRightVertices k ell I.encode).length),
      encodedFoldedVertexIndex k ell I.encode (e.1.1, e.2.1.1.2) = l.val ∧
      encodedGoodEdgeRightIndex k ell I.encode e = r.val ∧
      foldedEquiv (encodedFoldedVertexEquiv I k ell hthin l) =
        (foldedEdgeOf hthin x.prop).left ∧
      (encodedFoldedRightVertexEquiv I k ell r).val = (foldedEdgeOf hthin x.prop).right := by
  intro rows e x
  let h := encodedGoodEdge_weight_and_witness I k ell num den hd hn e (List.get_mem rows i)
  let p := h.choose_spec.choose
  obtain ⟨_, hp, hU, hL, hlo, hright, _⟩ := h.choose_spec.choose_spec
  have hx : x = h.choose := rfl
  let l := (encodedFoldedVertexEquiv I k ell hthin).symm (PClass.mk p)
  obtain ⟨r, hr, hrrow⟩ :=
    (encodedGoodEdges_endpoints I k ell num den hthin e (List.get_mem rows i)).2
  refine ⟨l, r, hp ▸ encodedFoldedVertexIndex_encode I k ell hthin p, hr, ?_, ?_⟩
  · dsimp only [l]
    rw [Equiv.apply_symm_apply, hx]
    have ha : p.toAVertex = aVertexOf h.choose.prop := AVertex.ext' hU hL
    change FoldedVertex.mk p.toAVertex = FoldedVertex.mk (aVertexOf h.choose.prop)
    rw [ha]
  · rw [hx]
    obtain ⟨hs, hspan⟩ := encodedFoldedRightVertexEquiv_spec I k ell r
    rw [hrrow] at hs hspan
    apply BVertex.ext'
    · have hsort := List.map_injective_iff.mpr Fin.val_injective (hs.symm.trans hright)
      ext v
      rw [← Finset.mem_sort (· ≤ ·), hsort, Finset.mem_sort]
      rfl
    · exact hspan.trans hlo.symm

open Grassmann ThreeLin ThreeLin.FoldedEnumerate Boolean Cslib.BitString in
theorem encodedGoodEdge_accepts_unfolded (I : BundledThreeLin) (k ell num den : ℕ)
    (hthin : I.inst.PairwiseThin) (edge : EncodedGoodEdge)
    (he : edge ∈ encodedGoodEdges k ell num den I.encode)
    (q : PVertex I.inst k ell)
    (hq : encodePresentedVertex q = encodedFoldedVertexAt k ell I.encode
      (encodedFoldedVertexIndex k ell I.encode (edge.1.1, edge.2.1.1.2)))
    (g : FoldedEdge hthin k ell)
    (hc : (FoldedVertex.mk q.toAVertex : FoldedVertex hthin k ell) = g.left)
    (htuple : edge.1.1 = (g.witness.U.sort (· ≤ ·)).map Fin.val)
    (basis : Module.Basis (Fin (ell - 1)) F2 g.right.L)
    (hbasis : edge.2.1.1.1 =
      List.ofFn (fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (basis j).val))) :
    let red := fun j => q.basis j + I.inst.reduction q.U (q.basis j)
    let R := Submodule.span F2 (Set.range red)
    let r : Fin ell → R := fun j => ⟨red j, Submodule.subset_span ⟨j, rfl⟩⟩
    ∀ (hR : R ⊓ q.toAVertex.H = ⊥) (hL : q.L ≤ R ⊔ q.toAVertex.H)
      (e : LocalFun R ≃ LocalFun g.left.repSpace),
      (∀ σ, FoldedVertex.unfold (e σ) hc = unfoldAt hR σ hL) →
      ∀ (σ : LocalFun R) (τ : LocalFun g.right.L),
        encodedApplyGoodEdge k ell I.encode edge (List.ofFn fun j => bitEquiv (σ (r j))) =
          (List.ofFn fun j => bitEquiv (τ (basis j))) ↔ g.Accepts (e σ) τ := by
  intro red R r hR hL e heq σ τ
  have hfold : FoldRel q.toAVertex g.witness :=
    FoldedVertex.mk_eq_mk_iff.mp (hc.trans g.witness_mem.symm)
  have hdisj := reducedPresentedBasis_inf_of_foldRel q g.witness hthin hfold
  have hwle : g.witness.L ≤ R ⊔ g.witness.H :=
    (reducedPresentedBasis_sup_of_foldRel q g.witness hthin hfold) ▸ le_sup_left
  have hagree := reducedPresentedBasis_unfold_agree hthin q g.left hc g.witness g.witness_mem R
    (span_reducedBasis_sup_eq I q.U q.basis) hR hdisj hL hwle σ (e σ) (heq σ)
  have hval := encodedApplyGoodEdge_eq_unfoldAt I k ell num den hthin edge he
    q hq g.witness htuple hfold g.right.L g.nested basis hbasis σ
  rw [hval, g.accepts_iff, hagree]
  constructor
  · intro h
    apply basis.ext
    intro j
    exact bitEquiv.injective (congrFun (List.ofFn_injective h) j)
  · intro h
    rw [h]

end UniqueGames.DKKMS.TheoremB
