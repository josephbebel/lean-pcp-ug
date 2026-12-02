import UniqueGames.KhotODonnell.Computable.Unique
import UniqueGames.KhotODonnell.Computable.Enum
import UniqueGames.KhotODonnell.Computable.Graph
import UniqueGames.KhotODonnell.Computable.BoundedGraph
import UniqueGames.KhotODonnell.Computable.BlowupAdjacency
import UniqueGames.KhotODonnell.Computable.OuterNumerators
import UniqueGames.DKKMS.Weighted.UnaryVectorWriter
import UniqueGames.DKKMS.EncodedGapReduction
import ForMathlib.Complexity.WeightedListIndex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace UniqueGames.KhotODonnell.RamInstance

open DKKMS

/-- The copy type of `koOuterQ`: one copy per unit of edge mass. -/
abbrev KoU (Q : DKKMS.MultWeightedGame) : Type :=
  Σ e : ↥(Finset.univ : Finset (Fin Q.nE)), Fin (Q.mult (e : Fin Q.nE))

/-- The multiplicity carried by the edges strictly below `e`. -/
def prefixMult (Q : DKKMS.MultWeightedGame) (e : Fin Q.nE) : ℕ :=
  ∑ e' ∈ Finset.univ.filter (fun e' : Fin Q.nE => e' < e), Q.mult e'

/-- **The numbering of the copy type**: the position of the copy `⟨e, j⟩` in the emission
order. -/
def koU (Q : DKKMS.MultWeightedGame) (u : KoU Q) : ℕ :=
  prefixMult Q (u.1 : Fin Q.nE) + (u.2 : ℕ)

/-- The prefix sums are strictly staged: an edge's whole block sits below the next edge's
prefix. -/
theorem prefixMult_add_le {Q : DKKMS.MultWeightedGame} {e e' : Fin Q.nE} (hlt : e < e') :
    prefixMult Q e + Q.mult e ≤ prefixMult Q e' := by
  classical
  have hnot : e ∉ Finset.univ.filter (fun e'' : Fin Q.nE => e'' < e) := by
    simp
  have hsub : insert e (Finset.univ.filter (fun e'' : Fin Q.nE => e'' < e))
      ⊆ Finset.univ.filter (fun e'' : Fin Q.nE => e'' < e') := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_trans (Finset.mem_filter.mp hx').2 hlt⟩
  calc prefixMult Q e + Q.mult e
      = ∑ x ∈ insert e (Finset.univ.filter (fun e'' : Fin Q.nE => e'' < e)), Q.mult x := by
        rw [Finset.sum_insert hnot, prefixMult]; ring
    _ ≤ prefixMult Q e' :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _

/-- An edge's whole block sits below the total mass. -/
theorem prefixMult_add_le_total (Q : DKKMS.MultWeightedGame) (e : Fin Q.nE) :
    prefixMult Q e + Q.mult e ≤ srcTotal Q := by
  classical
  have hnot : e ∉ Finset.univ.filter (fun e'' : Fin Q.nE => e'' < e) := by simp
  calc prefixMult Q e + Q.mult e
      = ∑ x ∈ insert e (Finset.univ.filter (fun e'' : Fin Q.nE => e'' < e)), Q.mult x := by
        rw [Finset.sum_insert hnot, prefixMult]; ring
    _ ≤ srcTotal Q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _

/-- **`KoFits`' bound, discharged**: every row index is below the number of rows. -/
theorem koU_lt (Q : DKKMS.MultWeightedGame) (u : KoU Q) : koU Q u < srcTotal Q :=
  lt_of_lt_of_le (by simpa only [koU] using Nat.add_lt_add_left u.2.isLt (prefixMult Q _))
    (prefixMult_add_le_total Q _)

/-- **`KoFits`' injectivity, discharged.**  Two copies with the same row index have the same edge
— because distinct edges' blocks are disjoint intervals — and then the same copy number. -/
theorem koU_inj (Q : DKKMS.MultWeightedGame) : Function.Injective (koU Q) := by
  have key : ∀ u v : KoU Q, koU Q u = koU Q v →
      (u.1 : Fin Q.nE) = (v.1 : Fin Q.nE) := by
    have half : ∀ u v : KoU Q, koU Q u = koU Q v →
        ¬ ((u.1 : Fin Q.nE) < (v.1 : Fin Q.nE)) := by
      intro u v heq hlt
      have h1 : prefixMult Q (u.1 : Fin Q.nE) + Q.mult (u.1 : Fin Q.nE)
          ≤ prefixMult Q (v.1 : Fin Q.nE) := prefixMult_add_le hlt
      have h2 : (u.2 : ℕ) < Q.mult (u.1 : Fin Q.nE) := u.2.isLt
      simp only [koU] at heq
      omega
    intro u v heq
    exact le_antisymm (not_lt.mp (half v u heq.symm)) (not_lt.mp (half u v heq))
  intro u v heq
  have h1 : (u.1 : Fin Q.nE) = (v.1 : Fin Q.nE) := key u v heq
  have h1' : u.1 = v.1 := Subtype.ext h1
  refine Sigma.ext h1' ?_
  have h2 : (u.2 : ℕ) = (v.2 : ℕ) := by
    simp only [koU, h1] at heq
    omega
  refine (Fin.heq_ext_iff ?_).mpr h2
  rw [h1]

/-- **The number of rows** is the total edge mass. -/
theorem card_KoU (Q : DKKMS.MultWeightedGame) : Fintype.card (KoU Q) = srcTotal Q :=
  card_copyType _ _

/-- Number source copies in weighted edge order. -/
noncomputable def koCopyEquiv (Q : MultWeightedGame) : KoU Q ≃ Fin (srcTotal Q) :=
  Equiv.ofBijective (fun u => ⟨koU Q u, koU_lt Q u⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => koU_inj Q (congrArg Fin.val h), by rw [card_KoU, Fintype.card_fin]⟩)

end UniqueGames.KhotODonnell.RamInstance

namespace UniqueGames.KhotODonnell.RamMult

open DKKMS ComputableLeaves
open ComputableEnum
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- List the edge indices in input order, repeating each by its unary multiplicity. -/
def encodedEdgeCopies (w : List Bool) : List ℕ :=
  (List.range (encodedEdgeCount w)).flatMap fun i =>
    List.replicate (MultWeightedGame.encodedEdgeField 7 w i) i

theorem encodedEdgeCopies_computableInPolyTime :
    ComputableInPolyTime encodedEdgeCopies encBits (encList encUnary) := by
  exact flatMapWithInput (range.comp encodedEdgeCount_computableInPolyTime)
    (replicate (MultWeightedGame.encodedEdgeField_computableInPolyTime 7
      (fst encBits encUnary) (snd encBits encUnary)) (snd encBits encUnary))

theorem encodedEdgeCopies_encode (Q : MultWeightedGame) :
    encodedEdgeCopies Q.encode = (weightedList Finset.univ Q.mult).map Fin.val := by
  have hrange : (List.finRange Q.nE).map Fin.val = List.range Q.nE := by
    apply List.ext_getElem
    · simp
    · simp
  rw [encodedEdgeCopies, encodedEdgeCount_encode, ← hrange, weightedList, sortList,
    Fin.sort_univ, List.flatMap_map, List.map_flatMap]
  congr 1
  funext i
  simp

theorem length_encodedEdgeCopies_encode (Q : MultWeightedGame) :
    (encodedEdgeCopies Q.encode).length = ∑ i : Fin Q.nE, Q.mult i := by
  rw [encodedEdgeCopies_encode, List.length_map, length_weightedList]

theorem encodedEdgeCopies_getD_block (Q : MultWeightedGame) (e : Fin Q.nE)
    (j : Fin (Q.mult e)) :
    let earlier := ((List.finRange Q.nE).take e.val).flatMap
      fun i => List.replicate (Q.mult i) i.val
    (encodedEdgeCopies Q.encode).getD (earlier.length + j.val) 0 = e.val := by
  let block (i : Fin Q.nE) := List.replicate (Q.mult i) i.val
  let indices := List.finRange Q.nE
  have he : e.val < indices.length := by simpa [indices] using e.isLt
  have hsplit : indices = indices.take e.val ++ e :: indices.drop (e.val + 1) := by
    conv_lhs => rw [← List.take_append_drop e.val indices]
    rw [List.drop_eq_getElem_cons he]
    simp [indices]
  have hcopies : encodedEdgeCopies Q.encode = indices.flatMap block := by
    rw [encodedEdgeCopies_encode, weightedList, sortList, Fin.sort_univ, List.map_flatMap]
    simp [indices, block]
  let earlier := (indices.take e.val).flatMap block
  have hblocks : encodedEdgeCopies Q.encode =
      earlier ++ (block e ++ (indices.drop (e.val + 1)).flatMap block) := by
    rw [hcopies]
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons]
    rfl
  change (encodedEdgeCopies Q.encode).getD (earlier.length + j.val) 0 = _
  rw [hblocks]
  change ((earlier ++ (block e ++ (indices.drop (e.val + 1)).flatMap block))[earlier.length + j.val]?).getD 0 = _
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa [block] using j.isLt)]
  simp [block, j.isLt]

theorem length_edgeCopies_prefix (Q : MultWeightedGame) (e : Fin Q.nE) :
    (((List.finRange Q.nE).take e.val).flatMap
      fun i => List.replicate (Q.mult i) i.val).length =
      ∑ i ∈ Finset.univ.filter (fun i : Fin Q.nE => i < e), Q.mult i := by
  let earlier := (List.finRange Q.nE).take e.val
  have hset : earlier.toFinset = Finset.univ.filter (fun i : Fin Q.nE => i < e) := by
    ext i
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      obtain ⟨j, hj, h⟩ := List.mem_take_iff_getElem.mp hi
      simp at h
      simpa [Fin.lt_def, ← h] using hj
    · intro hi
      refine List.mem_take_iff_getElem.mpr ⟨i.val, ?_, by simp⟩
      simpa only [List.length_finRange] using
        (lt_min (show i.val < e.val from hi) i.isLt)
  have hpair := (Finset.pairwise_sort (Finset.univ : Finset (Fin Q.nE)) (· ≤ ·))
  rw [Fin.sort_univ] at hpair
  have hsort : sortList earlier.toFinset = earlier :=
    (List.toFinset_sort (· ≤ ·) (List.nodup_finRange _).take).mpr hpair.take
  have hlength := length_weightedList earlier.toFinset Q.mult
  rw [weightedList, hsort, hset] at hlength
  simpa only [List.length_flatMap, List.length_replicate] using hlength

/-- Keep exactly the copies incident to the given left vertex. -/
def encodedEdgesAtLeft (w : List Bool) (a : ℕ) : List ℕ :=
  (encodedEdgeCopies w).filter fun i => MultWeightedGame.encodedEdgeField 5 w i == a

theorem encodedEdgesAtLeft_encode (Q : MultWeightedGame) (a : ℕ) :
    encodedEdgesAtLeft Q.encode a =
      (weightedList (Finset.univ.filter fun i => Q.leftIdx i = a) Q.mult).map Fin.val := by
  let test : Fin Q.nE → Bool := fun i => decide (Q.leftIdx i = a)
  let indices := (sortList (Finset.univ : Finset (Fin Q.nE))).filter test
  have hsorted : sortList (Finset.univ.filter fun i => Q.leftIdx i = a) = indices :=
    ForMathlib.sort_filter_eq_filter_sort Finset.univ (fun i => Q.leftIdx i = a)
  rw [encodedEdgesAtLeft, encodedEdgeCopies_encode, weightedList, weightedList, hsorted]
  simp only [indices, List.map_flatMap]
  generalize sortList (Finset.univ : Finset (Fin Q.nE)) = edges
  induction edges with
  | nil => rfl
  | cons i edges ih =>
    by_cases h : Q.leftIdx i = a
    · simpa [test, List.filter_replicate, h] using
        congrArg (List.replicate (Q.mult i) i.val ++ ·) ih
    · simpa [test, List.filter_replicate, h] using ih

theorem encodedEdgesAtLeft_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => encodedEdgesAtLeft p.1 p.2)
      (encPair encBits encUnary) (encList encUnary) := by
  let input := encPair encBits encUnary
  have hw := (fst encBits encUnary).comp (fst input encUnary)
  have ha := (snd encBits encUnary).comp (fst input encUnary)
  have hi := snd input encUnary
  exact filterWithInput
    (encodedEdgeCopies_computableInPolyTime.comp (fst encBits encUnary))
    (unary_beq' (MultWeightedGame.encodedEdgeField_computableInPolyTime 5 hw hi) ha)

/-- Keep an edge's multiplicity when it is incident to the given left vertex. -/
def encodedIncidentMultiplicity (w : List Bool) (a i : ℕ) : ℕ :=
  if MultWeightedGame.encodedEdgeField 5 w i = a then
    MultWeightedGame.encodedEdgeField 7 w i else 0

theorem encodedIncidentMultiplicity_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {word : A → List Bool} {vertex edge : A → ℕ}
    (hw : ComputableInPolyTime word input encBits)
    (ha : ComputableInPolyTime vertex input encUnary)
    (he : ComputableInPolyTime edge input encUnary) :
    ComputableInPolyTime (fun a => encodedIncidentMultiplicity (word a) (vertex a) (edge a))
      input encUnary := by
  have h := (unary_beq' (MultWeightedGame.encodedEdgeField_computableInPolyTime 5 hw he) ha).ite
    (MultWeightedGame.encodedEdgeField_computableInPolyTime 7 hw he) (const 0)
  simpa only [encodedIncidentMultiplicity, beq_iff_eq] using h

theorem expand_encodedIncidentMultiplicity (w : List Bool) (a : ℕ) :
    ((List.range (encodedEdgeCount w)).flatMap fun i =>
      List.replicate (encodedIncidentMultiplicity w a i) i) = encodedEdgesAtLeft w a := by
  simpa only [encodedEdgesAtLeft, encodedEdgeCopies, encodedIncidentMultiplicity, beq_iff_eq] using
    ForMathlib.flatMap_replicate_ite (fun i => MultWeightedGame.encodedEdgeField 5 w i == a)
      (MultWeightedGame.encodedEdgeField 7 w) (List.range (encodedEdgeCount w))

/-- Read a regularized slot by scanning the input edges with their multiplicities. -/
def encodedRegularizedSlot (w : List Bool) (u k : ℕ) : ℕ :=
  let indices := List.range (encodedEdgeCount w)
  let source := (ForMathlib.weightedListGet? (MultWeightedGame.encodedEdgeField 7 w) indices u).getD 0
  let mass := encodedIncidentMultiplicity w (MultWeightedGame.encodedEdgeField 5 w source)
  (ForMathlib.weightedListGet? mass indices (k % (indices.map mass).sum)).getD 0

/-- The scan agrees with indexing the expanded lists on every encoded input. -/
theorem encodedRegularizedSlot_eq_expanded (w : List Bool) (u k : ℕ) :
    encodedRegularizedSlot w u k =
      let source := (encodedEdgeCopies w).getD u 0
      let fiber := encodedEdgesAtLeft w (MultWeightedGame.encodedEdgeField 5 w source)
      fiber.getD (k % fiber.length) 0 := by
  simp only [encodedRegularizedSlot, ForMathlib.weightedListGet?_eq_getElem?,
    ← ForMathlib.length_flatMap_replicate, encodedEdgeCopies,
    expand_encodedIncidentMultiplicity, List.getD_eq_getElem?_getD]

theorem encodedRegularizedSlot_encode (Q : MultWeightedGame) {D : ℕ}
    (u : Σ e : ↥(Finset.univ : Finset (Fin Q.nE)), Fin (Q.mult e))
    (i : ℕ) (k : Fin D)
    (hi : (encodedEdgeCopies Q.encode).getD i 0 = (u.1.val : ℕ)) :
    encodedRegularizedSlot Q.encode i k =
      (auxEnum Finset.univ (fun e : Fin Q.nE => (⟨Q.leftIdx e, Q.leftIdx_lt e⟩ : Fin Q.nA))
        Q.mult D u k).val := by
  let left (e : Fin Q.nE) : Fin Q.nA := ⟨Q.leftIdx e, Q.leftIdx_lt e⟩
  let s := wnbr Finset.univ left (left u.1.val)
  have hs : Finset.univ.filter (fun e => Q.leftIdx e = Q.leftIdx u.1.val) = s := by
    ext e
    simp [s, wnbr, left, Fin.ext_iff]
  simp only [encodedRegularizedSlot_eq_expanded, hi, MultWeightedGame.encodedEdgeField_left_encode,
    encodedEdgesAtLeft_encode, hs, List.length_map, length_weightedList]
  have hpos : 0 < ∑ e ∈ s, Q.mult e := wnbr_mult_pos Finset.univ left Q.mult u
  have hk : k.val % (∑ e ∈ s, Q.mult e) < ((weightedList s Q.mult).map Fin.val).length := by
    rw [List.length_map, length_weightedList]
    exact Nat.mod_lt _ hpos
  rw [List.getD_eq_getElem _ _ hk, List.getElem_map]
  rfl

theorem encodedRegularizedSlot_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {word : A → List Bool} {vertex slot : A → ℕ}
    (hw : ComputableInPolyTime word input encBits)
    (hu : ComputableInPolyTime vertex input encUnary)
    (hk : ComputableInPolyTime slot input encUnary) :
    ComputableInPolyTime (fun a => encodedRegularizedSlot (word a) (vertex a) (slot a))
      input encUnary := by
  have hindices := range.comp (encodedEdgeCount_computableInPolyTime.comp hw)
  have hinput := fst input encUnary
  have hidx := snd input encUnary
  have hmass := MultWeightedGame.encodedEdgeField_computableInPolyTime 7 (hw.comp hinput) hidx
  let source (x : A) :=
    (ForMathlib.weightedListGet? (MultWeightedGame.encodedEdgeField 7 (word x))
      (List.range (encodedEdgeCount (word x))) (vertex x)).getD 0
  have hsource : ComputableInPolyTime source input encUnary := optionGetDWithInput
    (ForMathlib.weightedListGet?_computableInPolyTime hindices hmass hu) (const 0)
  have hleft := MultWeightedGame.encodedEdgeField_computableInPolyTime 5 hw hsource
  let incident (x : A) (i : ℕ) :=
    encodedIncidentMultiplicity (word x) (MultWeightedGame.encodedEdgeField 5 (word x) (source x)) i
  have hincident : ComputableInPolyTime (fun p : A × ℕ => incident p.1 p.2)
      (encPair input encUnary) encUnary :=
    encodedIncidentMultiplicity_computableInPolyTime (hw.comp hinput) (hleft.comp hinput) hidx
  have hdegree := ForMathlib.unary_list_sum_computableInPolyTime.comp
    (mapWithInput (f := incident) hindices hincident)
  have hslot := unary_mod' hk hdegree
  exact optionGetDWithInput
    (ForMathlib.weightedListGet?_computableInPolyTime hindices hincident hslot) (const 0)

/-- Read the right endpoint of the edge selected by a regularized slot. -/
def encodedRegularizedRight (w : List Bool) (u k : ℕ) : ℕ :=
  MultWeightedGame.encodedEdgeField 6 w (encodedRegularizedSlot w u k)

theorem encodedRegularizedRight_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {word : A → List Bool} {vertex slot : A → ℕ}
    (hw : ComputableInPolyTime word input encBits)
    (hu : ComputableInPolyTime vertex input encUnary)
    (hk : ComputableInPolyTime slot input encUnary) :
    ComputableInPolyTime (fun a => encodedRegularizedRight (word a) (vertex a) (slot a))
      input encUnary :=
  MultWeightedGame.encodedEdgeField_computableInPolyTime 6 hw
    (encodedRegularizedSlot_computableInPolyTime hw hu hk)

theorem encodedRegularizedRight_encode (Q : MultWeightedGame) {D : ℕ}
    (u : Σ e : ↥(Finset.univ : Finset (Fin Q.nE)), Fin (Q.mult e))
    (i : ℕ) (k : Fin D)
    (hi : (encodedEdgeCopies Q.encode).getD i 0 = (u.1.val : ℕ)) :
    encodedRegularizedRight Q.encode i k =
      Q.rightIdx (auxEnum Finset.univ
        (fun e : Fin Q.nE => (⟨Q.leftIdx e, Q.leftIdx_lt e⟩ : Fin Q.nA)) Q.mult D u k) := by
  rw [encodedRegularizedRight, encodedRegularizedSlot_encode Q u i k hi,
    MultWeightedGame.encodedEdgeField_right_encode]

/-- Find the accepted right label for a given left label. -/
def encodedForwardLabel (w : List Bool) (e x : ℕ) : ℕ :=
  ((List.range (encodedRightAlphabetSize w)).find? (encodedAcceptanceBit w e x)).getD 0

theorem encodedForwardLabel_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {word : A → List Bool} {edge label : A → ℕ}
    (hw : ComputableInPolyTime word input encBits)
    (he : ComputableInPolyTime edge input encUnary)
    (hx : ComputableInPolyTime label input encUnary) :
    ComputableInPolyTime (fun a => encodedForwardLabel (word a) (edge a) (label a))
      input encUnary := by
  have hp := fst input encUnary
  have htest := encodedAcceptanceBit_computableInPolyTime (hw.comp hp) (he.comp hp)
    (hx.comp hp) (snd input encUnary)
  have hrange := range.comp (encodedRightAlphabetSize_computableInPolyTime.comp hw)
  exact optionGetDWithInput (findWith htest id' hrange) (const 0)

theorem encodedForwardLabel_encode (Q : MultWeightedGame) (e : Fin Q.nE) (x : Fin Q.sA)
    (y : Fin Q.sB) (hy : ∀ z : Fin Q.sB, Q.acc e x z = true ↔ z = y) :
    encodedForwardLabel Q.encode e x = y.val := by
  unfold encodedForwardLabel
  rw [encodedRightAlphabetSize_encode]
  have hfind : (List.range Q.sB).find? (encodedAcceptanceBit Q.encode e x) = some y.val := by
    rw [List.find?_range_eq_some]
    refine ⟨?_, List.mem_range.mpr y.isLt, ?_⟩
    · simpa using (hy y).2 rfl
    · intro j hj
      let z : Fin Q.sB := ⟨j, hj.trans y.isLt⟩
      rw [Bool.not_eq_true']
      change encodedAcceptanceBit Q.encode e x z = false
      rw [encodedAcceptanceBit_encode, Bool.eq_false_iff]
      intro hz
      have heq := congrArg Fin.val ((hy z).1 hz)
      exact (Nat.ne_of_lt hj) heq
  rw [hfind]
  rfl

/-- Find the left label accepted with the given right label. -/
def encodedInverseLabel (w : List Bool) (e y : ℕ) : ℕ :=
  ((List.range (MultWeightedGame.encodedLeftAlphabetSize w)).find? fun x =>
    encodedAcceptanceBit w e x y).getD 0

theorem encodedInverseLabel_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {word : A → List Bool} {edge label : A → ℕ}
    (hw : ComputableInPolyTime word input encBits)
    (he : ComputableInPolyTime edge input encUnary)
    (hy : ComputableInPolyTime label input encUnary) :
    ComputableInPolyTime (fun a => encodedInverseLabel (word a) (edge a) (label a))
      input encUnary := by
  have hp := fst input encUnary
  have htest := encodedAcceptanceBit_computableInPolyTime (hw.comp hp) (he.comp hp)
    (snd input encUnary) (hy.comp hp)
  have hrange := range.comp (MultWeightedGame.encodedLeftAlphabetSize_computableInPolyTime.comp hw)
  exact optionGetDWithInput (findWith htest id' hrange) (const 0)

theorem encodedInverseLabel_encode (Q : MultWeightedGame) (e : Fin Q.nE) (x : Fin Q.sA)
    (y : Fin Q.sB) (hx : ∀ z : Fin Q.sA, Q.acc e z y = true ↔ z = x) :
    encodedInverseLabel Q.encode e y = x.val := by
  simp only [encodedInverseLabel, MultWeightedGame.encodedLeftAlphabetSize_encode]
  have hfind : ((List.range Q.sA).find? fun z => encodedAcceptanceBit Q.encode e z y) =
      some x.val := by
    rw [List.find?_range_eq_some]
    refine ⟨?_, List.mem_range.mpr x.isLt, ?_⟩
    · simpa using (hx x).2 rfl
    · intro j hj
      let z : Fin Q.sA := ⟨j, hj.trans x.isLt⟩
      rw [Bool.not_eq_true']
      change encodedAcceptanceBit Q.encode e z y = false
      rw [encodedAcceptanceBit_encode, Bool.eq_false_iff]
      intro hz
      exact (Nat.ne_of_lt hj) (congrArg Fin.val ((hx z).1 hz))
  rw [hfind]
  rfl

/-- Apply an edge's label map and then the inverse of the reference edge's label map. -/
def encodedRelativeLabel (w : List Bool) (edge reference label : ℕ) : ℕ :=
  encodedInverseLabel w reference (encodedForwardLabel w edge label)

theorem encodedRelativeLabel_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {word : A → List Bool} {edge reference label : A → ℕ}
    (hw : ComputableInPolyTime word input encBits)
    (he : ComputableInPolyTime edge input encUnary)
    (hr : ComputableInPolyTime reference input encUnary)
    (hx : ComputableInPolyTime label input encUnary) :
    ComputableInPolyTime (fun a => encodedRelativeLabel (word a) (edge a) (reference a) (label a))
      input encUnary :=
  encodedInverseLabel_computableInPolyTime hw hr (encodedForwardLabel_computableInPolyTime hw he hx)

theorem encodedRelativeLabel_encode (Q : MultWeightedGame) (e r : Fin Q.nE)
    (p ref : Fin Q.sA ≃ Fin Q.sB) (x : Fin Q.sA)
    (hp : ∀ a b, Q.acc e a b = true ↔ p a = b)
    (hr : ∀ a b, Q.acc r a b = true ↔ ref a = b) :
    encodedRelativeLabel Q.encode e r x = (ref.symm (p x)).val := by
  have hf : encodedForwardLabel Q.encode e x = (p x).val :=
    encodedForwardLabel_encode Q e x (p x) fun z => (hp x z).trans eq_comm
  rw [encodedRelativeLabel, hf]
  apply encodedInverseLabel_encode
  intro z
  rw [hr, Equiv.eq_symm_apply]

/-- Select the first edge with positive multiplicity. -/
def encodedReferenceEdge (w : List Bool) : ℕ :=
  ((List.range (encodedEdgeCount w)).find? fun i =>
    !(MultWeightedGame.encodedEdgeField 7 w i == 0)).getD 0

theorem encodedReferenceEdge_computableInPolyTime :
    ComputableInPolyTime encodedReferenceEdge encBits encUnary := by
  have hmult := MultWeightedGame.encodedEdgeField_computableInPolyTime 7
    (fst encBits encUnary) (snd encBits encUnary)
  have htest := bool_not.comp (unary_beq' hmult (const 0))
  exact optionGetDWithInput
    (findWith htest id' (range.comp encodedEdgeCount_computableInPolyTime)) (const 0)

theorem encodedReferenceEdge_encode (Q : MultWeightedGame)
    (hM : 0 < ∑ e : Fin Q.nE, Q.mult e) :
    encodedReferenceEdge Q.encode = (posMultEdge Finset.univ Q.mult hM).val := by
  let r := posMultEdge Finset.univ Q.mult hM
  simp only [encodedReferenceEdge, encodedEdgeCount_encode]
  have hfind : ((List.range Q.nE).find? fun i =>
      !(MultWeightedGame.encodedEdgeField 7 Q.encode i == 0)) = some r.val := by
    rw [List.find?_range_eq_some]
    refine ⟨?_, List.mem_range.mpr r.isLt, ?_⟩
    · simpa using (Nat.ne_of_gt (posMultEdge_mult_pos Finset.univ Q.mult hM))
    · intro j hj
      let e : Fin Q.nE := ⟨j, hj.trans r.isLt⟩
      change (!(!(MultWeightedGame.encodedEdgeField 7 Q.encode e == 0))) = true
      simp only [Bool.not_not, MultWeightedGame.encodedEdgeField_mult_encode, Nat.beq_eq_true_eq]
      by_contra hn
      have hmem : e ∈ (Finset.univ : Finset (Fin Q.nE)).filter (fun i => 0 < Q.mult i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hn⟩
      exact (Nat.not_le_of_lt hj) (Finset.min'_le _ _ hmem)
  rw [hfind]
  rfl

/-- Encode the permutation at a regularized slot in the unary vector format. -/
def encodedRegularizedPerm (w : List Bool) (u k : ℕ) : List Bool :=
  writeUnaryVector (MultWeightedGame.encodedLeftAlphabetSize w)
    (encodedRelativeLabel w (encodedRegularizedSlot w u k) (encodedReferenceEdge w))

theorem encodedRegularizedPerm_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {word : A → List Bool} {vertex slot : A → ℕ}
    (hw : ComputableInPolyTime word input encBits)
    (hu : ComputableInPolyTime vertex input encUnary)
    (hk : ComputableInPolyTime slot input encUnary) :
    ComputableInPolyTime (fun a => encodedRegularizedPerm (word a) (vertex a) (slot a))
      input encBits := by
  have hp := fst input encUnary
  have he := encodedRegularizedSlot_computableInPolyTime hw hu hk
  have hr := encodedReferenceEdge_computableInPolyTime.comp hw
  exact writeUnaryVector_computableInPolyTime
    (MultWeightedGame.encodedLeftAlphabetSize_computableInPolyTime.comp hw)
    (encodedRelativeLabel_computableInPolyTime (hw.comp hp) (he.comp hp) (hr.comp hp)
      (snd input encUnary))

theorem encodedRegularizedPerm_encode (Q : MultWeightedGame) {D : ℕ}
    (u : Σ e : ↥(Finset.univ : Finset (Fin Q.nE)), Fin (Q.mult e))
    (i : ℕ) (k : Fin D)
    (hi : (encodedEdgeCopies Q.encode).getD i 0 = (u.1.val : ℕ))
    (hM : 0 < ∑ e : Fin Q.nE, Q.mult e)
    (p ref : Fin Q.sA ≃ Fin Q.sB)
    (hp : ∀ a b, Q.acc (auxEnum Finset.univ
      (fun e : Fin Q.nE => (⟨Q.leftIdx e, Q.leftIdx_lt e⟩ : Fin Q.nA)) Q.mult D u k) a b =
        true ↔ p a = b)
    (hr : ∀ a b, Q.acc (posMultEdge Finset.univ Q.mult hM) a b = true ↔ ref a = b) :
    encodedRegularizedPerm Q.encode i k = unaryVec (fun x => (ref.symm (p x)).val) := by
  simp only [encodedRegularizedPerm, MultWeightedGame.encodedLeftAlphabetSize_encode,
    encodedRegularizedSlot_encode Q u i k hi, encodedReferenceEdge_encode Q hM]
  exact writeUnaryVector_eq _ _ fun x => encodedRelativeLabel_encode Q _ _ p ref x hp hr

/-- Read the endpoint and permutation stored for a regularized edge. -/
def encodedRegularizedEdge (w : List Bool) (u k : ℕ) : ℕ × List Bool :=
  (encodedRegularizedRight w u k, encodedRegularizedPerm w u k)

theorem encodedRegularizedEdge_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {word : A → List Bool} {vertex slot : A → ℕ}
    (hw : ComputableInPolyTime word input encBits)
    (hu : ComputableInPolyTime vertex input encUnary)
    (hk : ComputableInPolyTime slot input encUnary) :
    ComputableInPolyTime (fun a => encodedRegularizedEdge (word a) (vertex a) (slot a))
      input (encPair encNat encBits) :=
  (unary_to_binary.comp (encodedRegularizedRight_computableInPolyTime hw hu hk)).prod
    (encodedRegularizedPerm_computableInPolyTime hw hu hk)

/-- Emit regularized edges in source-copy order, with consecutive slots for each copy. -/
def encodedRegularizedTable (c : ℕ) (w : List Bool) : List (ℕ × List Bool) :=
  let copies := (encodedEdgeCopies w).length
  let degree := copies * (c + 1)
  (List.range (copies * degree)).map fun i => encodedRegularizedEdge w (i / degree) (i % degree)

theorem encodedRegularizedTable_computableInPolyTime (c : ℕ) :
    ComputableInPolyTime (encodedRegularizedTable c) encBits
      (encList (encPair encNat encBits)) := by
  have hcopies := (length_list encUnary).comp encodedEdgeCopies_computableInPolyTime
  have hdegree := unary_mul' hcopies (const (c + 1))
  have hdegree' := hdegree.comp (fst encBits encUnary)
  have hi := snd encBits encUnary
  exact mapWithInput (range.comp (unary_mul' hcopies hdegree))
    (encodedRegularizedEdge_computableInPolyTime (fst encBits encUnary)
      (unary_div' hi hdegree') (unary_mod' hi hdegree'))

theorem encodedRegularizedTable_encode (c : ℕ) (Q : MultWeightedGame) :
    encodedRegularizedTable c Q.encode =
      let copies := ∑ e : Fin Q.nE, Q.mult e
      let degree := copies * (c + 1)
      (List.range (copies * degree)).map fun i =>
        encodedRegularizedEdge Q.encode (i / degree) (i % degree) := by
  simp only [encodedRegularizedTable, length_encodedEdgeCopies_encode]

/-- Duplicate each edge slot, numbering right vertices by the original index then the copy. -/
def encodedDuplicatedTable (c m : ℕ) (w : List Bool) : List (ℕ × List Bool) :=
  (encodedRegularizedTable c w).flatMap fun edge =>
    (List.range m).map fun j => (edge.1 * m + j, edge.2)

theorem encodedDuplicatedTable_computableInPolyTime (c m : ℕ) :
    ComputableInPolyTime (encodedDuplicatedTable c m) encBits
      (encList (encPair encNat encBits)) := by
  let edge := encPair encNat encBits
  let input := encPair encBits edge
  have he := (snd encBits edge).comp (fst input encUnary)
  have hj := unary_to_binary.comp (snd input encUnary)
  have hv := binary_add' (binary_mul' he.fst' (const m)) hj
  exact flatMapWithInput (encodedRegularizedTable_computableInPolyTime c)
    (mapWithInput (const (List.range m)) (hv.prod he.snd'))

/-- Compute one rounded multiplicity directly from a weighted game's wire encoding. -/
def encodedOuterMultiplicity (K qn qd c m : ℕ) (w : List Bool) (L a b : ℕ)
    (x y : List Bool) : ℕ :=
  let vertices := (encodedEdgeCopies w).length
  outerMultiplicity qn qd (MultWeightedGame.encodedLeftAlphabetSize w) vertices
    (vertices * (c + 1) * m) (RamMiddle.boundedCubeCount K w) L
    (encodedDuplicatedTable c m w) a b x y

theorem encodedOuterMultiplicity_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (K qn qd c m : ℕ) {w : A → List Bool} {L a b : A → ℕ} {x y : A → List Bool}
    (hw : ComputableInPolyTime w input encBits)
    (hL : ComputableInPolyTime L input encUnary)
    (ha : ComputableInPolyTime a input encNat) (hb : ComputableInPolyTime b input encNat)
    (hx : ComputableInPolyTime x input encBits) (hy : ComputableInPolyTime y input encBits) :
    ComputableInPolyTime (fun p => encodedOuterMultiplicity K qn qd c m
      (w p) (L p) (a p) (b p) (x p) (y p)) input encNat := by
  have hn := (length_list encUnary).comp (encodedEdgeCopies_computableInPolyTime.comp hw)
  exact outerMultiplicity_computableInPolyTime qn qd
    (MultWeightedGame.encodedLeftAlphabetSize_computableInPolyTime.comp hw) hn
    (unary_mul' (unary_mul' hn (const (c + 1))) (const m))
    ((RamMiddle.boundedCubeCount_computableInPolyTime K).comp hw) hL
    ((encodedDuplicatedTable_computableInPolyTime c m).comp hw) ha hb hx hy

/-- Compute the multiplicity for two vertices in the graph writer's flat numbering. -/
def encodedFlatMultiplicity (K qn qd c m : ℕ) (w : List Bool) (L u v : ℕ) : ℕ :=
  let cubes := RamMiddle.boundedCubeCount K w
  let width := MultWeightedGame.encodedLeftAlphabetSize w
  encodedOuterMultiplicity K qn qd c m w L (u / cubes) (v / cubes)
    (Cslib.BitString.lowBits width (u % cubes)) (Cslib.BitString.lowBits width (v % cubes))

theorem encodedFlatMultiplicity_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (K qn qd c m : ℕ) {w : A → List Bool} {L u v : A → ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (hL : ComputableInPolyTime L input encUnary)
    (hu : ComputableInPolyTime u input encNat) (hv : ComputableInPolyTime v input encNat) :
    ComputableInPolyTime (fun p => encodedFlatMultiplicity K qn qd c m
      (w p) (L p) (u p) (v p)) input encNat := by
  have hc := unary_to_binary.comp ((RamMiddle.boundedCubeCount_computableInPolyTime K).comp hw)
  have hR := MultWeightedGame.encodedLeftAlphabetSize_computableInPolyTime.comp hw
  exact encodedOuterMultiplicity_computableInPolyTime K qn qd c m hw hL
    (binary_div' hu hc) (binary_div' hv hc)
    (bitsLow hR (binary_mod' hu hc)) (bitsLow hR (binary_mod' hv hc))

theorem getElem?_flatMap_fixed {A B : Type} (f : A → List B) (m : ℕ)
    (hlen : ∀ a, (f a).length = m) (l : List A) (i : Fin l.length) (j : Fin m) :
    (l.flatMap f)[i.val * m + j.val]? = (f l[i.val])[j.val]? := by
  let earlier := (l.take i.val).flatMap f
  have hsize : earlier.length = i.val * m := by
    have hlength (s : List A) : (s.flatMap f).length = s.length * m := by
      induction s with
      | nil => simp
      | cons a rest ih => simp [List.flatMap_cons, hlen, ih, Nat.succ_mul, Nat.add_comm]
    rw [show earlier = (l.take i.val).flatMap f from rfl, hlength,
      List.length_take_of_le i.isLt.le]
  have hsplit : l.flatMap f = earlier ++ (f l[i.val] ++ (l.drop (i.val + 1)).flatMap f) := by
    conv_lhs => rw [← List.take_append_drop i.val l, List.drop_eq_getElem_cons i.isLt]
    simp only [List.flatMap_append, List.flatMap_cons, earlier]
  rw [hsplit, ← hsize, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [hlen]; exact j.isLt)]

theorem encodedDuplicatedTable_getElem? (c m : ℕ) (w : List Bool)
    (i : Fin (encodedRegularizedTable c w).length) (j : Fin m) :
    (encodedDuplicatedTable c m w)[i.val * m + j.val]? =
      some (let edge := (encodedRegularizedTable c w)[i.val]
        (edge.1 * m + j.val, edge.2)) := by
  unfold encodedDuplicatedTable
  rw [getElem?_flatMap_fixed _ m (by simp) _ i j]
  rw [List.getElem?_eq_getElem (by simpa using j.isLt)]
  simp

theorem encodedRegularizedTable_getElem (c : ℕ) (w : List Bool)
    (u : Fin (encodedEdgeCopies w).length)
    (k : Fin ((encodedEdgeCopies w).length * (c + 1))) :
    let d := (encodedEdgeCopies w).length * (c + 1)
    (encodedRegularizedTable c w)[u.val * d + k.val]'(by
      simp only [encodedRegularizedTable, List.length_map, List.length_range]
      exact calc
        _ < u.val * ((encodedEdgeCopies w).length * (c + 1)) +
            ((encodedEdgeCopies w).length * (c + 1)) := Nat.add_lt_add_left k.isLt _
        _ ≤ _ := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ u.isLt) =
      encodedRegularizedEdge w u k := by
  dsimp only
  simp only [encodedRegularizedTable, List.getElem_map, List.getElem_range]
  let d := (encodedEdgeCopies w).length * (c + 1)
  have hd : 0 < d := Nat.zero_lt_of_lt k.isLt
  have hdiv : (u.val * d + k.val) / d = u.val := by
    rw [Nat.mul_comm u.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt k.isLt, Nat.add_zero]
  have hmod : (u.val * d + k.val) % d = k.val := by
    rw [Nat.mul_comm u.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  change encodedRegularizedEdge w ((u.val * d + k.val) / d) ((u.val * d + k.val) % d) = _
  rw [hdiv, hmod]

end UniqueGames.KhotODonnell.RamMult

namespace UniqueGames.KhotODonnell.RamMult

open UniqueGames DKKMS ComputableLeaves ComputableEnum
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem encodedRegularizedEdge_koOuterQ (Q : MultWeightedGame) (c : ℕ)
    (h : isUniqueGameB Q = true) (u : (koOuterQ Q c h).U) (i : ℕ)
    (k : Fin (srcDeg Q c))
    (hi : (encodedEdgeCopies Q.encode).getD i 0 = (u.1.val : ℕ)) :
    encodedRegularizedEdge Q.encode i k =
      (((koOuterQ Q c h).edgeVertex u k : Fin Q.nB).val,
        unaryVec fun x => ((koOuterQ Q c h).edgePerm u k x).val) := by
  let e := auxEnum Finset.univ (srcLeft Q) Q.mult (srcDeg Q c) u k
  let p := equivOfBij (auxPerm Finset.univ Q.mult (srcAcc Q) (srcTotal_pos Q) (srcUniq Q h) e)
    (auxPerm_bij Finset.univ Q.mult (srcAcc Q) (srcTotal_pos Q) (srcUniq Q h) e)
  let ref := auxRef Finset.univ Q.mult (srcAcc Q) (srcTotal_pos Q) (srcUniq Q h)
  change (encodedRegularizedRight Q.encode i k, encodedRegularizedPerm Q.encode i k) =
    (Q.rightIdx e, unaryVec fun x => (ref.symm (p x)).val)
  rw [encodedRegularizedRight_encode Q u i k hi]
  congr 1
  apply encodedRegularizedPerm_encode Q u i k hi (srcTotal_pos Q) p ref
  · exact auxPerm_spec Finset.univ Q.mult (srcAcc Q) (srcTotal_pos Q) (srcUniq Q h) e
      (Finset.mem_univ e)
  · exact auxPerm_spec Finset.univ Q.mult (srcAcc Q) (srcTotal_pos Q) (srcUniq Q h) _
      (Finset.mem_univ _)

theorem encodedRegularizedEdge_koCopyEquiv (Q : MultWeightedGame) (c : ℕ)
    (h : isUniqueGameB Q = true) (i : Fin (srcTotal Q)) (k : Fin (srcDeg Q c)) :
    let u := (RamInstance.koCopyEquiv Q).symm i
    encodedRegularizedEdge Q.encode i k =
      (((koOuterQ Q c h).edgeVertex u k : Fin Q.nB).val,
        unaryVec fun x => ((koOuterQ Q c h).edgePerm u k x).val) := by
  dsimp only
  let u := (RamInstance.koCopyEquiv Q).symm i
  apply encodedRegularizedEdge_koOuterQ Q c h u i k
  have hi : RamInstance.koU Q u = i.val :=
    congrArg Fin.val ((RamInstance.koCopyEquiv Q).apply_symm_apply i)
  rw [← hi, RamInstance.koU, RamInstance.prefixMult, ← length_edgeCopies_prefix]
  exact encodedEdgeCopies_getD_block Q u.1.val u.2

theorem encodedRegularizedTable_koOuterQ (Q : MultWeightedGame) (c : ℕ)
    (h : isUniqueGameB Q = true) :
    encodedRegularizedTable c Q.encode =
      List.ofFn fun i : Fin (srcTotal Q * srcDeg Q c) =>
        let (u, k) := finProdFinEquiv.symm i
        let v := (RamInstance.koCopyEquiv Q).symm u
        (((koOuterQ Q c h).edgeVertex v k : Fin Q.nB).val,
          unaryVec fun x => ((koOuterQ Q c h).edgePerm v k x).val) := by
  rw [encodedRegularizedTable_encode]
  change ((List.range (srcTotal Q * srcDeg Q c)).map fun i =>
    encodedRegularizedEdge Q.encode (i / srcDeg Q c) (i % srcDeg Q c)) = _
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact encodedRegularizedEdge_koCopyEquiv Q c h
      (finProdFinEquiv.symm ⟨i, by simpa using hj⟩).1
      (finProdFinEquiv.symm ⟨i, by simpa using hj⟩).2

theorem outerEdgeAt_encodedDuplicatedTable (Q : MultWeightedGame) (c m : ℕ)
    (h : isUniqueGameB Q = true) (u : Fin (srcTotal Q)) (k : Fin (srcDeg Q c * m)) :
    let v := (RamInstance.koCopyEquiv Q).symm u
    let G := dupOuter (koOuterQ Q c h) m
    outerEdgeAt (encodedDuplicatedTable c m Q.encode) (srcDeg Q c * m) u k =
      ((G.edgeVertex v k).1.val * m + (G.edgeVertex v k).2.val,
        unaryVec fun x => (G.edgePerm v k x).val) := by
  let p := dupSlot k
  let i := finProdFinEquiv (u, p.1)
  have hlen : (encodedRegularizedTable c Q.encode).length = srcTotal Q * srcDeg Q c := by
    rw [encodedRegularizedTable_koOuterQ Q c h, List.length_ofFn]
  let idx : Fin (encodedRegularizedTable c Q.encode).length := ⟨i.val, hlen.symm ▸ i.isLt⟩
  have hidx : idx.val * m + p.2.val = u.val * (srcDeg Q c * m) + k.val := by
    have hk : k.val = p.2.val + m * p.1.val :=
      congrArg Fin.val (finProdFinEquiv.apply_symm_apply k).symm
    simp only [idx, i, finProdFinEquiv_apply_val, hk]
    ring
  have hread := encodedDuplicatedTable_getElem? c m Q.encode idx p.2
  rw [hidx] at hread
  have hedge : (encodedRegularizedTable c Q.encode)[idx.val] =
      let v := (RamInstance.koCopyEquiv Q).symm u
      (((koOuterQ Q c h).edgeVertex v p.1 : Fin Q.nB).val,
        unaryVec fun x => ((koOuterQ Q c h).edgePerm v p.1 x).val) := by
    simp only [encodedRegularizedTable_koOuterQ Q c h, List.getElem_ofFn]
    have hi : finProdFinEquiv.symm i = (u, p.1) := Equiv.symm_apply_apply _ _
    simpa only [idx, hi]
  rw [hedge] at hread
  unfold outerEdgeAt
  dsimp only
  change ((encodedDuplicatedTable c m Q.encode)[u.val * (srcDeg Q c * m) + k.val]?).getD
    (0, []) = _
  rw [hread]
  rfl

noncomputable def koDupLeftEquiv (Q : MultWeightedGame) (c m : ℕ)
    (h : isUniqueGameB Q = true) :
    (dupOuter (koOuterQ Q c h) m).U ≃ Fin (Fintype.card (dupOuter (koOuterQ Q c h) m).U) :=
  (RamInstance.koCopyEquiv Q).trans (finCongr (RamInstance.card_KoU Q).symm)

def koDupRightEquiv (Q : MultWeightedGame) (c m : ℕ) (h : isUniqueGameB Q = true) :
    (dupOuter (koOuterQ Q c h) m).V ≃ Fin (Fintype.card (dupOuter (koOuterQ Q c h) m).V) :=
  finProdFinEquiv.trans (finCongr (by
    change Q.nB * m = Fintype.card (Fin Q.nB × Fin m)
    simp))

theorem koDupRightEquiv_val (Q : MultWeightedGame) (c m : ℕ) (h : isUniqueGameB Q = true)
    (v : (dupOuter (koOuterQ Q c h) m).V) :
    (koDupRightEquiv Q c m h v).val = v.1.val * m + v.2.val := by
  let pair : Fin Q.nB × Fin m := v
  change (finProdFinEquiv pair).val = pair.1.val * m + pair.2.val
  rw [finProdFinEquiv_apply_val]
  ac_rfl

theorem koDupVertexIndex_decode (Q : MultWeightedGame) (c m : ℕ)
    (h : isUniqueGameB Q = true) (p : KOVertex (dupOuter (koOuterQ Q c h) m)) :
    let i := (koVertexEquivFinOfV (koOuterQ Q c h) m (koOuterQ_eV Q c h) p).val
    (i / 2 ^ Q.sA, Cslib.BitString.lowBits Q.sA (i % 2 ^ Q.sA)) =
      ((koDupRightEquiv Q c m h p.1).val, List.ofFn p.2) := by
  let b := ComputableBlowup.bitsEquivFin Q.sA p.2
  let v := (koDupRightEquiv Q c m h p.1).val
  have hi : (koVertexEquivFinOfV (koOuterQ Q c h) m (koOuterQ_eV Q c h) p).val =
      b.val + 2 ^ Q.sA * v := rfl
  simp only [hi, Nat.add_mul_div_left _ _ (Nat.two_pow_pos Q.sA),
    Nat.div_eq_of_lt b.isLt, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
  rw [lowBits_bitsEquivFin]

theorem encodedDuplicatedTable_eq_outerEdgeTable (Q : MultWeightedGame) (c m : ℕ)
    (h : isUniqueGameB Q = true) :
    encodedDuplicatedTable c m Q.encode =
      outerEdgeTable (dupOuter (koOuterQ Q c h) m)
        (koDupLeftEquiv Q c m h) (koDupRightEquiv Q c m h) := by
  have hlen : (encodedDuplicatedTable c m Q.encode).length =
      srcTotal Q * (srcDeg Q c * m) := by
    rw [encodedDuplicatedTable, List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate,
      encodedRegularizedTable_koOuterQ Q c h, List.length_ofFn]
    simp only [nsmul_eq_mul]
    exact Nat.mul_assoc _ _ _
  have hcard : Fintype.card (dupOuter (koOuterQ Q c h) m).U = srcTotal Q :=
    RamInstance.card_KoU Q
  apply List.ext_getElem
  · simp [hlen, outerEdgeTable, hcard]
  · intro i hi hj
    let index : Fin (srcTotal Q * (srcDeg Q c * m)) := ⟨i, hlen ▸ hi⟩
    let p := finProdFinEquiv.symm index
    have heq : p.1.val * (srcDeg Q c * m) + p.2.val = i := by
      simpa only [p, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using
        congrArg Fin.val (finProdFinEquiv.apply_symm_apply index)
    let u := (finCongr hcard.symm) p.1
    have ha := outerEdgeAt_encodedDuplicatedTable Q c m h p.1 p.2
    have hb := outerEdgeAt_outerEdgeTable (dupOuter (koOuterQ Q c h) m)
      (koDupLeftEquiv Q c m h) (koDupRightEquiv Q c m h) u p.2
    rw [koDupRightEquiv_val] at hb
    have hu : (koDupLeftEquiv Q c m h).symm u =
        (RamInstance.koCopyEquiv Q).symm p.1 := by
      rfl
    rw [hu] at hb
    have hr := ha.trans hb.symm
    simpa only [outerEdgeAt, u, finCongr_apply, Fin.val_cast, heq,
      List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using hr

theorem encodedFlatMultiplicity_eq_multMainC (Q : MultWeightedGame) (c m K : ℕ)
    (q eta : ℚ) {qn qd : ℕ} (hq : q = (qn : ℚ) / (qd : ℚ))
    (hd : 1 ≤ qd) (hle : qn + qn ≤ qd)
    (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2)
    (hK : Q.sA ≤ K) (h : isUniqueGameB Q = true)
    (u v : Fin (nMainC Q c m h)) :
    encodedFlatMultiplicity K qn qd c (dupAt m) Q.encode
      (koLQ (nMainC Q c m h) eta) u v = multMainC Q q eta c m h (u, v) := by
  let G := dupOuter (koOuterQ Q c h) (dupAt m)
  let E := koVertexEquivFinOfV (koOuterQ Q c h) (dupAt m) (koOuterQ_eV Q c h)
  let a := E.symm u
  let b := E.symm v
  have ha := koDupVertexIndex_decode Q c (dupAt m) h a
  have hb := koDupVertexIndex_decode Q c (dupAt m) h b
  change ((E a).val / _, _) = _ at ha
  change ((E b).val / _, _) = _ at hb
  have hau := E.apply_symm_apply u
  have hbv := E.apply_symm_apply v
  change E a = u at hau
  change E b = v at hbv
  rw [hau] at ha
  rw [hbv] at hb
  have hdia : koDiagMassQ q G < 1 :=
    koDiagMassQ_dupOuter_lt_one q (koOuterQ Q c h) hq0 hq1 (two_le_dupAt m)
  have hround := outerMultiplicity_outerEdgeTable hq hd hle G hdia
    (koDupLeftEquiv Q c (dupAt m) h) (koDupRightEquiv Q c (dupAt m) h) a b
    (koLQ (nMainC Q c m h) eta)
  have hcubes : RamMiddle.boundedCubeCount K Q.encode = 2 ^ Q.sA := by
    rw [RamMiddle.boundedCubeCount, MultWeightedGame.encodedLeftAlphabetSize_encode,
      min_eq_right hK]
  have ha₁ : u.val / 2 ^ Q.sA = (koDupRightEquiv Q c (dupAt m) h a.1).val :=
    congrArg Prod.fst ha
  have ha₂ : Cslib.BitString.lowBits Q.sA (u.val % 2 ^ Q.sA) = List.ofFn a.2 :=
    congrArg Prod.snd ha
  have hb₁ : v.val / 2 ^ Q.sA = (koDupRightEquiv Q c (dupAt m) h b.1).val :=
    congrArg Prod.fst hb
  have hb₂ : Cslib.BitString.lowBits Q.sA (v.val % 2 ^ Q.sA) = List.ofFn b.2 :=
    congrArg Prod.snd hb
  simp only [encodedFlatMultiplicity, encodedOuterMultiplicity, hcubes,
    MultWeightedGame.encodedLeftAlphabetSize_encode, length_encodedEdgeCopies_encode,
    encodedDuplicatedTable_eq_outerEdgeTable Q c (dupAt m) h,
    ha₁, ha₂, hb₁, hb₂]
  have hcard : Fintype.card G.U = srcTotal Q := RamInstance.card_KoU Q
  rw [hcard] at hround
  exact hround

theorem koGraphMainC_encode_from_weightedGame {A : Type} {input : A ↪ List Bool}
    (Q : A → MultWeightedGame) (hw : ComputableInPolyTime (fun a => (Q a).encode) input encBits)
    (K c qn qd : ℕ) (q δ eta : ℚ) (hq : q = (qn : ℚ) / (qd : ℚ))
    (hd : 1 ≤ qd) (hle : qn + qn ≤ qd)
    (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2) (heta : (0 : ℝ) < (eta : ℝ))
    (hK : ∀ a, (Q a).sA ≤ K) (h : ∀ a, isUniqueGameB (Q a) = true) :
    ComputableInPolyTime (fun a => Hardness.BundledGraph.encode
      (koGraphMainC (Q a) q eta c ⌈1 / δ⌉₊ hq0 hq1 heta (h a))) input encBits := by
  let m := (⌈1 / δ⌉₊ : ℕ)
  have hn : ComputableInPolyTime (fun a => nMainC (Q a) c m (h a)) input encUnary :=
    ((RamMiddle.boundedMainVertexCount_computableInPolyTime K m).comp hw).of_enc_eq
      fun a => congrArg encUnary (RamMiddle.boundedMainVertexCount_encode K m c (Q a) (hK a) (h a)).symm
  obtain ⟨hL, _, _⟩ := RamBlowup.koFieldParameters_computableInPolyTime hn eta
  have htable := encodedFlatMultiplicity_computableInPolyTime K qn qd c (dupAt m)
    (hw.comp (fst input (encPair encNat encNat)))
    (hL.comp (fst input (encPair encNat encNat)))
    (snd input (encPair encNat encNat)).fst' (snd input (encPair encNat encNat)).snd'
  exact RamMiddle.koGraphMainC_encode_computableInPolyTime Q h q δ eta c hq0 hq1 heta hn htable
    (fun a u v => (encodedFlatMultiplicity_eq_multMainC (Q a) c m K q eta hq hd hle
      hq0 hq1 (hK a) (h a) u v).symm)

open RamBlowup ComputableField in
/-- Write the main graph using only the source wire encoding. -/
def encodedMainGraph (K c qn qd m : ℕ) (eta : ℚ) (w : List Bool) : List Bool :=
  let n := RamMiddle.boundedMainVertexCount K m w
  let L := koLQ n eta
  let k := koKQ n eta
  let mult := encodedFlatMultiplicity K qn qd c (dupAt m) w L
  Hardness.BundledGraph.writeAdjacency (n * 2 ^ k)
    (fun u v => decide (adjBitNat k (koMod k) L mult u v = 1))

open RamBlowup in
theorem encodedMainGraph_computableInPolyTime (K c qn qd m : ℕ) (eta : ℚ) :
    ComputableInPolyTime (encodedMainGraph K c qn qd m eta) encBits encBits := by
  have hn := RamMiddle.boundedMainVertexCount_computableInPolyTime K m
  obtain ⟨hL, hk, hwidth⟩ := koFieldParameters_computableInPolyTime hn eta
  let vertices := encPair encUnary encUnary
  let indices := encPair encNat encNat
  let data := encPair encBits vertices
  have hw := fst encBits vertices
  have huv := snd encBits vertices
  have hsrc := hw.comp (fst data indices)
  have hidx := snd data indices
  have htable := encodedFlatMultiplicity_computableInPolyTime K qn qd c (dupAt m)
    hsrc (hL.comp hsrc) hidx.fst' hidx.snd'
  have hmod := koMod_computableInPolyTime hk hwidth
  unfold encodedMainGraph
  dsimp only
  apply Hardness.BundledGraph.writeAdjacency_computableInPolyTime (unary_mul' hn hwidth)
  exact adjBitNat_computableInPolyTime
      (mult := fun (p : List Bool × (ℕ × ℕ)) =>
        encodedFlatMultiplicity K qn qd c (dupAt m) p.1
          (koLQ (RamMiddle.boundedMainVertexCount K m p.1) eta))
      (hk.comp hw) (hmod.comp hw) (hL.comp hw)
      (unary_to_binary.comp huv.fst') (unary_to_binary.comp huv.snd') htable

open RamBlowup ComputableField in
theorem encodedMainGraph_eq (Q : MultWeightedGame) (K c qn qd m : ℕ) (q eta : ℚ)
    (hq : q = (qn : ℚ) / (qd : ℚ)) (hd : 1 ≤ qd) (hle : qn + qn ≤ qd)
    (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2) (heta : (0 : ℝ) < (eta : ℝ))
    (hK : Q.sA ≤ K) (h : isUniqueGameB Q = true) :
    encodedMainGraph K c qn qd m eta Q.encode =
      Hardness.BundledGraph.encode (koGraphMainC Q q eta c m hq0 hq1 heta h) := by
  let n := nMainC Q c m h
  let G := koGraphMainC Q q eta c m hq0 hq1 heta h
  have hn : G.n = n * 2 ^ koKQ n eta := by
    change (koGraphAt (koKernelC n eta) _ _ _).n = _
    rw [koGraphAt_n]
    exact card_Vtx_koF n (koLQ n eta) (koKQ n eta)
      (Blowup.logScale_le_fieldExp n ⌈1 / eta⌉₊) (Blowup.fieldExp_pos n ⌈1 / eta⌉₊)
  simp only [encodedMainGraph, RamMiddle.boundedMainVertexCount_encode K m c Q hK h]
  change Hardness.BundledGraph.writeAdjacency (n * 2 ^ koKQ n eta) _ =
    Hardness.BundledGraph.encode G
  rw [← hn]
  apply Hardness.BundledGraph.writeAdjacency_eq
  intro u v
  refine (adjBitNat_decide_eq_edge
    (Blowup.logScale_le_fieldExp n ⌈1 / eta⌉₊) (Blowup.fieldExp_pos n ⌈1 / eta⌉₊)
    (multMainC Q q eta c m h) (encodedFlatMultiplicity K qn qd c (dupAt m) Q.encode (koLQ n eta))
    (fun a b => (encodedFlatMultiplicity_eq_multMainC Q c m K q eta hq hd hle
      hq0 hq1 hK h a b).symm)
    (RamMiddle.multMainC_le_pow Q q eta c m hq0 hq1 h)
    (koEdgesMainC_ne Q q eta c m hq0 hq1 heta h) u v).trans ?_
  exact decide_eq_decide.mpr Iff.rfl

/-- The bounded reduction's wire map, including its fixed outputs outside the main case. -/
def encodedBoundedGraph (K c qn qd : ℕ) (δ eta : ℚ)
    (heta : (0 : ℝ) < (eta : ℝ)) : List Bool → List Bool :=
  RamMiddle.koGraphDispatch K
    (Hardness.BundledGraph.encode (koGraphDegC eta ⌈1 / δ⌉₊ heta))
    (encodedMainGraph K c qn qd ⌈1 / δ⌉₊ eta)

theorem encodedBoundedGraph_computableInPolyTime (K c qn qd : ℕ) (δ eta : ℚ)
    (heta : (0 : ℝ) < (eta : ℝ)) :
    ComputableInPolyTime (encodedBoundedGraph K c qn qd δ eta heta) encBits encBits :=
  RamMiddle.koGraphDispatch_computableInPolyTime K _
    (encodedMainGraph_computableInPolyTime K c qn qd ⌈1 / δ⌉₊ eta)

theorem encodedBoundedGraph_encode (Q : MultWeightedGame) (K c qn qd : ℕ) (q δ eta : ℚ)
    (hq : q = (qn : ℚ) / (qd : ℚ)) (hd : 1 ≤ qd) (hle : qn + qn ≤ qd)
    (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2) (heta : (0 : ℝ) < (eta : ℝ)) :
    encodedBoundedGraph K c qn qd δ eta heta Q.encode =
      Hardness.BundledGraph.encode (RamMiddle.koGraphBounded K Q q δ eta c hq0 hq1 heta) :=
  RamMiddle.koGraphDispatch_encode K Q q δ eta c hq0 hq1 heta fun hK _ h =>
    encodedMainGraph_eq Q K c qn qd ⌈1 / δ⌉₊ q eta hq hd hle hq0 hq1 heta hK h

end UniqueGames.KhotODonnell.RamMult

namespace UniqueGames.KhotODonnell.RamMiddle

namespace Arm

/-- Present a rational kernel parameter using nonnegative integers. -/
theorem exists_ratRep (q : ℚ) (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2) :
    ∃ qn qd : ℕ, q = (qn : ℚ) / (qd : ℚ) ∧ qn + qn ≤ qd ∧ 1 ≤ qd := by
  have h0 : (0 : ℚ) ≤ q := by exact_mod_cast hq0
  have h1 : q ≤ 1 / 2 := by
    have h : ((q : ℝ)) ≤ (((1 : ℚ) / 2 : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast h
  have hden : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  have hnum : (0 : ℤ) ≤ q.num := Rat.num_nonneg.mpr h0
  have hcast : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
  refine ⟨q.num.toNat, q.den, ?_, ?_, q.pos⟩
  · rw [hcast, Rat.num_div_den]
  · have h2 : (q.num : ℚ) / (q.den : ℚ) ≤ 1 / 2 := by rw [Rat.num_div_den]; exact h1
    rw [div_le_div_iff₀ hden (by norm_num)] at h2
    have h3 : (q.num : ℚ) * 2 ≤ (q.den : ℚ) := by linarith
    have h4 : (q.num.toNat : ℚ) * 2 ≤ (q.den : ℚ) := by rw [hcast]; exact h3
    have h5 : (q.num.toNat * 2 : ℕ) ≤ (q.den : ℕ) := by exact_mod_cast h4
    omega

end Arm

open DKKMS RamMult

theorem encodedGapReducesPoly_koGraphBounded (K : ℕ) (q δ eta : ℚ) (c : ℕ)
    (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2) (heta : (0 : ℝ) < (eta : ℝ))
    (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) ≤ 1 / 100) (hδ : (0 : ℝ) < (δ : ℝ))
    (hc : (1 : ℝ) / ((c : ℝ) + 1) ≤ koEta (q : ℝ)) :
    EncodedGapReducesPoly multWeightedGameEncoding Hardness.bundledGraphEncoding
      (fun Q => Q.sA ≤ K ∧ Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.Yes (1 / 2))
      (fun Q => Q.sA ≤ K ∧ Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.No (koGamma (q : ℝ) / 2))
      (fun Γ => ∃ t : Fin Γ.n → Bool,
        1 / 2 + (q : ℝ) / 9 - (δ : ℝ) - (eta : ℝ) ≤ Γ.cutFraction t)
      (fun Γ => ∀ t : Fin Γ.n → Bool,
        Γ.cutFraction t ≤ 1 / 2 + koGoodThreshold (q : ℝ) + (δ : ℝ) + (eta : ℝ)) := by
  obtain ⟨qn, qd, hrat, hle, hd⟩ := Arm.exists_ratRep q hq0 hq1
  refine ⟨encodedBoundedGraph K c qn qd δ eta heta,
    encodedBoundedGraph_computableInPolyTime K c qn qd δ eta heta, ?_, ?_⟩
  · rintro Q ⟨hK, hQ⟩
    refine ⟨koGraphBounded K Q q δ eta c hq0 hq1 heta,
      encodedBoundedGraph_encode Q K c qn qd q δ eta hrat hd hle hq0 hq1 heta, ?_⟩
    rw [koGraphBounded_eq K Q q δ eta c hq0 hq1 heta hK]
    exact koGraphComputable_yes Q q δ eta c hq0 hq1 heta hq hq' hδ hc hQ
  · rintro Q ⟨hK, hQ⟩
    refine ⟨koGraphBounded K Q q δ eta c hq0 hq1 heta,
      encodedBoundedGraph_encode Q K c qn qd q δ eta hrat hd hle hq0 hq1 heta, ?_⟩
    rw [koGraphBounded_eq K Q q δ eta c hq0 hq1 heta hK]
    exact koGraphComputable_no Q q δ eta c hq0 hq1 heta hq hq' hδ hc hQ

end UniqueGames.KhotODonnell.RamMiddle
