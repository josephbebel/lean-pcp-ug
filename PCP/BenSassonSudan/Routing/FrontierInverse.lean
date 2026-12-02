import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

namespace PCP.BenSassonSudan

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- The key of the first row whose value matches the target, defaulting to the empty word. -/
def routingFirstMatch (target : List Bool) : List (List Bool × List Bool) → List Bool
  | [] => []
  | (key, value) :: rows =>
      if value = target then key else routingFirstMatch target rows

theorem routingFirstMatch_eq_getD (target : List Bool) (rows : List (List Bool × List Bool)) :
    routingFirstMatch target rows = (rows.map Prod.fst).getD
      (@List.idxOf (List Bool) instBEqOfDecidableEq target (rows.map Prod.snd)) [] := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨key, value⟩
    by_cases h : value = target
    · subst value
      simp [routingFirstMatch]
    · have h' : target ≠ value := Ne.symm h
      simpa [routingFirstMatch, List.idxOf_cons, h, h'] using ih

theorem routingFirstMatch_computableInPolyTime :
    ComputableInPolyTime
      (fun p : List (List Bool × List Bool) × List Bool => routingFirstMatch p.2 p.1)
      (encPair (encList (encPair encBits encBits)) encBits) encBits := by
  let row := encPair encBits encBits
  have hrows := fst (encList row) encBits
  have htarget := snd (encList row) encBits
  have hkeys := (map (fst encBits encBits)).comp hrows
  have hvalues := (map (snd encBits encBits)).comp hrows
  exact (listGetDWithInput hkeys (idxOfWithInput hvalues htarget) []).of_enc_eq
    fun p => congrArg encBits (routingFirstMatch_eq_getD p.2 p.1)

abbrev RoutingRows := List (List Bool × List Bool)

abbrev routingRowsEncoding : RoutingRows ↪ List Bool := encList (encPair encBits encBits)

/-- Compute the conjugate of a word operation by the permutation stored in the table. -/
def routingConjugate (toggle : List Bool → List Bool) (rows : RoutingRows) : RoutingRows :=
  rows.map fun row => (row.1, routingFirstMatch (toggle row.2) rows)

theorem routingConjugate_computableInPolyTime {toggle : List Bool → List Bool}
    (htoggle : ComputableInPolyTime toggle encBits encBits) :
    ComputableInPolyTime (routingConjugate toggle) routingRowsEncoding routingRowsEncoding := by
  let erow := encPair encBits encBits
  have htable := fst routingRowsEncoding erow
  have hrow := snd routingRowsEncoding erow
  have hkey := (fst encBits encBits).comp hrow
  have hvalue := (snd encBits encBits).comp hrow
  have hinv := routingFirstMatch_computableInPolyTime.comp (htable.prod (htoggle.comp hvalue))
  exact mapWithInput (f := fun rows row => (row.1, routingFirstMatch (toggle row.2) rows))
    id' (hkey.prod hinv)

/-- Compute the two inverse lookups that form the routing stage's gamma permutation. -/
def routingGamma (alpha beta : RoutingRows) : RoutingRows :=
  alpha.map fun row => (row.1, routingFirstMatch (routingFirstMatch row.1 beta) alpha)

theorem routingGamma_computableInPolyTime :
    ComputableInPolyTime (fun p : RoutingRows × RoutingRows => routingGamma p.1 p.2)
      (encPair routingRowsEncoding routingRowsEncoding) routingRowsEncoding := by
  let tables := encPair routingRowsEncoding routingRowsEncoding
  let erow := encPair encBits encBits
  have htables := fst tables erow
  have hrow := snd tables erow
  have hkey := (fst encBits encBits).comp hrow
  have ha := (fst routingRowsEncoding routingRowsEncoding).comp htables
  have hb := (snd routingRowsEncoding routingRowsEncoding).comp htables
  have hfirst := routingFirstMatch_computableInPolyTime.comp (hb.prod hkey)
  have hsecond := routingFirstMatch_computableInPolyTime.comp (ha.prod hfirst)
  exact mapWithInput
    (f := fun p row => (row.1, routingFirstMatch (routingFirstMatch row.1 p.2) p.1))
    (fst routingRowsEncoding routingRowsEncoding) (hkey.prod hsecond)

def routingToggleFirst (w : List Bool) : List Bool := (!(w.headD false)) :: w.drop 1

theorem routingToggleFirst_computableInPolyTime :
    ComputableInPolyTime routingToggleFirst encBits encBits := by
  have hhead := (headD (encA := encBool) false).comp bitsToList
  have hsingle : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    (id' (encIn := encBool)).of_enc_eq (fun _ => rfl)
  exact bitsAppend (hsingle.comp (bool_not.comp hhead)) (bitsDropWithInput id' (const 1))

def routingToggleLast (w : List Bool) : List Bool := (routingToggleFirst w.reverse).reverse

theorem routingToggleLast_computableInPolyTime :
    ComputableInPolyTime routingToggleLast encBits encBits :=
  bitsReverse.comp (routingToggleFirst_computableInPolyTime.comp bitsReverse)

/-- Construct the two conjugates from the forward and backward tables. -/
def routingFrontierPermutations (forward backward : RoutingRows) : RoutingRows × RoutingRows × RoutingRows :=
  let alpha := routingConjugate routingToggleLast forward
  let beta := routingConjugate routingToggleFirst backward
  (alpha, beta, routingGamma alpha beta)

theorem routingFrontierPermutations_computableInPolyTime :
    ComputableInPolyTime (fun p : RoutingRows × RoutingRows => routingFrontierPermutations p.1 p.2)
      (encPair routingRowsEncoding routingRowsEncoding)
      (encPair routingRowsEncoding (encPair routingRowsEncoding routingRowsEncoding)) := by
  have ha := (routingConjugate_computableInPolyTime routingToggleLast_computableInPolyTime).comp
    (fst routingRowsEncoding routingRowsEncoding)
  have hb := (routingConjugate_computableInPolyTime routingToggleFirst_computableInPolyTime).comp
    (snd routingRowsEncoding routingRowsEncoding)
  exact ha.prod (hb.prod (routingGamma_computableInPolyTime.comp (ha.prod hb)))

theorem routingFirstMatch_length_le (target : List Bool) (rows : RoutingRows) :
    (routingFirstMatch target rows).length ≤ (rows.map Prod.fst).flatten.length := by
  induction rows with
  | nil => simp [routingFirstMatch]
  | cons row rows ih =>
    rcases row with ⟨key, value⟩
    by_cases h : value = target <;>
      simp only [routingFirstMatch, h, ite_true, ite_false, List.map_cons, Prod.fst,
        List.flatten_cons, List.length_append] <;> omega

def routingFrontierOrbitStep (rows : RoutingRows) (state : List Bool × List Bool) :
    List Bool × List Bool :=
  let next := routingFirstMatch state.1 rows
  (next, if Cslib.BitString.wordLt next state.2 then next else state.2)

theorem routingFrontierOrbitStep_computableInPolyTime :
    ComputableInPolyTime
      (fun p : RoutingRows × (List Bool × List Bool) => routingFrontierOrbitStep p.1 p.2)
      (encPair routingRowsEncoding (encPair encBits encBits)) (encPair encBits encBits) := by
  let state := encPair encBits encBits
  have hrows := fst routingRowsEncoding state
  have hstate := snd routingRowsEncoding state
  have hcurrent := (fst encBits encBits).comp hstate
  have hbest := (snd encBits encBits).comp hstate
  have hnext := routingFirstMatch_computableInPolyTime.comp (hrows.prod hcurrent)
  exact hnext.prod (ite (bitsWordLt hnext hbest) hnext hbest)

/-- Walk a routing orbit for a specified number of steps and keep its least word. -/
def routingFrontierOrbitMin (rows : RoutingRows) (key : List Bool) (count : ℕ) : List Bool :=
  ((routingFrontierOrbitStep rows)^[count] (key, key)).2

theorem routingFrontierOrbitMin_computableInPolyTime :
    ComputableInPolyTime
      (fun p : RoutingRows × List Bool × ℕ => routingFrontierOrbitMin p.1 p.2.1 p.2.2)
      (encPair routingRowsEncoding (encPair encBits encUnary)) encBits := by
  let state := encPair encBits encBits
  let rest := encPair encBits encUnary
  let input := encPair routingRowsEncoding rest
  have hr := fst routingRowsEncoding rest
  have hrest := snd routingRowsEncoding rest
  have hkey := (fst encBits encUnary).comp hrest
  have hcount := (snd encBits encUnary).comp hrest
  have hstep := routingFrontierOrbitStep_computableInPolyTime.comp
    ((hr.comp (fst input state)).prod (snd input state))
  have hkeys := (map (fst encBits encBits)).comp hr
  have hlength := length_bits.comp (bitsFlatten hkeys)
  have hbound : ∀ (p : RoutingRows × List Bool × ℕ) (s : List Bool × List Bool),
      (state (routingFrontierOrbitStep p.1 s)).length ≤
        (state s).length + 3 * (p.1.map Prod.fst).flatten.length := by
    intro p s
    have h := routingFirstMatch_length_le s.1 p.1
    simp only [state, length_encPair, encBits_apply, routingFrontierOrbitStep]
    split <;> omega
  have hiter := iterateWithInput_of_bounded_growth hcount (hkey.prod hkey) hstep
    ⟨(unary_mul' (const 3) hlength).polyBounded, hbound⟩
  exact (snd encBits encBits).comp hiter

/-- A common-column bit compares the least addresses reached from the key and its alpha image. -/
def routingFrontierColor (alpha gamma : RoutingRows) (key : List Bool) : Bool :=
  let alphaKey := routingFirstMatch key alpha
  Cslib.BitString.wordLt (routingFrontierOrbitMin gamma key gamma.length)
    (routingFrontierOrbitMin gamma alphaKey gamma.length)

theorem routingFrontierColor_computableInPolyTime :
    ComputableInPolyTime
      (fun p : (RoutingRows × RoutingRows) × List Bool => routingFrontierColor p.1.1 p.1.2 p.2)
      (encPair (encPair routingRowsEncoding routingRowsEncoding) encBits) encBool := by
  let tables := encPair routingRowsEncoding routingRowsEncoding
  have ht := fst tables encBits
  have hk := snd tables encBits
  have ha := (fst routingRowsEncoding routingRowsEncoding).comp ht
  have hg := (snd routingRowsEncoding routingRowsEncoding).comp ht
  have hc := (length_list (encPair encBits encBits)).comp hg
  have hαk := routingFirstMatch_computableInPolyTime.comp (ha.prod hk)
  have hleft := routingFrontierOrbitMin_computableInPolyTime.comp (hg.prod (hk.prod hc))
  have hright := routingFrontierOrbitMin_computableInPolyTime.comp (hg.prod (hαk.prod hc))
  exact bitsWordLt hleft hright

/-- Compute one common-column bit for each input row, preserving row order. -/
def routingFrontierColumn (forward backward : RoutingRows) : List Bool :=
  let (alpha, _, gamma) := routingFrontierPermutations forward backward
  forward.map fun row => routingFrontierColor alpha gamma row.1

theorem routingFrontierColumn_computableInPolyTime :
    ComputableInPolyTime (fun p : RoutingRows × RoutingRows => routingFrontierColumn p.1 p.2)
      (encPair routingRowsEncoding routingRowsEncoding) encBits := by
  let erow := encPair encBits encBits
  let input := encPair routingRowsEncoding routingRowsEncoding
  have hp := routingFrontierPermutations_computableInPolyTime.comp (fst input erow)
  have ha := (fst routingRowsEncoding (encPair routingRowsEncoding routingRowsEncoding)).comp hp
  have hg := (snd routingRowsEncoding routingRowsEncoding).comp
    ((snd routingRowsEncoding (encPair routingRowsEncoding routingRowsEncoding)).comp hp)
  have hk := (fst encBits encBits).comp (snd input erow)
  have htest := routingFrontierColor_computableInPolyTime.comp ((ha.prod hg).prod hk)
  exact mapToBitsWithInput (f := fun (p : RoutingRows × RoutingRows) (row : List Bool × List Bool) =>
    routingFrontierColor (routingFrontierPermutations p.1 p.2).1
      (routingFrontierPermutations p.1 p.2).2.2 row.1)
    (fst routingRowsEncoding routingRowsEncoding) htest

def routingFrontierUpdate (forward : Bool) (columns rows : RoutingRows) : RoutingRows :=
  rows.map fun (key, value) =>
    let bit := (routingFirstMatch key columns).headD false
    (key, if forward then [bit] ++ (value.reverse.drop 1).reverse else value.drop 1 ++ [bit])

theorem routingFrontierUpdate_computableInPolyTime (forward : Bool) :
    ComputableInPolyTime (fun p : RoutingRows × RoutingRows => routingFrontierUpdate forward p.1 p.2)
      (encPair routingRowsEncoding routingRowsEncoding) routingRowsEncoding := by
  let tables := encPair routingRowsEncoding routingRowsEncoding
  let row := encPair encBits encBits
  have hp := fst tables row
  have hr := snd tables row
  have hcolumns := (fst routingRowsEncoding routingRowsEncoding).comp hp
  have hkey := (fst encBits encBits).comp hr
  have hvalue := (snd encBits encBits).comp hr
  have hcolor := routingFirstMatch_computableInPolyTime.comp (hcolumns.prod hkey)
  have hsingle : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    (id' (encIn := encBool)).of_enc_eq (fun _ => rfl)
  have hb := hsingle.comp ((headD (encA := encBool) false).comp (bitsToList.comp hcolor))
  have hf := bitsAppend hb (bitsReverse.comp (bitsDropWithInput (bitsReverse.comp hvalue) (const 1)))
  have hg := bitsAppend (bitsDropWithInput hvalue (const 1)) hb
  have hrows := snd routingRowsEncoding routingRowsEncoding
  cases forward
  · exact mapWithInput (f := fun p r =>
      (r.1, r.2.drop 1 ++ [(routingFirstMatch r.1 p.1).headD false])) hrows (hkey.prod hg)
  · exact mapWithInput (f := fun p r =>
      (r.1, [(routingFirstMatch r.1 p.1).headD false] ++ (r.2.reverse.drop 1).reverse))
      hrows (hkey.prod hf)

/-- Store each common-column bit with the address of its row. -/
def routingFrontierColumnRows (forward backward : RoutingRows) : RoutingRows :=
  let (alpha, _, gamma) := routingFrontierPermutations forward backward
  forward.map fun row => ([routingFrontierColor alpha gamma row.1], row.1)

theorem routingFrontierColumnRows_computableInPolyTime :
    ComputableInPolyTime (fun p : RoutingRows × RoutingRows => routingFrontierColumnRows p.1 p.2)
      (encPair routingRowsEncoding routingRowsEncoding) routingRowsEncoding := by
  let erow := encPair encBits encBits
  let input := encPair routingRowsEncoding routingRowsEncoding
  have hp := routingFrontierPermutations_computableInPolyTime.comp (fst input erow)
  have ha := (fst routingRowsEncoding (encPair routingRowsEncoding routingRowsEncoding)).comp hp
  have hg := (snd routingRowsEncoding routingRowsEncoding).comp
    ((snd routingRowsEncoding (encPair routingRowsEncoding routingRowsEncoding)).comp hp)
  have hk := (fst encBits encBits).comp (snd input erow)
  have htest := routingFrontierColor_computableInPolyTime.comp ((ha.prod hg).prod hk)
  have hsingle : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    (id' (encIn := encBool)).of_enc_eq (fun _ => rfl)
  exact mapWithInput (f := fun (p : RoutingRows × RoutingRows) (row : List Bool × List Bool) =>
    ([routingFrontierColor (routingFrontierPermutations p.1 p.2).1
      (routingFrontierPermutations p.1 p.2).2.2 row.1], row.1))
    (fst routingRowsEncoding routingRowsEncoding) ((hsingle.comp htest).prod hk)

/-- Compute the updated forward and backward tables together with the emitted common column. -/
def routingFrontierStage (forward backward : RoutingRows) : RoutingRows × RoutingRows × List Bool :=
  let columns := routingFrontierColumnRows forward backward
  (routingFrontierUpdate true columns forward, routingFrontierUpdate false columns backward,
    (columns.map Prod.fst).flatten)

theorem routingFrontierStage_computableInPolyTime :
    ComputableInPolyTime (fun p : RoutingRows × RoutingRows => routingFrontierStage p.1 p.2)
      (encPair routingRowsEncoding routingRowsEncoding)
      (encPair routingRowsEncoding (encPair routingRowsEncoding encBits)) := by
  have hc := routingFrontierColumnRows_computableInPolyTime
  have hf := (routingFrontierUpdate_computableInPolyTime true).comp
    (hc.prod (fst routingRowsEncoding routingRowsEncoding))
  have hb := (routingFrontierUpdate_computableInPolyTime false).comp
    (hc.prod (snd routingRowsEncoding routingRowsEncoding))
  have hbits := bitsFlatten ((map (fst encBits encBits)).comp hc)
  exact hf.prod (hb.prod hbits)

abbrev RoutingHistory := RoutingRows × RoutingRows × List (List Bool)

abbrev routingHistoryEncoding : RoutingHistory ↪ List Bool :=
  encPair routingRowsEncoding (encPair routingRowsEncoding (encList encBits))

def routingFrontierHistoryStep (state : RoutingHistory) : RoutingHistory :=
  let (forward, backward, column) := routingFrontierStage state.1 state.2.1
  (forward, backward, state.2.2 ++ [column])

theorem routingFrontierHistoryStep_computableInPolyTime :
    ComputableInPolyTime routingFrontierHistoryStep routingHistoryEncoding routingHistoryEncoding := by
  let rest := encPair routingRowsEncoding (encList encBits)
  have hf := fst routingRowsEncoding rest
  have hr := snd routingRowsEncoding rest
  have hb := (fst routingRowsEncoding (encList encBits)).comp hr
  have hh := (snd routingRowsEncoding (encList encBits)).comp hr
  have hs := routingFrontierStage_computableInPolyTime.comp (hf.prod hb)
  have hg := (fst routingRowsEncoding (encPair routingRowsEncoding encBits)).comp hs
  have hbr := (snd routingRowsEncoding (encPair routingRowsEncoding encBits)).comp hs
  have hn := (fst routingRowsEncoding encBits).comp hbr
  have hc := (snd routingRowsEncoding encBits).comp hbr
  have hsingle : ComputableInPolyTime (fun w : List Bool => [w]) encBits (encList encBits) := by
    exact mapConst [()] (f := fun w _ => w) (fun _ _ => id')
  have happ := listAppend' hh (hsingle.comp hc)
  exact hg.prod (hn.prod happ)

theorem routingRowsEncoding_update_bound (dir : Bool) (columns rows : RoutingRows) :
    (routingRowsEncoding (routingFrontierUpdate dir columns rows)).length ≤
      (routingRowsEncoding rows).length + 2 * rows.length := by
  induction rows with
  | nil => simp [routingFrontierUpdate]
  | cons row rows ih =>
    rcases row with ⟨key, value⟩
    cases dir <;>
      simp only [routingFrontierUpdate, List.map_cons, Bool.false_eq_true, ite_false, ite_true,
        List.length_cons, length_encList, List.sum_cons, length_encPair, encBits_apply,
        List.length_append, List.length_nil, List.length_reverse, List.length_drop] at ih ⊢ <;>
      omega

theorem routingFrontierHistoryStep_width (state : RoutingHistory) :
    (routingFrontierHistoryStep state).1.length = state.1.length ∧
      (routingFrontierHistoryStep state).2.1.length = state.2.1.length := by
  simp [routingFrontierHistoryStep, routingFrontierStage, routingFrontierUpdate]

theorem routingFrontierHistoryStep_bound (state : RoutingHistory) :
    (routingHistoryEncoding (routingFrontierHistoryStep state)).length ≤
      (routingHistoryEncoding state).length + (6 * state.1.length + 4 * state.2.1.length + 1) := by
  let columns := routingFrontierColumnRows state.1 state.2.1
  have hlen : (columns.map Prod.fst).flatten.length = state.1.length := by
    unfold columns routingFrontierColumnRows
    simp only [List.map_map, Function.comp_def, List.length_flatten, List.length_singleton]
    simp
  have hf := routingRowsEncoding_update_bound true columns state.1
  have hb := routingRowsEncoding_update_bound false columns state.2.1
  have hh (l : List (List Bool)) (w : List Bool) :
      (encList encBits (l ++ [w])).length = (encList encBits l).length + (2 * w.length + 1) := by
    simp [length_encList, List.map_append, List.sum_append]
  change (routingHistoryEncoding
    (routingFrontierUpdate true columns state.1, routingFrontierUpdate false columns state.2.1,
      state.2.2 ++ [(columns.map Prod.fst).flatten])).length ≤ _
  simp only [routingHistoryEncoding, length_encPair, hh, hlen]
  omega

theorem routingFrontierHistoryIter_computableInPolyTime :
    ComputableInPolyTime
      (fun p : RoutingHistory × ℕ => (routingFrontierHistoryStep^[p.2]) p.1)
      (encPair routingHistoryEncoding encUnary) routingHistoryEncoding := by
  let input := encPair routingHistoryEncoding encUnary
  let rest := encPair routingRowsEncoding (encList encBits)
  have hinit := fst routingHistoryEncoding encUnary
  have hcount := snd routingHistoryEncoding encUnary
  have hf := (length_list (encPair encBits encBits)).comp ((fst routingRowsEncoding rest).comp hinit)
  have hb := (length_list (encPair encBits encBits)).comp
    ((fst routingRowsEncoding (encList encBits)).comp ((snd routingRowsEncoding rest).comp hinit))
  have hg := unary_add' (unary_add' (unary_mul' (const 6) hf) (unary_mul' (const 4) hb)) (const 1)
  have hraw : ComputableInPolyTime
      (fun p : RoutingHistory × ℕ => routingHistoryEncoding p.1) input encBits :=
    hinit.of_enc_eq fun _ => rfl
  have hsize := (unary_add' (length_bits.comp hraw) (unary_mul' hcount hg)).polyBounded
  let growth (p : RoutingHistory × ℕ) := 6 * p.1.1.length + 4 * p.1.2.1.length + 1
  let invariant (p : RoutingHistory × ℕ) (i : ℕ) (s : RoutingHistory) :=
    s.1.length = p.1.1.length ∧ s.2.1.length = p.1.2.1.length ∧
      (routingHistoryEncoding s).length ≤ (routingHistoryEncoding p.1).length + i * growth p
  refine (iterate_spec hcount hinit routingFrontierHistoryStep_computableInPolyTime invariant
    (fun p => ⟨rfl, rfl, by simp⟩) ?_ hsize ?_).1
  · intro p i s _ hs
    obtain ⟨hf, hb⟩ := routingFrontierHistoryStep_width s
    have hstep := routingFrontierHistoryStep_bound s
    have hgrow : 6 * s.1.length + 4 * s.2.1.length + 1 = growth p := by
      rw [hs.1, hs.2.1]
    rw [hgrow] at hstep
    refine ⟨hf.trans hs.1, hb.trans hs.2.1, ?_⟩
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    exact hstep.trans (Nat.add_le_add_right hs.2.2 _)
  · intro p i s hi hs
    exact hs.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)

end PCP.BenSassonSudan
