import PCP.BGHSV05.EccStar.Program.FrontierDepthAssemble

/-! Emit a stored depth and its outgoing argument requests in one local callback. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

def depthRoundStored (entry : DepthReduceRecord) : DepthRouteEntry := ((entry.1, some entry.2), 0)

def depthRoundRequest (p : ℕ × ℕ) : DepthRouteEntry := ((p.2, none), p.1)

def depthRoundRecords {σ : Type} (args : σ × ℕ → List ℕ) (p : σ × DepthReduceRecord) :
    List DepthRouteEntry :=
  depthRoundStored p.2 :: (args (p.1, p.2.1)).map (fun a => depthRoundRequest (p.2.1, a))

theorem length_depthRoundRecords {σ : Type} (args : σ × ℕ → List ℕ) (p : σ × DepthReduceRecord)
    (h : (args (p.1, p.2.1)).length ≤ 2) : (depthRoundRecords args p).length ≤ 3 := by
  simp only [depthRoundRecords, List.length_cons, List.length_map]
  omega

theorem computableInPolyTime_depthRoundRequest :
    ComputableInPolyTime depthRoundRequest depthRouteResultEncoding depthRouteEntryEncoding := by
  open ComputableInPolyTime in
  let E := depthRouteResultEncoding
  have hn : ComputableInPolyTime (fun _ : ℕ × ℕ => (none : Option ℕ)) E (encOption encNat) := const none
  exact ((snd encNat encNat).prod hn).prod (fst encNat encNat)

theorem computableInPolyTime_depthRoundStored :
    ComputableInPolyTime depthRoundStored depthRouteResultEncoding depthRouteEntryEncoding := by
  open ComputableInPolyTime in
  have hs : ComputableInPolyTime (some : ℕ → Option ℕ) encNat (encOption encNat) :=
    ((ComputableInO.some' (enc := encNat)).computableInDegree .self .self le_rfl).computableInPolyTime
  have h := (fst encNat encNat).prod (hs.comp (snd encNat encNat))
  exact h.prod (const 0)

theorem computableInPolyTime_depthRoundArguments :
    ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.map (fun a => depthRoundRequest (p.1, a)))
      (encPair encNat (encList encNat)) (encList depthRouteEntryEncoding) :=
  ComputableInPolyTime.mapWith computableInPolyTime_depthRoundRequest
    (ComputableInPolyTime.fst encNat (encList encNat))
    (ComputableInPolyTime.snd encNat (encList encNat))

theorem computableInPolyTime_depthRoundRecords {σ : Type} {enc : σ ↪ List Bool}
    {args : σ × ℕ → List ℕ}
    (hf : ComputableInPolyTime args (encPair enc encNat) (encList encNat)) :
    ComputableInPolyTime (depthRoundRecords args) (encPair enc depthRouteResultEncoding)
      (encList depthRouteEntryEncoding) := by
  open ComputableInPolyTime in
  let E := encPair enc depthRouteResultEncoding
  have hp := fst enc depthRouteResultEncoding
  have hr := snd enc depthRouteResultEncoding
  have ha : ComputableInPolyTime (fun p : σ × DepthReduceRecord => p.2.1) E encNat :=
    (fst encNat encNat).comp hr
  have hargs : ComputableInPolyTime (fun p : σ × DepthReduceRecord => args (p.1, p.2.1)) E (encList encNat) :=
    hf.comp (hp.prod ha)
  have hmap : ComputableInPolyTime
      (fun p : σ × DepthReduceRecord => (args (p.1, p.2.1)).map (fun a => depthRoundRequest (p.2.1, a)))
      E (encList depthRouteEntryEncoding) :=
    computableInPolyTime_depthRoundArguments.comp (ha.prod hargs)
  have hs := computableInPolyTime_depthRoundStored.comp hr
  exact ((cons depthRouteEntryEncoding).comp (hs.prod hmap)).of_enc_eq
    (g := depthRoundRecords args) (encD := encList depthRouteEntryEncoding) fun _ => rfl

def depthRoundRequestStream {σ : Type} (args : σ × ℕ → List ℕ) (p : σ × List DepthReduceRecord) :
    List DepthRouteEntry :=
  p.2.flatMap fun e => depthRoundRecords args (p.1, e)

abbrev depthRoundRequestEncoding {σ : Type} (enc : σ ↪ List Bool) :=
  encPair enc (encList depthRouteResultEncoding)

def depthRoundRequestWidth {σ : Type} (enc : σ ↪ List Bool) (p : σ × List DepthReduceRecord) : ℕ :=
  (enc p.1).length + listMax (fun e => (depthRouteResultEncoding e).length) p.2

def depthRoundRequestBudget {σ : Type} (enc : σ ↪ List Bool) (d : ℕ) (p : σ × List DepthReduceRecord) : ℕ :=
  (depthRoundRequestEncoding enc p).length + (p.2.length + 1) * (depthRoundRequestWidth enc p + 1) ^ d + 1

/-- Generate all stored values and argument queries in one scan of the sparse table. -/
theorem computableInO_depthRoundRequestStream {σ : Type} {enc : σ ↪ List Bool}
    {args : σ × ℕ → List ℕ} (hf : ComputableInPolyTime args (encPair enc encNat) (encList encNat)) :
    ∃ d : ℕ, ComputableInO (depthRoundRequestStream args) (depthRoundRequestEncoding enc)
      (encList depthRouteEntryEncoding) (depthRoundRequestBudget enc d) (depthRoundRequestBudget enc d) := by
  obtain ⟨c, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encIn := depthRoundRequestEncoding enc) Prod.fst Prod.snd (fun _ => rfl)
    (ComputableInPolyTime.fst enc depthRouteResultEncoding) (computableInPolyTime_depthRoundRecords hf)
    (g := depthRoundRequestStream args)
    (fun ⟨s, rs⟩ => by
      induction rs with
      | nil => rfl
      | cons e rs ih =>
        change encList depthRouteEntryEncoding (depthRoundRecords args (s, e) ++ depthRoundRequestStream args (s, rs)) = _
        rw [encList_append, ih]
        rfl)
    (lMax := depthRoundRequestWidth enc)
    (fun p j _ => by
      have hs : streamState p.1 (Prod.fst : σ × DepthReduceRecord → σ) p.2 j = p.1 := by
        unfold streamState
        induction p.2.take j with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [hs]
      exact Nat.le_add_right _ _)
    (fun _ _ hj => (le_listMax (f := fun e => (depthRouteResultEncoding e).length) (List.getElem_mem hj)).trans
      (Nat.le_add_left _ _))
  refine ⟨d, ComputableInO.of_bounds h c (fun x => Nat.mul_le_mul_left _ (Nat.le_succ (depthRoundRequestBudget enc d x))) ?_ ?_⟩
  · intro x
    apply Nat.mul_le_mul_left
    have hm := Nat.le_mul_of_pos_left ((depthRoundRequestWidth enc x + 1) ^ d) (Nat.succ_pos x.2.length)
    rw [Nat.succ_eq_add_one] at hm
    unfold depthRoundRequestBudget
    omega
  · exact fun x => (h.length_le x).trans (Nat.mul_le_mul_left _ (Nat.le_succ (depthRoundRequestBudget enc d x)))

abbrev DepthRelaxInput (σ : Type) := ℕ × σ × List DepthReduceRecord

abbrev depthRelaxEncoding {σ : Type} (enc : σ ↪ List Bool) := encPair encNat (depthRoundRequestEncoding enc)

def depthRoundFromTable {σ : Type} (args : σ × ℕ → List ℕ) (x : DepthRelaxInput σ) : DepthRoundInput :=
  (x.1, x.2.2.map Prod.fst, depthRoundRequestStream args x.2)

def frontierDepthRelaxStep {σ : Type} (args : σ × ℕ → List ℕ) (x : DepthRelaxInput σ) : DepthRelaxInput σ :=
  (x.1, x.2.1, frontierDepthRound (depthRoundFromTable args x))

def frontierDepthRelaxStepBudget {σ : Type} (enc : σ ↪ List Bool) (args : σ × ℕ → List ℕ)
    (g a b d e : ℕ) (x : DepthRelaxInput σ) : ℕ :=
  5 * (depthRelaxEncoding enc x).length + depthRoundRequestBudget enc g x.2 +
    frontierDepthRoundBudget a b d e (depthRoundFromTable args x)

/-- One native relaxation step from the sparse depth table, using only local argument queries. -/
theorem computableInO_frontierDepthRelaxStep {σ : Type} {enc : σ ↪ List Bool} {args : σ × ℕ → List ℕ}
    (hf : ComputableInPolyTime args (encPair enc encNat) (encList encNat)) :
    ∃ g a b d e : ℕ, ComputableInO (frontierDepthRelaxStep args) (depthRelaxEncoding enc)
      (depthRelaxEncoding enc) (frontierDepthRelaxStepBudget enc args g a b d e)
      (frontierDepthRelaxStepBudget enc args g a b d e) := by
  obtain ⟨g, hg⟩ := computableInO_depthRoundRequestStream hf
  obtain ⟨a, b, d, e, hr⟩ := computableInO_frontierDepthRound
  let E := depthRoundRequestEncoding enc
  have hw := ComputableInO.fst encNat E
  have ht := ComputableInO.snd encNat E
  have hproj := computableInO_mapRecords_linear (ComputableInO.fst encNat encNat)
  have hn := hproj.comp_linear ht.snd'
  have hs := hg.comp' ht
  have hround := hr.comp' (hw.prod (hn.prod hs))
  have h := hw.prod (ht.fst'.prod hround)
  refine ⟨g, a, b, d, e, h.mono 1 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    simp only [E, frontierDepthRelaxStepBudget, depthRelaxEncoding, depthRoundFromTable,
      Function.comp_apply, Nat.one_mul]
    omega

end PCP.BGHSV05
