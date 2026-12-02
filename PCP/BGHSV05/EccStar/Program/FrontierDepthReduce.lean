import PCP.BGHSV05.EccStar.Program.FrontierDepthReturn

/-! Reduce one contiguous group of returned argument depths per destination. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

abbrev DepthReduceRecord := ℕ × ℕ
abbrev DepthReduceState := Option DepthReduceRecord
abbrev depthReduceStateEncoding := encOption depthRouteResultEncoding
abbrev depthReduceRoundEncoding := encPair depthReduceStateEncoding depthReduceStateEncoding

/-- A missing incoming record ends the stream. A missing pending record starts a group. -/
def depthReduceSame (x : DepthReduceState × DepthReduceState) : Bool :=
  x.1.isSome && x.2.isSome && ((x.1.getD (0, 0)).1 == (x.2.getD (0, 0)).1)

def depthReduceNext (x : DepthReduceState × DepthReduceState) : DepthReduceState :=
  if depthReduceSame x then
    some ((x.1.getD (0, 0)).1, max (x.1.getD (0, 0)).2 (x.2.getD (0, 0)).2)
  else x.2

def depthReduceEmit (x : DepthReduceState × DepthReduceState) : List DepthReduceRecord :=
  if depthReduceSame x then [] else x.1.toList

def depthReduce : DepthReduceState → List DepthReduceState → List DepthReduceRecord
  | _, [] => []
  | state, record :: rest => depthReduceEmit (state, record) ++ depthReduce (depthReduceNext (state, record)) rest

theorem depthReduce_stream (state : DepthReduceState) (records : List DepthReduceState) :
    encList depthRouteResultEncoding (depthReduce state records) = streamEmit depthReduceNext
      (fun p => encList depthRouteResultEncoding (depthReduceEmit p)) state records := by
  induction records generalizing state with
  | nil => rfl
  | cons record rest ih => rw [depthReduce, encList_append, streamEmit, ih]

/-- Consume a group without emitting until the next destination or the end marker. -/
theorem depthReduce_group (address initial : ℕ) (values : List ℕ) (rest : List DepthReduceState) :
    depthReduce (some (address, initial)) (values.map (fun d => some (address, d)) ++ rest) =
      depthReduce (some (address, values.foldl max initial)) rest := by
  induction values generalizing initial with
  | nil => rfl
  | cons d values ih =>
    simp only [List.map_cons, List.cons_append, depthReduce, depthReduceNext, depthReduceEmit,
      depthReduceSame, Option.isSome_some, Option.getD_some, Bool.true_and, beq_self_eq_true,
      ite_true, List.nil_append, List.foldl_cons]
    exact ih (max initial d)

/-- A zero seed gives one record even for a leaf. Nonempty argument groups use
successor depths so that their maximum is the gate's next depth. -/
theorem depthReduce_one_gate (address : ℕ) (argumentDepths : List ℕ) :
    depthReduce none (some (address, 0) :: argumentDepths.map (fun d => some (address, d + 1)) ++ [none]) =
      [(address, (argumentDepths.map (· + 1)).foldl max 0)] := by
  rw [List.cons_append, depthReduce]
  change depthReduce (some (address, 0)) (argumentDepths.map (fun d => some (address, d + 1)) ++ [none]) = _
  rw [show argumentDepths.map (fun d => some (address, d + 1)) =
    (argumentDepths.map (· + 1)).map (fun d => some (address, d)) by
      rw [List.map_map]
      rfl]
  rw [depthReduce_group]
  rfl

theorem computableInPolyTime_depthReduceSame :
    ComputableInPolyTime depthReduceSame depthReduceRoundEncoding encBool := by
  let E := depthReduceRoundEncoding
  let N := fun p : DepthReduceState × DepthReduceState => (E p).length
  have hl := ComputableInO.fst depthReduceStateEncoding depthReduceStateEncoding
  have hr := ComputableInO.snd depthReduceStateEncoding depthReduceStateEncoding
  have hleft := (hl.optionGetD (0, 0)).fst'
  have hright := (hr.optionGetD (0, 0)).fst'
  have heq := ComputableInDegree.natEq.inO_one.comp_linear (hleft.prod hright)
  have h := hl.optionIsSome.ite (hr.optionIsSome.ite heq (ComputableInO.const false))
    (ComputableInO.const false)
  have hh : ComputableInO depthReduceSame E encBool N N := by
    refine (h.of_enc_eq (g := depthReduceSame) (encC := encBool) ?_).mono 4 (fun _ => ?_) (fun _ => ?_)
    · rintro ⟨_ | a, _ | b⟩ <;> simp [depthReduceSame, Function.comp_apply]
      by_cases hab : a.1 = b.1 <;> simp [hab]
    all_goals
      simp only [E, N, depthReduceRoundEncoding]
      split <;> (try split) <;> omega
  exact (hh.computableInDegree .self .self le_rfl).computableInPolyTime

theorem computableInPolyTime_depthReduceMax :
    ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2) (encPair encNat encNat) encNat := by
  have h := ComputableInDegree.natLt.inO_one.ite
    (ComputableInO.snd encNat encNat) (ComputableInO.fst encNat encNat)
  have hm : ComputableInO (fun p : ℕ × ℕ => max p.1 p.2) (encPair encNat encNat) encNat
      (fun p => (encPair encNat encNat p).length) (fun p => (encPair encNat encNat p).length) := by
    refine (h.of_enc_eq ?_).mono 2 (fun _ => by simp only [ite_self]; omega)
      (fun _ => by simp only [ite_self]; omega)
    intro p
    by_cases h : p.1 < p.2
    · simp [h, Nat.max_eq_right h.le]
    · simp [h, Nat.max_eq_left (Nat.le_of_not_lt h)]
  exact (hm.computableInDegree .self .self le_rfl).computableInPolyTime

theorem computableInPolyTime_depthReduceNext :
    ComputableInPolyTime depthReduceNext depthReduceRoundEncoding depthReduceStateEncoding := by
  let E := depthReduceStateEncoding
  let P := depthRouteResultEncoding
  have hl := (ComputableInO.fst E E).optionGetD (0, 0)
  have hr := (ComputableInO.snd E E).optionGetD (0, 0)
  have hleft : ComputableInPolyTime (fun x : DepthReduceState × DepthReduceState => x.1.getD (0, 0))
      depthReduceRoundEncoding P := (hl.computableInDegree .self .self le_rfl).computableInPolyTime
  have hright : ComputableInPolyTime (fun x : DepthReduceState × DepthReduceState => x.2.getD (0, 0))
      depthReduceRoundEncoding P := (hr.computableInDegree .self .self le_rfl).computableInPolyTime
  have hm := computableInPolyTime_depthReduceMax.comp (hleft.snd'.prod hright.snd')
  have hsome : ComputableInPolyTime (some : (ℕ × ℕ) → DepthReduceState) P E :=
    (ComputableInO.some' (enc := P)).computableInDegree .self .self le_rfl |>.computableInPolyTime
  exact computableInPolyTime_depthReduceSame.ite (hsome.comp (hleft.fst'.prod hm))
    (ComputableInPolyTime.snd E E)

theorem computableInPolyTime_depthReduceEmit :
    ComputableInPolyTime depthReduceEmit depthReduceRoundEncoding (encList depthRouteResultEncoding) := by
  have h := (ComputableInO.fst depthReduceStateEncoding depthReduceStateEncoding).optionToList'
  exact computableInPolyTime_depthReduceSame.ite (ComputableInPolyTime.const [])
    (h.computableInDegree .self .self le_rfl).computableInPolyTime

theorem depthReduceNext_eq_either (x : DepthReduceState × DepthReduceState) :
    depthReduceNext x = x.1 ∨ depthReduceNext x = x.2 := by
  rcases x with ⟨_ | ⟨a, n⟩, _ | ⟨b, m⟩⟩ <;>
    simp [depthReduceNext, depthReduceSame]
  by_cases h : a = b
  · subst b
    rcases Nat.le_total n m with h | h
    · simp [h]
    · simp [Nat.max_eq_left h]
  · simp [h]

abbrev DepthReduceInput := DepthReduceState × List DepthReduceState
abbrev depthReduceInputEncoding := encPair depthReduceStateEncoding (encList depthReduceStateEncoding)

def depthReduceWidth (x : DepthReduceInput) : ℕ :=
  (depthReduceStateEncoding x.1).length + listMax (fun e => (depthReduceStateEncoding e).length) x.2

theorem depthReduceState_length (x : DepthReduceInput) (j : ℕ) (hj : j ≤ x.2.length) :
    (depthReduceStateEncoding (streamState x.1 depthReduceNext x.2 j)).length ≤ depthReduceWidth x := by
  induction j with
  | zero => exact Nat.le_add_right _ _
  | succ j ih =>
    have hj' : j < x.2.length := hj
    rw [streamState_succ _ _ _ hj']
    rcases depthReduceNext_eq_either (streamState x.1 depthReduceNext x.2 j, x.2[j]) with h | h
    · rw [h]
      exact ih (Nat.le_of_succ_le hj)
    · rw [h]
      exact (le_listMax (f := fun e => (depthReduceStateEncoding e).length)
        (List.getElem_mem hj')).trans (Nat.le_add_left _ _)

theorem computableInTimeAndSpace_depthReduce :
    ∃ c d : ℕ, ComputableInTimeAndSpace (fun x : DepthReduceInput => depthReduce x.1 x.2)
      depthReduceInputEncoding (encList depthRouteResultEncoding)
      (fun x => c * ((depthReduceInputEncoding x).length +
        (x.2.length + 1) * (depthReduceWidth x + 1) ^ d + 1))
      (fun x => c * ((depthReduceWidth x + 1) ^ d + 1)) := by
  exact ComputableInTimeAndSpace.streamFold_pair_list (encIn := depthReduceInputEncoding)
    Prod.fst Prod.snd (fun _ => rfl) computableInPolyTime_depthReduceNext computableInPolyTime_depthReduceEmit
    (g := fun x => depthReduce x.1 x.2) (fun x => depthReduce_stream x.1 x.2)
    (lMax := depthReduceWidth) depthReduceState_length
    (fun x _ hj => (le_listMax (f := fun e => (depthReduceStateEncoding e).length) (List.getElem_mem hj)).trans
      (Nat.le_add_left _ _))

end PCP.BGHSV05
