import PCP.BGHSV05.EccStar.Program.FrontierDepth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison

/-! The ordered depth-lookup pass remembers only the latest table entry. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

abbrev DepthFetchEntry := ℕ × Option ℕ
abbrev DepthFetchState := Option (ℕ × ℕ)
abbrev depthFetchEntryEncoding := encPair encNat (encOption encNat)
abbrev depthFetchStateEncoding := encOption (encPair encNat encNat)

def depthFetchLoad (entry : DepthFetchEntry) : DepthFetchState :=
  entry.2.map fun depth => (entry.1, depth)

def depthFetchNext (p : DepthFetchState × DepthFetchEntry) : DepthFetchState :=
  if p.2.2.isSome then depthFetchLoad p.2 else p.1

def depthFetchEmit (p : DepthFetchState × DepthFetchEntry) : List ℕ :=
  if p.2.2.isSome then []
  else [if (p.1.getD (0, 0)).1 = p.2.1 then (p.1.getD (0, 0)).2 else 0]

def depthFetch : DepthFetchState → List DepthFetchEntry → List ℕ
  | _, [] => []
  | state, entry :: rest => depthFetchEmit (state, entry) ++ depthFetch (depthFetchNext (state, entry)) rest

theorem depthFetch_stream (state : DepthFetchState) (entries : List DepthFetchEntry) :
    encList encNat (depthFetch state entries) = streamEmit depthFetchNext
      (fun p => encList encNat (depthFetchEmit p)) state entries := by
  induction entries generalizing state with
  | nil => rfl
  | cons entry rest ih => rw [depthFetch, encList_append, streamEmit, ih]

theorem computableInPolyTime_depthFetchLoad :
    ComputableInPolyTime depthFetchLoad depthFetchEntryEncoding depthFetchStateEncoding := by
  open ComputableInO in
  have hk := fst encNat (encOption encNat)
  have hd := snd encNat (encOption encNat)
  have hp := hk.prod (hd.optionGetD 0)
  have h := hd.optionIsSome.ite (some'.comp_linear hp) (const none)
  have hh : ComputableInO depthFetchLoad depthFetchEntryEncoding depthFetchStateEncoding
      (fun p => (depthFetchEntryEncoding p).length) (fun p => (depthFetchEntryEncoding p).length) := by
    refine (h.of_enc_eq (g := depthFetchLoad) (encC := depthFetchStateEncoding) ?_).mono 3
      (fun p => ?_) (fun p => ?_)
    · rintro ⟨key, _ | depth⟩ <;> rfl
    all_goals unfold depthFetchEntryEncoding; split <;> omega
  exact (hh.computableInDegree .self .self le_rfl).computableInPolyTime

theorem depthFetchLoad_length (entry : DepthFetchEntry) :
    (depthFetchStateEncoding (depthFetchLoad entry)).length ≤ (depthFetchEntryEncoding entry).length := by
  obtain ⟨key, _ | value⟩ := entry
  · exact Nat.zero_le _
  · simp only [depthFetchLoad, Option.map_some, encOption_some, List.length_cons, length_encPair]
    omega

abbrev DepthFetchInput := DepthFetchState × List DepthFetchEntry
abbrev depthFetchInputEncoding := encPair depthFetchStateEncoding (encList depthFetchEntryEncoding)

def depthFetchStreamWidth (x : DepthFetchInput) : ℕ :=
  (depthFetchStateEncoding x.1).length + listMax (fun e => (depthFetchEntryEncoding e).length) x.2

theorem depthFetchStreamState_length (x : DepthFetchInput) (j : ℕ) (hj : j ≤ x.2.length) :
    (depthFetchStateEncoding (streamState x.1 depthFetchNext x.2 j)).length ≤ depthFetchStreamWidth x := by
  induction j with
  | zero => exact Nat.le_add_right _ _
  | succ j ih =>
    have hlt : j < x.2.length := hj
    rw [streamState_succ _ _ _ hlt]
    unfold depthFetchNext
    split
    · exact (depthFetchLoad_length _).trans ((le_listMax (f := fun e => (depthFetchEntryEncoding e).length)
        (List.getElem_mem hlt)).trans (Nat.le_add_left _ _))
    · exact ih (Nat.le_of_succ_le hj)

theorem computableInPolyTime_depthFetchNext :
    ComputableInPolyTime depthFetchNext (encPair depthFetchStateEncoding depthFetchEntryEncoding)
      depthFetchStateEncoding := by
  open ComputableInPolyTime in
  have hstate := fst depthFetchStateEncoding depthFetchEntryEncoding
  have hentry := snd depthFetchStateEncoding depthFetchEntryEncoding
  have htest := (ComputableInO.snd encNat (encOption encNat)).optionIsSome
  have ht : ComputableInPolyTime (fun e : DepthFetchEntry => e.2.isSome) depthFetchEntryEncoding encBool :=
    (htest.computableInDegree .self .self le_rfl).computableInPolyTime
  exact (ht.comp hentry).ite (computableInPolyTime_depthFetchLoad.comp hentry) hstate

theorem computableInPolyTime_depthFetchEmit :
    ComputableInPolyTime depthFetchEmit (encPair depthFetchStateEncoding depthFetchEntryEncoding)
      (encList encNat) := by
  let E := encPair depthFetchStateEncoding depthFetchEntryEncoding
  let N := fun p : DepthFetchState × DepthFetchEntry => (E p).length
  open ComputableInO in
  have hs := (fst depthFetchStateEncoding depthFetchEntryEncoding).optionGetD (0, 0)
  have he := snd depthFetchStateEncoding depthFetchEntryEncoding
  have ht := he.snd'.optionIsSome
  have heq := ComputableInDegree.natEq.inO_one.comp_linear (hs.fst'.prod he.fst')
  have hd := heq.iteDecide hs.snd' (const 0)
  have hsingle : ComputableInDegree (fun n : ℕ => [n]) encNat (encList encNat) 1 1 :=
    .of_frame fun _ => by rw [encList_cons, encList_nil, List.append_nil]
  have h := ht.ite (const []) (hsingle.inO_one.comp_linear hd)
  have hh : ComputableInO depthFetchEmit E (encList encNat) N N := by
    refine (h.of_enc_eq (g := depthFetchEmit) (encC := encList encNat) ?_).mono 4
      (fun _ => ?_) (fun _ => ?_)
    · intro p
      simp [depthFetchEmit, Function.comp_apply]
    all_goals
      simp only [N, E, ite_self]
      split <;> omega
  exact (hh.computableInDegree .self .self le_rfl).computableInPolyTime

/-- Execute depth lookup on an already merged stream. The working width is
bounded by a single table entry and the initial state. -/
theorem computableInTimeAndSpace_depthFetch :
    ∃ c d : ℕ, ComputableInTimeAndSpace (fun x : DepthFetchInput => depthFetch x.1 x.2)
      depthFetchInputEncoding (encList encNat)
      (fun x => c * ((depthFetchInputEncoding x).length +
        (x.2.length + 1) * (depthFetchStreamWidth x + 1) ^ d + 1))
      (fun x => c * ((depthFetchStreamWidth x + 1) ^ d + 1)) := by
  exact ComputableInTimeAndSpace.streamFold_pair_list (encIn := depthFetchInputEncoding)
    Prod.fst Prod.snd (fun _ => rfl) computableInPolyTime_depthFetchNext computableInPolyTime_depthFetchEmit
    (g := fun x => depthFetch x.1 x.2) (fun x => depthFetch_stream x.1 x.2)
    (lMax := depthFetchStreamWidth) depthFetchStreamState_length
    (fun x _ hj => (le_listMax (f := fun e => (depthFetchEntryEncoding e).length) (List.getElem_mem hj)).trans
      (Nat.le_add_left _ _))

end PCP.BGHSV05
