import PCP.BGHSV05.Machine.LayeredEval.FrontierFetch

/-! Keep record boundaries while streaming from the first radix sort to the second. -/

namespace PCP.BGHSV05.LayerFetch

open Turing.MultiTapeTM

def frontierFetchEmitRecords (p : (ℕ × Bool) × List Bool) : List (List Bool) :=
  let record := (frontierFetchStep p).2
  if record.isEmpty then [] else [record]

theorem computableInPolyTime_frontierFetchEmitRecords :
    ComputableInPolyTime frontierFetchEmitRecords
      (encPair (encPair encUnary encBool) encBits) (encList encBits) := by
  open ComputableInPolyTime in
  have hrecord := frontierFetchStep_poly.snd'
  have hnil := bitsIsEmpty.comp hrecord
  have hsingle : ComputableInDegree (fun r : List Bool => [r]) encBits (encList encBits) 1 1 :=
    .of_frame fun _ => by rw [encList_cons, encList_nil, List.append_nil]
  exact hnil.ite (const []) (hsingle.computableInPolyTime.comp hrecord)

theorem encList_fetchRecords (w : ℕ) (cur : Bool) (rs : List (List Bool))
    (hwidth : ∀ r ∈ rs, r.length = 3 * w + 1) :
    encList encBits (fetchStream w cur rs) =
      streamEmit (fun p => (frontierFetchStep p).1)
        (fun p => encList encBits (frontierFetchEmitRecords p)) (w, cur) rs := by
  induction rs generalizing cur with
  | nil => rfl
  | cons r rs ih =>
    have hrec := hwidth r List.mem_cons_self
    have htail : ∀ s ∈ rs, s.length = 3 * w + 1 :=
      fun s hs => hwidth s (List.mem_cons_of_mem _ hs)
    have hn : mkRec3 w (recField1 w r) (recField0 w r) (recF2 w r) cur ≠ [] := by
      intro he
      have hl := congrArg List.length he
      simp at hl
    simp only [fetchStream_cons, streamEmit, frontierFetchEmitRecords, frontierFetchStep,
      frontierFetchRecord_eq hrec]
    split <;> simp [*, encList_cons, ih _ htail, frontierFetchEmitRecords, frontierFetchStep]

/-- The fetch pass emits framed records directly for the next sort. -/
theorem computableInO_fetchRecords :
    ∃ d : ℕ, ComputableInO
      (fun x : FetchInput => fetchStream x.val.1.1 x.val.1.2 x.val.2)
      fetchInputEncoding (encList encBits)
      (fun x => (fetchInputEncoding x).length +
        (x.val.2.length + 1) * (3 * x.val.1.1 + 3) ^ d)
      (fun x => (fetchInputEncoding x).length +
        (x.val.2.length + 1) * (3 * x.val.1.1 + 3) ^ d) := by
  obtain ⟨c, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encIn := fetchInputEncoding) (fun x => x.val.1) (fun x => x.val.2) (fun _ => rfl)
    frontierFetchStep_poly.fst' computableInPolyTime_frontierFetchEmitRecords
    (fun x => encList_fetchRecords _ _ _ x.property)
    (lMax := fun x => 3 * x.val.1.1 + 2)
    (fun x j hj => by
      have hwidth : (streamState x.val.1 (fun p => (frontierFetchStep p).1) x.val.2 j).1 =
          x.val.1.1 := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [streamState_succ]
          · exact ih (Nat.le_of_succ_le hj)
          · omega
      rw [length_encPair, encUnary_apply, List.length_replicate, hwidth]
      change 2 * x.val.1.1 + 1 + 1 ≤ _
      omega)
    (fun x _ _ => by
      rw [encBits_apply, x.property _ (List.getElem_mem _)]
      omega)
  refine ⟨d, ComputableInO.of_bounds h c (fun _ => le_rfl) (fun x => ?_) h.length_le⟩
  apply Nat.mul_le_mul_left
  have hp := Nat.le_mul_of_pos_left ((3 * x.val.1.1 + 3) ^ d) (Nat.succ_pos x.val.2.length)
  rw [Nat.succ_eq_add_one] at hp
  change (3 * x.val.1.1 + 3) ^ d + 1 ≤ _
  omega

end PCP.BGHSV05.LayerFetch
