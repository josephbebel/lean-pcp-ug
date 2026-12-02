import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm

/-! Record-wise encoding conversions with a streaming output tape. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Turing.MultiTapeTM.Internal.NativeCompiler

def parameterRecordBudget {α σ : Type} (enc : α ↪ List Bool) (state : σ ↪ List Bool)
    (x : σ × List α) : ℕ :=
  (encList enc x.2).length + (x.2.length + 1) * ((state x.1).length + 1)

/-- Stream a linear callback with a fixed parameter. Each round pays for its own record. -/
theorem computableInO_emitRecordsWith_linear {α β γ σ : Type} {enc : α ↪ List Bool}
    {state : σ ↪ List Bool} {out : β ↪ List Bool} {result : γ ↪ List Bool}
    {f : σ × α → β} {g : σ × List α → γ}
    (hf : ComputableInO f (encPair state enc) out
      (fun p => (encPair state enc p).length) (fun p => (encPair state enc p).length))
    (hg : ∀ x, result (g x) = x.2.flatMap (fun a => out (f (x.1, a)))) :
    ComputableInO g (encPair state (encList enc)) result
      (parameterRecordBudget enc state) (parameterRecordBudget enc state) := by
  let I := encPair state (encList enc)
  let B := parameterRecordBudget enc state
  obtain ⟨ce, he, _⟩ := Internal.NormalForm.inO hf
  obtain ⟨cn, hn, _⟩ := Internal.NormalForm.inO (ComputableInO.fst state enc)
  obtain ⟨cf, hfini, _⟩ := Internal.NormalForm.inO
    (ComputableInO.const (encIn := state) (encMid := encUnit) ())
  let C := 2 * cn + 2 * ce + 2
  let charge (rs : List α) (j : ℕ) := (rs[j]?.map fun a => (enc a).length + 1).getD 0
  have hrow (x : σ × List α) (j : ℕ) (hj : j < x.2.length) :
      (enc x.2[j]).length ≤ (encList enc x.2).length :=
    SizedListEncoding.length_elem_le _ _ (List.getElem_mem hj)
  have hstate (x : σ × List α) : (state x.1).length + 1 ≤
      (x.2.length + 1) * ((state x.1).length + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hstream (s : σ) (rs : List α) (j : ℕ) : streamState s Prod.fst rs j = s := by
    unfold streamState
    induction rs.take j with
    | nil => rfl
    | cons a as ih => exact ih
  have hsum (rs : List α) : (∑ j ∈ Finset.range rs.length, charge rs j) ≤ (encList enc rs).length := by
    induction rs with
    | nil => simp [encList_nil]
    | cons a rs ih =>
      simp only [List.length_cons, Finset.sum_range_succ', charge, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, encList_cons,
        List.length_append, length_frame] at ih ⊢
      omega
  obtain ⟨k, h⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := g) (encIn := I) (encOut := result)
    frameValueReader (fun a => frame (enc a)) (fun a => frame_ne_nil (enc a))
    (fun a rest => read_frameValueReader (enc a) rest)
    Prod.fst Prod.snd (fun x => by rw [encPair_apply]; rfl) hn he hfini
    (fun ⟨s, rs⟩ => by
      rw [hg]
      induction rs with
      | nil => rfl
      | cons a rs ih => simp only [List.flatMap_cons, streamEmit,
          encUnit_apply, List.append_nil, ih])
    (roundCost := fun x j => C * ((state x.1).length + charge x.2 j))
    (sMax := fun x => C * (B x + 1)) (lMax := B)
    (fun x j hj => by
      simp only [charge, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
        hstream, length_encPair]
      unfold C
      nlinarith)
    (fun x j hj => by
      have hle := hrow x j hj
      have hs := hstate x
      simp only [hstream, length_encPair]
      unfold C B parameterRecordBudget
      nlinarith)
    (fun x j _ => by rw [hstream]; have := hstate x; unfold B parameterRecordBudget; omega)
    (fun x j hj => (hrow x j hj).trans (Nat.le_add_right _ _))
  let D := C + cf + 5
  have htime (x : σ × List α) :
      k * (cf * ((state (streamState x.1 Prod.fst x.2 x.2.length)).length + 1) +
        (I x).length + (∑ j ∈ Finset.range x.2.length, C * ((state x.1).length + charge x.2 j)) +
        B x + 1) ≤
      k * D * (B x + 1) := by
    have hB : (∑ j ∈ Finset.range x.2.length, ((state x.1).length + charge x.2 j)) ≤ B x := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      change x.2.length * (state x.1).length + (∑ j ∈ Finset.range x.2.length, charge x.2 j) ≤ _
      have := hsum x.2
      unfold B parameterRecordBudget
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hh := Nat.mul_le_mul_left C hB
    have hs : cf * ((state x.1).length + 1) ≤ cf * B x :=
      Nat.mul_le_mul_left cf ((hstate x).trans (Nat.le_add_left _ _))
    have hi : (I x).length ≤ 2 * B x + 1 := by
      have := hstate x
      simp only [I, length_encPair, B, parameterRecordBudget]
      omega
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [hstream, ← Finset.mul_sum]
    unfold D
    nlinarith
  apply ComputableInO.of_bounds h.computableInTimeAndSpace (k * D)
  · exact htime
  · intro x
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [hstream]
    have hs : cf * ((state x.1).length + 1) ≤ cf * B x :=
      Nat.mul_le_mul_left cf ((hstate x).trans (Nat.le_add_left _ _))
    unfold D
    nlinarith
  · exact fun x => (h.computableInTimeAndSpace.length_le x).trans (htime x)

/-- Concatenate the encoded outputs of a linear callback in one scan. -/
theorem computableInO_emitRecords_linear {α β γ : Type} {enc : α ↪ List Bool}
    {out : β ↪ List Bool} {result : γ ↪ List Bool} {f : α → β} {g : List α → γ}
    (hf : ComputableInO f enc out (fun a => (enc a).length) (fun a => (enc a).length))
    (hg : ∀ rs, result (g rs) = rs.flatMap (out ∘ f)) :
    ComputableInO g (encList enc) result
      (fun rs => (encList enc rs).length) (fun rs => (encList enc rs).length) := by
  have hframed := computableInO_emitRecordsWith_linear
    (g := fun x : Unit × List α => g x.2) (hf.comp_linear (ComputableInO.snd encUnit enc))
    (fun x => hg x.2)
  have hpack := (ComputableInO.const (encIn := encList enc) (encMid := encUnit) ()).prod
    (ComputableInO.id' (encMid := encList enc))
  refine (hframed.comp' hpack).mono 4 (fun _ => ?_) (fun _ => ?_)
  all_goals
    rename_i rs
    have := SizedListEncoding.length_le (encA := enc) (encL := encList enc) rs
    simp [parameterRecordBudget, encUnit_apply]
    omega

/-- A linear record callback gives a linear map, even for unequal record widths. -/
theorem computableInO_mapRecords_linear {α β : Type} {enc : α ↪ List Bool} {out : β ↪ List Bool}
    {f : α → β} (hf : ComputableInO f enc out (fun a => (enc a).length) (fun a => (enc a).length)) :
    ComputableInO (List.map f) (encList enc) (encList out)
      (fun rs => (encList enc rs).length) (fun rs => (encList enc rs).length) := by
  have hframe : ComputableInDegree (fun b : β => b) out (encFramed out) 1 1 :=
    .of_frame fun _ => rfl
  apply computableInO_emitRecords_linear (hframe.inO_one.comp_linear hf)
  intro rs
  induction rs with
  | nil => rfl
  | cons a rs ih => simp only [List.map_cons, encList_cons, List.flatMap_cons,
      Function.comp_apply, encFramed_apply, ih]

def recordMapBudget {α : Type} (enc : α ↪ List Bool) (d : ℕ) (records : List α) : ℕ :=
  (encList enc records).length +
    (records.length + 1) * (listMax (fun r => (enc r).length) records + 1) ^ d

/-- Stream a polynomial-time record conversion, paying for the width of one record
at a time. This preserves quasi-linear bounds for logarithmic-width records. -/
theorem computableInO_mapRecords {α β : Type} {enc : α ↪ List Bool} {out : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f enc out) :
    ∃ d : ℕ, ComputableInO (List.map f) (encList enc) (encList out)
      (recordMapBudget enc d) (recordMapBudget enc d) := by
  let framed := encPair encUnit (encList enc)
  have hread := ComputableInPolyTime.snd encUnit enc
  have hsingle : ComputableInDegree (fun a : β => [a]) out (encList out) 1 1 :=
    .of_frame fun _ => by rw [encList_cons, encList_nil, List.append_nil]
  have hnext : ComputableInPolyTime (fun _ : Unit × α => ()) (encPair encUnit enc) encUnit :=
    ComputableInPolyTime.const ()
  obtain ⟨c, d, hm⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encIn := framed) (fun p : Unit × List α => p.1) Prod.snd (fun _ => rfl)
    hnext (hsingle.computableInPolyTime.comp (hf.comp hread))
    (g := fun p => p.2.map f)
    (fun ⟨u, rs⟩ => by
      cases u
      induction rs with
      | nil => rfl
      | cons r rs ih => simp only [List.map_cons, streamEmit, Function.comp_apply, encList_cons,
          encList_nil, List.append_nil, ih])
    (lMax := fun p => listMax (fun r => (enc r).length) p.2)
    (fun _ _ _ => by simp [encUnit_apply])
    (fun _ _ hj => le_listMax (f := fun r => (enc r).length) (List.getElem_mem hj))
  let T (p : Unit × List α) := recordMapBudget enc d p.2
  have ht (p : Unit × List α) :
      (framed p).length + (p.2.length + 1) *
        (listMax (fun r => (enc r).length) p.2 + 1) ^ d + 1 ≤ 2 * (T p + 1) := by
    simp only [framed, length_encPair, encUnit_apply, List.length_nil, Nat.mul_zero]
    unfold T recordMapBudget
    omega
  have hspace (p : Unit × List α) :
      (listMax (fun r => (enc r).length) p.2 + 1) ^ d + 1 ≤ T p + 1 := by
    unfold T recordMapBudget
    have h := Nat.le_mul_of_pos_left ((listMax (fun r => (enc r).length) p.2 + 1) ^ d)
      (Nat.succ_pos p.2.length)
    rw [Nat.succ_eq_add_one] at h
    omega
  have hc : ComputableInO (fun p : Unit × List α => p.2.map f) framed (encList out) T T :=
    ComputableInO.of_bounds hm (2 * c)
      (fun p => by simpa only [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left c (ht p))
      (fun p => Nat.mul_le_mul (by omega) (hspace p))
      (fun p => (hm.length_le p).trans (by
        simpa only [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left c (ht p)))
  have hcopy := ComputableInO.id' (encMid := encList enc)
  have hpack := (ComputableInO.const (encMid := encUnit) ()).prod hcopy
  refine ⟨d, (hc.comp' hpack).mono 3 (fun rs => ?_) (fun rs => ?_)⟩
  all_goals
    change (encList enc rs).length + (encList enc rs).length + recordMapBudget enc d rs ≤ _
    unfold recordMapBudget
    omega

end PCP.BGHSV05
