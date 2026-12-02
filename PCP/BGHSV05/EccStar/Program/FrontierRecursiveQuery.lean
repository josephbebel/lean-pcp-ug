import PCP.BGHSV05.EccStar.Program.FrontierRecursiveClock

/-! Accumulate recursive address adjustments with two binary offsets. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

abbrev RecursiveNodeOffsets := Option (ℕ × ℕ)
abbrev recursiveNodeOffsetsEncoding := encOption (encPair encNat encNat)

def recursiveChildVariableOffset (l : RecursiveChildLayout) : ℕ :=
  l.2.1 + l.2.2 + (l.2.1 + l.1) + l.2.1

def applyRecursiveOffsets (p : RecursiveNodeOffsets × EccNodeArguments) :
    EccNodeArguments :=
  match p.1 with
  | none => p.2
  | some (args, vars) =>
    redirectNodeArguments (fun q : ℕ × ℕ => q.1 + q.2) ((vars, args), p.2)

def applyRecursiveDescriptorOffsets (p : RecursiveNodeOffsets × EccNodeDescriptor) :
    EccNodeDescriptor :=
  (if p.1.isSome && p.2.2.1.isSome then 1 else p.2.1, applyRecursiveOffsets (p.1, p.2.2))

def advanceRecursiveOffsets (p : RecursiveNodeOffsets × RecursiveChildLayout) :
    RecursiveNodeOffsets :=
  let old := (p.1.getD (0, 0)).1
  some (old + recursiveChildOffset p.2, old + recursiveChildVariableOffset p.2)

def liftRecursiveChildDescriptor (p : RecursiveChildLayout × EccNodeDescriptor) :
    EccNodeDescriptor :=
  applyRecursiveDescriptorOffsets
    (some (recursiveChildOffset p.1, recursiveChildVariableOffset p.1), p.2)

theorem applyRecursiveOffsets_lift (o : RecursiveNodeOffsets) (f : RecursiveChildLayout)
    (r : EccNodeArguments) :
    applyRecursiveOffsets (o, liftRecursiveChildArgs (f, r)) =
      applyRecursiveOffsets (advanceRecursiveOffsets (o, f), r) := by
  rcases r with ⟨v, args⟩
  cases o with
  | none =>
    cases v <;> simp [applyRecursiveOffsets, advanceRecursiveOffsets, liftRecursiveChildArgs,
      redirectNodeArguments, recursiveChildVariableOffset]
  | some offsets =>
    rcases offsets with ⟨old, var⟩
    cases v <;> simp [applyRecursiveOffsets, advanceRecursiveOffsets, liftRecursiveChildArgs,
      redirectNodeArguments, recursiveChildVariableOffset, List.map_map, Function.comp_def,
      Nat.add_assoc]

theorem computableInPolyTime_recursiveChildVariableOffset :
    ComputableInPolyTime recursiveChildVariableOffset recursiveChildLayoutEncoding encNat := by
  open ComputableInPolyTime in
  have hm := fst encNat (encPair encNat encNat)
  have hp := (snd encNat (encPair encNat encNat)).fst'
  have ha := (snd encNat (encPair encNat encNat)).snd'
  open ComputableInPolyTime in
  exact binary_add' (binary_add' (binary_add' hp ha) (binary_add' hp hm)) hp

theorem applyRecursiveDescriptorOffsets_lift (o : RecursiveNodeOffsets)
    (f : RecursiveChildLayout) (r : EccNodeDescriptor) :
    applyRecursiveDescriptorOffsets (o, liftRecursiveChildDescriptor (f, r)) =
      applyRecursiveDescriptorOffsets (advanceRecursiveOffsets (o, f), r) := by
  apply Prod.ext
  · rcases r with ⟨tag, v, args⟩
    cases o <;> cases v <;>
      simp [applyRecursiveDescriptorOffsets, liftRecursiveChildDescriptor, applyRecursiveOffsets,
        advanceRecursiveOffsets, redirectNodeArguments]
  · exact applyRecursiveOffsets_lift o f r.2

theorem computableInPolyTime_applyRecursiveOffsets :
    ComputableInPolyTime applyRecursiveOffsets
      (encPair recursiveNodeOffsetsEncoding eccNodeArgumentsEncoding) eccNodeArgumentsEncoding := by
  let R := eccNodeArgumentsEncoding
  let E := encPair recursiveNodeOffsetsEncoding R
  have hop := ComputableInO.fst recursiveNodeOffsetsEncoding R
  have hd := hop.optionGetD (0, 0)
  have hfields : ComputableInO (fun p : RecursiveNodeOffsets × EccNodeArguments =>
      (((p.1.getD (0, 0)).2, (p.1.getD (0, 0)).1), p.2)) E (nodeRedirectInputEncoding encNat)
      (fun p => (E p).length) (fun p => (E p).length) := by
    have h := (hd.snd'.prod hd.fst').prod (ComputableInO.snd recursiveNodeOffsetsEncoding R)
    exact h.mono 3 (fun _ => by unfold E; omega) (fun _ => by unfold E; omega)
  have hremap := computableInPolyTime_redirectNodeArguments ComputableInPolyTime.binary_add
  have hred := hremap.comp (hfields.computableInPolyTime .self .self)
  have he := (hop.optionIsSome.computableInPolyTime .self .self).ite hred
    (ComputableInPolyTime.snd recursiveNodeOffsetsEncoding R)
  refine he.of_enc_eq (g := applyRecursiveOffsets) fun p => ?_
  rcases p with ⟨o, r⟩
  cases o with
  | none => rfl
  | some p => cases p; rfl

theorem computableInPolyTime_applyRecursiveDescriptorOffsets :
    ComputableInPolyTime applyRecursiveDescriptorOffsets
      (encPair recursiveNodeOffsetsEncoding eccNodeDescriptorEncoding) eccNodeDescriptorEncoding := by
  have hoff := ComputableInPolyTime.fst recursiveNodeOffsetsEncoding eccNodeDescriptorEncoding
  have hnode := ComputableInPolyTime.snd recursiveNodeOffsetsEncoding eccNodeDescriptorEncoding
  have htag := hoff.optionIsSome.ite
    (hnode.snd'.fst'.optionIsSome.ite (ComputableInPolyTime.const 1) hnode.fst') hnode.fst'
  have hargs := computableInPolyTime_applyRecursiveOffsets.comp (hoff.prod hnode.snd')
  refine (htag.prod hargs).of_enc_eq (g := applyRecursiveDescriptorOffsets) fun p => ?_
  rcases p with ⟨off, tag, var, args⟩
  cases off <;> cases var <;> rfl

theorem computableInPolyTime_liftRecursiveChildDescriptor :
    ComputableInPolyTime liftRecursiveChildDescriptor
      (encPair recursiveChildLayoutEncoding eccNodeDescriptorEncoding) eccNodeDescriptorEncoding := by
  have hl := ComputableInPolyTime.fst recursiveChildLayoutEncoding eccNodeDescriptorEncoding
  have hr := ComputableInPolyTime.snd recursiveChildLayoutEncoding eccNodeDescriptorEncoding
  have hoff := (computableInPolyTime_recursiveChildOffset.prod
    computableInPolyTime_recursiveChildVariableOffset).comp hl
  have hs : ComputableInDegree (fun p : ℕ × ℕ => some p) (encPair encNat encNat)
      recursiveNodeOffsetsEncoding 1 1 := ComputableInDegree.optionSome
  exact computableInPolyTime_applyRecursiveDescriptorOffsets.comp
    ((hs.computableInPolyTime.comp hoff).prod hr)

theorem computableInPolyTime_advanceRecursiveOffsets :
    ComputableInPolyTime advanceRecursiveOffsets
      (encPair recursiveNodeOffsetsEncoding recursiveChildLayoutEncoding)
      recursiveNodeOffsetsEncoding := by
  let H := recursiveChildLayoutEncoding
  let E := encPair recursiveNodeOffsetsEncoding H
  have hread := ((ComputableInO.fst recursiveNodeOffsetsEncoding H).optionGetD (0, 0)).fst'
  have hread' : ComputableInPolyTime
      (fun p : RecursiveNodeOffsets × RecursiveChildLayout => (p.1.getD (0, 0)).1)
      E encNat := hread.computableInPolyTime .self .self
  have hframe := ComputableInPolyTime.snd recursiveNodeOffsetsEncoding H
  have hargs := ComputableInPolyTime.binary_add' hread'
    (computableInPolyTime_recursiveChildOffset.comp hframe)
  have hvars := ComputableInPolyTime.binary_add' hread'
    (computableInPolyTime_recursiveChildVariableOffset.comp hframe)
  let P := encPair encNat encNat
  have hs : ComputableInDegree (fun p : ℕ × ℕ => some p) P recursiveNodeOffsetsEncoding 1 1 :=
    ComputableInDegree.optionSome
  exact hs.computableInPolyTime.comp (hargs.prod hvars)

abbrev RecursiveQuery := ℕ × ℕ
abbrev recursiveQueryEncoding := encPair encNat encNat
abbrev RecursiveQueryRouteFor (α : Type) := Option (RecursiveChildLayout × ℕ) × α
abbrev RecursiveQueryRoute := RecursiveQueryRouteFor EccNodeArguments
abbrev recursiveQueryChildEncoding := encPair recursiveChildLayoutEncoding encNat
abbrev recursiveQueryRouteEncodingFor (enc : α ↪ List Bool) :=
  encPair (encOption recursiveQueryChildEncoding) enc
abbrev recursiveQueryRouteEncoding := recursiveQueryRouteEncodingFor eccNodeArgumentsEncoding

abbrev RecursiveQueryStateFor (α : Type) := Option RecursiveQuery × (RecursiveNodeOffsets × α)
abbrev RecursiveQueryState := RecursiveQueryStateFor EccNodeArguments
abbrev recursiveQueryStateEncodingFor (enc : α ↪ List Bool) :=
  encPair (encOption recursiveQueryEncoding)
    (encPair recursiveNodeOffsetsEncoding enc)

abbrev recursiveQueryStateEncoding := recursiveQueryStateEncodingFor eccNodeArgumentsEncoding

def recursiveQueryDescendWith (empty : α)
    (p : RecursiveQueryStateFor α × (RecursiveChildLayout × ℕ)) : RecursiveQueryStateFor α :=
  (some ((p.1.1.getD (0, 0)).1 - 1, p.2.2), advanceRecursiveOffsets (p.1.2.1, p.2.1),
    empty)

@[simp] theorem recursiveQueryDescendWith_eq (empty : α)
    (p : RecursiveQueryStateFor α × (RecursiveChildLayout × ℕ)) :
    recursiveQueryDescendWith empty p =
      (some ((p.1.1.getD (0, 0)).1 - 1, p.2.2), advanceRecursiveOffsets (p.1.2.1, p.2.1),
        empty) := rfl

abbrev recursiveQueryDescend := recursiveQueryDescendWith ((none, []) : EccNodeArguments)

theorem computableInPolyTime_recursiveQueryDescendWith (enc : α ↪ List Bool) (empty : α) :
    ComputableInPolyTime (recursiveQueryDescendWith empty)
      (encPair (recursiveQueryStateEncodingFor enc) recursiveQueryChildEncoding)
      (recursiveQueryStateEncodingFor enc) := by
  let S := recursiveQueryStateEncodingFor enc
  let C := recursiveQueryChildEncoding
  let E := encPair S C
  have hstate := ComputableInO.fst S C
  have hq := ((hstate.fst').optionGetD (0, 0)).fst'
  have hk := ComputableInPolyTime.binary_sub' (hq.computableInPolyTime .self .self)
    (ComputableInPolyTime.const 1)
  have hc := ComputableInPolyTime.snd S C
  have hchild := hk.prod hc.snd'
  have hs : ComputableInDegree (fun p : RecursiveQuery => some p)
      recursiveQueryEncoding (encOption recursiveQueryEncoding) 1 1 :=
    ComputableInDegree.optionSome
  have hoff := ((hstate.snd').fst').computableInPolyTime .self .self
  have hnext := computableInPolyTime_advanceRecursiveOffsets.comp (hoff.prod hc.fst')
  have hempty : ComputableInPolyTime (fun _ : RecursiveQueryStateFor α × (RecursiveChildLayout × ℕ) =>
      empty) E enc := ComputableInPolyTime.const _
  exact (hs.computableInPolyTime.comp hchild).prod (hnext.prod hempty)

@[simp] def recursiveQueryCompleteWith (applyOffsets : RecursiveNodeOffsets × α → α)
    (p : RecursiveQueryStateFor α × α) : RecursiveQueryStateFor α :=
  (none, p.1.2.1, applyOffsets (p.1.2.1, p.2))

abbrev recursiveQueryComplete := recursiveQueryCompleteWith applyRecursiveOffsets

theorem computableInPolyTime_recursiveQueryCompleteWith {enc : α ↪ List Bool}
    {applyOffsets : RecursiveNodeOffsets × α → α}
    (happly : ComputableInPolyTime applyOffsets (encPair recursiveNodeOffsetsEncoding enc) enc) :
    ComputableInPolyTime (recursiveQueryCompleteWith applyOffsets)
      (encPair (recursiveQueryStateEncodingFor enc) enc) (recursiveQueryStateEncodingFor enc) := by
  let S := recursiveQueryStateEncodingFor enc
  let E := encPair S enc
  have hs := ComputableInPolyTime.fst S enc
  have hoff := hs.snd'.fst'
  have hr := ComputableInPolyTime.snd S enc
  have hf := happly.comp (hoff.prod hr)
  have hnone : ComputableInPolyTime (fun _ : RecursiveQueryStateFor α × α =>
      (none : Option RecursiveQuery)) E (encOption recursiveQueryEncoding) :=
    ComputableInPolyTime.const none
  exact hnone.prod (hoff.prod hf)

/-- Each active step either answers locally or descends to a single child. A completed
answer is preserved for any remaining clock ticks. -/
@[simp] def recursiveQueryStepWith (empty : α) (applyOffsets : RecursiveNodeOffsets × α → α)
    (route : RecursiveQuery → RecursiveQueryRouteFor α)
    (s : RecursiveQueryStateFor α) : RecursiveQueryStateFor α :=
  match s.1 with
  | none => s
  | some q => match (route q).1 with
    | none => recursiveQueryCompleteWith applyOffsets (s, (route q).2)
    | some c => recursiveQueryDescendWith empty (s, c)

abbrev recursiveQueryStep := recursiveQueryStepWith (none, []) applyRecursiveOffsets

abbrev recursiveDescriptorQueryStep :=
  recursiveQueryStepWith (0, none, []) applyRecursiveDescriptorOffsets

theorem computableInPolyTime_recursiveQueryStepWith {enc : α ↪ List Bool} (empty : α)
    {applyOffsets : RecursiveNodeOffsets × α → α}
    (happly : ComputableInPolyTime applyOffsets (encPair recursiveNodeOffsetsEncoding enc) enc)
    {route : RecursiveQuery → RecursiveQueryRouteFor α}
    (hroute : ComputableInPolyTime route recursiveQueryEncoding (recursiveQueryRouteEncodingFor enc)) :
    ComputableInPolyTime (recursiveQueryStepWith empty applyOffsets route)
      (recursiveQueryStateEncodingFor enc) (recursiveQueryStateEncodingFor enc) := by
  let S := recursiveQueryStateEncodingFor enc
  let R := encPair recursiveNodeOffsetsEncoding enc
  have hq := ComputableInO.fst (encOption recursiveQueryEncoding) R
  have hr := hroute.comp ((hq.optionGetD (0, 0)).computableInPolyTime .self .self)
  have hchild := hr.fst'
  have hsome : ComputableInPolyTime (fun c : RecursiveQueryStateFor α => (route (c.1.getD (0, 0))).1)
      S (encOption recursiveQueryChildEncoding) := hchild
  have hval := (ComputableInPolyTime.optionGetD recursiveQueryChildEncoding).comp
    (hsome.prod (ComputableInPolyTime.const ((0, 0, 0), 0)))
  have hid := (ComputableInDegree.id' (enc := S)).computableInPolyTime
  have hdown := (computableInPolyTime_recursiveQueryDescendWith enc empty).comp (hid.prod hval)
  have hdone := (computableInPolyTime_recursiveQueryCompleteWith happly).comp (hid.prod hr.snd')
  have hh := hsome.optionIsSome.ite hdown hdone
  have h := (hq.optionIsSome.computableInPolyTime .self .self).ite hh hid
  refine h.of_enc_eq (g := recursiveQueryStepWith empty applyOffsets route) (encD := S) fun s => ?_
  rcases s with ⟨q, o, r⟩
  cases q with
  | none => rfl
  | some q => cases hc : (route q).1 <;> simp [S, recursiveQueryStepWith, hc, Function.comp_apply]

theorem computableInPolyTime_recursiveQueryStep
    {route : RecursiveQuery → RecursiveQueryRoute}
    (hroute : ComputableInPolyTime route recursiveQueryEncoding recursiveQueryRouteEncoding) :
    ComputableInPolyTime (recursiveQueryStep route) recursiveQueryStateEncoding
      recursiveQueryStateEncoding :=
  computableInPolyTime_recursiveQueryStepWith (none, []) computableInPolyTime_applyRecursiveOffsets hroute

theorem computableInPolyTime_recursiveDescriptorQueryStep
    {route : RecursiveQuery → RecursiveQueryRouteFor EccNodeDescriptor}
    (hroute : ComputableInPolyTime route recursiveQueryEncoding
      (recursiveQueryRouteEncodingFor eccNodeDescriptorEncoding)) :
    ComputableInPolyTime (recursiveDescriptorQueryStep route)
      (recursiveQueryStateEncodingFor eccNodeDescriptorEncoding)
      (recursiveQueryStateEncodingFor eccNodeDescriptorEncoding) :=
  computableInPolyTime_recursiveQueryStepWith (0, none, [])
    computableInPolyTime_applyRecursiveDescriptorOffsets hroute

def recursiveQueryStartWith (empty : α) (q : RecursiveQuery) : RecursiveQueryStateFor α :=
  (some q, none, empty)

abbrev recursiveQueryStart := recursiveQueryStartWith ((none, []) : EccNodeArguments)

theorem computableInPolyTime_recursiveQueryStartWith (enc : α ↪ List Bool) (empty : α) :
    ComputableInPolyTime (recursiveQueryStartWith empty) recursiveQueryEncoding
      (recursiveQueryStateEncodingFor enc) := by
  have hq : ComputableInDegree (fun q : RecursiveQuery => some q) recursiveQueryEncoding
      (encOption recursiveQueryEncoding) 1 1 := ComputableInDegree.optionSome
  have hnone : ComputableInPolyTime (fun _ : RecursiveQuery => (none, empty) :
      RecursiveQuery → (RecursiveNodeOffsets × α)) recursiveQueryEncoding
      (encPair recursiveNodeOffsetsEncoding enc) := ComputableInPolyTime.const _
  exact hq.computableInPolyTime.prod hnone

theorem computableInPolyTime_recursiveQueryStart :
    ComputableInPolyTime recursiveQueryStart recursiveQueryEncoding recursiveQueryStateEncoding :=
  computableInPolyTime_recursiveQueryStartWith eccNodeArgumentsEncoding (none, [])

theorem recursiveQueryStepWith_halted (empty : α) (applyOffsets : RecursiveNodeOffsets × α → α)
    (route : RecursiveQuery → RecursiveQueryRouteFor α)
    (s : RecursiveQueryStateFor α) (hs : s.1 = none) (n : ℕ) :
    ((recursiveQueryStepWith empty applyOffsets route)^[n]) s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [hs]

theorem recursiveQueryStep_halted (route : RecursiveQuery → RecursiveQueryRoute)
    (s : RecursiveQueryState) (hs : s.1 = none) (n : ℕ) :
    ((recursiveQueryStep route)^[n]) s = s :=
  recursiveQueryStepWith_halted (none, []) applyRecursiveOffsets route s hs n

theorem recursiveQueryStepWith_iterate_spec (empty : α)
    {route : RecursiveQuery → RecursiveQueryRouteFor α} {answer : RecursiveQuery → α}
    {applyOffsets : RecursiveNodeOffsets × α → α} {lift : RecursiveChildLayout × α → α}
    (hlift : ∀ o f r, applyOffsets (o, lift (f, r)) =
      applyOffsets (advanceRecursiveOffsets (o, f), r))
    (hterminal : ∀ q, (route q).1 = none → (route q).2 = answer q)
    (hchild : ∀ q f a, (route q).1 = some (f, a) →
      0 < q.1 ∧ answer q = lift (f, answer (q.1 - 1, a)))
    (k v : ℕ) (offsets : RecursiveNodeOffsets) (old : α) :
    let result := ((recursiveQueryStepWith empty applyOffsets route)^[k + 1])
      (some (k, v), offsets, old)
    result.1 = none ∧ result.2.2 = applyOffsets (offsets, answer (k, v)) := by
  induction k generalizing v offsets old with
  | zero =>
    rcases hs : (route (0, v)).1 with _ | ⟨f, a⟩
    · simp [hs, hterminal _ hs]
    · exact (Nat.not_lt_zero _ (hchild _ _ _ hs).1).elim
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rcases hs : (route (k + 1, v)).1 with _ | ⟨f, a⟩
    · rw [show recursiveQueryStepWith empty applyOffsets route (some (k + 1, v), offsets, old) =
        (none, offsets, applyOffsets (offsets, answer (k + 1, v))) by
          simp [hs, hterminal _ hs]]
      rw [recursiveQueryStepWith_halted empty applyOffsets route _ rfl]
      exact ⟨rfl, rfl⟩
    · rw [show recursiveQueryStepWith empty applyOffsets route (some (k + 1, v), offsets, old) =
        (some (k, a), advanceRecursiveOffsets (offsets, f), empty) by
          simp [hs]]
      obtain ⟨hhalt, hr⟩ := ih a (advanceRecursiveOffsets (offsets, f)) empty
      dsimp only
      rw [hr, (hchild _ _ _ hs).2, hlift]
      simpa using hhalt

theorem recursiveQueryStep_iterate_spec {route : RecursiveQuery → RecursiveQueryRoute}
    {answer : RecursiveQuery → EccNodeArguments}
    (hterminal : ∀ q, (route q).1 = none → (route q).2 = answer q)
    (hchild : ∀ q f a, (route q).1 = some (f, a) →
      0 < q.1 ∧ answer q = liftRecursiveChildArgs (f, answer (q.1 - 1, a)))
    (k v : ℕ) (offsets : RecursiveNodeOffsets) (old : EccNodeArguments) :
    let result := ((recursiveQueryStep route)^[k + 1]) (some (k, v), offsets, old)
    result.1 = none ∧ result.2.2 = applyRecursiveOffsets (offsets, answer (k, v)) :=
  recursiveQueryStepWith_iterate_spec (none, []) applyRecursiveOffsets_lift
    hterminal hchild k v offsets old

def recursiveQueryTicks (q : RecursiveQuery) : ℕ := min q.2.size q.1 + 1

theorem computableInPolyTime_recursiveQueryTicks :
    ComputableInPolyTime recursiveQueryTicks recursiveQueryEncoding encUnary := by
  have hbits : ComputableInDegree (fun v : ℕ => encNat v) encNat encBits 1 1 :=
    (ComputableInDegree.id' (enc := encNat)).of_enc_eq fun _ => rfl
  have hraw := hbits.inO_one.comp_linear (ComputableInO.snd encNat encNat)
  have hsize : ComputableInPolyTime (fun q : RecursiveQuery => q.2.size) recursiveQueryEncoding
      encUnary := by
    have h := hraw.bitsLengthUnary'.computableInPolyTime .self .self
    exact h.of_enc_eq fun q => by rw [← length_encNat_eq_size]; rfl
  have h := ComputableInPolyTime.binary_min_unary' hsize (ComputableInPolyTime.fst encNat encNat)
  have hs : ComputableInDegree (fun n : ℕ => n + 1) encUnary encUnary 1 1 :=
    .unaryAdd (.id' (enc := encUnary)) (.const 1) (by decide) (by decide)
  exact hs.computableInPolyTime.comp h

def recursiveQueryAnswer (route : RecursiveQuery → RecursiveQueryRoute) (q : RecursiveQuery) :
    EccNodeArguments :=
  (((recursiveQueryStep route)^[recursiveQueryTicks q]) (recursiveQueryStart q)).2.2

theorem computableInPolyTime_recursiveQueryAnswer
    {route : RecursiveQuery → RecursiveQueryRoute}
    (hroute : ComputableInPolyTime route recursiveQueryEncoding recursiveQueryRouteEncoding)
    {bound : RecursiveQuery → ℕ}
    (hbound : PolyBounded (fun q => (recursiveQueryEncoding q).length) bound)
    (hstates : ∀ q j, j ≤ recursiveQueryTicks q →
      (recursiveQueryStateEncoding ((recursiveQueryStep route)^[j] (recursiveQueryStart q))).length ≤
        bound q) :
    ComputableInPolyTime (recursiveQueryAnswer route) recursiveQueryEncoding
      eccNodeArgumentsEncoding := by
  have h := ComputableInPolyTime.iterate computableInPolyTime_recursiveQueryTicks
    computableInPolyTime_recursiveQueryStart (computableInPolyTime_recursiveQueryStep hroute)
    hbound hstates
  exact h.snd'.snd'

def recursiveDescriptorQueryAnswer (route : RecursiveQuery → RecursiveQueryRouteFor EccNodeDescriptor)
    (q : RecursiveQuery) : EccNodeDescriptor :=
  (((recursiveDescriptorQueryStep route)^[recursiveQueryTicks q])
    (recursiveQueryStartWith (0, none, []) q)).2.2

theorem recursiveDescriptorQueryAnswer_eq {route : RecursiveQuery → RecursiveQueryRouteFor EccNodeDescriptor}
    {answer : RecursiveQuery → EccNodeDescriptor}
    (hterminal : ∀ q, (route q).1 = none → (route q).2 = answer q)
    (hchild : ∀ q f a, (route q).1 = some (f, a) →
      0 < q.1 ∧ answer q = liftRecursiveChildDescriptor (f, answer (q.1 - 1, a)))
    (k v : ℕ) (hclock : k ≤ v.size) :
    recursiveDescriptorQueryAnswer route (k, v) = answer (k, v) := by
  unfold recursiveDescriptorQueryAnswer recursiveQueryTicks
  rw [show min (k, v).2.size (k, v).1 = k from min_eq_right hclock]
  exact (recursiveQueryStepWith_iterate_spec (0, none, []) applyRecursiveDescriptorOffsets_lift
    hterminal hchild k v none (0, none, [])).2

theorem computableInPolyTime_recursiveDescriptorQueryAnswer
    {route : RecursiveQuery → RecursiveQueryRouteFor EccNodeDescriptor}
    (hroute : ComputableInPolyTime route recursiveQueryEncoding
      (recursiveQueryRouteEncodingFor eccNodeDescriptorEncoding))
    {bound : RecursiveQuery → ℕ}
    (hbound : PolyBounded (fun q => (recursiveQueryEncoding q).length) bound)
    (hstates : ∀ q j, j ≤ recursiveQueryTicks q →
      (recursiveQueryStateEncodingFor eccNodeDescriptorEncoding
        ((recursiveDescriptorQueryStep route)^[j] (recursiveQueryStartWith (0, none, []) q))).length ≤
        bound q) :
    ComputableInPolyTime (recursiveDescriptorQueryAnswer route) recursiveQueryEncoding
      eccNodeDescriptorEncoding := by
  have h := ComputableInPolyTime.iterate computableInPolyTime_recursiveQueryTicks
    (computableInPolyTime_recursiveQueryStartWith eccNodeDescriptorEncoding (0, none, []))
    (computableInPolyTime_recursiveDescriptorQueryStep hroute) hbound hstates
  exact h.snd'.snd'

open Codes.Spielman in
/-- Compile the recursive core from its finite local routing pass. The residual premises
concern one layer's routing and the size of the encoded registers throughout the descent. -/
theorem computableInPolyTime_eccRecursiveNodeArgs_of_routes (D : StrongRecursiveData)
    {route : RecursiveQuery → RecursiveQueryRoute}
    (hroute : ComputableInPolyTime route recursiveQueryEncoding recursiveQueryRouteEncoding)
    (hterminal : ∀ q, (route q).1 = none → (route q).2 = eccRecursiveNodeArgs D q)
    (hchild : ∀ q f a, (route q).1 = some (f, a) →
      0 < q.1 ∧ eccRecursiveNodeArgs D q =
        liftRecursiveChildArgs (f, eccRecursiveNodeArgs D (q.1 - 1, a)))
    {bound : RecursiveQuery → ℕ}
    (hbound : PolyBounded (fun q => (recursiveQueryEncoding q).length) bound)
    (hstates : ∀ q j, j ≤ recursiveQueryTicks q →
      (recursiveQueryStateEncoding ((recursiveQueryStep route)^[j] (recursiveQueryStart q))).length ≤
        bound q) :
    ComputableInPolyTime (eccRecursiveNodeArgs D) recursiveQueryEncoding eccNodeArgumentsEncoding := by
  apply computableInPolyTime_eccRecursiveNodeArgs_of_bounded D
    (computableInPolyTime_recursiveQueryAnswer hroute hbound hstates)
  rintro ⟨k, v⟩ hn
  have hk := eccRecursiveQueryBounded_clock hn
  change k ≤ (encNat v).length at hk
  rw [length_encNat_eq_size] at hk
  have ht : recursiveQueryTicks (k, v) = k + 1 := by
    unfold recursiveQueryTicks
    exact congrArg (· + 1) (Nat.min_eq_right hk)
  unfold recursiveQueryAnswer recursiveQueryStart
  rw [ht]
  exact (recursiveQueryStep_iterate_spec hterminal hchild k v none (none, [])).2

end PCP.BGHSV05
