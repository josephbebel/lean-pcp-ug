import PCP.BGHSV05.EccStar.Program.FrontierRecursiveQuery

/-! Select the lone recursive child interval in the positive-level address layout. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit

abbrev RecursiveLevelMetadata := RecursiveChildLayout × ℕ
abbrev recursiveLevelMetadataEncoding := encPair recursiveChildLayoutEncoding encNat

/-- The child circuit occupies one contiguous interval among the parent node blocks. -/
noncomputable def eccRecursiveLevelMetadata (D : StrongRecursiveData) (k : ℕ) :
    RecursiveLevelMetadata :=
  let lower := k - 1
  let I := D.encoderData
  ((messageLength D.n₀ lower, messageLength D.n₀ k,
      (I.reductionA lower).circuit.nNodes), (recursiveCircuit I lower).nNodes)

def recursiveChildRoute (p : RecursiveQuery × RecursiveLevelMetadata) :
    Option (RecursiveChildLayout × ℕ) :=
  let start := recursiveChildOffset p.2.1
  if 0 < p.1.1 ∧ start ≤ p.1.2 ∧ p.1.2 < start + p.2.2 then
    some (p.2.1, p.1.2 - start)
  else none

theorem computableInPolyTime_recursiveChildRoute :
    ComputableInPolyTime recursiveChildRoute
      (encPair recursiveQueryEncoding recursiveLevelMetadataEncoding)
      (encOption recursiveQueryChildEncoding) := by
  let M := recursiveLevelMetadataEncoding
  have hq := ComputableInPolyTime.fst recursiveQueryEncoding M
  have hm := ComputableInPolyTime.snd recursiveQueryEncoding M
  have hframe := hm.fst'
  have hstart := computableInPolyTime_recursiveChildOffset.comp hframe
  have hlen := hm.snd'
  have hv := hq.snd'
  have hsub := ComputableInPolyTime.binary_sub' hv hstart
  have hs : ComputableInDegree (fun p : RecursiveChildLayout × ℕ => some p)
      recursiveQueryChildEncoding (encOption recursiveQueryChildEncoding) 1 1 :=
    ComputableInDegree.optionSome
  have hsome := hs.computableInPolyTime.comp (hframe.prod hsub)
  have hnone := ComputableInPolyTime.const (encIn := encPair recursiveQueryEncoding M)
    (encOut := encOption recursiveQueryChildEncoding) none
  open ComputableInPolyTime in
  have hh := (binary_lt' (const 0) hq.fst').ite
    ((binary_lt' hv hstart).ite hnone
      ((binary_lt' hv (binary_add' hstart hlen)).ite hsome hnone)) hnone
  exact hh.of_enc_eq (g := recursiveChildRoute) fun p => by
    by_cases hp : 0 < p.1.1 <;> by_cases hv : p.1.2 < recursiveChildOffset p.2.1 <;>
      simp [recursiveChildRoute, hp, hv, Nat.le_of_not_gt, Nat.not_le_of_gt]

noncomputable def eccRecursiveChildRoute (D : StrongRecursiveData) (q : RecursiveQuery) :
    Option (RecursiveChildLayout × ℕ) :=
  if eccRecursiveQueryFastPath q then none
  else recursiveChildRoute (q, eccRecursiveLevelMetadata D q.1)

theorem computableInPolyTime_recursiveQueryFastPath :
    ComputableInPolyTime (fun q : RecursiveQuery => decide (eccRecursiveQueryFastPath q))
      recursiveQueryEncoding encBool := by
  have hk := ComputableInPolyTime.fst encNat encNat
  have hv := ComputableInPolyTime.snd encNat encNat
  have hpos := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hk
  have hsmall := ComputableInPolyTime.binary_lt' hk (computableInPolyTime_eccCoreAddressSize.comp hv)
  have hfalse := ComputableInPolyTime.const (encIn := recursiveQueryEncoding) (encOut := encBool) false
  have hf := hpos.ite (hsmall.ite hfalse (ComputableInPolyTime.const true)) hfalse
  exact hf.of_enc_eq fun q => by
    by_cases h : 0 < q.1 <;> by_cases h' : q.1 < q.2.size <;>
      simp [eccRecursiveQueryFastPath, h, h', Function.comp_apply, Nat.le_of_not_gt]

theorem computableInPolyTime_recursiveBoundedLevel :
    ComputableInPolyTime (fun q : RecursiveQuery => min q.2.size q.1)
      recursiveQueryEncoding encUnary := by
  have h := (ComputableInO.unaryPred'.computableInPolyTime .self .self).comp
    computableInPolyTime_recursiveQueryTicks
  exact h.of_enc_eq fun q => by simp [recursiveQueryTicks, Function.comp_apply]

theorem computableInPolyTime_eccRecursiveChildRoute (D : StrongRecursiveData)
    (hm : ComputableInPolyTime (eccRecursiveLevelMetadata D) encUnary recursiveLevelMetadataEncoding) :
    ComputableInPolyTime (eccRecursiveChildRoute D) recursiveQueryEncoding
      (encOption recursiveQueryChildEncoding) := by
  have hi := (ComputableInDegree.id' (enc := recursiveQueryEncoding)).computableInPolyTime
  have hroute := computableInPolyTime_recursiveChildRoute.comp
    (hi.prod (hm.comp computableInPolyTime_recursiveBoundedLevel))
  have h := computableInPolyTime_recursiveQueryFastPath.ite (ComputableInPolyTime.const none) hroute
  refine h.of_enc_eq (g := eccRecursiveChildRoute D) fun q => ?_
  by_cases hf : eccRecursiveQueryFastPath q
  · simp [eccRecursiveChildRoute, hf]
  · have hq := eccRecursiveQueryBounded_clock hf
    rw [length_encNat_eq_size] at hq
    simp [eccRecursiveChildRoute, hf, Function.comp_apply, Nat.min_eq_right hq]

theorem eccRecursiveChildRoute_descriptor (D : StrongRecursiveData) (q : RecursiveQuery)
    {f : RecursiveChildLayout} {a : ℕ} (hr : eccRecursiveChildRoute D q = some (f, a)) :
    0 < q.1 ∧ a ≤ q.2 ∧ eccRecursiveNodeDescriptor D q =
      liftRecursiveChildDescriptor (f, eccRecursiveNodeDescriptor D (q.1 - 1, a)) := by
  unfold eccRecursiveChildRoute at hr
  split at hr
  · contradiction
  rename_i hslow
  rcases q with ⟨k, v⟩
  cases k with
  | zero => simp [recursiveChildRoute] at hr
  | succ k =>
    let I := D.encoderData
    let A := (I.reductionA k).circuit
    let L := recursiveCircuit I k
    let C := (I.reductionC k).circuit
    let frame : RecursiveChildLayout :=
      (messageLength D.n₀ k, messageLength D.n₀ (k + 1), A.nNodes)
    let start := recursiveChildOffset frame
    have hroute : recursiveChildRoute ((k + 1, v), (frame, L.nNodes)) = some (f, a) := hr
    change (if 0 < k + 1 ∧ start ≤ v ∧ v < start + L.nNodes then
      some (frame, v - start) else none) = some (f, a) at hroute
    split at hroute
    · rename_i hinterval
      obtain ⟨hpos, hlow, hhigh⟩ := hinterval
      have hfields : (frame, v - start) = (f, a) := Option.some.inj hroute
      have hf : frame = f := congrArg Prod.fst hfields
      have ha : v - start = a := congrArg Prod.snd hfields
      subst f
      subst a
      refine ⟨hpos, Nat.sub_le _ _, ?_⟩
      let j : Fin L.nNodes := ⟨v - start, by omega⟩
      have hj : start + j.val = v := Nat.add_sub_of_le hlow
      have hv : v < (recursiveStep A L C).nNodes := by
        rw [recursiveStep_nNodes_arithmetic]
        unfold start recursiveChildOffset frame at hhigh
        dsimp only at hhigh
        omega
      unfold eccRecursiveNodeDescriptor
      rw [recursiveCircuit, circuitNodeDescriptor_castOutputs]
      change circuitNodeDescriptor (recursiveStep A L C) v =
        liftRecursiveChildDescriptor (frame, circuitNodeDescriptor L j.val)
      rw [circuitNodeDescriptor, dite_eq_left hv, circuitNodeDescriptor, dite_eq_left j.isLt]
      have hargs := recursiveStep_childNodeDescriptor_exact A L C j (show start + j.val <
        (recursiveStep A L C).nNodes from hj ▸ hv)
      simpa only [← hj, frame, start, liftRecursiveChildDescriptor,
        applyRecursiveDescriptorOffsets, applyRecursiveOffsets, redirectNodeDescriptor,
        Option.isSome_some, Bool.true_and, recursiveChildVariableOffset] using hargs
    · contradiction

theorem eccRecursiveChildRoute_sound (D : StrongRecursiveData) (q : RecursiveQuery)
    {f : RecursiveChildLayout} {a : ℕ} (hr : eccRecursiveChildRoute D q = some (f, a)) :
    0 < q.1 ∧ a ≤ q.2 ∧ eccRecursiveNodeArgs D q =
      liftRecursiveChildArgs (f, eccRecursiveNodeArgs D (q.1 - 1, a)) := by
  rcases q with ⟨k, v⟩
  obtain ⟨hk, ha, he⟩ := eccRecursiveChildRoute_descriptor D (k, v) hr
  refine ⟨hk, ha, ?_⟩
  have hs := congrArg Prod.snd he
  change (eccRecursiveNodeDescriptor D (k, v)).2 =
    liftRecursiveChildArgs (f, (eccRecursiveNodeDescriptor D (k - 1, a)).2) at hs
  simpa only [eccRecursiveNodeDescriptor_snd] using hs

/-- The route answers cheaply in the input wires and in the fixed base. For a positive
slow query, it descends only in the child interval. All other blocks are local. -/
noncomputable def eccRecursiveRoute (D : StrongRecursiveData)
    (localLookup : RecursiveQuery → EccNodeArguments) (q : RecursiveQuery) : RecursiveQueryRoute :=
  if eccRecursiveQueryFastPath q then (none, (some q.2, []))
  else if q.1 = 0 then (none, eccRecursiveNodeArgs D q)
  else match eccRecursiveChildRoute D q with
    | some child => (some child, (none, []))
    | none => (none, localLookup q)

theorem computableInPolyTime_eccRecursiveRoute (D : StrongRecursiveData)
    {localLookup : RecursiveQuery → EccNodeArguments}
    (hm : ComputableInPolyTime (eccRecursiveLevelMetadata D) encUnary recursiveLevelMetadataEncoding)
    (hlocal : ComputableInPolyTime localLookup recursiveQueryEncoding eccNodeArgumentsEncoding) :
    ComputableInPolyTime (eccRecursiveRoute D localLookup) recursiveQueryEncoding
      recursiveQueryRouteEncoding := by
  let Q := recursiveQueryEncoding
  let O := encOption recursiveQueryChildEncoding
  let R := eccNodeArgumentsEncoding
  have ha := ComputableInPolyTime.snd encNat encNat
  have hk := ComputableInPolyTime.fst encNat encNat
  have hchild := computableInPolyTime_eccRecursiveChildRoute D hm
  have hnone : ComputableInPolyTime (fun _ : RecursiveQuery =>
      (none : Option (RecursiveChildLayout × ℕ))) Q O := ComputableInPolyTime.const _
  have hdummy : ComputableInPolyTime (fun _ : RecursiveQuery => ((none, []) : EccNodeArguments))
      Q R := ComputableInPolyTime.const _
  have hvar := (ComputableInDegree.optionSome (enc₁ := encNat)
    (enc := encOption encNat)).computableInPolyTime.comp ha
  have hvar' : ComputableInPolyTime (fun q : RecursiveQuery => (some q.2, [])) Q R :=
    hvar.prod (ComputableInPolyTime.const (encOut := encList encNat) [])
  have hbase := hnone.prod ((computableInPolyTime_eccRecursiveNodeArgs_zero D).comp ha)
  have hfound := hchild.prod hdummy
  have hslow := hchild.optionIsSome.ite hfound (hnone.prod hlocal)
  have hzero := ComputableInPolyTime.binary_lt' hk (ComputableInPolyTime.const 1)
  have h := computableInPolyTime_recursiveQueryFastPath.ite (hnone.prod hvar')
    (hzero.ite hbase hslow)
  refine h.of_enc_eq (g := eccRecursiveRoute D localLookup) (encD := recursiveQueryRouteEncoding)
    fun q => ?_
  by_cases hfast : eccRecursiveQueryFastPath q
  · simp [eccRecursiveRoute, hfast, O, R]
  · by_cases hk : q.1 = 0
    · obtain ⟨k, v⟩ := q
      change k = 0 at hk
      subst k
      simp [eccRecursiveRoute, hfast, Function.comp_apply, O, R]
    · cases hchild : eccRecursiveChildRoute D q <;>
        simp [eccRecursiveRoute, hfast, hk, hchild, O, R]

noncomputable def eccRecursiveDescriptorRoute (D : StrongRecursiveData)
    (localLookup : RecursiveQuery → EccNodeDescriptor) (q : RecursiveQuery) :
    RecursiveQueryRouteFor EccNodeDescriptor :=
  if eccRecursiveQueryFastPath q then (none, (5, some q.2, []))
  else if q.1 = 0 then (none, eccRecursiveNodeDescriptor D q)
  else match eccRecursiveChildRoute D q with
    | some child => (some child, (0, none, []))
    | none => (none, localLookup q)

theorem computableInPolyTime_eccRecursiveDescriptorRoute (D : StrongRecursiveData)
    {localLookup : RecursiveQuery → EccNodeDescriptor}
    (hm : ComputableInPolyTime (eccRecursiveLevelMetadata D) encUnary recursiveLevelMetadataEncoding)
    (hlocal : ComputableInPolyTime localLookup recursiveQueryEncoding eccNodeDescriptorEncoding) :
    ComputableInPolyTime (eccRecursiveDescriptorRoute D localLookup) recursiveQueryEncoding
      (recursiveQueryRouteEncodingFor eccNodeDescriptorEncoding) := by
  let Q := recursiveQueryEncoding
  let O := encOption recursiveQueryChildEncoding
  let R := eccNodeDescriptorEncoding
  have ha := ComputableInPolyTime.snd encNat encNat
  have hk := ComputableInPolyTime.fst encNat encNat
  have hchild := computableInPolyTime_eccRecursiveChildRoute D hm
  have hnone : ComputableInPolyTime (fun _ : RecursiveQuery =>
      (none : Option (RecursiveChildLayout × ℕ))) Q O := ComputableInPolyTime.const _
  have hdummy : ComputableInPolyTime (fun _ : RecursiveQuery => ((0, none, []) : EccNodeDescriptor))
      Q R := ComputableInPolyTime.const _
  have hvar := (ComputableInDegree.optionSome (enc₁ := encNat)
    (enc := encOption encNat)).computableInPolyTime.comp ha
  have hvar' : ComputableInPolyTime (fun q : RecursiveQuery => (5, some q.2, [])) Q R :=
    (ComputableInPolyTime.const 5).prod
      (hvar.prod (ComputableInPolyTime.const (encOut := encList encNat) []))
  have hbase := hnone.prod ((computableInPolyTime_eccFixedDescriptorTable D.base).comp ha)
  have hslow := hchild.optionIsSome.ite (hchild.prod hdummy) (hnone.prod hlocal)
  have hzero := ComputableInPolyTime.binary_lt' hk (ComputableInPolyTime.const 1)
  have h := computableInPolyTime_recursiveQueryFastPath.ite (hnone.prod hvar')
    (hzero.ite hbase hslow)
  refine h.of_enc_eq (g := eccRecursiveDescriptorRoute D localLookup)
    (encD := recursiveQueryRouteEncodingFor eccNodeDescriptorEncoding) fun q => ?_
  by_cases hfast : eccRecursiveQueryFastPath q
  · simp [eccRecursiveDescriptorRoute, hfast, O, R]
  · rcases q with ⟨k, v⟩
    by_cases hk : k = 0
    · subst k
      have he : recursiveCircuit D.encoderData 0 = D.base := rfl
      simp [eccRecursiveDescriptorRoute, hfast, Function.comp_apply, eccRecursiveNodeDescriptor,
        circuitNodeDescriptor_eq_getD, he, O, R]
    · cases hc : eccRecursiveChildRoute D (k, v) <;>
        simp [eccRecursiveDescriptorRoute, hfast, hk, hc, O, R]

theorem eccRecursiveDescriptorRoute_terminal (D : StrongRecursiveData)
    {localLookup : RecursiveQuery → EccNodeDescriptor}
    (hlocal : ∀ q, 0 < q.1 → ¬ eccRecursiveQueryFastPath q → eccRecursiveChildRoute D q = none →
      localLookup q = eccRecursiveNodeDescriptor D q)
    (q : RecursiveQuery) (hr : (eccRecursiveDescriptorRoute D localLookup q).1 = none) :
    (eccRecursiveDescriptorRoute D localLookup q).2 = eccRecursiveNodeDescriptor D q := by
  rcases q with ⟨k, v⟩
  by_cases hf : eccRecursiveQueryFastPath (k, v)
  · simp [eccRecursiveDescriptorRoute, hf, eccRecursiveNodeDescriptor_of_largeLevel D hf.1 hf.2]
  · by_cases hk : k = 0
    · subst k
      simp [eccRecursiveDescriptorRoute, hf]
    · cases hc : eccRecursiveChildRoute D (k, v) with
      | none =>
        simp [eccRecursiveDescriptorRoute, hf, hk, hc,
          hlocal (k, v) (Nat.pos_of_ne_zero hk) hf hc]
      | some c =>
        simp [eccRecursiveDescriptorRoute, hf, hk, hc] at hr

theorem eccRecursiveDescriptorRoute_descend (D : StrongRecursiveData)
    (localLookup : RecursiveQuery → EccNodeDescriptor)
    (q : RecursiveQuery) (f : RecursiveChildLayout) (a : ℕ)
    (hr : (eccRecursiveDescriptorRoute D localLookup q).1 = some (f, a)) :
    0 < q.1 ∧ a ≤ q.2 ∧ eccRecursiveNodeDescriptor D q =
      liftRecursiveChildDescriptor (f, eccRecursiveNodeDescriptor D (q.1 - 1, a)) := by
  apply eccRecursiveChildRoute_descriptor D q
  by_cases hf : eccRecursiveQueryFastPath q
  · simp [eccRecursiveDescriptorRoute, hf] at hr
  · by_cases hk : q.1 = 0
    · simp [eccRecursiveDescriptorRoute, hf, hk] at hr
    · cases hc : eccRecursiveChildRoute D q <;>
        simp_all [eccRecursiveDescriptorRoute]

theorem eccRecursiveDescriptorQueryAnswer_exact (D : StrongRecursiveData)
    {localLookup : RecursiveQuery → EccNodeDescriptor}
    (hlocal : ∀ q, 0 < q.1 → ¬ eccRecursiveQueryFastPath q → eccRecursiveChildRoute D q = none →
      localLookup q = eccRecursiveNodeDescriptor D q)
    (q : RecursiveQuery) :
    recursiveDescriptorQueryAnswer (eccRecursiveDescriptorRoute D localLookup) q =
      eccRecursiveNodeDescriptor D q := by
  rcases q with ⟨k, v⟩
  by_cases hf : eccRecursiveQueryFastPath (k, v)
  · have hstep : recursiveDescriptorQueryStep (eccRecursiveDescriptorRoute D localLookup)
        (recursiveQueryStartWith (0, none, []) (k, v)) = (none, none, (5, some v, [])) := by
      simp [recursiveQueryStartWith, eccRecursiveDescriptorRoute, hf, applyRecursiveDescriptorOffsets,
        applyRecursiveOffsets]
    unfold recursiveDescriptorQueryAnswer recursiveQueryTicks
    rw [Function.iterate_succ_apply, hstep, recursiveQueryStepWith_halted _ _ _ _ rfl]
    exact (eccRecursiveNodeDescriptor_of_largeLevel D hf.1 hf.2).symm
  · have hclock := eccRecursiveQueryBounded_clock hf
    rw [length_encNat_eq_size] at hclock
    exact recursiveDescriptorQueryAnswer_eq (eccRecursiveDescriptorRoute_terminal D hlocal)
      (fun q f a h => by
        obtain ⟨hk, _, he⟩ := eccRecursiveDescriptorRoute_descend D localLookup q f a h
        exact ⟨hk, he⟩) k v hclock

theorem eccRecursiveRoute_terminal (D : StrongRecursiveData)
    {localLookup : RecursiveQuery → EccNodeArguments}
    (hlocal : ∀ q, 0 < q.1 → ¬ eccRecursiveQueryFastPath q → eccRecursiveChildRoute D q = none →
      localLookup q = eccRecursiveNodeArgs D q)
    (q : RecursiveQuery) (hr : (eccRecursiveRoute D localLookup q).1 = none) :
    (eccRecursiveRoute D localLookup q).2 = eccRecursiveNodeArgs D q := by
  by_cases hf : eccRecursiveQueryFastPath q
  · simp [eccRecursiveRoute, hf, eccRecursiveNodeArgs_of_largeLevel D hf.1 hf.2]
  · by_cases hk : q.1 = 0
    · simp [eccRecursiveRoute, hf, hk]
    · cases hc : eccRecursiveChildRoute D q with
      | none =>
        simp [eccRecursiveRoute, hf, hk, hc, hlocal q (Nat.pos_of_ne_zero hk) hf hc]
      | some c =>
        simp [eccRecursiveRoute, hf, hk, hc] at hr

theorem eccRecursiveRoute_descend (D : StrongRecursiveData)
    (localLookup : RecursiveQuery → EccNodeArguments)
    (q : RecursiveQuery) (f : RecursiveChildLayout) (a : ℕ)
    (hr : (eccRecursiveRoute D localLookup q).1 = some (f, a)) :
    0 < q.1 ∧ a ≤ q.2 ∧ eccRecursiveNodeArgs D q =
      liftRecursiveChildArgs (f, eccRecursiveNodeArgs D (q.1 - 1, a)) := by
  by_cases hf : eccRecursiveQueryFastPath q
  · simp [eccRecursiveRoute, hf] at hr
  · by_cases hk : q.1 = 0
    · simp [eccRecursiveRoute, hf, hk] at hr
    · cases hc : eccRecursiveChildRoute D q with
      | none =>
        simp [eccRecursiveRoute, hf, hk, hc] at hr
      | some c =>
        have h : c = (f, a) := by simpa [eccRecursiveRoute, hf, hk, hc] using hr
        exact eccRecursiveChildRoute_sound D q (h ▸ hc)

end PCP.BGHSV05
