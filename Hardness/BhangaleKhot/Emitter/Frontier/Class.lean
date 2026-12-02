import Hardness.BhangaleKhot.Emitter.Frontier.Tuple

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS Turing.MultiTapeTM BhangaleKhot.Poly.Apps.AKS
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Decide a fixed predicate known to vanish outside a finite interval. -/
theorem boundedCode_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (n : ℕ) (p : ℕ → Prop) [DecidablePred p] {code : X → ℕ}
    (hc : ComputableInPolyTime code enc encUnary) (hb : ∀ i, p i → i < n) :
    ComputableInPolyTime (fun x => decide (p (code x))) enc encBool := by
  have h := anyConst (List.range n) fun i _ =>
    bool_and' (unary_eq' hc (const i)) (const (decide (p i)))
  apply h.of_enc_eq
  intro x
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, List.mem_range]
  exact ⟨fun hp => ⟨code x, hb _ hp, rfl, hp⟩, fun ⟨i, _, hi, hp⟩ => hi ▸ hp⟩

noncomputable section

open Classical

theorem boundedCodeTest_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (n : ℕ) {c : X → ℕ} (hc : ComputableInPolyTime c enc encUnary)
    {test : ℕ → X → Bool}
    (ht : ∀ i < n, ComputableInPolyTime (test i) enc encBool) :
    ComputableInPolyTime (fun x => decide (c x < n) && test (c x) x) enc encBool := by
  have h := anyConst (List.range n) fun i hi =>
    bool_and' (unary_eq' hc (const i)) (ht i (List.mem_range.mp hi))
  apply h.of_enc_eq
  intro x
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, List.mem_range]
  exact ⟨fun ⟨hb, ht⟩ => ⟨c x, hb, rfl, ht⟩,
    fun ⟨i, hi, hci, ht⟩ => ⟨hci ▸ hi, hci ▸ ht⟩⟩

theorem goodA_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (Pa : Params)
    {c : X → ℕ} (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => decide (goodA Pa (c x))) enc encBool :=
  boundedCode_computableInPolyTime (NA Pa) (goodA Pa) hc fun _ h => h.1

theorem goodB_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (Pa : Params)
    {r c : X → ℕ} (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hbound : ∀ x, r x < NR Pa) :
    ComputableInPolyTime (fun x => decide (goodB Pa (r x) (c x))) enc encBool := by
  have h := anyConst (List.range (NR Pa)) fun i _ =>
    bool_and' (unary_eq' hr (const i))
      (boundedCode_computableInPolyTime (NB Pa) (goodB Pa i) hc fun _ h => h.1)
  apply h.of_enc_eq
  intro x
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, List.mem_range]
  exact ⟨fun hp => ⟨r x, hbound x, rfl, hp⟩, fun ⟨i, _, hi, hp⟩ => hi ▸ hp⟩

def frontierValidA (Pa : Params) (w : List Bool) (a : ℕ) : Bool :=
  frontierValidT Pa.k w (aT Pa a) && decide (goodA Pa (aC Pa a))

def frontierValidB (Pa : Params) (w : List Bool) (b : ℕ) : Bool :=
  frontierValidT Pa.k w (bT Pa b) && decide (goodB Pa (bR Pa b) (bC Pa b))

theorem frontierValidA_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (Pa : Params)
    {w : X → List Bool} {a : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => frontierValidA Pa (w x) (a x)) enc encBool :=
  bool_and' (frontierValidT_computableInPolyTime Pa.k hw (unary_div' ha (const (NA Pa))))
    (goodA_computableInPolyTime Pa (unary_mod' ha (const (NA Pa))))

theorem frontierValidB_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (Pa : Params)
    {w : X → List Bool} {b : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => frontierValidB Pa (w x) (b x)) enc encBool :=
  bool_and'
    (frontierValidT_computableInPolyTime Pa.k hw (unary_div' hb (const (NR Pa * NB Pa))))
    (goodB_computableInPolyTime Pa
      (unary_mod' (unary_div' hb (const (NB Pa))) (const (NR Pa)))
      (unary_mod' hb (const (NB Pa))) (fun _ => Nat.mod_lt _ (by unfold NR; positivity)))

theorem frontierValidA_encode (Pa : Params) (I : BundledThreeLin) (a : ℕ) :
    frontierValidA Pa I.encode a = validA Pa I a := by
  simp only [frontierValidA, validA, frontierValidT_encode]

theorem frontierValidB_encode (Pa : Params) (I : BundledThreeLin) (b : ℕ) :
    frontierValidB Pa I.encode b = validB Pa I b := by
  simp only [frontierValidB, validB, frontierValidT_encode]

/-- Compare the left candidates by evaluating the local folding predicate on their joint pattern. -/
def frontierFoldA (Pa : Params) (w : List Bool) (a b : ℕ) : Bool :=
  let c := aC Pa a
  let d := aC Pa b
  let bits := frontierPattern Pa.k 2 w [aT Pa a, aT Pa b]
  decide (c < NA Pa) && (decide (d < NA Pa) &&
    decide (foldLoc Pa (fun i j => bitAt bits (finProdFinEquiv (i, j))) c d))

theorem frontierFoldA_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (Pa : Params)
    {w : X → List Bool} {a b : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => frontierFoldA Pa (w x) (a x) (b x)) enc encBool := by
  let width := 3 * Pa.k * 2
  let bits x := frontierPattern Pa.k 2 (w x) [aT Pa (a x), aT Pa (b x)]
  have hbits : ComputableInPolyTime bits enc encBits := by
    have ht := frontierPattern_computableInPolyTime Pa.k 2 hw
      [fun x => aT Pa (a x), fun x => aT Pa (b x)] (by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with h | h
        · subst t
          exact unary_div' ha (const (NA Pa))
        · subst t
          exact unary_div' hb (const (NA Pa)))
    exact listToBits.comp ht
  let test (c d : ℕ) (x : X) :=
    decide (foldLoc Pa (fun i j => bitAt (bits x) (finProdFinEquiv (i, j))) c d)
  refine boundedCodeTest_computableInPolyTime (NA Pa) (unary_mod' ha (const (NA Pa)))
    (test := fun c x => decide (aC Pa (b x) < NA Pa) && test c (aC Pa (b x)) x) ?_
  intro c _
  refine boundedCodeTest_computableInPolyTime (NA Pa) (unary_mod' hb (const (NA Pa)))
    (test := test c) ?_
  intro d _
  exact boundedWordTable_computableInPolyTime encBool (width * width) false
    (fun bs => decide (foldLoc Pa (fun i j => bitAt bs (finProdFinEquiv (i, j))) c d))
    hbits (fun _ => by simp [bits, frontierPattern, width])

theorem frontierFoldA_encode (Pa : Params) (I : BundledThreeLin) (a b : ℕ)
    (ha : aC Pa a < NA Pa) (hb : aC Pa b < NA Pa) :
    frontierFoldA Pa I.encode a b = foldA Pa I a b := by
  have hp : (fun i j => bitAt (frontierPattern Pa.k 2 I.encode [aT Pa a, aT Pa b])
      (finProdFinEquiv (i, j))) = pat I Pa.k [aT Pa a, aT Pa b] 2 := by
    funext i j
    exact frontierPattern_read_encode I Pa.k 2 _ i j
  simp only [frontierFoldA, foldA, ha, hb, decide_true, Bool.true_and]
  rw [hp]

def frontierBCodeTest (Pa : Params) (b : ℕ) (test : ℕ → ℕ → Bool) : Bool :=
  decide (bR Pa b < NR Pa) && (decide (bC Pa b < NB Pa) && test (bR Pa b) (bC Pa b))

theorem frontierBCodeTest_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (Pa : Params)
    {b : X → ℕ} (hb : ComputableInPolyTime b enc encUnary) {test : ℕ → ℕ → X → Bool}
    (ht : ∀ r < NR Pa, ∀ c < NB Pa, ComputableInPolyTime (test r c) enc encBool) :
    ComputableInPolyTime (fun x => frontierBCodeTest Pa (b x) (fun r c => test r c x)) enc encBool := by
  have hr := unary_mod' (unary_div' hb (const (NB Pa))) (const (NR Pa))
  have hc := unary_mod' hb (const (NB Pa))
  refine boundedCodeTest_computableInPolyTime (NR Pa) hr
    (test := fun r x => decide (bC Pa (b x) < NB Pa) && test r (bC Pa (b x)) x) ?_
  intro r hr'
  exact boundedCodeTest_computableInPolyTime (NB Pa) hc (test := test r) (ht r hr')

/-- Test right-vertex equality using the joint variable pattern and the two restriction codes. -/
def frontierBeqB (Pa : Params) (w : List Bool) (a b : ℕ) : Bool :=
  let bits := frontierPattern Pa.k 2 w [bT Pa a, bT Pa b]
  frontierBCodeTest Pa a fun r c => frontierBCodeTest Pa b fun s d =>
    decide (beqLoc Pa (fun i j => bitAt bits (finProdFinEquiv (i, j))) r c s d)

theorem frontierBeqB_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (Pa : Params)
    {w : X → List Bool} {a b : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => frontierBeqB Pa (w x) (a x) (b x)) enc encBool := by
  let width := 3 * Pa.k * 2
  let bits x := frontierPattern Pa.k 2 (w x) [bT Pa (a x), bT Pa (b x)]
  have hbits : ComputableInPolyTime bits enc encBits := by
    have ht := frontierPattern_computableInPolyTime Pa.k 2 hw
      [fun x => bT Pa (a x), fun x => bT Pa (b x)] (by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with h | h
        · subst t
          exact unary_div' ha (const (NR Pa * NB Pa))
        · subst t
          exact unary_div' hb (const (NR Pa * NB Pa)))
    exact listToBits.comp ht
  let test (r c s d : ℕ) (x : X) :=
    decide (beqLoc Pa (fun i j => bitAt (bits x) (finProdFinEquiv (i, j))) r c s d)
  refine frontierBCodeTest_computableInPolyTime Pa ha
    (test := fun r c x => frontierBCodeTest Pa (b x) (fun s d => test r c s d x)) ?_
  intro r _ c _
  refine frontierBCodeTest_computableInPolyTime Pa hb (test := test r c) ?_
  intro s _ d _
  exact boundedWordTable_computableInPolyTime encBool (width * width) false
    (fun bs => decide (beqLoc Pa (fun i j => bitAt bs (finProdFinEquiv (i, j))) r c s d))
    hbits (fun _ => by simp [bits, frontierPattern, width])

theorem frontierBeqB_encode (Pa : Params) (I : BundledThreeLin) (a b : ℕ)
    (ha : bC Pa a < NB Pa) (hb : bC Pa b < NB Pa) :
    frontierBeqB Pa I.encode a b = beqB Pa I a b := by
  have hr (v : ℕ) : bR Pa v < NR Pa := Nat.mod_lt _ (by unfold NR; positivity)
  have hp : (fun i j => bitAt (frontierPattern Pa.k 2 I.encode [bT Pa a, bT Pa b])
      (finProdFinEquiv (i, j))) = pat I Pa.k [bT Pa a, bT Pa b] 2 := by
    funext i j
    exact frontierPattern_read_encode I Pa.k 2 _ i j
  simp only [frontierBeqB, frontierBCodeTest, beqB, hr, ha, hb, decide_true, Bool.true_and]
  rw [hp]

theorem frontierTupleCount_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (k : ℕ)
    {w : X → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => weightedWireSize 1 (w x) ^ k) enc encUnary := by
  induction k with
  | zero => exact const 1
  | succ k ih =>
    simpa only [pow_succ, Function.comp_apply] using
      unary_mul' ih ((weightedWireSize_computableInPolyTime 1).comp hw)

def frontierRepA (Pa : Params) (w : List Bool) (a : ℕ) : ℕ :=
  ffind (weightedWireSize 1 w ^ Pa.k * NA Pa) fun b =>
    frontierValidA Pa w b && frontierFoldA Pa w b a

def frontierRepB (Pa : Params) (w : List Bool) (b : ℕ) : ℕ :=
  ffind (weightedWireSize 1 w ^ Pa.k * NR Pa * NB Pa) fun a =>
    frontierValidB Pa w a && frontierBeqB Pa w a b

theorem frontierRepA_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (Pa : Params)
    {w : X → List Bool} {a : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => frontierRepA Pa (w x) (a x)) enc encUnary := by
  have hx := fst enc encUnary
  have hi := snd enc encUnary
  exact ffind_computableInPolyTime
    (unary_mul' (frontierTupleCount_computableInPolyTime Pa.k hw) (const (NA Pa)))
    (bool_and' (frontierValidA_computableInPolyTime Pa (hw.comp hx) hi)
      (frontierFoldA_computableInPolyTime Pa (hw.comp hx) hi (ha.comp hx)))

theorem frontierRepB_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (Pa : Params)
    {w : X → List Bool} {b : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => frontierRepB Pa (w x) (b x)) enc encUnary := by
  have hx := fst enc encUnary
  have hi := snd enc encUnary
  have hn := unary_mul' (unary_mul' (frontierTupleCount_computableInPolyTime Pa.k hw)
    (const (NR Pa))) (const (NB Pa))
  exact ffind_computableInPolyTime hn
    (bool_and' (frontierValidB_computableInPolyTime Pa (hw.comp hx) hi)
      (frontierBeqB_computableInPolyTime Pa (hw.comp hx) hi (hb.comp hx)))

theorem frontierRepA_encode (Pa : Params) (I : BundledThreeLin) (a : ℕ) :
    frontierRepA Pa I.encode a = repA Pa I a := by
  simp only [frontierRepA, repA, nAS, NT, threeLinWireSize_m, frontierValidA_encode]
  congr 1
  funext b
  cases h : validA Pa I b with
  | false => rfl
  | true =>
    have hb : aC Pa b < NA Pa := by
      simp only [validA, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2.1
    rw [frontierFoldA_encode Pa I b a hb (Nat.mod_lt _ (Nat.zero_lt_of_lt hb))]

theorem frontierRepB_encode (Pa : Params) (I : BundledThreeLin) (b : ℕ) :
    frontierRepB Pa I.encode b = repB Pa I b := by
  simp only [frontierRepB, repB, nBS, NT, threeLinWireSize_m, frontierValidB_encode]
  congr 1
  funext a
  cases h : validB Pa I a with
  | false => rfl
  | true =>
    have ha : bC Pa a < NB Pa := by
      simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2.1
    rw [frontierBeqB_encode Pa I a b ha (Nat.mod_lt _ (Nat.zero_lt_of_lt ha))]

theorem countBelow_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {n : X → ℕ} {p : X → ℕ → Bool} (hn : ComputableInPolyTime n enc encUnary)
    (hp : ComputableInPolyTime (fun y : X × ℕ => p y.1 y.2) (encPair enc encUnary) encBool) :
    ComputableInPolyTime (fun x => countBelow (n x) (p x)) enc encUnary :=
  (length_list encUnary).comp (filterWithInput (range.comp hn) hp)

def frontierIsFirstA (Pa : Params) (w : List Bool) (a : ℕ) : Bool :=
  frontierValidA Pa w a && decide (frontierRepA Pa w a = a)

def frontierIsFirstB (Pa : Params) (w : List Bool) (b : ℕ) : Bool :=
  frontierValidB Pa w b && decide (frontierRepB Pa w b = b)

theorem frontierCountA_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (Pa : Params) {w : X → List Bool} {n : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => countBelow (n x) (frontierIsFirstA Pa (w x))) enc encUnary := by
  have hW := hw.comp (fst enc encUnary)
  have hi := snd enc encUnary
  exact countBelow_computableInPolyTime hn (bool_and'
    (frontierValidA_computableInPolyTime Pa hW hi)
    (unary_eq' (frontierRepA_computableInPolyTime Pa hW hi) hi))

theorem frontierCountB_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (Pa : Params) {w : X → List Bool} {n : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => countBelow (n x) (frontierIsFirstB Pa (w x))) enc encUnary := by
  have hW := hw.comp (fst enc encUnary)
  have hi := snd enc encUnary
  exact countBelow_computableInPolyTime hn (bool_and'
    (frontierValidB_computableInPolyTime Pa hW hi)
    (unary_eq' (frontierRepB_computableInPolyTime Pa hW hi) hi))

theorem frontierIsFirstA_encode (Pa : Params) (I : BundledThreeLin) :
    frontierIsFirstA Pa I.encode = isFirstA Pa I := by
  funext a
  simp only [frontierIsFirstA, isFirstA, frontierValidA_encode, frontierRepA_encode]

theorem frontierIsFirstB_encode (Pa : Params) (I : BundledThreeLin) :
    frontierIsFirstB Pa I.encode = isFirstB Pa I := by
  funext b
  simp only [frontierIsFirstB, isFirstB, frontierValidB_encode, frontierRepB_encode]

def frontierClsA (Pa : Params) (w : List Bool) (a : ℕ) : ℕ :=
  countBelow (frontierRepA Pa w a) (frontierIsFirstA Pa w)

def frontierClsB (Pa : Params) (w : List Bool) (b : ℕ) : ℕ :=
  countBelow (frontierRepB Pa w b) (frontierIsFirstB Pa w)

theorem frontierClsA_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (Pa : Params) {w : X → List Bool} {a : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => frontierClsA Pa (w x) (a x)) enc encUnary :=
  frontierCountA_computableInPolyTime Pa hw (frontierRepA_computableInPolyTime Pa hw ha)

theorem frontierClsB_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (Pa : Params) {w : X → List Bool} {b : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => frontierClsB Pa (w x) (b x)) enc encUnary :=
  frontierCountB_computableInPolyTime Pa hw (frontierRepB_computableInPolyTime Pa hw hb)

theorem frontierClsA_encode (Pa : Params) (I : BundledThreeLin) (a : ℕ) :
    frontierClsA Pa I.encode a = clsA Pa I a := by
  simp only [frontierClsA, clsA, frontierRepA_encode, frontierIsFirstA_encode]

theorem frontierClsB_encode (Pa : Params) (I : BundledThreeLin) (b : ℕ) :
    frontierClsB Pa I.encode b = clsB Pa I b := by
  simp only [frontierClsB, clsB, frontierRepB_encode, frontierIsFirstB_encode]

def frontierNumA (Pa : Params) (w : List Bool) : ℕ :=
  countBelow (weightedWireSize 1 w ^ Pa.k * NA Pa) (frontierIsFirstA Pa w)

def frontierNumB (Pa : Params) (w : List Bool) : ℕ :=
  countBelow (weightedWireSize 1 w ^ Pa.k * NR Pa * NB Pa) (frontierIsFirstB Pa w)

theorem frontierNumA_computableInPolyTime (Pa : Params) :
    ComputableInPolyTime (frontierNumA Pa) encBits encUnary :=
  frontierCountA_computableInPolyTime Pa id'
    (unary_mul' (frontierTupleCount_computableInPolyTime Pa.k id') (const (NA Pa)))

theorem frontierNumB_computableInPolyTime (Pa : Params) :
    ComputableInPolyTime (frontierNumB Pa) encBits encUnary :=
  frontierCountB_computableInPolyTime Pa id'
    (unary_mul' (unary_mul' (frontierTupleCount_computableInPolyTime Pa.k id')
      (const (NR Pa))) (const (NB Pa)))

theorem frontierNumA_encode (Pa : Params) (I : BundledThreeLin) :
    frontierNumA Pa I.encode = numA Pa I := by
  simp only [frontierNumA, numA, nAS, NT, threeLinWireSize_m, frontierIsFirstA_encode]

theorem frontierNumB_encode (Pa : Params) (I : BundledThreeLin) :
    frontierNumB Pa I.encode = numB Pa I := by
  simp only [frontierNumB, numB, nBS, NT, threeLinWireSize_m, frontierIsFirstB_encode]

end

end Hardness.BhangaleKhot.Poly.FE
