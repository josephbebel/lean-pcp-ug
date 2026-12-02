import PCP.BGHSV05.EccStar.Program.FrontierCircuitLookup

/-! The local parts of a positive recursive level need no recursive node query. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit

abbrev LevelNodeLookup := RecursiveOutputLayout × ℕ → EccNodeArguments
abbrev LevelOutputLookup := RecursiveOutputLayout × ℕ → ℕ

def levelPairWidth (g : RecursiveOutputLayout) : ℕ := g.2.1 + g.1
def levelFinalWidth (g : RecursiveOutputLayout) : ℕ := g.2.1 + g.2.2.1
def levelInitialNodes (g : RecursiveOutputLayout) : ℕ := g.2.1 + g.2.2.2.1
def levelMiddleNodes (g : RecursiveOutputLayout) : ℕ := 2 * levelPairWidth g + g.2.2.2.2

def levelSplitOutput (width offset : RecursiveOutputLayout → ℕ)
    (out : LevelOutputLookup) (p : RecursiveOutputLayout × ℕ) : ℕ :=
  let parent := p.1.2.1
  if p.2 < parent then p.2
  else if p.2 < width p.1 then offset p.1 + out (p.1, p.2 - parent)
  else 0

/-- The first block retains the original inputs before the A check. -/
def levelInitialOutput (outA : LevelOutputLookup) : LevelOutputLookup :=
  levelSplitOutput levelPairWidth (fun g => g.2.1) outA

/-- The middle block retains the original inputs before the lower encoder outputs. -/
def levelMiddleOutput (outL : LevelOutputLookup) : LevelOutputLookup :=
  levelSplitOutput levelFinalWidth (fun g => 2 * levelPairWidth g) outL

/-- Each selector's wires point into the block after the retained parent inputs. -/
def levelSelectorOutput (width : RecursiveOutputLayout → ℕ) (p : RecursiveOutputLayout × ℕ) :
    ℕ :=
  if p.2 < width p.1 then p.1.2.1 + p.2 else 0

def recursiveLevelNodeLookup (addrA addrL addrC : LevelNodeLookup)
    (outA outL : LevelOutputLookup) : LevelNodeLookup :=
  let xA := parallelCircuitLookup (fun g : RecursiveOutputLayout => g.2.1)
    (wireArgs fun g => g.2.1) addrA
  let lower := composeCircuitLookup levelPairWidth (wireArgs levelPairWidth) addrL
    (levelSelectorOutput fun g => g.1)
  let xLower := parallelCircuitLookup levelPairWidth (wireArgs levelPairWidth) lower
  let final := composeCircuitLookup levelFinalWidth (wireArgs levelFinalWidth) addrC
    (levelSelectorOutput fun g => g.2.2.1)
  let keep := parallelCircuitLookup levelFinalWidth (wireArgs levelFinalWidth) final
  let inner := composeCircuitLookup levelMiddleNodes xLower keep (levelMiddleOutput outL)
  composeCircuitLookup levelInitialNodes xA inner (levelInitialOutput outA)

/-- The nonchild lookup is the same fixed sequence of circuit compositions with
no lower node access. Lower *output* addresses still resolve the selector wires. -/
def recursiveLevelLocalLookup (addrA addrC : LevelNodeLookup) (outA outL : LevelOutputLookup) :
    LevelNodeLookup :=
  recursiveLevelNodeLookup addrA (fun _ => (none, [])) addrC outA outL

abbrev LevelDescriptorLookup := RecursiveOutputLayout × ℕ → EccNodeDescriptor

def wireDescriptor (count : σ → ℕ) (p : σ × ℕ) : EccNodeDescriptor :=
  (if p.2 < count p.1 then 5 else 0, wireArgs count p)

theorem computableInPolyTime_wireDescriptor {σ : Type} {E : σ ↪ List Bool}
    {count : σ → ℕ} (hc : ComputableInPolyTime count E encNat) :
    ComputableInPolyTime (wireDescriptor count) (encPair E encNat) eccNodeDescriptorEncoding := by
  have hcount := hc.comp (ComputableInPolyTime.fst E encNat)
  have hlt := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd E encNat) hcount
  have htag := hlt.ite (ComputableInPolyTime.const (encOut := encNat) 5)
    (ComputableInPolyTime.const 0)
  refine (htag.prod (computableInPolyTime_wireArgs hc)).of_enc_eq (g := wireDescriptor count)
    fun p => ?_
  simp [wireDescriptor, Function.comp_apply]

def recursiveLevelDescriptorLookup (addrA addrL addrC : LevelDescriptorLookup)
    (outA outL : LevelOutputLookup) : LevelDescriptorLookup :=
  let xA := parallelDescriptorLookup (fun g : RecursiveOutputLayout => g.2.1)
    (wireDescriptor fun g => g.2.1) addrA
  let lower := composeDescriptorLookup levelPairWidth (wireDescriptor levelPairWidth) addrL
    (levelSelectorOutput fun g => g.1)
  let xLower := parallelDescriptorLookup levelPairWidth (wireDescriptor levelPairWidth) lower
  let final := composeDescriptorLookup levelFinalWidth (wireDescriptor levelFinalWidth) addrC
    (levelSelectorOutput fun g => g.2.2.1)
  let keep := parallelDescriptorLookup levelFinalWidth (wireDescriptor levelFinalWidth) final
  let inner := composeDescriptorLookup levelMiddleNodes xLower keep (levelMiddleOutput outL)
  composeDescriptorLookup levelInitialNodes xA inner (levelInitialOutput outA)

abbrev recursiveLevelLocalDescriptorLookup (addrA addrC : LevelDescriptorLookup)
    (outA outL : LevelOutputLookup) : LevelDescriptorLookup :=
  recursiveLevelDescriptorLookup addrA (fun _ => (0, none, [])) addrC outA outL

theorem recursiveLevelLocalDescriptorLookup_eq_of_nonchild
    (addrA addrL addrC : LevelDescriptorLookup) (outA outL : LevelOutputLookup)
    (g : RecursiveOutputLayout) (v : ℕ)
    (hn : ¬ (levelInitialNodes g + 2 * levelPairWidth g ≤ v ∧
      v < levelInitialNodes g + levelMiddleNodes g)) :
    recursiveLevelLocalDescriptorLookup addrA addrC outA outL (g, v) =
      recursiveLevelDescriptorLookup addrA addrL addrC outA outL (g, v) := by
  unfold recursiveLevelLocalDescriptorLookup recursiveLevelDescriptorLookup
  simp only [composeDescriptorLookup, parallelDescriptorLookup, circuitBlockLookup]
  split_ifs <;> try rfl
  exfalso
  simp only [levelMiddleNodes] at *
  omega

theorem recursiveLevelLocalLookup_eq_of_nonchild
    (addrA addrL addrC : LevelNodeLookup) (outA outL : LevelOutputLookup)
    (g : RecursiveOutputLayout) (v : ℕ)
    (hn : ¬ (levelInitialNodes g + 2 * levelPairWidth g ≤ v ∧
      v < levelInitialNodes g + levelMiddleNodes g)) :
    recursiveLevelLocalLookup addrA addrC outA outL (g, v) =
      recursiveLevelNodeLookup addrA addrL addrC outA outL (g, v) := by
  unfold recursiveLevelLocalLookup recursiveLevelNodeLookup
  simp only [composeCircuitLookup, parallelCircuitLookup]
  split_ifs <;> try rfl
  exfalso
  simp only [levelMiddleNodes] at *
  omega

theorem recursiveLevelNodeLookup_eq {m m' block : ℕ}
    (A : SharedBinaryEncoderCircuit m' m) (L : SharedBinaryEncoderCircuit m block)
    (C : SharedBinaryEncoderCircuit block m') (v : ℕ) :
    recursiveLevelNodeLookup (fun p => circuitNodeArguments A p.2)
      (fun p => circuitNodeArguments L p.2) (fun p => circuitNodeArguments C p.2)
      (fun p => (circuitOutputTable A).getD p.2 0) (fun p => (circuitOutputTable L).getD p.2 0)
      ((m, m', block, A.nNodes, L.nNodes), v) =
        circuitNodeArguments (recursiveStep A L C) v := by
  let g : RecursiveOutputLayout := (m, m', block, A.nNodes, L.nNodes)
  let P : SharedBinaryEncoderCircuit m' m' := wireCircuit id
  let xA := P.parallel A
  let B : SharedBinaryEncoderCircuit (m' + m) m := wireCircuit (Fin.natAdd m')
  let lower := B.compose L
  let Q : SharedBinaryEncoderCircuit (m' + m) m' := wireCircuit (Fin.castAdd m)
  let xLower := Q.parallel lower
  let H : SharedBinaryEncoderCircuit (m' + block) block := wireCircuit (Fin.natAdd m')
  let final := H.compose C
  let J : SharedBinaryEncoderCircuit (m' + block) (m' + block) := wireCircuit id
  let keep := J.parallel final
  have h₁ (i : ℕ) : levelInitialOutput (fun p => (circuitOutputTable A).getD p.2 0) (g, i) =
      (circuitOutputTable xA).getD i 0 := by
    unfold xA P
    rw [circuitOutputTable_getD_parallel, circuitOutputTable_getD_wire]
    by_cases hi : i < m'
    · simp [levelInitialOutput, levelSplitOutput, hi, g]
    · simp [levelInitialOutput, levelSplitOutput, hi, g, levelPairWidth]
  have h₂ (i : ℕ) : levelMiddleOutput (fun p => (circuitOutputTable L).getD p.2 0) (g, i) =
      (circuitOutputTable xLower).getD i 0 := by
    unfold xLower Q lower B
    rw [circuitOutputTable_getD_parallel, circuitOutputTable_getD_wire, circuitOutputTable_getD_compose]
    by_cases hi : i < m'
    · simp [levelMiddleOutput, levelSplitOutput, hi, g]
    · by_cases hb : i < m' + block
      · have h : i - m' < block := by omega
        simp [levelMiddleOutput, levelSplitOutput, hi, hb, h, g, levelFinalWidth, levelPairWidth,
          Nat.mul_add]
        omega
      · simp [levelMiddleOutput, levelSplitOutput, hi, hb, g, levelFinalWidth]
  unfold recursiveLevelNodeLookup
  change composeCircuitLookup _ _ _ _ (g, v) =
    circuitNodeArguments (xA.compose (xLower.compose keep)) v
  apply composeCircuitLookup_refines xA (xLower.compose keep) g rfl _ _ h₁
  · intro i
    apply parallelCircuitLookup_refines P A g rfl _ (fun _ => rfl)
    exact wireArgs_eq id _ g rfl
  · intro i
    apply composeCircuitLookup_refines xLower keep g _ _ _ h₂
    · change 2 * (m' + m) + L.nNodes = (m' + m) + (m' + m + L.nNodes)
      omega
    · intro j
      apply parallelCircuitLookup_refines Q lower g rfl
        (wireArgs_eq (Fin.castAdd m) _ g rfl) _ j
      intro w
      apply composeCircuitLookup_refines B L g rfl
        (wireArgs_eq (Fin.natAdd m') _ g rfl) (fun _ => rfl) _ w
      intro x
      unfold B
      rw [circuitOutputTable_getD_wire]
      by_cases hs : x < m <;> simp [g, levelSelectorOutput, hs]
    · intro j
      apply parallelCircuitLookup_refines J final g rfl (wireArgs_eq id _ g rfl) _ j
      intro w
      apply composeCircuitLookup_refines H C g rfl
        (wireArgs_eq (Fin.natAdd m') _ g rfl) (fun _ => rfl) _ w
      intro x
      unfold H
      rw [circuitOutputTable_getD_wire]
      by_cases hs : x < block <;> simp [g, levelSelectorOutput, hs]

theorem wireDescriptor_eq {σ : Type} {a b : ℕ} (f : Fin b → Fin a) (count : σ → ℕ)
    (s : σ) (h : count s = a) (v : ℕ) :
    wireDescriptor count (s, v) = circuitNodeDescriptor (wireCircuit f) v := by
  apply Prod.ext
  · by_cases hv : v < a
    · simp [wireDescriptor, h, hv, circuitNodeDescriptor, circuitNodeDescriptorAt,
        eccNodeTag, wireCircuit]
    · simp [wireDescriptor, h, hv, circuitNodeDescriptor]
  · rw [show (wireDescriptor count (s, v)).2 = wireArgs count (s, v) from rfl,
      wireArgs_eq f count s h]
    unfold circuitNodeArguments circuitNodeDescriptor
    split <;> rfl

theorem recursiveLevelDescriptorLookup_eq {m m' block : ℕ}
    (A : SharedBinaryEncoderCircuit m' m) (L : SharedBinaryEncoderCircuit m block)
    (C : SharedBinaryEncoderCircuit block m') (v : ℕ) :
    recursiveLevelDescriptorLookup (fun p => circuitNodeDescriptor A p.2)
      (fun p => circuitNodeDescriptor L p.2) (fun p => circuitNodeDescriptor C p.2)
      (fun p => (circuitOutputTable A).getD p.2 0) (fun p => (circuitOutputTable L).getD p.2 0)
      ((m, m', block, A.nNodes, L.nNodes), v) =
        circuitNodeDescriptor (recursiveStep A L C) v := by
  let g : RecursiveOutputLayout := (m, m', block, A.nNodes, L.nNodes)
  let P : SharedBinaryEncoderCircuit m' m' := wireCircuit id
  let xA := P.parallel A
  let B : SharedBinaryEncoderCircuit (m' + m) m := wireCircuit (Fin.natAdd m')
  let lower := B.compose L
  let Q : SharedBinaryEncoderCircuit (m' + m) m' := wireCircuit (Fin.castAdd m)
  let xLower := Q.parallel lower
  let H : SharedBinaryEncoderCircuit (m' + block) block := wireCircuit (Fin.natAdd m')
  let final := H.compose C
  let J : SharedBinaryEncoderCircuit (m' + block) (m' + block) := wireCircuit id
  let keep := J.parallel final
  have h₁ (i : ℕ) : levelInitialOutput (fun p => (circuitOutputTable A).getD p.2 0) (g, i) =
      (circuitOutputTable xA).getD i 0 := by
    unfold xA P
    rw [circuitOutputTable_getD_parallel, circuitOutputTable_getD_wire]
    by_cases hi : i < m'
    · simp [levelInitialOutput, levelSplitOutput, hi, g]
    · simp [levelInitialOutput, levelSplitOutput, hi, g, levelPairWidth]
  have h₂ (i : ℕ) : levelMiddleOutput (fun p => (circuitOutputTable L).getD p.2 0) (g, i) =
      (circuitOutputTable xLower).getD i 0 := by
    unfold xLower Q lower B
    rw [circuitOutputTable_getD_parallel, circuitOutputTable_getD_wire, circuitOutputTable_getD_compose]
    by_cases hi : i < m'
    · simp [levelMiddleOutput, levelSplitOutput, hi, g]
    · by_cases hb : i < m' + block
      · have h : i - m' < block := by omega
        simp [levelMiddleOutput, levelSplitOutput, hi, hb, h, g, levelFinalWidth, levelPairWidth,
          Nat.mul_add]
        omega
      · simp [levelMiddleOutput, levelSplitOutput, hi, hb, g, levelFinalWidth]
  unfold recursiveLevelDescriptorLookup
  change composeDescriptorLookup _ _ _ _ (g, v) =
    circuitNodeDescriptor (xA.compose (xLower.compose keep)) v
  apply composeDescriptorLookup_refines xA (xLower.compose keep) g rfl _ _ h₁
  · intro i
    apply parallelDescriptorLookup_refines P A g rfl _ (fun _ => rfl)
    exact wireDescriptor_eq id _ g rfl
  · intro i
    apply composeDescriptorLookup_refines xLower keep g _ _ _ h₂
    · change 2 * (m' + m) + L.nNodes = (m' + m) + (m' + m + L.nNodes)
      omega
    · intro j
      apply parallelDescriptorLookup_refines Q lower g rfl
        (wireDescriptor_eq (Fin.castAdd m) _ g rfl) _ j
      intro w
      apply composeDescriptorLookup_refines B L g rfl
        (wireDescriptor_eq (Fin.natAdd m') _ g rfl) (fun _ => rfl) _ w
      intro x
      unfold B
      rw [circuitOutputTable_getD_wire]
      by_cases hs : x < m <;> simp [g, levelSelectorOutput, hs]
    · intro j
      apply parallelDescriptorLookup_refines J final g rfl (wireDescriptor_eq id _ g rfl) _ j
      intro w
      apply composeDescriptorLookup_refines H C g rfl
        (wireDescriptor_eq (Fin.natAdd m') _ g rfl) (fun _ => rfl) _ w
      intro x
      unfold H
      rw [circuitOutputTable_getD_wire]
      by_cases hs : x < block <;> simp [g, levelSelectorOutput, hs]


theorem computableInPolyTime_levelSplitOutput {width offset : RecursiveOutputLayout → ℕ}
    {out : LevelOutputLookup}
    (hw : ComputableInPolyTime width recursiveOutputLayoutEncoding encNat)
    (hf : ComputableInPolyTime offset recursiveOutputLayoutEncoding encNat)
    (ho : ComputableInPolyTime out recursiveOutputInputEncoding encNat) :
    ComputableInPolyTime (levelSplitOutput width offset out) recursiveOutputInputEncoding encNat := by
  have hg := ComputableInPolyTime.fst recursiveOutputLayoutEncoding encNat
  have hi := ComputableInPolyTime.snd recursiveOutputLayoutEncoding encNat
  have hp := hg.snd'.fst'
  have h := ho.comp (hg.prod (ComputableInPolyTime.binary_sub' hi hp))
  open ComputableInPolyTime in
  have hs := (binary_lt' hi hp).ite hi
    ((binary_lt' hi (hw.comp hg)).ite (binary_add' (hf.comp hg) h) (const 0))
  exact hs.of_enc_eq (g := levelSplitOutput width offset out) fun p => by
    simp [levelSplitOutput, Function.comp_apply]

theorem computableInPolyTime_levelSelectorOutput {width : RecursiveOutputLayout → ℕ}
    (hw : ComputableInPolyTime width recursiveOutputLayoutEncoding encNat) :
    ComputableInPolyTime (levelSelectorOutput width) recursiveOutputInputEncoding encNat := by
  have hg := ComputableInPolyTime.fst recursiveOutputLayoutEncoding encNat
  have hi := ComputableInPolyTime.snd recursiveOutputLayoutEncoding encNat
  have hp := hg.snd'.fst'
  open ComputableInPolyTime in
  have hs := (binary_lt' hi (hw.comp hg)).ite (binary_add' hp hi) (const 0)
  exact hs.of_enc_eq (g := levelSelectorOutput width) fun p => by
    simp [levelSelectorOutput, Function.comp_apply]

theorem computableInPolyTime_recursiveLevelLocalLookup
    {addrA addrC : LevelNodeLookup} {outA outL : LevelOutputLookup}
    (ha : ComputableInPolyTime addrA recursiveOutputInputEncoding eccNodeArgumentsEncoding)
    (hc : ComputableInPolyTime addrC recursiveOutputInputEncoding eccNodeArgumentsEncoding)
    (hA : ComputableInPolyTime outA recursiveOutputInputEncoding encNat)
    (hL : ComputableInPolyTime outL recursiveOutputInputEncoding encNat) :
    ComputableInPolyTime (recursiveLevelLocalLookup addrA addrC outA outL)
      recursiveOutputInputEncoding eccNodeArgumentsEncoding := by
  let E := encPair encNat (encPair encNat (encPair encNat encNat))
  have hm := ComputableInPolyTime.fst encNat E
  have hr := ComputableInPolyTime.snd encNat E
  have hp := hr.fst'
  have hb := hr.snd'.fst'
  have haN := hr.snd'.snd'.fst'
  have hlN := hr.snd'.snd'.snd'
  have hpair : ComputableInPolyTime levelPairWidth recursiveOutputLayoutEncoding encNat :=
    ComputableInPolyTime.binary_add' hp hm
  have hfinal : ComputableInPolyTime levelFinalWidth recursiveOutputLayoutEncoding encNat :=
    ComputableInPolyTime.binary_add' hp hb
  have hinit : ComputableInPolyTime levelInitialNodes recursiveOutputLayoutEncoding encNat :=
    ComputableInPolyTime.binary_add' hp haN
  have hdouble := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hpair)
  have hmiddle : ComputableInPolyTime levelMiddleNodes recursiveOutputLayoutEncoding encNat :=
    ComputableInPolyTime.binary_add' hdouble hlN
  have hblank : ComputableInPolyTime (fun _ : RecursiveOutputLayout × ℕ =>
      ((none, []) : EccNodeArguments)) recursiveOutputInputEncoding eccNodeArgumentsEncoding :=
    ComputableInPolyTime.const _
  have hxA := computableInPolyTime_parallelCircuitLookup hp (computableInPolyTime_wireArgs hp) ha
  have hlower := computableInPolyTime_composeCircuitLookup hpair (computableInPolyTime_wireArgs hpair)
    hblank (computableInPolyTime_levelSelectorOutput hm)
  have hxLower := computableInPolyTime_parallelCircuitLookup hpair
    (computableInPolyTime_wireArgs hpair) hlower
  have hfinalArgs := computableInPolyTime_composeCircuitLookup hfinal
    (computableInPolyTime_wireArgs hfinal) hc (computableInPolyTime_levelSelectorOutput hb)
  have hkeep := computableInPolyTime_parallelCircuitLookup hfinal
    (computableInPolyTime_wireArgs hfinal) hfinalArgs
  have hinner := computableInPolyTime_composeCircuitLookup hmiddle hxLower hkeep
    (computableInPolyTime_levelSplitOutput hfinal hdouble hL)
  exact computableInPolyTime_composeCircuitLookup hinit hxA hinner
    (computableInPolyTime_levelSplitOutput hpair hp hA)

theorem computableInPolyTime_recursiveLevelLocalDescriptorLookup
    {addrA addrC : LevelDescriptorLookup} {outA outL : LevelOutputLookup}
    (ha : ComputableInPolyTime addrA recursiveOutputInputEncoding eccNodeDescriptorEncoding)
    (hc : ComputableInPolyTime addrC recursiveOutputInputEncoding eccNodeDescriptorEncoding)
    (hA : ComputableInPolyTime outA recursiveOutputInputEncoding encNat)
    (hL : ComputableInPolyTime outL recursiveOutputInputEncoding encNat) :
    ComputableInPolyTime (recursiveLevelLocalDescriptorLookup addrA addrC outA outL)
      recursiveOutputInputEncoding eccNodeDescriptorEncoding := by
  let E := encPair encNat (encPair encNat (encPair encNat encNat))
  have hm := ComputableInPolyTime.fst encNat E
  have hr := ComputableInPolyTime.snd encNat E
  have hp := hr.fst'
  have hb := hr.snd'.fst'
  have haN := hr.snd'.snd'.fst'
  have hlN := hr.snd'.snd'.snd'
  have hpair : ComputableInPolyTime levelPairWidth recursiveOutputLayoutEncoding encNat :=
    ComputableInPolyTime.binary_add' hp hm
  have hfinal : ComputableInPolyTime levelFinalWidth recursiveOutputLayoutEncoding encNat :=
    ComputableInPolyTime.binary_add' hp hb
  have hinit : ComputableInPolyTime levelInitialNodes recursiveOutputLayoutEncoding encNat :=
    ComputableInPolyTime.binary_add' hp haN
  have hdouble := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hpair)
  have hmiddle : ComputableInPolyTime levelMiddleNodes recursiveOutputLayoutEncoding encNat :=
    ComputableInPolyTime.binary_add' hdouble hlN
  have hblank : ComputableInPolyTime (fun _ : RecursiveOutputLayout × ℕ =>
      ((0, none, []) : EccNodeDescriptor)) recursiveOutputInputEncoding eccNodeDescriptorEncoding :=
    ComputableInPolyTime.const _
  have hxA := computableInPolyTime_parallelDescriptorLookup hp (computableInPolyTime_wireDescriptor hp) ha
  have hlower := computableInPolyTime_composeDescriptorLookup hpair (computableInPolyTime_wireDescriptor hpair)
    hblank (computableInPolyTime_levelSelectorOutput hm)
  have hxLower := computableInPolyTime_parallelDescriptorLookup hpair
    (computableInPolyTime_wireDescriptor hpair) hlower
  have hfinalArgs := computableInPolyTime_composeDescriptorLookup hfinal
    (computableInPolyTime_wireDescriptor hfinal) hc (computableInPolyTime_levelSelectorOutput hb)
  have hkeep := computableInPolyTime_parallelDescriptorLookup hfinal
    (computableInPolyTime_wireDescriptor hfinal) hfinalArgs
  have hinner := computableInPolyTime_composeDescriptorLookup hmiddle hxLower hkeep
    (computableInPolyTime_levelSplitOutput hfinal hdouble hL)
  exact computableInPolyTime_composeDescriptorLookup hinit hxA hinner
    (computableInPolyTime_levelSplitOutput hpair hp hA)


theorem recursiveLevelNodeLookup_congrAt (g : RecursiveOutputLayout)
    {addrA addrA' addrL addrL' addrC addrC' : LevelNodeLookup}
    {outA outA' outL outL' : LevelOutputLookup}
    (hA : ∀ i, addrA (g, i) = addrA' (g, i))
    (hL : ∀ i, addrL (g, i) = addrL' (g, i))
    (hC : ∀ i, addrC (g, i) = addrC' (g, i))
    (hf : ∀ i, outA (g, i) = outA' (g, i))
    (hg : ∀ i, outL (g, i) = outL' (g, i)) (v : ℕ) :
    recursiveLevelNodeLookup addrA addrL addrC outA outL (g, v) =
      recursiveLevelNodeLookup addrA' addrL' addrC' outA' outL' (g, v) := by
  unfold recursiveLevelNodeLookup
  simp only [composeCircuitLookup, parallelCircuitLookup, redirectNodeArguments]
  simp only [hA, hL, hC, levelInitialOutput, levelMiddleOutput, levelSplitOutput, hf, hg]

theorem recursiveLevelLocalLookup_refines {m m' block : ℕ}
    (A : SharedBinaryEncoderCircuit m' m) (L : SharedBinaryEncoderCircuit m block)
    (C : SharedBinaryEncoderCircuit block m')
    (addrA addrC : LevelNodeLookup) (outA outL : LevelOutputLookup) (v : ℕ)
    (hA : ∀ i, addrA ((m, m', block, A.nNodes, L.nNodes), i) = circuitNodeArguments A i)
    (hC : ∀ i, addrC ((m, m', block, A.nNodes, L.nNodes), i) = circuitNodeArguments C i)
    (hf : ∀ i, outA ((m, m', block, A.nNodes, L.nNodes), i) = (circuitOutputTable A).getD i 0)
    (hg : ∀ i, outL ((m, m', block, A.nNodes, L.nNodes), i) = (circuitOutputTable L).getD i 0)
    (hn : ¬ (recursiveChildOffset (m, m', A.nNodes) ≤ v ∧
      v < recursiveChildOffset (m, m', A.nNodes) + L.nNodes)) :
    recursiveLevelLocalLookup addrA addrC outA outL ((m, m', block, A.nNodes, L.nNodes), v) =
      circuitNodeArguments (recursiveStep A L C) v := by
  let g : RecursiveOutputLayout := (m, m', block, A.nNodes, L.nNodes)
  have h : ¬ (levelInitialNodes g + 2 * levelPairWidth g ≤ v ∧
      v < levelInitialNodes g + levelMiddleNodes g) := by
    simp only [g, levelInitialNodes, levelPairWidth, levelMiddleNodes, recursiveChildOffset] at hn ⊢
    omega
  rw [recursiveLevelLocalLookup_eq_of_nonchild addrA (fun p => circuitNodeArguments L p.2)
    addrC outA outL g v h]
  exact (recursiveLevelNodeLookup_congrAt g hA (fun _ => rfl) hC hf hg v).trans
    (recursiveLevelNodeLookup_eq A L C v)

theorem recursiveLevelDescriptorLookup_congrAt (g : RecursiveOutputLayout)
    {addrA addrA' addrL addrL' addrC addrC' : LevelDescriptorLookup}
    {outA outA' outL outL' : LevelOutputLookup}
    (hA : ∀ i, addrA (g, i) = addrA' (g, i))
    (hL : ∀ i, addrL (g, i) = addrL' (g, i))
    (hC : ∀ i, addrC (g, i) = addrC' (g, i))
    (hf : ∀ i, outA (g, i) = outA' (g, i))
    (hg : ∀ i, outL (g, i) = outL' (g, i)) (v : ℕ) :
    recursiveLevelDescriptorLookup addrA addrL addrC outA outL (g, v) =
      recursiveLevelDescriptorLookup addrA' addrL' addrC' outA' outL' (g, v) := by
  unfold recursiveLevelDescriptorLookup
  simp only [composeDescriptorLookup, parallelDescriptorLookup, circuitBlockLookup, redirectNodeDescriptor, redirectNodeArguments]
  simp only [hA, hL, hC, levelInitialOutput, levelMiddleOutput, levelSplitOutput, hf, hg]

theorem recursiveLevelLocalDescriptorLookup_refines {m m' block : ℕ}
    (A : SharedBinaryEncoderCircuit m' m) (L : SharedBinaryEncoderCircuit m block)
    (C : SharedBinaryEncoderCircuit block m')
    (addrA addrC : LevelDescriptorLookup) (outA outL : LevelOutputLookup) (v : ℕ)
    (hA : ∀ i, addrA ((m, m', block, A.nNodes, L.nNodes), i) = circuitNodeDescriptor A i)
    (hC : ∀ i, addrC ((m, m', block, A.nNodes, L.nNodes), i) = circuitNodeDescriptor C i)
    (hf : ∀ i, outA ((m, m', block, A.nNodes, L.nNodes), i) = (circuitOutputTable A).getD i 0)
    (hg : ∀ i, outL ((m, m', block, A.nNodes, L.nNodes), i) = (circuitOutputTable L).getD i 0)
    (hn : ¬ (recursiveChildOffset (m, m', A.nNodes) ≤ v ∧
      v < recursiveChildOffset (m, m', A.nNodes) + L.nNodes)) :
    recursiveLevelLocalDescriptorLookup addrA addrC outA outL ((m, m', block, A.nNodes, L.nNodes), v) =
      circuitNodeDescriptor (recursiveStep A L C) v := by
  let g : RecursiveOutputLayout := (m, m', block, A.nNodes, L.nNodes)
  have h : ¬ (levelInitialNodes g + 2 * levelPairWidth g ≤ v ∧
      v < levelInitialNodes g + levelMiddleNodes g) := by
    simp only [g, levelInitialNodes, levelPairWidth, levelMiddleNodes, recursiveChildOffset] at hn ⊢
    omega
  rw [recursiveLevelLocalDescriptorLookup_eq_of_nonchild addrA (fun p => circuitNodeDescriptor L p.2)
    addrC outA outL g v h]
  exact (recursiveLevelDescriptorLookup_congrAt g hA (fun _ => rfl) hC hf hg v).trans
    (recursiveLevelDescriptorLookup_eq A L C v)

end PCP.BGHSV05
