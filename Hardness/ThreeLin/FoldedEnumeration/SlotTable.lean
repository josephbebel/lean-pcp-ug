import Hardness.ThreeLin.FoldedEnumeration.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

/-!
# Slot digits for the folded Håstad writer

The input is a unary vertex count followed by a list of edges with
unary endpoints and a finite Boolean relation table. A slot contributes
one digit to each of the three Horner accumulators. The finite part of
that calculation depends on the relation, loop flag and slot parity.
-/

namespace Hardness.ThreeLin.FoldedEnumeration

open Cslib.PCP Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

noncomputable section

local notation "𝔸" => SelectedAlphabet

abbrev RelationTable := 𝔸 → 𝔸 → Bool
abbrev EdgeRow := ℕ × ℕ × RelationTable
abbrev GraphTable := ℕ × List EdgeRow

def encEdgeRow : EdgeRow ↪ List Bool :=
  encPair encUnary (encPair encUnary (encFinite RelationTable))

def encGraphTable : GraphTable ↪ List Bool := encPair encUnary (encList encEdgeRow)

def encState : St ↪ List Bool := encPair encUnary (encPair encUnary encUnary)

open Classical in
/-- Tabulate a finite constraint graph in edge order. -/
def graphTable {vertices edges : ℕ}
    (G : ConstraintGraph (Fin vertices) (Fin edges) 𝔸) : GraphTable :=
  (vertices, List.ofFn fun e => ((G.src e).val, (G.dst e).val, fun x y => decide (G.rel e x y)))

def defaultEdgeRow : EdgeRow := (0, 0, fun _ _ => false)

open Classical in
/-- The finite part of the slot calculation. The two bits select the destination
and the edge copy, and the natural number indexes the projection. -/
def slotTemplate (key : RelationTable × Bool × Bool) : Bool × Bool × ℕ :=
  let rel := fun x y => key.1 x y = true
  let isLoop := key.2.1
  let second := key.2.2
  let live := decide (LiveT rel isLoop)
  (second && live, second && !live, pIdx fun xy =>
    if live then
      if second && !isLoop then (repT rel isLoop xy).2 else (repT rel isLoop xy).1
    else if second then c1 else c0)

/-- The three digits contributed by a numbered slot. -/
def slotDigits (T : GraphTable) (i : ℕ) : St :=
  if i = 0 then (0, 0, pIdx (fun _ => c0))
  else
    let e := (i - 1) / 2
    let row := T.2.getD e defaultEdgeRow
    let rule := slotTemplate (row.2.2, decide (row.1 = row.2.1), decide ((i - 1) % 2 = 1))
    ((if rule.1 then row.2.1 else row.1) + 1, 1 + 2 * e + rule.2.1.toNat, rule.2.2)

/-- Take a Horner step in each coordinate. -/
def tableStep (T : GraphTable) (st : St) (i : ℕ) : St :=
  let digits := slotDigits T i
  (st.1 * (T.1 + 1) + digits.1,
    st.2.1 * (2 * T.2.length + 1) + digits.2.1, st.2.2 * Cp + digits.2.2)

theorem slotDigits_graphTable {vertices edges : ℕ}
    (G : ConstraintGraph (Fin vertices) (Fin edges) 𝔸) (i : ℕ) (hi : i < 2 * edges + 1) :
    slotDigits (graphTable G) i =
      let q := GraphGame.slotQ G (slotOfNat G i)
      (xNat G q.1, yNat G q.2, pIdx (GraphGame.proj G (data G) q.1 q.2)) := by
  classical
  by_cases hzero : i = 0
  · subst i
    simp only [slotDigits, ite_true, slotOfNat, GraphGame.slotQ, xNat, yNat]
    rfl
  let e : Fin edges := ⟨(i - 1) / 2, by omega⟩
  let second := decide ((i - 1) % 2 = 1)
  have hslot : slotOfNat G i = some (e, second) := by
    simp [slotOfNat, hzero, e, second, e.isLt]
  have hrow : (graphTable G).2.getD ((i - 1) / 2) defaultEdgeRow =
      ((G.src e).val, (G.dst e).val, fun x y => decide (G.rel e x y)) := by
    rw [List.getD_eq_getElem]
    · simp [graphTable, e]
    · simp only [graphTable, List.length_ofFn]
      exact e.isLt
  have hrel : (fun x y => decide (G.rel e x y) = true) = G.rel e := by
    funext x y
    simp
  have hloop : decide ((G.src e).val = (G.dst e).val) =
      decide (G.src e = G.dst e) := by simp [Fin.ext_iff]
  have hlive : LiveT (G.rel e) (decide (G.src e = G.dst e)) ↔ GraphGame.Live G e :=
    (live_iff G e).symm
  simp only [slotDigits, ite_eq_right hzero, hslot, hrow, slotTemplate, hrel, hloop, hlive]
  cases hsecond : second <;>
    by_cases hLive : GraphGame.Live G e <;> by_cases hLoop : G.src e = G.dst e <;>
    simp [GraphGame.slotQ, hLive, hLoop, hsecond, xNat, yNat, e, second]
  all_goals
    congr 1
    funext xy
    simp only [e] at hLive hLoop
    simp [GraphGame.proj, data, hLive, hLoop, Ne.symm]

theorem tableStep_graphTable {vertices edges : ℕ}
    (G : ConstraintGraph (Fin vertices) (Fin edges) 𝔸) (st : St)
    (i : ℕ) (hi : i < 2 * edges + 1) :
    tableStep (graphTable G) st i = stepSl G st (slotOfNat G i) := by
  rw [tableStep, slotDigits_graphTable G i hi]
  simp only [stepSl, graphTable, List.length_ofFn]

theorem slotDigits_computableInPolyTime :
    ComputableInPolyTime (fun p : GraphTable × ℕ => slotDigits p.1 p.2)
      (encPair encGraphTable encUnary) encState := by
  let encRule := encPair encBool (encPair encBool encUnary)
  let encRel := encFinite RelationTable
  let encKey := encPair encRel (encPair encBool encBool)
  have htable := fst encGraphTable encUnary
  have hi := snd encGraphTable encUnary
  have hrows := (snd encUnary (encList encEdgeRow)).comp htable
  have hprev := unary_sub' hi (const 1)
  have he := unary_div' hprev (const 2)
  have hsecond := unary_beq' (unary_mod' hprev (const 2)) (const 1)
  have hrow := optionGetDWithInput (getElem? (encA := encEdgeRow) hrows he) (const defaultEdgeRow)
  have htail := (snd encUnary (encPair encUnary encRel)).comp hrow
  have hsrc := (fst encUnary (encPair encUnary encRel)).comp hrow
  have hdst := (fst encUnary encRel).comp htail
  have hrel := (snd encUnary encRel).comp htail
  have htemplate := (of_finite slotTemplate (encIn := encKey) (encOut := encRule)).comp
    (hrel.prod ((unary_beq' hsrc hdst).prod hsecond))
  have hrt := (snd encBool (encPair encBool encUnary)).comp htemplate
  have hleft := unary_add' (((fst encBool (encPair encBool encUnary)).comp htemplate).ite hdst hsrc)
    (const 1)
  have hright := unary_add' (unary_add' (const 1) (unary_mul' (const 2) he))
    (bool_toUnary.comp ((fst encBool encUnary).comp hrt))
  have h := (unary_beq' hi (const 0)).ite (const (0, 0, pIdx (fun _ => c0)))
    (hleft.prod (hright.prod ((snd encBool encUnary).comp hrt)))
  have hbeq (a b : ℕ) : (a == b) = decide (a = b) := by
    by_cases hab : a = b <;> simp [hab]
  refine h.of_enc_eq fun p => ?_
  simp only [slotDigits, Function.comp_def, decide_eq_true_eq, hbeq,
    List.getD_eq_getElem?_getD]
  rfl

theorem tableStep_computableInPolyTime :
    ComputableInPolyTime (fun p : (GraphTable × St) × ℕ => tableStep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraphTable encState) encUnary) encState := by
  have hargs := fst (encPair encGraphTable encState) encUnary
  have htable := hargs.fst'
  have hstate := hargs.snd'
  have htail := (snd encUnary (encPair encUnary encUnary)).comp hstate
  have hi := snd (encPair encGraphTable encState) encUnary
  have hdigits := slotDigits_computableInPolyTime.comp (htable.prod hi)
  have hdt := (snd encUnary (encPair encUnary encUnary)).comp hdigits
  have hV := unary_add' ((fst encUnary (encList encEdgeRow)).comp htable) (const 1)
  have hrows := (snd encUnary (encList encEdgeRow)).comp htable
  have hE := unary_add' (unary_mul' (const 2) ((length_list encEdgeRow).comp hrows)) (const 1)
  exact
    (unary_add' (unary_mul' ((fst encUnary (encPair encUnary encUnary)).comp hstate) hV)
      ((fst encUnary (encPair encUnary encUnary)).comp hdigits)).prod
    ((unary_add' (unary_mul' ((fst encUnary encUnary).comp htail) hE)
      ((fst encUnary encUnary).comp hdt)).prod
      (unary_add' (unary_mul' ((snd encUnary encUnary).comp htail) (const Cp))
        ((snd encUnary encUnary).comp hdt)))

end

end Hardness.ThreeLin.FoldedEnumeration
