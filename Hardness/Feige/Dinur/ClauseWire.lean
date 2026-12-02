import Hardness.Feige.Dinur.Chain
import Hardness.Feige.Theorem211.Codec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-! The six-field wire representation of clause lists. -/

namespace Hardness.Feige.DinurCNF.W

open Turing.MultiTapeTM ComputableInPolyTime

/-! ## Fields and clauses as strings -/

/-- A number as a unary field. -/
def fieldStr (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- A sign as a field. -/
def signStr (b : Bool) : List Bool := (if b then [true] else []) ++ [false]

/-- A literal as two fields. -/
def litStr (l : ℕ × Bool) : List Bool := fieldStr l.1 ++ signStr l.2

/-- A clause as six fields. -/
def clStr (c : Cl) : List Bool := litStr (c 0) ++ litStr (c 1) ++ litStr (c 2)

/-! ## The innermost loop: one chain clause -/

theorem fieldsB_eq (ψ : CNFB) (k : Fin ψ.numClauses) (r : Fin 6) :
    fieldsB ψ ⟨6 * k.val + r.val, by have := k.isLt; have := r.isLt; omega⟩ =
      if r.val % 2 = 0 then ψ.var k ⟨r.val / 2, by omega⟩
      else (ψ.sign k ⟨r.val / 2, by omega⟩).toNat := by
  have hk : (⟨(6 * k.val + r.val) / 6, by have := k.isLt; have := r.isLt; omega⟩ :
      Fin ψ.numClauses) = k :=
    Fin.ext (by show (6 * k.val + r.val) / 6 = k.val; have := r.isLt; omega)
  have hi : (⟨((6 * k.val + r.val) % 6) / 2, by omega⟩ : Fin 3) = ⟨r.val / 2, by omega⟩ :=
    Fin.ext (by show ((6 * k.val + r.val) % 6) / 2 = r.val / 2; have := r.isLt; omega)
  have h2 : (6 * k.val + r.val) % 2 = r.val % 2 := by omega
  simp only [fieldsB, hk, hi, h2]
  split_ifs with h h'
  · rfl
  · simp [h']
  · simp at h'; simp [h']

/-- The six numbers of a clause of a formula, in the order of the codec. -/
def clNumsOf (ψ : CNFB) (k : Fin ψ.numClauses) : List ℕ :=
  [ψ.var k 0, (ψ.sign k 0).toNat, ψ.var k 1, (ψ.sign k 1).toNat, ψ.var k 2,
    (ψ.sign k 2).toNat]

/-- The six numbers of a clause, in the order of the codec: variable and sign of each literal. -/
def clNums (c : Cl) : List ℕ :=
  [(c 0).1, (c 0).2.toNat, (c 1).1, (c 1).2.toNat, (c 2).1, (c 2).2.toNat]

theorem clStr_eq (c : Cl) : clStr c = encodeRuns (clNums c) := by
  have sg : ∀ b : Bool, (if b then [true] else ([] : List Bool)) =
      List.replicate b.toNat true := by
    intro b; cases b <;> rfl
  simp only [clStr, litStr, fieldStr, signStr, clNums, encodeRuns, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, sg, List.append_assoc]

theorem encodeRuns_flatten (LL : List (List ℕ)) :
    encodeRuns LL.flatten = (LL.map encodeRuns).flatten := by
  induction LL with
  | nil => rfl
  | cons a LL ih =>
    rw [List.flatten_cons, List.map_cons, List.flatten_cons, ← ih]
    exact List.flatMap_append

theorem encodeB_eq_flatMap (ψ : CNFB) :
    encodeB ψ = (List.finRange ψ.numClauses).flatMap fun k => encodeRuns (clNumsOf ψ k) := by
  unfold encodeB
  rw [List.ofFn_mul']
  have h : ∀ k : Fin ψ.numClauses,
      (List.ofFn fun j : Fin 6 => fieldsB ψ
        ⟨6 * k + j, by have := k.isLt; have := j.isLt; omega⟩) = clNumsOf ψ k := by
    intro k
    apply List.ext_getElem
    · simp [clNumsOf]
    · intro j h1 h2
      simp only [List.length_ofFn] at h1
      simp only [List.getElem_ofFn]
      refine (fieldsB_eq ψ k ⟨j, h1⟩).trans ?_
      interval_cases j <;> simp [clNumsOf] <;> rfl
  simp only [h]
  rw [encodeRuns_flatten, List.ofFn_eq_map, List.map_map]
  rfl

/-- The codec `encodeB` of the formula with clause list `L` is `L.flatMap clStr`. -/
theorem encodeB_ofList (L : List Cl) : encodeB (ofList L) = L.flatMap clStr := by
  rw [encodeB_eq_flatMap]
  have hL : (List.finRange L.length).map L.get = L := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  conv_rhs => rw [← hL]
  rw [List.flatMap_map]
  exact List.flatMap_congr fun k _ => (clStr_eq (L.get k)).symm

/-- Fixed-order Frontier encoding of a three-literal clause. -/
def clauseEncoding : Cl ↪ List Bool :=
  encFinFn 3 (encPair encUnary encBool)

theorem clStr_computableInPolyTime : ComputableInPolyTime clStr clauseEncoding encBits := by
  let encLit := encPair encUnary encBool
  have hfield : ComputableInPolyTime fieldStr encUnary encBits :=
    bitsAppend (bitsReplicate true) (const [false])
  have hsign : ComputableInPolyTime signStr encBool encBits :=
    of_finite _
  have hlit : ComputableInPolyTime litStr encLit encBits :=
    bitsAppend (hfield.comp (fst encUnary encBool)) (hsign.comp (snd encUnary encBool))
  have hslot (i : Fin 3) : ComputableInPolyTime (fun c : Cl => litStr (c i)) clauseEncoding encBits :=
    hlit.comp (finFn_apply encLit i)
  exact bitsAppend (bitsAppend (hslot 0) (hslot 1)) (hslot 2)

/-- Serialize the whole clause list in the exact format of the bounded-occurrence CNF reader. -/
theorem ofList_computableInPolyTime :
    ComputableInPolyTime ofList (encList clauseEncoding) cnfBEncoding := by
  have h := flatMapToBitsWithInput (f := fun _ c => clStr c) id'
    (clStr_computableInPolyTime.comp (snd (encList clauseEncoding) clauseEncoding))
  exact h.of_enc_eq encodeB_ofList

/-- A fixed three-literal clause is written by projecting each of the three computed literals. -/
theorem mk3_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {a b c : α → ℕ × Bool}
    (ha : ComputableInPolyTime a enc (encPair encUnary encBool))
    (hb : ComputableInPolyTime b enc (encPair encUnary encBool))
    (hc : ComputableInPolyTime c enc (encPair encUnary encBool)) :
    ComputableInPolyTime (fun x => Cl.mk3 (a x) (b x) (c x)) enc clauseEncoding := by
  apply finFn
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

/-- Evaluate a chain clause using its literal and auxiliary-variable queries. -/
theorem chainClause_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {lit : α → ℕ → ℕ × Bool} {aux : α → ℕ → ℕ} (M : ℕ)
    (hlit : ComputableInPolyTime (fun p : α × ℕ => lit p.1 p.2)
      (encPair enc encUnary) (encPair encUnary encBool))
    (haux : ComputableInPolyTime (fun p : α × ℕ => aux p.1 p.2)
      (encPair enc encUnary) encUnary) :
    ComputableInPolyTime (fun p : α × ℕ => chainClause (lit p.1) (aux p.1) M p.2)
      (encPair enc encUnary) clauseEncoding := by
  have hx := fst enc encUnary
  have hs := snd enc encUnary
  have hleft := ite_decide (unary_eq' hs (const 0))
    (hlit.comp (hx.prod (const 0)))
    ((haux.comp (hx.prod (unary_sub' hs (const 1)))).prod (const false))
  have hmiddle := hlit.comp (hx.prod (unary_add' hs (const 1)))
  have hright := ite_decide (unary_eq' hs (const (M - 3)))
    (hlit.comp (hx.prod (const (M - 1)))) (haux.prod (const true))
  exact mk3_computableInPolyTime hleft hmiddle hright

/-- Emit the chain for a rejected label pair and the empty list for an accepted pair. -/
theorem rejectedPairClauses_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {lit : α → ℕ → ℕ × Bool} {aux : α → ℕ → ℕ} {reject : α → Bool} (M : ℕ)
    (hlit : ComputableInPolyTime (fun p : α × ℕ => lit p.1 p.2)
      (encPair enc encUnary) (encPair encUnary encBool))
    (haux : ComputableInPolyTime (fun p : α × ℕ => aux p.1 p.2)
      (encPair enc encUnary) encUnary)
    (hreject : ComputableInPolyTime reject enc encBool) :
    ComputableInPolyTime (fun x => if reject x then
      (List.range (M - 2)).map (chainClause (lit x) (aux x) M) else [])
      enc (encList clauseEncoding) := by
  have hchain := mapWithInput (f := fun x s => chainClause (lit x) (aux x) M s)
    (const (List.range (M - 2))) (chainClause_computableInPolyTime M hlit haux)
  exact ite' hreject hchain (const [])

end Hardness.Feige.DinurCNF.W
