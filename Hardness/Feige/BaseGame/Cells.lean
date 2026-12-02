import Hardness.Feige.BaseGame.Clauses
import Hardness.Feige.BaseGame.GapBridge

/-!
# Polynomial-time cell tests for Feige's base game

The edge and constraint cells of Feige's base game (clauses of the regularized formula `reduce`
against its variables), computed directly from the input word in the explicit numberings used by
`reduce`: `edgeAccept` (clause `k` contains variable `v`), `answerAccept` and `constraintAccept`.
Each test is polynomial-time (`edgeAccept_fpPred`, `constraintAccept_fpPred`), and
`edgeAccept_iff` and `constraintAccept_iff` show that it agrees with the game
`feigeBundled (reduce (decodeB w)) (var5Numbering (decodeB w))`. Constraint cells are also
written on non-edges, where `posOf` selects position zero.
-/

namespace Hardness.Feige.BaseEncoder

/-- Clause `k` of the regularized formula read from `w` contains the variable with code `v` in
one of its three positions. -/
def edgeAccept (w : List Bool) (k v : ℕ) : Prop :=
  reducedVar w k 0 = v ∨ reducedVar w k 1 = v ∨ reducedVar w k 2 = v

/-- The position (`0`, `1` or `2`) of the variable with code `v` in clause `k` of the regularized
formula read from `w`; `0` when the variable does not occur, matching `Clause3.posOf`. -/
def reducedPosition (w : List Bool) (k v : ℕ) : ℕ :=
  if reducedVar w k 0 = v then 0 else if reducedVar w k 1 = v then 1
  else if reducedVar w k 2 = v then 2 else 0

/-- The `a`-th satisfying assignment of clause `k` (in the enumeration `sevenAnswer`, through the
bit pattern of `a + 1`) is `true` at position `i`, computed from the clause's sign at `i`. -/
def answerAccept (w : List Bool) (k a i : ℕ) : Prop :=
  let pattern := (a + 1) / (if i = 0 then 1 else if i = 1 then 2 else 4) % 2 = 1
  (pattern ∧ reducedSign w k i = true) ∨ (¬pattern ∧ ¬reducedSign w k i = true)

instance (w : List Bool) (k v : ℕ) : Decidable (edgeAccept w k v) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

instance (w : List Bool) (k a i : ℕ) : Decidable (answerAccept w k a i) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

/-- The constraint cell `(a, b)` of the edge `(k, v)`: the bit `b ∈ {0, 1}` is the value at the
position of `v` of the `a`-th satisfying assignment of clause `k`. -/
def constraintAccept (w : List Bool) (k v a b : ℕ) : Prop :=
  b = if answerAccept w k a (reducedPosition w k v) then 1 else 0

instance (w : List Bool) (k v a b : ℕ) : Decidable (constraintAccept w k v a b) :=
  inferInstanceAs (Decidable (_ = _))

section Frontier

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {w : α → List Bool}
  {k v a b i : α → ℕ}

theorem reducedVarMatches_computableInPolyTime
    (hw : ComputableInPolyTime w enc encBits) (hk : ComputableInPolyTime k enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) (s : ℕ) :
    ComputableInPolyTime (fun x => decide (reducedVar (w x) (k x) s = v x)) enc encBool :=
  unary_eq' (reducedVar_computableInPolyTime.comp (hw.prod (hk.prod (const s)))) hv

theorem edgeAccept_computableInPolyTime
    (hw : ComputableInPolyTime w enc encBits) (hk : ComputableInPolyTime k enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => decide (edgeAccept (w x) (k x) (v x))) enc encBool := by
  have h := bool_or' (reducedVarMatches_computableInPolyTime hw hk hv 0)
    (bool_or' (reducedVarMatches_computableInPolyTime hw hk hv 1)
      (reducedVarMatches_computableInPolyTime hw hk hv 2))
  exact h.of_enc_eq fun _ => by congr 1

theorem reducedPosition_computableInPolyTime
    (hw : ComputableInPolyTime w enc encBits) (hk : ComputableInPolyTime k enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => reducedPosition (w x) (k x) (v x)) enc encUnary :=
  ite_decide (reducedVarMatches_computableInPolyTime hw hk hv 0) (const 0)
    (ite_decide (reducedVarMatches_computableInPolyTime hw hk hv 1) (const 1)
      (ite_decide (reducedVarMatches_computableInPolyTime hw hk hv 2) (const 2) (const 0)))

theorem answerAccept_computableInPolyTime
    (hw : ComputableInPolyTime w enc encBits) (hk : ComputableInPolyTime k enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => decide (answerAccept (w x) (k x) (a x) (i x)))
      enc encBool := by
  have hdivisor : ComputableInPolyTime
      (fun x => if i x = 0 then 1 else if i x = 1 then 2 else 4) enc encUnary :=
    ite_decide (unary_eq' hi (const 0)) (const 1)
      (ite_decide (unary_eq' hi (const 1)) (const 2) (const 4))
  have hpattern := unary_eq'
    (unary_mod' (unary_div' (unary_add' ha (const 1)) hdivisor) (const 2)) (const 1)
  have hsign := reducedSign_computableInPolyTime.comp (hw.prod (hk.prod hi))
  have h := bool_or' (bool_and' hpattern hsign)
    (bool_and' (bool_not.comp hpattern) (bool_not.comp hsign))
  exact h.of_enc_eq fun _ => by congr 1

theorem constraintAccept_computableInPolyTime
    (hw : ComputableInPolyTime w enc encBits) (hk : ComputableInPolyTime k enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => decide (constraintAccept (w x) (k x) (v x) (a x) (b x)))
      enc encBool :=
  unary_eq' hb (ite_decide
    (answerAccept_computableInPolyTime hw hk ha (reducedPosition_computableInPolyTime hw hk hv))
    (const 1) (const 0))

end Frontier

theorem reducedVar_eq_iff (w : List Bool) (k : Fin (reduce (decodeB w)).numClauses)
    (v : Fin (Fintype.card (Var5 (decodeB w)))) (i : Fin 3) :
    reducedVar w k i = v.val ↔
      ((reduce (decodeB w)).clause k).var i = (var5Numbering (decodeB w)).symm v := by
  rw [reducedVar_clause]
  constructor
  · intro h
    apply (var5Numbering (decodeB w)).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext h
  · intro h
    rw [h, Equiv.apply_symm_apply]

/-- The edge test `edgeAccept` agrees with variable occurrence in the reduced clause. -/
theorem edgeAccept_iff (w : List Bool) (k : Fin (reduce (decodeB w)).numClauses)
    (v : Fin (Fintype.card (Var5 (decodeB w)))) :
    edgeAccept w k v ↔
      ∃ i : Fin 3, ((reduce (decodeB w)).clause k).var i =
        (var5Numbering (decodeB w)).symm v := by
  have h0 : reducedVar w k 0 = v.val ↔
      ((reduce (decodeB w)).clause k).var 0 = (var5Numbering (decodeB w)).symm v :=
    reducedVar_eq_iff w k v 0
  have h1 : reducedVar w k 1 = v.val ↔
      ((reduce (decodeB w)).clause k).var 1 = (var5Numbering (decodeB w)).symm v :=
    reducedVar_eq_iff w k v 1
  have h2 : reducedVar w k 2 = v.val ↔
      ((reduce (decodeB w)).clause k).var 2 = (var5Numbering (decodeB w)).symm v :=
    reducedVar_eq_iff w k v 2
  simp only [edgeAccept, h0, h1, h2]
  constructor
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨i, hi⟩
    fin_cases i <;> tauto

theorem reducedPosition_eq (w : List Bool) (k : Fin (reduce (decodeB w)).numClauses)
    (v : Fin (Fintype.card (Var5 (decodeB w)))) :
    reducedPosition w k v =
      (((reduce (decodeB w)).clause k).posOf ((var5Numbering (decodeB w)).symm v)).val := by
  rw [posOf_eq_positionTest]
  have h0 : reducedVar w k 0 = v.val ↔
      ((reduce (decodeB w)).clause k).var 0 = (var5Numbering (decodeB w)).symm v :=
    reducedVar_eq_iff w k v 0
  have h1 : reducedVar w k 1 = v.val ↔
      ((reduce (decodeB w)).clause k).var 1 = (var5Numbering (decodeB w)).symm v :=
    reducedVar_eq_iff w k v 1
  have h2 : reducedVar w k 2 = v.val ↔
      ((reduce (decodeB w)).clause k).var 2 = (var5Numbering (decodeB w)).symm v :=
    reducedVar_eq_iff w k v 2
  simp only [reducedPosition, h0, h1, h2]
  split_ifs <;> rfl

theorem patternOf_iff (a : Fin 7) (i : Fin 3) :
    patternOf a i = true ↔
      (a.val + 1) / (if i.val = 0 then 1 else if i.val = 1 then 2 else 4) % 2 = 1 := by
  revert a i
  decide

/-- `answerAccept` computes the `a`-th satisfying assignment `sevenAnswer` of a reduced clause. -/
theorem answerAccept_iff (w : List Bool) (k : Fin (reduce (decodeB w)).numClauses)
    (a : Fin 7) (i : Fin 3) : answerAccept w k a i ↔
      sevenAnswer ((reduce (decodeB w)).clause k) a i = true := by
  unfold answerAccept
  rw [← patternOf_iff a i, reducedSign_clause]
  cases hp : patternOf a i <;>
    cases hv : ((reduce (decodeB w)).clause k).val i <;> simp [sevenAnswer, hp, hv]

/-- The constraint test `constraintAccept` agrees with the constraint table of the bundled base
game at every cell `(k, v)`, edge or not. -/
theorem constraintAccept_iff (w : List Bool) [NeZero (decodeB w).numClauses]
    (k : Fin (reduce (decodeB w)).numClauses)
    (v : Fin (Fintype.card (Var5 (decodeB w)))) (a : Fin 7) (b : Fin 2) :
    constraintAccept w k v a b ↔
      (a, b) ∈ (feigeBundled (reduce (decodeB w)) (var5Numbering (decodeB w))).game.constraint
        (k, v) := by
  rw [feigeBundled_constraint_cell,
    ← posOf_eq_positionTest ((reduce (decodeB w)).clause k)
      ((var5Numbering (decodeB w)).symm v)]
  unfold constraintAccept
  rw [reducedPosition_eq]
  simp only [answerAccept_iff]
  cases h : sevenAnswer ((reduce (decodeB w)).clause k) a
      (((reduce (decodeB w)).clause k).posOf ((var5Numbering (decodeB w)).symm v)) <;>
    fin_cases b <;> simp [boolEquivFin2] <;> decide

end Hardness.Feige.BaseEncoder
