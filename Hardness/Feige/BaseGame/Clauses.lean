import Hardness.Feige.BaseGame.Source
import Hardness.Feige.Regularization.Reduction
import Hardness.Feige.BaseGame.Coordinates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-!
# Closed-form clause tables of Feige's regularised formula

Let `w` be an input word and `ψ = decodeB w` the bounded-occurrence formula it encodes, with `m`
clauses.  This file computes the clauses of the regularised 3CNF-5 formula `reduce ψ` (Feige,
*A threshold of ln n for approximating set cover*, Proposition 2.1.2) directly from `w`, in the
numbering `clauseNumbering` / `var5Numbering` that `reduce` itself uses: clause indices
`k < 2m` are the original clauses, then `12m` cycle, `48m` forcing and `8m` filler clauses, and
a slot `(k, i, d)` has index `d + 2i + 6k`.

* `slotSource w s` reads the source variable of slot `s` off `w`, and `slotNext w s` finds the
  cyclic successor `nextSlot` of `s` in its variable's fibre by two bounded searches
  (`slotNext_eq`).
* `reducedVar w k i` and `reducedSign w k i` give the variable number and the sign at position
  `i` of clause `k`; `reducedVar_clause` and `reducedSign_clause` show they agree with
  `reduce (decodeB w)`.

All of these are polynomial-time in `w` (the `@[polytime]` lemmas).  No permutation of the output
is involved: the tables follow the numbering of `reduce` exactly.
-/

namespace Hardness.Feige.BaseEncoder

/-- The source variable of occurrence slot `s`, read directly from the input: slot
`d + 2i + 6k` carries the variable at position `i` of source clause `k` (`slotSource_eq`). -/
def slotSource (w : List Bool) (s : ℕ) : ℕ :=
  (runs w).getD (2 * (s / 2)) 0

theorem slotSource_eq (w : List Bool) (s : Slot (decodeB w)) :
    slotSource w s = slotVar (decodeB w) s := by
  rcases h : slotEquiv (decodeB w) s with ⟨k, i, d⟩
  have hs : s = mkSlot (decodeB w) k i d := by
    apply (slotEquiv (decodeB w)).injective
    simp [mkSlot, h]
  subst s
  rw [slotVar_mkSlot]
  change (runs w).getD (2 * ((mkSlot (decodeB w) k i d : ℕ) / 2)) 0 =
    (runs w).getD (6 * k.val + 2 * i.val) 0
  congr 1
  rw [mkSlot_val]
  have := d.isLt
  omega

/-- The least slot `t > s` carrying the same source variable as `s`, or `6m` (the number of
slots) if there is none. -/
def firstLater (w : List Bool) (s : ℕ) : ℕ :=
  (List.range (6 * (decodeB w).numClauses)).findIdx fun t =>
    decide (s < t ∧ slotSource w t = slotSource w s)

/-- The least slot carrying the same source variable as `s`; it is the cyclic successor when `s`
is the last slot of its fibre. -/
def firstInFibre (w : List Bool) (s : ℕ) : ℕ :=
  (List.range (6 * (decodeB w).numClauses)).findIdx fun t =>
    decide (slotSource w t = slotSource w s)

/-- The next source occurrence, wrapping around exactly as `nextSlot` does. -/
def slotNext (w : List Bool) (s : ℕ) : ℕ :=
  if firstLater w s < 6 * (decodeB w).numClauses then firstLater w s
  else firstInFibre w s

section Frontier

open Turing.MultiTapeTM

local notation "slotEncoding" => encPair encBits encUnary

theorem slotSource_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => slotSource p.1 p.2) slotEncoding encUnary := by
  have hw := ComputableInPolyTime.fst encBits encUnary
  have hs := ComputableInPolyTime.snd encBits encUnary
  have hindex := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
    ((ComputableInPolyTime.unary_div_const 2).comp hs)
  exact runField_computableInPolyTime.comp (hw.prod hindex)

theorem slotCount_computableInPolyTime :
    ComputableInPolyTime (fun w => 6 * (decodeB w).numClauses) encBits encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6) sourceClauses_computableInPolyTime

theorem sameSlotSource_computableInPolyTime :
    ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ =>
      decide (slotSource p.1.1 p.2 = slotSource p.1.1 p.1.2))
      (encPair slotEncoding encUnary) encBool := by
  have hws := ComputableInPolyTime.fst slotEncoding encUnary
  have hw := (ComputableInPolyTime.fst encBits encUnary).comp hws
  have ht := ComputableInPolyTime.snd slotEncoding encUnary
  exact ComputableInPolyTime.unary_eq' (slotSource_computableInPolyTime.comp (hw.prod ht))
    (slotSource_computableInPolyTime.comp hws)

theorem firstInFibre_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => firstInFibre p.1 p.2) slotEncoding encUnary := by
  unfold firstInFibre
  exact ComputableInPolyTime.findIdxWithInput (pred := fun (p : List Bool × ℕ) t =>
    decide (slotSource p.1 t = slotSource p.1 p.2))
    (ComputableInPolyTime.range.comp
      (slotCount_computableInPolyTime.comp (ComputableInPolyTime.fst encBits encUnary)))
    sameSlotSource_computableInPolyTime

theorem firstLater_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => firstLater p.1 p.2) slotEncoding encUnary := by
  have hws := ComputableInPolyTime.fst slotEncoding encUnary
  have hs := (ComputableInPolyTime.snd encBits encUnary).comp hws
  have ht := ComputableInPolyTime.snd slotEncoding encUnary
  have hpred := ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_lt' hs ht)
    sameSlotSource_computableInPolyTime
  exact ComputableInPolyTime.findIdxWithInput (pred := fun p t =>
    decide (p.2 < t ∧ slotSource p.1 t = slotSource p.1 p.2))
    (ComputableInPolyTime.range.comp
      (slotCount_computableInPolyTime.comp (ComputableInPolyTime.fst encBits encUnary)))
    (hpred.of_enc_eq fun _ => by simp only [Bool.decide_and, Function.comp_apply])

theorem slotNext_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => slotNext p.1 p.2) slotEncoding encUnary :=
  ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_lt' firstLater_computableInPolyTime
      (slotCount_computableInPolyTime.comp (ComputableInPolyTime.fst encBits encUnary)))
    firstLater_computableInPolyTime firstInFibre_computableInPolyTime

end Frontier

/-- On `List.range n`, the first index satisfying `p` is the minimum of the set `F ⊆ Fin n` that
`p` describes. -/
theorem findIdx_range_min {n : ℕ} (F : Finset (Fin n)) (hne : F.Nonempty)
    (p : ℕ → Bool) (hp : ∀ i : Fin n, p i = true ↔ i ∈ F) :
    (List.range n).findIdx p = (F.min' hne).val := by
  apply (List.findIdx_eq (by simp [(F.min' hne).isLt])).mpr
  constructor
  · simpa using (hp (F.min' hne)).mpr (Finset.min'_mem F hne)
  · intro j hj
    have hjn : j < n := lt_trans hj (F.min' hne).isLt
    have hnot : (⟨j, hjn⟩ : Fin n) ∉ F := by
      intro hmem
      have hle := Finset.min'_le F _ hmem
      exact (not_le_of_gt hj) hle
    simpa using mt (hp ⟨j, hjn⟩).mp hnot

theorem slotNext_eq (w : List Bool) (s : Slot (decodeB w)) :
    slotNext w s = (nextSlot (decodeB w) s).val := by
  classical
  let F := fibre (slotVar (decodeB w)) (slotVar (decodeB w) s)
  have hF : F.Nonempty := ⟨s, mem_fibre.mpr rfl⟩
  have hp (t : Slot (decodeB w)) :
      decide (slotSource w t = slotSource w s) = true ↔ t ∈ F := by
    simp only [decide_eq_true_eq, slotSource_eq, mem_fibre, F]
  by_cases h : (F.filter fun t => s < t).Nonempty
  · have he : firstLater w s = ((F.filter fun t => s < t).min' h).val := by
      apply findIdx_range_min _ h
      intro t
      simp only [decide_eq_true_eq, Finset.mem_filter, slotSource_eq, mem_fibre, F]
      tauto
    have hlt : firstLater w s < 6 * (decodeB w).numClauses := by
      rw [he]
      exact ((F.filter fun t => s < t).min' h).isLt
    rw [slotNext, ite_eq_left hlt, he]
    change _ = (cycSucc F s).val
    rw [cycSucc, dite_eq_left h]
  · have hn : firstLater w s = 6 * (decodeB w).numClauses := by
      unfold firstLater
      have heq := List.findIdx_eq_length_of_false
        (xs := List.range (6 * (decodeB w).numClauses))
        (p := fun t => decide (s.val < t ∧ slotSource w t = slotSource w s)) (by
          intro t ht
          have ht' : t < 6 * (decodeB w).numClauses := List.mem_range.mp ht
          simp only [decide_eq_false_iff_not]
          rintro ⟨hst, heq⟩
          apply h
          refine ⟨⟨t, ht'⟩, Finset.mem_filter.mpr ⟨?_, hst⟩⟩
          exact (hp ⟨t, ht'⟩).mp (by simpa using heq))
      simpa using heq
    have he : firstInFibre w s = (F.min' hF).val := findIdx_range_min F hF _ hp
    rw [slotNext, hn, ite_eq_right (Nat.lt_irrefl _), he]
    change (F.min' hF).val = (cycSucc F s).val
    rw [cycSucc, dite_eq_right h, dite_eq_left hF]

/-- The number, in `var5Numbering`, of the variable at position `i` of clause `k` of the
regularised formula, computed in closed form from the input `w` (`reducedVar_clause`). -/
def reducedVar (w : List Bool) (k i : ℕ) : ℕ :=
  let m := (decodeB w).numClauses
  if k < 2 * m then k % 2 + 2 * i + 6 * (k / 2)
  else if k < 14 * m then
    let t := k - 2 * m
    if i = 0 then t / 2 else if i = 1 then slotNext w (t / 2)
    else 6 * m + t % 2 + 2 * (t / 2)
  else if k < 62 * m then
    let t := k - 14 * m
    if i = 0 then 6 * m + (t / 4) % 2 + 2 * (t / 8)
    else 18 * m + (i - 1) + 2 * ((t / 4) % 2) + 4 * (t / 8)
  else
    let t := k - 62 * m
    18 * m + 24 * (t / 8) + 3 * (t % 8) + i

/-- The sign of the literal at position `i` of clause `k` of the regularised formula, in the same
closed form (`reducedSign_clause`); filler clauses are all positive. -/
def reducedSign (w : List Bool) (k i : ℕ) : Bool :=
  let m := (decodeB w).numClauses
  if k < 2 * m then decide ((runs w).getD (6 * (k / 2) + 2 * i + 1) 0 % 2 = 1)
  else if k < 14 * m then
    if i = 0 then decide ((k - 2 * m) % 2 = 0)
    else if i = 1 then decide ((k - 2 * m) % 2 = 1) else false
  else if k < 62 * m then
    if i = 0 then true else if i = 1 then decide (((k - 14 * m) / 2) % 2 = 1)
    else decide ((k - 14 * m) % 2 = 1)
  else true

section FrontierClauses

open Turing.MultiTapeTM ComputableInPolyTime

local notation "clauseEncoding" => encPair encBits (encPair encUnary encUnary)

theorem reducedVar_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ × ℕ => reducedVar p.1 p.2.1 p.2.2)
      clauseEncoding encUnary := by
  have hw := fst encBits (encPair encUnary encUnary)
  have hargs := snd encBits (encPair encUnary encUnary)
  have hk := (fst encUnary encUnary).comp hargs
  have hi := (snd encUnary encUnary).comp hargs
  have hm := sourceClauses_computableInPolyTime.comp hw
  have h2m := unary_mul' (const 2) hm
  have h14m := unary_mul' (const 14) hm
  have h62m := unary_mul' (const 62) hm
  have h6m := unary_mul' (const 6) hm
  have h18m := unary_mul' (const 18) hm
  have h2i := unary_mul' (const 2) hi
  have horig := unary_add' (unary_add' (unary_mod' hk (const 2)) h2i)
    (unary_mul' (const 6) (unary_div' hk (const 2)))
  have hcyc := unary_sub' hk h2m
  have hs := unary_div' hcyc (const 2)
  have hnext := slotNext_computableInPolyTime.comp (hw.prod hs)
  have hcycle := ite_decide (unary_eq' hi (const 0)) hs
    (ite_decide (unary_eq' hi (const 1)) hnext
      (unary_add' (unary_add' h6m (unary_mod' hcyc (const 2))) (unary_mul' (const 2) hs)))
  have ht := unary_sub' hk h14m
  have hhalf := unary_mod' (unary_div' ht (const 4)) (const 2)
  have hblock := unary_div' ht (const 8)
  have hforce := ite_decide (unary_eq' hi (const 0))
    (unary_add' (unary_add' h6m hhalf) (unary_mul' (const 2) hblock))
    (unary_add' (unary_add' (unary_add' h18m (unary_sub' hi (const 1)))
      (unary_mul' (const 2) hhalf)) (unary_mul' (const 4) hblock))
  have hf := unary_sub' hk h62m
  have hfill := unary_add' (unary_add' (unary_add' h18m
    (unary_mul' (const 24) (unary_div' hf (const 8))))
    (unary_mul' (const 3) (unary_mod' hf (const 8)))) hi
  exact ite_decide (unary_lt' hk h2m) horig
    (ite_decide (unary_lt' hk h14m) hcycle (ite_decide (unary_lt' hk h62m) hforce hfill))

theorem reducedSign_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ × ℕ => reducedSign p.1 p.2.1 p.2.2)
      clauseEncoding encBool := by
  have hw := fst encBits (encPair encUnary encUnary)
  have hargs := snd encBits (encPair encUnary encUnary)
  have hk := (fst encUnary encUnary).comp hargs
  have hi := (snd encUnary encUnary).comp hargs
  have hm := sourceClauses_computableInPolyTime.comp hw
  have h2m := unary_mul' (const 2) hm
  have h14m := unary_mul' (const 14) hm
  have h62m := unary_mul' (const 62) hm
  have hindex := unary_add' (unary_add' (unary_mul' (const 6) (unary_div' hk (const 2)))
    (unary_mul' (const 2) hi)) (const 1)
  have hfield := runField_computableInPolyTime.comp (hw.prod hindex)
  have horig := unary_eq' (unary_mod' hfield (const 2)) (const 1)
  have hcyc := unary_mod' (unary_sub' hk h2m) (const 2)
  have hcycle := ite_decide (unary_eq' hi (const 0)) (unary_eq' hcyc (const 0))
    (ite_decide (unary_eq' hi (const 1)) (unary_eq' hcyc (const 1)) (const false))
  have hf := unary_sub' hk h14m
  have hforce := ite_decide (unary_eq' hi (const 0)) (const true)
    (ite_decide (unary_eq' hi (const 1))
      (unary_eq' (unary_mod' (unary_div' hf (const 2)) (const 2)) (const 1))
      (unary_eq' (unary_mod' hf (const 2)) (const 1)))
  exact ite_decide (unary_lt' hk h2m) horig
    (ite_decide (unary_lt' hk h14m) hcycle (ite_decide (unary_lt' hk h62m) hforce (const true)))

end FrontierClauses

theorem reducedVar_orig (w : List Bool) (k : Fin (decodeB w).numClauses)
    (d : Fin 2) (i : Fin 3) :
    reducedVar w (clauseNumbering (decodeB w) (Sum.inl (k, d))) i =
      (var5Numbering (decodeB w) ((origClause (decodeB w) k d).var i)).val := by
  rw [clause_orig]
  have hk : (d : ℕ) + 2 * k < 2 * (decodeB w).numClauses := by omega
  have hd : ((d : ℕ) + 2 * k) % 2 = d := by omega
  have hdiv : ((d : ℕ) + 2 * k) / 2 = k := by omega
  simp only [reducedVar, hk, ↓reduceIte, hd, hdiv, origClause, var5_slot, mkSlot_val]

theorem reducedSign_orig (w : List Bool) (k : Fin (decodeB w).numClauses)
    (d : Fin 2) (i : Fin 3) :
    reducedSign w (clauseNumbering (decodeB w) (Sum.inl (k, d))) i =
      (origClause (decodeB w) k d).val i := by
  rw [clause_orig]
  have hk : (d : ℕ) + 2 * k < 2 * (decodeB w).numClauses := by omega
  have hdiv : ((d : ℕ) + 2 * k) / 2 = k := by omega
  unfold reducedSign
  rw [ite_eq_left hk, hdiv]
  rfl

theorem reducedVar_cyc (w : List Bool) (s : Slot (decodeB w))
    (c : Fin 2) (i : Fin 3) :
    reducedVar w (clauseNumbering (decodeB w) (Sum.inr (Sum.inl (s, c)))) i =
      (var5Numbering (decodeB w) ((cycClause (decodeB w) s c).var i)).val := by
  rw [clause_cyc]
  have h0 : ¬ 2 * (decodeB w).numClauses + c.val + 2 * s.val <
      2 * (decodeB w).numClauses := by omega
  have h1 : 2 * (decodeB w).numClauses + c.val + 2 * s.val <
      14 * (decodeB w).numClauses := by have := s.isLt; omega
  have ht : 2 * (decodeB w).numClauses + c.val + 2 * s.val -
      2 * (decodeB w).numClauses = c.val + 2 * s.val := by omega
  have hd : (c.val + 2 * s.val) / 2 = s.val := by omega
  have hm : (c.val + 2 * s.val) % 2 = c.val := by omega
  fin_cases i <;>
    simp [reducedVar, h0, h1, ht, hd, hm, cycClause, var5_slot, var5_y, slotNext_eq]

theorem reducedSign_cyc (w : List Bool) (s : Slot (decodeB w))
    (c : Fin 2) (i : Fin 3) :
    reducedSign w (clauseNumbering (decodeB w) (Sum.inr (Sum.inl (s, c)))) i =
      (cycClause (decodeB w) s c).val i := by
  rw [clause_cyc]
  have h0 : ¬ 2 * (decodeB w).numClauses + c.val + 2 * s.val <
      2 * (decodeB w).numClauses := by omega
  have h1 : 2 * (decodeB w).numClauses + c.val + 2 * s.val <
      14 * (decodeB w).numClauses := by have := s.isLt; omega
  have ht : 2 * (decodeB w).numClauses + c.val + 2 * s.val -
      2 * (decodeB w).numClauses = c.val + 2 * s.val := by omega
  have hm : (c.val + 2 * s.val) % 2 = c.val := by omega
  simp only [reducedSign, h0, h1, ↓reduceIte, ht, hm]
  fin_cases c <;> fin_cases i <;> rfl

theorem reducedVar_force (w : List Bool) (s : Slot (decodeB w))
    (c : Fin 2) (t : Bool × Bool) (i : Fin 3) :
    reducedVar w (clauseNumbering (decodeB w) (Sum.inr (Sum.inr (Sum.inl (s, c, t))))) i =
      (var5Numbering (decodeB w) ((forceClause (decodeB w) s c t).var i)).val := by
  rw [clause_force]
  let j := 14 * (decodeB w).numClauses + t.2.toNat + 2 * t.1.toNat + 4 * c.val + 8 * s.val
  change reducedVar w j i = _
  have hb1 : t.1.toNat ≤ 1 := by cases t.1 <;> decide
  have hb2 : t.2.toNat ≤ 1 := by cases t.2 <;> decide
  have h0 : ¬ j < 2 * (decodeB w).numClauses := by dsimp [j]; omega
  have h1 : ¬ j < 14 * (decodeB w).numClauses := by dsimp [j]; omega
  have h2 : j < 62 * (decodeB w).numClauses := by
    have := s.isLt
    dsimp [j]
    omega
  have h8 : (j - 14 * (decodeB w).numClauses) / 8 = s.val := by dsimp [j]; omega
  have h4 : ((j - 14 * (decodeB w).numClauses) / 4) % 2 = c.val := by dsimp [j]; omega
  simp only [reducedVar, h0, h1, h2, ↓reduceIte, h8, h4]
  fin_cases i <;> simp [forceClause, var5_y, var5_z]

theorem reducedSign_force (w : List Bool) (s : Slot (decodeB w))
    (c : Fin 2) (t : Bool × Bool) (i : Fin 3) :
    reducedSign w (clauseNumbering (decodeB w) (Sum.inr (Sum.inr (Sum.inl (s, c, t))))) i =
      (forceClause (decodeB w) s c t).val i := by
  rw [clause_force]
  let j := 14 * (decodeB w).numClauses + t.2.toNat + 2 * t.1.toNat + 4 * c.val + 8 * s.val
  change reducedSign w j i = _
  have hb1 : t.1.toNat ≤ 1 := by cases t.1 <;> decide
  have hb2 : t.2.toNat ≤ 1 := by cases t.2 <;> decide
  have h0 : ¬ j < 2 * (decodeB w).numClauses := by dsimp [j]; omega
  have h1 : ¬ j < 14 * (decodeB w).numClauses := by dsimp [j]; omega
  have h2 : j < 62 * (decodeB w).numClauses := by
    have := s.isLt
    dsimp [j]
    omega
  have hdiv : ((j - 14 * (decodeB w).numClauses) / 2) % 2 = t.1.toNat := by dsimp [j]; omega
  have hmod : (j - 14 * (decodeB w).numClauses) % 2 = t.2.toNat := by dsimp [j]; omega
  simp only [reducedSign, h0, h1, h2, ↓reduceIte, hdiv, hmod]
  rcases t with ⟨a, b⟩
  cases a <;> cases b <;> fin_cases i <;> rfl

theorem reducedVar_fill (w : List Bool) (k : Fin (decodeB w).numClauses)
    (t : Fin 8) (i : Fin 3) :
    reducedVar w (clauseNumbering (decodeB w) (Sum.inr (Sum.inr (Sum.inr (k, t))))) i =
      (var5Numbering (decodeB w) ((fillClause (decodeB w) k t).var i)).val := by
  rw [clause_fill]
  let j := 62 * (decodeB w).numClauses + t.val + 8 * k.val
  change reducedVar w j i = _
  have h0 : ¬ j < 2 * (decodeB w).numClauses := by dsimp [j]; omega
  have h1 : ¬ j < 14 * (decodeB w).numClauses := by dsimp [j]; omega
  have h2 : ¬ j < 62 * (decodeB w).numClauses := by dsimp [j]; omega
  have hdiv : (j - 62 * (decodeB w).numClauses) / 8 = k.val := by dsimp [j]; omega
  have hmod : (j - 62 * (decodeB w).numClauses) % 8 = t.val := by dsimp [j]; omega
  simp only [reducedVar, h0, h1, h2, ↓reduceIte, hdiv, hmod, fillClause]
  rw [var5_z, mkSlot_val]
  have hflat := fillEquiv_flat_index (fillEquiv (t, i))
  rw [Equiv.symm_apply_apply, finProdFinEquiv_apply_val] at hflat
  dsimp only at hflat
  omega

theorem reducedSign_fill (w : List Bool) (k : Fin (decodeB w).numClauses)
    (t : Fin 8) (i : Fin 3) :
    reducedSign w (clauseNumbering (decodeB w) (Sum.inr (Sum.inr (Sum.inr (k, t))))) i =
      (fillClause (decodeB w) k t).val i := by
  rw [clause_fill]
  have h0 : ¬ 62 * (decodeB w).numClauses + t.val + 8 * k.val <
      2 * (decodeB w).numClauses := by omega
  have h1 : ¬ 62 * (decodeB w).numClauses + t.val + 8 * k.val <
      14 * (decodeB w).numClauses := by omega
  have h2 : ¬ 62 * (decodeB w).numClauses + t.val + 8 * k.val <
      62 * (decodeB w).numClauses := by omega
  simp only [reducedSign, h0, h1, h2, ↓reduceIte, fillClause]

theorem reducedVar_clauseOf (w : List Bool) (c : Cl (decodeB w)) (i : Fin 3) :
    reducedVar w (clauseNumbering (decodeB w) c) i =
      (var5Numbering (decodeB w) ((clauseOf (decodeB w) c).var i)).val := by
  rcases c with ⟨k, d⟩ | ⟨s, c⟩ | ⟨s, c, t⟩ | ⟨k, t⟩
  · exact reducedVar_orig w k d i
  · exact reducedVar_cyc w s c i
  · exact reducedVar_force w s c t i
  · exact reducedVar_fill w k t i

theorem reducedSign_clauseOf (w : List Bool) (c : Cl (decodeB w)) (i : Fin 3) :
    reducedSign w (clauseNumbering (decodeB w) c) i = (clauseOf (decodeB w) c).val i := by
  rcases c with ⟨k, d⟩ | ⟨s, c⟩ | ⟨s, c, t⟩ | ⟨k, t⟩
  · exact reducedSign_orig w k d i
  · exact reducedSign_cyc w s c i
  · exact reducedSign_force w s c t i
  · exact reducedSign_fill w k t i

/-- `reducedVar w k i` is the variable number at position `i` of clause `k` of
`reduce (decodeB w)`. -/
theorem reducedVar_clause (w : List Bool) (k : Fin (reduce (decodeB w)).numClauses)
    (i : Fin 3) : reducedVar w k i =
      (var5Numbering (decodeB w) (((reduce (decodeB w)).clause k).var i)).val := by
  have h := reducedVar_clauseOf w ((clauseNumbering (decodeB w)).symm k) i
  rw [(clauseNumbering (decodeB w)).apply_symm_apply k] at h
  exact h

/-- `reducedSign w k i` is the sign at position `i` of clause `k` of `reduce (decodeB w)`. -/
theorem reducedSign_clause (w : List Bool) (k : Fin (reduce (decodeB w)).numClauses)
    (i : Fin 3) : reducedSign w k i = ((reduce (decodeB w)).clause k).val i := by
  have h := reducedSign_clauseOf w ((clauseNumbering (decodeB w)).symm k) i
  rw [(clauseNumbering (decodeB w)).apply_symm_apply k] at h
  exact h

end Hardness.Feige.BaseEncoder
