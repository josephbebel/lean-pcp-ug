import Hardness.Feige.Basic
import PCP.Dinur.Preprocess.Routed
import PCP.Dinur.Preprocess.ExpanderEdges
import Expanders.ZigZag.Dinur.Supply

/-!
# Bounded occurrence by occurrence expanders (Papadimitriou–Yannakakis, Theorem 2(b))

A reduction from 3CNF formulas to 3CNF formulas in which every variable occurs a bounded number of
times, losing only a constant fraction of the gap. Each occurrence slot of the original formula
gets its own variable. The occurrences of one original variable are joined by a constant-degree
edge expander, and each expander edge enforces equality of its endpoints with two padded binary
clauses (`equalityClauses`). For soundness, an assignment of the new formula is rounded by
majority on each cloud of occurrences (`rounded`); expansion charges every changed occurrence to
a violated equality edge (`rounding_bound`).

## Main results

* `reduce_boundedOcc`, `reduce_numClauses`: every variable occurs at most `1 + 3d` times, and the
  clause count grows by the factor `1 + 3d`.
* `reduce_satisfiable`, `reduce_gap`: perfect completeness, and a source gap `δ` becomes
  `min 1 h / (1 + 3d) · δ`.
* `exists_boundedOccurrence_reduction`: there is a reduction with an occurrence bound `B`, clause
  count multiplied by `B`, perfect completeness, and gap `δ` mapped to `c · δ` for some `c > 0`.
-/

noncomputable section

namespace Hardness.Feige.BoundedOccurrence

open scoped BigOperators Classical
open PCP.Dinur PCP.Dinur.ConstraintGraph

/-- Majority, with ties resolved in favor of `true`. -/
def majority {V : Type*} [Fintype V] (a : V → Bool) : Bool :=
  decide ((Finset.univ.filter fun v => a v = false).card ≤
    (Finset.univ.filter fun v => a v = true).card)

/-- At most half of the coordinates disagree with the majority value; this holds also for empty
and singleton index types. -/
theorem minority_card_le_half {V : Type*} [Fintype V] (a : V → Bool) :
    2 * (Finset.univ.filter fun v => a v ≠ majority a).card ≤ Fintype.card V := by
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (p := fun v => a v = false)
  have hnot : (fun v => ¬a v = false) = (fun v => a v = true) := by
    funext v
    cases a v <;> simp
  have heq : (fun v => a v ≠ true) = (fun v => a v = false) := by
    funext v
    cases a v <;> simp
  simp only [hnot, Finset.card_univ] at hpartition
  by_cases h : (Finset.univ.filter fun v => a v = false).card ≤
      (Finset.univ.filter fun v => a v = true).card
  · simp only [majority, h, decide_true, heq]
    omega
  · simp only [majority, h, decide_false, hnot]
    omega

/-- In the expander `E.graph n`, `h` times the number of vertices disagreeing with the majority
is at most the number of edges leaving that set. -/
theorem minority_le_crossing (E : EdgeExpanderSupply Unit) (n : ℕ)
    (a : Fin n → Bool) :
    E.h * ((Finset.univ.filter fun v => a v ≠ majority a).card : ℝ) ≤
      ((E.graph n).cutEdgeCount (Finset.univ.filter fun v => a v ≠ majority a) : ℝ) := by
  let M := Finset.univ.filter fun v => a v ≠ majority a
  by_cases hM : M.Nonempty
  · have hn : 2 ≤ n := by
      have := minority_card_le_half a
      have := Finset.card_pos.mpr hM
      dsimp [M] at *
      simp only [Fintype.card_fin] at *
      omega
    exact RoutedPrep1.cutEdgeCount_ge_of_expansion (E.graph n)
      (E.expansion_ge n hn) M hM (minority_card_le_half a)
  · have hempty : M = ∅ := Finset.not_nonempty_iff_eq_empty.mp hM
    change E.h * (M.card : ℝ) ≤ _
    simp only [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity

/-- A three-literal clause: each literal is a variable together with the value that satisfies it. -/
abbrev Clause := Fin 3 → ℕ × Bool

/-- The assignment `a` satisfies the clause `c`. -/
def clauseSat (a : ℕ → Bool) (c : Clause) : Prop := ∃ i, a (c i).1 = (c i).2

/-! ### Pinning the clause enumeration

`Multiset.toList` is Mathlib's `Quotient.out`: it produces *some* list in the
permutation class and nothing names which one, so a formula built with it is not
a determinate function of its clause multiset and no program can be proved to
emit it.  The clauses here carry an explicit injective numerical key, so the
multiset has a canonical increasing enumeration; `enumerate` uses that instead.
This is the same device as `cloudSlot` below, which orders occurrence slots by
`slotName`. -/

/-- A single literal's explicit numerical key. -/
def litKey (p : ℕ × Bool) : ℕ := 2 * p.1 + (if p.2 then 1 else 0)

theorem litKey_injective : Function.Injective litKey := by
  rintro ⟨m, a⟩ ⟨n, b⟩ h
  simp only [litKey] at h
  cases a <;> cases b <;> simp_all <;> omega

/-- An explicit injective numerical key for clauses. -/
def clauseKey (c : Clause) : ℕ :=
  Nat.pair (Nat.pair (litKey (c 0)) (litKey (c 1))) (litKey (c 2))

theorem clauseKey_injective : Function.Injective clauseKey := by
  intro c d h
  simp only [clauseKey] at h
  have h1 := Nat.pair_eq_pair.mp h
  have h2 := Nat.pair_eq_pair.mp h1.1
  funext i
  fin_cases i
  · exact litKey_injective h2.1
  · exact litKey_injective h2.2
  · exact litKey_injective h1.2

/-- Order clauses by their explicit numerical key. -/
@[reducible]
def clauseLE (c d : Clause) : Prop := clauseKey c ≤ clauseKey d

instance : DecidableRel clauseLE :=
  fun c d => inferInstanceAs (Decidable (clauseKey c ≤ clauseKey d))

instance : IsTrans Clause clauseLE := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩

instance : Std.Total clauseLE := ⟨fun c d => le_total (clauseKey c) (clauseKey d)⟩

instance : Std.Antisymm clauseLE :=
  ⟨fun _ _ h₁ h₂ => clauseKey_injective (le_antisymm h₁ h₂)⟩

/-- The canonical increasing enumeration of a clause multiset.

Unlike `Multiset.toList` this is a determinate function of the multiset: sorting
by the injective key `clauseKey` selects one specific list. -/
def enumerate (cs : Multiset Clause) : List Clause := cs.sort clauseLE

/-- The enumeration lists exactly the clauses of the multiset, with multiplicity. -/
theorem enumerate_coe (cs : Multiset Clause) : (enumerate cs : Multiset Clause) = cs :=
  Multiset.sort_eq _ _

theorem length_enumerate (cs : Multiset Clause) :
    (enumerate cs).length = Multiset.card cs := by
  rw [← Multiset.coe_card, enumerate_coe]

theorem mem_enumerate {cs : Multiset Clause} {c : Clause} : c ∈ enumerate cs ↔ c ∈ cs := by
  rw [← Multiset.mem_coe, enumerate_coe]

/-- The formula whose clauses are those of the multiset `cs`, with multiplicity, listed in the
order `enumerate`. -/
def formula (cs : Multiset Clause) : CNFB where
  numClauses := (enumerate cs).length
  var k i := ((enumerate cs).get k i).1
  sign k i := ((enumerate cs).get k i).2

/-- Enumerating the clauses preserves multiplicities, including repeated clauses. -/
theorem formula_clauses (cs : Multiset Clause) :
    Finset.univ.val.map (enumerate cs).get = cs := by
  rw [Fin.univ_def]
  change ((List.finRange (enumerate cs).length).map (enumerate cs).get : Multiset Clause) = _
  rw [← List.ofFn_eq_map, List.ofFn_get, enumerate_coe]

theorem formula_unsatCount (cs : Multiset Clause) (a : ℕ → Bool) :
    (formula cs).unsatCount a = (cs.filter fun c => ¬clauseSat a c).card := by
  unfold CNFB.unsatCount
  have hh : (fun k : Fin (formula cs).numClauses => ¬(formula cs).ClauseSat a k) =
      (fun k : Fin (enumerate cs).length => ¬clauseSat a ((enumerate cs).get k)) := by
    funext k
    rfl
  simp only [hh]
  conv_rhs => rw [← formula_clauses cs]
  rw [Multiset.filter_map, Multiset.card_map]
  rfl

/-- Slot multiplicity is the sum of the multiplicities in the individual clauses. -/
theorem formula_occ (cs : Multiset Clause) (x : ℕ) :
    ((formula cs).occ x).card =
      (cs.map fun c => (Finset.univ.filter fun i => (c i).1 = x).card).sum := by
  conv_rhs => rw [← formula_clauses cs]
  rw [Multiset.map_map]
  change _ = ∑ k : Fin (enumerate cs).length,
    (Finset.univ.filter fun i => ((enumerate cs).get k i).1 = x).card
  change (Finset.univ.filter fun p : Fin (enumerate cs).length × Fin 3 =>
    ((enumerate cs).get p.1 p.2).1 = x).card = _
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

/-- Two implications, with repeated literals to fit the three-slot format. -/
def equalityClauses (u v : ℕ) : Multiset Clause :=
  ![ (u, false), (v, true), (v, true) ] ::ₘ
    ![ (v, false), (u, true), (u, true) ] ::ₘ 0

/-- Exactly one equality clause fails precisely when the endpoints disagree. -/
theorem equalityClauses_unsat (u v : ℕ) (a : ℕ → Bool) :
    ((equalityClauses u v).filter fun c => ¬clauseSat a c).card =
      if a u = a v then 0 else 1 := by
  cases hu : a u <;> cases hv : a v <;>
    simp [equalityClauses, Multiset.filter_singleton, clauseSat, Fin.exists_fin_succ, hu, hv]

/-- An occurrence slot of `ψ`: a clause index and a position in the clause. -/
abbrev Slot (ψ : CNFB) := Fin ψ.numClauses × Fin 3

/-- The fresh variable of an occurrence slot: clause `k`, position `i` is named `3k + i`. -/
def slotName {ψ : CNFB} (p : Slot ψ) : ℕ := 3 * p.1.val + p.2.val

theorem slotName_injective (ψ : CNFB) : Function.Injective (@slotName ψ) := by
  rintro ⟨k, i⟩ ⟨l, j⟩ h
  have hi := i.isLt
  have hj := j.isLt
  dsimp [slotName] at h
  have hk : k.val = l.val := by omega
  have hij : i.val = j.val := by omega
  exact Prod.ext (Fin.ext hk) (Fin.ext hij)

/-- The variables that occur in `ψ`. -/
def usedVars (ψ : CNFB) : Finset ℕ :=
  Finset.univ.image fun p : Slot ψ => ψ.var p.1 p.2

/-- Order occurrence slots by their explicit numerical variable name. -/
@[instance_reducible]
def slotOrder (ψ : CNFB) : LinearOrder (Slot ψ) :=
  LinearOrder.lift' slotName (slotName_injective ψ)

/-- Enumerate one occurrence cloud in increasing numerical slot order. -/
def cloudSlot (ψ : CNFB) (x : ℕ) : Fin (ψ.occ x).card ≃ ↥(ψ.occ x) :=
  letI := slotOrder ψ
  (Finset.orderIsoOfFin (ψ.occ x) rfl).toEquiv

/-- Cloud indices compare exactly as the corresponding occurrence numbers. -/
theorem cloudSlot_lt (ψ : CNFB) (x : ℕ) (i j : Fin (ψ.occ x).card) :
    slotName (cloudSlot ψ x i).val < slotName (cloudSlot ψ x j).val ↔ i < j := by
  let : LinearOrder (Slot ψ) := slotOrder ψ
  have hge : slotName (cloudSlot ψ x j).val ≤ slotName (cloudSlot ψ x i).val ↔ j ≤ i :=
    (Finset.orderIsoOfFin (ψ.occ x) rfl).map_rel_iff
  omega

/-- The index is the number of occurrences preceding the selected slot. -/
theorem cloudSlot_rank (ψ : CNFB) (x : ℕ) (i : Fin (ψ.occ x).card) :
    ((ψ.occ x).filter fun p => slotName p < slotName (cloudSlot ψ x i).val).card = i.val := by
  rw [← Fin.card_Iio i]
  symm
  apply Finset.card_bij (fun j _ => (cloudSlot ψ x j).val)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨(cloudSlot ψ x j).property,
      (cloudSlot_lt ψ x j i).mpr (Finset.mem_Iio.mp hj)⟩
  · intro j hj k hk h
    exact (cloudSlot ψ x).injective (Subtype.ext h)
  · intro p hp
    obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hp
    let j := (cloudSlot ψ x).symm ⟨p, hp⟩
    have he : (cloudSlot ψ x j).val = p :=
      congrArg Subtype.val ((cloudSlot ψ x).apply_symm_apply ⟨p, hp⟩)
    refine ⟨j, Finset.mem_Iio.mpr ?_, he⟩
    apply (cloudSlot_lt ψ x j i).mp
    rw [he]
    exact hlt

/-- The original clauses, on fresh occurrence variables. -/
def copiedClauses (ψ : CNFB) : Multiset Clause :=
  Finset.univ.val.map fun k : Fin ψ.numClauses =>
    fun i => (slotName (k, i), ψ.sign k i)

/-- The equality edges of the occurrence cloud of `x`: a copy of the expander
`E.graph (ψ.occ x).card` on the occurrences of `x`, with vertices named by `slotName`. -/
def cloudPairs (E : EdgeExpanderSupply Unit) (ψ : CNFB) (x : ℕ) : Multiset (ℕ × ℕ) :=
  (E.graph (ψ.occ x).card).edges.map fun e =>
    (slotName (cloudSlot ψ x e.fst).val, slotName (cloudSlot ψ x e.snd).val)

/-- The equality edges of all occurrence clouds. -/
def allPairs (E : EdgeExpanderSupply Unit) (ψ : CNFB) : Multiset (ℕ × ℕ) :=
  (usedVars ψ).val.bind (cloudPairs E ψ)

/-- The bounded-occurrence reduction: the clauses of `ψ` on the occurrence variables, together
with two equality clauses for each edge of every occurrence cloud. -/
def reduce (E : EdgeExpanderSupply Unit) (ψ : CNFB) : CNFB :=
  formula (copiedClauses ψ + (allPairs E ψ).bind fun e => equalityClauses e.1 e.2)

/-- The majority rounding of an assignment `a` of the occurrence variables: original variable `x`
gets the majority value of `a` on the occurrences of `x`. -/
def rounded (ψ : CNFB) (a : ℕ → Bool) (x : ℕ) : Bool :=
  majority fun v => a (slotName (cloudSlot ψ x v).val)

/-- In each occurrence cloud, `h` times the number of occurrences disagreeing with the majority
is at most the number of equality edges of the cloud violated by `a`. -/
theorem cloud_rounding (E : EdgeExpanderSupply Unit) (ψ : CNFB) (a : ℕ → Bool) (x : ℕ) :
    E.h * ((Finset.univ.filter fun v : Fin (ψ.occ x).card =>
      a (slotName (cloudSlot ψ x v).val) ≠ rounded ψ a x).card : ℝ) ≤
      (((cloudPairs E ψ x).filter fun e => a e.1 ≠ a e.2).card : ℝ) := by
  have h := minority_le_crossing E (ψ.occ x).card
    (fun v => a (slotName (cloudSlot ψ x v).val))
  convert h using 1
  congr 1
  unfold cloudPairs cutEdgeCount underlyingMultiset
  simp only [Multiset.filter_map, Multiset.card_map]
  congr 2
  apply Multiset.filter_congr
  intro e he
  simp only [Function.comp_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  have hb (u v b : Bool) : (u ≠ v) ↔
      ((u ≠ b ∧ ¬v ≠ b) ∨ (¬u ≠ b ∧ v ≠ b)) := by
    cases u <;> cases v <;> cases b <;> decide
  exact hb _ _ _

/-- Counting changed copies by their original variable preserves all literal slots. -/
theorem minority_sum (ψ : CNFB) (a : ℕ → Bool) :
    ∑ x ∈ usedVars ψ, (Finset.univ.filter fun v : Fin (ψ.occ x).card =>
      a (slotName (cloudSlot ψ x v).val) ≠ rounded ψ a x).card =
    (Finset.univ.filter fun p : Slot ψ =>
      a (slotName p) ≠ rounded ψ a (ψ.var p.1 p.2)).card := by
  have hx (x : ℕ) : (Finset.univ.filter fun v : Fin (ψ.occ x).card =>
      a (slotName (cloudSlot ψ x v).val) ≠ rounded ψ a x).card =
      ∑ p ∈ ψ.occ x, if a (slotName p) ≠ rounded ψ a (ψ.var p.1 p.2) then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    calc
      _ = ∑ p : ↥(ψ.occ x),
          if a (slotName p.val) ≠ rounded ψ a (ψ.var p.val.1 p.val.2) then (1 : ℕ) else 0 := by
        apply Fintype.sum_equiv (cloudSlot ψ x)
        intro v
        rw [CNFB.mem_occ.mp (cloudSlot ψ x v).property]
      _ = _ := Finset.sum_coe_sort (ψ.occ x)
        (fun p : Slot ψ => if a (slotName p) ≠ rounded ψ a (ψ.var p.1 p.2) then (1 : ℕ) else 0)
  simp_rw [hx]
  simp only [CNFB.occ]
  rw [Finset.sum_fiberwise_of_maps_to]
  · exact Finset.sum_boole _ _
  · intro p hp
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩

/-- The number of clauses of `ψ` violated by the rounded assignment is at most the number of
copied clauses violated by `a` plus the number of occurrences whose value rounding changes. -/
theorem copied_rounding (ψ : CNFB) (a : ℕ → Bool) :
    ψ.unsatCount (rounded ψ a) ≤
      ((copiedClauses ψ).filter fun c => ¬clauseSat a c).card +
      (Finset.univ.filter fun p : Slot ψ =>
        a (slotName p) ≠ rounded ψ a (ψ.var p.1 p.2)).card := by
  unfold copiedClauses
  rw [Multiset.filter_map, Multiset.card_map]
  change _ ≤ (Finset.univ.filter fun k : Fin ψ.numClauses =>
    ¬clauseSat a (fun i => (slotName (k, i), ψ.sign k i))).card + _
  unfold CNFB.unsatCount
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  by_cases h : ψ.ClauseSat (rounded ψ a) k
  · simp [h]
  · by_cases hc : ∃ i, a (slotName (k, i)) = ψ.sign k i
    · obtain ⟨i, hi⟩ := hc
      have hne : a (slotName (k, i)) ≠ rounded ψ a (ψ.var k i) := by
        intro he
        exact h ⟨i, he ▸ hi⟩
      have hs : 1 ≤ ∑ j : Fin 3,
          if a (slotName (k, j)) ≠ rounded ψ a (ψ.var k j) then (1 : ℕ) else 0 := by
        calc
          1 = (if a (slotName (k, i)) ≠ rounded ψ a (ψ.var k i) then (1 : ℕ) else 0) := by
            simp [hne]
          _ ≤ _ := Finset.single_le_sum
            (f := fun j : Fin 3 => if a (slotName (k, j)) ≠ rounded ψ a (ψ.var k j)
              then (1 : ℕ) else 0) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [h, not_false_eq_true, ite_true]
      omega
    · simp [h, clauseSat, hc]

/-- The two CNF clauses count a violated equality edge once, including parallel edges. -/
theorem equalityPairs_unsat (es : Multiset (ℕ × ℕ)) (a : ℕ → Bool) :
    ((es.bind fun e => equalityClauses e.1 e.2).filter fun c => ¬clauseSat a c).card =
      (es.filter fun e => a e.1 ≠ a e.2).card := by
  induction es using Multiset.induction_on with
  | empty => simp
  | @cons e es ih =>
    simp only [Multiset.cons_bind, Multiset.filter_add, Multiset.card_add,
      equalityClauses_unsat, ih, Multiset.filter_cons]
    by_cases h : a e.1 = a e.2 <;> simp [h]

/-- The charging bound: `min 1 h` times the number of clauses of `ψ` violated by the majority
rounding of `a` is at most the number of clauses of `reduce E ψ` violated by `a`. -/
theorem rounding_bound (E : EdgeExpanderSupply Unit) (ψ : CNFB) (a : ℕ → Bool) :
    min 1 E.h * (ψ.unsatCount (rounded ψ a) : ℝ) ≤
      ((reduce E ψ).unsatCount a : ℝ) := by
  have hcuts := Finset.sum_le_sum (fun x (_ : x ∈ usedVars ψ) => cloud_rounding E ψ a x)
  rw [← Finset.mul_sum, ← Nat.cast_sum, minority_sum] at hcuts
  have hpairs : ((allPairs E ψ).filter fun e => a e.1 ≠ a e.2).card =
      ∑ x ∈ usedVars ψ, ((cloudPairs E ψ x).filter fun e => a e.1 ≠ a e.2).card := by
    simp only [allPairs, Multiset.filter_bind, Multiset.card_bind]
    rfl
  rw [← Nat.cast_sum, ← hpairs] at hcuts
  have hsource := copied_rounding ψ a
  have hsourceR : (ψ.unsatCount (rounded ψ a) : ℝ) ≤
      (((copiedClauses ψ).filter fun c => ¬clauseSat a c).card : ℝ) +
      ((Finset.univ.filter fun p : Slot ψ =>
        a (slotName p) ≠ rounded ψ a (ψ.var p.1 p.2)).card : ℝ) := by
    exact_mod_cast hsource
  rw [reduce, formula_unsatCount, Multiset.filter_add, Multiset.card_add,
    equalityPairs_unsat, Nat.cast_add]
  have hm0 : 0 ≤ min 1 E.h := le_min (by norm_num) E.h_pos.le
  have hmul := mul_le_mul_of_nonneg_left hsourceR hm0
  have hcopy := mul_le_mul_of_nonneg_right (min_le_left 1 E.h)
    (Nat.cast_nonneg ((copiedClauses ψ).filter fun c => ¬clauseSat a c).card)
  have hminor := mul_le_mul_of_nonneg_right (min_le_right 1 E.h)
    (Nat.cast_nonneg (Finset.univ.filter fun p : Slot ψ =>
      a (slotName p) ≠ rounded ψ a (ψ.var p.1 p.2)).card)
  nlinarith

/-- Each equality edge contributes three occurrences of each endpoint. -/
theorem equalityClauses_occ (u v x : ℕ) :
    ((equalityClauses u v).map fun c =>
      (Finset.univ.filter fun i => (c i).1 = x).card).sum =
      3 * ((if u = x then 1 else 0) + (if v = x then 1 else 0)) := by
  simp only [equalityClauses, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
    Multiset.sum_zero, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  by_cases hu : u = x <;> by_cases hv : v = x <;>
    simp [hu, hv]

theorem equalityPairs_occ (es : Multiset (ℕ × ℕ)) (x : ℕ) :
    ((es.bind fun e => equalityClauses e.1 e.2).map fun c =>
      (Finset.univ.filter fun i => (c i).1 = x).card).sum =
      3 * ((es.filter fun e => e.1 = x).card + (es.filter fun e => e.2 = x).card) := by
  induction es using Multiset.induction_on with
  | empty => simp
  | @cons e es ih =>
    simp only [Multiset.cons_bind, Multiset.map_add, Multiset.sum_add,
      equalityClauses_occ, ih, Multiset.filter_cons, Multiset.card_add]
    by_cases h1 : e.1 = x <;> by_cases h2 : e.2 = x <;> simp [h1, h2] <;> omega

/-- Injective vertex numbering preserves incidence degree, with zero off the image. -/
theorem mapped_degree {n d : ℕ} (G : ConstraintGraph (Fin n) Unit)
    (hG : G.IsRegularWithLoops d) (f : Fin n → ℕ) (hf : Function.Injective f) (x : ℕ) :
    ((G.edges.map fun e => (f e.fst, f e.snd)).filter fun e => e.1 = x).card +
      ((G.edges.map fun e => (f e.fst, f e.snd)).filter fun e => e.2 = x).card =
      if ∃ v, f v = x then d else 0 := by
  simp only [Multiset.filter_map, Multiset.card_map, Function.comp_apply]
  by_cases hx : ∃ v, f v = x
  · obtain ⟨v, rfl⟩ := hx
    simp only [hf.eq_iff, exists_eq, ite_true]
    exact (degreeOn_eq_sum_adjCount G v).trans (hG v)
  · have hne : ∀ v, f v ≠ x := fun v hv => hx ⟨v, hv⟩
    simp [hne]

theorem cloudPairs_degree (E : EdgeExpanderSupply Unit) (ψ : CNFB) (x : ℕ) (p : Slot ψ) :
    ((cloudPairs E ψ x).filter fun e => e.1 = slotName p).card +
      ((cloudPairs E ψ x).filter fun e => e.2 = slotName p).card =
      if ψ.var p.1 p.2 = x then E.d else 0 := by
  have hf : Function.Injective (fun v => slotName (cloudSlot ψ x v).val) :=
    (slotName_injective ψ).comp (Subtype.val_injective.comp (cloudSlot ψ x).injective)
  rw [cloudPairs, mapped_degree _ (E.regular _) _ hf]
  have hi : (∃ v, slotName (cloudSlot ψ x v).val = slotName p) ↔ ψ.var p.1 p.2 = x := by
    constructor
    · rintro ⟨v, hv⟩
      have he := (slotName_injective ψ) hv
      exact CNFB.mem_occ.mp (he ▸ (cloudSlot ψ x v).property)
    · intro hp
      obtain ⟨v, hv⟩ := (cloudSlot ψ x).surjective ⟨p, CNFB.mem_occ.mpr hp⟩
      exact ⟨v, by rw [hv]⟩
  simp only [hi]

theorem allPairs_degree (E : EdgeExpanderSupply Unit) (ψ : CNFB) (p : Slot ψ) :
    ((allPairs E ψ).filter fun e => e.1 = slotName p).card +
      ((allPairs E ψ).filter fun e => e.2 = slotName p).card = E.d := by
  simp only [allPairs, Multiset.filter_bind, Multiset.card_bind]
  change (∑ x ∈ usedVars ψ, ((cloudPairs E ψ x).filter fun e => e.1 = slotName p).card) +
    (∑ x ∈ usedVars ψ, ((cloudPairs E ψ x).filter fun e => e.2 = slotName p).card) = _
  rw [← Finset.sum_add_distrib]
  simp_rw [cloudPairs_degree]
  have hp : ψ.var p.1 p.2 ∈ usedVars ψ := Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  simp [hp]

/-- No edge mentions a natural number that is not a copied literal slot. -/
theorem allPairs_endpoints (E : EdgeExpanderSupply Unit) (ψ : CNFB) {e : ℕ × ℕ}
    (he : e ∈ allPairs E ψ) :
    (∃ p : Slot ψ, slotName p = e.1) ∧ (∃ p : Slot ψ, slotName p = e.2) := by
  obtain ⟨x, hx, he⟩ := Multiset.mem_bind.mp he
  obtain ⟨edge, _, rfl⟩ := Multiset.mem_map.mp he
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- Every fresh variable occurs once originally and at most three times per incident edge. -/
theorem reduce_boundedOcc (E : EdgeExpanderSupply Unit) (ψ : CNFB) :
    (reduce E ψ).BoundedOcc (1 + 3 * E.d) := by
  intro x
  rw [reduce, formula_occ, Multiset.map_add, Multiset.sum_add, equalityPairs_occ]
  have hcopy : ((copiedClauses ψ).map fun c =>
      (Finset.univ.filter fun i => (c i).1 = x).card).sum ≤ 1 := by
    simp only [copiedClauses, Multiset.map_map]
    change (∑ k : Fin ψ.numClauses, (Finset.univ.filter fun i => slotName (k, i) = x).card) ≤ 1
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [← Fintype.sum_prod_type (fun p : Slot ψ => if slotName p = x then (1 : ℕ) else 0)]
    rw [Finset.sum_boole]
    apply Finset.card_le_one.mpr
    intro p hp q hq
    exact (slotName_injective ψ) ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  have hdeg : ((allPairs E ψ).filter fun e => e.1 = x).card +
      ((allPairs E ψ).filter fun e => e.2 = x).card ≤ E.d := by
    by_cases hx : ∃ p : Slot ψ, slotName p = x
    · obtain ⟨p, rfl⟩ := hx
      exact (allPairs_degree E ψ p).le
    · have h1 : (allPairs E ψ).filter (fun e => e.1 = x) = 0 := by
        apply Multiset.filter_eq_nil.mpr
        intro e he heq
        exact hx ((allPairs_endpoints E ψ he).1.imp fun p hp => hp.trans heq)
      have h2 : (allPairs E ψ).filter (fun e => e.2 = x) = 0 := by
        apply Multiset.filter_eq_nil.mpr
        intro e he heq
        exact hx ((allPairs_endpoints E ψ he).2.imp fun p hp => hp.trans heq)
      simp [h1, h2]
  omega

/-- Incidence counting gives exactly two equality clauses per expander edge. -/
theorem allPairs_card (E : EdgeExpanderSupply Unit) (ψ : CNFB) :
    2 * (allPairs E ψ).card = 3 * E.d * ψ.numClauses := by
  have hg (n : ℕ) : 2 * (E.graph n).edges.card = n * E.d := by
    have h := (E.graph n).sum_degreeOn
    have hd (v : Fin n) : (E.graph n).degreeOn v = E.d :=
      (degreeOn_eq_sum_adjCount _ v).trans (E.regular n v)
    simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      numEdges] at h
    exact h.symm
  have hocc : ∑ x ∈ usedVars ψ, (ψ.occ x).card = 3 * ψ.numClauses := by
    simp only [CNFB.occ, Finset.card_eq_sum_ones]
    rw [Finset.sum_fiberwise_of_maps_to]
    · simp [Fintype.card_prod, Nat.mul_comm]
    · intro p hp
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  simp only [allPairs, Multiset.card_bind]
  change 2 * (∑ x ∈ usedVars ψ, (cloudPairs E ψ x).card) = _
  simp only [cloudPairs, Multiset.card_map, Finset.mul_sum, hg]
  rw [← Finset.sum_mul, hocc]
  ring

/-- The blowup is a uniform constant, independent of the source occurrence counts. -/
theorem reduce_numClauses (E : EdgeExpanderSupply Unit) (ψ : CNFB) :
    (reduce E ψ).numClauses = (1 + 3 * E.d) * ψ.numClauses := by
  have he : ((allPairs E ψ).bind fun e => equalityClauses e.1 e.2).card =
      2 * (allPairs E ψ).card := by
    simp [equalityClauses, two_mul]
  simp only [reduce, formula, length_enumerate, Multiset.card_add,
    copiedClauses, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  rw [he, allPairs_card]
  ring

/-- Lift an original assignment to every occurrence copy. -/
def lifted (ψ : CNFB) (a : ℕ → Bool) (x : ℕ) : Bool :=
  if h : ∃ p : Slot ψ, slotName p = x then a (ψ.var h.choose.1 h.choose.2) else false

theorem lifted_slot (ψ : CNFB) (a : ℕ → Bool) (p : Slot ψ) :
    lifted ψ a (slotName p) = a (ψ.var p.1 p.2) := by
  have hp : ∃ q : Slot ψ, slotName q = slotName p := ⟨p, rfl⟩
  simp only [lifted, dite_eq_left hp]
  rw [(slotName_injective ψ) hp.choose_spec]

/-- Satisfying assignments extend to every equality gadget, so completeness is perfect. -/
theorem reduce_satisfiable (E : EdgeExpanderSupply Unit) (ψ : CNFB)
    (hψ : ψ.Satisfiable) : (reduce E ψ).Satisfiable := by
  obtain ⟨a, ha⟩ := hψ
  refine ⟨lifted ψ a, CNFB.unsatCount_eq_zero_iff.mp ?_⟩
  rw [reduce, formula_unsatCount, Multiset.filter_add, Multiset.card_add, equalityPairs_unsat]
  have hc : (copiedClauses ψ).filter (fun c => ¬clauseSat (lifted ψ a) c) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro c hc hbad
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hc
    obtain ⟨i, hi⟩ := ha k
    exact hbad ⟨i, by rw [lifted_slot]; exact hi⟩
  have he : (allPairs E ψ).filter (fun e => lifted ψ a e.1 ≠ lifted ψ a e.2) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro e he hbad
    obtain ⟨x, _, he⟩ := Multiset.mem_bind.mp he
    obtain ⟨edge, _, rfl⟩ := Multiset.mem_map.mp he
    apply hbad
    rw [lifted_slot, lifted_slot, CNFB.mem_occ.mp (cloudSlot ψ x edge.fst).property,
      CNFB.mem_occ.mp (cloudSlot ψ x edge.snd).property]
  simp [hc, he]

/-- The bounded-occurrence construction retains a constant fraction of every source gap. -/
theorem reduce_gap (E : EdgeExpanderSupply Unit) (ψ : CNFB) {δ : ℝ}
    (hgap : ∀ a, δ ≤ ψ.unsatFrac a) (a : ℕ → Bool) :
    min 1 E.h / (1 + 3 * E.d) * δ ≤ (reduce E ψ).unsatFrac a := by
  have h := rounding_bound E ψ a
  have hm : 0 ≤ min 1 E.h := le_min (by norm_num) E.h_pos.le
  have hD : (0 : ℝ) < 1 + 3 * E.d := by positivity
  have hd := mul_le_mul_of_nonneg_left (hgap (rounded ψ a))
    (div_nonneg hm hD.le)
  apply hd.trans
  unfold CNFB.unsatFrac
  rw [reduce_numClauses, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  calc
    min 1 E.h / (1 + 3 * E.d) * ((ψ.unsatCount (rounded ψ a) : ℝ) / ψ.numClauses) =
        (min 1 E.h * ψ.unsatCount (rounded ψ a)) / ((1 + 3 * E.d) * ψ.numClauses) :=
          div_mul_div_comm _ _ _ _
    _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)

/-- Bounded-occurrence regularization: a reduction to bounded occurrence with a linear clause
count, perfect completeness and a constant fraction of the gap, using the expander family
`exists_edgeExpanderSupply`. -/
theorem exists_boundedOccurrence_reduction :
    ∃ (B : ℕ) (c : ℝ) (r : CNFB → CNFB), 0 < c ∧
      (∀ ψ, (r ψ).BoundedOcc B) ∧
      (∀ ψ, (r ψ).numClauses = B * ψ.numClauses) ∧
      (∀ ψ, ψ.Satisfiable → (r ψ).Satisfiable) ∧
      (∀ ψ (δ : ℝ), (∀ a, δ ≤ ψ.unsatFrac a) → ∀ a, c * δ ≤ (r ψ).unsatFrac a) := by
  obtain ⟨E⟩ := exists_edgeExpanderSupply Unit
  refine ⟨1 + 3 * E.d, min 1 E.h / (1 + 3 * E.d), reduce E, ?_,
    reduce_boundedOcc E, reduce_numClauses E, reduce_satisfiable E, ?_⟩
  · exact div_pos (lt_min (by norm_num) E.h_pos) (by positivity)
  · intro ψ δ hδ a
    exact reduce_gap E ψ hδ a

end Hardness.Feige.BoundedOccurrence
