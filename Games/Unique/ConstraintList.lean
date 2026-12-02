import Mathlib.Data.Rat.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
/-!
# Unique-games constraint lists and weighted instances

Elementary combinatorics of unique-games instances, in several encodings.

* `Constraint`: a directed constraint `u → v` with a permutation `π` of the alphabet, satisfied by
  `ℓ` iff `π (ℓ u) = ℓ v`.  Instances are lists (or multisets) of constraints with value the
  fraction satisfied; the value is invariant under global alphabet relabeling, list reordering
  and vertex renaming, behaves as a weighted average under concatenation, and is preserved by
  uniform replication.  Optima (`maximizer`, `opt`) and weighted instances by replication
  (`WInstance`, `explode`) are built on top.
* `UGConstraint` and `UGInstance`: constraints with an `Equiv` permutation, conjugation,
  reversal and composition along paths, and finite weighted families with real value and
  optimum, invariant under conjugation and reversal.
* `UG`: instances with an abstract edge type, constraint maps `Label → Label` (not required to be
  bijections) and `NNReal` weights, their disjoint-sum (block) composition, and the formula for
  the optimum of a block instance as a weighted average of the component optima.
* Weighted averages: averaging bounds against the optimum, the centering identity, and the
  weighted variance (Huygens) decomposition.
-/
namespace Games.Unique

variable {V α : Type*}

/-- A directed unique-constraint between two vertices `u → v`
    specified by a permutation `π` on the alphabet `α`. -/
structure Constraint (V α : Type*) where
  u : V
  v : V
  π : Equiv.Perm α

/-- A labeling `ℓ : V → α` satisfies a constraint `c : Constraint V α`
    iff `π (ℓ u) = ℓ v`. -/
def satisfied (ℓ : V → α) (c : Constraint V α) : Prop :=
  c.π (ℓ c.u) = ℓ c.v

/-- Conjugate a constraint by a global alphabet relabeling `σ : α ≃ α`. -/
def relabelConstraint (σ : Equiv.Perm α) (c : Constraint V α) : Constraint V α where
  u := c.u
  v := c.v
  -- π' := σ ∘ π ∘ σ⁻¹
  π := σ.symm.trans (c.π.trans σ)

/-- **Alphabet relabel invariance (single constraint)**:
Applying the alphabet permutation `σ` to a labeling and conjugating the
constraint by `σ` preserves satisfaction. -/
lemma satisfied_relabel (σ : Equiv.Perm α) (ℓ : V → α) (c : Constraint V α) :
  satisfied (fun v => σ (ℓ v)) (relabelConstraint σ c) ↔
  satisfied ℓ c := by
  dsimp [satisfied, relabelConstraint]
  constructor
  · intro h
    have := congrArg σ.symm h
    simpa [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using this
  · intro h
    have := congrArg σ h
    simpa [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using this

/-!
## Instances as lists of constraints

We count satisfied constraints, define a normalized value, and lift the relabeling invariance to
instances.
-/

section Lists

variable [DecidableEq α]

/-- Satisfaction of a `Constraint` is decidable when the alphabet has decidable equality. -/
instance decidableSatisfied (ℓ : V → α) (c : Constraint V α) : Decidable (satisfied ℓ c) :=
  inferInstanceAs (Decidable (c.π (ℓ c.u) = ℓ c.v))

/-- Count how many constraints in a list are satisfied by `ℓ`.
We define it by primitive recursion to make proofs by induction pleasant. -/
def satCount (ℓ : V → α) : List (Constraint V α) → Nat
  | []        => 0
  | c :: L    => satCount ℓ L + (if satisfied ℓ c then 1 else 0)

/-- Normalized value (fraction of satisfied constraints) as a rational number.
For the empty instance we set value to `0`. -/
def value (ℓ : V → α) (L : List (Constraint V α)) : ℚ :=
  if L.length = 0 then 0
  else (satCount ℓ L : ℚ) / (L.length : ℚ)

/-- Helper lemma: relabeling preserves the raw satisfaction count over lists. -/
lemma satCount_relabel_map
  (σ : Equiv.Perm α) (ℓ : V → α) :
  ∀ L, satCount (fun v => σ (ℓ v)) (L.map (relabelConstraint σ)) = satCount ℓ L
  | [] => by simp [satCount]
  | c :: L =>
    have ih := satCount_relabel_map σ ℓ L
    have hiff :
      satisfied (fun v => σ (ℓ v)) (relabelConstraint σ c) ↔ satisfied ℓ c :=
      satisfied_relabel σ ℓ c
    by
      by_cases h : satisfied ℓ c
      · have h' : satisfied (fun v => σ (ℓ v)) (relabelConstraint σ c) :=
          (hiff.mpr h)
        simp [satCount, List.map, ih, h, h']
      · have h' : ¬ satisfied (fun v => σ (ℓ v)) (relabelConstraint σ c) := by
          intro h1; exact h (hiff.mp h1)
        simp [satCount, List.map, ih, h, h']

/-- **Alphabet relabel invariance (instances):**
The fraction of satisfied constraints is invariant under globally relabeling
both the alphabet and every constraint by the same permutation. -/
lemma value_relabel_map (σ : Equiv.Perm α) (ℓ : V → α)
  (L : List (Constraint V α)) :
  value (fun v => σ (ℓ v)) (L.map (relabelConstraint σ)) = value ℓ L := by
  by_cases h : L.length = 0
  · -- empty list: both values are `0`
    have : (L.map (relabelConstraint σ)).length = 0 := by simp [List.length_map, h]
    simp [value, h, this]
  · -- nonempty list: `map` preserves the count and the length
    have : (L.map (relabelConstraint σ)).length = L.length := by
      simp [List.length_map]
    simp [value, h, this, satCount_relabel_map σ ℓ L]

/-!
### Reordering invariance

`value` depends only on the multiset of constraints, not their order.
-/

/-- `satCount` equals the length of the filter by the satisfaction predicate. -/
lemma satCount_eq_length_filter (ℓ : V → α) :
  ∀ L, satCount ℓ L = (L.filter (fun c => decide (satisfied ℓ c))).length
  | [] => by simp [satCount]
  | c :: L =>
    by
      by_cases h : satisfied ℓ c
      · have ih := satCount_eq_length_filter ℓ L
        simp [satCount, ih, h, decide_eq_true]
      · have ih := satCount_eq_length_filter ℓ L
        simp [satCount, ih, h, decide_eq_false]

/-- `satCount` is invariant under list permutation. -/
lemma satCount_perm (ℓ : V → α) {L L' : List (Constraint V α)}
  (h : L.Perm L') : satCount ℓ L = satCount ℓ L' := by
  -- Filter preserves permutations, so lengths of filtered lists coincide.
  have h' : (L.filter (fun c => decide (satisfied ℓ c))).Perm
            (L'.filter (fun c => decide (satisfied ℓ c))) := h.filter _
  simpa [satCount_eq_length_filter] using h'.length_eq

/-- `value` is invariant under list permutation. -/
lemma value_perm (ℓ : V → α) {L L' : List (Constraint V α)}
  (h : L.Perm L') : value ℓ L = value ℓ L' := by
  have hlen : L.length = L'.length := h.length_eq
  by_cases h0 : L.length = 0
  · have h0' : L'.length = 0 := by rw [← hlen]; exact h0
    simp [value, h0, h0']
  · have h0' : L'.length ≠ 0 := by rw [← hlen]; exact h0
    simp [value, h0', satCount_perm ℓ h, hlen]

/-!
### Vertex relabel invariance

Renaming vertices by a permutation `τ : V ≃ V` preserves satisfaction and value.
-/

/-- Rename the endpoints of a constraint by a vertex permutation. -/
def renameVertices (τ : Equiv V V) (c : Constraint V α) : Constraint V α :=
{ u := τ c.u, v := τ c.v, π := c.π }

omit [DecidableEq α] in
/-- Satisfaction is preserved under vertex renaming provided we pull back the labeling. -/
lemma satisfied_renameVertices (τ : Equiv V V) (ℓ : V → α) (c : Constraint V α) :
  satisfied (fun x => ℓ (τ.symm x)) (renameVertices τ c) ↔ satisfied ℓ c := by
  dsimp [satisfied, renameVertices]
  constructor
  · intro h
    simpa [Equiv.symm_apply_apply] using h
  · intro h
    simpa [Equiv.symm_apply_apply] using h

/-- `satCount` is preserved by mapping `renameVertices τ` and pulling back the labeling. -/
lemma satCount_renameVertices_map
  (τ : Equiv V V) (ℓ : V → α) :
  ∀ L, satCount (fun x => ℓ (τ.symm x)) (L.map (renameVertices τ)) = satCount ℓ L
  | [] => by simp [satCount]
  | c :: L =>
    have ih := satCount_renameVertices_map τ ℓ L
    have hiff := satisfied_renameVertices τ ℓ c
    by
      by_cases h : satisfied ℓ c
      · have : satisfied (fun x => ℓ (τ.symm x)) (renameVertices τ c) := hiff.mpr h
        simp [satCount, ih]
        rw [ite_eq_left h, ite_eq_left this]
      · have : ¬ satisfied (fun x => ℓ (τ.symm x)) (renameVertices τ c) := by
          intro hs; exact h (hiff.mp hs)
        simp [satCount, ih]
        rw [ite_eq_right h, ite_eq_right this]

/-- Vertex relabel invariance for `value`. -/
lemma value_renameVertices_map (τ : Equiv V V) (ℓ : V → α) (L : List (Constraint V α)) :
  value (fun x => ℓ (τ.symm x)) (L.map (renameVertices τ)) = value ℓ L := by
  by_cases h : L.length = 0
  · have : (L.map (renameVertices τ)).length = 0 := by simp [List.length_map, h]
    simp [value, h, this]
  · have : (L.map (renameVertices τ)).length = L.length := by
      simp [List.length_map]
    simp [value, h, this, satCount_renameVertices_map τ ℓ L]

end Lists

variable {V α : Type*}
section Lists
variable [DecidableEq α]

/-! ## Concatenation laws -/

lemma satCount_append (ℓ : V → α) :
  ∀ L L' : List (Constraint V α),
    satCount ℓ (L ++ L') = satCount ℓ L + satCount ℓ L'
  | [], L' => by simp [satCount]
  | c :: L, L' =>
    by
      have ih := satCount_append ℓ L L'
      by_cases h : satisfied ℓ c
      · simp [satCount, ih, h]
        ac_rfl
      · simp [satCount, ih, h]

@[simp] lemma value_nil (ℓ : V → α) :
  value ℓ ([] : List (Constraint V α)) = 0 := by
  simp [value]

@[simp] lemma value_append_nil (ℓ : V → α) (L : List (Constraint V α)) :
  value ℓ (L ++ []) = value ℓ L := by
  by_cases h : L.length = 0
  · simp [value, h]
  · simp [value, h]

@[simp] lemma value_nil_append (ℓ : V → α) (L : List (Constraint V α)) :
  value ℓ ([] ++ L) = value ℓ L := by simp

lemma value_eq_div_of_ne_zero (ℓ : V → α) (L : List (Constraint V α))
  (h : L.length ≠ 0) :
  value ℓ L = (satCount ℓ L : ℚ) / (L.length : ℚ) := by
  simp [value, h]

/-- Weighted-average decomposition for append, valid when both parts are nonempty. -/
lemma value_append_weighted
  (ℓ : V → α) (L L' : List (Constraint V α))
  (hL  : L.length  ≠ 0)
  (hL' : L'.length ≠ 0) :
  value ℓ (L ++ L') =
    ((L.length  : ℚ) / ((L.length + L'.length : Nat) : ℚ)) * value ℓ L +
    ((L'.length : ℚ) / ((L.length + L'.length : Nat) : ℚ)) * value ℓ L' := by
  have hsum0_nat : L.length + L'.length ≠ 0 := by
    intro h0
    have hL0 := (Nat.add_eq_zero_iff.mp h0).1
    exact hL hL0
  have hsum0 : ((L.length + L'.length : Nat) : ℚ) ≠ 0 := by exact_mod_cast hsum0_nat
  have hL0q  : (L.length  : ℚ) ≠ 0 := by exact_mod_cast hL
  have hL0q' : (L'.length : ℚ) ≠ 0 := by exact_mod_cast hL'

  have hLenAppend_ne : (L ++ L').length ≠ 0 := by
    rw [List.length_append]
    exact hsum0_nat
  have hValAppend :
    value ℓ (L ++ L') = (satCount ℓ (L ++ L') : ℚ) / ((L ++ L').length : ℚ) := by
    rw [value]
    simp only [ite_eq_right_iff]
    intro hEq
    exfalso
    exact hLenAppend_ne hEq
  have hValL  : value ℓ L  = (satCount ℓ L  : ℚ) / (L.length  : ℚ) := by
    simp [value, hL]
  have hValL' : value ℓ L' = (satCount ℓ L' : ℚ) / (L'.length : ℚ) := by
    simp [value, hL']

  -- Reduce the RHS to `(satCount L + satCount L') / (length L + length L')`
  have hpartL :
    ((L.length : ℚ) / ((L.length + L'.length : Nat) : ℚ)) *
      ((satCount ℓ L : ℚ) / (L.length : ℚ))
      = (satCount ℓ L : ℚ) / ((L.length + L'.length : Nat) : ℚ) := by
    field_simp [hL0q, hsum0]
  have hpartR :
    ((L'.length : ℚ) / ((L.length + L'.length : Nat) : ℚ)) *
      ((satCount ℓ L' : ℚ) / (L'.length : ℚ))
      = (satCount ℓ L' : ℚ) / ((L.length + L'.length : Nat) : ℚ) := by
    field_simp [hL0q', hsum0]
  have hadd_div :
    (satCount ℓ L : ℚ) / ((L.length + L'.length : Nat) : ℚ) +
    (satCount ℓ L' : ℚ) / ((L.length + L'.length : Nat) : ℚ)
      = ((satCount ℓ L : ℚ) + (satCount ℓ L' : ℚ)) /
        ((L.length + L'.length : Nat) : ℚ) := by
    simpa using (add_div (satCount ℓ L : ℚ) (satCount ℓ L' : ℚ)
      ((L.length + L'.length : Nat) : ℚ)).symm

  have hSatAppend :
    (satCount ℓ (L ++ L') : ℚ)
      = (satCount ℓ L + satCount ℓ L' : Nat) := by
    exact_mod_cast (satCount_append ℓ L L')
  have hLenAppend :
    ((L ++ L').length : ℚ)
      = ((L.length + L'.length : Nat) : ℚ) := by
    simp [List.length_append]

  calc
    value ℓ (L ++ L') = (satCount ℓ (L ++ L') : ℚ) / ((L ++ L').length : ℚ) := by
      simp [hValAppend]
    _ = ((satCount ℓ L : ℚ) + (satCount ℓ L' : ℚ)) /
        ((L.length + L'.length : Nat) : ℚ) := by
      simp [hSatAppend, Nat.cast_add]
    _ = ((L.length : ℚ) / ((L.length + L'.length : Nat) : ℚ)) * value ℓ L +
        ((L'.length : ℚ) / ((L.length + L'.length : Nat) : ℚ)) * value ℓ L' := by
      rw [hValL, hValL', hpartL, hpartR, hadd_div]

/-- Equivalent “weighted sum over total length” form, again with both sides nonempty. -/
lemma value_append_weighted_alt
  (ℓ : V → α) (L L' : List (Constraint V α))
  (hL  : L.length  ≠ 0)
  (hL' : L'.length ≠ 0) :
  value ℓ (L ++ L') =
    ( (L.length  : ℚ) * value ℓ L +
      (L'.length : ℚ) * value ℓ L' ) /
    ((L.length + L'.length : Nat) : ℚ) := by
  have hsum0_nat : L.length + L'.length ≠ 0 := by
    intro h0
    exact hL ((Nat.add_eq_zero_iff.mp h0).1)
  have hsum0 : ((L.length + L'.length : Nat) : ℚ) ≠ 0 := by exact_mod_cast hsum0_nat
  have := value_append_weighted (ℓ) L L' hL hL'
  rw [this]
  field_simp [hsum0]

/-! ## Integer “weights” via uniform replication -/

/-- Replicate every constraint of the list `k` times, keeping the order. -/
def expandBy (k : Nat) : List (Constraint V α) → List (Constraint V α)
  | []      => []
  | c :: L  => List.replicate k c ++ expandBy k L

omit [DecidableEq α] in
lemma length_expandBy (k : Nat) :
  ∀ L : List (Constraint V α),
    (expandBy k L).length = k * L.length
  | []      => by simp [expandBy]
  | _ :: L  =>
    by
      simp [expandBy, List.length_append, List.length_replicate, length_expandBy k L, Nat.mul_succ]
      ac_rfl

lemma satCount_replicate (ℓ : V → α) (c : Constraint V α) :
  ∀ k, satCount ℓ (List.replicate k c) =
        (if satisfied ℓ c then k else 0)
  | 0     => by simp [satCount]
  | k+1   =>
    by
      rw [List.replicate_succ, satCount, satCount_replicate ℓ c k]
      split_ifs <;> omega

lemma satCount_expandBy (k : Nat) (ℓ : V → α) :
  ∀ L, satCount ℓ (expandBy k L) = k * satCount ℓ L
  | []      => by simp [expandBy, satCount]
  | c :: L  =>
    by
      have ih := satCount_expandBy k ℓ L
      by_cases h : satisfied ℓ c
      · simp [expandBy, satCount_append, ih, satCount_replicate ℓ c k, h, satCount, Nat.mul_succ]
        ac_rfl
      · simp [expandBy, satCount_append, ih, satCount_replicate ℓ c k, h, satCount]

/-- Replicating every constraint `k` times preserves `value` when `k ≠ 0`. -/
lemma value_expandBy (k : Nat) (hk : k ≠ 0) (ℓ : V → α)
  (L : List (Constraint V α)) :
  value ℓ (expandBy k L) = value ℓ L := by
  by_cases hL : L.length = 0
  · -- both sides are `0`
    have : (expandBy k L).length = 0 := by simp [length_expandBy, hL]
    simp [value, hL, this]
  · have hLenExp : (expandBy k L).length ≠ 0 := by
      have : (expandBy k L).length = k * L.length := length_expandBy k L
      have : (k * L.length : Nat) ≠ 0 := Nat.mul_ne_zero hk hL
      simpa [length_expandBy] using this
    -- cancel the factor `k`
    have h1 := value_eq_div_of_ne_zero (ℓ) (expandBy k L) hLenExp
    have h2 := value_eq_div_of_ne_zero (ℓ) L hL
    have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    calc
      value ℓ (expandBy k L)
          = (satCount ℓ (expandBy k L) : ℚ) / ((expandBy k L).length : ℚ) := by simp [h1]
      _ = ((k * satCount ℓ L : Nat) : ℚ) / ((k * L.length : Nat) : ℚ) := by
            simp [satCount_expandBy, length_expandBy]
      _ = ((k : ℚ) * (satCount ℓ L : ℚ)) / ((k : ℚ) * (L.length : ℚ)) := by
            simp [Nat.cast_mul]
      _ = (satCount ℓ L : ℚ) / (L.length : ℚ) := by
            rw [mul_div_mul_left _ _ hkq]
      _ = value ℓ L := by simp [h2]

end Lists

variable {V α : Type*}
section Lists
variable [DecidableEq α]

/-!
## Bounds, and `value` on multisets

Since `value` is invariant under permutation of the list (`value_perm`), it descends to
multisets of constraints.
-/

/-! ## Basic bounds for lists -/

/-- `satCount` is always at most the total length. -/
lemma satCount_le_length (ℓ : V → α) :
  ∀ L : List (Constraint V α), satCount ℓ L ≤ L.length
  | [] => by simp [satCount]
  | c :: L =>
    by
      have ih := satCount_le_length ℓ L
      by_cases h : satisfied ℓ c
      · simp [satCount, h]
        omega
      · simp [satCount, h]
        omega

/-- Nonnegativity of `value` for lists (always a ratio of naturals). -/
lemma value_nonneg (ℓ : V → α) (L : List (Constraint V α)) :
  0 ≤ value ℓ L := by
  by_cases h : L.length = 0
  · simp [value, h]
  · simp [value, h]
    have : (0 : ℚ) ≤ (satCount ℓ L : ℚ) / (L.length : ℚ) := by
      apply Rat.div_nonneg
      · exact Nat.cast_nonneg _
      · exact Nat.cast_nonneg _
    exact this

/-- Upper bound `value ≤ 1` for lists. -/
lemma value_le_one (ℓ : V → α) (L : List (Constraint V α)) :
  value ℓ L ≤ 1 := by
  by_cases h : L.length = 0
  · simp [value, h]
  · simp [value, h]
    have hsat := satCount_le_length ℓ L
    have hpos : 0 < (L.length : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hle : (satCount ℓ L : ℚ) ≤ (L.length : ℚ) := Nat.cast_le.mpr hsat
    calc (satCount ℓ L : ℚ) / (L.length : ℚ)
        ≤ (L.length : ℚ) / (L.length : ℚ) := by
          gcongr
      _ = 1 := by field_simp

/-! ## Lifting `value` to multisets -/

/-- `value` defined on multisets of constraints (well-defined via permutation invariance). -/
def valueMS (ℓ : V → α) : Multiset (Constraint V α) → ℚ :=
  Quot.lift (fun L : List (Constraint V α) => value ℓ L)
    (by
      intro L L' h
      exact value_perm ℓ h
    )

@[simp] lemma valueMS_ofList (ℓ : V → α) (L : List (Constraint V α)) :
  valueMS ℓ (Quot.mk _ L) = value ℓ L := rfl

@[simp] lemma valueMS_zero (ℓ : V → α) :
  valueMS ℓ (0 : Multiset (Constraint V α)) = 0 := by
  -- `0` is represented by the empty list
  simpa using (valueMS_ofList ℓ ([] : List (Constraint V α)))

end Lists

variable {V α : Type*}

section Optimum

open Classical
set_option maxHeartbeats 0

variable [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] [Nonempty α]

/-! ## Optimal labelings for multisets of constraints -/

/-- A labeling that attains the maximum of `valueMS · C` over all labelings. -/
noncomputable def maximizer (C : Multiset (Constraint V α)) : V → α :=
  Classical.choose <|
    Finset.exists_max_image
      (s := (Finset.univ : Finset (V → α)))
      (f := fun ℓ => valueMS ℓ C)
      (by have : Nonempty (V → α) := inferInstance
          exact Finset.univ_nonempty)

/-- The optimum objective value on a multiset of constraints. -/
noncomputable def opt (C : Multiset (Constraint V α)) : ℚ :=
  valueMS (maximizer (V:=V) (α:=α) C) C

/-- The `maximizer C` is (trivially) among all labelings. -/
lemma maximizer_mem_univ (C : Multiset (Constraint V α)) :
  maximizer (V:=V) (α:=α) C ∈ (Finset.univ : Finset (V → α)) := by
  classical
  obtain ⟨hmem, _⟩ :=
    Classical.choose_spec <|
      Finset.exists_max_image
        (s := (Finset.univ : Finset (V → α)))
        (f := fun ℓ => valueMS ℓ C)
        (by simp)
  simp

/-- Characterization of optimality: `maximizer C` dominates every labeling on `valueMS · C`. -/
lemma maximizer_is_max (C : Multiset (Constraint V α)) :
  ∀ {ℓ : V → α}, valueMS ℓ C ≤ valueMS (maximizer (V:=V) (α:=α) C) C := by
  classical
  obtain ⟨hmem, hmax⟩ :=
    Classical.choose_spec <|
      Finset.exists_max_image
        (s := (Finset.univ : Finset (V → α)))
        (f := fun ℓ => valueMS ℓ C)
        (by simp)
  intro ℓ
  have : ℓ ∈ (Finset.univ : Finset (V → α)) := by simp
  exact hmax ℓ this

/-- Every labeling's value is at most `opt C`. -/
lemma valueMS_le_opt (C : Multiset (Constraint V α)) (ℓ : V → α) :
  valueMS ℓ C ≤ opt (V:=V) (α:=α) C := by
  classical
  simpa [opt] using (maximizer_is_max (V:=V) (α:=α) C : valueMS ℓ C ≤ _)

/-- There exists a labeling achieving `opt C`. (Witness is `maximizer C`.) -/
lemma exists_maximizing_labeling (C : Multiset (Constraint V α)) :
  ∃ ℓ : V → α, opt (V:=V) (α:=α) C = valueMS ℓ C ∧
    ∀ ℓ', valueMS ℓ' C ≤ valueMS ℓ C := by
  classical
  refine ⟨maximizer (V:=V) (α:=α) C, ?_, ?_⟩
  · rfl
  · intro ℓ'
    simpa [opt] using (maximizer_is_max (V:=V) (α:=α) C : valueMS ℓ' C ≤ _)

/-- The optimum of the empty instance is zero. -/
@[simp] lemma opt_zero :
  opt (V:=V) (α:=α) (0 : Multiset (Constraint V α)) = 0 := by
  classical
  -- `valueMS` is `0` on the empty multiset, for every labeling.
  simp [opt, valueMS_zero]

/-- Trivial lower bound: `0 ≤ opt C` using the existence of a maximizer. -/
lemma opt_nonneg (C : Multiset (Constraint V α)) :
  0 ≤ opt (V:=V) (α:=α) C := by
  classical
  simp only [opt, valueMS]
  apply Quot.inductionOn (motive := fun q =>
    0 ≤ Quot.lift (value (maximizer q)) (fun L L' h => value_perm (maximizer q) h) q) C
  intro L
  exact value_nonneg (maximizer (V:=V) (α:=α) (Quot.mk _ L)) L

end Optimum

variable {V α : Type*}

section Bounds

open Classical
set_option maxHeartbeats 0

variable [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] [Nonempty α]

/-! ## Unit-interval bounds for `valueMS` and `opt` -/

omit [Fintype V] [DecidableEq V] [Fintype α] [Nonempty α] in
/-- Nonnegativity of `valueMS` for any labeling and multiset of constraints. -/
lemma valueMS_nonneg (ℓ : V → α) (C : Multiset (Constraint V α)) :
  0 ≤ valueMS ℓ C := by
  classical
  simp only [valueMS]
  apply Quot.inductionOn (motive := fun q => 0 ≤ Quot.lift (value ℓ) (fun L L' h => value_perm ℓ h) q) C
  intro L
  exact value_nonneg ℓ L

omit [Fintype V] [DecidableEq V] [Fintype α] [Nonempty α] in
/-- Upper bound `valueMS ≤ 1` for any labeling and multiset. -/
lemma valueMS_le_one (ℓ : V → α) (C : Multiset (Constraint V α)) :
  valueMS ℓ C ≤ 1 := by
  classical
  simp only [valueMS]
  apply Quot.inductionOn (motive := fun q => Quot.lift (value ℓ) (fun L L' h => value_perm ℓ h) q ≤ 1) C
  intro L
  exact value_le_one ℓ L

/-- The optimum objective value is at most `1`. -/
lemma opt_le_one (C : Multiset (Constraint V α)) :
  opt (V:=V) (α:=α) C ≤ 1 := by
  classical
  -- `opt C = valueMS (maximizer C) C`, and each `valueMS` is ≤ 1.
  simpa [opt] using valueMS_le_one (V:=V) (α:=α) (maximizer (V:=V) (α:=α) C) C

/-- Bundled unit-interval bound: `0 ≤ opt C ≤ 1`. -/
lemma opt_mem_unit_interval (C : Multiset (Constraint V α)) :
  opt (V:=V) (α:=α) C ∈ Set.Icc (0 : ℚ) 1 :=
  ⟨opt_nonneg (V:=V) (α:=α) C, opt_le_one (V:=V) (α:=α) C⟩

end Bounds

open Classical
set_option maxHeartbeats 0

variable {V α : Type*}
variable [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] [Nonempty α]

/-! ## Weighted instances by replication -/

/-- A (finitely-supported) weighted instance encoded as a list of `(constraint, weight)` pairs. -/
abbrev WInstance (V α : Type*) := List (Constraint V α × ℕ)

/-- Explode a weighted instance to an unweighted multiset by replicating constraints. -/
def explode : WInstance V α → Multiset (Constraint V α)
  | []        => 0
  | (p :: Ws) => Multiset.replicate p.2 p.1 + explode Ws

omit [Fintype V] [DecidableEq V] [Fintype α] [Nonempty α] [DecidableEq α] in
@[simp] lemma explode_nil : explode (V:=V) (α:=α) ([] : WInstance V α) = 0 := rfl

omit [Fintype V] [DecidableEq V] [Fintype α] [Nonempty α] [DecidableEq α] in
@[simp] lemma explode_cons (p : Constraint V α × ℕ) (Ws : WInstance V α) :
    explode (V:=V) (α:=α) (p :: Ws) =
      Multiset.replicate p.2 p.1 + explode Ws := rfl

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] [Nonempty α] in
lemma explode_append (A B : WInstance V α) :
    explode (V:=V) (α:=α) (A ++ B) = explode A + explode B := by
  induction A with
  | nil =>
      simp
  | @cons p A ih =>
      simp [ih, explode, List.cons_append, add_assoc]

/-- The weighted objective is just the multiset objective on the exploded multiset. -/
def valueW (ℓ : V → α) (W : WInstance V α) : ℚ :=
  valueMS ℓ (explode (V:=V) (α:=α) W)

/-- The optimal value for a weighted instance is the optimal multiset value after explosion. -/
noncomputable def optW (W : WInstance V α) : ℚ :=
  opt (V:=V) (α:=α) (explode (V:=V) (α:=α) W)

/-! Basic properties inherited from the multiset objective. -/
omit [Fintype V] [DecidableEq V] [Fintype α] [Nonempty α] in
lemma valueW_nonneg (ℓ : V → α) (W : WInstance V α) :
    0 ≤ valueW (V:=V) (α:=α) ℓ W := by
  simpa [valueW] using
    (valueMS_nonneg (V:=V) (α:=α) ℓ (explode (V:=V) (α:=α) W))

omit [Fintype V] [DecidableEq V] [Fintype α] [Nonempty α] in
lemma valueW_le_one (ℓ : V → α) (W : WInstance V α) :
    valueW (V:=V) (α:=α) ℓ W ≤ 1 := by
  simpa [valueW] using
    (valueMS_le_one (V:=V) (α:=α) ℓ (explode (V:=V) (α:=α) W))

lemma optW_nonneg (W : WInstance V α) :
    0 ≤ optW (V:=V) (α:=α) W := by
  simpa [optW] using
    (opt_nonneg (V:=V) (α:=α) (explode (V:=V) (α:=α) W))

lemma optW_le_one (W : WInstance V α) :
    optW (V:=V) (α:=α) W ≤ 1 := by
  simpa [optW] using
    (opt_le_one (V:=V) (α:=α) (explode (V:=V) (α:=α) W))

lemma optW_mem_unit_interval (W : WInstance V α) :
    optW (V:=V) (α:=α) W ∈ Set.Icc (0 : ℚ) 1 := by
  simpa [optW] using
    (opt_mem_unit_interval (V:=V) (α:=α) (explode (V:=V) (α:=α) W))

open Classical
set_option maxHeartbeats 0

variable {V α : Type*}
variable [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

/-! ## Total weight and integer scaling of weighted instances -/

/-- Total weight of a weighted instance. -/
def totalWeight : WInstance V α → ℕ
  | []        => 0
  | (p :: Ws) => p.2 + totalWeight Ws

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
@[simp] lemma totalWeight_nil :
    totalWeight (V:=V) (α:=α) ([] : WInstance V α) = 0 := rfl

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
@[simp] lemma totalWeight_cons (p : Constraint V α × ℕ) (Ws : WInstance V α) :
    totalWeight (V:=V) (α:=α) (p :: Ws) = p.2 + totalWeight Ws := rfl

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
lemma totalWeight_append (A B : WInstance V α) :
    totalWeight (V:=V) (α:=α) (A ++ B) = totalWeight A + totalWeight B := by
  induction A with
  | nil => simp
  | @cons p A ih => simp [ih, add_comm, add_left_comm]

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
/-- Cardinality of the exploded multiset equals total weight. -/
lemma explode_card (W : WInstance V α) :
    (explode (V:=V) (α:=α) W).card = totalWeight (V:=V) (α:=α) W := by
  induction W with
  | nil => simp [explode, totalWeight]
  | @cons p W ih =>
      simp [explode, totalWeight, ih]

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
/-- `explode W = 0` iff the total weight is zero. -/
lemma explode_eq_zero_iff (W : WInstance V α) :
    explode (V:=V) (α:=α) W = (0 : Multiset (Constraint V α))
      ↔ totalWeight (V:=V) (α:=α) W = 0 := by
  constructor
  · intro h
    have hc : (explode (V:=V) (α:=α) W).card = 0 := by simp [h]
    simpa [explode_card] using hc
  · intro h
    have hc : (explode (V:=V) (α:=α) W).card = 0 := by simp [explode_card, h]
    exact Multiset.card_eq_zero.mp hc

/-- Multiply all weights by a fixed natural. -/
def scaleW (k : ℕ) : WInstance V α → WInstance V α
  | []        => []
  | (p :: Ws) => (p.1, k * p.2) :: scaleW k Ws

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
@[simp] lemma scaleW_nil (k : ℕ) :
    scaleW (V:=V) (α:=α) k ([] : WInstance V α) = [] := rfl

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
@[simp] lemma scaleW_cons (k : ℕ) (p : Constraint V α × ℕ) (Ws : WInstance V α) :
    scaleW (V:=V) (α:=α) k (p :: Ws) =
      (p.1, k * p.2) :: scaleW (V:=V) (α:=α) k Ws := rfl

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
/-- Helper: splitting replication across addition of counts. -/
lemma replicate_add (m n : ℕ) (c : Constraint V α) :
    Multiset.replicate (m + n) c
      = Multiset.replicate m c + Multiset.replicate n c := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.succ_add, Multiset.replicate_succ, Multiset.replicate_succ, ih]
      rw [Multiset.cons_add]

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
/-- Helper: `k`-fold addition of a replication equals replication by `k * n`. -/
lemma nsmul_replicate (k n : ℕ) (c : Constraint V α) :
    k • (Multiset.replicate n c) = Multiset.replicate (k * n) c := by
  induction k with
  | zero => simp
  | succ k ih =>
      -- `(k+1)•s = s + k•s`, and `replicate` respects addition of counts
      rw [succ_nsmul, ih, Nat.succ_mul, replicate_add, add_comm]

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
/-- Explosion commutes with integer scaling of weights. -/
lemma explode_scale (k : ℕ) (W : WInstance V α) :
    explode (V:=V) (α:=α) (scaleW (V:=V) (α:=α) k W) = k • explode (V:=V) (α:=α) W := by
  induction W with
  | nil => simp [explode, scaleW]
  | @cons p W ih =>
      rcases p with ⟨c, w⟩
      simp [explode, scaleW, ih, nsmul_replicate]

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
/-- Total weight scales by `k`. -/
lemma totalWeight_scale (k : ℕ) (W : WInstance V α) :
    totalWeight (V:=V) (α:=α) (scaleW (V:=V) (α:=α) k W) = k * totalWeight (V:=V) (α:=α) W := by
  induction W with
  | nil => simp [scaleW, totalWeight]
  | @cons p W ih =>
      rcases p with ⟨c, w⟩
      simp [scaleW, totalWeight, ih, Nat.mul_add]

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
/-- As a corollary, the exploded cardinality scales by `k`. -/
lemma explode_card_scale (k : ℕ) (W : WInstance V α) :
    (explode (V:=V) (α:=α) (scaleW (V:=V) (α:=α) k W)).card
      = k * (explode (V:=V) (α:=α) W).card := by
  -- both sides are the (scaled) total weights
  simp [explode_card, totalWeight_scale]

end Games.Unique

/-!
## Unique-Games style constraints: permutation invariances

We model a constraint as an edge `(u,v)` together with a permutation `π : α ≃ α`
and say a labeling `f : V → α` satisfies it iff `π (f u) = f v`.

We prove:
* Conjugation invariance under relabeling by `σ : α ≃ α`.
* Composition along paths.
* Inverse/edge-reversal equivalence.
-/

namespace Games.Unique

variable {V α : Type*}

/-- A Unique-Games style constraint: from `u` to `v` with permutation `π`. -/
structure UGConstraint (V α : Type*) where
  u : V
  v : V
  pi : α ≃ α

namespace UGConstraint

/-- Extensionality for UGConstraint: two constraints are equal if all fields are equal. -/
@[ext]
theorem ext {V α : Type*} {c1 c2 : UGConstraint V α} (hu : c1.u = c2.u) (hv : c1.v = c2.v) (hpi : c1.pi = c2.pi) :
    c1 = c2 := by
  cases c1
  cases c2
  simp_all

/-- Satisfaction of a constraint by a labeling `f`. -/
def sat {V α : Type*} (c : UGConstraint V α) (f : V → α) : Prop :=
  c.pi (f c.u) = f c.v

@[simp] lemma sat_iff (c : UGConstraint V α) (f : V → α) :
    c.sat f ↔ c.pi (f c.u) = f c.v := Iff.rfl

/-- Satisfaction of a `UGConstraint` is decidable when the alphabet has decidable equality. -/
instance satDecidable {V α : Type*} [DecidableEq α] (c : UGConstraint V α) (f : V → α) :
    Decidable (c.sat f) :=
  inferInstanceAs (Decidable (c.pi (f c.u) = f c.v))

/-- Conjugation of a permutation by `σ`. -/
def conjPerm (σ : α ≃ α) (e : α ≃ α) : α ≃ α :=
  (σ.symm.trans e).trans σ
-- i.e. x ↦ σ (e (σ⁻¹ x))

@[simp] lemma conjPerm_apply (σ : α ≃ α) (e : α ≃ α) (x : α) :
    conjPerm σ e x = σ (e (σ.symm x)) := by
  simp [conjPerm, Equiv.trans_apply]

/-- Conjugate a constraint's permutation; endpoints are unchanged. -/
def conj (σ : α ≃ α) (c : UGConstraint V α) : UGConstraint V α :=
  { u := c.u, v := c.v, pi := conjPerm σ c.pi }

@[simp] lemma conj_u (σ : α ≃ α) (c : UGConstraint V α) : (conj σ c).u = c.u := rfl
@[simp] lemma conj_v (σ : α ≃ α) (c : UGConstraint V α) : (conj σ c).v = c.v := rfl
@[simp] lemma conj_pi (σ : α ≃ α) (c : UGConstraint V α) :
    (conj σ c).pi = conjPerm σ c.pi := rfl

/-- Relabel a labeling by `σ`. -/
def relabel (σ : α ≃ α) (f : V → α) : V → α := fun x => σ (f x)

@[simp] lemma relabel_apply (σ : α ≃ α) (f : V → α) (x : V) :
    relabel σ f x = σ (f x) := rfl

/-- Satisfaction is invariant under simultaneous conjugation of constraints
and relabeling of labels by `σ`. -/
lemma sat_conj_iff (σ : α ≃ α) (c : UGConstraint V α) (f : V → α) :
    (conj σ c).sat (relabel σ f) ↔ c.sat f := by
  constructor
  · -- → direction
    intro h
    dsimp [sat, conj, relabel, conjPerm] at h ⊢
    rw [Equiv.symm_apply_apply] at h
    exact σ.injective h
  · -- ← direction
    intro h
    dsimp [sat, conj, relabel, conjPerm]
    simpa [Equiv.trans_apply] using congrArg σ h

/-- Reverse a constraint (swap endpoints and invert the permutation). -/
def symm (c : UGConstraint V α) : UGConstraint V α :=
  { u := c.v, v := c.u, pi := c.pi.symm }

@[simp] lemma symm_u (c : UGConstraint V α) : c.symm.u = c.v := rfl
@[simp] lemma symm_v (c : UGConstraint V α) : c.symm.v = c.u := rfl
@[simp] lemma symm_pi (c : UGConstraint V α) : c.symm.pi = c.pi.symm := rfl

/-- Satisfaction in the forward direction is equivalent to satisfaction in the reversed edge with inverse permutation. -/
lemma sat_symm_iff (c : UGConstraint V α) (f : V → α) :
    c.sat f ↔ c.symm.sat f := by
  constructor
  · intro h
    -- c.pi (f c.u) = f c.v  ⇒  c.pi.symm (f c.v) = f c.u
    dsimp [sat, symm] at *
    have := congrArg c.pi.symm h
    simp at this
    exact this.symm
  · intro h
    -- the reverse implication by applying `c.pi`
    dsimp [sat, symm] at h ⊢
    have := congrArg c.pi h
    simp at this
    exact this.symm

/-- Compose two constraints along a matching vertex, composing permutations in the order `π₁` then `π₂`. -/
def comp (c₁ c₂ : UGConstraint V α) : UGConstraint V α :=
  { u := c₁.u
    v := c₂.v
    pi := c₁.pi.trans c₂.pi }

@[simp] lemma comp_u {c₁ c₂ : UGConstraint V α}  :
    (comp c₁ c₂).u = c₁.u := rfl
@[simp] lemma comp_v {c₁ c₂ : UGConstraint V α}  :
    (comp c₁ c₂).v = c₂.v := rfl
@[simp] lemma comp_pi {c₁ c₂ : UGConstraint V α} :
    (comp c₁ c₂).pi = c₁.pi.trans c₂.pi := rfl

/-- If `c₁` is satisfied from `u → v` and `c₂` from `v → w`, then the composed constraint
from `u → w` with permutation `π₁ ⋙ π₂` is satisfied. -/
lemma sat_comp {c₁ c₂ : UGConstraint V α} (h : c₁.v = c₂.u) (f : V → α) :
    c₁.sat f → c₂.sat f → (comp c₁ c₂).sat f := by
  intro h₁ h₂
  -- rewrite the middle vertex using `h` in `h₂`
  have h₂' : c₂.pi (f c₁.v) = f c₂.v := by
    simpa [h] using h₂
  dsimp [sat, comp] at *
  have : c₂.pi (c₁.pi (f c₁.u)) = f c₂.v := by
    simpa [h₁] using h₂'
  simpa [Equiv.trans_apply] using this

/-- Conjugation commutes with composition (same endpoints), provided we use the same `σ`. -/
lemma conj_comp (σ : α ≃ α) {c₁ c₂ : UGConstraint V α} :
    (conj σ (comp c₁ c₂)) =
      comp (conj σ c₁) (conj σ c₂) := by
  -- endpoints match by construction; we compare the `pi` fields
  ext <;> simp [conj, comp, conjPerm, Equiv.trans_assoc, Equiv.trans_apply]

/-- Reversing a composed constraint equals composing the reversals in reverse order. -/
lemma symm_comp {V α : Type*} {c₁ c₂ : UGConstraint V α} :
    (comp c₁ c₂).symm = comp c₂.symm c₁.symm := by
  ext <;> simp [comp, symm]

end UGConstraint

open BigOperators

variable {V α ι : Type*}

section Instance

/-- A finite, weighted family of UG-constraints indexed by a finite type `ι`.
We separate the index set from the constraints so we don't need decidable equality
on permutations. -/
structure UGInstance (V α ι : Type*) where
  edges : ι → UGConstraint V α
  w     : ι → NNReal

namespace UGInstance

variable [Fintype ι] [DecidableEq α]

/-- Total weight. -/
def tot (G : UGInstance V α ι) : NNReal := ∑ i, G.w i

/-- Satisfied weight for a labeling `f`. -/
def satWeight (G : UGInstance V α ι) (f : V → α) : NNReal :=
  ∑ i, (if (G.edges i).sat f then G.w i else 0)

/-- Normalized value in `ℝ`: fraction of weight satisfied.
It is `0` if the total weight is `0`. -/
noncomputable def val (G : UGInstance V α ι) (f : V → α) : ℝ :=
  if G.tot = 0 then 0 else ((G.satWeight f : ℝ) / (G.tot : ℝ))

lemma satWeight_le_tot (G : UGInstance V α ι) (f : V → α) :
    G.satWeight f ≤ G.tot := by
  classical
  unfold satWeight tot
  apply Finset.sum_le_sum
  intro i _
  by_cases h : (G.edges i).sat f
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact zero_le (a := G.w i)

/-- `0 ≤ val`. -/
lemma val_nonneg (G : UGInstance V α ι) (f : V → α) : 0 ≤ G.val f := by
  classical
  unfold val
  by_cases h0 : G.tot = 0
  · simp [h0]
  · have hnum_nonneg := NNReal.coe_nonneg (G.satWeight f)
    have hpos := NNReal.coe_pos.mpr (lt_of_le_of_ne (bot_le : (0 : NNReal) ≤ G.tot) (Ne.symm h0))
    simp [h0]
    exact div_nonneg hnum_nonneg (le_of_lt hpos)

/-- `val ≤ 1` when total weight is positive. -/
lemma val_le_one_of_pos (G : UGInstance V α ι) (f : V → α)
    (hpos : 0 < G.tot) : G.val f ≤ 1 := by
  classical
  have hnum_le : (G.satWeight f : ℝ) ≤ (G.tot : ℝ) := by
    have := G.satWeight_le_tot f
    exact NNReal.coe_le_coe.mpr this
  have hden_pos : 0 < (G.tot : ℝ) := by
    exact NNReal.coe_pos.mpr hpos
  unfold val
  simp [ne_of_gt hpos]
  rw [div_le_one hden_pos]
  exact hnum_le

/-- Conjugate every edge's permutation by `σ`. Weights unchanged. -/
def conjInst (σ : α ≃ α) (G : UGInstance V α ι) : UGInstance V α ι where
  edges := fun i => UGConstraint.conj σ (G.edges i)
  w     := G.w

omit [DecidableEq α] in
@[simp] lemma tot_conj (σ : α ≃ α) (G : UGInstance V α ι) :
    (conjInst σ G).tot = G.tot := rfl

/-- Satisfied weight is preserved by simultaneously conjugating the instance
and relabeling the labeling by `σ`. -/
lemma satWeight_conj_relabel (σ : α ≃ α) (G : UGInstance V α ι) (f : V → α) :
    (conjInst σ G).satWeight (UGConstraint.relabel σ f) = G.satWeight f := by
  classical
  unfold satWeight conjInst
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hiff := (UGConstraint.sat_conj_iff σ (G.edges i) f)
  by_cases p : (G.edges i).sat f
  · have q : (UGConstraint.conj σ (G.edges i)).sat (UGConstraint.relabel σ f) := (hiff.mpr p)
    simp
  · have q : ¬ (UGConstraint.conj σ (G.edges i)).sat (UGConstraint.relabel σ f) :=
      (not_congr hiff).mpr p
    simp

/-- Value is invariant under simultaneous conjugation of the instance and relabeling. -/
lemma val_conj_relabel (σ : α ≃ α) (G : UGInstance V α ι) (f : V → α) :
    (conjInst σ G).val (UGConstraint.relabel σ f) = G.val f := by
  classical
  unfold val
  simp [satWeight_conj_relabel, tot_conj]

/-- Reverse every constraint (swap endpoints and invert permutation). -/
def symmInst (G : UGInstance V α ι) : UGInstance V α ι where
  edges := fun i => (G.edges i).symm
  w     := G.w

omit [DecidableEq α] in
@[simp] lemma tot_symm (G : UGInstance V α ι) : G.symmInst.tot = G.tot := rfl

/-- Satisfied weight is preserved by reversing all constraints. -/
lemma satWeight_symm (G : UGInstance V α ι) (f : V → α) :
    G.symmInst.satWeight f = G.satWeight f := by
  classical
  unfold satWeight symmInst
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hiff := (UGConstraint.sat_symm_iff (G.edges i) f)
  by_cases p : (G.edges i).sat f
  · rw [ite_eq_left (hiff.mp p), ite_eq_left p]
  · rw [ite_eq_right (mt hiff.mpr p), ite_eq_right p]

/-- Value is invariant under reversing every constraint. -/
lemma val_symm (G : UGInstance V α ι) (f : V → α) :
    G.symmInst.val f = G.val f := by
  classical
  unfold val
  simp [satWeight_symm, tot_symm]

variable [Fintype V] [Fintype α]
variable [Fintype (V → α)] [Nonempty (V → α)]

/-! ### Finite optimization layer -/

/-- An (arbitrary but fixed) labeling that maximizes `val`. -/
noncomputable def optLabeling (G : UGInstance V α ι) : V → α :=
  Classical.choose (Finset.exists_max_image (s := Finset.univ) (f := fun f : V → α => G.val f)
    Finset.univ_nonempty)

omit [Fintype V] [Fintype α] in
/-- The chosen `optLabeling` is indeed a maximizer. -/
lemma optLabeling_max (G : UGInstance V α ι) :
    ∀ g : V → α, G.val g ≤ G.val (G.optLabeling) := by
  intro g
  have h := Classical.choose_spec (Finset.exists_max_image (s := Finset.univ) (f := fun f : V → α => G.val f)
    Finset.univ_nonempty)
  obtain ⟨_, hmax⟩ := h
  exact hmax g (by simp)

/-- The optimal value (maximum fraction of satisfied weight). -/
noncomputable def optVal (G : UGInstance V α ι) : ℝ :=
  G.val (G.optLabeling)

omit [Fintype V] [Fintype α] in
lemma le_optVal (G : UGInstance V α ι) (g : V → α) :
    G.val g ≤ G.optVal := by
  classical
  simpa [optVal] using G.optLabeling_max g

omit [Fintype V] [Fintype α] in
lemma optVal_nonneg (G : UGInstance V α ι) :
    0 ≤ G.optVal := by
  classical
  simpa [optVal] using G.val_nonneg (G.optLabeling)

omit [Fintype V] [Fintype α] in
lemma optVal_le_one_of_pos (G : UGInstance V α ι) (hpos : 0 < G.tot) :
    G.optVal ≤ 1 := by
  classical
  simpa [optVal] using G.val_le_one_of_pos (G.optLabeling) hpos

/-! ### Invariances for the optimum -/

omit [Fintype V] [Fintype α] in
/-- Invariance of `optVal` under simultaneous alphabet conjugation and relabeling. -/
lemma optVal_conj (σ : α ≃ α) (G : UGInstance V α ι) :
    (conjInst σ G).optVal = G.optVal := by
  classical
  -- First: `(conjInst σ G).optVal ≥ G.optVal` by testing the labeling `σ ∘ optLabeling`.
  have h₁ : (conjInst σ G).optVal ≥ G.optVal := by
    have := (conjInst σ G).le_optVal (g := UGConstraint.relabel σ (G.optLabeling))
    -- `(conjInst σ G).val (σ ∘ f) = G.val f`
    simpa [optVal, val_conj_relabel σ G (G.optLabeling)] using this
  -- Second: `G.optVal ≥ (conjInst σ G).optVal` by testing `σ⁻¹ ∘ optLabeling(conjInst σ G)`.
  have h₂ : G.optVal ≥ (conjInst σ G).optVal := by
    have htest :
        G.val (UGConstraint.relabel σ.symm ((conjInst σ G).optLabeling))
        = (conjInst σ G).val ((conjInst σ G).optLabeling) := by
      have := val_conj_relabel σ G
                (UGConstraint.relabel σ.symm ((conjInst σ G).optLabeling))
      -- `relabel σ (relabel σ.symm h) = h`, by unfolding `relabel`.
      have hsimp :
          UGConstraint.relabel σ
            (UGConstraint.relabel σ.symm ((conjInst σ G).optLabeling))
          = ((conjInst σ G).optLabeling) := by
        funext v; simp [UGConstraint.relabel]
      simpa [hsimp] using this.symm
    have := G.le_optVal
              (g := UGConstraint.relabel σ.symm ((conjInst σ G).optLabeling))
    simpa [optVal, htest] using this
  exact le_antisymm h₂ h₁

omit [Fintype V] [Fintype α] in
/-- Invariance of `optVal` under reversing all constraints. -/
lemma optVal_symm (G : UGInstance V α ι) :
    G.symmInst.optVal = G.optVal := by
  classical
  -- `≥` direction
  have h₁ : G.symmInst.optVal ≥ G.optVal := by
    have := (G.symmInst).le_optVal (g := G.optLabeling)
    simpa [optVal, val_symm] using this
  -- `≤` direction
  have h₂ : G.optVal ≥ G.symmInst.optVal := by
    have := G.le_optVal (g := (G.symmInst).optLabeling)
    have hval :
        G.val ((G.symmInst).optLabeling)
        = G.symmInst.val ((G.symmInst).optLabeling) := by
      simp [val_symm]
    simpa [optVal, hval] using this
  exact le_antisymm h₂ h₁

variable (G : UGInstance V α ι)

/-! ### Optimality predicate and its basic theory -/

/-- `f` maximizes `val` on `G`. -/
def Maximizes (f : V → α) : Prop :=
  ∀ g : V → α, G.val g ≤ G.val f

omit [Fintype V] [Fintype α] in
/-- The chosen `optLabeling` is a maximizer (predicate form). -/
lemma optLabeling_maximizes : G.Maximizes G.optLabeling := by
  classical
  intro g
  simpa using G.optLabeling_max g

omit [Fintype V] [Fintype α] in
/-- A labeling is optimal iff its value equals `optVal`. -/
lemma maximizes_iff_val_eq_optVal {f : V → α} :
    G.Maximizes f ↔ G.val f = G.optVal := by
  classical
  constructor
  · intro hmax
    -- `optVal ≤ val f` by testing `optLabeling` in `hmax`;
    -- `val f ≤ optVal` by `le_optVal`.
    have h₁ : G.optVal ≤ G.val f := by
      simpa [optVal] using hmax G.optLabeling
    have h₂ : G.val f ≤ G.optVal := G.le_optVal f
    exact le_antisymm h₂ h₁
  · intro hval g
    -- If `val f = optVal`, then every `val g ≤ optVal = val f`.
    simpa [hval] using G.le_optVal g

omit [Fintype V] [Fintype α] in
/-- Every maximizer takes the same value (namely `optVal`). -/
lemma val_eq_optVal_of_maximizes {f : V → α} (h : G.Maximizes f) :
    G.val f = G.optVal :=
  (G.maximizes_iff_val_eq_optVal).1 h

omit [Fintype V] [Fintype α] in
/-- A labeling is a maximizer iff it achieves `optVal`. -/
lemma maximizes_of_val_eq_optVal {f : V → α} (h : G.val f = G.optVal) :
    G.Maximizes f :=
  (G.maximizes_iff_val_eq_optVal).2 h

/-! ### Optimality and the invariances already established -/

variable {G}

omit [Fintype V] [Fintype α] in
/-- Under alphabet conjugation, `σ ∘ optLabeling(G)` is optimal for `conjInst σ G`. -/
lemma conj_opt_is_opt (σ : α ≃ α) (G : UGInstance V α ι) :
    (conjInst σ G).Maximizes (UGConstraint.relabel σ (G.optLabeling)) := by
  classical
  -- Values match: `(conjInst σ G).val (σ ∘ opt) = G.val opt = G.optVal = (conjInst σ G).optVal`.
  have hv :
      (conjInst σ G).val (UGConstraint.relabel σ (G.optLabeling))
      = (conjInst σ G).optVal := by
    calc
      (conjInst σ G).val (UGConstraint.relabel σ (G.optLabeling))
          = G.val (G.optLabeling) := by
            simpa using val_conj_relabel σ G (G.optLabeling)
      _ = G.optVal := rfl
      _ = (conjInst σ G).optVal := (optVal_conj σ G).symm
  exact (conjInst σ G).maximizes_of_val_eq_optVal hv

omit [Fintype V] [Fintype α] in
/-- For the symmetric instance, `optLabeling(G)` itself is optimal. -/
lemma symm_opt_is_opt (G : UGInstance V α ι) :
    G.symmInst.Maximizes (G.optLabeling) := by
  classical
  -- `val` is preserved by `symm`, and `optVal` too.
  have hv :
      G.symmInst.val (G.optLabeling) = G.symmInst.optVal := by
    calc
      G.symmInst.val (G.optLabeling) = G.val (G.optLabeling) := by
        simpa using val_symm (G := G) (f := G.optLabeling)
      _ = G.optVal := rfl
      _ = G.symmInst.optVal := (optVal_symm (G := G)).symm
  exact G.symmInst.maximizes_of_val_eq_optVal hv

omit [Fintype V] [Fintype α] in
/-- A convenient corollary: the conjugated optimal labeling *attains* the optimum value. -/
lemma conj_opt_val (σ : α ≃ α) (G : UGInstance V α ι) :
    (conjInst σ G).val (UGConstraint.relabel σ (G.optLabeling))
      = (conjInst σ G).optVal := by
  classical
  have := conj_opt_is_opt (σ := σ) G
  exact (conjInst σ G).val_eq_optVal_of_maximizes this

omit [Fintype V] [Fintype α] in
/-- And for the symmetric instance, the original `optLabeling` attains the optimum. -/
lemma symm_opt_val (G : UGInstance V α ι) :
    G.symmInst.val (G.optLabeling) = G.symmInst.optVal := by
  classical
  have := symm_opt_is_opt (G := G)
  exact G.symmInst.val_eq_optVal_of_maximizes this

end UGInstance
end Instance

open BigOperators


/-! ## Disjoint sums for block composition

We provide:
* `glue`      : build a labeling on `V ⊕ W` from labelings on `V` and `W`.
* `restrictLeft` / `restrictRight` : pull a labeling on `V ⊕ W` back to each side.
* `sum_univ_sum_elim` : a decomposition of finite sums over a disjoint union.

These are the building blocks for:
* additivity of totals and satisfied weights; and
* the weighted-average formula for `val` on a block/disjoint-sum instance.
-/

/-! ## Glue/restrict labelings on disjoint sums -/
section GlueRestrict

variable {V W α : Type*}

/-- Restrict a labeling on `V ⊕ W` to `V`. -/
def restrictLeft (f : V ⊕ W → α) : V → α := fun v => f (Sum.inl v)

/-- Restrict a labeling on `V ⊕ W` to `W`. -/
def restrictRight (f : V ⊕ W → α) : W → α := fun w => f (Sum.inr w)

/-- Glue labelings on `V` and `W` into a labeling on `V ⊕ W`. -/
def glue (f₁ : V → α) (f₂ : W → α) : V ⊕ W → α := Sum.elim f₁ f₂

@[simp] lemma restrictLeft_glue (f₁ : V → α) (f₂ : W → α) :
    restrictLeft (glue (V:=V) (W:=W) f₁ f₂) = f₁ := rfl

@[simp] lemma restrictRight_glue (f₁ : V → α) (f₂ : W → α) :
    restrictRight (glue (V:=V) (W:=W) f₁ f₂) = f₂ := rfl

@[simp] lemma glue_inl (f₁ : V → α) (f₂ : W → α) (v : V) :
    glue (V:=V) (W:=W) f₁ f₂ (Sum.inl v) = f₁ v := rfl

@[simp] lemma glue_inr (f₁ : V → α) (f₂ : W → α) (w : W) :
    glue (V:=V) (W:=W) f₁ f₂ (Sum.inr w) = f₂ w := rfl

@[simp] lemma restrictLeft_inl (f : V ⊕ W → α) (v : V) :
    restrictLeft (V:=V) (W:=W) f v = f (Sum.inl v) := rfl

@[simp] lemma restrictRight_inr (f : V ⊕ W → α) (w : W) :
    restrictRight (V:=V) (W:=W) f w = f (Sum.inr w) := rfl

end GlueRestrict

/-! ## Sums over disjoint unions -/
section SumIndex

variable {ι₁ ι₂ β : Type*}
variable [Fintype ι₁] [Fintype ι₂]
variable [DecidableEq ι₁] [DecidableEq ι₂]
variable [AddCommMonoid β]

omit [DecidableEq ι₁] [DecidableEq ι₂] in
/-- Summing over a disjoint union splits into the sum over each side. -/
lemma sum_univ_sum_elim (f : ι₁ → β) (g : ι₂ → β) :
    (∑ x : ι₁ ⊕ ι₂, Sum.elim f g x) = (∑ i, f i) + (∑ j, g j) := by
  classical
  -- the statement of Mathlib's `Fintype.sum_sum_type`
  simp [Sum.elim]

end SumIndex

/-! ## A small weighted-average identity (handy for `val` formulas) -/
section WeightedAvg

/-- Write a 2-point weighted average as a convex combination. Useful for
turning `(t₁ x + t₂ y) / (t₁ + t₂)` into coefficients that sum to `1`. -/
lemma weightedAvg_eq
    (t₁ t₂ : NNReal) (x y : ℝ)
    (hpos : (0 : ℝ) < ((t₁ + t₂ : NNReal) : ℝ)) :
    ((t₁ : ℝ) * x + (t₂ : ℝ) * y) / ((t₁ + t₂ : NNReal) : ℝ)
      = ((t₁ : ℝ) / ((t₁ + t₂ : NNReal) : ℝ)) * x
        + ((t₂ : ℝ) / ((t₁ + t₂ : NNReal) : ℝ)) * y := by
  field_simp [hpos.ne', add_comm, add_left_comm, add_assoc, mul_add, add_mul,
    mul_comm, mul_left_comm, mul_assoc]

end WeightedAvg


/-! ## Unique-Games-like instances and disjoint-sum composition

We model an instance by:
* a finite vertex type `V`,
* a finite edge type `E`,
* endpoints `src, tgt : E → V`,
* a constraint map `π e : Label → Label` for each edge (not required to be a bijection),
* a nonnegative weight `w : E → NNReal`.

A labeling is `ℓ : V → Label`. An edge `e` is satisfied by `ℓ` iff
`ℓ (tgt e) = π e (ℓ (src e))`. The satisfied weight is the sum of weights
of satisfied edges; the total is the sum of all weights; `val` is the
ratio (with the standard `0`-guard when total weight is `0`).
-/

section Core

variable {V Label E : Type*}
variable [Fintype V] [Fintype E]
variable [DecidableEq Label]

/-- A weighted constraint instance with an abstract edge type: edge `e` goes from `src e` to
`tgt e`, carries the constraint map `π e : Label → Label` and the weight `w e`. -/
structure UG (V Label E : Type*) where
  src : E → V
  tgt : E → V
  π   : E → (Label → Label)
  w   : E → NNReal

namespace UG

/-- An edge is satisfied by labeling `ℓ` iff the constraint holds. -/
def sat (G : UG V Label E) (ℓ : V → Label) (e : E) : Prop :=
  ℓ (G.tgt e) = (G.π e) (ℓ (G.src e))

/-- Total edge weight. -/
def tot (G : UG V Label E) : NNReal := ∑ e, G.w e

/-- Total *satisfied* weight under labeling `ℓ`. -/
noncomputable def satWeight (G : UG V Label E) (ℓ : V → Label) : NNReal := by
  classical
  exact ∑ e, (if G.sat ℓ e then G.w e else 0)

/-- Value: satisfied mass over total, guarded at 0 to avoid division-by-0. -/
noncomputable def val (G : UG V Label E) (ℓ : V → Label) : ℝ :=
  if _ : (0 : ℝ) < (G.tot : ℝ)
  then ((G.satWeight ℓ : ℝ) / (G.tot : ℝ))
  else 0

omit [Fintype V] [Fintype E] in
/-- `UG.sat` is a plain equality in `Label`, hence decidable whenever `Label` has
decidable equality.  Instance resolution cannot see through the `def` on its own,
so we register the unfolded instance explicitly; without it every
`Decidable (G.sat ℓ e)` goal falls back to `Classical.propDecidable`.

Deliberately stated *after* `satWeight`/`val` so that those definitions keep the
`classical` instances they were elaborated with (changing them would force
`DecidableEq Label` into a dozen downstream `omit` clauses). -/
instance satDecidable (G : UG V Label E) (ℓ : V → Label) (e : E) :
    Decidable (G.sat ℓ e) :=
  inferInstanceAs (Decidable (ℓ (G.tgt e) = (G.π e) (ℓ (G.src e))))

omit [Fintype V] [DecidableEq Label] in
/-- Trivial pointwise bound: the "kept or zeroed" summands are ≤ the raw weights. -/
lemma satWeight_le_tot (G : UG V Label E) (ℓ : V → Label) :
    G.satWeight ℓ ≤ G.tot := by
  classical
  unfold satWeight tot
  apply Finset.sum_le_sum
  intro e _
  split_ifs
  · rfl
  · exact bot_le

omit [Fintype V] [DecidableEq Label] in
/-- If the total mass is `0`, then every weight (hence also `satWeight`) is `0`. -/
lemma satWeight_eq_zero_of_tot_eq_zero (G : UG V Label E) (ℓ : V → Label)
    (h : G.tot = 0) : G.satWeight ℓ = 0 := by
  classical
  have : G.satWeight ℓ ≤ 0 := by simpa [h] using G.satWeight_le_tot ℓ
  exact le_antisymm this bot_le

omit [Fintype V] [DecidableEq Label] in
/-- Multiplying `val` by the total weight recovers the satisfied weight. -/
lemma tot_mul_val_eq_sat (G : UG V Label E) (ℓ : V → Label) :
    ((G.tot : ℝ) * G.val ℓ) = (G.satWeight ℓ : ℝ) := by
  classical
  by_cases hpos : (0 : ℝ) < (G.tot : ℝ)
  · have hne : (G.tot : ℝ) ≠ 0 := ne_of_gt hpos
    unfold val
    simp only [hpos]
    exact mul_div_cancel₀ _ hne
  · have hnonneg : 0 ≤ (G.tot : ℝ) := by exact_mod_cast (show (0 : NNReal) ≤ G.tot from bot_le)
    have hzero : (G.tot : ℝ) = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
    have : (G.satWeight ℓ : ℝ) = 0 := by
      have hz' : G.tot = 0 := NNReal.coe_injective hzero
      rw [G.satWeight_eq_zero_of_tot_eq_zero ℓ hz', NNReal.coe_zero]
    simp [val, hzero, this]

omit [Fintype V] [DecidableEq Label] in
/-- If total mass is positive, `val` is the literal ratio. -/
lemma val_eq_div_of_tot_pos (G : UG V Label E) (ℓ : V → Label)
    (hpos : (0 : ℝ) < (G.tot : ℝ)) :
    G.val ℓ = ((G.satWeight ℓ : ℝ) / (G.tot : ℝ)) := by
  classical
  simp [val, hpos]

end UG
end Core

/-! ## Disjoint-sum composition of instances -/

section SumInst

variable {V₁ V₂ Label E₁ E₂ : Type*}
variable [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂]
variable [DecidableEq Label]

/-- Disjoint-sum (block) composition of two instances. -/
def sumInst (G₁ : UG V₁ Label E₁)
            (G₂ : UG V₂ Label E₂) :
    UG (V₁ ⊕ V₂) Label (E₁ ⊕ E₂) where
  src
    | Sum.inl e => Sum.inl (G₁.src e)
    | Sum.inr e => Sum.inr (G₂.src e)
  tgt
    | Sum.inl e => Sum.inl (G₁.tgt e)
    | Sum.inr e => Sum.inr (G₂.tgt e)
  π
    | Sum.inl e => G₁.π e
    | Sum.inr e => G₂.π e
  w
    | Sum.inl e => G₁.w e
    | Sum.inr e => G₂.w e

namespace SumInst

open UG

omit [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂] [DecidableEq Label] in
@[simp] lemma src_inl (G₁ : UG V₁ Label E₁)
                      (G₂ : UG V₂ Label E₂) (e : E₁) :
    (sumInst G₁ G₂).src (Sum.inl e) = Sum.inl (G₁.src e) := rfl

omit [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂] [DecidableEq Label] in
@[simp] lemma src_inr (G₁ : UG V₁ Label E₁)
                      (G₂ : UG V₂ Label E₂) (e : E₂) :
    (sumInst G₁ G₂).src (Sum.inr e) = Sum.inr (G₂.src e) := rfl

omit [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂] [DecidableEq Label] in
@[simp] lemma tgt_inl (G₁ : UG V₁ Label E₁)
                      (G₂ : UG V₂ Label E₂) (e : E₁) :
    (sumInst G₁ G₂).tgt (Sum.inl e) = Sum.inl (G₁.tgt e) := rfl

omit [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂] [DecidableEq Label] in
@[simp] lemma tgt_inr (G₁ : UG V₁ Label E₁)
                      (G₂ : UG V₂ Label E₂) (e : E₂) :
    (sumInst G₁ G₂).tgt (Sum.inr e) = Sum.inr (G₂.tgt e) := rfl

omit [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂] [DecidableEq Label] in
@[simp] lemma π_inl (G₁ : UG V₁ Label E₁)
                    (G₂ : UG V₂ Label E₂) (e : E₁) :
    (sumInst G₁ G₂).π (Sum.inl e) = G₁.π e := rfl

omit [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂] [DecidableEq Label] in
@[simp] lemma π_inr (G₁ : UG V₁ Label E₁)
                    (G₂ : UG V₂ Label E₂) (e : E₂) :
    (sumInst G₁ G₂).π (Sum.inr e) = G₂.π e := rfl

omit [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂] [DecidableEq Label] in
@[simp] lemma w_inl (G₁ : UG V₁ Label E₁)
                    (G₂ : UG V₂ Label E₂) (e : E₁) :
    (sumInst G₁ G₂).w (Sum.inl e) = G₁.w e := rfl

omit [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂] [DecidableEq Label] in
@[simp] lemma w_inr (G₁ : UG V₁ Label E₁)
                    (G₂ : UG V₂ Label E₂) (e : E₂) :
    (sumInst G₁ G₂).w (Sum.inr e) = G₂.w e := rfl

omit [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂] [DecidableEq Label] in
/-- Satisfiability predicate specializes componentwise on each side under `glue`. -/
@[simp] lemma sat_inl_glue
  (G₁ : UG V₁ Label E₁) (G₂ : UG V₂ Label E₂)
  (ℓ₁ : V₁ → Label) (ℓ₂ : V₂ → Label) (e : E₁) :
  (sumInst G₁ G₂).sat (glue ℓ₁ ℓ₂) (Sum.inl e) ↔
  G₁.sat ℓ₁ e := by
  classical
  dsimp [UG.sat, glue]
  simp

omit [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂] [DecidableEq Label] in
@[simp] lemma sat_inr_glue
  (G₁ : UG V₁ Label E₁) (G₂ : UG V₂ Label E₂)
  (ℓ₁ : V₁ → Label) (ℓ₂ : V₂ → Label) (e : E₂) :
  (sumInst G₁ G₂).sat (glue ℓ₁ ℓ₂) (Sum.inr e) ↔
  G₂.sat ℓ₂ e := by
  classical
  dsimp [UG.sat, glue]
  simp

omit [Fintype V₁] [Fintype V₂] [DecidableEq Label] in
/-- Additivity of total weight. -/
lemma tot_sumInst
  (G₁ : UG V₁ Label E₁) (G₂ : UG V₂ Label E₂) :
  (sumInst G₁ G₂).tot = G₁.tot + G₂.tot := by
  classical
  unfold UG.tot sumInst
  -- sum over `E₁ ⊕ E₂` splits
  simp

omit [Fintype V₁] [Fintype V₂] [DecidableEq Label] in
/-- Additivity of satisfied weight under `glue`. -/
lemma satWeight_sumInst_glue
  (G₁ : UG V₁ Label E₁) (G₂ : UG V₂ Label E₂)
  (ℓ₁ : V₁ → Label) (ℓ₂ : V₂ → Label) :
  (sumInst G₁ G₂).satWeight (glue ℓ₁ ℓ₂)
    = G₁.satWeight ℓ₁ + G₂.satWeight ℓ₂ := by
  classical
  unfold UG.satWeight
  -- rewrite the summand into a `Sum.elim` form, then split the sum
  have hsplit :
    (fun e : E₁ ⊕ E₂ =>
      (if (sumInst G₁ G₂).sat (glue ℓ₁ ℓ₂) e
       then (sumInst G₁ G₂).w e else 0))
    =
    Sum.elim
      (fun e1 : E₁ =>
         if G₁.sat ℓ₁ e1 then G₁.w e1 else 0)
      (fun e2 : E₂ =>
         if G₂.sat ℓ₂ e2 then G₂.w e2 else 0) := by
    funext e; cases e <;> simp
  -- `hsplit` is stated with the `Decidable (UG.sat …)` instance in scope, while `satWeight`
  -- was elaborated with `Classical.propDecidable`; the two sides therefore differ only in a
  -- `Decidable` argument, which `congr!` discharges.
  simp
  congr!

omit [Fintype V₁] [Fintype V₂] [DecidableEq Label] in
/-- Weighted-average formula for `val` on a block instance. -/
lemma val_sumInst_glue
  (G₁ : UG V₁ Label E₁) (G₂ : UG V₂ Label E₂)
  (ℓ₁ : V₁ → Label) (ℓ₂ : V₂ → Label)
  (hpos : (0 : ℝ) < ((G₁.tot + G₂.tot : NNReal) : ℝ)) :
  (sumInst G₁ G₂).val (glue ℓ₁ ℓ₂)
    = ((G₁.tot : ℝ) * G₁.val ℓ₁ + (G₂.tot : ℝ) * G₂.val ℓ₂)
        / ((G₁.tot + G₂.tot : NNReal) : ℝ) := by
  classical
  -- Expand LHS as (sat₁+sat₂)/(tot₁+tot₂)
  have : (sumInst G₁ G₂).val (glue ℓ₁ ℓ₂)
          = (((sumInst G₁ G₂).satWeight (glue ℓ₁ ℓ₂) : ℝ)
              / ((sumInst G₁ G₂).tot : ℝ)) := by
    simpa [UG.val_eq_div_of_tot_pos] using
      (UG.val_eq_div_of_tot_pos (sumInst G₁ G₂) (glue ℓ₁ ℓ₂) (by simpa [tot_sumInst] using hpos))
  -- Replace sat/total of the sum by sums of the components
  have hSat : ((sumInst G₁ G₂).satWeight (glue ℓ₁ ℓ₂) : ℝ)
                = (G₁.satWeight ℓ₁ : ℝ) + (G₂.satWeight ℓ₂ : ℝ) := by
    simpa [NNReal.coe_add] using congrArg (fun x : NNReal => (x : ℝ))
      (satWeight_sumInst_glue G₁ G₂ ℓ₁ ℓ₂)
  have hTot : ((sumInst G₁ G₂).tot : ℝ)
                = ((G₁.tot + G₂.tot : NNReal) : ℝ) := by
    simpa [NNReal.coe_add] using congrArg (fun x : NNReal => (x : ℝ))
      (tot_sumInst G₁ G₂)
  -- Also use `t * val = sat` for each component to rewrite the RHS numerator
  have hNum :
      (G₁.tot : ℝ) * G₁.val ℓ₁ + (G₂.tot : ℝ) * G₂.val ℓ₂
        = (G₁.satWeight ℓ₁ : ℝ) + (G₂.satWeight ℓ₂ : ℝ) := by
    simp [UG.tot_mul_val_eq_sat]
  simp [this, hSat, hTot, hNum]

end SumInst
end SumInst


namespace UG

/-!
We assume `V, Label` are finite, with `Label` nonempty so that labelings exist even when `V` is nonempty.
-/

section Opt

variable {V Label E : Type*}
variable [Fintype V] [Fintype E] [Fintype Label]
variable [DecidableEq V] [DecidableEq Label]
variable [Nonempty Label]

noncomputable section
open Classical

/-- `optLab G` is a labeling maximizing `val`. -/
noncomputable def optLab (G : UG V Label E) : V → Label :=
  let hne : (Finset.univ : Finset (V → Label)).Nonempty :=
    ⟨(fun _ => Classical.choice ‹Nonempty Label›), by simp⟩
  Classical.choose (Finset.exists_max_image (Finset.univ : Finset (V → Label))
    (fun ℓ => G.val ℓ) hne)

omit [DecidableEq Label] in
/-- Witness that `optLab` indeed maximizes `val`. -/
lemma optLab_spec (G : UG V Label E) :
  ∀ ℓ, G.val ℓ ≤ G.val (G.optLab) := by
  intro ℓ
  have hne : (Finset.univ : Finset (V → Label)).Nonempty :=
    ⟨(fun _ => Classical.choice ‹Nonempty Label›), by simp⟩
  have hmax := Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (V → Label))
    (fun ℓ => G.val ℓ) hne)
  unfold optLab
  simp only
  exact hmax.2 ℓ (by simp)

/-- The optimal value of an instance. -/
noncomputable def optVal (G : UG V Label E) : ℝ :=
  G.val G.optLab

omit [DecidableEq Label] in
/-- Every labeling's value is ≤ the optimum. -/
lemma val_le_optVal (G : UG V Label E) (ℓ : V → Label) :
  G.val ℓ ≤ G.optVal := by
  unfold optVal
  exact G.optLab_spec ℓ

end
end Opt

/-! ## Optimal value under disjoint-sum composition -/

section SumOpt

open Classical
variable {V₁ V₂ Label E₁ E₂ : Type*}
variable [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂] [Fintype Label]
variable [DecidableEq V₁] [DecidableEq V₂] [DecidableEq Label] [Nonempty Label]

namespace SumInst
open UG

omit [DecidableEq Label] in
/-- Optimal value on a block instance equals the weighted average of component optima,
when the total weight is positive. -/
theorem optVal_sumInst_pos
  (G₁ : UG V₁ Label E₁) (G₂ : UG V₂ Label E₂)
  (hpos : (0 : ℝ) < ((G₁.tot + G₂.tot : NNReal) : ℝ)) :
  (sumInst G₁ G₂).optVal
    = ((G₁.tot : ℝ) * G₁.optVal + (G₂.tot : ℝ) * G₂.optVal)
        / ((G₁.tot + G₂.tot : NNReal) : ℝ) := by
  classical
  set T : ℝ := ((G₁.tot + G₂.tot : NNReal) : ℝ)
  have Tpos : 0 < T := by simpa [T] using hpos
  have Tnonneg : 0 ≤ T := le_of_lt Tpos

  -- ≤ direction: every labeling on the sum has value ≤ RHS
  have h_upper :
      ∀ (ℓ : V₁ ⊕ V₂ → Label),
        (sumInst G₁ G₂).val ℓ
          ≤ ((G₁.tot : ℝ) * G₁.optVal + (G₂.tot : ℝ) * G₂.optVal) / T := by
    intro ℓ
    let ℓ₁ : V₁ → Label := fun v1 => ℓ (Sum.inl v1)
    let ℓ₂ : V₂ → Label := fun v2 => ℓ (Sum.inr v2)
    -- identify ℓ with `glue ℓ₁ ℓ₂`
    have hglue : glue ℓ₁ ℓ₂ = ℓ := by
      funext x; cases x <;> rfl
    -- weighted-average identity for values
    have hval :
      (sumInst G₁ G₂).val (glue ℓ₁ ℓ₂)
        = ((G₁.tot : ℝ) * G₁.val ℓ₁ + (G₂.tot : ℝ) * G₂.val ℓ₂) / T := by
      simpa [T] using
        (Games.Unique.SumInst.val_sumInst_glue G₁ G₂ ℓ₁ ℓ₂ (by simpa [T] using Tpos))
    -- compare numerators using `val ≤ optVal` on each side and positivity
    have hnum :
      (G₁.tot : ℝ) * G₁.val ℓ₁ + (G₂.tot : ℝ) * G₂.val ℓ₂
        ≤ (G₁.tot : ℝ) * G₁.optVal + (G₂.tot : ℝ) * G₂.optVal := by
      have h₁ : G₁.val ℓ₁ ≤ G₁.optVal := G₁.val_le_optVal ℓ₁
      have h₂ : G₂.val ℓ₂ ≤ G₂.optVal := G₂.val_le_optVal ℓ₂
      have m₁ : 0 ≤ (G₁.tot : ℝ) := by
        exact_mod_cast (show (0 : NNReal) ≤ G₁.tot from bot_le)
      have m₂ : 0 ≤ (G₂.tot : ℝ) := by
        exact_mod_cast (show (0 : NNReal) ≤ G₂.tot from bot_le)
      exact add_le_add
        (mul_le_mul_of_nonneg_left h₁ m₁)
        (mul_le_mul_of_nonneg_left h₂ m₂)
    -- divide by `T > 0`
    have hdiv :
      ((G₁.tot : ℝ) * G₁.val ℓ₁ + (G₂.tot : ℝ) * G₂.val ℓ₂) / T
        ≤ ((G₁.tot : ℝ) * G₁.optVal + (G₂.tot : ℝ) * G₂.optVal) / T := by
      simpa [div_eq_mul_inv] using
        (mul_le_mul_of_nonneg_right hnum (by exact inv_nonneg.mpr Tnonneg))
    calc (sumInst G₁ G₂).val ℓ
        = (sumInst G₁ G₂).val (glue ℓ₁ ℓ₂) := by rw [hglue]
      _ = ((G₁.tot : ℝ) * G₁.val ℓ₁ + (G₂.tot : ℝ) * G₂.val ℓ₂) / T := hval
      _ ≤ ((G₁.tot : ℝ) * G₁.optVal + (G₂.tot : ℝ) * G₂.optVal) / T := hdiv

  have h_le :
    (sumInst G₁ G₂).optVal
      ≤ ((G₁.tot : ℝ) * G₁.optVal + (G₂.tot : ℝ) * G₂.optVal) / T := by
    simpa [UG.optVal] using h_upper (UG.optLab (sumInst G₁ G₂))

  -- ≥ direction: glue each component's optimizer
  let L₁ : V₁ → Label := G₁.optLab
  let L₂ : V₂ → Label := G₂.optLab
  have h_eq :
    (sumInst G₁ G₂).val (glue L₁ L₂)
      = ((G₁.tot : ℝ) * G₁.optVal + (G₂.tot : ℝ) * G₂.optVal) / T := by
    have := (Games.Unique.SumInst.val_sumInst_glue G₁ G₂ L₁ L₂ (by simpa [T] using Tpos))
    simpa [UG.optVal, T] using this
  have h_ge :
    ((G₁.tot : ℝ) * G₁.optVal + (G₂.tot : ℝ) * G₂.optVal) / T
      ≤ (sumInst G₁ G₂).optVal := by
    have : (sumInst G₁ G₂).val (glue L₁ L₂)
            ≤ (sumInst G₁ G₂).optVal :=
      (UG.val_le_optVal (sumInst G₁ G₂) (glue L₁ L₂))
    simpa [h_eq]

  exact le_antisymm h_le h_ge

omit [DecidableEq Label] in
/-- Degenerate case: if the total mass on the block is `0`, then the optimal value is `0`. -/
lemma optVal_sumInst_zeroTot
  (G₁ : UG V₁ Label E₁) (G₂ : UG V₂ Label E₂)
  (h0 : G₁.tot + G₂.tot = 0) :
  (sumInst G₁ G₂).optVal = 0 := by
  classical
  -- if total = 0 then `val = 0` for every labeling (by the guard in its definition)
  have hT0 : ((sumInst G₁ G₂).tot : ℝ) = 0 := by
    simpa using congrArg (fun x : NNReal => (x : ℝ)) (by simpa [SumInst.tot_sumInst] using h0)
  have : ∀ ℓ, (sumInst G₁ G₂).val ℓ = 0 := by
    intro ℓ
    have : ¬ (0 : ℝ) < ((sumInst G₁ G₂).tot : ℝ) := by simp [hT0]
    simp [UG.val, this]
  simp [UG.optVal, this (UG.optLab (sumInst G₁ G₂))]

end SumInst
end SumOpt

end UG

open BigOperators

namespace UG

section Averaging

variable {V Label E ι : Type*}
variable [Fintype V] [Fintype E] [Fintype Label]
variable [DecidableEq V] [DecidableEq Label]
variable [Nonempty Label]
variable [Fintype ι] [DecidableEq ι]

noncomputable section
open Classical

omit [DecidableEq ι] [DecidableEq Label] in
/-- **Averaging bound**: For any finite family of labelings `f : ι → (V → Label)` and
nonnegative weights `a : ι → NNReal` with positive total, the weighted average of
`val` is at most the optimal value. -/
lemma avg_val_le_optVal_pos
  (G : UG V Label E)
  (a : ι → NNReal) (f : ι → V → Label)
  (hpos : (0 : ℝ) < ((∑ i, a i : NNReal) : ℝ)) :
  (∑ i, ((a i : ℝ) * G.val (f i)))
    / ((∑ i, a i : NNReal) : ℝ)
  ≤ G.optVal := by
  classical
  -- pointwise bound and summation
  have h_each :
      ∀ i, (a i : ℝ) * G.val (f i) ≤ (a i : ℝ) * G.optVal := by
    intro i
    have ai_nonneg : 0 ≤ (a i : ℝ) := by
      exact_mod_cast (show (0 : NNReal) ≤ a i from bot_le)
    exact mul_le_mul_of_nonneg_left (G.val_le_optVal (f i)) ai_nonneg
  have h_sum :
      (∑ i, (a i : ℝ) * G.val (f i))
      ≤ (∑ i, (a i : ℝ) * G.optVal) :=
    Finset.sum_le_sum (fun i _ => h_each i)

  -- factor the constant `G.optVal` out of the sum
  have h_factor :
      (∑ i, (a i : ℝ) * G.optVal)
        = (∑ i, (a i : ℝ)) * G.optVal := by
    simpa [mul_comm, mul_left_comm, mul_assoc]
      using (Finset.sum_mul (s := (Finset.univ : Finset ι))
                (f := fun i => (a i : ℝ)) (a := G.optVal)).symm

  have hS :
      (∑ i, (a i : ℝ))
        = ((∑ i, a i : NNReal) : ℝ) := by
    have := (NNReal.coe_sum (s := (Finset.univ : Finset ι)) (f := fun i => a i))
    simp

  -- divide the summed inequality by the positive total
  have Spos : 0 < ((∑ i, a i : NNReal) : ℝ) := hpos
  have Snonneg : 0 ≤ ((∑ i, a i : NNReal) : ℝ) := le_of_lt Spos

  have h_div :
      ((∑ i, (a i : ℝ) * G.val (f i))
        / ((∑ i, a i : NNReal) : ℝ))
      ≤ ((∑ i, (a i : ℝ) * G.optVal)
        / ((∑ i, a i : NNReal) : ℝ)) := by
    simpa [div_eq_mul_inv]
      using
        (mul_le_mul_of_nonneg_right h_sum (inv_nonneg.mpr Snonneg))

  have h_rhs :
      ((∑ i, (a i : ℝ) * G.optVal)
        / ((∑ i, a i : NNReal) : ℝ))
      = G.optVal := by
    have : (∑ i, (a i : ℝ)) = ((∑ i, a i : NNReal) : ℝ) := hS
    have denom_ne : ((∑ i, a i : NNReal) : ℝ) ≠ 0 := ne_of_gt Spos
    calc
      ((∑ i, (a i : ℝ) * G.optVal)
          / ((∑ i, a i : NNReal) : ℝ))
          = (((∑ i, (a i : ℝ)) * G.optVal)
              / ((∑ i, a i : NNReal) : ℝ)) := by simp [h_factor]
      _ = (((((∑ i, a i : NNReal) : ℝ)) * G.optVal)
              / ((∑ i, a i : NNReal) : ℝ)) := by rw [this]
      _ = G.optVal := by
        exact mul_div_cancel_left₀ G.optVal denom_ne

  exact le_trans h_div (le_of_eq h_rhs)

omit [DecidableEq Label] in
/-- A convenient two-point special case. -/
lemma convex_two_val_le_optVal
  (G : UG V Label E)
  (p : NNReal) (ℓ₀ ℓ₁ : V → Label)
  (hpos : (0 : ℝ) < ((p + (1 - p) : NNReal) : ℝ)) :
  (((p : ℝ) * G.val ℓ₀ + ((1 - p : NNReal) : ℝ) * G.val ℓ₁)
      / ((p + (1 - p) : NNReal) : ℝ))
  ≤ G.optVal := by
  classical
  have hnum : (∑ i : Bool, (if i then (p : ℝ) else ((1 - p : NNReal) : ℝ)) * G.val (if i then ℓ₀ else ℓ₁))
              = (p : ℝ) * G.val ℓ₀ + ((1 - p : NNReal) : ℝ) * G.val ℓ₁ := by
    rw [Fintype.univ_bool]
    simp [Finset.sum_insert, Finset.sum_singleton]
  have hden : (∑ i : Bool, if i then p else (1 - p : NNReal)) = p + (1 - p) := by
    rw [Fintype.univ_bool]
    simp [Finset.sum_insert, Finset.sum_singleton]
  have this := avg_val_le_optVal_pos (ι := Bool) G
      (fun b => if b then p else (1 - p))
      (fun b => if b then ℓ₀ else ℓ₁) (by simpa using hpos)
  calc (((p : ℝ) * G.val ℓ₀ + ((1 - p : NNReal) : ℝ) * G.val ℓ₁) / ((p + (1 - p) : NNReal) : ℝ))
      = (∑ i : Bool, (if i then (p : ℝ) else ((1 - p : NNReal) : ℝ)) * G.val (if i then ℓ₀ else ℓ₁))
          / ((∑ i : Bool, if i then p else (1 - p : NNReal)) : ℝ) := by
            congr 1
            · exact hnum.symm
            · exact congr_arg NNReal.toReal hden.symm
    _ = (∑ i : Bool, ((fun b => if b then (p : ℝ) else ((1 - p : NNReal) : ℝ)) i) * G.val ((fun b => if b then ℓ₀ else ℓ₁) i))
          / ((∑ i : Bool, (fun b => if b then p else (1 - p : NNReal)) i) : ℝ) := by simp only []
    _ ≤ G.optVal := this

end
end Averaging

end UG
namespace UG
namespace Averaging

section WeightScaling

variable {V Label E ι : Type*}
variable [Fintype V] [Fintype E] [Fintype Label]
variable [DecidableEq V] [DecidableEq Label]
variable [Nonempty Label]
variable [Fintype ι] [DecidableEq ι]

noncomputable section
open Classical

omit [DecidableEq ι] in
/-- **Scaling invariance of weighted averages** (purely algebraic helper):

For nonnegative weights `a : ι → NNReal`, a positive scale `k`, and real values
`x : ι → ℝ`, scaling all weights by `k` leaves the average unchanged. -/
lemma avg_scaled_weights_eq
  (a : ι → NNReal) (k : NNReal) (hk : ((k : ℝ)) ≠ 0) (x : ι → ℝ) :
  (∑ i, ((k * a i : NNReal) : ℝ) * x i)
/ ((∑ i, (k * a i : NNReal) : NNReal) : ℝ)
=
  (∑ i, ((a i : ℝ) * x i)) / ((∑ i, a i : NNReal) : ℝ) := by
  classical
  -- Factor `(k:ℝ)` out of the numerator
  have hnum :
      (∑ i, ((k * a i : NNReal) : ℝ) * x i)
        = (k : ℝ) * (∑ i, ((a i : ℝ) * x i)) := by
    have h1 :
        ∀ i, ((k * a i : NNReal) : ℝ) * x i
          = (k : ℝ) * ((a i : ℝ) * x i) := by
      intro i
      have : ((k * a i : NNReal) : ℝ) = (k : ℝ) * (a i : ℝ) := by
        simp
      simp [this, mul_assoc]
    calc
      (∑ i, ((k * a i : NNReal) : ℝ) * x i)
          = (∑ i, (k : ℝ) * ((a i : ℝ) * x i)) := by
              refine Finset.sum_congr rfl (fun i _ => h1 i)
      _ = (k : ℝ) * (∑ i, ((a i : ℝ) * x i)) := by
              simpa using
                (Finset.mul_sum (s := (Finset.univ : Finset ι))
                  (a := (k : ℝ))
                  (f := fun i => ((a i : ℝ) * x i))).symm

  -- Factor `(k:ℝ)` out of the denominator (after coercions)
  have hden :
      ((∑ i, (k * a i : NNReal) : NNReal) : ℝ)
        = (k : ℝ) * ((∑ i, a i : NNReal) : ℝ) := by
    have hsum_coe :
        (∑ i, ((k * a i : NNReal) : ℝ))
          = (k : ℝ) * (∑ i, (a i : ℝ)) := by
      calc
        (∑ i, ((k * a i : NNReal) : ℝ))
            = (∑ i, (k : ℝ) * (a i : ℝ)) := by
                simp
        _ = (k : ℝ) * (∑ i, (a i : ℝ)) := by
                simpa using
                  (Finset.mul_sum (s := (Finset.univ : Finset ι))
                    (a := (k : ℝ))
                    (f := fun i => (a i : ℝ))).symm
    calc
      ((∑ i, (k * a i : NNReal) : NNReal) : ℝ)
          = (∑ i, ((k * a i : NNReal) : ℝ)) := by
              simp
      _ = (k : ℝ) * (∑ i, (a i : ℝ)) := hsum_coe
      _ = (k : ℝ) * (((∑ i, a i : NNReal) : ℝ)) := by
            have := (NNReal.coe_sum (s := (Finset.univ : Finset ι)) (f := fun i => a i))
            rw [← this]

  -- Cancel the common positive factor.
  set N : ℝ := ∑ i, ((a i : ℝ) * x i)
  set D : ℝ := ((∑ i, a i : NNReal) : ℝ)
  have hk0 : (k : ℝ) ≠ 0 := hk
  calc
    (∑ i, ((k * a i : NNReal) : ℝ) * x i)
        / ((∑ i, (k * a i : NNReal) : NNReal) : ℝ)
        = ((k : ℝ) * N) / ((k : ℝ) * D) := by
            rw [hnum, hden]
    _ = N / D := by
            exact mul_div_mul_left N D hk0

omit [DecidableEq Label] [DecidableEq ι] in
/-- **Scaled averaging bound**: If the total unscaled weight is positive,
then the averaged value with any positive rescaling of the weights is still
≤ optVal. -/
lemma avg_val_le_optVal_pos_scaled
  (G : UG V Label E)
  (a : ι → NNReal) (k : NNReal)
  (hkpos : (0 : ℝ) < (k : ℝ))
  (f : ι → V → Label)
  (hpos : (0 : ℝ) < ((∑ i, a i : NNReal) : ℝ)) :
  (∑ i, ((k * a i : NNReal) : ℝ) * G.val (f i))
    / ((∑ i, (k * a i : NNReal) : NNReal) : ℝ)
  ≤ G.optVal := by
  classical
  have hk0 : ((k : ℝ)) ≠ 0 := ne_of_gt hkpos
  rw [avg_scaled_weights_eq (a := a) (k := k) (hk := hk0) (x := fun i => G.val (f i))]
  exact avg_val_le_optVal_pos G a f hpos

end
end WeightScaling
end Averaging

end UG
namespace UG
namespace Averaging
namespace Blocks

section

variable {V Label E : Type*}
variable [Fintype V] [Fintype E] [Fintype Label]
variable [DecidableEq V] [DecidableEq Label]
variable  [Nonempty Label]

variable {β : Type*} {ι : β → Type*}
variable [Fintype β] [DecidableEq β]
variable [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]

noncomputable section
open Classical

omit [DecidableEq β] [(b : β) → DecidableEq (ι b)] in
/-- Composition of averages across blocks: rewriting the global weighted average
as a weighted average of block-averages (with a safe `if` to handle zero block weights). -/
lemma avg_over_blocks_eq_weighted_avg_of_block_avgs
  (a : ∀ b, ι b → NNReal) (x : ∀ b, ι b → ℝ) :
  let W : β → NNReal := fun b => ∑ i, a b i
  let num : ℝ := ∑ b, ∑ i, ((a b i : ℝ) * x b i)
  let den : ℝ := ((∑ b, W b : NNReal) : ℝ)
  let blockAvg : β → ℝ := fun b =>
    (∑ i, ((a b i : ℝ) * x b i)) / ((W b : ℝ))
  num / den
  =
  (∑ b, (if W b = 0 then 0 else (W b : ℝ) * blockAvg b)) / den := by
  classical
  intros W num den blockAvg
  -- Show the numerators coincide; denominators are definitionally identical.
  have hterm :
      ∀ b, (if W b = 0 then 0 else (W b : ℝ) *
              ((∑ i, ((a b i : ℝ) * x b i)) / (W b : ℝ)))
            = (∑ i, ((a b i : ℝ) * x b i)) := by
    intro b
    by_cases hb : W b = 0
    · -- If the block weight is zero, every weight in the block is zero,
      -- hence the block numerator is zero.
      have hW0 : (∑ i, a b i) = 0 := by simp [W, hb]
      have hall0 :
          ∀ i ∈ (Finset.univ : Finset (ι b)), a b i = 0 := by
        have hnn : ∀ i ∈ (Finset.univ : Finset (ι b)), (0 : NNReal) ≤ a b i := by
          intro i hi; simp
        have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
        simpa using (this hW0)
      have hnz : (∑ i, ((a b i : ℝ) * x b i)) = 0 := by
        have : ∀ i, ((a b i : ℝ) * x b i) = 0 := by
          intro i; have := hall0 i (by simp); simp [this]
        calc
          (∑ i, ((a b i : ℝ) * x b i))
              = ∑ i, 0 := by
                    refine Finset.sum_congr rfl (fun i _ => ?_)
                    simp [this i]
          _   = 0 := by simp
      simp [hb, hnz]
    · -- If the block weight is positive, cancel it.
      have hwR : ((W b : ℝ)) ≠ 0 := by
        exact_mod_cast hb
      have : ((∑ i, ((a b i : ℝ) * x b i)) / (W b : ℝ)) * (W b : ℝ)
            = (∑ i, ((a b i : ℝ) * x b i)) := by
        rw [div_mul_eq_mul_div]
        exact mul_div_cancel_right₀ _ hwR
      have : (W b : ℝ) * ((∑ i, ((a b i : ℝ) * x b i)) / (W b : ℝ))
            = (∑ i, ((a b i : ℝ) * x b i)) := by
        simpa [mul_comm] using this
      simp [hb, this]
  have hnum :
      (∑ b, (if W b = 0 then 0 else (W b : ℝ) *
                  ((∑ i, ((a b i : ℝ) * x b i)) / (W b : ℝ))))
      = (∑ b, ∑ i, ((a b i : ℝ) * x b i)) := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simpa using (hterm b)
  simpa [num, den] using congrArg (fun t => t / den) hnum.symm


omit [DecidableEq Label] [DecidableEq β] [(b : β) → DecidableEq (ι b)] in
/-- Application to game values: the global average of `G.val` over all
block elements is ≤ `optVal` (requires total mass positive). -/
lemma avg_val_over_blocks_le_optVal_pos
  (G : UG (V:=V) (Label:=Label) (E:=E))
  (a : ∀ b, ι b → NNReal) (f : ∀ b, ι b → V → Label)
  (hpos : (0 : ℝ) < ((∑ b, ∑ i, a b i : NNReal) : ℝ)) :
  (∑ b, ∑ i, ((a b i : ℝ) * G.val (f b i)))
    / ((∑ b, ∑ i, a b i : NNReal) : ℝ)
  ≤ G.optVal := by
  classical
  set W : β → NNReal := fun b => ∑ i, a b i
  set den : ℝ := ((∑ b, W b : NNReal) : ℝ)
  have hdenpos : 0 < den := by
    simpa [den, W, Finset.sum_sigma'] using hpos
  -- Bound each block numerator by `(W b : ℝ) * optVal` (zero blocks contribute zero).
  have hblock :
      ∀ b,
        (∑ i, ((a b i : ℝ) * G.val (f b i)))
        ≤ (W b : ℝ) * G.optVal := by
    intro b
    by_cases hb : W b = 0
    · -- zero block
      have hW0 : (∑ i, a b i) = 0 := by simp [W, hb]
      have hall0 :
          ∀ i ∈ (Finset.univ : Finset (ι b)), a b i = 0 := by
        have hnn : ∀ i ∈ (Finset.univ : Finset (ι b)), (0 : NNReal) ≤ a b i := by
          intro i hi; simp
        have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
        simpa using (this hW0)
      have hnz :
          (∑ i, ((a b i : ℝ) * G.val (f b i))) = 0 := by
        calc
          (∑ i, ((a b i : ℝ) * G.val (f b i)))
              = ∑ i, 0 := by
                    refine Finset.sum_congr rfl (fun i _ => ?_)
                    simp [hall0 i (by simp)]
          _   = 0 := by simp
      have : (W b : ℝ) * G.optVal = 0 := by simp [hb]
      simp [hnz, this]
    · -- positive block: apply the single-block averaging bound
      have hpos_b : (0 : ℝ) < (W b : ℝ) := by
        have : (0 : NNReal) < W b := by
          rwa [pos_iff_ne_zero]
        exact_mod_cast this
      have := (avg_val_le_optVal_pos
                (G := G) (a := fun i => a b i) (f := fun i => f b i)
                (hpos := by
                  simpa [W] using hpos_b))
      -- Multiply the block averaging bound by `W b` and cancel the denominator.
      have := (mul_le_mul_of_nonneg_left this (by exact NNReal.coe_nonneg (W b)))
      have hwR : (W b : ℝ) ≠ 0 := by exact_mod_cast hb
      have hcancel :
        (W b : ℝ) * ((∑ i, ((a b i : ℝ) * G.val (f b i))) / (W b : ℝ))
          = (∑ i, ((a b i : ℝ) * G.val (f b i))) := by
        rw [mul_comm, div_mul_eq_mul_div]
        exact mul_div_cancel_right₀ _ hwR
      rwa [hcancel] at this
  -- Sum the block bounds and divide by the positive denominator.
  have hnum_le :
      (∑ b, ∑ i, ((a b i : ℝ) * G.val (f b i)))
      ≤ (∑ b, (W b : ℝ) * G.optVal) := by
    refine Finset.sum_le_sum (fun b _ => hblock b)
  have hsum_rw :
      (∑ b, (W b : ℝ) * G.optVal) = G.optVal * ((∑ b, W b : NNReal) : ℝ) := by
    calc
      (∑ b, (W b : ℝ) * G.optVal)
          = (∑ b, G.optVal * (W b : ℝ)) := by
                refine Finset.sum_congr rfl (fun _ _ => by ring)
      _   = G.optVal * (∑ b, (W b : ℝ)) := by
                simpa using (Finset.mul_sum (s := (Finset.univ : Finset β))
                                  (a := G.optVal) (f := fun b => (W b : ℝ))).symm
      _   = G.optVal * (((∑ b, W b : NNReal) : ℝ)) := by
                have := (NNReal.coe_sum (s := (Finset.univ : Finset β)) (f := fun b => W b))
                rw [← this]
  have : (∑ b, ∑ i, ((a b i : ℝ) * G.val (f b i))) / den
        ≤ (G.optVal * ((∑ b, W b : NNReal) : ℝ)) / den := by
    rw [← hsum_rw]
    exact div_le_div_of_nonneg_right hnum_le (le_of_lt hdenpos)
  calc (∑ b, ∑ i, ((a b i : ℝ) * G.val (f b i))) / den
      ≤ (G.optVal * ((∑ b, W b : NNReal) : ℝ)) / den := this
    _ = (G.optVal * den) / den := by rw [← show den = ↑(∑ b, W b) by rfl]
    _ = G.optVal := by rw [mul_comm]; exact mul_div_cancel_left₀ G.optVal (ne_of_gt hdenpos)

end
end
end Blocks
end Averaging
end UG

open BigOperators

namespace UG
namespace Averaging
namespace Bounds

noncomputable section
open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- If every `x i ≤ u` and the total nonnegative weight is positive, then the weighted
average of the `x i`'s is ≤ `u`. -/
lemma weighted_avg_le_of_le_const
  (a : ι → NNReal) (x : ι → ℝ) (u : ℝ)
  (hxu : ∀ i, x i ≤ u)
  (hpos : (0 : ℝ) < ((∑ i, a i : NNReal) : ℝ)) :
  (∑ i, ((a i : ℝ) * x i)) / ((∑ i, a i : NNReal) : ℝ) ≤ u := by
  classical
  set S : ℝ := ((∑ i, a i : NNReal) : ℝ)
  have hSpos : 0 < S := hpos
  have hSne : S ≠ 0 := ne_of_gt hSpos
  -- termwise multiply the bound `x i ≤ u` by the nonnegative weight `(a i : ℝ)`
  have hterm :
      ∀ i, ((a i : ℝ) * x i) ≤ ((a i : ℝ) * u) := by
    intro i
    have hnonneg : 0 ≤ (a i : ℝ) := (a i).coe_nonneg
    exact mul_le_mul_of_nonneg_left (hxu i) hnonneg
  have hsum :
      (∑ i, ((a i : ℝ) * x i)) ≤ (∑ i, ((a i : ℝ) * u)) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  -- divide both sides by `S > 0`
  have hdiv :
      (∑ i, ((a i : ℝ) * x i)) / S ≤ (∑ i, ((a i : ℝ) * u)) / S :=
    div_le_div_of_nonneg_right hsum (le_of_lt hSpos)
  have hright :
      (∑ i, ((a i : ℝ) * u)) / S = u := by
    have : (∑ i, ((a i : ℝ) * u)) = ((∑ i, (a i : ℝ)) * u) := by
      simp [Finset.sum_mul]
    calc
      (∑ i, ((a i : ℝ) * u)) / S
          = (((∑ i, (a i : ℝ)) * u)) / S := by simp [this]
      _   = ((u * (∑ i, (a i : ℝ)))) / S := by
              simp [mul_comm]
      _   = (u * S) / S := by
              simp [S]
      _   = u := by
              exact mul_div_cancel_right₀ u hSne
  exact le_trans hdiv (le_of_eq hright)

omit [DecidableEq ι] in
/-- If every `l ≤ x i` and the total nonnegative weight is positive, then `l ≤`
the weighted average of the `x i`'s. -/
lemma const_le_weighted_avg_of_const_le
  (a : ι → NNReal) (x : ι → ℝ) (l : ℝ)
  (hlx : ∀ i, l ≤ x i)
  (hpos : (0 : ℝ) < ((∑ i, a i : NNReal) : ℝ)) :
  l ≤ (∑ i, ((a i : ℝ) * x i)) / ((∑ i, a i : NNReal) : ℝ) := by
  classical
  set S : ℝ := ((∑ i, a i : NNReal) : ℝ)
  have hSpos : 0 < S := hpos
  have hSne : S ≠ 0 := ne_of_gt hSpos
  -- termwise multiply the bound `l ≤ x i` by the nonnegative weight `(a i : ℝ)`
  have hterm :
      ∀ i, ((a i : ℝ) * l) ≤ ((a i : ℝ) * x i) := by
    intro i
    have hnonneg : 0 ≤ (a i : ℝ) := (a i).coe_nonneg
    exact mul_le_mul_of_nonneg_left (hlx i) hnonneg
  have hsum :
      (∑ i, ((a i : ℝ) * l)) ≤ (∑ i, ((a i : ℝ) * x i)) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  -- divide both sides by `S > 0`
  have hdiv :
      (∑ i, ((a i : ℝ) * l)) / S ≤ (∑ i, ((a i : ℝ) * x i)) / S :=
    div_le_div_of_nonneg_right hsum (le_of_lt hSpos)
  have hleft :
      (∑ i, ((a i : ℝ) * l)) / S = l := by
    have : (∑ i, ((a i : ℝ) * l)) = ((∑ i, (a i : ℝ)) * l) := by
      simp [Finset.sum_mul]
    calc
      (∑ i, ((a i : ℝ) * l)) / S
          = (((∑ i, (a i : ℝ)) * l)) / S := by simp [this]
      _   = ((l * (∑ i, (a i : ℝ)))) / S := by
              simp [mul_comm]
      _   = (l * S) / S := by
              simp [S]
      _   = l := by
              exact mul_div_cancel_right₀ l hSne
  exact le_trans (le_of_eq hleft.symm) hdiv

omit [DecidableEq ι] in
/-- The weighted average of values bounded between `l` and `u` lies in `Icc l u`
provided the total nonnegative weight is positive. -/
lemma weighted_avg_mem_Icc
  (a : ι → NNReal) (x : ι → ℝ) (l u : ℝ)
  (hlx : ∀ i, l ≤ x i) (hxu : ∀ i, x i ≤ u)
  (hpos : (0 : ℝ) < ((∑ i, a i : NNReal) : ℝ)) :
  (∑ i, ((a i : ℝ) * x i)) / ((∑ i, a i : NNReal) : ℝ) ∈ Set.Icc l u := by
  refine ⟨?lower, ?upper⟩
  · exact const_le_weighted_avg_of_const_le a x l hlx hpos
  · exact weighted_avg_le_of_le_const a x u hxu hpos

omit [DecidableEq ι] in
/-- A particularly useful corollary for probabilities:
if `0 ≤ x i ≤ 1` for all `i` and the total weight is positive, then the weighted
average lies in `[0,1]`. -/
lemma weighted_avg_unit_interval
  (a : ι → NNReal) (x : ι → ℝ)
  (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
  (hpos : (0 : ℝ) < ((∑ i, a i : NNReal) : ℝ)) :
  (∑ i, ((a i : ℝ) * x i)) / ((∑ i, a i : NNReal) : ℝ) ∈ Set.Icc (0 : ℝ) (1 : ℝ) := by
  simpa using
    weighted_avg_mem_Icc a x (0 : ℝ) (1 : ℝ) (by intro i; simpa using hx0 i) (by intro i; simpa using hx1 i) hpos

end
end Bounds
end Averaging
end UG
namespace UG
namespace Averaging
namespace Moments

noncomputable section
open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- With nonnegative weights `a` (having positive total mass) and data `x : ι → ℝ`,
let `μ` be the weighted mean. The *centering* identity says
`∑ a i * (x i - μ) = 0`. -/
lemma sum_centered_eq_zero
  (a : ι → NNReal) (x : ι → ℝ)
  (hpos : (0 : ℝ) < ((∑ i, a i : NNReal) : ℝ)) :
  let S : ℝ := ((∑ i, a i : NNReal) : ℝ)
  let μ : ℝ := (∑ i, ((a i : ℝ) * x i)) / S
  (∑ i, ((a i : ℝ) * (x i - μ))) = 0 := by
  classical
  intro S μ
  have hSne : S ≠ 0 := ne_of_gt hpos
  have hμS :
      μ * S = (∑ i, (a i : ℝ) * x i) := by
    calc
      μ * S
          = (((∑ i, (a i : ℝ) * x i) / S) * S) := rfl
      _   = (((∑ i, (a i : ℝ) * x i) * S) / S) := by
              simp [div_mul_eq_mul_div]
      _   = (∑ i, (a i : ℝ) * x i) := by
              exact mul_div_cancel_right₀ (∑ i, (a i : ℝ) * x i) hSne
  calc
    ∑ i, ((a i : ℝ) * (x i - μ))
        = ∑ i, (((a i : ℝ) * x i) - ((a i : ℝ) * μ)) := by
            simp [mul_sub]
    _   = (∑ i, ((a i : ℝ) * x i)) - (∑ i, ((a i : ℝ) * μ)) := by
            simp [Finset.sum_sub_distrib]
    _   = (∑ i, ((a i : ℝ) * x i)) - ((∑ i, (a i : ℝ)) * μ) := by
            simp [Finset.sum_mul, mul_comm]
    _   = (∑ i, ((a i : ℝ) * x i)) - (μ * S) := by
            simp [S, mul_comm]
    _   = 0 := by
            simp [hμS, sub_self]

omit [DecidableEq ι] in
/-- **Huygens' (variance) decomposition, weighted discrete form.**
For nonnegative weights `a` with positive total mass, letting `μ` be the weighted mean,
for any real `t` we have
```

∑ a i * (x i - t)^2
= ∑ a i * (x i - μ)^2 + S * (μ - t)^2,

```
where `S = (∑ a i : NNReal : ℝ)`.
-/
lemma weighted_sq_error_decomp
  (a : ι → NNReal) (x : ι → ℝ) (t : ℝ)
  (hpos : (0 : ℝ) < ((∑ i, a i : NNReal) : ℝ)) :
  let S : ℝ := ((∑ i, a i : NNReal) : ℝ)
  let μ : ℝ := (∑ i, ((a i : ℝ) * x i)) / S
  (∑ i, ((a i : ℝ) * (x i - t)^2))
    = (∑ i, ((a i : ℝ) * (x i - μ)^2)) + S * (μ - t)^2 := by
  classical
  intro S μ
  have hcen := sum_centered_eq_zero a x hpos
  -- Expand (x - t) = (x - μ) + (μ - t), square and sum
  have hexp :
      ∀ i, (x i - t)^2
            = (x i - μ)^2 + 2 * (x i - μ) * (μ - t) + (μ - t)^2 := by
    intro i; ring
  -- Turn the big sum into three pieces (square, cross, constant)
  have :
      (∑ i, ((a i : ℝ) * (x i - t)^2))
        = (∑ i, ((a i : ℝ) * (x i - μ)^2))
          + (∑ i, ((a i : ℝ) * (2 * (x i - μ) * (μ - t))))
          + (∑ i, ((a i : ℝ) * (μ - t)^2)) := by
    calc
      (∑ i, ((a i : ℝ) * (x i - t)^2))
          = (∑ i, ((a i : ℝ) * ((x i - μ)^2
                                  + 2 * (x i - μ) * (μ - t)
                                  + (μ - t)^2))) := by
                simp [hexp]
      _   = (∑ i, ((a i : ℝ) * ((x i - μ)^2
                                  + 2 * (x i - μ) * (μ - t))))
            + (∑ i, ((a i : ℝ) * (μ - t)^2)) := by
                simp [Finset.sum_add_distrib, mul_add, add_assoc]
      _   = ( (∑ i, ((a i : ℝ) * (x i - μ)^2))
              + (∑ i, ((a i : ℝ) * (2 * (x i - μ) * (μ - t)))) )
            + (∑ i, ((a i : ℝ) * (μ - t)^2)) := by
                simp [Finset.sum_add_distrib, mul_add]
  -- Factor out constants from the cross and constant terms
  have hcross :
      (∑ i, ((a i : ℝ) * (2 * (x i - μ) * (μ - t))))
        = (2 * (μ - t)) * (∑ i, ((a i : ℝ) * (x i - μ))) := by
    simp [mul_comm, mul_left_comm, mul_assoc, Finset.mul_sum]
  have hconst :
      (∑ i, ((a i : ℝ) * (μ - t)^2))
        = (μ - t)^2 * (∑ i, (a i : ℝ)) := by
    simp [Finset.sum_mul, mul_comm]
  -- Use centering to kill the cross term, and rewrite ∑ (a i) as S
  have hsum_a : (∑ i, (a i : ℝ)) = S := by simp [S]
  calc
    (∑ i, ((a i : ℝ) * (x i - t)^2))
        = (∑ i, ((a i : ℝ) * (x i - μ)^2))
          + (∑ i, ((a i : ℝ) * (2 * (x i - μ) * (μ - t))))
          + (∑ i, ((a i : ℝ) * (μ - t)^2)) := this
    _   = (∑ i, ((a i : ℝ) * (x i - μ)^2))
          + ((2 * (μ - t)) * (∑ i, ((a i : ℝ) * (x i - μ))))
          + ((μ - t)^2 * (∑ i, (a i : ℝ))) := by
            simp [hcross, hconst]
    _   = (∑ i, ((a i : ℝ) * (x i - μ)^2)) + 0 + (S * (μ - t)^2) := by
            have : (∑ i, ((a i : ℝ) * (x i - μ))) = 0 := hcen
            simp [this, hsum_a, mul_comm]
    _   = (∑ i, ((a i : ℝ) * (x i - μ)^2)) + S * (μ - t)^2 := by ring

omit [DecidableEq ι] in
/-- The weighted mean minimizes the weighted squared error. -/
lemma weighted_sq_error_minimizer
  (a : ι → NNReal) (x : ι → ℝ)
  (hpos : (0 : ℝ) < ((∑ i, a i : NNReal) : ℝ)) :
  let S : ℝ := ((∑ i, a i : NNReal) : ℝ)
  let μ : ℝ := (∑ i, ((a i : ℝ) * x i)) / S
  ∀ t : ℝ,
    (∑ i, ((a i : ℝ) * (x i - μ)^2))
      ≤ (∑ i, ((a i : ℝ) * (x i - t)^2)) := by
  classical
  intro S μ t
  have hdecomp := weighted_sq_error_decomp a x t hpos
  have hSnonneg : 0 ≤ S := by
    simp only [S]
    exact (∑ i, a i).coe_nonneg
  have hsq : 0 ≤ (μ - t)^2 := by have := sq_nonneg (μ - t); simpa [pow_two] using this
  have hterm : 0 ≤ S * (μ - t)^2 := mul_nonneg hSnonneg hsq
  -- From the decomposition, the RHS is LHS + nonnegative
  calc  ∑ i, ((a i : ℝ) * (x i - μ)^2)
      ≤ (∑ i, ((a i : ℝ) * (x i - μ)^2)) + S * (μ - t)^2 := by linarith
    _ = ∑ i, ((a i : ℝ) * (x i - t)^2) := by rw [← hdecomp]

omit [DecidableEq ι] in
/-- Nonnegativity of the (normalized) weighted variance. -/
lemma weighted_variance_nonneg
  (a : ι → NNReal) (x : ι → ℝ)
  (hpos : (0 : ℝ) < ((∑ i, a i : NNReal) : ℝ)) :
  let S : ℝ := ((∑ i, a i : NNReal) : ℝ)
  let μ : ℝ := (∑ i, ((a i : ℝ) * x i)) / S
  0 ≤ (∑ i, ((a i : ℝ) * (x i - μ)^2)) / S := by
  classical
  intro S μ
  have hSpos : 0 < S := hpos
  have hSnonneg : 0 ≤ S := le_of_lt hSpos
  have hnum_nonneg :
      0 ≤ (∑ i, ((a i : ℝ) * (x i - μ)^2)) := by
    have hterm : ∀ i, 0 ≤ (a i : ℝ) * (x i - μ)^2 := by
      intro i
      have h_ai : 0 ≤ (a i : ℝ) := (a i).coe_nonneg
      have h_sq : 0 ≤ (x i - μ)^2 := by have := sq_nonneg (x i - μ); simpa [pow_two] using this
      exact mul_nonneg h_ai h_sq
    exact Finset.sum_nonneg (by intro i _; exact hterm i)
  exact div_nonneg hnum_nonneg hSnonneg

end
end Moments
end Averaging
end UG
namespace UG
namespace Averaging
namespace Moments

noncomputable section
open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Weighted mean of translated data. -/
lemma weighted_mean_add_const
  (a : ι → NNReal) (x : ι → ℝ) (c : ℝ)
  (hpos : (0 : ℝ) < ((∑ i, a i : NNReal) : ℝ)) :
  let S : ℝ := ((∑ i, a i : NNReal) : ℝ)
  let μx : ℝ := (∑ i, ((a i : ℝ) * x i)) / S
  let μxc : ℝ := (∑ i, ((a i : ℝ) * (x i + c))) / S
  μxc = μx + c := by
  intro S μx μxc
  have hSne : S ≠ 0 := ne_of_gt hpos
  have hsum :
      (∑ i, ((a i : ℝ) * (x i + c)))
        = (∑ i, ((a i : ℝ) * x i)) + (∑ i, (a i : ℝ)) * c := by
    calc
      (∑ i, ((a i : ℝ) * (x i + c)))
          = (∑ i, ((a i : ℝ) * x i + (a i : ℝ) * c)) := by
              simp [mul_add]
      _   = (∑ i, ((a i : ℝ) * x i)) + (∑ i, ((a i : ℝ) * c)) := by
              simp [Finset.sum_add_distrib]
      _   = (∑ i, ((a i : ℝ) * x i)) + (∑ i, (a i : ℝ)) * c := by
              rw [Finset.sum_mul]
  have hsum_a : (∑ i, (a i : ℝ)) = S := by simp [S]
  calc
    μxc
        = ((∑ i, ((a i : ℝ) * x i)) + (∑ i, (a i : ℝ)) * c) / S := by
            simp [μxc, hsum]
    _   = (∑ i, ((a i : ℝ) * x i)) / S + ((∑ i, (a i : ℝ)) * c) / S := by
            simp [add_div]
    _   = μx + c := by
            have : ((∑ i, (a i : ℝ)) * c) / S = c := by
              rw [hsum_a, mul_comm]
              exact mul_div_cancel_right₀ c hSne
            simp [μx, this]

omit [DecidableEq ι] in
/-- Translation invariance of (unnormalized) weighted variance. -/
lemma weighted_variance_add_const_invariant
  (a : ι → NNReal) (x : ι → ℝ) (c : ℝ)
  (hpos : (0 : ℝ) < ((∑ i, a i : NNReal) : ℝ)) :
  let S : ℝ := ((∑ i, a i : NNReal) : ℝ)
  let μx : ℝ := (∑ i, ((a i : ℝ) * x i)) / S
  let μxc : ℝ := (∑ i, ((a i : ℝ) * (x i + c))) / S
  (∑ i, ((a i : ℝ) * (x i + c - μxc)^2))
     = (∑ i, ((a i : ℝ) * (x i - μx)^2)) := by
  intro S μx μxc
  have hμ : μxc = μx + c :=
    weighted_mean_add_const a x c hpos
  have hdiff : ∀ i, (x i + c - (μx + c)) = x i - μx := by
    intro i; simp
  calc
    (∑ i, ((a i : ℝ) * (x i + c - μxc)^2))
        = (∑ i, ((a i : ℝ) * (x i + c - (μx + c))^2)) := by
              simp [hμ]
    _   = (∑ i, ((a i : ℝ) * (x i - μx)^2)) := by
              simp [hdiff]

omit [DecidableEq ι] in
/-- Weighted mean under scalar multiplication. -/
lemma weighted_mean_smul
  (a : ι → NNReal) (x : ι → ℝ) (s : ℝ) :
  let S : ℝ := ((∑ i, a i : NNReal) : ℝ)
  let μx : ℝ := (∑ i, ((a i : ℝ) * x i)) / S
  let μsx : ℝ := (∑ i, ((a i : ℝ) * (s * x i))) / S
  μsx = s * μx := by
  intro S μx μsx
  have hsum :
      (∑ i, ((a i : ℝ) * (s * x i)))
        = s * (∑ i, ((a i : ℝ) * x i)) := by
    calc
      (∑ i, ((a i : ℝ) * (s * x i)))
          = (∑ i, (s * ((a i : ℝ) * x i))) := by
              simp [mul_comm, mul_assoc]
      _   = s * (∑ i, ((a i : ℝ) * x i)) := by
              simp [Finset.mul_sum]
  simp [μsx, μx, hsum, mul_div_assoc]

omit [DecidableEq ι] in
/-- Scaling of (unnormalized) weighted variance. -/
lemma weighted_variance_smul
  (a : ι → NNReal) (x : ι → ℝ) (s : ℝ) :
  let S : ℝ := ((∑ i, a i : NNReal) : ℝ)
  let μx : ℝ := (∑ i, ((a i : ℝ) * x i)) / S
  let μsx : ℝ := (∑ i, ((a i : ℝ) * (s * x i))) / S
  (∑ i, ((a i : ℝ) * (s * x i - μsx)^2))
     = s^2 * (∑ i, ((a i : ℝ) * (x i - μx)^2)) := by
  intro S μx μsx
  have hμ : μsx = s * μx :=
    weighted_mean_smul a x s
  have hlin : ∀ i, s * x i - (s * μx) = s * (x i - μx) := by
    intro i; ring
  calc
    (∑ i, ((a i : ℝ) * (s * x i - μsx)^2))
        = (∑ i, ((a i : ℝ) * (s * x i - s * μx)^2)) := by
              simp [hμ]
    _   = (∑ i, ((a i : ℝ) * (s * (x i - μx))^2)) := by
              simp [hlin]
    _   = (∑ i, ((a i : ℝ) * (s^2 * (x i - μx)^2))) := by
              simp [pow_two, mul_comm, mul_left_comm, mul_assoc]
    _   = (∑ i, (s^2 * ((a i : ℝ) * (x i - μx)^2))) := by
              simp [mul_left_comm]
    _   = s^2 * (∑ i, ((a i : ℝ) * (x i - μx)^2)) := by
              simp [Finset.mul_sum]

omit [DecidableEq ι] in
/-- Uniqueness of the weighted mean as the minimizer of squared error. -/
lemma weighted_sq_error_minimizer_unique
  (a : ι → NNReal) (x : ι → ℝ)
  (hpos : (0 : ℝ) < ((∑ i, a i : NNReal) : ℝ)) :
  let S : ℝ := ((∑ i, a i : NNReal) : ℝ)
  let μ : ℝ := (∑ i, ((a i : ℝ) * x i)) / S
  ∀ t : ℝ,
      (∑ i, ((a i : ℝ) * (x i - t)^2))
        = (∑ i, ((a i : ℝ) * (x i - μ)^2)) ↔ t = μ := by
  classical
  intro S μ t
  constructor
  · intro hEq
    have hdecomp :=
      weighted_sq_error_decomp a x t hpos
    have h' :
      (∑ i, ((a i : ℝ) * (x i - μ)^2)) + S * (μ - t)^2
        = (∑ i, ((a i : ℝ) * (x i - μ)^2)) + 0 := by
      calc (∑ i, ((a i : ℝ) * (x i - μ)^2)) + S * (μ - t)^2
          = ∑ i, ((a i : ℝ) * (x i - t)^2) := hdecomp.symm
        _ = ∑ i, ((a i : ℝ) * (x i - μ)^2) := hEq
        _ = (∑ i, ((a i : ℝ) * (x i - μ)^2)) + 0 := by rw [add_zero]
    have hzero : S * (μ - t)^2 = 0 := add_left_cancel h'
    have hsq0 : (μ - t)^2 = 0 := by
      rcases (mul_eq_zero.mp hzero) with hS0 | hsq
      · exact (False.elim ((ne_of_gt hpos) hS0))
      · exact hsq
    have hlin : μ - t = 0 := by
      have : (μ - t) * (μ - t) = 0 := by simpa [pow_two] using hsq0
      exact mul_self_eq_zero.mp this
    exact (sub_eq_zero.mp hlin).symm
  · intro ht
    simp [ht]

end
end Moments
end Averaging
end UG
