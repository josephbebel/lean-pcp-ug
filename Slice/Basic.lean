import Mathlib.Data.Fintype.Powerset

/-!
# The Johnson slice

This file defines the Johnson slice `Ω(n,r)`, the set of all `r`-element subsets of
`{0, 1, ..., n-1}`, together with the elementary swap and the compression shift on it.

## Main definitions

* `Slice n r`: the Johnson slice `Ω(n,r)` as a subtype of `Finset (Fin n)`.
* `Slice.swap`: the elementary swap replacing one element with another.
* `Slice.shift`: the compression shift replacing a larger element with a smaller one.
* `Slice.LeftCompressed`: families closed under all shifts.

## Main results

* `Slice.card`: the cardinality is the binomial coefficient `C(n,r)`.
* `shift_comm_of_disjoint`, `shift_overlap_same_add`: shifts with disjoint index pairs commute;
  two applicable shifts adding the same element and removing different ones do not.
* `shift_idem`: shifts are idempotent.
* `shift_injective_applicable`: shifts are injective on applicable states.
* `card_filter_mem` / `card_filter_notMem`: counting slices that contain or avoid a coordinate.

The Johnson slice carries a natural random walk (see `Slice.Walk`), and the compression
shifts preserve measure and do not increase energy (see the `Slice.Compression` modules).
-/

noncomputable section

namespace Slice

/-- **The Johnson slice `Ω(n,m)`.**

The type of `m`-element subsets of `Fin n`, represented as `Finset (Fin n)` with
a cardinality proof. This is the state space for the Johnson walk.

The notation follows Brouwer–Haemers: `n` is the ground set size and `m` the subset size. -/
@[simp, reducible] def _root_.Slice (n m : ℕ) : Type := { S : Finset (Fin n) // S.card = m }

section

variable {n r : ℕ}

instance instFintype : Fintype (Slice n r) := by
  classical
  infer_instance

instance instDecidableEqSlice : DecidableEq (Slice n r) := by
  classical
  infer_instance

/-- **Slice cardinality is the binomial coefficient**: `|Ω(n,r)| = C(n,r)`. -/
@[simp] lemma card : Fintype.card (Slice n r) = Nat.choose n r := by
  classical
  rw [Fintype.card_subtype]
  -- the filtered set is `powersetCard r univ`
  have filter_eq_powersetCard :
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card = r)) =
      Finset.powersetCard r (Finset.univ : Finset (Fin n)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨Finset.subset_univ S, h⟩, fun h => h.2⟩
  rw [filter_eq_powersetCard]
  rw [Finset.card_powersetCard]
  have card_univ : Finset.card (Finset.univ : Finset (Fin n)) = n := by
    simp [Finset.card_univ]
  rw [card_univ]

@[simp] lemma card_coe (S : Slice n r) : (S : Finset (Fin n)).card = r :=
  S.property

/-- **Elementary swap operation.**

Replace element `a ∈ S` with element `b ∉ S`, yielding `(S \ {a}) ∪ {b}`.
This is a single step of the Johnson walk. -/
def swap [DecidableEq (Fin n)]
    (S : Slice n r) (a : Fin n) (ha : a ∈ (S : Finset _) )
    (b : Fin n) (hb : b ∉ (S : Finset _) ) : Slice n r := by
  classical
  refine ⟨insert b (S.1.erase a), ?_⟩
  have hb' : b ∉ S.1.erase a := by
    simp [hb]
  have hcardInsert :
      (insert b (S.1.erase a)).card = (S.1.erase a).card + 1 :=
    Finset.card_insert_of_notMem hb'
  have hcardErase : (S.1.erase a).card + 1 = S.1.card :=
    Finset.card_erase_add_one (s := S.1) ha
  calc
    (insert b (S.1.erase a)).card
        = (S.1.erase a).card + 1 := hcardInsert
    _ = S.1.card := by
          simpa [Nat.add_comm] using hcardErase
    _ = r := S.property

/-- The underlying finset of `swap S a ha b hb` is `insert b (S.erase a)`. -/
lemma swap_val [DecidableEq (Fin n)] (S : Slice n r) (a : Fin n) (ha : a ∈ (S : Finset _))
    (b : Fin n) (hb : b ∉ (S : Finset _)) :
    (swap S a ha b hb).val = insert b (S.val.erase a) := by
  classical
  simp [swap]

/-- After the swap, `b ∈ swap S a ha b hb`. -/
lemma swap_mem_of_nmem [DecidableEq (Fin n)] (S : Slice n r) (ha : a ∈ (S : Finset _))
    (hb : b ∉ (S : Finset _)) :
    b ∈ (swap S a ha b hb : Finset _) := by
  classical
  simp only [swap_val]
  exact Finset.mem_insert_self b (S.val.erase a)

/-- After the swap, `a ∉ swap S a ha b hb`. -/
lemma swap_nmem_of_mem [DecidableEq (Fin n)] (S : Slice n r) (ha : a ∈ (S : Finset _))
    (hb : b ∉ (S : Finset _)) :
    a ∉ (swap S a ha b hb : Finset _) := by
  classical
  rw [swap_val]
  intro h
  rw [Finset.mem_insert] at h
  rcases h with h_eq | h_erase
  · -- Case a = b: contradicts that a ∈ S and b ∉ S
    subst h_eq
    exact hb ha
  · -- Case a ∈ S.val.erase a: requires a ≠ a, contradiction
    rw [Finset.mem_erase] at h_erase
    exact h_erase.1 rfl

/-- **Swap is involutive**: swapping `a` for `b` and then `b` for `a` returns `S`. -/
lemma swap_swap [DecidableEq (Fin n)] (S : Slice n r) (ha : a ∈ (S : Finset _))
    (hb : b ∉ (S : Finset _)) :
    swap (swap S a ha b hb) b (swap_mem_of_nmem S ha hb) a (swap_nmem_of_mem S ha hb) = S := by
  classical
  ext x
  constructor
  · intro hx
    rw [swap_val, Finset.mem_insert] at hx
    rcases hx with rfl | hx_erase
    · exact ha
    · rw [Finset.mem_erase] at hx_erase
      obtain ⟨hne_b, hx_insert⟩ := hx_erase
      rw [swap_val, Finset.mem_insert] at hx_insert
      rcases hx_insert with rfl | hx_erase2
      · exact absurd rfl hne_b
      · rw [Finset.mem_erase] at hx_erase2
        exact hx_erase2.2
  · intro hx
    rw [swap_val, Finset.mem_insert]
    by_cases hxa : x = a
    · left; exact hxa
    · right
      rw [Finset.mem_erase]
      constructor
      · intro hxb
        subst hxb
        exact hb hx
      · rw [swap_val, Finset.mem_insert]
        by_cases hxb : x = b
        · subst hxb; exact absurd hx hb
        · right
          rw [Finset.mem_erase]
          exact ⟨hxa, hx⟩

section Compression

variable [DecidableEq (Fin n)]

/-- **Compression shift operation.**

For `i < j`, replace `j` with `i` in `S` if `j ∈ S` and `i ∉ S`.
Otherwise, leave `S` unchanged. This is the elementary compression operation. -/
def shift (i j : Fin n) (hij : i < j) (S : Slice n r) : Slice n r := by
  classical
  by_cases hcond : j ∈ (S : Finset (Fin n)) ∧ i ∉ (S : Finset (Fin n))
  · refine ⟨insert i (S.1.erase j), ?_⟩
    have hi : i ∉ S.1.erase j := by
      simp [Finset.mem_erase, hcond.2, ne_of_lt hij]
    have hcardInsert :
        (insert i (S.1.erase j)).card = (S.1.erase j).card + 1 :=
      Finset.card_insert_of_notMem hi
    have hcardErase : (S.1.erase j).card + 1 = S.1.card :=
      Finset.card_erase_add_one (s := S.1) hcond.1
    calc
      (insert i (S.1.erase j)).card
          = (S.1.erase j).card + 1 := hcardInsert
      _ = S.1.card := by
            simpa [Nat.add_comm] using hcardErase
      _ = r := S.property
  · simpa [hcond] using S

@[simp] lemma shift_of_not_applicable {i j : Fin n} {hij : i < j} {S : Slice n r}
    (hcond : ¬ (j ∈ (S : Finset _) ∧ i ∉ (S : Finset _))) :
    shift i j hij S = S := by
  classical
  simp [shift, hcond]

@[simp] lemma shift_applicable {i j : Fin n} {hij : i < j} {S : Slice n r}
  (hj : j ∈ (S : Finset _)) (hi : i ∉ (S : Finset _)) :
    shift i j hij S =
      ⟨insert i (S.1.erase j), by
        classical
        have hi' : i ∉ S.1.erase j := by
          simp [Finset.mem_erase, hi, ne_of_lt hij]
        have hcardInsert :
            (insert i (S.1.erase j)).card = (S.1.erase j).card + 1 :=
          Finset.card_insert_of_notMem hi'
        have hcardErase : (S.1.erase j).card + 1 = S.1.card :=
          Finset.card_erase_add_one (s := S.1) hj
        calc
          (insert i (S.1.erase j)).card
              = (S.1.erase j).card + 1 := hcardInsert
          _ = S.1.card := by
                simpa [Nat.add_comm] using hcardErase
          _ = r := S.property⟩ := by
  classical
  simp [shift, hj, hi]

/-- When the shift applies (`j ∈ S`, `i ∉ S`), its value is `insert i (S.erase j)`. -/
lemma shift_val_eq (i j : Fin n) (hij : i < j) (S : Slice n r)
    (h_app : j ∈ S.val ∧ i ∉ S.val) :
    (shift i j hij S).val = insert i (S.val.erase j) := by
  have := shift_applicable (hij := hij) (S := S) h_app.1 h_app.2
  exact congrArg Subtype.val this

/-- If the shift applies, `i ∈ shift i j hij S`. -/
lemma mem_shift_of_added (i j : Fin n) (hij : i < j) (S : Slice n r)
    (h_app : j ∈ S.val ∧ i ∉ S.val) :
    i ∈ (shift i j hij S).val := by
  rw [shift_val_eq i j hij S h_app]
  exact Finset.mem_insert_self i (S.val.erase j)

/-- If the shift applies, `j ∉ shift i j hij S`. -/
lemma not_mem_shift_of_removed (i j : Fin n) (hij : i < j) (S : Slice n r)
    (h_app : j ∈ S.val ∧ i ∉ S.val) :
    j ∉ (shift i j hij S).val := by
  rw [shift_val_eq i j hij S h_app]
  intro h
  simp only [Finset.mem_insert, Finset.mem_erase] at h
  cases h with
  | inl h_eq => exact (ne_of_lt hij) h_eq.symm
  | inr h_mem => exact h_mem.1 rfl

/-- **Membership preservation for non-shifted elements.**

Elements different from both `i` and `j` have unchanged membership. -/
lemma mem_shift_iff_of_disjoint (i j : Fin n) (hij : i < j) (S : Slice n r)
    (h_app : j ∈ S.val ∧ i ∉ S.val) (x : Fin n)
    (hx : x ≠ i ∧ x ≠ j) :
    x ∈ (shift i j hij S).val ↔ x ∈ S.val := by
  rw [shift_val_eq i j hij S h_app]
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro h
    cases h with
    | inl h_eq => exact absurd h_eq hx.1
    | inr h_mem => exact h_mem.2
  · intro h
    right
    exact ⟨hx.2, h⟩

/-- **Commutativity of disjoint shifts.**

Shifts with disjoint index pairs `(i,j)` and `(i',j')` commute. -/
lemma shift_comm_of_disjoint (i j i' j' : Fin n) (hij : i < j) (hi'j' : i' < j')
    (S : Slice n r)
    (h_app : j ∈ S.val ∧ i ∉ S.val)
    (h_app' : j' ∈ S.val ∧ i' ∉ S.val)
    (h_disjoint : i ≠ i' ∧ i ≠ j' ∧ j ≠ i' ∧ j ≠ j') :
    shift i j hij (shift i' j' hi'j' S) = shift i' j' hi'j' (shift i j hij S) := by
  have h_shift_i'j'_val : (shift i' j' hi'j' S : Finset _) = insert i' (S.val.erase j') :=
    shift_val_eq i' j' hi'j' S h_app'

  have h_shift_ij_val : (shift i j hij S : Finset _) = insert i (S.val.erase j) :=
    shift_val_eq i j hij S h_app

  -- `shift i j` still applies after `shift i' j'`
  have h_j_in : j ∈ (shift i' j' hi'j' S : Finset _) := by
    rw [h_shift_i'j'_val]
    simp only [Finset.mem_insert, Finset.mem_erase]
    right
    exact ⟨h_disjoint.2.2.2, h_app.1⟩

  have h_i_notin : i ∉ (shift i' j' hi'j' S : Finset _) := by
    rw [h_shift_i'j'_val]
    simp only [Finset.mem_insert, Finset.mem_erase]
    intro h
    cases h with
    | inl h_eq => exact h_disjoint.1 h_eq
    | inr h_mem => exact h_app.2 h_mem.2

  -- `shift i' j'` still applies after `shift i j`
  have h_j'_in : j' ∈ (shift i j hij S : Finset _) := by
    rw [h_shift_ij_val]
    simp only [Finset.mem_insert, Finset.mem_erase]
    right
    exact ⟨h_disjoint.2.2.2.symm, h_app'.1⟩

  have h_i'_notin : i' ∉ (shift i j hij S : Finset _) := by
    rw [h_shift_ij_val]
    simp only [Finset.mem_insert, Finset.mem_erase]
    intro h
    cases h with
    | inl h_eq => exact h_disjoint.1 h_eq.symm
    | inr h_mem => exact h_app'.2 h_mem.2

  have lhs_val : (shift i j hij (shift i' j' hi'j' S) : Finset _) =
      insert i ((shift i' j' hi'j' S : Finset _).erase j) := by
    exact shift_val_eq i j hij (shift i' j' hi'j' S) ⟨h_j_in, h_i_notin⟩

  have rhs_val : (shift i' j' hi'j' (shift i j hij S) : Finset _) =
      insert i' ((shift i j hij S : Finset _).erase j') := by
    exact shift_val_eq i' j' hi'j' (shift i j hij S) ⟨h_j'_in, h_i'_notin⟩

  apply Subtype.ext
  rw [lhs_val, rhs_val, h_shift_i'j'_val, h_shift_ij_val]
  ext x
  simp only [Finset.mem_insert, Finset.mem_erase]

  constructor
  · intro h
    cases h with
    | inl hxi =>
      right
      constructor
      · -- `i ≠ j'`
        intro hxj'
        exact h_disjoint.2.1 (hxi.symm.trans hxj')
      · left; exact hxi
    | inr h =>
      cases h.2 with
      | inl hxi' =>
        left; exact hxi'
      | inr h' =>
        right
        constructor
        · exact h'.1
        · right
          exact ⟨h.1, h'.2⟩
  · intro h
    cases h with
    | inl hxi' =>
      right
      constructor
      · -- `i' ≠ j`
        intro hxj
        exact h_disjoint.2.2.1 (hxi'.symm.trans hxj).symm
      · left; exact hxi'
    | inr h =>
      cases h.2 with
      | inl hxi =>
        left; exact hxi
      | inr h' =>
        right
        constructor
        · exact h'.1
        · right
          exact ⟨h.1, h'.2⟩

/-- **Non-commutativity of overlapping shifts.**

If `shift i j` and `shift i j'` with `j ≠ j'` both apply to `U`, they do not commute: after either
shift adds `i`, the other becomes inapplicable, and the two results differ. -/
lemma shift_overlap_same_add
    (i j j' : Fin n) (r : ℕ) (U : Slice n r)
    (hij : i < j) (hij' : i < j')
    (h_ne : j ≠ j')
    (h_app : j ∈ U.val ∧ i ∉ U.val)
    (h_app' : j' ∈ U.val ∧ i ∉ U.val) :
    ¬∃ (h : i < j'), Slice.shift i j' h (Slice.shift i j hij U) =
                      Slice.shift i j hij (Slice.shift i j' h U) := by
  intro ⟨h, heq⟩

  have h_i_in_shifted : i ∈ (shift i j hij U).val :=
    mem_shift_of_added i j hij U h_app

  have h_not_app_left : ¬(j' ∈ (shift i j hij U).val ∧ i ∉ (shift i j hij U).val) := by
    intro ⟨_, hi_notin⟩
    exact hi_notin h_i_in_shifted

  have h_lhs : shift i j' h (shift i j hij U) = shift i j hij U :=
    shift_of_not_applicable h_not_app_left

  have h_i_in_shifted' : i ∈ (shift i j' h U).val :=
    mem_shift_of_added i j' h U h_app'

  have h_not_app_right : ¬(j ∈ (shift i j' h U).val ∧ i ∉ (shift i j' h U).val) := by
    intro ⟨_, hi_notin⟩
    exact hi_notin h_i_in_shifted'

  have h_rhs : shift i j hij (shift i j' h U) = shift i j' h U :=
    shift_of_not_applicable h_not_app_right

  have h_shifts_eq : shift i j hij U = shift i j' h U := by
    rw [h_lhs, h_rhs] at heq
    exact heq

  have h_j_notin : j ∉ (shift i j hij U).val :=
    not_mem_shift_of_removed i j hij U h_app

  have h_j'_notin : j' ∉ (shift i j' h U).val :=
    not_mem_shift_of_removed i j' h U h_app'

  have h_vals_eq : (shift i j hij U).val = (shift i j' h U).val :=
    congrArg Subtype.val h_shifts_eq

  have h_j'_in_shift_ij : j' ∈ (shift i j hij U).val := by
    apply (mem_shift_iff_of_disjoint i j hij U h_app j' ⟨(ne_of_lt hij').symm, h_ne.symm⟩).mpr
    exact h_app'.1

  rw [← h_vals_eq] at h_j'_notin
  exact h_j'_notin h_j'_in_shift_ij

/-- **Left-compressed family predicate.**

A family `U` is left-compressed if applying any shift `(i,j)` with `i < j` to any
member of `U` yields another member of `U`. -/
def LeftCompressed (U : Finset (Slice n r)) : Prop :=
  ∀ {i j : Fin n} (hij : i < j) {S : Slice n r}, S ∈ U →
      shift i j hij S ∈ U

lemma in_compress_or_shift {i j : Fin n} {hij : i < j} {S : Slice n r}
    (U : Finset (Slice n r))
    (hS : S ∈ U ∪ U.image (fun T => shift i j hij T)) :
    (S ∈ U ∨ ∃ T ∈ U, S = shift i j hij T) := by
  classical
  rcases Finset.mem_union.mp hS with hU | hshift
  · exact Or.inl hU
  · rcases Finset.mem_image.mp hshift with ⟨T, hT, rfl⟩
    exact Or.inr ⟨T, hT, rfl⟩

@[simp] lemma shift_idem {i j : Fin n} {hij : i < j} (S : Slice n r) :
    shift i j hij (shift i j hij S) =
      shift i j hij S := by
  classical
  by_cases hcond : j ∈ (S : Finset _) ∧ i ∉ (S : Finset _)
  · have hrepr :
        (shift i j hij S : Finset (Fin n))
          = insert i (S.1.erase j) := by
      simpa using congrArg Subtype.val
        (shift_applicable (S:=S) hcond.1 hcond.2)
    have h_not :
        ¬ (j ∈ (shift i j hij S : Finset _) ∧
            i ∉ (shift i j hij S : Finset _)) := by
      have hji : j ≠ i := by
        intro h
        exact (ne_of_lt hij) h.symm
      have : j ∉ insert i (S.1.erase j) := by
        simp [Finset.mem_insert, Finset.mem_erase, hji]
      simp [hrepr]
    exact shift_of_not_applicable
      (S := shift i j hij S) h_not
  · have : shift i j hij S = S :=
      shift_of_not_applicable (S:=S) hcond
    simp [this]

lemma shift_injective_applicable {i j : Fin n} {hij : i < j}
    {S₁ S₂ : Slice n r}
    (h₁ : j ∈ (S₁ : Finset _) ∧ i ∉ (S₁ : Finset _))
    (h₂ : j ∈ (S₂ : Finset _) ∧ i ∉ (S₂ : Finset _))
    (h : shift i j hij S₁ =
        shift i j hij S₂) :
    S₁ = S₂ := by
  classical
  have hrepr₁ :
      (shift i j hij S₁ : Finset (Fin n))
        = insert i (S₁.1.erase j) := by
    simpa using congrArg Subtype.val
      (shift_applicable (S:=S₁) h₁.1 h₁.2)
  have hrepr₂ :
      (shift i j hij S₂ : Finset (Fin n))
        = insert i (S₂.1.erase j) := by
    simpa using congrArg Subtype.val
      (shift_applicable (S:=S₂) h₂.1 h₂.2)
  have hFin :
      (shift i j hij S₁ : Finset (Fin n))
        = (shift i j hij S₂ : Finset (Fin n)) :=
    congrArg Subtype.val h
  have hij' : i ≠ j := ne_of_lt hij
  have hi₁ : i ∉ S₁.1.erase j := by
    simp [Finset.mem_erase, hij', h₁.2]
  have hi₂ : i ∉ S₂.1.erase j := by
    simp [Finset.mem_erase, hij', h₂.2]
  have hErase : S₁.1.erase j = S₂.1.erase j := by
    have := congrArg (fun t => Finset.erase t i)
      (by simpa [hrepr₁, hrepr₂] using hFin)
    simpa [Finset.erase_insert, hi₁, hi₂] using this
  apply Subtype.ext
  ext x
  by_cases hxj : x = j
  · subst hxj
    constructor
    · intro _; exact h₂.1
    · intro _; exact h₁.1
  · have hx :
      x ∈ S₁.1.erase j ↔ x ∈ S₂.1.erase j := by
        simpa [Finset.mem_erase, hxj] using
          congrArg (fun s => x ∈ s) hErase
    constructor <;> intro hxmem
    · have : x ∈ S₁.1.erase j := by
        simpa [Finset.mem_erase, hxj] using hxmem
      have := hx.mp this
      simpa [Finset.mem_erase, hxj] using this
    · have : x ∈ S₂.1.erase j := by
        simpa [Finset.mem_erase, hxj] using hxmem
      have := hx.mpr this
      simpa [Finset.mem_erase, hxj] using this

end Compression

/-- **Counting slices containing a coordinate.**

For `r > 0`, the `r`-slices containing element `i` are in bijection (via `S ↦ S \ {i}`) with
the `(r-1)`-subsets of the complement of `{i}`, so there are `C(n-1, r-1)` of them. -/
lemma card_filter_mem {n r : ℕ} [DecidableEq (Fin n)] (i : Fin n) (hr : r > 0) :
    ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.val)).card =
    (Finset.powersetCard (r - 1) ((Finset.univ : Finset (Fin n)) \ {i})).card := by
  apply Finset.card_bij (fun S hS => S.val.erase i)
  · -- Forward: S with i ∈ S.val maps to S.val.erase i ∈ powersetCard (r-1) (univ \ {i})
    intro S hS
    rw [Finset.mem_filter] at hS
    simp only [Finset.mem_powersetCard]
    constructor
    · intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_univ, true_and]
      simp only [Finset.mem_erase] at hx
      exact hx.1
    · rw [Finset.card_erase_of_mem hS.2, S.property]
  · -- Injective
    intro S₁ hS₁ S₂ hS₂ h_eq
    rw [Finset.mem_filter] at hS₁ hS₂
    apply Subtype.ext
    ext x
    by_cases hxi : x = i
    · subst hxi; simp [hS₁.2, hS₂.2]
    · have : x ∈ S₁.val.erase i ↔ x ∈ S₂.val.erase i := by rw [h_eq]
      simp only [Finset.mem_erase, ne_eq, hxi, not_false_eq_true, true_and] at this
      exact this
  · -- Surjective
    intro T hT
    simp only [Finset.mem_powersetCard] at hT
    have h_i_notin : i ∉ T := by
      intro hi
      have := hT.1 hi
      simp at this
    use ⟨insert i T, by rw [Finset.card_insert_of_notMem h_i_notin]; omega⟩
    constructor
    · exact Finset.erase_insert h_i_notin
    · rw [Finset.mem_filter]
      constructor
      · exact Finset.mem_univ _
      · exact Finset.mem_insert_self i T

/-- **Counting slices avoiding a coordinate.**

The number of `r`-slices not containing element `i` equals `C(n-1, r)`. This is
the complement count to `card_filter_mem`. -/
lemma card_filter_notMem {n r : ℕ} [DecidableEq (Fin n)] (i : Fin n) :
    ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∉ S.val)).card =
    (n - 1).choose r := by
  have h_bij : ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∉ S.val)).card =
      (Finset.powersetCard r ((Finset.univ : Finset (Fin n)) \ {i})).card := by
    apply Finset.card_bij (fun S hS => S.val)
    · -- Forward: S with i ∉ S.val maps to S.val ∈ powersetCard r (univ \ {i})
      intro S hS
      rw [Finset.mem_filter] at hS
      simp only [Finset.mem_powersetCard]
      constructor
      · intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_univ, true_and]
        intro h_eq
        subst h_eq
        exact hS.2 hx
      · exact S.property
    · -- Injective
      intro S₁ hS₁ S₂ hS₂ h_eq
      exact Subtype.ext h_eq
    · -- Surjective
      intro T hT
      simp only [Finset.mem_powersetCard] at hT
      use ⟨T, hT.2⟩
      constructor
      · rfl
      · rw [Finset.mem_filter]
        constructor
        · exact Finset.mem_univ _
        · intro hi
          have := hT.1 hi
          simp at this
  rw [h_bij, Finset.card_powersetCard]
  congr 1
  rw [Finset.sdiff_singleton_eq_erase]
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
  rw [Finset.card_univ, Fintype.card_fin]

end

end Slice
