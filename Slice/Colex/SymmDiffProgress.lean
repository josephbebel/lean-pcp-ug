import Slice.Colex.Basic

/-!
# Progress of the greedy colex shift

If `colexLT T S` holds, its witness `m = Classical.choose h` is the largest element of the
symmetric difference `(T \ S) ∪ (S \ T)`, and `m ∈ S \ T`. This file shows that replacing `m`
by some `i ∈ T \ S` (necessarily `i < m`) via `Slice.shift i m` makes progress toward `T`: the
resulting slice `S'` either equals `T`, or the largest element of the new symmetric difference
`(T \ S') ∪ (S' \ T)` is strictly below `m`. Iterating the shift therefore reaches `T`. The colex
order `colexLT` is defined in `Slice.Colex.Basic` and the shift `Slice.shift` in `Slice.Basic`.

## Main results

* `maxSymmDiff_drops_or_eq_after_shift`: `S' = T`, or the new symmetric difference has a maximum
  `y` with `y < m`.
* `maxSymmDiff_drops_or_eq_after_max_shift`: `S' = T`, or every element of the new symmetric
  difference is `< m`.
* `maxSymmDiff_drop_of_max_shift`: the first statement, with `i < m` taken as a hypothesis.
-/

namespace Slice
open Finset in
/-- If the symmetric difference (as a union of set differences) is empty, then the two finsets
are equal. -/
private lemma eq_of_symmDiff_empty' {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : (A \ B) ∪ (B \ A) = ∅) : A = B := by
  ext x
  constructor
  · intro hA
    by_contra hB
    have : x ∈ (A \ B) ∪ (B \ A) := mem_union_left _ (mem_sdiff.mpr ⟨hA, hB⟩)
    simp [h] at this
  · intro hB
    by_contra hA
    have : x ∈ (A \ B) ∪ (B \ A) := mem_union_right _ (mem_sdiff.mpr ⟨hB, hA⟩)
    simp [h] at this

section
namespace Colex.SymmDiffProgress

open Slice

variable {n r : ℕ}

/-- **Progress in the symmetric difference after a greedy shift.**

Let `m` be the witness of `colexLT T S` and `i ∈ T \ S` (then `i < m`), and let `S'` be `S` with
`m` replaced by `i`. Either `S' = T`, or the new symmetric difference `(T \ S') ∪ (S' \ T)` has a
maximum element `y` with `y < m`. The proof shows that the new symmetric difference is the old one
with `{i, m}` removed. -/
lemma maxSymmDiff_drops_or_eq_after_shift
    {n r : ℕ} {T S : Slice n r}
    (h : colexLT T S)
    {i : Fin n} (hiTS : i ∈ T.val \ S.val) :
  let m := Classical.choose h
  let hij : i < m := by
    classical
    rcases Classical.choose_spec h with ⟨_hm_symm, hmax, hmSdiffT⟩
    have hi_in_symm : i ∈ (T.val \ S.val) ∪ (S.val \ T.val) := Finset.mem_union_left _ hiTS
    have hi_le_m : i ≤ m := hmax i hi_in_symm
    have hi_ne_m : i ≠ m := by
      intro heq
      have hi_notS : i ∉ S.val := (Finset.mem_sdiff.mp hiTS).2
      have hmS : m ∈ S.val := (Finset.mem_sdiff.mp hmSdiffT).1
      rw [←heq] at hmS
      exact hi_notS hmS
    exact lt_of_le_of_ne hi_le_m hi_ne_m
  let S' := Slice.shift i m hij S
  (S' = T) ∨
  (∃ y ∈ ((T.val \ S'.val) ∪ (S'.val \ T.val)),
      (∀ z ∈ ((T.val \ S'.val) ∪ (S'.val \ T.val)), z ≤ y) ∧ y < m) := by
  intro m hij S'
  classical
  rcases Classical.choose_spec h with ⟨_hm_symm, hmax_old, hmSdiffT⟩
  have hmS   : m ∈ S.val   := (Finset.mem_sdiff.mp hmSdiffT).1
  have hm_notT : m ∉ T.val := (Finset.mem_sdiff.mp hmSdiffT).2
  have hiT     : i ∈ T.val := (Finset.mem_sdiff.mp hiTS).1
  have hi_notS : i ∉ S.val := (Finset.mem_sdiff.mp hiTS).2

  -- Value of the shifted set
  have hvalS' : S'.val = insert i (S.val.erase m) :=
    Slice.shift_val_eq i m hij S ⟨hmS, hi_notS⟩

  -- Away from `i` and `m`, `S'` agrees with `S`.
  have memS'_iff (x : Fin n) (hxi : x ≠ i) (hxm : x ≠ m) :
      x ∈ S'.val ↔ x ∈ S.val := by
    have : x ∈ insert i (S.val.erase m) ↔ x ∈ S.val := by
      -- `x ≠ i` kills the `insert i` branch; `x ≠ m` kills the `erase m` check
      simp [Finset.mem_insert, Finset.mem_erase, hxi, hxm]
    simpa [hvalS'] using this

  -- Neither `i` nor `m` belongs to the new symmetric difference.
  have i_not_in_symm' :
      i ∉ ((T.val \ S'.val) ∪ (S'.val \ T.val)) := by
    have hiS' : i ∈ S'.val := by simp [hvalS', hi_notS]
    have hiT' : i ∈ T.val := hiT
    simp [Finset.mem_union, Finset.mem_sdiff, hiS', hiT']  -- both branches impossible

  have m_not_in_symm' :
      m ∉ ((T.val \ S'.val) ∪ (S'.val \ T.val)) := by
    have hmS' : m ∉ S'.val := by
      simp only [hvalS', Finset.mem_insert, Finset.mem_erase]
      intro h
      cases h with
      | inl heq =>
        have : i < i := heq ▸ hij
        exact LT.lt.false this
      | inr hm => exact hm.1 rfl
    have hmT' : m ∉ T.val := hm_notT
    simp [Finset.mem_union, Finset.mem_sdiff, hmS', hmT']

  -- New symmetric difference = (old symmetric difference) \ {i,m}.
  have symm_eq :
      ((T.val \ S'.val) ∪ (S'.val \ T.val))
        = (((T.val \ S.val) ∪ (S.val \ T.val)) \ ({i, m} : Finset (Fin n))) := by
    apply Finset.Subset.antisymm
    · intro x hx
      -- first, `x ≠ i,m` (otherwise contradiction with the two facts above)
      have hx_ne_i : x ≠ i := by intro h; exact i_not_in_symm' (by simpa [h] using hx)
      have hx_ne_m : x ≠ m := by intro h; exact m_not_in_symm' (by simpa [h] using hx)
      -- away from `{i,m}`, membership relative to `S` equals that relative to `S'`
      have h_old :
        x ∈ (T.val \ S.val) ∪ (S.val \ T.val) := by
        rcases (Finset.mem_union.mp hx) with hxTS' | hxS'T
        · -- x ∈ T \ S'
          have hxT   : x ∈ T.val   := (Finset.mem_sdiff.mp hxTS').1
          have hxS'₀ : x ∉ S'.val := (Finset.mem_sdiff.mp hxTS').2
          have hxS₀  : x ∉ S.val := by
            have : x ∈ S'.val ↔ x ∈ S.val := memS'_iff x hx_ne_i hx_ne_m
            exact fun hS => hxS'₀ ((this.mpr) hS)
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxT, hxS₀⟩)
        · -- x ∈ S' \ T
          have hxS' : x ∈ S'.val := (Finset.mem_sdiff.mp hxS'T).1
          have hxT₀ : x ∉ T.val  := (Finset.mem_sdiff.mp hxS'T).2
          have hxS  : x ∈ S.val := by
            have : x ∈ S'.val ↔ x ∈ S.val := memS'_iff x hx_ne_i hx_ne_m
            exact (this.mp) hxS'
          exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxS, hxT₀⟩)
      -- and `x ∉ {i,m}`
      have hx_not_pair : x ∉ ({i,m} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      exact Finset.mem_sdiff.mpr ⟨h_old, hx_not_pair⟩
    -- ⊇
    · intro x hx
      rcases (Finset.mem_sdiff.mp hx) with ⟨hx_old, hx_not_pair⟩
      have hx_ne_i : x ≠ i := by
        have : x ∉ ({i,m} : Finset (Fin n)) := hx_not_pair
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        tauto
      have hx_ne_m : x ≠ m := by
        have : x ∉ ({i,m} : Finset (Fin n)) := hx_not_pair
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        tauto
      rcases (Finset.mem_union.mp hx_old) with hxTS | hxST
      · -- x ∈ T \ S ⇒ x ∈ T \ S'
        have hxT   : x ∈ T.val   := (Finset.mem_sdiff.mp hxTS).1
        have hxS₀  : x ∉ S.val   := (Finset.mem_sdiff.mp hxTS).2
        have hxS'₀ : x ∉ S'.val := by
          have : x ∈ S'.val ↔ x ∈ S.val := memS'_iff x hx_ne_i hx_ne_m
          exact fun h => hxS₀ ((this.mp) h)
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxT, hxS'₀⟩)
      · -- x ∈ S \ T ⇒ x ∈ S' \ T
        have hxS  : x ∈ S.val   := (Finset.mem_sdiff.mp hxST).1
        have hxT₀ : x ∉ T.val   := (Finset.mem_sdiff.mp hxST).2
        have hxS' : x ∈ S'.val := by
          have : x ∈ S'.val ↔ x ∈ S.val := memS'_iff x hx_ne_i hx_ne_m
          exact (this.mpr) hxS
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxS', hxT₀⟩)

  -- If the new symmetric difference is empty, then `S' = T`.
  by_cases hEmpty : ((T.val \ S'.val) ∪ (S'.val \ T.val)) = ∅
  · left; apply Subtype.ext
    have hEmpty' : (S'.val \ T.val) ∪ (T.val \ S'.val) = ∅ := by rw [Finset.union_comm]; exact hEmpty
    exact eq_of_symmDiff_empty hEmpty'
  · right
    -- nonempty: pick the new colex-maximum and show it lies below `m`
    have hnonempty : ((T.val \ S'.val) ∪ (S'.val \ T.val)).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hEmpty
    obtain ⟨y, hy, hmax_new⟩ :=
      Finset.exists_max_image
        ((T.val \ S'.val) ∪ (S'.val \ T.val))
        (fun x => (x : ℕ)) hnonempty
    -- 1) `hy_old`: y lies in the old symmetric difference
    have hy_old :
      y ∈ (T.val \ S.val) ∪ (S.val \ T.val) := by
      have : y ∈ (((T.val \ S.val) ∪ (S.val \ T.val)) \ ({i, m} : Finset (Fin n))) := by
        simpa [symm_eq] using hy
      exact (Finset.mem_sdiff.mp this).1
    -- 2) `y ≠ m` since the RHS is minus `{i,m}`
    have y_ne_m : y ≠ m := by
      have : y ∈ (((T.val \ S.val) ∪ (S.val \ T.val)) \ ({i, m} : Finset (Fin n))) := by
        simpa [symm_eq] using hy
      have : y ∉ ({i, m} : Finset (Fin n)) := (Finset.mem_sdiff.mp this).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
    -- 3) Bound `y ≤ m` from the original maximum property, hence `y < m`.
    have y_le_m : y ≤ m := hmax_old y hy_old
    have y_lt_m : y < m := lt_of_le_of_ne y_le_m y_ne_m
    -- 4) Promote the `max_image` witness: for all z in the new symmetric difference, z ≤ y.
    have dom_le : ∀ z ∈ ((T.val \ S'.val) ∪ (S'.val \ T.val)), z ≤ y := by
      intro z hz
      have : (z : ℕ) ≤ (y : ℕ) := hmax_new z hz
      exact Fin.le_iff_val_le_val.mpr this
    exact ⟨y, hy, dom_le, y_lt_m⟩
/-- **Symmetric difference progress after a greedy shift.**

Let `m` be the witness of `colexLT T S` and `i ∈ T \ S` (then `i < m`), and let `S'` be `S` with
`m` replaced by `i`. Either `S' = T`, or every element of the new symmetric difference
`(T \ S') ∪ (S' \ T)` is strictly below `m`. -/
lemma maxSymmDiff_drops_or_eq_after_max_shift
    {n r : ℕ} {T S : Slice n r}
    (h : colexLT T S)
    {i : Fin n} (hiTS : i ∈ T.val \ S.val) :
  let m := Classical.choose h
  let hij : i < m :=
    by
      -- from maximality of `m` in the symmetric difference
      rcases Classical.choose_spec h with ⟨_, hmax, hm_in_SdiffT⟩
      have hi_le_m : i ≤ Classical.choose h := hmax i (by exact Finset.mem_union_left _ hiTS)
      have hi_ne_m : i ≠ Classical.choose h := by
        intro heq
        have : i ∉ S.val := (Finset.mem_sdiff.mp hiTS).2
        have : Classical.choose h ∉ S.val := by simpa [heq] using this
        exact this ((Finset.mem_sdiff.mp hm_in_SdiffT).1)
      exact lt_of_le_of_ne hi_le_m hi_ne_m
  let S' := Slice.shift i m hij S
  S' = T ∨ (∀ x ∈ (T.val \ S'.val) ∪ (S'.val \ T.val), x < m) := by
  classical
  intro m hij S'
  have hval : S'.val = insert i (S.val.erase m) := by
    have hmS : m ∈ S.val := by
      rcases Classical.choose_spec h with ⟨_, _, hmSdiffT⟩
      exact (Finset.mem_sdiff.mp hmSdiffT).1
    have hi_notS : i ∉ S.val := (Finset.mem_sdiff.mp hiTS).2
    exact Slice.shift_val_eq i m hij S ⟨hmS, hi_notS⟩

  -- Unpack the witness data for `colexLT T S`.
  rcases Classical.choose_spec h with ⟨hm_in_symm, hmax, hmSdiffT⟩
  have hmS   : m ∈ S.val   := (Finset.mem_sdiff.mp hmSdiffT).1
  have hm_notT : m ∉ T.val := (Finset.mem_sdiff.mp hmSdiffT).2

  -- The new symmetric difference: `(T \ S') ∪ (S' \ T) = ((T \ S) \ {i}) ∪ ((S \ T) \ {m})`
  have symm_eq :
      ((T.val \ S'.val) ∪ (S'.val \ T.val))
        = ((T.val \ S.val).erase i) ∪ ((S.val \ T.val).erase m) := by
    ext x; constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hxTS' | hxS'T
      · -- x ∈ T \ S'
        rcases Finset.mem_sdiff.mp hxTS' with ⟨hxT, hxNotS'⟩
        -- At x ≠ i, x ≠ m, membership in S' equals membership in S
        have hx_ne_i : x ≠ i := by
          intro hxi; subst hxi
          simp [hval] at hxNotS'
        have hx_ne_m : x ≠ m := by
          intro hxm; subst hxm
          exact hm_notT hxT
        have : x ∉ insert i (S.val.erase m) := by simpa [hval] using hxNotS'
        have hxNotS : x ∉ S.val := by
          have : x ∉ S.val.erase m := by
            have := this
            simpa [Finset.mem_insert, hx_ne_i] using this
          simpa [Finset.mem_erase, hx_ne_m] using this
        -- hence x ∈ (T \ S) and x ≠ i
        exact Finset.mem_union_left _ (by
          simp [Finset.mem_erase, hx_ne_i, Finset.mem_sdiff, hxT, hxNotS])
      · -- x ∈ S' \ T
        rcases Finset.mem_sdiff.mp hxS'T with ⟨hxS', hxNotT⟩
        have hx_ne_i : x ≠ i := by
          -- if x = i then x ∈ T (since i ∈ T), contradiction with hxNotT
          intro hxi; subst hxi; exact hxNotT ((Finset.mem_sdiff.mp hiTS).1)
        have hx_ne_m : x ≠ m := by
          -- if x = m then x ∉ S' because we erased m
          intro hxm; subst hxm
          have : m ∉ insert i (S.val.erase m) := by
            simp [Finset.mem_insert, Finset.mem_erase]
            exact ne_of_gt hij
          have : m ∉ S'.val := by simpa [hval] using this
          exact this.elim hxS'
        have hxS : x ∈ S.val := by
          -- off {i,m}, S' coincides with S
          have : x ∈ insert i (S.val.erase m) := by simpa [hval] using hxS'
          have : x ∈ S.val.erase m := by
            have := this; simpa [Finset.mem_insert, hx_ne_i] using this
          simpa [Finset.mem_erase, hx_ne_m] using this
        exact Finset.mem_union_right _ (by
          simp [Finset.mem_erase, hx_ne_m, Finset.mem_sdiff, hxS, hxNotT])
    · intro hx
      rcases Finset.mem_union.mp hx with hxTS | hxST
      · -- x ∈ (T \ S) \ {i} ⇒ x ∈ T \ S'
        rcases Finset.mem_erase.mp hxTS with ⟨hx_ne_i, hxTS⟩
        rcases Finset.mem_sdiff.mp hxTS with ⟨hxT, hxNotS⟩
        -- Off {i,m}, S' coincides with S; and x ≠ i by erase.
        have hx_ne_m : x ≠ m := by
          -- if x = m then x ∈ S, contradicts hxNotS
          intro hxm; subst hxm; exact hxNotS hmS
        have hxNotS' : x ∉ S'.val := by
          -- x ∉ insert i (S.erase m)
          have : x ∉ S.val.erase m := by simpa [Finset.mem_erase, hx_ne_m] using hxNotS
          simpa [hval, Finset.mem_insert, hx_ne_i] using this
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxT, hxNotS'⟩)
      · -- x ∈ (S \ T) \ {m} ⇒ x ∈ S' \ T
        rcases Finset.mem_erase.mp hxST with ⟨hx_ne_m, hxST⟩
        rcases Finset.mem_sdiff.mp hxST with ⟨hxS, hxNotT⟩
        have hx_ne_i : x ≠ i := by
          -- if x = i then i ∈ T, contradicts hxNotT
          intro hxi; subst hxi; exact hxNotT ((Finset.mem_sdiff.mp hiTS).1)
        have hxS' : x ∈ S'.val := by
          -- x ∈ insert i (S.erase m) because x ∈ S and x ≠ m, x ≠ i
          have : x ∈ S.val.erase m := by simpa [Finset.mem_erase, hx_ne_m] using hxS
          simpa [hval, Finset.mem_insert, hx_ne_i] using this
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxS', hxNotT⟩)

  -- If the new symmetric difference is empty, the sets are equal.
  by_cases hEmpty : ((T.val \ S'.val) ∪ (S'.val \ T.val)) = ∅
  · left; apply Subtype.ext
    have hEmpty' : (S'.val \ T.val) ∪ (T.val \ S'.val) = ∅ := by rw [Finset.union_comm]; exact hEmpty
    exact eq_of_symmDiff_empty hEmpty'
  · right
    -- Nonempty: use `symm_eq` to see every surviving element is < m.
    have hNonempty :
      (((T.val \ S.val).erase i) ∪ ((S.val \ T.val).erase m)).Nonempty := by
      -- new symm-diff nonempty transfers through `symm_eq`
      have : ((T.val \ S'.val) ∪ (S'.val \ T.val)).Nonempty := by
        simp [Finset.nonempty_iff_ne_empty, hEmpty]
      simpa [symm_eq] using this
    -- Every element of the right-hand side is `≤ m` by `hmax`, and differs from `m`.
    have all_lt_m :
      ∀ x ∈ ((T.val \ S.val).erase i) ∪ ((S.val \ T.val).erase m), x < m := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxTS | hxST
      · rcases Finset.mem_erase.mp hxTS with ⟨hx_ne_i, hxTS⟩
        rcases Finset.mem_sdiff.mp hxTS with ⟨hxT, hxNotS⟩
        -- x was in the old symm-diff, hence ≤ m; also x ≠ m (since m ∉ T).
        have hx_le_m : x ≤ m :=
          hmax x (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxT, hxNotS⟩))
        have : x ≠ m := by
          intro hxm; subst hxm; exact hm_notT hxT
        exact lt_of_le_of_ne hx_le_m this
      · rcases Finset.mem_erase.mp hxST with ⟨hx_ne_m, hxST⟩
        rcases Finset.mem_sdiff.mp hxST with ⟨hxS, hxNotT⟩
        have hx_le_m : x ≤ m :=
          hmax x (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxS, hxNotT⟩))
        exact lt_of_le_of_ne hx_le_m hx_ne_m
    -- Transport the `< m` bound back through `symm_eq`.
    intro x hx
    have : x ∈ ((T.val \ S.val).erase i) ∪ ((S.val \ T.val).erase m) := by
      simpa [symm_eq] using hx
    exact all_lt_m x this
/-- Let `m` be the witness of `colexLT T S`, `i ∈ T \ S`, and `hij : i < m`; let `S'` be `S` with
`m` replaced by `i`. Either `S' = T`, or the new symmetric difference `(T \ S') ∪ (S' \ T)` has a
maximum element `m'` with `m' < m`. The relation `colexLT T S'` need not hold after the shift, so
progress is stated through the maximum. -/
lemma maxSymmDiff_drop_of_max_shift
    {n r : ℕ} {T S : Slice n r}
    (h : colexLT T S) {i : Fin n} (hiTS : i ∈ T.val \ S.val) :
  let m := Classical.choose h
  ∀ (hij : i < m),
    let S' := Slice.shift i m hij S
    (S' = T) ∨
    ∃ m' : Fin n,
      m' ∈ (T.val \ S'.val) ∪ (S'.val \ T.val) ∧
      (∀ x ∈ (T.val \ S'.val) ∪ (S'.val \ T.val), x ≤ m') ∧
      m' < m := by
  classical
  intro m hij S'
  rcases Classical.choose_spec h with ⟨hSymm, hmax, hmSdiffT⟩
  have hmS : m ∈ S.val := (Finset.mem_sdiff.mp hmSdiffT).1
  have hm_notT : m ∉ T.val := (Finset.mem_sdiff.mp hmSdiffT).2
  -- Side facts from `i ∈ T \ S`
  have hiT  : i ∈ T.val := (Finset.mem_sdiff.mp hiTS).1
  have hi_notS : i ∉ S.val := (Finset.mem_sdiff.mp hiTS).2

  have hS' : S'.val = insert i (S.val.erase m) :=
    Slice.shift_val_eq i m hij S ⟨hmS, hi_notS⟩

  /- Key set containments:
     * Elements that newly appear on the S'-side against T must come from S-side
       and are never `m` anymore (since we erased `m`), and cannot be `i` (since `i ∈ T`).
       Hence `(S' \ T) ⊆ (S \ T).erase m`.
     * Elements that newly appear on the T-side against S' must come from T-side
       and are never `i` anymore (since we inserted `i` into S'), hence
       `(T \ S') ⊆ (T \ S).erase i`. -/
  have sdiff_right_subset :
      (S'.val \ T.val) ⊆ (S.val \ T.val).erase m := by
    intro x hx
    -- x ∈ S' and x ∉ T
    rcases Finset.mem_sdiff.mp hx with ⟨hxS', hx_notT⟩
    have hxS'' : x ∈ insert i (S.val.erase m) := by simpa [hS'] using hxS'
    -- x cannot be i, because i ∈ T
    have hx_ne_i : x ≠ i := by
      intro hxi; subst hxi; exact hx_notT hiT
    -- hence x ∈ S.erase m, i.e., x ∈ S and x ≠ m
    have hx_in_S_erase : x ∈ S.val.erase m := by
      simpa [Finset.mem_insert, hx_ne_i] using hxS''
    have hxS : x ∈ S.val := by
      exact (Finset.mem_of_mem_erase hx_in_S_erase)
    have hx_ne_m : x ≠ m := by
      exact (Finset.ne_of_mem_erase hx_in_S_erase)
    -- conclude: x ∈ (S \ T).erase m
    have hxS_notT : x ∈ S.val \ T.val := Finset.mem_sdiff.mpr ⟨hxS, hx_notT⟩
    exact Finset.mem_erase.mpr ⟨hx_ne_m, hxS_notT⟩

  have sdiff_left_subset :
      (T.val \ S'.val) ⊆ (T.val \ S.val).erase i := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxT, hx_notS'⟩
    -- If x = i we get a contradiction since i ∈ S'
    have hx_ne_i : x ≠ i := by
      intro hxi
      subst hxi
      apply hx_notS'
      rw [hS']
      simp [Finset.mem_insert]
    -- x ∉ S', hence x ∉ insert i (S.erase m), so x ∉ S.erase m and x ≠ i
    have hx_not_in_Serase : x ∉ S.val.erase m := by
      have : x ∉ insert i (S.val.erase m) := by simpa [hS'] using hx_notS'
      simpa [Finset.mem_insert, hx_ne_i] using this
    -- x ∉ S.erase m implies x ∉ S or x = m; but x = m is impossible.
    have hx_notS : x ∉ S.val := by
      by_contra hxS
      -- If x ∈ S, then since x ∉ S.erase m, we must have x = m
      have hx_eq_m : x = m := by
        by_contra hx_ne_m
        have : x ∈ S.val.erase m := Finset.mem_erase.mpr ⟨hx_ne_m, hxS⟩
        exact hx_not_in_Serase this
      -- and `x = m` contradicts `x ∈ T`, `m ∉ T`.
      subst hx_eq_m
      exact hm_notT hxT
    -- conclude: x ∈ (T \ S).erase i
    have hx_in_TdiffS : x ∈ T.val \ S.val := Finset.mem_sdiff.mpr ⟨hxT, hx_notS⟩
    exact Finset.mem_erase.mpr ⟨hx_ne_i, hx_in_TdiffS⟩
  -- Put the pieces together for the full symmetric difference containment
  have symm_subset :
      ((T.val \ S'.val) ∪ (S'.val \ T.val))
        ⊆ (((T.val \ S.val).erase i) ∪ ((S.val \ T.val).erase m)) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hL | hR
    · exact Finset.mem_union.mpr (Or.inl (sdiff_left_subset hL))
    · exact Finset.mem_union.mpr (Or.inr (sdiff_right_subset hR))

  -- If the new symmetric difference is empty then S' = T.
  by_cases hEmpty : ((T.val \ S'.val) ∪ (S'.val \ T.val)) = ∅
  · have hEmpty' : (S'.val \ T.val) ∪ (T.val \ S'.val) = ∅ := by rw [Finset.union_comm]; exact hEmpty
    exact Or.inl (Subtype.ext (eq_of_symmDiff_empty hEmpty'))

  -- Otherwise the new symmetric difference is nonempty; define its maximum
  exact Or.inr (by
    have hNonempty : ((T.val \ S'.val) ∪ (S'.val \ T.val)).Nonempty := by
      exact Finset.nonempty_iff_ne_empty.mpr hEmpty

    -- Every element of the *old* symmetric difference is ≤ m, by the witness `hmax`.
    have old_le_m : ∀ x ∈ ((T.val \ S.val) ∪ (S.val \ T.val)), (x : Fin n) ≤ m := by
      intro x hx; exact hmax x hx

    -- Show every `x` in the *new* symm. difference satisfies `x < m`.
    have new_lt_m : ∀ x ∈ ((T.val \ S'.val) ∪ (S'.val \ T.val)), (x : Fin n) < m := by
      intro x hxNew
      have hxOldOr := symm_subset hxNew
      rcases Finset.mem_union.mp hxOldOr with hxOldL | hxOldR
      · -- x ∈ (T \ S).erase i  ⇒ x ≠ i and x ∈ (T \ S)
        rcases Finset.mem_erase.mp hxOldL with ⟨hx_ne_i, hxTinS⟩
        have hx_le : (x : Fin n) ≤ m := old_le_m x (by exact Finset.mem_union.mpr (Or.inl hxTinS))
        -- also `x ≠ m` since `m ∉ T` (hence cannot be in T\S)
        have hx_ne_m : (x : Fin n) ≠ m := by
          intro hxm
          have : (m : Fin n) ∈ T.val := by simpa [hxm] using (Finset.mem_sdiff.mp hxTinS).1
          exact hm_notT this
        exact lt_of_le_of_ne hx_le hx_ne_m
      · -- x ∈ (S \ T).erase m ⇒ x ≠ m and x ∈ (S \ T)
        rcases Finset.mem_erase.mp hxOldR with ⟨hx_ne_m, hxSinT⟩
        have hx_le : (x : Fin n) ≤ m := old_le_m x (by exact Finset.mem_union.mpr (Or.inr hxSinT))
        exact lt_of_le_of_ne hx_le hx_ne_m

    -- Build the max element `m'` of the new symmetric difference and conclude `m' < m`.
    have : ((T.val \ S'.val) ∪ (S'.val \ T.val)).Nonempty := hNonempty
    obtain ⟨m', hm'⟩ :=
      Finset.exists_max_image ((T.val \ S'.val) ∪ (S'.val \ T.val))
        (fun z : Fin n => (z : Fin n)) (by simpa using this)
    refine ⟨m', ?_, ?_, ?_⟩
    · -- side membership
      exact (by
        rcases hm' with ⟨hm'mem, _⟩
        exact hm'mem)
    · -- maximality (≤ m')
      intro x hx
      rcases hm' with ⟨_, hmax'⟩
      exact hmax' x hx
    · -- `m' < m`, since every element of the new symmetric difference is `< m`
      rcases hm' with ⟨hm'mem, _⟩
      exact new_lt_m m' hm'mem)

end Colex.SymmDiffProgress
end
end Slice
