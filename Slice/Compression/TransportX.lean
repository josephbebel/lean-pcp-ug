import Slice.Compression.FiberBasePartner
import Slice.Fiber.Choices
import Slice.Fiber.Member
import Slice.Fiber.MemberChoice

/-!
# Transport of fiber choices along a shift

The map `transportX i j F`, which moves the added point of a fiber member along the
`(i,j)`-shift, and, when the shift fires on `F`, the bijection it induces between the fiber
choices of `F` and those of its partner `fiberBasePartner F`, with the corresponding
reindexing of sums.
-/

namespace Slice
variable [DecidableEq (Fin n)]
/-- The point `x` transported along the `(i,j)`-shift, chosen so that
  `Slice.shift i j (fiberMember F x) = fiberMember (Slice.shift i j F) (transportX i j F x)`
(`shift_member_comm`).

- If `j ∈ F` and `i ∉ F` (the base moves), `i` is sent to `j` and every other point is fixed.
- Otherwise (the base is fixed), `j` is sent to `i` when `i ∉ F`, and every other point is
  fixed. -/
def transportX {n m : ℕ} [DecidableEq (Fin n)]
    (i j : Fin n) (F : Slice n (m - 1)) (x : Fin n) : Fin n :=
  if j ∈ F.1 ∧ i ∉ F.1 then
    -- The base moves.
    if x = i then j else x
  else
    -- The base is fixed.
    if x = j ∧ i ∉ F.1 then i else x

/-- The transported point `transportX i j F x` of `x ∉ F` is not in the shifted base
`Slice.shift i j F`. -/
lemma transportX_not_mem_shiftF {i j : Fin n} (hij : i < j)
    (F : Slice n (m - 1)) {x : Fin n} (hx : x ∉ F.1) :
    transportX i j F x ∉ (Slice.shift i j hij F).1 := by
  classical
  unfold transportX
  by_cases hF : j ∈ F.1 ∧ i ∉ F.1
  · -- The base moves, to `(F \ {j}) ∪ {i}`.
    simp only [Slice.shift, hF]
    by_cases hxi : x = i
    · -- x = i, so transportX = j, and j ∉ (F \ {j}) ∪ {i}
      simp [hxi, hF]
      exact (ne_of_lt hij).symm
    · -- x ≠ i, so transportX = x, and x ∉ (F \ {j}) ∪ {i}
      simp [hxi, hx]
  · -- The base is fixed.
    have : Slice.shift i j hij F = F := by
      simp only [Slice.shift, hF]
      rfl
    simp [this]
    by_cases hxj : x = j ∧ i ∉ F.1
    · -- x = j and i ∉ F, so transportX = i
      have : ¬ (j ∈ F.1) := by
        intro hj; exact hF ⟨hj, hxj.2⟩
      simp [hxj, this]
    · -- otherwise transportX = x
      simp [hxj, hx, hF]

/-- If the shift does not fire on `F`, and not both `x = j` and `i ∉ F`, then it does not fire on
`F ∪ {x}`. -/
lemma no_shift_on_insert
  {n : ℕ} [DecidableEq (Fin n)]
  {i j x : Fin n} {F : Finset (Fin n)}
  (hF : ¬ (j ∈ F ∧ i ∉ F))
  (hxj : ¬ (x = j ∧ i ∉ F)) :
  ¬ (j ∈ insert x F ∧ i ∉ insert x F) := by
  intro h
  rcases h with ⟨hj, hi⟩
  -- `i ∉ insert x F` ⇒ `i ≠ x` and `i ∉ F`
  have hiF : i ∉ F := by
    have : i ≠ x ∧ i ∉ F := by
      -- `i ∈ insert x F` iff `i = x ∨ i ∈ F`
      have : ¬ (i = x ∨ i ∈ F) := by
        simpa [Finset.mem_insert] using hi
      exact ⟨by intro h; exact this (Or.inl h), by
        intro h'; exact this (Or.inr h')⟩
    exact this.2
  -- `j ∈ insert x F` ⇒ `j = x ∨ j ∈ F`
  rcases (Finset.mem_insert.mp hj) with hxeq | hjF
  · -- j = x
    exact hxj ⟨hxeq.symm, hiF⟩
  · -- j ∈ F
    exact hF ⟨hjF, hiF⟩

/-! ### Transport between the fibers of a moving pair

When `j ∈ F` and `i ∉ F`, `transportX` is a bijection from the fiber choices of `F` to those of
`fiberBasePartner F`, which lets counts over the two fibers be compared term by term. -/

/-- `transportX` maps fiber choices of `F` to fiber choices of `fiberBasePartner F`
when `j ∈ F` and `i ∉ F`. -/
lemma transportX_mem_fiberChoices_when_moving {i j : Fin n} (hij : i < j)
    (F : Slice n (m - 1)) (hF : j ∈ F.1 ∧ i ∉ F.1)
    {x : Fin n} (hx : x ∈ fiberChoices F) :
    transportX i j F x ∈ fiberChoices (fiberBasePartner i j hij F) := by
  classical
  simp only [mem_fiberChoices] at hx ⊢
  -- fiberBasePartner evaluates to ⟨insert i (F.1.erase j), ...⟩ when hF holds
  have hpartner : (fiberBasePartner i j hij F : Finset (Fin n)) = insert i (F.1.erase j) := by
    simp [fiberBasePartner, hF]
  rw [hpartner]
  unfold transportX
  simp [hF]
  by_cases hxi : x = i
  · -- Case: x = i, so transportX i = j
    subst hxi
    simp
    exact (ne_of_lt hij).symm
  · -- Case: x ≠ i, so transportX x = x
    simp [hxi, hx]

/-- `transportX` is injective on the fiber choices of `F` when `j ∈ F` and `i ∉ F`. -/
lemma transportX_injective_on_fiberChoices {i j : Fin n}
    (F : Slice n (m - 1)) (hF : j ∈ F.1 ∧ i ∉ F.1)
    {x y : Fin n} (hx : x ∈ fiberChoices F) (hy : y ∈ fiberChoices F)
    (heq : transportX i j F x = transportX i j F y) :
    x = y := by
  classical
  unfold transportX at heq
  simp [hF] at heq
  by_cases hxi : x = i <;> by_cases hyi : y = i
  · -- `x = i` and `y = i`.
    rw [hxi, hyi]
  · -- `x = i`, `y ≠ i`.
    simp [hxi, hyi] at heq
    -- heq says j = y, but y ∉ F and j ∈ F, contradiction
    simp [mem_fiberChoices] at hy
    rw [← heq] at hy
    exact absurd hF.1 hy
  · -- `x ≠ i`, `y = i`.
    simp [hxi, hyi] at heq
    -- heq says x = j, but x ∉ F and j ∈ F, contradiction
    simp [mem_fiberChoices] at hx
    rw [heq] at hx
    exact absurd hF.1 hx
  · -- `x ≠ i`, `y ≠ i`.
    simp [hxi, hyi] at heq
    exact heq

/-- `transportX` is surjective from fiber choices of `F` to fiber choices of `fiberBasePartner F`
when `j ∈ F` and `i ∉ F`. -/
lemma transportX_surjective_on_fiberChoices {i j : Fin n} (hij : i < j)
    (F : Slice n (m - 1)) (hF : j ∈ F.1 ∧ i ∉ F.1)
    {y : Fin n} (hy : y ∈ fiberChoices (fiberBasePartner i j hij F)) :
    ∃ x, x ∈ fiberChoices F ∧ transportX i j F x = y := by
  classical
  -- F' = (F \ {j}) ∪ {i}, so y ∉ F'
  have hF'_val : (fiberBasePartner i j hij F).1 = insert i (F.1.erase j) := by
    unfold fiberBasePartner
    simp [hF]
  simp [mem_fiberChoices, hF'_val] at hy
  -- `y ≠ i`, and `y ∉ F` unless `y = j`.
  obtain ⟨hy_ne_i, hy_not_in_F_if_ne_j⟩ := hy

  by_cases h : y = j
  · -- Case 1: y = j, use x = i
    use i
    constructor
    · -- i ∈ fiberChoices F because i ∉ F
      simp [mem_fiberChoices, hF.2]
    · -- transportX i j F i = j
      unfold transportX
      simp [hF]
      exact h.symm
  · -- Case 2: y ≠ j, use x = y
    -- From hy_not_in_F_if_ne_j and h: y ≠ j, we get y ∉ F
    have hy_not_F : y ∉ F.1 := hy_not_in_F_if_ne_j h
    use y
    constructor
    · simp [mem_fiberChoices, hy_not_F]
    · -- transportX i j F y = y (since y ≠ i)
      unfold transportX
      simp [hF, hy_ne_i]

/-- The bijection between fiber choices of `F` and fiber choices of `fiberBasePartner F`
induced by `transportX` when `j ∈ F` and `i ∉ F`. -/
noncomputable def transportX_equiv_fiberChoices {i j : Fin n} (hij : i < j)
    (F : Slice n (m - 1)) (hF : j ∈ F.1 ∧ i ∉ F.1) :
    {x // x ∈ fiberChoices F} ≃ {y // y ∈ fiberChoices (fiberBasePartner i j hij F)} where
  toFun x := ⟨transportX i j F x.1, transportX_mem_fiberChoices_when_moving hij F hF x.2⟩
  invFun y := by
    classical
    have hex := transportX_surjective_on_fiberChoices hij F hF y.2
    exact ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  left_inv x := by
    classical
    have hex := transportX_surjective_on_fiberChoices hij F hF
        (transportX_mem_fiberChoices_when_moving hij F hF x.2)
    have hx_inv_mem := (Classical.choose_spec hex).1
    have hx_inv_eq := (Classical.choose_spec hex).2
    apply Subtype.ext
    apply transportX_injective_on_fiberChoices F hF hx_inv_mem x.2
    exact hx_inv_eq
  right_inv y := by
    classical
    have hex := transportX_surjective_on_fiberChoices hij F hF y.2
    apply Subtype.ext
    exact (Classical.choose_spec hex).2

/-- Reindexing an indicator sum over the fiber of `F` through `transportX`. If `j ∈ F'`, `i ∉ F'`
and `fiberBasePartner F' = F`, then the number of members of the fiber over `F` lying in `P`
equals the number of `x` in the fiber choices of `F'` with `F ∪ {transportX x} ∈ P`. -/
lemma sum_fiberChoices_transportX_reindex (hm : 0 < m) {i j : Fin n} (hij : i < j)
    (F F' : Slice n (m - 1))
    (hF' : j ∈ F'.1 ∧ i ∉ F'.1)
    (h_invol : fiberBasePartner i j hij F' = F)
    (P : Finset (Slice n m)) :
    ∑ y ∈ (fiberChoices F).attach,
      (if fiberMemberOfChoice hm F y ∈ P then 1 else 0)
      =
    ∑ x ∈ (fiberChoices F').attach,
      (if fiberMember hm F (transportX i j F' x.1)
            ((mem_fiberChoices (F:=F) (x:=transportX i j F' x.1)).1
              (h_invol ▸ transportX_mem_fiberChoices_when_moving hij F' hF' x.2)) ∈ P
        then 1 else 0) := by
  classical
  set e := transportX_equiv_fiberChoices hij F' hF'
  have h_partner : fiberBasePartner i j hij F' = F := h_invol
  -- Forward map: reinterpret y as an element of the partner fibre, then apply e.symm
  let forward :
      ∀ y ∈ (fiberChoices F).attach, {x // x ∈ fiberChoices F'} :=
    fun y _ =>
      have hy' : y.1 ∈ fiberChoices (fiberBasePartner i j hij F') := by
        convert y.2
      e.symm ⟨y.1, hy'⟩
  -- Backward map: apply e and cast the codomain using the partner equality
  let backward :
      ∀ x ∈ (fiberChoices F').attach, {y // y ∈ fiberChoices F} :=
    fun x _ =>
      let z := e x
      ⟨z.1, by simpa [h_partner] using z.2⟩
  refine Finset.sum_bij'
    (fun y hy => forward y hy)
    (fun x hx => backward x hx)
    (by intro y hy; convert Finset.mem_attach _ _)
    (by intro x hx; convert Finset.mem_attach _ _)
    ?_ ?_ ?_
  · -- left inverse: backward (forward y) = y
    intro y hy
    apply Subtype.ext
    simp only [e.apply_symm_apply, forward, backward]
  · -- right inverse: forward (backward x) = x
    intro x hx
    apply Subtype.ext
    convert
      congrArg Subtype.val (e.symm_apply_apply x)
  · -- integrand compatibility
    intro y hy
    have hy' : y.1 ∈ fiberChoices (fiberBasePartner i j hij F') := by
      convert y.2
    have hx :=
      congrArg Subtype.val (e.apply_symm_apply ⟨y.1, hy'⟩)
    -- `transportX` sends the chosen preimage back to y.1
    have htransport :
        transportX i j F' (forward y hy).1 = y.1 := by
      simp only [forward]
      exact hx
    -- The membership witness in the RHS reduces to the one on the LHS
    have hmem :
        transportX i j F' (forward y hy).1 ∈ fiberChoices F := by
      convert (transportX_mem_fiberChoices_when_moving hij F' hF' (forward y hy).2)
      simp_all
    simp [forward, htransport]
    rfl

end Slice
