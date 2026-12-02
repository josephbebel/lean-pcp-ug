import Slice.Fiber.Choices
import Slice.Fiber.Count
import Slice.Basic

/-!
# Boundary count within a fiber

For an `(m-1)`-set `F ⊆ Fin n`, the *fiber* of `F` consists of the `m`-sets `F ∪ {x}` with
`x ∉ F` (`fiberMember`); there are `N = n - (m - 1)` of them (`fiberChoices F`). Given a family
`U` of `m`-sets, let `k_F = fiberCount hm U F` be the number of fiber members lying in `U`. This
file proves `fiber_boundary_count`: the number of ordered pairs of distinct choices `x ≠ y` for
which exactly one of `F ∪ {x}`, `F ∪ {y}` lies in `U` is `2 · k_F · (N - k_F)`.
-/

namespace Slice


variable [DecidableEq (Fin n)]
/-- **Boundary count within a fiber.** The number of ordered pairs `(x, y)` of distinct elements
of `fiberChoices F` such that exactly one of `F ∪ {x}`, `F ∪ {y}` lies in `U` equals
`2 · k_F · (N - k_F)`, where `k_F = fiberCount hm U F` and `N = n - (m - 1)`. -/
lemma fiber_boundary_count (hm : 0 < m) (U : Finset (Slice n m)) (F : Slice n (m - 1)) :
    let inFiberU (x : Fin n) := ∃ (hx : x ∉ (F : Finset _)), fiberMember hm F x hx ∈ U
    (∑ x ∈ fiberChoices F, ∑ y ∈ (fiberChoices F).erase x,
      if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0) =
    (2 : ℝ) * (fiberCount hm U F : ℝ) *
      (((Fintype.card (Fin n) - (m - 1)) : ℝ) - (fiberCount hm U F : ℝ)) := by
  classical
  intro inFiberU

  have N_eq : (fiberChoices F).card = Fintype.card (Fin n) - (m - 1) := card_fiberChoices F

  -- Split the fiber choices into those whose member lies in `U` and the rest.
  have inFiberU_dec : ∀ x, Decidable (inFiberU x) := by
    intro x
    unfold inFiberU
    apply Classical.propDecidable

  let U_fiber := (fiberChoices F).filter (fun x => inFiberU x)
  let notU_fiber := (fiberChoices F).filter (fun x => ¬inFiberU x)

  have partition : fiberChoices F = U_fiber ∪ notU_fiber := by
    ext x
    simp only [Finset.mem_union, U_fiber, notU_fiber, Finset.mem_filter]
    by_cases h : x ∈ fiberChoices F
    · simp [h]
      by_cases hU : inFiberU x <;> simp [hU]
    · simp [h]

  have disjoint : Disjoint U_fiber notU_fiber := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    ext x
    simp only [Finset.mem_inter, U_fiber, notU_fiber, Finset.mem_filter, Finset.notMem_empty]
    tauto

  have filter_attach_card_of_equiv :
      ∀ (s : Finset (Fin n)) (p q : Fin n → Prop)
        [DecidablePred p] [DecidablePred q],
        (∀ x ∈ s, p x ↔ q x) →
        (s.filter p).card = (s.attach.filter (fun y => q y.val)).card := by
    intro s p q _ _ h_equiv
    have h1 : (s.filter p).card = (s.filter q).card := by
      congr 1
      ext x
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hx, hp⟩
        exact ⟨hx, (h_equiv x hx).mp hp⟩
      · intro ⟨hx, hq⟩
        exact ⟨hx, (h_equiv x hx).mpr hq⟩
    have h2 : (s.filter q).card = (s.attach.filter (fun y => q y.val)).card := by
      apply Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).1⟩)
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hx_s, hx_q⟩
        simp [Finset.mem_filter, hx_q]
      · intro a b ha hb hab
        exact congrArg Subtype.val hab
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨_, hy_q⟩
        have hy_s : y.val ∈ s := y.property
        refine ⟨y.val, Finset.mem_filter.mpr ⟨hy_s, hy_q⟩, ?_⟩
        exact Subtype.ext rfl
    rw [h1, h2]

  -- `U_fiber` has `fiberCount hm U F` elements.
  have card_U : U_fiber.card = fiberCount hm U F := by
    unfold fiberCount U_fiber


    have h_filter_equiv : ∀ x, ∀ hx_mem : x ∈ fiberChoices F,
        (inFiberU x ↔
         fiberMember hm F x ((mem_fiberChoices (F:=F) (x:=x)).1 hx_mem) ∈ U) := by
      intro x hx_mem
      let hx_proof : x ∉ (F : Finset _) := (mem_fiberChoices (F:=F) (x:=x)).1 hx_mem
      constructor
      · intro ⟨hx, h⟩
        convert h
      · intro h
        use hx_proof


    let : ∀ x : Fin n, Decidable (x ∈ fiberChoices F) := Classical.decPred _

    let q : Fin n → Prop := fun x =>
      if h : x ∈ fiberChoices F then
        fiberMember hm F x ((mem_fiberChoices (F:=F) (x:=x)).1 h) ∈ U
      else
        False

    have h_q_equiv : ∀ x ∈ fiberChoices F, inFiberU x ↔ q x := by
      intro x hx
      simp only [q]
      rw [dite_eq_left hx]
      exact h_filter_equiv x hx

    have key := filter_attach_card_of_equiv (fiberChoices F) inFiberU q h_q_equiv

    show ((fiberChoices F).filter inFiberU).card = fiberCount hm U F
    rw [key]
    unfold fiberCount
    congr 1
    ext ⟨x, hx⟩
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, q]
    rw [dite_eq_left hx]

  have card_notU : notU_fiber.card = (fiberChoices F).card - fiberCount hm U F := by
    rw [← card_U]
    rw [partition]
    have : (U_fiber ∪ notU_fiber).card = U_fiber.card + notU_fiber.card :=
      Finset.card_union_of_disjoint disjoint
    omega

  -- Split the double sum according to whether `x` lies in `U_fiber`.
  have sum_split : (∑ x ∈ fiberChoices F, ∑ y ∈ (fiberChoices F).erase x,
      if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0) =
    (∑ x ∈ U_fiber, ∑ y ∈ (fiberChoices F).erase x,
      if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0) +
    (∑ x ∈ notU_fiber, ∑ y ∈ (fiberChoices F).erase x,
      if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0) := by
    rw [partition]
    rw [Finset.sum_union disjoint]

  -- A pair contributes exactly when its endpoints lie in different parts.
  have sum_from_U : (∑ x ∈ U_fiber, ∑ y ∈ (fiberChoices F).erase x,
      if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0) =
    (∑ x ∈ U_fiber, (notU_fiber.erase x).card : ℝ) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx_in : inFiberU x := by
      simp only [U_fiber, Finset.mem_filter] at hx
      exact hx.2
    have : ∑ y ∈ (fiberChoices F).erase x, (if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0) =
           ∑ y ∈ (fiberChoices F).erase x, (if ¬inFiberU y then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : inFiberU y
      · simp [hx_in, hy]
      · simp [hx_in, hy]
    rw [this]
    have eq_filter : (∑ y ∈ (fiberChoices F).erase x, if ¬inFiberU y then (1 : ℝ) else 0) =
        (((fiberChoices F).erase x).filter (fun y => ¬inFiberU y)).card := by
      rw [← Finset.sum_boole]
    rw [eq_filter]
    have : ((fiberChoices F).erase x).filter (fun y => ¬inFiberU y) = notU_fiber.erase x := by
      unfold notU_fiber
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [this]

  have sum_from_notU : (∑ x ∈ notU_fiber, ∑ y ∈ (fiberChoices F).erase x,
      if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0) =
    (∑ x ∈ notU_fiber, (U_fiber.erase x).card : ℝ) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx_notin : ¬inFiberU x := by
      simp only [notU_fiber, Finset.mem_filter] at hx
      exact hx.2
    have : ∑ y ∈ (fiberChoices F).erase x, (if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0) =
           ∑ y ∈ (fiberChoices F).erase x, (if inFiberU y then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : inFiberU y
      · simp [hx_notin, hy]
      · simp [hx_notin, hy]
    rw [this]
    have eq_filter : (∑ y ∈ (fiberChoices F).erase x, if inFiberU y then (1 : ℝ) else 0) =
        (((fiberChoices F).erase x).filter (fun y => inFiberU y)).card := by
      rw [← Finset.sum_boole]
    rw [eq_filter]
    have : ((fiberChoices F).erase x).filter (fun y => inFiberU y) = U_fiber.erase x := by
      unfold U_fiber
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [this]

  -- The parts are disjoint, so each block contributes `|U_fiber| · |notU_fiber|`.
  have sum_U_contrib : (∑ x ∈ U_fiber, (notU_fiber.erase x).card : ℝ) =
      (U_fiber.card : ℝ) * notU_fiber.card := by
    have h_erase : ∀ x ∈ U_fiber, (notU_fiber.erase x).card = notU_fiber.card := by
      intro x hx
      congr 1
      apply Finset.erase_eq_of_notMem
      intro h
      have := Finset.disjoint_iff_ne.mp disjoint
      exact this x hx x h rfl
    trans (∑ x ∈ U_fiber, (notU_fiber.card : ℝ))
    · apply Finset.sum_congr rfl
      intro x hx
      rw [h_erase x hx]
    · rw [Finset.sum_const, nsmul_eq_mul]

  have sum_notU_contrib : (∑ x ∈ notU_fiber, (U_fiber.erase x).card : ℝ) =
      (notU_fiber.card : ℝ) * U_fiber.card := by
    have h_erase : ∀ x ∈ notU_fiber, (U_fiber.erase x).card = U_fiber.card := by
      intro x hx
      congr 1
      apply Finset.erase_eq_of_notMem
      intro h
      have := Finset.disjoint_iff_ne.mp disjoint
      exact this x h x hx rfl
    trans (∑ x ∈ notU_fiber, (U_fiber.card : ℝ))
    · apply Finset.sum_congr rfl
      intro x hx
      rw [h_erase x hx]
    · rw [Finset.sum_const, nsmul_eq_mul]

  -- The goal states `inFiberU` with a different decidability instance, so reduce to the
  -- local `inFiberU`.
  suffices h : (∑ x ∈ fiberChoices F, ∑ y ∈ (fiberChoices F).erase x,
          if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0) =
      (2 : ℝ) * (fiberCount hm U F : ℝ) *
        (((Fintype.card (Fin n) - (m - 1)) : ℝ) - (fiberCount hm U F : ℝ)) by
    convert h
  calc (∑ x ∈ fiberChoices F, ∑ y ∈ (fiberChoices F).erase x,
          if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0)
      = (∑ x ∈ U_fiber, ∑ y ∈ (fiberChoices F).erase x,
          if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0) +
        (∑ x ∈ notU_fiber, ∑ y ∈ (fiberChoices F).erase x,
          if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0) := sum_split
    _ = (∑ x ∈ U_fiber, (notU_fiber.erase x).card : ℝ) +
        (∑ x ∈ notU_fiber, (U_fiber.erase x).card : ℝ) := by rw [sum_from_U, sum_from_notU]
    _ = (U_fiber.card : ℝ) * notU_fiber.card + (notU_fiber.card : ℝ) * U_fiber.card := by
        rw [sum_U_contrib, sum_notU_contrib]
    _ = (2 : ℝ) * (U_fiber.card : ℝ) * notU_fiber.card := by ring
    _ = (2 : ℝ) * (fiberCount hm U F : ℝ) * (notU_fiber.card : ℝ) := by rw [card_U]
    _ = (2 : ℝ) * (fiberCount hm U F : ℝ) *
        (((Fintype.card (Fin n) - (m - 1)) : ℝ) - (fiberCount hm U F : ℝ)) := by
        rw [card_notU, N_eq]
        congr 1
        have h_le : fiberCount hm U F ≤ Fintype.card (Fin n) - (m - 1) := by
          have : fiberCount hm U F ≤ (fiberChoices F).card := by
            unfold fiberCount
            trans (fiberChoices F).attach.card
            · exact Finset.card_filter_le _ _
            · exact Finset.card_attach.le
          rw [N_eq] at this
          exact this
        simp only [Fintype.card_fin]
        have h_le' : fiberCount hm U F ≤ n - (m - 1) := by
          simp only [Fintype.card_fin] at h_le
          exact h_le
        have hr1 : 1 ≤ m := hm
        have N_eq' : (fiberChoices F).card = n - (m - 1) := by
          simp only [Fintype.card_fin] at N_eq
          exact N_eq
        have hr1n : m - 1 ≤ n := by
          have : (F : Finset (Fin n)).card = m - 1 := F.property
          have : (F : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have : (F : Finset (Fin n)).card ≤ Finset.univ.card := Finset.card_le_card this
          simp only [Finset.card_fin] at this
          omega
        rw [Nat.cast_sub h_le']
        congr 1
        rw [Nat.cast_sub hr1n]
        rw [Nat.cast_sub hr1]
        norm_num
end Slice
