import Slice.Fiber.ProjectsTo

/-!
# Fiber contribution to the edge sum

`fiber_contribution_eq` localizes edge counting to a fiber: the number of transitions of the
slice walk that project to the fiber `F` (`projectsToFiber`) and cross the boundary of `U` equals
the number of ordered pairs `(x, y)` of distinct fiber choices of `F` with exactly one of
`F ∪ {x}`, `F ∪ {y}` in `U`. The preliminary lemmas reindex the sum over slices by fiber choices
(`lhs_reindex_by_fiberChoices`) and show that both sides vanish in the degenerate cases `m = n`
and `m = n + 1`.
-/

namespace Slice


variable [DecidableEq (Fin n)]
/-! ## Reindexing by fiber choices -/

/-- If `F` has a fiber choice other than `x`, then `F ∪ {x}` has a transition projecting to
`F`. -/
lemma fiberMember_has_projecting_transition (hm : 0 < m) (F : Slice n (m - 1)) (x : Fin n)
    (hx : x ∉ (F : Finset _))
    (h_nonempty : ((fiberChoices F).erase x).Nonempty) :
    ∃ ab : {ab // ab ∈ transitions (fiberMember hm F x hx)},
      projectsToFiber F (fiberMember hm F x hx) ab := by
  obtain ⟨y, hy_mem⟩ := h_nonempty
  have hy_ne_x : y ≠ x := by
    simp only [Finset.mem_erase] at hy_mem
    exact hy_mem.1
  have hy_in_choices : y ∈ fiberChoices F := by
    simp only [Finset.mem_erase] at hy_mem
    exact hy_mem.2
  have hy_notin_F : y ∉ (F : Finset _) := by
    rw [mem_fiberChoices] at hy_in_choices
    exact hy_in_choices
  have hab : (x, y) ∈ transitions (fiberMember hm F x hx) := by
    rw [mem_transitions]
    constructor
    · show x ∈ (fiberMember hm F x hx : Finset _)
      simp only [fiberMember, Finset.mem_insert]
      left; trivial
    · show y ∉ (fiberMember hm F x hx : Finset _)
      simp only [fiberMember, Finset.mem_insert]
      push Not
      exact ⟨hy_ne_x, hy_notin_F⟩
  use ⟨(x, y), hab⟩
  simp only [projectsToFiber]
  use x, by simp [fiberMember, Finset.mem_insert]
  refine ⟨?_, rfl⟩
  ext z
  simp only [fiberMember, Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro ⟨hne_z, h_z⟩
    cases h_z with
    | inl heq => exact absurd heq hne_z
    | inr h_in_F => exact h_in_F
  · intro hz_in_F
    refine ⟨?_, Or.inr hz_in_F⟩
    intro heq
    exact absurd hz_in_F (heq ▸ hx)

/-- A transition `(a, b)` of `F ∪ {x}` projects to `F` if and only if it removes `x`, i.e.
`a = x`. -/
lemma transition_projects_iff (hm : 0 < m) (F : Slice n (m - 1)) (x : Fin n)
    (hx : x ∉ (F : Finset _))
    (ab : {ab // ab ∈ transitions (fiberMember hm F x hx)}) :
    projectsToFiber F (fiberMember hm F x hx) ab ↔ ab.1.1 = x := by
  constructor
  · intro ⟨a, ha, hF_eq, hab_eq⟩
    have ha_eq_x : a = x := by
      simp [fiberMember] at ha
      cases ha with
      | inl ha_eq => exact ha_eq
      | inr ha_in_F =>
        exfalso
        have : (fiberMember hm F x hx : Finset _).erase a = F.1 := hF_eq
        simp [fiberMember] at this
        have ha_ne_x : a ≠ x := fun heq => hx (heq ▸ ha_in_F)
        have herase : (insert x F.1).erase a = insert x (F.1.erase a) := by
          rw [Finset.erase_insert_of_ne ha_ne_x.symm]
        rw [herase] at this
        have hx_in : x ∈ F.1 := by rw [← this]; simp
        exact hx hx_in
    exact hab_eq.trans ha_eq_x
  · intro hab_eq
    use x, by simp [fiberMember]
    constructor
    · ext y
      simp [fiberMember, Finset.mem_erase]
      intro hy heq
      exact hx (heq ▸ hy)
    · exact hab_eq

/-- Swapping `x` for `b` in `F ∪ {x}` yields `F ∪ {b}`. -/
lemma step_fiberMember_eq (hm : 0 < m) (F : Slice n (m - 1)) (x : Fin n)
    (hx : x ∉ (F : Finset _)) (b : Fin n) (hb : b ∉ (F : Finset _))
    (hab_trans : (x, b) ∈ transitions (fiberMember hm F x hx)) :
    step (fiberMember hm F x hx) x b hab_trans = fiberMember hm F b hb := by
  ext z
  simp only [step, Slice.swap, fiberMember, Finset.mem_insert]
  constructor
  · intro h
    by_cases hz_b : z = b
    · left; exact hz_b
    · right
      have hz_in_erase : z ∈ (insert x (F : Finset _)).erase x := by
        cases h with
        | inl heq => exact (hz_b heq).elim
        | inr hin => exact hin
      simp only [Finset.mem_erase, Finset.mem_insert] at hz_in_erase
      have hz_in := hz_in_erase.2
      cases hz_in with
      | inl heq => exact (hz_in_erase.1 heq).elim
      | inr hin => exact hin
  · intro h
    cases h with
    | inl heq_b => left; exact heq_b
    | inr hin_F =>
      have hz_ne_x : z ≠ x := fun heq => hx (heq ▸ hin_F)
      have hz_ne_b : z ≠ b := fun heq => hb (heq ▸ hin_F)
      right
      simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨hz_ne_x, Or.inr hin_F⟩

/-- The number of transitions of `F ∪ {x}` that remove `x` and cross the boundary of `U` equals
the number of `y ∈ fiberChoices F \ {x}` with `indicator U (F ∪ {x}) ≠ indicator U (F ∪ {y})`;
the transition `(x, y)` leads to `F ∪ {y}`. -/
lemma transitions_sum_eq_pairs (hm : 0 < m) (U : Finset (Slice n m)) (F : Slice n (m - 1))
    (x : Fin n) (hx : x ∉ (F : Finset _)) :
    (∑ ab : {ab // ab ∈ transitions (fiberMember hm F x hx)},
      if ab.1.1 = x then
        (if indicator U (fiberMember hm F x hx) ≠
            indicator U (step (fiberMember hm F x hx) ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
      else 0) =
    (∑ y : {y // y ∈ (fiberChoices F).erase x},
      let hy : y.1 ∉ (F : Finset _) := by
        have := y.2
        simp only [Finset.mem_erase, fiberChoices, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this.2
      if indicator U (fiberMember hm F x hx) ≠
         indicator U (fiberMember hm F y.1 hy) then (1 : ℝ) else 0) := by
  refine Finset.sum_bij_ne_zero (fun ab _ hne => ⟨ab.1.2, ?_⟩) ?_ ?_ ?_ ?_
  · have h_in_trans := mem_transitions.mp ab.2
    simp only [Finset.mem_erase, fiberChoices, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro heq
      rw [heq] at h_in_trans
      exact h_in_trans.2 (by simp [fiberMember])
    · have : ab.1.2 ∉ (fiberMember hm F x hx : Finset _) := h_in_trans.2
      simp only [fiberMember, Finset.mem_insert] at this
      push Not at this
      exact this.2
  · intro ab hab hne
    simp
  · intro ab hab hne
    let hy : ab.1.2 ∉ (F : Finset _) := by
      have h_in_trans := mem_transitions.mp ab.2
      have : ab.1.2 ∉ (fiberMember hm F x hx : Finset _) := h_in_trans.2
      simp only [fiberMember, Finset.mem_insert] at this
      push Not at this
      exact this.2
    have hab_trans : (x, ab.1.2) ∈ transitions (fiberMember hm F x hx) := by
      have h_in_trans := mem_transitions.mp ab.2
      rw [mem_transitions]
      exact ⟨by simp [fiberMember], h_in_trans.2⟩
    have h_eq : ab.1.1 = x := by
      by_contra h
      simp [h] at hne
    have heq_step : step (fiberMember hm F x hx) ab.1.1 ab.1.2 ab.2 =
           fiberMember hm F ab.1.2 hy := by
      have := step_fiberMember_eq hm F x hx ab.1.2 hy hab_trans
      convert this using 2
    intro a _ hp hq
    have h_snd_eq : ab.1.2 = a.1.2 := Subtype.ext_iff.mp hq
    have ha_fst : a.1.1 = x := by
      by_contra h
      simp [h] at hp
    have : ab.1 = a.1 := Prod.ext (h_eq.trans ha_fst.symm) h_snd_eq
    exact Subtype.ext this
  · intro y_target _ hne_target
    have hy_mem : y_target.1 ∈ (fiberChoices F).erase x := y_target.2
    have hy_ne : y_target.1 ≠ x := (Finset.mem_erase.mp hy_mem).1
    have hy_in_fiber : y_target.1 ∈ fiberChoices F := (Finset.mem_erase.mp hy_mem).2
    have hy_notmem : y_target.1 ∉ (F : Finset _) := by
      simp only [fiberChoices, Finset.mem_filter, Finset.mem_univ, true_and] at hy_in_fiber
      exact hy_in_fiber
    use ⟨(x, y_target.1), by
      rw [mem_transitions]
      exact ⟨by simp [fiberMember], by simp [fiberMember]; push Not; exact ⟨hy_ne, hy_notmem⟩⟩⟩
    simp only [Finset.mem_univ]
    have hab_trans : (x, y_target.1) ∈ transitions (fiberMember hm F x hx) := by
      rw [mem_transitions]
      exact ⟨by simp [fiberMember], by simp [fiberMember]; push Not; exact ⟨hy_ne, hy_notmem⟩⟩
    have heq : step (fiberMember hm F x hx) x y_target.1 hab_trans = fiberMember hm F y_target.1 hy_notmem :=
      step_fiberMember_eq hm F x hx y_target.1 hy_notmem hab_trans
    simp only [ite_true, heq]
    exact ⟨trivial, hne_target, trivial⟩
  · intro a _ ha_ne
    have ha_fst : a.1.1 = x := by
      by_contra h
      simp [h] at ha_ne
    have ha_snd_notmem : a.1.2 ∉ (F : Finset _) := by
      have h_in_trans := mem_transitions.mp a.2
      have : a.1.2 ∉ (fiberMember hm F x hx : Finset _) := h_in_trans.2
      simp only [fiberMember, Finset.mem_insert] at this
      push Not at this
      exact this.2
    have hab_trans : (x, a.1.2) ∈ transitions (fiberMember hm F x hx) := by
      have h_in_trans := mem_transitions.mp a.2
      rw [mem_transitions]
      exact ⟨by simp [fiberMember], h_in_trans.2⟩
    simp only [ha_fst, ite_true]
    have heq := step_fiberMember_eq hm F x hx a.1.2 ha_snd_notmem hab_trans
    rw [heq]

/-- Rewrites the indicator comparison `indicator U (F ∪ {x}) ≠ indicator U (F ∪ {y})` as the
comparison of the propositions "`F ∪ {x} ∈ U`" and "`F ∪ {y} ∈ U`", summed over
`y ∈ fiberChoices F \ {x}`. -/
lemma indicator_sum_eq_inFiberU (hm : 0 < m) (U : Finset (Slice n m)) (F : Slice n (m - 1))
    (x : Fin n) (hx : x ∉ (F : Finset _)) :
    (∑ y : {y // y ∈ (fiberChoices F).erase x},
      let hy : y.1 ∉ (F : Finset _) := by
        have := y.2
        simp only [Finset.mem_erase, fiberChoices, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this.2
      if indicator U (fiberMember hm F x hx) ≠
         indicator U (fiberMember hm F y.1 hy) then (1 : ℝ) else 0) =
    (let inFiberU (z : Fin n) := ∃ (hz : z ∉ (F : Finset _)), fiberMember hm F z hz ∈ U
     ∑ y ∈ (fiberChoices F).erase x,
      if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0) := by
  rw [← Finset.sum_attach (s := (fiberChoices F).erase x)]
  refine Finset.sum_congr rfl fun y hy_mem => ?_
  simp only [indicator]
  simp only [exists_prop_of_true hx, exists_prop_of_true (by
    have := y.2
    simp only [Finset.mem_erase, fiberChoices, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2)]
  have hy : y.1 ∉ (F : Finset _) := by
    have := y.2
    simp only [Finset.mem_erase, fiberChoices, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2
  by_cases hP : fiberMember hm F x hx ∈ U <;> by_cases hQ : fiberMember hm F y.1 hy ∈ U <;> simp [hP, hQ]

/-- When `m = n`, no slice has a transition. -/
lemma transitions_empty_of_card_eq (hrn_eq : m = n) (S : Slice n m) :
    transitions S = ∅ := by
  have hS_univ : S.1 = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_contra hx_notin
    have : S.1.card ≤ n - 1 := by
      calc S.1.card
        _ ≤ (Finset.univ.erase x).card := Finset.card_le_card (by
          intro y hy
          simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true]
          exact fun heq => hx_notin (heq ▸ hy))
        _ = Fintype.card (Fin n) - 1 := by simp
        _ = n - 1 := by simp
    have hScard : S.1.card = m := S.2
    rw [hScard, hrn_eq] at this
    -- `m ≤ n - 1` with `m = n`, impossible for `n > 0`.
    cases n with
    | zero => exact Fin.elim0 x
    | succ n' => omega
  ext ab
  simp only [Finset.notMem_empty, iff_false]
  intro h
  have hab2 : ab.2 ∉ S.1 := by
    simp [transitions] at h
    exact h.2
  rw [hS_univ] at hab2
  simp at hab2

open Classical in
/-- When `m = n`, the sum over slices of boundary-crossing transitions projecting to `F` is
zero, since there are no transitions. -/
lemma lhs_zero_of_card_eq (hrn_eq : m = n) (U : Finset (Slice n m)) (F : Slice n (m - 1)) :
    (∑ S : Slice n m,
      if (∃ ab : {ab // ab ∈ transitions S}, projectsToFiber F S ab) then
        (∑ ab : {ab // ab ∈ transitions S},
          if projectsToFiber F S ab then
            (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
          else 0)
      else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro S _
  have h_no_trans := transitions_empty_of_card_eq hrn_eq S
  simp [h_no_trans]

open Classical in
/-- When `m = n`, the sum over fiber choices `x` of boundary-crossing transitions of `F ∪ {x}`
projecting to `F` is zero, since there are no transitions. -/
lemma rhs_zero_of_card_eq (hm : 0 < m) (hrn_eq : m = n) (U : Finset (Slice n m)) (F : Slice n (m - 1)) :
    (∑ x : {x // x ∈ fiberChoices F},
      let hx : x.1 ∉ (F : Finset _) := by
        have := x.2
        simp only [mem_fiberChoices] at this
        exact this
      ∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 hx)},
        if projectsToFiber F (fiberMember hm F x.1 hx) ab then
          (if indicator U (fiberMember hm F x.1 hx) ≠
              indicator U (step (fiberMember hm F x.1 hx) ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
        else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  have hx : x.1 ∉ (F : Finset _) := by
    have := x.2
    simp only [mem_fiberChoices] at this
    exact this
  have h_no_trans := transitions_empty_of_card_eq hrn_eq (fiberMember hm F x.1 hx)
  have : (Finset.univ : Finset {ab // ab ∈ transitions (fiberMember hm F x.1 hx)}) = ∅ := by
    ext ab
    simp only [Finset.notMem_empty, Finset.mem_univ, iff_false]
    exact absurd ab.2 (by simp [h_no_trans])
  simp [this]

omit [DecidableEq (Fin n)] in
/-- When `m = n + 1`, there are no `m`-subsets of `Fin n`. -/
lemma slice_empty_of_card_succ (hrn_eq : m = n + 1) :
    (Finset.univ : Finset (Slice n m)) = ∅ := by
  ext S
  simp only [Finset.notMem_empty, Finset.mem_univ, iff_false]
  have hS_card : S.1.card = m := S.2
  have hS_sub : S.1 ⊆ Finset.univ := Finset.subset_univ _
  have hS_le : S.1.card ≤ Finset.univ.card := Finset.card_le_card hS_sub
  simp only [Finset.card_fin] at hS_le
  omega

/-- When `m = n + 1`, `fiberChoices F` is empty. -/
lemma fiberChoices_empty_of_card_succ (hm : 0 < m) (hrn_eq : m = n + 1) (F : Slice n (m - 1)) :
    fiberChoices F = ∅ := by
  have hF_univ : (F : Finset (Fin n)) = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_contra hx_notin
    have : F.1.card ≤ n - 1 := by
      calc F.1.card
        _ ≤ (Finset.univ.erase x).card := Finset.card_le_card (by
          intro y hy
          simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true]
          exact fun heq => hx_notin (heq ▸ hy))
        _ = n - 1 := by simp
    have h_card : (F : Finset (Fin n)).card = m - 1 := F.2
    have h_r_minus_1 : m - 1 = n := by omega
    rw [h_card, h_r_minus_1] at this
    cases n
    · exact Fin.elim0 x
    · simp at this
  ext x
  simp only [Finset.notMem_empty, iff_false, mem_fiberChoices]
  rw [hF_univ]
  simp

open Classical in
/-- When `m = n + 1`, the sum over slices of boundary-crossing transitions projecting to `F` is
zero, since there are no slices. -/
lemma lhs_zero_of_card_succ (hrn_eq : m = n + 1) (U : Finset (Slice n m)) (F : Slice n (m - 1)) :
    (∑ S : Slice n m,
      if (∃ ab : {ab // ab ∈ transitions S}, projectsToFiber F S ab) then
        (∑ ab : {ab // ab ∈ transitions S},
          if projectsToFiber F S ab then
            (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
          else 0)
      else 0) = 0 := by
  have := slice_empty_of_card_succ hrn_eq
  simp [this]

open Classical in
/-- When `m = n + 1`, the sum over fiber choices `x` of boundary-crossing transitions of
`F ∪ {x}` projecting to `F` is zero, since there are no fiber choices. -/
lemma rhs_zero_of_card_succ (hm : 0 < m) (hrn_eq : m = n + 1) (U : Finset (Slice n m)) (F : Slice n (m - 1)) :
    (∑ x : {x // x ∈ fiberChoices F},
      let hx : x.1 ∉ (F : Finset _) := by
        have := x.2
        simp only [mem_fiberChoices] at this
        exact this
      ∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 hx)},
        if projectsToFiber F (fiberMember hm F x.1 hx) ab then
          (if indicator U (fiberMember hm F x.1 hx) ≠
              indicator U (step (fiberMember hm F x.1 hx) ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
        else 0) = 0 := by
  have hfc := fiberChoices_empty_of_card_succ hm hrn_eq F
  have : (Finset.univ : Finset {x // x ∈ fiberChoices F}) = ∅ := by
    ext x
    simp only [Finset.notMem_empty, Finset.mem_univ, iff_false]
    exact absurd x.2 (by simp [hfc])
  simp [this]

open Classical in
/-- The sum over slices `S` of the boundary-crossing transitions of `S` projecting to `F`
(counting only slices having such a transition) equals the corresponding sum over the fiber
members `F ∪ {x}`, `x ∈ fiberChoices F`. -/
lemma lhs_reindex_by_fiberChoices (hm : 0 < m) (U : Finset (Slice n m)) (F : Slice n (m - 1)) :
    (∑ S : Slice n m,
      if (∃ ab : {ab // ab ∈ transitions S}, projectsToFiber F S ab) then
        (∑ ab : {ab // ab ∈ transitions S},
          if projectsToFiber F S ab then
            (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
          else 0)
      else 0) =
    (∑ x : {x // x ∈ fiberChoices F},
      let hx : x.1 ∉ (F : Finset _) := by
        have := x.2
        simp only [mem_fiberChoices] at this
        exact this
      ∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 hx)},
        if projectsToFiber F (fiberMember hm F x.1 hx) ab then
          (if indicator U (fiberMember hm F x.1 hx) ≠
              indicator U (step (fiberMember hm F x.1 hx) ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
        else 0) := by
  let i : (S : Slice n m) → (hS_mem : S ∈ Finset.univ) →
          ((if ∃ ab, projectsToFiber F S ab then
              ∑ ab, if projectsToFiber F S ab then
                if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
              else 0
            else 0) ≠ 0) →
          {x // x ∈ fiberChoices F} :=
    fun S _ hS_ne_zero =>
      have hS_projects : ∃ ab, projectsToFiber F S ab := by
        by_contra h
        simp [h] at hS_ne_zero
      have h_exists := S_is_fiberMember hm F S hS_projects
      let x := Classical.choose h_exists
      have hx_spec := Classical.choose_spec h_exists
      ⟨x, hx_spec.1⟩
  apply Finset.sum_bij_ne_zero i
  · intro S _hS hS_ne_zero
    simp
  · intro S₁ _hS₁ hS₁_ne_zero S₂ _hS₂ hS₂_ne_zero h_i_eq
    have hS₁_projects : ∃ ab, projectsToFiber F S₁ ab := by
      by_contra h
      rw [ite_eq_right h] at hS₁_ne_zero
      exact hS₁_ne_zero rfl
    have hS₂_projects : ∃ ab, projectsToFiber F S₂ ab := by
      by_contra h
      rw [ite_eq_right h] at hS₂_ne_zero
      exact hS₂_ne_zero rfl
    have h₁_exists := S_is_fiberMember hm F S₁ hS₁_projects
    have h₂_exists := S_is_fiberMember hm F S₂ hS₂_projects
    have hx₁_spec := Classical.choose_spec h₁_exists
    have hx₂_spec := Classical.choose_spec h₂_exists
    obtain ⟨hx₁_in, hx₁_notin, S₁_eq⟩ := hx₁_spec
    obtain ⟨hx₂_in, hx₂_notin, S₂_eq⟩ := hx₂_spec
    have h_x_eq : Classical.choose h₁_exists = Classical.choose h₂_exists := by
      have := congrArg Subtype.val h_i_eq
      exact this
    rw [S₁_eq, S₂_eq]
    congr 1
  · intro x _hx hx_ne_zero
    let hx_notin := mem_fiberChoices.mp x.2
    let S := fiberMember hm F x.1 hx_notin
    use S, Finset.mem_univ S
    constructor
    · simp only [i]
      congr 1
      have hS_ne_zero_needed : (if ∃ ab, projectsToFiber F S ab then
            ∑ ab, if projectsToFiber F S ab then
              if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
            else 0
          else 0) ≠ 0 := by
        simp only [S]
        have : ∃ ab, projectsToFiber F (fiberMember hm F x.1 hx_notin) ab := by
          by_contra h
          have h_zero : (∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 hx_notin)},
              if projectsToFiber F (fiberMember hm F x.1 hx_notin) ab then
                if indicator U (fiberMember hm F x.1 hx_notin) ≠
                    indicator U (step (fiberMember hm F x.1 hx_notin) ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
              else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro ab _
            have : ¬projectsToFiber F (fiberMember hm F x.1 hx_notin) ab := by
              intro hab
              exact h ⟨ab, hab⟩
            simp [this]
          have : (let hx := mem_fiberChoices.mp x.2;
              ∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 hx)},
                if projectsToFiber F (fiberMember hm F x.1 hx) ab then
                  if indicator U (fiberMember hm F x.1 hx) ≠
                      indicator U (step (fiberMember hm F x.1 hx) ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
                else 0) = 0 := by
            show (∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 (mem_fiberChoices.mp x.2))},
                if projectsToFiber F (fiberMember hm F x.1 (mem_fiberChoices.mp x.2)) ab then
                  if indicator U (fiberMember hm F x.1 (mem_fiberChoices.mp x.2)) ≠
                      indicator U (step (fiberMember hm F x.1 (mem_fiberChoices.mp x.2)) ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
                else 0) = 0
            convert h_zero using 3
          exact hx_ne_zero this
        simp only [this, ↓reduceIte]
        intro h_eq
        have : (let hx := mem_fiberChoices.mp x.2;
            ∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 hx)},
              if projectsToFiber F (fiberMember hm F x.1 hx) ab then
                if indicator U (fiberMember hm F x.1 hx) ≠
                    indicator U (step (fiberMember hm F x.1 hx) ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
              else 0) = 0 := by
          show (∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 (mem_fiberChoices.mp x.2))},
              if projectsToFiber F (fiberMember hm F x.1 (mem_fiberChoices.mp x.2)) ab then
                if indicator U (fiberMember hm F x.1 (mem_fiberChoices.mp x.2)) ≠
                    indicator U (step (fiberMember hm F x.1 (mem_fiberChoices.mp x.2)) ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
              else 0) = 0
          convert h_eq using 3
        exact hx_ne_zero this
      have hS_projects : ∃ ab, projectsToFiber F S ab := by
        by_contra h
        rw [ite_eq_right h] at hS_ne_zero_needed
        exact hS_ne_zero_needed rfl
      have h_spec := Classical.choose_spec (S_is_fiberMember hm F S hS_projects)
      obtain ⟨hchoose_mem, hy, hS_eq⟩ := h_spec
      simp only [S] at hS_eq
      have : (fiberMember hm F x.1 hx_notin : Finset (Fin n)) =
             (fiberMember hm F (Classical.choose (S_is_fiberMember hm F S hS_projects)) hy : Finset (Fin n)) := by
        rw [← hS_eq]
      simp only [fiberMember] at this
      have : x.1 ∈ insert (Classical.choose (S_is_fiberMember hm F S hS_projects)) F.1 := by
        have hxmem : x.1 ∈ insert x.1 F.1 := by simp
        exact this ▸ hxmem
      simp only [Finset.mem_insert] at this
      cases this with
      | inl h => exact h.symm
      | inr h => exact absurd h hx_notin
    · simp only [S]
      have h_exists : ∃ ab, projectsToFiber F (fiberMember hm F x.1 hx_notin) ab := by
        by_contra h
        have h_zero : (∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 hx_notin)},
            if projectsToFiber F (fiberMember hm F x.1 hx_notin) ab then
              if indicator U (fiberMember hm F x.1 hx_notin) ≠
                  indicator U (step (fiberMember hm F x.1 hx_notin) ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
            else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro ab _
          have : ¬projectsToFiber F (fiberMember hm F x.1 hx_notin) ab := by
            intro hab
            exact h ⟨ab, hab⟩
          simp [this]
        have : (let hx := mem_fiberChoices.mp x.2;
            ∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 hx)},
              if projectsToFiber F (fiberMember hm F x.1 hx) ab then
                if indicator U (fiberMember hm F x.1 hx) ≠
                    indicator U (step (fiberMember hm F x.1 hx) ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
              else 0) = 0 := by
          show (∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 (mem_fiberChoices.mp x.2))},
              if projectsToFiber F (fiberMember hm F x.1 (mem_fiberChoices.mp x.2)) ab then
                if indicator U (fiberMember hm F x.1 (mem_fiberChoices.mp x.2)) ≠
                    indicator U (step (fiberMember hm F x.1 (mem_fiberChoices.mp x.2)) ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
              else 0) = 0
          convert h_zero using 3
        exact hx_ne_zero this
      simp only [h_exists, ↓reduceIte]
      show (∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 hx_notin)},
          if projectsToFiber F (fiberMember hm F x.1 hx_notin) ab then
            if indicator U (fiberMember hm F x.1 hx_notin) ≠
                indicator U (step (fiberMember hm F x.1 hx_notin) ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
          else 0) ≠ 0
      have : (∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 hx_notin)},
          if projectsToFiber F (fiberMember hm F x.1 hx_notin) ab then
            if indicator U (fiberMember hm F x.1 hx_notin) ≠
                indicator U (step (fiberMember hm F x.1 hx_notin) ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
          else 0) =
        (let hx := mem_fiberChoices.mp x.2;
          ∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 hx)},
            if projectsToFiber F (fiberMember hm F x.1 hx) ab then
              if indicator U (fiberMember hm F x.1 hx) ≠
                  indicator U (step (fiberMember hm F x.1 hx) ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
            else 0) := by
        show (∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 hx_notin)},
            if projectsToFiber F (fiberMember hm F x.1 hx_notin) ab then
              if indicator U (fiberMember hm F x.1 hx_notin) ≠
                  indicator U (step (fiberMember hm F x.1 hx_notin) ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
            else 0) =
          (∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 (mem_fiberChoices.mp x.2))},
            if projectsToFiber F (fiberMember hm F x.1 (mem_fiberChoices.mp x.2)) ab then
              if indicator U (fiberMember hm F x.1 (mem_fiberChoices.mp x.2)) ≠
                  indicator U (step (fiberMember hm F x.1 (mem_fiberChoices.mp x.2)) ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
            else 0)
        rfl
      rw [this]
      exact hx_ne_zero
  · intro S _hS hS_ne_zero
    have hS_projects : ∃ ab, projectsToFiber F S ab := by
      by_contra h
      rw [ite_eq_right h] at hS_ne_zero
      exact hS_ne_zero rfl
    have h_exists := S_is_fiberMember hm F S hS_projects
    have hx_spec := Classical.choose_spec h_exists
    obtain ⟨hx_in, hx_notin, S_eq⟩ := hx_spec
    simp only [i]
    have lhs_val : (if ∃ ab, projectsToFiber F S ab then
            ∑ ab, if projectsToFiber F S ab then
              if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
            else 0
          else 0) =
        (let hx := hx_notin;
          ∑ ab, if projectsToFiber F (fiberMember hm F (Classical.choose h_exists) hx) ab then
            if indicator U (fiberMember hm F (Classical.choose h_exists) hx) ≠
                indicator U (step (fiberMember hm F (Classical.choose h_exists) hx) ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
          else 0) := by
      simp only [hS_projects, ↓reduceIte]
      refine Eq.recOn S_eq ?_
      rfl
    calc (if ∃ ab, projectsToFiber F S ab then
              ∑ ab, if projectsToFiber F S ab then
                if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
              else 0
            else 0)
        = (let hx := hx_notin;
            ∑ ab, if projectsToFiber F (fiberMember hm F (Classical.choose h_exists) hx) ab then
              if indicator U (fiberMember hm F (Classical.choose h_exists) hx) ≠
                  indicator U (step (fiberMember hm F (Classical.choose h_exists) hx) ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
            else 0) := lhs_val
      _ = (∑ ab, if projectsToFiber F (fiberMember hm F (Classical.choose h_exists) (mem_fiberChoices.mp hx_in)) ab then
              if indicator U (fiberMember hm F (Classical.choose h_exists) (mem_fiberChoices.mp hx_in)) ≠
                  indicator U (step (fiberMember hm F (Classical.choose h_exists) (mem_fiberChoices.mp hx_in)) ab.1.1 ab.1.2 ab.2) then (1:ℝ) else 0
            else 0) := by rfl

set_option maxHeartbeats 400000 in
open Classical in
/-- The reindexing `lhs_reindex_by_fiberChoices`, proved by splitting into the cases `m < n`,
`m = n` and `m = n + 1`. -/
lemma lhs_reindex_by_fiberChoices' (hm : 0 < m) (U : Finset (Slice n m)) (F : Slice n (m - 1)) :
    (∑ S : Slice n m,
      if (∃ ab : {ab // ab ∈ transitions S}, projectsToFiber F S ab) then
        (∑ ab : {ab // ab ∈ transitions S},
          if projectsToFiber F S ab then
            (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
          else 0)
      else 0) =
    (∑ x : {x // x ∈ fiberChoices F},
      let hx : x.1 ∉ (F : Finset _) := by
        have := x.2
        simp only [mem_fiberChoices] at this
        exact this
      ∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 hx)},
        if projectsToFiber F (fiberMember hm F x.1 hx) ab then
          (if indicator U (fiberMember hm F x.1 hx) ≠
              indicator U (step (fiberMember hm F x.1 hx) ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
        else 0) := by
  by_cases hrn : m < n
  · exact lhs_reindex_by_fiberChoices hm U F
  · have h_card : (F : Finset (Fin n)).card = m - 1 := F.2
    have h_F_le : m - 1 ≤ n := by
      calc m - 1 = (F : Finset (Fin n)).card := h_card.symm
        _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card (Fin n) := by rfl
        _ = n := by simp [Fintype.card_fin]
    have hr_eq : m = m - 1 + 1 := (Nat.sub_add_cancel hm).symm
    have hr_le_n_succ : m ≤ n + 1 := by
      calc m = m - 1 + 1 := hr_eq
        _ ≤ n + 1 := Nat.add_le_add_right h_F_le 1
    have h_n_le_r : n ≤ m := Nat.le_of_not_lt hrn
    cases Nat.lt_or_eq_of_le h_n_le_r with
    | inl h =>
      have hrn_eq : m = n + 1 := Nat.le_antisymm hr_le_n_succ (Nat.succ_le_of_lt h)
      rw [lhs_zero_of_card_succ hrn_eq U F, rhs_zero_of_card_succ hm hrn_eq U F]
    | inr h =>
      have hrn_eq : m = n := h.symm
      rw [lhs_zero_of_card_eq hrn_eq U F, rhs_zero_of_card_eq hm hrn_eq U F]

/-! ## Main theorem -/

open Classical in
/-- **Fiber-localized edge counting.** The number of pairs (slice `S`, transition of `S`) that
project to the fiber `F` and cross the boundary of `U` equals the number of ordered pairs
`(x, y)` of distinct fiber choices of `F` such that exactly one of `F ∪ {x}`, `F ∪ {y}` lies in
`U`.

This converts the global edge sum (over all slices and transitions) into a fiber-local form that
depends only on the restriction of `U` to the fiber. -/
lemma fiber_contribution_eq (hm : 0 < m) (U : Finset (Slice n m)) (F : Slice n (m - 1)) :
    (∑ S : Slice n m, ∑ ab : {ab // ab ∈ transitions S},
      if projectsToFiber F S ab then
        (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
      else 0) =
    (∑ x ∈ fiberChoices F, ∑ y ∈ (fiberChoices F).erase x,
      if ((∃ (hz : x ∉ (F : Finset _)), fiberMember hm F x hz ∈ U) ≠
          (∃ (hz : y ∉ (F : Finset _)), fiberMember hm F y hz ∈ U))
      then (1 : ℝ) else 0) := by
  -- Drop the slices with no transition projecting to `F`.
  have lhs_sparse : (∑ S : Slice n m, ∑ ab : {ab // ab ∈ transitions S},
        if projectsToFiber F S ab then
          (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
        else 0) =
      (∑ S : Slice n m,
        if (∃ ab : {ab // ab ∈ transitions S}, projectsToFiber F S ab) then
          (∑ ab : {ab // ab ∈ transitions S},
            if projectsToFiber F S ab then
              (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
            else 0)
        else 0) := by
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : ∃ ab : {ab // ab ∈ transitions S}, projectsToFiber F S ab
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro ab _
      simp only [show ¬projectsToFiber F S ab from fun hab => h ⟨ab, hab⟩, ↓reduceIte]

  -- Reindex by fiber choices.
  have lhs_by_x := lhs_reindex_by_fiberChoices' hm U F

  calc (∑ S : Slice n m, ∑ ab : {ab // ab ∈ transitions S},
            if projectsToFiber F S ab then
              (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
            else 0)
      = (∑ S : Slice n m,
            if (∃ ab : {ab // ab ∈ transitions S}, projectsToFiber F S ab) then
              (∑ ab : {ab // ab ∈ transitions S},
                if projectsToFiber F S ab then
                  (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
                else 0)
            else 0) := lhs_sparse
    _ = (∑ x : {x // x ∈ fiberChoices F},
            let hx : x.1 ∉ (F : Finset _) := mem_fiberChoices.mp x.2
            ∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 hx)},
              if projectsToFiber F (fiberMember hm F x.1 hx) ab then
                (if indicator U (fiberMember hm F x.1 hx) ≠
                    indicator U (step (fiberMember hm F x.1 hx) ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
              else 0) := lhs_by_x
    _ = (∑ x : {x // x ∈ fiberChoices F},
            let hx : x.1 ∉ (F : Finset _) := mem_fiberChoices.mp x.2
            ∑ ab : {ab // ab ∈ transitions (fiberMember hm F x.1 hx)},
              if ab.1.1 = x.1 then
                (if indicator U (fiberMember hm F x.1 hx) ≠
                    indicator U (step (fiberMember hm F x.1 hx) ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
              else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          refine Finset.sum_congr rfl fun ab _ => ?_
          rw [transition_projects_iff hm F x.1 _]
          congr
    _ = (∑ x : {x // x ∈ fiberChoices F},
            let hx : x.1 ∉ (F : Finset _) := mem_fiberChoices.mp x.2
            ∑ y : {y // y ∈ (fiberChoices F).erase x.1},
              let hy : y.1 ∉ (F : Finset _) := by
                have := y.2
                simp only [Finset.mem_erase, fiberChoices, Finset.mem_filter, Finset.mem_univ, true_and] at this
                exact this.2
              if indicator U (fiberMember hm F x.1 hx) ≠
                 indicator U (fiberMember hm F y.1 hy) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          convert transitions_sum_eq_pairs hm U F x.1 _ using 3
    _ = (∑ x : {x // x ∈ fiberChoices F},
            let hx : x.1 ∉ (F : Finset _) := mem_fiberChoices.mp x.2
            let inFiberU (z : Fin n) := ∃ (hz : z ∉ (F : Finset _)), fiberMember hm F z hz ∈ U
            ∑ y ∈ (fiberChoices F).erase x.1,
              if inFiberU x.1 ≠ inFiberU y then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact indicator_sum_eq_inFiberU hm U F x.1 _
    _ = (let inFiberU (z : Fin n) := ∃ (hz : z ∉ (F : Finset _)), fiberMember hm F z hz ∈ U
         ∑ x ∈ fiberChoices F, ∑ y ∈ (fiberChoices F).erase x,
          if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0) := by
          rw [← @Finset.sum_attach (Fin n) ℝ _ (fiberChoices F)]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp only []
    _ = (∑ x ∈ fiberChoices F, ∑ y ∈ (fiberChoices F).erase x,
          if ((∃ (hz : x ∉ (F : Finset _)), fiberMember hm F x hz ∈ U) ≠
              (∃ (hz : y ∉ (F : Finset _)), fiberMember hm F y hz ∈ U))
          then (1 : ℝ) else 0) := by rfl
end Slice
