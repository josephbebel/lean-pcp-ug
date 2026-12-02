import Slice.Basic
import Slice.Fiber.Count
import Slice.Walk
import Slice.Fiber.ProjectsTo
import Slice.Fiber.Contribution
import Slice.Fiber.BoundaryCount

/-!
# Edge sum of an indicator by fibers

`edgeSum_indicator_via_fibers`: the edge sum of the indicator `1_U` over the slice walk
decomposes as a sum over fiber bases `F` of `2 · s_F · (N - s_F)`, where `s_F = fiberCount U F`
and `N = n - m + 1`. Each transition `(S, a → b)` belongs to the unique fiber `S \ {a}`
(`fiber_contribution_eq` localizes the count to one fiber), and `fiber_boundary_count` counts the
boundary pairs inside one fiber.

`edgeSum_indicator` writes the edge sum of `1_U` as the number of boundary-crossing
transitions, and `boundaryEdge` records that a shift taking `S ∈ U` out of `U` crosses the
boundary.
-/

namespace Slice


variable [DecidableEq (Fin n)]
/-- The edge sum of the indicator `1_U` decomposes over fibers:
`edgeSum (indicator U) = ∑_F 2 · s_F · (N - s_F)`, where `s_F = fiberCount hm U F` and
`N = n - (m - 1)` is the fiber size. This is the identity behind the fiber formula for the energy
of `1_U`. -/
lemma edgeSum_indicator_via_fibers (hm : 0 < m) (U : Finset (Slice n m)) :
    edgeSum (indicator U)
      =
        ∑ F : Slice n (m - 1),
          (2 : ℝ) *
            (fiberCount hm U F : ℝ) *
            (((Fintype.card (Fin n) - (m - 1)) : ℝ) -
              (fiberCount hm U F : ℝ)) := by
  classical
  -- Each transition `(S, a → b)` projects to the unique fiber `S \ {a}`. Partition the sum by
  -- fiber, evaluate each fiber with `fiber_contribution_eq`, then count with
  -- `fiber_boundary_count`.

  unfold edgeSum

  simp only [indicator_sub_sq]



  -- A transition `(a, b)` of `S` lies in the fiber over `F = S \ {a}`: `a, b ∈ fiberChoices F`,
  -- `S = F ∪ {a}` and `step S a b = F ∪ {b}`.
  have fiber_of_transition : ∀ (S : Slice n m) (a b : Fin n) (hab : (a, b) ∈ transitions S),
      ∃ (F : Slice n (m - 1)),
        a ∈ fiberChoices F ∧
        b ∈ fiberChoices F ∧
        S.1 = insert a F.1 ∧
        (step S a b hab).1 = insert b F.1 := by
    intro S a b hab
    have ha_in : a ∈ (S : Finset _) := (mem_transitions.mp hab).1
    have hb_notin : b ∉ (S : Finset _) := (mem_transitions.mp hab).2

    -- `F = S \ {a}`
    let F_set := (S : Finset _).erase a
    have hF_card : F_set.card = m - 1 := by
      simp only [F_set]
      rw [Finset.card_erase_of_mem ha_in]
      have : S.1.card = m := S.property
      omega

    let F : Slice n (m - 1) := ⟨F_set, hF_card⟩

    use F
    constructor
    · simp [fiberChoices, F]
      exact Finset.notMem_erase a _
    constructor
    · simp [fiberChoices, F]
      intro h
      have : b ∈ (S : Finset _) := Finset.mem_of_mem_erase h
      exact hb_notin this
    constructor
    · simp [F]
      symm
      exact Finset.insert_erase ha_in
    · unfold step Slice.swap
      simp [F]
      rfl



  -- Stepping from `F ∪ {a}` via `(a, b)` gives `F ∪ {b}`.
  have step_fiber_eq : ∀ (F : Slice n (m - 1)) (a b : Fin n)
      (ha : a ∉ (F : Finset _)) (hb : b ∉ (F : Finset _)) (hab : a ≠ b),
      ∃ (hab_trans : (a, b) ∈ transitions (fiberMember hm F a ha)),
        step (fiberMember hm F a ha) a b hab_trans = fiberMember hm F b hb := by
    intro F a b ha hb hab
    have hab_trans : (a, b) ∈ transitions (fiberMember hm F a ha) := by
      simp only [mem_transitions, fiberMember]
      constructor
      · simp [Finset.mem_insert]
      · simp [Finset.mem_insert]
        constructor
        · exact fun heq => hab heq.symm
        · exact hb
    use hab_trans
    apply Subtype.ext
    unfold step Slice.swap fiberMember
    simp only []
    have key : (insert a F.1).erase a = F.1 := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · intro ⟨hne, hy⟩
        cases hy with
        | inl heq => exact absurd heq hne
        | inr hmem => exact hmem
      · intro hy
        refine ⟨?_, Or.inr hy⟩
        intro heq
        subst heq
        exact ha hy
    simp [key]

  -- For `a ≠ b` in `fiberChoices F`, the summand of the transition `(a, b)` of `F ∪ {a}`
  -- compares `F ∪ {a} ∈ U` with `F ∪ {b} ∈ U`.
  have summand_equiv : ∀ (F : Slice n (m - 1)) (a b : Fin n)
      (ha : a ∉ (F : Finset _)) (hb : b ∉ (F : Finset _)) (hab : a ≠ b),
      let S := fiberMember hm F a ha
      ∃ (hab_trans : (a, b) ∈ transitions S),
        (if indicator U S ≠ indicator U (step S a b hab_trans) then (1 : ℝ) else 0) =
        (if (fiberMember hm F a ha ∈ U) ≠ (fiberMember hm F b hb ∈ U) then (1 : ℝ) else 0) := by
    intro F a b ha hb hab
    classical
    obtain ⟨hab_trans, h_step⟩ := step_fiber_eq F a b ha hb hab
    use hab_trans
    simp only [h_step, indicator]
    by_cases ha_mem : fiberMember hm F a ha ∈ U <;> by_cases hb_mem : fiberMember hm F b hb ∈ U <;> simp [ha_mem, hb_mem]

  -- Membership `inFiberU x` does not depend on the proof of `x ∉ F`.
  have inFiberU_iff (F : Slice n (m - 1)) (x : Fin n) (hx : x ∈ fiberChoices F) :
    let inFiberU (z : Fin n) := ∃ (hz : z ∉ (F : Finset _)), fiberMember hm F z hz ∈ U
    have hx_notin : x ∉ (F : Finset _) := by simp [fiberChoices] at hx; exact hx
    inFiberU x ↔ fiberMember hm F x hx_notin ∈ U := by
      intro inFiberU hx_notin
      constructor
      · intro ⟨hz, hmem⟩
        convert hmem
      · intro hmem
        exact ⟨hx_notin, hmem⟩

  -- Unfold `inFiberU` on the right-hand side.
  have rhs_simplified : ∑ F : Slice n (m - 1),
      (let inFiberU (z : Fin n) := ∃ (hz : z ∉ (F : Finset _)), fiberMember hm F z hz ∈ U
       ∑ x ∈ fiberChoices F, ∑ y ∈ (fiberChoices F).erase x,
        if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0) =
    ∑ F : Slice n (m - 1), ∑ x ∈ fiberChoices F, ∑ y ∈ (fiberChoices F).erase x,
      (if (∃ (hx : x ∉ (F : Finset _)), fiberMember hm F x hx ∈ U) ≠
          (∃ (hy : y ∉ (F : Finset _)), fiberMember hm F y hy ∈ U)
       then (1 : ℝ) else 0) := by
    rfl

  -- A sum of `if p x then f else 0` over a type with exactly one `x` satisfying `p` is `f`.
  have sum_ite_unique : ∀ (α : Type) [Fintype α] (p : α → Prop) [DecidablePred p]
      (f : ℝ) (h : ∃! x : α, p x),
      (∑ x : α, if p x then f else 0) = f := by
    intro α _ p _ f ⟨x₀, hx₀, hunique⟩
    have key : ∀ x : α, (if p x then f else 0) = if x = x₀ then f else 0 := by
      intro x
      by_cases hx : p x
      · have heq : x = x₀ := hunique x hx
        rw [ite_eq_left hx, heq, ite_eq_left rfl]
      · by_cases heq : x = x₀
        · subst heq
          contradiction
        · rw [ite_eq_right hx, ite_eq_right heq]
    simp_rw [key]
    rw [Fintype.sum_ite_eq']

  -- Regroup the transition sum by fibers.
  have fiber_sum : ∑ S : Slice n m, ∑ ab ∈ (transitions S).attach,
      (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0) =
    ∑ F : Slice n (m - 1),
      (let inFiberU (z : Fin n) := ∃ (hz : z ∉ (F : Finset _)), fiberMember hm F z hz ∈ U
       ∑ x ∈ fiberChoices F, ∑ y ∈ (fiberChoices F).erase x,
        if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0) := by
    rw [← rhs_simplified]


    have lhs_eq : (∑ S : Slice n m, ∑ ab ∈ (transitions S).attach,
        (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)) =
      (∑ S : Slice n m, ∑ ab : {ab // ab ∈ transitions S},
        (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro S _
      rfl

    rw [lhs_eq, ← rhs_simplified]


    -- Within one fiber `F`, the sum is `fiber_contribution_eq`.
    have fiber_contribution : ∀ F : Slice n (m - 1),
        (∑ S : Slice n m, ∑ ab : {ab // ab ∈ transitions S},
          if projectsToFiber F S ab then
            (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
          else 0) =
        (let inFiberU (z : Fin n) := ∃ (hz : z ∉ (F : Finset _)), fiberMember hm F z hz ∈ U
         ∑ x ∈ fiberChoices F, ∑ y ∈ (fiberChoices F).erase x,
          if inFiberU x ≠ inFiberU y then (1 : ℝ) else 0) := by
      intro F
      exact fiber_contribution_eq hm U F

    -- Every transition `(S, ab)` projects to exactly one fiber.
    have projects_unique : ∀ (S : Slice n m) (ab : {ab // ab ∈ transitions S}),
        ∃! F : Slice n (m - 1), projectsToFiber F S ab := by
      intro S ab
      obtain ⟨F, ha_mem, hb_mem, hS_eq, _⟩ := fiber_of_transition S ab.1.1 ab.1.2 ab.2
      use F
      constructor
      · refine ⟨ab.1.1, (mem_transitions.mp ab.2).1, ?_, rfl⟩
        rw [hS_eq]
        have : ab.1.1 ∉ (F : Finset _) := by simp [fiberChoices] at ha_mem; exact ha_mem
        simp [this]
      · intro F' ⟨a', ha', hF'_eq, hab_eq⟩
        subst hab_eq
        apply Subtype.ext
        rw [← hF'_eq, hS_eq]
        have : ab.1.1 ∉ (F : Finset _) := by simp [fiberChoices] at ha_mem; exact ha_mem
        simp [this]

    -- Insert `∑_F [ab projects to F] = 1`, move the sum over `F` outside, and apply
    -- `fiber_contribution` in each fiber.

    have step1 : ∑ S : Slice n m, ∑ ab : {ab // ab ∈ transitions S},
        (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0) =
      ∑ S : Slice n m, ∑ ab : {ab // ab ∈ transitions S}, ∑ F : Slice n (m - 1),
        (if projectsToFiber F S ab then
           (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
         else 0) := by
      congr 1
      ext S
      congr 1
      ext ab
      exact (sum_ite_unique (Slice n (m-1)) (fun F => projectsToFiber F S ab) _ (projects_unique S ab)).symm

    have step2 : ∑ S : Slice n m, ∑ ab : {ab // ab ∈ transitions S}, ∑ F : Slice n (m - 1),
        (if projectsToFiber F S ab then
           (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
         else 0) =
      ∑ F : Slice n (m - 1), ∑ S : Slice n m, ∑ ab : {ab // ab ∈ transitions S},
        (if projectsToFiber F S ab then
           (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
         else 0) := by
      show ∑ S ∈ Finset.univ, ∑ ab ∈ Finset.univ, ∑ F ∈ Finset.univ, _ =
           ∑ F ∈ Finset.univ, ∑ S ∈ Finset.univ, ∑ ab ∈ Finset.univ, _
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      congr 1
      ext F
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]

    calc
      ∑ S : Slice n m, ∑ ab : {ab // ab ∈ transitions S},
        (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
      _ = ∑ S : Slice n m, ∑ ab : {ab // ab ∈ transitions S}, ∑ F : Slice n (m - 1),
            (if projectsToFiber F S ab then
               (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
             else 0) := step1
      _ = ∑ F : Slice n (m - 1), ∑ S : Slice n m, ∑ ab : {ab // ab ∈ transitions S},
            (if projectsToFiber F S ab then
               (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2) then (1 : ℝ) else 0)
             else 0) := step2
      _ = ∑ F : Slice n (m - 1), ∑ x ∈ fiberChoices F, ∑ y ∈ (fiberChoices F).erase x,
            (if (∃ (hx : x ∉ (F : Finset _)), fiberMember hm F x hx ∈ U) ≠
                (∃ (hy : y ∉ (F : Finset _)), fiberMember hm F y hy ∈ U)
             then (1 : ℝ) else 0) := by
        congr 1
        ext F
        exact fiber_contribution F

  rw [fiber_sum]

  -- Count each fiber with `fiber_boundary_count`.
  apply Finset.sum_congr rfl
  intro F _
  exact fiber_boundary_count hm U F

/-- The edge sum of `1_U` is the number of pairs (slice `S`, transition of `S`) whose two
endpoints are on different sides of `U`. -/
lemma edgeSum_indicator (U : Finset (Slice n m)) :
    edgeSum (indicator U) =
      ∑ S : Slice n m,
        ∑ ab ∈ (transitions S).attach,
          if indicator U S ≠
              indicator U
                (step S ab.1.1 ab.1.2 ab.2)
          then 1 else 0 := by
  classical
  unfold edgeSum
  refine Finset.sum_congr rfl ?_
  intro S hS
  refine Finset.sum_congr rfl ?_
  intro ab hab
  have hmem : (ab.1.1, ab.1.2) ∈ transitions S := by
    simp
  have := indicator_sub_sq U S
    (step S ab.1.1 ab.1.2 hmem)
  simpa using this

/-- If `S ∈ U` and its `(i, j)`-shift is not in `U`, the indicator of `U` differs at `S` and at the
shift. -/
lemma boundaryEdge (i j : Fin n) (hij : i < j)
    (U : Finset (Slice n m)) :
    ∀ S : Slice n m,
      (indicator U S = 1 →
        indicator U (Slice.shift i j hij S) = 0 →
        indicator U S ≠
          indicator U (Slice.shift i j hij S)) :=
  by
  classical
  intro S hS hshift
  have hvalS : indicator U S = 1 := hS
  have hvalShift : indicator U (Slice.shift i j hij S) = 0 := hshift
  simp [hvalS, hvalShift]
end Slice
