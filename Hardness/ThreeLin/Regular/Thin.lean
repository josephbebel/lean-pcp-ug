import Hardness.ThreeLin.Regular.Degree

/-!
# Three distinct variables per equation, and pairwise thinness

Two properties of the regularized instance `eqn E J`: every equation has three distinct variables
(`distinct`, `card_vars`), and two distinct equations share at most one variable (`thin`). Both
reduce to the corresponding properties of the pad and the equality core
(`Hardness.ThreeLin.Regular.Gadget`): a variable shared by an equation of a gadget and an equation
outside it is the gadget's interface variable.
-/

namespace Hardness.ThreeLin.Regular



noncomputable section

open Classical

variable {E : ExpanderFamily} {J : RawThreeLin}

/-! ## Local facts -/

theorem core_aux_common (i j : Fin 4) (h : i ≠ j) (k k' : Fin 5)
    (hk : (.inr k : CoreLoc) ∈ (coreEqs i).vars) (hk' : (.inr k : CoreLoc) ∈ (coreEqs j).vars)
    (hl : (.inr k' : CoreLoc) ∈ (coreEqs i).vars) (hl' : (.inr k' : CoreLoc) ∈ (coreEqs j).vars) :
    k = k' := by
  revert i j k k'; decide

theorem core_aux_not_01 (k : Fin 5) :
    ¬ ((.inr k : CoreLoc) ∈ (coreEqs 0).vars ∧ (.inr k : CoreLoc) ∈ (coreEqs 1).vars) := by
  revert k; decide

theorem pad_common (i j : Fin 22) (h : i ≠ j) (u u' : PadLoc)
    (hu : u ∈ (padEqs i).vars) (hu' : u ∈ (padEqs j).vars)
    (hv : u' ∈ (padEqs i).vars) (hv' : u' ∈ (padEqs j).vars) : u = u' :=
  Finset.card_le_one.1 (pad_thin i j h) u (Finset.mem_inter.2 ⟨hu, hu'⟩) u'
    (Finset.mem_inter.2 ⟨hv, hv'⟩)

/-! ## Membership characterizations -/

theorem mem_core_iff (w : RV E J) (g : CoreId E J) (i : Fin 4) :
    w ∈ ((coreEqs i).map (coreEmb E J g)).vars ↔
      (i = 0 ∧ w = xEnd E J g) ∨ (i = 1 ∧ w = yEnd E J g) ∨
        ∃ k, (.inr k : CoreLoc) ∈ (coreEqs i).vars ∧ w = cv g k := by
  rw [mem_coreEq]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases u with (_ | _) | k
    · exact Or.inl ⟨(core_x_mem i).1 hu, rfl⟩
    · exact Or.inr (Or.inl ⟨(core_y_mem i).1 hu, rfl⟩)
    · exact Or.inr (Or.inr ⟨k, hu, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨.inl false, by decide, rfl⟩
    · exact ⟨.inl true, by decide, rfl⟩
    · exact ⟨.inr k, hk, rfl⟩

theorem mem_pad_iff (w : RV E J) (p : PadId E J) (i : Fin 22) :
    w ∈ ((padEqs i).map (padEmb E J p)).vars ↔
      ((none : PadLoc) ∈ (padEqs i).vars ∧ w = padIface E J p) ∨
        ∃ k, (some k : PadLoc) ∈ (padEqs i).vars ∧ w = pv p k := by
  rw [mem_padEq]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases u with _ | k
    · exact Or.inl ⟨hu, rfl⟩
    · exact Or.inr ⟨k, hu, rfl⟩
  · rintro (⟨hn, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨none, hn, rfl⟩
    · exact ⟨some k, hk, rfl⟩

theorem xEnd_ne_cv (g g' : CoreId E J) (k : Fin 5) : xEnd E J g ≠ cv g' k := by
  obtain ⟨o, a, h⟩ := xEnd_isLeft (E := E) (J := J) g; rw [h]; simp

theorem yEnd_ne_cv (g g' : CoreId E J) (k : Fin 5) : yEnd E J g ≠ cv g' k := by
  obtain ⟨o, a, h⟩ := yEnd_isLeft (E := E) (J := J) g; rw [h]; simp

theorem xEnd_ne_pv (g : CoreId E J) (p : PadId E J) (k : Fin 13) : xEnd E J g ≠ pv p k := by
  obtain ⟨o, a, h⟩ := xEnd_isLeft (E := E) (J := J) g; rw [h]; simp

theorem yEnd_ne_pv (g : CoreId E J) (p : PadId E J) (k : Fin 13) : yEnd E J g ≠ pv p k := by
  obtain ⟨o, a, h⟩ := yEnd_isLeft (E := E) (J := J) g; rw [h]; simp

/-- A variable of a core equation is not a private pad variable. -/
theorem not_pv_of_mem_core {w : RV E J} {g : CoreId E J} {i : Fin 4}
    (h : w ∈ ((coreEqs i).map (coreEmb E J g)).vars) (p : PadId E J) (k : Fin 13) :
    w ≠ pv p k := by
  rw [mem_core_iff] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨k', -, rfl⟩
  · exact xEnd_ne_pv g p k
  · exact yEnd_ne_pv g p k
  · simp

theorem not_pv_of_mem_main {w : RV E J} {k : Fin J.length} (h : w ∈ (mainEq E J k).vars)
    (p : PadId E J) (k' : Fin 13) : w ≠ pv p k' := by
  rw [mem_mainEq] at h
  rcases h with rfl | rfl | rfl <;> simp

theorem isZ_of_mem_main {w : RV E J} {k : Fin J.length} (h : w ∈ (mainEq E J k).vars) :
    ∃ p, w = zv (k, p) 0 := by
  rw [mem_mainEq] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-! ## Two distinct equations share at most one variable -/

/-- A variable of an equation of pad `p` that is not a private variable of `p` is the pad's
interface variable. -/
theorem pad_shared_iface {w : RV E J} {p : PadId E J} {i : Fin 22}
    (h : w ∈ ((padEqs i).map (padEmb E J p)).vars) (hnot : ∀ k, w ≠ pv p k) :
    w = padIface E J p := by
  rw [mem_pad_iff] at h
  rcases h with ⟨-, h⟩ | ⟨k, -, rfl⟩
  · exact h
  · exact absurd rfl (hnot k)

/-- A variable of equation `i` of core `g` that is not a private variable of `g` is an endpoint:
`x` with `i = 0`, or `y` with `i = 1`. -/
theorem core_shared_end {w : RV E J} {g : CoreId E J} {i : Fin 4}
    (h : w ∈ ((coreEqs i).map (coreEmb E J g)).vars) (hnot : ∀ k, w ≠ cv g k) :
    (i = 0 ∧ w = xEnd E J g) ∨ (i = 1 ∧ w = yEnd E J g) := by
  rw [mem_core_iff] at h
  rcases h with h | h | ⟨k, -, rfl⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd rfl (hnot k)

theorem eq_of_two_core_ends {w₁ w₂ : RV E J} {g : CoreId E J} {i : Fin 4}
    (h₁ : (i = 0 ∧ w₁ = xEnd E J g) ∨ (i = 1 ∧ w₁ = yEnd E J g))
    (h₂ : (i = 0 ∧ w₂ = xEnd E J g) ∨ (i = 1 ∧ w₂ = yEnd E J g)) : w₁ = w₂ := by
  rcases h₁ with ⟨hi, rfl⟩ | ⟨hi, rfl⟩ <;> rcases h₂ with ⟨hi', rfl⟩ | ⟨hi', rfl⟩
  · rfl
  · exact absurd (hi.symm.trans hi') (by decide)
  · exact absurd (hi.symm.trans hi') (by decide)
  · rfl

theorem common_eq (e e' : REq E J) (hne : e ≠ e') (w₁ w₂ : RV E J)
    (h₁ : w₁ ∈ (eqn E J e).vars) (h₁' : w₁ ∈ (eqn E J e').vars)
    (h₂ : w₂ ∈ (eqn E J e).vars) (h₂' : w₂ ∈ (eqn E J e').vars) : w₁ = w₂ := by
  -- the case where one of the two equations is a pad equation
  have padCase : ∀ (p : PadId E J) (i : Fin 22) (f : REq E J),
      (.inr (.inr (p, i)) : REq E J) ≠ f →
      w₁ ∈ (eqn E J (.inr (.inr (p, i)))).vars → w₁ ∈ (eqn E J f).vars →
      w₂ ∈ (eqn E J (.inr (.inr (p, i)))).vars → w₂ ∈ (eqn E J f).vars → w₁ = w₂ := by
    intro p i f hpf a1 a1' a2 a2'
    simp only [eqn] at a1 a2
    rcases f with k | ⟨g, j⟩ | ⟨p', j⟩
    · simp only [eqn] at a1' a2'
      rw [pad_shared_iface a1 (not_pv_of_mem_main a1' p),
        pad_shared_iface a2 (not_pv_of_mem_main a2' p)]
    · simp only [eqn] at a1' a2'
      rw [pad_shared_iface a1 (not_pv_of_mem_core a1' p),
        pad_shared_iface a2 (not_pv_of_mem_core a2' p)]
    · simp only [eqn] at a1' a2'
      by_cases hp : p = p'
      · subst hp
        have hij : i ≠ j := fun h => hpf (by rw [h])
        rw [mem_pad_iff] at a1 a1' a2 a2'
        -- both sides are images of local variables under the injective `padEmb p`
        have loc : ∀ w, ((none : PadLoc) ∈ (padEqs i).vars ∧ w = padIface E J p) ∨
            (∃ k, (some k : PadLoc) ∈ (padEqs i).vars ∧ w = pv p k) →
            ((none : PadLoc) ∈ (padEqs j).vars ∧ w = padIface E J p) ∨
            (∃ k, (some k : PadLoc) ∈ (padEqs j).vars ∧ w = pv p k) →
            ∃ u, u ∈ (padEqs i).vars ∧ u ∈ (padEqs j).vars ∧ padEmb E J p u = w := by
          intro w hi hj
          rcases hi with ⟨hn, rfl⟩ | ⟨k, hk, rfl⟩ <;> rcases hj with ⟨hn', h'⟩ | ⟨k', hk', h'⟩
          · exact ⟨none, hn, hn', rfl⟩
          · exact absurd h' (padIface_not_pv p p k')
          · exact absurd h'.symm (padIface_not_pv p p k)
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
            obtain ⟨-, rfl⟩ := h'
            exact ⟨some k, hk, hk', rfl⟩
        obtain ⟨u, hu, hu', rfl⟩ := loc w₁ a1 a1'
        obtain ⟨u', hv, hv', rfl⟩ := loc w₂ a2 a2'
        rw [pad_common i j hij u u' hu hu' hv hv']
      · have n1 : ∀ k, w₁ ≠ pv p' k := by
          intro k h; subst h
          rw [mem_pad_iff] at a1
          rcases a1 with ⟨-, h⟩ | ⟨k', -, h⟩
          · exact padIface_not_pv p p' k h.symm
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact hp h.1.symm
        have n2 : ∀ k, w₂ ≠ pv p' k := by
          intro k h; subst h
          rw [mem_pad_iff] at a2
          rcases a2 with ⟨-, h⟩ | ⟨k', -, h⟩
          · exact padIface_not_pv p p' k h.symm
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact hp h.1.symm
        rw [pad_shared_iface a1' n1, pad_shared_iface a2' n2]
  rcases e with k | ⟨g, i⟩ | ⟨p, i⟩
  · rcases e' with k' | ⟨g', i'⟩ | ⟨p', i'⟩
    · -- two main equations
      exfalso
      simp only [eqn] at h₁ h₁'
      obtain ⟨q, rfl⟩ := isZ_of_mem_main h₁
      obtain ⟨q', h⟩ := isZ_of_mem_main h₁'
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact hne (by rw [h.1.1])
    · -- main vs core
      simp only [eqn] at h₁ h₁' h₂ h₂'
      have c1 : ∀ k, w₁ ≠ cv g' k := by
        intro k h; obtain ⟨q, rfl⟩ := isZ_of_mem_main h₁; simp at h
      have c2 : ∀ k, w₂ ≠ cv g' k := by
        intro k h; obtain ⟨q, rfl⟩ := isZ_of_mem_main h₂; simp at h
      exact eq_of_two_core_ends (core_shared_end h₁' c1) (core_shared_end h₂' c2)
    · exact (padCase p' i' _ (Ne.symm hne) h₁' h₁ h₂' h₂)
  · rcases e' with k' | ⟨g', i'⟩ | ⟨p', i'⟩
    · simp only [eqn] at h₁ h₁' h₂ h₂'
      have c1 : ∀ k, w₁ ≠ cv g k := by
        intro k h; obtain ⟨q, rfl⟩ := isZ_of_mem_main h₁'; simp at h
      have c2 : ∀ k, w₂ ≠ cv g k := by
        intro k h; obtain ⟨q, rfl⟩ := isZ_of_mem_main h₂'; simp at h
      exact eq_of_two_core_ends (core_shared_end h₁ c1) (core_shared_end h₂ c2)
    · simp only [eqn] at h₁ h₁' h₂ h₂'
      by_cases hg : g = g'
      · subst hg
        have hii : i ≠ i' := fun h => hne (by rw [h])
        rw [mem_core_iff] at h₁ h₁' h₂ h₂'
        -- classify each shared variable
        have cls : ∀ w, ((i = 0 ∧ w = xEnd E J g) ∨ (i = 1 ∧ w = yEnd E J g) ∨
              ∃ k, (.inr k : CoreLoc) ∈ (coreEqs i).vars ∧ w = cv g k) →
            ((i' = 0 ∧ w = xEnd E J g) ∨ (i' = 1 ∧ w = yEnd E J g) ∨
              ∃ k, (.inr k : CoreLoc) ∈ (coreEqs i').vars ∧ w = cv g k) →
            ((i = 0 ∧ w = xEnd E J g) ∨ (i = 1 ∧ w = yEnd E J g)) ∨
              ∃ k, (.inr k : CoreLoc) ∈ (coreEqs i).vars ∧
                (.inr k : CoreLoc) ∈ (coreEqs i').vars ∧ w = cv g k := by
          intro w hw hw'
          rcases hw with h | h | ⟨k, hk, rfl⟩
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · rcases hw' with ⟨-, h⟩ | ⟨-, h⟩ | ⟨k', hk', h⟩
            · exact absurd h.symm (xEnd_ne_cv g g k)
            · exact absurd h.symm (yEnd_ne_cv g g k)
            · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact Or.inr ⟨k, hk, hk', rfl⟩
        rcases cls w₁ h₁ h₁' with e1 | ⟨k1, hk1, hk1', rfl⟩ <;>
          rcases cls w₂ h₂ h₂' with e2 | ⟨k2, hk2, hk2', rfl⟩
        · exact eq_of_two_core_ends e1 e2
        · -- `w₁` is an endpoint in both equations: then `{i, i'} = {0, 1}`
          exfalso
          rcases h₁' with ⟨hi', h⟩ | ⟨hi', h⟩ | ⟨k, -, h⟩
          · rcases e1 with ⟨hi, -⟩ | ⟨hi, -⟩
            · exact hii (hi.trans hi'.symm)
            · subst hi hi'; exact core_aux_not_01 k2 ⟨hk2', hk2⟩
          · rcases e1 with ⟨hi, -⟩ | ⟨hi, -⟩
            · subst hi hi'; exact core_aux_not_01 k2 ⟨hk2, hk2'⟩
            · exact hii (hi.trans hi'.symm)
          · rcases e1 with ⟨-, h'⟩ | ⟨-, h'⟩
            · exact xEnd_ne_cv g g k (h'.symm.trans h)
            · exact yEnd_ne_cv g g k (h'.symm.trans h)
        · exfalso
          rcases h₂' with ⟨hi', h⟩ | ⟨hi', h⟩ | ⟨k, -, h⟩
          · rcases e2 with ⟨hi, -⟩ | ⟨hi, -⟩
            · exact hii (hi.trans hi'.symm)
            · subst hi hi'; exact core_aux_not_01 k1 ⟨hk1', hk1⟩
          · rcases e2 with ⟨hi, -⟩ | ⟨hi, -⟩
            · subst hi hi'; exact core_aux_not_01 k1 ⟨hk1, hk1'⟩
            · exact hii (hi.trans hi'.symm)
          · rcases e2 with ⟨-, h'⟩ | ⟨-, h'⟩
            · exact xEnd_ne_cv g g k (h'.symm.trans h)
            · exact yEnd_ne_cv g g k (h'.symm.trans h)
        · rw [core_aux_common i i' hii k1 k2 hk1 hk1' hk2 hk2']
      · have c : ∀ w, w ∈ ((coreEqs i').map (coreEmb E J g')).vars → ∀ k, w ≠ cv g k := by
          intro w hw k h
          subst h
          rw [mem_core_iff] at hw
          rcases hw with ⟨-, h⟩ | ⟨-, h⟩ | ⟨k', -, h⟩
          · exact xEnd_ne_cv g' g k h.symm
          · exact yEnd_ne_cv g' g k h.symm
          · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h; exact hg h.1
        exact eq_of_two_core_ends (core_shared_end h₁ (c w₁ h₁')) (core_shared_end h₂ (c w₂ h₂'))
    · exact (padCase p' i' _ (Ne.symm hne) h₁' h₁ h₂' h₂)
  · exact padCase p i _ hne h₁ h₁' h₂ h₂'

/-- Two distinct equations of the regularized instance share at most one variable. -/
theorem thin (e e' : REq E J) (hne : e ≠ e') :
    ((eqn E J e).vars ∩ (eqn E J e').vars).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro w₁ h₁ w₂ h₂
  rw [Finset.mem_inter] at h₁ h₂
  exact common_eq e e' hne w₁ w₂ h₁.1 h₁.2 h₂.1 h₂.2

/-! ## Three distinct variables -/

theorem padEmb_injective (p : PadId E J) : Function.Injective (padEmb E J p) := by
  intro u u' h
  rcases u with _ | k <;> rcases u' with _ | k'
  · rfl
  · exact absurd h (padIface_not_pv p p k')
  · exact absurd h.symm (padIface_not_pv p p k)
  · simp only [padEmb, Sum.inr.injEq, Prod.mk.injEq] at h; rw [h.2]

theorem distinct (e : REq E J) :
    (eqn E J e).a ≠ (eqn E J e).b ∧ (eqn E J e).a ≠ (eqn E J e).c ∧
      (eqn E J e).b ≠ (eqn E J e).c := by
  rcases e with k | ⟨g, i⟩ | ⟨p, i⟩
  · simp [eqn, mainEq]
  · simp only [eqn, Tri.map]
    fin_cases i <;>
      simp [coreEqs, coreEmb, xEnd_ne_cv, yEnd_ne_cv, Ne.symm (xEnd_ne_cv _ _ _),
        Ne.symm (yEnd_ne_cv _ _ _)]
  · simp only [eqn, Tri.map]
    obtain ⟨h1, h2, h3⟩ := pad_distinct i
    exact ⟨fun h => h1 (padEmb_injective p h), fun h => h2 (padEmb_injective p h),
      fun h => h3 (padEmb_injective p h)⟩

/-- Every equation of the regularized instance has exactly three variables. -/
theorem card_vars (e : REq E J) : (eqn E J e).vars.card = 3 := by
  obtain ⟨h1, h2, h3⟩ := distinct e
  unfold Tri.vars
  rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]

end

end Hardness.ThreeLin.Regular
