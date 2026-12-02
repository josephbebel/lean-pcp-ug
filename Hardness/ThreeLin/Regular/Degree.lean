import Hardness.ThreeLin.Regular.Construction

/-!
# Every variable of the regularized instance lies in exactly five equations

This file proves `deg_eq_five`: in the regularized instance `eqn E J` of
`Hardness.ThreeLin.Regular.Construction`, every variable occurs in exactly five equations. The
count is done separately for the three kinds of variables:

* a cloud variable `zv o a` lies in one equation of each equality core it is an endpoint of (two
  cycle cores for `a = 0`; two cycle cores and two expander cores otherwise), in one equation of
  each pad attached to it (two pads for `a = 0`, one otherwise), and, for `a = 0`, in the main
  equation (`deg_zv`);
* a private core variable lies in two equations of its core and one of each of its three pads
  (`deg_cv`);
* a private pad variable lies in five equations of its pad (`deg_pv`).
-/

namespace Hardness.ThreeLin.Regular



noncomputable section

open Classical

variable {E : ExpanderFamily} {J : RawThreeLin}

/-! ## Counting helpers -/

theorem card_filter_sum {α β : Type*} [Fintype α] [Fintype β] (P : α ⊕ β → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun a => P (.inl a)).card +
        (Finset.univ.filter fun b => P (.inr b)).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_sum_type]

theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (P : α × β → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ a, (Finset.univ.filter fun b => P (a, b)).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

theorem sum_ite_card {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (c : ℕ) :
    (∑ a, if P a then c else 0) = c * (Finset.univ.filter P).card := by
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-! ## Membership in the three kinds of equations -/

theorem mem_mainEq (w : RV E J) (k : Fin J.length) :
    w ∈ (mainEq E J k).vars ↔ w = zv (k, 0) 0 ∨ w = zv (k, 1) 0 ∨ w = zv (k, 2) 0 := by
  simp [mainEq, Tri.vars]

theorem mem_coreEq (w : RV E J) (g : CoreId E J) (i : Fin 4) :
    w ∈ ((coreEqs i).map (coreEmb E J g)).vars ↔
      ∃ u ∈ (coreEqs i).vars, coreEmb E J g u = w := by
  rw [Tri.vars_map, Finset.mem_image]

theorem mem_padEq (w : RV E J) (p : PadId E J) (i : Fin 22) :
    w ∈ ((padEqs i).map (padEmb E J p)).vars ↔
      ∃ u ∈ (padEqs i).vars, padEmb E J p u = w := by
  rw [Tri.vars_map, Finset.mem_image]

theorem xEnd_isLeft (g : CoreId E J) : ∃ o a, xEnd E J g = zv o a := by
  rcases g with ⟨o, a⟩ | ⟨o, j⟩ <;> exact ⟨_, _, rfl⟩

theorem yEnd_isLeft (g : CoreId E J) : ∃ o a, yEnd E J g = zv o a := by
  rcases g with ⟨o, a⟩ | ⟨o, j⟩ <;> exact ⟨_, _, rfl⟩

theorem padIface_not_pv (p p' : PadId E J) (k : Fin 13) : padIface E J p ≠ pv p' k := by
  rcases p with ⟨o, a⟩ | o | ⟨g, k', t⟩ <;> simp [padIface]

/-! ## Per-gadget counts -/

/-- In one core gadget, a cloud variable occurs once per matching endpoint. -/
theorem core_count_zv (o : Occ J) (a : Fin (E.degree + 1)) (g : CoreId E J) :
    (Finset.univ.filter fun i : Fin 4 => zv o a ∈ ((coreEqs i).map (coreEmb E J g)).vars).card =
      (if xEnd E J g = zv o a then 1 else 0) + (if yEnd E J g = zv o a then 1 else 0) := by
  have key : ∀ i : Fin 4, zv o a ∈ ((coreEqs i).map (coreEmb E J g)).vars ↔
      (i = 0 ∧ xEnd E J g = zv o a) ∨ (i = 1 ∧ yEnd E J g = zv o a) := by
    intro i
    rw [mem_coreEq]
    constructor
    · rintro ⟨u, hu, hw⟩
      rcases u with (_ | _) | k
      · exact Or.inl ⟨(core_x_mem i).1 hu, hw⟩
      · exact Or.inr ⟨(core_y_mem i).1 hu, hw⟩
      · simp [coreEmb] at hw
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨.inl false, by decide, h⟩
      · exact ⟨.inl true, by decide, h⟩
  simp only [key]
  by_cases hx : xEnd E J g = zv o a <;> by_cases hy : yEnd E J g = zv o a <;>
    simp [hx, hy] <;> decide

theorem core_count_cv (g0 : CoreId E J) (k : Fin 5) (g : CoreId E J) :
    (Finset.univ.filter fun i : Fin 4 => cv g0 k ∈ ((coreEqs i).map (coreEmb E J g)).vars).card =
      if g = g0 then 2 else 0 := by
  have key : ∀ i : Fin 4, cv g0 k ∈ ((coreEqs i).map (coreEmb E J g)).vars ↔
      g = g0 ∧ (.inr k : CoreLoc) ∈ (coreEqs i).vars := by
    intro i
    rw [mem_coreEq]
    constructor
    · rintro ⟨u, hu, hw⟩
      rcases u with (_ | _) | k'
      · obtain ⟨o, a, h⟩ := xEnd_isLeft (E := E) (J := J) g
        simp [coreEmb, h] at hw
      · obtain ⟨o, a, h⟩ := yEnd_isLeft (E := E) (J := J) g
        simp [coreEmb, h] at hw
      · simp only [coreEmb, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        exact ⟨rfl, hu⟩
    · rintro ⟨rfl, h⟩
      exact ⟨.inr k, h, rfl⟩
  simp only [key]
  by_cases hg : g = g0
  · simp [hg, core_deg_aux]
  · simp [hg]

theorem core_count_pv (p0 : PadId E J) (k : Fin 13) (g : CoreId E J) :
    (Finset.univ.filter fun i : Fin 4 => pv p0 k ∈ ((coreEqs i).map (coreEmb E J g)).vars).card =
      0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ h
  rw [mem_coreEq] at h
  obtain ⟨u, -, hw⟩ := h
  rcases u with (_ | _) | k'
  · obtain ⟨o, a, h⟩ := xEnd_isLeft (E := E) (J := J) g
    simp [coreEmb, h] at hw
  · obtain ⟨o, a, h⟩ := yEnd_isLeft (E := E) (J := J) g
    simp [coreEmb, h] at hw
  · simp [coreEmb] at hw

theorem pad_count_iface (w : RV E J) (hw : ∀ p k, w ≠ pv p k) (p : PadId E J) :
    (Finset.univ.filter fun i : Fin 22 => w ∈ ((padEqs i).map (padEmb E J p)).vars).card =
      if padIface E J p = w then 1 else 0 := by
  have key : ∀ i : Fin 22, w ∈ ((padEqs i).map (padEmb E J p)).vars ↔
      padIface E J p = w ∧ (none : PadLoc) ∈ (padEqs i).vars := by
    intro i
    rw [mem_padEq]
    constructor
    · rintro ⟨u, hu, hwu⟩
      rcases u with _ | k
      · exact ⟨hwu, hu⟩
      · exact absurd hwu.symm (hw p k)
    · rintro ⟨h, hn⟩
      exact ⟨none, hn, h⟩
  simp only [key]
  by_cases h : padIface E J p = w
  · simp [h, pad_deg_none]
  · simp [h]

theorem pad_count_pv (p0 : PadId E J) (k : Fin 13) (p : PadId E J) :
    (Finset.univ.filter fun i : Fin 22 => pv p0 k ∈ ((padEqs i).map (padEmb E J p)).vars).card =
      if p = p0 then 5 else 0 := by
  have key : ∀ i : Fin 22, pv p0 k ∈ ((padEqs i).map (padEmb E J p)).vars ↔
      p = p0 ∧ (some k : PadLoc) ∈ (padEqs i).vars := by
    intro i
    rw [mem_padEq]
    constructor
    · rintro ⟨u, hu, hwu⟩
      rcases u with _ | k'
      · exact absurd hwu (padIface_not_pv p p0 k)
      · simp only [padEmb, Sum.inr.injEq, Prod.mk.injEq] at hwu
        obtain ⟨rfl, rfl⟩ := hwu
        exact ⟨rfl, hu⟩
    · rintro ⟨rfl, h⟩
      exact ⟨some k, h, rfl⟩
  simp only [key]
  by_cases h : p = p0
  · simp [h, pad_deg_some]
  · simp [h]

/-! ## Endpoint and attachment counts -/

theorem count_xEnd (o : Occ J) (a : Fin (E.degree + 1)) :
    (Finset.univ.filter fun g : CoreId E J => xEnd E J g = zv o a).card =
      1 + (if a = 0 then 0 else 1) := by
  rw [card_filter_sum]
  congr 1
  · rw [Finset.card_eq_one]
    refine ⟨(o, a), ?_⟩
    ext ⟨o', a'⟩
    simp [xEnd, Prod.ext_iff]
  · by_cases ha : a = 0
    · subst ha
      rw [if_pos rfl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨o', j⟩ _ h
      simp only [xEnd, Sum.inl.injEq, Prod.mk.injEq] at h
      exact Fin.succ_ne_zero _ h.2
    · rw [if_neg ha, Finset.card_eq_one]
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 ha
      refine ⟨(o, j), ?_⟩
      ext ⟨o', j'⟩
      simp [xEnd, Prod.ext_iff]

theorem count_yEnd (o : Occ J) (a : Fin (E.degree + 1)) :
    (Finset.univ.filter fun g : CoreId E J => yEnd E J g = zv o a).card =
      1 + (if a = 0 then 0 else 1) := by
  rw [card_filter_sum]
  congr 1
  · rw [Finset.card_eq_one]
    refine ⟨(o, a - 1), ?_⟩
    ext ⟨o', a'⟩
    simp only [yEnd, Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq,
      Prod.mk.injEq, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, by rw [← h]; simp⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩
  · by_cases ha : a = 0
    · subst ha
      rw [if_pos rfl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨o', j⟩ _ h
      simp only [yEnd, Sum.inl.injEq, Prod.mk.injEq] at h
      exact Fin.succ_ne_zero _ h.2
    · rw [if_neg ha, Finset.card_eq_one]
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 ha
      refine ⟨rotOcc E J (o, j), ?_⟩
      ext δ
      simp only [yEnd, Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq,
        Prod.mk.injEq, Finset.mem_singleton, Fin.succ_inj]
      constructor
      · rintro ⟨h1, h2⟩
        have : rotOcc E J δ = (o, j) := Prod.ext h1 h2
        rw [← this, rotOcc_involutive]
      · rintro rfl
        rw [rotOcc_involutive]
        exact ⟨rfl, rfl⟩

theorem count_padIface_zv (o : Occ J) (a : Fin (E.degree + 1)) :
    (Finset.univ.filter fun p : PadId E J => padIface E J p = zv o a).card =
      1 + (if a = 0 then 1 else 0) := by
  rw [card_filter_sum, card_filter_sum]
  have h3 : (Finset.univ.filter fun b : CoreId E J × Fin 5 × Fin 3 =>
      padIface E J (.inr (.inr b)) = zv o a).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨g, k, t⟩ _ h
    simp [padIface] at h
  rw [h3, add_zero]
  congr 1
  · rw [Finset.card_eq_one]
    refine ⟨(o, a), ?_⟩
    ext ⟨o', a'⟩
    simp [padIface, Prod.ext_iff]
  · by_cases ha : a = 0
    · subst ha
      rw [if_pos rfl, Finset.card_eq_one]
      refine ⟨o, ?_⟩
      ext o'
      simp [padIface]
    · rw [if_neg ha, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro o' _ h
      simp only [padIface, Sum.inl.injEq, Prod.mk.injEq] at h
      exact ha h.2.symm

theorem count_padIface_cv (g : CoreId E J) (k : Fin 5) :
    (Finset.univ.filter fun p : PadId E J => padIface E J p = cv g k).card = 3 := by
  rw [card_filter_sum, card_filter_sum]
  have h1 : (Finset.univ.filter fun b : Occ J × Fin (E.degree + 1) =>
      padIface E J (.inl b) = cv g k).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨o, a⟩ _ h; simp [padIface] at h
  have h2 : (Finset.univ.filter fun b : Occ J =>
      padIface E J (.inr (.inl b)) = cv g k).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro o _ h; simp [padIface] at h
  rw [h1, h2]
  have hiff : ∀ b : CoreId E J × Fin 5 × Fin 3,
      padIface E J (.inr (.inr b)) = cv g k ↔ b.1 = g ∧ b.2.1 = k := by
    rintro ⟨g', k', t⟩
    show cv g' k' = cv g k ↔ _
    simp
  rw [Finset.filter_congr (fun b _ => hiff b)]
  have : (Finset.univ.filter fun b : CoreId E J × Fin 5 × Fin 3 => b.1 = g ∧ b.2.1 = k) =
      (Finset.univ : Finset (Fin 3)).map ⟨fun t => (g, k, t), fun t t' h => by simpa using h⟩ := by
    ext ⟨g', k', t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t', h⟩
      cases h
      exact ⟨rfl, rfl⟩
  rw [this, Finset.card_map]
  simp

/-! ## The degree -/

/-- Number of equations containing `w`. -/
def deg (w : RV E J) : ℕ := (Finset.univ.filter fun e : REq E J => w ∈ (eqn E J e).vars).card

/-- The degree of `w`, split into main, core and pad equations. -/
theorem deg_split (w : RV E J) :
    deg w = (Finset.univ.filter fun k => w ∈ (mainEq E J k).vars).card +
      (∑ g : CoreId E J,
        (Finset.univ.filter fun i : Fin 4 => w ∈ ((coreEqs i).map (coreEmb E J g)).vars).card) +
      (∑ p : PadId E J,
        (Finset.univ.filter fun i : Fin 22 => w ∈ ((padEqs i).map (padEmb E J p)).vars).card) := by
  unfold deg
  rw [card_filter_sum, card_filter_sum, card_filter_prod, card_filter_prod, add_assoc]
  rfl

theorem deg_zv (o : Occ J) (a : Fin (E.degree + 1)) : deg (zv o a) = 5 := by
  rw [deg_split]
  have hmain : (Finset.univ.filter fun k => zv o a ∈ (mainEq E J k).vars).card =
      if a = 0 then 1 else 0 := by
    split_ifs with ha
    · subst ha
      rw [Finset.card_eq_one]
      refine ⟨o.1, ?_⟩
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_mainEq, Finset.mem_singleton]
      constructor
      · rintro (h | h | h) <;> simp [Prod.ext_iff] at h <;> exact h.1.symm
      · rintro rfl
        obtain ⟨k, p⟩ := o
        fin_cases p <;> simp
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ h
      rw [mem_mainEq] at h
      rcases h with h | h | h <;> simp [Prod.ext_iff] at h <;> exact ha h.2
  have hcore : (∑ g : CoreId E J,
      (Finset.univ.filter fun i : Fin 4 => zv o a ∈ ((coreEqs i).map (coreEmb E J g)).vars).card) =
      2 + 2 * (if a = 0 then 0 else 1) := by
    simp only [core_count_zv, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    rw [count_xEnd, count_yEnd]
    ring
  have hpad : (∑ p : PadId E J,
      (Finset.univ.filter fun i : Fin 22 => zv o a ∈ ((padEqs i).map (padEmb E J p)).vars).card) =
      1 + (if a = 0 then 1 else 0) := by
    simp only [pad_count_iface (zv o a) (fun p k h => by simp at h), Finset.sum_boole, Nat.cast_id]
    exact count_padIface_zv o a
  rw [hmain, hcore, hpad]
  split_ifs <;> rfl

theorem deg_cv (g : CoreId E J) (k : Fin 5) : deg (cv g k) = 5 := by
  rw [deg_split]
  have hmain : (Finset.univ.filter fun k' => cv g k ∈ (mainEq E J k').vars).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k' _ h
    rw [mem_mainEq] at h
    rcases h with h | h | h <;> simp at h
  rw [hmain]
  simp only [core_count_cv, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    pad_count_iface (cv g k) (fun p k' h => by simp at h), Finset.sum_boole, Nat.cast_id,
    count_padIface_cv]

theorem deg_pv (p : PadId E J) (k : Fin 13) : deg (pv p k) = 5 := by
  rw [deg_split]
  have hmain : (Finset.univ.filter fun k' => pv p k ∈ (mainEq E J k').vars).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k' _ h
    rw [mem_mainEq] at h
    rcases h with h | h | h <;> simp at h
  rw [hmain]
  simp only [core_count_pv, Finset.sum_const_zero, pad_count_pv, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  all_goals rfl

/-- Every variable of the regularized instance lies in exactly five equations. -/
theorem deg_eq_five (w : RV E J) : deg w = 5 := by
  rcases w with ⟨o, a⟩ | ⟨g, k⟩ | ⟨p, k⟩
  · exact deg_zv o a
  · exact deg_cv g k
  · exact deg_pv p k

end

end Hardness.ThreeLin.Regular
