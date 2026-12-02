import Mathlib.Tactic

/-!
# Cyclic successor within the fibres of a map

Support for Feige §2.1: the regularisation reduction replaces every occurrence of a variable by a
fresh one and chains the fresh copies in a cycle.  This file builds that cycle abstractly, as the
"next element of my fibre, in the ambient linear order, wrapping around at the top".
-/

namespace Hardness.Feige

variable {α : Type*} [LinearOrder α] [Fintype α] [DecidableEq α]

/-- The next element of `F` strictly above `s`, wrapping around to `F.min'` when `s` is the
largest element of `F`. -/
def cycSucc (F : Finset α) (s : α) : α :=
  if h : (F.filter fun t => s < t).Nonempty then (F.filter fun t => s < t).min' h
  else if h2 : F.Nonempty then F.min' h2 else s

omit [Fintype α] [DecidableEq α] in
/-- Value of `cycSucc` when something in `F` lies strictly above `s`. -/
private theorem cycSucc_pos {F : Finset α} {s : α} (h : (F.filter fun t => s < t).Nonempty) :
    cycSucc F s = (F.filter fun t => s < t).min' h :=
  dite_eq_left h

omit [Fintype α] [DecidableEq α] in
/-- Value of `cycSucc` when `s` is an upper bound of `F` (and `F` is nonempty): it wraps. -/
private theorem cycSucc_neg {F : Finset α} {s : α} (h : ¬ (F.filter fun t => s < t).Nonempty)
    (hF : F.Nonempty) : cycSucc F s = F.min' hF := by
  have h1 : cycSucc F s = if h2 : F.Nonempty then F.min' h2 else s := dite_eq_right h
  rw [h1, dite_eq_left hF]

omit [Fintype α] [DecidableEq α] in
private theorem cycSucc_mem {F : Finset α} {s : α} (hF : F.Nonempty) : cycSucc F s ∈ F := by
  by_cases h : (F.filter fun t => s < t).Nonempty
  · rw [cycSucc_pos h]
    exact Finset.mem_of_mem_filter _ (Finset.min'_mem _ h)
  · rw [cycSucc_neg h hF]
    exact Finset.min'_mem _ hF

omit [Fintype α] [DecidableEq α] in
private theorem lt_cycSucc {F : Finset α} {s : α} (h : (F.filter fun t => s < t).Nonempty) :
    s < cycSucc F s := by
  have hm := Finset.min'_mem _ h
  rw [Finset.mem_filter] at hm
  rw [cycSucc_pos h]
  exact hm.2

omit [Fintype α] [DecidableEq α] in
private theorem cycSucc_le {F : Finset α} {s u : α} (h : (F.filter fun t => s < t).Nonempty)
    (hu : u ∈ F) (hsu : s < u) : cycSucc F s ≤ u := by
  rw [cycSucc_pos h]
  exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hu, hsu⟩)

omit [Fintype α] [DecidableEq α] in
private theorem le_of_filter_eq_empty {F : Finset α} {s u : α}
    (h : ¬ (F.filter fun t => s < t).Nonempty) (hu : u ∈ F) : u ≤ s := by
  by_contra hlt
  exact h ⟨u, Finset.mem_filter.2 ⟨hu, not_le.mp hlt⟩⟩

omit [Fintype α] [DecidableEq α] in
/-- Either the cyclic successor moves up, or it has wrapped around to the bottom. -/
private theorem cycSucc_dichotomy {F : Finset α} {s : α} (hF : F.Nonempty) :
    s < cycSucc F s ∨ cycSucc F s = F.min' hF := by
  by_cases h : (F.filter fun t => s < t).Nonempty
  · exact Or.inl (lt_cycSucc h)
  · exact Or.inr (cycSucc_neg h hF)

omit [Fintype α] [DecidableEq α] in
private theorem cycSucc_ne_self {F : Finset α} {s : α} (hs : s ∈ F) (hcard : 2 ≤ F.card) :
    cycSucc F s ≠ s := by
  have hF : F.Nonempty := ⟨s, hs⟩
  by_cases h : (F.filter fun t => s < t).Nonempty
  · exact ne_of_gt (lt_cycSucc h)
  · rw [cycSucc_neg h hF]
    intro he
    have hsub : F ⊆ {s} := by
      intro u hu
      have h1 : s ≤ u := by rw [← he]; exact Finset.min'_le _ _ hu
      have h2 : u ≤ s := le_of_filter_eq_empty h hu
      simp [le_antisymm h2 h1]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc
    omega

omit [Fintype α] [DecidableEq α] in
/-- `cycSucc F` is injective on `F`. -/
private theorem cycSucc_inj_on {F : Finset α} {s t : α} (hs : s ∈ F) (ht : t ∈ F)
    (h : cycSucc F s = cycSucc F t) : s = t := by
  have hF : F.Nonempty := ⟨s, hs⟩
  by_cases hps : (F.filter fun u => s < u).Nonempty
  · by_cases hpt : (F.filter fun u => t < u).Nonempty
    · rcases lt_trichotomy s t with hlt | heq | hgt
      · exfalso
        have h1 : cycSucc F s ≤ t := cycSucc_le hps ht hlt
        have h2 : t < cycSucc F t := lt_cycSucc hpt
        rw [← h] at h2
        exact absurd h1 (not_le.2 h2)
      · exact heq
      · exfalso
        have h1 : cycSucc F t ≤ s := cycSucc_le hpt hs hgt
        have h2 : s < cycSucc F s := lt_cycSucc hps
        rw [h] at h2
        exact absurd h1 (not_le.2 h2)
    · exfalso
      have h2 : s < cycSucc F s := lt_cycSucc hps
      rw [h, cycSucc_neg hpt hF] at h2
      exact absurd (Finset.min'_le _ _ hs) (not_le.2 h2)
  · by_cases hpt : (F.filter fun u => t < u).Nonempty
    · exfalso
      have h2 : t < cycSucc F t := lt_cycSucc hpt
      rw [← h, cycSucc_neg hps hF] at h2
      exact absurd (Finset.min'_le _ _ ht) (not_le.2 h2)
    · exact le_antisymm (le_of_filter_eq_empty hpt hs) (le_of_filter_eq_empty hps ht)

variable {β : Type*} [DecidableEq β]

/-- The fibre of `V` over `x`: the elements `t` with `V t = x`. -/
def fibre (V : α → β) (x : β) : Finset α := Finset.univ.filter fun t => V t = x

/-- The cyclic successor of `s` inside its own `V`-fibre. -/
def nextIn (V : α → β) (s : α) : α := cycSucc (fibre V (V s)) s

theorem mem_fibre {V : α → β} {x : β} {s : α} : s ∈ fibre V x ↔ V s = x := by
  simp [fibre]

private theorem self_mem_fibre (V : α → β) (s : α) : s ∈ fibre V (V s) :=
  mem_fibre.2 rfl

theorem nextIn_mem_fibre (V : α → β) (s : α) : nextIn V s ∈ fibre V (V s) :=
  cycSucc_mem ⟨s, self_mem_fibre V s⟩

theorem val_nextIn (V : α → β) (s : α) : V (nextIn V s) = V s :=
  mem_fibre.1 (nextIn_mem_fibre V s)

/-- On its own fibre, `nextIn V` is `cycSucc` of that fibre. -/
private theorem nextIn_eq_cycSucc {V : α → β} {x : β} {s : α} (hs : s ∈ fibre V x) :
    nextIn V s = cycSucc (fibre V x) s := by
  show cycSucc (fibre V (V s)) s = cycSucc (fibre V x) s
  rw [mem_fibre.1 hs]

/-- With at least two elements in every fibre the cyclic successor moves. -/
theorem nextIn_ne (V : α → β) (s : α) (h : 2 ≤ (fibre V (V s)).card) : nextIn V s ≠ s :=
  cycSucc_ne_self (self_mem_fibre V s) h

theorem nextIn_injective (V : α → β) (h : ∀ s, 2 ≤ (fibre V (V s)).card) :
    Function.Injective (nextIn V) := by
  intro s t hst
  have hV : V s = V t := by rw [← val_nextIn V s, ← val_nextIn V t, hst]
  have ht' : t ∈ fibre V (V s) := mem_fibre.2 hV.symm
  refine cycSucc_inj_on (self_mem_fibre V s) ht' ?_
  rw [← nextIn_eq_cycSucc (self_mem_fibre V s), ← nextIn_eq_cycSucc ht']
  exact hst

/-- `nextIn V` maps each fibre onto itself. -/
private theorem exists_nextIn_eq {V : α → β} {x : β} {u : α} (hu : u ∈ fibre V x) :
    ∃ w ∈ fibre V x, nextIn V w = u := by
  classical
  have hinj : Set.InjOn (nextIn V) ↑(fibre V x) := by
    intro a ha b hb hab
    have ha' : a ∈ fibre V x := Finset.mem_coe.mp ha
    have hb' : b ∈ fibre V x := Finset.mem_coe.mp hb
    refine cycSucc_inj_on ha' hb' ?_
    rw [← nextIn_eq_cycSucc ha', ← nextIn_eq_cycSucc hb']
    exact hab
  have hsub : (fibre V x).image (nextIn V) ⊆ fibre V x := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    refine mem_fibre.2 ?_
    rw [val_nextIn V v]
    exact mem_fibre.1 hv
  have himg : (fibre V x).image (nextIn V) = fibre V x :=
    Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injOn hinj).ge
  have hu' : u ∈ (fibre V x).image (nextIn V) := by rw [himg]; exact hu
  obtain ⟨w, hw, hwu⟩ := Finset.mem_image.1 hu'
  exact ⟨w, hw, hwu⟩

/-- A Boolean function constant along `nextIn` is constant on each fibre: everything in the fibre
agrees with its least element. -/
private theorem const_on_fibre {V : α → β} (f : α → Bool) (hf : ∀ u, f u = f (nextIn V u))
    (x : β) (hne : (fibre V x).Nonempty) :
    ∀ u ∈ fibre V x, f u = f ((fibre V x).min' hne) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨u₀, hu₀, hfu₀⟩ := hcon
  have hSne : ((fibre V x).filter fun u => f u ≠ f ((fibre V x).min' hne)).Nonempty :=
    ⟨u₀, Finset.mem_filter.2 ⟨hu₀, hfu₀⟩⟩
  obtain ⟨u, huS, hmin⟩ :
      ∃ u ∈ (fibre V x).filter fun u => f u ≠ f ((fibre V x).min' hne),
        ∀ w ∈ (fibre V x).filter fun u => f u ≠ f ((fibre V x).min' hne), u ≤ w :=
    ⟨_, Finset.min'_mem _ hSne, fun w hw => Finset.min'_le _ _ hw⟩
  have huF : u ∈ fibre V x := (Finset.mem_filter.1 huS).1
  have hfu : f u ≠ f ((fibre V x).min' hne) := (Finset.mem_filter.1 huS).2
  obtain ⟨w, hwF, hwu⟩ := exists_nextIn_eq huF
  have hfw : f w = f u := by rw [hf w, hwu]
  have hwS : w ∈ (fibre V x).filter fun v => f v ≠ f ((fibre V x).min' hne) :=
    Finset.mem_filter.2 ⟨hwF, by rw [hfw]; exact hfu⟩
  have hle : u ≤ w := hmin w hwS
  have hcyc : nextIn V w = cycSucc (fibre V x) w := nextIn_eq_cycSucc hwF
  rcases cycSucc_dichotomy (F := fibre V x) (s := w) hne with hlt | heq
  · rw [← hcyc, hwu] at hlt
    exact absurd hle (not_le.2 hlt)
  · rw [← hcyc, hwu] at heq
    exact hfu (by rw [heq])

/-- Connectivity of the cycle: if every fibre has at least two elements, a Boolean function
constant along `nextIn` takes the same value at any two points of the same fibre.  This is the
property the soundness argument needs: if two occurrences of the same variable disagree, some
cycle edge is violated. -/
theorem eq_of_forall_eq_nextIn {V : α → β} (h : ∀ s, 2 ≤ (fibre V (V s)).card)
    (f : α → Bool) (hf : ∀ s, f s = f (nextIn V s)) {s t : α} (hst : V s = V t) : f s = f t := by
  have hne : (fibre V (V s)).Nonempty := ⟨s, self_mem_fibre V s⟩
  have key := const_on_fibre f hf (V s) hne
  rw [key s (self_mem_fibre V s), key t (mem_fibre.2 hst.symm)]

end Hardness.Feige
