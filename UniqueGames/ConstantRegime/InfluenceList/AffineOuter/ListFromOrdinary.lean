import UniqueGames.ConstantRegime.InfluenceList.MosselProduct.SourceFamily

/-!
# Ordinary soundness implies bounded-list soundness

This file formalizes the optional PCP-side bridge used when the external outer
reduction supplies ordinary Unique Games soundness rather than `(N,N)` list
soundness directly.  The proof is the standard finite randomized-selector
argument, stated for loop-free permutation games.  The loop-free hypothesis is
necessary for the one-vertex `N^2` argument: on a self-loop, a list can contain
both `i` and `π i` without any single deterministic label satisfying the edge.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

section
open UniqueGames.PermutationOuter

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/-- Ordinary soundness for deterministic outer labelings. -/
def _root_.UniqueGames.PermutationOuter.Sound (s : ℝ) : Prop :=
  ∀ lab : G.V → Fin R, G.value lab ≤ s

/-- The edge set has no one-vertex self-loops. -/
def _root_.UniqueGames.PermutationOuter.LoopFree : Prop :=
  ∀ e : G.E, G.source e ≠ G.target e

/--
Pad a finite set of labels to an `N`-indexed list.  Positions beyond the set
cardinality use an arbitrary default label.
-/
def _root_.UniqueGames.PermutationOuter.paddedFinsetChoice (s : Finset (Fin R)) (N : ℕ) (k : Fin N) : Fin R :=
  if hk : k.1 < s.card then
    ((Fintype.equivFin s).symm
      ⟨k.1, by simpa [Fintype.card_coe] using hk⟩).1
  else
    default

/-- Every original set member appears somewhere in the padded list. -/
theorem _root_.UniqueGames.PermutationOuter.exists_paddedFinsetChoice_eq_of_mem
    {s : Finset (Fin R)} {N : ℕ} (hcard : s.card ≤ N)
    {a : Fin R} (ha : a ∈ s) :
    ∃ k : Fin N, paddedFinsetChoice (R := R) s N k = a := by
  classical
  let a' : s := ⟨a, ha⟩
  let j : Fin (Fintype.card s) := Fintype.equivFin s a'
  have hj_card : j.1 < s.card := by
    simpa [Fintype.card_coe] using j.2
  let k : Fin N := ⟨j.1, lt_of_lt_of_le hj_card hcard⟩
  refine ⟨k, ?_⟩
  simp [paddedFinsetChoice, k, hj_card, a', j]

/-- A deterministic labeling obtained by choosing one padded position at each vertex. -/
def _root_.UniqueGames.PermutationOuter.paddedListLabel {N : ℕ}
    (L : G.V → Finset (Fin R)) (κ : G.V → Fin N) : G.V → Fin R :=
  fun v => paddedFinsetChoice (R := R) (L v) N (κ v)

/-- Uniform average of an indicator is the finite subtype cardinal divided by the ambient cardinal. -/
theorem _root_.UniqueGames.PermutationOuter.avg_indicator_eq_card_subtype_div
    {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Probability.avg (fun x : α => if p x then (1 : ℝ) else 0)
      =
    (Fintype.card {x : α // p x} : ℝ) / Fintype.card α := by
  classical
  unfold Probability.avg
  have hsum :
      (Finset.univ.sum fun x : α => if p x then (1 : ℝ) else 0)
        =
      ((Finset.univ.filter p).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  rw [hsum, Fintype.card_subtype]

/-- Uniform averages preserve pointwise inequalities. -/
theorem _root_.UniqueGames.PermutationOuter.avg_le_avg_of_pointwise
    {α : Type*} [Fintype α] {f g : α → ℝ}
    (hfg : ∀ x, f x ≤ g x) :
    Probability.avg f ≤ Probability.avg g := by
  exact influenceListAvg_le_avg_of_mono hfg

/-- A uniformly bounded function has uniformly bounded average on a nonempty finite type. -/
theorem _root_.UniqueGames.PermutationOuter.avg_le_const
    {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (hf : ∀ x, f x ≤ c) :
    Probability.avg f ≤ c := by
  calc
    Probability.avg f ≤ Probability.avg (fun _ : α => c) := avg_le_avg_of_pointwise hf
    _ = c := by
      unfold Probability.avg
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp [Fintype.card_ne_zero]
      rw [Finset.card_univ]
      ring

/-- Pull a constant factor out of a uniform average. -/
theorem _root_.UniqueGames.PermutationOuter.avg_const_mul
    {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) (f : α → ℝ) :
    Probability.avg (fun x : α => c * f x) = c * Probability.avg f := by
  unfold Probability.avg
  rw [← Finset.mul_sum]
  field_simp [Fintype.card_ne_zero]

/--
For two distinct vertices, fixing two selector coordinates has average at least
`1 / N^2` over all selector functions.
-/
theorem _root_.UniqueGames.PermutationOuter.selectorPairEvent_avg_ge_inv_sq
    {N : ℕ} (hN : 0 < N) {u v : G.V} (huv : u ≠ v)
    (a b : Fin N) :
    (1 : ℝ) / (N : ℝ) ^ 2 ≤
      Probability.avg (fun κ : G.V → Fin N =>
        if κ u = a ∧ κ v = b then (1 : ℝ) else 0) := by
  classical
  let Ω := G.V → Fin N
  let C : Ω → Prop := fun κ => κ u = a ∧ κ v = b
  let force (κ : Ω) : Ω := Function.update (Function.update κ u a) v b
  have hforce_mem (κ : Ω) : C (force κ) := by
    constructor
    · simp [force, Function.update, huv]
    · simp [force]
  let restore : {κ : Ω // C κ} × Fin N × Fin N → Ω :=
    fun x => Function.update (Function.update x.1.1 u x.2.1) v x.2.2
  have hrestore_surj : Function.Surjective restore := by
    intro κ
    let κc : {κ : Ω // C κ} := ⟨force κ, hforce_mem κ⟩
    refine ⟨(κc, κ u, κ v), ?_⟩
    ext w
    by_cases hwv : w = v
    · subst hwv
      simp [restore, κc]
    · by_cases hwu : w = u
      · subst hwu
        simp [restore, κc, Function.update, huv]
      · simp [restore, κc, force, Function.update, hwu, hwv]
  have hcard :
      Fintype.card Ω ≤ Fintype.card {κ : Ω // C κ} * N * N := by
    have h :=
      Fintype.card_le_of_surjective restore hrestore_surj
    simpa [restore, Fintype.card_prod, Nat.mul_assoc] using h
  have hcardΩ_pos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hN⟩⟩
  have hN_real_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hΩ_real_pos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hcardΩ_pos
  rw [avg_indicator_eq_card_subtype_div C]
  have hcard_real :
      (Fintype.card Ω : ℝ) ≤
        (Fintype.card {κ : Ω // C κ} : ℝ) * (N : ℝ) * (N : ℝ) := by
    exact_mod_cast hcard
  have hmain :
      (1 : ℝ) ≤
        ((N : ℝ) ^ 2) *
          ((Fintype.card {κ : Ω // C κ} : ℝ) / Fintype.card Ω) := by
    rw [show ((N : ℝ) ^ 2) *
          ((Fintype.card {κ : Ω // C κ} : ℝ) / Fintype.card Ω)
        =
          (((Fintype.card {κ : Ω // C κ} : ℝ) * (N : ℝ) * (N : ℝ)) /
            Fintype.card Ω) by ring]
    rw [← div_self hΩ_real_pos.ne']
    exact div_le_div_of_nonneg_right hcard_real hΩ_real_pos.le
  have hsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  exact (div_le_iff₀ hsq_pos).2 (by simpa [mul_comm] using hmain)

/-- A list-satisfied loop-free edge is hit by random padded selectors with probability at least `1/N^2`. -/
theorem _root_.UniqueGames.PermutationOuter.listSatisfied_le_sq_mul_selectorEdgeAvg
    {N : ℕ} (hN : 0 < N)
    (hcard : ∀ v, (L v).card ≤ N)
    {e : G.E} (hloop : G.source e ≠ G.target e) :
    (if G.listSatisfied L e then (1 : ℝ) else 0)
      ≤
    (N : ℝ) ^ 2 *
      Probability.avg (fun κ : G.V → Fin N =>
        if G.edgeSatisfied (G.paddedListLabel (N := N) L κ) e then (1 : ℝ) else 0) := by
  classical
  by_cases hsat : G.listSatisfied L e
  · rcases hsat with ⟨i, hi, hj⟩
    rcases exists_paddedFinsetChoice_eq_of_mem (R := R)
        (s := L (G.source e)) (N := N) (hcard (G.source e)) hi with
      ⟨ks, hks⟩
    rcases exists_paddedFinsetChoice_eq_of_mem (R := R)
        (s := L (G.target e)) (N := N) (hcard (G.target e)) hj with
      ⟨kt, hkt⟩
    have hpair_avg :
        (1 : ℝ) / (N : ℝ) ^ 2 ≤
          Probability.avg (fun κ : G.V → Fin N =>
            if κ (G.source e) = ks ∧ κ (G.target e) = kt then (1 : ℝ) else 0) :=
      G.selectorPairEvent_avg_ge_inv_sq hN hloop ks kt
    have hpair_edge :
        Probability.avg (fun κ : G.V → Fin N =>
            if κ (G.source e) = ks ∧ κ (G.target e) = kt then (1 : ℝ) else 0)
          ≤
        Probability.avg (fun κ : G.V → Fin N =>
            if G.edgeSatisfied (G.paddedListLabel (N := N) L κ) e then (1 : ℝ) else 0) := by
      apply avg_le_avg_of_pointwise
      intro κ
      by_cases hκ : κ (G.source e) = ks ∧ κ (G.target e) = kt
      · have hedge : G.edgeSatisfied (G.paddedListLabel (N := N) L κ) e := by
          unfold edgeSatisfied paddedListLabel
          rw [hκ.1, hκ.2, hks, hkt]
        simp [hκ, hedge]
      · simp [hκ]
        split <;> norm_num
    have hedge_avg :
        (1 : ℝ) / (N : ℝ) ^ 2 ≤
          Probability.avg (fun κ : G.V → Fin N =>
            if G.edgeSatisfied (G.paddedListLabel (N := N) L κ) e then (1 : ℝ) else 0) :=
      le_trans hpair_avg hpair_edge
    have hsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have hmain :
        (1 : ℝ) ≤
          (N : ℝ) ^ 2 *
            Probability.avg (fun κ : G.V → Fin N =>
              if G.edgeSatisfied (G.paddedListLabel (N := N) L κ) e then (1 : ℝ) else 0) :=
      by
        have := (div_le_iff₀ hsq_pos).1 hedge_avg
        simpa [mul_comm] using this
    have hsat' : G.listSatisfied L e := ⟨i, hi, hj⟩
    simpa [hsat'] using hmain
  · have havg_nonneg :
        0 ≤ Probability.avg (fun κ : G.V → Fin N =>
          if G.edgeSatisfied (G.paddedListLabel (N := N) L κ) e then (1 : ℝ) else 0) := by
      unfold Probability.avg
      positivity
    have hsq_nonneg : 0 ≤ ((N : ℝ) ^ 2) := by positivity
    have hrhs_nonneg :
        0 ≤
          (N : ℝ) ^ 2 *
            Probability.avg (fun κ : G.V → Fin N =>
              if G.edgeSatisfied (G.paddedListLabel (N := N) L κ) e then (1 : ℝ) else 0) :=
      mul_nonneg hsq_nonneg havg_nonneg
    simpa [hsat] using hrhs_nonneg

/-- Fubini identity for averaging deterministic values over padded selector labelings. -/
theorem _root_.UniqueGames.PermutationOuter.avg_selector_value_eq_avg_edge_selector
    {N : ℕ} (L : G.V → Finset (Fin R)) :
    Probability.avg (fun κ : G.V → Fin N => G.value (G.paddedListLabel (N := N) L κ))
      =
    Probability.avg (fun e : G.E =>
      Probability.avg (fun κ : G.V → Fin N =>
        if G.edgeSatisfied (G.paddedListLabel (N := N) L κ) e then (1 : ℝ) else 0)) := by
  classical
  unfold value Probability.avg
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm]
  field_simp [Fintype.card_ne_zero]

/--
Loop-free ordinary soundness at `s` implies `(N,N)` list soundness at
`N^2 s`.  A separate `hν` argument lets callers spend this bound into any
larger requested list-soundness target.
-/
theorem _root_.UniqueGames.PermutationOuter.listSound_of_sound
    {N : ℕ} (hN : 0 < N) {s ν : ℝ}
    (hloop : G.LoopFree) (hSound : G.Sound s)
    (hν : (N : ℝ) ^ 2 * s ≤ ν) :
    G.ListSound N ν := by
  classical
  intro L hcard
  have : Nonempty (G.V → Fin N) := ⟨fun _ => ⟨0, hN⟩⟩
  have hpoint (e : G.E) :
      (if G.listSatisfied L e then (1 : ℝ) else 0)
        ≤
      (N : ℝ) ^ 2 *
        Probability.avg (fun κ : G.V → Fin N =>
          if G.edgeSatisfied (G.paddedListLabel (N := N) L κ) e then (1 : ℝ) else 0) :=
    G.listSatisfied_le_sq_mul_selectorEdgeAvg hN hcard (hloop e)
  have hlist_le :
      G.listValue L ≤
        (N : ℝ) ^ 2 *
          Probability.avg (fun e : G.E =>
            Probability.avg (fun κ : G.V → Fin N =>
              if G.edgeSatisfied (G.paddedListLabel (N := N) L κ) e then (1 : ℝ) else 0)) := by
    unfold listValue
    calc
      Probability.avg (fun e : G.E => if G.listSatisfied L e then (1 : ℝ) else 0)
          ≤
        Probability.avg (fun e : G.E =>
          (N : ℝ) ^ 2 *
            Probability.avg (fun κ : G.V → Fin N =>
              if G.edgeSatisfied (G.paddedListLabel (N := N) L κ) e then (1 : ℝ) else 0)) := by
          exact avg_le_avg_of_pointwise hpoint
      _ =
        (N : ℝ) ^ 2 *
          Probability.avg (fun e : G.E =>
            Probability.avg (fun κ : G.V → Fin N =>
              if G.edgeSatisfied (G.paddedListLabel (N := N) L κ) e then (1 : ℝ) else 0)) := by
          exact avg_const_mul ((N : ℝ) ^ 2)
            (fun e : G.E =>
              Probability.avg (fun κ : G.V → Fin N =>
                if G.edgeSatisfied (G.paddedListLabel (N := N) L κ) e then (1 : ℝ) else 0))
  have hselector_sound :
      Probability.avg (fun κ : G.V → Fin N => G.value (G.paddedListLabel (N := N) L κ)) ≤ s :=
    avg_le_const (fun κ => hSound (G.paddedListLabel (N := N) L κ))
  have hedge_selector :
        Probability.avg (fun e : G.E =>
          Probability.avg (fun κ : G.V → Fin N =>
            if G.edgeSatisfied (G.paddedListLabel (N := N) L κ) e then (1 : ℝ) else 0)) ≤ s := by
    rw [← G.avg_selector_value_eq_avg_edge_selector L]
    exact hselector_sound
  have hscaled :
      (N : ℝ) ^ 2 *
        Probability.avg (fun e : G.E =>
          Probability.avg (fun κ : G.V → Fin N =>
            if G.edgeSatisfied (G.paddedListLabel (N := N) L κ) e then (1 : ℝ) else 0))
        ≤
      (N : ℝ) ^ 2 * s := by
    exact mul_le_mul_of_nonneg_left hedge_selector (by positivity)
  exact le_trans (le_trans hlist_le hscaled) hν

end

end

end UniqueGames.ConstantRegime
