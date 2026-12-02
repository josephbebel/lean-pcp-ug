import Mathlib.Algebra.BigOperators.Field
import Slice.Influence.Normalized
import Slice.Fiber.ThresholdCharacterization
import Slice.Fiber.CardIdentities
import Slice.Fiber.Count
import Slice.Walk
open Finset

/-! # Influence of a coordinate through fiber thresholds

For a left-compressed family `U` of `r`-subsets of `Fin n` and a coordinate `i`,
`influence_fiber_decomposition` expresses the normalized influence of `i` on `1_U` as an average
over `(r-1)`-sets `F`: a fiber with `i ∉ F` contributes `N - T(F)` if `rank_F(i) < T(F)` and `T(F)`
otherwise, where `T(F) = fiberCount hr U F` and `N = n - r + 1`; fibers containing `i`
contribute `0`. The per-fiber step is `sum_fiber_transition_sq_threshold`, which counts the
transitions `(i, b)` of `F ∪ {i}` that cross the boundary of `U`.
-/

namespace Slice
open Probability

open BigOperators

variable {n r : ℕ}

noncomputable section

-- The transitions `(i, b)` of `F ∪ {i}` correspond to the fiber choices `b ≠ i`.

private lemma trans_i_maps_to_fiberChoices (hr : 0 < r)
    (F : Slice n (r - 1)) (i : Fin n) (hF : i ∉ F.val) :
    let S := fiberMember hr F i hF
    let trans_i := {t ∈ transitions S | t.1 = i}
    ∀ (ab : {x // x ∈ trans_i}) (_ : ab ∈ trans_i.attach),
      ab.val.2 ∈ {b ∈ fiberChoices F | b ≠ i} := by
  intro S trans_i ab _
  simp only [Finset.mem_filter]
  have h_in_trans := (Finset.mem_filter.mp ab.property).1
  have ⟨_, hb⟩ := mem_transitions.mp h_in_trans
  have hb_notin_F : ab.val.2 ∉ F.val := by
    intro h_in; simp only [S, fiberMember, Finset.mem_insert] at hb
    apply hb; right; exact h_in
  have hb_ne_i : ab.val.2 ≠ i := by
    intro heq; simp only [S, fiberMember, Finset.mem_insert] at hb
    rw [heq] at hb; apply hb; left; rfl
  exact ⟨mem_fiberChoices.mpr hb_notin_F, hb_ne_i⟩

private lemma trans_i_inj (hr : 0 < r)
    (F : Slice n (r - 1)) (i : Fin n) (hF : i ∉ F.val) :
    let S := fiberMember hr F i hF
    let trans_i := {t ∈ transitions S | t.1 = i}
    ∀ (ab1 : {x // x ∈ trans_i}) (_ : ab1 ∈ trans_i.attach)
      (ab2 : {x // x ∈ trans_i}) (_ : ab2 ∈ trans_i.attach),
      ab1.val.2 = ab2.val.2 → ab1 = ab2 := by
  intro S trans_i ab1 _ ab2 _ h_eq
  apply Subtype.ext
  have h1 := (Finset.mem_filter.mp ab1.property).2
  have h2 := (Finset.mem_filter.mp ab2.property).2
  ext <;> simp [h1, h2, h_eq]

private lemma trans_i_surj (hr : 0 < r)
    (F : Slice n (r - 1)) (i : Fin n) (hF : i ∉ F.val) :
    let S := fiberMember hr F i hF
    let trans_i := {t ∈ transitions S | t.1 = i}
    ∀ b, b ∈ {b ∈ fiberChoices F | b ≠ i} →
      ∃ (ab : {x // x ∈ trans_i}) (_ : ab ∈ trans_i.attach), ab.val.2 = b := by
  intro S trans_i b hb
  rw [Finset.mem_filter] at hb
  obtain ⟨hb_in_choices, hb_ne_i⟩ := hb
  have hb_notin_F := mem_fiberChoices.mp hb_in_choices
  have hi_in_S : i ∈ S.val := by simp only [S, fiberMember, Finset.mem_insert, true_or]
  have hb_notin_S : b ∉ S.val := by
    intro h_in; simp only [S, fiberMember, Finset.mem_insert] at h_in
    cases h_in with
    | inl h => exact absurd h hb_ne_i
    | inr h => exact absurd h hb_notin_F
  have hmem : (i, b) ∈ transitions S := by simp [mem_transitions, hi_in_S, hb_notin_S]
  use ⟨(i, b), by exact Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩, Finset.mem_attach _ _

private lemma filter_eq_of_i_not_pred {α : Type*} [DecidableEq α]
    (S : Finset α) (i : α) (p : α → Prop) [DecidablePred p] (h_not_pred_i : ¬p i) :
    {a ∈ S | a ≠ i ∧ p a} = {a ∈ S | p a} := by
  ext a; simp only [Finset.mem_filter]
  constructor
  · intro ⟨ha, _, hpred⟩; exact ⟨ha, hpred⟩
  · intro ⟨ha, hpred⟩
    by_cases heq : a = i
    · subst heq; exact absurd hpred h_not_pred_i
    · exact ⟨ha, heq, hpred⟩

/--
**Threshold-based transition counting.**

For a left-compressed `U`, a fiber base `F`, and a coordinate `i ∉ F` with state `S = F ∪ {i}`,
the sum of `(1_U(S) - 1_U(S'))²` over the transitions `S → S'` removing `i` equals:
- if `rank_F(i) < T(F)`: the number of fiber choices `b` with `rank_F(b) ≥ T(F)`;
- otherwise: the number of fiber choices `b` with `rank_F(b) < T(F)`.
Here `T(F) = fiberCount hr U F`. The proof uses `leftCompressed_threshold_characterization`.
-/
lemma sum_fiber_transition_sq_threshold
    (hr : 0 < r) (_hrn : r < n)
    (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
    (F : Slice n (r - 1)) (i : Fin n) (hF : i ∉ F.val)
    (T : ℕ)
    (hT : T = fiberCount hr U F)
    (rank_i : ℕ)
    (h_rank_i : rank_i = fiberRank F i) :
    let S := fiberMember hr F i hF
    (∑ ab ∈ {t ∈ transitions S | t.1 = i}.attach,
      have hmem : ab.val ∈ transitions S := by
        have := ab.property
        exact (Finset.mem_filter.mp this).1
      (indicator U S - indicator U (step S ab.val.1 ab.val.2 hmem)) ^ 2) =
    if rank_i < T then
      ((fiberChoices F).filter (fun b => fiberRank F b ≥ T)).card
    else
      ((fiberChoices F).filter (fun b => fiberRank F b < T)).card := by
  let S := fiberMember hr F i hF

  -- For `b ∉ F` with `b ≠ i`, the transition `(i, b)` leads to `F ∪ {b}`.
  have h_step_eq : ∀ b (hb : b ∉ F.val), b ≠ i →
      ∃ hmem : (i, b) ∈ transitions S,
        step S i b hmem = fiberMember hr F b hb := by
    intro b hb hb_ne_i
    have hi_in_S : i ∈ S.val := by simp [S, fiberMember]
    have hb_notin_S : b ∉ S.val := by
      intro hb_in
      simp [S, fiberMember] at hb_in
      cases hb_in with
      | inl h => exact absurd h hb_ne_i
      | inr h => exact absurd h hb
    have hmem : (i, b) ∈ transitions S := by
      simp [mem_transitions]
      exact ⟨hi_in_S, hb_notin_S⟩
    use hmem
    apply Subtype.ext
    unfold step
    simp only [Slice.swap, S, fiberMember]
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hxi : x = i
    · simp [hxi, hb_ne_i.symm, hF]
    · by_cases hxb : x = b
      · simp [hxb]
      · simp [hxi, hxb]

  -- Case split on `rank_F(i) < T`.
  by_cases h_case : rank_i < T
  · -- Case `rank_i < T`: the sum counts the `b` with rank `≥ T`.
    simp [h_case]
    let trans_i := {t ∈ transitions S | t.1 = i}
    have h_sum_rewrite : (∑ ab ∈ trans_i.attach,
        have hmem : ab.val ∈ transitions S := by
          have := ab.property
          exact (Finset.mem_filter.mp this).1
        (indicator U S - indicator U (step S ab.val.1 ab.val.2 hmem)) ^ 2) =
      ∑ b ∈ (fiberChoices F).filter (fun b => b ≠ i),
        if fiberRank F b ≥ T then (1 : ℝ) else 0 := by
      have h_preserves : ∀ (ab : {x // x ∈ trans_i}) (_ : ab ∈ trans_i.attach),
          (have hmem : ab.val ∈ transitions S := by
             have := ab.property; exact (Finset.mem_filter.mp this).1
           (indicator U S - indicator U (step S ab.val.1 ab.val.2 hmem)) ^ 2) =
          if fiberRank F ab.val.2 ≥ T then (1 : ℝ) else 0 := by
        intro ab _
        have h_in_trans := (Finset.mem_filter.mp ab.property).1
        have h_a_eq_i := (Finset.mem_filter.mp ab.property).2
        have hmem : ab.val ∈ transitions S := by
          have := ab.property; exact (Finset.mem_filter.mp this).1
        have hb_notin_F : ab.val.2 ∉ F.val := by
          have ⟨_, hb⟩ := mem_transitions.mp h_in_trans
          intro h_in; unfold S fiberMember at hb
          simp only [Finset.mem_insert] at hb; apply hb; right; exact h_in
        have hb_ne_i : ab.val.2 ≠ i := by
          have ⟨_, hb⟩ := mem_transitions.mp h_in_trans
          intro heq; unfold S fiberMember at hb
          simp only [Finset.mem_insert] at hb; rw [heq] at hb; apply hb; left; rfl
        obtain ⟨_, h_eq⟩ := h_step_eq ab.val.2 hb_notin_F hb_ne_i
        have key : (indicator U S - indicator U (step S ab.val.1 ab.val.2 hmem)) ^ 2 =
                   (indicator U S - indicator U (fiberMember hr F ab.val.2 hb_notin_F)) ^ 2 := by
          simp only [h_a_eq_i, h_eq]
        rw [key]
        have h_S_in : fiberMember hr F i hF ∈ U := by
          rw [leftCompressed_threshold_characterization hr U hLC F i hF, ← hT, ← h_rank_i]
          exact h_case
        have h_S_in' : S ∈ U := h_S_in
        split_ifs with h_rank_ge
        · have h_b_notin : fiberMember hr F ab.val.2 hb_notin_F ∉ U := by
            rw [leftCompressed_threshold_characterization hr U hLC F ab.val.2 hb_notin_F, ← hT]
            omega
          simp only [indicator, ite_eq_left h_S_in', ite_eq_right h_b_notin]; norm_num
        · have h_b_in : fiberMember hr F ab.val.2 hb_notin_F ∈ U := by
            rw [leftCompressed_threshold_characterization hr U hLC F ab.val.2 hb_notin_F, ← hT]
            omega
          simp only [indicator, ite_eq_left h_S_in', ite_eq_left h_b_in]; norm_num
      exact Finset.sum_bij (fun ab _ => ab.val.2)
        (trans_i_maps_to_fiberChoices hr F i hF)
        (trans_i_inj hr F i hF)
        (trans_i_surj hr F i hF)
        h_preserves
    rw [h_sum_rewrite, Finset.sum_boole, Finset.filter_filter]
    have h_not_pred_i : ¬(fiberRank F i ≥ T) := by rw [← h_rank_i]; omega
    rw [filter_eq_of_i_not_pred (fiberChoices F) i _ h_not_pred_i]

  · -- Case `rank_i ≥ T`: the sum counts the `b` with rank `< T`.
    simp [h_case]
    let trans_i := {t ∈ transitions S | t.1 = i}
    have h_sum_rewrite : (∑ ab ∈ trans_i.attach,
        have hmem : ab.val ∈ transitions S := by
          have := ab.property
          exact (Finset.mem_filter.mp this).1
        (indicator U S - indicator U (step S ab.val.1 ab.val.2 hmem)) ^ 2) =
      ∑ b ∈ (fiberChoices F).filter (fun b => b ≠ i),
        if fiberRank F b < T then (1 : ℝ) else 0 := by
      have h_preserves : ∀ (ab : {x // x ∈ trans_i}) (_ : ab ∈ trans_i.attach),
          (have hmem : ab.val ∈ transitions S := by
             have := ab.property; exact (Finset.mem_filter.mp this).1
           (indicator U S - indicator U (step S ab.val.1 ab.val.2 hmem)) ^ 2) =
          if fiberRank F ab.val.2 < T then (1 : ℝ) else 0 := by
        intro ab _
        have h_in_trans := (Finset.mem_filter.mp ab.property).1
        have h_a_eq_i := (Finset.mem_filter.mp ab.property).2
        have hmem : ab.val ∈ transitions S := by
          have := ab.property; exact (Finset.mem_filter.mp this).1
        have hb_notin_F : ab.val.2 ∉ F.val := by
          have ⟨_, hb⟩ := mem_transitions.mp h_in_trans
          intro h_in; unfold S fiberMember at hb
          simp only [Finset.mem_insert] at hb; apply hb; right; exact h_in
        have hb_ne_i : ab.val.2 ≠ i := by
          have ⟨_, hb⟩ := mem_transitions.mp h_in_trans
          intro heq; unfold S fiberMember at hb
          simp only [Finset.mem_insert] at hb; rw [heq] at hb; apply hb; left; rfl
        obtain ⟨_, h_eq⟩ := h_step_eq ab.val.2 hb_notin_F hb_ne_i
        have key : (indicator U S - indicator U (step S ab.val.1 ab.val.2 hmem)) ^ 2 =
                   (indicator U S - indicator U (fiberMember hr F ab.val.2 hb_notin_F)) ^ 2 := by
          simp only [h_a_eq_i, h_eq]
        rw [key]
        have h_S_notin : fiberMember hr F i hF ∉ U := by
          rw [leftCompressed_threshold_characterization hr U hLC F i hF, ← hT, ← h_rank_i]
          omega
        split_ifs with h_rank_lt
        · have h_b_in : fiberMember hr F ab.val.2 hb_notin_F ∈ U := by
            rw [leftCompressed_threshold_characterization hr U hLC F ab.val.2 hb_notin_F, ← hT]
            exact h_rank_lt
          simp [indicator, h_b_in]; right; exact h_S_notin
        · have h_b_notin : fiberMember hr F ab.val.2 hb_notin_F ∉ U := by
            rw [leftCompressed_threshold_characterization hr U hLC F ab.val.2 hb_notin_F, ← hT]
            omega
          simp [indicator, h_b_notin]; exact h_S_notin
      exact Finset.sum_bij (fun ab _ => ab.val.2)
        (trans_i_maps_to_fiberChoices hr F i hF)
        (trans_i_inj hr F i hF)
        (trans_i_surj hr F i hF)
        h_preserves
    rw [h_sum_rewrite, Finset.sum_boole, Finset.filter_filter]
    have h_not_pred_i : ¬(fiberRank F i < T) := by rw [← h_rank_i]; omega
    rw [filter_eq_of_i_not_pred (fiberChoices F) i _ h_not_pred_i]

/--
**Influence-threshold decomposition** (coordinate-wise).

For a left-compressed `U`, `0 < r < n`, a coordinate `i`, and `N = n - r + 1`:
```
Inf^norm_i(1_U) = (1 / (N(N-1))) · 𝔼_F[c(F)],
c(F) = if i ∉ F then (if rank_F(i) < T(F) then N - T(F) else T(F)) else 0,
```
where the expectation is over all `(r-1)`-sets `F` and `T(F) = fiberCount hr U F`.

Each transition `(S, S')` removing the coordinate `i` corresponds to the fiber `F = S \ {i}` and
a destination `b` with `S' = F ∪ {b}`; `sum_fiber_transition_sq_threshold` counts the
boundary-crossing ones in each fiber.
-/
lemma influence_fiber_decomposition
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
    (i : Fin n)
    (N : ℕ) (hN : N = n - r + 1) :
    normalizedInfluence (indicator U) i
      =
      (1 / ((N : ℝ) * ((N - 1) : ℝ))) *
      avg (fun F : Slice n (r - 1) =>
        let T := fiberCount hr U F
        if i ∉ F.1 then
          -- When `rank_F(i) < T`, `F ∪ {i} ∈ U` and `N - T` transitions leave `U`;
          -- otherwise `T` transitions enter it.
          (if fiberRank F i < T then ((N : ℝ) - (T : ℝ)) else (T : ℝ))
        else
          0) := by
  classical
  -- `g S` is the sum of squared indicator differences over the transitions `(i, b)` of `S`.
  let g : Slice n r → ℝ :=
    fun S =>
      (((transitions S).filter (fun ab => ab.1 = i)).attach.sum
        (fun ab =>
          by
            have hmem :
              (ab.1.1, ab.1.2) ∈ transitions S := by
              have : ab.1 ∈ (transitions S).filter (fun ab => ab.1 = i) := ab.2
              exact (Finset.mem_filter.mp this).1
            exact (indicator U S - indicator U (step (n:=n) S ab.1.1 ab.1.2 hmem))^2))
  have hInf_def :
      normalizedInfluence (indicator U) i
        =
        ((Finset.univ : Finset (Slice n r)).sum g)
          /
        ((Fintype.card (Slice n r) : ℝ) * ((r : ℝ) * (n - r : ℝ))) := by
    unfold normalizedInfluence g
    simp only [Finset.sum_div]

  -- g(S) = 0 when i ∉ S (no transitions with a = i)
  have g_zero_of_notin (S : Slice n r) (hiS : i ∉ (S : Finset (Fin n))) :
      g S = 0 := by
    classical
    have h_filtered_empty : ((transitions S).filter (fun ab => ab.1 = i)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro ab hab
      have hmem : ab.1 ∈ (S : Finset (Fin n)) := by
        have := mem_transitions (S := S) (a := ab.1) (b := ab.2)
        exact (this.mp hab).1
      intro heq
      have : i ∈ (S : Finset (Fin n)) := by rw [← heq]; exact hmem
      exact absurd this hiS
    show g S = 0
    unfold g
    have : ((transitions S).filter (fun ab => ab.1 = i)).attach.card = 0 := by
      rw [Finset.card_attach, h_filtered_empty, Finset.card_empty]
    have h_empty : ((transitions S).filter (fun ab => ab.1 = i)).attach = ∅ := by
      rw [Finset.attach_eq_empty_iff, h_filtered_empty]
    simp [h_empty]

  -- Reindex: sum over S with i ∈ S corresponds to sum over fibers F with i ∉ F
  have num_rewrite :
      ((Finset.univ : Finset (Slice n r)).sum g)
        =
      ((Finset.univ : Finset (Slice n (r - 1))).sum
        (fun F =>
          if h : i ∉ F.1 then
            g (fiberMember hr F i h)
          else 0)) := by
    -- g(S) = 0 when i ∉ S, so restrict to S with i ∈ S
    have h1 : ((Finset.univ : Finset (Slice n r)).sum g) =
        ((Finset.univ : Finset (Slice n r)).sum (fun S => if i ∈ S.val then g S else 0)) := by
      congr 1
      ext S
      by_cases h : i ∈ S.val
      · simp [h]
      · simp [h, g_zero_of_notin S h]
    rw [h1]

    have h2 : ((Finset.univ : Finset (Slice n (r - 1))).sum
        (fun F => if h : i ∉ F.1 then g (fiberMember hr F i h) else 0)) =
      ((Finset.univ : Finset (Slice n (r - 1))).sum
        (fun F => if i ∈ F.1 then 0 else
          (if h : i ∉ F.1 then g (fiberMember hr F i h) else 0))) := by
      congr 1
      ext F
      by_cases hF : i ∈ F.1
      · simp [hF]
      · simp [hF]
    rw [h2]

    -- Bijection: S with i ∈ S ↔ F with i ∉ F via F = S \ {i}

    refine Finset.sum_bij_ne_zero (fun S _ hne => ⟨S.val.erase i, ?_⟩) ?_ ?_ ?_ ?_

    -- Card proof: |S \ {i}| = r - 1
    · have hi_mem : i ∈ S.val := by by_contra h_not; simp [h_not] at hne
      simp [Finset.card_erase_of_mem hi_mem, S.property]

    · intro S _ _; exact Finset.mem_univ _

    -- Injectivity: S₁ \ {i} = S₂ \ {i} implies S₁ = S₂ (since i ∈ both)
    · intro S₁ _ hne₁ S₂ _ hne₂ h_eq
      have hi_mem₁ : i ∈ S₁.val := by by_contra h_not; simp [h_not] at hne₁
      have hi_mem₂ : i ∈ S₂.val := by by_contra h_not; simp [h_not] at hne₂
      have h_erase_eq : S₁.val.erase i = S₂.val.erase i := congr_arg Subtype.val h_eq
      apply Subtype.ext
      calc S₁.val = insert i (S₁.val.erase i) := by rw [Finset.insert_erase hi_mem₁]
        _ = insert i (S₂.val.erase i) := by rw [h_erase_eq]
        _ = S₂.val := by rw [Finset.insert_erase hi_mem₂]

    -- Surjectivity: each F with i ∉ F comes from S = F ∪ {i}
    · intro F _ hne
      have hi_not_mem : i ∉ F.val := by by_contra h_mem; simp [h_mem] at hne
      use fiberMember hr F i hi_not_mem
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hi_in_S : i ∈ (fiberMember hr F i hi_not_mem).val := by simp [fiberMember]
        simp [hi_in_S]
        simp [hi_not_mem] at hne
        exact hne
      · apply Subtype.ext
        simp [fiberMember, hi_not_mem]

    -- Value equality: g(S) = g(F ∪ {i}) when F = S \ {i}
    · intro S _ hne
      have hi_mem : i ∈ S.val := by by_contra h_not; simp [h_not] at hne
      simp only [hi_mem, ↓reduceIte]
      have hi_not_in_F : i ∉ S.val.erase i := Finset.notMem_erase i S.val
      rw [ite_eq_right hi_not_in_F, dite_eq_left hi_not_in_F]
      congr 1
      apply Subtype.ext
      simp [fiberMember, Finset.insert_erase hi_mem]
  -- Evaluate g on fiber members using the threshold characterization
  have g_at_fiber :
      (fun F : Slice n (r - 1) =>
        if h : i ∉ F.1 then
          g (fiberMember hr F i h)
        else 0)
      =
      (fun F : Slice n (r - 1) =>
        let T := fiberCount hr U F
        if h : i ∉ F.1 then
          (if fiberRank F i < T then ((N : ℝ) - (T : ℝ)) else (T : ℝ))
        else
          0) := by
    funext F
    classical
    by_cases hF : i ∉ F.1
    · -- For S = F ∪ {i}, g(S) counts transitions (i, b) where membership flips
      -- By threshold: S ∈ U iff rank(i) < T, and F ∪ {b} ∈ U iff rank(b) < T
      have : g (fiberMember hr F i hF)
              =
              (let T := fiberCount hr U F;
               if fiberRank F i < T then ((N : ℝ) - (T : ℝ)) else (T : ℝ)) := by
        let S := fiberMember hr F i hF
        let T := fiberCount hr U F
        unfold g
        have h_count_formula :
          (∑ ab ∈ {t ∈ transitions S | t.1 = i}.attach,
            have hmem : ab.val ∈ transitions S := by
              have := ab.property
              exact (Finset.mem_filter.mp this).1
            (indicator U S - indicator U (step S ab.val.1 ab.val.2 hmem)) ^ 2) =
          (if fiberRank F i < T then ((N : ℝ) - (T : ℝ)) else (T : ℝ)) := by
          -- `|fiberChoices F| = N` and `|{x : rank(x) < T}| = T`.
          have h_card_total : (fiberChoices F).card = N := by
            have : N = n - r + 1 := hN
            rw [this, card_fiberChoices F, Fintype.card_fin]
            omega
          have h_card_below : ((fiberChoices F).filter (fun x => fiberRank F x < T)).card = T := by
              -- {x : rank(x) < T} = {x : F ∪ {x} ∈ U} by threshold characterization
              have h_equiv : ((fiberChoices F).filter (fun x => fiberRank F x < T)) =
                ((fiberChoices F).filter (fun x => ∃ (hx : x ∉ F.val), fiberMember hr F x hx ∈ U)) := by
                ext x
                simp only [Finset.mem_filter]
                constructor
                · intro ⟨hx_in_choices, h_rank_lt⟩
                  have hx_notin : x ∉ F.val := mem_fiberChoices.mp hx_in_choices
                  constructor
                  · exact hx_in_choices
                  · use hx_notin
                    exact (leftCompressed_threshold_characterization hr U hLC F x hx_notin).mpr h_rank_lt
                · intro ⟨hx_in_choices, hx_notin, h_mem⟩
                  have hx_notin' : x ∉ F.val := mem_fiberChoices.mp hx_in_choices
                  constructor
                  · exact hx_in_choices
                  · exact (leftCompressed_threshold_characterization hr U hLC F x hx_notin').mp h_mem
              rw [h_equiv]
              have : ((fiberChoices F).filter (fun x => ∃ (hx : x ∉ F.val), fiberMember hr F x hx ∈ U)).card =
                     fiberCount hr U F := by
                classical
                unfold fiberCount
                have h_bij : ((fiberChoices F).filter (fun x => ∃ (hx : x ∉ F.val), fiberMember hr F x hx ∈ U)) =
                  ((fiberChoices F).attach.filter (fun x => fiberMember hr F x.1 (mem_fiberChoices.mp x.2) ∈ U)).map
                    ⟨fun x => x.1, fun ⟨a, ha⟩ ⟨b, hb⟩ h => Subtype.ext h⟩ := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_attach]
                  constructor
                  · intro ⟨hx_in, hx_notin, h_mem⟩
                    refine ⟨⟨x, hx_in⟩, ?_, rfl⟩
                    exact ⟨trivial, h_mem⟩
                  · intro ⟨⟨y, hy⟩, h_fib, h_eq⟩
                    simp at h_eq h_fib
                    subst h_eq
                    refine ⟨hy, mem_fiberChoices.mp hy, ?_⟩
                    exact h_fib
                rw [h_bij, Finset.card_map]
              rw [this]
          by_cases h_rank : fiberRank F i < T
          · -- S ∈ U; count b with rank ≥ T
            simp [h_rank]
            have h_card_above : ((fiberChoices F).filter (fun x => fiberRank F x ≥ T)).card = N - T := by
              -- Partition fiberChoices into rank < T and rank ≥ T
              have h_partition : (fiberChoices F) =
                ((fiberChoices F).filter (fun x => fiberRank F x < T)) ∪
                ((fiberChoices F).filter (fun x => fiberRank F x ≥ T)) := by
                ext x
                simp only [Finset.mem_union, Finset.mem_filter]
                constructor
                · intro hx
                  by_cases h : fiberRank F x < T
                  · left; exact ⟨hx, h⟩
                  · right; exact ⟨hx, Nat.le_of_not_lt h⟩
                · intro h
                  cases h with
                  | inl h => exact h.1
                  | inr h => exact h.1
              have h_disjoint : Disjoint
                ((fiberChoices F).filter (fun x => fiberRank F x < T))
                ((fiberChoices F).filter (fun x => fiberRank F x ≥ T)) := by
                rw [Finset.disjoint_iff_ne]
                intro a ha b hb
                simp only [Finset.mem_filter] at ha hb
                intro heq
                subst heq
                omega
              have h_card_sum := Finset.card_union_of_disjoint h_disjoint
              rw [← h_partition] at h_card_sum
              calc {x ∈ fiberChoices F | fiberRank F x ≥ T}.card
                  = (fiberChoices F).card - {x ∈ fiberChoices F | fiberRank F x < T}.card := by
                      rw [h_card_sum]; omega
                _ = N - T := by rw [h_card_total, h_card_below]
            -- Apply threshold lemma: sum equals |{b : rank(b) ≥ T}| = N - T
            rw [sum_fiber_transition_sq_threshold hr hrn U hLC F i hF T rfl (fiberRank F i) rfl]
            simp [h_rank]
            have h_T_le_N : T ≤ N := by
              rw [← h_card_total, ← h_card_below]
              apply Finset.card_filter_le
            rw [h_card_above]
            exact Nat.cast_sub h_T_le_N
          · -- rank(i) ≥ T: count b with rank(b) < T, which equals T
            simp [h_rank]
            rw [sum_fiber_transition_sq_threshold hr hrn U hLC F i hF T rfl (fiberRank F i) rfl]
            simp [h_rank, h_card_below]
        exact h_count_formula
      simp [hF, this]
    · simp [hF]

  have num_eval :
      ((Finset.univ : Finset (Slice n r)).sum g)
        =
      ((Finset.univ : Finset (Slice n (r - 1))).sum
        (fun F =>
          let T := fiberCount hr U F
          if h : i ∉ F.1 then
            (if fiberRank F i < T then ((N : ℝ) - (T : ℝ)) else (T : ℝ))
          else
            0)) := by
    rw [num_rewrite, g_at_fiber]

  have hCard := slice_card_energy_identity hr hrn N hN

  calc
    normalizedInfluence (indicator U) i
        = ((Finset.univ : Finset (Slice n r)).sum g)
            /
          ( (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) * (n - r : ℝ)) ) := by
            simp [hInf_def]
    _ = ( ((Finset.univ : Finset (Slice n (r - 1))).sum
            (fun F =>
              let T := fiberCount hr U F
              if h : i ∉ F.1 then
                (if fiberRank F i < T then ((N : ℝ) - (T : ℝ)) else (T : ℝ))
              else
                0)) )
          /
          ( (Fintype.card (Slice n (r - 1)) : ℝ) * ((N : ℝ) * ((N - 1) : ℝ)) ) := by
            rw [num_eval, hCard]
    _ = (1 / ((N : ℝ) * ((N - 1) : ℝ))) *
        ( ((Finset.univ : Finset (Slice n (r - 1))).sum
            (fun F =>
              let T := fiberCount hr U F
              if h : i ∉ F.1 then
                (if fiberRank F i < T then ((N : ℝ) - (T : ℝ)) else (T : ℝ))
              else
                0)) /
          (Fintype.card (Slice n (r - 1)) : ℝ) ) := by
            field_simp
    _ = (1 / ((N : ℝ) * ((N - 1) : ℝ))) *
        avg (fun F : Slice n (r - 1) =>
          let T := fiberCount hr U F
          if h : i ∉ F.1 then
            (if fiberRank F i < T then ((N : ℝ) - (T : ℝ)) else (T : ℝ))
          else
            0) := rfl

end -- noncomputable section

end Slice
