import Slice.Fourier.MaxPrinciple

/-!
# Invariant functions are constant

A function on `Slice m k` fixed by the Markov operator of the Johnson walk is constant
(`markovOp_invariant_implies_constant`), by the maximum principle and connectivity of the
Johnson graph.
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- If `f` is invariant under the Markov operator (`markovOp f = f`), then `f` is constant.

At a maximum point `S`, `f(S)` is the average of `f` over the neighbours of `S`, so every
neighbour is also a maximum point (`eq_of_avg_eq_max_finset`). Induction on the symmetric
difference `sliceSymmDiff S S_max` then shows that every point attains the maximum. -/
theorem markovOp_invariant_implies_constant (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (f : Slice m k → ℝ) (hf : markovOp f = f) :
    ∃ c : ℝ, ∀ S : Slice m k, f S = c := by
  have : Nonempty (Slice m k) := ⟨⟨baseSet m k, baseSet_card m k hk hkm⟩⟩

  -- The maximum value `M` of `f`.
  let M := Finset.sup' Finset.univ Finset.univ_nonempty f
  have hM : ∃ S_max : Slice m k, f S_max = M ∧ ∀ T, f T ≤ f S_max := by
    have h_exists := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty f
    obtain ⟨S, _, hS_eq⟩ := h_exists
    exact ⟨S, hS_eq.symm, fun T => hS_eq ▸ Finset.le_sup' f (Finset.mem_univ T)⟩
  obtain ⟨S_max, hS_max_eq, hS_max_le⟩ := hM

  -- At any maximum point, every neighbour also has value `M`.
  have h_max_neighbors_eq : ∀ S : Slice m k, f S = M →
      ∀ ab : Fin m × Fin m, ∀ hab : ab ∈ transitions S, f (step S ab.1 ab.2 hab) = M := by
    intro S hS_eq_M ab hab
    -- f S = avg of f over neighbors (by invariance)
    have h_eq : markovOp f S = f S := congr_fun hf S
    simp only [markovOp_def] at h_eq

    -- The transitions set is nonempty (since k > 0 and k < m)
    have h_trans_nonempty : (transitions S).Nonempty := by
      have h_card : (transitions S).card = k * (m - k) := card_transitions S
      have h_pos : 0 < k * (m - k) := Nat.mul_pos hk (Nat.sub_pos_of_lt hkm)
      exact Finset.card_pos.mp (h_card ▸ h_pos)

    let g : (Fin m × Fin m) → ℝ := fun ab =>
      if h : ab ∈ transitions S then f (step S ab.1 ab.2 h) else 0

    -- Average of g over transitions equals f S = M
    have h_avg : (∑ ab ∈ transitions S, g ab) / (transitions S).card = M := by
      have h_sum : ∑ ab ∈ transitions S, g ab =
          ∑ ab ∈ (transitions S).attach, f (step S ab.1.1 ab.1.2 ab.2) := by
        conv_lhs => rw [← Finset.sum_attach]
        apply Finset.sum_congr rfl
        intro ab hab
        simp only [g, ab.2, dite_true]
      rw [h_sum]
      have h_card_eq : (k : ℝ) * (m - k) = (transitions S).card := by
        rw [card_transitions S]
        simp only [Nat.cast_mul, Nat.cast_sub hkm.le]
      calc (∑ ab ∈ (transitions S).attach, f (step S ab.1.1 ab.1.2 ab.2)) / (transitions S).card
          = ((k : ℝ) * (m - k))⁻¹ * ∑ ab ∈ (transitions S).attach, f (step S ab.1.1 ab.1.2 ab.2) := by
            rw [← h_card_eq]; ring
        _ = f S := h_eq
        _ = M := hS_eq_M

    -- All neighbors have f ≤ M
    have h_le : ∀ ab ∈ transitions S, g ab ≤ M := by
      intro ab hab
      simp only [g, hab, dite_true]
      calc f (step S ab.1 ab.2 _) ≤ f S_max := hS_max_le _
        _ = M := hS_max_eq

    -- By eq_of_avg_eq_max_finset, all equal M
    have h_all_eq := eq_of_avg_eq_max_finset (transitions S) h_trans_nonempty g M h_avg h_le
    have := h_all_eq ab hab
    simp only [g, hab, dite_true] at this
    exact this

  -- Every point has value `M`, by induction on the distance to `S_max`.
  have h_all_M : ∀ S : Slice m k, f S = M := by
    intro S
    induction h_ind : sliceSymmDiff S S_max using Nat.strong_induction_on generalizing S with
    | _ d ih =>
      by_cases hST : S = S_max
      · rw [hST]; exact hS_max_eq
      · -- For `S ≠ S_max`, a swap gives a neighbour `S'` closer to `S_max`.
        have h_pos : 0 < d := by rw [← h_ind]; exact sliceSymmDiff_pos_of_ne S S_max hST
        obtain ⟨a, b, ha_S, ha_not_Smax, hb_not_S, hb_Smax⟩ :=
          exists_swap_elements S S_max (h_ind ▸ h_pos)
        let S' := Slice.swap S a ha_S b hb_not_S
        -- S' is closer to S_max
        have h_lt : sliceSymmDiff S' S_max < d :=
          h_ind ▸ sliceSymmDiff_step S S_max a b ha_S ha_not_Smax hb_not_S hb_Smax
        have hf_S' : f S' = M := ih (sliceSymmDiff S' S_max) h_lt S' rfl
        -- `S` is a neighbour of the maximum point `S'` (`S = step S' b a`), so `f S = M`.
        have hb_in_S' : b ∈ (S' : Finset _) := by
          simp only [S', Slice.swap]
          exact Finset.mem_insert_self b _
        have ha_not_S' : a ∉ (S' : Finset _) := by
          simp only [S', Slice.swap, Finset.mem_insert, Finset.mem_erase]
          intro h
          rcases h with hba | ⟨hne, ha_in⟩
          · exact hb_not_S (hba ▸ ha_S)
          · exact hne rfl
        have hab' : (b, a) ∈ transitions S' := mem_transitions.mpr ⟨hb_in_S', ha_not_S'⟩
        have h_step_eq : step S' b a hab' = S := by
          apply Subtype.ext
          simp only [step, Slice.swap, S']
          ext x
          simp only [Finset.mem_insert, Finset.mem_erase]
          constructor
          · intro hx
            rcases hx with hxa | ⟨hxb, hx'⟩
            · exact hxa ▸ ha_S
            · rcases hx' with hxb' | ⟨hxa', hxS⟩
              · exact (hxb hxb').elim
              · exact hxS
          · intro hxS
            by_cases hxa : x = a
            · left; exact hxa
            · right
              constructor
              · intro hxb; rw [hxb] at hxS; exact hb_not_S hxS
              · right; exact ⟨hxa, hxS⟩
        have := h_max_neighbors_eq S' hf_S' (b, a) hab'
        rw [h_step_eq] at this
        exact this

  use M

end Slice.Fourier
