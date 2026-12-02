import PCP.DinurHarsha.Preliminaries
import Probability.Events.Bonferroni
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Code list-decoding bound (Dinur–Harsha, Fact 5.5)

This file formalises Fact 5.5 of Dinur–Harsha, *Composition of low-error
2-query PCPs using decodable PCPs*: a code `C ⊆ σ^k` with relative distance
at least `1 - δ` admits at most `2/η` codewords agreeing with any fixed
word `w` on at least `η` fraction of the coordinates, provided
`η > 2 √δ` (`fact_5_5`).

The analytic core is a truncated Bonferroni lower bound
`Pr[⋃ A_c] ≥ Σ Pr[A_c] − ½ Σ_{(c,c') ∈ S.offDiag} Pr[A_c ∧ A_{c'}]`
(`Probability.eventProb_exists_ge_sum_sub_offDiag`, in `Probability.Events.Bonferroni`).
Its pointwise inequality `n − n(n−1)/2 ≤ [n ≥ 1]` is applied to the count of codewords
matching at a point.
-/

namespace PCP.DinurHarsha
section

open scoped BigOperators

noncomputable section


/-! ## Codes and the η-list -/

variable {σ : Type*}

/--
A finite set of codewords `C ⊆ ι → σ` has **maximum pairwise agreement `δ`**
(equivalently, relative distance at least `1 − δ`) if any two distinct
codewords agree on at most `δ`-fraction of the coordinates.
-/
def IsCode [Fintype ι] (C : Finset (ι → σ)) (δ : ℝ) : Prop :=
  ∀ ⦃c₁⦄, c₁ ∈ C → ∀ ⦃c₂⦄, c₂ ∈ C → c₁ ≠ c₂ → agrPair c₁ c₂ ≤ δ

/--
The **η-list** of `w` w.r.t. `C`: codewords agreeing with `w` on at least
an `η`-fraction of coordinates.
-/
def ηList [Fintype ι] (C : Finset (ι → σ)) (w : ι → σ) (η : ℝ) :
    Finset (ι → σ) := by
  classical
  exact C.filter (fun c => η ≤ agrPair w c)

/-! ## Numerical bound used in Fact 5.5 -/

/--
The numerical heart of Fact 5.5: for `l > 2/η`, `l − 1 ≤ 2/η`, and
`4δ < η²`, we have `lη − l(l − 1)δ / 2 > 1`.

Together with the truncated Bonferroni inequality, this contradicts
`Pr[…] ≤ 1`.
-/
private lemma fact_5_5_numerical {l : ℕ} {η δ : ℝ}
    (hη : 0 < η) (hδη : 4 * δ < η ^ 2)
    (hl_pos : 0 < l)
    (hl_gt : (2 : ℝ) / η < l) (hl_le : (l : ℝ) - 1 ≤ 2 / η) :
    1 < (l : ℝ) * η - (l : ℝ) * ((l : ℝ) - 1) * δ / 2 := by
  have hL : (0 : ℝ) < l := by exact_mod_cast hl_pos
  have hLm1 : (0 : ℝ) ≤ (l : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl_pos
    linarith
  -- `lη > 2` and `(l − 1)η ≤ 2`.
  have hlη_gt_2 : (2 : ℝ) < (l : ℝ) * η := by
    have h := mul_lt_mul_of_pos_right hl_gt hη
    rwa [div_mul_cancel₀ _ hη.ne'] at h
  have hLm1_η_le_2 : ((l : ℝ) - 1) * η ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hl_le hη.le
    rwa [div_mul_cancel₀ _ hη.ne'] at h
  -- `l(l − 1)·η ≤ 2l`.
  have h_lLm1_η_le : (l : ℝ) * ((l : ℝ) - 1) * η ≤ (l : ℝ) * 2 := by
    have h := mul_le_mul_of_nonneg_left hLm1_η_le_2 hL.le
    nlinarith
  -- `l(l − 1)·η² ≤ 2 l η`.
  have h_lLm1_η_sq : (l : ℝ) * ((l : ℝ) - 1) * η ^ 2 ≤ (l : ℝ) * 2 * η := by
    have h := mul_le_mul_of_nonneg_right h_lLm1_η_le hη.le
    nlinarith [sq_nonneg η]
  -- `4 · l(l − 1) · δ ≤ l(l − 1) · η²`.
  have h_pair_nn : (0 : ℝ) ≤ (l : ℝ) * ((l : ℝ) - 1) :=
    mul_nonneg hL.le hLm1
  have h_4lLm1δ : 4 * ((l : ℝ) * ((l : ℝ) - 1) * δ) ≤
      (l : ℝ) * ((l : ℝ) - 1) * η ^ 2 := by
    nlinarith [h_pair_nn, hδη]
  -- Chain: `4 · l(l − 1)δ ≤ 2 l η`.
  have h_4lLm1δ_le_2lη :
      4 * ((l : ℝ) * ((l : ℝ) - 1) * δ) ≤ 2 * (l : ℝ) * η := by
    calc 4 * ((l : ℝ) * ((l : ℝ) - 1) * δ)
        ≤ (l : ℝ) * ((l : ℝ) - 1) * η ^ 2 := h_4lLm1δ
      _ ≤ (l : ℝ) * 2 * η := h_lLm1_η_sq
      _ = 2 * (l : ℝ) * η := by ring
  -- Now `1 < lη − l(l − 1)δ/2`: from `lη > 2` and `4·l(l − 1)δ ≤ 2 l η`.
  linarith [hlη_gt_2, h_4lLm1δ_le_2lη]

/-! ## The list-decoding bound -/

/--
**Fact 5.5 (Dinur–Harsha).** If `C ⊆ ι → σ` is a code with maximum
pairwise agreement `δ` and `2 √δ < η`, then for every word `w : ι → σ`,
the η-list of `w` has at most `2/η` codewords.
-/
theorem fact_5_5 [Fintype ι] [Nonempty ι] [DecidableEq σ]
    {C : Finset (ι → σ)} {δ η : ℝ}
    (hC : IsCode C δ) (hδ : 0 ≤ δ) (hηpos : 0 < η)
    (hη : 2 * Real.sqrt δ < η) (w : ι → σ) :
    ((ηList C w η).card : ℝ) ≤ 2 / η := by
  classical
  set ηL := ηList C w η with hηL_def
  -- Convert `2 √δ < η` to `4 δ < η²`.
  have hδη : 4 * δ < η ^ 2 := by
    have hsqδ : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ
    have hsq_lt : (2 * Real.sqrt δ) ^ 2 < η ^ 2 := by
      have h_2sqδ_nn : 0 ≤ 2 * Real.sqrt δ := by positivity
      exact pow_lt_pow_left₀ hη h_2sqδ_nn (by norm_num)
    have : (2 * Real.sqrt δ) ^ 2 = 4 * δ := by
      rw [mul_pow, hsqδ]
      norm_num
    linarith
  -- Suppose for contradiction that `(ηL.card : ℝ) > 2/η`.
  by_contra h_too_big
  replace h_too_big : (2 : ℝ) / η < (ηL.card : ℝ) := not_le.mp h_too_big
  -- Choose `l = ⌊2/η⌋ + 1`.
  set l : ℕ := Nat.floor (2 / η) + 1 with hl_def
  have h2η_nn : (0 : ℝ) ≤ 2 / η := by positivity
  have h_floor_le : ((Nat.floor (2 / η) : ℕ) : ℝ) ≤ 2 / η := Nat.floor_le h2η_nn
  have h_lt_floor_add_one : (2 : ℝ) / η < (Nat.floor (2 / η) : ℕ) + 1 :=
    Nat.lt_floor_add_one _
  have hl_gt : (2 : ℝ) / η < (l : ℝ) := by
    rw [hl_def]; push_cast; linarith
  have hl_le : (l : ℝ) - 1 ≤ 2 / η := by
    rw [hl_def]; push_cast; linarith
  have hl_pos : 0 < l := by
    rw [hl_def]; exact Nat.succ_pos _
  -- `ηL.card ≥ l`: derived from `(ηL.card : ℝ) > 2 / η` and `l - 1 ≤ 2 / η`.
  have hl_le_card : l ≤ ηL.card := by
    -- From `(ηL.card : ℝ) > 2 / η ≥ l - 1`, hence `ηL.card > l - 1`, so `ηL.card ≥ l`.
    have h_card_gt : ((l : ℝ) - 1) < (ηL.card : ℝ) := by linarith
    have h_card_gt' : (Nat.floor (2 / η) : ℝ) < (ηL.card : ℝ) := by
      rw [hl_def] at h_card_gt; push_cast at h_card_gt; linarith
    have : Nat.floor (2 / η) < ηL.card := by exact_mod_cast h_card_gt'
    omega
  -- Choose a sublist `T ⊆ ηL` of size exactly `l`.
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hl_le_card
  -- Each `c ∈ T` has `agrPair w c ≥ η` and lies in `C`.
  have hT_subC : T ⊆ C := by
    intro c hcT
    have hcηL : c ∈ ηL := hT_sub hcT
    rw [hηL_def, ηList] at hcηL
    exact (Finset.mem_filter.mp hcηL).1
  have hT_high_agr : ∀ c ∈ T, η ≤ agrPair w c := by
    intro c hcT
    have hcηL : c ∈ ηL := hT_sub hcT
    rw [hηL_def, ηList] at hcηL
    exact (Finset.mem_filter.mp hcηL).2
  -- Σ_{c ∈ T} agrPair w c ≥ l · η.
  have h_sum_lower : (l : ℝ) * η ≤ ∑ c ∈ T, agrPair w c := by
    have : (∑ _c ∈ T, η) ≤ ∑ c ∈ T, agrPair w c :=
      Finset.sum_le_sum (fun c hcT => hT_high_agr c hcT)
    rw [Finset.sum_const, nsmul_eq_mul, hT_card] at this
    exact this
  -- For (c, c') ∈ T.offDiag, `Pr[w = c ∧ w = c'] ≤ agrPair c c' ≤ δ`.
  have h_pair_bound : ∀ p ∈ T.offDiag,
      Probability.eventProb (fun i : ι => w i = p.1 i ∧ w i = p.2 i) ≤ δ := by
    intro p hp
    rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hpne⟩
    have h_event_le_agrPair :
        Probability.eventProb (fun i : ι => w i = p.1 i ∧ w i = p.2 i) ≤
          Probability.eventProb (fun i : ι => p.1 i = p.2 i) := by
      apply Probability.eventProb_mono
      intro i ⟨h1, h2⟩
      exact h1.symm.trans h2
    have h_agrPair_eq : Probability.eventProb (fun i : ι => p.1 i = p.2 i) =
        agrPair p.1 p.2 := rfl
    have h_p1C : p.1 ∈ C := hT_subC hp1
    have h_p2C : p.2 ∈ C := hT_subC hp2
    have h_agrPair_le_δ : agrPair p.1 p.2 ≤ δ := hC h_p1C h_p2C hpne
    linarith
  -- Σ_{p ∈ T.offDiag} eventProb (...) ≤ |T.offDiag| · δ = l (l - 1) · δ.
  have h_pairs_sum_le :
      (∑ p ∈ T.offDiag,
          Probability.eventProb (fun i : ι => w i = p.1 i ∧ w i = p.2 i))
        ≤ (T.offDiag.card : ℝ) * δ := by
    have hbound :
        (∑ p ∈ T.offDiag,
            Probability.eventProb (fun i : ι => w i = p.1 i ∧ w i = p.2 i))
          ≤ ∑ _p ∈ T.offDiag, δ :=
      Finset.sum_le_sum (fun p hp => h_pair_bound p hp)
    rw [Finset.sum_const, nsmul_eq_mul] at hbound
    exact hbound
  -- Apply truncated Bonferroni to the sublist `T`.
  have h_bonferroni :=
    Probability.eventProb_exists_ge_sum_sub_offDiag T (fun c i => w i = c i)
  -- The probability is at most 1.
  have h_le_one :
      Probability.eventProb (fun i : ι => ∃ c ∈ T, w i = c i) ≤ 1 := by
    classical
    unfold Probability.eventProb Probability.avg
    rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
    refine le_trans (Finset.sum_le_sum (s := Finset.univ)
      (g := fun _ : ι => (1 : ℝ)) (fun ω _ => ?_)) ?_
    · split_ifs <;> linarith
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  -- Plug everything in to derive `lη − l(l−1)δ/2 ≤ 1`, contradicting `> 1`.
  have h_offDiag_real :
      (T.offDiag.card : ℝ) = (T.card : ℝ) * ((T.card : ℝ) - 1) :=
    Probability.offDiag_card_real T
  -- Combine to get `l η − l (l − 1) δ / 2 ≤ 1`.
  have h_combined : (l : ℝ) * η - (l : ℝ) * ((l : ℝ) - 1) * δ / 2 ≤ 1 := by
    have h1 := h_bonferroni
    have h_agrPair_eq : ∀ c, Probability.eventProb (fun i : ι => w i = c i) = agrPair w c := by
      intro c
      rfl
    simp_rw [h_agrPair_eq] at h1
    have h2 : (l : ℝ) * η - ((T.offDiag.card : ℝ) * δ) / 2 ≤
        ∑ c ∈ T, agrPair w c -
          (∑ p ∈ T.offDiag,
            Probability.eventProb (fun i : ι => w i = p.1 i ∧ w i = p.2 i)) / 2 := by
      have hδ_ne : (2 : ℝ) ≠ 0 := by norm_num
      linarith [h_sum_lower, h_pairs_sum_le]
    have h3 : (l : ℝ) * η - ((T.offDiag.card : ℝ) * δ) / 2 ≤ 1 := by
      linarith [h1, h2, h_le_one]
    have hT_card_l : (T.card : ℝ) = l := by
      exact_mod_cast hT_card
    rw [h_offDiag_real, hT_card_l] at h3
    exact h3
  -- Numerical contradiction.
  have h_num := fact_5_5_numerical hηpos hδη hl_pos hl_gt hl_le
  linarith

end

end
end PCP.DinurHarsha
