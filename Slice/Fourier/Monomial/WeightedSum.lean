import Slice.Fourier.Monomial.DegreeLeOne

/-!
# Weighted transition sum for monomials

The Markov operator of the Johnson walk on a monomial of degree `d` factors as
`monomial I S · W(|I ∩ S|) / (k(m-k))` with `W` an explicit quadratic
(`markovOpLinear_monomial_weighted_sum`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

set_option maxHeartbeats 900000
/-- The Markov operator on a monomial `x_I` with `|I| = d` factors through a quadratic weight:
  `markovOpLinear (monomial I) S = monomial I S * W(|I ∩ S|) / (k(m-k))`,
where
  `W(s) = s(d-s) + (k-s)(m-k-d+s) + r·s(m-k-d+s) + r'·(k-s)(d-s)`
with `r = ψ_minus/ψ_plus = -k/(m-k)` and `r' = ψ_plus/ψ_minus = -(m-k)/k`.

The four terms count the transitions `S → S - a + b` (`a ∈ S`, `b ∉ S`) by membership in `I`,
each weighted by the factor by which the transition multiplies `x_I(S)`:
  - `s(d-s)`: `a ∈ I ∩ S`, `b ∈ I \ S` (factor `1`);
  - `s(m-k-d+s)`: `a ∈ I ∩ S`, `b ∉ I ∪ S` (factor `r`);
  - `(k-s)(d-s)`: `a ∈ S \ I`, `b ∈ I \ S` (factor `r'`);
  - `(k-s)(m-k-d+s)`: `a ∈ S \ I`, `b ∉ I ∪ S` (factor `1`).

For `d ≤ 1`, `W(s) = k(m-k) - md` is constant, giving the eigenvalue formula; for `d ≥ 2`,
`W(s)` depends on `s = |I ∩ S|`. -/
lemma markovOpLinear_monomial_weighted_sum (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (I : Finset (Fin m)) (S : Slice m k) :
    let ψ_plus : ℝ := 1 - (k : ℝ) / m
    let ψ_minus : ℝ := -((k : ℝ) / m)
    let r : ℝ := ψ_minus / ψ_plus
    let r' : ℝ := ψ_plus / ψ_minus
    let d : ℕ := I.card
    let s : ℕ := (I ∩ S.val).card
    let W : ℝ := s * (d - s) + (k - s) * (m - k - d + s) +
                  r * s * (m - k - d + s) + r' * (k - s) * (d - s)
    markovOpLinear (monomial (k := k) I) S = monomial I S * W / ((k : ℝ) * (m - k)) := by
  intro ψ_plus ψ_minus r r' d s W
  have hk_cast : (k : ℝ) ≠ 0 := by norm_cast; omega
  have hmk_pos : 0 < m - k := by omega
  have hmk_cast : ((m : ℝ) - k) ≠ 0 := by
    rw [sub_ne_zero]
    intro h; have : m = k := by norm_cast at h
    omega
  have h_denom : ((k : ℝ) * (m - k : ℝ)) ≠ 0 := mul_ne_zero hk_cast hmk_cast
  have hm_cast : (m : ℝ) ≠ 0 := by norm_cast; omega

  have hψ_plus_ne : ψ_plus ≠ 0 := psi_plus_ne_zero hkm

  have hψ_minus_ne : ψ_minus ≠ 0 := psi_minus_ne_zero hk (Nat.lt_of_le_of_lt (Nat.zero_le k) hkm)

  have centered_in (i : Fin m) (hi : i ∈ (S : Finset _)) :
      centeredCoordIndicator i S = ψ_plus := centeredCoordIndicator_eq_psi_plus i S hi

  have centered_out (i : Fin m) (hi : i ∉ (S : Finset _)) :
      centeredCoordIndicator i S = ψ_minus := centeredCoordIndicator_eq_psi_minus i S hi

  -- A transition multiplies `x_I(S)` by `r`, `r'` or `1` according to membership in `I`.
  have prod_change : ∀ (ab : (Fin m × Fin m)) (hab : ab ∈ transitions S),
    monomial I (step S ab.1 ab.2 hab) =
      (if ab.1 ∈ I ∧ ab.2 ∉ I then ψ_minus / ψ_plus
       else if ab.1 ∉ I ∧ ab.2 ∈ I then ψ_plus / ψ_minus
       else 1) * monomial I S := by
    intro ⟨a, b⟩ hab
    unfold monomial
    simp_rw [centeredCoordIndicator_after_step m k _ a b S hab]
    have hab_mem := mem_transitions.mp hab
    have ha_in_S : a ∈ (S : Finset _) := hab_mem.1
    have hb_not_S : b ∉ (S : Finset _) := hab_mem.2
    have hab_ne : a ≠ b := fun h => hb_not_S (h ▸ ha_in_S)

    have hψ_minus_eq : -((k : ℝ) / m) = ψ_minus := by simp only [ψ_minus]
    have hψ_plus_eq : (1 : ℝ) - k / m = ψ_plus := rfl
    simp only [hψ_minus_eq, hψ_plus_eq]

    by_cases ha : a ∈ I
    · by_cases hb : b ∈ I
      · -- Case `a ∈ I`, `b ∈ I`: both factors change and the changes cancel.
        have h1 : (a ∈ I ∧ b ∉ I) = False := by simp [ha, hb]
        have h2 : (a ∉ I ∧ b ∈ I) = False := by simp [ha]
        simp only [h1, h2, ↓reduceIte, one_mul]
        have hba_ne : b ≠ a := hab_ne.symm
        have eq1 : ∏ i ∈ I, centeredCoordIndicator i S =
            centeredCoordIndicator a S * (∏ i ∈ I.erase a, centeredCoordIndicator i S) := by
          rw [mul_comm, Finset.prod_erase_mul I (centeredCoordIndicator · S) ha]
        have eq2 : ∏ i ∈ I.erase a, centeredCoordIndicator i S =
            centeredCoordIndicator b S * (∏ i ∈ (I.erase a).erase b, centeredCoordIndicator i S) := by
          have hb' : b ∈ I.erase a := Finset.mem_erase.mpr ⟨hba_ne, hb⟩
          rw [mul_comm, Finset.prod_erase_mul (I.erase a) (centeredCoordIndicator · S) hb']
        have eq3 : ∏ i ∈ I, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S) =
            ψ_minus * (∏ i ∈ I.erase a, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S)) := by
          conv_lhs => rw [← Finset.prod_erase_mul I
            (fun i => if i = a then ψ_minus else if i = b then ψ_plus else centeredCoordIndicator i S) ha]
          simp only [↓reduceIte, mul_comm]
        have eq4 : ∏ i ∈ I.erase a, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S) =
            ψ_plus * (∏ i ∈ (I.erase a).erase b, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S)) := by
          have hb' : b ∈ I.erase a := Finset.mem_erase.mpr ⟨hba_ne, hb⟩
          conv_lhs => rw [← Finset.prod_erase_mul (I.erase a)
            (fun i => if i = a then ψ_minus else if i = b then ψ_plus else centeredCoordIndicator i S) hb']
          simp only [hba_ne, ↓reduceIte, mul_comm]
        have eq_rest : ∏ i ∈ (I.erase a).erase b, centeredCoordIndicator i S =
            ∏ i ∈ (I.erase a).erase b, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S) := by
          apply Finset.prod_congr rfl; intro i hi
          have hi_era : i ∈ I.erase a := (Finset.mem_erase.mp hi).2
          have hia : i ≠ a := (Finset.mem_erase.mp hi_era).1
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          simp [hia, hib]
        calc ∏ i ∈ I, (if i = a then ψ_minus else if i = b then ψ_plus else centeredCoordIndicator i S)
            = ψ_minus * (ψ_plus * (∏ i ∈ (I.erase a).erase b, (if i = a then ψ_minus
                else if i = b then ψ_plus else centeredCoordIndicator i S))) := by rw [eq3, eq4]
          _ = ψ_minus * (ψ_plus * (∏ i ∈ (I.erase a).erase b, centeredCoordIndicator i S)) := by rw [eq_rest]
          _ = ψ_plus * ψ_minus * (∏ i ∈ (I.erase a).erase b, centeredCoordIndicator i S) := by ring
          _ = centeredCoordIndicator a S * centeredCoordIndicator b S *
              (∏ i ∈ (I.erase a).erase b, centeredCoordIndicator i S) := by
              rw [centered_in a ha_in_S, centered_out b hb_not_S]
          _ = centeredCoordIndicator a S * (centeredCoordIndicator b S *
              (∏ i ∈ (I.erase a).erase b, centeredCoordIndicator i S)) := by ring
          _ = centeredCoordIndicator a S * (∏ i ∈ I.erase a, centeredCoordIndicator i S) := by rw [← eq2]
          _ = ∏ i ∈ I, centeredCoordIndicator i S := by rw [← eq1]
      · -- Case: a ∈ I, b ∉ I - factor at a changes
        have h1 : (a ∈ I ∧ b ∉ I) = True := by simp [ha, hb]
        simp only [h1, ↓reduceIte]
        have eq1 : ∏ i ∈ I, centeredCoordIndicator i S =
            centeredCoordIndicator a S * (∏ i ∈ I.erase a, centeredCoordIndicator i S) := by
          rw [mul_comm, Finset.prod_erase_mul I (centeredCoordIndicator · S) ha]
        have eq2 : ∏ i ∈ I, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S) =
            ψ_minus * (∏ i ∈ I.erase a, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S)) := by
          conv_lhs => rw [← Finset.prod_erase_mul I
            (fun i => if i = a then ψ_minus else if i = b then ψ_plus else centeredCoordIndicator i S) ha]
          simp only [↓reduceIte, mul_comm]
        have eq_rest : ∏ i ∈ I.erase a, centeredCoordIndicator i S =
            ∏ i ∈ I.erase a, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S) := by
          apply Finset.prod_congr rfl; intro i hi
          have hia : i ≠ a := (Finset.mem_erase.mp hi).1
          have hib : i ≠ b := fun h => hb (h ▸ (Finset.mem_erase.mp hi).2)
          simp [hia, hib]
        calc ∏ i ∈ I, (if i = a then ψ_minus else if i = b then ψ_plus else centeredCoordIndicator i S)
            = ψ_minus * (∏ i ∈ I.erase a, (if i = a then ψ_minus else if i = b then ψ_plus
                else centeredCoordIndicator i S)) := eq2
          _ = ψ_minus * (∏ i ∈ I.erase a, centeredCoordIndicator i S) := by rw [← eq_rest]
          _ = ψ_minus / ψ_plus * (ψ_plus * (∏ i ∈ I.erase a, centeredCoordIndicator i S)) := by
              field_simp [hψ_plus_ne]
          _ = ψ_minus / ψ_plus * (centeredCoordIndicator a S *
              (∏ i ∈ I.erase a, centeredCoordIndicator i S)) := by rw [centered_in a ha_in_S]
          _ = ψ_minus / ψ_plus * (∏ i ∈ I, centeredCoordIndicator i S) := by rw [← eq1]
    · by_cases hb : b ∈ I
      · -- Case: a ∉ I, b ∈ I - factor at b changes
        have h1 : (a ∈ I ∧ b ∉ I) = False := by simp [ha]
        have h2 : (a ∉ I ∧ b ∈ I) = True := by simp [ha, hb]
        simp only [h1, h2, ↓reduceIte]
        have eq1 : ∏ i ∈ I, centeredCoordIndicator i S =
            centeredCoordIndicator b S * (∏ i ∈ I.erase b, centeredCoordIndicator i S) := by
          rw [mul_comm, Finset.prod_erase_mul I (centeredCoordIndicator · S) hb]
        have eq2 : ∏ i ∈ I, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S) =
            ψ_plus * (∏ i ∈ I.erase b, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S)) := by
          have hba : b ≠ a := hab_ne.symm
          conv_lhs => rw [← Finset.prod_erase_mul I
            (fun i => if i = a then ψ_minus else if i = b then ψ_plus else centeredCoordIndicator i S) hb]
          simp only [hba, ↓reduceIte, mul_comm]
        have eq_rest : ∏ i ∈ I.erase b, centeredCoordIndicator i S =
            ∏ i ∈ I.erase b, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S) := by
          apply Finset.prod_congr rfl; intro i hi
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          have hia : i ≠ a := fun h => ha (h ▸ (Finset.mem_erase.mp hi).2)
          simp [hia, hib]
        calc ∏ i ∈ I, (if i = a then ψ_minus else if i = b then ψ_plus else centeredCoordIndicator i S)
            = ψ_plus * (∏ i ∈ I.erase b, (if i = a then ψ_minus else if i = b then ψ_plus
                else centeredCoordIndicator i S)) := eq2
          _ = ψ_plus * (∏ i ∈ I.erase b, centeredCoordIndicator i S) := by rw [← eq_rest]
          _ = ψ_plus / ψ_minus * (ψ_minus * (∏ i ∈ I.erase b, centeredCoordIndicator i S)) := by
              field_simp [hψ_minus_ne]
          _ = ψ_plus / ψ_minus * (centeredCoordIndicator b S *
              (∏ i ∈ I.erase b, centeredCoordIndicator i S)) := by rw [centered_out b hb_not_S]
          _ = ψ_plus / ψ_minus * (∏ i ∈ I, centeredCoordIndicator i S) := by rw [← eq1]
      · -- Case: a ∉ I, b ∉ I - no factors change
        have h1 : (a ∈ I ∧ b ∉ I) = False := by simp [ha]
        have h2 : (a ∉ I ∧ b ∈ I) = False := by simp [hb]
        simp only [h1, h2, ↓reduceIte, one_mul]
        apply Finset.prod_congr rfl; intro i hi
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        have hib : i ≠ b := fun h => hb (h ▸ hi)
        simp [hia, hib]

  have sum_rewrite : ∑ ab ∈ (transitions S).attach, monomial I (step S ab.1.1 ab.1.2 ab.2) =
      (∑ ab ∈ (transitions S).attach,
        (if ab.1.1 ∈ I ∧ ab.1.2 ∉ I then ψ_minus / ψ_plus
         else if ab.1.1 ∉ I ∧ ab.1.2 ∈ I then ψ_plus / ψ_minus
         else 1)) * monomial I S := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ab _
    exact prod_change ab ab.2

  have hr : r = ψ_minus / ψ_plus := rfl
  have hr' : r' = ψ_plus / ψ_minus := rfl

  -- Partition the transitions into four classes by membership of `a` and `b` in `I`.

  have multiplier_sum :
      ∑ ab ∈ (transitions S).attach,
        (if ab.1.1 ∈ I ∧ ab.1.2 ∉ I then ψ_minus / ψ_plus
         else if ab.1.1 ∉ I ∧ ab.1.2 ∈ I then ψ_plus / ψ_minus
         else 1) = W := by
    let A1 := (transitions S).filter (fun ab => ab.1 ∈ I ∧ ab.2 ∈ I)      -- both in I
    let A2 := (transitions S).filter (fun ab => ab.1 ∈ I ∧ ab.2 ∉ I)      -- a in I only
    let A3 := (transitions S).filter (fun ab => ab.1 ∉ I ∧ ab.2 ∈ I)      -- b in I only
    let A4 := (transitions S).filter (fun ab => ab.1 ∉ I ∧ ab.2 ∉ I)      -- neither in I
    -- `|I ∩ S| = s`, `|I \ S| = d - s`, `|S \ I| = k - s`, `|(I ∪ S)ᶜ| = m - k - d + s`.
    have hs_bound : s ≤ k := by
      have h := Finset.card_le_card (Finset.inter_subset_right (s₁ := I) (s₂ := S.val))
      simp only [s, Slice.card_coe] at h ⊢
      exact h
    have hs_bound' : s ≤ d := by
      have h := Finset.card_le_card (Finset.inter_subset_left (s₁ := I) (s₂ := S.val))
      simp only [s, d] at h ⊢
      exact h
    have h_I_Sc : (I \ S.val).card = d - s := by
      rw [Finset.card_sdiff]
      grind
    -- |A1| = s * (d - s)
    have hc1 : A1.card = s * (d - s) := by
      have h_eq : A1 = (I ∩ S.val) ×ˢ (I \ S.val) := by
        ext ⟨a, b⟩
        simp only [A1, mem_transitions, Finset.mem_filter, Finset.mem_product,
                   Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · intro ⟨⟨ha_S, hb_nS⟩, ha_I, hb_I⟩
          exact ⟨⟨ha_I, ha_S⟩, hb_I, hb_nS⟩
        · intro ⟨⟨ha_I, ha_S⟩, hb_I, hb_nS⟩
          exact ⟨⟨ha_S, hb_nS⟩, ha_I, hb_I⟩
      rw [h_eq, Finset.card_product, h_I_Sc]
    -- |A2| = s * (m - (d + k - s)) as a Nat, which equals s * (m - k - d + s) in ℝ
    have h_Ic_Sc_card : (Iᶜ ∩ (Finset.univ \ S.val)).card = m - (d + k - s) := by
      have h_eq : Iᶜ ∩ (Finset.univ \ S.val) = Finset.univ \ (I ∪ S.val) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff,
                          Finset.mem_univ, Finset.mem_union, true_and]
        tauto
      rw [h_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp only [Finset.card_univ, Fintype.card_fin]
      have h_I_union : (I ∪ S.val).card = d + k - s := by
        have := Finset.card_union_add_card_inter I S.val
        simp only [s, d, Slice.card_coe] at this ⊢; omega
      rw [h_I_union]
    have h_dks_le_m : d + k - s ≤ m := by
      have := Finset.card_le_card (Finset.subset_univ (I ∪ S.val))
      simp only [Finset.card_univ, Fintype.card_fin] at this
      have h_I_union : (I ∪ S.val).card = d + k - s := by
        have := Finset.card_union_add_card_inter I S.val
        simp only [s, d, Slice.card_coe] at this ⊢; omega
      rw [h_I_union] at this; exact this
    have hdk_s : d + k ≥ s := le_trans hs_bound' (Nat.le_add_right d k)
    have h_card_real : ((Iᶜ ∩ (Finset.univ \ S.val)).card : ℝ) = ↑m - ↑k - ↑d + ↑s := by
      rw [h_Ic_Sc_card]
      rw [Nat.cast_sub h_dks_le_m, Nat.cast_sub hdk_s, Nat.cast_add]
      ring
    have hc2 : (A2.card : ℝ) = ↑s * (↑m - ↑k - ↑d + ↑s) := by
      have h_eq : A2 = (I ∩ S.val) ×ˢ (Iᶜ ∩ (Finset.univ \ S.val)) := by
        ext ⟨a, b⟩
        simp only [A2, mem_transitions, Finset.mem_filter, Finset.mem_product,
                   Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      rw [h_eq, Finset.card_product]
      simp only [Nat.cast_mul, h_card_real, s]
    -- |A3| = (k - s) * (d - s)
    have hc3 : A3.card = (k - s) * (d - s) := by
      have h_eq : A3 = (Iᶜ ∩ S.val) ×ˢ (I \ S.val) := by
        ext ⟨a, b⟩
        simp only [A3, mem_transitions, Finset.mem_filter, Finset.mem_product,
                   Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff]
        tauto
      rw [h_eq, Finset.card_product, h_I_Sc]
      have h_Ic_S : (Iᶜ ∩ S.val).card = k - s := by
        have h_eq : Iᶜ ∩ S.val = S.val \ I := by
          ext x; simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff]; tauto
        rw [h_eq, Finset.card_sdiff]
        simp only [s, Slice.card_coe]
      rw [h_Ic_S]
    -- |A4| = (k - s) * (m - (d + k - s)) as Nat, equals (k - s) * (m - k - d + s) in ℝ
    have hc4 : (A4.card : ℝ) = ↑(k - s) * (↑m - ↑k - ↑d + ↑s) := by
      have h_eq : A4 = (Iᶜ ∩ S.val) ×ˢ (Iᶜ ∩ (Finset.univ \ S.val)) := by
        ext ⟨a, b⟩
        simp only [A4, mem_transitions, Finset.mem_filter, Finset.mem_product,
                   Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      rw [h_eq, Finset.card_product]
      have h_Ic_S : (Iᶜ ∩ S.val).card = k - s := by
        have h_eq : Iᶜ ∩ S.val = S.val \ I := by
          ext x; simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff]; tauto
        rw [h_eq, Finset.card_sdiff]
        simp only [s, Slice.card_coe]
      simp only [Nat.cast_mul, h_card_real, h_Ic_S]
    have h_partition : transitions S = A1 ∪ A2 ∪ A3 ∪ A4 := by
      ext ⟨a, b⟩
      simp only [A1, A2, A3, A4, Finset.mem_union, Finset.mem_filter]
      tauto
    have h_disj12 : Disjoint A1 A2 := by simp [A1, A2, Finset.disjoint_filter]; tauto
    have h_disj34 : Disjoint A3 A4 := by simp [A3, A4, Finset.disjoint_filter]; tauto
    have h_disj12_34 : Disjoint (A1 ∪ A2) (A3 ∪ A4) := by
      simp only [A1, A2, A3, A4, Finset.disjoint_union_left, Finset.disjoint_union_right,
                 Finset.disjoint_filter]; constructor <;> (constructor <;> tauto)
    have h_disj123_4 : Disjoint (A1 ∪ A2 ∪ A3) A4 := by
      simp only [A1, A2, A3, A4, Finset.disjoint_union_left, Finset.disjoint_filter]
      constructor; constructor <;> tauto; tauto
    have h_sum_attach : ∑ ab ∈ (transitions S).attach,
        (if ab.val.1 ∈ I ∧ ab.val.2 ∉ I then ψ_minus / ψ_plus
         else if ab.val.1 ∉ I ∧ ab.val.2 ∈ I then ψ_plus / ψ_minus else (1 : ℝ)) =
        ∑ ab ∈ transitions S,
        (if ab.1 ∈ I ∧ ab.2 ∉ I then ψ_minus / ψ_plus
         else if ab.1 ∉ I ∧ ab.2 ∈ I then ψ_plus / ψ_minus else 1) := by
      convert Finset.sum_attach (transitions S) _ using 2
      simp only
    rw [h_sum_attach, h_partition]
    have h_disj12_3 : Disjoint (A1 ∪ A2) A3 := by
      rw [Finset.disjoint_iff_ne]
      intro x hx y hy hxy
      simp only [A1, A2, A3, Finset.mem_union, Finset.mem_filter] at hx hy
      rcases hx with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> { rw [hxy] at h1; exact hy.2.1 h1 }
    rw [Finset.sum_union h_disj123_4, Finset.sum_union h_disj12_3, Finset.sum_union h_disj12]
    -- On each class the factor is constant: `1`, `r`, `r'`, `1`.
    have sum_A1 : ∑ ab ∈ A1, (if ab.1 ∈ I ∧ ab.2 ∉ I then ψ_minus / ψ_plus
         else if ab.1 ∉ I ∧ ab.2 ∈ I then ψ_plus / ψ_minus else 1) = (A1.card : ℝ) := by
      have h : ∀ ab ∈ A1, (if ab.1 ∈ I ∧ ab.2 ∉ I then ψ_minus / ψ_plus
           else if ab.1 ∉ I ∧ ab.2 ∈ I then ψ_plus / ψ_minus else (1 : ℝ)) = 1 := by
        intro ab hab
        simp only [A1, Finset.mem_filter] at hab
        simp [hab.2.1, hab.2.2]
      rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one]
    have sum_A2 : ∑ ab ∈ A2, (if ab.1 ∈ I ∧ ab.2 ∉ I then ψ_minus / ψ_plus
         else if ab.1 ∉ I ∧ ab.2 ∈ I then ψ_plus / ψ_minus else 1) = (A2.card : ℝ) * r := by
      have h : ∀ ab ∈ A2, (if ab.1 ∈ I ∧ ab.2 ∉ I then ψ_minus / ψ_plus
           else if ab.1 ∉ I ∧ ab.2 ∈ I then ψ_plus / ψ_minus else 1) = r := by
        intro ab hab
        simp only [A2, Finset.mem_filter] at hab
        simp [hab.2.1, hab.2.2, r]
      rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
    have sum_A3 : ∑ ab ∈ A3, (if ab.1 ∈ I ∧ ab.2 ∉ I then ψ_minus / ψ_plus
         else if ab.1 ∉ I ∧ ab.2 ∈ I then ψ_plus / ψ_minus else 1) = (A3.card : ℝ) * r' := by
      have h : ∀ ab ∈ A3, (if ab.1 ∈ I ∧ ab.2 ∉ I then ψ_minus / ψ_plus
           else if ab.1 ∉ I ∧ ab.2 ∈ I then ψ_plus / ψ_minus else 1) = r' := by
        intro ab hab
        simp only [A3, Finset.mem_filter] at hab
        simp [hab.2.1, hab.2.2, r']
      rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
    have sum_A4 : ∑ ab ∈ A4, (if ab.1 ∈ I ∧ ab.2 ∉ I then ψ_minus / ψ_plus
         else if ab.1 ∉ I ∧ ab.2 ∈ I then ψ_plus / ψ_minus else 1) = (A4.card : ℝ) := by
      have h : ∀ ab ∈ A4, (if ab.1 ∈ I ∧ ab.2 ∉ I then ψ_minus / ψ_plus
           else if ab.1 ∉ I ∧ ab.2 ∈ I then ψ_plus / ψ_minus else (1 : ℝ)) = 1 := by
        intro ab hab
        simp only [A4, Finset.mem_filter] at hab
        simp [hab.2.1, hab.2.2]
      rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [sum_A1, sum_A2, sum_A3, sum_A4, hc1, hc2, hc3, hc4]
    -- `s(d-s) + s(m-k-d+s) r + (k-s)(d-s) r' + (k-s)(m-k-d+s) = W`.
    simp only [W, r, r']
    rw [show (↑(s * (d - s)) : ℝ) = ↑s * ↑(d - s) from Nat.cast_mul _ _]
    rw [show (↑((k - s) * (d - s)) : ℝ) = ↑(k - s) * ↑(d - s) from Nat.cast_mul _ _]
    rw [show (↑(d - s) : ℝ) = ↑d - ↑s from Nat.cast_sub hs_bound']
    rw [show (↑(k - s) : ℝ) = ↑k - ↑s from Nat.cast_sub hs_bound]
    field_simp [hψ_plus_ne, hψ_minus_ne]
    ring

  simp only [markovOpLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_rewrite, multiplier_sum]
  field_simp [h_denom]


end Slice.Fourier
