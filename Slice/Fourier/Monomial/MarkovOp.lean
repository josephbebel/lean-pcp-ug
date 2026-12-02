import Slice.Dictator.Extraction
import Slice.Fourier.CenteredValues

/-!
# The Markov operator on monomials of degree at most one

For `d ≤ 1`, a degree-`d` monomial is an eigenfunction of the Markov operator of the Johnson walk
with eigenvalue `λ_d = 1 - md/(k(m-k))` (`monomial_markovOp`), and so is the zonal function
`Z_d = zonalFunction m k d`, the sum of the degree-`d` monomials indexed by subsets of the base
set `baseSet m k` (`zonalFunction_eigenfunction`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]


/-- For a monomial `x_I` of degree `d ≤ 1`, `P x_I = (1 - md/(k(m-k))) x_I`.

A transition `S → S - a + b` (`a ∈ S`, `b ∉ S`) multiplies `x_I(S)` by `ψ_minus/ψ_plus` if
`a ∈ I, b ∉ I`, by `ψ_plus/ψ_minus` if `a ∉ I, b ∈ I`, and by `1` otherwise, where
`ψ_plus = 1 - k/m` and `ψ_minus = -k/m` are the values of a centred coordinate indicator.
For `d = 0` the sum of multipliers is `k(m-k)`; for `d = 1` counting transitions through the
single coordinate gives `k(m-k) - m`.

For `d ≥ 2` monomials are not eigenfunctions: the sum of multipliers depends on `|I ∩ S|`. -/
lemma monomial_markovOp (m k d : ℕ) (hk : 0 < k) (hkm : k < m) (I : Finset (Fin m))
    (hI : I.card = d) (hd : d ≤ 1) :
  ∀ S : Slice m k,
    markovOp (monomial I) S = (1 - (m * d : ℝ) / ((k : ℝ) * (m - k))) * monomial I S := by
  intro S

  have hk_cast : (k : ℝ) ≠ 0 := by norm_cast; omega
  have hmk_pos : 0 < m - k := by omega
  have hmk_cast : ((m - k) : ℝ) ≠ 0 := by
    intro h
    have : (m : ℝ) = (k : ℝ) := by linarith
    have : m = k := by norm_cast at this
    omega
  have h_denom : ((k : ℝ) * (m - k : ℝ)) ≠ 0 := mul_ne_zero hk_cast hmk_cast

  -- The values of `ψ_i(S)`:
  let ψ_plus : ℝ := 1 - (k : ℝ) / (m : ℝ)  -- value when i ∈ S
  let ψ_minus : ℝ := -((k : ℝ) / (m : ℝ))   -- value when i ∉ S








  have hm_pos : (0 : ℝ) < m := by norm_cast; omega
  have hm_cast : (m : ℝ) ≠ 0 := by norm_cast; omega

  have hψ_plus_ne : ψ_plus ≠ 0 := psi_plus_ne_zero hkm

  have hψ_minus_ne : ψ_minus ≠ 0 := psi_minus_ne_zero hk (Nat.lt_of_le_of_lt (Nat.zero_le k) hkm)

  have centered_in (i : Fin m) (hi : i ∈ (S : Finset _)) :
      centeredCoordIndicator i S = ψ_plus := centeredCoordIndicator_eq_psi_plus i S hi

  have centered_out (i : Fin m) (hi : i ∉ (S : Finset _)) :
      centeredCoordIndicator i S = ψ_minus := centeredCoordIndicator_eq_psi_minus i S hi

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

    by_cases ha : a ∈ I
    · by_cases hb : b ∈ I
      · -- Case `a ∈ I`, `b ∈ I`: both factors change and the changes cancel.
        have h1 : (a ∈ I ∧ b ∉ I) = False := by simp [ha, hb]
        have h2 : (a ∉ I ∧ b ∈ I) = False := by simp [ha]
        simp only [h1, h2, ↓reduceIte, one_mul]

        have ha_mem : a ∈ I := ha
        have hb_mem : b ∈ I := hb
        have hba_ne : b ≠ a := hab_ne.symm

        have eq1 : ∏ i ∈ I, centeredCoordIndicator i S =
            centeredCoordIndicator a S * (∏ i ∈ I.erase a, centeredCoordIndicator i S) := by
          rw [mul_comm, Finset.prod_erase_mul I (centeredCoordIndicator · S) ha_mem]
        have eq2 : ∏ i ∈ I.erase a, centeredCoordIndicator i S =
            centeredCoordIndicator b S * (∏ i ∈ (I.erase a).erase b, centeredCoordIndicator i S) := by
          have hb' : b ∈ I.erase a := Finset.mem_erase.mpr ⟨hba_ne, hb_mem⟩
          rw [mul_comm, Finset.prod_erase_mul (I.erase a) (centeredCoordIndicator · S) hb']

        have eq3 : ∏ i ∈ I, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S) =
            ψ_minus * (∏ i ∈ I.erase a, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S)) := by
          conv_lhs => rw [← Finset.prod_erase_mul I
            (fun i => if i = a then ψ_minus else if i = b then ψ_plus else centeredCoordIndicator i S)
            ha_mem]
          simp only [↓reduceIte, mul_comm]

        have eq4 : ∏ i ∈ I.erase a, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S) =
            ψ_plus * (∏ i ∈ (I.erase a).erase b, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S)) := by
          have hb' : b ∈ I.erase a := Finset.mem_erase.mpr ⟨hba_ne, hb_mem⟩
          conv_lhs => rw [← Finset.prod_erase_mul (I.erase a)
            (fun i => if i = a then ψ_minus else if i = b then ψ_plus else centeredCoordIndicator i S)
            hb']
          simp only [hba_ne, ↓reduceIte, mul_comm]

        have eq_rest : ∏ i ∈ (I.erase a).erase b, centeredCoordIndicator i S =
            ∏ i ∈ (I.erase a).erase b, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S) := by
          apply Finset.prod_congr rfl
          intro i hi
          have hi_era : i ∈ I.erase a := (Finset.mem_erase.mp hi).2
          have hia : i ≠ a := (Finset.mem_erase.mp hi_era).1
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          simp [hia, hib]

        calc ∏ i ∈ I, (if i = a then ψ_minus else if i = b then ψ_plus
                else centeredCoordIndicator i S)
            = ψ_minus * (ψ_plus * (∏ i ∈ (I.erase a).erase b, (if i = a then ψ_minus
                else if i = b then ψ_plus else centeredCoordIndicator i S))) := by rw [eq3, eq4]
          _ = ψ_minus * (ψ_plus * (∏ i ∈ (I.erase a).erase b, centeredCoordIndicator i S)) := by
              rw [eq_rest]
          _ = ψ_plus * ψ_minus * (∏ i ∈ (I.erase a).erase b, centeredCoordIndicator i S) := by ring
          _ = centeredCoordIndicator a S * centeredCoordIndicator b S *
              (∏ i ∈ (I.erase a).erase b, centeredCoordIndicator i S) := by
              rw [centered_in a ha_in_S, centered_out b hb_not_S]
          _ = centeredCoordIndicator a S * (centeredCoordIndicator b S *
              (∏ i ∈ (I.erase a).erase b, centeredCoordIndicator i S)) := by ring
          _ = centeredCoordIndicator a S * (∏ i ∈ I.erase a, centeredCoordIndicator i S) := by
              rw [← eq2]
          _ = ∏ i ∈ I, centeredCoordIndicator i S := by rw [← eq1]

      · -- Case: a ∈ I, b ∉ I - factor at a changes
        have h1 : (a ∈ I ∧ b ∉ I) = True := by simp [ha, hb]
        simp only [h1, ↓reduceIte]

        have ha_mem : a ∈ I := ha

        have eq1 : ∏ i ∈ I, centeredCoordIndicator i S =
            centeredCoordIndicator a S * (∏ i ∈ I.erase a, centeredCoordIndicator i S) := by
          rw [mul_comm, Finset.prod_erase_mul I (centeredCoordIndicator · S) ha_mem]

        have eq2 : ∏ i ∈ I, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S) =
            ψ_minus * (∏ i ∈ I.erase a, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S)) := by
          conv_lhs => rw [← Finset.prod_erase_mul I
            (fun i => if i = a then ψ_minus else if i = b then ψ_plus else centeredCoordIndicator i S)
            ha_mem]
          simp only [↓reduceIte, mul_comm]

        have eq_rest : ∏ i ∈ I.erase a, centeredCoordIndicator i S =
            ∏ i ∈ I.erase a, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S) := by
          apply Finset.prod_congr rfl
          intro i hi
          have hia : i ≠ a := (Finset.mem_erase.mp hi).1
          have hib : i ≠ b := fun h => hb (h ▸ (Finset.mem_erase.mp hi).2)
          simp [hia, hib]

        calc ∏ i ∈ I, (if i = a then ψ_minus else if i = b then ψ_plus
                else centeredCoordIndicator i S)
            = ψ_minus * (∏ i ∈ I.erase a, (if i = a then ψ_minus else if i = b then ψ_plus
                else centeredCoordIndicator i S)) := eq2
          _ = ψ_minus * (∏ i ∈ I.erase a, centeredCoordIndicator i S) := by rw [← eq_rest]
          _ = ψ_minus / ψ_plus * (ψ_plus * (∏ i ∈ I.erase a, centeredCoordIndicator i S)) := by
              field_simp [hψ_plus_ne]
          _ = ψ_minus / ψ_plus * (centeredCoordIndicator a S *
              (∏ i ∈ I.erase a, centeredCoordIndicator i S)) := by
              rw [centered_in a ha_in_S]
          _ = ψ_minus / ψ_plus * (∏ i ∈ I, centeredCoordIndicator i S) := by
              rw [← eq1]

    · by_cases hb : b ∈ I
      · -- Case: a ∉ I, b ∈ I - factor at b changes
        have h1 : (a ∈ I ∧ b ∉ I) = False := by simp [ha]
        have h2 : (a ∉ I ∧ b ∈ I) = True := by simp [ha, hb]
        simp only [h1, h2, ↓reduceIte]

        have hb_mem : b ∈ I := hb

        have eq1 : ∏ i ∈ I, centeredCoordIndicator i S =
            centeredCoordIndicator b S * (∏ i ∈ I.erase b, centeredCoordIndicator i S) := by
          rw [mul_comm, Finset.prod_erase_mul I (centeredCoordIndicator · S) hb_mem]

        have eq2 : ∏ i ∈ I, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S) =
            ψ_plus * (∏ i ∈ I.erase b, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S)) := by
          have hba : b ≠ a := hab_ne.symm
          conv_lhs => rw [← Finset.prod_erase_mul I
            (fun i => if i = a then ψ_minus else if i = b then ψ_plus else centeredCoordIndicator i S)
            hb_mem]
          simp only [hba, ↓reduceIte, mul_comm]

        have eq_rest : ∏ i ∈ I.erase b, centeredCoordIndicator i S =
            ∏ i ∈ I.erase b, (if i = a then ψ_minus else if i = b then ψ_plus
                    else centeredCoordIndicator i S) := by
          apply Finset.prod_congr rfl
          intro i hi
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          have hia : i ≠ a := fun h => ha (h ▸ (Finset.mem_erase.mp hi).2)
          simp [hia, hib]

        calc ∏ i ∈ I, (if i = a then ψ_minus else if i = b then ψ_plus
                else centeredCoordIndicator i S)
            = ψ_plus * (∏ i ∈ I.erase b, (if i = a then ψ_minus else if i = b then ψ_plus
                else centeredCoordIndicator i S)) := eq2
          _ = ψ_plus * (∏ i ∈ I.erase b, centeredCoordIndicator i S) := by rw [← eq_rest]
          _ = ψ_plus / ψ_minus * (ψ_minus * (∏ i ∈ I.erase b, centeredCoordIndicator i S)) := by
              field_simp [hψ_minus_ne]
          _ = ψ_plus / ψ_minus * (centeredCoordIndicator b S *
              (∏ i ∈ I.erase b, centeredCoordIndicator i S)) := by
              rw [centered_out b hb_not_S]
          _ = ψ_plus / ψ_minus * (∏ i ∈ I, centeredCoordIndicator i S) := by
              rw [← eq1]

      · -- Case: a ∉ I, b ∉ I - no factors change
        have h1 : (a ∈ I ∧ b ∉ I) = False := by simp [ha]
        have h2 : (a ∉ I ∧ b ∈ I) = False := by simp [hb]
        simp only [h1, h2, ↓reduceIte, one_mul]
        apply Finset.prod_congr rfl
        intro i hi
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
    intro ab hab
    exact prod_change ab ab.2

  let s := (I ∩ S.1).card

  -- With `s = |I ∩ S|`, the multiplier sum is
  -- `n₁ + n₄ + n₂ (ψ_minus/ψ_plus) + n₃ (ψ_plus/ψ_minus)`, where `n₁ = (k-s)(m-k-d+s)`
  -- (`a ∉ I, b ∉ I`), `n₂ = s(m-k-d+s)` (`a ∈ I, b ∉ I`),
  -- `n₃ = (k-s)(d-s)` (`a ∉ I, b ∈ I`) and `n₄ = s(d-s)` (`a, b ∈ I`). For `d ≤ 1` it equals
  -- `k(m-k) - md`.




  have multiplier_sum : ∀ (T : Slice m k),
      ∑ ab ∈ (transitions T).attach,
        (if ab.1.1 ∈ I ∧ ab.1.2 ∉ I then ψ_minus / ψ_plus
         else if ab.1.1 ∉ I ∧ ab.1.2 ∈ I then ψ_plus / ψ_minus
         else 1) =
      (k : ℝ) * (m - k) - (m : ℝ) * d := by
    intro T
    interval_cases d
    · -- Case `d = 0`: `I` is empty and every multiplier is `1`.
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      have hI_empty : I = ∅ := Finset.card_eq_zero.mp hI
      have h_all_one : ∀ ab ∈ (transitions T).attach,
          (if ab.1.1 ∈ I ∧ ab.1.2 ∉ I then ψ_minus / ψ_plus
           else if ab.1.1 ∉ I ∧ ab.1.2 ∈ I then ψ_plus / ψ_minus
           else 1) = 1 := by
        intro ab _
        simp only [hI_empty, Finset.notMem_empty, false_and, ↓reduceIte, and_false]
      rw [Finset.sum_congr rfl h_all_one]
      rw [Finset.sum_const, Finset.card_attach]
      rw [card_transitions T]
      simp only [nsmul_eq_mul, mul_one, Nat.cast_mul]
      congr 1
      exact Nat.cast_sub (le_of_lt hkm)
    · -- Case `d = 1`: `I = {i}`; the multiplier sum is `k(m-k) - m`.
      obtain ⟨i, hi_singleton⟩ := Finset.card_eq_one.mp hI
      simp only [Nat.cast_one, mul_one]

      have h_mem_I : ∀ x : Fin m, x ∈ I ↔ x = i := by
        intro x; simp only [hi_singleton, Finset.mem_singleton]

      have h_ratio1 : ψ_minus / ψ_plus = -(k : ℝ) / (m - k) := by
        simp only [ψ_minus, ψ_plus]
        field_simp [hm_cast]

      have h_ratio2 : ψ_plus / ψ_minus = -((m : ℝ) - k) / k := by
        simp only [ψ_minus, ψ_plus]
        field_simp [hm_cast]

      by_cases hi : i ∈ T.val
      case pos =>
        -- `i ∈ T`: the `m - k` transitions with `a = i` have multiplier
        -- `ψ_minus/ψ_plus = -k/(m-k)`, so the sum is `(m-k)(-k/(m-k)) + (k-1)(m-k) = k(m-k) - m`.

        have h_simp : ∀ ab ∈ (transitions T).attach,
            (if ab.1.1 ∈ I ∧ ab.1.2 ∉ I then ψ_minus / ψ_plus
             else if ab.1.1 ∉ I ∧ ab.1.2 ∈ I then ψ_plus / ψ_minus
             else 1) =
            if ab.1.1 = i then ψ_minus / ψ_plus else 1 := by
          intro ⟨⟨a, b⟩, hab⟩ _
          have hab' := mem_transitions.mp hab
          simp only [h_mem_I]
          by_cases ha : a = i
          · have hb_ne : b ≠ i := fun h => hab'.2 (h ▸ hi)
            simp [ha, hb_ne]
          · have hb_ne : b ≠ i := fun h => hab'.2 (h ▸ hi)
            simp [ha, hb_ne]

        conv_lhs => arg 2; ext ab; rw [h_simp ab (Finset.mem_attach _ ab)]

        have h_sum : ∑ ab ∈ (transitions T).attach, (if ab.1.1 = i then ψ_minus / ψ_plus else 1) =
            (m - k : ℕ) * (ψ_minus / ψ_plus) + ((k - 1) * (m - k) : ℕ) := by
          simp only [Finset.sum_attach (s := transitions T)
            (f := fun ab => if ab.1 = i then ψ_minus / ψ_plus else 1)]
          have h_part : (transitions T) =
              ((transitions T).filter (fun ab => ab.1 = i)) ∪
              ((transitions T).filter (fun ab => ab.1 ≠ i)) := by
            ext ab; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          have h_disj : Disjoint ((transitions T).filter (fun ab => ab.1 = i))
                                 ((transitions T).filter (fun ab => ab.1 ≠ i)) := by
            simp [Finset.disjoint_filter]
          rw [h_part, Finset.sum_union h_disj]
          have h1 : ∑ ab ∈ (transitions T).filter (fun ab => ab.1 = i),
                       (if ab.1 = i then ψ_minus / ψ_plus else 1) =
                    ((transitions T).filter (fun ab => ab.1 = i)).card • (ψ_minus / ψ_plus) := by
            rw [← Finset.sum_const]
            apply Finset.sum_congr rfl
            intro ab hab; simp only [Finset.mem_filter] at hab; simp [hab.2]
          have h2 : ∑ ab ∈ (transitions T).filter (fun ab => ab.1 ≠ i),
                       (if ab.1 = i then ψ_minus / ψ_plus else 1) =
                    ((transitions T).filter (fun ab => ab.1 ≠ i)).card • (1 : ℝ) := by
            rw [← Finset.sum_const]
            apply Finset.sum_congr rfl
            intro ab hab; simp only [Finset.mem_filter] at hab; simp [hab.2]
          rw [h1, h2, nsmul_eq_mul, nsmul_eq_mul, mul_one]
          have hc1 : ((transitions T).filter (fun ab => ab.1 = i)).card = m - k := by
            have h_eq : (transitions T).filter (fun ab => ab.1 = i) =
                        ({i} : Finset (Fin m)) ×ˢ (Finset.univ \ T.val) := by
              ext ⟨a, b⟩
              simp only [mem_transitions, Finset.mem_filter, Finset.mem_product,
                         Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and]
              constructor
              · intro ⟨⟨ha, hb⟩, heq⟩; exact ⟨heq, hb⟩
              · intro ⟨heq, hb⟩; exact ⟨⟨heq ▸ hi, hb⟩, heq⟩
            rw [h_eq, Finset.card_product, Finset.card_singleton, one_mul]
            simp only [Finset.card_sdiff, Finset.inter_univ,
                       Finset.card_univ, Fintype.card_fin, Slice.card_coe]
          have hc2 : ((transitions T).filter (fun ab => ab.1 ≠ i)).card = (k - 1) * (m - k) := by
            have h_eq : (transitions T).filter (fun ab => ab.1 ≠ i) =
                        (T.val.erase i) ×ˢ (Finset.univ \ T.val) := by
              ext ⟨a, b⟩
              simp only [mem_transitions, Finset.mem_filter, Finset.mem_product,
                         Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, ne_eq]
              constructor
              · intro ⟨⟨ha, hb⟩, hne⟩; exact ⟨⟨hne, ha⟩, hb⟩
              · intro ⟨⟨hne, ha⟩, hb⟩; exact ⟨⟨ha, hb⟩, hne⟩
            rw [h_eq, Finset.card_product, Finset.card_erase_of_mem hi, Slice.card_coe]
            simp only [Finset.card_sdiff, Finset.inter_univ,
                       Finset.card_univ, Fintype.card_fin, Slice.card_coe]
          rw [hc1, hc2]
        rw [h_sum, h_ratio1]
        have hmk_ne : (m : ℝ) - k ≠ 0 := by
          rw [sub_ne_zero]; intro h; norm_cast at h; omega
        field_simp [hmk_ne]
        push_cast
        rw [Nat.cast_sub (Nat.one_le_of_lt hk), Nat.cast_sub (le_of_lt hkm)]
        ring

      case neg =>
        -- `i ∉ T`: the `k` transitions with `b = i` have multiplier `ψ_plus/ψ_minus = -(m-k)/k`,
        -- so the sum is `k(-(m-k)/k) + k(m-k-1) = k(m-k) - m`.

        have h_simp : ∀ ab ∈ (transitions T).attach,
            (if ab.1.1 ∈ I ∧ ab.1.2 ∉ I then ψ_minus / ψ_plus
             else if ab.1.1 ∉ I ∧ ab.1.2 ∈ I then ψ_plus / ψ_minus
             else 1) =
            if ab.1.2 = i then ψ_plus / ψ_minus else 1 := by
          intro ⟨⟨a, b⟩, hab⟩ _
          have hab' := mem_transitions.mp hab
          simp only [h_mem_I]
          have ha_ne : a ≠ i := fun h => hi (h ▸ hab'.1)
          by_cases hb : b = i
          · simp [ha_ne, hb]
          · simp [ha_ne, hb]

        conv_lhs => arg 2; ext ab; rw [h_simp ab (Finset.mem_attach _ ab)]

        have h_sum : ∑ ab ∈ (transitions T).attach, (if ab.1.2 = i then ψ_plus / ψ_minus else 1) =
            (k : ℕ) * (ψ_plus / ψ_minus) + (k * (m - k - 1) : ℕ) := by
          simp only [Finset.sum_attach (s := transitions T)
            (f := fun ab => if ab.2 = i then ψ_plus / ψ_minus else 1)]
          have h_part : (transitions T) =
              ((transitions T).filter (fun ab => ab.2 = i)) ∪
              ((transitions T).filter (fun ab => ab.2 ≠ i)) := by
            ext ab; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          have h_disj : Disjoint ((transitions T).filter (fun ab => ab.2 = i))
                                 ((transitions T).filter (fun ab => ab.2 ≠ i)) := by
            simp [Finset.disjoint_filter]
          rw [h_part, Finset.sum_union h_disj]
          have h1 : ∑ ab ∈ (transitions T).filter (fun ab => ab.2 = i),
                       (if ab.2 = i then ψ_plus / ψ_minus else 1) =
                    ((transitions T).filter (fun ab => ab.2 = i)).card • (ψ_plus / ψ_minus) := by
            rw [← Finset.sum_const]
            apply Finset.sum_congr rfl
            intro ab hab; simp only [Finset.mem_filter] at hab; simp [hab.2]
          have h2 : ∑ ab ∈ (transitions T).filter (fun ab => ab.2 ≠ i),
                       (if ab.2 = i then ψ_plus / ψ_minus else 1) =
                    ((transitions T).filter (fun ab => ab.2 ≠ i)).card • (1 : ℝ) := by
            rw [← Finset.sum_const]
            apply Finset.sum_congr rfl
            intro ab hab; simp only [Finset.mem_filter] at hab; simp [hab.2]
          rw [h1, h2, nsmul_eq_mul, nsmul_eq_mul, mul_one]
          have hc1 : ((transitions T).filter (fun ab => ab.2 = i)).card = k := by
            have h_eq : (transitions T).filter (fun ab => ab.2 = i) =
                        T.val ×ˢ ({i} : Finset (Fin m)) := by
              ext ⟨a, b⟩
              simp only [mem_transitions, Finset.mem_filter, Finset.mem_product,
                         Finset.mem_singleton]
              constructor
              · intro ⟨⟨ha, _⟩, heq⟩; exact ⟨ha, heq⟩
              · intro ⟨ha, heq⟩; exact ⟨⟨ha, heq ▸ hi⟩, heq⟩
            rw [h_eq, Finset.card_product, Finset.card_singleton, mul_one, Slice.card_coe]
          have hc2 : ((transitions T).filter (fun ab => ab.2 ≠ i)).card = k * (m - k - 1) := by
            have h_eq : (transitions T).filter (fun ab => ab.2 ≠ i) =
                        T.val ×ˢ ((Finset.univ \ T.val).erase i) := by
              ext ⟨a, b⟩
              simp only [mem_transitions, Finset.mem_filter, Finset.mem_product,
                         Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, ne_eq]
              constructor
              · intro ⟨⟨ha, hb⟩, hne⟩; exact ⟨ha, ⟨hne, hb⟩⟩
              · intro ⟨ha, ⟨hne, hb⟩⟩; exact ⟨⟨ha, hb⟩, hne⟩
            rw [h_eq, Finset.card_product, Slice.card_coe]
            congr 1
            rw [Finset.card_erase_of_mem]
            · simp only [Finset.card_sdiff, Finset.inter_univ,
                         Finset.card_univ, Fintype.card_fin, Slice.card_coe]
            · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact hi
          rw [hc1, hc2]

        rw [h_sum, h_ratio2]
        have hk_ne : (k : ℝ) ≠ 0 := by norm_cast; omega
        have hmk_ge1 : 1 ≤ m - k := by omega
        have hkm_le : k ≤ m := le_of_lt hkm
        field_simp [hk_ne]
        push_cast
        rw [Nat.cast_sub hmk_ge1, Nat.cast_sub hkm_le]
        ring

  -- The transition sum is `(k(m-k) - md) · x_I(S)`.
  have sum_eq : ∑ ab ∈ (transitions S).attach, monomial I (step S ab.1.1 ab.1.2 ab.2) =
      ((k : ℝ) * (m - k) - (m : ℝ) * d) * monomial I S := by
    rw [sum_rewrite, multiplier_sum S]


  simp only [markovOp_def]
  rw [sum_eq]
  field_simp [h_denom]

/-- For `d ≤ 1`, the zonal function `Z_d` is an eigenfunction of `markovOp` with eigenvalue
`λ_d`: it is a sum of degree-`d` monomials, each an eigenfunction with eigenvalue
`1 - md/(k(m-k)) = λ_d` by `monomial_markovOp`. -/
lemma zonalFunction_eigenfunction (m k d : ℕ) (hk : 0 < k) (hkm : k < m) (hd : d ≤ 1) :
  ∀ S : Slice m k,
    markovOp (zonalFunction m k d) S =
    lambdaDeg m k d * zonalFunction m k d S := by
  intro S
  -- Interchange the transition and monomial sums and apply `monomial_markovOp` termwise.

  unfold zonalFunction

  let filter_set := (Finset.powerset (baseSet m k)).filter (fun I => I.card = d)

  simp only [markovOp_def]


  rw [Finset.sum_comm]

  rw [Finset.mul_sum]

  rw [Finset.mul_sum]

  apply Finset.sum_congr rfl
  intro I hI

  rw [← markovOp_def]

  have hI_props : I ∈ (Finset.powerset (baseSet m k)).filter (fun J => J.card = d) := hI
  simp only [Finset.mem_filter, Finset.mem_powerset] at hI_props
  have hI_card : I.card = d := hI_props.2

  -- For `d ≤ 1`, `d(d-1) = 0`, so `λ_d = 1 - md/(k(m-k))`.
  have h_lambda_eq : lambdaDeg m k d = 1 - (m * d : ℝ) / ((k : ℝ) * (m - k)) := by
    unfold lambdaDeg
    have h_dd1 : (d : ℝ) * (d - 1) = 0 := by interval_cases d <;> ring
    have h_eq : (m * d : ℝ) - d * (d - 1) = m * d := by rw [h_dd1]; ring
    rw [h_eq]

  rw [h_lambda_eq]
  exact monomial_markovOp m k d hk hkm I hI_card hd S



end Slice.Fourier
