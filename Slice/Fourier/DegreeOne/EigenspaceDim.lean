import Slice.Fourier.Monomial.Coefficients
import Slice.Johnson.SpectralBounds

/-!
# Conditional expectations of degree-one eigenfunctions

The conditional expectations `A_i(f) = E[f(S) | i ∈ S]` and `B_i(f) = E[f(S) | i ∉ S]` on
`Slice m k`, the decomposition `E[f] = (k/m) A_i + ((m-k)/m) B_i`, and the relations they
satisfy for a mean-zero function. The main result is
`eigenfunction_ortho_from_condExpect_zero`: if `f` is a `λ₁`-eigenfunction and every `B_i(f)`
vanishes, then `f` has mean zero, every `A_i(f)` vanishes, and `f` is orthogonal to every
centered indicator.
-/

open scoped Slice.Markov
noncomputable section

namespace Slice.Fourier
open Probability

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]


section EigenspaceDimension

variable (m k : ℕ) (hk : 0 < k) (hkm : k < m)

/-- The conditional expectation `A_i(f) = E[f(S) | i ∈ S]` of `f` over the slices containing
`i`. -/
noncomputable def condExpect_in (i : Fin m) (f : Slice m k → ℝ) : ℝ :=
  avgOn ((Finset.univ : Finset (Slice m k)).filter (fun S => i ∈ S.1)) f

/-- The conditional expectation `B_i(f) = E[f(S) | i ∉ S]` of `f` over the slices not
containing `i`. -/
noncomputable def condExpect_out (i : Fin m) (f : Slice m k → ℝ) : ℝ :=
  avgOn ((Finset.univ : Finset (Slice m k)).filter (fun S => i ∉ S.1)) f

/-- For `0 < k < m`, `E[f] = (k/m) A_i(f) + ((m-k)/m) B_i(f)`. -/
lemma avg_eq_weighted_condExpect (hk' : 0 < k) (hkm' : k < m) (i : Fin m) (f : Slice m k → ℝ) :
    avg f = (k : ℝ) / m * condExpect_in m k i f +
            ((m - k) : ℝ) / m * condExpect_out m k i f := by
  classical
  have : Nonempty (Slice m k) := by
    have h_choose_pos : 0 < Nat.choose m k := Nat.choose_pos (le_of_lt hkm')
    exact Fintype.card_pos_iff.mp (by rw [Fintype.card_finset_len]; simp; exact h_choose_pos)

  -- `avg f = avgOn univ f`
  have h_avg_eq_avgOn : avg f = avgOn (Finset.univ : Finset (Slice m k)) f := by
    unfold avg avgOn
    have h_card_ne : Fintype.card (Slice m k) ≠ 0 := Fintype.card_ne_zero
    simp only [Finset.card_univ, h_card_ne, ↓reduceDIte]

  -- Split the average along `i ∈ S`
  rw [h_avg_eq_avgOn]
  rw [avgOn_filter_add_compl (Finset.univ : Finset (Slice m k)) (fun S => i ∈ S.1) f]

  unfold condExpect_in condExpect_out

  congr 1 <;> congr 1

  · -- `|{S : i ∈ S}| / |Ω| = C(m-1, k-1) / C(m, k) = k/m`
    have h_card_in := card_slices_containing (n := m) (m := k) hk' i
    have h_card_total : (Finset.univ : Finset (Slice m k)).card = Nat.choose m k := by
      rw [Finset.card_univ, Fintype.card_finset_len]; simp
    rw [h_card_in, h_card_total]
    -- `m · C(m-1, k-1) = k · C(m, k)`
    have h_binomial : k * Nat.choose m k = m * Nat.choose (m - 1) (k - 1) := by
      have h_m_pos : 0 < m := Nat.lt_of_lt_of_le hk' (Nat.le_of_lt hkm')
      rw [Probability.choose_mul_eq_of_pos h_m_pos hk', Nat.mul_comm]
    have h_choose_pos : 0 < Nat.choose m k := Nat.choose_pos (le_of_lt hkm')
    have h_m_pos : 0 < m := Nat.lt_of_lt_of_le hk' (Nat.le_of_lt hkm')
    have h_binomial_real : (k : ℝ) * (Nat.choose m k : ℝ) = (m : ℝ) * (Nat.choose (m - 1) (k - 1) : ℝ) := by
      exact_mod_cast h_binomial
    field_simp
    linarith

  -- `|{S : i ∉ S}| / |Ω| = C(m-1, k) / C(m, k) = (m-k)/m`
  · have h_card_out := card_slices_not_containing (n := m) (m := k) hkm' i
    have h_card_total : (Finset.univ : Finset (Slice m k)).card = Nat.choose m k := by
      rw [Finset.card_univ, Fintype.card_finset_len]; simp
    rw [h_card_out, h_card_total]
    -- `(m-k) · C(m, k) = m · C(m-1, k)`, from Pascal's rule and `k · C(m, k) = m · C(m-1, k-1)`
    have h_binomial2 : (m - k) * Nat.choose m k = m * Nat.choose (m - 1) k := by
      -- Pascal's identity: C(m, k) = C(m-1, k-1) + C(m-1, k)
      have h_pascal : Nat.choose m k = Nat.choose (m - 1) (k - 1) + Nat.choose (m - 1) k := by
        have h := Nat.choose_succ_left (m - 1) k hk'
        rw [Nat.sub_add_cancel (Nat.one_le_of_lt hkm')] at h
        exact h
      -- k * C(m, k) = m * C(m-1, k-1)
      have h_k_rel : k * Nat.choose m k = m * Nat.choose (m - 1) (k - 1) := by
        rw [Probability.choose_mul_eq_of_pos (Nat.one_le_of_lt hkm') hk', Nat.mul_comm]
      -- m * C(m-1, k) = m * C(m, k) - m * C(m-1, k-1)
      --              = m * C(m, k) - k * C(m, k)
      --              = (m - k) * C(m, k)
      have hkm_le : k ≤ m := le_of_lt hkm'
      have h_mul_pascal : m * Nat.choose m k = m * Nat.choose (m - 1) (k - 1) + m * Nat.choose (m - 1) k := by
        rw [h_pascal]; ring
      have h_m_eq : m * Nat.choose m k = k * Nat.choose m k + m * Nat.choose (m - 1) k := by
        rw [h_mul_pascal, h_k_rel]
      -- k ≤ m implies k * C ≤ m * C, so we can use Nat.sub
      have h_k_le_m_mul : k * Nat.choose m k ≤ m * Nat.choose m k := by
        apply Nat.mul_le_mul_right; exact hkm_le
      rw [Nat.sub_mul, h_m_eq]
      omega
    have h_choose_pos : 0 < Nat.choose m k := Nat.choose_pos (le_of_lt hkm')
    have h_m_pos : 0 < m := Nat.lt_of_lt_of_le hk' (Nat.le_of_lt hkm')
    have h_binomial2_real : ((m : ℝ) - (k : ℝ)) * (Nat.choose m k : ℝ) = (m : ℝ) * (Nat.choose (m - 1) k : ℝ) := by
      have hkm_le : k ≤ m := le_of_lt hkm'
      have h_sub_cast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hkm_le
      rw [← h_sub_cast]
      exact_mod_cast h_binomial2
    field_simp
    linarith

/-- For `0 < k < m` and `f` of mean zero, `k A_i(f) + (m - k) B_i(f) = 0`. -/
lemma eigenfunction_mean_zero_relation (hk' : 0 < k) (hkm' : k < m) (i : Fin m) (f : Slice m k → ℝ)
    (hf_mean : avg f = 0) :
    (k : ℝ) * condExpect_in m k i f + ((m - k) : ℝ) * condExpect_out m k i f = 0 := by
  have h := avg_eq_weighted_condExpect m k hk' hkm' i f
  rw [hf_mean] at h
  have hm : (m : ℝ) ≠ 0 := by
    have : 0 < m := Nat.lt_of_lt_of_le hk' (Nat.le_of_lt hkm')
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp this)
  field_simp at h
  linarith


/-- For `0 < k < m` and `f` of mean zero, `B_i(f) = -(k/(m-k)) A_i(f)`. -/
lemma eigenfunction_condExpect_relation (hk' : 0 < k) (hkm' : k < m) (i : Fin m) (f : Slice m k → ℝ)
    (hf_mean : avg f = 0) :
    condExpect_out m k i f = -(k : ℝ) / (m - k) * condExpect_in m k i f := by
  have h_rel := eigenfunction_mean_zero_relation m k hk' hkm' i f hf_mean
  have hmk_ne : (m : ℝ) - (k : ℝ) ≠ 0 := by
    have h_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) :=
      sub_pos.mpr (by exact_mod_cast hkm')
    exact ne_of_gt h_pos
  have h_solve : condExpect_out m k i f = -(k : ℝ) / (m - k) * condExpect_in m k i f := by
    have h_sub : ((m - k) : ℕ) = m - k := rfl
    have h_cast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hkm')]
    field_simp at h_rel ⊢
    linarith
  exact h_solve

/-- For `k < m` and `f` of mean zero: if `f` is orthogonal to the centered indicator
`ψ_i = 1_{i ∈ S} - k/m`, then `A_i(f) = 0`. Indeed `⟨f, ψ_i⟩ = (1/|Ω|) ∑_{S ∋ i} f(S)` when
`E[f] = 0`. -/
lemma ortho_centeredIndicator_implies_condExpect_in_zero (hkm' : k < m)
    (i : Fin m) (f : Slice m k → ℝ)
    (hf_mean : avg f = 0)
    (h_ortho : l2Inner f (fun S : Slice m k => (if i ∈ S.1 then (1 : ℝ) else 0) - k / m) = 0) :
    condExpect_in m k i f = 0 := by
  -- `⟨f, ψ_i⟩ = E[f · χ_i] - (k/m) E[f] = E[f · χ_i]`
  unfold l2Inner at h_ortho
  unfold avg at h_ortho hf_mean
  have h_sum_prod : ∑ S : Slice m k, f S * ((if i ∈ S.1 then (1 : ℝ) else 0) - k / m) =
      ∑ S : Slice m k, f S * (if i ∈ S.1 then 1 else 0) - (k : ℝ) / m * ∑ S : Slice m k, f S := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [div_eq_mul_inv, ← Finset.sum_mul]
    ring_nf
  rw [h_sum_prod] at h_ortho
  -- Since ∑ f = 0 (from hf_mean with card ≠ 0)
  have h_card_pos : (Fintype.card (Slice m k) : ℝ) ≠ 0 := slice_card_ne_zero (le_of_lt hkm')
  have h_sum_f_zero : ∑ S : Slice m k, f S = 0 := by
    have := div_eq_zero_iff.mp hf_mean
    cases this with
    | inl h => exact h
    | inr h => exact absurd h h_card_pos
  rw [h_sum_f_zero, mul_zero, sub_zero] at h_ortho
  -- `∑_S f(S) χ_i(S) = ∑_{S ∋ i} f(S)`
  have h_sum_eq : ∑ S : Slice m k, f S * (if i ∈ S.1 then (1 : ℝ) else 0) =
      ∑ S ∈ (Finset.univ.filter (fun S : Slice m k => i ∈ S.1)), f S := by
    rw [Finset.sum_filter]
    congr 1; ext S
    by_cases h : i ∈ S.1
    · simp [h]
    · simp [h]
  rw [h_sum_eq] at h_ortho
  have h_sum_zero : ∑ S ∈ (Finset.univ.filter (fun S : Slice m k => i ∈ S.1)), f S = 0 := by
    have := div_eq_zero_iff.mp h_ortho
    cases this with
    | inl h => exact h
    | inr h => exact absurd h h_card_pos
  unfold condExpect_in avgOn
  simp only [h_sum_zero]
  split_ifs with h_nonempty
  · simp
  · simp

/-- For `0 < k < m`, a mean-zero function orthogonal to all centered indicators has
`A_i(f) = B_i(f) = 0` for every `i`. -/
lemma ortho_all_condExpect_zero (hk' : 0 < k) (hkm' : k < m) (f : Slice m k → ℝ)
    (hf_mean : avg f = 0)
    (h_ortho : ∀ i : Fin m,
      l2Inner f (fun S : Slice m k => (if i ∈ S.1 then (1 : ℝ) else 0) - k / m) = 0) :
    (∀ i : Fin m, condExpect_in m k i f = 0) ∧
    (∀ i : Fin m, condExpect_out m k i f = 0) := by
  constructor
  · intro i
    exact ortho_centeredIndicator_implies_condExpect_in_zero m k hkm' i f hf_mean (h_ortho i)
  · intro i
    have hA := ortho_centeredIndicator_implies_condExpect_in_zero m k hkm' i f hf_mean (h_ortho i)
    rw [eigenfunction_condExpect_relation m k hk' hkm' i f hf_mean, hA]
    ring
/-- For `0 < k < m` with `1 ≤ min k (m - k)`: if `P f = λ₁ f` and `B_i(f) = 0` for every `i`,
then `f` has mean zero, `A_i(f) = 0` for every `i`, and `f` is orthogonal to every centered
indicator `ψ_i`.

The mean vanishes because `⟨P f, 1⟩ = ⟨f, P 1⟩ = ⟨f, 1⟩` by self-adjointness and `λ₁ ≠ 1`; then
`A_i = 0` follows from `eigenfunction_condExpect_relation`, and `⟨f, ψ_i⟩` is a multiple of `A_i`.

Concluding `f = 0` needs `Edeg m k 1 = degreeSubspace m k 1`; that is
`lambda1_eigenfunction_ortho_degreeSubspace_is_zero_spectral` in `Slice.Fourier.EdegDimension`,
whose orthogonality hypothesis follows from the one here by `degreeSubspace_one_eq` and
linearity of `l2Inner`. -/
lemma eigenfunction_ortho_from_condExpect_zero (hk' : 0 < k) (hkm' : k < m)
    (h1 : 1 ≤ min k (m - k)) (f : Slice m k → ℝ)
    (hf_eig : ∀ S, P f S = lambdaDeg m k 1 * f S)
    (hB_zero : ∀ i : Fin m, condExpect_out m k i f = 0) :
    avg f = 0 ∧
    (∀ i : Fin m, condExpect_in m k i f = 0) ∧
    (∀ i : Fin m, l2Inner f (centeredCoordIndicator i) = 0) := by
  -- `avg f = 0`, by self-adjointness and `λ₁ ≠ 1`
  have hf_avg_zero : avg f = 0 := by
    -- The constant function 1 is a λ_0-eigenvector: P(1) = 1
    have h_const_P : P (fun _ : Slice m k => (1 : ℝ)) = (fun _ => 1) :=
      markovOp_preserves_constants hk' hkm' (1 : ℝ)
    -- Self-adjointness: ⟨f, P(1)⟩ = ⟨P(f), 1⟩
    have h_self_adj := markov_selfAdjoint f (fun _ => 1)
    rw [h_const_P] at h_self_adj
    have hPf : P f = fun S => lambdaDeg m k 1 * f S := by ext S; exact hf_eig S
    rw [hPf] at h_self_adj
    have h_smul : l2Inner (fun S => lambdaDeg m k 1 * f S) (fun _ => (1 : ℝ)) =
        lambdaDeg m k 1 * l2Inner f (fun _ => 1) := by
      unfold l2Inner avg
      simp only [mul_one]
      rw [← Finset.mul_sum]
      ring
    rw [h_smul] at h_self_adj
    -- (1 - λ_1) * ⟨f, 1⟩ = 0
    have h_eq : (1 - lambdaDeg m k 1) * l2Inner f (fun _ => 1) = 0 := by linarith
    -- λ_1 ≠ 1 (since λ_1 ≠ λ_0 by injectivity)
    have h_lambda_ne : lambdaDeg m k 1 ≠ 1 := by
      intro heq
      have h0 : lambdaDeg m k 0 = 1 := lambdaDeg_zero m k
      rw [← h0] at heq
      have hinj := lambdaDeg_injective m k hkm' 1 0 h1 (Nat.zero_le _) heq
      omega
    have h_diff_ne : 1 - lambdaDeg m k 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h_lambda_ne)
    have h_inner_zero : l2Inner f (fun _ => 1) = 0 := by
      rcases mul_eq_zero.mp h_eq with h | h
      · exact absurd h h_diff_ne
      · exact h
    unfold l2Inner at h_inner_zero
    simp only [mul_one] at h_inner_zero
    exact h_inner_zero

  -- `A_i = 0`, since `B_i = -(k/(m-k)) A_i = 0`
  have hA_zero : ∀ i : Fin m, condExpect_in m k i f = 0 := by
    intro i
    have h_rel := eigenfunction_condExpect_relation m k hk' hkm' i f hf_avg_zero
    rw [hB_zero i] at h_rel
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk')
    have hmk_ne : (m : ℝ) - (k : ℝ) ≠ 0 := by
      have h_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) :=
        sub_pos.mpr (by exact_mod_cast hkm')
      exact ne_of_gt h_pos
    have h_coeff_ne : -(k : ℝ) / (m - k) ≠ 0 := by
      rw [neg_div, neg_ne_zero, div_ne_zero_iff]
      exact ⟨hk_ne, hmk_ne⟩
    have := mul_eq_zero.mp h_rel.symm
    rcases this with h | h
    · exact absurd h h_coeff_ne
    · exact h

  -- `f ⊥ ψ_i`, since `⟨f, ψ_i⟩ = (1/|Ω|) ∑_{S ∋ i} f(S)` and `A_i = 0`
  have h_ortho_phi : ∀ i : Fin m,
      l2Inner f (fun S : Slice m k => (if i ∈ S.1 then (1 : ℝ) else 0) - k / m) = 0 := by
    intro i
    unfold l2Inner avg
    have h_expand : ∑ S : Slice m k, f S * ((if i ∈ S.1 then (1 : ℝ) else 0) - k / m) =
        ∑ S : Slice m k, f S * (if i ∈ S.1 then 1 else 0) -
        (k : ℝ) / m * ∑ S : Slice m k, f S := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [div_eq_mul_inv, ← Finset.sum_mul]
      ring_nf
    rw [h_expand]
    -- ∑ f = card * avg f = 0
    have h_sum_f : ∑ S : Slice m k, f S = 0 := by
      unfold avg at hf_avg_zero
      have h_card_ne : (Fintype.card (Slice m k) : ℝ) ≠ 0 := slice_card_ne_zero (le_of_lt hkm')
      exact div_eq_zero_iff.mp hf_avg_zero |>.resolve_right h_card_ne
    rw [h_sum_f, mul_zero, sub_zero]
    -- ∑_{S:i∈S} f(S) = card(i∈S) * A_i = 0
    have h_sum_chi : ∑ S : Slice m k, f S * (if i ∈ S.1 then (1 : ℝ) else 0) =
        ∑ S ∈ (Finset.univ : Finset (Slice m k)).filter (fun S => i ∈ S.1), f S := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : i ∈ S.1
      · simp [h]
      · simp [h]
    rw [h_sum_chi]
    unfold condExpect_in avgOn at hA_zero
    have h_card_in_pos_nat :
        0 < ((Finset.univ : Finset (Slice m k)).filter (fun S => i ∈ S.1)).card := by
      -- There exists a slice containing `i`: use `exists_slice_extending` with `I = {i}`.
      obtain ⟨S, hS⟩ := exists_slice_extending hkm' (by omega : 1 ≤ k) {i} (by simp)
      refine Finset.card_pos.mpr ?_
      refine ⟨S, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.singleton_subset_iff.mp hS
    have h_card_in_pos : (0 : ℝ) < ((Finset.univ : Finset (Slice m k)).filter (fun S => i ∈ S.1)).card := by
      exact_mod_cast h_card_in_pos_nat
    have h_card_in_ne :
        (((Finset.univ : Finset (Slice m k)).filter (fun S => i ∈ S.1)).card : ℝ) ≠ 0 :=
      ne_of_gt (by
        simpa using h_card_in_pos)
    have h_div_zero := hA_zero i
    have h_card_ne_nat : ((Finset.univ : Finset (Slice m k)).filter (fun S => i ∈ S.1)).card ≠ 0 := by
      intro h
      have : (0 : ℝ) < 0 := calc
        (0 : ℝ) < ((Finset.univ : Finset (Slice m k)).filter (fun S => i ∈ S.1)).card := h_card_in_pos
        _ = 0 := by rw [h]; simp
      linarith
    simp only [h_card_ne_nat, ↓reduceDIte] at h_div_zero
    have h_card_in_ne_real : (((Finset.univ : Finset (Slice m k)).filter (fun S => i ∈ S.1)).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr h_card_ne_nat
    have h_sum_zero : ((Finset.univ : Finset (Slice m k)).filter (fun S => i ∈ S.1)).sum f = 0 :=
      div_eq_zero_iff.mp h_div_zero |>.resolve_right h_card_in_ne_real
    have h_eq : (∑ S ∈ (Finset.univ : Finset (Slice m k)).filter (fun S => i ∈ S.1), f S) =
        ((Finset.univ : Finset (Slice m k)).filter (fun S => i ∈ S.1)).sum f := rfl
    rw [h_eq, h_sum_zero, zero_div]

  have h_ortho_centered : ∀ i : Fin m, l2Inner f (centeredCoordIndicator i) = 0 := by
    intro i
    have h_eq : centeredCoordIndicator (n := m) (m := k) i =
        (fun S : Slice m k => (if i ∈ S.1 then (1 : ℝ) else 0) - k / m) := by
      ext S
      unfold centeredCoordIndicator coordIndicator
      simp only
    rw [h_eq]
    exact h_ortho_phi i

  exact ⟨hf_avg_zero, hA_zero, h_ortho_centered⟩

end EigenspaceDimension

end Slice.Fourier
