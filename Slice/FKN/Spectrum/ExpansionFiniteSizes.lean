import Slice.FKN.Spectrum.ExpansionStability

/-!
# Edge-expansion stability at every size

For a bounded number of coordinates, the strictly positive excesses
above the edge-expansion bound have a positive minimum. Combine this
finite bound with the equality classification and the large-size
stability theorem. The equality classification supplies the hypothesis
that each color has at least two occurrences.
-/

noncomputable section

open scoped BigOperators

namespace Slice.FKN

/-- A uniform lower bound on strictly positive expansion excess for
all multislices of size less than `N` on `c` colors. -/
theorem exists_pos_le_expansion_excess_of_size_lt (N c : ℕ) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (n : ℕ) (κ : Fin c → ℕ), n < N → (∑ i, κ i = n) →
        ∀ A : Finset (Multislice n c κ),
          2 * (1 - vol A) / ((n : ℝ) - 1) < expansion A →
          d ≤ expansion A - 2 * (1 - vol A) / ((n : ℝ) - 1) := by
  classical
  let X := Σ k : Fin N, Σ m : Fin c → Fin N,
    Finset (Multislice k.val c (fun i => (m i).val))
  let excess : X → ℝ := fun x =>
    expansion x.2.2 - 2 * (1 - vol x.2.2) / ((x.1.val : ℝ) - 1)
  let G := insert (1 : ℝ) ((Finset.univ.image excess).filter (fun y => 0 < y))
  have hG : G.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨G.min' hG, ?_, ?_⟩
  · have hm := Finset.min'_mem G hG
    rcases Finset.mem_insert.1 hm with h | h
    · rw [h]
      norm_num
    · exact (Finset.mem_filter.1 h).2
  · intro n κ hn hsum A hA
    have hκ (i : Fin c) : κ i < N := by
      have hle : κ i ≤ n := by
        rw [← hsum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact hle.trans_lt hn
    let x : X := ⟨⟨n, hn⟩, ⟨fun i => ⟨κ i, hκ i⟩, A⟩⟩
    change G.min' hG ≤ excess x
    apply Finset.min'_le G
    apply Finset.mem_insert_of_mem
    exact Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩, sub_pos.2 hA⟩

/-- For any size, a near-minimizing family on a balanced multislice with
at least two copies of every color is close to a dictator. -/
theorem edge_isoperimetric_stability_all_sizes (c : ℕ) (hc : 2 ≤ c)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ) (κ : Fin c → ℕ), 2 ≤ n → (∑ i, κ i = n) →
        (∀ i, 2 ≤ κ i) → IsBalanced n c κ ρ →
        ∀ (A : Finset (Multislice n c κ)) (ε : ℝ), 0 < ε →
          expansion A ≤ (1 + ε) * (2 * (1 - vol A) / ((n : ℝ) - 1)) →
          ∃ (j : Fin n) (S : Finset (Fin c)),
            (((A \ dictatorSet j S) ∪ (dictatorSet j S \ A)).card : ℝ)
              / (Fintype.card (Multislice n c κ) : ℝ) ≤ K * vol A * (1 - vol A) * ε := by
  classical
  obtain ⟨N, K₀, hK₀, hlarge⟩ := edge_isoperimetric_stability c hc ρ hρ
  obtain ⟨d, hd, hsmall⟩ := exists_pos_le_expansion_excess_of_size_lt N c
  let K := max K₀ (2 / d)
  have hK : 0 < K := hK₀.trans_le (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro n κ hn hsum hκ hbal A ε hε hnear
  have : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  have hcard : 0 < (Fintype.card (Multislice n c κ) : ℝ) := by positivity
  have hv : 0 ≤ vol A := by unfold vol; positivity
  have hv₁ : vol A ≤ 1 := by
    unfold vol
    apply (div_le_iff₀ hcard).2
    simp only [one_mul]
    exact_mod_cast (Finset.card_le_univ A)
  have hq : 0 ≤ vol A * (1 - vol A) * ε :=
    mul_nonneg (mul_nonneg hv (sub_nonneg.2 hv₁)) hε.le
  by_cases hnN : N ≤ n
  · obtain ⟨j, S, hj⟩ := hlarge n κ hnN hbal hsum A ε hε hnear
    exact ⟨j, S, hj.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left K₀ (2 / d)) hq)⟩
  · let j : Fin n := ⟨0, by omega⟩
    by_cases hA : A.Nonempty
    swap
    · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.1 hA
      exact ⟨j, ∅, by simp [he, dictatorSet, vol]⟩
    have hlower := expansion_ge_spectral_bound hn hsum A hA
    rcases hlower.lt_or_eq with hlt | heq
    · have hη := hsmall n κ (lt_of_not_ge hnN) hsum A hlt
      have heps : d ≤ ε * (2 * (1 - vol A) / ((n : ℝ) - 1)) := by
        linarith
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hb : 2 * (1 - vol A) / ((n : ℝ) - 1) ≤ 2 * (1 - vol A) := by
        apply (div_le_iff₀ (by linarith : 0 < (n : ℝ) - 1)).2
        nlinarith [mul_nonneg (sub_nonneg.2 hv₁) (sub_nonneg.2 hnR)]
      have hη' : d ≤ 2 * (1 - vol A) * ε := by
        have := mul_le_mul_of_nonneg_left hb hε.le
        linarith
      have hscale : 1 ≤ (2 / d) * (1 - vol A) * ε := by
        apply (mul_le_mul_iff_right₀ hd).1
        calc
          d * 1 = d := mul_one _
          _ ≤ 2 * (1 - vol A) * ε := hη'
          _ = _ := by field_simp
      refine ⟨j, ∅, ?_⟩
      have hdist : (((A \ dictatorSet j ∅) ∪ (dictatorSet j ∅ \ A)).card : ℝ)
          / (Fintype.card (Multislice n c κ) : ℝ) = vol A := by simp [dictatorSet, vol]
      rw [hdist]
      calc
        _ ≤ (2 / d) * vol A * (1 - vol A) * ε := by
          have := mul_le_mul_of_nonneg_left hscale hv
          linarith
        _ ≤ _ := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right K₀ (2 / d)) hq
    · obtain ⟨k, S, hEq, _⟩ := (expansion_eq_spectral_bound_iff_dictator hn hsum hκ A hA).1 heq.symm
      refine ⟨k, S, ?_⟩
      rw [hEq]
      simp only [Finset.sdiff_self, Finset.union_empty, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [← hEq]
      simpa only [mul_assoc] using mul_nonneg hK.le hq

end Slice.FKN
