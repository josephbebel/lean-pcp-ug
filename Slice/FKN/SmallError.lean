import Slice.FKN.HypergeometricRounding
import Slice.FKN.HypergeometricTail

/-!
# The small-error case of Filmus's slice FKN theorem

This file proves Lemma 4.11 of Filmus, *Friedgut–Kalai–Naor theorem for slices of the Boolean
cube*, in the form used by the small-error case: if a Boolean function `F` on the slice
`Slice n k` is `γ`-close in `L²` to `|T ∩ S| + m`, with `γ ≤ 1/200000`, then `F` or `1 - F` is
`4γ`-close to the OR of a subset of `S`. The proof combines the hypergeometric rounding of Lemma 4.8
(`filmus_hypergeom_round_constant`) with the hypergeometric tail estimate of Lemma 4.10.
-/

noncomputable section

namespace Slice.FKN

/-- The OR of the coordinates in `S` on the slice: `1` if `T` meets `S`, and `0` otherwise. -/
def sliceOrIndicator {n k : ℕ} (S : Finset (Fin n)) (T : Slice n k) : ℝ :=
  if 1 ≤ (T.val ∩ S).card then 1 else 0

/-- **Filmus Lemma 4.11, rounded-sum form.** Let `2 ≤ k ≤ n/2`, `|S| ≤ n/2`, and let `F` be
`{0,1}`-valued on `Slice n k` with `E[(F T - |T ∩ S| - m)²] ≤ γ ≤ 1/200000`. Then there are
`S' ⊆ S` with `|S'| ≤ max 1 (√(96512 γ) / (k/n))` and a choice of `F` or `1 - F` that is within
`4γ` in mean square of the OR of `S'` (`sliceOrIndicator S'`). -/
theorem filmus_small_error_round_to_or {n k : ℕ} (S : Finset (Fin n))
    (hkTwo : 2 ≤ k) (hk : k ≤ n / 2) (hS : S.card ≤ n / 2)
    (F : Slice n k → ℝ) (hF : ∀ T, F T = 0 ∨ F T = 1) (m γ : ℝ)
    (hγ : γ ≤ 1 / 200000)
    (happrox : Probability.avg (fun T => (F T - ((T.val ∩ S).card : ℝ) - m) ^ 2) ≤ γ) :
    ∃ (S' : Finset (Fin n)) (flip : Bool), S' ⊆ S ∧
      (S'.card : ℝ) ≤
        max 1 (Real.sqrt (96512 * γ) / ((k : ℝ) / (n : ℝ))) ∧
      Probability.avg (fun T =>
        ((if flip then 1 - F T else F T) - sliceOrIndicator S' T) ^ 2) ≤ 4 * γ := by
  classical
  have hkPos : 0 < k := by omega
  obtain ⟨μ, hμ, hrounded, _hcenter, hcard⟩ :=
    filmus_hypergeom_round_constant S hkPos hk hS F hF m γ hγ happrox
  rcases hμ with hμZero | hμOne
  · subst μ
    have horPoint (T : Slice n k) :
        (F T - sliceOrIndicator S T) ^ 2 ≤
          (F T - ((T.val ∩ S).card : ℝ) - (0 : ℝ)) ^ 2 := by
      rcases hF T with hFT | hFT
      · rw [hFT]
        by_cases hzero : (T.val ∩ S).card = 0
        · simp [sliceOrIndicator, hzero]
        · have hcardOne : 1 ≤ (T.val ∩ S).card := by omega
          rw [sliceOrIndicator, ite_eq_left hcardOne]
          have hcast : (1 : ℝ) ≤ ((T.val ∩ S).card : ℝ) := by exact_mod_cast hcardOne
          have hsquare := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hcast
          simpa [pow_two] using hsquare
      · rw [hFT]
        by_cases hzero : (T.val ∩ S).card = 0
        · simp [sliceOrIndicator, hzero]
        · have hcardOne : 1 ≤ (T.val ∩ S).card := by omega
          simp [sliceOrIndicator, hcardOne]
          exact sq_nonneg _
    have horAvg := Probability.avg_le_avg horPoint
    have herror :
        Probability.avg (fun T => (F T - sliceOrIndicator S T) ^ 2) ≤ 4 * γ :=
      horAvg.trans (by simpa using hrounded)
    by_cases hSTwo : 2 ≤ S.card
    · have htailPoint (T : Slice n k) :
          (if 2 ≤ (T.val ∩ S).card then (1 : ℝ) else 0) ≤
            (F T - ((T.val ∩ S).card : ℝ)) ^ 2 := by
        by_cases htail : 2 ≤ (T.val ∩ S).card
        · rw [ite_eq_left htail]
          rcases hF T with hFT | hFT
          · rw [hFT]
            have hcast : (2 : ℝ) ≤ ((T.val ∩ S).card : ℝ) := by exact_mod_cast htail
            nlinarith
          · rw [hFT]
            have hcast : (2 : ℝ) ≤ ((T.val ∩ S).card : ℝ) := by exact_mod_cast htail
            nlinarith
        · rw [ite_eq_right htail]
          exact sq_nonneg _
      have htailUpper := Probability.avg_le_avg htailPoint
      have htailLower := filmus_hypergeom_atLeastTwo_lower S hkTwo hk hSTwo hS hcard
      have htailGamma :
          Probability.avg (fun T : Slice n k =>
            if 2 ≤ (T.val ∩ S).card then (1 : ℝ) else 0) ≤ 4 * γ :=
        htailUpper.trans (by simpa using hrounded)
      have htailCleared :
          (((k : ℝ) / (n : ℝ) * (S.card : ℝ)) ^ 2) ≤
            24128 * Probability.avg (fun T : Slice n k =>
              if 2 ≤ (T.val ∩ S).card then (1 : ℝ) else 0) := by
        simpa [hypergeomAtLeastTwoMass, mul_comm] using
          (div_le_iff₀ (by norm_num : (0 : ℝ) < 24128)).mp htailLower
      have hsq :
          (((k : ℝ) / (n : ℝ) * (S.card : ℝ)) ^ 2) ≤ 96512 * γ := by
        nlinarith
      have hsqrt :
          (k : ℝ) / (n : ℝ) * (S.card : ℝ) ≤ Real.sqrt (96512 * γ) :=
        Real.le_sqrt_of_sq_le hsq
      have hnPos : 0 < n := by omega
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hnPos
      have hp : 0 < (k : ℝ) / (n : ℝ) := by positivity
      refine ⟨S, false, Finset.Subset.rfl, ?_, ?_⟩
      · apply le_trans ?_ (le_max_right _ _)
        apply (le_div_iff₀ hp).2
        nlinarith
      · simpa using herror
    · refine ⟨S, false, Finset.Subset.rfl, ?_, ?_⟩
      · apply le_trans ?_ (le_max_left _ _)
        exact_mod_cast (show S.card ≤ 1 by omega)
      · simpa using herror
  · subst μ
    have hconstantPoint (T : Slice n k) :
        ((1 - F T) - sliceOrIndicator (∅ : Finset (Fin n)) T) ^ 2 ≤
          (F T - ((T.val ∩ S).card : ℝ) - (1 : ℝ)) ^ 2 := by
      rcases hF T with hFT | hFT
      · rw [hFT]
        have hcardNonneg : (0 : ℝ) ≤ ((T.val ∩ S).card : ℝ) := by positivity
        have hplus : (1 : ℝ) ≤ ((T.val ∩ S).card : ℝ) + 1 := by linarith
        have hsquare := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hplus
        calc
          ((1 - 0) - sliceOrIndicator (∅ : Finset (Fin n)) T) ^ 2 = (1 : ℝ) ^ 2 := by
            simp [sliceOrIndicator]
          _ ≤ (((T.val ∩ S).card : ℝ) + 1) ^ 2 := by
            simpa [pow_two] using hsquare
          _ = (0 - ((T.val ∩ S).card : ℝ) - 1) ^ 2 := by ring
      · rw [hFT]
        simp [sliceOrIndicator]
    have hconstantAvg := Probability.avg_le_avg hconstantPoint
    refine ⟨∅, true, Finset.empty_subset S, ?_, ?_⟩
    · have hmax : (1 : ℝ) ≤
          max 1 (Real.sqrt (96512 * γ) / ((k : ℝ) / (n : ℝ))) := le_max_left _ _
      simp only [Finset.card_empty, Nat.cast_zero]
      exact (show (0 : ℝ) ≤ 1 by norm_num).trans hmax
    · exact hconstantAvg.trans (by simpa using hrounded)

end Slice.FKN
