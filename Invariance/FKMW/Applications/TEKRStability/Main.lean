import Invariance.FKMW.Applications.TEKRStability.Core
import Invariance.FKMW.Applications.TEKRStability.JuntaGlue
import Invariance.FKMW.Applications.TEKRStability.Frankl
import Invariance.FKMW.Applications.TEKRStability.KSUniform
import Invariance.FKMW.Applications.Wilson.Matrix

/-!
# Stability for `t`-intersecting families on the slice (Theorem 9.3)

Theorem 9.3 of Filmus, Kindler, Mossel and Wimmer, *Invariance principle on the slice*
(`tEKR_stability`).  The proof follows Section 9 of the paper.  Kindler–Safra, uniform in the
density `k/n` (`kindler_safra_uniform`), applied to `1 - 2·1_F`, with
`‖(1-2·1_F)^{>t}‖² ≤ 4 C_t max(k/r,1) ε` from Wilson's matrix (`stability_fourier'`), gives a
degree-`≤ t` junta `h` close to `F`.  The junta family `{h = -1}` is a star or Frankl family
(`tekr_core`); the Frankl indicator has degree `> t` (`not_hasDegreeAtMost_frankl`), so it is a
star.  Hence the third conjunct holds for every `A`: when the bound is non-trivial the output
family is a star (`ERRATA.md` E134).
-/

namespace Invariance.FKMW

section

namespace Applications
open Probability

open scoped BigOperators

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **Theorem 9.3.**  There is `C ≥ 1` such that for `t ≥ 2` and `λ > 0` there are `K, A > 0`
with the following property.  Let `k ≥ t + 1`, `n = (t+1)(k-t+1) + r` with `r > 0`, `k/n ≥ λ`,
and let `F ⊆ ([n] choose k)` be `t`-intersecting with `|F| = C(n-t,k-t) - ε C(n,k)`.  Then there
is a `t`-star or `(t,1)`-Frankl family `G` with
`|F △ G|/C(n,k) ≤ K (max((k/r)^{1/C}, 1) ε^{1/C} + n^{-1/C})`, and `G` is a `t`-star whenever
`ε ≤ A min(r/k, 1)^{C+1}`. -/
theorem tEKR_stability :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∀ lam : ℝ, 0 < lam →
      ∃ K A : ℝ, 0 < K ∧ 0 < A ∧ ∀ {n k r : ℕ}, t + 1 ≤ k → 0 < r →
        n = (t + 1) * (k - t + 1) + r → lam ≤ (k : ℝ) / n →
        ∀ F : Finset (Finset (Fin n)), IsUniform k F → IsTIntersecting t F →
        ∀ ε : ℝ, (F.card : ℝ) = (Nat.choose (n - t) (k - t) : ℝ) - ε * (Nat.choose n k : ℝ) →
        ∃ G : Finset (Finset (Fin n)),
          ((∃ S : Finset (Fin n), S.card = t ∧ G = tStar k S) ∨
            (∃ S : Finset (Fin n), S.card = t + 2 ∧ G = franklFamily t k S)) ∧
          ((symmDiff F G).card : ℝ) / (Nat.choose n k : ℝ) ≤
            K * (max (((k : ℝ) / r) ^ (1 / C)) 1 * ε ^ (1 / C) + (n : ℝ) ^ (-(1 / C))) ∧
          (ε ≤ A * min ((r : ℝ) / k) 1 ^ (C + 1) →
            ∃ S : Finset (Fin n), S.card = t ∧ G = tStar k S) := by
  classical
  obtain ⟨C, hC1, hKS⟩ := kindler_safra_uniform
  refine ⟨C, hC1, ?_⟩
  intro t ht lam hlam
  have hCpos : 0 < C := by linarith
  set lam' : ℝ := min lam (1 / 2) with hlam'
  have hlam'0 : 0 < lam' := lt_min hlam (by norm_num)
  obtain ⟨M, K0, hK0, hKS'⟩ := hKS lam' hlam'0 (min_le_right _ _) t ht
  obtain ⟨Cs, hCs, hSF⟩ := stability_fourier' t ht
  obtain ⟨δ0, hδ0, N0, hcore⟩ := tekr_core t ht lam' hlam'0 M
  -- constants
  set K1 : ℝ := K0 / 4 * max 1 ((4 * Cs) ^ (1 / C)) with hK1
  have hK1pos : 0 < K1 := by
    have : 0 < max 1 ((4 * Cs) ^ (1 / C)) := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [hK1]; positivity
  set Nn : ℕ := max N0 1 with hNn
  have hNnpos : (0 : ℝ) < Nn := by
    have : 1 ≤ Nn := le_max_right _ _
    exact_mod_cast this
  set ξ : ℝ := min (min 1 δ0) (min (δ0 / K1) ((Nn : ℝ) ^ (-(1 / C)))) with hξ
  have hξpos : 0 < ξ := by
    refine lt_min (lt_min one_pos hδ0) (lt_min (by positivity) (Real.rpow_pos_of_pos hNnpos _))
  have hξ1 : ξ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hξδ : ξ ≤ δ0 := (min_le_left _ _).trans (min_le_right _ _)
  have hξK : ξ ≤ δ0 / K1 := (min_le_right _ _).trans (min_le_left _ _)
  have hξN : ξ ≤ (Nn : ℝ) ^ (-(1 / C)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨max K1 (1 / ξ), 1, lt_max_of_lt_left hK1pos, one_pos, ?_⟩
  intro n k r hk hr hn hlamk F hF hFi ε hε
  have hkt : t ≤ k := by omega
  have hn2k : 2 * k < n := by
    obtain ⟨j, rfl⟩ : ∃ j, k = t + j + 1 := ⟨k - t - 1, by omega⟩
    have h1' : t + j + 1 - t + 1 = j + 2 := by omega
    rw [h1'] at hn
    nlinarith [Nat.mul_le_mul_right j ht]
  have hn0 : 0 < n := by omega
  have hkn : k < n := by omega
  have hN : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  set T : ℝ := max ((k : ℝ) / r) 1 with hT
  have hT1 : 1 ≤ T := le_max_right _ _
  have hTpos : 0 < T := lt_of_lt_of_le one_pos hT1
  -- ε is the deficit
  have hεdef : (Nat.choose (n - t) (k - t) : ℝ) / (Nat.choose n k : ℝ) - avg (famIndicator k F) = ε := by
    rw [avg_famIndicator F hF, ← sub_div]
    rw [hε]
    field_simp
    ring
  have hSF' := hSF hk hr hn F hF hFi
  rw [hεdef] at hSF'
  have hsq0 : 0 ≤ sliceNormSq (highPart t (famIndicator k F)) := by
    unfold sliceNormSq; unfold avg
    refine div_nonneg (Finset.sum_nonneg fun S _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hε0 : 0 ≤ ε := by
    by_contra hneg
    have hneg := not_le.mp hneg
    have : Cs * T * ε < 0 := mul_neg_of_pos_of_neg (mul_pos hCs hTpos) hneg
    linarith
  set X : ℝ := max (((k : ℝ) / r) ^ (1 / C)) 1 * ε ^ (1 / C) + (n : ℝ) ^ (-(1 / C)) with hX
  have hX0 : 0 ≤ X := by
    have : 0 ≤ max (((k : ℝ) / r) ^ (1 / C)) 1 := le_trans zero_le_one (le_max_right _ _)
    rw [hX]
    have := Real.rpow_nonneg hε0 (1 / C)
    have := Real.rpow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (-(1 / C))
    positivity
  -- Case A: the bound is trivial.
  by_cases hXξ : ξ ≤ X
  · obtain ⟨U0, -, hU0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := t)
      (by simp; omega)
    refine ⟨tStar k U0, Or.inl ⟨U0, hU0, rfl⟩, ?_, fun _ => ⟨U0, hU0, rfl⟩⟩
    have hsub : symmDiff F (tStar k U0) ⊆ Finset.univ.powersetCard k := by
      intro S hS
      rcases Finset.mem_symmDiff.mp hS with h | h
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF S h.1⟩
      · simp only [tStar, Finset.mem_filter] at h
        exact h.1.1
    have hcard : ((symmDiff F (tStar k U0)).card : ℝ) ≤ (Nat.choose n k : ℝ) := by
      have := Finset.card_le_card hsub
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : ((symmDiff F (tStar k U0)).card : ℝ) / (Nat.choose n k : ℝ) ≤ 1 := by
      rw [div_le_one hN]; exact hcard
    have h2 : 1 ≤ max K1 (1 / ξ) * X := by
      calc (1 : ℝ) = (1 / ξ) * ξ := by field_simp
        _ ≤ max K1 (1 / ξ) * X :=
          mul_le_mul (le_max_right _ _) hXξ hξpos.le (le_trans (by positivity) (le_max_left _ _))
    linarith
  -- Case B: Kindler–Safra regime.
  have hXξ := not_le.mp hXξ
  have hp_lo : lam' ≤ (k : ℝ) / n := le_trans (min_le_left _ _) hlamk
  have hp_hi : (k : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hn0)]
    have : (2 * k : ℝ) < n := by exact_mod_cast hn2k
    linarith
  have hk0 : 0 < k := by omega
  obtain ⟨h, hpm, hdeg, ⟨J, hJcard, hJdep⟩, hbd⟩ :=
    hKS' (n := n) (r := k) hkn.le hn0 hp_lo hp_hi (fun S => 1 - 2 * famIndicator k F S)
      (isPlusMinusOne_one_sub_two k F)
  have hnorm := normSq_sub_famOf F hF hpm
  have hεKS : sliceNormSq (highPart t (fun S => 1 - 2 * famIndicator k F S)) =
      4 * sliceNormSq (highPart t (famIndicator k F)) := highPart_one_sub_two hk0 hkn t _
  have hεKS_le : sliceNormSq (highPart t (fun S => 1 - 2 * famIndicator k F S)) ≤
      4 * Cs * T * ε := by
    rw [hεKS]; nlinarith [hSF']
  have hTpow : T ^ (1 / C) = max (((k : ℝ) / r) ^ (1 / C)) 1 := by
    have hC' : 0 ≤ 1 / C := by positivity
    have hkr : 0 ≤ (k : ℝ) / r := by positivity
    rcases le_total ((k : ℝ) / r) 1 with hle | hle
    · have h1 : T = 1 := by rw [hT]; exact max_eq_right hle
      have h2 : ((k : ℝ) / r) ^ (1 / C) ≤ 1 := Real.rpow_le_one hkr hle hC'
      rw [h1, Real.one_rpow, max_eq_right h2]
    · have h1 : T = (k : ℝ) / r := by rw [hT]; exact max_eq_left hle
      have h2 : 1 ≤ ((k : ℝ) / r) ^ (1 / C) := Real.one_le_rpow hle hC'
      rw [h1, max_eq_left h2]
  have hW0 : 0 ≤ (n : ℝ) ^ (-(1 / C)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hε1 := Real.rpow_nonneg hε0 (1 / C)
  have hA0 : 0 ≤ (4 * Cs) ^ (1 / C) := Real.rpow_nonneg (by positivity) _
  have hpow : sliceNormSq (highPart t (fun S => 1 - 2 * famIndicator k F S)) ^ (1 / C) ≤
      (4 * Cs) ^ (1 / C) * (T ^ (1 / C) * ε ^ (1 / C)) := by
    have hnn : 0 ≤ sliceNormSq (highPart t (fun S => 1 - 2 * famIndicator k F S)) := by
      unfold sliceNormSq; unfold avg
      exact div_nonneg (Finset.sum_nonneg fun S _ => sq_nonneg _) (Nat.cast_nonneg _)
    calc _ ≤ (4 * Cs * T * ε) ^ (1 / C) :=
          Real.rpow_le_rpow hnn hεKS_le (by positivity)
      _ = (4 * Cs) ^ (1 / C) * (T ^ (1 / C) * ε ^ (1 / C)) := by
          rw [Real.mul_rpow (by positivity) hε0, Real.mul_rpow (by positivity) hTpos.le,
            mul_assoc]
  have hXeq : X = T ^ (1 / C) * ε ^ (1 / C) + (n : ℝ) ^ (-(1 / C)) := by rw [hX, hTpow]
  have hY0 : 0 ≤ T ^ (1 / C) * ε ^ (1 / C) :=
    mul_nonneg (Real.rpow_nonneg hTpos.le _) hε1
  have hδ : ((symmDiff F (famOf k h)).card : ℝ) / (Nat.choose n k : ℝ) ≤ K1 * X := by
    have h1 : 4 * ((symmDiff F (famOf k h)).card : ℝ) / (Nat.choose n k : ℝ) ≤
        K0 * (sliceNormSq (highPart t (fun S => 1 - 2 * famIndicator k F S)) ^ (1 / C) +
          (n : ℝ) ^ (-(1 / C))) := by
      rw [← hnorm]; exact hbd
    set Mx : ℝ := max 1 ((4 * Cs) ^ (1 / C)) with hMx
    have hMx1 : 1 ≤ Mx := le_max_left _ _
    have hMxA : (4 * Cs) ^ (1 / C) ≤ Mx := le_max_right _ _
    have h2 : sliceNormSq (highPart t (fun S => 1 - 2 * famIndicator k F S)) ^ (1 / C) +
        (n : ℝ) ^ (-(1 / C)) ≤ Mx * X := by
      rw [hXeq]
      nlinarith [mul_le_mul_of_nonneg_right hMxA hY0, mul_le_mul_of_nonneg_right hMx1 hW0]
    have h3 : 4 * ((symmDiff F (famOf k h)).card : ℝ) / (Nat.choose n k : ℝ) ≤ K0 * (Mx * X) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hK0.le)
    have h4 : 4 * (((symmDiff F (famOf k h)).card : ℝ) / (Nat.choose n k : ℝ)) ≤ K0 * (Mx * X) := by
      rw [← mul_div_assoc]; exact h3
    have hK1' : K1 = K0 / 4 * Mx := rfl
    rw [hK1']
    have h5 : ((symmDiff F (famOf k h)).card : ℝ) / (Nat.choose n k : ℝ) ≤ K0 / 4 * (Mx * X) := by
      linarith
    calc _ ≤ K0 / 4 * (Mx * X) := h5
      _ = K0 / 4 * Mx * X := by ring
  have hδ0' : ((symmDiff F (famOf k h)).card : ℝ) / (Nat.choose n k : ℝ) ≤ δ0 := by
    have : K1 * X ≤ δ0 := by
      calc K1 * X ≤ K1 * ξ := mul_le_mul_of_nonneg_left hXξ.le hK1pos.le
        _ ≤ K1 * (δ0 / K1) := mul_le_mul_of_nonneg_left hξK hK1pos.le
        _ = δ0 := by field_simp
    linarith
  have hεδ : ε ≤ δ0 := by
    have h1 : ε ^ (1 / C) < ξ := by
      have hY : ε ^ (1 / C) ≤ T ^ (1 / C) * ε ^ (1 / C) := by
        have : (1 : ℝ) ≤ T ^ (1 / C) := Real.one_le_rpow hT1 (by positivity)
        nlinarith
      linarith
    have h2 : ε < ξ ^ C := by
      have := Real.rpow_lt_rpow hε1 h1 hCpos
      rwa [← Real.rpow_mul hε0, one_div_mul_cancel hCpos.ne', Real.rpow_one] at this
    have h3 : ξ ^ C ≤ ξ := by
      calc ξ ^ C ≤ ξ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hξpos hξ1 hC1
        _ = ξ := Real.rpow_one _
    linarith
  have hnN : N0 ≤ n := by
    have h1 : (n : ℝ) ^ (-(1 / C)) < ξ := by linarith
    have h2 : (n : ℝ) ^ (-(1 / C)) < (Nn : ℝ) ^ (-(1 / C)) := lt_of_lt_of_le h1 hξN
    by_contra hlt
    have hlt' : n ≤ Nn := by
      have : n < N0 := not_le.mp hlt
      exact le_trans this.le (le_max_left _ _)
    have hnR : (n : ℝ) ≤ Nn := by exact_mod_cast hlt'
    have := Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn0) hnR
      (by have : 0 ≤ 1 / C := by positivity
          linarith : -(1 / C) ≤ 0)
    linarith
  set P := (famOf k h).image (fun S => S ∩ J) with hP
  have hfam : famOf k h = juntaFam k J P := famOf_eq_juntaFam hJdep
  have hPsub := patterns_subset (J := J) h
  have hcore' := hcore hk hr hn hp_lo hnN F hF hFi ε hε hεδ J hJcard P hPsub
    (by rw [← hfam]; exact hδ0')
  rcases hcore' with ⟨U, hU, hUeq⟩ | ⟨U, hU, hUeq⟩
  · exact ⟨famOf k h, Or.inl ⟨U, hU, hfam.trans hUeq⟩,
      hδ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0),
      fun _ => ⟨U, hU, hfam.trans hUeq⟩⟩
  · exfalso
    have hfr : famOf k h = franklFamily t k U := hfam.trans hUeq
    have := hasDegreeAtMost_famOf hk0 hkn hpm hdeg
    rw [hfr] at this
    exact not_hasDegreeAtMost_frankl hk hn hr hU this


end

end Applications

end

end Invariance.FKMW
