import Invariance.FKMW.Applications.Wilson.Matrix

/-!
# The Fourier stability lemma for every `t ≥ 1`

Lemma 9.8 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*, for every `t ≥ 1`.
`stability_fourier'` is stated for `t ≥ 2` only, because its eigenvalue input
`wilson_ev_lower_all` is.  For `t = 1` Wilson's matrix is `I + D_k / C(n-k-1, k-1)` (`D_k`
the Kneser adjacency matrix) and its eigenvalues are explicit:
`λ_e = 1 + (-1)^e C(n-k-e, k-e) / C(n-k-1, k-1)`, so for `e ≥ 2`
`λ_e ≥ 1 - C(n-k-2,k-2)/C(n-k-1,k-1) = 1 - (k-1)/(n-k-1) = r/(k+r-1)` with `n = 2k + r`
(`wilson_ev_lower_one`).  `stability_fourier_all` then repeats the Lovász–Friedgut argument of
`stability_fourier'` for every `t ≥ 1`.
-/

namespace Invariance.FKMW

section

namespace Applications
open Probability Slice

open scoped BigOperators

noncomputable section

/-- `C(A - j, B - j) ≤ C(A, B)`. -/
lemma choose_sub_sub_le (A B j : ℕ) (hBA : B ≤ A) (hj : j ≤ B) :
    Nat.choose (A - j) (B - j) ≤ Nat.choose A B := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine le_trans ?_ (ih (by omega))
    · have e1 : A - j = (A - (j + 1)) + 1 := by omega
      have e2 : B - j = (B - (j + 1)) + 1 := by omega
      rw [e1, e2, Nat.choose_succ_succ]
      exact Nat.le_add_right _ _

/-- The `t = 1` eigenvalues: `λ_e ≥ (1/2) min(r/k, 1)` for `2 ≤ e ≤ k`, `n = 2k + r`. -/
theorem wilson_ev_lower_one :
    ∀ {k n r : ℕ}, 1 + 1 ≤ k → 0 < r → n = (1 + 1) * (k - 1 + 1) + r →
      ∀ e, 1 < e → e ≤ k →
        (1 / 2 : ℝ) * min ((r : ℝ) / (k - 1 + 1)) 1 ≤ wilsonEigenvalue 1 k n e := by
  intro k n r hk hr hn e he hek
  have hn' : n = 2 * k + r := by rw [hn]; congr 1; omega
  have hb : (0 : ℝ) < (Nat.choose (n - k - 1) (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hval : wilsonEigenvalue 1 k n e = 1 + (-1 : ℝ) ^ (1 + 1 + e) *
      ((Nat.choose (n - k - e) (k - e) : ℝ) / (Nat.choose (n - k - 1) (k - 1) : ℝ)) := by
    rw [wilsonEigenvalue_eq]
    simp [wilsonTerm]
  -- `a / b ≤ (k-1)/(n-k-1)`
  have hle1 : Nat.choose (n - k - e) (k - e) ≤ Nat.choose (n - k - 2) (k - 2) := by
    have := choose_sub_sub_le (n - k - 2) (k - 2) (e - 2) (by omega) (by omega)
    have e1 : n - k - 2 - (e - 2) = n - k - e := by omega
    have e2 : k - 2 - (e - 2) = k - e := by omega
    rwa [e1, e2] at this
  have hid : (n - k - 1) * Nat.choose (n - k - 2) (k - 2) =
      Nat.choose (n - k - 1) (k - 1) * (k - 1) := by
    have := Nat.add_one_mul_choose_eq (n - k - 2) (k - 2)
    have e1 : n - k - 2 + 1 = n - k - 1 := by omega
    have e2 : k - 2 + 1 = k - 1 := by omega
    rw [e1, e2] at this
    exact this
  have hidR : ((n - k - 1 : ℕ) : ℝ) * (Nat.choose (n - k - 2) (k - 2) : ℝ) =
      (Nat.choose (n - k - 1) (k - 1) : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hid
  have hle1R : (Nat.choose (n - k - e) (k - e) : ℝ) ≤ (Nat.choose (n - k - 2) (k - 2) : ℝ) := by
    exact_mod_cast hle1
  set a : ℝ := (Nat.choose (n - k - e) (k - e) : ℝ) with ha
  set b : ℝ := (Nat.choose (n - k - 1) (k - 1) : ℝ) with hbdef
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hN1 : ((n - k - 1 : ℕ) : ℝ) = (k : ℝ) + r - 1 := by
    rw [hn']; push_cast [show 2 * k + r - k - 1 = k + r - 1 by omega,
      Nat.cast_sub (show 1 ≤ k + r by omega)]; ring
  have hK1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)]; ring
  rw [hN1, hK1] at hidR
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hab : a * ((k : ℝ) + r - 1) ≤ b * ((k : ℝ) - 1) := by
    have := mul_le_mul_of_nonneg_left hle1R (show (0 : ℝ) ≤ (k : ℝ) + r - 1 by linarith)
    nlinarith
  have hlam : 1 - a / b ≤ wilsonEigenvalue 1 k n e := by
    rw [hval]
    have hx : 0 ≤ a / b := div_nonneg ha0 hb.le
    rcases neg_one_pow_eq_or ℝ (1 + 1 + e) with h | h <;> rw [h] <;> linarith
  have hfrac : (r : ℝ) / ((k : ℝ) + r - 1) ≤ 1 - a / b := by
    rw [div_le_iff₀ (by linarith), sub_mul, div_mul_eq_mul_div, le_sub_iff_add_le,
      ← le_sub_iff_add_le', div_le_iff₀ hb]
    nlinarith
  refine le_trans ?_ (hfrac.trans hlam)
  have hk1 : ((k : ℝ) - 1 + 1) = k := by ring
  rw [hk1]
  have hkpos : (0 : ℝ) < k := by linarith
  rcases le_total (r : ℝ) k with h | h
  · rw [min_eq_left ((div_le_one hkpos).mpr h)]
    rw [le_div_iff₀ (by linarith)]
    have e : (1 / 2 : ℝ) * (r / k) * ((k : ℝ) + r - 1) = r * (((k : ℝ) + r - 1) / (2 * k)) := by
      field_simp
    have : ((k : ℝ) + r - 1) / (2 * k) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    rw [e]
    have hr0 : (0 : ℝ) ≤ r := by linarith
    nlinarith
  · rw [min_eq_right ((one_le_div hkpos).mpr h), mul_one, le_div_iff₀ (by linarith)]
    linarith

/-- Uniform eigenvalue lower bound for every `t ≥ 1` (`wilson_ev_lower_all` for `t ≥ 2`,
`wilson_ev_lower_one` for `t = 1`). -/
theorem wilson_ev_lower_ge_one (t : ℕ) (ht : 1 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ {k n r : ℕ}, t + 1 ≤ k → 0 < r → n = (t + 1) * (k - t + 1) + r →
      ∀ e, t < e → e ≤ k → c * min ((r : ℝ) / (k - t + 1)) 1 ≤ wilsonEigenvalue t k n e := by
  rcases Nat.lt_or_ge t 2 with h | h
  · have : t = 1 := by omega
    subst this
    refine ⟨1 / 2, by norm_num, ?_⟩
    intro k n r hk hr hn e he hek
    have := wilson_ev_lower_one hk hr hn e he hek
    simpa using this
  · exact wilson_ev_lower_all t h

/-- **Lemma 9.8 for every `t ≥ 1`** (Lovász–Friedgut; the argument of `stability_fourier'`, with
`wilson_ev_lower_ge_one` in place of `wilson_ev_lower_all`). -/
theorem stability_fourier_all (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n r : ℕ}, t + 1 ≤ k → 0 < r → n = (t + 1) * (k - t + 1) + r →
      ∀ F : Finset (Finset (Fin n)), IsUniform k F → IsTIntersecting t F →
        sliceNormSq (highPart t (famIndicator k F)) ≤
          C * max ((k : ℝ) / r) 1 *
            ((Nat.choose (n - t) (k - t) : ℝ) / (Nat.choose n k : ℝ) - avg (famIndicator k F)) := by
  classical
  obtain ⟨c, hc, hev⟩ := wilson_ev_lower_ge_one t ht
  refine ⟨1 / c, by positivity, ?_⟩
  intro k n r hk hr hn F hFu hFi
  have hn' : (t + 1) * (k - t + 1) ≤ n := by rw [hn]; exact Nat.le_add_right _ _
  have hk2 := two_mul_le_of_boundary ht hk hn'
  have hr0 : 0 < k := by omega
  have hrn : k < n := by
    have : 0 < (t + 1) * (k - t + 1) := by positivity
    omega
  haveI : Nonempty (Slice n k) := ⟨⟨_root_.Slice.baseSet n k, _root_.Slice.Fourier.baseSet_card n k hr0 hrn⟩⟩
  have hdiag : ∀ S, wilsonMatrix t k n S S = 1 := wilsonMatrix_apply_self (by omega)
  have hzero : ∀ S T, S ≠ T → t ≤ (S.1 ∩ T.1).card → wilsonMatrix t k n S T = 0 :=
    wilsonMatrix_apply_of_le
  have hmul := wilsonMatrix_mulVec (t := t) hk hk2
  set A := wilsonMatrix t k n with hAdef
  have h0 := wilsonEigenvalue_zero_eq ht hk hk2
  have hmid : ∀ e, 1 ≤ e → e ≤ t → wilsonEigenvalue t k n e = 0 :=
    fun e he1 het => wilsonEigenvalue_eq_zero ht hk hk2 he1 het
  set μ : ℝ := c * min ((r : ℝ) / ((k : ℝ) - t + 1)) 1 with hμdef
  set f := famIndicator k F with hf
  set P : ℕ → Slice n k → ℝ := fun e => degreeProj e f with hP
  have hmax : maxDeg n k = k := by
    unfold maxDeg; exact Nat.min_eq_left (by omega)
  have hcomp : ∀ S, f S = ∑ e ∈ Finset.range (k + 1), P e S := by
    intro S
    have := congrFun (degreeProj_sum_eq (n := n) (r := k) hr0 hrn f) S
    rw [hmax] at this
    exact this.symm
  have hN : (0 : ℝ) < (Fintype.card (Slice n k) : ℝ) := by exact_mod_cast Fintype.card_pos
  have horth : ∀ d e, d ≠ e → ∑ S, P d S * P e S = 0 := by
    intro d e hde
    have h := degreeProj_orthogonal_of_ne (n := n) (r := k) hr0 hrn f d e hde
    simp only [l2Inner, avg] at h
    exact (div_eq_zero_iff.mp h).resolve_right hN.ne'
  have hforth : ∀ E : Finset ℕ, ∀ d ∈ E, ∀ e ∈ E, d ≠ e → ∑ S, P d S * P e S = 0 :=
    fun E d _ e _ hde => horth d e hde
  have hf01 : ∀ S, f S = 0 ∨ f S = 1 := by
    intro S; by_cases h : S.1 ∈ F <;> simp [hf, famIndicator, h]
  have hA : ∀ S, f S * (A.mulVec f) S = f S := by
    intro S
    rcases hf01 S with h | h
    · rw [h]; ring
    · have hSF : S.1 ∈ F := by
        by_contra hS; simp [hf, famIndicator, hS] at h
      have : (A.mulVec f) S = 1 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single S]
        · rw [hdiag S, h]; ring
        · intro T _ hTS
          rcases hf01 T with hT | hT
          · rw [hT, mul_zero]
          · have hTF : T.1 ∈ F := by
              by_contra hT'; simp [hf, famIndicator, hT'] at hT
            rw [hzero S T (Ne.symm hTS) (hFi _ hSF _ hTF), zero_mul]
        · intro hS; exact absurd (Finset.mem_univ S) hS
      rw [this, h]; norm_num
  have hsumf : ∑ S, f S = ∑ e ∈ Finset.range (k + 1), wilsonEigenvalue t k n e * ∑ S, P e S ^ 2 := by
    calc ∑ S, f S = ∑ S, f S * (A.mulVec f) S := (Finset.sum_congr rfl fun S _ => (hA S).symm)
      _ = ∑ S, (∑ d ∈ Finset.range (k + 1), P d S) *
            (∑ e ∈ Finset.range (k + 1), wilsonEigenvalue t k n e * P e S) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← hcomp S, hmul f]
      _ = _ := sum_mul_orth P (fun e => wilsonEigenvalue t k n e) _ (hforth _)
  have hQ0 : ∑ S, P 0 S ^ 2 = (Fintype.card (Slice n k) : ℝ) * (avg f) ^ 2 := by
    have : P 0 = fun _ => avg f := _root_.Slice.SpectralUtils.degreeProj_zero_eq_avg hr0 hrn f
    simp [this]
  have hhigh : ∀ S, highPart t f S = ∑ e ∈ Finset.Ico (t + 1) (k + 1), P e S := by
    intro S
    have h1 := Finset.sum_range_add_sum_Ico (fun e => P e S) (show t + 1 ≤ k + 1 by omega)
    unfold highPart lowPart
    rw [hcomp S, ← h1]
    simp [hP]
  have hH : ∑ S, highPart t f S ^ 2 = ∑ e ∈ Finset.Ico (t + 1) (k + 1), ∑ S, P e S ^ 2 := by
    have := sum_mul_orth P (fun _ => 1) (Finset.Ico (t + 1) (k + 1)) (hforth _)
    simp only [one_mul] at this
    simpa [sq, hhigh] using this
  have hQnn : ∀ e, 0 ≤ ∑ S, P e S ^ 2 := fun e => Finset.sum_nonneg fun S _ => sq_nonneg _
  have hsplit : ∑ e ∈ Finset.range (k + 1), wilsonEigenvalue t k n e * ∑ S, P e S ^ 2 =
      wilsonEigenvalue t k n 0 * ∑ S, P 0 S ^ 2 +
        ∑ e ∈ Finset.Ico (t + 1) (k + 1), wilsonEigenvalue t k n e * ∑ S, P e S ^ 2 := by
    rw [← Finset.sum_range_add_sum_Ico _ (show t + 1 ≤ k + 1 by omega), Finset.sum_range_succ']
    congr 1
    have : ∀ e ∈ Finset.range t, wilsonEigenvalue t k n (e + 1) * ∑ S, P (e + 1) S ^ 2 = 0 := by
      intro e he
      have he' := Finset.mem_range.mp he
      rw [hmid (e + 1) (by omega) (by omega), zero_mul]
    rw [Finset.sum_eq_zero this, zero_add]
  have htail : μ * ∑ e ∈ Finset.Ico (t + 1) (k + 1), ∑ S, P e S ^ 2 ≤
      ∑ e ∈ Finset.Ico (t + 1) (k + 1), wilsonEigenvalue t k n e * ∑ S, P e S ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have he' := Finset.mem_Ico.mp he
    have : μ ≤ wilsonEigenvalue t k n e := hev hk hr hn e (by omega) (by omega)
    exact mul_le_mul_of_nonneg_right this (hQnn e)
  set N : ℝ := (Fintype.card (Slice n k) : ℝ) with hNdef
  have hsumf' : ∑ S, f S = N * avg f := by
    simp only [avg]; field_simp; first | rfl | ring
  set X := sliceNormSq (highPart t f) with hXdef
  have hXN : N * X = ∑ S, highPart t f S ^ 2 := by
    simp only [hXdef, sliceNormSq, avg]; field_simp; first | rfl | ring
  have hmain0 : wilsonEigenvalue t k n 0 * (N * avg f ^ 2) + μ * (N * X) ≤ N * avg f := by
    rw [hXN, hH, ← hQ0, ← hsumf', hsumf, hsplit]
    linarith
  have hapos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hbpos : (0 : ℝ) < (Nat.choose (n - t) (k - t) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hE0 : 0 ≤ avg f := by
    simp only [avg]
    exact div_nonneg (Finset.sum_nonneg fun S _ => by
    show (0 : ℝ) ≤ f S
    rcases hf01 S with h | h <;> rw [h] <;> norm_num) hN.le
  have hX0 : 0 ≤ X := by
    simp only [hXdef, sliceNormSq, avg]
    exact div_nonneg (Finset.sum_nonneg fun S _ => sq_nonneg _) hN.le
  have hmain : ((Nat.choose n k : ℝ) / (Nat.choose (n - t) (k - t) : ℝ)) * avg f ^ 2 + μ * X ≤
      avg f := by
    rw [h0] at hmain0
    have : N * (((Nat.choose n k : ℝ) / (Nat.choose (n - t) (k - t) : ℝ)) * avg f ^ 2 + μ * X) ≤
        N * avg f := by nlinarith
    exact le_of_mul_le_mul_left this hN
  have hkt : (t : ℝ) ≤ k := by exact_mod_cast (by omega : t ≤ k)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hkt1 : (0 : ℝ) < (k : ℝ) - t + 1 := by linarith
  have hMpos : 0 < min ((r : ℝ) / ((k : ℝ) - t + 1)) 1 := lt_min (div_pos hr' hkt1) one_pos
  have hKM : 1 ≤ max ((k : ℝ) / r) 1 * min ((r : ℝ) / ((k : ℝ) - t + 1)) 1 := by
    rcases min_cases ((r : ℝ) / ((k : ℝ) - t + 1)) 1 with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
      have h1 : (k : ℝ) / r ≤ max ((k : ℝ) / r) 1 := le_max_left _ _
      have h2 : 1 ≤ (k : ℝ) / r * (r / ((k : ℝ) - t + 1)) := by
        rw [div_mul_div_comm, le_div_iff₀ (mul_pos hr' hkt1)]
        have : (t : ℝ) ≥ 1 := by exact_mod_cast ht
        nlinarith
      calc (1 : ℝ) ≤ (k : ℝ) / r * (r / ((k : ℝ) - t + 1)) := h2
        _ ≤ _ := by gcongr
    · rw [h, mul_one]; exact le_max_right _ _
  exact stability_arith (a := (Nat.choose n k : ℝ)) (b := (Nat.choose (n - t) (k - t) : ℝ))
    (E := avg f) (μ := μ) (X := X) (c := c) (M := min ((r : ℝ) / ((k : ℝ) - t + 1)) 1)
    (K := max ((k : ℝ) / r) 1) hapos hbpos hE0 hX0 le_rfl hc hMpos hKM hmain

end

end Applications

end

end Invariance.FKMW
