import Invariance.FKMW.Applications.Wilson.Arith
import Invariance.FKMW.Applications.Wilson.MatrixConstruction
import Slice.Harmonic.L2Orthogonality

/-!
# Wilson's matrix and the spectral stability bound

Theorem 9.5 and Lemma 9.8 of Filmus, Kindler, Mossel and Wimmer, *Invariance principle on the
slice*.

* `wilson_matrix'` (existence of Wilson's matrix) is witnessed by the explicit matrix
  `wilsonMatrix t k n = I + ∑_{i<t} (-1)^{t-1-i} C(k-1-i,k-t)/C(n-k-t+i,k-t) · D_{k-i}`
  (Wilson 1984), `D_j(S,T) = C(k-|S∩T|, j)`; its spectrum comes from the eigenvalues of the
  disjointness kernels `D_j` (`op_disjKernel_eq_sum`).
* `stability_fourier'` is derived from `wilson_matrix'`, `wilson_eigenvalue_props'` and
  `wilson_ev_lower_all`.
-/

namespace Invariance.FKMW

section

namespace Applications
open Slice Probability

open scoped BigOperators

noncomputable section

lemma two_mul_le_of_wilson {t k n : ℕ} (ht : 2 ≤ t) (hk : t + 1 ≤ k)
    (hn : (t + 1) * (k - t + 1) ≤ n) : 2 * k ≤ n := by
  obtain ⟨m, rfl⟩ : ∃ m, k = t + 1 + m := ⟨k - (t + 1), by omega⟩
  have h1 : t + 1 + m - t + 1 = m + 2 := by omega
  rw [h1] at hn
  nlinarith [Nat.mul_le_mul_right m (show 1 ≤ t - 1 by omega), Nat.sub_add_cancel (show 1 ≤ t by omega)]

/-- **Wilson's matrix** (existence, Theorem 9.5): for `t ≥ 2`, `k ≥ t + 1` and
`n ≥ (t+1)(k-t+1)` there is a symmetric matrix on `([n] choose k)` with unit diagonal, vanishing on
distinct pairs that meet in at least `t` points, acting on degree `e` as `wilsonEigenvalue t k n e`.
The witness is `wilsonMatrix t k n`. -/
theorem wilson_matrix' {t k n : ℕ} (ht : 2 ≤ t) (hk : t + 1 ≤ k)
    (hn : (t + 1) * (k - t + 1) ≤ n) :
    ∃ A : Matrix (Slice n k) (Slice n k) ℝ, A.IsSymm ∧ (∀ S, A S S = 1) ∧
      (∀ S T, S ≠ T → t ≤ (S.1 ∩ T.1).card → A S T = 0) ∧
      ∀ f : Slice n k → ℝ, A.mulVec f = fun S =>
        ∑ e ∈ Finset.range (k + 1), wilsonEigenvalue t k n e * degreeProj e f S :=
  ⟨wilsonMatrix t k n, wilsonMatrix_isSymm t k n, wilsonMatrix_apply_self (by omega),
    wilsonMatrix_apply_of_le, wilsonMatrix_mulVec hk (two_mul_le_of_wilson ht hk hn)⟩

/-! ### The spectral stability bound -/

/-- Weighted Pythagoras for a pairwise orthogonal family. -/
lemma sum_mul_orth {X : Type*} [Fintype X] (u : ℕ → X → ℝ) (c : ℕ → ℝ) (E : Finset ℕ)
    (h : ∀ d ∈ E, ∀ e ∈ E, d ≠ e → ∑ x, u d x * u e x = 0) :
    ∑ x, (∑ d ∈ E, u d x) * (∑ e ∈ E, c e * u e x) = ∑ e ∈ E, c e * ∑ x, u e x ^ 2 := by
  classical
  have h1 : ∀ x, (∑ d ∈ E, u d x) * (∑ e ∈ E, c e * u e x) =
      ∑ d ∈ E, ∑ e ∈ E, c e * (u d x * u e x) := by
    intro x
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring
  simp_rw [h1]
  calc ∑ x, ∑ d ∈ E, ∑ e ∈ E, c e * (u d x * u e x)
      = ∑ d ∈ E, ∑ x, ∑ e ∈ E, c e * (u d x * u e x) := Finset.sum_comm
    _ = ∑ d ∈ E, ∑ e ∈ E, ∑ x, c e * (u d x * u e x) :=
        Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ e ∈ E, c e * ∑ x, u e x ^ 2 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.sum_eq_single_of_mem d hd]
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
        · intro e he hne
          have := h d hd e he (Ne.symm hne)
          calc ∑ x, c e * (u d x * u e x) = c e * ∑ x, u d x * u e x := by rw [Finset.mul_sum]
            _ = 0 := by rw [this, mul_zero]

/-- The final real-arithmetic step of `stability_fourier'`. -/
lemma stability_arith {a b E μ X c M K : ℝ} (ha : 0 < a) (hb : 0 < b) (hE : 0 ≤ E) (hX : 0 ≤ X)
    (hμ : c * M ≤ μ) (hc : 0 < c) (hM : 0 < M) (hK : 1 ≤ K * M)
    (hmain : (a / b) * E ^ 2 + μ * X ≤ E) : X ≤ (1 / c) * K * (b / a - E) := by
  have hμ0 : 0 < μ := lt_of_lt_of_le (mul_pos hc hM) hμ
  have hl : 0 < a / b := div_pos ha hb
  have hlm : (a / b) * (b / a) = 1 := by field_simp
  have hμX : 0 ≤ μ * X := mul_nonneg hμ0.le hX
  have hEm : E ≤ b / a := by
    by_contra hcon
    push Not at hcon
    have h1 : 1 < (a / b) * E := by
      calc 1 = (a / b) * (b / a) := hlm.symm
        _ < (a / b) * E := mul_lt_mul_of_pos_left hcon hl
    have : E < (a / b) * E * E := by nlinarith
    nlinarith
  have hsq : 0 ≤ (a / b) * (E - b / a) ^ 2 := mul_nonneg hl.le (sq_nonneg _)
  have hμX' : μ * X ≤ b / a - E := by nlinarith
  have hcMX : c * M * X ≤ b / a - E := le_trans (mul_le_mul_of_nonneg_right hμ hX) hμX'
  have hK0 : 0 ≤ K := by
    by_contra h; push Not at h; nlinarith
  have h2 : X ≤ K * M * X := by nlinarith
  have h3 : K * M * X * c ≤ K * (b / a - E) := by
    have := mul_le_mul_of_nonneg_left hcMX hK0
    nlinarith
  have h4 : X * c ≤ K * (b / a - E) := by nlinarith
  calc X = (X * c) / c := by field_simp
    _ ≤ K * (b / a - E) / c := by gcongr
    _ = (1 / c) * K * (b / a - E) := by ring

/-- **Lemma 9.8** (Lovász–Friedgut).  For `t ≥ 2` there is `C > 0` such that for `k ≥ t + 1` and
`n = (t+1)(k-t+1) + r` with `r > 0`, every `t`-intersecting `F ⊆ ([n] choose k)` satisfies
`‖1_F^{>t}‖² ≤ C max(k/r, 1) (C(n-t,k-t)/C(n,k) - E[1_F])`. -/
theorem stability_fourier' (t : ℕ) (ht : 2 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n r : ℕ}, t + 1 ≤ k → 0 < r → n = (t + 1) * (k - t + 1) + r →
      ∀ F : Finset (Finset (Fin n)), IsUniform k F → IsTIntersecting t F →
        sliceNormSq (highPart t (famIndicator k F)) ≤
          C * max ((k : ℝ) / r) 1 *
            ((Nat.choose (n - t) (k - t) : ℝ) / (Nat.choose n k : ℝ) - avg (famIndicator k F)) := by
  classical
  obtain ⟨c, hc, hev⟩ := wilson_ev_lower_all t ht
  refine ⟨1 / c, by positivity, ?_⟩
  intro k n r hk hr hn F hFu hFi
  have hn' : (t + 1) * (k - t + 1) ≤ n := by rw [hn]; exact Nat.le_add_right _ _
  have hk2 := two_mul_le_of_wilson ht hk hn'
  have hr0 : 0 < k := by omega
  have hrn : k < n := by omega
  haveI : Nonempty (Slice n k) := ⟨⟨_root_.Slice.baseSet n k, _root_.Slice.Fourier.baseSet_card n k hr0 hrn⟩⟩
  obtain ⟨A, -, hdiag, hzero, hmul⟩ := wilson_matrix' ht hk hn'
  obtain ⟨h0, hmid, -⟩ := wilson_eigenvalue_props' ht hk hn'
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
  -- `⟨1_F, A 1_F⟩ = ∑ 1_F`, since `A` vanishes on distinct pairs of `F` and has unit diagonal;
  -- expand both sides in the degree decomposition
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
  -- the degree-0 part and the part of degree `> t`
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
  -- `λ_e = 0` for `1 ≤ e ≤ t` and `λ_e ≥ μ` for `e > t`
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
  -- the ratio constant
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
        have : (t : ℝ) ≥ 1 := by exact_mod_cast (by omega : 1 ≤ t)
        nlinarith
      calc (1 : ℝ) ≤ (k : ℝ) / r * (r / ((k : ℝ) - t + 1)) := h2
        _ ≤ _ := by gcongr
    · rw [h, mul_one]; exact le_max_right _ _
  have key := stability_arith (a := (Nat.choose n k : ℝ)) (b := (Nat.choose (n - t) (k - t) : ℝ))
    (E := avg f) (μ := μ) (X := X) (c := c) (M := min ((r : ℝ) / ((k : ℝ) - t + 1)) 1)
    (K := max ((k : ℝ) / r) 1) hapos hbpos hE0 hX0 le_rfl hc hMpos hKM hmain
  have hm : (Nat.choose (n - t) (k - t) : ℝ) / (Nat.choose n k : ℝ) =
      (Nat.choose (n - t) (k - t) : ℝ) / (Nat.choose n k : ℝ) := rfl
  calc X ≤ (1 / c) * max ((k : ℝ) / r) 1 * ((Nat.choose (n - t) (k - t) : ℝ) /
        (Nat.choose n k : ℝ) - avg f) := key
    _ = _ := rfl

end

end Applications

end

end Invariance.FKMW
