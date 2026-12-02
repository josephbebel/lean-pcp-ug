import Invariance.FKMW.Applications.TEKRStability.Claim1
import Invariance.FKMW.Applications.TEKRStability.Classify

/-!
# A junta family close to a near-extremal `t`-intersecting family is a star or Frankl family

The two middle steps of the proof of Theorem 9.3 of Filmus, Kindler, Mossel and Wimmer,
*Invariance principle on the slice* (`tekr_core`).  Let `F ⊆ ([n] choose k)` be
`t`-intersecting with `|F| = C(n-t,k-t) - ε C(n,k)`, `n = (t+1)(k-t+1) + r`, and let
`juntaFam k J P` be a junta family on at most `M` coordinates close to `F`.  First, the pattern
family `P` is `t`-intersecting (`patClass_le_symmDiff`); second, by `tekr_classify` and the
density bounds `density_patClass_ge` and `density_juntaFam_le`, `P` is a `t`-star or a
`(t,1)`-Frankl pattern family, since otherwise the junta family, and hence `F`, would have density
noticeably below `((k-t+1)/n)^t`.
-/

namespace Invariance.FKMW

section

namespace Applications

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- Arithmetic of the parameter regime `n = (t+1)(k-t+1) + r`, `r > 0`, `k ≥ t+1`, `t ≥ 2`. -/
lemma tekr_params {t k r n : ℕ} (ht : 2 ≤ t) (hk : t + 1 ≤ k) (hr : 0 < r)
    (hn : n = (t + 1) * (k - t + 1) + r) : 3 * k ≤ n + t ∧ (t + 1) * (k - t + 1) < n := by
  obtain ⟨j, rfl⟩ : ∃ j, k = t + j + 1 := ⟨k - t - 1, by omega⟩
  have h1 : t + j + 1 - t + 1 = j + 2 := by omega
  rw [h1] at hn
  refine ⟨?_, ?_⟩
  · nlinarith [Nat.mul_le_mul_right j ht]
  · rw [h1]; omega

/-- `C(n-t,k-t)/C(n,k) ≥ ((k-t+1)/n)^t`. -/
lemma choose_ratio_ge {N k t : ℕ} (hk : t ≤ k) (hkN : k ≤ N) (hN : 0 < N) :
    (((k : ℝ) - t + 1) / N) ^ t ≤ (Nat.choose (N - t) (k - t) : ℝ) / (Nat.choose N k : ℝ) := by
  have hid := choose_descFactorial_identity (n := N) (r := k) (b := t) (c := 0) hk
    (by omega) hkN
  simp only [Nat.descFactorial_zero, mul_one, add_zero] at hid
  have hidR : (N.choose k : ℝ) * (k.descFactorial t : ℝ) =
      ((N - t).choose (k - t) : ℝ) * (N.descFactorial t : ℝ) := by exact_mod_cast hid
  have hCpos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkN
  have hdN : (0 : ℝ) < (N.descFactorial t : ℝ) := by
    have : 0 < N.descFactorial t := Nat.descFactorial_pos.2 (by omega)
    exact_mod_cast this
  have hratio : ((N - t).choose (k - t) : ℝ) / (N.choose k : ℝ) =
      (k.descFactorial t : ℝ) / (N.descFactorial t : ℝ) := by
    rw [div_eq_div_iff hCpos.ne' hdN.ne']; linarith
  rw [hratio, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    Nat.cast_prod, ← Finset.prod_div_distrib]
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  calc (((k : ℝ) - t + 1) / N) ^ t = ∏ i ∈ Finset.range t, (((k : ℝ) - t + 1) / N) := by
        rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range t, (((k - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ)) := by
        refine Finset.prod_le_prod₀ ?_ ?_
        · intro i hi
          have hkt : (t : ℝ) ≤ k := by exact_mod_cast hk
          have : (0 : ℝ) ≤ (k : ℝ) - t + 1 := by linarith
          positivity
        · intro i hi
          have hit : i < t := Finset.mem_range.1 hi
          have h1 : ((k - i : ℕ) : ℝ) = k - i := Nat.cast_sub (by omega)
          have h2 : ((N - i : ℕ) : ℝ) = N - i := Nat.cast_sub (by omega)
          rw [h1, h2]
          have hNi : (0 : ℝ) < N - i := by
            have : (i : ℝ) < N := by exact_mod_cast (by omega : i < N)
            linarith
          rw [div_le_div_iff₀ hNR hNi]
          have hit' : (i : ℝ) + 1 ≤ t := by exact_mod_cast hit
          have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          have hkt : (t : ℝ) ≤ k := by exact_mod_cast hk
          have hpos : (0 : ℝ) ≤ (k : ℝ) - t + 1 := by linarith
          nlinarith

lemma muJ_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {J : Finset (Fin n)}
    {P : Finset (Finset (Fin n))} (hP : ∀ B ∈ P, B ⊆ J) : muJ p J P ≤ 1 := by
  have h1 : muJ p J P ≤ ∑ B ∈ J.powerset, p ^ B.card * (1 - p) ^ (J.card - B.card) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro B hB; exact Finset.mem_powerset.mpr (hP B hB)
    · intro B _ _
      have : 0 ≤ 1 - p := by linarith
      positivity
  have h2 := Finset.sum_pow_mul_eq_add_pow p (1 - p) J
  have : p + (1 - p) = 1 := by ring
  rw [this, one_pow] at h2
  exact h1.trans h2.le

lemma abs_pow_sub_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (m : ℕ) : |a ^ m - b ^ m| ≤ m * |a - b| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : a ^ (m + 1) - b ^ (m + 1) = a ^ m * (a - b) + b * (a ^ m - b ^ m) := by ring
    rw [h1]
    have h2 : |a ^ m * (a - b)| ≤ |a - b| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg ha0 m)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha0 ha1)
    have h3 : |b * (a ^ m - b ^ m)| ≤ m * |a - b| := by
      rw [abs_mul, abs_of_nonneg hb0]
      calc b * |a ^ m - b ^ m| ≤ 1 * |a ^ m - b ^ m| :=
            mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
        _ ≤ m * |a - b| := by linarith
    calc _ ≤ |a ^ m * (a - b)| + |b * (a ^ m - b ^ m)| := abs_add_le _ _
      _ ≤ (↑(m + 1) : ℝ) * |a - b| := by push_cast; linarith

lemma abs_term_sub_le {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (b c : ℕ) :
    |p ^ b * (1 - p) ^ c - q ^ b * (1 - q) ^ c| ≤ (b + c : ℝ) * |p - q| := by
  have h1 := abs_pow_sub_pow_le hp0 hp1 hq0 hq1 b
  have h2 := abs_pow_sub_pow_le (a := 1 - p) (b := 1 - q) (by linarith) (by linarith)
    (by linarith) (by linarith) c
  have h3 : |(1 - p) - (1 - q)| = |p - q| := by rw [← abs_neg]; congr 1; ring
  rw [h3] at h2
  have h4 : p ^ b * (1 - p) ^ c - q ^ b * (1 - q) ^ c =
      (p ^ b - q ^ b) * (1 - p) ^ c + q ^ b * ((1 - p) ^ c - (1 - q) ^ c) := by ring
  rw [h4]
  have e1 : |(p ^ b - q ^ b) * (1 - p) ^ c| ≤ b * |p - q| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (show (0 : ℝ) ≤ 1 - p by linarith) c)]
    calc |p ^ b - q ^ b| * (1 - p) ^ c ≤ |p ^ b - q ^ b| * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (show (0 : ℝ) ≤ 1 - p by linarith) (show 1 - p ≤ 1 by linarith)) (abs_nonneg _)
      _ = |p ^ b - q ^ b| := mul_one _
      _ ≤ _ := h1
  have e2 : |q ^ b * ((1 - p) ^ c - (1 - q) ^ c)| ≤ c * |p - q| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 b)]
    calc q ^ b * |(1 - p) ^ c - (1 - q) ^ c| ≤ 1 * |(1 - p) ^ c - (1 - q) ^ c| :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1) (abs_nonneg _)
      _ = |(1 - p) ^ c - (1 - q) ^ c| := one_mul _
      _ ≤ _ := h2
  calc _ ≤ |(p ^ b - q ^ b) * (1 - p) ^ c| + |q ^ b * ((1 - p) ^ c - (1 - q) ^ c)| :=
        abs_add_le _ _
    _ ≤ _ := by linarith

lemma abs_muJ_sub_le {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {J : Finset (Fin n)} {P : Finset (Finset (Fin n))} (hP : ∀ B ∈ P, B ⊆ J) :
    |muJ p J P - muJ q J P| ≤ 2 ^ J.card * J.card * |p - q| := by
  unfold muJ
  rw [← Finset.sum_sub_distrib]
  have h1 : |∑ B ∈ P, (p ^ B.card * (1 - p) ^ (J.card - B.card) -
      q ^ B.card * (1 - q) ^ (J.card - B.card))| ≤
      ∑ B ∈ P, (J.card : ℝ) * |p - q| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B hB => ?_)
    have := abs_term_sub_le hp0 hp1 hq0 hq1 B.card (J.card - B.card)
    have hBJ : B.card ≤ J.card := Finset.card_le_card (hP B hB)
    have : ((B.card : ℝ) + ((J.card - B.card : ℕ) : ℝ)) = J.card := by
      rw [Nat.cast_sub hBJ]; ring
    calc _ ≤ _ := abs_term_sub_le hp0 hp1 hq0 hq1 B.card (J.card - B.card)
      _ = (J.card : ℝ) * |p - q| := by rw [this]
  refine h1.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hPc : (P.card : ℝ) ≤ 2 ^ J.card := by
    have : P.card ≤ J.powerset.card :=
      Finset.card_le_card fun B hB => Finset.mem_powerset.mpr (hP B hB)
    rw [Finset.card_powerset] at this
    exact_mod_cast this
  have hnn : 0 ≤ (J.card : ℝ) * |p - q| := by positivity
  calc (P.card : ℝ) * ((J.card : ℝ) * |p - q|) ≤ 2 ^ J.card * ((J.card : ℝ) * |p - q|) :=
        mul_le_mul_of_nonneg_right hPc hnn
    _ = 2 ^ J.card * J.card * |p - q| := by ring

lemma gap_arith {γ δ0 ε pt mup mup' c ratio b Eg Ef δ' m : ℝ} (hγ : 0 < γ) (hδ0 : δ0 ≤ γ / 4)
    (hε : ε ≤ δ0) (hδ' : δ' ≤ δ0) (hG : Eg ≤ mup * (1 + ratio)) (hm1 : mup ≤ 1)
    (hr0 : 0 ≤ ratio) (hrb : ratio ≤ b) (hab : c + b ≤ γ / 4) (hmu : mup ≤ mup' + c)
    (hgap : mup' ≤ pt - γ) (hpt : pt ≤ m) (hEf : Ef = m - ε) (hFG : Ef ≤ δ' + Eg) : False := by
  have h1 : mup * ratio ≤ ratio := mul_le_of_le_one_left hr0 hm1
  have h2 : Eg ≤ mup + ratio := by nlinarith
  linarith

set_option maxHeartbeats 1600000 in
/-- **Junta step of Theorem 9.3.**  For `t ≥ 2`, `λ > 0` and `M` there are `δ₀ > 0` and `N₀`
such that the following holds for `k ≥ t + 1`, `n = (t+1)(k-t+1) + r` with `r > 0`, `k/n ≥ λ`
and `n ≥ N₀`.  If `F ⊆ ([n] choose k)` is `t`-intersecting with
`|F| = C(n-t,k-t) - ε C(n,k)`, `ε ≤ δ₀`, and the junta family `juntaFam k J P` (`|J| ≤ M`,
patterns of size `≤ k`) differs from `F` in at most `δ₀ C(n,k)` sets, then the junta family is a
`t`-star or a `(t,1)`-Frankl family. -/
theorem tekr_core (t : ℕ) (ht : 2 ≤ t) (lam : ℝ) (hlam : 0 < lam) (M : ℕ) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∃ N0 : ℕ, ∀ {n k r : ℕ}, t + 1 ≤ k → 0 < r →
      n = (t + 1) * (k - t + 1) + r → lam ≤ (k : ℝ) / n → N0 ≤ n →
      ∀ F : Finset (Finset (Fin n)), IsUniform k F → IsTIntersecting t F →
      ∀ ε : ℝ, (F.card : ℝ) = (Nat.choose (n - t) (k - t) : ℝ) - ε * (Nat.choose n k : ℝ) →
      ε ≤ δ0 → ∀ J : Finset (Fin n), J.card ≤ M →
      ∀ P : Finset (Finset (Fin n)), (∀ B ∈ P, B ⊆ J ∧ B.card ≤ k) →
      ((symmDiff F (juntaFam k J P)).card : ℝ) / (Nat.choose n k : ℝ) ≤ δ0 →
      (∃ U : Finset (Fin n), U.card = t ∧ juntaFam k J P = tStar k U) ∨
      (∃ U : Finset (Fin n), U.card = t + 2 ∧ juntaFam k J P = franklFamily t k U) := by
  classical
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  set lam0 : ℝ := min lam (1 / 2) with hlam0def
  have hlam0 : 0 < lam0 := lt_min hlam (by norm_num)
  have hlam0lam : lam0 ≤ lam := min_le_left _ _
  have hlam0half : lam0 ≤ 1 / 2 := min_le_right _ _
  have hplo : 0 < lam / t := by positivity
  obtain ⟨γ, hγ, hclass⟩ := tekr_classify t ht (lam / t) hplo M
  set δ0 : ℝ := min (lam0 ^ M / 8) (γ / 4) with hδ0def
  have hδ0 : 0 < δ0 := lt_min (by positivity) (by positivity)
  set c1 : ℝ := 2 ^ M * M * t with hc1
  set Nreal : ℝ := ((M : ℝ) + t) / lam + (M : ℝ) ^ 2 + 2 * (M : ℝ) ^ 2 / lam +
    4 * (c1 + (M : ℝ) ^ 2 / lam) / γ with hNreal
  have hNreal0 : 0 ≤ Nreal := by positivity
  refine ⟨δ0, hδ0, ⌈Nreal⌉₊ + 1, ?_⟩
  intro n k r hk hr hn hlamk hN0 F hF hFi ε hε hεδ J hJ P hP hδ
  obtain ⟨h3k, hnr⟩ := tekr_params ht hk hr hn
  have hn0 : 0 < n := by omega
  have hkn : k < n := by omega
  have hnR : Nreal < n := by
    have h1 : Nreal ≤ (⌈Nreal⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Nreal⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hN0
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hMR : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hJM : (J.card : ℝ) ≤ M := by exact_mod_cast hJ
  have hlamn : lam * n ≤ k := by
    have := (le_div_iff₀ hnpos).mp hlamk
    linarith
  have hkR : (3 * k : ℝ) ≤ n + t := by exact_mod_cast h3k
  have hkt : t ≤ k := by omega
  have hktR : (t : ℝ) ≤ k := by exact_mod_cast hkt
  -- the five regime inequalities
  have hE1 : ((M : ℝ) + t) / lam ≤ n := by
    have : ((M : ℝ) + t) / lam ≤ Nreal := by
      have : 0 ≤ (M : ℝ) ^ 2 + 2 * (M : ℝ) ^ 2 / lam + 4 * (c1 + (M : ℝ) ^ 2 / lam) / γ := by
        positivity
      linarith
    linarith
  have hE2 : (M : ℝ) ^ 2 ≤ n := by
    have : (M : ℝ) ^ 2 ≤ Nreal := by
      have : 0 ≤ ((M : ℝ) + t) / lam + 2 * (M : ℝ) ^ 2 / lam + 4 * (c1 + (M : ℝ) ^ 2 / lam) / γ := by
        positivity
      linarith
    linarith
  have hE3 : 2 * (M : ℝ) ^ 2 / lam ≤ n := by
    have : 2 * (M : ℝ) ^ 2 / lam ≤ Nreal := by
      have : 0 ≤ ((M : ℝ) + t) / lam + (M : ℝ) ^ 2 + 4 * (c1 + (M : ℝ) ^ 2 / lam) / γ := by
        positivity
      linarith
    linarith
  have hE4 : 4 * (c1 + (M : ℝ) ^ 2 / lam) / γ ≤ n := by
    have : 4 * (c1 + (M : ℝ) ^ 2 / lam) / γ ≤ Nreal := by
      have : 0 ≤ ((M : ℝ) + t) / lam + (M : ℝ) ^ 2 + 2 * (M : ℝ) ^ 2 / lam := by positivity
      linarith
    linarith
  have hMt : (M : ℝ) + t ≤ lam * n := by
    have := (div_le_iff₀ hlam).mp hE1
    linarith
  have hnk : 2 * k + J.card ≤ n := by
    have : (2 * k + J.card : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hJn : J.card ^ 2 ≤ n := by
    have : ((J.card : ℝ)) ^ 2 ≤ n := by
      have : (J.card : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJM 2
      linarith
    exact_mod_cast this
  -- density parameter
  set p : ℝ := (k : ℝ) / n with hpdef
  have hp0 : 0 < p := by
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  have hphalf : p ≤ 1 / 2 := by
    rw [hpdef, div_le_iff₀ hnpos]
    have : (2 * k + 1 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * k + 1 ≤ n)
    linarith
  have hp1 : p < 1 := by linarith
  have hlamp : lam ≤ p := hlamk
  have hlam0p : lam0 ≤ p := hlam0lam.trans hlamp
  have hlam0q : lam0 ≤ 1 - p := by linarith
  have hsmall : (J.card : ℝ) ^ 2 ≤ p * (1 - p) * n := by
    have h1 : (J.card : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJM 2
    have h2 : (M : ℝ) ^ 2 ≤ lam * n / 2 := by
      have := (div_le_iff₀ hlam).mp hE3
      linarith
    have h3 : p * (1 - p) * n ≥ p * n / 2 := by
      have h0 : 0 ≤ p * n * (1 / 2 - p) := mul_nonneg (mul_nonneg hp0.le hnpos.le) (by linarith)
      have e : p * (1 - p) * n = p * n / 2 + p * n * (1 / 2 - p) := by ring
      rw [e]; linarith
    have h4 : p * n = k := by rw [hpdef]; field_simp
    have h5 : lam * n ≤ p * n := by nlinarith
    nlinarith
  have hN : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hPsub : ∀ B ∈ P, B ⊆ J := fun B hB => (hP B hB).1
  -- Step 1: `P` is `t`-intersecting.
  have hkey : ∀ A ∈ P, ∀ B ∈ P, (A ∩ B).card < t → B.card ≤ A.card → False := by
    intro A hA B hB hAB hBA
    have hmc := patClass_le_symmDiff (t := t) (k := k) (F := F) hFi (J := J) (P := P) hnk hA hB
      (hP A hA).1 (hP B hB).1 (hP A hA).2 (hP B hB).2 hAB hBA
    have hd := density_patClass_ge hn0 hpdef hp0 hp1 (hP A hA).1 hsmall hJn
    have hlow : lam0 ^ M ≤ p ^ A.card * (1 - p) ^ (J.card - A.card) := by
      have hAJ : A.card ≤ J.card := Finset.card_le_card (hP A hA).1
      have h1 : lam0 ^ A.card ≤ p ^ A.card := pow_le_pow_left₀ hlam0.le hlam0p _
      have h2 : lam0 ^ (J.card - A.card) ≤ (1 - p) ^ (J.card - A.card) :=
        pow_le_pow_left₀ hlam0.le hlam0q _
      have h3 : lam0 ^ J.card = lam0 ^ A.card * lam0 ^ (J.card - A.card) := by
        rw [← pow_add]; congr 1; omega
      have h4 : lam0 ^ M ≤ lam0 ^ J.card :=
        pow_le_pow_of_le_one hlam0.le (by linarith) hJ
      calc lam0 ^ M ≤ lam0 ^ J.card := h4
        _ = lam0 ^ A.card * lam0 ^ (J.card - A.card) := h3
        _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hmcR : ((patClass k J A).card : ℝ) ≤ 2 * (symmDiff F (juntaFam k J P)).card := by
      exact_mod_cast hmc
    have h5 : lam0 ^ M / 2 ≤ ((patClass k J A).card : ℝ) / (Nat.choose n k : ℝ) := by
      linarith
    have h6 : lam0 ^ M / 4 ≤ ((symmDiff F (juntaFam k J P)).card : ℝ) / (Nat.choose n k : ℝ) := by
      have h6a : ((patClass k J A).card : ℝ) / (Nat.choose n k : ℝ) ≤
          2 * (((symmDiff F (juntaFam k J P)).card : ℝ) / (Nat.choose n k : ℝ)) := by
        calc ((patClass k J A).card : ℝ) / (Nat.choose n k : ℝ)
            ≤ (2 * ((symmDiff F (juntaFam k J P)).card : ℝ)) / (Nat.choose n k : ℝ) :=
              div_le_div_of_nonneg_right hmcR hN.le
          _ = 2 * (((symmDiff F (juntaFam k J P)).card : ℝ) / (Nat.choose n k : ℝ)) := by ring
      linarith
    have h7 : δ0 ≤ lam0 ^ M / 8 := min_le_left _ _
    have : 0 < lam0 ^ M := by positivity
    linarith
  have hPint : IsTIntersecting t P := by
    intro A hA B hB
    by_contra hcon
    have hAB : (A ∩ B).card < t := not_le.mp hcon
    rcases le_total B.card A.card with hBA | hAB'
    · exact hkey A hA B hB hAB hBA
    · exact hkey B hB A hA (by rwa [Finset.inter_comm]) hAB'
  -- Step 2: classification.
  have hp'lo : lam / t ≤ ((k : ℝ) - t + 1) / n := by
    rw [div_le_div_iff₀ (by positivity) hnpos]
    nlinarith
  have hp'hi : ((k : ℝ) - t + 1) / n ≤ 1 / ((t : ℝ) + 1) := by
    rw [div_le_div_iff₀ hnpos (by positivity)]
    have : (((t + 1) * (k - t + 1) : ℕ) : ℝ) < n := by exact_mod_cast hnr
    push_cast [Nat.cast_sub hkt] at this
    linarith
  rcases hclass J hJ P hPsub hPint _ hp'lo hp'hi with hgap | ⟨U, hUJ, hUc, hPeq⟩ | ⟨U, hUJ, hUc, hPeq⟩
  · exfalso
    -- the junta family has measure `≤ p'^t - γ + O(1/n)`, but `F` has measure `≥ p'^t - ε`
    set p' : ℝ := ((k : ℝ) - t + 1) / n with hp'def
    have hp'0 : 0 ≤ p' := by
      have : (0 : ℝ) ≤ (k : ℝ) - t + 1 := by linarith
      positivity
    have hp'1 : p' ≤ 1 := hp'hi.trans (by
      rw [div_le_one (by positivity)]; linarith)
    have hmuG := density_juntaFam_le (k := k) hn0 hpdef hp0 hp1 hJn hPsub
    have hlip := abs_muJ_sub_le hp0.le hp1.le hp'0 hp'1 hPsub
    have hdiff : p - p' = ((t : ℝ) - 1) / n := by
      rw [hpdef, hp'def]; field_simp; ring
    have habs : |p - p'| ≤ t / n := by
      rw [hdiff, abs_of_nonneg (div_nonneg (by linarith) hnpos.le)]
      exact div_le_div_of_nonneg_right (by linarith) hnpos.le
    have hc1n : (2 : ℝ) ^ J.card * J.card * |p - p'| ≤ c1 / n := by
      have h1 : (2 : ℝ) ^ J.card ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hJ
      have h2 : (2 : ℝ) ^ J.card * J.card ≤ 2 ^ M * M :=
        mul_le_mul h1 hJM (Nat.cast_nonneg _) (by positivity)
      calc (2 : ℝ) ^ J.card * J.card * |p - p'| ≤ 2 ^ M * M * (t / n) :=
            mul_le_mul h2 habs (abs_nonneg _) (by positivity)
        _ = c1 / n := by rw [hc1]; ring
    have hmu1 : muJ p J P ≤ muJ p' J P + c1 / n := by
      have := (abs_le.mp hlip).2
      linarith
    have hmuM := muJ_le_one hp0.le hp1.le hPsub
    have hratio0 : 0 ≤ (J.card : ℝ) ^ 2 / (2 * p * (1 - p) * n) := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    have hratio : (J.card : ℝ) ^ 2 / (2 * p * (1 - p) * n) ≤ (M : ℝ) ^ 2 / (lam * n) := by
      have h1 : (J.card : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJM 2
      have h2 : lam * n ≤ 2 * p * (1 - p) * n := by
        have : lam ≤ 2 * p * (1 - p) := by nlinarith
        nlinarith
      calc (J.card : ℝ) ^ 2 / (2 * p * (1 - p) * n) ≤ (M : ℝ) ^ 2 / (2 * p * (1 - p) * n) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ (M : ℝ) ^ 2 / (lam * n) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    have hab : c1 / n + (M : ℝ) ^ 2 / (lam * n) ≤ γ / 4 := by
      have h1 : c1 / n + (M : ℝ) ^ 2 / (lam * n) = (c1 + (M : ℝ) ^ 2 / lam) / n := by
        field_simp
      rw [h1, div_le_iff₀ hnpos]
      have := (div_le_iff₀ hγ).mp hE4
      linarith
    have hm := choose_ratio_ge hkt hkn.le hn0
    have hFcard : (F.card : ℝ) / (Nat.choose n k : ℝ) =
        (Nat.choose (n - t) (k - t) : ℝ) / (Nat.choose n k : ℝ) - ε := by
      rw [hε]; field_simp
    have hFG : (F.card : ℝ) / (Nat.choose n k : ℝ) ≤
        ((symmDiff F (juntaFam k J P)).card : ℝ) / (Nat.choose n k : ℝ) +
          ((juntaFam k J P).card : ℝ) / (Nat.choose n k : ℝ) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hN.le
      have : F.card ≤ (symmDiff F (juntaFam k J P)).card + (juntaFam k J P).card := by
        calc F.card ≤ (symmDiff F (juntaFam k J P) ∪ juntaFam k J P).card := by
              apply Finset.card_le_card
              intro S hS
              by_cases hG : S ∈ juntaFam k J P
              · exact Finset.mem_union_right _ hG
              · exact Finset.mem_union_left _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hS, hG⟩))
          _ ≤ _ := Finset.card_union_le _ _
      exact_mod_cast this
    exact gap_arith (γ := γ) (δ0 := δ0) (ε := ε) hγ (min_le_right _ _) hεδ hδ hmuG hmuM hratio0
      hratio hab hmu1 hgap hm hFcard hFG
  · left
    exact ⟨U, hUc, by rw [hPeq]; exact juntaFam_star hUJ⟩
  · right
    exact ⟨U, hUc, by rw [hPeq]; exact juntaFam_frankl hUJ⟩
end

end Applications

end

end Invariance.FKMW
