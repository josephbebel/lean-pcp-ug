import Invariance.FKMW.Applications.KindlerSafra.Simplify
import Invariance.FKMW.Applications.SmallBall.WeakBourgain
import Invariance.FKMW.Applications.HarmonicProjection.TailBound
import Invariance.FKMW.Applications.KindlerSafra.UniformTail

/-!
# Kindler–Safra for slices of density `p ≤ 1/2`

The proof of Theorem 8.5 (Kindler–Safra on the slice, §8) of Filmus–Kindler–Mossel–Wimmer,
*Invariance principle on the slice*, for `p ≤ 1/2`; the complementary range is obtained by
`S ↦ Sᶜ` in `kindler_safra`. The main result `kindler_safra_half_uniform` has constants uniform
for `p ∈ [p₀, 1/2]`; `kindler_safra_half` is the fixed-`p` form.

Steps: (1) the dichotomy and Wimmer's junta lemma give `J₀` with `|J₀| ≤ M` and
`Inf_ij[f] ≤ 8ε` for `i, j ∉ J₀`; (2) on every restricted slice `g_x`, a Bourgain-type tail bound
gives a variance bound (`rounding_core`); (3) rounding the cylinder means gives a `±1` function `h`
of `S ∩ J₀`; (4) if `h` is not of degree `≤ k`, the tail lower bound
(`degree_gt_k_tail_lower_bound`) contradicts the closeness of `f` and `h`.
-/

namespace Invariance.FKMW

section

namespace Applications
open Probability Slice

open scoped BigOperators
open Invariance.FKMW

noncomputable section

section Aux

variable {n r : ℕ}

lemma sliceNormSq_sub_comm (f h : Slice n r → ℝ) :
    sliceNormSq (fun S => f S - h S) = sliceNormSq (fun S => h S - f S) := by
  unfold sliceNormSq
  congr 1
  funext S
  ring

lemma sliceNormSq_sub_const_le {f : Slice n r → ℝ} (hf : IsPlusMinusOne f) :
    sliceNormSq (fun S => f S - 1) ≤ 4 := by
  unfold sliceNormSq
  have h1 : avg (fun S => (f S - 1) ^ 2) ≤ avg (fun _ : Slice n r => (4 : ℝ)) :=
    avg_le_avg' fun S => by rcases hf S with h | h <;> rw [h] <;> norm_num
  refine h1.trans ?_
  unfold avg
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card (Slice n r)) with h | h
  · simp [h]
  · have hc : (0 : ℝ) < Fintype.card (Slice n r) := by exact_mod_cast h
    exact le_of_eq (by field_simp)

lemma highPart_norm_le (hr : 0 < r) (hrn : r < n) (k : ℕ) (h f : Slice n r → ℝ) :
    sliceNormSq (highPart k h) ≤
      2 * sliceNormSq (fun S => h S - f S) + 2 * sliceNormSq (highPart k f) := by
  have hdecomp : highPart k h = fun S => highPart k (fun S => h S - f S) S + highPart k f S := by
    have : h = fun S => (h S - f S) + f S := by funext S; ring
    conv_lhs => rw [this]
    exact highPart_add hr hrn k _ _
  rw [hdecomp]
  refine (sliceNormSq_add_le _ _).trans ?_
  have := highPart_contraction hr hrn k (fun S => h S - f S)
  linarith

lemma regime_facts {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) {M Nt n r : ℕ}
    (hp : p = (r : ℝ) / n) (hn : 0 < n)
    (hB : (M : ℝ) ^ 2 / (p * (1 - p)) + 2 * M / p + 4 * M + 2 * (M + 1) + Nt + 2 ≤ n) :
    (M : ℝ) ^ 2 ≤ p * (1 - p) * n ∧ 2 * M ≤ r ∧ 4 * M ≤ n ∧ M + 1 ≤ n - r ∧ Nt ≤ n ∧
      0 < r ∧ r < n := by
  have hp1 : p < 1 := by linarith
  have hp1p : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hrp : (r : ℝ) = p * n := by rw [hp]; field_simp
  have t1 : 0 ≤ (M : ℝ) ^ 2 / (p * (1 - p)) := by positivity
  have t2 : 0 ≤ 2 * (M : ℝ) / p := by positivity
  have t3 : (0 : ℝ) ≤ 4 * M := by positivity
  have t4 : (0 : ℝ) ≤ 2 * (M + 1) := by positivity
  have t5 : (0 : ℝ) ≤ Nt := by positivity
  have h1 : (M : ℝ) ^ 2 / (p * (1 - p)) ≤ n := by linarith
  have h2 : 2 * (M : ℝ) / p ≤ n := by linarith
  have h3 : 4 * (M : ℝ) ≤ n := by linarith
  have h4 : 2 * ((M : ℝ) + 1) ≤ n := by linarith
  have h5 : (Nt : ℝ) ≤ n := by linarith
  have hr0 : 0 < r := by
    have : (0 : ℝ) < r := by rw [hrp]; positivity
    exact_mod_cast this
  have hrn : r < n := by
    have : (r : ℝ) < n := by rw [hrp]; nlinarith
    exact_mod_cast this
  refine ⟨?_, ?_, ?_, ?_, ?_, hr0, hrn⟩
  · rw [div_le_iff₀ hp1p] at h1; linarith
  · have : 2 * (M : ℝ) ≤ r := by
      rw [div_le_iff₀ hp0] at h2; rw [hrp]; linarith
    exact_mod_cast this
  · exact_mod_cast h3
  · have : ((M + 1 : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub hrn.le, hrp]
      push_cast
      nlinarith
    exact_mod_cast this
  · exact_mod_cast h5

end Aux

set_option maxHeartbeats 1600000 in
/-- **Kindler–Safra on the slice, uniform for `p ∈ [p₀, 1/2]`.** There is `C ≥ 1` such that for
every `0 < p₀ ≤ 1/2` and `k ≥ 2` there are `M` and `K > 0` such that every `±1` function `f` on
a slice `Slice n r` with `p₀ ≤ r/n ≤ 1/2` satisfies `‖f - h‖² ≤ K (ε^{1/C} + n^{-1/C})`,
`ε = ‖f^{>k}‖²`, for some `±1` function `h` of degree at most `k` that depends on at most `M`
coordinates (`SliceJunta M h`). `M` and `K` depend only on `p₀` and `k`. -/
theorem kindler_safra_half_uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p₀ : ℝ), 0 < p₀ → p₀ ≤ 1 / 2 → ∀ k : ℕ, 2 ≤ k →
      ∃ M : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ {n r : ℕ}, r ≤ n → 0 < n →
        p₀ ≤ (r : ℝ) / n → (r : ℝ) / n ≤ 1 / 2 →
        ∀ f : Slice n r → ℝ, IsPlusMinusOne f →
        ∃ h : Slice n r → ℝ, IsPlusMinusOne h ∧ HasDegreeAtMost k h ∧ SliceJunta M h ∧
          sliceNormSq (fun S => f S - h S) ≤
            K * (sliceNormSq (highPart k f) ^ (1 / C) + ((n : ℝ)) ^ (-(1 / C))) := by
  classical
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = 1 := ⟨_, rfl⟩
  have hCb : 0 < Cb := by rw [hCbdef]; norm_num
  refine ⟨max 1 Cb, le_max_left _ _, ?_⟩
  intro p₀ hp₀ hp₀h k hk
  have hk0 : 0 < k := by omega
  have hp₀1 : p₀ < 1 := by linarith
  have hp₀1p : 0 < p₀ * (1 - p₀) := mul_pos hp₀ (by linarith)
  obtain ⟨cb, W, hcb, hW, hWB⟩ := bourgain_weak_uniform (p₀ := p₀ / 2) (k := k) (C := Cb)
    (by positivity) (by linarith) (by omega) (by rw [hCbdef])
  obtain ⟨Jd, hJd, hD⟩ := pairwise_dichotomy_uniform p₀ hp₀ hp₀h k
  obtain ⟨Cj, hCj, hjunta⟩ := slice_junta_lemma
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = ⌈Cj * (4 * k) / (Jd / 2)⌉₊ := ⟨_, rfl⟩
  obtain ⟨Nt, ct, hct, htail⟩ := degree_gt_k_tail_lower_bound_uniform p₀ hp₀ hp₀h k M
  obtain ⟨q0, hq0def⟩ : ∃ q0 : ℝ, q0 = p₀ ^ M / 2 := ⟨_, rfl⟩
  have hq0 : 0 < q0 := by rw [hq0def]; positivity
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = ksK1 k cb W q0 Cb := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := by rw [hK1]; exact ksK1_nonneg k hcb hq0
  have hCks1 : 1 ≤ max 1 Cb := le_max_left _ _
  have hCkspos : 0 < max 1 Cb := by linarith
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = 1 / max 1 Cb := ⟨_, rfl⟩
  have hapos : 0 < a := by rw [hadef]; positivity
  have ha1 : a ≤ 1 := by
    rw [hadef, div_le_one hCkspos]; exact hCks1
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (M : ℝ) ^ 2 / (p₀ * (1 - p₀)) + 2 * M / p₀ + 4 * M +
      2 * (M + 1) + Nt + 2 := ⟨_, rfl⟩
  have hB2 : 2 ≤ B := by
    have : 0 ≤ (M : ℝ) ^ 2 / (p₀ * (1 - p₀)) := by positivity
    have : 0 ≤ 2 * (M : ℝ) / p₀ := by positivity
    have h3 : (0 : ℝ) ≤ 4 * M := by positivity
    have h4 : (0 : ℝ) ≤ 2 * ((M : ℝ) + 1) := by positivity
    have h5 : (0 : ℝ) ≤ Nt := by positivity
    rw [hBdef]; linarith
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, N0 = ⌈B⌉₊ := ⟨_, rfl⟩
  have hBN0 : B ≤ N0 := by rw [hN0]; exact Nat.le_ceil B
  have hN0pos : (0 : ℝ) < N0 := lt_of_lt_of_le (by linarith) hBN0
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min (Jd / 8) (min (ct / (2 + 8 * K1)) ((N0 : ℝ) ^ (-a))) :=
    ⟨_, rfl⟩
  have hθ1 : θ ≤ Jd / 8 := by rw [hθ]; exact min_le_left _ _
  have hθ2 : θ ≤ ct / (2 + 8 * K1) := by
    rw [hθ]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hθ3 : θ ≤ (N0 : ℝ) ^ (-a) := by
    rw [hθ]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact lt_min (by positivity) (lt_min (by positivity) (Real.rpow_pos_of_pos hN0pos _))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max (4 / θ) (4 * K1) := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; exact lt_max_of_lt_left (by positivity)
  have hK4 : 4 / θ ≤ K := by rw [hK]; exact le_max_left _ _
  have hK1K : 4 * K1 ≤ K := by rw [hK]; exact le_max_right _ _
  refine ⟨M, K, hKpos, ?_⟩
  intro n r hrn hn hlo0 hhi0 f hf
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (r : ℝ) / n := ⟨_, rfl⟩
  have hlo : p₀ ≤ p := by rw [hp]; exact hlo0
  have hp12 : p ≤ 1 / 2 := by rw [hp]; exact hhi0
  have hp0 : 0 < p := lt_of_lt_of_le hp₀ hlo
  have hp1 : p < 1 := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hrp : (r : ℝ) = p * n := by rw [hp]; field_simp
  have hr0 : 0 < r := by
    have : (0 : ℝ) < r := by rw [hrp]; positivity
    exact_mod_cast this
  have hrn' : r < n := by
    have : (r : ℝ) < n := by rw [hrp]; nlinarith
    exact_mod_cast this
  have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hεdef : ∃ ε : ℝ, ε = sliceNormSq (highPart k f) := ⟨_, rfl⟩
  obtain ⟨ε, hεd⟩ := hεdef
  rw [← hεd]
  have hε0 : 0 ≤ ε := by rw [hεd]; exact sliceNormSq_nonneg' _
  have hnorm1 : sliceNormSq f ≤ 1 := avg_sq_le_one_of_pm hf
  have hε1 : ε ≤ 1 := by
    rw [hεd]; exact (highPart_contraction hr0 hrn' k f).trans hnorm1
  have hεa : ε ≤ ε ^ a := by
    have := Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 hapos.le ha1
    rwa [Real.rpow_one] at this
  have hna0 : 0 ≤ (n : ℝ) ^ (-a) := Real.rpow_nonneg hnR.le _
  rw [← hadef]
  by_cases hs : θ ≤ ε ^ a + (n : ℝ) ^ (-a)
  · -- trivial regime: `h ≡ 1`
    refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_, ⟨∅, by simp, ?_⟩, ?_⟩
    · intro s hs'
      exact degreeProj_const_eq_zero_of_pos hr0 hrn' (by omega) 1
    · intro σ _ S; rfl
    · have h4 := sliceNormSq_sub_const_le hf
      have hspos : 0 < ε ^ a + (n : ℝ) ^ (-a) := lt_of_lt_of_le hθ0 hs
      have : 4 ≤ K * (ε ^ a + (n : ℝ) ^ (-a)) := by
        calc (4 : ℝ) = (4 / θ) * θ := by field_simp
          _ ≤ K * θ := mul_le_mul_of_nonneg_right hK4 hθ0.le
          _ ≤ K * (ε ^ a + (n : ℝ) ^ (-a)) := mul_le_mul_of_nonneg_left hs hKpos.le
      exact h4.trans this
  · -- good regime
    push Not at hs
    have hεθ : ε < θ := by linarith
    have hnθ : (n : ℝ) ^ (-a) < θ := by
      have : 0 ≤ ε ^ a := Real.rpow_nonneg hε0 _
      linarith
    have hNn : N0 < n := by
      by_contra hcon
      push Not at hcon
      have hcon' : (n : ℝ) ≤ N0 := by exact_mod_cast hcon
      have := Real.rpow_le_rpow_of_nonpos hnR hcon' (by linarith : -a ≤ 0)
      linarith
    have hBn : B ≤ n := by
      have : (N0 : ℝ) < n := by exact_mod_cast hNn
      linarith
    have hmono : p₀ * (1 - p₀) ≤ p * (1 - p) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hlo) (by linarith : (0 : ℝ) ≤ 1 - p - p₀)]
    have hp1p : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
    have hB1 : (M : ℝ) ^ 2 / (p * (1 - p)) ≤ (M : ℝ) ^ 2 / (p₀ * (1 - p₀)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hp₀1p hmono
    have hB2 : 2 * (M : ℝ) / p ≤ 2 * (M : ℝ) / p₀ :=
      div_le_div_of_nonneg_left (by positivity) hp₀ hlo
    obtain ⟨hreg, hM1, hM2, hM3, hNt, -, -⟩ := regime_facts (M := M) (Nt := Nt) hp0 hp12 hp hn
      (by linarith [hBn, hBdef, hB1, hB2])
    have hεJ : 4 * ε < Jd / 2 := by linarith
    -- junta set
    have hdegF : HasDegreeAtMost k (lowPart k f) := fun s hs' =>
      degreeProj_lowPart_of_gt hr0 hrn' k f s hs'
    have hFnorm : sliceNormSq (lowPart k f) ≤ 1 :=
      (lowPart_contraction hr0 hrn' k f).trans hnorm1
    have hT : ∑ i : Fin n, sliceInfluence (lowPart k f) i ≤ 4 * k := by
      have h1 := poincare_slice_upper hr0 hrn' (lowPart k f) k hdegF
      have h3 : 0 ≤ (avg (lowPart k f)) ^ 2 := sq_nonneg _
      have hk' : (0 : ℝ) ≤ 4 * k := by positivity
      have h2 : avg (fun S => (lowPart k f S) ^ 2) ≤ 1 := hFnorm
      nlinarith
    obtain ⟨J0, hcard, hJ0⟩ := hjunta (lowPart k f) (Jd / 2) (by positivity)
    have hcardM : J0.card ≤ M := by
      have h1 : (J0.card : ℝ) ≤ Cj * (4 * k) / (Jd / 2) := by
        refine hcard.trans ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT hCj.le) (by positivity)
      rw [hMdef]
      exact_mod_cast h1.trans (Nat.le_ceil _)
    have hpair : ∀ i j : Fin n, i ∉ J0 → j ∉ J0 → pairwiseSliceInfluence f i j ≤ 8 * ε := by
      intro i j hi hj
      have hlt := hJ0 i j hi hj
      have hup := (pairwiseInfluence_lowPart_le hrn k f i j).2
      rcases hD hrn hn hlo0 (by linarith) f hf i j with h | h
      · rw [hεd]; exact h
      · exfalso
        rw [← hεd] at hup
        linarith
    have hdens : ∀ x : Finset (Fin n), x ⊆ J0 →
        q0 * (Nat.choose n r : ℝ) ≤ ((fiber r J0 x).card : ℝ) := by
      intro x hx
      rw [hq0def]
      refine le_trans ?_ (fiber_density_lower hn hrn hp hp0 hp12 J0 hcardM hreg x hx)
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hp₀.le hlo M) (by norm_num)
    have core := rounding_core hr0 hrn' hp hp0 hp12 hk0 hcb hCb hW
      (fun h1 h2 h3 h4 g hg hv τ hτ h5 h6 =>
        hWB h1 h2 (le_trans (by linarith) h3) (le_trans h4 (by linarith)) g hg hv τ hτ h5 h6)
      J0 hcardM hM1 hM2 hM3 hq0 hdens hf (le_of_eq hεd.symm) hε0 hpair
    have hbd := bound_simplify k hcb hW hq0 hCb hε0 hε1 hn
    rw [← hadef] at hbd
    have hsmall : sliceNormSq (fun S => f S - condMean r J0 f S) ≤
        K1 * (ε ^ a + (n : ℝ) ^ (-a)) := by
      rw [hK1]; exact core.trans hbd
    have hpm : IsPlusMinusOne (signRound (condMean r J0 f)) := signRound_pm _
    have hdep : DependsOnInter J0 (signRound (condMean r J0 f)) :=
      signRound_dependsOnInter (condMean_dependsOnInter J0 f)
    have hfh : sliceNormSq (fun S => f S - signRound (condMean r J0 f) S) ≤
        4 * (K1 * (ε ^ a + (n : ℝ) ^ (-a))) := by
      have h1 : sliceNormSq (fun S => f S - signRound (condMean r J0 f) S) ≤
          avg (fun S => 4 * (f S - condMean r J0 f S) ^ 2) :=
        avg_le_avg' fun S => sq_sub_signRound_le hf _ S
      have h2 : avg (fun S => 4 * (f S - condMean r J0 f S) ^ 2) =
          4 * sliceNormSq (fun S => f S - condMean r J0 f S) := by
        rw [avg_const_mul']; rfl
      linarith
    refine ⟨signRound (condMean r J0 f), hpm, ?_,
      ⟨J0, hcardM, sliceDependsOn_of_dependsOnInter hdep⟩, ?_⟩
    · by_contra hdeg
      have h1 := htail hNt hrn hlo0 hhi0 J0 hcardM _ hpm hdep hdeg
      have h2 := highPart_norm_le hr0 hrn' k (signRound (condMean r J0 f)) f
      rw [← hεd, ← sliceNormSq_sub_comm] at h2
      have hsθ : ε ^ a + (n : ℝ) ^ (-a) < θ := hs
      have h3 : θ * (2 + 8 * K1) ≤ ct := (le_div_iff₀ (by positivity)).1 hθ2
      have hεs : ε ≤ ε ^ a + (n : ℝ) ^ (-a) := by linarith
      have h4 : (2 + 8 * K1) * (ε ^ a + (n : ℝ) ^ (-a)) < (2 + 8 * K1) * θ :=
        mul_lt_mul_of_pos_left hsθ (by positivity)
      have e : (2 + 8 * K1) * (ε ^ a + (n : ℝ) ^ (-a)) =
          2 * (ε ^ a + (n : ℝ) ^ (-a)) + 8 * (K1 * (ε ^ a + (n : ℝ) ^ (-a))) := by ring
      have e2 : (2 + 8 * K1) * θ = θ * (2 + 8 * K1) := by ring
      linarith
    · have hs0 : 0 ≤ ε ^ a + (n : ℝ) ^ (-a) := by
        have : 0 ≤ ε ^ a := Real.rpow_nonneg hε0 _
        linarith
      calc _ ≤ 4 * (K1 * (ε ^ a + (n : ℝ) ^ (-a))) := hfh
        _ = (4 * K1) * (ε ^ a + (n : ℝ) ^ (-a)) := by ring
        _ ≤ K * (ε ^ a + (n : ℝ) ^ (-a)) := mul_le_mul_of_nonneg_right hK1K hs0


/-- **Kindler–Safra on the slice, `p ≤ 1/2`.** There is `C ≥ 1` such that for every
`0 < p ≤ 1/2` and `k ≥ 2` there are `M` and `K > 0` such that every `±1` function `f` on a slice
`Slice n r` with `r/n = p` satisfies `‖f - h‖² ≤ K (ε^{1/C} + n^{-1/C})`, `ε = ‖f^{>k}‖²`, for
some `±1` function `h` of degree at most `k` that depends on at most `M` coordinates
(`SliceJunta M h`). -/
theorem kindler_safra_half :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : ℝ), 0 < p → p ≤ 1 / 2 → ∀ k : ℕ, 2 ≤ k →
      ∃ M : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
        ∀ f : Slice n r → ℝ, IsPlusMinusOne f →
        ∃ h : Slice n r → ℝ, IsPlusMinusOne h ∧ HasDegreeAtMost k h ∧ SliceJunta M h ∧
          sliceNormSq (fun S => f S - h S) ≤
            K * (sliceNormSq (highPart k f) ^ (1 / C) + ((n : ℝ)) ^ (-(1 / C))) := by
  obtain ⟨C, hC, H⟩ := kindler_safra_half_uniform
  refine ⟨C, hC, fun p hp0 hp12 k hk => ?_⟩
  obtain ⟨M, K, hK, H'⟩ := H p hp0 hp12 k hk
  exact ⟨M, K, hK, fun {n r} hrn hn hpr f hf =>
    H' hrn hn (le_of_eq hpr) (by rw [← hpr]; exact hp12) f hf⟩

end

end Applications

end

end Invariance.FKMW
