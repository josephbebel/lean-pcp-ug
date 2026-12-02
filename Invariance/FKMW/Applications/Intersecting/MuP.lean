import Invariance.FKMW.Applications.Intersecting.MeasuresClose
import Invariance.FKMW.Applications.Wilson.Matrix
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# `μ_p`-measure of `t`-intersecting families via slices (Dinur–Safra)

`tEKR_mup_le`: part (a) of Theorem 9.4 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on
the slice*: `μ_p(F) ≤ p^t` for `t`-intersecting `F ⊆ 2^{[J]}` and `0 < p ≤ 1/(t+1)`.

Proof (Dinur–Safra): lift `F` to the slice `([N] choose k)`, `k = ⌊pN⌋`, as
`{S : S ∩ [J] ∈ F}`; this is `t`-intersecting, so the slice `t`-EKR bound
`≤ C(N-t, k-t)/C(N,k)` applies (Mathlib's `Finset.erdos_ko_rado` for `t = 1`; for `t ≥ 2`,
`stability_fourier'`, which comes from Wilson's matrix); `measures_close_events` compares the
slice measure of the lift with `μ_{k/N}(F)`; let `N → ∞`.
-/

open _root_.Finset

namespace Invariance.FKMW

section

namespace Applications
open Probability

open scoped BigOperators

noncomputable section

/-- `μ_p(F)` for a family of subsets of `[J]`. -/
def muP (J : ℕ) (p : ℝ) (F : Finset (Finset (Fin J))) : ℝ :=
  ∑ A ∈ F, p ^ A.card * (1 - p) ^ (J - A.card)

section Lift

variable {J N : ℕ} (h : J ≤ N)

/-- The embedding `Fin J ↪ Fin N` onto the first `J` coordinates (`J ≤ N`). -/
def liftEmb : Fin J ↪ Fin N := ⟨Fin.castLE h, Fin.castLE_injective h⟩

/-- The first `J` coordinates inside `Fin N`. -/
def liftCoords : Finset (Fin N) := (Finset.univ : Finset (Fin J)).map (liftEmb h)

lemma liftCoords_card : (liftCoords h).card = J := by simp [liftCoords]

/-- The family `F` on `[J]`, transported to subsets of the first `J` coordinates of `[N]`. -/
def liftFam (F : Finset (Finset (Fin J))) : Finset (Finset (Fin N)) :=
  F.map ⟨Finset.map (liftEmb h), Finset.map_injective _⟩

lemma liftFam_subset (F : Finset (Finset (Fin J))) :
    ∀ B ∈ liftFam h F, B ⊆ liftCoords h := by
  intro B hB
  simp only [liftFam, Finset.mem_map, Function.Embedding.coeFn_mk] at hB
  obtain ⟨A, -, rfl⟩ := hB
  intro x hx
  rw [Finset.mem_map] at hx
  obtain ⟨a, -, rfl⟩ := hx
  exact Finset.mem_map_of_mem _ (Finset.mem_univ a)

lemma muP_lift (p : ℝ) (F : Finset (Finset (Fin J))) :
    ∑ B ∈ liftFam h F, p ^ B.card * (1 - p) ^ ((liftCoords h).card - B.card) = muP J p F := by
  rw [liftFam, Finset.sum_map, liftCoords_card]
  simp [muP]

/-- The lift of `F` to the slice `([N] choose k)`: the `k`-sets `S` with `S ∩ [J] ∈ F`. -/
def liftSlice (k : ℕ) (F : Finset (Finset (Fin J))) : Finset (Finset (Fin N)) :=
  ((Finset.univ : Finset (Fin N)).powersetCard k).filter fun S => S ∩ liftCoords h ∈ liftFam h F

lemma liftSlice_uniform (k : ℕ) (F : Finset (Finset (Fin J))) : IsUniform k (liftSlice h k F) := by
  intro A hA
  simp only [liftSlice, Finset.mem_filter, Finset.mem_powersetCard] at hA
  exact hA.1.2

lemma liftSlice_tIntersecting {t : ℕ} (k : ℕ) {F : Finset (Finset (Fin J))}
    (hF : IsTIntersecting t F) : IsTIntersecting t (liftSlice h k F) := by
  intro S hS T hT
  simp only [liftSlice, Finset.mem_filter] at hS hT
  have hS' := hS.2
  have hT' := hT.2
  simp only [liftFam, Finset.mem_map, Function.Embedding.coeFn_mk] at hS' hT'
  obtain ⟨A, hA, hAS⟩ := hS'
  obtain ⟨B, hB, hBT⟩ := hT'
  have h1 : (A ∩ B).card ≤ (S ∩ T).card := by
    calc (A ∩ B).card = ((A.map (liftEmb h)) ∩ (B.map (liftEmb h))).card := by
          rw [← Finset.map_inter, Finset.card_map]
      _ = ((S ∩ liftCoords h) ∩ (T ∩ liftCoords h)).card := by rw [hAS, hBT]
      _ ≤ (S ∩ T).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_inter] at hx ⊢
          exact ⟨hx.1.1, hx.2.1⟩
  exact (hF A hA B hB).trans h1

lemma famIndicator_liftSlice (k : ℕ) (F : Finset (Finset (Fin J))) (S : Slice N k) :
    famIndicator k (liftSlice h k F) S = if S.1 ∩ liftCoords h ∈ liftFam h F then 1 else 0 := by
  have hS : S.1 ∈ (Finset.univ : Finset (Fin N)).powersetCard k :=
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, S.2⟩
  unfold famIndicator
  by_cases hc : S.1 ∩ liftCoords h ∈ liftFam h F
  · simp [liftSlice, hS, hc]
  · simp [liftSlice, hS, hc]

end Lift

section SliceBound

/-- Density of a `k`-uniform family on the slice. -/
lemma avg_famIndicator {N k : ℕ} (L : Finset (Finset (Fin N))) (hL : IsUniform k L) :
    avg (famIndicator k L) = (L.card : ℝ) / (Nat.choose N k : ℝ) := by
  classical
  have h1 := Probability.avg_dite_indicator (α := Slice N k) (fun S => S.1 ∈ L)
  have h2 : ((Finset.univ : Finset (Slice N k)).filter (fun S => S.1 ∈ L)).card = L.card := by
    refine Finset.card_nbij (fun S => S.1) ?_ ?_ ?_
    · intro S hS; simpa using hS
    · intro S _ T _ hST; exact Subtype.ext hST
    · intro A hA
      refine ⟨⟨A, hL A hA⟩, ?_, rfl⟩
      simpa using hA
  unfold famIndicator
  rw [h1, h2, Slice.card]

lemma avg_nonneg_mup {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ avg f := by
  unfold Probability.avg
  exact div_nonneg (Finset.sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

/-- The slice `t`-EKR bound for a lifted family: the lift of a `t`-intersecting family has slice
density at most `C(N-t,k-t)/C(N,k)`, provided `1 ≤ k`, `2k ≤ N` when `t = 1`, and `t + 1 ≤ k`,
`(t+1)(k-t+1) < N` when `t ≥ 2`. -/
theorem avg_lift_le {J N k t : ℕ} (h : J ≤ N) (ht : 1 ≤ t) {F : Finset (Finset (Fin J))}
    (hF : IsTIntersecting t F)
    (h1 : t = 1 → 1 ≤ k ∧ 2 * k ≤ N)
    (h2 : 2 ≤ t → t + 1 ≤ k ∧ (t + 1) * (k - t + 1) < N) :
    avg (fun S : Slice N k => if S.1 ∩ liftCoords h ∈ liftFam h F then (1 : ℝ) else 0) ≤
      (Nat.choose (N - t) (k - t) : ℝ) / (Nat.choose N k : ℝ) := by
  classical
  have hfun : (fun S : Slice N k => if S.1 ∩ liftCoords h ∈ liftFam h F then (1 : ℝ) else 0) =
      famIndicator k (liftSlice h k F) := by
    funext S; rw [famIndicator_liftSlice]
  rw [hfun]
  have hU := liftSlice_uniform h k F
  have hI := liftSlice_tIntersecting h k hF
  rcases Nat.lt_or_ge t 2 with ht2 | ht2
  · have ht1 : t = 1 := by omega
    subst ht1
    obtain ⟨hk1, hk2⟩ := h1 rfl
    rw [avg_famIndicator _ hU]
    have hCpos : (0 : ℝ) < (Nat.choose N k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    rw [div_le_div_iff_of_pos_right hCpos]
    have hint : ((liftSlice h k F : Finset (Finset (Fin N))) : Set (Finset (Fin N))).Intersecting := by
      intro A hA B hB
      have := hI A hA B hB
      rw [Finset.disjoint_iff_inter_eq_empty]
      intro hemp
      rw [hemp] at this
      simp at this
    have hsz : ((liftSlice h k F : Finset (Finset (Fin N))) : Set (Finset (Fin N))).Sized k :=
      fun A hA => hU A hA
    have := Finset.erdos_ko_rado hint hsz (by omega)
    exact_mod_cast this
  · obtain ⟨hk, hN⟩ := h2 ht2
    obtain ⟨C, hC, H⟩ := stability_fourier' t ht2
    have hr : 0 < N - (t + 1) * (k - t + 1) := by omega
    have hNeq : N = (t + 1) * (k - t + 1) + (N - (t + 1) * (k - t + 1)) := by omega
    have := H (k := k) (n := N) (r := N - (t + 1) * (k - t + 1)) hk hr hNeq
      (liftSlice h k F) hU hI
    have hnn : 0 ≤ sliceNormSq (highPart t (famIndicator k (liftSlice h k F))) :=
      avg_nonneg_mup _ (fun S => sq_nonneg _)
    have hpos : 0 < C * max ((k : ℝ) / (N - (t + 1) * (k - t + 1) : ℕ)) 1 :=
      mul_pos hC (lt_of_lt_of_le one_pos (le_max_right _ _))
    have h3 : 0 ≤ (Nat.choose (N - t) (k - t) : ℝ) / (Nat.choose N k : ℝ) -
        avg (famIndicator k (liftSlice h k F)) := by
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_pos_of_neg hpos hneg
      linarith
    linarith

end SliceBound

section Limit

open Filter Topology

/-- `C(N-t,k-t)/C(N,k) ≤ (k/N)^t`. -/
lemma choose_ratio_le {N k t : ℕ} (hk : t ≤ k) (hkN : k ≤ N) (hN : 0 < N) :
    (Nat.choose (N - t) (k - t) : ℝ) / (Nat.choose N k : ℝ) ≤ ((k : ℝ) / N) ^ t := by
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
  calc ∏ i ∈ range t, (((k - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ))
      ≤ ∏ i ∈ range t, ((k : ℝ) / N) := by
        refine Finset.prod_le_prod₀ ?_ ?_
        · intro i hi
          have hit : i < t := mem_range.1 hi
          have h1 : ((k - i : ℕ) : ℝ) = k - i := Nat.cast_sub (by omega)
          have h2 : ((N - i : ℕ) : ℝ) = N - i := Nat.cast_sub (by omega)
          rw [h1, h2]
          have hNi : (0 : ℝ) < N - i := by
            have : (i : ℝ) < N := by exact_mod_cast (by omega : i < N)
            linarith
          have : (i : ℝ) ≤ k := by exact_mod_cast (by omega : i ≤ k)
          exact div_nonneg (by linarith) hNi.le
        · intro i hi
          have hit : i < t := mem_range.1 hi
          have h1 : ((k - i : ℕ) : ℝ) = k - i := Nat.cast_sub (by omega)
          have h2 : ((N - i : ℕ) : ℝ) = N - i := Nat.cast_sub (by omega)
          rw [h1, h2]
          have hNi : (0 : ℝ) < N - i := by
            have : (i : ℝ) < N := by exact_mod_cast (by omega : i < N)
            linarith
          rw [div_le_div_iff₀ hNi hNR]
          have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
          nlinarith
    _ = ((k : ℝ) / N) ^ t := by rw [prod_const, card_range]

/-- One finite step: the lifted family gives `μ_{k/N}(F) (1 - T) ≤ C(N-t,k-t)/C(N,k)`. -/
lemma muP_mul_le {J N k t : ℕ} (h : J ≤ N) (ht : 1 ≤ t) {F : Finset (Finset (Fin J))}
    (hF : IsTIntersecting t F) (hJN : J ^ 2 ≤ N) (hN : 0 < N) (hk0 : 0 < k) (hkN : k < N)
    (h1 : t = 1 → 1 ≤ k ∧ 2 * k ≤ N)
    (h2 : 2 ≤ t → t + 1 ≤ k ∧ (t + 1) * (k - t + 1) < N) :
    muP J ((k : ℝ) / N) F *
        (1 - (J : ℝ) ^ 2 / (2 * ((k : ℝ) / N) * (1 - (k : ℝ) / N) * N)) ≤
      (Nat.choose (N - t) (k - t) : ℝ) / (Nat.choose N k : ℝ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 : 0 < (k : ℝ) / N := by positivity
  have hp1 : (k : ℝ) / N < 1 := by
    rw [div_lt_one hNR]; exact_mod_cast hkN
  have hmc := measures_close_events (n := N) (r := k) hN (p := (k : ℝ) / N) rfl hp0 hp1
    (coords := liftCoords h) (by rw [liftCoords_card]; exact hJN) (liftFam h F)
    (liftFam_subset h F)
  have hs := muP_lift h ((k : ℝ) / N) F
  rw [liftCoords_card] at hs hmc
  rw [hs] at hmc
  have hlow := (abs_le.1 hmc).1
  have hup := avg_lift_le (k := k) h ht hF h1 h2
  nlinarith

/-- **Theorem 9.4 (a)** (Dinur–Safra): `μ_p(F) ≤ p^t` for `t`-intersecting `F` and
`0 < p ≤ 1/(t+1)`.  For `t ≥ 2` the proof uses `stability_fourier'`. -/
theorem tEKR_mup_le {J t : ℕ} (ht : 1 ≤ t) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / (t + 1))
    {F : Finset (Finset (Fin J))} (hF : IsTIntersecting t F) : muP J p F ≤ p ^ t := by
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hpt : ((t : ℝ) + 1) * p ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hp' (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)
    rwa [mul_one_div_cancel (by positivity)] at this
  have hp_half : p ≤ 1 / 2 := by nlinarith
  let k : ℕ → ℕ := fun N => ⌊p * N⌋₊
  let q : ℕ → ℝ := fun N => (k N : ℝ) / N
  have hk_le : ∀ N : ℕ, (k N : ℝ) ≤ p * N := fun N => Nat.floor_le (by positivity)
  have hk_gt : ∀ N : ℕ, p * N < k N + 1 := fun N => Nat.lt_floor_add_one _
  have hq_le : ∀ N : ℕ, 0 < N → q N ≤ p := by
    intro N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [q]; rw [div_le_iff₀ hNR]; linarith [hk_le N]
  have hq_ge : ∀ N : ℕ, 0 < N → p - 1 / N ≤ q N := by
    intro N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [q]
    have : (p - 1 / N) * N = p * N - 1 := by field_simp
    rw [le_div_iff₀ hNR, this]; linarith [hk_gt N]
  have hq_tendsto : Tendsto q atTop (𝓝 p) := by
    have hlow : Tendsto (fun N : ℕ => p - 1 / (N : ℝ)) atTop (𝓝 p) := by
      simpa using (tendsto_const_nhds (x := p)).sub tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN using hq_ge N hN
    · filter_upwards [eventually_gt_atTop 0] with N hN using hq_le N hN
  let T : ℕ → ℝ := fun N => (J : ℝ) ^ 2 / (2 * q N * (1 - q N) * N)
  have hT : Tendsto T atTop (𝓝 0) := by
    have hp1 : p < 1 := by linarith
    have hden : Tendsto (fun N : ℕ => 2 * q N * (1 - q N)) atTop (𝓝 (2 * p * (1 - p))) :=
      (hq_tendsto.const_mul 2).mul (tendsto_const_nhds.sub hq_tendsto)
    have hpos : 0 < 2 * p * (1 - p) := by
      have : 0 < 1 - p := by linarith
      positivity
    have hbig : Tendsto (fun N : ℕ => 2 * q N * (1 - q N) * (N : ℝ)) atTop atTop :=
      hden.pos_mul_atTop hpos tendsto_natCast_atTop_atTop
    exact Tendsto.div_atTop tendsto_const_nhds hbig
  have hcont : Continuous (fun x : ℝ => muP J x F) := by
    unfold muP
    exact continuous_finsetSum _ (fun A _ => by fun_prop)
  have hμ : Tendsto (fun N : ℕ => muP J (q N) F) atTop (𝓝 (muP J p F)) :=
    (hcont.tendsto p).comp hq_tendsto
  have hlim : Tendsto (fun N : ℕ => muP J (q N) F * (1 - T N)) atTop
      (𝓝 (muP J p F * (1 - 0))) := hμ.mul (tendsto_const_nhds.sub hT)
  have hev : ∀ᶠ N : ℕ in atTop, muP J (q N) F * (1 - T N) ≤ p ^ t := by
    rw [eventually_atTop]
    refine ⟨max (J ^ 2 + 1) (⌈((t : ℝ) + 2) / p⌉₊ + 1), fun N hN => ?_⟩
    have hN1 : J ^ 2 + 1 ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : ⌈((t : ℝ) + 2) / p⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : 0 < N := by omega
    have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hJN : J ≤ N := by
      have := Nat.le_self_pow (two_ne_zero) J
      omega
    have hceil : ((t : ℝ) + 2) / p ≤ (N : ℝ) := by
      have := Nat.le_ceil (((t : ℝ) + 2) / p)
      have h2 : ((⌈((t : ℝ) + 2) / p⌉₊ : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (by omega)
      linarith
    have hpN : (t : ℝ) + 2 ≤ p * N := by
      rw [div_le_iff₀ hp] at hceil; linarith
    have hkt : t + 1 ≤ k N := by
      have h1 := hk_gt N
      have : (t : ℝ) + 1 < k N := by linarith
      have : t + 1 < k N := by exact_mod_cast this
      omega
    have hkR : (k N : ℝ) ≤ N / 2 := by
      have := hk_le N; nlinarith
    have hkN : k N < N := by
      have : (k N : ℝ) < N := by linarith
      exact_mod_cast this
    have h1 : t = 1 → 1 ≤ k N ∧ 2 * k N ≤ N := by
      intro _
      refine ⟨by omega, ?_⟩
      have : (2 * k N : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have h2 : 2 ≤ t → t + 1 ≤ k N ∧ (t + 1) * (k N - t + 1) < N := by
      intro ht2
      refine ⟨hkt, ?_⟩
      have hcast : (((t + 1) * (k N - t + 1) : ℕ) : ℝ) = ((t : ℝ) + 1) * ((k N : ℝ) - t + 1) := by
        push_cast [Nat.cast_sub (by omega : t ≤ k N)]
        ring
      have ht2R : (2 : ℝ) ≤ t := by exact_mod_cast ht2
      have hlt : ((t : ℝ) + 1) * ((k N : ℝ) - t + 1) < N := by
        have h3 : ((t : ℝ) + 1) * (k N : ℝ) ≤ ((t : ℝ) + 1) * (p * N) :=
          mul_le_mul_of_nonneg_left (hk_le N) (by positivity)
        have h4 : ((t : ℝ) + 1) * (p * N) ≤ N := by nlinarith
        nlinarith
      have : (((t + 1) * (k N - t + 1) : ℕ) : ℝ) < N := by rw [hcast]; exact hlt
      exact_mod_cast this
    have hk0 : 0 < k N := by omega
    have hstep := muP_mul_le (J := J) (N := N) (k := k N) (t := t) hJN ht hF
      (by omega) hNpos hk0 hkN h1 h2
    have hcr := choose_ratio_le (N := N) (k := k N) (t := t) (by omega) hkN.le hNpos
    have hqp : q N ^ t ≤ p ^ t :=
      pow_le_pow_left₀ (by positivity) (hq_le N hNpos) t
    simp only [q, T] at hstep ⊢
    exact hstep.trans (hcr.trans hqp)
  have := le_of_tendsto hlim hev
  simpa using this

end Limit

end

end Applications

end

end Invariance.FKMW
