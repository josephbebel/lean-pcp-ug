import Gaussian.KindlerODonnell.Junta.Restriction
import Gaussian.KindlerODonnell.Cube.Intermediate

/-!
# Kindler–O'Donnell §3.7 (repair of Theorem 3.20): the off-`J` analogue of Corollary 3.12

This file proves the analogue of Theorem 3.10 of Kindler–O'Donnell, *Gaussian noise sensitivity
and Fourier tails*, that only counts level-1 mass off a fixed set `J` (`noiseOff_ge`), and its
average over two-rate random restrictions (`twoRate_noise_ge`): for Boolean `f`,

`∑_S (1 - (1-γδ)^{|S \ J|}) f̂(S)² ≥ 𝒬(δ) ∑_S |S \ J| γ (1-γ)^{|S \ J|-1} (1-θ)^{|S ∩ J|} f̂(S)² - ¼ (δΩ)^{1/4}`,

where `Ω` is the expected fourth-moment error `𝔼_{(R,z)} ∑_{j ∉ J} \hat{f_{R|z}}(j)⁴`. The `J`
coordinates are left free only at the small rate `θ`, which is what makes `Ω` controllable by the
noisy influences `Inf_i^{(√(1-θ))}[f]` off `J` alone: `twoRate_omega_le` (in
`Gaussian.KindlerODonnell.Junta.Basic`, via `pwExpect_fhat_pow_four_le_restrExpect`) gives
`Ω ≤ γ κ^{θ/4} / θ` when these influences are `≤ κ`. The main term only loses the factor
`(1-θ)^{|S ∩ J|}`.
-/

open scoped BigOperators
open Finset

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube

variable {n : ℕ}

/-! ### Jensen's inequality for the square root -/

lemma sum_mul_sqrt_le {ι : Type*} (s : Finset ι) (w X : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hX : ∀ i ∈ s, 0 ≤ X i) (h1 : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * Real.sqrt (X i) ≤ Real.sqrt (∑ i ∈ s, w i * X i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * Real.sqrt (X i))
  have e1 : ∀ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * Real.sqrt (X i)) =
      w i * Real.sqrt (X i) := by
    intro i hi; rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have e2 : ∀ i ∈ s, Real.sqrt (w i) ^ 2 = w i := fun i hi => Real.sq_sqrt (hw i hi)
  have e3 : ∀ i ∈ s, (Real.sqrt (w i) * Real.sqrt (X i)) ^ 2 = w i * X i := by
    intro i hi; rw [mul_pow, Real.sq_sqrt (hw i hi), Real.sq_sqrt (hX i hi)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3, h1,
    one_mul] at hcs
  exact (le_abs_self _).trans (Real.abs_le_sqrt hcs)

lemma avg_sqrt_le (X : PM n → ℝ) (hX : ∀ x, 0 ≤ X x) :
    Boolean.Cube.avg (fun x => Real.sqrt (X x)) ≤ Real.sqrt (Boolean.Cube.avg X) := by
  unfold Boolean.Cube.avg
  rw [Finset.mul_sum, Finset.mul_sum]
  have hN : (0 : ℝ) < Fintype.card (PM n) := by exact_mod_cast Fintype.card_pos
  refine sum_mul_sqrt_le univ (fun _ => 1 / (Fintype.card (PM n) : ℝ)) X
    (fun _ _ => by positivity) (fun x _ => hX x) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- `𝔼 √√X ≤ √√(𝔼 X)`. -/
lemma avg_sqrt_sqrt_le (X : PM n → ℝ) (hX : ∀ x, 0 ≤ X x) :
    Boolean.Cube.avg (fun x => Real.sqrt (Real.sqrt (X x))) ≤ Real.sqrt (Real.sqrt (Boolean.Cube.avg X)) :=
  (avg_sqrt_le _ fun _ => Real.sqrt_nonneg _).trans
    (Real.sqrt_le_sqrt (avg_sqrt_le X hX))

lemma sum_mul_sqrt_sqrt_le {ι : Type*} (s : Finset ι) (w X : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hX : ∀ i ∈ s, 0 ≤ X i) (h1 : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * Real.sqrt (Real.sqrt (X i)) ≤ Real.sqrt (Real.sqrt (∑ i ∈ s, w i * X i)) :=
  (sum_mul_sqrt_le s w _ hw (fun _ _ => Real.sqrt_nonneg _) h1).trans
    (Real.sqrt_le_sqrt (sum_mul_sqrt_le s w X hw hX h1))

/-! ### Theorem 3.10 off `J`, linearised -/

/-- `𝔼_{R δ-random} Vr_{R \ J}[h] = ∑_T (1 - (1-δ)^{|T \ J|}) ĥ(T)²`. -/
lemma subsetExpect_Vr_sdiff (h : PM n → ℝ) (J : Finset (Fin n)) (δ : ℝ) :
    ∑ R : Finset (Fin n), subsetWeight δ R * Vr (R \ J) h =
      ∑ T : Finset (Fin n), (1 - (1 - δ) ^ (T \ J).card) * Boolean.Cube.fhat h T ^ 2 := by
  classical
  have e : ∀ R : Finset (Fin n), Vr (R \ J) h =
      ∑ T : Finset (Fin n), (1 - 0 ^ ((T ∩ R) \ J).card) * Boolean.Cube.fhat h T ^ 2 := by
    intro R
    rw [Vr_eq_fourier, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hTR : T ∩ (R \ J) = (T ∩ R) \ J := by ext i; simp only [mem_inter, mem_sdiff]; tauto
    rw [hTR]
    by_cases hne : ((T ∩ R) \ J).Nonempty
    · have : ((T ∩ R) \ J).card ≠ 0 := (Finset.card_pos.mpr hne).ne'
      simp [hne, zero_pow this]
    · have : (T ∩ R) \ J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [this]
  simp_rw [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h1 := sum_pw_pow_inter_sdiff (fun _ => δ) 0 T J
  simp_rw [pw_const] at h1
  have h2 : ∑ R : Finset (Fin n), subsetWeight δ R * ((1 - 0 ^ ((T ∩ R) \ J).card) *
      Boolean.Cube.fhat h T ^ 2) = (1 - ∑ R : Finset (Fin n), subsetWeight δ R * 0 ^ ((T ∩ R) \ J).card) *
      Boolean.Cube.fhat h T ^ 2 := by
    have e3 : ∀ R : Finset (Fin n), subsetWeight δ R * ((1 - 0 ^ ((T ∩ R) \ J).card) *
        Boolean.Cube.fhat h T ^ 2) = subsetWeight δ R * Boolean.Cube.fhat h T ^ 2 -
          subsetWeight δ R * 0 ^ ((T ∩ R) \ J).card * Boolean.Cube.fhat h T ^ 2 := fun R => by ring
    rw [Finset.sum_congr rfl (fun R _ => e3 R), Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, sum_subsetWeight]
    ring
  rw [h2, h1]
  congr 2
  rw [Finset.prod_const]
  ring_nf

/-- **Theorem 3.10 off `J`** (one function, linearised as in Corollary 3.12).  For Boolean `h`,
`J ⊆ [n]` and `δ ∈ [0,1]`:
`∑_T (1 - (1-δ)^{|T \ J|}) ĥ(T)² ≥ 𝒬(δ) ∑_{j ∉ J} ĥ(j)² - ¼ (δ ∑_{j ∉ J} ĥ(j)⁴)^{1/4}`.
Lemma 3.9 is applied to the random subsets `R \ J`, so only level-1 coefficients off `J` enter. -/
theorem noiseOff_ge (h : PM n → ℝ) (hh : IsBooleanValued h) (J : Finset (Fin n)) (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    (∑ j ∈ univ \ J, Boolean.Cube.fhat h {j} ^ 2) * Q δ -
        (1 / 4) * Real.sqrt (Real.sqrt (δ * ∑ j ∈ univ \ J, Boolean.Cube.fhat h {j} ^ 4)) ≤
      ∑ T : Finset (Fin n), (1 - (1 - δ) ^ (T \ J).card) * Boolean.Cube.fhat h T ^ 2 := by
  classical
  set W := ∑ j ∈ univ \ J, Boolean.Cube.fhat h {j} ^ 2 with hWdef
  set a : Fin n → ℝ := fun i => if i ∈ J then 0 else Boolean.Cube.fhat h {i} ^ 2 with ha
  set t : Finset (Fin n) → ℝ := fun R => ∑ i, a i * ((if i ∈ R then 1 else 0) - δ) with ht
  have hsplit : ∀ R : Finset (Fin n), ∑ j ∈ R \ J, Boolean.Cube.fhat h {j} ^ 2 = δ * W + t R := by
    intro R
    have e1 : ∑ i, a i * ((if i ∈ R then 1 else 0) - δ) =
        ∑ i, (if i ∈ R \ J then Boolean.Cube.fhat h {i} ^ 2 else 0) -
          δ * ∑ i, (if i ∈ univ \ J then Boolean.Cube.fhat h {i} ^ 2 else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hiJ : i ∈ J <;> by_cases hiR : i ∈ R <;> simp [a, hiJ, hiR] <;> ring
    simp only [t]
    rw [e1, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter]
    ring
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW1 : W ≤ 1 := sum_level_one_le_one h hh _
  clear_value W
  have hper : ∀ R, W * Q δ - (1 / 4) * Real.sqrt |t R| ≤ Vr (R \ J) h := by
    intro R
    have hs0 : 0 ≤ δ * W := mul_nonneg hδ.1 hW0
    have hs1 : δ * W ≤ 1 := by nlinarith [hδ.2, hδ.1]
    have hsum0 : 0 ≤ ∑ j ∈ R \ J, Boolean.Cube.fhat h {j} ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum1 := sum_level_one_le_one h hh (R \ J)
    rw [hsplit R] at hsum0 hsum1
    have hQ := Q_add_ge_sub (δ * W) (t R) hs0 (by linarith) hs1 hsum1
    have hmul : W * Q δ ≤ Q (δ * W) := by
      rw [mul_comm δ W]; exact Q_mul_ge W δ ⟨hW0, hW1⟩ hδ
    have habs : |t R| ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hq := Q_le_quarter_sqrt _ habs
    have hV := Q_le_Vr h hh (R \ J)
    rw [hsplit R] at hV
    linarith
  have hw : ∀ R : Finset (Fin n), 0 ≤ subsetWeight δ R := fun R => by
    rw [← pw_const]; exact pw_nonneg _ (fun _ => hδ) R
  have hw1 : ∑ R : Finset (Fin n), subsetWeight δ R = 1 := sum_subsetWeight δ
  have hjensen : ∑ R : Finset (Fin n), subsetWeight δ R * Real.sqrt |t R| ≤
      Real.sqrt (Real.sqrt (δ * ∑ j ∈ univ \ J, Boolean.Cube.fhat h {j} ^ 4)) := by
    refine (sum_mul_sqrt_le univ (subsetWeight δ) (fun R => |t R|) (fun R _ => hw R)
      (fun R _ => abs_nonneg _) hw1).trans (Real.sqrt_le_sqrt ?_)
    have hdev := subsetExpect_abs_dev_le a δ hδ
    have ha2 : ∑ i, a i ^ 2 = ∑ j ∈ univ \ J, Boolean.Cube.fhat h {j} ^ 4 := by
      have e : ∀ i, a i ^ 2 = if i ∈ univ \ J then Boolean.Cube.fhat h {i} ^ 4 else 0 := by
        intro i; by_cases hi : i ∈ J <;> simp [a, hi]; ring
      rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_ite_mem, Finset.univ_inter]
    rw [ha2] at hdev
    exact hdev
  calc W * Q δ - (1 / 4) * Real.sqrt (Real.sqrt (δ * ∑ j ∈ univ \ J, Boolean.Cube.fhat h {j} ^ 4))
      ≤ W * Q δ - (1 / 4) * ∑ R : Finset (Fin n), subsetWeight δ R * Real.sqrt |t R| := by
        linarith
    _ = ∑ R : Finset (Fin n), subsetWeight δ R * (W * Q δ - (1 / 4) * Real.sqrt |t R|) := by
        have e : ∑ R : Finset (Fin n), subsetWeight δ R * (W * Q δ - (1 / 4) * Real.sqrt |t R|) =
            (∑ R : Finset (Fin n), subsetWeight δ R) * (W * Q δ) -
              (1 / 4) * ∑ R : Finset (Fin n), subsetWeight δ R * Real.sqrt |t R| := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun R _ => ?_; ring
        rw [e, hw1, one_mul]
    _ ≤ ∑ R : Finset (Fin n), subsetWeight δ R * Vr (R \ J) h :=
        Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hper R) (hw R)
    _ = _ := subsetExpect_Vr_sdiff h J δ

lemma avg_sub_mul (A B : PM n → ℝ) (c d : ℝ) :
    Boolean.Cube.avg (fun z => A z * c - d * B z) = Boolean.Cube.avg A * c - d * Boolean.Cube.avg B := by
  unfold Boolean.Cube.avg
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- **Corollary 3.12 off `J`, for two-rate restrictions.**  With `p = twoRate J θ γ`
(`θ` on `J`, `γ` off `J`) and `Ω = 𝔼_{(R,z)} ∑_{j ∉ J} \hat{f_{R|z}}(j)⁴`:
`∑_S (1-(1-γδ)^{|S \ J|}) f̂(S)² ≥ 𝒬(δ) ∑_S |S \ J| γ(1-γ)^{|S \ J|-1}(1-θ)^{|S ∩ J|} f̂(S)² - ¼ (δΩ)^{1/4}`. -/
theorem twoRate_noise_ge (f : PM n → ℝ) (hf : IsBooleanValued f) (J : Finset (Fin n))
    (θ γ δ : ℝ) (hp : ∀ i, twoRate J θ γ i ∈ Set.Icc (0 : ℝ) 1) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    Q δ * ∑ S : Finset (Fin n), ((S \ J).card * (γ * ((1 - γ) ^ ((S \ J).card - 1) *
        (1 - θ) ^ (S ∩ J).card))) * Boolean.Cube.fhat f S ^ 2 -
      (1 / 4) * Real.sqrt (Real.sqrt (δ * ∑ R : Finset (Fin n), pw (twoRate J θ γ) R *
        Boolean.Cube.avg (fun z => ∑ j ∈ univ \ J, Boolean.Cube.fhat (restr R z f) {j} ^ 4))) ≤
      ∑ S : Finset (Fin n), (1 - (1 - γ * δ) ^ (S \ J).card) * Boolean.Cube.fhat f S ^ 2 := by
  set p := twoRate J θ γ
  set W1 : Finset (Fin n) → PM n → ℝ := fun R z => ∑ j ∈ univ \ J, Boolean.Cube.fhat (restr R z f) {j} ^ 2
  set Om : Finset (Fin n) → PM n → ℝ := fun R z => ∑ j ∈ univ \ J, Boolean.Cube.fhat (restr R z f) {j} ^ 4
  set L : Finset (Fin n) → PM n → ℝ := fun R z => ∑ T : Finset (Fin n),
    (1 - (1 - δ) ^ (T \ J).card) * Boolean.Cube.fhat (restr R z f) T ^ 2
  have hOm0 : ∀ R z, 0 ≤ Om R z := fun R z => Finset.sum_nonneg fun _ _ => by positivity
  have hper : ∀ R, Boolean.Cube.avg (W1 R) * Q δ -
      (1 / 4) * Real.sqrt (Real.sqrt (δ * Boolean.Cube.avg (Om R))) ≤ Boolean.Cube.avg (L R) := by
    intro R
    have hJ := avg_sqrt_sqrt_le (fun z => δ * Om R z) (fun z => mul_nonneg hδ.1 (hOm0 R z))
    rw [Boolean.Cube.avg_const_mul_left] at hJ
    calc Boolean.Cube.avg (W1 R) * Q δ - (1 / 4) * Real.sqrt (Real.sqrt (δ * Boolean.Cube.avg (Om R)))
        ≤ Boolean.Cube.avg (W1 R) * Q δ -
            (1 / 4) * Boolean.Cube.avg (fun z => Real.sqrt (Real.sqrt (δ * Om R z))) := by linarith
      _ = Boolean.Cube.avg (fun z => W1 R z * Q δ - (1 / 4) * Real.sqrt (Real.sqrt (δ * Om R z))) :=
          (avg_sub_mul _ _ _ _).symm
      _ ≤ Boolean.Cube.avg (L R) := Boolean.Cube.avg_le_avg fun z =>
          noiseOff_ge (restr R z f) (isBooleanValued_restr R z f hf) J δ hδ
  have hw : ∀ R, 0 ≤ pw p R := pw_nonneg p hp
  have hsum := Finset.sum_le_sum fun R (_ : R ∈ (univ : Finset (Finset (Fin n)))) =>
    mul_le_mul_of_nonneg_left (hper R) (hw R)
  have eL : ∑ R : Finset (Fin n), pw p R * Boolean.Cube.avg (L R) =
      ∑ S : Finset (Fin n), (1 - (1 - γ * δ) ^ (S \ J).card) * Boolean.Cube.fhat f S ^ 2 :=
    twoRate_expect_noise J θ γ δ f
  have eW : ∑ R : Finset (Fin n), pw p R * Boolean.Cube.avg (W1 R) =
      ∑ S : Finset (Fin n), ((S \ J).card * (γ * ((1 - γ) ^ ((S \ J).card - 1) *
        (1 - θ) ^ (S ∩ J).card))) * Boolean.Cube.fhat f S ^ 2 :=
    twoRate_expect_W1 J θ γ f
  have hJ2 := sum_mul_sqrt_sqrt_le univ (pw p) (fun R => δ * Boolean.Cube.avg (Om R)) (fun R _ => hw R)
    (fun R _ => mul_nonneg hδ.1 (avg_nonneg' fun z => hOm0 R z)) (sum_pw p)
  have e2 : ∑ R : Finset (Fin n), pw p R * (δ * Boolean.Cube.avg (Om R)) =
      δ * ∑ R : Finset (Fin n), pw p R * Boolean.Cube.avg (Om R) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun R _ => ?_; ring
  rw [e2] at hJ2
  have e3 : ∑ R : Finset (Fin n), pw p R * (Boolean.Cube.avg (W1 R) * Q δ -
      (1 / 4) * Real.sqrt (Real.sqrt (δ * Boolean.Cube.avg (Om R)))) =
      Q δ * ∑ R : Finset (Fin n), pw p R * Boolean.Cube.avg (W1 R) -
        (1 / 4) * ∑ R : Finset (Fin n), pw p R * Real.sqrt (Real.sqrt (δ * Boolean.Cube.avg (Om R))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun R _ => ?_; ring
  rw [e3, eL, eW] at hsum
  linarith

end Cube
end Gaussian.KindlerODonnell
