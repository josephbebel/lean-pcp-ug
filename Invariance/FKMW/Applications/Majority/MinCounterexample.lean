import Invariance.FKMW.Applications.Majority.Stablest
import Slice.Fourier.DegreeOne.CenteredEigen
import Gaussian.RobustBorell.Assembly.DegenerateSlopeExclusion

/-!
# Majority is Stablest with `α = min(τ, 1/n)` is false

Filmus, Kindler, Mossel and Wimmer, *Invariance principle on the slice*, state Theorem 6.3 with
error `O_{p,ρ}(log log(1/α)/log(1/α)) + O_ρ(1/n)` and `α = min(τ, 1/n)` (`ERRATA.md` E130).
`majorityMinForm ρ` is that statement (constants quantified as in `majority_is_stablest`).
`not_majorityMinForm` refutes it at `ρ = 1/2`: the dictator `f(S) = 1_{0 ∈ S}` on
`([2m] choose m)` has `stab^s_{1/2}[f] ≥ 3/8` (its degree-0 and degree-1 parts both have squared
norm `1/4`), while `Γ_{1/2}(1/2) = 1/2 - arccos(1/2)/(2π) = 1/3`; its influences are at most `1`,
so `α = min(1, 1/n) = 1/n → 0` and the error tends to `0`.  The correct reading is
`α = max(τ, 1/n)` (`majority_is_stablest`).
-/

namespace Invariance.FKMW

section

namespace Applications

namespace Majority
open Slice Gaussian Probability

open Slice.Fourier
open Invariance.FKMW

noncomputable section

/-- Theorem 6.3 as printed, with `α = min(τ, 1/n)`, in the shape of `majority_is_stablest`
(constants `C'` from `ρ` and `C` from `p, ρ` chosen first, and the restriction `α ≤ 1/4`). -/
def majorityMinForm (ρ : ℝ) : Prop :=
  ∃ C' : ℝ, 0 ≤ C' ∧ ∀ p : ℝ, 0 < p → p < 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
    ∀ (f : Slice n r → ℝ), (∀ S, 0 ≤ f S ∧ f S ≤ 1) →
    ∀ τ : ℝ, (∀ i, sliceInfluence f i ≤ τ) → min τ (1 / (n : ℝ)) ≤ 1 / 4 →
      sliceNoiseStability (n := n) (m := r) ρ f ≤
        borelGamma ρ (avg f) + C * majorityRate (min τ (1 / (n : ℝ))) + C' / n

variable {n r : ℕ}

/-- An eigenvector `v` of the Johnson walk with eigenvalue `λ_d` is its own degree-`d` part and
has zero degree-`s` part for `s ≠ d`. -/
lemma degreeProj_of_eigen (hr : 0 < r) (hrn : r < n) (d s : ℕ) (hd : d ≤ maxDeg n r)
    (hs : s ≤ maxDeg n r) (v : Slice n r → ℝ)
    (hv : markovOpLinear v = lambdaDeg n r d • v) :
    degreeProj s v = if s = d then v else 0 := by
  by_cases hv0 : v = 0
  · subst hv0
    have : degreeProj (m := n) (k := r) s (0 : Slice n r → ℝ) = 0 := by
      unfold degreeProj; exact map_zero _
    rw [this]; split_ifs <;> rfl
  have hev : Module.End.HasEigenvector markovOpLinear (lambdaDeg n r d) v :=
    ⟨Module.End.mem_eigenspace_iff.mpr hv, hv0⟩
  have h := Module.End.aeval_apply_of_hasEigenvector (p := lagrangeProj n r s) hev
  unfold degreeProj
  rw [h, lagrangeProj_eval n r s d hr hrn hs hd]
  split_ifs <;> simp

lemma avg_le_of_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ)
    (hf : ∀ x, f x ≤ c) : avg f ≤ c := by
  unfold avg
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc]
  calc ∑ x, f x ≤ ∑ _x : α, c := Finset.sum_le_sum fun x _ => hf x
    _ = c * Fintype.card α := by simp [mul_comm]

lemma avg_fun_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  unfold avg
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp [Finset.sum_const, Finset.card_univ]

lemma avg_const_add_fun {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) (g : α → ℝ) :
    avg (fun x => c + g x) = c + avg g := by
  unfold avg
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_const, Finset.card_univ]
  field_simp

/-- Influences of a `[0,1]`-valued function are at most `1`. -/
lemma sliceInfluence_le_one (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ)
    (hf : ∀ S, 0 ≤ f S ∧ f S ≤ 1) (i : Fin n) : sliceInfluence f i ≤ 1 := by
  have := nonempty_slice hr hrn
  have hsq : ∀ a b : ℝ, 0 ≤ a ∧ a ≤ 1 → 0 ≤ b ∧ b ≤ 1 → (a - b) ^ 2 ≤ 1 := by
    intro a b ha hb; nlinarith
  have hpair : ∀ j, pairwiseSliceInfluence f i j ≤ 1 := by
    intro j
    unfold pairwiseSliceInfluence
    refine avg_le_of_le _ 1 fun S => ?_
    split_ifs
    · exact hsq _ _ (hf _) (hf _)
    · exact hsq _ _ (hf _) (hf _)
    · norm_num
  unfold sliceInfluence
  have hn : (0 : ℝ) < n := by exact_mod_cast (hr.trans hrn)
  calc (1 / (n : ℝ)) * ∑ j : Fin n, pairwiseSliceInfluence f i j
      ≤ (1 / (n : ℝ)) * ∑ _j : Fin n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hpair j) (by positivity)
    _ = 1 := by simp; field_simp

/-- `Γ_{1/2}(1/2) = 1/3`. -/
lemma borelGamma_half_half : borelGamma (1 / 2) (1 / 2) = 1 / 3 := by
  unfold borelGamma
  rw [Gaussian.RobustBorell.BorellTexUniform.borellJ_half_half_eq_half_sub_arccos_div_two_pi (1 / 2) ⟨by norm_num, by norm_num⟩]
  have h : Real.arccos (1 / 2) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity)
      (by linarith [Real.pi_pos])]
  rw [h]
  field_simp
  ring

/-- The dictator on the balanced slice has mean `1/2`. -/
lemma avg_dictator (m : ℕ) (hm : 2 ≤ m) :
    avg (fun S : Slice (2 * m) m => if (⟨0, by omega⟩ : Fin (2 * m)) ∈ S.1 then (1 : ℝ) else 0) =
      1 / 2 := by
  set i0 : Fin (2 * m) := ⟨0, by omega⟩
  have hr : 0 < m := by omega
  have hrn : m < 2 * m := by omega
  have := nonempty_slice hr hrn
  set φ : Slice (2 * m) m → ℝ := fun S => (if i0 ∈ S.1 then (1 : ℝ) else 0) - (m : ℝ) / (2 * m : ℕ)
    with hφ
  have hφe : markovOpLinear φ = lambdaDeg (2 * m) m 1 • φ := by
    have := centeredIndicator_is_eigenfunction (2 * m) m (by omega) hrn i0
    funext S
    simpa [hφ] using congrFun this S
  have hmax : maxDeg (2 * m) m = m := by
    unfold maxDeg; rw [show 2 * m - m = m by omega]; exact Nat.min_self m
  have h1max : 1 ≤ maxDeg (2 * m) m := by omega
  have hP0φ : degreeProj 0 φ = 0 := by
    rw [degreeProj_of_eigen hr hrn 1 0 h1max (Nat.zero_le _) φ hφe]; simp
  have havgφ : avg φ = 0 := by
    have h := congrFun (SpectralUtils.degreeProj_zero_eq_avg hr hrn φ)
      (Classical.choice ‹Nonempty (Slice (2 * m) m)›)
    rw [hP0φ] at h; exact h.symm
  have h0 : avg (fun S : Slice (2 * m) m => if i0 ∈ S.1 then (1 : ℝ) else 0) =
      (m : ℝ) / (2 * m : ℕ) + avg φ := by
    rw [← avg_const_add_fun]
    congr 1; funext S; simp [hφ]
  rw [h0, havgφ]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast; field_simp; ring

/-- The dictator on the balanced slice has `stab^s_ρ ≥ 1/4 + ρ/4`. -/
lemma stab_dictator_ge (m : ℕ) (hm : 2 ≤ m) (ρ : ℝ) (hρ0 : 0 < ρ) :
    1 / 4 + ρ / 4 ≤ sliceNoiseStability (n := 2 * m) (m := m) ρ
      (fun S : Slice (2 * m) m => if (⟨0, by omega⟩ : Fin (2 * m)) ∈ S.1 then (1 : ℝ) else 0) := by
  set i0 : Fin (2 * m) := ⟨0, by omega⟩
  set f : Slice (2 * m) m → ℝ := fun S => if i0 ∈ S.1 then (1 : ℝ) else 0 with hfdef
  have hr : 0 < m := by omega
  have hrn : m < 2 * m := by omega
  have := nonempty_slice hr hrn
  have hmax : maxDeg (2 * m) m = m := by
    unfold maxDeg; rw [show 2 * m - m = m by omega]; exact Nat.min_self m
  set φ : Slice (2 * m) m → ℝ := fun S => (if i0 ∈ S.1 then (1 : ℝ) else 0) - (m : ℝ) / (2 * m : ℕ)
    with hφ
  have hφe : markovOpLinear φ = lambdaDeg (2 * m) m 1 • φ := by
    have := centeredIndicator_is_eigenfunction (2 * m) m (by omega) hrn i0
    funext S
    simpa [hφ] using congrFun this S
  have h1max : 1 ≤ maxDeg (2 * m) m := by omega
  have hdecomp : f = (fun _ => (m : ℝ) / (2 * m : ℕ)) + φ := by
    funext S; simp [hfdef, hφ]
  -- degree-1 part
  have hP1 : degreeProj 1 f = φ := by
    rw [hdecomp, degreeProj_map_add, degreeProj_const_of_pos 1 _ one_pos hr hrn h1max,
      degreeProj_of_eigen hr hrn 1 1 h1max h1max φ hφe]
    funext S; simp
  -- degree-0 part and the mean
  have hP0φ : degreeProj 0 φ = 0 := by
    rw [degreeProj_of_eigen hr hrn 1 0 h1max (Nat.zero_le _) φ hφe]; simp
  have havgφ : avg φ = 0 := by
    have h := congrFun (SpectralUtils.degreeProj_zero_eq_avg hr hrn φ)
      (Classical.choice ‹Nonempty (Slice (2 * m) m)›)
    rw [hP0φ] at h; exact h.symm
  have havgf : avg f = 1 / 2 := by
    have h0 : avg f = (m : ℝ) / (2 * m : ℕ) + avg φ := by
      rw [← avg_const_add_fun]
      congr 1
    rw [h0, havgφ]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    push_cast; field_simp; ring
  have hP0 : degreeProj 0 f = fun _ => (1 : ℝ) / 2 := by
    rw [SpectralUtils.degreeProj_zero_eq_avg hr hrn f, havgf]
  -- norms
  have ha0 : l2NormSq (n := 2 * m) (m := m) (degreeProj 0 f) = 1 / 4 := by
    rw [hP0, l2NormSq_eq_avg_sq, avg_fun_const]; norm_num
  have ha1 : l2NormSq (n := 2 * m) (m := m) (degreeProj 1 f) = 1 / 4 := by
    rw [hP1, l2NormSq_eq_avg_sq]
    have : (fun S => φ S ^ 2) = fun _ => (1 : ℝ) / 4 := by
      funext S
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      simp only [hφ]
      push_cast
      split_ifs <;> field_simp <;> ring
    rw [this, avg_fun_const]
  -- the two lowest terms of the stability sum
  rw [sliceNoiseStability_eq_sum, hmax]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro s hs; simp at hs; simp; omega
  have hnn : ∀ s ∈ Finset.range (m + 1), s ∉ ({0, 1} : Finset ℕ) →
      0 ≤ ρ ^ heatExp (2 * m) s * l2NormSq (n := 2 * m) (m := m) (degreeProj s f) :=
    fun s _ _ => mul_nonneg (Real.rpow_nonneg hρ0.le _) (l2NormSq_nonneg' _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub hnn)
  rw [Finset.sum_pair (by norm_num), ha0, ha1, heatExp_zero]
  have he1 : heatExp (2 * m) 1 = 1 := by simp [heatExp]
  rw [he1, Real.rpow_zero, Real.rpow_one]
  ring_nf
  rfl

/-- `log log y / log y ≤ 2/√(log y)` for `log y > 0`. -/
lemma majorityRate_inv_le (y : ℝ) (hy : 0 < Real.log y) :
    Real.log (Real.log y) / Real.log y ≤ 2 / Real.sqrt (Real.log y) := by
  set t := Real.log y
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr hy
  have hlog : Real.log t ≤ 2 * Real.sqrt t := by
    have h1 : Real.log t = 2 * Real.log (Real.sqrt t) := by
      rw [Real.log_sqrt hy.le]; ring
    have h2 := Real.log_le_sub_one_of_pos hs
    linarith
  rw [div_le_div_iff₀ hy hs]
  have : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt hy.le
  nlinarith

/-- **The printed form of Theorem 6.3 (`α = min(τ, 1/n)`) is false**, already at `ρ = 1/2`. -/
theorem not_majorityMinForm : ¬ majorityMinForm (1 / 2) := by
  rintro ⟨C', hC', h⟩
  obtain ⟨C, hC, hmain⟩ := h (1 / 2) (by norm_num) (by norm_num)
  set T : ℝ := (96 * C + 1) ^ 2 + 48 * C' + 8 with hT
  set m : ℕ := ⌈Real.exp T⌉₊ with hm
  have hT8 : 8 ≤ T := by rw [hT]; nlinarith [sq_nonneg (96 * C + 1)]
  have hexpT : T + 1 ≤ Real.exp T := Real.add_one_le_exp T
  have hmT : Real.exp T ≤ m := Nat.le_ceil _
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  set n : ℕ := 2 * m with hn
  have hn0 : 0 < n := by omega
  have hnR : (n : ℝ) = 2 * m := by rw [hn]; push_cast; ring
  have hnT : Real.exp T ≤ n := by rw [hnR]; linarith
  have hp : (1 / 2 : ℝ) = (m : ℝ) / (n : ℝ) := by
    rw [hnR]; have : (m : ℝ) ≠ 0 := by positivity
    field_simp
  set f : Slice n m → ℝ := fun S => if (⟨0, by omega⟩ : Fin n) ∈ S.1 then (1 : ℝ) else 0
  have hf : ∀ S, 0 ≤ f S ∧ f S ≤ 1 := fun S => by
    simp only [f]; split_ifs <;> norm_num
  have hinf : ∀ i, sliceInfluence f i ≤ 1 :=
    sliceInfluence_le_one (by omega) (by omega) f hf
  have hmin : min (1 : ℝ) (1 / (n : ℝ)) = 1 / n := by
    apply min_eq_right
    rw [div_le_one (by positivity)]; exact_mod_cast hn0
  have hmin4 : min (1 : ℝ) (1 / (n : ℝ)) ≤ 1 / 4 := by
    rw [hmin, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (8 : ℝ) ≤ n := by linarith
    linarith
  have hbound := hmain (by omega) hn0 hp f hf 1 hinf hmin4
  rw [hmin] at hbound
  -- lower bound on the stability and the value of `Γ`
  have hstab := stab_dictator_ge m hm2 (1 / 2) (by norm_num)
  have havg : avg f = 1 / 2 := avg_dictator m hm2
  rw [havg, borelGamma_half_half] at hbound
  -- the error term is small
  have hlogn : T ≤ Real.log n := by
    rw [← Real.log_exp T]; exact Real.log_le_log (Real.exp_pos T) hnT
  have hrate : majorityRate (1 / (n : ℝ)) ≤ 2 / (96 * C + 1) := by
    unfold majorityRate
    rw [one_div_one_div]
    refine (majorityRate_inv_le n (by linarith)).trans ?_
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    calc 96 * C + 1 = Real.sqrt ((96 * C + 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (Real.log n) := Real.sqrt_le_sqrt (by nlinarith)
  have hCr : C * majorityRate (1 / (n : ℝ)) < 1 / 48 := by
    calc C * majorityRate (1 / (n : ℝ)) ≤ C * (2 / (96 * C + 1)) :=
          mul_le_mul_of_nonneg_left hrate hC
      _ < 1 / 48 := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hC'n : C' / n < 1 / 48 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have : sliceNoiseStability (n := n) (m := m) (1 / 2) f = sliceNoiseStability (n := 2 * m) (m := m)
      (1 / 2) (fun S : Slice (2 * m) m =>
        if (⟨0, by omega⟩ : Fin (2 * m)) ∈ S.1 then (1 : ℝ) else 0) := rfl
  rw [this] at hbound
  linarith

end

end Majority

end Applications

end

end Invariance.FKMW
