import Gaussian.Anticoncentration.Needle.ExpWeight

/-!
# Carbery–Wright Proposition 2 on arbitrary exponential needles

Proposition 2 of Carbery–Wright, *Distributional and `L^q` norm inequalities for polynomials over
convex bodies in `ℝⁿ`*, at `q = 2d`, for the weight `e^{γ t}` on `[0, L]`: for a real polynomial
`P` of degree at most `d ≥ 1` and `ε > 0`,
`M^{1/(2d)} I ≤ 64 e⁵ d ε^{1/d} Z^{1 + 1/(2d)}`, where `M = ∫ P² e^{γ t}`,
`I = ∫_{|P| ≤ ε} e^{γ t}` and `Z = ∫ e^{γ t}` (`needle_secondMoment_sublevel`).

`Gaussian.Anticoncentration.Needle.ExpWeight` proves the case `γ = -1` (weight `e^{-t}` on
`[0, N]`). Here the exponent `γ` is arbitrary real and the length `L ≥ 0`: scaling handles
`γ < 0`, the reflection `t ↦ L - t` handles `γ > 0`, and `γ = 0` follows by continuity in `γ`.
-/

namespace Gaussian
section
namespace CarberyWright

open Real _root_.MeasureTheory Polynomial

noncomputable section

/-- The constant `64 e⁵` of the needle inequality `NeedleBound`. -/
def cwNeedleConst : ℝ := 64 * Real.exp 1 ^ 5

theorem cwNeedleConst_nonneg : 0 ≤ cwNeedleConst := by unfold cwNeedleConst; positivity

/-- Second moment `∫_[0,L] P² e^{γ t}`. -/
def nM (P : ℝ[X]) (γ L : ℝ) : ℝ := ∫ t in Set.Icc (0 : ℝ) L, (P.eval t) ^ 2 * Real.exp (γ * t)

/-- Sublevel mass `∫_[0,L] 1_{|P| ≤ ε} e^{γ t}`. -/
def nI (P : ℝ[X]) (ε γ L : ℝ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) L,
    Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (γ * t)

/-- Total mass `∫_[0,L] e^{γ t}`. -/
def nZ (γ L : ℝ) : ℝ := ∫ t in Set.Icc (0 : ℝ) L, Real.exp (γ * t)

/-- The needle inequality `M^{1/(2d)} I ≤ cwNeedleConst · d · ε^{1/d} Z^{1 + 1/(2d)}` for `P` on the
needle `e^{γ t}`, `t ∈ [0, L]`, with `M = nM P γ L`, `I = nI P ε γ L` and `Z = nZ γ L`. -/
def NeedleBound (P : ℝ[X]) (d : ℕ) (ε γ L : ℝ) : Prop :=
  nM P γ L ^ (1 / (2 * (d : ℝ))) * nI P ε γ L ≤
    cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) * nZ γ L ^ (1 + 1 / (2 * (d : ℝ)))

theorem nM_nonneg (P : ℝ[X]) (γ L : ℝ) : 0 ≤ nM P γ L :=
  setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity

theorem nI_nonneg (P : ℝ[X]) (ε γ L : ℝ) : 0 ≤ nI P ε γ L :=
  setIntegral_nonneg measurableSet_Icc fun t _ => by
    by_cases h : t ∈ {s : ℝ | |P.eval s| ≤ ε} <;> simp [Set.indicator, h, (Real.exp_pos _).le]

theorem nZ_nonneg (γ L : ℝ) : 0 ≤ nZ γ L :=
  setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le

/-- Homogeneity: scaling all three masses by `c > 0` preserves the bound. -/
theorem needleBound_of_scaled {P P' : ℝ[X]} {d : ℕ} {ε γ L γ' L' c : ℝ} (hc : 0 < c)
    (hM : nM P γ L = c * nM P' γ' L') (hI : nI P ε γ L = c * nI P' ε γ' L')
    (hZ : nZ γ L = c * nZ γ' L') (h : NeedleBound P' d ε γ' L') : NeedleBound P d ε γ L := by
  unfold NeedleBound at h ⊢
  rw [hM, hI, hZ]
  set α : ℝ := 1 / (2 * (d : ℝ))
  have hM0 := nM_nonneg P' γ' L'
  have hI0 := nI_nonneg P' ε γ' L'
  have hZ0 := nZ_nonneg γ' L'
  have hpow : (c * nZ γ' L') ^ (1 + α) = c * c ^ α * nZ γ' L' ^ (1 + α) := by
    rw [Real.mul_rpow hc.le hZ0, Real.rpow_add hc, Real.rpow_one]
  rw [hpow, Real.mul_rpow hc.le hM0]
  calc c ^ α * nM P' γ' L' ^ α * (c * nI P' ε γ' L')
      = (c * c ^ α) * (nM P' γ' L' ^ α * nI P' ε γ' L') := by ring
    _ ≤ (c * c ^ α) * (cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) *
          nZ γ' L' ^ (1 + α)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Zero-length needles: all three masses vanish. -/
theorem nM_zero (P : ℝ[X]) (γ : ℝ) : nM P γ 0 = 0 := by
  unfold nM; simp

theorem nI_zero (P : ℝ[X]) (ε γ : ℝ) : nI P ε γ 0 = 0 := by
  unfold nI; simp

theorem nZ_zero (γ : ℝ) : nZ γ 0 = 0 := by
  unfold nZ; simp

theorem needleBound_zero_length (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (ε γ : ℝ) :
    NeedleBound P d ε γ 0 := by
  unfold NeedleBound
  rw [nM_zero, nI_zero, nZ_zero, Real.zero_rpow (by positivity),
    Real.zero_rpow (by positivity : (1 + 1 / (2 * (d : ℝ))) ≠ 0)]
  simp

/-- Base case `γ = -1`, from `expWeight_secondMoment_sublevel_cwConst`. -/
theorem needleBound_neg_one (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d)
    (ε L : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) : NeedleBound P d ε (-1) L := by
  rcases hL.eq_or_lt with h0 | hpos
  · subst h0; exact needleBound_zero_length P d hd ε (-1)
  have key := expWeight_secondMoment_sublevel_cwConst P d hd hP L ε hpos hε
  have hZdef : expWeightMass L = nZ (-1) L := by
    unfold expWeightMass nZ; simp
  have hMdef : (∫ t in Set.Icc (0 : ℝ) L, (P.eval t) ^ 2 * Real.exp (-t)) = nM P (-1) L := by
    unfold nM; simp
  have hIdef : (∫ t in Set.Icc (0 : ℝ) L,
      Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t)) =
        nI P ε (-1) L := by
    unfold nI; simp
  rw [hZdef, hMdef, hIdef] at key
  have hZpos : 0 < nZ (-1) L := hZdef ▸ expWeightMass_pos hpos
  unfold NeedleBound
  set α : ℝ := 1 / (2 * (d : ℝ))
  have hM0 := nM_nonneg P (-1) L
  have hI0 := nI_nonneg P ε (-1) L
  rw [Real.div_rpow hM0 hZpos.le] at key
  have hZα : 0 < nZ (-1) L ^ α := Real.rpow_pos_of_pos hZpos _
  have hpow : nZ (-1) L ^ (1 + α) = nZ (-1) L * nZ (-1) L ^ α := by
    rw [Real.rpow_add hZpos, Real.rpow_one]
  rw [hpow]
  calc nM P (-1) L ^ α * nI P ε (-1) L
      = (nM P (-1) L ^ α / nZ (-1) L ^ α * (nI P ε (-1) L / nZ (-1) L)) *
          (nZ (-1) L * nZ (-1) L ^ α) := by
        field_simp
    _ ≤ (cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ))) * (nZ (-1) L * nZ (-1) L ^ α) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa [cwNeedleConst] using key
    _ = _ := by ring

theorem setIntegral_Icc_zero_eq (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ t in Set.Icc (0 : ℝ) L, f t = ∫ t in (0 : ℝ)..L, f t := by
  rw [intervalIntegral.integral_of_le hL, integral_Icc_eq_integral_Ioc]

/-- Change of variables `s = κ t` on `[0, L]`. -/
theorem scale_integral (f : ℝ → ℝ) {κ : ℝ} (hκ : 0 < κ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ t in Set.Icc (0 : ℝ) L, f (κ * t) = κ⁻¹ * ∫ s in Set.Icc (0 : ℝ) (κ * L), f s := by
  rw [setIntegral_Icc_zero_eq _ hL, setIntegral_Icc_zero_eq _ (by positivity),
    intervalIntegral.integral_comp_mul_left f hκ.ne']
  simp

/-- Reflection `t ↦ L - t` on `[0, L]`. -/
theorem reflect_integral (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ t in Set.Icc (0 : ℝ) L, f (L - t) = ∫ t in Set.Icc (0 : ℝ) L, f t := by
  rw [setIntegral_Icc_zero_eq _ hL, setIntegral_Icc_zero_eq _ hL,
    intervalIntegral.integral_comp_sub_left f L]
  simp

theorem natDegree_C_mul_X_le' (a : ℝ) : (C a * X : ℝ[X]).natDegree ≤ 1 :=
  (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem natDegree_C_sub_X_le (a : ℝ) : (C a - X : ℝ[X]).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans ?_
  simp

/-- `γ < 0`: scaling reduces to the base case `γ = -1`. -/
theorem needleBound_neg (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d)
    {γ : ℝ} (hγ : γ < 0) (ε L : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) : NeedleBound P d ε γ L := by
  set κ : ℝ := -γ with hκdef
  have hκ : 0 < κ := by linarith
  set P' : ℝ[X] := P.comp (C κ⁻¹ * X) with hP'
  have hdeg : P'.natDegree ≤ d := by
    refine natDegree_comp_le.trans ?_
    calc P.natDegree * (C κ⁻¹ * X).natDegree ≤ P.natDegree * 1 :=
          Nat.mul_le_mul_left _ (natDegree_C_mul_X_le' _)
      _ ≤ d := by simpa using hP
  have hPt : ∀ t : ℝ, P'.eval (κ * t) = P.eval t := by
    intro t
    simp [hP', eval_comp]
    field_simp
  have hγt : ∀ t : ℝ, γ * t = -1 * (κ * t) := by intro t; rw [hκdef]; ring
  refine needleBound_of_scaled (c := κ⁻¹) (P' := P') (γ' := -1) (L' := κ * L)
    (inv_pos.mpr hκ) ?_ ?_ ?_ (needleBound_neg_one P' d hd hdeg ε (κ * L) (by positivity) hε)
  · unfold nM
    rw [← scale_integral (fun s => (P'.eval s) ^ 2 * Real.exp (-1 * s)) hκ hL]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    simp only [hPt, hγt]
  · unfold nI
    rw [← scale_integral (fun s => Set.indicator {s : ℝ | |P'.eval s| ≤ ε} (fun _ => (1 : ℝ)) s *
      Real.exp (-1 * s)) hκ hL]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    have : Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t =
        Set.indicator {s : ℝ | |P'.eval s| ≤ ε} (fun _ => (1 : ℝ)) (κ * t) := by
      simp [Set.indicator, hPt]
    rw [this, hγt]
  · unfold nZ
    rw [← scale_integral (fun s => Real.exp (-1 * s)) hκ hL]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    simp only [hγt]

/-- `γ > 0`: reflection `t ↦ L - t` reduces to `γ < 0`. -/
theorem needleBound_pos (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d)
    {γ : ℝ} (hγ : 0 < γ) (ε L : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) : NeedleBound P d ε γ L := by
  set P' : ℝ[X] := P.comp (C L - X) with hP'
  have hdeg : P'.natDegree ≤ d := by
    refine natDegree_comp_le.trans ?_
    calc P.natDegree * (C L - X).natDegree ≤ P.natDegree * 1 :=
          Nat.mul_le_mul_left _ (natDegree_C_sub_X_le _)
      _ ≤ d := by simpa using hP
  have hPt : ∀ t : ℝ, P'.eval t = P.eval (L - t) := by
    intro t; simp [hP', eval_comp]
  have hexp : ∀ t : ℝ, Real.exp (γ * (L - t)) = Real.exp (γ * L) * Real.exp (-γ * t) := by
    intro t; rw [← Real.exp_add]; congr 1; ring
  refine needleBound_of_scaled (c := Real.exp (γ * L)) (P' := P') (γ' := -γ) (L' := L)
    (Real.exp_pos _) ?_ ?_ ?_ (needleBound_neg P' d hd hdeg (by linarith) ε L hL hε)
  · unfold nM
    rw [← reflect_integral (fun t => (P.eval t) ^ 2 * Real.exp (γ * t)) hL,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    simp only [hPt, hexp]; ring
  · unfold nI
    rw [← reflect_integral (fun t => Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t *
      Real.exp (γ * t)) hL, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    simp only [hexp]
    have : Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) (L - t) =
        Set.indicator {s : ℝ | |P'.eval s| ≤ ε} (fun _ => (1 : ℝ)) t := by
      simp [Set.indicator, hPt]
    rw [this]; ring
  · unfold nZ
    rw [← reflect_integral (fun t => Real.exp (γ * t)) hL, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    simp only [hexp]

/-- Continuity in the exponent of a weighted integral over `[0, L]`. -/
theorem continuous_weighted_integral (h : ℝ → ℝ) (hm : Measurable h) (L : ℝ)
    (hb : ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) L, |h t| ≤ C) :
    Continuous fun γ : ℝ => ∫ t in Set.Icc (0 : ℝ) L, h t * Real.exp (γ * t) := by
  obtain ⟨C, hC⟩ := hb
  refine continuous_iff_continuousAt.mpr fun γ₀ => ?_
  refine continuousAt_of_dominated (bound := fun _ => C * Real.exp ((|γ₀| + 1) * L)) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun γ =>
      (hm.mul (by fun_prop : Measurable fun t : ℝ => Real.exp (γ * t))).aestronglyMeasurable
  · have hnhds : Set.Ioo (γ₀ - 1) (γ₀ + 1) ∈ nhds γ₀ := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hnhds] with γ hγ
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : γ * t ≤ (|γ₀| + 1) * L := by
      have : |γ| ≤ |γ₀| + 1 := by
        have hd1 : |γ - γ₀| < 1 := abs_lt.mpr ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
        have := abs_sub_abs_le_abs_sub γ γ₀
        linarith
      calc γ * t ≤ |γ| * t := mul_le_mul_of_nonneg_right (le_abs_self γ) ht.1
        _ ≤ |γ| * L := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg γ)
        _ ≤ (|γ₀| + 1) * L := mul_le_mul_of_nonneg_right this (ht.1.trans ht.2)
    exact mul_le_mul (hC t ht) (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le
      ((abs_nonneg _).trans (hC t ht))
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun t => by fun_prop

theorem continuous_nM (P : ℝ[X]) (L : ℝ) : Continuous fun γ => nM P γ L := by
  refine continuous_weighted_integral (fun t => (P.eval t) ^ 2) (by fun_prop) L ?_
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    (by fun_prop : Continuous fun t : ℝ => (P.eval t) ^ 2).continuousOn
  exact ⟨C, fun t ht => by simpa using hC t ht⟩

theorem continuous_nI (P : ℝ[X]) (ε L : ℝ) : Continuous fun γ => nI P ε γ L := by
  have hE : MeasurableSet {s : ℝ | |P.eval s| ≤ ε} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  refine continuous_weighted_integral
    (fun t => Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t)
    (measurable_const.indicator hE) L ⟨1, fun t _ => ?_⟩
  by_cases h : t ∈ {s : ℝ | |P.eval s| ≤ ε} <;> simp [Set.indicator, h]

theorem continuous_nZ (L : ℝ) : Continuous fun γ => nZ γ L := by
  have := continuous_weighted_integral (fun _ => (1 : ℝ)) measurable_const L ⟨1, fun t _ => by simp⟩
  simpa [nZ] using this

/-- `γ = 0`: the bound holds for every `γ ≠ 0`, and the set of `γ` where it holds is closed. -/
theorem needleBound_zero (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d)
    (ε L : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) : NeedleBound P d ε 0 L := by
  have hα : (0 : ℝ) < 1 / (2 * (d : ℝ)) := by positivity
  have hα1 : (0 : ℝ) < 1 + 1 / (2 * (d : ℝ)) := by positivity
  have hnM := continuous_nM P L
  have hnI := continuous_nI P ε L
  have hnZ := continuous_nZ L
  have hclosed : IsClosed {γ : ℝ | NeedleBound P d ε γ L} := by
    unfold NeedleBound
    refine isClosed_le ?_ ?_
    · exact (hnM.rpow_const fun _ => Or.inr hα.le).mul hnI
    · exact continuous_const.mul (hnZ.rpow_const fun _ => Or.inr hα1.le)
  have hsub : {γ : ℝ | γ ≠ 0} ⊆ {γ : ℝ | NeedleBound P d ε γ L} := by
    intro γ hγ
    rcases lt_or_gt_of_ne hγ with h | h
    · exact needleBound_neg P d hd hP h ε L hL hε
    · exact needleBound_pos P d hd hP h ε L hL hε
  have hdense : Dense {γ : ℝ | γ ≠ 0} := dense_compl_singleton 0
  have := hclosed.closure_subset_iff.mpr hsub
  rw [hdense.closure_eq] at this
  exact this (Set.mem_univ 0)

/-- Proposition 2 of Carbery–Wright at `q = 2d` on an exponential needle `e^{γ t}`, `t ∈ [0, L]`,
in unnormalized form: for `deg P ≤ d`, `0 < d`, `L ≥ 0` and `ε > 0`,
`(∫ P² e^{γ t})^{1/(2d)} ∫_{|P| ≤ ε} e^{γ t} ≤ 64 e⁵ d ε^{1/d} (∫ e^{γ t})^{1 + 1/(2d)}`. -/
theorem needle_secondMoment_sublevel (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d)
    (γ L ε : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) :
    (∫ t in Set.Icc (0 : ℝ) L, (P.eval t) ^ 2 * Real.exp (γ * t)) ^ (1 / (2 * (d : ℝ))) *
        (∫ t in Set.Icc (0 : ℝ) L,
          Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (γ * t)) ≤
      cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) *
        (∫ t in Set.Icc (0 : ℝ) L, Real.exp (γ * t)) ^ (1 + 1 / (2 * (d : ℝ))) := by
  rcases lt_trichotomy γ 0 with h | h | h
  · exact needleBound_neg P d hd hP h ε L hL hε
  · subst h; exact needleBound_zero P d hd hP ε L hL hε
  · exact needleBound_pos P d hd hP h ε L hL hε

end

end CarberyWright
end
end Gaussian
