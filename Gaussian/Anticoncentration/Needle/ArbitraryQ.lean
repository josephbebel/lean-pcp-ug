import Gaussian.Anticoncentration.Needle.ExpWeightQ

/-!
# Carbery–Wright Proposition 2 on arbitrary exponential needles, general `q > 0`

Proposition 2 of Carbery–Wright (*Distributional and `L^q` norm inequalities for polynomials over
convex bodies in `ℝⁿ`*) for every `q > 0`, on the weight `e^{γ t}`, `t ∈ [0, L]`: for `deg P ≤ d`,
`(∫ |P|^{q/d} e^{γ t})^{1/q} ∫_{|P| ≤ ε} e^{γ t} ≤ 64 e⁵ max(q, 1) ε^{1/d} (∫ e^{γ t})^{1 + 1/q}`
(`needle_moment_sublevel`).

`Gaussian.Anticoncentration.Needle.ExpWeightQ` proves the case `γ = -1`. Here the exponent `γ` is
arbitrary and the length `L ≥ 0`: scaling for `γ < 0`, reflection for `γ > 0`, and continuity in
`γ` at `γ = 0`, by the same argument as `Gaussian.Anticoncentration.Needle.Arbitrary` (which
treats `q = 2d`).
-/

namespace Gaussian
section
namespace CarberyWright

open Real _root_.MeasureTheory Polynomial

noncomputable section

/-- Moment `∫_[0,L] |P|^a e^{γ t}`. -/
def nMq (a : ℝ) (P : ℝ[X]) (γ L : ℝ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) L, |P.eval t| ^ a * Real.exp (γ * t)

/-- The needle inequality at exponent `q`:
`(nMq (q/d) P γ L)^{1/q} · nI P ε γ L ≤ cwNeedleConst · max q 1 · ε^{1/d} · (nZ γ L)^{1 + 1/q}`. -/
def NeedleBoundQ (P : ℝ[X]) (d : ℕ) (q ε γ L : ℝ) : Prop :=
  nMq (q / d) P γ L ^ (1 / q) * nI P ε γ L ≤
    cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) * nZ γ L ^ (1 + 1 / q)

theorem nMq_nonneg (a : ℝ) (P : ℝ[X]) (γ L : ℝ) : 0 ≤ nMq a P γ L :=
  setIntegral_nonneg measurableSet_Icc fun _ _ =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le

/-- Homogeneity: scaling all three masses by `c > 0` preserves the bound. -/
theorem needleBoundQ_of_scaled {P P' : ℝ[X]} {d : ℕ} {q : ℝ} {ε γ L γ' L' c : ℝ} (hc : 0 < c)
    (hM : nMq (q / d) P γ L = c * nMq (q / d) P' γ' L') (hI : nI P ε γ L = c * nI P' ε γ' L')
    (hZ : nZ γ L = c * nZ γ' L') (h : NeedleBoundQ P' d q ε γ' L') : NeedleBoundQ P d q ε γ L := by
  unfold NeedleBoundQ at h ⊢
  rw [hM, hI, hZ]
  set α : ℝ := 1 / q
  have hM0 := nMq_nonneg (q / d) P' γ' L'
  have hI0 := nI_nonneg P' ε γ' L'
  have hZ0 := nZ_nonneg γ' L'
  have hpow : (c * nZ γ' L') ^ (1 + α) = c * c ^ α * nZ γ' L' ^ (1 + α) := by
    rw [Real.mul_rpow hc.le hZ0, Real.rpow_add hc, Real.rpow_one]
  rw [hpow, Real.mul_rpow hc.le hM0]
  calc c ^ α * nMq (q / d) P' γ' L' ^ α * (c * nI P' ε γ' L')
      = (c * c ^ α) * (nMq (q / d) P' γ' L' ^ α * nI P' ε γ' L') := by ring
    _ ≤ (c * c ^ α) * (cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) *
          nZ γ' L' ^ (1 + α)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Zero-length needles: all three masses vanish. -/
theorem nMq_zero (a : ℝ) (P : ℝ[X]) (γ : ℝ) : nMq a P γ 0 = 0 := by
  unfold nMq; simp

theorem needleBoundQ_zero_length (P : ℝ[X]) (d : ℕ) (hd : 0 < d) {q : ℝ} (hq : 0 < q) (ε γ : ℝ) :
    NeedleBoundQ P d q ε γ 0 := by
  unfold NeedleBoundQ
  rw [nMq_zero, nI_zero, nZ_zero, Real.zero_rpow (by positivity),
    Real.zero_rpow (by positivity : (1 + 1 / q) ≠ 0)]
  simp

/-- Base case `γ = -1`, from `expWeight_moment_sublevel_cwConst`. -/
theorem needleBoundQ_neg_one (P : ℝ[X]) (d : ℕ) (hd : 0 < d) {q : ℝ} (hq : 0 < q) (hP : P.natDegree ≤ d)
    (ε L : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) : NeedleBoundQ P d q ε (-1) L := by
  rcases hL.eq_or_lt with h0 | hpos
  · subst h0; exact needleBoundQ_zero_length P d hd hq ε (-1)
  have key := expWeight_moment_sublevel_cwConst P d hd hP hq L ε hpos hε
  have hZdef : expWeightMass L = nZ (-1) L := by
    unfold expWeightMass nZ; simp
  have hMdef : momQ (q / d) P L = nMq (q / d) P (-1) L := by
    unfold momQ nMq; simp
  have hIdef : (∫ t in Set.Icc (0 : ℝ) L,
      Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (-t)) =
        nI P ε (-1) L := by
    unfold nI; simp
  rw [hZdef, hMdef, hIdef] at key
  have hZpos : 0 < nZ (-1) L := hZdef ▸ expWeightMass_pos hpos
  unfold NeedleBoundQ
  set α : ℝ := 1 / q
  have hM0 := nMq_nonneg (q / d) P (-1) L
  have hI0 := nI_nonneg P ε (-1) L
  rw [Real.div_rpow hM0 hZpos.le] at key
  have hZα : 0 < nZ (-1) L ^ α := Real.rpow_pos_of_pos hZpos _
  have hpow : nZ (-1) L ^ (1 + α) = nZ (-1) L * nZ (-1) L ^ α := by
    rw [Real.rpow_add hZpos, Real.rpow_one]
  rw [hpow]
  calc nMq (q / d) P (-1) L ^ α * nI P ε (-1) L
      = (nMq (q / d) P (-1) L ^ α / nZ (-1) L ^ α * (nI P ε (-1) L / nZ (-1) L)) *
          (nZ (-1) L * nZ (-1) L ^ α) := by
        field_simp
    _ ≤ (cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ))) * (nZ (-1) L * nZ (-1) L ^ α) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa [cwNeedleConst] using key
    _ = _ := by ring

/-- `γ < 0`: scaling reduces to the base case `γ = -1`. -/
theorem needleBoundQ_neg (P : ℝ[X]) (d : ℕ) (hd : 0 < d) {q : ℝ} (hq : 0 < q) (hP : P.natDegree ≤ d)
    {γ : ℝ} (hγ : γ < 0) (ε L : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) : NeedleBoundQ P d q ε γ L := by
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
  refine needleBoundQ_of_scaled (c := κ⁻¹) (P' := P') (γ' := -1) (L' := κ * L)
    (inv_pos.mpr hκ) ?_ ?_ ?_ (needleBoundQ_neg_one P' d hd hq hdeg ε (κ * L) (by positivity) hε)
  · unfold nMq
    rw [← scale_integral (fun s => |P'.eval s| ^ (q / d) * Real.exp (-1 * s)) hκ hL]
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
theorem needleBoundQ_pos (P : ℝ[X]) (d : ℕ) (hd : 0 < d) {q : ℝ} (hq : 0 < q) (hP : P.natDegree ≤ d)
    {γ : ℝ} (hγ : 0 < γ) (ε L : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) : NeedleBoundQ P d q ε γ L := by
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
  refine needleBoundQ_of_scaled (c := Real.exp (γ * L)) (P' := P') (γ' := -γ) (L' := L)
    (Real.exp_pos _) ?_ ?_ ?_ (needleBoundQ_neg P' d hd hq hdeg (by linarith) ε L hL hε)
  · unfold nMq
    rw [← reflect_integral (fun t => |P.eval t| ^ (q / d) * Real.exp (γ * t)) hL,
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

theorem continuous_nMq {a : ℝ} (ha : 0 ≤ a) (P : ℝ[X]) (L : ℝ) :
    Continuous fun γ => nMq a P γ L := by
  have hc := continuous_abs_eval_rpow P ha
  refine continuous_weighted_integral (fun t => |P.eval t| ^ a) hc.measurable L ?_
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨C, fun t ht => by simpa using hC t ht⟩

/-- `γ = 0`: the bound holds for every `γ ≠ 0`, and the set of `γ` where it holds is closed. -/
theorem needleBoundQ_zero (P : ℝ[X]) (d : ℕ) (hd : 0 < d) {q : ℝ} (hq : 0 < q) (hP : P.natDegree ≤ d)
    (ε L : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) : NeedleBoundQ P d q ε 0 L := by
  have hα : (0 : ℝ) < 1 / q := by positivity
  have hα1 : (0 : ℝ) < 1 + 1 / q := by positivity
  have hnM := continuous_nMq (by positivity : (0 : ℝ) ≤ q / d) P L
  have hnI := continuous_nI P ε L
  have hnZ := continuous_nZ L
  have hclosed : IsClosed {γ : ℝ | NeedleBoundQ P d q ε γ L} := by
    unfold NeedleBoundQ
    refine isClosed_le ?_ ?_
    · exact (hnM.rpow_const fun _ => Or.inr hα.le).mul hnI
    · exact continuous_const.mul (hnZ.rpow_const fun _ => Or.inr hα1.le)
  have hsub : {γ : ℝ | γ ≠ 0} ⊆ {γ : ℝ | NeedleBoundQ P d q ε γ L} := by
    intro γ hγ
    rcases lt_or_gt_of_ne hγ with h | h
    · exact needleBoundQ_neg P d hd hq hP h ε L hL hε
    · exact needleBoundQ_pos P d hd hq hP h ε L hL hε
  have hdense : Dense {γ : ℝ | γ ≠ 0} := dense_compl_singleton 0
  have := hclosed.closure_subset_iff.mpr hsub
  rw [hdense.closure_eq] at this
  exact this (Set.mem_univ 0)

/-- Proposition 2 of Carbery–Wright at general `q > 0` on an exponential needle `e^{γ t}`,
`t ∈ [0, L]`, in unnormalized form: for `deg P ≤ d`, `0 < d`, `L ≥ 0` and `ε > 0`,
`(∫ |P|^{q/d} e^{γ t})^{1/q} ∫_{|P| ≤ ε} e^{γ t}` is at most
`64 e⁵ max(q, 1) ε^{1/d} (∫ e^{γ t})^{1 + 1/q}`. -/
theorem needle_moment_sublevel (P : ℝ[X]) (d : ℕ) (hd : 0 < d) {q : ℝ} (hq : 0 < q)
    (hP : P.natDegree ≤ d) (γ L ε : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) :
    (∫ t in Set.Icc (0 : ℝ) L, |P.eval t| ^ (q / d) * Real.exp (γ * t)) ^ (1 / q) *
        (∫ t in Set.Icc (0 : ℝ) L,
          Set.indicator {s : ℝ | |P.eval s| ≤ ε} (fun _ => (1 : ℝ)) t * Real.exp (γ * t)) ≤
      cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) *
        (∫ t in Set.Icc (0 : ℝ) L, Real.exp (γ * t)) ^ (1 + 1 / q) := by
  rcases lt_trichotomy γ 0 with h | h | h
  · exact needleBoundQ_neg P d hd hq hP h ε L hL hε
  · subst h; exact needleBoundQ_zero P d hd hq hP ε L hL hε
  · exact needleBoundQ_pos P d hd hq hP h ε L hL hε

end

end CarberyWright
end
end Gaussian
