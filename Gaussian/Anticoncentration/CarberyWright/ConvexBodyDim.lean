import Gaussian.Anticoncentration.CarberyWright.Cone
import Gaussian.Anticoncentration.CarberyWright.AllQ

/-!
# Carbery–Wright over convex bodies: the dimension-dependent regime

Theorem 2 of Carbery–Wright (*Distributional and `L^q` norm inequalities for polynomials over
convex bodies in `ℝⁿ`*) for convex bodies has constant `C n (n B(n, q+1))^(1/q)`, which is
`≍ min (max q 1, n)`. The regime `q ≤ n` is `convexBody_moment_smallBall_all` (log-concave
localization). The regime `q ≥ n` follows from the case `q = ∞` (Brudnyi–Ganzburg), which is
proved here by a cone argument around a maximum point, using the Remez-type sublevel bound
`cw_sublevel_volume_le` on each ray and Lebesgue polar coordinates (`cone_lemma`).
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Polynomial Set

noncomputable section

/-- **Brudnyi–Ganzburg type sublevel bound on a closed convex body.** If `x₀ ∈ K` and
`|f x₀ - c| ≥ M > 0` then `|{z ∈ K : |f z - c| ≤ ε}| ≤ n · 2e² (ε/M)^(1/d) · |K|`. -/
theorem convexBody_sublevel_of_point {n : ℕ} (hn : 0 < n) (K : Set (Fin n → ℝ))
    (hKc : IsClosed K) (hK : Convex ℝ K) (hKb : Bornology.IsBounded K)
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d)
    {x0 : Fin n → ℝ} (hx0 : x0 ∈ K) {c ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hMx : M ≤ |f x0 - c|) :
    volume.real ({z : Fin n → ℝ | |f z - c| ≤ ε} ∩ K) ≤
      n * (2 * Real.exp 1 ^ 2 * (ε / M) ^ (1 / (d : ℝ))) * volume.real K := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hKm : MeasurableSet K := hKc.measurableSet
  have hEm : MeasurableSet {z : Fin n → ℝ | |f z - c| ≤ ε} :=
    (isClosed_le (by have := hf.1; fun_prop) continuous_const).measurableSet
  have hAm : MeasurableSet ({z : Fin n → ℝ | |f z - c| ≤ ε} ∩ K) := hEm.inter hKm
  set τ : ℝ := 2 * Real.exp 1 ^ 2 * (ε / M) ^ (1 / (d : ℝ)) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hcone := cone_lemma (volume : Measure (Fin n → ℝ)) hKm hKb hK hx0
    (inter_subset_right : {z : Fin n → ℝ | |f z - c| ≤ ε} ∩ K ⊆ K) hAm hτ0 (fun x hx => by
      obtain ⟨P, hPd, hP⟩ := hf.2 x0 (x - x0)
      set P' : ℝ[X] := P - C c with hP'
      have hP'd : P'.natDegree ≤ d := by rw [hP', natDegree_sub_C]; exact hPd
      have hline : ∀ s : ℝ, f (x0 + s • (x - x0)) - c = P'.eval s := by
        intro s; simp [hP', hP]
      have hbound := cw_sublevel_volume_le P' d hd hP'd 0 1 ε M hε hM 0
        ⟨le_rfl, zero_le_one⟩ (by
          have := hline 0
          simp only [zero_smul, add_zero] at this
          rw [← this]; exact hMx)
      have hsub : {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧
          x0 + s • (x - x0) ∈ {z : Fin n → ℝ | |f z - c| ≤ ε} ∩ K} ⊆
          Icc (0 : ℝ) 1 ∩ {s | |P'.eval s| ≤ ε} := by
        rintro s ⟨hs, hsA, _⟩
        refine ⟨hs, ?_⟩
        have := hsA
        simp only [mem_ofPred_eq] at this ⊢
        rwa [← hline s]
      calc volume {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧
            x0 + s • (x - x0) ∈ {z : Fin n → ℝ | |f z - c| ≤ ε} ∩ K}
          ≤ volume (Icc (0 : ℝ) 1 ∩ {s | |P'.eval s| ≤ ε}) := measure_mono hsub
        _ = ENNReal.ofReal (volume.real (Icc (0 : ℝ) 1 ∩ {s | |P'.eval s| ≤ ε})) := by
            rw [Measure.real, ENNReal.ofReal_toReal]
            exact ne_top_of_le_ne_top (by simp) (measure_mono inter_subset_left)
        _ ≤ ENNReal.ofReal τ := by
            refine ENNReal.ofReal_le_ofReal (hbound.trans (le_of_eq ?_))
            rw [hτ]; ring)
  have hfin : volume K ≠ ⊤ := (hKb.isCompact_closure.measure_lt_top).ne |> fun h =>
    ne_top_of_le_ne_top h (measure_mono subset_closure)
  rw [Module.finrank_fin_fun] at hcone
  have hfin2 : volume ({z : Fin n → ℝ | |f z - c| ≤ ε} ∩ K) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_right)
  rw [Measure.real, Measure.real]
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hcone
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  simpa [mul_assoc] using this

/-- Moment/sublevel product over a closed convex body with constant `n · 2e²`, for every `q > 0`:
`(∫_K |f - c|^(q/d))^(1/q) · |{|f - c| ≤ ε} ∩ K| ≤ 2e² n ε^(1/d) |K|^(1 + 1/q)`. The proof
bounds the moment by `sup_K |f - c|^(1/d) · |K|^(1/q)` and applies
`convexBody_sublevel_of_point` at a maximum point. -/
theorem closedConvexBody_moment_sup {n : ℕ} (hn : 0 < n) (K : Set (Fin n → ℝ))
    (hKc : IsClosed K) (hK : Convex ℝ K) (hKb : Bornology.IsBounded K)
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (c ε : ℝ) (hε : 0 < ε)
    {q : ℝ} (hq : 0 < q) :
    (∫ z in K, |f z - c| ^ (q / d)) ^ (1 / q) *
        volume.real ({z : Fin n → ℝ | |f z - c| ≤ ε} ∩ K) ≤
      n * (2 * Real.exp 1 ^ 2) * ε ^ (1 / (d : ℝ)) * volume.real K ^ (1 + 1 / q) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hKm : MeasurableSet K := hKc.measurableSet
  have hKcomp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc hKb
  have hV0 : 0 ≤ volume.real K := measureReal_nonneg
  have hRHS : 0 ≤ (n : ℝ) * (2 * Real.exp 1 ^ 2) * ε ^ (1 / (d : ℝ)) * volume.real K ^ (1 + 1 / q) := by
    positivity
  rcases K.eq_empty_or_nonempty with hempty | hne
  · subst hempty
    simp only [Measure.restrict_empty, integral_zero_measure, Real.zero_rpow (by positivity : 1 / q ≠ 0),
      zero_mul]
    exact hRHS
  have hgc : Continuous fun z => |f z - c| := (hf.1.sub continuous_const).abs
  obtain ⟨x0, hx0, hmax⟩ := hKcomp.exists_isMaxOn hne hgc.continuousOn
  have hmax' : ∀ z ∈ K, |f z - c| ≤ |f x0 - c| := fun z hz => hmax hz
  set M : ℝ := |f x0 - c| with hMdef
  have hM0 : 0 ≤ M := abs_nonneg _
  rcases hM0.eq_or_lt with hM | hM
  · -- `f ≡ c` on `K`
    have hz : ∫ z in K, |f z - c| ^ (q / d) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
      have : |f z - c| = 0 := le_antisymm (hM ▸ hmax' z hz) (abs_nonneg _)
      rw [this, Real.zero_rpow (by positivity)]
    rw [hz, Real.zero_rpow (by positivity : 1 / q ≠ 0), zero_mul]
    exact hRHS
  · have hmom : (∫ z in K, |f z - c| ^ (q / d)) ^ (1 / q) ≤ M ^ (1 / (d : ℝ)) * volume.real K ^ (1 / q) := by
      have h1 : ∫ z in K, |f z - c| ^ (q / d) ≤ M ^ (q / d) * volume.real K := by
        calc ∫ z in K, |f z - c| ^ (q / d) ≤ ∫ z in K, M ^ (q / d) := by
              refine setIntegral_mono_on ?_ (integrableOn_const hKcomp.measure_lt_top.ne) hKm
                fun z hz => Real.rpow_le_rpow (abs_nonneg _) (hmax' z hz) (by positivity)
              exact (hgc.rpow_const fun _ => Or.inr (by positivity)).continuousOn.integrableOn_compact hKcomp
          _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      calc (∫ z in K, |f z - c| ^ (q / d)) ^ (1 / q) ≤ (M ^ (q / d) * volume.real K) ^ (1 / q) :=
            Real.rpow_le_rpow (setIntegral_nonneg hKm fun z _ => Real.rpow_nonneg (abs_nonneg _) _)
              h1 (by positivity)
        _ = _ := by
            rw [Real.mul_rpow (by positivity) hV0, ← Real.rpow_mul hM0]
            congr 2
            field_simp
    have hsub := convexBody_sublevel_of_point hn K hKc hK hKb f d hd hf hx0 hε hM le_rfl
    have hε0 : 0 ≤ ε ^ (1 / (d : ℝ)) := by positivity
    have hMp : 0 < M ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hM _
    have hdiv : (ε / M) ^ (1 / (d : ℝ)) = ε ^ (1 / (d : ℝ)) / M ^ (1 / (d : ℝ)) :=
      Real.div_rpow hε.le hM.le _
    have hVV : volume.real K ^ (1 / q) * volume.real K = volume.real K ^ (1 + 1 / q) := by
      rw [Real.rpow_add' hV0 (by positivity), Real.rpow_one, mul_comm]
    calc (∫ z in K, |f z - c| ^ (q / d)) ^ (1 / q) *
          volume.real ({z : Fin n → ℝ | |f z - c| ≤ ε} ∩ K)
        ≤ (M ^ (1 / (d : ℝ)) * volume.real K ^ (1 / q)) *
          (n * (2 * Real.exp 1 ^ 2 * (ε / M) ^ (1 / (d : ℝ))) * volume.real K) :=
          mul_le_mul hmom hsub measureReal_nonneg (by positivity)
      _ = n * (2 * Real.exp 1 ^ 2) * ε ^ (1 / (d : ℝ)) *
            (volume.real K ^ (1 / q) * volume.real K) := by
          rw [hdiv]; field_simp
      _ = _ := by rw [hVV]

/-- **Carbery–Wright over a bounded convex body, both regimes** (Theorem 2 and its Corollary
(a), (b) in Carbery–Wright): for every `q > 0`, with `C = cwNeedleConst` universal,
`(∫_K |f - c|^(q/d))^(1/q) · |{|f - c| ≤ ε} ∩ K| ≤ C min(max(q, 1), n) ε^(1/d) |K|^(1 + 1/q)`. -/
theorem convexBody_moment_smallBall_min {n : ℕ} (hn : 0 < n) (K : Set (Fin n → ℝ))
    (hK : Convex ℝ K) (hKb : Bornology.IsBounded K)
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (c ε : ℝ) (hε : 0 < ε)
    {q : ℝ} (hq : 0 < q) :
    (∫ z in K, |f z - c| ^ (q / d)) ^ (1 / q) *
        volume.real ({z : Fin n → ℝ | |f z - c| ≤ ε} ∩ K) ≤
      cwNeedleConst * min (max q 1) n * ε ^ (1 / (d : ℝ)) * volume.real K ^ (1 + 1 / q) := by
  have h := convex_ae_eq_closure hK
  have hs : ({z : Fin n → ℝ | |f z - c| ≤ ε} ∩ K) =ᵐ[volume]
      ({z : Fin n → ℝ | |f z - c| ≤ ε} ∩ closure K) := by
    filter_upwards [h] with z hz
    simp only [Set.mem_inter_iff, hz]
  have h1 := closedConvexBody_moment_smallBall_all (closure K) isClosed_closure hK.closure
    hKb.closure f d hd hf c ε hε hq
  have h2 := closedConvexBody_moment_sup hn (closure K) isClosed_closure hK.closure
    hKb.closure f d hd hf c ε hε hq
  rw [← setIntegral_congr_set h, ← measureReal_congr h,
    ← measureReal_congr hs] at h1 h2
  have hcw : 2 * Real.exp 1 ^ 2 ≤ cwNeedleConst := by
    unfold cwNeedleConst
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have : Real.exp 1 ^ 2 ≤ Real.exp 1 ^ 5 := pow_le_pow_right₀ he (by norm_num)
    nlinarith [pow_pos (Real.exp_pos 1) 2]
  have hpos : 0 ≤ ε ^ (1 / (d : ℝ)) * volume.real K ^ (1 + 1 / q) := by positivity
  rcases le_total (max q 1) n with hle | hle
  · rw [min_eq_left hle]
    calc _ ≤ _ := h1
      _ = _ := by ring
  · rw [min_eq_right hle]
    calc _ ≤ _ := h2
      _ ≤ _ := by
          have : (n : ℝ) * (2 * Real.exp 1 ^ 2) ≤ cwNeedleConst * n := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          nlinarith [mul_le_mul_of_nonneg_right this hpos]

end

end CarberyWright
end
end Gaussian
