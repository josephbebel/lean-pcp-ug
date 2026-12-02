import UniqueGames.KhotMoshkovitz.Consistency.Moments
import UniqueGames.KhotMoshkovitz.Consistency.Boundary
import UniqueGames.KhotMoshkovitz.Consistency.Symmetry

/-!
# Rejection estimate for the Section 6 matched-coordinate consistency test

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §6, Lemma 6.1.

On the coordinate coupling `twoBlockSampleLaw`, the real-code values of the two queries differ
with probability at most `C δ √(δ n)`, where `δ = γ([-s, s])`
(`twoBlock_consistent_realCode_rejection_bound`). The proof keeps the sum over the protected
coordinates `H`, which is Gaussian and independent of the unprotected sums, averages the
conditional rejection estimate `gaussianReal_interval_add_ne_prod_le` over the unprotected sums,
and then bounds the expected displacement of those sums (`twoBlockDisplacement_abs_le`). The
random choice of blocks is handled in `UniqueGames.KhotMoshkovitz.Consistency.AmbientRejection`.
-/

open MeasureTheory ProbabilityTheory

namespace UniqueGames.KhotMoshkovitz
open Gaussian

/-- For signs `σ i = ±1` and nonempty protected set `H`, the probability that the real-code
values of the two queries differ is at most `36 s √(2 δ (n - |H|))`, where
`δ = γ([-s, s])`. -/
theorem twoBlock_realCode_disagreement_le {n : ℕ} (σ : Fin n → ℝ)
    (hσ : ∀ i, (σ i) ^ 2 = 1) (H : Finset (Fin n)) (hH : H.Nonempty)
    {s : ℝ} (hs : 0 < s) :
    (twoBlockSampleLaw n s).real
      {z | realCode σ (twoBlockLeftQuery z) ≠ realCode σ (twoBlockRightQuery H s z)} ≤
      36 * (s * Real.sqrt
        (2 * (gaussianReal 0 1).real (Set.Icc (-s) s) * ((n : ℝ) - H.card))) := by
  classical
  have hpos : gaussianReal 0 1 (Set.Icc (-s) s) ≠ 0 := by
    intro h
    have hvol := gaussianReal_absolutelyContinuous' 0
      (by norm_num : (1 : NNReal) ≠ 0) h
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hvol
    linarith
  let := cond_isProbabilityMeasure (μ := gaussianReal 0 1) hpos
  let μ := twoBlockSampleLaw n s
  let : IsProbabilityMeasure μ := by
    dsimp [μ, twoBlockSampleLaw]
    infer_instance
  let G : (Fin n → ℝ × ℝ) → ℝ := fun z => ∑ i ∈ H, σ i * (z i).1
  let W : (Fin n → ℝ × ℝ) → ℝ × ℝ := fun z =>
    (∑ i ∈ Hᶜ, σ i * (z i).1,
     ∑ i ∈ Hᶜ, σ i * resampleInside (Set.Icc (-s) s) (z i))
  have hrs : Measurable (resampleInside (Set.Icc (-s) s) : ℝ × ℝ → ℝ) :=
    Measurable.ite (measurableSet_Icc.preimage measurable_fst) measurable_snd measurable_fst
  have hG : Measurable G := Finset.measurable_sum _ (fun i _ =>
    (measurable_fst.comp (measurable_pi_apply i)).const_mul (σ i))
  have hW : Measurable W :=
    (Finset.measurable_sum _ (fun i _ =>
      (measurable_fst.comp (measurable_pi_apply i)).const_mul (σ i))).prodMk
    (Finset.measurable_sum _ (fun i _ =>
      (hrs.comp (measurable_pi_apply i)).const_mul (σ i)))
  have hcoord : iIndepFun (fun i (z : Fin n → ℝ × ℝ) => z i) μ :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  let W₀ : (↥(Hᶜ) → ℝ × ℝ) → ℝ × ℝ := fun z =>
    (∑ i : ↥(Hᶜ), σ i.val * (z i).1, ∑ i : ↥(Hᶜ), σ i.val * resampleInside (Set.Icc (-s) s) (z i))
  let G₀ : (H → ℝ × ℝ) → ℝ := fun z => ∑ i : H, σ i.val * (z i).1
  have hW₀ : Measurable W₀ :=
    (Finset.measurable_sum Finset.univ (fun (i : ↥(Hᶜ)) _ =>
      (measurable_fst.comp (measurable_pi_apply i)).const_mul (σ i.val))).prodMk
    (Finset.measurable_sum Finset.univ (fun (i : ↥(Hᶜ)) _ =>
      (hrs.comp (measurable_pi_apply i)).const_mul (σ i.val)))
  have hG₀ : Measurable G₀ := Finset.measurable_sum Finset.univ (fun (i : H) _ =>
    (measurable_fst.comp (measurable_pi_apply i)).const_mul (σ i.val))
  have hWG : IndepFun W G μ := by
    have hi := (hcoord.indepFun_finset Hᶜ H (disjoint_compl_left)
      (fun i => measurable_pi_apply i)).comp hW₀ hG₀
    have hw : W₀ ∘ (fun z (i : ↥(Hᶜ)) => z i) = W := by
      funext z
      apply Prod.ext
      · exact (Finset.sum_subtype Hᶜ (fun _ => Iff.rfl) (fun i => σ i * (z i).1)).symm
      · exact (Finset.sum_subtype Hᶜ (fun _ => Iff.rfl)
          (fun i => σ i * resampleInside (Set.Icc (-s) s) (z i))).symm
    have hg : G₀ ∘ (fun z (i : H) => z i) = G := by
      funext z
      exact (Finset.sum_subtype H (fun _ => Iff.rfl) (fun i => σ i * (z i).1)).symm
    rw [hw, hg] at hi
    exact hi
  have hGlaw : μ.map G = gaussianReal 0 (H.card : NNReal) := by
    let a : Fin n → ℝ := fun i => if i ∈ H then σ i else 0
    let L : (Fin n → ℝ) → ℝ := fun x => ∑ i, a i * x i
    have hLm : Measurable L := Finset.measurable_sum _ (fun i _ =>
      measurable_const.mul (measurable_pi_apply i))
    have hfirst : Measurable (twoBlockLeftQuery : (Fin n → ℝ × ℝ) → (Fin n → ℝ)) :=
      Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
    have hcomp : G = L ∘ twoBlockLeftQuery := by
      funext z
      simp [G, L, a, twoBlockLeftQuery, ite_mul, Finset.sum_ite_mem]
    rw [hcomp, ← Measure.map_map hLm hfirst]
    change ((twoBlockSampleLaw n s).map twoBlockLeftQuery).map L = _
    rw [(twoBlockConsistency_marginals n H hs).1]
    have hlaw := gaussianReal_map_linearForm n a
    have hvar : (NNReal.mk (∑ i, (a i)^2) (Finset.sum_nonneg (fun i _ => sq_nonneg (a i)))) =
        (H.card : NNReal) := by
      apply Subtype.ext
      simp [a, hσ, Finset.sum_ite_mem]
    dsimp only at hlaw
    rw [hvar] at hlaw
    exact hlaw
  have hjoint : μ.map (fun z => (W z, G z)) =
      (μ.map W).prod (gaussianReal 0 (H.card : NNReal)) := by
    rw [hWG.map_prod_eq_prod_map_map hW.aemeasurable hG.aemeasurable, hGlaw]
  have hleft (z : Fin n → ℝ × ℝ) :
      ∑ i, σ i * twoBlockLeftQuery z i = G z + (W z).1 := by
    exact (Finset.sum_add_sum_compl H (fun i => σ i * (z i).1)).symm
  have hright (z : Fin n → ℝ × ℝ) :
      ∑ i, σ i * twoBlockRightQuery H s z i = G z + (W z).2 := by
    rw [← Finset.sum_add_sum_compl H]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      simp [twoBlockRightQuery, hi]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [twoBlockRightQuery, Finset.mem_compl.mp hi]
  have hdisp (z : Fin n → ℝ × ℝ) :
      (W z).2 - (W z).1 = twoBlockDisplacement σ H s z := by
    unfold twoBlockDisplacement
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hright, hleft]
    ring
  let : IsProbabilityMeasure (μ.map W) := inferInstance
  have habsm : Measurable (fun p : ℝ × ℝ => |p.2 - p.1|) :=
    continuous_abs.measurable.comp (measurable_snd.sub measurable_fst)
  have hD : Integrable (fun p : ℝ × ℝ => |p.2 - p.1|) (μ.map W) := by
    apply (integrable_map_measure habsm.aestronglyMeasurable hW.aemeasurable).mpr
    have hi := ((twoBlockDisplacement_moments σ hσ H hs).1.integrable (by norm_num)).norm
    simp only [Real.norm_eq_abs] at hi
    simp only [Function.comp_def, hdisp]
    exact hi
  have hv : 1 ≤ ((H.card : NNReal) : ℝ) := by
    exact_mod_cast hH.card_pos
  have hbound := gaussianReal_interval_add_ne_prod_le (μ.map W) (H.card : NNReal) hv
    Prod.fst Prod.snd measurable_fst measurable_snd hD
  have hE : MeasurableSet {p : (ℝ × ℝ) × ℝ |
      interval (p.2 + p.1.1) ≠ interval (p.2 + p.1.2)} :=
    (measurableSet_eq_fun
      (measurable_interval.comp (measurable_snd.add (measurable_fst.comp measurable_fst)))
      (measurable_interval.comp (measurable_snd.add (measurable_snd.comp measurable_fst)))).compl
  rw [← hjoint, map_measureReal_apply (hW.prodMk hG) hE] at hbound
  have hpre : (fun z => (W z, G z)) ⁻¹'
      {p : (ℝ × ℝ) × ℝ | interval (p.2 + p.1.1) ≠ interval (p.2 + p.1.2)} =
      {z | realCode σ (twoBlockLeftQuery z) ≠ realCode σ (twoBlockRightQuery H s z)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, realCode, hleft, hright]
  rw [hpre, integral_map hW.aemeasurable habsm.aestronglyMeasurable] at hbound
  simp only [hdisp] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left (twoBlockDisplacement_abs_le σ hσ H hs)
    (by norm_num))

/-- For `0 ≤ s ≤ 1`, the radius `s` is at most `γ([-s, s]) / (2 φ(1))`, where `φ` is the standard
Gaussian density. -/
theorem gaussianReal_Icc_radius_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    s ≤ (gaussianReal 0 1).real (Set.Icc (-s) s) / (2 * gaussianPDFReal 0 1 1) := by
  have hpdf : ∀ x ∈ Set.Icc (-s) s, gaussianPDFReal 0 1 1 ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    apply gaussianPDFReal_le_of_abs_le (by norm_num : (0 : ℝ) < (1 : NNReal))
    rw [abs_one]
    exact (abs_le.mpr hx).trans hs1
  have h := le_gaussianReal_real_of_le_pdf (by norm_num : (1 : NNReal) ≠ 0)
    measurableSet_Icc (by rw [Real.volume_Icc]; simp) hpdf
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h
  have hp := gaussianPDFReal_pos 0 1 1 (by norm_num)
  rw [le_div_iff₀ (by positivity : 0 < 2 * gaussianPDFReal 0 1 1)]
  nlinarith

/-- Lemma 6.1, rejection bound for the matched-coordinate coupling: there is a constant `C > 0`
such that for all `n`, signs `σ`, nonempty `H`, radii `0 < s ≤ 1`, and measurable sign
assignments `τ x` for the second query that agree with `σ` on `H` and on the coordinates where
`|x i| > s`, the probability that `realCode σ x` differs from `realCode (τ x) y` is at most
`C δ √(δ n)`, with `δ = γ([-s, s])`. -/
theorem twoBlock_consistent_realCode_rejection_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (σ : Fin n → ℝ),
      (∀ i, (σ i) ^ 2 = 1) → ∀ (H : Finset (Fin n)), H.Nonempty →
      ∀ (s : ℝ), 0 < s → s ≤ 1 →
      ∀ (τ : (Fin n → ℝ) → Fin n → ℝ),
      (∀ i, Measurable (fun x => τ x i)) →
      (∀ x i, (τ x i) ^ 2 = 1) →
      (∀ x i, i ∈ H ∨ x i ∉ Set.Icc (-s) s → τ x i = σ i) →
      let δ := (gaussianReal 0 1).real (Set.Icc (-s) s)
      (twoBlockSampleLaw n s).real
        {z | realCode σ (twoBlockLeftQuery z) ≠
          realCode (τ (twoBlockLeftQuery z)) (twoBlockRightQuery H s z)} ≤
        C * δ * Real.sqrt (δ * n) := by
  have hp := gaussianPDFReal_pos 0 1 1 (by norm_num)
  refine ⟨36 / (2 * gaussianPDFReal 0 1 1) * Real.sqrt 2, by positivity, ?_⟩
  intro n σ hσ H hH s hs hs1 τ hτm hτ hcons
  dsimp only
  rw [twoBlock_realCode_disagreement_eq_fixed_sign n s σ hσ H τ hτm hτ hcons]
  let δ := (gaussianReal 0 1).real (Set.Icc (-s) s)
  have hδ : 0 ≤ δ := measureReal_nonneg
  have hradius := gaussianReal_Icc_radius_le hs.le hs1
  have hroot : Real.sqrt (2 * δ * ((n : ℝ) - H.card)) ≤
      Real.sqrt 2 * Real.sqrt (δ * n) := by
    calc
      _ ≤ Real.sqrt (2 * δ * n) := Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (by simp) (by positivity))
      _ = _ := by rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 36 * (s * Real.sqrt (2 * δ * ((n : ℝ) - H.card))) :=
      twoBlock_realCode_disagreement_le σ hσ H hH hs
    _ ≤ 36 * ((δ / (2 * gaussianPDFReal 0 1 1)) *
        (Real.sqrt 2 * Real.sqrt (δ * n))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hradius hroot (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

end UniqueGames.KhotMoshkovitz
