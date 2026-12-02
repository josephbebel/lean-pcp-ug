import UniqueGames.KhotMoshkovitz.Consistency.QueryMarginals
import UniqueGames.KhotMoshkovitz.Consistency.PrivateMatching

/-!
# Summing over masks and second blocks in Section 6

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §6, Lemma 6.1.

This file sums the conditional laws of the pair of sums read by the consistency test over the
masks, keeping the two sums jointly (`ambientConditionedGaussian_twoSum_mask_mixture`). The result
is the law obtained from a standard Gaussian vector by keeping the protected coordinates and
resampling every other coordinate that falls in `[−s, s]` from the Gaussian conditioned on
`[−s, s]`. For a fixed first block and protected set, the same law results after also averaging
over the uniformly chosen second blocks (`ambientConsistency_fixedProtected_twoSum_law`).
-/

open MeasureTheory ProbabilityTheory
namespace UniqueGames.KhotMoshkovitz

/-- Let `δ = P(|g| ≤ s)` for `g ∼ N(0,1)`. Summing over masks `U ⊆ S`, with weights
`(1 − δ)^|U| δ^(|S| − |U|)`, the joint laws of the two sums (the second keeping the coordinates in
`U ∪ H` and replacing the others by fresh conditioned values) gives the law in which the second
sum keeps a standard Gaussian vector on `H` and, outside `H`, replaces each coordinate lying in
`[−s, s]` by a fresh sample conditioned on `[−s, s]` (`resampleInside`). -/
theorem ambientConditionedGaussian_twoSum_mask_mixture {N : ℕ}
    (S H : Finset (Fin N)) (σ : Fin N → ℝ) {s : ℝ} (hs : 0 < s) :
    (∑ U ∈ S.powerset,
      ENNReal.ofReal ((1 - (gaussianReal 0 1).real (Set.Icc (-s) s)) ^ U.card *
        ((gaussianReal 0 1).real (Set.Icc (-s) s)) ^ (S.card - U.card)) •
      ((ambientConditionedGaussian N s U).prod
        (Measure.pi (fun _ : Fin N => cond (gaussianReal 0 1) (Set.Icc (-s) s)))).map
        (fun p => (∑ i ∈ S, σ i * p.1 i,
          ∑ i ∈ S, σ i * (if i ∈ U ∪ H then p.1 i else p.2 i)))) =
      ((stdGaussianPi N).prod
        (Measure.pi (fun _ : Fin N => cond (gaussianReal 0 1) (Set.Icc (-s) s)))).map
        (fun p => (∑ i ∈ S, σ i * p.1 i,
          ∑ i ∈ S, σ i * (if i ∈ H then p.1 i
            else resampleInside (Set.Icc (-s) s) (p.1 i, p.2 i)))) := by
  classical
  let γ := stdGaussianPi N
  let ν := Measure.pi (fun _ : Fin N => cond (gaussianReal 0 1) (Set.Icc (-s) s))
  let : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  let E : Finset (Fin N) → Set (Fin N → ℝ) := fun U =>
    {x | largeCoordinateMask s x ∩ S = U}
  let b : Finset (Fin N) → ENNReal := fun U =>
    ENNReal.ofReal ((1 - (gaussianReal 0 1).real (Set.Icc (-s) s)) ^ U.card *
      ((gaussianReal 0 1).real (Set.Icc (-s) s)) ^ (S.card - U.card))
  let F : Finset (Fin N) → ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ × ℝ := fun U p =>
    (∑ i ∈ S, σ i * p.1 i, ∑ i ∈ S, σ i * (if i ∈ U ∪ H then p.1 i else p.2 i))
  let G : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ × ℝ := fun p =>
    (∑ i ∈ S, σ i * p.1 i, ∑ i ∈ S, σ i * (if i ∈ H then p.1 i
      else resampleInside (Set.Icc (-s) s) (p.1 i, p.2 i)))
  let P : (Fin N → ℝ) → (Fin N → ℝ) := fun x => (ambientBlockQuery S x).2
  have hP : Measurable P := measurable_snd.comp (measurable_ambientBlockQuery S)
  have hF (U) : Measurable (F U) := by
    apply Measurable.prodMk
    · exact Finset.measurable_sum _ (fun i _ =>
        ((measurable_pi_apply i).comp measurable_fst).const_mul _)
    · apply Finset.measurable_sum
      intro i _
      apply Measurable.const_mul
      by_cases hi : i ∈ U ∪ H
      · simp only [ite_eq_left hi]
        exact (measurable_pi_apply i).comp measurable_fst
      · simp only [ite_eq_right hi]
        exact (measurable_pi_apply i).comp measurable_snd
  have hrs : Measurable (resampleInside (Set.Icc (-s) s) : ℝ × ℝ → ℝ) :=
    Measurable.ite (measurableSet_Icc.preimage measurable_fst) measurable_snd measurable_fst
  have hG : Measurable G := by
    apply Measurable.prodMk
    · exact Finset.measurable_sum _ (fun i _ =>
        ((measurable_pi_apply i).comp measurable_fst).const_mul _)
    · apply Finset.measurable_sum
      intro i _
      apply Measurable.const_mul
      by_cases hi : i ∈ H
      · simp only [ite_eq_left hi]
        exact (measurable_pi_apply i).comp measurable_fst
      · simp only [ite_eq_right hi]
        exact hrs.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
  have hm : Measurable (fun x : Fin N → ℝ => largeCoordinateMask s x ∩ S) := by
    apply measurable_finset_iff.mpr
    intro i
    simp only [largeCoordinateMask, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S
    · simp only [hi, and_true]
      exact measurableSet_setOfPred.mp ((measurableSet_Icc.preimage (measurable_pi_apply i)).compl)
    · simp only [hi, and_false]
      exact measurable_const
  have hE (U) : MeasurableSet (E U) := measurableSet_eq_fun hm measurable_const
  have hproj (U) : F U ∘ Prod.map P id = F U := by
    funext p
    apply Prod.ext
    · apply Finset.sum_congr rfl
      intro i hi
      simp [P, ambientBlockQuery, hi]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [P, ambientBlockQuery, hi]
  have hfiber (U) :
      (((γ.restrict (E U)).prod ν).map (F U)) =
        ((γ.prod ν).restrict ((E U) ×ˢ Set.univ)).map G := by
    rw [Measure.restrict_prod_eq_prod_univ]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem ((hE U).prod MeasurableSet.univ)] with p hp
    apply Prod.ext
    · rfl
    apply Finset.sum_congr rfl
    intro i hi
    have hmask : i ∈ U ↔ p.1 i ∉ Set.Icc (-s) s := by
      rw [← hp.1]
      simp [largeCoordinateMask, hi]
    by_cases hiH : i ∈ H
    · simp [hiH]
    · by_cases hiU : i ∈ U
      · have hx := hmask.mp hiU
        simp [hiH, hiU, resampleInside, hx]
      · have hx : p.1 i ∈ Set.Icc (-s) s := not_not.mp (fun h => hiU (hmask.mpr h))
        simp [hiH, hiU, resampleInside, hx]
  have hpiece (U : Finset (Fin N)) (hU : U ∈ S.powerset) :
      b U • ((ambientConditionedGaussian N s U).prod ν).map (F U) =
        ((γ.prod ν).restrict ((E U) ×ˢ Set.univ)).map G := by
    let μ := ambientConditionedGaussian N s U
    let : IsProbabilityMeasure μ := ambientConditionedGaussian_isProbabilityMeasure N hs U
    have hF_ae : AEMeasurable (F U) ((Measure.map P μ).prod ν) := (hF U).aemeasurable
    have hP_ae : AEMeasurable Prod.snd (Measure.map (ambientBlockQuery S) μ) :=
      Measurable.aemeasurable measurable_snd
    have hd := congrArg (fun η => η.map Prod.snd)
      (ambientBlockQuery_mask_disintegration S U (Finset.mem_powerset.mp hU) hs)
    rw [Measure.map_map measurable_snd (measurable_ambientBlockQuery S)] at hd
    rw [Measure.map_smul (c := b U) hP_ae] at hd
    rw [Measure.map_map measurable_snd (measurable_ambientBlockQuery S)] at hd
    change (γ.restrict (E U)).map P = b U • μ.map P at hd
    have ht := congrArg (fun η => (η.prod ν).map (F U)) hd
    have hp₁ := Measure.map_prod_map (γ.restrict (E U)) ν hP measurable_id
    have hp₂ := Measure.map_prod_map μ ν hP measurable_id
    simp only [Measure.map_id] at hp₁ hp₂
    rw [Measure.prod_smul_left, Measure.map_smul (c := b U) hF_ae] at ht
    rw [hp₁, hp₂,
      Measure.map_map (hF U) (hP.prodMap measurable_id),
      Measure.map_map (hF U) (hP.prodMap measurable_id), hproj] at ht
    exact ht.symm.trans (hfiber U)
  have hd : (↑S.powerset : Set (Finset (Fin N))).Pairwise
      (Function.onFun Disjoint (fun U => E U ×ˢ (Set.univ : Set (Fin N → ℝ)))) := by
    intro U _ V _ hUV
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact hUV (hp.1.symm.trans hq.1)
  have hcover : (⋃ U ∈ S.powerset, E U ×ˢ (Set.univ : Set (Fin N → ℝ))) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    simp only [Set.mem_iUnion]
    exact ⟨largeCoordinateMask s p.1 ∩ S,
      Finset.mem_powerset.mpr Finset.inter_subset_right, rfl, Set.mem_univ _⟩
  have hpartition := Measure.restrict_biUnion_finset (μ := γ.prod ν) hd
    (fun U => (hE U).prod MeasurableSet.univ)
  rw [hcover, Measure.restrict_univ, Measure.sum_coe_finset S.powerset
    (fun U => (γ.prod ν).restrict (E U ×ˢ Set.univ))] at hpartition
  calc
    _ = ∑ U ∈ S.powerset, ((γ.prod ν).restrict (E U ×ˢ Set.univ)).map G :=
      Finset.sum_congr rfl hpiece
    _ = (∑ U ∈ S.powerset, (γ.prod ν).restrict (E U ×ˢ Set.univ)).map G :=
      (Measure.map_finset_sum hG.aemeasurable).symm
    _ = _ := by rw [← hpartition]

/-- For `2n ≤ N`, a first `n`-block `S`, a protected set `H ⊆ S`, and `±1` assignments that agree on
block intersections, the average over masks and uniformly chosen second blocks of the law of the
two sums read by the test equals the resampled Gaussian law of
`ambientConditionedGaussian_twoSum_mask_mixture`. -/
theorem ambientConsistency_fixedProtected_twoSum_law {N n : ℕ}
    (hN : 2 * n ≤ N) (S H : Finset (Fin N)) (hS : S.card = n) (hH : H ⊆ S)
    (σ : Fin N → ℝ) (hσ : ∀ i ∈ S, (σ i)^2 = 1)
    (τ : Finset (Fin N) → Fin N → ℝ)
    (hτ : ∀ R ∈ Finset.univ.powersetCard n, ∀ i ∈ R, (τ R i)^2 = 1)
    (hcons : ∀ R ∈ Finset.univ.powersetCard n, ∀ i ∈ S ∩ R, τ R i = σ i)
    {s : ℝ} (hs : 0 < s) :
    (∑ U ∈ S.powerset, ∑ R ∈ ambientBlockChoices S (U ∪ H) n,
      ENNReal.ofReal (((1 - (gaussianReal 0 1).real (Set.Icc (-s) s)) ^ U.card *
        ((gaussianReal 0 1).real (Set.Icc (-s) s)) ^ (S.card - U.card)) /
          ((ambientBlockChoices S (U ∪ H) n).card : ℝ)) •
      (ambientConditionedGaussian N s U).map
        (fun z => (∑ i ∈ S, σ i * z i, ∑ i ∈ R, τ R i * z i))) =
      ((stdGaussianPi N).prod
        (Measure.pi (fun _ : Fin N => cond (gaussianReal 0 1) (Set.Icc (-s) s)))).map
        (fun p => (∑ i ∈ S, σ i * p.1 i,
          ∑ i ∈ S, σ i * (if i ∈ H then p.1 i
            else resampleInside (Set.Icc (-s) s) (p.1 i, p.2 i)))) := by
  classical
  rw [← ambientConditionedGaussian_twoSum_mask_mixture S H σ hs]
  apply Finset.sum_congr rfl
  intro U hU
  have hUS := Finset.mem_powerset.mp hU
  let T := ambientBlockChoices S (U ∪ H) n
  let b := (1 - (gaussianReal 0 1).real (Set.Icc (-s) s)) ^ U.card *
    ((gaussianReal 0 1).real (Set.Icc (-s) s)) ^ (S.card - U.card)
  let M := ((ambientConditionedGaussian N s U).prod
    (Measure.pi (fun _ : Fin N => cond (gaussianReal 0 1) (Set.Icc (-s) s)))).map
      (fun p => (∑ i ∈ S, σ i * p.1 i,
        ∑ i ∈ S, σ i * (if i ∈ U ∪ H then p.1 i else p.2 i)))
  have hrow (R : Finset (Fin N)) (hR : R ∈ T) :
      (ambientConditionedGaussian N s U).map
        (fun z => (∑ i ∈ S, σ i * z i, ∑ i ∈ R, τ R i * z i)) = M := by
    have hr := Finset.mem_filter.mp hR
    have hcard := (Finset.mem_powersetCard.mp hr.1).2
    rw [ambientConditionedGaussian_twoSum_law S R U hUS (hS.trans hcard.symm)
      hs σ (τ R) hσ (hτ R hr.1) (hcons R hr.1)]
    congr 1
    funext p
    apply Prod.ext
    · rfl
    · apply Finset.sum_congr rfl
      intro i hi
      have hiR : i ∈ R ↔ i ∈ U ∪ H := by
        rw [← hr.2]
        simp [hi]
      simp only [hiR]
  change (∑ R ∈ T, ENNReal.ofReal (b / (T.card : ℝ)) •
    (ambientConditionedGaussian N s U).map
      (fun z => (∑ i ∈ S, σ i * z i, ∑ i ∈ R, τ R i * z i))) =
        ENNReal.ofReal b • M
  have hsum :
      (∑ R ∈ T, ENNReal.ofReal (b / (T.card : ℝ)) •
        (ambientConditionedGaussian N s U).map
          (fun z => (∑ i ∈ S, σ i * z i, ∑ i ∈ R, τ R i * z i))) =
      ∑ R ∈ T, ENNReal.ofReal (b / (T.card : ℝ)) • M := by
    apply Finset.sum_congr rfl
    intro R hR
    rw [hrow R hR]
  rw [hsum, ← Finset.sum_smul, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hpos : 0 < T.card := (ambientBlockChoices_nonempty hN S (U ∪ H) hS
    (Finset.union_subset hUS hH)).card_pos
  have hc : (T.card : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
  have hnat : ENNReal.ofReal (T.card : ℝ) = (T.card : ENNReal) := by simp
  rw [← hnat, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  field_simp

end UniqueGames.KhotMoshkovitz
