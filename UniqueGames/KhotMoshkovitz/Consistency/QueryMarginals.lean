import UniqueGames.KhotMoshkovitz.Consistency.QueryLaw

/-!
# Gaussian marginals of the Section 6 joint query law

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §6 (the consistency test with parameter
`δ`).

This file proves that each query of `ambientConsistencyQueryLaw` is a uniformly random block of
size `n` together with a standard Gaussian vector on that block
(`ambientConsistencyQueryLaw_marginals`). On a block `S`, the standard Gaussian restricted to
the event that its large coordinates in `S` are exactly `U` projects to the mask probability
times the conditioned law (`ambientBlockQuery_mask_disintegration`); summing over `U` recovers
the Gaussian (`ambientBlockQuery_mask_mixture`), and summing the transition weights over the
second block recovers the mask probability (`blockMaskTransitionWeight_mask_marginal`).
-/

open MeasureTheory ProbabilityTheory

namespace UniqueGames.KhotMoshkovitz

/-- For `U ⊆ S`, the standard Gaussian restricted to `{x | largeCoordinateMask s x ∩ S = U}` and
projected to the block `S` equals `(1 - δ)^|U| δ^(|S| - |U|)` times the projection of
`ambientConditionedGaussian N s U`, where `δ = γ([-s, s])`. The two laws differ outside `S`, but
the projection discards those coordinates. -/
theorem ambientBlockQuery_mask_disintegration {N : ℕ} (S U : Finset (Fin N))
    (hUS : U ⊆ S) {s : ℝ} (hs : 0 < s) :
    ((stdGaussianPi N).restrict {x | largeCoordinateMask s x ∩ S = U}).map
        (ambientBlockQuery S) =
      ENNReal.ofReal ((1 - (gaussianReal 0 1).real (Set.Icc (-s) s)) ^ U.card *
        ((gaussianReal 0 1).real (Set.Icc (-s) s)) ^ (S.card - U.card)) •
      (ambientConditionedGaussian N s U).map (ambientBlockQuery S) := by
  classical
  let I := Set.Icc (-s) s
  let A : Fin N → Set ℝ := fun i => if i ∈ S then
    (if i ∈ U then Iᶜ else I) else Set.univ
  have hA (i : Fin N) : MeasurableSet (A i) := by
    dsimp [A, I]
    split_ifs
    · exact measurableSet_Icc.compl
    · exact measurableSet_Icc
    · exact MeasurableSet.univ
  have hfiber : {x : Fin N → ℝ | largeCoordinateMask s x ∩ S = U} = Set.univ.pi A := by
    ext x
    simp only [Set.mem_ofPred_eq, largeCoordinateMask, Finset.ext_iff,
      Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_pi, Set.mem_univ, forall_const]
    apply forall_congr'
    intro i
    by_cases hiS : i ∈ S
    · by_cases hiU : i ∈ U <;> simp [A, I, hiS, hiU]
    · have hiU : i ∉ U := fun h => hiS (hUS h)
      simp [A, I, hiS, hiU]
  have hrestrict : (stdGaussianPi N).restrict {x | largeCoordinateMask s x ∩ S = U} =
      (∏ i, gaussianReal 0 1 (A i)) • Measure.pi (fun i => cond (gaussianReal 0 1) (A i)) := by
    rw [hfiber, Measure.restrict_pi_pi]
    apply Measure.pi_eq
    intro T hT
    rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_comm, cond_mul_eq_inter (hA i) (T i) (gaussianReal 0 1),
      Measure.restrict_apply (hT i), Set.inter_comm]
  have hsmall : gaussianReal 0 1 I ≠ 0 := by
    intro h
    have hv := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0) h
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hv
    linarith
  let := cond_isProbabilityMeasure (μ := gaussianReal 0 1) hsmall
  let f : Fin N → ℝ → ℝ := fun i x => if i ∈ S then x else 0
  have hfm (i : Fin N) : Measurable (f i) := by
    by_cases hi : i ∈ S
    · simp only [f, ite_eq_left hi]
      exact measurable_id
    · simp only [f, ite_eq_right hi]
      exact measurable_const
  have hvec : Measurable (fun z : Fin N → ℝ => fun i => f i (z i)) :=
    Measurable.of_eval (fun i => (hfm i).comp (measurable_pi_apply i))
  have htag : Measurable (fun z : Fin N → ℝ => (S, z)) :=
    measurable_const.prodMk measurable_id
  have hqeq : ambientBlockQuery S =
      (fun z : Fin N → ℝ => (S, z)) ∘ (fun z : Fin N → ℝ => fun i => f i (z i)) := rfl
  have hproj :
      (Measure.pi (fun i => cond (gaussianReal 0 1) (A i))).map (ambientBlockQuery S) =
        (ambientConditionedGaussian N s U).map (ambientBlockQuery S) := by
    rw [hqeq, ← Measure.map_map htag hvec, ← Measure.map_map htag hvec]
    apply congrArg (fun μ : Measure (Fin N → ℝ) => μ.map (fun z => (S, z)))
    unfold ambientConditionedGaussian
    rw [Measure.pi_map_pi (fun i => (hfm i).aemeasurable),
      Measure.pi_map_pi (fun i => (hfm i).aemeasurable)]
    apply congrArg (fun μ : Fin N → Measure ℝ => Measure.pi μ)
    funext i
    by_cases hiS : i ∈ S
    · simp [A, I, hiS]
    · have hiU : i ∉ U := fun h => hiS (hUS h)
      simp [A, I, f, hiS, hiU]
  have hprod : (∏ i, gaussianReal 0 1 (A i)) =
      (gaussianReal 0 1 Iᶜ) ^ U.card * (gaussianReal 0 1 I) ^ (S.card - U.card) := by
    have hu : S.filter (fun i => i ∈ U) = U := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨hUS h, h⟩⟩
    have hd : S.filter (fun i => i ∉ U) = S \ U := by
      ext i
      simp
    simp only [A, apply_ite, measure_univ, Finset.prod_ite_mem, Finset.univ_inter]
    rw [Finset.prod_ite, hu, hd, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset hUS]
  have hδ : 0 ≤ (gaussianReal 0 1).real I := measureReal_nonneg
  have hδ1 : (gaussianReal 0 1).real I ≤ 1 := measureReal_le_one
  have hcomp : ENNReal.ofReal (1 - (gaussianReal 0 1).real I) = gaussianReal 0 1 Iᶜ := by
    have heq := measureReal_compl (μ := gaussianReal 0 1) (s := I) measurableSet_Icc
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at heq
    rw [measureReal_def, ← heq, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hmass : (∏ i, gaussianReal 0 1 (A i)) =
      ENNReal.ofReal ((1 - (gaussianReal 0 1).real I) ^ U.card *
        ((gaussianReal 0 1).real I) ^ (S.card - U.card)) := by
    rw [hprod, ENNReal.ofReal_mul (pow_nonneg (by linarith) _),
      ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_pow hδ, hcomp,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hrestrict, Measure.map_smul _ (measurable_ambientBlockQuery S).aemeasurable,
    hproj, hmass]

/-- Summing the mask-weighted conditioned laws over all masks `U ⊆ S` recovers the standard
Gaussian projected to the block `S`. -/
theorem ambientBlockQuery_mask_mixture {N : ℕ} (S : Finset (Fin N)) {s : ℝ} (hs : 0 < s) :
    (∑ U ∈ S.powerset,
      ENNReal.ofReal ((1 - (gaussianReal 0 1).real (Set.Icc (-s) s)) ^ U.card *
        ((gaussianReal 0 1).real (Set.Icc (-s) s)) ^ (S.card - U.card)) •
      (ambientConditionedGaussian N s U).map (ambientBlockQuery S)) =
      (stdGaussianPi N).map (ambientBlockQuery S) := by
  classical
  let F : Finset (Fin N) → Set (Fin N → ℝ) :=
    fun U => {x | largeCoordinateMask s x ∩ S = U}
  have hm : Measurable (fun x : Fin N → ℝ => largeCoordinateMask s x ∩ S) := by
    apply measurable_finset_iff.mpr
    intro i
    simp only [largeCoordinateMask, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S
    · simp only [hi, and_true]
      exact measurableSet_setOfPred.mp ((measurableSet_Icc.preimage (measurable_pi_apply i)).compl)
    · simp only [hi, and_false]
      exact measurable_const
  have hF (U : Finset (Fin N)) : MeasurableSet (F U) :=
    measurableSet_eq_fun hm measurable_const
  have hd : (↑S.powerset : Set (Finset (Fin N))).Pairwise (Function.onFun Disjoint F) := by
    intro U _ V _ hUV
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hUV (hx.symm.trans hy)
  have hcover : (⋃ U ∈ S.powerset, F U) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    simp only [Set.mem_iUnion]
    exact ⟨largeCoordinateMask s x ∩ S, Finset.mem_powerset.mpr Finset.inter_subset_right, rfl⟩
  have hpartition := Measure.restrict_biUnion_finset (μ := stdGaussianPi N) hd hF
  rw [hcover, Measure.restrict_univ,
    Measure.sum_coe_finset S.powerset (fun U => (stdGaussianPi N).restrict (F U))] at hpartition
  calc
    _ = ∑ U ∈ S.powerset, ((stdGaussianPi N).restrict (F U)).map (ambientBlockQuery S) := by
      apply Finset.sum_congr rfl
      intro U hU
      exact (ambientBlockQuery_mask_disintegration S U (Finset.mem_powerset.mp hU) hs).symm
    _ = (∑ U ∈ S.powerset, (stdGaussianPi N).restrict (F U)).map (ambientBlockQuery S) :=
      (Measure.map_finset_sum (measurable_ambientBlockQuery S).aemeasurable).symm
    _ = _ := by rw [← hpartition]

/-- For `|S| = n`, `U ⊆ S`, `2n ≤ N` and `k ≤ n`, summing `blockMaskTransitionWeight` over the
second block `R` gives the mask probability `(1 - δ)^|U| δ^(n - |U|)`. -/
theorem blockMaskTransitionWeight_mask_marginal {N n k : ℕ}
    (hN : 2 * n ≤ N) (hk : k ≤ n) (δ : ℝ) (S U : Finset (Fin N))
    (hS : S.card = n) (hUS : U ⊆ S) :
    (∑ R ∈ Finset.univ.powersetCard n, blockMaskTransitionWeight δ n k S R U) =
      (1 - δ) ^ U.card * δ ^ (n - U.card) := by
  classical
  simp only [blockMaskTransitionWeight, ite_eq_left hUS, ← Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hinner (H : Finset (Fin N)) (hH : H ∈ S.powersetCard k) :
      (∑ R ∈ Finset.univ.powersetCard n, if R ∈ ambientBlockChoices S (U ∪ H) n then
        ((ambientBlockChoices S (U ∪ H) n).card : ℝ)⁻¹ else 0) = 1 := by
    have hsub : U ∪ H ⊆ S := Finset.union_subset hUS (Finset.mem_powersetCard.mp hH).1
    have hnonempty := ambientBlockChoices_nonempty hN S (U ∪ H) hS hsub
    have hchoice : ambientBlockChoices S (U ∪ H) n ⊆ Finset.univ.powersetCard n :=
      Finset.filter_subset _ _
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hchoice, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast ne_of_gt hnonempty.card_pos)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_powersetCard, hS,
    div_self (by exact_mod_cast ne_of_gt (Nat.choose_pos hk)), mul_one]

/-- For `2n ≤ N`, `k ≤ n` and `s > 0`, each of the two queries has the law of a uniformly random
block `S` of size `n` together with a standard Gaussian vector restricted to `S`. -/
theorem ambientConsistencyQueryLaw_marginals {N n k : ℕ}
    (hN : 2 * n ≤ N) (hk : k ≤ n) {s : ℝ} (hs : 0 < s) :
    let ν := ENNReal.ofReal (1 / (N.choose n : ℝ)) •
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
        (stdGaussianPi N).map (ambientBlockQuery S)
    (ambientConsistencyQueryLaw N n k s).map Prod.fst = ν ∧
      (ambientConsistencyQueryLaw N n k s).map Prod.snd = ν := by
  classical
  let δ := (gaussianReal 0 1).real (Set.Icc (-s) s)
  have hδ : 0 ≤ δ := measureReal_nonneg
  have hδ1 : δ ≤ 1 := measureReal_le_one
  dsimp only
  have hfst : (ambientConsistencyQueryLaw N n k s).map Prod.fst =
      ENNReal.ofReal (1 / (N.choose n : ℝ)) •
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
          (stdGaussianPi N).map (ambientBlockQuery S) := by
    unfold ambientConsistencyQueryLaw
    have hδeq : (gaussianReal 0 1).real (Set.Icc (-s) s) = δ := rfl
    simp_rw [hδeq]
    have hR (S : Finset (Fin N)) : AEMeasurable Prod.fst
        (∑ R ∈ Finset.powersetCard n Finset.univ, ∑ U ∈ Finset.univ.powerset,
          ENNReal.ofReal
            (blockMaskTransitionWeight δ n k S R U / (N.choose n : ℝ)) •
            (ambientConditionedGaussian N s U).map
              (fun z => (ambientBlockQuery S z, ambientBlockQuery R z))) :=
      measurable_fst.aemeasurable
    have hU (S R : Finset (Fin N)) : AEMeasurable Prod.fst
        (∑ U ∈ Finset.univ.powerset,
          ENNReal.ofReal
            (blockMaskTransitionWeight δ n k S R U / (N.choose n : ℝ)) •
            (ambientConditionedGaussian N s U).map
              (fun z => (ambientBlockQuery S z, ambientBlockQuery R z))) :=
      measurable_fst.aemeasurable
    have hR_map (S : Finset (Fin N)) := Measure.map_finset_sum (hR S)
    have hU_map (S R : Finset (Fin N)) := Measure.map_finset_sum (hU S R)
    rw [Measure.map_finset_sum measurable_fst.aemeasurable]
    simp_rw [hR_map, hU_map, Measure.map_smul _ measurable_fst.aemeasurable]
    have hmap (S R U : Finset (Fin N)) :
        ((ambientConditionedGaussian N s U).map
          (fun z => (ambientBlockQuery S z, ambientBlockQuery R z))).map Prod.fst =
          (ambientConditionedGaussian N s U).map (ambientBlockQuery S) := by
      rw [Measure.map_map measurable_fst ((measurable_ambientBlockQuery S).prodMk
        (measurable_ambientBlockQuery R))]
      rfl
    simp_rw [hmap]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hcard := (Finset.mem_powersetCard.mp hS).2
    have hnonneg (R U : Finset (Fin N)) :
        0 ≤ blockMaskTransitionWeight δ n k S R U :=
      (blockMaskTransitionWeight_probability hN hk δ hδ hδ1 S hcard).1 R U
    rw [Finset.sum_comm]
    have hsub : S.powerset ⊆ (Finset.univ : Finset (Fin N)).powerset :=
      Finset.powerset_mono.mpr (Finset.subset_univ _)
    have hext :
        (∑ U ∈ (Finset.univ : Finset (Fin N)).powerset, ∑ R ∈ Finset.univ.powersetCard n,
          ENNReal.ofReal (blockMaskTransitionWeight δ n k S R U / (N.choose n : ℝ)) •
            (ambientConditionedGaussian N s U).map (ambientBlockQuery S)) =
        ∑ U ∈ S.powerset, ∑ R ∈ Finset.univ.powersetCard n,
          ENNReal.ofReal (blockMaskTransitionWeight δ n k S R U / (N.choose n : ℝ)) •
            (ambientConditionedGaussian N s U).map (ambientBlockQuery S) := by
      symm
      apply Finset.sum_subset hsub
      intro U _ hU
      have hn : ¬ U ⊆ S := fun h => hU (Finset.mem_powerset.mpr h)
      simp [blockMaskTransitionWeight, hn]
    rw [hext]
    have hsum (U : Finset (Fin N)) (hU : U ∈ S.powerset) :
        (∑ R ∈ Finset.univ.powersetCard n,
          ENNReal.ofReal (blockMaskTransitionWeight δ n k S R U / (N.choose n : ℝ)) •
            (ambientConditionedGaussian N s U).map (ambientBlockQuery S)) =
        ENNReal.ofReal (1 / (N.choose n : ℝ)) •
          (ENNReal.ofReal ((1 - δ) ^ U.card * δ ^ (S.card - U.card)) •
            (ambientConditionedGaussian N s U).map (ambientBlockQuery S)) := by
      rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg
        (fun R _ => div_nonneg (hnonneg R U) (by positivity)),
        ← Finset.sum_div, blockMaskTransitionWeight_mask_marginal hN hk δ S U hcard
          (Finset.mem_powerset.mp hU), smul_smul]
      congr 1
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (N.choose n : ℝ)), hcard]
      congr 1
      ring
    rw [Finset.sum_congr rfl hsum, ← Finset.smul_sum]
    rw [ambientBlockQuery_mask_mixture S hs]
  refine ⟨hfst, ?_⟩
  calc
    _ = ((ambientConsistencyQueryLaw N n k s).map Prod.swap).map Prod.fst := by
      rw [Measure.map_map measurable_fst measurable_swap]
      rfl
    _ = _ := by rw [ambientConsistencyQueryLaw_swap, hfst]

end UniqueGames.KhotMoshkovitz
