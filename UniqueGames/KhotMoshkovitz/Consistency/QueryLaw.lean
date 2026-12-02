import UniqueGames.KhotMoshkovitz.Consistency.Sampling
import UniqueGames.KhotMoshkovitz.Consistency.BlockSampling

/-!
# The joint query law of the Section 6 consistency test

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §6 (the consistency test with parameter
`δ`).

For fixed blocks `S`, `R` of size `n` in `Fin N` and a fixed mask `U` of large coordinates, both
queries are read off one Gaussian vector on `Fin N` whose coordinates are conditioned to be large
on `U` and small elsewhere (`ambientConditionedGaussian`). Each query is the restriction of that
vector to its block, so shared coordinates agree and private coordinates are independent;
coordinates outside `S ∪ R` play no role. The joint law `ambientConsistencyQueryLaw` mixes these
over `S`, `R`, `U` with the weights of the paper's sequential choices
(`blockMaskTransitionWeight`).

This file proves that the joint law is invariant under swapping the two queries and is a
probability measure. The Gaussian marginal identity is in
`UniqueGames.KhotMoshkovitz.Consistency.QueryMarginals`, and the transfer of the coordinate
rejection estimate in `UniqueGames.KhotMoshkovitz.Consistency.AmbientRejection`.
-/

open MeasureTheory ProbabilityTheory

namespace UniqueGames.KhotMoshkovitz

noncomputable section

/-- The product of standard Gaussians on `Fin N` with coordinate `i` conditioned on
`[-s, s]ᶜ` for `i ∈ U` and on `[-s, s]` otherwise. -/
def ambientConditionedGaussian (N : ℕ) (s : ℝ) (U : Finset (Fin N)) :
    Measure (Fin N → ℝ) :=
  Measure.pi (fun i => cond (gaussianReal 0 1)
    (if i ∈ U then (Set.Icc (-s) s)ᶜ else Set.Icc (-s) s))

/-- The query to block `S`: the block label `S` together with `z` restricted to `S` (the other
coordinates set to zero). -/
def ambientBlockQuery {N : ℕ} (S : Finset (Fin N)) (z : Fin N → ℝ) :
    Finset (Fin N) × (Fin N → ℝ) :=
  (S, fun i => if i ∈ S then z i else 0)

/-- Restricting an ambient vector to a fixed tagged block is measurable. -/
theorem measurable_ambientBlockQuery {N : ℕ} (S : Finset (Fin N)) :
    Measurable (ambientBlockQuery S) := by
  apply measurable_const.prodMk
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ S
  · simp only [ite_eq_left hi]
    exact measurable_pi_apply i
  · simp only [ite_eq_right hi]
    exact measurable_const

/-- The joint law of the two queries of the consistency test: the sum over blocks `S`, `R` of
size `n` and masks `U` of the weight `blockMaskTransitionWeight δ n k S R U / (N choose n)`, with
`δ = γ([-s, s])`, times the law of `(ambientBlockQuery S z, ambientBlockQuery R z)` for `z`
distributed as `ambientConditionedGaussian N s U`. The protected set is `U` together with a
uniform `k`-subset of `S`; the paper takes `k = n / 2`. -/
def ambientConsistencyQueryLaw (N n k : ℕ) (s : ℝ) :
    Measure ((Finset (Fin N) × (Fin N → ℝ)) × (Finset (Fin N) × (Fin N → ℝ))) :=
  ∑ S ∈ Finset.univ.powersetCard n, ∑ R ∈ Finset.univ.powersetCard n,
    ∑ U ∈ Finset.univ.powerset,
      ENNReal.ofReal (blockMaskTransitionWeight
        ((gaussianReal 0 1).real (Set.Icc (-s) s)) n k S R U / (N.choose n : ℝ)) •
      (ambientConditionedGaussian N s U).map (fun z => (ambientBlockQuery S z, ambientBlockQuery R z))

/-- Swapping the two queries preserves the joint law. -/
theorem ambientConsistencyQueryLaw_swap (N n k : ℕ) (s : ℝ) :
    (ambientConsistencyQueryLaw N n k s).map Prod.swap = ambientConsistencyQueryLaw N n k s := by
  unfold ambientConsistencyQueryLaw
  have hR (S : Finset (Fin N)) : AEMeasurable Prod.swap
      (∑ R ∈ Finset.powersetCard n Finset.univ, ∑ U ∈ Finset.univ.powerset,
        ENNReal.ofReal
          (blockMaskTransitionWeight ((gaussianReal 0 1).real (Set.Icc (-s) s)) n k S R U /
            (N.choose n : ℝ)) •
          (ambientConditionedGaussian N s U).map
            (fun z => (ambientBlockQuery S z, ambientBlockQuery R z))) :=
    measurable_swap.aemeasurable
  have hU (S R : Finset (Fin N)) : AEMeasurable Prod.swap
      (∑ U ∈ Finset.univ.powerset,
        ENNReal.ofReal
          (blockMaskTransitionWeight ((gaussianReal 0 1).real (Set.Icc (-s) s)) n k S R U /
            (N.choose n : ℝ)) •
          (ambientConditionedGaussian N s U).map
            (fun z => (ambientBlockQuery S z, ambientBlockQuery R z))) :=
    measurable_swap.aemeasurable
  have hR_map (S : Finset (Fin N)) := Measure.map_finset_sum (hR S)
  have hU_map (S R : Finset (Fin N)) := Measure.map_finset_sum (hU S R)
  rw [Measure.map_finset_sum measurable_swap.aemeasurable]
  simp_rw [hR_map, hU_map, Measure.map_smul _ measurable_swap.aemeasurable]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro R hR
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro U _
  rw [Measure.map_map measurable_swap
    ((measurable_ambientBlockQuery S).prodMk (measurable_ambientBlockQuery R)),
    blockMaskTransitionWeight_comm _ n k S R U
      (Finset.mem_powersetCard.mp hS).2 (Finset.mem_powersetCard.mp hR).2]
  rfl

/-- For `s > 0` both conditioning sets have positive Gaussian mass, so
`ambientConditionedGaussian N s U` is a probability measure. -/
theorem ambientConditionedGaussian_isProbabilityMeasure (N : ℕ) {s : ℝ}
    (hs : 0 < s) (U : Finset (Fin N)) :
    IsProbabilityMeasure (ambientConditionedGaussian N s U) := by
  have hsmall : gaussianReal 0 1 (Set.Icc (-s) s) ≠ 0 := by
    intro h
    have hv := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0) h
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hv
    linarith
  have hlarge : gaussianReal 0 1 (Set.Icc (-s) s)ᶜ ≠ 0 := by
    intro h
    have hv := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0) h
    have hsub : Set.Ioc s (s + 1) ⊆ (Set.Icc (-s) s)ᶜ := by
      intro x hx
      exact fun hxi => (not_le_of_gt hx.1) hxi.2
    have hvol : volume (Set.Ioc s (s + 1)) ≤ volume (Set.Icc (-s) s)ᶜ := measure_mono hsub
    rw [hv, Real.volume_Ioc] at hvol
    norm_num at hvol
  have hpos (i : Fin N) : gaussianReal 0 1
      (if i ∈ U then (Set.Icc (-s) s)ᶜ else Set.Icc (-s) s) ≠ 0 := by
    split_ifs
    · exact hlarge
    · exact hsmall
  let (i : Fin N) := cond_isProbabilityMeasure (μ := gaussianReal 0 1) (hpos i)
  unfold ambientConditionedGaussian
  infer_instance

/-- For `2n ≤ N`, `k ≤ n` and `s > 0`, the joint query law is a probability measure. -/
theorem ambientConsistencyQueryLaw_isProbabilityMeasure {N n k : ℕ}
    (hN : 2 * n ≤ N) (hk : k ≤ n) {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (ambientConsistencyQueryLaw N n k s) := by
  classical
  let δ := (gaussianReal 0 1).real (Set.Icc (-s) s)
  let W : Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → ℝ :=
    fun S R U => blockMaskTransitionWeight δ n k S R U / (N.choose n : ℝ)
  have hδ : 0 ≤ δ := measureReal_nonneg
  have hδ1 : δ ≤ 1 := measureReal_le_one
  have hW (S : Finset (Fin N)) (hS : S ∈ Finset.univ.powersetCard n) (R U) :
      0 ≤ W S R U :=
    div_nonneg ((blockMaskTransitionWeight_probability hN hk δ hδ hδ1 S
      (Finset.mem_powersetCard.mp hS).2).1 R U) (by positivity)
  have hnorm (S : Finset (Fin N)) (hS : S ∈ Finset.univ.powersetCard n) :
      (∑ R ∈ Finset.univ.powersetCard n, ∑ U ∈ Finset.univ.powerset, W S R U) =
        1 / (N.choose n : ℝ) := by
    dsimp [W]
    simp_rw [← Finset.sum_div]
    rw [Finset.sum_comm]
    have hext :
        (∑ U ∈ Finset.univ.powerset, ∑ R ∈ Finset.univ.powersetCard n,
          blockMaskTransitionWeight δ n k S R U) =
        ∑ U ∈ S.powerset, ∑ R ∈ Finset.univ.powersetCard n,
          blockMaskTransitionWeight δ n k S R U := by
      symm
      apply Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ _))
      intro U _ hU
      have hUS : ¬ U ⊆ S := by
        intro h
        exact hU (Finset.mem_powerset.mpr h)
      simp [blockMaskTransitionWeight, hUS]
    rw [hext, (blockMaskTransitionWeight_probability hN hk δ hδ hδ1 S
      (Finset.mem_powersetCard.mp hS).2).2]
  let (U : Finset (Fin N)) := ambientConditionedGaussian_isProbabilityMeasure N hs U
  have hmap (S R U : Finset (Fin N)) :
      ((ambientConditionedGaussian N s U).map
        (fun z => (ambientBlockQuery S z, ambientBlockQuery R z))) Set.univ = 1 := by
    rw [Measure.map_apply ((measurable_ambientBlockQuery S).prodMk
      (measurable_ambientBlockQuery R)) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  constructor
  unfold ambientConsistencyQueryLaw
  simp only [Measure.finsetSum_apply, Measure.smul_apply, hmap, smul_eq_mul, mul_one]
  change (∑ S ∈ Finset.univ.powersetCard n, ∑ R ∈ Finset.univ.powersetCard n,
    ∑ U ∈ Finset.univ.powerset, ENNReal.ofReal (W S R U)) = 1
  calc
    _ = ∑ S ∈ Finset.univ.powersetCard n,
        ENNReal.ofReal (∑ R ∈ Finset.univ.powersetCard n, ∑ U ∈ Finset.univ.powerset,
          W S R U) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [ENNReal.ofReal_sum_of_nonneg (fun R _ =>
        Finset.sum_nonneg (fun U _ => hW S hS R U))]
      apply Finset.sum_congr rfl
      intro R _
      exact (ENNReal.ofReal_sum_of_nonneg (fun U _ => hW S hS R U)).symm
    _ = ∑ S ∈ Finset.univ.powersetCard n, ENNReal.ofReal (1 / (N.choose n : ℝ)) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [hnorm S hS]
    _ = ENNReal.ofReal (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
        1 / (N.choose n : ℝ)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun S _ => by positivity)).symm
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
      have hc : (N.choose n : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Nat.choose_pos (by omega : n ≤ N))
      rw [one_div, mul_inv_cancel₀ hc, ENNReal.ofReal_one]

end
end UniqueGames.KhotMoshkovitz
