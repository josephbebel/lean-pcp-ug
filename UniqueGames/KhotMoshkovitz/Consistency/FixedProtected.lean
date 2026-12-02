import UniqueGames.KhotMoshkovitz.Consistency.MaskRecombination
import UniqueGames.KhotMoshkovitz.Consistency.Rejection

/-!
# Rejection with the first block and protected set fixed

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §6, Lemma 6.1.

With the first block `S` and the protected set `H` fixed, the mask and second-block averages of
the consistency test are rewritten by `ambientConsistency_fixedProtected_twoSum_law`, and the block
`S` (not the whole ambient space) is reindexed by `Fin n`, so that the two-block rejection bound
`twoBlock_consistent_realCode_rejection_bound` applies. The average over `S` and `H` is taken in
`UniqueGames.KhotMoshkovitz.Consistency.AmbientRejection`.
-/

open MeasureTheory ProbabilityTheory
namespace UniqueGames.KhotMoshkovitz

/-- There is a universal `C > 0` such that, for `2n ≤ N`, an `n`-block `S` with a nonempty protected
set `H ⊆ S`, a `±1` assignment `σ` on `S`, `±1` assignments `τ R` on the other blocks that agree
with `σ` on `S ∩ R`, and `0 < s ≤ 1`, the test conditional on `S` and `H` rejects with probability
at most `C δ √(δ n)`, where `δ = P(|g| ≤ s)` for `g ∼ N(0,1)`. -/
theorem ambientConsistency_fixedProtected_rejection_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n : ℕ), 2 * n ≤ N →
    ∀ (S H : Finset (Fin N)), S.card = n → H ⊆ S → H.Nonempty →
    ∀ (σ : Fin N → ℝ), (∀ i ∈ S, (σ i)^2 = 1) →
    ∀ (τ : Finset (Fin N) → Fin N → ℝ),
    (∀ R ∈ Finset.univ.powersetCard n, ∀ i ∈ R, (τ R i)^2 = 1) →
    (∀ R ∈ Finset.univ.powersetCard n, ∀ i ∈ S ∩ R, τ R i = σ i) →
    ∀ (s : ℝ), 0 < s → s ≤ 1 →
    let δ := (gaussianReal 0 1).real (Set.Icc (-s) s)
    (∑ U ∈ S.powerset, ∑ R ∈ ambientBlockChoices S (U ∪ H) n,
      ENNReal.ofReal (((1 - δ) ^ U.card * δ ^ (S.card - U.card)) /
        ((ambientBlockChoices S (U ∪ H) n).card : ℝ)) •
      (ambientConditionedGaussian N s U).map
        (fun z => (∑ i ∈ S, σ i * z i, ∑ i ∈ R, τ R i * z i))).real
          {p : ℝ × ℝ | interval p.1 ≠ interval p.2} ≤ C * δ * Real.sqrt (δ * n) := by
  classical
  obtain ⟨C, hC, hbound⟩ := twoBlock_consistent_realCode_rejection_bound
  refine ⟨C, hC, ?_⟩
  intro N n hN S H hS hHS hH σ hσ τ hτ hcons s hs hs1
  dsimp only
  rw [ambientConsistency_fixedProtected_twoSum_law hN S H hS hHS σ hσ τ hτ hcons hs]
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS)).symm
  let a : Fin n → ℝ := fun j => σ (e j).val
  let J : Finset (Fin n) := Finset.univ.filter (fun j => (e j).val ∈ H)
  have ha (j : Fin n) : (a j)^2 = 1 := hσ (e j).val (e j).property
  have hJ : J.Nonempty := by
    obtain ⟨i, hi⟩ := hH
    refine ⟨e.symm ⟨i, hHS hi⟩, ?_⟩
    simp [J, hi]
  have hb := hbound n a ha J hJ s hs hs1 (fun _ => a)
    (fun _ => measurable_const) (fun _ => ha) (fun _ _ _ => rfl)
  dsimp only at hb
  let ν := cond (gaussianReal 0 1) (Set.Icc (-s) s)
  have hsmall : gaussianReal 0 1 (Set.Icc (-s) s) ≠ 0 := by
    intro h
    have hv := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0) h
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hv
    linarith
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure hsmall
  let μ := (stdGaussianPi N).prod (Measure.pi (fun _ : Fin N => ν))
  let L : (Fin N → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun z j => z (e j).val
  have hLm : Measurable L := Measurable.of_eval (fun j => measurable_pi_apply (e j).val)
  have hcoord : iIndepFun (fun i (z : Fin N → ℝ × ℝ) => z i) (twoBlockSampleLaw N s) :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hLlaw : (twoBlockSampleLaw N s).map L = twoBlockSampleLaw n s := by
    have hp := hcoord.precomp (g := fun j : Fin n => (e j).val)
      (Subtype.val_injective.comp e.injective)
    rw [hp.map_fun_eq_pi_map (fun j => (measurable_pi_apply (e j).val).aemeasurable)]
    congr 1
    funext j
    exact (measurePreserving_eval (fun _ : Fin N => (gaussianReal 0 1).prod ν) (e j).val).map_eq
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)
  have hsplit : MeasurePreserving E (twoBlockSampleLaw N s) μ :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) (fun _ => gaussianReal 0 1) (fun _ => ν)
  have hinv : μ.map E.symm = twoBlockSampleLaw N s := by
    rw [← hsplit.map_eq, Measure.map_map E.symm.measurable E.measurable]
    simp
  let T := L ∘ E.symm
  have hTm : Measurable T := hLm.comp E.symm.measurable
  have hTlaw : μ.map T = twoBlockSampleLaw n s := by
    rw [← Measure.map_map hLm E.symm.measurable, hinv, hLlaw]
  let g : (Fin n → ℝ × ℝ) → ℝ × ℝ := fun z =>
    (∑ j, a j * (z j).1,
      ∑ j, a j * (if j ∈ J then (z j).1 else resampleInside (Set.Icc (-s) s) (z j)))
  have hrs : Measurable (resampleInside (Set.Icc (-s) s) : ℝ × ℝ → ℝ) :=
    Measurable.ite (measurableSet_Icc.preimage measurable_fst) measurable_snd measurable_fst
  have hgm : Measurable g := by
    apply Measurable.prodMk
    · exact Finset.measurable_sum _ (fun j _ =>
        (measurable_fst.comp (measurable_pi_apply j)).const_mul _)
    · apply Finset.measurable_sum
      intro j _
      apply Measurable.const_mul
      by_cases hj : j ∈ J
      · simp only [ite_eq_left hj]
        exact measurable_fst.comp (measurable_pi_apply j)
      · simp only [ite_eq_right hj]
        exact hrs.comp (measurable_pi_apply j)
  have hsum (f : Fin N → ℝ) : (∑ j : Fin n, f (e j).val) = ∑ i ∈ S, f i :=
    (e.sum_comp (fun i : S => f i.val)).trans
      (Finset.sum_subtype S (fun _ => Iff.rfl) f).symm
  have hGlaw : (twoBlockSampleLaw n s).map g = μ.map
      (fun p => (∑ i ∈ S, σ i * p.1 i,
        ∑ i ∈ S, σ i * (if i ∈ H then p.1 i
          else resampleInside (Set.Icc (-s) s) (p.1 i, p.2 i)))) := by
    rw [← hTlaw, Measure.map_map hgm hTm]
    congr 1
    funext p
    apply Prod.ext
    · exact hsum (fun i => σ i * p.1 i)
    · change (∑ j : Fin n, σ (e j).val *
        (if j ∈ J then p.1 (e j).val else
          resampleInside (Set.Icc (-s) s) (p.1 (e j).val, p.2 (e j).val))) = _
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hsum (fun i => σ i * (if i ∈ H then p.1 i else
        resampleInside (Set.Icc (-s) s) (p.1 i, p.2 i)))
  have hEvent : MeasurableSet {p : ℝ × ℝ | interval p.1 ≠ interval p.2} :=
    (measurableSet_eq_fun (measurable_interval.comp measurable_fst)
      (measurable_interval.comp measurable_snd)).compl
  rw [← hGlaw, map_measureReal_apply hgm hEvent]
  exact hb

end UniqueGames.KhotMoshkovitz
