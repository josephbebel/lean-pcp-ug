import UniqueGames.KhotMoshkovitz.Consistency.FixedProtected

/-!
# Lemma 6.1: the consistency rejection estimate

Source: Khot–Moshkovitz, *Candidate Hard Unique Game*, §6 (the consistency test and
Lemma 6.1).

The query law of the two-block consistency test, `ambientConsistencyQueryLaw`, is the uniform
mixture, over the first block `S` and the protected set `H ⊆ S`, of the laws
`ambientFixedProtectedSumLaw` of the two sums read by the test
(`ambientConsistencyQueryLaw_twoSum_average`). The rejection bound for those fixed-`S`, fixed-`H`
laws therefore applies to the whole test, with one universal constant, giving `lemma_6_1`.

The result concerns consistent deterministic codeword families. The Lasserre local-distribution
construction of Sections 7–9 is not covered.
-/

open MeasureTheory ProbabilityTheory
namespace UniqueGames.KhotMoshkovitz
noncomputable section

/-- The linear sum encoded by a block's real codeword at a tagged query. -/
def ambientAssignmentSum {N : ℕ} (σ : Finset (Fin N) → Fin N → ℝ)
    (q : Finset (Fin N) × (Fin N → ℝ)) : ℝ :=
  ∑ i ∈ q.1, σ q.1 i * q.2 i

/-- `ambientAssignmentSum σ` is measurable as a function of the query (block label and point). -/
theorem measurable_ambientAssignmentSum {N : ℕ} (σ : Finset (Fin N) → Fin N → ℝ) :
    Measurable (ambientAssignmentSum σ) := by
  classical
  have heq : ambientAssignmentSum σ = fun q =>
      ∑ i : Fin N, if i ∈ q.1 then σ q.1 i * q.2 i else 0 := by
    funext q
    simp [ambientAssignmentSum, Finset.sum_ite_mem]
  rw [heq]
  apply Finset.measurable_sum
  intro i _
  apply Measurable.ite
  · exact measurableSet_setOfPred.mpr ((measurable_finset_iff.mp measurable_fst) i)
  · exact ((measurable_of_countable (fun S : Finset (Fin N) => σ S i)).comp measurable_fst).mul
      ((measurable_pi_apply i).comp measurable_snd)
  · exact measurable_const

/-- The law of the pair of sums read by the test (the first block `S` and a second block `R`),
conditional on the first block `S` and the protected set `H`; this is the measure bounded in
`ambientConsistency_fixedProtected_rejection_bound`. -/
def ambientFixedProtectedSumLaw {N : ℕ} (n : ℕ) (S H : Finset (Fin N))
    (σ : Finset (Fin N) → Fin N → ℝ) (s : ℝ) : Measure (ℝ × ℝ) :=
  ∑ U ∈ S.powerset, ∑ R ∈ ambientBlockChoices S (U ∪ H) n,
    ENNReal.ofReal (((1 - (gaussianReal 0 1).real (Set.Icc (-s) s)) ^ U.card *
      ((gaussianReal 0 1).real (Set.Icc (-s) s)) ^ (S.card - U.card)) /
        ((ambientBlockChoices S (U ∪ H) n).card : ℝ)) •
    (ambientConditionedGaussian N s U).map
      (fun z => (∑ i ∈ S, σ S i * z i, ∑ i ∈ R, σ R i * z i))

/-- The image of the test's query law under the two sums is the uniform mixture, over blocks `S` of
size `n` and protected sets `H ⊆ S` of size `k`, of the laws `ambientFixedProtectedSumLaw n S H σ s`.
This holds for every `σ`. -/
theorem ambientConsistencyQueryLaw_twoSum_average (N n k : ℕ) (s : ℝ)
    (σ : Finset (Fin N) → Fin N → ℝ) :
    (ambientConsistencyQueryLaw N n k s).map
      (fun p => (ambientAssignmentSum σ p.1, ambientAssignmentSum σ p.2)) =
      ENNReal.ofReal (1 / (N.choose n : ℝ)) •
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
          ENNReal.ofReal (1 / (n.choose k : ℝ)) •
            ∑ H ∈ S.powersetCard k, ambientFixedProtectedSumLaw n S H σ s := by
  classical
  let B := (Finset.univ : Finset (Fin N)).powersetCard n
  let δ := (gaussianReal 0 1).real (Set.Icc (-s) s)
  let c := ENNReal.ofReal (1 / (N.choose n : ℝ))
  let d := ENNReal.ofReal (1 / (n.choose k : ℝ))
  let M (S R U : Finset (Fin N)) := (ambientConditionedGaussian N s U).map
    (fun z => (∑ i ∈ S, σ S i * z i, ∑ i ∈ R, σ R i * z i))
  have hδ : 0 ≤ δ := measureReal_nonneg
  have hδ1 : δ ≤ 1 := measureReal_le_one
  have hA := measurable_ambientAssignmentSum σ
  have hpair : Measurable (fun p :
      (Finset (Fin N) × (Fin N → ℝ)) × (Finset (Fin N) × (Fin N → ℝ)) =>
        (ambientAssignmentSum σ p.1, ambientAssignmentSum σ p.2)) :=
    (hA.comp measurable_fst).prodMk (hA.comp measurable_snd)
  have hmap (S R U : Finset (Fin N)) :
      ((ambientConditionedGaussian N s U).map
        (fun z => (ambientBlockQuery S z, ambientBlockQuery R z))).map
          (fun p => (ambientAssignmentSum σ p.1, ambientAssignmentSum σ p.2)) = M S R U := by
    rw [Measure.map_map hpair
      ((measurable_ambientBlockQuery S).prodMk (measurable_ambientBlockQuery R))]
    congr 1
    funext z
    apply Prod.ext
    · simp [ambientAssignmentSum, ambientBlockQuery]
    · simp [ambientAssignmentSum, ambientBlockQuery]
  unfold ambientConsistencyQueryLaw
  simp_rw [Measure.map_finset_sum hpair.aemeasurable]
  have hmapSmul (S R U : Finset (Fin N)) :
      Measure.map
        (fun p => (ambientAssignmentSum σ p.1, ambientAssignmentSum σ p.2))
        (ENNReal.ofReal
          (blockMaskTransitionWeight
            ((gaussianReal 0 1).real (Set.Icc (-s) s)) n k S R U /
            (N.choose n : ℝ)) •
          Measure.map
            (fun z => (ambientBlockQuery S z, ambientBlockQuery R z))
            (ambientConditionedGaussian N s U)) =
      ENNReal.ofReal
          (blockMaskTransitionWeight
            ((gaussianReal 0 1).real (Set.Icc (-s) s)) n k S R U /
            (N.choose n : ℝ)) •
          M S R U := by
    calc
      Measure.map
          (fun p => (ambientAssignmentSum σ p.1, ambientAssignmentSum σ p.2))
          (ENNReal.ofReal
            (blockMaskTransitionWeight
              ((gaussianReal 0 1).real (Set.Icc (-s) s)) n k S R U /
              (N.choose n : ℝ)) •
            Measure.map
              (fun z => (ambientBlockQuery S z, ambientBlockQuery R z))
              (ambientConditionedGaussian N s U)) =
        ENNReal.ofReal
            (blockMaskTransitionWeight
              ((gaussianReal 0 1).real (Set.Icc (-s) s)) n k S R U /
              (N.choose n : ℝ)) •
          Measure.map
            (fun p => (ambientAssignmentSum σ p.1, ambientAssignmentSum σ p.2))
            (Measure.map
              (fun z => (ambientBlockQuery S z, ambientBlockQuery R z))
              (ambientConditionedGaussian N s U)) := by
          exact Measure.map_smul _ hpair.aemeasurable
      _ = ENNReal.ofReal
            (blockMaskTransitionWeight
              ((gaussianReal 0 1).real (Set.Icc (-s) s)) n k S R U /
              (N.choose n : ℝ)) •
          M S R U := by rw [hmap S R U]
  simp_rw [hmapSmul]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hcard := (Finset.mem_powersetCard.mp hS).2
  rw [Finset.sum_comm]
  have hext :
      (∑ U ∈ (Finset.univ : Finset (Fin N)).powerset, ∑ R ∈ B,
        ENNReal.ofReal (blockMaskTransitionWeight δ n k S R U / (N.choose n : ℝ)) • M S R U) =
      ∑ U ∈ S.powerset, ∑ R ∈ B,
        ENNReal.ofReal (blockMaskTransitionWeight δ n k S R U / (N.choose n : ℝ)) • M S R U := by
    symm
    apply Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ S))
    intro U _ hU
    have hn : ¬ U ⊆ S := fun h => hU (Finset.mem_powerset.mpr h)
    simp [blockMaskTransitionWeight, hn]
  rw [hext]
  have hterm (U : Finset (Fin N)) (hU : U ∈ S.powerset) (R : Finset (Fin N)) :
      ENNReal.ofReal (blockMaskTransitionWeight δ n k S R U / (N.choose n : ℝ)) • M S R U =
        c • (d • (∑ H ∈ S.powersetCard k, if R ∈ ambientBlockChoices S (U ∪ H) n then
          ENNReal.ofReal (((1 - δ)^U.card * δ^(S.card - U.card)) /
            ((ambientBlockChoices S (U ∪ H) n).card : ℝ)) • M S R U else 0)) := by
    let b := (1 - δ)^U.card * δ^(S.card - U.card)
    have hb : 0 ≤ b := mul_nonneg (pow_nonneg (sub_nonneg.mpr hδ1) _) (pow_nonneg hδ _)
    have hbdef : (1 - δ)^U.card * δ^(n - U.card) = b := by simp [b, hcard]
    have hsum :
        (∑ H ∈ S.powersetCard k, if R ∈ ambientBlockChoices S (U ∪ H) n then
          b / ((ambientBlockChoices S (U ∪ H) n).card : ℝ) else 0) =
        b * (∑ H ∈ S.powersetCard k, if R ∈ ambientBlockChoices S (U ∪ H) n then
          ((ambientBlockChoices S (U ∪ H) n).card : ℝ)⁻¹ else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro H _
      by_cases hr : R ∈ ambientBlockChoices S (U ∪ H) n <;> simp [hr, div_eq_mul_inv]
    have hc :
        blockMaskTransitionWeight δ n k S R U / (N.choose n : ℝ) =
          (1 / (N.choose n : ℝ)) * ((1 / (n.choose k : ℝ)) *
            ∑ H ∈ S.powersetCard k, if R ∈ ambientBlockChoices S (U ∪ H) n then
              b / ((ambientBlockChoices S (U ∪ H) n).card : ℝ) else 0) := by
      rw [blockMaskTransitionWeight, ite_eq_left (Finset.mem_powerset.mp hU), hbdef, hsum]
      ring
    have hnonneg (H : Finset (Fin N)) :
        0 ≤ if R ∈ ambientBlockChoices S (U ∪ H) n then
          b / ((ambientBlockChoices S (U ∪ H) n).card : ℝ) else 0 := by
      split_ifs
      · exact div_nonneg hb (Nat.cast_nonneg _)
      · rfl
    rw [hc, ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (N.choose n : ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (n.choose k : ℝ)),
      ENNReal.ofReal_sum_of_nonneg (fun H _ => hnonneg H), mul_smul, mul_smul,
      Finset.sum_smul]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro H _
    by_cases hr : R ∈ ambientBlockChoices S (U ∪ H) n <;> simp [hr, b]
  have hterms :
      (∑ U ∈ S.powerset, ∑ R ∈ B,
        ENNReal.ofReal (blockMaskTransitionWeight δ n k S R U / (N.choose n : ℝ)) • M S R U) =
      ∑ U ∈ S.powerset, ∑ R ∈ B,
        c • (d • (∑ H ∈ S.powersetCard k, if R ∈ ambientBlockChoices S (U ∪ H) n then
          ENNReal.ofReal (((1 - δ)^U.card * δ^(S.card - U.card)) /
            ((ambientBlockChoices S (U ∪ H) n).card : ℝ)) • M S R U else 0)) := by
    apply Finset.sum_congr rfl
    intro U hU
    apply Finset.sum_congr rfl
    intro R _
    exact hterm U hU R
  rw [hterms]
  simp_rw [← Finset.smul_sum]
  congr 1
  congr 1
  have hswap (U : Finset (Fin N)) :
      (∑ R ∈ B, ∑ H ∈ S.powersetCard k, if R ∈ ambientBlockChoices S (U ∪ H) n then
        ENNReal.ofReal (((1 - δ)^U.card * δ^(S.card - U.card)) /
          ((ambientBlockChoices S (U ∪ H) n).card : ℝ)) • M S R U else 0) =
      ∑ H ∈ S.powersetCard k, ∑ R ∈ B, if R ∈ ambientBlockChoices S (U ∪ H) n then
        ENNReal.ofReal (((1 - δ)^U.card * δ^(S.card - U.card)) /
          ((ambientBlockChoices S (U ∪ H) n).card : ℝ)) • M S R U else 0 :=
    Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  unfold ambientFixedProtectedSumLaw
  apply Finset.sum_congr rfl
  intro U _
  rw [Finset.sum_ite_mem]
  have hsub : ambientBlockChoices S (U ∪ H) n ⊆ B := Finset.filter_subset _ _
  rw [Finset.inter_eq_right.mpr hsub]

/-- Lemma 6.1 of the paper for the two-block consistency test. There is a universal `C > 0` such
that, for `2 ≤ n`, `2n ≤ N`, `0 < s ≤ 1` and assignments `σ` that are `±1` on their blocks and
agree on the intersection of any two blocks, the test with protected sets of size `n / 2` rejects
with probability at most `C δ √(δ n)`, where `δ = P(|g| ≤ s)` for `g ∼ N(0,1)`. -/
theorem lemma_6_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n : ℕ), 2 ≤ n → 2 * n ≤ N →
    ∀ (σ : Finset (Fin N) → Fin N → ℝ),
    (∀ S ∈ Finset.univ.powersetCard n, ∀ i ∈ S, (σ S i)^2 = 1) →
    (∀ S ∈ Finset.univ.powersetCard n, ∀ R ∈ Finset.univ.powersetCard n,
      ∀ i ∈ S ∩ R, σ R i = σ S i) →
    ∀ (s : ℝ), 0 < s → s ≤ 1 →
    let δ := (gaussianReal 0 1).real (Set.Icc (-s) s)
    (ambientConsistencyQueryLaw N n (n / 2) s).real
      {p | interval (ambientAssignmentSum σ p.1) ≠
        interval (ambientAssignmentSum σ p.2)} ≤ C * δ * Real.sqrt (δ * n) := by
  classical
  obtain ⟨C, hC, hfixed⟩ := ambientConsistency_fixedProtected_rejection_bound
  refine ⟨C, hC, ?_⟩
  intro N n hn hN σ hσ hcons s hs hs1
  dsimp only
  let δ := (gaussianReal 0 1).real (Set.Icc (-s) s)
  let D := C * δ * Real.sqrt (δ * n)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hC.le measureReal_nonneg) (Real.sqrt_nonneg _)
  let B := (Finset.univ : Finset (Fin N)).powersetCard n
  let J : Set (ℝ × ℝ) := {p | interval p.1 ≠ interval p.2}
  have hJ : MeasurableSet J := (measurableSet_eq_fun
    (measurable_interval.comp measurable_fst) (measurable_interval.comp measurable_snd)).compl
  let F := ambientFixedProtectedSumLaw (N := N) n
  let (U : Finset (Fin N)) := ambientConditionedGaussian_isProbabilityMeasure N hs U
  let (S H : Finset (Fin N)) : IsFiniteMeasure (F S H σ s) := by
    constructor
    simp only [F, ambientFixedProtectedSumLaw, Measure.finsetSum_apply,
      Measure.smul_apply, smul_eq_mul]
    apply ENNReal.sum_lt_top.mpr
    intro U _
    apply ENNReal.sum_lt_top.mpr
    intro R _
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact measure_lt_top _ _
  have hinner (S : Finset (Fin N)) (hS : S ∈ B) (H : Finset (Fin N))
      (hH : H ∈ S.powersetCard (n / 2)) :
      F S H σ s J ≤ ENNReal.ofReal D := by
    have hScard := (Finset.mem_powersetCard.mp hS).2
    have hHdata := Finset.mem_powersetCard.mp hH
    have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
    have hb := hfixed N n hN S H hScard hHdata.1 hHne (σ S) (hσ S hS)
      σ hσ (hcons S hS) s hs hs1
    change (F S H σ s).real J ≤ D at hb
    rw [← ofReal_measureReal (μ := F S H σ s) (s := J)]
    exact ENNReal.ofReal_le_ofReal hb
  have hcn : 0 < N.choose n := Nat.choose_pos (by omega)
  have hck : 0 < n.choose (n / 2) := Nat.choose_pos (Nat.div_le_self _ _)
  have hcN : (N.choose n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hcn
  have hcnk : (n.choose (n / 2) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hck
  have hscalar (m : ℕ) (hm : (m : ℝ) ≠ 0) :
      ENNReal.ofReal (1 / (m : ℝ)) * (m : ENNReal) = 1 := by
    have hnat : ENNReal.ofReal (m : ℝ) = (m : ENNReal) := by simp
    rw [← hnat, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (m : ℝ))]
    simp [hm]
  have haverage :
      (ENNReal.ofReal (1 / (N.choose n : ℝ)) •
        ∑ S ∈ B, ENNReal.ofReal (1 / (n.choose (n / 2) : ℝ)) •
          ∑ H ∈ S.powersetCard (n / 2), F S H σ s) J ≤ ENNReal.ofReal D := by
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    calc
      _ ≤ ENNReal.ofReal (1 / (N.choose n : ℝ)) *
          ∑ S ∈ B, ENNReal.ofReal (1 / (n.choose (n / 2) : ℝ)) *
            ∑ H ∈ S.powersetCard (n / 2), ENNReal.ofReal D := by
        gcongr with S hS H hH
        exact hinner S hS H hH
      _ = ENNReal.ofReal D := by
        have hrow (S : Finset (Fin N)) (hS : S ∈ B) :
            ENNReal.ofReal (1 / (n.choose (n / 2) : ℝ)) *
              (∑ H ∈ S.powersetCard (n / 2), ENNReal.ofReal D) = ENNReal.ofReal D := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
            (Finset.mem_powersetCard.mp hS).2, ← mul_assoc, hscalar _ hcnk, one_mul]
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
        have hBcard : B.card = N.choose n := by simp [B]
        rw [hBcard, ← mul_assoc, hscalar _ hcN, one_mul]
  have hA := measurable_ambientAssignmentSum σ
  have hpair : Measurable (fun p :
      (Finset (Fin N) × (Fin N → ℝ)) × (Finset (Fin N) × (Fin N → ℝ)) =>
        (ambientAssignmentSum σ p.1, ambientAssignmentSum σ p.2)) :=
    (hA.comp measurable_fst).prodMk (hA.comp measurable_snd)
  have hmap := ambientConsistencyQueryLaw_twoSum_average N n (n / 2) s σ
  have hENN : (ambientConsistencyQueryLaw N n (n / 2) s)
      {p | interval (ambientAssignmentSum σ p.1) ≠ interval (ambientAssignmentSum σ p.2)} ≤
        ENNReal.ofReal D := by
    change (ambientConsistencyQueryLaw N n (n / 2) s)
      ((fun p => (ambientAssignmentSum σ p.1, ambientAssignmentSum σ p.2)) ⁻¹' J) ≤ _
    rw [← Measure.map_apply hpair hJ, hmap]
    exact haverage
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  rw [ENNReal.toReal_ofReal hD] at ht
  exact ht

end
end UniqueGames.KhotMoshkovitz
