import UniqueGames.KhotMoshkovitz.Consistency.Sampling
import UniqueGames.KhotMoshkovitz.RejectionEvent
/-!
# Sign normalization on the private coordinates in the Section 6 consistency test

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §6, Lemma 6.1.

The standard Gaussian conditioned on `[-s, s]` is symmetric. Consequently, multiplying the
independent replacement values by signs that depend on the original sample (but not on the
replacements) does not change the joint law of the coupling. Applied to the real-code queries
(`twoBlock_realCode_disagreement_eq_fixed_sign`), this shows that the second query's signs may
be replaced by the first query's signs `σ` without changing the rejection probability.
-/

open MeasureTheory ProbabilityTheory

namespace UniqueGames.KhotMoshkovitz

/-- Reflection `y ↦ -y` preserves the standard Gaussian conditioned on `[-s, s]`. -/
theorem cond_gaussianReal_Icc_map_neg (s : ℝ) :
    (cond (gaussianReal 0 1) (Set.Icc (-s) s)).map (fun y : ℝ => -y) =
      cond (gaussianReal 0 1) (Set.Icc (-s) s) := by
  have hpre : (fun y : ℝ => -y) ⁻¹' Set.Icc (-s) s = Set.Icc (-s) s := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [ProbabilityTheory.cond, Measure.map_smul]
  congr 1
  · have h := Measure.restrict_map (μ := gaussianReal 0 1) (s := Set.Icc (-s) s)
      (f := fun y : ℝ => -y) measurable_neg measurableSet_Icc
    rw [hpre, gaussianReal_map_neg, neg_zero] at h
    exact h.symm
  · exact measurable_neg.aemeasurable

/-- Multiplying each coordinate by a fixed sign `ε i = ±1` preserves the product of standard
Gaussians conditioned on `[-s, s]`. -/
theorem smallGaussianPi_map_sign (n : ℕ) (s : ℝ) (ε : Fin n → ℝ)
    (hε : ∀ i, (ε i) ^ 2 = 1) :
    (Measure.pi (fun _ : Fin n => cond (gaussianReal 0 1) (Set.Icc (-s) s))).map
      (fun y : Fin n → ℝ => fun i => ε i * y i) =
      Measure.pi (fun _ : Fin n => cond (gaussianReal 0 1) (Set.Icc (-s) s)) := by
  rw [Measure.pi_map_pi (f := fun i (y : ℝ) => ε i * y) (fun i => (measurable_const.mul measurable_id).aemeasurable)]
  congr 1
  funext i
  rcases (sq_eq_one_iff.mp (hε i)) with hi | hi
  · simp [hi]
  · simp only [hi, neg_one_mul]
    exact cond_gaussianReal_Icc_map_neg s

/-- Signs that depend on the first component: for any s-finite `μ` and measurable signs
`ε ω i = ±1`, the map `(ω, y) ↦ (ω, ε ω · y)` preserves `μ` times the product of conditioned
Gaussians. Here `ω` may carry data besides the first query. -/
theorem smallGaussianPi_map_dependent_sign {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (n : ℕ) (s : ℝ)
    (ε : Ω → Fin n → ℝ) (hεm : ∀ i, Measurable (fun ω => ε ω i))
    (hε : ∀ ω i, (ε ω i) ^ 2 = 1) :
    (μ.prod (Measure.pi (fun _ : Fin n => cond (gaussianReal 0 1) (Set.Icc (-s) s)))).map
      (fun p : Ω × (Fin n → ℝ) => (p.1, fun i => ε p.1 i * p.2 i)) =
      μ.prod (Measure.pi (fun _ : Fin n => cond (gaussianReal 0 1) (Set.Icc (-s) s))) := by
  have hm : Measurable (fun p : Ω × (Fin n → ℝ) => fun i => ε p.1 i * p.2 i) :=
    Measurable.of_eval (fun i =>
      ((hεm i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd))
  have hp := (MeasurePreserving.id μ).skew_product hm
    (Filter.Eventually.of_forall (fun ω => smallGaussianPi_map_sign n s (ε ω) (hε ω)))
  exact hp.map_eq

/-- On `twoBlockSampleLaw`, multiplying each replacement value `(z i).2` by a measurable sign
`ε x i = ±1` depending on the first query `x` preserves the law. -/
theorem twoBlockSampleLaw_map_dependent_sign (n : ℕ) (s : ℝ)
    (ε : (Fin n → ℝ) → Fin n → ℝ)
    (hεm : ∀ i, Measurable (fun x => ε x i)) (hε : ∀ x i, (ε x i) ^ 2 = 1) :
    (twoBlockSampleLaw n s).map
      (fun z : Fin n → ℝ × ℝ => fun i => ((z i).1, ε (twoBlockLeftQuery z) i * (z i).2)) =
      twoBlockSampleLaw n s := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  let J : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun p => (p.1, fun i => ε p.1 i * p.2 i)
  have hJ : Measurable J :=
    measurable_fst.prodMk (Measurable.of_eval (fun i =>
      ((hεm i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)))
  have hsplit : MeasurePreserving e (twoBlockSampleLaw n s)
      ((stdGaussianPi n).prod
        (Measure.pi (fun _ : Fin n => cond (gaussianReal 0 1) (Set.Icc (-s) s)))) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ : Fin n => gaussianReal 0 1)
      (fun _ : Fin n => cond (gaussianReal 0 1) (Set.Icc (-s) s))
  have hsign : ((stdGaussianPi n).prod
      (Measure.pi (fun _ : Fin n => cond (gaussianReal 0 1) (Set.Icc (-s) s)))).map J =
      (stdGaussianPi n).prod
        (Measure.pi (fun _ : Fin n => cond (gaussianReal 0 1) (Set.Icc (-s) s))) :=
    smallGaussianPi_map_dependent_sign (stdGaussianPi n) n s ε hεm hε
  calc
    _ = (((twoBlockSampleLaw n s).map e).map J).map e.symm := by
      rw [Measure.map_map e.symm.measurable hJ,
        Measure.map_map (e.symm.measurable.comp hJ) e.measurable]
      rfl
    _ = ((stdGaussianPi n).prod
        (Measure.pi (fun _ : Fin n => cond (gaussianReal 0 1) (Set.Icc (-s) s)))).map e.symm := by
      rw [hsplit.map_eq, hsign]
    _ = twoBlockSampleLaw n s := by
      rw [← hsplit.map_eq, Measure.map_map e.symm.measurable e.measurable]
      simp [e, Function.comp_def]

/-- If the second query's signs `τ x` are measurable, equal `±1`, and agree with `σ` on `H` and
on the coordinates with `|x i| > s`, then the probability that `realCode σ x` differs from
`realCode (τ x) y` equals the probability that `realCode σ x` differs from `realCode σ y`. -/
theorem twoBlock_realCode_disagreement_eq_fixed_sign (n : ℕ) (s : ℝ)
    (σ : Fin n → ℝ) (hσ : ∀ i, (σ i) ^ 2 = 1) (H : Finset (Fin n))
    (τ : (Fin n → ℝ) → Fin n → ℝ)
    (hτm : ∀ i, Measurable (fun x => τ x i)) (hτ : ∀ x i, (τ x i) ^ 2 = 1)
    (hcons : ∀ x i, i ∈ H ∨ x i ∉ Set.Icc (-s) s → τ x i = σ i) :
    (twoBlockSampleLaw n s).real
      {z | realCode σ (twoBlockLeftQuery z) ≠
        realCode (τ (twoBlockLeftQuery z)) (twoBlockRightQuery H s z)} =
    (twoBlockSampleLaw n s).real
      {z | realCode σ (twoBlockLeftQuery z) ≠ realCode σ (twoBlockRightQuery H s z)} := by
  classical
  let ε : (Fin n → ℝ) → Fin n → ℝ := fun x i => σ i * τ x i
  let T : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) :=
    fun z i => ((z i).1, ε (twoBlockLeftQuery z) i * (z i).2)
  have hLm : Measurable (twoBlockLeftQuery : (Fin n → ℝ × ℝ) → (Fin n → ℝ)) :=
    Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
  have hεm (i : Fin n) : Measurable (fun x => ε x i) := (hτm i).const_mul (σ i)
  have hε (x : Fin n → ℝ) (i : Fin n) : (ε x i) ^ 2 = 1 := by
    simp [ε, mul_pow, hσ i, hτ x i]
  have hTm : Measurable T := Measurable.of_eval (fun i =>
    (measurable_fst.comp (measurable_pi_apply i)).prodMk
      (((hεm i).comp hLm).mul (measurable_snd.comp (measurable_pi_apply i))))
  have hTlaw : (twoBlockSampleLaw n s).map T = twoBlockSampleLaw n s :=
    twoBlockSampleLaw_map_dependent_sign n s ε hεm hε
  have hleft (z : Fin n → ℝ × ℝ) : twoBlockLeftQuery (T z) = twoBlockLeftQuery z := rfl
  have hright (z : Fin n → ℝ × ℝ) :
      realCode σ (twoBlockRightQuery H s (T z)) =
        realCode (τ (twoBlockLeftQuery z)) (twoBlockRightQuery H s z) := by
    unfold realCode
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ H
    · have hc := hcons (twoBlockLeftQuery z) i (Or.inl hi)
      rw [hc]
      simp [twoBlockRightQuery, T, hi]
    · by_cases hx : (z i).1 ∈ Set.Icc (-s) s
      · simp only [twoBlockRightQuery, ite_eq_right hi, T, ε, resampleInside, ite_eq_left hx]
        calc
          σ i * (σ i * τ (twoBlockLeftQuery z) i * (z i).2) =
              (σ i) ^ 2 * (τ (twoBlockLeftQuery z) i * (z i).2) := by ring
          _ = _ := by rw [hσ i, one_mul]
      · have hc := hcons (twoBlockLeftQuery z) i (Or.inr hx)
        rw [hc]
        simp [twoBlockRightQuery, T, resampleInside, hi, hx]
  have hRm : Measurable (twoBlockRightQuery H s : (Fin n → ℝ × ℝ) → (Fin n → ℝ)) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ H
    · simp only [twoBlockRightQuery, ite_eq_left hi]
      exact measurable_fst.comp (measurable_pi_apply i)
    · simp only [twoBlockRightQuery, ite_eq_right hi]
      have hrs : Measurable (resampleInside (Set.Icc (-s) s) : ℝ × ℝ → ℝ) :=
        Measurable.ite (measurableSet_Icc.preimage measurable_fst)
          measurable_snd measurable_fst
      exact hrs.comp (measurable_pi_apply i)
  have hE : MeasurableSet {z | realCode σ (twoBlockLeftQuery z) ≠
      realCode σ (twoBlockRightQuery H s z)} :=
    (measurableSet_eq_fun ((measurable_realCode σ).comp hLm)
      ((measurable_realCode σ).comp hRm)).compl
  have hpre : T ⁻¹' {z | realCode σ (twoBlockLeftQuery z) ≠
      realCode σ (twoBlockRightQuery H s z)} =
      {z | realCode σ (twoBlockLeftQuery z) ≠
        realCode (τ (twoBlockLeftQuery z)) (twoBlockRightQuery H s z)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hleft, hright]
  have hmap := map_measureReal_apply (μ := twoBlockSampleLaw n s) hTm hE
  rw [hTlaw, hpre] at hmap
  exact hmap.symm

end UniqueGames.KhotMoshkovitz
