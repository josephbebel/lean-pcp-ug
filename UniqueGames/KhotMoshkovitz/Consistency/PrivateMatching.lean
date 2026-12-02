import UniqueGames.KhotMoshkovitz.Consistency.QueryLaw
import UniqueGames.KhotMoshkovitz.Consistency.Symmetry
import Mathlib.Probability.Independence.Basic

/-!
# Matching the private coordinates in Section 6

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §6, Lemma 6.1.

The two blocks `S` and `R` of the consistency test share the coordinates `S ∩ R`; the
coordinates in `S \ R` and `R \ S` are private to one block. Under the Gaussian law conditioned
on the large-coordinate mask `U ⊆ S` (`ambientConditionedGaussian`), the coordinates of `R \ S`
are small Gaussians independent of the first block. Matching `R \ S` with `S \ R` by a bijection
and absorbing the signs shows that the pair of signed sums over `S` and over `R` has the law of
the first-block sum together with a sum in which the private coordinates of `S` are replaced by
independent small Gaussians (`ambientConditionedGaussian_twoSum_law`).
-/

open MeasureTheory ProbabilityTheory
namespace UniqueGames.KhotMoshkovitz

/-- Given a bijection `e : S \ R ≃ R \ S` and signs `σ, τ = ±1`, the first-block vector `z|_S`
and the matched, sign-corrected right-private coordinates `σ i τ (e i) z (e i)` are independent,
and the latter are independent standard Gaussians conditioned on `[-s, s]`. -/
theorem ambientConditionedGaussian_private_matching {N : ℕ}
    (S R U : Finset (Fin N)) (hUS : U ⊆ S) {s : ℝ} (hs : 0 < s)
    (e : ↥(S \ R) ≃ ↥(R \ S)) (σ τ : Fin N → ℝ)
    (hσ : ∀ i ∈ S \ R, (σ i)^2 = 1)
    (hτ : ∀ i ∈ R \ S, (τ i)^2 = 1) :
    (ambientConditionedGaussian N s U).map
      (fun z => ((fun i : S => z i), fun i : ↥(S \ R) =>
        σ i.val * τ (e i).val * z (e i).val)) =
      ((ambientConditionedGaussian N s U).map (fun z (i : S) => z i)).prod
        (Measure.pi (fun _ : ↥(S \ R) => cond (gaussianReal 0 1) (Set.Icc (-s) s))) := by
  classical
  let μi : Fin N → Measure ℝ := fun i => cond (gaussianReal 0 1)
    (if i ∈ U then (Set.Icc (-s) s)ᶜ else Set.Icc (-s) s)
  let μ := ambientConditionedGaussian N s U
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
  let (i : Fin N) : IsProbabilityMeasure (μi i) :=
    cond_isProbabilityMeasure (μ := gaussianReal 0 1) (by
      dsimp
      split_ifs
      · exact hlarge
      · exact hsmall)
  have hcoord : iIndepFun (fun i (z : Fin N → ℝ) => z i) μ :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  let : IsProbabilityMeasure μ := hcoord.isProbabilityMeasure
  let Q : (Fin N → ℝ) → (↥(S \ R) → ℝ) := fun z i =>
    σ i.val * τ (e i).val * z (e i).val
  have hQ : Measurable Q := Measurable.of_eval (fun i =>
    (measurable_pi_apply (e i).val).const_mul _)
  have hfirst : Measurable (fun z : Fin N → ℝ => fun i : S => z i) :=
    Measurable.of_eval (fun i => measurable_pi_apply i.val)
  have hi : IndepFun (fun z : Fin N → ℝ => fun i : S => z i) Q μ := by
    have hdisj : Disjoint S (R \ S) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.mem_sdiff.mp hj).2 hi
    have h := (hcoord.indepFun_finset S (R \ S) hdisj
      (fun i => measurable_pi_apply i)).comp measurable_id
      (Measurable.of_eval (fun i : ↥(S \ R) =>
        (measurable_pi_apply (e i)).const_mul (σ i.val * τ (e i).val)))
    exact h
  have hQlaw : μ.map Q =
      Measure.pi (fun _ : ↥(S \ R) => cond (gaussianReal 0 1) (Set.Icc (-s) s)) := by
    have hpre := hcoord.precomp (g := fun i : ↥(S \ R) => (e i).val)
      (Subtype.val_injective.comp e.injective)
    have hsign := hpre.comp (fun i => fun x : ℝ => σ i.val * τ (e i).val * x)
      (fun _ => measurable_const.mul measurable_id)
    rw [hsign.map_fun_eq_pi_map (fun i => (measurable_pi_apply (e i).val).const_mul _ |>.aemeasurable)]
    congr 1
    funext i
    have heU : (e i).val ∉ U := fun h => (Finset.mem_sdiff.mp (e i).property).2 (hUS h)
    have heval : μ.map (fun z => z (e i).val) = cond (gaussianReal 0 1) (Set.Icc (-s) s) := by
      exact (measurePreserving_eval μi (e i).val).map_eq.trans (by simp [μi, heU])
    have hmap : μ.map (fun z => σ i.val * τ (e i).val * z (e i).val) =
        (μ.map (fun z => z (e i).val)).map (fun x : ℝ => σ i.val * τ (e i).val * x) := by
      exact (Measure.map_map ((measurable_id : Measurable (fun x : ℝ => x)).const_mul _)
        (measurable_pi_apply (e i).val)).symm
    rw [hmap, heval]
    have hsquare : (σ i.val * τ (e i).val)^2 = 1 := by
      rw [mul_pow, hσ i.val i.property, hτ (e i).val (e i).property, one_mul]
    rcases sq_eq_one_iff.mp hsquare with h | h
    · simp [h]
    · simp only [h, neg_one_mul]
      exact cond_gaussianReal_Icc_map_neg s
  rw [hi.map_prod_eq_prod_map_map hfirst.aemeasurable hQ.aemeasurable, hQlaw]

/-- For signs `σ` on `S` and `τ` on `R` that agree on `S ∩ R`, with `|S| = |R|` and `U ⊆ S`, the
pair `(∑_{i ∈ S} σ i z i, ∑_{i ∈ R} τ i z i)` has the law of
`(∑_{i ∈ S} σ i z i, ∑_{i ∈ S} σ i w i)`, where `w i = z i` for `i ∈ R` and `w i` is an independent
small Gaussian for `i ∈ S \ R`. The coordinates of `R \ S` and their signs no longer appear. -/
theorem ambientConditionedGaussian_twoSum_law {N : ℕ}
    (S R U : Finset (Fin N)) (hUS : U ⊆ S) (hcard : S.card = R.card)
    {s : ℝ} (hs : 0 < s) (σ τ : Fin N → ℝ)
    (hσ : ∀ i ∈ S, (σ i)^2 = 1) (hτ : ∀ i ∈ R, (τ i)^2 = 1)
    (hcons : ∀ i ∈ S ∩ R, τ i = σ i) :
    (ambientConditionedGaussian N s U).map
      (fun z => (∑ i ∈ S, σ i * z i, ∑ i ∈ R, τ i * z i)) =
      ((ambientConditionedGaussian N s U).prod
        (Measure.pi (fun _ : Fin N => cond (gaussianReal 0 1) (Set.Icc (-s) s)))).map
          (fun p => (∑ i ∈ S, σ i * p.1 i,
            ∑ i ∈ S, σ i * (if i ∈ R then p.1 i else p.2 i))) := by
  classical
  let e : ↥(S \ R) ≃ ↥(R \ S) := Finset.equivOfCardEq (Finset.card_sdiff_comm hcard)
  let F : (S → ℝ) × (↥(S \ R) → ℝ) → ℝ × ℝ := fun p =>
    (∑ i : S, σ i.val * p.1 i,
      (∑ i : S, if i.val ∈ R then σ i.val * p.1 i else 0) +
        ∑ i : ↥(S \ R), σ i.val * p.2 i)
  have hF : Measurable F := by
    apply Measurable.prodMk
    · exact Finset.measurable_sum _ (fun i _ =>
        ((measurable_pi_apply i).comp measurable_fst).const_mul _)
    · apply Measurable.add
      · apply Finset.measurable_sum
        intro i _
        by_cases hi : i.val ∈ R
        · simp only [ite_eq_left hi]
          exact ((measurable_pi_apply i).comp measurable_fst).const_mul _
        · simp only [ite_eq_right hi]
          exact measurable_const
      · exact Finset.measurable_sum _ (fun i _ =>
          ((measurable_pi_apply i).comp measurable_snd).const_mul _)
  have hmap := congrArg (fun μ => μ.map F)
    (ambientConditionedGaussian_private_matching S R U hUS hs e σ τ
      (fun i hi => hσ i (Finset.mem_sdiff.mp hi).1)
      (fun i hi => hτ i (Finset.mem_sdiff.mp hi).1))
  have hjoint : Measurable (fun z : Fin N → ℝ =>
      ((fun i : S => z i), fun i : ↥(S \ R) =>
        σ i.val * τ (e i).val * z (e i).val)) :=
    (Measurable.of_eval (fun i => measurable_pi_apply i.val)).prodMk
      (Measurable.of_eval (fun i => (measurable_pi_apply (e i).val).const_mul _))
  rw [Measure.map_map hF hjoint] at hmap
  have hfirst (z : Fin N → ℝ) :
      (∑ i : S, σ i.val * z i.val) = ∑ i ∈ S, σ i * z i :=
    (Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => σ i * z i)).symm
  have hprivate (z : Fin N → ℝ) :
      (∑ i : ↥(S \ R), σ i.val * (σ i.val * τ (e i).val * z (e i).val)) =
        ∑ i ∈ R \ S, τ i * z i := by
    calc
      _ = ∑ i : ↥(S \ R), τ (e i).val * z (e i).val := by
        apply Finset.sum_congr rfl
        intro i _
        have hi := hσ i.val (Finset.mem_sdiff.mp i.property).1
        calc
          _ = (σ i.val)^2 * (τ (e i).val * z (e i).val) := by ring
          _ = _ := by rw [hi, one_mul]
      _ = ∑ i : ↥(R \ S), τ i.val * z i.val := e.sum_comp (fun i : ↥(R \ S) => τ i.val * z i.val)
      _ = _ := (Finset.sum_subtype (R \ S) (fun _ => Iff.rfl)
        (fun i => τ i * z i)).symm
  have hcommon (z : Fin N → ℝ) :
      (∑ i : S, if i.val ∈ R then σ i.val * z i.val else 0) =
        ∑ i ∈ S ∩ R, τ i * z i := by
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl)
      (fun i => if i ∈ R then σ i * z i else 0)]
    rw [← Finset.sum_filter]
    have hfilter : S.filter (fun i => i ∈ R) = S ∩ R := by ext; simp
    rw [hfilter]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcons i hi]
  have hright (z : Fin N → ℝ) :
      (∑ i : S, if i.val ∈ R then σ i.val * z i.val else 0) +
        (∑ i : ↥(S \ R), σ i.val * (σ i.val * τ (e i).val * z (e i).val)) =
          ∑ i ∈ R, τ i * z i := by
    rw [hcommon, hprivate, add_comm]
    have h := Finset.sum_sdiff (f := fun i => τ i * z i)
      (show S ∩ R ⊆ R from Finset.inter_subset_right)
    have hd : R \ (S ∩ R) = R \ S := by ext; simp
    rw [hd] at h
    exact h
  have heval : F ∘ (fun z : Fin N → ℝ =>
      ((fun i : S => z i), fun i : ↥(S \ R) =>
        σ i.val * τ (e i).val * z (e i).val)) =
        (fun z => (∑ i ∈ S, σ i * z i, ∑ i ∈ R, τ i * z i)) := by
    funext z
    exact Prod.ext (hfirst z) (hright z)
  rw [heval] at hmap
  let μ := ambientConditionedGaussian N s U
  let ν := Measure.pi (fun _ : Fin N => cond (gaussianReal 0 1) (Set.Icc (-s) s))
  let : IsProbabilityMeasure μ := ambientConditionedGaussian_isProbabilityMeasure N hs U
  have hsmall : gaussianReal 0 1 (Set.Icc (-s) s) ≠ 0 := by
    intro h
    have hv := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0) h
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hv
    linarith
  let := cond_isProbabilityMeasure (μ := gaussianReal 0 1) hsmall
  let : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hcoord : iIndepFun (fun i (y : Fin N → ℝ) => y i) ν :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hrestrict : ν.map (fun y (i : ↥(S \ R)) => y i) =
      Measure.pi (fun _ : ↥(S \ R) => cond (gaussianReal 0 1) (Set.Icc (-s) s)) := by
    have hp := hcoord.precomp (g := fun i : ↥(S \ R) => i.val) Subtype.val_injective
    rw [hp.map_fun_eq_pi_map (fun i => (measurable_pi_apply i.val).aemeasurable)]
    congr 1
    funext i
    exact (measurePreserving_eval (fun _ : Fin N =>
      cond (gaussianReal 0 1) (Set.Icc (-s) s)) i.val).map_eq
  have hSm : Measurable (fun z : Fin N → ℝ => fun i : S => z i) :=
    Measurable.of_eval (fun i => measurable_pi_apply i.val)
  have hTm : Measurable (fun y : Fin N → ℝ => fun i : ↥(S \ R) => y i) :=
    Measurable.of_eval (fun i => measurable_pi_apply i.val)
  rw [← hrestrict, Measure.map_prod_map μ ν hSm hTm, Measure.map_map hF (hSm.prodMap hTm)] at hmap
  refine hmap.trans ?_
  congr 1
  funext p
  apply Prod.ext
  · exact hfirst p.1
  · change (∑ i : S, if i.val ∈ R then σ i.val * p.1 i.val else 0) +
      (∑ i : ↥(S \ R), σ i.val * p.2 i.val) =
        ∑ i ∈ S, σ i * (if i ∈ R then p.1 i else p.2 i)
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl)
      (fun i => if i ∈ R then σ i * p.1 i else 0),
      ← Finset.sum_subtype (S \ R) (fun _ => Iff.rfl) (fun i => σ i * p.2 i)]
    simp_rw [mul_ite]
    have ht : S.filter (fun i => i ∉ R) = S \ R := by ext; simp
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, ht]

end UniqueGames.KhotMoshkovitz
