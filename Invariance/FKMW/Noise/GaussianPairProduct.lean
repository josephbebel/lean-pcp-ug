import Gaussian.Isoperimetry.PathB
import Slice.Harmonic.Gaussian.Measure
import Mathlib.Probability.Independence.Integration

/-!
# Gaussian expectations of products over disjoint coordinate pairs

Under the standard Gaussian `γⁿ = gaussianPi n` the coordinates are independent, so for disjoint
pairs `(aᵢ, bᵢ)` the expectation of `∏ᵢ g(z_{aᵢ}, z_{bᵢ})` factors. With `E|Z₁ - Z₂| = 2/√π` this
gives, under the Gaussian measure `𝒢_p` of Filmus–Kindler–Mossel–Wimmer (mean `p`, variance
`p(1-p)` in each coordinate; `gaussianMeanP n p`),

`E_{𝒢_p} ∏ᵢ |x_{aᵢ} - x_{bᵢ}| = (√(p(1-p)) · 2/√π)^d`.

* `indepFun_of_dependsOn_disjoint`: functions of disjoint coordinate blocks are independent.
* `integral_prod_pairs`: the factorization over disjoint pairs.
* `integral_abs_sub_coord_gaussianPi`: `E|z_a - z_b| = 2/√π` for `a ≠ b`.
* `gaussianMeanP_prod_abs_sub_pairs`: the `𝒢_p` formula above.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice

/-- The coordinates are independent under `gaussianPi n`. -/
lemma iIndepFun_coord_gaussianPi (n : ℕ) :
    iIndepFun (fun i (z : Fin n → ℝ) => z i) (Gaussian.gaussianPi n) :=
  iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 1) (X := fun _ x => x)
    (fun _ => aemeasurable_id)

/-- Functions depending on disjoint coordinate blocks are independent. -/
lemma indepFun_of_dependsOn_disjoint {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hind : iIndepFun (fun i (z : Fin n → ℝ) => z i) μ)
    (S T : Finset (Fin n)) (hST : Disjoint S T) (F G : (Fin n → ℝ) → ℝ)
    (hF : Measurable F) (hG : Measurable G)
    (hFS : ∀ z w : Fin n → ℝ, (∀ i ∈ S, z i = w i) → F z = F w)
    (hGT : ∀ z w : Fin n → ℝ, (∀ i ∈ T, z i = w i) → G z = G w) :
    IndepFun F G μ := by
  classical
  have h := hind.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  let eS : (S → ℝ) → (Fin n → ℝ) := fun u j => if hj : j ∈ S then u ⟨j, hj⟩ else 0
  let eT : (T → ℝ) → (Fin n → ℝ) := fun u j => if hj : j ∈ T then u ⟨j, hj⟩ else 0
  have heS : Measurable eS := by
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases hj : j ∈ S
    · simpa [eS, hj] using measurable_pi_apply (⟨j, hj⟩ : S)
    · simp [eS, hj]
  have heT : Measurable eT := by
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases hj : j ∈ T
    · simpa [eT, hj] using measurable_pi_apply (⟨j, hj⟩ : T)
    · simp [eT, hj]
  have h2 := h.comp (hF.comp heS) (hG.comp heT)
  have hFe : F = (F ∘ eS) ∘ (fun z (i : S) => z i) := by
    funext z
    exact hFS _ _ fun i hi => by simp [eS, hi]
  have hGe : G = (G ∘ eT) ∘ (fun z (i : T) => z i) := by
    funext z
    exact hGT _ _ fun i hi => by simp [eT, hi]
  rw [hFe, hGe]
  exact h2

/-- Expectations of products over disjoint coordinate pairs factor. -/
theorem integral_prod_pairs {n d : ℕ} {μ : Measure (Fin n → ℝ)}
    (hind : iIndepFun (fun i (z : Fin n → ℝ) => z i) μ)
    (a b : Fin d → Fin n) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (g : ℝ → ℝ → ℝ) (hg : Measurable (Function.uncurry g)) :
    ∫ z, ∏ i, g (z (a i)) (z (b i)) ∂μ = ∏ i, ∫ z, g (z (a i)) (z (b i)) ∂μ := by
  classical
  have hprob := hind.isProbabilityMeasure
  have hGm : ∀ i, Measurable (fun z : Fin n → ℝ => g (z (a i)) (z (b i))) := fun i =>
    show Measurable (Function.uncurry g ∘ fun z : Fin n → ℝ => (z (a i), z (b i))) from
      hg.comp ((measurable_pi_apply (a i)).prodMk (measurable_pi_apply (b i)))
  suffices h : ∀ I : Finset (Fin d),
      ∫ z, ∏ i ∈ I, g (z (a i)) (z (b i)) ∂μ = ∏ i ∈ I, ∫ z, g (z (a i)) (z (b i)) ∂μ from
    h Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    simp only [Finset.prod_insert hj]
    have hdisj : Disjoint ({a j, b j} : Finset (Fin n)) (I.image a ∪ I.image b) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_union, Finset.mem_image] at hx'
      rcases hx with rfl | rfl
      · rcases hx' with ⟨i, hi, hia⟩ | ⟨i, hi, hib⟩
        · exact hj (ha hia ▸ hi)
        · exact hab j i hib.symm
      · rcases hx' with ⟨i, hi, hia⟩ | ⟨i, hi, hib⟩
        · exact hab i j hia
        · exact hj (hb hib ▸ hi)
    have hInd : IndepFun (fun z : Fin n → ℝ => g (z (a j)) (z (b j)))
        (fun z => ∏ i ∈ I, g (z (a i)) (z (b i))) μ := by
      refine indepFun_of_dependsOn_disjoint hind _ _ hdisj _ _ (hGm j)
        (Finset.measurable_prod _ fun i _ => hGm i) ?_ ?_
      · intro z w hzw
        rw [hzw (a j) (by simp), hzw (b j) (by simp)]
      · intro z w hzw
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [hzw (a i) (Finset.mem_union_left _ (Finset.mem_image_of_mem a hi)),
          hzw (b i) (Finset.mem_union_right _ (Finset.mem_image_of_mem b hi))]
    have hmul := hInd.integral_mul_eq_mul_integral (hGm j).aestronglyMeasurable
      (Finset.measurable_prod _ fun i _ => hGm i).aestronglyMeasurable
    rw [← ih]
    simpa [Pi.mul_apply] using hmul

/-- `E|z_a - z_b| = 2/√π` under `gaussianPi n` for distinct coordinates. -/
theorem integral_abs_sub_coord_gaussianPi {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ∫ z, |z a - z b| ∂(Gaussian.gaussianPi n) = 2 / Real.sqrt π := by
  have hind := iIndepFun_coord_gaussianPi n
  have hXY : IndepFun (fun z : Fin n → ℝ => z a) (fun z => -z b) (Gaussian.gaussianPi n) :=
    (hind.indepFun hab).comp measurable_id measurable_neg
  have hmapA : (Gaussian.gaussianPi n).map (fun z : Fin n → ℝ => z a) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) a).map_eq
  have hmapB : (Gaussian.gaussianPi n).map (fun z : Fin n → ℝ => -z b) = gaussianReal 0 1 := by
    have h1 : (Gaussian.gaussianPi n).map (fun z : Fin n → ℝ => -z b) =
        ((Gaussian.gaussianPi n).map (fun z : Fin n → ℝ => z b)).map (fun x : ℝ => -x) := by
      rw [Measure.map_map (by exact measurable_neg : Measurable (fun x : ℝ => -x))
        (measurable_pi_apply b)]
      rfl
    rw [h1, (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) b).map_eq,
      gaussianReal_map_neg]
    simp
  have hX : HasLaw (fun z : Fin n → ℝ => z a) (gaussianReal 0 1) (Gaussian.gaussianPi n) :=
    ⟨(measurable_pi_apply a).aemeasurable, hmapA⟩
  have hY : HasLaw (fun z : Fin n → ℝ => -z b) (gaussianReal 0 1) (Gaussian.gaussianPi n) :=
    ⟨(measurable_pi_apply b).neg.aemeasurable, hmapB⟩
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hXY hX hY
  have hmeas : Measurable ((fun z : Fin n → ℝ => z a) + fun z : Fin n → ℝ => -z b) :=
    (measurable_pi_apply a).add (measurable_pi_apply b).neg
  have h2 : (gaussianReal (0 + 0) (1 + 1) : Measure ℝ) =
      (gaussianReal 0 1).map (fun x => Real.sqrt 2 * x) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
      norm_num
  calc ∫ z, |z a - z b| ∂(Gaussian.gaussianPi n)
      = ∫ z, |((fun z : Fin n → ℝ => z a) + fun z : Fin n → ℝ => -z b) z| ∂(Gaussian.gaussianPi n) := by
        congr 1
    _ = ∫ w, |w| ∂((Gaussian.gaussianPi n).map ((fun z : Fin n → ℝ => z a) + fun z : Fin n → ℝ => -z b)) :=
        (integral_map hmeas.aemeasurable continuous_abs.aestronglyMeasurable).symm
    _ = ∫ w, |w| ∂((gaussianReal 0 1).map (fun x => Real.sqrt 2 * x)) := by rw [hsum, h2]
    _ = ∫ z, |Real.sqrt 2 * z| ∂(gaussianReal 0 1) :=
        integral_map (measurable_const_mul _).aemeasurable continuous_abs.aestronglyMeasurable
    _ = Real.sqrt 2 * ∫ z, |z| ∂(gaussianReal 0 1) := by
        simp_rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
        exact integral_const_mul _ _
    _ = 2 / Real.sqrt π := by
        rw [Gaussian.gaussian_first_abs_moment, Real.sqrt_div' _ Real.pi_pos.le]
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        rw [← mul_div_assoc, h2]

/-- `E_{𝒢_p} ∏ᵢ |x_{aᵢ} - x_{bᵢ}| = (√(p(1-p)) · 2/√π)^d` over disjoint pairs. -/
theorem gaussianMeanP_prod_abs_sub_pairs {n d : ℕ} (p : ℝ)
    (a b : Fin d → Fin n) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) :
    gaussianMeanP n p (fun x => ∏ i, |x (a i) - x (b i)|) =
      (Real.sqrt (p * (1 - p)) * (2 / Real.sqrt π)) ^ d := by
  set s := Real.sqrt (p * (1 - p)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  unfold gaussianMeanP
  have hpt : ∀ z : Fin n → ℝ, (∏ i, |(p + s * z (a i)) - (p + s * z (b i))|) =
      s ^ d * ∏ i, |z (a i) - z (b i)| := by
    intro z
    have : ∀ i, |(p + s * z (a i)) - (p + s * z (b i))| = s * |z (a i) - z (b i)| := by
      intro i
      rw [show (p + s * z (a i)) - (p + s * z (b i)) = s * (z (a i) - z (b i)) by ring, abs_mul,
        abs_of_nonneg hs0]
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  simp only [Gaussian.gaussianMean, _root_.gaussianMean, ← hs]
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_prod_pairs (iIndepFun_coord_gaussianPi n) a b ha hb hab (fun u v => |u - v|)
      (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable]
  rw [Finset.prod_congr rfl fun i _ => integral_abs_sub_coord_gaussianPi (hab i i),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]

end

end

end

end Invariance.FKMW
