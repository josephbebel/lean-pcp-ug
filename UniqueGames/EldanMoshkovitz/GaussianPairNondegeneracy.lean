import UniqueGames.EldanMoshkovitz.Sphere.Law
import Gaussian.Linear.Form
import Gaussian.Sphere.Transitivity

/-!
# Almost-everywhere nondegeneracy of Gaussian source pairs

In dimension at least two, two independent standard Gaussian vectors `x, y` are almost surely
nonzero with `⟨x/‖x‖, y/‖y‖⟩² < 1`, i.e. their directions are neither equal nor opposite. This
is the exceptional null set discarded when the factor `(1 - ρ²)^{-1/2}` in the angle
`ρ = ⟨x/‖x‖, y/‖y‖⟩` is used in the proof of Proposition 6.2.1 of Eldan–Moshkovitz
(*Reduction From Non-Unique Games To Boolean Unique Games*).
-/

namespace UniqueGames.EldanMoshkovitz
open Gaussian

open scoped BigOperators InnerProductSpace
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

/-- A nonzero Gaussian linear form has a null zero fiber. -/
lemma gaussian_linear_hyperplane_null
    {n : ℕ} {a : Fin n → ℝ} (ha : a ≠ 0) :
    (_root_.gaussianPi n) {x : Fin n → ℝ | ∑ i, a i * x i = 0} = 0 := by
  have hsum : ∑ i : Fin n, (a i) ^ 2 ≠ 0 := by
    intro hzero
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    have hpos : 0 < (a i) ^ 2 := sq_pos_of_ne_zero hi
    have hsumpos : 0 < ∑ j : Fin n, (a j) ^ 2 := by
      exact Finset.sum_pos' (fun j _ => sq_nonneg (a j))
        ⟨i, Finset.mem_univ i, hpos⟩
    exact (ne_of_gt hsumpos) hzero
  have hvar : (⟨∑ i : Fin n, (a i) ^ 2,
      Finset.sum_nonneg (fun i _ => sq_nonneg (a i))⟩ : NNReal) ≠ 0 := by
    intro h
    exact hsum (congrArg NNReal.toReal h)
  have hmap :
      Measure.map (fun x : Fin n → ℝ => ∑ i, a i * x i) (_root_.gaussianPi n) =
        gaussianReal 0 (⟨∑ i : Fin n, (a i) ^ 2,
          Finset.sum_nonneg (fun i _ => sq_nonneg (a i))⟩ : NNReal) := by
    convert gaussianReal_map_linearForm n a using 1
    apply congrArg (fun v : NNReal => gaussianReal 0 v)
    apply NNReal.eq
    rfl
  have hset :
      {x : Fin n → ℝ | ∑ i, a i * x i = 0} =
        (fun x : Fin n → ℝ => ∑ i, a i * x i) ⁻¹' ({0} : Set ℝ) := by
    ext x
    simp
  have hmeas : Measurable (fun x : Fin n → ℝ => ∑ i, a i * x i) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
  rw [hset, ← Measure.map_apply hmeas (MeasurableSet.singleton 0), hmap]
  exact (nullSingletonClass_gaussianReal hvar).measure_singleton 0

/-- If some `2 × 2` minor `x i * y j - x j * y i` of nonzero vectors `x, y` is nonzero, then
Cauchy–Schwarz is strict for their normalizations: `⟨x/‖x‖, y/‖y‖⟩² < 1`. -/
lemma strict_normalized_dot_of_det_ne
    {n : ℕ} {x y : Fin n → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    {i j : Fin n} (hdet : x i * y j - x j * y i ≠ 0) :
    (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1 := by
  let p : Fin n → ℝ := normalizePi x
  let q : Fin n → ℝ := normalizePi y
  have hp : p ⬝ᵥ p = 1 := by
    dsimp [p]
    exact dotProduct_self_normalizePi hx
  have hq : q ⬝ᵥ q = 1 := by
    dsimp [q]
    exact dotProduct_self_normalizePi hy
  have hle : (p ⬝ᵥ q) ^ 2 ≤ 1 :=
    Gaussian.sq_dotProduct_le_one_of_unit hp hq
  by_contra hnlt
  have heq : (p ⬝ᵥ q) ^ 2 = 1 := by
    have hge : 1 ≤ (p ⬝ᵥ q) ^ 2 := le_of_not_gt hnlt
    exact le_antisymm hle hge
  let pe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 p
  let qe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 q
  have hpenorm : ‖pe‖ = 1 := by
    dsimp [pe]
    rw [norm_toLp_eq_sqrt_dotProduct, hp]
    norm_num
  have hqenorm : ‖qe‖ = 1 := by
    dsimp [qe]
    rw [norm_toLp_eq_sqrt_dotProduct, hq]
    norm_num
  have hinner : ⟪pe, qe⟫_ℝ = p ⬝ᵥ q := by
    dsimp [pe, qe]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [star_trivial, dotProduct_comm]
  have habs : |p ⬝ᵥ q| = 1 := by
    have hsabs : |p ⬝ᵥ q| ^ 2 = 1 := by
      simpa [sq_abs] using heq
    nlinarith [abs_nonneg (p ⬝ᵥ q)]
  have hratio : |⟪pe, qe⟫_ℝ / (‖pe‖ * ‖qe‖)| = 1 := by
    rw [hinner, hpenorm, hqenorm, mul_one, div_one]
    exact habs
  obtain ⟨_, r, _, hscalar⟩ :=
    (abs_real_inner_div_norm_mul_norm_eq_one_iff pe qe).1 hratio
  have hqeq : q = r • p := by
    have hscalar' := congrArg
      (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) hscalar
    simpa [pe, qe, Pi.smul_apply] using hscalar'
  have hdetpq : p i * q j - p j * q i = 0 := by
    rw [hqeq]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hdetxy : x i * y j - x j * y i = 0 := by
    have hx0 : x = Real.sqrt (x ⬝ᵥ x) • p := by
      dsimp [p]
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, normalizePi]
      rw [← mul_assoc, mul_inv_cancel₀
        (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hx)), one_mul]
    have hy0 : y = Real.sqrt (y ⬝ᵥ y) • q := by
      dsimp [q]
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, normalizePi]
      rw [← mul_assoc, mul_inv_cancel₀
        (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hy)), one_mul]
    rw [hx0, hy0]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      Real.sqrt (x ⬝ᵥ x) * p i * (Real.sqrt (y ⬝ᵥ y) * q j) -
          Real.sqrt (x ⬝ᵥ x) * p j * (Real.sqrt (y ⬝ᵥ y) * q i) =
          (Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y)) *
            (p i * q j - p j * q i) := by ring
      _ = 0 := by rw [hdetpq]; ring
  exact hdet hdetxy

/-- For a fixed nonzero `x` in dimension at least two, a standard Gaussian `y` satisfies
`⟨x/‖x‖, y/‖y‖⟩² < 1` almost surely. -/
lemma ae_normalized_pair_sq_lt_one
    {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∀ᵐ y ∂(_root_.gaussianPi n),
      (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hcard : 1 < (Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_fin]
    omega
  obtain ⟨j, _, hji⟩ := Finset.exists_mem_ne hcard i
  let a : Fin n → ℝ := Pi.single j (x i) - Pi.single i (x j)
  have ha : a ≠ 0 := by
    intro hzero
    have hv := congrFun hzero j
    dsimp [a] at hv
    simp [hji] at hv
    exact hi hv
  have hsumdet (y : Fin n → ℝ) :
      ∑ l : Fin n, a l * y l = x i * y j - x j * y i := by
    change a ⬝ᵥ y = _
    dsimp [a]
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]
  have hnull :
      (_root_.gaussianPi n) {y : Fin n → ℝ | ∑ l, a l * y l = 0} = 0 :=
    gaussian_linear_hyperplane_null ha
  rw [MeasureTheory.ae_iff]
  apply measure_mono_null ?_ hnull
  intro y hybad
  change ¬ (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1 at hybad
  have hdet : x i * y j - x j * y i = 0 := by
    by_cases hy0 : y = 0
    · simp [hy0]
    by_contra hdet
    have hge : 1 ≤ (normalizePi x ⬝ᵥ normalizePi y) ^ 2 :=
      le_of_not_gt hybad
    exact (not_lt_of_ge hge)
      (strict_normalized_dot_of_det_ne hx hy0 hdet)
  change ∑ l, a l * y l = 0
  rw [hsumdet]
  exact hdet

/-- Two independent standard Gaussian vectors in dimension at least two are almost surely both
nonzero with `⟨x/‖x‖, y/‖y‖⟩² < 1`. -/
lemma ae_gaussian_pair_nondegenerate
    {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ z : (Fin n → ℝ) × (Fin n → ℝ)
      ∂((_root_.gaussianPi n).prod (_root_.gaussianPi n)),
      z.1 ≠ 0 ∧ z.2 ≠ 0 ∧
        (normalizePi z.1 ⬝ᵥ normalizePi z.2) ^ 2 < 1 := by
  have hset : MeasurableSet
      {z : (Fin n → ℝ) × (Fin n → ℝ) |
        z.1 ≠ 0 ∧ z.2 ≠ 0 ∧
          (normalizePi z.1 ⬝ᵥ normalizePi z.2) ^ 2 < 1} := by
    have hdot : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        normalizePi z.1 ⬝ᵥ normalizePi z.2) := by
      simp only [dotProduct]
      exact Finset.measurable_sum Finset.univ (fun i _ =>
        ((measurable_pi_apply i).comp
            (measurable_normalizePi.comp measurable_fst)).mul
          ((measurable_pi_apply i).comp
            (measurable_normalizePi.comp measurable_snd)))
    have hleft : MeasurableSet
        {z : (Fin n → ℝ) × (Fin n → ℝ) | z.1 = 0} :=
      measurableSet_eq_fun measurable_fst measurable_const
    have hright : MeasurableSet
        {z : (Fin n → ℝ) × (Fin n → ℝ) | z.2 = 0} :=
      measurableSet_eq_fun measurable_snd measurable_const
    have hlt : MeasurableSet
        {z : (Fin n → ℝ) × (Fin n → ℝ) |
          (normalizePi z.1 ⬝ᵥ normalizePi z.2) ^ 2 < 1} :=
      measurableSet_lt (hdot.pow_const 2) measurable_const
    have hneleft : MeasurableSet
        {z : (Fin n → ℝ) × (Fin n → ℝ) | z.1 ≠ 0} := hleft.compl
    have hneright : MeasurableSet
        {z : (Fin n → ℝ) × (Fin n → ℝ) | z.2 ≠ 0} := hright.compl
    convert hneleft.inter (hneright.inter hlt) using 1
    ext z
    simp
  apply (Measure.ae_prod_iff_ae_ae hset).2
  filter_upwards [ae_ne_zero_gaussianPi (n := n) (by omega)] with x hx
  filter_upwards [ae_ne_zero_gaussianPi (n := n) (by omega),
    ae_normalized_pair_sq_lt_one hn hx] with y hy hxy
  exact ⟨hx, hy, hxy⟩

end

end UniqueGames.EldanMoshkovitz
