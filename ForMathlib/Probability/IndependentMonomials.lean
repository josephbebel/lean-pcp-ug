import ForMathlib.Probability.IndependenceIntegrability
open Finset

namespace ForMathlib

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

/-!
# Lindeberg hybrids and independent monomials

The hybrid random vectors `hybridVector` of the Lindeberg replacement argument, and moments of
monomials `∏ i ∈ S, Z i` in independent variables: the expectation of a monomial is the product of
the expectations; for mean-zero variables, nonempty monomials have mean zero and distinct
monomials are orthogonal; for variables with `E[Z i ^ 2] = 1`, each monomial has second moment `1`.
-/

/-- The Lindeberg hybrid of `X` and `Y`: coordinates `i < k` are taken from `Y`, the others from
`X`. -/
def hybridVector {Ω : Type*} (n : ℕ) (X Y : Fin n → Ω → ℝ) (k : ℕ) :
    Fin n → Ω → ℝ :=
  fun i ω => if (i : ℕ) < k then Y i ω else X i ω

/-- Each coordinate of `hybridVector` is measurable. -/
lemma hybridVector_measurable {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (X Y : Fin n → Ω → ℝ)
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (k : ℕ) (i : Fin n) : Measurable (hybridVector n X Y k i) := by
  unfold hybridVector
  split_ifs <;> [exact hY_meas i; exact hX_meas i]

/-- For independent functions, the expectation of the product equals the product of
expectations. -/
lemma integral_finset_prod_eq_prod_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (Z : ι → Ω → ℝ)
    (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : ProbabilityTheory.iIndepFun Z μ) :
    ∫ ω, ∏ i ∈ S, Z i ω ∂μ = ∏ i ∈ S, ∫ ω, Z i ω ∂μ := by
  induction S using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty, MeasureTheory.integral_const, smul_eq_mul,
      MeasureTheory.probReal_univ, mul_one]
  | cons j s hj ih =>
    simp only [Finset.prod_cons]
    have hIndep : ProbabilityTheory.IndepFun (∏ i ∈ s, Z i) (Z j) μ :=
      hZ_indep.indepFun_finsetProd_of_notMem hZ_meas hj
    have hMeas_prod : MeasureTheory.AEStronglyMeasurable (∏ i ∈ s, Z i) μ :=
      Finset.aestronglyMeasurable_prod s (fun i _ => (hZ_meas i).aestronglyMeasurable)
    have hMeas_j : MeasureTheory.AEStronglyMeasurable (Z j) μ :=
      (hZ_meas j).aestronglyMeasurable
    have h_eq : ∀ ω, Z j ω * ∏ i ∈ s, Z i ω = (∏ i ∈ s, Z i) ω * Z j ω :=
      fun ω => by
        simp only [Finset.prod_apply]
        ring
    simp_rw [h_eq]
    rw [hIndep.integral_fun_mul_eq_mul_integral hMeas_prod hMeas_j]
    have h_eq2 : ∫ ω, (∏ i ∈ s, Z i) ω ∂μ = ∫ ω, ∏ i ∈ s, Z i ω ∂μ := by
      congr 1
      funext ω
      simp only [Finset.prod_apply]
    rw [h_eq2, ih]
    ring

/-- For mean-zero independent variables, the expectation of any nonempty monomial is zero. -/
lemma integral_prod_mean_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    {ι : Type*} [DecidableEq ι] [Fintype ι] (S : Finset ι)
    (Z : ι → Ω → ℝ)
    (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : ProbabilityTheory.iIndepFun Z μ)
    (h_mean0 : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    (hS_nonempty : S.Nonempty) :
    ∫ ω, ∏ i ∈ S, Z i ω ∂μ = 0 := by
  rw [integral_finset_prod_eq_prod_integral μ S Z hZ_meas hZ_indep]
  obtain ⟨j, hj⟩ := hS_nonempty
  exact Finset.prod_eq_zero hj (h_mean0 j)

/-- If `Z_i` are independent and `k ∉ S ∪ T`, then the product over `S` and `T`
is independent of `Z_k`. -/
lemma iIndepFun.indepFun_prod_mul_prod_of_notMem
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {n : ℕ} (S T : Finset (Fin n)) (k : Fin n)
    (Z : Fin n → Ω → ℝ)
    (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : ProbabilityTheory.iIndepFun Z μ)
    (hkS : k ∉ S) (hkT : k ∉ T) :
    ProbabilityTheory.IndepFun ((∏ i ∈ S, Z i) * ∏ j ∈ T, Z j) (Z k) μ := by
  have hk_not_in : k ∉ S ∪ T := by simp [hkS, hkT]
  have hDisj : Disjoint (S ∪ T) {k} := by
    rw [Finset.disjoint_singleton_right]
    exact hk_not_in
  have hIndep_tuple : ProbabilityTheory.IndepFun
      (fun ω (i : ↥(S ∪ T)) => Z i ω)
      (fun ω (i : ↥({k} : Finset (Fin n))) => Z i ω) μ :=
    hZ_indep.indepFun_finset (S ∪ T) {k} hDisj hZ_meas
  let f : ((i : ↥(S ∪ T)) → ℝ) → ℝ := fun zs =>
    (∏ i ∈ S.attach, zs ⟨i.1, Finset.mem_union_left T i.2⟩) *
      (∏ j ∈ T.attach, zs ⟨j.1, Finset.mem_union_right S j.2⟩)
  let g : ((i : ↥({k} : Finset (Fin n))) → ℝ) → ℝ := fun zs =>
    zs ⟨k, Finset.mem_singleton_self k⟩
  have hf_meas : Measurable f := by
    apply Measurable.mul
    · apply Finset.measurable_prod
      intro i _
      exact measurable_pi_apply _
    · apply Finset.measurable_prod
      intro j _
      exact measurable_pi_apply _
  have hg_meas : Measurable g := measurable_pi_apply _
  have hIndep_comp := hIndep_tuple.comp hf_meas hg_meas
  have hf_eq :
      (∏ i ∈ S, Z i) * ∏ j ∈ T, Z j =
        f ∘ (fun ω (i : ↥(S ∪ T)) => Z i ω) := by
    funext ω
    simp only [Pi.mul_apply, Function.comp_apply]
    congr 1
    · rw [Finset.prod_apply, Finset.prod_attach S (fun i => Z i ω)]
    · rw [Finset.prod_apply, Finset.prod_attach T (fun i => Z i ω)]
  have hg_eq : Z k = g ∘ (fun ω (i : ↥({k} : Finset (Fin n))) => Z i ω) := by
    rfl
  rw [hf_eq, hg_eq]
  exact hIndep_comp

/-- For independent mean-zero variables, distinct monomials are orthogonal:
`E[(∏ i ∈ S, Z i) (∏ j ∈ T, Z j)] = 0` when `S ≠ T`. -/
lemma integral_monomial_cross_term_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    {n : ℕ} (S T : Finset (Fin n))
    (Z : Fin n → Ω → ℝ)
    (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : ProbabilityTheory.iIndepFun Z μ)
    (h_mean0 : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    (hST : S ≠ T) :
    ∫ ω, (∏ i ∈ S, Z i ω) * (∏ j ∈ T, Z j ω) ∂μ = 0 := by
  have h_symdiff : (symmDiff S T).Nonempty := Finset.symmDiff_nonempty.mpr hST
  obtain ⟨j, hj⟩ := h_symdiff
  rw [Finset.mem_symmDiff] at hj
  rcases hj with ⟨hjS, hjnT⟩ | ⟨hjT, hjnS⟩
  · have h_split : ∀ ω, (∏ i ∈ S, Z i ω) * (∏ k ∈ T, Z k ω) =
        Z j ω * ((∏ i ∈ S.erase j, Z i ω) * ∏ k ∈ T, Z k ω) := fun ω => by
      have : ∏ i ∈ S, Z i ω = Z j ω * ∏ i ∈ S.erase j, Z i ω := by
        rw [← Finset.mul_prod_erase S (fun i => Z i ω) hjS]
      rw [this]
      ring
    simp_rw [h_split]
    have hjS' : j ∉ S.erase j := Finset.notMem_erase j S
    have hIndep : ProbabilityTheory.IndepFun
        ((∏ i ∈ S.erase j, Z i) * ∏ k ∈ T, Z k) (Z j) μ :=
      iIndepFun.indepFun_prod_mul_prod_of_notMem μ (S.erase j) T j Z hZ_meas hZ_indep
        hjS' hjnT
    have hMeas_rest : MeasureTheory.AEStronglyMeasurable
        ((∏ i ∈ S.erase j, Z i) * ∏ k ∈ T, Z k) μ :=
      (Finset.aestronglyMeasurable_prod _ (fun i _ => (hZ_meas i).aestronglyMeasurable)).mul
        (Finset.aestronglyMeasurable_prod _ (fun i _ => (hZ_meas i).aestronglyMeasurable))
    have hMeas_j : MeasureTheory.AEStronglyMeasurable (Z j) μ :=
      (hZ_meas j).aestronglyMeasurable
    have h_prod_comm : ∀ ω,
        Z j ω * ((∏ i ∈ S.erase j, Z i ω) * ∏ k ∈ T, Z k ω) =
          ((∏ i ∈ S.erase j, Z i) * ∏ k ∈ T, Z k) ω * Z j ω := fun ω => by
      simp only [Pi.mul_apply, Finset.prod_apply]
      ring
    simp_rw [h_prod_comm]
    rw [hIndep.integral_fun_mul_eq_mul_integral hMeas_rest hMeas_j]
    simp [h_mean0 j]
  · have h_split : ∀ ω, (∏ i ∈ S, Z i ω) * (∏ k ∈ T, Z k ω) =
        Z j ω * ((∏ i ∈ S, Z i ω) * ∏ k ∈ T.erase j, Z k ω) := fun ω => by
      have : ∏ k ∈ T, Z k ω = Z j ω * ∏ k ∈ T.erase j, Z k ω := by
        rw [← Finset.mul_prod_erase T (fun k => Z k ω) hjT]
      rw [this]
      ring
    simp_rw [h_split]
    have hjT' : j ∉ T.erase j := Finset.notMem_erase j T
    have hIndep : ProbabilityTheory.IndepFun
        ((∏ i ∈ S, Z i) * ∏ k ∈ T.erase j, Z k) (Z j) μ :=
      iIndepFun.indepFun_prod_mul_prod_of_notMem μ S (T.erase j) j Z hZ_meas hZ_indep
        hjnS hjT'
    have hMeas_rest : MeasureTheory.AEStronglyMeasurable
        ((∏ i ∈ S, Z i) * ∏ k ∈ T.erase j, Z k) μ :=
      (Finset.aestronglyMeasurable_prod _ (fun i _ => (hZ_meas i).aestronglyMeasurable)).mul
        (Finset.aestronglyMeasurable_prod _ (fun i _ => (hZ_meas i).aestronglyMeasurable))
    have hMeas_j : MeasureTheory.AEStronglyMeasurable (Z j) μ :=
      (hZ_meas j).aestronglyMeasurable
    have h_prod_comm : ∀ ω,
        Z j ω * ((∏ i ∈ S, Z i ω) * ∏ k ∈ T.erase j, Z k ω) =
          ((∏ i ∈ S, Z i) * ∏ k ∈ T.erase j, Z k) ω * Z j ω := fun ω => by
      simp only [Pi.mul_apply, Finset.prod_apply]
      ring
    simp_rw [h_prod_comm]
    rw [hIndep.integral_fun_mul_eq_mul_integral hMeas_rest hMeas_j]
    simp [h_mean0 j]

/-- For independent variables with `E[Z i ^ 2] = 1`, `E[(∏ i ∈ S, Z i)²] = 1`. -/
lemma integral_monomial_sq_eq_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    {n : ℕ} (S : Finset (Fin n))
    (Z : Fin n → Ω → ℝ)
    (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : ProbabilityTheory.iIndepFun Z μ)
    (h_var1 : ∀ i, ∫ ω, (Z i ω) ^ 2 ∂μ = 1) :
    ∫ ω, (∏ i ∈ S, Z i ω) ^ 2 ∂μ = 1 := by
  have h_sq : ∀ ω, (∏ i ∈ S, Z i ω) ^ 2 = ∏ i ∈ S, (Z i ω) ^ 2 := fun ω => by
    rw [Finset.prod_pow]
  simp_rw [h_sq]
  let Zsq : Fin n → Ω → ℝ := fun i ω => (Z i ω) ^ 2
  have hZsq_meas : ∀ i, Measurable (Zsq i) := fun i => (hZ_meas i).pow_const (2 : ℕ)
  have hZsq_indep : ProbabilityTheory.iIndepFun Zsq μ :=
    hZ_indep.comp (fun _ => fun x => x ^ 2)
      (fun _ => Measurable.pow_const measurable_id (2 : ℕ))
  have h_eq : ∫ ω, ∏ i ∈ S, (Z i ω) ^ 2 ∂μ = ∫ ω, ∏ i ∈ S, Zsq i ω ∂μ := rfl
  rw [h_eq, integral_finset_prod_eq_prod_integral μ S Zsq hZsq_meas hZsq_indep]
  have h_each : ∀ i, ∫ ω, Zsq i ω ∂μ = 1 := fun i => h_var1 i
  simp only [h_each, Finset.prod_const_one]

end

end ForMathlib
