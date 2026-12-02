import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.UniformSpace.Uniformizable
import Gaussian.Linear.CastSuccProj

/-!
# Law of a linear form in independent standard Gaussians

For `X ~ N(0, I_n)` and `a ∈ ℝⁿ`, the linear form `∑ᵢ aᵢ Xᵢ` has law `N(0, ∑ᵢ aᵢ²)`
(`gaussianReal_map_linearForm`), with the non-degenerate case `∑ᵢ aᵢ² > 0` recorded separately.
-/

namespace Gaussian
open _root_.MeasureTheory
/-- For `X ~ N(0, I_n)` and `a ∈ ℝⁿ`, the linear form `∑ᵢ aᵢ Xᵢ` has law `N(0, ∑ᵢ aᵢ²)`.

The proof is by induction on `n`, splitting off the last coordinate: the two summands are
independent, the first has law `N(0, ∑_{i<n-1} aᵢ²)` by induction and the second law
`N(0, a_{n-1}²)`, and the sum of independent centred Gaussians is Gaussian with the summed
variance (`gaussianReal_add_gaussianReal_of_indepFun`). -/
lemma gaussianReal_map_linearForm (n : ℕ) (a : Fin n → ℝ) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let L : (Fin n → ℝ) → ℝ := fun x => ∑ i, a i * x i
    let σ_sq : NNReal :=
      NNReal.mk (∑ i, (a i)^2) (Finset.sum_nonneg (fun i _ => sq_nonneg (a i)))
    γn.map L = ProbabilityTheory.gaussianReal 0 σ_sq := by
  intro γn L σ_sq
  -- Induction on `n`; for `n = 0` both sides are `δ₀`.
  induction n with
  | zero =>
    -- For n = 0, the sum is empty, so L ≡ 0
    have hL_zero : L = fun _ => 0 := by
      ext x
      simp only [L]
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    simp only [hL_zero]
    -- γ₀.map (const 0) = δ₀
    have h_map_const : γn.map (fun _ => (0 : ℝ)) = Measure.dirac 0 := by
      ext s hs
      rw [Measure.map_apply measurable_const hs]
      by_cases h : (0 : ℝ) ∈ s
      · have h_preimg : (fun _ : Fin 0 → ℝ => (0 : ℝ)) ⁻¹' s = Set.univ := by
          ext x; simp [h]
        rw [h_preimg, MeasureTheory.Measure.pi_univ]
        rw [MeasureTheory.Measure.dirac_apply' 0 hs]
        simp [h]
      · have h_preimg : (fun _ : Fin 0 → ℝ => (0 : ℝ)) ⁻¹' s = ∅ := by
          ext x; simp [h]
        rw [h_preimg, MeasureTheory.measure_empty]
        rw [MeasureTheory.Measure.dirac_apply' 0 hs]
        simp [h]
    rw [h_map_const]
    -- gaussianReal 0 0 = δ₀ (degenerate Gaussian is Dirac)
    have h_gauss_zero : ProbabilityTheory.gaussianReal 0 (0 : NNReal) = Measure.dirac 0 :=
      ProbabilityTheory.gaussianReal_zero_var 0
    have hσ_zero : σ_sq = 0 := by
      apply Subtype.ext
      simp [σ_sq]
    exact h_gauss_zero.symm.trans (congrArg (ProbabilityTheory.gaussianReal 0) hσ_zero.symm)
  | succ m ih =>
    -- For `n = m + 1`, `L(x) = ∑_{i<m} aᵢ xᵢ + a_last x_last` with independent summands.

    let a' : Fin m → ℝ := fun i => a (Fin.castSucc i)

    let a_last := a (Fin.last m)

    let σ'_sq : NNReal := ⟨∑ i : Fin m, (a' i)^2, Finset.sum_nonneg (fun i _ => sq_nonneg (a' i))⟩

    let σ_last_sq : NNReal := ⟨a_last^2, sq_nonneg a_last⟩

    -- The key identity: σ² = σ'² + a_last²
    have hσ_split : (σ_sq : ℝ) = σ'_sq + σ_last_sq := by
      change (∑ i : Fin (m + 1), a i ^ 2) = (∑ i : Fin m, a' i ^ 2) + a_last ^ 2
      rw [Fin.sum_univ_castSucc]

    -- Split the linear form
    have hL_split : ∀ x : Fin (m + 1) → ℝ,
        L x = (∑ i : Fin m, a' i * (x ∘ Fin.castSucc) i) + a_last * x (Fin.last m) := by
      intro x
      simp only [L, a', a_last]
      rw [Fin.sum_univ_castSucc]
      simp only [Function.comp_apply]

    let L' : (Fin (m + 1) → ℝ) → ℝ := fun x => ∑ i : Fin m, a' i * (x ∘ Fin.castSucc) i
    let L_last : (Fin (m + 1) → ℝ) → ℝ := fun x => a_last * x (Fin.last m)

    have hL_eq : L = L' + L_last := by
      ext x
      simp only [L', L_last, Pi.add_apply]
      exact hL_split x

    have hL'_meas : Measurable L' := by
      apply Finset.measurable_sum
      intro i _
      exact measurable_const.mul (measurable_pi_apply _)

    have hL_last_meas : Measurable L_last := measurable_const.mul (measurable_pi_apply _)

    -- Independence: L' depends only on first m coordinates, L_last only on last
    have hIndep : ProbabilityTheory.IndepFun L' L_last γn := by
      -- the coordinates are independent under `Measure.pi`, hence so are the scaled
      -- coordinates `gᵢ(ω) = aᵢ ωᵢ`
      have h_coord_indep : ProbabilityTheory.iIndepFun (m := fun _ => inferInstance)
          (fun i (ω : Fin (m + 1) → ℝ) => ω i) γn := by
        have hmeas : ∀ i : Fin (m + 1), AEMeasurable (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 1) :=
          fun _ => aemeasurable_id
        exact ProbabilityTheory.iIndepFun_pi hmeas

      let g : Fin (m + 1) → ((Fin (m + 1) → ℝ) → ℝ) := fun i ω => a i * ω i
      have h_g_indep : ProbabilityTheory.iIndepFun (m := fun _ => inferInstance) g γn := by
        have hcomp := h_coord_indep.comp (g := fun _ => fun t => a _ * t)
          (hg := fun i => measurable_const_mul (a i))
        simp only [g] at hcomp ⊢
        exact hcomp
      have h_g_meas : ∀ i, Measurable (g i) :=
        fun i => measurable_const.mul (measurable_pi_apply i)

      -- `L'` is the sum of `g` over the first `m` indices and `L_last = g (last m)`
      let s : Finset (Fin (m + 1)) := Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩

      have hL'_eq_sum : L' = fun ω => ∑ k ∈ s, g k ω := by
        ext ω
        simp only [L', s, g, Finset.sum_map, Function.Embedding.coeFn_mk, Function.comp_apply, a']

      have h_last_notin_s : Fin.last m ∉ s := by
        simp only [s, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
          true_and, not_exists]
        intro j
        exact Fin.castSucc_ne_last j

      have h_sum_indep := h_g_indep.indepFun_finsetSum_of_notMem h_g_meas h_last_notin_s

      convert h_sum_indep using 1
      ext ω
      rw [hL'_eq_sum, Finset.sum_apply]

    -- Distribution of L' under γn
    have hL'_dist : γn.map L' = ProbabilityTheory.gaussianReal 0 σ'_sq := by
      let proj : (Fin (m + 1) → ℝ) → (Fin m → ℝ) := fun x j => x (Fin.castSucc j)
      let L'' : (Fin m → ℝ) → ℝ := fun y => ∑ j, a' j * y j
      have hL'_comp : L' = L'' ∘ proj := by
        ext x
        simp only [L', L'', proj, Function.comp_apply]
      -- the first `m` coordinates have law `γm` (`gaussianPi_map_castSucc_proj`)
      let γm := MeasureTheory.Measure.pi (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1)
      have h_marg : γn.map proj = γm := gaussianPi_map_castSucc_proj m
      -- induction hypothesis
      have h_ih : γm.map L'' = ProbabilityTheory.gaussianReal 0 σ'_sq := ih a'
      have h_meas_L'' : Measurable L'' :=
        Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
      have h_meas_proj : Measurable proj :=
        Measurable.of_eval (fun j => measurable_pi_apply _)
      calc γn.map L'
          = γn.map (L'' ∘ proj) := by rw [hL'_comp]
        _ = (γn.map proj).map L'' := (MeasureTheory.Measure.map_map h_meas_L'' h_meas_proj).symm
        _ = γm.map L'' := by rw [h_marg]
        _ = ProbabilityTheory.gaussianReal 0 σ'_sq := h_ih

    -- Distribution of L_last under γn
    -- L_last(x) = a_last * x(last m), and x(last m) ~ N(0,1) marginally
    have hL_last_dist : γn.map L_last = ProbabilityTheory.gaussianReal 0 σ_last_sq := by
      have h_proj : γn.map (fun x => x (Fin.last m)) = ProbabilityTheory.gaussianReal 0 1 := by
        rw [MeasureTheory.Measure.pi_map_eval]
        simp only [Finset.prod_eq_one (fun j _ => MeasureTheory.measure_univ), one_smul]
      calc γn.map L_last
          = γn.map ((fun t => a_last * t) ∘ (fun x => x (Fin.last m))) := rfl
        _ = (γn.map (fun x => x (Fin.last m))).map (fun t => a_last * t) :=
            (MeasureTheory.Measure.map_map (measurable_const_mul _) (measurable_pi_apply _)).symm
        _ = (ProbabilityTheory.gaussianReal 0 1).map (fun t => a_last * t) := by rw [h_proj]
        _ = ProbabilityTheory.gaussianReal 0 (NNReal.mk (a_last ^ 2) (sq_nonneg _)) := by
            rw [ProbabilityTheory.gaussianReal_map_const_mul]
            simp only [mul_zero, mul_one]
        _ = ProbabilityTheory.gaussianReal 0 σ_last_sq := by rfl

    -- sum of independent Gaussians
    have hL'_law : ProbabilityTheory.HasLaw L' (ProbabilityTheory.gaussianReal 0 σ'_sq) γn :=
      ⟨hL'_meas.aemeasurable, hL'_dist⟩
    have hL_last_law : ProbabilityTheory.HasLaw L_last
        (ProbabilityTheory.gaussianReal 0 σ_last_sq) γn :=
      ⟨hL_last_meas.aemeasurable, hL_last_dist⟩
    have h_sum := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun
      hIndep hL'_law hL_last_law

    rw [hL_eq]
    convert h_sum using 2
    · ring
    · -- `σ² = σ'² + a_last²` in `NNReal`
      ext
      simp only [NNReal.coe_add]
      exact hσ_split

/-- For `∑ᵢ aᵢ² > 0`, the linear form `∑ᵢ aᵢ Xᵢ` has law `N(0, ∑ᵢ aᵢ²)` with nonzero variance. -/
lemma gaussianReal_map_linearForm_pos (n : ℕ) (a : Fin n → ℝ)
    (hσ_pos : 0 < ∑ i, (a i)^2) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let L : (Fin n → ℝ) → ℝ := fun x => ∑ i, a i * x i
    let σ_sq : NNReal := ⟨∑ i, (a i)^2, Finset.sum_nonneg (fun i _ => sq_nonneg (a i))⟩
    γn.map L = ProbabilityTheory.gaussianReal 0 σ_sq ∧ σ_sq ≠ 0 := by
  intro γn L σ_sq
  constructor
  · exact gaussianReal_map_linearForm n a
  · simp only [ne_eq, NNReal.eq_iff, NNReal.coe_zero]
    exact ne_of_gt hσ_pos
end Gaussian
