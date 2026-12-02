import Invariance.FKMW.Applications.Bourgain.Slice

/-!
# Uniform bounds on the `p`-dependent constants of the invariance principle

On `p ∈ [p₀, 1-p₀]` the constants `IpPaper`, `CpPaperCubeGauss` and `CpPaperGaussian` are
continuous (explicit formulas in `p(1-p)`, `√(p(1-p))` and elementary functions), hence bounded;
so is `levyXp`, which is built from them. `uniform_constants` gives a common bound `M ≥ 1`.
-/

open Invariance.FKMW Invariance.FKMW Set

namespace Invariance.FKMW

section

namespace Applications

noncomputable section

attribute [local irreducible] IpPaper levyXp
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

section

variable {p₀ : ℝ}

lemma pq_pos (hp₀ : 0 < p₀) (hp₀2 : p₀ ≤ 1 / 2) {p : ℝ} (hp : p ∈ Icc p₀ (1 - p₀)) :
    0 < p * (1 - p) := by
  obtain ⟨h1, h2⟩ := hp
  exact mul_pos (by linarith) (by linarith)

lemma cont_paperVar : Continuous paperPVariance := by
  unfold paperPVariance; fun_prop

lemma contOn_sqrt_inv (hp₀ : 0 < p₀) (hp₀2 : p₀ ≤ 1 / 2) :
    ContinuousOn (fun p : ℝ => 1 / Real.sqrt (p * (1 - p))) (Icc p₀ (1 - p₀)) := by
  have hroot : ContinuousOn (fun p : ℝ => Real.sqrt (p * (1 - p))) (Icc p₀ (1 - p₀)) :=
    (Real.continuous_sqrt.comp cont_paperVar).continuousOn
  exact ContinuousOn.div (continuousOn_const (c := (1 : ℝ))) hroot
    (fun p hp => (Real.sqrt_pos.2 (pq_pos hp₀ hp₀2 hp)).ne')

lemma contOn_q_inv (hp₀ : 0 < p₀) (hp₀2 : p₀ ≤ 1 / 2) (c : ℝ) :
    ContinuousOn (fun p : ℝ => c / (p * (1 - p))) (Icc p₀ (1 - p₀)) := by
  have hvar : ContinuousOn (fun p : ℝ => p * (1 - p)) (Icc p₀ (1 - p₀)) :=
    cont_paperVar.continuousOn
  exact ContinuousOn.div (continuousOn_const (c := c)) hvar
    (fun p hp => (pq_pos hp₀ hp₀2 hp).ne')

/-- Discharges the side conditions `√(p(1-p)) ≠ 0`, `p(1-p) ≠ 0` and their product for
`p ∈ [p₀, 1-p₀]`, as needed by `fun_prop`. -/
macro "pq_disch" hp₀:term:max hp₀2:term:max : tactic =>
  `(tactic| (intro p hp
             first
               | exact (Real.sqrt_pos.2 (Invariance.FKMW.Applications.pq_pos $hp₀ $hp₀2 hp)).ne'
               | exact (Invariance.FKMW.Applications.pq_pos $hp₀ $hp₀2 hp).ne'
               | exact (mul_pos (Real.sqrt_pos.2 (Invariance.FKMW.Applications.pq_pos $hp₀ $hp₀2 hp)) (Invariance.FKMW.Applications.pq_pos $hp₀ $hp₀2 hp)).ne'))

lemma contOn_replaceOnK (hp₀ : 0 < p₀) (hp₀2 : p₀ ≤ 1 / 2) :
    ContinuousOn CubeGaussian.replaceOnK (Icc p₀ (1 - p₀)) := by
  let s := Icc p₀ (1 - p₀)
  have hconst (c : ℝ) : ContinuousOn (fun _ : ℝ => c) s := continuousOn_const
  have hq : ContinuousOn (fun p : ℝ => p * (1 - p)) s := cont_paperVar.continuousOn
  have hn3 : ContinuousOn (fun p : ℝ => 1 - 2 * p) s := by fun_prop
  have hn4 : ContinuousOn (fun p : ℝ => (1 - p) ^ (3 : ℕ) + p ^ (3 : ℕ)) s := by fun_prop
  have h3 := hn3.div hq.sqrt (fun p hp => (Real.sqrt_pos.2 (pq_pos hp₀ hp₀2 hp)).ne')
  have h4 := hn4.div hq (fun p hp => (pq_pos hp₀ hp₀2 hp).ne')
  unfold CubeGaussian.replaceOnK CubeGaussian.replaceOnThirdMomentBound
    CubeGaussian.replaceOnFourthMomentBound CubeGaussian.stdBoolThirdMoment
    CubeGaussian.stdBoolFourthMoment
  exact (((hconst 6).add ((hconst 4).mul (h3.abs.pow 2))).div_const 2).sup
    (((hconst 3).sup h4).add (hconst 1)).sqrt

lemma contOn_cubeGauss (hp₀ : 0 < p₀) (hp₀2 : p₀ ≤ 1 / 2) :
    ContinuousOn CpPaperCubeGauss (Icc p₀ (1 - p₀)) := by
  unfold CpPaperCubeGauss CpPaperCubeGauss_Aconst paperPVariance
  fun_prop (disch := pq_disch hp₀ hp₀2)

lemma contOn_gaussian (hp₀ : 0 < p₀) (hp₀2 : p₀ ≤ 1 / 2) :
    ContinuousOn CpPaperGaussian (Icc p₀ (1 - p₀)) := by
  let s := Icc p₀ (1 - p₀)
  have hconst (c : ℝ) : ContinuousOn (fun _ : ℝ => c) s := continuousOn_const
  have hq : ∀ c : ℝ, ContinuousOn (fun p : ℝ => c / (p * (1 - p))) (Icc p₀ (1 - p₀)) :=
    contOn_q_inv hp₀ hp₀2
  have hr : ∀ c : ℝ, ContinuousOn (fun p : ℝ => (c / (p * (1 - p))) ^ ((1 : ℝ) / 4))
      (Icc p₀ (1 - p₀)) := fun c => (hq c).rpow_const (fun _ _ => Or.inr (by norm_num))
  have h20 := hr 20
  have h40 := hr 40
  have h10 : ContinuousOn (fun p : ℝ => Real.sqrt (10 / (p * (1 - p)))) (Icc p₀ (1 - p₀)) :=
    (hq 10).sqrt
  have h1 := contOn_sqrt_inv hp₀ hp₀2
  have hsum := h1.add (hconst 3)
  have hpref : ContinuousOn enSmoothMainPref s := (hconst (1 / 6)).mul hsum
  have hkernel : ContinuousOn sigmaKernelA s := (hconst (mollifierI3 0 / 6)).mul hsum
  let K := LipschitzSmoothApprox1D.mollifierKernel 0
  let c₀ := Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 K t|))
  let c₁ := Real.sqrt ((3 : ℝ) *
    (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 K t|)) *
      (130 : ℝ) * (∫ t : ℝ, |deriv K t|)))
  let c₂ := Real.sqrt ((3 : ℝ) *
    (((130 : ℝ) * (∫ t : ℝ, |deriv K t|)) *
      (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 K t|)))
  have hinner := ((((hconst c₀).mul h10).mul (h20.add h40)).add
    ((hconst c₁).mul h10)).add ((hconst c₂).mul h10)
  have hsmooth : ContinuousOn CpPaperGaussian_coeffEnSmooth s := by
    unfold CpPaperGaussian_coeffEnSmooth
    exact (hconst 192).mul ((hpref.sqrt.mul (hinner.add (hconst c₀))).add
      (hconst (((2 : ℝ) ^ ((1 : ℝ) / 5)) / 8)))
  have hlast : ContinuousOn CpPaperGaussian_coeffLast s :=
    (hconst 64).mul (((hconst 27).mul hkernel).add (hconst 2))
  exact (((hconst CpPaperGaussian_coeffRate).add (hconst CpPaperGaussian_coeffSigma)).add
    hsmooth).add hlast

lemma contOn_Ip (hp₀ : 0 < p₀) (hp₀2 : p₀ ≤ 1 / 2) :
    ContinuousOn IpPaper (Icc p₀ (1 - p₀)) := by
  let s := Icc p₀ (1 - p₀)
  have hconst (c : ℝ) : ContinuousOn (fun _ : ℝ => c) s := continuousOn_const
  have hK := contOn_replaceOnK hp₀ hp₀2
  have hR : ContinuousOn (fun p : ℝ => (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5))
      (Icc p₀ (1 - p₀)) := hK.rpow_const (fun _ _ => Or.inr (by norm_num))
  have h1 := contOn_sqrt_inv hp₀ hp₀2
  have h4 := contOn_q_inv hp₀ hp₀2 4
  have hkernel : ContinuousOn (fun p => berryEsseenKernelConst p 0) s :=
    (hconst (mollifierI3 0 / 6)).mul (h1.add (hconst 3))
  have hcutoff : ContinuousOn cutoffMassConst s :=
    (hconst 64).mul ((hconst ((130 : ℝ) ^ (3 : ℕ))).mul hkernel)
  have hA := ((hconst 2).mul hR).pow 60
  have hB := ((hconst 4).mul ((hconst 1).sup hcutoff)).pow 3
  unfold IpPaper
  exact (hconst 1).sup (h4.sup (hA.sup hB))

/-- There is `M ≥ 1` with `IpPaper p ≤ M`, `CpPaperCubeGauss p + CpPaperGaussian p ≤ M` and
`levyXp p ≤ M` for every `p ∈ [p₀, 1-p₀]`. -/
lemma uniform_constants (hp₀ : 0 < p₀) (hp₀2 : p₀ ≤ 1 / 2) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ p ∈ Icc p₀ (1 - p₀),
      IpPaper p ≤ M ∧ CpPaperCubeGauss p + CpPaperGaussian p ≤ M ∧ levyXp p ≤ M := by
  have hc : IsCompact (Icc p₀ (1 - p₀)) := isCompact_Icc
  have h1 := hc.bddAbove_image (contOn_Ip hp₀ hp₀2)
  have h2 := hc.bddAbove_image ((contOn_cubeGauss hp₀ hp₀2).add (contOn_gaussian hp₀ hp₀2))
  obtain ⟨M1, hM1⟩ := h1
  obtain ⟨M2, hM2⟩ := h2
  refine ⟨max 1 (max M1 (max M2 (M1 * max 1 (2 * M2) ^ 120))), le_max_left _ _, fun p hp => ?_⟩
  have a1 : IpPaper p ≤ M1 := hM1 ⟨p, hp, rfl⟩
  have a2 : CpPaperCubeGauss p + CpPaperGaussian p ≤ M2 := hM2 ⟨p, hp, rfl⟩
  have hI1 : 1 ≤ IpPaper p := one_le_IpPaper p
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans a1 (le_max_of_le_right (le_max_left _ _))
  · exact le_trans a2 (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · have hmax : max 1 (2 * (CpPaperCubeGauss p + CpPaperGaussian p)) ≤ max 1 (2 * M2) :=
      max_le_max le_rfl (by linarith)
    have hpow : max 1 (2 * (CpPaperCubeGauss p + CpPaperGaussian p)) ^ 120 ≤ max 1 (2 * M2) ^ 120 :=
      pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmax 120
    have hM1' : 0 ≤ M1 := le_trans zero_le_one (le_trans hI1 a1)
    have : levyXp p ≤ M1 * max 1 (2 * M2) ^ 120 := by
      unfold levyXp
      exact mul_le_mul a1 hpow (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) hM1'
    exact le_trans this (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

end

end

end Applications

end

end Invariance.FKMW
