import Invariance.FKMW.Sigma.Choice
import Invariance.FKMW.Sigma.SideConditions
import Invariance.FKMW.Helpers.SliceInfluenceNonneg

/-!
# Side conditions of `sigmaPaper` from uniform influence bounds

The side conditions `SigmaPaperSideCond` of the paper's cutoff width `σ` (nonnegativity of `τ`,
`0 < σ < 1`, and the cutoff-mass condition `cutoffMassConst p · σ⁻⁷ ≤ √n`), derived from a
uniform slice-influence bound `τ` and the parameter-regime assumptions.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice

/-- The side conditions on the paper's cutoff width `σ = sigmaPaper p d τ n` used by the
invariance bound: `0 ≤ τ`, `0 < σ < 1` (and `σ ≤ 1`), and the cutoff-mass condition
`cutoffMassConst p · σ⁻⁷ ≤ √n`. -/
structure SigmaPaperSideCond (p : ℝ) (d : ℕ) (τ : ℝ) (n : ℕ) where
  tau_nonneg : 0 ≤ τ
  sigma_pos : 0 < Invariance.FKMW.sigmaPaper p d τ n
  sigma_lt_one : Invariance.FKMW.sigmaPaper p d τ n < 1
  sigma_le_one : Invariance.FKMW.sigmaPaper p d τ n ≤ 1
  mass_large :
    Invariance.FKMW.cutoffMassConst p *
        ((Invariance.FKMW.sigmaPaper p d τ n)⁻¹ ^ (7 : ℕ)) ≤
      Real.sqrt (n : ℝ)

lemma SigmaPaperSideCond.mass_large_scaled
    {p : ℝ} {d n : ℕ} {τ : ℝ}
  (hs : SigmaPaperSideCond p d τ n) :
    (64 : ℝ) *
        ((130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0) *
          ((Invariance.FKMW.sigmaPaper p d τ n)⁻¹ ^ (7 : ℕ))
      ≤ Real.sqrt (n : ℝ) := by
  simpa [Invariance.FKMW.cutoffMassConst, berryEsseenKernelConst, mollifierI3, mul_assoc] using
    hs.mass_large

lemma SigmaPaperSideCond.sigma_div_32_pos
    {p : ℝ} {d n : ℕ} {τ : ℝ}
    (hs : SigmaPaperSideCond p d τ n) :
    0 < Invariance.FKMW.sigmaPaper p d τ n / 32 := by
  nlinarith [hs.sigma_pos]

lemma SigmaPaperSideCond.sigma_div_32_ne_zero
    {p : ℝ} {d n : ℕ} {τ : ℝ}
    (hs : SigmaPaperSideCond p d τ n) :
    (Invariance.FKMW.sigmaPaper p d τ n / 32 : ℝ) ≠ 0 := by
  exact ne_of_gt hs.sigma_div_32_pos

/-- `SigmaPaperSideCond` from a uniform influence bound `τ`, given `σ < 1` and the scaled
cutoff-mass condition as hypotheses. -/
lemma sigmaPaperSideCond_of_uniform_le
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (p τslice : ℝ)
    (hd_pos : 0 < d)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hσ_lt_one : Invariance.FKMW.sigmaPaper p d τslice n < 1)
    (hMass_large_scaled :
      (64 : ℝ) *
          ((130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0) *
            ((Invariance.FKMW.sigmaPaper p d τslice n)⁻¹ ^ (7 : ℕ))
        ≤ Real.sqrt (n : ℝ)) :
    SigmaPaperSideCond p d τslice n where
  tau_nonneg :=
    tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence
  sigma_pos := by
    have hτ_nonneg : 0 ≤ τslice :=
      tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence
    exact Invariance.FKMW.sigmaPaper_pos (p := p) (τ := τslice) (n := n) (d := d)
      hn_pos hd_pos hτ_nonneg
  sigma_lt_one := hσ_lt_one
  sigma_le_one := le_of_lt hσ_lt_one
  mass_large := by
    simpa [Invariance.FKMW.cutoffMassConst, berryEsseenKernelConst, mollifierI3, mul_assoc] using
      hMass_large_scaled

lemma sigmaPaper_pos_of_uniform_le
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (p τslice : ℝ)
    (hd_pos : 0 < d)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice) :
    0 < Invariance.FKMW.sigmaPaper p d τslice n := by
  have hτ_nonneg : 0 ≤ τslice :=
    tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence
  exact Invariance.FKMW.sigmaPaper_pos (p := p) (τ := τslice) (n := n) (d := d)
    hn_pos hd_pos hτ_nonneg

lemma sigmaPaper_div_32_pos_of_uniform_le
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (p τslice : ℝ)
    (hd_pos : 0 < d)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice) :
    0 < Invariance.FKMW.sigmaPaper p d τslice n / 32 := by
  have hσ_pos :=
    sigmaPaper_pos_of_uniform_le (n := n) (r := r) hrn hn_pos f d p τslice hd_pos h_low_influence
  nlinarith

lemma sigmaPaper_div_32_ne_zero_of_uniform_le
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (p τslice : ℝ)
    (hd_pos : 0 < d)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice) :
    (Invariance.FKMW.sigmaPaper p d τslice n / 32 : ℝ) ≠ 0 := by
  exact ne_of_gt <|
    sigmaPaper_div_32_pos_of_uniform_le (n := n) (r := r) hrn hn_pos f d p τslice hd_pos
      h_low_influence

lemma sigmaPaper_lt_one_of_uniform_le_of_regime
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (p τslice I : ℝ)
    (hd_pos : 0 < d)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hI_ge_one : (1 : ℝ) ≤ I)
    (hτ_le : τslice ≤ I ^ (-(d : ℝ)))
    (hn_ge : I ^ (d : ℝ) ≤ (n : ℝ))
    (hI_big : (2 : ℝ) * CubeGaussian.replaceOnK p ^ ((1 : ℝ) / 5) ≤ I ^ ((1 : ℝ) / 60)) :
    Invariance.FKMW.sigmaPaper p d τslice n < 1 := by
  have hτ_nonneg : 0 ≤ τslice :=
    tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence
  exact Invariance.FKMW.sigmaPaper_lt_one_of_tau_le_and_n_ge
    (p := p) (τ := τslice) (n := n) (d := d)
    hn_pos hd_pos hτ_nonneg I hI_ge_one hτ_le hn_ge hI_big

lemma sigmaPaper_le_one_of_uniform_le_of_regime
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (p τslice I : ℝ)
    (hd_pos : 0 < d)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hI_ge_one : (1 : ℝ) ≤ I)
    (hτ_le : τslice ≤ I ^ (-(d : ℝ)))
    (hn_ge : I ^ (d : ℝ) ≤ (n : ℝ))
    (hI_big : (2 : ℝ) * CubeGaussian.replaceOnK p ^ ((1 : ℝ) / 5) ≤ I ^ ((1 : ℝ) / 60)) :
    Invariance.FKMW.sigmaPaper p d τslice n ≤ 1 := by
  exact le_of_lt <|
    sigmaPaper_lt_one_of_uniform_le_of_regime (n := n) (r := r) hrn hn_pos f d p τslice I hd_pos
      h_low_influence hI_ge_one hτ_le hn_ge hI_big

/-- `SigmaPaperSideCond` from a uniform influence bound `τ` and the regime assumptions
`1 ≤ I`, `τ ≤ I^{-d}`, `I^d ≤ n`, `2 ρ_p^{1/5} ≤ I^{1/60}` and
`cutoffMassConst p · d^{7/5} ≤ n^{23/60}`. -/
lemma sigmaPaperSideCond_of_uniform_le_of_regime
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (p τslice I : ℝ)
    (hd_pos : 0 < d)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hI_ge_one : (1 : ℝ) ≤ I)
    (hτ_le : τslice ≤ I ^ (-(d : ℝ)))
    (hn_ge : I ^ (d : ℝ) ≤ (n : ℝ))
    (hI_big : (2 : ℝ) * CubeGaussian.replaceOnK p ^ ((1 : ℝ) / 5) ≤ I ^ ((1 : ℝ) / 60))
    (hnd :
      Invariance.FKMW.cutoffMassConst p * (d : ℝ) ^ ((7 : ℝ) / 5) ≤ (n : ℝ) ^ ((23 : ℝ) / 60)) :
    SigmaPaperSideCond p d τslice n where
  tau_nonneg :=
    tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence
  sigma_pos :=
    sigmaPaper_pos_of_uniform_le (n := n) (r := r) hrn hn_pos f d p τslice hd_pos
      h_low_influence
  sigma_lt_one :=
    sigmaPaper_lt_one_of_uniform_le_of_regime (n := n) (r := r) hrn hn_pos f d p τslice I hd_pos
      h_low_influence hI_ge_one hτ_le hn_ge hI_big
  sigma_le_one :=
    sigmaPaper_le_one_of_uniform_le_of_regime (n := n) (r := r) hrn hn_pos f d p τslice I hd_pos
      h_low_influence hI_ge_one hτ_le hn_ge hI_big
  mass_large :=
    Invariance.FKMW.cutoffMass_large_of_sigmaPaper_of_rpow_bound
      (p := p) (τ := τslice) (n := n) (d := d)
      hn_pos hd_pos
      (tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence)
      hnd

end

end

end
