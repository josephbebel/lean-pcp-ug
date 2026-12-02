import Invariance.FKMW.Theorem.Endpoints
import Invariance.FKMW.Regime.PaperToInternal
import Invariance.FKMW.Regime.Constants
open Finset

/-!
# Slice invariance in the paper's parameter regime (both endpoints)

The Lean counterpart of the invariance theorem (Theorem 5.8) of Filmus–Kindler–Mossel–Wimmer,
*Invariance principle on the slice* (CCC 2016), closest to the printed proof, specialized to the
paper's choice

`σ = ρ_p^{d/5} (τ^{1/12} + n^{-1/24})^{2/5} / d^{1/5}`

implemented as `Invariance.FKMW.sigmaPaper`.

Notes:
- Statements are explicit inequalities (no `O_p` asymptotics).
- The endpoint parameter `ep : Endpoint` corresponds to the paper's `π ∈ {𝒢_p, μ_p}`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian

/-! ### Theorem 5.8 (explicit form, paper's `σ`, both endpoints)

The statement for a general threshold `I` is
`Invariance.FKMW.abs_endpointMean_sub_sliceAvg_le_of_sigmaPaper_of_regime_closed`.
-/

/-! ### The paper's parameter regime (explicit, no `O_p`) -/

/-- The bound of `abs_endpointMean_sub_sliceAvg_le_of_sigmaPaper_of_regime_closed` under the
paper's hypotheses `τ ≤ I_p^{-d} δ^K` and `n ≥ I_p^d / δ^K`, obtained by choosing
`I := IOfPaperRegime I_p δ K d`.

The statement keeps `Ip`, `K` and three auxiliary largeness hypotheses (`hn_large`, `hIp_big`,
`hnd`); the explicit terms of its right-hand side are absorbed into `O(C·δ)` by later
declarations. -/
lemma abs_endpointMean_sub_sliceAvg_le_of_sigmaPaper_of_paperRegime_closed
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hd_pos : 0 < d)
    -- Paper regime parameters.
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (Ip K : ℝ) (hIp_ge_one : (1 : ℝ) ≤ Ip) (hK_nonneg : 0 ≤ K)
    (hτ_paper : τslice ≤ Ip ^ (-(d : ℝ)) * δ ^ K)
    (hn_paper : Ip ^ (d : ℝ) / δ ^ K ≤ (n : ℝ))
    -- Extra "large constant" hypotheses (automatic for `Ip := IpPaper p`, see below).
    (hIp_big :
      (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60))
    (hnd :
      Invariance.FKMW.cutoffMassConst p * (d : ℝ) ^ ((7 : ℝ) / 5) ≤ (n : ℝ) ^ ((23 : ℝ) / 60)) :
    ∃ En : ℝ,
      En =
        EnBound_prod_triBump_chooseM n r p (fun S => f S - avg f) d τslice
          (Invariance.FKMW.sigmaPaper p d τslice n) ⟨C, le_of_lt hC_pos⟩ ∧
      (∀ ep : Endpoint,
        |endpointMean (n := n) (r := r) ep p f ψ -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          paperClosedCubeEndpointRhs (n := n) (r := r) ep p f d τslice En C) := by
  classical
  -- Choose `I` from the paper regime.
  let I : ℝ := IOfPaperRegime Ip δ K d
  have hI_ge_one : (1 : ℝ) ≤ I :=
    one_le_IOfPaperRegime_of_le_one (Ip := Ip) (δ := δ) (K := K) (d := d)
      hd_pos hIp_ge_one hδ_pos hδ_le_one hK_nonneg
  have hIp_nonneg : 0 ≤ Ip := le_trans (by norm_num : (0 : ℝ) ≤ 1) hIp_ge_one
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have hτ_le : τslice ≤ I ^ (-(d : ℝ)) :=
    tau_le_rpow_neg_of_paperRegime (Ip := Ip) (δ := δ) (K := K) (τ := τslice) (d := d)
      hd_pos hIp_nonneg hδ_nonneg hτ_paper
  have hn_ge : I ^ (d : ℝ) ≤ (n : ℝ) :=
    rpow_d_le_of_paperRegime (Ip := Ip) (δ := δ) (K := K) (d := d) (n := (n : ℝ))
      hd_pos hIp_nonneg hδ_nonneg hn_paper
  have hI_big : (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) ≤ I ^ ((1 : ℝ) / 60) := by
    -- `Ip ≤ I` (since `δ ≤ 1` and `K ≥ 0`).
    have hIp_le_I : Ip ≤ I :=
      le_IOfPaperRegime_of_le_one (Ip := Ip) (δ := δ) (K := K) (d := d)
        hd_pos hIp_nonneg hδ_pos hδ_le_one hK_nonneg
    have hI_nonneg : 0 ≤ I := le_trans (by norm_num : (0 : ℝ) ≤ 1) hI_ge_one
    have hexp_nonneg : 0 ≤ ((1 : ℝ) / 60) := by norm_num
    have hmono : Ip ^ ((1 : ℝ) / 60) ≤ I ^ ((1 : ℝ) / 60) :=
      Real.rpow_le_rpow hIp_nonneg hIp_le_I hexp_nonneg
    exact le_trans hIp_big hmono
  -- Apply the `I`-regime theorem.
  simpa [I] using
    (abs_endpointMean_sub_sliceAvg_le_of_sigmaPaper_of_regime_closed
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
      (hn_large := hn_large)
      (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
      (hVar := hVar)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (hd_pos := hd_pos)
      (I := I) (hI_ge_one := hI_ge_one)
      (hτ_le := hτ_le) (hn_ge := hn_ge) (hI_big := hI_big)
      (hnd := hnd))

/-! ### The large-constant hypotheses at `Ip := IpPaper p` -/

/-- The paper-regime bound at `Ip := IpPaper p`. The paper hides the auxiliary hypotheses inside
the phrase "for some constants `I_p, K`"; here `hn_large`, `hIp_big` and `hnd` are shown to follow
from `δ ≤ 1`, `K ≥ 0` and `n ≥ Ip^d / δ^K`. -/
lemma abs_endpointMean_sub_sliceAvg_le_of_sigmaPaper_of_paperRegime_closed_IpPaper
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hd_pos : 0 < d)
    -- Paper regime parameters.
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (K : ℝ) (hK_nonneg : 0 ≤ K)
    (hτ_paper : τslice ≤ (IpPaper p) ^ (-(d : ℝ)) * δ ^ K)
    (hn_paper : (IpPaper p) ^ (d : ℝ) / δ ^ K ≤ (n : ℝ)) :
    ∃ En : ℝ,
      En =
        EnBound_prod_triBump_chooseM n r p (fun S => f S - avg f) d τslice
          (Invariance.FKMW.sigmaPaper p d τslice n) ⟨C, le_of_lt hC_pos⟩ ∧
      (∀ ep : Endpoint,
        |endpointMean (n := n) (r := r) ep p f ψ -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          paperClosedCubeEndpointRhs (n := n) (r := r) ep p f d τslice En C) := by
  classical
  have hIp_ge_one : (1 : ℝ) ≤ IpPaper p := one_le_IpPaper p
  have hIp_big :
      (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) ≤ (IpPaper p) ^ ((1 : ℝ) / 60) :=
    hIpPaper_big p
  -- From `δ ≤ 1` and `K ≥ 0`, infer `IpPaper(p)^d ≤ n` from `hn_paper`.
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have hδK_le_one : δ ^ K ≤ (1 : ℝ) := Real.rpow_le_one hδ_nonneg hδ_le_one hK_nonneg
  have hδK_pos : 0 < δ ^ K := Real.rpow_pos_of_pos hδ_pos K
  have hIpd_nonneg : 0 ≤ (IpPaper p) ^ d := by
    have : 0 ≤ IpPaper p := le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) hIp_ge_one
    exact pow_nonneg this d
  have hIpd_le_div : (IpPaper p) ^ d ≤ (IpPaper p) ^ d / δ ^ K := by
    have hinv_ge : (1 : ℝ) ≤ (δ ^ K)⁻¹ := by
      have := one_div_le_one_div_of_le hδK_pos hδK_le_one
      simpa [one_div] using this
    -- `a ≤ a * (δ^K)⁻¹` since `(δ^K)⁻¹ ≥ 1`.
    simpa [div_eq_mul_inv, mul_assoc] using
      (mul_le_mul_of_nonneg_left hinv_ge hIpd_nonneg)
  have hn_paper' : (IpPaper p) ^ d / δ ^ K ≤ (n : ℝ) := by
    simpa [Real.rpow_natCast] using hn_paper
  have hIpd_le_n : (IpPaper p) ^ d ≤ (n : ℝ) := le_trans hIpd_le_div hn_paper'
  have hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)) :=
    hn_large_of_n_ge_IpPaper_pow (p := p) (n := n) (d := d) hp_pos hp_lt_one hd_pos hIpd_le_n
  have hnd :
      Invariance.FKMW.cutoffMassConst p * (d : ℝ) ^ ((7 : ℝ) / 5) ≤ (n : ℝ) ^ ((23 : ℝ) / 60) :=
    hnd_of_n_ge_IpPaper_pow (p := p) (n := n) (d := d) hd_pos hIpd_le_n
  -- Apply `abs_endpointMean_sub_sliceAvg_le_of_sigmaPaper_of_paperRegime_closed`, which chooses
  -- `I := IOfPaperRegime …`.
  exact
    abs_endpointMean_sub_sliceAvg_le_of_sigmaPaper_of_paperRegime_closed
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
      (hn_large := hn_large)
      (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
      (hVar := hVar)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (hd_pos := hd_pos)
      (δ := δ) (hδ_pos := hδ_pos) (hδ_le_one := hδ_le_one)
      (Ip := IpPaper p) (K := K) (hIp_ge_one := hIp_ge_one) (hK_nonneg := hK_nonneg)
      (hτ_paper := hτ_paper) (hn_paper := hn_paper)
      (hIp_big := hIp_big) (hnd := hnd)

end

end

end
