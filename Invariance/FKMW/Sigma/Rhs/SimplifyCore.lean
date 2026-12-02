import Invariance.FKMW.Sigma.Expressions
import Invariance.FKMW.Sigma.Endgame.Helpers
import Invariance.FKMW.Sigma.FirstTerm
import Invariance.FKMW.Sigma.Denominator.Algebra
import Invariance.FKMW.Sigma.SideConditions
import Invariance.FKMW.Sigma.Setup
import Invariance.FKMW.CubeGaussian.Endgame.ChooseM

/-!
# Simplified right-hand side at the paper's `σ`: algebraic steps

The paper rate `paperRate p τ n d = ρ_p^{d/5} (τ^{1/30} + n^{-1/60}) d^{3/10}`, and the algebra
behind `Invariance.FKMW.Sigma.Rhs.Simplify`: a Gaussian-versus-slice bound at
`σ = sigmaPaper p d τ n`, with its first term replaced by `√(80e) · C · paperRate p τ n d` and its
denominator factor rewritten as `(27A + 2) · (1/σ)(1/xDenOf n σ)`.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice

open CubeGaussian

/-- The rate `ρ_p^{d/5} (τ^{1/30} + n^{-1/60}) d^{3/10}` of the invariance principle at the
paper's cutoff width, with `ρ_p = CubeGaussian.replaceOnK p`. -/
noncomputable def paperRate (p τ : ℝ) (n d : ℕ) : ℝ :=
  (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
    (τ ^ ((1 : ℝ) / 30) + (n : ℝ) ^ (-(1 : ℝ) / 60)) *
    (d : ℝ) ^ ((3 : ℝ) / 10)

/-- If `|E_gauss ψ(f̃) - E_slice ψ(f)| ≤ T₁ + En/(σ/32) + M · D/(σ/32)` at `σ = sigmaPaper p d τ n`,
then it is at most `√(80e) C · paperRate p τ n d + En/(σ/32) + M · (27A + 2)(1/σ)(1/x)/(σ/32)`
with `x = xDenOf n σ`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_core
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hd_pos : 0 < d)
    (EnBoundCentered : ℝ)
    (hbase :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
        let A : ℝ := sigmaKernelA p
        sigmaFirstTerm n p d σ C +
          EnBoundCentered / (σ / 32) +
          sigmaCenteredMomentTerm n r p f C * sigmaDenomFactor n σ A / (σ / 32)) :
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
      (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
        (EnBoundCentered / ((Invariance.FKMW.sigmaPaper p d τslice n) / 32)) +
        (let A : ℝ := sigmaKernelA p
         let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
         sigmaCenteredMomentTerm n r p f C *
            (((27 : ℝ) * A + 2) * sigmaDenomBase n σ) /
          ((Invariance.FKMW.sigmaPaper p d τslice n) / 32)) := by
  set σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
  set A : ℝ := sigmaKernelA p
  set base : ℝ := sigmaDenomBase n σ
  have hσ_pos : 0 < σ := by
    simpa [σ] using
      sigmaPaper_pos_of_uniform_le (n := n) (r := r) hrn hn_pos f d p τslice hd_pos
        h_low_influence
  have hfactor :
      (27 : ℝ) * ((A / Real.sqrt (n : ℝ)) * (xDenOf n σ) ^ (3 : ℕ)) +
          2 * sigmaDenomBase n σ =
        ((27 : ℝ) * A + 2) * base := by
    simpa [A, base] using
      (denomFactor_eq_base (n := n) (p := p) (σ := σ) hn_pos hσ_pos)
  have hmix' :
      sigmaFirstTerm n p d σ C ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d := by
    have hτ_nonneg : 0 ≤ τslice :=
      tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence
    have hmix0 :=
      (sigmaPaper_mixtureTerm_le_paperRate
        (n := n) (d := d) (p := p) (τ := τslice)
        (hn_pos := hn_pos) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
        (hn_large := hn_large) (hd_pos := hd_pos) (hτ_nonneg := hτ_nonneg)
        (C := C) (hC_pos := hC_pos))
    simpa [σ, paperRate, sigmaFirstTerm, plikeVarianceFactor, mul_assoc, mul_left_comm, mul_comm] using
      hmix0
  have h0 :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        sigmaFirstTerm n p d σ C +
          EnBoundCentered / (σ / 32) +
          sigmaCenteredMomentTerm n r p f C *
            ((27 : ℝ) * ((A / Real.sqrt (n : ℝ)) * (xDenOf n σ) ^ (3 : ℕ)) +
              2 * sigmaDenomBase n σ) / (σ / 32) := by
    simpa [σ, A, sigmaKernelA, berryEsseenKernelConst, base, sigmaFirstTerm,
      sigmaCenteredMomentTerm, gaussianCenteredSecondMoment, pLikeKernelConst, sigmaDenomBase, plikeVarianceFactor,
      add_assoc, mul_assoc, mul_left_comm, mul_comm] using hbase
  have h1 :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          EnBoundCentered / (σ / 32) +
          sigmaCenteredMomentTerm n r p f C *
            ((27 : ℝ) * ((A / Real.sqrt (n : ℝ)) * (xDenOf n σ) ^ (3 : ℕ)) +
              2 * sigmaDenomBase n σ) / (σ / 32) := by
    have hmix'' :=
      add_le_add_right hmix'
        (EnBoundCentered / (σ / 32) +
          sigmaCenteredMomentTerm n r p f C *
            ((27 : ℝ) * ((A / Real.sqrt (n : ℝ)) * (xDenOf n σ) ^ (3 : ℕ)) +
              2 * sigmaDenomBase n σ) / (σ / 32))
    exact le_trans h0 (by simpa [add_assoc] using hmix'')
  have h2 :
      sigmaCenteredMomentTerm n r p f C *
          ((27 : ℝ) * ((A / Real.sqrt (n : ℝ)) * (xDenOf n σ) ^ (3 : ℕ)) +
            2 * sigmaDenomBase n σ) / (σ / 32) =
        sigmaCenteredMomentTerm n r p f C *
          (((27 : ℝ) * A + 2) * base) / (σ / 32) := by
    have hterm :
        sigmaCenteredMomentTerm n r p f C *
            ((27 : ℝ) * ((A / Real.sqrt (n : ℝ)) * (xDenOf n σ) ^ (3 : ℕ)) +
              2 * sigmaDenomBase n σ) =
          sigmaCenteredMomentTerm n r p f C * (((27 : ℝ) * A + 2) * base) := by
      simpa [sigmaDenomBase, mul_assoc, mul_left_comm, mul_comm] using
        congrArg
          (fun t => sigmaCenteredMomentTerm n r p f C * t)
          hfactor
    rw [hterm]
  have h1' := h1
  rw [h2] at h1'
  simpa [σ, A, sigmaKernelA, berryEsseenKernelConst, base, sigmaCenteredMomentTerm,
    gaussianCenteredSecondMoment, sigmaDenomBase, pLikeKernelConst, add_assoc, add_left_comm,
    add_comm, mul_assoc, mul_left_comm, mul_comm,
    -one_div] using h1'

/-- The existential form of
`abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_core`, with the error term
`En` pinned to a given value `EnDef`. -/
lemma exists_sigmaPaper_regime_simplified_of_raw
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hd_pos : 0 < d)
    (EnDef EnBoundCentered : ℝ)
    (hEn : EnBoundCentered = EnDef)
    (hbase :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
        let A : ℝ := sigmaKernelA p
        sigmaFirstTerm n p d σ C +
          EnBoundCentered / (σ / 32) +
          sigmaCenteredMomentTerm n r p f C * sigmaDenomFactor n σ A / (σ / 32)) :
    ∃ En : ℝ,
      En = EnDef ∧
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (En / ((Invariance.FKMW.sigmaPaper p d τslice n) / 32)) +
          (let A : ℝ := sigmaKernelA p
           let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
           sigmaCenteredMomentTerm n r p f C *
              (((27 : ℝ) * A + 2) * sigmaDenomBase n σ) /
            ((Invariance.FKMW.sigmaPaper p d τslice n) / 32)) := by
  refine ⟨EnBoundCentered, hEn, ?_⟩
  exact
    abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_core
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
      (f := f) (d := d)
      (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (hn_large := hn_large)
      (ψ := ψ) (C := C) (hC_pos := hC_pos)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (hd_pos := hd_pos)
      (EnBoundCentered := EnBoundCentered)
      hbase

/-- As `exists_sigmaPaper_regime_simplified_of_raw`, with the hypothesis stated through
`sigmaEndgameRhs`. -/
lemma exists_sigmaPaper_regime_simplified_of_endgame
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hd_pos : 0 < d)
    (EnDef EnBoundCentered : ℝ)
    (hEn : EnBoundCentered = EnDef)
    (hbase :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
        let A : ℝ := sigmaKernelA p
        sigmaEndgameRhs n r p d σ C EnBoundCentered A f) :
    ∃ En : ℝ,
      En = EnDef ∧
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (En / ((Invariance.FKMW.sigmaPaper p d τslice n) / 32)) +
          (let A : ℝ := sigmaKernelA p
           let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
           sigmaCenteredMomentTerm n r p f C *
              (((27 : ℝ) * A + 2) * sigmaDenomBase n σ) /
            ((Invariance.FKMW.sigmaPaper p d τslice n) / 32)) := by
  set σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
  set A : ℝ := sigmaKernelA p
  have hσ_pos : 0 < σ := by
    simpa [σ] using
      sigmaPaper_pos_of_uniform_le (n := n) (r := r) hrn hn_pos f d p τslice hd_pos
        h_low_influence
  have hsplit :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        sigmaFirstTerm n p d σ C +
          EnBoundCentered / (σ / 32) +
          sigmaCenteredMomentTerm n r p f C * sigmaDenomFactor n σ A / (σ / 32) := by
    simpa [σ, A, sigmaKernelA, berryEsseenKernelConst, sigmaEndgameRhs, sigmaFirstTerm,
      sigmaCenteredMomentTerm, sigmaDenomFactor, sigmaDenomBase, gaussianCenteredSecondMoment,
      pLikeKernelConst, plikeVarianceFactor,
      add_assoc, mul_assoc, mul_left_comm, mul_comm] using hbase
  exact
    exists_sigmaPaper_regime_simplified_of_raw
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
      (f := f) (d := d)
      (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (hn_large := hn_large)
      (ψ := ψ) (C := C) (hC_pos := hC_pos)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (hd_pos := hd_pos)
      (EnDef := EnDef) (EnBoundCentered := EnBoundCentered)
      hEn hsplit

end

end

end

end Invariance.FKMW
