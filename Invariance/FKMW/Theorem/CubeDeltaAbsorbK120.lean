import Invariance.FKMW.CubeGaussian.Endgame.SumInfluenceBridge
import Invariance.FKMW.Helpers.Arithmetic
import Invariance.FKMW.Regime.TauCubeBounds
import Invariance.FKMW.Regime.Constants
import Invariance.FKMW.SmoothError.SecondMomentBounds
import Invariance.FKMW.Regime.CubeGaussConstants
open Finset

/-!
# Cube endpoint: the cube↔Gaussian bound `O(C·δ)` at the paper's parameters (`K = 120`)

The cube↔Gaussian comparison used for the cube endpoint of the invariance theorem (Theorem 5.8) of
Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice* (CCC 2016), under the same
hypotheses as the Gaussian endpoint:

* `τslice ≤ (IpPaper p)^(-d) * δ^120`
* `(IpPaper p)^d / δ^120 ≤ n`

The proof uses the sum-of-influences cube↔Gaussian lemma with the parameter choice `kFromSigma` at
`σ = δ`, not at the paper's `sigmaPaper`: this step is the reduction to the classical invariance
principle between the cube and Gaussian space in the paper's proof.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Boolean Slice Probability

open CubeGaussian

/-! ### Small algebraic helpers -/

lemma add3_mul_mul (a b c x y : ℝ) :
    (a + b + c) * x * y = a * x * y + b * x * y + c * x * y := by
  ring

lemma cubeNat_le_two_pow (d : ℕ) : d ≤ 2 ^ d := by
  by_cases hd0 : d = 0
  · simp [hd0]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  exact Nat.le_of_lt (Nat.lt_pow_self (n := d) (a := 2) (by decide))

lemma replaceOnK_rpow_d_le_Ip_rpow_d_div_twelve
    {p Ip : ℝ} {d : ℕ}
    (hIp_nonneg : 0 ≤ Ip)
    (hIp_big : (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60)) :
    (replaceOnK p) ^ (d : ℝ) ≤ Ip ^ ((d : ℝ) / 12) := by
  -- First, drop the factor `2` to get `ρ^(1/5) ≤ Ip^(1/60)`.
  have hρ15_nonneg : 0 ≤ (replaceOnK p) ^ ((1 : ℝ) / 5) := by
    have hρ_nonneg : 0 ≤ replaceOnK p :=
      le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) (one_le_replaceOnK (p0 := p))
    exact Real.rpow_nonneg hρ_nonneg _
  have hρ15_le : (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60) := by
    have h2_ge_one : (1 : ℝ) ≤ (2 : ℝ) := by norm_num
    have : (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) := by
      simpa [mul_comm] using self_le_mul_of_one_le_of_nonneg hρ15_nonneg h2_ge_one
    exact le_trans this hIp_big
  -- Raise to the exponent `5*d` and simplify using `Real.rpow_mul`.
  have hmono :
      ((replaceOnK p) ^ ((5 : ℝ)⁻¹)) ^ ((5 : ℝ) * (d : ℝ)) ≤
        (Ip ^ ((60 : ℝ)⁻¹)) ^ ((5 : ℝ) * (d : ℝ)) := by
    simpa [one_div] using
      (Real.rpow_le_rpow hρ15_nonneg hρ15_le (by positivity : (0 : ℝ) ≤ (5 : ℝ) * (d : ℝ)))
  have hρ_nonneg : 0 ≤ replaceOnK p :=
    le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) (one_le_replaceOnK (p0 := p))
  have hL :
      ((replaceOnK p) ^ ((5 : ℝ)⁻¹)) ^ ((5 : ℝ) * (d : ℝ)) =
        (replaceOnK p) ^ (d : ℝ) := by
    calc
      ((replaceOnK p) ^ ((5 : ℝ)⁻¹)) ^ ((5 : ℝ) * (d : ℝ))
          = (replaceOnK p) ^ (((5 : ℝ)⁻¹) * ((5 : ℝ) * (d : ℝ))) := by
              simpa [mul_assoc] using
                (Real.rpow_mul (hx := hρ_nonneg) (x := replaceOnK p) (y := (5 : ℝ)⁻¹)
                  (z := (5 : ℝ) * (d : ℝ))).symm
      _ = (replaceOnK p) ^ (d : ℝ) := by
            have hexp : ((5 : ℝ)⁻¹) * ((5 : ℝ) * (d : ℝ)) = (d : ℝ) := by ring
            simp
  have hR :
      (Ip ^ ((60 : ℝ)⁻¹)) ^ ((5 : ℝ) * (d : ℝ)) = Ip ^ ((d : ℝ) / 12) := by
    calc
      (Ip ^ ((60 : ℝ)⁻¹)) ^ ((5 : ℝ) * (d : ℝ))
          = Ip ^ (((60 : ℝ)⁻¹) * ((5 : ℝ) * (d : ℝ))) := by
              simpa [mul_assoc] using
                (Real.rpow_mul (hx := hIp_nonneg) (x := Ip) (y := (60 : ℝ)⁻¹)
                  (z := (5 : ℝ) * (d : ℝ))).symm
      _ = Ip ^ ((d : ℝ) / 12) := by
            have hexp : ((60 : ℝ)⁻¹) * ((5 : ℝ) * (d : ℝ)) = (d : ℝ) / 12 := by ring
            simp [hexp]
  simpa [hL, hR] using hmono

lemma d_le_Ip_rpow_d_div_sixty
    {p Ip : ℝ} {d : ℕ}
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hIp_big : (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60)) :
    (d : ℝ) ≤ Ip ^ ((d : ℝ) / 60) := by
  -- `d ≤ 2^d` and `2 ≤ Ip^(1/60)`; raise the latter to exponent `d`.
  have hd_le_two_pow : (d : ℝ) ≤ (2 : ℝ) ^ d := by
    have hn : d ≤ 2 ^ d := cubeNat_le_two_pow d
    exact_mod_cast hn
  have hρ_ge_one : (1 : ℝ) ≤ (replaceOnK p) ^ ((1 : ℝ) / 5) := by
    have hρ : (1 : ℝ) ≤ replaceOnK p := one_le_replaceOnK (p0 := p)
    simpa using (Real.one_le_rpow hρ (by positivity : (0 : ℝ) ≤ (1 / 5 : ℝ)))
  have hIp_60_ge_two : (2 : ℝ) ≤ Ip ^ ((1 : ℝ) / 60) :=
    two_le_Ip_rpow_one_sixtieth_of_hIp_big hIp_big
  have h2pow_le :
      (2 : ℝ) ^ d ≤ (Ip ^ ((1 : ℝ) / 60)) ^ d := by
    exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)) hIp_60_ge_two d
  have hIp_nonneg : 0 ≤ Ip := le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) hIp_ge_one
  have hrewrite : (Ip ^ ((1 : ℝ) / 60)) ^ d = Ip ^ ((d : ℝ) / 60) := by
    calc
      (Ip ^ ((1 : ℝ) / 60)) ^ d = (Ip ^ ((1 : ℝ) / 60)) ^ (d : ℝ) := by
            simp
      _ = Ip ^ (((1 : ℝ) / 60) * (d : ℝ)) := by
            simpa using
              (Real.rpow_mul (hx := hIp_nonneg) (x := Ip) (y := (1 : ℝ) / 60) (z := (d : ℝ))).symm
      _ = Ip ^ ((d : ℝ) / 60) := by simp [div_eq_mul_inv, mul_comm]
  have h2pow_le' : (2 : ℝ) ^ d ≤ Ip ^ ((d : ℝ) / 60) :=
    le_trans h2pow_le (le_of_eq hrewrite)
  exact le_trans hd_le_two_pow h2pow_le'

lemma cubeDeltaT_nonneg {p : ℝ} {d : ℕ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 ≤ (d : ℝ) / (p * (1 - p)) * (10 : ℝ) := by
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hp1p_nonneg : 0 ≤ p * (1 - p) := le_of_lt (mul_pos hp_pos hp1_pos)
  have hd_nonneg : 0 ≤ (d : ℝ) := by exact Nat.cast_nonneg d
  exact mul_nonneg (div_nonneg hd_nonneg hp1p_nonneg) (by norm_num)

lemma cubeDeltaA_nonneg
    {p K3 τcube T : ℝ} {d : ℕ}
    (hK3_nonneg : 0 ≤ K3)
    (hT_nonneg : 0 ≤ T) :
    0 ≤ K3 * (1 / Real.sqrt (p * (1 - p)) + 3) *
      (Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube * T) := by
  have hden_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p)) + 3 : ℝ) := by
    have h1 : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by
      exact one_div_nonneg.mpr (Real.sqrt_nonneg _)
    exact add_nonneg h1 (by norm_num)
  have hinner_nonneg :
      0 ≤ Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube * T :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hT_nonneg
  exact mul_nonneg (mul_nonneg hK3_nonneg hden_nonneg) hinner_nonneg

lemma cubeDeltaBridgeTerms_le
    {C δ A Aconst E2 rOut : ℝ}
    (hC_nonneg : 0 ≤ C)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hrOut_le : rOut ≤ (δ ^ (2 : ℕ)) / 128)
    (hAconst_nonneg : 0 ≤ Aconst)
    (hA_nonneg : 0 ≤ A)
    (hA_le : A ≤ Aconst * (δ ^ (54 : ℕ)))
    (hE2_le9 : E2 ≤ (9 : ℝ)) :
    2 * C * rOut + C * A + 2 * C * Real.sqrt (A * E2) ≤
      ((1 / 64 : ℝ) + Aconst + (6 : ℝ) * Real.sqrt Aconst) * C * δ := by
  have hδ2_le_δ : (δ ^ (2 : ℕ) : ℝ) ≤ δ := by
    have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
    have := pow_le_pow_of_le_one hδ_nonneg hδ_le_one (show (1 : ℕ) ≤ 2 by decide)
    simp [pow_one] at this
    exact this
  have hδ54_le_δ : (δ ^ (54 : ℕ) : ℝ) ≤ δ := by
    have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
    have h := pow_le_pow_of_le_one hδ_nonneg hδ_le_one (show (1 : ℕ) ≤ 54 by decide)
    simp [pow_one] at h
    exact h
  have hsqrtE2_le3 : Real.sqrt E2 ≤ (3 : ℝ) := by
    have hsq : E2 ≤ (3 : ℝ) ^ 2 := by
      exact le_trans hE2_le9 (by norm_num : (9 : ℝ) ≤ (3 : ℝ) ^ 2)
    have h3 : 0 ≤ (3 : ℝ) := by norm_num
    exact (Real.sqrt_le_left h3).2 hsq
  have h1 :
      2 * C * rOut ≤ (1 / 64 : ℝ) * C * δ := by
    have hmul_nonneg : 0 ≤ 2 * C := mul_nonneg (by norm_num) hC_nonneg
    have hconst_nonneg : 0 ≤ (1 / 64 : ℝ) * C := mul_nonneg (by norm_num) hC_nonneg
    calc
      2 * C * rOut
          ≤ 2 * C * ((δ ^ (2 : ℕ)) / 128) := by
                exact mul_le_mul_of_nonneg_left hrOut_le hmul_nonneg
      _ = (1 / 64 : ℝ) * C * (δ ^ (2 : ℕ)) := by ring
      _ ≤ (1 / 64 : ℝ) * C * δ := by
            simpa [mul_assoc] using
              (mul_le_mul_of_nonneg_left hδ2_le_δ hconst_nonneg)
  have h2 : C * A ≤ Aconst * C * δ := by
    have hCA : C * A ≤ C * (Aconst * (δ ^ (54 : ℕ))) := by
      exact mul_le_mul_of_nonneg_left hA_le hC_nonneg
    have hCA' : C * (Aconst * (δ ^ (54 : ℕ))) ≤ Aconst * C * δ := by
      have hconst_nonneg : 0 ≤ Aconst * C := mul_nonneg hAconst_nonneg hC_nonneg
      have hmul : (Aconst * C) * (δ ^ (54 : ℕ) : ℝ) ≤ (Aconst * C) * δ :=
        mul_le_mul_of_nonneg_left hδ54_le_δ hconst_nonneg
      have hL : C * (Aconst * (δ ^ (54 : ℕ) : ℝ)) = (Aconst * C) * (δ ^ (54 : ℕ) : ℝ) := by
        ac_rfl
      have hR : (Aconst * C) * δ = Aconst * C * δ := by
        ac_rfl
      exact le_trans (le_of_eq hL) (le_trans hmul (le_of_eq hR))
    exact le_trans hCA hCA'
  have hsqrtA_le :
      Real.sqrt A ≤ Real.sqrt Aconst * (δ ^ (27 : ℕ)) := by
    have hA_sqrt : Real.sqrt A ≤ Real.sqrt (Aconst * (δ ^ (54 : ℕ))) :=
      Real.sqrt_le_sqrt hA_le
    have hδ27_nonneg : 0 ≤ (δ ^ (27 : ℕ) : ℝ) := by positivity
    have hpow : (δ ^ (54 : ℕ) : ℝ) = (δ ^ (27 : ℕ) : ℝ) ^ 2 := by
      have hmul : 27 * 2 = 54 := by decide
      simpa [hmul] using (pow_mul δ 27 2)
    have hsqrtδ54 : Real.sqrt (δ ^ (54 : ℕ) : ℝ) = (δ ^ (27 : ℕ) : ℝ) := by
      simpa [hpow] using (Real.sqrt_sq hδ27_nonneg)
    have hsqrt_mul_eq :
        Real.sqrt (Aconst * (δ ^ (54 : ℕ) : ℝ)) =
          Real.sqrt Aconst * Real.sqrt (δ ^ (54 : ℕ) : ℝ) := by
      simpa using (Real.sqrt_mul hAconst_nonneg (δ ^ (54 : ℕ) : ℝ))
    calc
      Real.sqrt A ≤ Real.sqrt (Aconst * (δ ^ (54 : ℕ))) := hA_sqrt
      _ = Real.sqrt Aconst * Real.sqrt (δ ^ (54 : ℕ) : ℝ) := hsqrt_mul_eq
      _ = Real.sqrt Aconst * (δ ^ (27 : ℕ) : ℝ) := by simp [hsqrtδ54]
  have hδ27_le_δ : (δ ^ (27 : ℕ) : ℝ) ≤ δ := by
    have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
    have h := pow_le_pow_of_le_one hδ_nonneg hδ_le_one (show (1 : ℕ) ≤ 27 by decide)
    simp [pow_one] at h
    exact h
  have h3 : 2 * C * Real.sqrt (A * E2) ≤ (6 : ℝ) * Real.sqrt Aconst * C * δ := by
    have hsqrt_mul :
        Real.sqrt (A * E2) ≤ Real.sqrt A * Real.sqrt E2 :=
      le_of_eq (Real.sqrt_mul hA_nonneg E2)
    have hsqrtAE2_le :
        Real.sqrt (A * E2) ≤ (3 : ℝ) * Real.sqrt A := by
      have h := le_trans hsqrt_mul (mul_le_mul_of_nonneg_left hsqrtE2_le3 (Real.sqrt_nonneg A))
      simpa [mul_assoc, mul_left_comm, mul_comm] using h
    have hC2_nonneg : 0 ≤ (2 : ℝ) * C := mul_nonneg (by norm_num) hC_nonneg
    have hC6_nonneg : 0 ≤ (6 : ℝ) * C := mul_nonneg (by norm_num) hC_nonneg
    have hconst_nonneg : 0 ≤ (6 : ℝ) * Real.sqrt Aconst * C := by
      have : 0 ≤ (6 : ℝ) * Real.sqrt Aconst := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      exact mul_nonneg this hC_nonneg
    calc
      2 * C * Real.sqrt (A * E2)
          ≤ 2 * C * ((3 : ℝ) * Real.sqrt A) := by
                exact mul_le_mul_of_nonneg_left hsqrtAE2_le hC2_nonneg
      _ = (6 : ℝ) * C * Real.sqrt A := by ring
      _ ≤ (6 : ℝ) * C * (Real.sqrt Aconst * (δ ^ (27 : ℕ))) := by
            exact mul_le_mul_of_nonneg_left hsqrtA_le hC6_nonneg
      _ = (6 : ℝ) * Real.sqrt Aconst * C * (δ ^ (27 : ℕ)) := by ring
      _ ≤ (6 : ℝ) * Real.sqrt Aconst * C * δ := by
            simpa [mul_assoc] using
              (mul_le_mul_of_nonneg_left hδ27_le_δ hconst_nonneg)
  have h12 :
      2 * C * rOut + C * A ≤ (1 / 64 : ℝ) * C * δ + Aconst * C * δ :=
    add_le_add h1 h2
  have h123 :
      (2 * C * rOut + C * A) + 2 * C * Real.sqrt (A * E2) ≤
        ((1 / 64 : ℝ) * C * δ + Aconst * C * δ) +
          (6 : ℝ) * Real.sqrt Aconst * C * δ :=
    add_le_add h12 h3
  have hsum' :
      2 * C * rOut + C * A + 2 * C * Real.sqrt (A * E2) ≤
        (1 / 64 : ℝ) * C * δ + Aconst * C * δ +
          (6 : ℝ) * Real.sqrt Aconst * C * δ := by
    exact h123
  have hEq0 :=
    add3_mul_mul (a := (1 / 64 : ℝ)) (b := Aconst) (c := (6 : ℝ) * Real.sqrt Aconst)
      (x := C) (y := δ)
  exact le_trans hsum' (le_of_eq hEq0.symm)

/-! ### The cube↔Gaussian bound at the paper's parameters (`K = 120`) -/

/-- The cube↔Gaussian bound in the degenerate case `C = 0`: a `0`-Lipschitz `ψ` is constant, so
both means equal `ψ 0`. -/
lemma abs_cubeMeanP_sub_gaussianMeanP_le_of_zero_lipschitz
    {n r : ℕ}
    (f : Slice n r → ℝ)
    (p : ℝ)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_nonneg : 0 ≤ C) (hC0 : C = 0)
    (hψ : LipschitzWith ⟨C, hC_nonneg⟩ ψ)
    (δ : ℝ) :
    |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
        CpPaperCubeGauss p * C * δ := by
  classical
  have hconst : ∀ x : ℝ, ψ x = ψ 0 := by
    intro x
    have hcoeff : ((⟨C, hC_nonneg⟩ : NNReal) : ℝ) = 0 := by
      simp [hC0]
    have hdist0 : dist (ψ x) (ψ 0) ≤ 0 := by
      have hdist := hψ.dist_le_mul x 0
      calc
        dist (ψ x) (ψ 0) ≤ ((⟨C, hC_nonneg⟩ : NNReal) : ℝ) * dist x 0 := hdist
        _ = 0 := by
              rw [hcoeff]
              simp
    exact (dist_le_zero).1 hdist0
  have hcube :
      cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) = ψ 0 := by
    classical
    have hweights :
        (∑ x : Fin n → Bool, ∏ i : Fin n, if x i then p else (1 - p)) = 1 := by
      simpa [cubeMeanP, one_mul] using (Boolean.cubeMeanP_const_one (n := n) (p := p))
    unfold cubeMeanP
    have hfac :
        (∑ x : Fin n → Bool,
            (ψ 0) * ∏ i : Fin n, if x i then p else (1 - p)) =
          (ψ 0) * (∑ x : Fin n → Bool, ∏ i : Fin n, if x i then p else (1 - p)) := by
      simp [Finset.mul_sum]
    have hpoint :
        (∑ x : Fin n → Bool,
            ψ (harmonicExtensionBool (n := n) (r := r) f x) *
              ∏ i : Fin n, if x i then p else (1 - p))
          =
        ∑ x : Fin n → Bool,
            (ψ 0) * ∏ i : Fin n, if x i then p else (1 - p) := by
      refine Finset.sum_congr rfl ?_
      intro x _hx
      simp [hconst]
    calc
      (∑ x : Fin n → Bool,
            ψ (harmonicExtensionBool (n := n) (r := r) f x) *
              ∏ i : Fin n, if x i then p else (1 - p))
          = ∑ x : Fin n → Bool, (ψ 0) * ∏ i : Fin n, if x i then p else (1 - p) := hpoint
      _ = (ψ 0) * (∑ x : Fin n → Bool, ∏ i : Fin n, if x i then p else (1 - p)) := hfac
      _ = ψ 0 := by simp [hweights]
  have hgauss :
      gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z)) = ψ 0 := by
    have hfun :
        (fun z => ψ (harmonicExtension (n := n) (r := r) f z)) =
          fun _z : Fin n → ℝ => ψ 0 := by
      funext z
      simp [hconst]
    rw [hfun]
    unfold gaussianMeanP
    change _root_.gaussianMean n (fun _z : Fin n → ℝ => ψ 0) = ψ 0
    unfold _root_.gaussianMean
    simp
  simp [hC0, hcube, hgauss]

attribute [local irreducible] IpPaper

/-- The paper's base constant is strictly positive. -/
lemma IpPaper_pos (p : ℝ) : (0 : ℝ) < IpPaper p :=
  (show (0 : ℝ) < 1 from zero_lt_one).trans_le (one_le_IpPaper p)

lemma group_cube_error_factors (a b c d e f : ℝ) :
    a * (b * c * d * (e * f)) = (b * c * e) * (a * f * d) := by ring

/-- The cube↔Gaussian bound for `C > 0` and `d > 0`; see
`abs_cubeMeanP_sub_gaussianMeanP_le_of_paperRegime_IpPaper_K120`. -/
theorem abs_cubeMeanP_sub_gaussianMeanP_le_of_paperRegime_IpPaper_K120_of_C_pos
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_nonneg : 0 ≤ C) (hC_pos : 0 < C)
    (hψ : LipschitzWith ⟨C, hC_nonneg⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hτ_paper : τslice ≤ (IpPaper p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ))
    (hn_paper : (IpPaper p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ))
    (hd_pos : 0 < d) :
    |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
        CpPaperCubeGauss p * C * δ := by
  classical
  -- Derive the auxiliary `hn_large` side condition from the paper regime.
  let Ip : ℝ := IpPaper p
  have hIp_ge_one : (1 : ℝ) ≤ Ip := one_le_IpPaper p
  have hIp_pos : (0 : ℝ) < Ip := IpPaper_pos p
  have hIp_nonneg : 0 ≤ Ip := IpPaper_nonneg p
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have hδ120_le_one : δ ^ (120 : ℝ) ≤ (1 : ℝ) :=
    Real.rpow_le_one hδ_nonneg hδ_le_one (by norm_num : (0 : ℝ) ≤ (120 : ℝ))
  have hδ120_pos : 0 < δ ^ (120 : ℝ) := Real.rpow_pos_of_pos hδ_pos _
  have hIpd_nonneg : 0 ≤ (IpPaper p) ^ d := pow_nonneg hIp_nonneg d
  have hn_paper' : (IpPaper p) ^ d / δ ^ (120 : ℝ) ≤ (n : ℝ) := by
    simpa [Real.rpow_natCast] using hn_paper
  have hIpd_le_div : (IpPaper p) ^ d ≤ (IpPaper p) ^ d / δ ^ (120 : ℝ) := by
    have hinv_ge : (1 : ℝ) ≤ (δ ^ (120 : ℝ))⁻¹ := by
      have := one_div_le_one_div_of_le hδ120_pos hδ120_le_one
      simpa [one_div] using this
    simpa [div_eq_mul_inv, mul_assoc] using
      (mul_le_mul_of_nonneg_left hinv_ge hIpd_nonneg)
  have hIpd_le_n : (IpPaper p) ^ d ≤ (n : ℝ) := le_trans hIpd_le_div hn_paper'
  have hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)) :=
    hn_large_of_n_ge_IpPaper_pow (p := p) (n := n) (d := d) hp_pos hp_lt_one hd_pos hIpd_le_n

  -- Center `f` and translate `ψ`.
  have : Nonempty (Slice n r) :=
    Fintype.card_pos_iff.mp (card_slice_pos (n := n) (m := r) hrn)
  let μ : ℝ := avg f
  let f0 : Slice n r → ℝ := CenteredSlice.centered f
  let ψμ : ℝ → ℝ := CenteredSlice.translateByAvg f ψ
  have hψμ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψμ := by
    simpa [ψμ] using (CenteredSlice.translate_lipschitzWith (f := f) hψ)
  have hVar0 : avg (fun S : Slice n r => f0 S ^ 2) - (avg f0) ^ 2 ≤ 1 := by
    simpa [f0] using (CenteredSlice.var_centered_le_one_of_var_le_one (f := f) hVar)
  have h_low_influence0 :
      ∀ i : Fin n, sliceInfluence (n := n) (r := r) f0 i ≤ τslice := by
    simpa [f0] using (CenteredSlice.sliceInfluence_le_of_centered (f := f) (τ := τslice) h_low_influence)
  have hdeg0 : ∀ s : ℕ, d < s → degreeProj s f0 = 0 := by
    have hr_pos : 0 < r := by
      exact Invariance.FKMW.CenteredSlice.r_pos_of_prob_ratio (n := n) (r := r) hn_pos hp hp_pos
    have hr_lt_n : r < n := by
      exact Invariance.FKMW.CenteredSlice.r_lt_n_of_prob_ratio (n := n) (r := r) hn_pos hp hp_lt_one
    have hdeg' : ∀ s : ℕ, d < s → @degreeProj n r (instDecidableEqFin n) s f = 0 := by
      intro s hs
      simpa using hdeg s hs
    simpa [f0] using
      (CenteredSlice.degreeProj_vanish_of_centered (f := f) (d := d)
        (hr := hr_pos) (hrn := hr_lt_n)
        (hdeg := hdeg'))

  -- Rewrite the target LHS into the centered+translated form.
  have hhe0 :
      harmonicExtension (n := n) (r := r) f0 =
        fun x => harmonicExtension (n := n) (r := r) f x - μ := by
    simpa [f0, μ] using
      (CenteredSlice.harmonicExtension_centered_eq_sub_avg (hrn := hrn) (f := f))
  have hcube_shift :
      cubeMeanP n p (fun x => ψμ (harmonicExtensionBool (n := n) (r := r) f0 x)) =
        cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) := by
    simpa [f0, ψμ, μ] using
      (CenteredSlice.cubeMeanP_translate_centered_eq (hrn := hrn) (p := p) (f := f) (ψ := ψ))
  have hgauss_shift :
      gaussianMeanP n p (fun z => ψμ (harmonicExtension (n := n) (r := r) f0 z)) =
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z)) := by
    simpa [f0, ψμ, μ] using
      (CenteredSlice.gaussianMeanP_translate_centered_eq (hrn := hrn) (p := p) (f := f) (ψ := ψ))

  -- The cube↔Gaussian bound via the sum of influences
  -- (`abs_cubeMeanP_sub_gaussianMeanP_le_chooseM_sumInfluence_of_lowDegree_of_sliceInfluence`)
  -- at `k = kFromSigma δ`.
  set k : ℕ := Invariance.FKMW.kFromSigma δ
  have hbridge :
      let τcube : ℝ := τcubeCCC2016 n p d τslice
      let T : ℝ := (d : ℝ) / (p * (1 - p)) * (10 : ℝ)
      |cubeMeanP n p (fun x => ψμ (harmonicExtensionBool (n := n) (r := r) f0 x)) -
            gaussianMeanP n p (fun z => ψμ (harmonicExtension (n := n) (r := r) f0 z))|
        ≤ (cubeGaussianSumChooseMData (n := n) (r := r) p f0 d τcube T k).rhs C := by
    simpa [k] using
      (abs_cubeMeanP_sub_gaussianMeanP_le_chooseM_sumInfluence_of_lowDegree_of_sliceInfluence
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f0)
        (d := d) (hd := by simpa [harmonicExtensionDegree] using hd)
        (hdeg := hdeg0)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large)
        (hVar := hVar0)
        (τslice := τslice) (h_low_influence := h_low_influence0)
        (ψ := ψμ) (C := C) (hC_pos := hC_pos) (hψ := hψμ)
        (k := k) (hd_pos := hd_pos))

  -- Bound the second-moment term `E2 ≤ 9`.
  have hE2_le :
      let E2 : ℝ :=
        cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f0 x) ^ 2) +
          gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f0 z) ^ (2 : ℕ))
      E2 ≤ (9 : ℝ) := by
    intro E2
    have hcube2 :
        cubeMeanP n p (fun x : Fin n → Bool =>
            (harmonicExtensionBool (n := n) (r := r) (fun S => f S - avg f) x) ^ 2) ≤ (5 : ℝ) :=
      cubeMeanP_harmonicExtensionBool_sub_avg_sq_le_five
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large) (hVar := hVar)
    have hgauss2 :
        gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) (fun S => f S - avg f) z) ^ 2) ≤ (4 : ℝ) := by
      -- This is `gaussianMean_scaled... ≤ 4` rewritten back into `gaussianMeanP`.
      have hscaled :=
        gaussianMean_scaled_harmonicExtension_sub_avg_sq_le_four
          (n := n) (r := r)
          (hrn := hrn) (hn_pos := hn_pos)
          (f := f) (d := d) (hdeg := hdeg)
          (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
          (hn_large := hn_large) (hVar := hVar)
      have hEq :
          gaussianMeanP n p (fun x =>
              (harmonicExtension (n := n) (r := r) (fun S => f S - avg f) x) ^ 2) =
            Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
              (harmonicExtension (n := n) (r := r) (fun S => f S - avg f)
                (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ 2) := by
        simpa using
          (gaussianMeanP_harmonicExtension_sq_eq_gaussianMean_scaled_sq
            (n := n) (r := r) (f := fun S => f S - avg f) (p := p))
      simpa [hEq] using hscaled
    have hf0 : f0 = fun S => f S - avg f := by rfl
    have hsum : E2 ≤ (5 : ℝ) + 4 := by
      dsimp [E2]
      simpa [hf0] using add_le_add hcube2 hgauss2
    norm_num at hsum ⊢
    exact hsum

  -- The quantities appearing in that bound.
  let τcube : ℝ := τcubeCCC2016 n p d τslice
  let T : ℝ := (d : ℝ) / (p * (1 - p)) * (10 : ℝ)
  let K3 : ℝ := cubeGaussianChooseMK3 k
  let A : ℝ :=
    K3 * cubeGaussianKernelFactor p *
      (Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube * T)
  let E2 : ℝ :=
    cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f0 x) ^ 2) +
      gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f0 z) ^ (2 : ℕ))

  have hraw_centered :
      |cubeMeanP n p (fun x => ψμ (harmonicExtensionBool (n := n) (r := r) f0 x)) -
            gaussianMeanP n p (fun z => ψμ (harmonicExtension (n := n) (r := r) f0 z))|
        ≤
        (2 * C * (LipschitzSmoothApprox1D.mollifierBump k).rOut) + C * A + 2 * C * Real.sqrt (A * E2) := by
    simpa only [τcube, T, K3, A, E2, cubeGaussianSumChooseMData,
      CubeGaussianSumChooseMData.rhs, CubeGaussianSumChooseMData.a,
      CubeGaussianSumChooseMData.k3, CubeGaussianSumChooseMData.secondMoment,
      cubeGaussianChooseMRhs, cubeGaussianChooseMOffset, cubeGaussianChooseMK3,
      cubeGaussianKernelFactor, cubeGaussianSecondMomentBudget, mollifierI3]
      using hbridge

  have hraw :
      |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
            gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
        ≤
        (2 * C * (LipschitzSmoothApprox1D.mollifierBump k).rOut) + C * A + 2 * C * Real.sqrt (A * E2) := by
    simpa [hcube_shift, hgauss_shift] using hraw_centered

  have hE2_nonneg : 0 ≤ E2 := by
    have h1 :
        0 ≤ cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f0 x) ^ 2) := by
      unfold cubeMeanP
      refine Finset.sum_nonneg ?_
      intro x _hx
      exact mul_nonneg (sq_nonneg _) (cubeWeight_nonneg n p hp_pos hp_lt_one x)
    have h2 :
        0 ≤ gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f0 z) ^ (2 : ℕ)) := by
      simp [gaussianMeanP, Gaussian.gaussianMean]
      refine MeasureTheory.integral_nonneg ?_
      intro _z
      exact sq_nonneg _
    exact add_nonneg h1 h2

  have hE2_le9 : E2 ≤ (9 : ℝ) := by
    simpa [E2] using hE2_le

  have hsqrtE2_le3 : Real.sqrt E2 ≤ (3 : ℝ) := by
    have : E2 ≤ (3 : ℝ) ^ 2 := by simpa using (le_trans hE2_le9 (by norm_num : (9 : ℝ) ≤ (3 : ℝ) ^ 2))
    have h3 : 0 ≤ (3 : ℝ) := by norm_num
    exact (Real.sqrt_le_left h3).2 (by
      have hE2_nonneg' : 0 ≤ E2 := hE2_nonneg
      simpa [pow_two, Real.sq_sqrt hE2_nonneg'] using this)

  -- Bound the mollification radius term using `kFromSigma` at `σ = δ`.
  have hrOut_le : (LipschitzSmoothApprox1D.mollifierBump k).rOut ≤ (δ ^ (2 : ℕ)) / 128 := by
    simpa [k] using (rOut_kFromSigma_le_sigma_sq_div_128 (σ := δ) hδ_pos)
  have hδ2_le_δ : (δ ^ (2 : ℕ) : ℝ) ≤ δ := by
    have hδ_nonneg' : 0 ≤ δ := le_of_lt hδ_pos
    have := pow_le_pow_of_le_one hδ_nonneg' hδ_le_one (show (1 : ℕ) ≤ 2 by decide)
    simpa [pow_one] using this

  -- It remains to bound `C * A + 2 * C * sqrt(A*E2)` in the paper regime by `Cp(p) * C * δ`.

  -- Define the `p`-dependent constant we will use to absorb `A` and `sqrt(A*E2)`.
  have hIp_big : (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60) := by
    simpa [Ip] using hIpPaper_big p
  have hτslice_nonneg : 0 ≤ τslice :=
    tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence

  -- Kernel-derivative constant for bounding `K3`.
  let I0 : ℝ := ∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|
  let K3coeff : ℝ := ((130 : ℝ) ^ (3 : ℕ)) * I0 / 6
  let K3const : ℝ := max 1 K3coeff

  -- `K3 ≤ K3const * (δ⁻¹)^6`.
  have hK3_le : K3 ≤ K3const * (δ⁻¹ ^ (6 : ℕ)) := by
    have hI_le :
        (∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) ≤
          ((130 : ℝ) ^ (3 : ℕ)) * (δ⁻¹ ^ (6 : ℕ)) * I0 := by
      simpa [k, I0, mul_assoc, mul_left_comm, mul_comm] using
        (integral_abs_iteratedDeriv_three_mollifierKernel_kFromSigma_le (σ := δ) hδ_pos hδ_le_one)
    have h6_nonneg : (0 : ℝ) ≤ (6 : ℝ) := by norm_num
    have hdiv :
        ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) / 6) ≤
          K3coeff * (δ⁻¹ ^ (6 : ℕ)) := by
      have h' :
          ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) / 6) ≤
            ((((130 : ℝ) ^ (3 : ℕ)) * (δ⁻¹ ^ (6 : ℕ)) * I0) / 6) := by
        exact div_le_div_of_nonneg_right hI_le h6_nonneg
      have hsimp :
          ((((130 : ℝ) ^ (3 : ℕ)) * (δ⁻¹ ^ (6 : ℕ)) * I0) / 6) =
            K3coeff * (δ⁻¹ ^ (6 : ℕ)) := by
        dsimp [K3coeff]
        ring
      exact le_trans h' (le_of_eq hsimp)
    have hmax1 :
        max 1 ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) / 6) ≤
          max 1 (K3coeff * (δ⁻¹ ^ (6 : ℕ))) :=
      max_le_max_left 1 hdiv
    have hK3coeff_le : K3coeff ≤ K3const := by
      dsimp [K3const]
      exact le_max_right _ _
    have hK3const_ge_one : (1 : ℝ) ≤ K3const := by
      dsimp [K3const]
      exact le_max_left _ _
    have hδinv_le_one : (1 : ℝ) ≤ δ⁻¹ := by
      have := one_div_le_one_div_of_le hδ_pos hδ_le_one
      simpa [one_div] using this
    have hδinv6_ge_one : (1 : ℝ) ≤ (δ⁻¹ ^ (6 : ℕ) : ℝ) := by
      have : (1 : ℝ) ^ (6 : ℕ) ≤ (δ⁻¹ : ℝ) ^ (6 : ℕ) :=
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) hδinv_le_one 6
      simpa using this
    have hδinv6_nonneg : 0 ≤ (δ⁻¹ ^ (6 : ℕ) : ℝ) := by positivity
    have h1_le : (1 : ℝ) ≤ K3const * (δ⁻¹ ^ (6 : ℕ)) := by
      calc
        (1 : ℝ) ≤ (1 : ℝ) * (δ⁻¹ ^ (6 : ℕ)) := by simpa using hδinv6_ge_one
        _ ≤ K3const * (δ⁻¹ ^ (6 : ℕ)) := by
          gcongr
    have hmul_le :
        K3coeff * (δ⁻¹ ^ (6 : ℕ)) ≤ K3const * (δ⁻¹ ^ (6 : ℕ)) := by
      exact mul_le_mul_of_nonneg_right hK3coeff_le hδinv6_nonneg
    have hmax2 :
        max 1 (K3coeff * (δ⁻¹ ^ (6 : ℕ))) ≤ K3const * (δ⁻¹ ^ (6 : ℕ)) :=
      (max_le_iff).2 ⟨h1_le, hmul_le⟩
    dsimp [K3]
    exact le_trans hmax1 hmax2

  -- `sqrt(((replaceOnK p)^2)^d) = (replaceOnK p)^d`.
  have hsqrtρ_eq : Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) = (replaceOnK p) ^ d := by
    have hρ_nonneg : 0 ≤ replaceOnK p :=
      le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) (one_le_replaceOnK (p0 := p))
    have hρd_nonneg : 0 ≤ (replaceOnK p) ^ d := pow_nonneg hρ_nonneg d
    have hpow :
        ((replaceOnK p) ^ (2 : ℕ)) ^ d = ((replaceOnK p) ^ d) ^ (2 : ℕ) := by
      calc
        ((replaceOnK p) ^ (2 : ℕ)) ^ d = (replaceOnK p) ^ (2 * d) := by
          simpa using (pow_mul (replaceOnK p) 2 d).symm
        _ = (replaceOnK p) ^ (d * 2) := by simp [Nat.mul_comm]
        _ = ((replaceOnK p) ^ d) ^ (2 : ℕ) := by
          simpa using (pow_mul (replaceOnK p) d 2)
    calc
      Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) = Real.sqrt (((replaceOnK p) ^ d) ^ (2 : ℕ)) := by
        simp [hpow]
      _ = (replaceOnK p) ^ d := by
        simpa using (Real.sqrt_sq hρd_nonneg)

  -- `(replaceOnK p)^d ≤ Ip^(d/12)`.
  have hρpow_le : (replaceOnK p) ^ d ≤ Ip ^ ((d : ℝ) / 12) := by
    have h := replaceOnK_rpow_d_le_Ip_rpow_d_div_twelve (p := p) (Ip := Ip) (d := d) hIp_nonneg hIp_big
    simpa [Real.rpow_natCast] using h

  -- `d ≤ Ip^(d/60)`.
  have hd_le_Ip : (d : ℝ) ≤ Ip ^ ((d : ℝ) / 60) :=
    d_le_Ip_rpow_d_div_sixty (p := p) (Ip := Ip) (d := d) hIp_ge_one hIp_big

  -- Bound `d/n`.
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hδ120_pos : 0 < (δ ^ (120 : ℝ)) := Real.rpow_pos_of_pos hδ_pos _
  have hIpd_pos : 0 < Ip ^ (d : ℝ) := Real.rpow_pos_of_pos hIp_pos _
  have h1n_le : (1 : ℝ) / (n : ℝ) ≤ (δ ^ (120 : ℝ)) / (Ip ^ (d : ℝ)) := by
    have ha_pos : 0 < Ip ^ (d : ℝ) / δ ^ (120 : ℝ) := by positivity
    have := one_div_le_one_div_of_le ha_pos hn_paper
    simpa [one_div, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  have hd_over_n_le :
      (d : ℝ) / (n : ℝ) ≤ (δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60)) := by
    have hdn : (d : ℝ) / (n : ℝ) = (d : ℝ) * ((1 : ℝ) / (n : ℝ)) := by
      simp [div_eq_mul_inv]
    have hdn_le1 :
        (d : ℝ) / (n : ℝ) ≤ (d : ℝ) * ((δ ^ (120 : ℝ)) / (Ip ^ (d : ℝ))) := by
      have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
      have := mul_le_mul_of_nonneg_left h1n_le hd_nonneg
      simpa [hdn, mul_assoc] using this
    have hδIp_nonneg : 0 ≤ (δ ^ (120 : ℝ)) / (Ip ^ (d : ℝ)) := by
      exact div_nonneg (le_of_lt hδ120_pos) (le_of_lt hIpd_pos)
    have hdn_le2 :
        (d : ℝ) * ((δ ^ (120 : ℝ)) / (Ip ^ (d : ℝ))) ≤
          (Ip ^ ((d : ℝ) / 60)) * ((δ ^ (120 : ℝ)) / (Ip ^ (d : ℝ))) := by
      exact mul_le_mul_of_nonneg_right hd_le_Ip hδIp_nonneg
    have hdn_le3 :
        (d : ℝ) / (n : ℝ) ≤
          (Ip ^ ((d : ℝ) / 60)) * ((δ ^ (120 : ℝ)) / (Ip ^ (d : ℝ))) := le_trans hdn_le1 hdn_le2
    have hIp_pow :
        (Ip ^ ((d : ℝ) / 60)) / (Ip ^ (d : ℝ)) = Ip ^ (-(59 : ℝ) * (d : ℝ) / 60) := by
      calc
        (Ip ^ ((d : ℝ) / 60)) / (Ip ^ (d : ℝ)) = Ip ^ ((d : ℝ) / 60 - (d : ℝ)) := by
          simpa using (Real.rpow_sub hIp_pos ((d : ℝ) / 60) (d : ℝ)).symm
        _ = Ip ^ (-(59 : ℝ) * (d : ℝ) / 60) := by
          have hexp : (d : ℝ) / 60 - (d : ℝ) = (-(59 : ℝ) * (d : ℝ) / 60) := by ring
          simp [hexp]
    have :
        (Ip ^ ((d : ℝ) / 60)) * ((δ ^ (120 : ℝ)) / (Ip ^ (d : ℝ))) =
          (δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60)) := by
      calc
        (Ip ^ ((d : ℝ) / 60)) * ((δ ^ (120 : ℝ)) / (Ip ^ (d : ℝ))) =
            ((Ip ^ ((d : ℝ) / 60)) * (δ ^ (120 : ℝ))) / (Ip ^ (d : ℝ)) := by
              simpa [mul_assoc] using
                (mul_div_assoc (Ip ^ ((d : ℝ) / 60)) (δ ^ (120 : ℝ)) (Ip ^ (d : ℝ))).symm
        _ = ((δ ^ (120 : ℝ)) * (Ip ^ ((d : ℝ) / 60))) / (Ip ^ (d : ℝ)) := by
              ac_rfl
        _ = (δ ^ (120 : ℝ)) * ((Ip ^ ((d : ℝ) / 60)) / (Ip ^ (d : ℝ))) := by
              simpa [mul_assoc] using
                (mul_div_assoc (δ ^ (120 : ℝ)) (Ip ^ ((d : ℝ) / 60)) (Ip ^ (d : ℝ)))
        _ = (δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60)) := by
              simpa using congrArg (fun t => (δ ^ (120 : ℝ)) * t) hIp_pow
    exact le_trans hdn_le3 (le_of_eq this)

  -- Bound `τcube`.
  have hτcube_raw :
      τcube ≤ (20 / (p * (1 - p))) * τslice + (40 / (p * (1 - p))) * ((d : ℝ) / n) :=
    tauCubeCCC2016_le (n := n) (p := p) (τslice := τslice) (d := d)
      hn_pos hp_pos hp_lt_one hτslice_nonneg hn_large
  have hIp_pow_le :
      Ip ^ (-(d : ℝ)) ≤ Ip ^ (-(59 : ℝ) * (d : ℝ) / 60) := by
    have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
    have hcoeff : (-1 : ℝ) ≤ (-(59 : ℝ) / 60) := by norm_num
    have : (-1 : ℝ) * (d : ℝ) ≤ (-(59 : ℝ) / 60) * (d : ℝ) := by
      exact mul_le_mul_of_nonneg_right hcoeff hd_nonneg
    have : (-(d : ℝ)) ≤ (-(59 : ℝ) * (d : ℝ) / 60) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    exact Real.rpow_le_rpow_of_exponent_le hIp_ge_one this
  have hτcube_le :
      τcube ≤ (60 / (p * (1 - p))) * (δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60)) := by
    have hτ1 : (20 / (p * (1 - p))) * τslice ≤
        (20 / (p * (1 - p))) * ((δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60))) := by
      have hτ' : τslice ≤ (δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60)) := by
        have hδ120_nonneg : 0 ≤ (δ ^ (120 : ℝ)) := le_of_lt hδ120_pos
        have : Ip ^ (-(d : ℝ)) * (δ ^ (120 : ℝ)) ≤ (δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60)) := by
          have := mul_le_mul_of_nonneg_left hIp_pow_le hδ120_nonneg
          simpa [mul_assoc, mul_left_comm, mul_comm] using this
        exact le_trans hτ_paper (le_trans this (by simp [mul_comm]))
      have hcoef_nonneg : 0 ≤ (20 / (p * (1 - p)) : ℝ) := by
        have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
        have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
        have : 0 < (20 / (p * (1 - p)) : ℝ) := div_pos (by norm_num) hp1p_pos
        exact le_of_lt this
      exact mul_le_mul_of_nonneg_left hτ' hcoef_nonneg
    have hτ2 : (40 / (p * (1 - p))) * ((d : ℝ) / n) ≤
        (40 / (p * (1 - p))) * ((δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60))) := by
      have hcoef_nonneg : 0 ≤ (40 / (p * (1 - p)) : ℝ) := by
        have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
        have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
        have : 0 < (40 / (p * (1 - p)) : ℝ) := div_pos (by norm_num) hp1p_pos
        exact le_of_lt this
      exact mul_le_mul_of_nonneg_left hd_over_n_le hcoef_nonneg
    have hsum :
        (20 / (p * (1 - p))) * ((δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60))) +
            (40 / (p * (1 - p))) * ((δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60))) =
          (60 / (p * (1 - p))) * (δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60)) := by ring
    have hsum_le :
        (20 / (p * (1 - p))) * ((δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60))) +
            (40 / (p * (1 - p))) * ((δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60))) ≤
          (60 / (p * (1 - p))) * (δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60)) :=
      le_of_eq hsum
    have hsum_le' := le_trans (add_le_add hτ1 hτ2) hsum_le
    exact le_trans hτcube_raw hsum_le'

  -- `sqrt τcube` bound.
  have hsqrtτcube_le :
      Real.sqrt τcube ≤
        Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120)) := by
    have hmain : Real.sqrt τcube ≤ Real.sqrt ((60 / (p * (1 - p))) * (δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60))) :=
      Real.sqrt_le_sqrt hτcube_le
    have hsqrtIp :
        Real.sqrt (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60)) = Ip ^ (-(59 : ℝ) * (d : ℝ) / 120) := by
      rw [Real.sqrt_eq_rpow]
      calc
        (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60)) ^ (1 / (2 : ℝ)) =
            Ip ^ ((-(59 : ℝ) * (d : ℝ) / 60) * (1 / (2 : ℝ))) := by
              simpa using
                (Real.rpow_mul (hx := hIp_nonneg) (x := Ip) (y := (-(59 : ℝ) * (d : ℝ) / 60)) (z := (1 / (2 : ℝ)))).symm
        _ = Ip ^ (-(59 : ℝ) * (d : ℝ) / 120) := by ring_nf
    have hsqrtδ120 : Real.sqrt (δ ^ (120 : ℝ)) = (δ ^ (60 : ℕ) : ℝ) := by
      -- `sqrt(δ^120) = δ^60`.
      rw [Real.sqrt_eq_rpow]
      calc
        (δ ^ (120 : ℝ)) ^ (1 / (2 : ℝ)) = δ ^ ((120 : ℝ) * (1 / (2 : ℝ))) := by
          simpa using
            (Real.rpow_mul (hx := le_of_lt hδ_pos) (x := δ) (y := (120 : ℝ)) (z := (1 / (2 : ℝ)))).symm
        _ = δ ^ (60 : ℝ) := by
              have : (120 : ℝ) * (1 / (2 : ℝ)) = (60 : ℝ) := by norm_num
              rw [this]
        _ = (δ ^ (60 : ℕ) : ℝ) := by simp
    have hcoef_nonneg : 0 ≤ (60 / (p * (1 - p)) : ℝ) := by
      have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
      have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
      have : 0 < (60 / (p * (1 - p)) : ℝ) := div_pos (by norm_num) hp1p_pos
      exact le_of_lt this
    have hδ120_nonneg : 0 ≤ (δ ^ (120 : ℝ) : ℝ) := le_of_lt hδ120_pos
    have hsqrt_prod :
        Real.sqrt ((60 / (p * (1 - p))) * (δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60))) =
          Real.sqrt (60 / (p * (1 - p))) * Real.sqrt (δ ^ (120 : ℝ)) * Real.sqrt (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60)) := by
      calc
        Real.sqrt ((60 / (p * (1 - p))) * (δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60))) =
            Real.sqrt ((60 / (p * (1 - p))) * ((δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60)))) := by ring_nf
        _ = Real.sqrt (60 / (p * (1 - p))) *
              (Real.sqrt (δ ^ (120 : ℝ)) * Real.sqrt (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60))) := by
              rw [Real.sqrt_mul hcoef_nonneg, Real.sqrt_mul hδ120_nonneg]
        _ = Real.sqrt (60 / (p * (1 - p))) * Real.sqrt (δ ^ (120 : ℝ)) * Real.sqrt (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60)) := by ring
    have hEq :
        Real.sqrt ((60 / (p * (1 - p))) * (δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60))) =
          Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120)) := by
      calc
        Real.sqrt ((60 / (p * (1 - p))) * (δ ^ (120 : ℝ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60))) =
            Real.sqrt (60 / (p * (1 - p))) * Real.sqrt (δ ^ (120 : ℝ)) * Real.sqrt (Ip ^ (-(59 : ℝ) * (d : ℝ) / 60)) :=
          hsqrt_prod
        _ = Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120)) := by
          rw [hsqrtδ120, hsqrtIp]
    exact le_trans hmain (le_of_eq hEq)

  -- Bound `T`.
  have hT_le : T ≤ (10 / (p * (1 - p))) * (Ip ^ ((d : ℝ) / 60)) := by
    dsimp [T]
    have hcoef_nonneg : 0 ≤ (10 / (p * (1 - p)) : ℝ) := by
      have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
      have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
      have : 0 < (10 / (p * (1 - p)) : ℝ) := div_pos (by norm_num) hp1p_pos
      exact le_of_lt this
    have := mul_le_mul_of_nonneg_left hd_le_Ip hcoef_nonneg
    simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using this

  -- Define `Aconst(p)` and bound `A ≤ Aconst * δ^54`.
  let Aconst : ℝ :=
    K3const * ((1 / Real.sqrt (p * (1 - p))) + 3) *
      (Real.sqrt (60 / (p * (1 - p))) * (10 / (p * (1 - p))))
  have hAconst_nonneg : 0 ≤ Aconst := by
    dsimp [Aconst]
    have hK3const_nonneg : 0 ≤ K3const := by dsimp [K3const]; positivity
    have h0 : 0 ≤ (1 / Real.sqrt (p * (1 - p)) + 3 : ℝ) := by
      have : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by positivity
      positivity
    have hsqrt_nonneg : 0 ≤ (Real.sqrt (60 / (p * (1 - p)) : ℝ)) := by positivity
    have h10_nonneg : 0 ≤ (10 / (p * (1 - p)) : ℝ) := by
      have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
      have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
      have : 0 < (10 / (p * (1 - p)) : ℝ) := div_pos (by norm_num) hp1p_pos
      exact le_of_lt this
    have hthird_nonneg : 0 ≤ Real.sqrt (60 / (p * (1 - p)) : ℝ) * (10 / (p * (1 - p)) : ℝ) :=
      mul_nonneg hsqrt_nonneg h10_nonneg
    exact mul_nonneg (mul_nonneg hK3const_nonneg h0) hthird_nonneg
  have hδ54_id : (δ⁻¹ ^ (6 : ℕ) : ℝ) * (δ ^ (60 : ℕ) : ℝ) = (δ ^ (54 : ℕ) : ℝ) := by
    have hδ_ne : (δ : ℝ) ≠ 0 := ne_of_gt hδ_pos
    have hpow : (δ ^ (60 : ℕ) : ℝ) = (δ ^ (6 : ℕ) : ℝ) * (δ ^ (54 : ℕ) : ℝ) := by
      simpa using (pow_add δ 6 54)
    have hδ6_ne : (δ ^ (6 : ℕ) : ℝ) ≠ 0 := pow_ne_zero 6 hδ_ne
    calc
      (δ⁻¹ ^ (6 : ℕ) : ℝ) * (δ ^ (60 : ℕ) : ℝ)
          = (δ ^ (6 : ℕ) : ℝ)⁻¹ * (δ ^ (60 : ℕ) : ℝ) := by simp [inv_pow]
      _ = (δ ^ (6 : ℕ) : ℝ)⁻¹ * ((δ ^ (6 : ℕ) : ℝ) * (δ ^ (54 : ℕ) : ℝ)) := by simp [hpow]
      _ = (δ ^ (54 : ℕ) : ℝ) := by
            field_simp [hδ6_ne]
  have hIp_exp_le_one :
      (Ip ^ ((d : ℝ) / 12)) * (Ip ^ ((d : ℝ) / 60)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120)) ≤ 1 := by
    have hexp :
        (d : ℝ) / 12 + (d : ℝ) / 60 + (-(59 : ℝ) * (d : ℝ) / 120) = (-(47 : ℝ) * (d : ℝ) / 120) := by ring
    have hneg : (-(47 : ℝ) * (d : ℝ) / 120) ≤ 0 := by
      have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hd_nonneg
    have hpowle : Ip ^ (-(47 : ℝ) * (d : ℝ) / 120) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hIp_ge_one hneg
    have hab :
        (Ip ^ ((d : ℝ) / 12)) * (Ip ^ ((d : ℝ) / 60)) = Ip ^ (((d : ℝ) / 12) + (d : ℝ) / 60) := by
      simpa using (Real.rpow_add hIp_pos ((d : ℝ) / 12) ((d : ℝ) / 60)).symm
    have hmul :
        (Ip ^ ((d : ℝ) / 12)) * (Ip ^ ((d : ℝ) / 60)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120)) =
          Ip ^ (((d : ℝ) / 12) + (d : ℝ) / 60 + (-(59 : ℝ) * (d : ℝ) / 120)) := by
      calc
        (Ip ^ ((d : ℝ) / 12)) * (Ip ^ ((d : ℝ) / 60)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120)) =
            ((Ip ^ ((d : ℝ) / 12)) * (Ip ^ ((d : ℝ) / 60))) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120)) := by
              simp [mul_assoc]
        _ = (Ip ^ (((d : ℝ) / 12) + (d : ℝ) / 60)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120)) := by
              simp [hab]
        _ = Ip ^ ((((d : ℝ) / 12) + (d : ℝ) / 60) + (-(59 : ℝ) * (d : ℝ) / 120)) := by
              simpa using
                (Real.rpow_add hIp_pos (((d : ℝ) / 12) + (d : ℝ) / 60) (-(59 : ℝ) * (d : ℝ) / 120)).symm
        _ = Ip ^ (((d : ℝ) / 12) + (d : ℝ) / 60 + (-(59 : ℝ) * (d : ℝ) / 120)) := by
              simp [add_assoc]
    have :
        (Ip ^ ((d : ℝ) / 12)) * (Ip ^ ((d : ℝ) / 60)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120)) =
          Ip ^ (-(47 : ℝ) * (d : ℝ) / 120) := by
      calc
        (Ip ^ ((d : ℝ) / 12)) * (Ip ^ ((d : ℝ) / 60)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120)) =
            Ip ^ (((d : ℝ) / 12) + (d : ℝ) / 60 + (-(59 : ℝ) * (d : ℝ) / 120)) := hmul
        _ = Ip ^ (-(47 : ℝ) * (d : ℝ) / 120) := by
          simpa using congrArg (fun t => Ip ^ t) hexp
    exact le_trans (le_of_eq this) hpowle

  have hA_le : A ≤ Aconst * (δ ^ (54 : ℕ)) := by
    dsimp [A, Aconst]
    have h0 : 0 ≤ (1 / Real.sqrt (p * (1 - p)) + 3 : ℝ) := by
      have : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by positivity
      positivity
    have hδinv_nonneg : 0 ≤ (δ⁻¹ : ℝ) := by
      exact inv_nonneg.mpr (le_of_lt hδ_pos)
    have hδinv6_nonneg : 0 ≤ (δ⁻¹ ^ (6 : ℕ) : ℝ) := pow_nonneg hδinv_nonneg _
    have hK3const_nonneg : 0 ≤ K3const := by dsimp [K3const]; positivity
    have hK3rhs_nonneg : 0 ≤ K3const * (δ⁻¹ ^ (6 : ℕ) : ℝ) := mul_nonneg hK3const_nonneg hδinv6_nonneg
    have hρ_le' : Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) ≤ Ip ^ ((d : ℝ) / 12) := by
      simpa [hsqrtρ_eq] using hρpow_le
    have hτ_le' :
        Real.sqrt τcube ≤ Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120)) :=
      hsqrtτcube_le
    have hmain :
        K3 * (1 / Real.sqrt (p * (1 - p)) + 3) *
            (Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube * T) ≤
          (K3const * (δ⁻¹ ^ (6 : ℕ))) * (1 / Real.sqrt (p * (1 - p)) + 3) *
            ((Ip ^ ((d : ℝ) / 12)) *
              ((Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120))) *
                ((10 / (p * (1 - p))) * (Ip ^ ((d : ℝ) / 60))))) := by
      have hfac1 :
          K3 * (1 / Real.sqrt (p * (1 - p)) + 3) ≤
            (K3const * (δ⁻¹ ^ (6 : ℕ))) * (1 / Real.sqrt (p * (1 - p)) + 3) := by
        have := mul_le_mul_of_nonneg_right hK3_le h0
        simpa [mul_assoc] using this
      have hsqrtτ_nonneg : 0 ≤ Real.sqrt τcube := by positivity
      have hsqrtρ_nonneg : 0 ≤ Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) := by positivity
      have hT_nonneg : 0 ≤ T := by
        have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
        have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
        have hp1p_nonneg : 0 ≤ p * (1 - p) := le_of_lt hp1p_pos
        have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
        dsimp [T]
        exact mul_nonneg (div_nonneg hd_nonneg hp1p_nonneg) (by norm_num)
      have hτT :
          Real.sqrt τcube * T ≤
            (Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120))) *
              ((10 / (p * (1 - p))) * (Ip ^ ((d : ℝ) / 60))) := by
        have hb_nonneg :
            0 ≤ (Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120)) : ℝ) := by
          positivity
        have := mul_le_mul hτ_le' hT_le hT_nonneg hb_nonneg
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
      have hprod :
          Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube * T ≤
            (Ip ^ ((d : ℝ) / 12)) *
              ((Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120))) *
                ((10 / (p * (1 - p))) * (Ip ^ ((d : ℝ) / 60)))) := by
        have hstep1 :
            Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * (Real.sqrt τcube * T) ≤
              (Ip ^ ((d : ℝ) / 12)) * (Real.sqrt τcube * T) := by
          exact mul_le_mul_of_nonneg_right hρ_le' (mul_nonneg hsqrtτ_nonneg hT_nonneg)
        have hstep2 :
            (Ip ^ ((d : ℝ) / 12)) * (Real.sqrt τcube * T) ≤
              (Ip ^ ((d : ℝ) / 12)) *
                ((Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120))) *
                  ((10 / (p * (1 - p))) * (Ip ^ ((d : ℝ) / 60)))) := by
          exact mul_le_mul_of_nonneg_left hτT (by positivity)
        have : Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * (Real.sqrt τcube * T) ≤
            (Ip ^ ((d : ℝ) / 12)) *
                ((Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120))) *
                  ((10 / (p * (1 - p))) * (Ip ^ ((d : ℝ) / 60)))) := le_trans hstep1 hstep2
        rw [mul_assoc]
        exact this
      have hprod_nonneg : 0 ≤ Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube * T := by
        have h1 : 0 ≤ Real.sqrt (((replaceOnK p) ^ (2 : ℕ)) ^ d) * Real.sqrt τcube :=
          mul_nonneg hsqrtρ_nonneg hsqrtτ_nonneg
        exact mul_nonneg h1 hT_nonneg
      have hb_nonneg :
          0 ≤ (K3const * (δ⁻¹ ^ (6 : ℕ)) : ℝ) * (1 / Real.sqrt (p * (1 - p)) + 3) := by
        exact mul_nonneg hK3rhs_nonneg h0
      have := mul_le_mul hfac1 hprod hprod_nonneg hb_nonneg
      exact this
    have hδ54 :
        (δ⁻¹ ^ (6 : ℕ) : ℝ) * (δ ^ (60 : ℕ) : ℝ) = (δ ^ (54 : ℕ) : ℝ) := hδ54_id
    -- Drop the `Ip` factors, whose product is at most `1` by `hIp_exp_le_one`, and cancel the
    -- `δ` exponents with `hδ54_id`.
    have hδinv_nonneg : 0 ≤ (δ⁻¹ : ℝ) := by
      exact inv_nonneg.mpr (le_of_lt hδ_pos)
    have hδinv6_nonneg' : 0 ≤ (δ⁻¹ ^ (6 : ℕ) : ℝ) := pow_nonneg hδinv_nonneg _
    have hδ60_nonneg : 0 ≤ (δ ^ (60 : ℕ) : ℝ) := pow_nonneg (le_of_lt hδ_pos) _
    have hIp_nonneg' : 0 ≤ Ip := le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) hIp_ge_one
    have hIp_part_nonneg :
        0 ≤ (Ip ^ ((d : ℝ) / 12)) * (Ip ^ ((d : ℝ) / 60)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120)) := by
      have h1 : 0 ≤ Ip ^ ((d : ℝ) / 12) := Real.rpow_nonneg hIp_nonneg' _
      have h2 : 0 ≤ Ip ^ ((d : ℝ) / 60) := Real.rpow_nonneg hIp_nonneg' _
      have h3 : 0 ≤ Ip ^ (-(59 : ℝ) * (d : ℝ) / 120) := Real.rpow_nonneg hIp_nonneg' _
      exact mul_nonneg (mul_nonneg h1 h2) h3
    have hIp_part_le :
        (Ip ^ ((d : ℝ) / 12)) * (Ip ^ ((d : ℝ) / 60)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120)) ≤ 1 :=
      hIp_exp_le_one
    have hdrop :
        (K3const * (δ⁻¹ ^ (6 : ℕ))) * (1 / Real.sqrt (p * (1 - p)) + 3) *
            ((Ip ^ ((d : ℝ) / 12)) *
              ((Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120))) *
                ((10 / (p * (1 - p))) * (Ip ^ ((d : ℝ) / 60))))) ≤
          (K3const * (δ⁻¹ ^ (6 : ℕ))) * (1 / Real.sqrt (p * (1 - p)) + 3) *
            ((Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ))) * (10 / (p * (1 - p)))) := by
      -- Coarse bound: the `Ip`-product is at most `1`.
      have hcoef_nonneg :
          0 ≤ (K3const * (δ⁻¹ ^ (6 : ℕ)) : ℝ) * (1 / Real.sqrt (p * (1 - p)) + 3) :=
        mul_nonneg hK3rhs_nonneg h0
      have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
      have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
      have h10_nonneg : 0 ≤ (10 / (p * (1 - p)) : ℝ) := by
        have : 0 < (10 / (p * (1 - p)) : ℝ) := div_pos (by norm_num) hp1p_pos
        exact le_of_lt this
      have hsqrt_nonneg : 0 ≤ Real.sqrt (60 / (p * (1 - p)) : ℝ) := by positivity
      have hbase1_nonneg :
          0 ≤ (Real.sqrt (60 / (p * (1 - p)) : ℝ) * (δ ^ (60 : ℕ) : ℝ)) :=
        mul_nonneg hsqrt_nonneg hδ60_nonneg
      have hbase_nonneg :
          0 ≤ ((Real.sqrt (60 / (p * (1 - p)) : ℝ) * (δ ^ (60 : ℕ) : ℝ)) * (10 / (p * (1 - p)) : ℝ)) :=
        mul_nonneg hbase1_nonneg h10_nonneg
      have hbase_mul_ip_le :
          ((Real.sqrt (60 / (p * (1 - p)) : ℝ) * (δ ^ (60 : ℕ) : ℝ)) * (10 / (p * (1 - p)) : ℝ)) *
              ((Ip ^ ((d : ℝ) / 12)) * (Ip ^ ((d : ℝ) / 60)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120))) ≤
            ((Real.sqrt (60 / (p * (1 - p)) : ℝ) * (δ ^ (60 : ℕ) : ℝ)) * (10 / (p * (1 - p)) : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left hIp_part_le hbase_nonneg
        exact le_trans h (le_of_eq (mul_one _))
      have hinner_eq :
          (Ip ^ ((d : ℝ) / 12)) *
              ((Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120))) *
                ((10 / (p * (1 - p))) * (Ip ^ ((d : ℝ) / 60)))) =
            ((Real.sqrt (60 / (p * (1 - p)) : ℝ) * (δ ^ (60 : ℕ) : ℝ)) * (10 / (p * (1 - p)) : ℝ)) *
              ((Ip ^ ((d : ℝ) / 12)) * (Ip ^ ((d : ℝ) / 60)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120))) := by
        exact group_cube_error_factors _ _ _ _ _ _
      have hinner_le :
          (Ip ^ ((d : ℝ) / 12)) *
              ((Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120))) *
                ((10 / (p * (1 - p))) * (Ip ^ ((d : ℝ) / 60)))) ≤
            ((Real.sqrt (60 / (p * (1 - p)) : ℝ) * (δ ^ (60 : ℕ) : ℝ)) * (10 / (p * (1 - p)) : ℝ)) := by
        exact le_trans (le_of_eq hinner_eq) hbase_mul_ip_le
      have := mul_le_mul_of_nonneg_left hinner_le hcoef_nonneg
      exact this
    -- Replace `(δ⁻¹)^6 δ^60` by `δ^54`.
    have :
        (K3const * (δ⁻¹ ^ (6 : ℕ))) * (1 / Real.sqrt (p * (1 - p)) + 3) *
            ((Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ))) * (10 / (p * (1 - p)))) =
          Aconst * ((δ⁻¹ ^ (6 : ℕ) : ℝ) * (δ ^ (60 : ℕ) : ℝ)) := by
      dsimp [Aconst]
      ring
    calc
      A ≤
          (K3const * (δ⁻¹ ^ (6 : ℕ))) * (1 / Real.sqrt (p * (1 - p)) + 3) *
            ((Ip ^ ((d : ℝ) / 12)) *
              ((Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ)) * (Ip ^ (-(59 : ℝ) * (d : ℝ) / 120))) *
                ((10 / (p * (1 - p))) * (Ip ^ ((d : ℝ) / 60))))) := hmain
      _ ≤
          (K3const * (δ⁻¹ ^ (6 : ℕ))) * (1 / Real.sqrt (p * (1 - p)) + 3) *
            ((Real.sqrt (60 / (p * (1 - p))) * (δ ^ (60 : ℕ))) * (10 / (p * (1 - p)))) := hdrop
      _ = Aconst * ((δ⁻¹ ^ (6 : ℕ) : ℝ) * (δ ^ (60 : ℕ) : ℝ)) := by
            rw [this]
      _ = Aconst * (δ ^ (54 : ℕ) : ℝ) := by
            rw [hδ54]

  -- Work with the explicit paper constant, then rewrite it to `CpPaperCubeGauss p`.
  let Cp : ℝ := (1 / 64 : ℝ) + Aconst + (6 : ℝ) * Real.sqrt Aconst
  have hCp_eq : Cp = CpPaperCubeGauss p := by
    rfl

  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    have hK3_nonneg : 0 ≤ K3 :=
      le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) (le_max_left _ _)
    have hT_nonneg : 0 ≤ T := by
      dsimp [T]
      exact cubeDeltaT_nonneg (p := p) (d := d) hp_pos hp_lt_one
    exact cubeDeltaA_nonneg (p := p) (d := d) (K3 := K3) (τcube := τcube) (T := T)
      hK3_nonneg hT_nonneg

  have hsum :
      (2 * C * (LipschitzSmoothApprox1D.mollifierBump k).rOut) + C * A + 2 * C * Real.sqrt (A * E2) ≤
        ((1 / 64 : ℝ) + Aconst + (6 : ℝ) * Real.sqrt Aconst) * C * δ := by
    exact
      cubeDeltaBridgeTerms_le
        (hC_nonneg := hC_nonneg)
        (hδ_pos := hδ_pos) (hδ_le_one := hδ_le_one)
        (hrOut_le := hrOut_le)
        (hAconst_nonneg := hAconst_nonneg)
        (hA_nonneg := hA_nonneg)
        (hA_le := hA_le)
        (hE2_le9 := hE2_le9)

  have hfinal :
      |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
        ((1 / 64 : ℝ) + Aconst + (6 : ℝ) * Real.sqrt Aconst) * C * δ := le_trans hraw hsum
  have hfinalCp :
      |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
        Cp * C * δ := by
    dsimp [Cp]
    simpa [mul_assoc] using hfinal
  simpa [hCp_eq] using hfinalCp

/-- Cube↔Gaussian invariance at the paper's parameters: let `f` be a function on the slice of degree
at most `d`, where `0 < d`, with variance at most `1`, `p = r/n ≤ 1/2`, `ψ` a `C`-Lipschitz
function and `0 < δ ≤ 1`. If every slice influence of `f` is at most `I_p^{-d} δ^{120}` and
`n ≥ I_p^d / δ^{120}`, then `|E_{μ_p} ψ(Hf) - E_{𝒢_p} ψ(Hf)| ≤ CpPaperCubeGauss p · C · δ`. -/
theorem abs_cubeMeanP_sub_gaussianMeanP_le_of_paperRegime_IpPaper_K120
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_nonneg : 0 ≤ C) (hψ : LipschitzWith ⟨C, hC_nonneg⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hτ_paper : τslice ≤ (IpPaper p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ))
    (hn_paper : (IpPaper p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ))
    (hd_pos : 0 < d) :
    |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
        CpPaperCubeGauss p * C * δ := by
  by_cases hC0 : C = 0
  · exact
      abs_cubeMeanP_sub_gaussianMeanP_le_of_zero_lipschitz
        (n := n) (r := r) (f := f) (p := p)
        (ψ := ψ) (C := C) (hC_nonneg := hC_nonneg) (hC0 := hC0)
        (hψ := hψ) (δ := δ)
  · exact
      abs_cubeMeanP_sub_gaussianMeanP_le_of_paperRegime_IpPaper_K120_of_C_pos
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f)
        (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
        (hp_le_half := hp_le_half)
        (ψ := ψ) (C := C) (hC_nonneg := hC_nonneg)
        (hC_pos := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)) (hψ := hψ)
        (hVar := hVar)
        (τslice := τslice) (h_low_influence := h_low_influence)
        (δ := δ) (hδ_pos := hδ_pos) (hδ_le_one := hδ_le_one)
        (hτ_paper := hτ_paper) (hn_paper := hn_paper)
        (hd_pos := hd_pos)

end

end

end
