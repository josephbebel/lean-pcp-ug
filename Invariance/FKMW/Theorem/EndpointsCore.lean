import Invariance.FKMW.Sigma.Endgame.Basic
import Invariance.FKMW.Helpers.ZeroLipschitz

/-!
# Endpoints of the slice invariance theorem

`Endpoint` encodes the two target distributions `π ∈ {𝒢_p, μ_p}` of the invariance theorem
(Theorem 5.8) of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice* (CCC 2016), and
`endpointMean` is the expectation of `ψ` of the harmonic extension of `f` under the chosen
endpoint. The file also names the explicit right-hand sides at the paper's choice of `σ`
(`paperSigmaGaussianRhs`, `paperSigmaEndpointRhs`) and proves elementary facts used when
combining the two endpoints: the case `C = 0` of a Lipschitz test function, and the reduction of
the cube endpoint to the Gaussian one plus a cube↔Gaussian error.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Boolean Probability

open CubeGaussian

/-- The two target distributions of Theorem 5.8: the Gaussian measure `𝒢_p` and the `p`-biased
cube measure `μ_p`. -/
inductive Endpoint : Type
  | gaussian
  | cube
  deriving DecidableEq

/-- The expectation of `ψ ∘ Hf` under the endpoint distribution, where `Hf` is the harmonic
extension of `f`: under `𝒢_p` (`gaussianMeanP`) for `Endpoint.gaussian`, and under `μ_p`
(`cubeMeanP`) for `Endpoint.cube`. -/
noncomputable def endpointMean
    {n r : ℕ} (ep : Endpoint) (p : ℝ) (f : Slice n r → ℝ) (ψ : ℝ → ℝ) : ℝ :=
  match ep with
  | Endpoint.gaussian =>
      gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x))
  | Endpoint.cube =>
      cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))

/-- The explicit right-hand side of the Gaussian-endpoint bound at `σ = sigmaPaper p d τslice n`,
in terms of the smooth-error term `En` and the Lipschitz constant `C`: the sum of
`σ · s · C · √(…)` (with `s = StandardizedWeight.s n p`) and
`(En + C · √E_{𝒢_p}[(Hf - avg f)²] · (…)) / (σ/32)`. -/
noncomputable def paperSigmaGaussianRhs
    {n r : ℕ} (p : ℝ) (f : Slice n r → ℝ) (d : ℕ) (τslice En C : ℝ) : ℝ :=
  let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
  σ * StandardizedWeight.s n p *
      (C *
        Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
          ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
    (En +
        (C *
            Real.sqrt (gaussianMeanP n p (fun x =>
              (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)))) *
          ((27 : ℝ) *
              (((∫ t : ℝ,
                    |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6) *
                pLikeKernelConst p / Real.sqrt (n : ℝ)) *
                (xDenOf n (Invariance.FKMW.sigmaPaper p d τslice n)) ^ (3 : ℕ) +
            2 * ((1 / (Invariance.FKMW.sigmaPaper p d τslice n)) *
              ((1 : ℝ) / xDenOf n (Invariance.FKMW.sigmaPaper p d τslice n))))) /
      ((Invariance.FKMW.sigmaPaper p d τslice n) / 32)

/-- The right-hand side for either endpoint: `paperSigmaGaussianRhs`, plus the cube↔Gaussian error
`cubeGaussErr` for the cube endpoint. -/
noncomputable def paperSigmaEndpointRhs
    {n r : ℕ} (ep : Endpoint) (p : ℝ) (f : Slice n r → ℝ) (d : ℕ)
    (τslice En C cubeGaussErr : ℝ) : ℝ :=
  paperSigmaGaussianRhs (n := n) (r := r) p f d τslice En C +
    if ep = Endpoint.cube then cubeGaussErr else 0

lemma endpointMean_eq_of_zero_lipschitz
    {n r : ℕ} (ep : Endpoint) (p : ℝ) (f : Slice n r → ℝ) (ψ : ℝ → ℝ)
    (h0 : 0 ≤ (0 : ℝ))
    (hψ : LipschitzWith (⟨(0 : ℝ), h0⟩ : NNReal) ψ) :
    endpointMean (n := n) (r := r) ep p f ψ = ψ 0 := by
  have hconst : ∀ x : ℝ, ψ x = ψ 0 := lipschitzWith_mk0_eq_const ψ h0 hψ
  cases ep with
  | gaussian =>
      change gaussianMeanP n p (fun x : Fin n → ℝ =>
        ψ (harmonicExtension (n := n) (r := r) f x)) = ψ 0
      have hfun :
          (fun x : Fin n → ℝ => ψ (harmonicExtension (n := n) (r := r) f x)) =
            fun _x : Fin n → ℝ => ψ 0 := by
        funext x
        exact hconst _
      rw [hfun]
      unfold gaussianMeanP
      change _root_.gaussianMean n (fun _x : Fin n → ℝ => ψ 0) = ψ 0
      unfold _root_.gaussianMean
      simp
  | cube =>
      have hconstMean :
          cubeMeanP n p (fun _ : Fin n → Bool => ψ 0) = ψ 0 := by
        calc
          cubeMeanP n p (fun _ : Fin n → Bool => ψ 0)
              = ψ 0 * cubeMeanP n p (fun _ : Fin n → Bool => (1 : ℝ)) := by
                  unfold cubeMeanP
                  simp [Finset.mul_sum]
          _ = ψ 0 := by simp [Boolean.cubeMeanP_const_one]
      unfold endpointMean
      have hfun :
          (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) =
            (fun _ : (Fin n → Bool) => ψ 0) := by
        funext x
        simp [hconst]
      simpa [hfun] using hconstMean

lemma sliceAvgBool_eq_of_zero_lipschitz
    {n r : ℕ} (hrn : r ≤ n) (f : Slice n r → ℝ) (ψ : ℝ → ℝ)
    (h0 : 0 ≤ (0 : ℝ))
    (hψ : LipschitzWith (⟨(0 : ℝ), h0⟩ : NNReal) ψ) :
    sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) = ψ 0 := by
  have hconst : ∀ x : ℝ, ψ x = ψ 0 := lipschitzWith_mk0_eq_const ψ h0 hψ
  have hchoose_ne : n.choose r ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hrn)
  unfold sliceAvgBool
  simp [hrn, hchoose_ne, hconst, avg, Finset.sum_const, nsmul_eq_mul]

lemma avg_eq_of_zero_lipschitz
    {n r : ℕ} (hrn : r ≤ n) (f : Slice n r → ℝ) (ψ : ℝ → ℝ)
    (h0 : 0 ≤ (0 : ℝ))
    (hψ : LipschitzWith (⟨(0 : ℝ), h0⟩ : NNReal) ψ) :
    avg (fun S : Slice n r => ψ (f S)) = ψ 0 := by
  have hconst : ∀ x : ℝ, ψ x = ψ 0 := lipschitzWith_mk0_eq_const ψ h0 hψ
  have hchoose_ne : n.choose r ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hrn)
  unfold avg
  simp [hconst, Finset.sum_const, nsmul_eq_mul, hchoose_ne]

lemma abs_endpointMean_sub_sliceAvg_le_of_gaussian_bound
    {n r : ℕ} (f : Slice n r → ℝ) (p : ℝ) (ψ : ℝ → ℝ)
    (rhs cubeGaussErr : ℝ)
    (hgauss :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤ rhs)
    (hCubeGauss :
      |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
            gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x))|
        ≤ cubeGaussErr) :
    ∀ ep : Endpoint,
      |endpointMean (n := n) (r := r) ep p f ψ -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        rhs + (if ep = Endpoint.cube then cubeGaussErr else 0) := by
  intro ep
  cases ep with
  | gaussian =>
      simpa [endpointMean]
        using (show
          |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
              sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
            rhs + (if Endpoint.gaussian = Endpoint.cube then cubeGaussErr else 0) from by
              simpa using hgauss)
  | cube =>
      have htri :=
        abs_sub_le
          (cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)))
          (gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)))
          (sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)))
      have htri' :
          |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
              sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
            |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
                gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x))| +
              |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
                  sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| := by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using htri
      refine le_trans htri' ?_
      have hsum := add_le_add hCubeGauss hgauss
      simpa [endpointMean, Endpoint.cube, ite_eq_left rfl, add_assoc, add_left_comm, add_comm] using hsum

lemma exists_nonneg_mul_bound_of_endpoint_family
    (L : Endpoint → ℝ) (C δ : ℝ)
    (hL_nonneg : ∀ ep, 0 ≤ L ep)
    (hC_pos : 0 < C) (hδ_pos : 0 < δ) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ ep : Endpoint, L ep ≤ Cp * C * δ := by
  let m : ℝ := max (L Endpoint.gaussian) (L Endpoint.cube)
  let Cp : ℝ := m / (C * δ)
  refine ⟨Cp, ?_, ?_⟩
  ·
    have hm_nonneg : 0 ≤ m := by
      dsimp [m]
      exact le_max_of_le_left (hL_nonneg _)
    have hden_pos : 0 < C * δ := mul_pos hC_pos hδ_pos
    exact div_nonneg hm_nonneg (le_of_lt hden_pos)
  ·
    intro ep
    have hL_le_m : L ep ≤ m := by
      cases ep with
      | gaussian =>
          dsimp [m]
          exact le_max_left _ _
      | cube =>
          dsimp [m]
          exact le_max_right _ _
    have hden_ne : C * δ ≠ 0 := by nlinarith [hC_pos, hδ_pos]
    have hCp_mul : Cp * C * δ = m := by
      dsimp [Cp]
      have : (m / (C * δ)) * (C * δ) = m := by
        field_simp [hden_ne]
      simpa [mul_assoc] using this
    simpa [hCp_mul] using hL_le_m

lemma endpoint_cases_of_bounds
    (B : Endpoint → Prop)
    (hgauss : B Endpoint.gaussian)
    (hcube : B Endpoint.cube) :
    ∀ ep : Endpoint, B ep := by
  intro ep
  cases ep with
  | gaussian => simpa using hgauss
  | cube => simpa using hcube

lemma endpointMean_sub_sliceAvg_le_of_separate_bounds
    {n r : ℕ} (p : ℝ) (f : Slice n r → ℝ) (ψ : ℝ → ℝ) (rhsG rhsC : ℝ)
    (hgauss :
      |endpointMean (n := n) (r := r) Endpoint.gaussian p f ψ -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤ rhsG)
    (hcube :
      |endpointMean (n := n) (r := r) Endpoint.cube p f ψ -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤ rhsC) :
    ∀ ep : Endpoint,
      |endpointMean (n := n) (r := r) ep p f ψ -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        match ep with
        | Endpoint.gaussian => rhsG
        | Endpoint.cube => rhsC := by
  exact endpoint_cases_of_bounds
    (B := fun ep =>
      |endpointMean (n := n) (r := r) ep p f ψ -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        match ep with
        | Endpoint.gaussian => rhsG
        | Endpoint.cube => rhsC)
    (by simpa)
    (by simpa)

end

end

end
