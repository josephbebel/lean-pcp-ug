import Invariance.FKMW.Theorem.Endpoints
import Invariance.FKMW.SmoothError.Main.DeltaAbsorbK120
import Invariance.FKMW.Theorem.GaussianDeltaAbsorbK120
import Invariance.FKMW.Theorem.Both
import Invariance.FKMW.Theorem.Tex
import Invariance.FKMW.Theorem.TexCubeInfluence
import Invariance.FKMW.Theorem.CubeInfluenceRemark
import Invariance.FKMW.LevyDistance
import Invariance.FKMW.CDF.BothEndpoints
import Invariance.FKMW.CDF.PaperForm
import Invariance.FKMW.CDF.MainIntro
import Invariance.FKMW.Noise.Corollary
import Invariance.FKMW.Noise.HalfArbitrary
import Invariance.FKMW.Noise.CubeCounterexample

/-!
# Invariance principle on the slice: overview

This module collects the main results of the formalization of Filmus, Kindler, Mossel and Wimmer,
*Invariance principle on the slice*. Theorem numbers are those of the full version (arXiv
1504.01689); see the component's `ERRATA.md` for the places where the printed statements are
corrected.

Main results:
- `Invariance.FKMW.abs_endpointMean_sub_sliceAvg_le_of_sigmaPaper_of_regime_closed`:
  the invariance inequality with the paper's choice of `σ`, for both endpoints
  `π ∈ {𝒢_p, μ_p}`, with explicit constants.
- `Invariance.FKMW.abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_enReduced_cutoffPow4_noB0_unfoldSqrtEnSmooth_tailPlug_K120_splitMain_paperDeltaAbsorb`:
  in the paper's regime with exponent `K = 120`, the error for the *Gaussian* endpoint is at
  most `Cp * C * δ`.
- `Invariance.FKMW.abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_paperRegime_IpPaper_K120`:
  the same bound with the threshold constant `I = Ip = IpPaper p`, with the auxiliary
  conditions `hn_large`/`hnd` discharged (assumes `p ≤ 1/2`, `0 < d`, `0 < C`, and `δ ≤ 1`).
- `Invariance.FKMW.thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120`:
  the `K = 120` theorem stated as a single bound for both endpoints
  `π ∈ {𝒢_p, μ_p}` (encoded by `Endpoint`).
- `Invariance.FKMW.thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120_tex`:
  Theorem 5.8 in the paper's form, with the slice term written as `avg (ψ ∘ f)`.
- `Invariance.FKMW.thm_invariance`:
  a short name for the theorem above. Both are stated with `Cp` chosen first (depending
  only on `p`); a constant chosen after the data would make the statement independent of the regime
  hypotheses.
- `Invariance.FKMW.thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120_tex_cubeInfluence`:
  its constant `Cp` is quantified after the data and the proof ignores the cube-influence
  hypothesis, so it does not establish the remark after Theorem 5.8; that remark is
  `thm_invariance_cubeInfluence` below.
- `Invariance.FKMW.thm_invariance_cubeInfluence`:
  the remark after Theorem 5.8: the slice-influence hypothesis may be replaced by
  `Inf^c_i[f]_{μ_p} ≤ τ` (`MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i`),
  with the same `Cp` as `thm_invariance` (quantified first) and threshold constant
  `IpCube p = 160 · IpPaper p`, `K = 120`. Proof: `Inf^s_i ≤ 8p(1-p) Inf^c_i + 80 d/n`
  (reverse L² invariance on swap differences, a Fourier bound for swaps, and the Poincaré
  inequality on the cube), then `thm_invariance` with `τ' = 2τ + 80d/n`.
- `Invariance.FKMW.cor_levy_distance`:
  the Lévy-distance corollary (Corollary 5.9) for both endpoints.
- `Invariance.FKMW.cor_cdf_distance_explicit_of_carberyWright`:
  explicit CDF-distance bound for both endpoints using the Carbery–Wright interval-mass
  theorem, with a positive-variance hypothesis on the Gaussian-side polynomial. This uses
  the Gaussian second-moment bound
  `Gaussian.CarberyWright.exists_gaussian_secondMoment_smallBall_constant`
  (module `Gaussian.Anticoncentration.CarberyWright.Moment`), which is proved there from the
  univariate Proposition 2 of Carbery–Wright and the Kannan–Lovász–Simonovits localization
  theorem (module `Gaussian.Anticoncentration.KLS.Localization`).

The invariance results in the paper's form take `p = r/n` with `0 < p < 1`, a degree cutoff
`hdeg` together with `d ≤ harmonicExtensionDegree f`, slice variance at most one, and
coordinate slice influences bounded by `τslice`. For a `C`-Lipschitz test function and
`0 < δ ≤ 1`, the influence and dimension conditions use exponent 120 and `IpPaper p`.
The Lévy corollary states its influence and dimension conditions using existential
positive constants. The explicit CDF corollary instead uses `levyXp p`, exponent 240,
`0 < η < 1/2`, `0 < d`, and positive Gaussian variance; its bound retains the
Carbery–Wright term and the additive `5 * η` smoothing error.

- `Invariance.FKMW.cor_cdf_distance`: Corollary 5.11 (CDF distance) for both endpoints,
  with slice variance exactly one and no extra variance hypothesis. The
  Gaussian-side variance bound is `gaussianVar_scaledHarmonicPoly_ge_half`. The proved regime
  is `τ ≤ (Yp · d^Y)^{-d} ε^{Y d}`, `n ≥ (Yp · d^Y)^d / ε^{Y d}`; the paper writes `d` in place
  of `d^Y`, which its own proof does not support. `Yp, Y` are quantified before `n`, `f`, `d`,
  `τ`.
- `Invariance.FKMW.cor_cdf_distance_main`: Theorem 1.1 (the CDF theorem of the introduction)
  for `μ_p` with slice variance exactly one (the paper's `Var ≤ 1` does not follow); `τ`
  depends only on `p`, `ε`, `d`.
- Module `Invariance.FKMW.CDF.MainIntroLeOne` (not imported here, since it uses a helper from
  `Invariance.FKMW.Applications`, which imports this module; it is in `Invariance.FKMW.All`):
  the paper's `Var ≤ 1` form of Theorem 1.1 is false
  (`not_cdfDistanceMainVarLeOne`, `not_cdfDistanceMainVarLeOne_strict`: `f = c(1[i₀∈S] - 1/2)`,
  `p = 1/2`, CDF distance exactly `1/4` for every small `c`); correct versions are
  `cor_cdf_distance_main_relInf` (`Inf_i f ≤ τ · Var f`) and `cor_cdf_distance_main_varLeOne`
  (`v₀ ≤ Var f ≤ 1`, `τ = τ(p, ε, d, v₀)`).
- `Invariance.FKMW.cor_invariance_noise_lowDegree`: the noise corollary (Corollary 5.12) for `f`
  of degree at most `D` with `D² ≤ p(1-p) n` (noisy function `heatOp (1-δ) f`).
- Corollary 5.12 for arbitrary degree, as printed, is false at each endpoint:
  `not_corInvarianceNoiseTex`, `not_corInvarianceNoiseTexGaussian`
  (module `Invariance.FKMW.Noise.ArbitraryDegreeCounterexample`) and
  `not_corInvarianceNoiseTexCube`, `not_corInvarianceNoiseTex_eachEndpoint`
  (module `Invariance.FKMW.Noise.CubeCounterexample`). True arbitrary-degree
  forms: `cor_invariance_noise_truncated` (every `p`, `π`-side at the degree-`⌈log(1/ε)/δ⌉`
  truncation) and `cor_invariance_noise_half` (the printed statement at `p = 1/2`).
-/
