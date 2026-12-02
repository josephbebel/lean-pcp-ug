import Invariance.FKMW.Applications.HarmonicProjection.Main
import Invariance.FKMW.Applications.HarmonicProjection.Corollary
import Invariance.FKMW.Applications.Bourgain.Slice
import Invariance.FKMW.Applications.Bourgain.SliceUniform
import Invariance.FKMW.Applications.KindlerSafra.Main
import Invariance.FKMW.Applications.TEKRStability.Main
import Invariance.FKMW.Applications.Intersecting.FriedgutAllEps
import Invariance.FKMW.Applications.Majority.Stablest
import Invariance.FKMW.Applications.Majority.CubeInfluence
import Invariance.FKMW.Applications.HarmonicProjection.CorollaryAllP

/-!
# Applications of the slice invariance principle: overview

Index of the application theorems (Sections 4 and 6–9) of Filmus, Kindler, Mossel and Wimmer,
*Invariance principle on the slice*.  Every constant that the paper's `O(·)` may depend on (`p`,
`k`, `t`, `λ`, `ζ`) is quantified before `n` and the function or family.  This module imports all
of them.

## The application theorems

* **Theorem 4.3** — `harmonic_projection`.  For a multilinear `F` depending on `d` coordinates and
  its harmonic projection `f̃` onto the slice of density `p`,
  `‖F - f̃‖²_π ≤ 32 · d² 2^d / (p(1-p) n) · ‖F‖²_π` for both `π ∈ {μ_p, 𝒢_p}`.
  Proof: per-character bound (Lemma 4.2) plus Cauchy–Schwarz on the cube, and
  `‖P‖²_{μ_p} = ‖P‖²_{𝒢_p}` for every multilinear `P` (`cubeL2Sq_eval_eq_gaussianMeanP_sq`).
  **Corollary 4.4** — `harmonic_projection_corollary` (items
  `harmonic_projection_cor_{mean,norm,var,stab,level}`).
  With `‖F‖²_{μ_p} ≤ 1` and the same regime, for both endpoints: `E_π[F]`, `‖F‖_π`, `Var_π[F]`,
  `stab^c_ρ[F]_π` (`ρ ∈ [0,1]`) and the level norms `‖F^{=ℓ}‖_π` (`ℓ ≤ d`) match the slice
  quantities of `f̃` up to `C · d 2^{d/2}/√(p(1-p)n)` (`C = 3000`).  Proof: the cube level-`ℓ`
  part of `f̃` is the harmonic extension of `f̃^{=ℓ}` (homogeneity plus translation invariance of
  harmonic polynomials), so every item is a damped coefficient norm; damping contracts
  `‖F - f̃‖_{μ_p}`, and L² invariance moves the damped norm of `f̃` to the slice.
  Both are stated for `p ≤ 1/2`, like the paper; `harmonic_projection_all_p` and
  `harmonic_projection_corollary_all_p` extend them to every `p ∈ (0,1)` (with
  `d ≤ min(r, n-r)`) by the complement symmetry `x ↦ 1 - x`.
* **Theorem 7.2** (Bourgain's theorem on the slice) — `bourgain_slice`, and
  `bourgain_slice_uniform` (constants uniform for `p ∈ [p₀, 1-p₀]`).  A `±1` slice function
  whose low-degree part has small influences has `‖f^{>k}‖² ≥ c Var[f]/√k`.  Proof: invariance
  (`thm_invariance`) moves `‖f^{≤k} - sgn f^{≤k}‖²` to Gaussian space, where Gaussian Bourgain
  (`gaussian_bourgain`, a restatement of `Gaussian.KindlerODonnell.gaussian_bourgain_form`)
  applies; the Lévy-distance corollary controls `Var[sgn P]`.
* **Theorem 8.5** (Kindler–Safra on the slice) — `kindler_safra`, and `kindler_safra_uniform`
  (uniform for `p ∈ [p₀, 1/2]`).  A `±1` slice function with `‖f^{>k}‖² = ε` is
  `K(ε^{1/C} + n^{-1/C})`-close to a `±1` junta of degree `≤ k` on `M` coordinates.  Proof
  (Section 8 of the paper for `p ≤ 1/2`, complement symmetry for `p > 1/2`): the
  pairwise-influence dichotomy (`Invariance.FKMW.Applications.Dichotomy`) and Wimmer's junta lemma
  (`Invariance.FKMW.Applications.JuntaLemma`), a variance bound on each restricted slice, rounding
  of cylinder means, and the tail lower bound `degree_gt_k_tail_lower_bound`.  It does not use
  Bourgain's theorem or Lee–Yau hypercontractivity: the variance bound comes from a small-ball
  argument (`Invariance.FKMW.Applications.SmallBall.WeakBourgain`: Filmus' variance dichotomy,
  `cor_cdf_distance_uniform` and Carbery–Wright), and every hypercontractive input is the
  elementary low-degree fourth-moment bound `FourthMoment.slice_fourth_moment_uniform`.
* **Theorem 9.3** (stability for `t`-intersecting families) — `tEKR_stability`.  For `t ≥ 2`,
  `n = (t+1)(k-t+1) + r`, `k/n ≥ λ`, a `t`-intersecting `F` with
  `|F| = C(n-t,k-t) - ε C(n,k)` is close to a `t`-star or `(t,1)`-Frankl family, and to a `t`-star
  when `ε ≤ A min(r/k,1)^{C+1}`.  Proof: Wilson's matrix (`stability_fourier'`) bounds
  `‖1_F^{>t}‖²`; `kindler_safra_uniform` gives a close junta family; `tekr_core` (using
  `tEKR_mup`, the weak Frankl–Tokushige bound and `measures_close`) classifies it as a star or
  Frankl family; the Frankl indicator is not of degree `≤ t` (`not_hasDegreeAtMost_frankl`), so it
  is a star.
* **Theorem 9.2** (Friedgut's stability theorem on the slice) — `tEKR_Friedgut`.  For
  `λn < k < (1/(t+1) - ζ) n`, a `t`-intersecting `F` with `|F| = C(n-t,k-t) - ε C(n,k)` satisfies
  `|F △ star| / C(n,k) ≤ C ε`, for every `ε`.  Proof: `Boolean.Friedgut.corollary_1_7` transported
  to the slice (`tEKR_Friedgut_additive`) gives a star at distance `O(ε + k^{-1/3})`; a
  level-inequality bootstrap from the fourth-moment bound (`bootstrap_le_two_tail`) and
  `stability_fourier_all` upgrade this to `O(ε)` for large `k`; for bounded `n`, exact `t`-EKR with
  uniqueness (`ekr_bound_unique`) makes `ε` either `0` (then `F` is a star) or `≥ 2^{-n}`.

* **Theorem 6.3** (Majority is Stablest) — `majority_is_stablest` (strong form without the
  `O(1/n)` term `majority_is_stablest_strong`; the paper's final form `stab_le_of_eps`).  For
  `f : ([n] choose pn) → [0,1]` with `Inf^s_i[f] ≤ τ`,
  `stab^s_ρ[f] ≤ Γ_ρ(E f) + C log log(1/α)/log(1/α) + C'/n` with `α = max(τ, 1/n) ≤ 1/4`,
  `C'` depending on `ρ` and `C` on `p, ρ`.  Proof: `H_ρ` is an averaging operator
  (`harmonicHeat_mem_Icc`, a Poisson mixture of Johnson-walk powers), noise regularization,
  degree truncation on the slice, `thm_invariance` for `Sq`, `dist_{[0,1]}`, `id`, then clamping and
  Borell's theorem on Gaussian space (`gaussian_sq_noise_le_borelGamma`).  Second sentence
  (`Inf^c_i[f]_{μ_p} ≤ τ` for the harmonic extension in place of `Inf^s_i[f] ≤ τ`):
  `majority_is_stablest_cubeInfluence`, same shape; the cube-influence form of Theorem 5.8 is
  applied only to the degree-`≤ D` dampings the proof uses, whose cube influences are at most
  those of `f̃` by the level correspondence `cubeFourierCoeff_harmonicExtension_dampOp`.

## Corrections to the paper

The entries are recorded in the component's `ERRATA.md`.

* Theorem 6.3 (E130): with the printed `α = min(τ, 1/n)` the theorem is false
  (`not_majorityMinForm`: the dictator at `p = 1/2`, `ρ = 1/2` has `stab ≥ 3/8 > 1/3 =
  Γ_{1/2}(1/2)` while `min(τ,1/n) → 0`); the proof gives `α = max(τ, 1/n)`.  The error is stated for
  `α ≤ 1/4` (`log log(1/α)/log(1/α) ≤ 0` for `α ≥ 1/e`).  The paper's proof goes through
  Corollary 5.12 for arbitrary degree, which it does not justify (E129); the formal proof
  truncates on the slice first.

* Lemma 3.4 (E126): the constant is `J²/(2p(1-p)n)`, not `J²/(4p(1-p)n)`; the latter is false
  (`r = J = 3`, `n → ∞`: relative error `→ 7/9 > 9/12`).  `measures_close_events`.
* Theorem 9.9 (Frankl–Tokushige, E136): as stated, without non-emptiness, it is false
  (`F = ∅`, `G` everything).  With both families nonempty it is proved (`cross_intersecting_FT`,
  attained by `cross_intersecting_FT_sharp`); Theorem 9.3 only uses the weak form
  `|F| + |G| ≤ C(n,b)` (`cross_intersecting_weak`).
* Theorem 9.5, Lemmas 9.6 and 9.7 (E135): at `k = t + 1`, `λ_{t+2}` is not an eigenvalue and the
  formulas are meaningless; the formalized versions (`wilson_eigenvalue_props'`,
  `wilson_ev_lower_all`, `measure_deficit'`) handle this case.
* Bourgain and Kindler–Safra are applied (in Kindler–Safra on restricted slices, in Theorem 9.3 at
  `p = k/n`) at a density that varies with `n`, so versions with constants uniform in `p` on
  compact subsets of `(0,1)` are needed (E132): `bourgain_slice_uniform`, `kindler_safra_uniform`.
* Lemma 8.2 and the proof of Theorem 8.5 (E131): with the normalization
  `Inf_{ij}[f] = ‖f - f^{(ij)}‖²` the dichotomy threshold is `8ε` (not `ε/2`), and the comparison
  `pairwiseInfluence_lowPart_le` has the constant `4` (not `2`).
* Theorem 9.3, last step (E134): deriving `τ^{C+1} = O(ε)` drops the `n^{-1/C}` term.  The
  formalization avoids this step: the Frankl family is excluded by degree, so the star conclusion
  holds for every choice of `A`.
* Theorem 9.2 as stated in the paper (every `ε`, `O_{t,λ,ζ}(ε)`) is stronger than Friedgut's
  Corollary 1.7, which needs `k ε³` large (E133).  It is proved here by the bootstrap above.
* Theorem 4.3 needs the regime hypothesis `n ≥ d² 2^d / (p(1-p))` (outside it the `O(·)` bound
  says nothing and `‖f̃‖_π` is not controlled) and is stated for `p ≤ 1/2`.
* Corollary 4.4 (E127), item (2) as printed (`‖f̃‖_ν = 1 ± O(·)`) assumes `‖f‖_π = 1`, while the
  hypothesis is `‖f‖² ≤ 1`; the proof gives `‖f̃‖_ν = ‖f‖_π ± O(·)`, which is formalized
  (`harmonic_projection_cor_norm`; unit-norm reading `harmonic_projection_cor_norm_of_unit`).
  In the proof of (5), `∑_{|S|=ℓ} c_S (ω̃_S)^{=ℓ} = (f^{=ℓ})~` is false in general (`ω̃_S`,
  `|S| = 2`, has a nonzero constant part); the item holds by the levelwise argument above.
  The `O_p` is `C/√(p(1-p))` with `C` absolute.
-/
